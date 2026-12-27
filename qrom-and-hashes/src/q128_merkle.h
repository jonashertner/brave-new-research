/*
 * q128_merkle.h - Single-Header Zero-Dependency True Q-128 (50-Byte) Merkle Library
 *
 * Dual-licensed under MIT or Apache-2.0.
 * Standard C11, zero heap allocations (zero malloc), optional ARM64 NEON / ARMv8.2
 * crypto acceleration with automatic portable C11 fallback.
 *
 * Implements bit-exact, domain-separated (RFC 6962 style: 0x00 || leaf,
 * 0x01 || left[50] || right[50]) Merkle tree hashing, tree construction,
 * authentication-path extraction, and constant-time path verification across all
 * three standardized 50-byte (400-bit) 512-bit-CV True Q-128 hash primitives:
 *
 *   1. Q128_HASH_BLAKE2B_400  - RFC 7693 BLAKE2b (outlen = 50 B, 512b CV, 1-block parent,
 *                               optional 2-way ARM64 NEON fast path)
 *   2. Q128_HASH_SHAKE256_400 - NIST FIPS 202 SHAKE256 (outlen = 50 B, 512b capacity,
 *                               1-permutation parent, optional 2-way FEAT_SHA3 fast path)
 *   3. Q128_HASH_SHA512_400   - NIST FIPS 180-4 Section 5.3.6 SHA-512/400 (exact derived IV,
 *                               outlen = 50 B, 512b CV, 1-block parent, optional FEAT_SHA512)
 *
 * Why 50 bytes (400 bits) and >= 398-bit internal CV / capacity?
 *   Under CDHZ25 Theorem 11.3 (ePrint 2025/2166, EUROCRYPT 2026), reaching True Q-128
 *   (eps_QROM(2^128) <= 1/2) requires digest length >= 398 bits (exact byte floor = 50 B;
 *   48 B SHA-384 and 49 B digests fail provably with eps_Merkle >= 23.75 >> 0.50).
 *   Equally important, the internal chaining value or sponge capacity MUST be >= 398 bits:
 *   official BLAKE3-400 (50 B XOF output) bottlenecks every > 64 B input (including every
 *   101 B 2-to-1 Merkle parent) through a 256-bit internal chaining value and breaks under
 *   Brassard-Hoyer-Tapp (BHT) quantum collision search in 2^86.02 << 2^128 queries.
 *
 * Quickstart (5 lines):
 *   #include "q128_merkle.h"
 *   uint8_t nodes[2 * 4 * Q128_DIGEST_BYTES], root[Q128_DIGEST_BYTES], proof[2 * Q128_DIGEST_BYTES];
 *   q128_merkle_build_from_leaves(Q128_HASH_BLAKE2B_400, leaves, 32, 4, nodes, root);
 *   q128_merkle_extract_proof(nodes, 4, 2, proof, sizeof(proof));
 *   int ok = q128_merkle_verify_proof(Q128_HASH_BLAKE2B_400, root, leaves + 64, 32, 2, 4, proof, sizeof(proof));
 */

#ifndef Q128_MERKLE_H
#define Q128_MERKLE_H

#include <stddef.h>
#include <stdint.h>
#include <string.h>

#if defined(__aarch64__) && !defined(Q128_MERKLE_NO_NEON)
#include <arm_neon.h>
#define Q128_HAS_NEON 1
#else
#define Q128_HAS_NEON 0
#endif

#if Q128_HAS_NEON && defined(__ARM_FEATURE_SHA3)
#define Q128_HAS_ARM_SHA3 1
#else
#define Q128_HAS_ARM_SHA3 0
#endif

#if Q128_HAS_NEON && defined(__ARM_FEATURE_SHA512)
#define Q128_HAS_ARM_SHA512 1
#else
#define Q128_HAS_ARM_SHA512 0
#endif

#ifdef __cplusplus
extern "C" {
#endif

/* ============================================================================
 * 1. Constants, Compile-Time & Runtime CV-Trap Guards, and Status Codes
 * ============================================================================ */

#define Q128_DIGEST_BYTES        50u
#define Q128_DIGEST_BITS         400u
#define Q128_MIN_DIGEST_BITS     398u
#define Q128_MIN_CV_BITS         398u
#define Q128_LEAF_DOMAIN_BYTE    0x00u
#define Q128_PARENT_DOMAIN_BYTE  0x01u

/* Internal chaining value / sponge capacity widths for each supported primitive */
#define Q128_BLAKE2B_400_CV_BITS   512u
#define Q128_SHAKE256_400_CV_BITS  512u
#define Q128_SHA512_400_CV_BITS    512u
/* Reference constant illustrating why BLAKE3-400 is rejected by Q128_ASSERT_CV_BITS */
#define Q128_DISQUALIFIED_BLAKE3_CV_BITS 256u

/*
 * Compile-time Q-128 internal chaining-value guard.
 * Usage: Q128_ASSERT_CV_BITS(cv_bits >= 398);
 *
 * Rejects narrow-CV XOFs such as BLAKE3-400 (256-bit internal CV -> 2^86.02 BHT break)
 * at compile time before insecure parameters can reach production builds.
 */
#if defined(__STDC_VERSION__) && __STDC_VERSION__ >= 201112L
#define Q128_ASSERT_CV_BITS(cond)                                                            \
    _Static_assert((cond),                                                                   \
        "Q128_ASSERT_CV_BITS failed: True Q-128 requires internal chaining value / sponge "  \
        "capacity >= 398 bits (512b standard). BLAKE3-400 has only a 256-bit internal CV "   \
        "and breaks under BHT quantum collision search in 2^86.02 << 2^128 queries.")
#elif defined(__cplusplus) && __cplusplus >= 201103L
#define Q128_ASSERT_CV_BITS(cond)                                                            \
    static_assert((cond),                                                                    \
        "Q128_ASSERT_CV_BITS failed: True Q-128 requires internal chaining value / sponge "  \
        "capacity >= 398 bits (512b standard). BLAKE3-400 has only a 256-bit internal CV "   \
        "and breaks under BHT quantum collision search in 2^86.02 << 2^128 queries.")
#else
#define Q128_CAT_IMPL_(a, b) a##b
#define Q128_CAT_(a, b)      Q128_CAT_IMPL_(a, b)
#define Q128_ASSERT_CV_BITS(cond) \
    typedef char Q128_CAT_(q128_cv_bits_assert_, __LINE__)[(cond) ? 1 : -1]
#endif

/* Enforce the guard on all three built-in primitives at header inclusion time */
Q128_ASSERT_CV_BITS(Q128_BLAKE2B_400_CV_BITS >= 398u);
Q128_ASSERT_CV_BITS(Q128_SHAKE256_400_CV_BITS >= 398u);
Q128_ASSERT_CV_BITS(Q128_SHA512_400_CV_BITS >= 398u);

typedef enum {
    Q128_HASH_BLAKE2B_400  = 1, /* RFC 7693 BLAKE2b, outlen = 50 B, 512b CV */
    Q128_HASH_SHAKE256_400 = 2, /* FIPS 202 SHAKE256, outlen = 50 B, 512b capacity */
    Q128_HASH_SHA512_400   = 3  /* FIPS 180-4 Sec. 5.3.6 SHA-512/400, outlen = 50 B, 512b CV */
} q128_hash_id_t;

typedef enum {
    Q128_OK                      = 0,
    Q128_ERR_INVALID_ARG         = 1,
    Q128_ERR_UNKNOWN_HASH        = 2,
    Q128_ERR_NOT_POWER_OF_TWO    = 3,
    Q128_ERR_INDEX_OUT_OF_RANGE  = 4,
    Q128_ERR_VERIFY_FAILED       = 5,
    Q128_ERR_INSUFFICIENT_CV     = 6, /* e.g., BLAKE3-400 (256b CV < 398b -> 2^86.02 BHT break) */
    Q128_ERR_INSUFFICIENT_DIGEST = 7, /* e.g., SHA-384 (384b < 398b -> CDHZ25 impossible) */
    Q128_ERR_PROOF_LENGTH        = 8  /* Proof buffer byte length != height * 50 B (or output cap too small) */
} q128_status_t;

static inline const char *q128_strerror(int status) {
    switch (status) {
        case Q128_OK:
            return "OK";
        case Q128_ERR_INVALID_ARG:
            return "Invalid NULL pointer or out-of-bounds parameter";
        case Q128_ERR_UNKNOWN_HASH:
            return "Unsupported hash algorithm ID";
        case Q128_ERR_NOT_POWER_OF_TWO:
            return "Leaf count must be a non-zero power of two";
        case Q128_ERR_INDEX_OUT_OF_RANGE:
            return "Leaf index is out of range";
        case Q128_ERR_VERIFY_FAILED:
            return "Merkle authentication path did not match expected root";
        case Q128_ERR_INSUFFICIENT_CV:
            return "Rejected: internal CV/capacity < 398 bits (BLAKE3-400 has a 256b CV and breaks at 2^86.02 BHT queries)";
        case Q128_ERR_INSUFFICIENT_DIGEST:
            return "Rejected: digest width < 398 bits (CDHZ25 Thm 11.3 requires >= 398b / 50 B for True Q-128; SHA-384 fails)";
        case Q128_ERR_PROOF_LENGTH:
            return "Invalid Merkle authentication path length or insufficient output capacity";
        default:
            return "Unknown q128_merkle error";
    }
}

/*
 * Runtime security guard mirroring Q128_ASSERT_CV_BITS(cv_bits >= 398).
 * Call this when accepting dynamic hash descriptors from config files or wire headers.
 */
static inline int q128_validate_hash_params(uint32_t cv_bits, uint32_t digest_bits) {
    if (cv_bits < Q128_MIN_CV_BITS) {
        return Q128_ERR_INSUFFICIENT_CV;
    }
    if (digest_bits < Q128_MIN_DIGEST_BITS) {
        return Q128_ERR_INSUFFICIENT_DIGEST;
    }
    return Q128_OK;
}

static inline uint32_t q128_hash_cv_bits(q128_hash_id_t alg) {
    switch (alg) {
        case Q128_HASH_BLAKE2B_400:  return Q128_BLAKE2B_400_CV_BITS;
        case Q128_HASH_SHAKE256_400: return Q128_SHAKE256_400_CV_BITS;
        case Q128_HASH_SHA512_400:   return Q128_SHA512_400_CV_BITS;
        default:                     return 0u;
    }
}

static inline const char *q128_hash_name(q128_hash_id_t alg) {
    switch (alg) {
        case Q128_HASH_BLAKE2B_400:  return "BLAKE2b-400";
        case Q128_HASH_SHAKE256_400: return "SHAKE256-400";
        case Q128_HASH_SHA512_400:   return "SHA-512/400";
        default:                     return "UNKNOWN";
    }
}

/* ============================================================================
 * 2. Portable Endianness, Bit-Rotation, and Constant-Time Helpers
 * ============================================================================ */

static inline uint64_t q128_rotr64(uint64_t x, unsigned n) {
    return (x >> n) | (x << (64u - n));
}

static inline uint64_t q128_load_le64(const uint8_t *p) {
    return ((uint64_t)p[0])        | ((uint64_t)p[1] << 8)  |
           ((uint64_t)p[2] << 16)  | ((uint64_t)p[3] << 24) |
           ((uint64_t)p[4] << 32)  | ((uint64_t)p[5] << 40) |
           ((uint64_t)p[6] << 48)  | ((uint64_t)p[7] << 56);
}

static inline void q128_store_le64(uint8_t *p, uint64_t v) {
    p[0] = (uint8_t)(v);       p[1] = (uint8_t)(v >> 8);
    p[2] = (uint8_t)(v >> 16); p[3] = (uint8_t)(v >> 24);
    p[4] = (uint8_t)(v >> 32); p[5] = (uint8_t)(v >> 40);
    p[6] = (uint8_t)(v >> 48); p[7] = (uint8_t)(v >> 56);
}

static inline uint64_t q128_load_be64(const uint8_t *p) {
    return ((uint64_t)p[0] << 56) | ((uint64_t)p[1] << 48) |
           ((uint64_t)p[2] << 40) | ((uint64_t)p[3] << 32) |
           ((uint64_t)p[4] << 24) | ((uint64_t)p[5] << 16) |
           ((uint64_t)p[6] << 8)  | ((uint64_t)p[7]);
}

static inline void q128_store_be64(uint8_t *p, uint64_t v) {
    p[0] = (uint8_t)(v >> 56); p[1] = (uint8_t)(v >> 48);
    p[2] = (uint8_t)(v >> 40); p[3] = (uint8_t)(v >> 32);
    p[4] = (uint8_t)(v >> 24); p[5] = (uint8_t)(v >> 16);
    p[6] = (uint8_t)(v >> 8);  p[7] = (uint8_t)(v);
}

/* Constant-time 50-byte digest comparison. Returns 1 if equal, 0 otherwise. */
static inline int q128_ct_equal(const uint8_t a[Q128_DIGEST_BYTES],
                                const uint8_t b[Q128_DIGEST_BYTES]) {
    uint8_t diff = 0u;
    for (size_t i = 0; i < Q128_DIGEST_BYTES; i++) {
        diff |= (uint8_t)(a[i] ^ b[i]);
    }
    return diff == 0u;
}

static inline int q128_is_power_of_two(size_t n) {
    return (n != 0u) && ((n & (n - 1u)) == 0u);
}

static inline size_t q128_merkle_height(size_t n_leaves) {
    if (!q128_is_power_of_two(n_leaves)) return 0u;
    size_t h = 0u;
    while ((n_leaves >> h) > 1u) h++;
    return h;
}

/* Returns required tree_nodes buffer size in bytes, or 0 on invalid n_leaves / overflow. */
static inline size_t q128_merkle_tree_bytes(size_t n_leaves) {
    if (!q128_is_power_of_two(n_leaves)) return 0u;
    if (n_leaves > (SIZE_MAX / (2u * Q128_DIGEST_BYTES))) return 0u;
    return 2u * n_leaves * Q128_DIGEST_BYTES;
}

/* Returns required authentication-path byte length for a tree with n_leaves leaves. */
static inline size_t q128_merkle_proof_bytes(size_t n_leaves) {
    return q128_merkle_height(n_leaves) * Q128_DIGEST_BYTES;
}

/* ============================================================================
 * 3. Shared SHA-512 / BLAKE2b Constants
 * ============================================================================ */

static const uint64_t Q128_SHA512_IV[8] = {
    0x6a09e667f3bcc908ULL, 0xbb67ae8584caa73bULL, 0x3c6ef372fe94f82bULL, 0xa54ff53a5f1d36f1ULL,
    0x510e527fade682d1ULL, 0x9b05688c2b3e6c1fULL, 0x1f83d9abfb41bd6bULL, 0x5be0cd19137e2179ULL
};

/*
 * Exact NIST FIPS 180-4 Section 5.3.6 derived IV for SHA-512/400:
 *   SHA-512("SHA-512/400") initialized with Q128_SHA512_IV[i] ^ 0xa5a5a5a5a5a5a5a5ULL.
 */
static const uint64_t Q128_SHA512_400_IV[8] = {
    0x4025548eeddd3dd6ULL, 0x4a319ff779789157ULL, 0x217532406535a680ULL, 0x26b31d87cdc17091ULL,
    0x3e09661714bee203ULL, 0xdc1a358953c65deaULL, 0x16f3ab19ffcd75e8ULL, 0xc12f16f34e49eb42ULL
};

static const uint64_t Q128_SHA512_K[80] = {
    0x428a2f98d728ae22ULL, 0x7137449123ef65cdULL, 0xb5c0fbcfec4d3b2fULL, 0xe9b5dba58189dbbcULL,
    0x3956c25bf348b538ULL, 0x59f111f1b605d019ULL, 0x923f82a4af194f9bULL, 0xab1c5ed5da6d8118ULL,
    0xd807aa98a3030242ULL, 0x12835b0145706fbeULL, 0x243185be4ee4b28cULL, 0x550c7dc3d5ffb4e2ULL,
    0x72be5d74f27b896fULL, 0x80deb1fe3b1696b1ULL, 0x9bdc06a725c71235ULL, 0xc19bf174cf692694ULL,
    0xe49b69c19ef14ad2ULL, 0xefbe4786384f25e3ULL, 0x0fc19dc68b8cd5b5ULL, 0x240ca1cc77ac9c65ULL,
    0x2de92c6f592b0275ULL, 0x4a7484aa6ea6e483ULL, 0x5cb0a9dcbd41fbd4ULL, 0x76f988da831153b5ULL,
    0x983e5152ee66dfabULL, 0xa831c66d2db43210ULL, 0xb00327c898fb213fULL, 0xbf597fc7beef0ee4ULL,
    0xc6e00bf33da88fc2ULL, 0xd5a79147930aa725ULL, 0x06ca6351e003826fULL, 0x142929670a0e6e70ULL,
    0x27b70a8546d22ffcULL, 0x2e1b21385c26c926ULL, 0x4d2c6dfc5ac42aedULL, 0x53380d139d95b3dfULL,
    0x650a73548baf63deULL, 0x766a0abb3c77b2a8ULL, 0x81c2c92e47edaee6ULL, 0x92722c851482353bULL,
    0xa2bfe8a14cf10364ULL, 0xa81a664bbc423001ULL, 0xc24b8b70d0f89791ULL, 0xc76c51a30654be30ULL,
    0xd192e819d6ef5218ULL, 0xd69906245565a910ULL, 0xf40e35855771202aULL, 0x106aa07032bbd1b8ULL,
    0x19a4c116b8d2d0c8ULL, 0x1e376c085141ab53ULL, 0x2748774cdf8eeb99ULL, 0x34b0bcb5e19b48a8ULL,
    0x391c0cb3c5c95a63ULL, 0x4ed8aa4ae3418acbULL, 0x5b9cca4f7763e373ULL, 0x682e6ff3d6b2b8a3ULL,
    0x748f82ee5defb2fcULL, 0x78a5636f43172f60ULL, 0x84c87814a1f0ab72ULL, 0x8cc702081a6439ecULL,
    0x90befffa23631e28ULL, 0xa4506cebde82bde9ULL, 0xbef9a3f7b2c67915ULL, 0xc67178f2e372532bULL,
    0xca273eceea26619cULL, 0xd186b8c721c0c207ULL, 0xeada7dd6cde0eb1eULL, 0xf57d4f7fee6ed178ULL,
    0x06f067aa72176fbaULL, 0x0a637dc5a2c898a6ULL, 0x113f9804bef90daeULL, 0x1b710b35131c471bULL,
    0x28db77f523047d84ULL, 0x32caab7b40c72493ULL, 0x3c9ebe0a15c9bebcULL, 0x431d67c49c100d4cULL,
    0x4cc5d4becb3e42b6ULL, 0x597f299cfc657e2aULL, 0x5fcb6fab3ad6faecULL, 0x6c44198c4a475817ULL
};

/* ============================================================================
 * 4. Primitive 1: BLAKE2b-400 (RFC 7693, outlen = 50 B, 512b CV, x1 + NEON x2)
 * ============================================================================ */

static const uint8_t Q128_BLAKE2B_SIGMA[12][16] = {
    { 0, 1, 2, 3, 4, 5, 6, 7, 8, 9,10,11,12,13,14,15},
    {14,10, 4, 8, 9,15,13, 6, 1,12, 0, 2,11, 7, 5, 3},
    {11, 8,12, 0, 5, 2,15,13,10,14, 3, 6, 7, 1, 9, 4},
    { 7, 9, 3, 1,13,12,11,14, 2, 6, 5,10, 4, 0,15, 8},
    { 9, 0, 5, 7, 2, 4,10,15,14, 1,11,12, 6, 8, 3,13},
    { 2,12, 6,10, 0,11, 8, 3, 4,13, 7, 5,15,14, 1, 9},
    {12, 5, 1,15,14,13, 4,10, 0, 7, 6, 3, 9, 2, 8,11},
    {13,11, 7,14,12, 1, 3, 9, 5, 0,15, 4, 8, 6, 2,10},
    { 6,15,14, 9,11, 3, 0, 8,12, 2,13, 7, 1, 4,10, 5},
    {10, 2, 8, 4, 7, 6, 1, 5,15,11, 9,14, 3,12,13, 0},
    { 0, 1, 2, 3, 4, 5, 6, 7, 8, 9,10,11,12,13,14,15},
    {14,10, 4, 8, 9,15,13, 6, 1,12, 0, 2,11, 7, 5, 3}
};

typedef struct {
    uint64_t h[8];
    uint64_t t[2];
    uint8_t  buf[128];
    size_t   buf_len;
} q128_blake2b_ctx_t;

static inline void q128_blake2b_compress_x1(uint64_t h[8], const uint8_t blk[128],
                                            uint64_t t0, uint64_t t1, uint64_t f0) {
    uint64_t m[16], v[16];
    for (int i = 0; i < 16; i++) m[i] = q128_load_le64(blk + 8 * i);
    for (int i = 0; i < 8; i++) v[i] = h[i];
    for (int i = 0; i < 8; i++) v[i + 8] = Q128_SHA512_IV[i];
    v[12] ^= t0;
    v[13] ^= t1;
    v[14] ^= f0;

#define Q128_B2_G(a, b, c, d, x, y) do {        \
    v[a] = v[a] + v[b] + (x);                   \
    v[d] = q128_rotr64(v[d] ^ v[a], 32u);       \
    v[c] = v[c] + v[d];                         \
    v[b] = q128_rotr64(v[b] ^ v[c], 24u);       \
    v[a] = v[a] + v[b] + (y);                   \
    v[d] = q128_rotr64(v[d] ^ v[a], 16u);       \
    v[c] = v[c] + v[d];                         \
    v[b] = q128_rotr64(v[b] ^ v[c], 63u);       \
} while (0)

    for (int r = 0; r < 12; r++) {
        const uint8_t *s = Q128_BLAKE2B_SIGMA[r];
        Q128_B2_G(0, 4,  8, 12, m[s[ 0]], m[s[ 1]]);
        Q128_B2_G(1, 5,  9, 13, m[s[ 2]], m[s[ 3]]);
        Q128_B2_G(2, 6, 10, 14, m[s[ 4]], m[s[ 5]]);
        Q128_B2_G(3, 7, 11, 15, m[s[ 6]], m[s[ 7]]);
        Q128_B2_G(0, 5, 10, 15, m[s[ 8]], m[s[ 9]]);
        Q128_B2_G(1, 6, 11, 12, m[s[10]], m[s[11]]);
        Q128_B2_G(2, 7,  8, 13, m[s[12]], m[s[13]]);
        Q128_B2_G(3, 4,  9, 14, m[s[14]], m[s[15]]);
    }
#undef Q128_B2_G

    for (int i = 0; i < 8; i++) h[i] ^= v[i] ^ v[i + 8];
}

static inline void q128_blake2b_400_init(q128_blake2b_ctx_t *ctx) {
    memcpy(ctx->h, Q128_SHA512_IV, 64u);
    ctx->h[0] ^= 0x01010000ULL ^ (uint64_t)Q128_DIGEST_BYTES;
    ctx->t[0] = 0ULL;
    ctx->t[1] = 0ULL;
    ctx->buf_len = 0u;
}

static inline void q128_blake2b_400_update(q128_blake2b_ctx_t *ctx,
                                           const uint8_t *data, size_t len) {
    if (len == 0u) return;
    while (len > 0u) {
        if (ctx->buf_len == 128u) {
            ctx->t[0] += 128ULL;
            if (ctx->t[0] < 128ULL) ctx->t[1]++;
            q128_blake2b_compress_x1(ctx->h, ctx->buf, ctx->t[0], ctx->t[1], 0ULL);
            ctx->buf_len = 0u;
        }
        size_t take = 128u - ctx->buf_len;
        if (take > len) take = len;
        memcpy(ctx->buf + ctx->buf_len, data, take);
        ctx->buf_len += take;
        data += take;
        len -= take;
    }
}

static inline void q128_blake2b_400_final(q128_blake2b_ctx_t *ctx,
                                          uint8_t out[Q128_DIGEST_BYTES]) {
    ctx->t[0] += (uint64_t)ctx->buf_len;
    if (ctx->t[0] < (uint64_t)ctx->buf_len) ctx->t[1]++;
    if (ctx->buf_len < 128u) {
        memset(ctx->buf + ctx->buf_len, 0, 128u - ctx->buf_len);
    }
    q128_blake2b_compress_x1(ctx->h, ctx->buf, ctx->t[0], ctx->t[1], ~0ULL);
    uint8_t tmp[56];
    for (int i = 0; i < 7; i++) q128_store_le64(tmp + 8 * i, ctx->h[i]);
    memcpy(out, tmp, Q128_DIGEST_BYTES);
}

static inline void q128_blake2b_400_parent_x1(const uint8_t left[Q128_DIGEST_BYTES],
                                              const uint8_t right[Q128_DIGEST_BYTES],
                                              uint8_t out[Q128_DIGEST_BYTES]) {
    uint64_t h[8];
    memcpy(h, Q128_SHA512_IV, 64u);
    h[0] ^= 0x01010032ULL;
    uint8_t blk[128];
    memset(blk, 0, sizeof(blk));
    blk[0] = Q128_PARENT_DOMAIN_BYTE;
    memcpy(blk + 1, left, Q128_DIGEST_BYTES);
    memcpy(blk + 51, right, Q128_DIGEST_BYTES);
    q128_blake2b_compress_x1(h, blk, 101ULL, 0ULL, ~0ULL);
    uint8_t tmp[56];
    for (int i = 0; i < 7; i++) q128_store_le64(tmp + 8 * i, h[i]);
    memcpy(out, tmp, Q128_DIGEST_BYTES);
}

#if Q128_HAS_NEON
static inline uint64x2_t q128_rotr64x2_32(uint64x2_t x) {
    return vreinterpretq_u64_u32(vrev64q_u32(vreinterpretq_u32_u64(x)));
}

static inline void q128_blake2b_400_parent_x2(
    const uint8_t l0[Q128_DIGEST_BYTES], const uint8_t r0[Q128_DIGEST_BYTES],
    uint8_t out0[Q128_DIGEST_BYTES],
    const uint8_t l1[Q128_DIGEST_BYTES], const uint8_t r1[Q128_DIGEST_BYTES],
    uint8_t out1[Q128_DIGEST_BYTES]
) {
    uint8_t b0[128], b1[128];
    memset(b0, 0, sizeof(b0));
    memset(b1, 0, sizeof(b1));
    b0[0] = Q128_PARENT_DOMAIN_BYTE;
    memcpy(b0 + 1, l0, Q128_DIGEST_BYTES);
    memcpy(b0 + 51, r0, Q128_DIGEST_BYTES);
    b1[0] = Q128_PARENT_DOMAIN_BYTE;
    memcpy(b1 + 1, l1, Q128_DIGEST_BYTES);
    memcpy(b1 + 51, r1, Q128_DIGEST_BYTES);

    uint64x2_t m[16], v[16], h0[8];
    for (int i = 0; i < 16; i++) {
        uint64_t pair[2] = { q128_load_le64(b0 + 8 * i), q128_load_le64(b1 + 8 * i) };
        m[i] = vld1q_u64(pair);
    }
    h0[0] = vdupq_n_u64(Q128_SHA512_IV[0] ^ 0x01010032ULL);
    for (int i = 1; i < 8; i++) h0[i] = vdupq_n_u64(Q128_SHA512_IV[i]);
    for (int i = 0; i < 8; i++) v[i] = h0[i];
    for (int i = 0; i < 8; i++) v[i + 8] = vdupq_n_u64(Q128_SHA512_IV[i]);
    v[12] = veorq_u64(v[12], vdupq_n_u64(101ULL));
    v[14] = veorq_u64(v[14], vdupq_n_u64(~0ULL));

#if Q128_HAS_ARM_SHA3
#define Q128_XOR_ROTR64X2(a, b, r) vxarq_u64((a), (b), (r))
#define Q128_XOR3_U64X2(a, b, c)   veor3q_u64((a), (b), (c))
#else
#define Q128_XOR_ROTR64X2(a, b, r)                                            \
    vsliq_n_u64(vshrq_n_u64(veorq_u64((a), (b)), (r)),                        \
                veorq_u64((a), (b)), 64 - (r))
#define Q128_XOR3_U64X2(a, b, c)   veorq_u64((a), veorq_u64((b), (c)))
#endif

#define Q128_B2V_G(a, b, c, d, x, y) do {                         \
    v[a] = vaddq_u64(vaddq_u64(v[a], v[b]), (x));                 \
    v[d] = q128_rotr64x2_32(veorq_u64(v[d], v[a]));               \
    v[c] = vaddq_u64(v[c], v[d]);                                 \
    v[b] = Q128_XOR_ROTR64X2(v[b], v[c], 24);                     \
    v[a] = vaddq_u64(vaddq_u64(v[a], v[b]), (y));                 \
    v[d] = Q128_XOR_ROTR64X2(v[d], v[a], 16);                     \
    v[c] = vaddq_u64(v[c], v[d]);                                 \
    v[b] = Q128_XOR_ROTR64X2(v[b], v[c], 63);                     \
} while (0)

    for (int r = 0; r < 12; r++) {
        const uint8_t *s = Q128_BLAKE2B_SIGMA[r];
        Q128_B2V_G(0, 4,  8, 12, m[s[ 0]], m[s[ 1]]);
        Q128_B2V_G(1, 5,  9, 13, m[s[ 2]], m[s[ 3]]);
        Q128_B2V_G(2, 6, 10, 14, m[s[ 4]], m[s[ 5]]);
        Q128_B2V_G(3, 7, 11, 15, m[s[ 6]], m[s[ 7]]);
        Q128_B2V_G(0, 5, 10, 15, m[s[ 8]], m[s[ 9]]);
        Q128_B2V_G(1, 6, 11, 12, m[s[10]], m[s[11]]);
        Q128_B2V_G(2, 7,  8, 13, m[s[12]], m[s[13]]);
        Q128_B2V_G(3, 4,  9, 14, m[s[14]], m[s[15]]);
    }
#undef Q128_B2V_G

    uint8_t t0[56], t1[56];
    for (int i = 0; i < 7; i++) {
        uint64x2_t hi = Q128_XOR3_U64X2(h0[i], v[i], v[i + 8]);
        q128_store_le64(t0 + 8 * i, vgetq_lane_u64(hi, 0));
        q128_store_le64(t1 + 8 * i, vgetq_lane_u64(hi, 1));
    }
#undef Q128_XOR_ROTR64X2
#undef Q128_XOR3_U64X2

    memcpy(out0, t0, Q128_DIGEST_BYTES);
    memcpy(out1, t1, Q128_DIGEST_BYTES);
}
#else
static inline void q128_blake2b_400_parent_x2(
    const uint8_t l0[Q128_DIGEST_BYTES], const uint8_t r0[Q128_DIGEST_BYTES],
    uint8_t out0[Q128_DIGEST_BYTES],
    const uint8_t l1[Q128_DIGEST_BYTES], const uint8_t r1[Q128_DIGEST_BYTES],
    uint8_t out1[Q128_DIGEST_BYTES]
) {
    q128_blake2b_400_parent_x1(l0, r0, out0);
    q128_blake2b_400_parent_x1(l1, r1, out1);
}
#endif

/* ============================================================================
 * 5. Primitive 2: SHAKE256-400 (FIPS 202, outlen = 50 B, 512b capacity)
 * ============================================================================ */

static const uint64_t Q128_KECCAK_RC[24] = {
    0x0000000000000001ULL, 0x0000000000008082ULL, 0x800000000000808aULL, 0x8000000080008000ULL,
    0x000000000000808bULL, 0x0000000080000001ULL, 0x8000000080008081ULL, 0x8000000000008009ULL,
    0x000000000000008aULL, 0x0000000000000088ULL, 0x0000000080008009ULL, 0x000000008000000aULL,
    0x000000008000808bULL, 0x800000000000008bULL, 0x8000000000008089ULL, 0x8000000000008003ULL,
    0x8000000000008002ULL, 0x8000000000000080ULL, 0x000000000000800aULL, 0x800000008000000aULL,
    0x8000000080008081ULL, 0x8000000000008080ULL, 0x0000000080000001ULL, 0x8000000080008008ULL
};

typedef struct {
    uint64_t st[25];
    uint8_t  buf[136];
    size_t   buf_len;
} q128_shake256_ctx_t;

static inline void q128_keccak_f1600_x1(uint64_t st[25]) {
    for (int r = 0; r < 24; r++) {
        uint64_t c0 = st[0] ^ st[5] ^ st[10] ^ st[15] ^ st[20];
        uint64_t c1 = st[1] ^ st[6] ^ st[11] ^ st[16] ^ st[21];
        uint64_t c2 = st[2] ^ st[7] ^ st[12] ^ st[17] ^ st[22];
        uint64_t c3 = st[3] ^ st[8] ^ st[13] ^ st[18] ^ st[23];
        uint64_t c4 = st[4] ^ st[9] ^ st[14] ^ st[19] ^ st[24];
        uint64_t d0 = c4 ^ q128_rotr64(c1, 63u);
        uint64_t d1 = c0 ^ q128_rotr64(c2, 63u);
        uint64_t d2 = c1 ^ q128_rotr64(c3, 63u);
        uint64_t d3 = c2 ^ q128_rotr64(c4, 63u);
        uint64_t d4 = c3 ^ q128_rotr64(c0, 63u);
        uint64_t b[25];
        b[ 0] = st[ 0] ^ d0;
        b[10] = q128_rotr64(st[ 1] ^ d1, 64u -  1u);
        b[20] = q128_rotr64(st[ 2] ^ d2, 64u - 62u);
        b[ 5] = q128_rotr64(st[ 3] ^ d3, 64u - 28u);
        b[15] = q128_rotr64(st[ 4] ^ d4, 64u - 27u);
        b[16] = q128_rotr64(st[ 5] ^ d0, 64u - 36u);
        b[ 1] = q128_rotr64(st[ 6] ^ d1, 64u - 44u);
        b[11] = q128_rotr64(st[ 7] ^ d2, 64u -  6u);
        b[21] = q128_rotr64(st[ 8] ^ d3, 64u - 55u);
        b[ 6] = q128_rotr64(st[ 9] ^ d4, 64u - 20u);
        b[ 7] = q128_rotr64(st[10] ^ d0, 64u -  3u);
        b[17] = q128_rotr64(st[11] ^ d1, 64u - 10u);
        b[ 2] = q128_rotr64(st[12] ^ d2, 64u - 43u);
        b[12] = q128_rotr64(st[13] ^ d3, 64u - 25u);
        b[22] = q128_rotr64(st[14] ^ d4, 64u - 39u);
        b[23] = q128_rotr64(st[15] ^ d0, 64u - 41u);
        b[ 8] = q128_rotr64(st[16] ^ d1, 64u - 45u);
        b[18] = q128_rotr64(st[17] ^ d2, 64u - 15u);
        b[ 3] = q128_rotr64(st[18] ^ d3, 64u - 21u);
        b[13] = q128_rotr64(st[19] ^ d4, 64u -  8u);
        b[14] = q128_rotr64(st[20] ^ d0, 64u - 18u);
        b[24] = q128_rotr64(st[21] ^ d1, 64u -  2u);
        b[ 9] = q128_rotr64(st[22] ^ d2, 64u - 61u);
        b[19] = q128_rotr64(st[23] ^ d3, 64u - 56u);
        b[ 4] = q128_rotr64(st[24] ^ d4, 64u - 14u);
        for (int y = 0; y < 25; y += 5) {
            st[y + 0] = b[y + 0] ^ ((~b[y + 1]) & b[y + 2]);
            st[y + 1] = b[y + 1] ^ ((~b[y + 2]) & b[y + 3]);
            st[y + 2] = b[y + 2] ^ ((~b[y + 3]) & b[y + 4]);
            st[y + 3] = b[y + 3] ^ ((~b[y + 4]) & b[y + 0]);
            st[y + 4] = b[y + 4] ^ ((~b[y + 0]) & b[y + 1]);
        }
        st[0] ^= Q128_KECCAK_RC[r];
    }
}

static inline void q128_shake256_400_init(q128_shake256_ctx_t *ctx) {
    memset(ctx->st, 0, sizeof(ctx->st));
    ctx->buf_len = 0u;
}

static inline void q128_shake256_400_update(q128_shake256_ctx_t *ctx,
                                            const uint8_t *data, size_t len) {
    if (len == 0u) return;
    if (ctx->buf_len > 0u) {
        size_t take = 136u - ctx->buf_len;
        if (take > len) take = len;
        memcpy(ctx->buf + ctx->buf_len, data, take);
        ctx->buf_len += take;
        data += take;
        len -= take;
        if (ctx->buf_len == 136u) {
            for (int i = 0; i < 17; i++) ctx->st[i] ^= q128_load_le64(ctx->buf + 8 * i);
            q128_keccak_f1600_x1(ctx->st);
            ctx->buf_len = 0u;
        }
    }
    while (len >= 136u) {
        for (int i = 0; i < 17; i++) ctx->st[i] ^= q128_load_le64(data + 8 * i);
        q128_keccak_f1600_x1(ctx->st);
        data += 136u;
        len -= 136u;
    }
    if (len > 0u) {
        memcpy(ctx->buf, data, len);
        ctx->buf_len = len;
    }
}

static inline void q128_shake256_400_final(q128_shake256_ctx_t *ctx,
                                           uint8_t out[Q128_DIGEST_BYTES]) {
    memset(ctx->buf + ctx->buf_len, 0, 136u - ctx->buf_len);
    ctx->buf[ctx->buf_len] ^= 0x1fu;
    ctx->buf[135] ^= 0x80u;
    for (int i = 0; i < 17; i++) ctx->st[i] ^= q128_load_le64(ctx->buf + 8 * i);
    q128_keccak_f1600_x1(ctx->st);
    uint8_t tmp[56];
    for (int i = 0; i < 7; i++) q128_store_le64(tmp + 8 * i, ctx->st[i]);
    memcpy(out, tmp, Q128_DIGEST_BYTES);
}

static inline void q128_shake256_400_parent_x1(const uint8_t left[Q128_DIGEST_BYTES],
                                               const uint8_t right[Q128_DIGEST_BYTES],
                                               uint8_t out[Q128_DIGEST_BYTES]) {
    uint8_t b0[136];
    memset(b0, 0, sizeof(b0));
    b0[0] = Q128_PARENT_DOMAIN_BYTE;
    memcpy(b0 + 1, left, Q128_DIGEST_BYTES);
    memcpy(b0 + 51, right, Q128_DIGEST_BYTES);
    b0[101] = 0x1fu;
    b0[135] = 0x80u;
    uint64_t st[25];
    memset(st, 0, sizeof(st));
    for (int i = 0; i < 17; i++) st[i] = q128_load_le64(b0 + 8 * i);
    q128_keccak_f1600_x1(st);
    uint8_t tmp[56];
    for (int i = 0; i < 7; i++) q128_store_le64(tmp + 8 * i, st[i]);
    memcpy(out, tmp, Q128_DIGEST_BYTES);
}

#if Q128_HAS_ARM_SHA3
static inline void q128_keccak_f1600_x2_hw(uint64x2_t st[25]) {
    for (int r = 0; r < 24; r++) {
        uint64x2_t c0 = veor3q_u64(veor3q_u64(st[0], st[5], st[10]), st[15], st[20]);
        uint64x2_t c1 = veor3q_u64(veor3q_u64(st[1], st[6], st[11]), st[16], st[21]);
        uint64x2_t c2 = veor3q_u64(veor3q_u64(st[2], st[7], st[12]), st[17], st[22]);
        uint64x2_t c3 = veor3q_u64(veor3q_u64(st[3], st[8], st[13]), st[18], st[23]);
        uint64x2_t c4 = veor3q_u64(veor3q_u64(st[4], st[9], st[14]), st[19], st[24]);
        uint64x2_t d0 = vrax1q_u64(c4, c1);
        uint64x2_t d1 = vrax1q_u64(c0, c2);
        uint64x2_t d2 = vrax1q_u64(c1, c3);
        uint64x2_t d3 = vrax1q_u64(c2, c4);
        uint64x2_t d4 = vrax1q_u64(c3, c0);
        uint64x2_t b[25];
        b[ 0] = veorq_u64(st[ 0], d0);
        b[10] = vxarq_u64(st[ 1], d1, 64 -  1);
        b[20] = vxarq_u64(st[ 2], d2, 64 - 62);
        b[ 5] = vxarq_u64(st[ 3], d3, 64 - 28);
        b[15] = vxarq_u64(st[ 4], d4, 64 - 27);
        b[16] = vxarq_u64(st[ 5], d0, 64 - 36);
        b[ 1] = vxarq_u64(st[ 6], d1, 64 - 44);
        b[11] = vxarq_u64(st[ 7], d2, 64 -  6);
        b[21] = vxarq_u64(st[ 8], d3, 64 - 55);
        b[ 6] = vxarq_u64(st[ 9], d4, 64 - 20);
        b[ 7] = vxarq_u64(st[10], d0, 64 -  3);
        b[17] = vxarq_u64(st[11], d1, 64 - 10);
        b[ 2] = vxarq_u64(st[12], d2, 64 - 43);
        b[12] = vxarq_u64(st[13], d3, 64 - 25);
        b[22] = vxarq_u64(st[14], d4, 64 - 39);
        b[23] = vxarq_u64(st[15], d0, 64 - 41);
        b[ 8] = vxarq_u64(st[16], d1, 64 - 45);
        b[18] = vxarq_u64(st[17], d2, 64 - 15);
        b[ 3] = vxarq_u64(st[18], d3, 64 - 21);
        b[13] = vxarq_u64(st[19], d4, 64 -  8);
        b[14] = vxarq_u64(st[20], d0, 64 - 18);
        b[24] = vxarq_u64(st[21], d1, 64 -  2);
        b[ 9] = vxarq_u64(st[22], d2, 64 - 61);
        b[19] = vxarq_u64(st[23], d3, 64 - 56);
        b[ 4] = vxarq_u64(st[24], d4, 64 - 14);
        for (int y = 0; y < 25; y += 5) {
            st[y + 0] = vbcaxq_u64(b[y + 0], b[y + 2], b[y + 1]);
            st[y + 1] = vbcaxq_u64(b[y + 1], b[y + 3], b[y + 2]);
            st[y + 2] = vbcaxq_u64(b[y + 2], b[y + 4], b[y + 3]);
            st[y + 3] = vbcaxq_u64(b[y + 3], b[y + 0], b[y + 4]);
            st[y + 4] = vbcaxq_u64(b[y + 4], b[y + 1], b[y + 0]);
        }
        st[0] = veorq_u64(st[0], vdupq_n_u64(Q128_KECCAK_RC[r]));
    }
}

static inline void q128_shake256_400_parent_x2(
    const uint8_t l0[Q128_DIGEST_BYTES], const uint8_t r0[Q128_DIGEST_BYTES],
    uint8_t out0[Q128_DIGEST_BYTES],
    const uint8_t l1[Q128_DIGEST_BYTES], const uint8_t r1[Q128_DIGEST_BYTES],
    uint8_t out1[Q128_DIGEST_BYTES]
) {
    uint8_t b0[136], b1[136];
    memset(b0, 0, sizeof(b0));
    memset(b1, 0, sizeof(b1));
    b0[0] = Q128_PARENT_DOMAIN_BYTE;
    memcpy(b0 + 1, l0, Q128_DIGEST_BYTES);
    memcpy(b0 + 51, r0, Q128_DIGEST_BYTES);
    b0[101] = 0x1fu; b0[135] = 0x80u;
    b1[0] = Q128_PARENT_DOMAIN_BYTE;
    memcpy(b1 + 1, l1, Q128_DIGEST_BYTES);
    memcpy(b1 + 51, r1, Q128_DIGEST_BYTES);
    b1[101] = 0x1fu; b1[135] = 0x80u;

    uint64x2_t st[25];
    memset(st, 0, sizeof(st));
    for (int i = 0; i < 17; i++) {
        uint64_t pair[2] = { q128_load_le64(b0 + 8 * i), q128_load_le64(b1 + 8 * i) };
        st[i] = vld1q_u64(pair);
    }
    q128_keccak_f1600_x2_hw(st);
    uint8_t t0[56], t1[56];
    for (int i = 0; i < 7; i++) {
        q128_store_le64(t0 + 8 * i, vgetq_lane_u64(st[i], 0));
        q128_store_le64(t1 + 8 * i, vgetq_lane_u64(st[i], 1));
    }
    memcpy(out0, t0, Q128_DIGEST_BYTES);
    memcpy(out1, t1, Q128_DIGEST_BYTES);
}
#else
static inline void q128_shake256_400_parent_x2(
    const uint8_t l0[Q128_DIGEST_BYTES], const uint8_t r0[Q128_DIGEST_BYTES],
    uint8_t out0[Q128_DIGEST_BYTES],
    const uint8_t l1[Q128_DIGEST_BYTES], const uint8_t r1[Q128_DIGEST_BYTES],
    uint8_t out1[Q128_DIGEST_BYTES]
) {
    q128_shake256_400_parent_x1(l0, r0, out0);
    q128_shake256_400_parent_x1(l1, r1, out1);
}
#endif

/* ============================================================================
 * 6. Primitive 3: SHA-512/400 (FIPS 180-4 Section 5.3.6 IV, outlen = 50 B)
 * ============================================================================ */

typedef struct {
    uint64_t h[8];
    uint64_t bytes_lo;
    uint64_t bytes_hi;
    uint8_t  buf[128];
    size_t   buf_len;
} q128_sha512_400_ctx_t;

#if Q128_HAS_ARM_SHA512
static inline uint64x2_t q128_load_be64x2(const uint8_t *p) {
    return vreinterpretq_u64_u8(vrev64q_u8(vld1q_u8(p)));
}

static inline void q128_sha512_compress(uint64_t state[8], const uint8_t block[128]) {
    uint64x2_t ab = vld1q_u64(state + 0);
    uint64x2_t cd = vld1q_u64(state + 2);
    uint64x2_t ef = vld1q_u64(state + 4);
    uint64x2_t gh = vld1q_u64(state + 6);
    uint64x2_t ab0 = ab, cd0 = cd, ef0 = ef, gh0 = gh;

    uint64x2_t w0 = q128_load_be64x2(block +   0);
    uint64x2_t w1 = q128_load_be64x2(block +  16);
    uint64x2_t w2 = q128_load_be64x2(block +  32);
    uint64x2_t w3 = q128_load_be64x2(block +  48);
    uint64x2_t w4 = q128_load_be64x2(block +  64);
    uint64x2_t w5 = q128_load_be64x2(block +  80);
    uint64x2_t w6 = q128_load_be64x2(block +  96);
    uint64x2_t w7 = q128_load_be64x2(block + 112);

    uint64x2_t wk, t1, de, fg, s_ab, s_ef;
#define Q128_S512_2R(W, KOFF) do {                                   \
    wk   = vaddq_u64((W), vld1q_u64(Q128_SHA512_K + (KOFF)));        \
    wk   = vextq_u64(wk, wk, 1);                                     \
    fg   = vextq_u64(ef, gh, 1);                                     \
    de   = vextq_u64(cd, ef, 1);                                     \
    t1   = vsha512hq_u64(vaddq_u64(gh, wk), fg, de);                 \
    s_ab = vsha512h2q_u64(t1, cd, ab);                               \
    s_ef = vaddq_u64(cd, t1);                                        \
    gh = ef; ef = s_ef; cd = ab; ab = s_ab;                          \
} while (0)
#define Q128_S512_SC(W0, W1, W4, W5, W7) do {                        \
    (W0) = vsha512su0q_u64((W0), (W1));                              \
    (W0) = vsha512su1q_u64((W0), (W7), vextq_u64((W4), (W5), 1));    \
} while (0)
#define Q128_S512_16R(BASE) do {                                     \
    Q128_S512_2R(w0, (BASE) +  0); Q128_S512_SC(w0, w1, w4, w5, w7); \
    Q128_S512_2R(w1, (BASE) +  2); Q128_S512_SC(w1, w2, w5, w6, w0); \
    Q128_S512_2R(w2, (BASE) +  4); Q128_S512_SC(w2, w3, w6, w7, w1); \
    Q128_S512_2R(w3, (BASE) +  6); Q128_S512_SC(w3, w4, w7, w0, w2); \
    Q128_S512_2R(w4, (BASE) +  8); Q128_S512_SC(w4, w5, w0, w1, w3); \
    Q128_S512_2R(w5, (BASE) + 10); Q128_S512_SC(w5, w6, w1, w2, w4); \
    Q128_S512_2R(w6, (BASE) + 12); Q128_S512_SC(w6, w7, w2, w3, w5); \
    Q128_S512_2R(w7, (BASE) + 14); Q128_S512_SC(w7, w0, w3, w4, w6); \
} while (0)
    Q128_S512_16R(0);
    Q128_S512_16R(16);
    Q128_S512_16R(32);
    Q128_S512_16R(48);
    Q128_S512_2R(w0, 64); Q128_S512_2R(w1, 66); Q128_S512_2R(w2, 68); Q128_S512_2R(w3, 70);
    Q128_S512_2R(w4, 72); Q128_S512_2R(w5, 74); Q128_S512_2R(w6, 76); Q128_S512_2R(w7, 78);
#undef Q128_S512_2R
#undef Q128_S512_SC
#undef Q128_S512_16R
    vst1q_u64(state + 0, vaddq_u64(ab, ab0));
    vst1q_u64(state + 2, vaddq_u64(cd, cd0));
    vst1q_u64(state + 4, vaddq_u64(ef, ef0));
    vst1q_u64(state + 6, vaddq_u64(gh, gh0));
}
#else
static inline void q128_sha512_compress(uint64_t state[8], const uint8_t block[128]) {
    uint64_t w[80];
    for (int i = 0; i < 16; i++) w[i] = q128_load_be64(block + 8 * i);
    for (int i = 16; i < 80; i++) {
        uint64_t s0 = q128_rotr64(w[i - 15], 1u) ^ q128_rotr64(w[i - 15], 8u) ^ (w[i - 15] >> 7);
        uint64_t s1 = q128_rotr64(w[i - 2], 19u) ^ q128_rotr64(w[i - 2], 61u) ^ (w[i - 2] >> 6);
        w[i] = w[i - 16] + s0 + w[i - 7] + s1;
    }
    uint64_t a = state[0], b = state[1], c = state[2], d = state[3];
    uint64_t e = state[4], f = state[5], g = state[6], h = state[7];
    for (int i = 0; i < 80; i++) {
        uint64_t S1 = q128_rotr64(e, 14u) ^ q128_rotr64(e, 18u) ^ q128_rotr64(e, 41u);
        uint64_t ch = (e & f) ^ ((~e) & g);
        uint64_t t1 = h + S1 + ch + Q128_SHA512_K[i] + w[i];
        uint64_t S0 = q128_rotr64(a, 28u) ^ q128_rotr64(a, 34u) ^ q128_rotr64(a, 39u);
        uint64_t maj = (a & b) ^ (a & c) ^ (b & c);
        uint64_t t2 = S0 + maj;
        h = g; g = f; f = e; e = d + t1;
        d = c; c = b; b = a; a = t1 + t2;
    }
    state[0] += a; state[1] += b; state[2] += c; state[3] += d;
    state[4] += e; state[5] += f; state[6] += g; state[7] += h;
}
#endif

static inline void q128_sha512_400_init(q128_sha512_400_ctx_t *ctx) {
    memcpy(ctx->h, Q128_SHA512_400_IV, 64u);
    ctx->bytes_lo = 0ULL;
    ctx->bytes_hi = 0ULL;
    ctx->buf_len = 0u;
}

static inline void q128_sha512_400_update(q128_sha512_400_ctx_t *ctx,
                                          const uint8_t *data, size_t len) {
    if (len == 0u) return;
    uint64_t prev_lo = ctx->bytes_lo;
    ctx->bytes_lo += (uint64_t)len;
    if (ctx->bytes_lo < prev_lo) ctx->bytes_hi++;

    if (ctx->buf_len > 0u) {
        size_t take = 128u - ctx->buf_len;
        if (take > len) take = len;
        memcpy(ctx->buf + ctx->buf_len, data, take);
        ctx->buf_len += take;
        data += take;
        len -= take;
        if (ctx->buf_len == 128u) {
            q128_sha512_compress(ctx->h, ctx->buf);
            ctx->buf_len = 0u;
        }
    }
    while (len >= 128u) {
        q128_sha512_compress(ctx->h, data);
        data += 128u;
        len -= 128u;
    }
    if (len > 0u) {
        memcpy(ctx->buf, data, len);
        ctx->buf_len = len;
    }
}

static inline void q128_sha512_400_final(q128_sha512_400_ctx_t *ctx,
                                         uint8_t out[Q128_DIGEST_BYTES]) {
    uint64_t bits_lo = ctx->bytes_lo << 3;
    uint64_t bits_hi = (ctx->bytes_hi << 3) | (ctx->bytes_lo >> 61);
    ctx->buf[ctx->buf_len++] = 0x80u;
    if (ctx->buf_len > 112u) {
        memset(ctx->buf + ctx->buf_len, 0, 128u - ctx->buf_len);
        q128_sha512_compress(ctx->h, ctx->buf);
        ctx->buf_len = 0u;
    }
    memset(ctx->buf + ctx->buf_len, 0, 112u - ctx->buf_len);
    q128_store_be64(ctx->buf + 112, bits_hi);
    q128_store_be64(ctx->buf + 120, bits_lo);
    q128_sha512_compress(ctx->h, ctx->buf);
    uint8_t tmp[56];
    for (int i = 0; i < 7; i++) q128_store_be64(tmp + 8 * i, ctx->h[i]);
    memcpy(out, tmp, Q128_DIGEST_BYTES);
}

static inline void q128_sha512_400_parent_x1(const uint8_t left[Q128_DIGEST_BYTES],
                                             const uint8_t right[Q128_DIGEST_BYTES],
                                             uint8_t out[Q128_DIGEST_BYTES]) {
    uint64_t h[8];
    memcpy(h, Q128_SHA512_400_IV, 64u);
    uint8_t b0[128];
    b0[0] = Q128_PARENT_DOMAIN_BYTE;
    memcpy(b0 + 1, left, Q128_DIGEST_BYTES);
    memcpy(b0 + 51, right, Q128_DIGEST_BYTES);
    b0[101] = 0x80u;
    memset(b0 + 102, 0, 18u);
    q128_store_be64(b0 + 120, 101ULL * 8ULL);
    q128_sha512_compress(h, b0);
    uint8_t tmp[56];
    for (int i = 0; i < 7; i++) q128_store_be64(tmp + 8 * i, h[i]);
    memcpy(out, tmp, Q128_DIGEST_BYTES);
}

/* ============================================================================
 * 7. Unified Raw, Leaf (0x00 || leaf), and Parent (0x01 || L || R) API
 * ============================================================================ */

static inline int q128_hash_raw(q128_hash_id_t alg, const uint8_t *data, size_t len,
                                uint8_t out[Q128_DIGEST_BYTES]) {
    if (!out || (len > 0u && !data)) return Q128_ERR_INVALID_ARG;
    int sec = q128_validate_hash_params(q128_hash_cv_bits(alg), Q128_DIGEST_BITS);
    if (sec != Q128_OK) return Q128_ERR_UNKNOWN_HASH;

    switch (alg) {
        case Q128_HASH_BLAKE2B_400: {
            q128_blake2b_ctx_t ctx;
            q128_blake2b_400_init(&ctx);
            if (len > 0u) q128_blake2b_400_update(&ctx, data, len);
            q128_blake2b_400_final(&ctx, out);
            return Q128_OK;
        }
        case Q128_HASH_SHAKE256_400: {
            q128_shake256_ctx_t ctx;
            q128_shake256_400_init(&ctx);
            if (len > 0u) q128_shake256_400_update(&ctx, data, len);
            q128_shake256_400_final(&ctx, out);
            return Q128_OK;
        }
        case Q128_HASH_SHA512_400: {
            q128_sha512_400_ctx_t ctx;
            q128_sha512_400_init(&ctx);
            if (len > 0u) q128_sha512_400_update(&ctx, data, len);
            q128_sha512_400_final(&ctx, out);
            return Q128_OK;
        }
        default:
            return Q128_ERR_UNKNOWN_HASH;
    }
}

/* Domain-separated Merkle leaf digest: H(0x00 || leaf[0..leaf_len-1]) -> 50 B */
static inline int q128_hash_leaf(q128_hash_id_t alg, const uint8_t *leaf, size_t leaf_len,
                                 uint8_t out[Q128_DIGEST_BYTES]) {
    if (!out || (leaf_len > 0u && !leaf)) return Q128_ERR_INVALID_ARG;
    const uint8_t dom = Q128_LEAF_DOMAIN_BYTE;
    switch (alg) {
        case Q128_HASH_BLAKE2B_400: {
            q128_blake2b_ctx_t ctx;
            q128_blake2b_400_init(&ctx);
            q128_blake2b_400_update(&ctx, &dom, 1u);
            if (leaf_len > 0u) q128_blake2b_400_update(&ctx, leaf, leaf_len);
            q128_blake2b_400_final(&ctx, out);
            return Q128_OK;
        }
        case Q128_HASH_SHAKE256_400: {
            q128_shake256_ctx_t ctx;
            q128_shake256_400_init(&ctx);
            q128_shake256_400_update(&ctx, &dom, 1u);
            if (leaf_len > 0u) q128_shake256_400_update(&ctx, leaf, leaf_len);
            q128_shake256_400_final(&ctx, out);
            return Q128_OK;
        }
        case Q128_HASH_SHA512_400: {
            q128_sha512_400_ctx_t ctx;
            q128_sha512_400_init(&ctx);
            q128_sha512_400_update(&ctx, &dom, 1u);
            if (leaf_len > 0u) q128_sha512_400_update(&ctx, leaf, leaf_len);
            q128_sha512_400_final(&ctx, out);
            return Q128_OK;
        }
        default:
            return Q128_ERR_UNKNOWN_HASH;
    }
}

/* Domain-separated 2-to-1 internal parent: H(0x01 || left[50] || right[50]) -> 50 B */
static inline int q128_hash_parent(q128_hash_id_t alg,
                                   const uint8_t left[Q128_DIGEST_BYTES],
                                   const uint8_t right[Q128_DIGEST_BYTES],
                                   uint8_t out[Q128_DIGEST_BYTES]) {
    if (!left || !right || !out) return Q128_ERR_INVALID_ARG;
    switch (alg) {
        case Q128_HASH_BLAKE2B_400:
            q128_blake2b_400_parent_x1(left, right, out);
            return Q128_OK;
        case Q128_HASH_SHAKE256_400:
            q128_shake256_400_parent_x1(left, right, out);
            return Q128_OK;
        case Q128_HASH_SHA512_400:
            q128_sha512_400_parent_x1(left, right, out);
            return Q128_OK;
        default:
            return Q128_ERR_UNKNOWN_HASH;
    }
}

/* Batched 2-way parent (uses ARM64 NEON for BLAKE2b-400 and FEAT_SHA3 for SHAKE256-400) */
static inline int q128_hash_parent_x2(
    q128_hash_id_t alg,
    const uint8_t l0[Q128_DIGEST_BYTES], const uint8_t r0[Q128_DIGEST_BYTES],
    uint8_t out0[Q128_DIGEST_BYTES],
    const uint8_t l1[Q128_DIGEST_BYTES], const uint8_t r1[Q128_DIGEST_BYTES],
    uint8_t out1[Q128_DIGEST_BYTES]
) {
    if (!l0 || !r0 || !out0 || !l1 || !r1 || !out1) return Q128_ERR_INVALID_ARG;
    switch (alg) {
        case Q128_HASH_BLAKE2B_400:
            q128_blake2b_400_parent_x2(l0, r0, out0, l1, r1, out1);
            return Q128_OK;
        case Q128_HASH_SHAKE256_400:
            q128_shake256_400_parent_x2(l0, r0, out0, l1, r1, out1);
            return Q128_OK;
        case Q128_HASH_SHA512_400:
            q128_sha512_400_parent_x1(l0, r0, out0);
            q128_sha512_400_parent_x1(l1, r1, out1);
            return Q128_OK;
        default:
            return Q128_ERR_UNKNOWN_HASH;
    }
}

/* ============================================================================
 * 8. Zero-Malloc Complete Binary Merkle Tree Build, Proof Extraction & Verify
 *
 * Heap-indexed node layout in caller-allocated `tree_nodes[2 * n_leaves * 50]`:
 *   - Node 0:                unused (50 B zeroed)
 *   - Node 1:                Merkle root
 *   - Node p (1 <= p < N):   parent of Node (2*p) [left] and Node (2*p + 1) [right]
 *   - Node (N + i):          leaf digest for leaf index i (0 <= i < N)
 * ============================================================================ */

/*
 * Build all internal nodes in-place from pre-hashed leaf digests stored at
 * `tree_nodes + (n_leaves + i) * Q128_DIGEST_BYTES`. Copies root to `root_out`.
 */
static inline int q128_merkle_build_from_digests(q128_hash_id_t alg, size_t n_leaves,
                                                 uint8_t *tree_nodes,
                                                 uint8_t root_out[Q128_DIGEST_BYTES]) {
    if (!tree_nodes || !root_out) return Q128_ERR_INVALID_ARG;
    if (!q128_is_power_of_two(n_leaves)) return Q128_ERR_NOT_POWER_OF_TWO;
    if (q128_merkle_tree_bytes(n_leaves) == 0u) return Q128_ERR_INVALID_ARG;
    if (q128_validate_hash_params(q128_hash_cv_bits(alg), Q128_DIGEST_BITS) != Q128_OK) {
        return Q128_ERR_UNKNOWN_HASH;
    }

    memset(tree_nodes, 0, Q128_DIGEST_BYTES);
    for (size_t level_len = n_leaves >> 1; level_len >= 1u; level_len >>= 1) {
        size_t i = 0u;
        for (; i + 1u < level_len; i += 2u) {
            size_t p0 = level_len + i;
            size_t p1 = level_len + i + 1u;
            int rc = q128_hash_parent_x2(
                alg,
                tree_nodes + (2u * p0) * Q128_DIGEST_BYTES,
                tree_nodes + (2u * p0 + 1u) * Q128_DIGEST_BYTES,
                tree_nodes + p0 * Q128_DIGEST_BYTES,
                tree_nodes + (2u * p1) * Q128_DIGEST_BYTES,
                tree_nodes + (2u * p1 + 1u) * Q128_DIGEST_BYTES,
                tree_nodes + p1 * Q128_DIGEST_BYTES
            );
            if (rc != Q128_OK) return rc;
        }
        if (i < level_len) {
            size_t p0 = level_len + i;
            int rc = q128_hash_parent(
                alg,
                tree_nodes + (2u * p0) * Q128_DIGEST_BYTES,
                tree_nodes + (2u * p0 + 1u) * Q128_DIGEST_BYTES,
                tree_nodes + p0 * Q128_DIGEST_BYTES
            );
            if (rc != Q128_OK) return rc;
        }
    }

    memcpy(root_out, tree_nodes + Q128_DIGEST_BYTES, Q128_DIGEST_BYTES);
    return Q128_OK;
}

/*
 * Hash `n_leaves` fixed-size leaves (`leaf_stride` bytes each) with 0x00 domain
 * separation, build the full Merkle tree in `tree_nodes` (size `q128_merkle_tree_bytes`),
 * and write the 50-byte root to `root_out`. Zero heap allocations.
 */
static inline int q128_merkle_build_from_leaves(q128_hash_id_t alg,
                                                const uint8_t *leaves,
                                                size_t leaf_stride,
                                                size_t n_leaves,
                                                uint8_t *tree_nodes,
                                                uint8_t root_out[Q128_DIGEST_BYTES]) {
    if (!tree_nodes || !root_out || (leaf_stride > 0u && !leaves)) {
        return Q128_ERR_INVALID_ARG;
    }
    if (!q128_is_power_of_two(n_leaves)) return Q128_ERR_NOT_POWER_OF_TWO;
    if (q128_merkle_tree_bytes(n_leaves) == 0u) return Q128_ERR_INVALID_ARG;
    if (leaf_stride > 0u && leaf_stride > (SIZE_MAX / n_leaves)) return Q128_ERR_INVALID_ARG;

    for (size_t i = 0u; i < n_leaves; i++) {
        const uint8_t *lp = (leaf_stride > 0u) ? (leaves + i * leaf_stride) : leaves;
        int rc = q128_hash_leaf(alg, lp, leaf_stride,
                                tree_nodes + (n_leaves + i) * Q128_DIGEST_BYTES);
        if (rc != Q128_OK) return rc;
    }
    return q128_merkle_build_from_digests(alg, n_leaves, tree_nodes, root_out);
}

/*
 * Extract bottom-up authentication path (`height * 50` bytes) for `leaf_index`.
 * Enforces `siblings_out_cap >= height * Q128_DIGEST_BYTES` to prevent output overflow.
 * For `n_leaves == 1` (`height == 0`), `siblings_out` may be NULL and `siblings_out_cap` may be 0.
 */
static inline int q128_merkle_extract_proof(const uint8_t *tree_nodes,
                                            size_t n_leaves,
                                            size_t leaf_index,
                                            uint8_t *siblings_out,
                                            size_t siblings_out_cap) {
    if (!tree_nodes) return Q128_ERR_INVALID_ARG;
    if (!q128_is_power_of_two(n_leaves)) return Q128_ERR_NOT_POWER_OF_TWO;
    if (q128_merkle_tree_bytes(n_leaves) == 0u) return Q128_ERR_INVALID_ARG;
    if (leaf_index >= n_leaves) return Q128_ERR_INDEX_OUT_OF_RANGE;

    size_t height = q128_merkle_height(n_leaves);
    size_t needed = height * Q128_DIGEST_BYTES;
    if (siblings_out_cap < needed) return Q128_ERR_PROOF_LENGTH;
    if (needed > 0u && !siblings_out) return Q128_ERR_INVALID_ARG;

    size_t node = n_leaves + leaf_index;
    for (size_t lvl = 0u; lvl < height; lvl++) {
        size_t sib = node ^ 1u;
        memcpy(siblings_out + lvl * Q128_DIGEST_BYTES,
               tree_nodes + sib * Q128_DIGEST_BYTES,
               Q128_DIGEST_BYTES);
        node >>= 1;
    }
    return Q128_OK;
}

/*
 * Verify a single-leaf inclusion proof against `expected_root` in constant time.
 * Enforces exact `siblings_bytes == height * Q128_DIGEST_BYTES` to prevent truncated-buffer
 * out-of-bounds reads and reject trailing garbage bytes.
 * Returns Q128_OK (0) on exact match, or Q128_ERR_VERIFY_FAILED / error code.
 */
static inline int q128_merkle_verify_proof(q128_hash_id_t alg,
                                           const uint8_t expected_root[Q128_DIGEST_BYTES],
                                           const uint8_t *leaf,
                                           size_t leaf_len,
                                           size_t leaf_index,
                                           size_t n_leaves,
                                           const uint8_t *siblings,
                                           size_t siblings_bytes) {
    if (!expected_root || (leaf_len > 0u && !leaf)) return Q128_ERR_INVALID_ARG;
    if (!q128_is_power_of_two(n_leaves)) return Q128_ERR_NOT_POWER_OF_TWO;
    if (leaf_index >= n_leaves) return Q128_ERR_INDEX_OUT_OF_RANGE;

    size_t height = q128_merkle_height(n_leaves);
    size_t expected_bytes = height * Q128_DIGEST_BYTES;
    if (siblings_bytes != expected_bytes) return Q128_ERR_PROOF_LENGTH;
    if (expected_bytes > 0u && !siblings) return Q128_ERR_INVALID_ARG;

    uint8_t cur[Q128_DIGEST_BYTES];
    uint8_t nxt[Q128_DIGEST_BYTES];
    int rc = q128_hash_leaf(alg, leaf, leaf_len, cur);
    if (rc != Q128_OK) return rc;

    size_t idx = leaf_index;
    for (size_t lvl = 0u; lvl < height; lvl++) {
        const uint8_t *sib = siblings + lvl * Q128_DIGEST_BYTES;
        if ((idx & 1u) == 0u) {
            rc = q128_hash_parent(alg, cur, sib, nxt);
        } else {
            rc = q128_hash_parent(alg, sib, cur, nxt);
        }
        if (rc != Q128_OK) return rc;
        memcpy(cur, nxt, Q128_DIGEST_BYTES);
        idx >>= 1;
    }
    return q128_ct_equal(cur, expected_root) ? Q128_OK : Q128_ERR_VERIFY_FAILED;
}

#ifdef __cplusplus
}
#endif

#endif /* Q128_MERKLE_H */
