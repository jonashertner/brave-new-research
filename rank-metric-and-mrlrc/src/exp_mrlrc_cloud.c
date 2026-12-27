/*
 * exp_mrlrc_cloud.c
 * Exhaustive compiled-C discovery & 100% independent determinant certification of
 * Cloud Data-Center (n, r, h, a = 1) Maximally Recoverable LRCs over hardware-native
 * GF(2^8) (q = 256) and GF(2^16) (q = 65536).
 *
 * Compile: clang -O3 -Wall -Wextra -Werror -o exp_mrlrc_cloud exp_mrlrc_cloud.c
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <inttypes.h>

/* ---------------- GF(2^8) arithmetic (primitive 0x11d: x^8+x^4+x^3+x^2+1) ---------------- */
static uint8_t gf8_exp[512];
static uint8_t gf8_log[256];
static uint8_t gf8_mul_tab[256][256];

static void init_gf8(void) {
    uint16_t v = 1;
    for (int i = 0; i < 255; i++) {
        gf8_exp[i] = (uint8_t)v;
        gf8_exp[i + 255] = (uint8_t)v;
        gf8_log[v] = (uint8_t)i;
        v <<= 1;
        if (v & 0x100) v ^= 0x11d;
    }
    gf8_log[0] = 0;
    for (int a = 0; a < 256; a++) {
        for (int b = 0; b < 256; b++) {
            gf8_mul_tab[a][b] = (a == 0 || b == 0) ? 0 : gf8_exp[gf8_log[a] + gf8_log[b]];
        }
    }
}

static inline uint8_t mul8(uint8_t a, uint8_t b) { return gf8_mul_tab[a][b]; }
static inline uint8_t inv8(uint8_t a) { return gf8_exp[255 - gf8_log[a]]; }

/* ---------------- GF(2^16) arithmetic (primitive 0x1100b: x^16+x^12+x^3+x+1) ---------------- */
static uint16_t gf16_exp[131072];
static uint16_t gf16_log[65536];

static void init_gf16(void) {
    uint32_t v = 1;
    for (int i = 0; i < 65535; i++) {
        gf16_exp[i] = (uint16_t)v;
        gf16_exp[i + 65535] = (uint16_t)v;
        gf16_log[v] = (uint16_t)i;
        v <<= 1;
        if (v & 0x10000) v ^= 0x1100b;
    }
    gf16_log[0] = 0;
}

static inline uint16_t mul16(uint16_t a, uint16_t b) {
    if (a == 0 || b == 0) return 0;
    return gf16_exp[(uint32_t)gf16_log[a] + (uint32_t)gf16_log[b]];
}

static inline uint16_t pow16(uint16_t a, uint32_t e) {
    if (a == 0) return (e == 0) ? 1 : 0;
    uint32_t idx = ((uint64_t)gf16_log[a] * (uint64_t)e) % 65535ULL;
    return gf16_exp[idx];
}

/* ---------------- PRNG (xorshift64*) ---------------- */
static uint64_t rng_state = 0x2545F4914F6CDD1DULL;
static inline uint64_t xorshift64(void) {
    uint64_t x = rng_state;
    x ^= x >> 12;
    x ^= x << 25;
    x ^= x >> 27;
    rng_state = x;
    return x * 2685821657736338717ULL;
}

/* ---------------- Exact determinants ---------------- */
static inline uint8_t det2_8(uint8_t a, uint8_t b, uint8_t c, uint8_t d) {
    return mul8(a, d) ^ mul8(b, c);
}

static inline uint8_t det3_8(const uint8_t u[3], const uint8_t v[3], const uint8_t w[3]) {
    uint8_t m0 = det2_8(v[1], w[1], v[2], w[2]);
    uint8_t m1 = det2_8(v[0], w[0], v[2], w[2]);
    uint8_t m2 = det2_8(v[0], w[0], v[1], w[1]);
    return mul8(u[0], m0) ^ mul8(u[1], m1) ^ mul8(u[2], m2);
}

static inline uint8_t det4_8(const uint8_t c0[4], const uint8_t c1[4],
                             const uint8_t c2[4], const uint8_t c3[4]) {
    uint8_t d01 = det2_8(c0[0], c1[0], c0[1], c1[1]);
    uint8_t d02 = det2_8(c0[0], c1[0], c0[2], c1[2]);
    uint8_t d03 = det2_8(c0[0], c1[0], c0[3], c1[3]);
    uint8_t d12 = det2_8(c0[1], c1[1], c0[2], c1[2]);
    uint8_t d13 = det2_8(c0[1], c1[1], c0[3], c1[3]);
    uint8_t d23 = det2_8(c0[2], c1[2], c0[3], c1[3]);

    uint8_t e23 = det2_8(c2[2], c3[2], c2[3], c3[3]);
    uint8_t e13 = det2_8(c2[1], c3[1], c2[3], c3[3]);
    uint8_t e12 = det2_8(c2[1], c3[1], c2[2], c3[2]);
    uint8_t e03 = det2_8(c2[0], c3[0], c2[3], c3[3]);
    uint8_t e02 = det2_8(c2[0], c3[0], c2[2], c3[2]);
    uint8_t e01 = det2_8(c2[0], c3[0], c2[1], c3[1]);

    return mul8(d01, e23) ^ mul8(d02, e13) ^ mul8(d03, e12) ^
           mul8(d12, e03) ^ mul8(d13, e02) ^ mul8(d23, e01);
}

static inline uint16_t det2_16(uint16_t a, uint16_t b, uint16_t c, uint16_t d) {
    return mul16(a, d) ^ mul16(b, c);
}

static inline uint16_t det3_16(const uint16_t u[3], const uint16_t v[3], const uint16_t w[3]) {
    uint16_t m0 = det2_16(v[1], w[1], v[2], w[2]);
    uint16_t m1 = det2_16(v[0], w[0], v[2], w[2]);
    uint16_t m2 = det2_16(v[0], w[0], v[1], w[1]);
    return mul16(u[0], m0) ^ mul16(u[1], m1) ^ mul16(u[2], m2);
}

static inline uint16_t det4_16(const uint16_t c0[4], const uint16_t c1[4],
                               const uint16_t c2[4], const uint16_t c3[4]) {
    uint16_t d01 = det2_16(c0[0], c1[0], c0[1], c1[1]);
    uint16_t d02 = det2_16(c0[0], c1[0], c0[2], c1[2]);
    uint16_t d03 = det2_16(c0[0], c1[0], c0[3], c1[3]);
    uint16_t d12 = det2_16(c0[1], c1[1], c0[2], c1[2]);
    uint16_t d13 = det2_16(c0[1], c1[1], c0[3], c1[3]);
    uint16_t d23 = det2_16(c0[2], c1[2], c0[3], c1[3]);

    uint16_t e23 = det2_16(c2[2], c3[2], c2[3], c3[3]);
    uint16_t e13 = det2_16(c2[1], c3[1], c2[3], c3[3]);
    uint16_t e12 = det2_16(c2[1], c3[1], c2[2], c3[2]);
    uint16_t e03 = det2_16(c2[0], c3[0], c2[3], c3[3]);
    uint16_t e02 = det2_16(c2[0], c3[0], c2[2], c3[2]);
    uint16_t e01 = det2_16(c2[0], c3[0], c2[1], c3[1]);

    return mul16(d01, e23) ^ mul16(d02, e13) ^ mul16(d03, e12) ^
           mul16(d12, e03) ^ mul16(d13, e02) ^ mul16(d23, e01);
}

/* ============================================================================
 * PART 1: h = 2, a = 1 Partial-Spread MR-LRC in GF(2^8) (n=272, r=16, g=17, q=256<n)
 * ============================================================================ */
static uint64_t verify_h2_partial_spread_gf8(void) {
    uint8_t V[17][16][2];
    for (int i = 0; i < 17; i++) {
        uint8_t mult = gf8_exp[i];
        V[i][0][0] = 0;
        V[i][0][1] = 0;
        for (int j = 0; j < 15; j++) {
            uint8_t a = mul8(mult, gf8_exp[(17 * j) % 255]);
            V[i][j + 1][0] = a;
            V[i][j + 1][1] = mul8(a, a);
        }
    }
    uint64_t total = 0, bad = 0;
    for (int i = 0; i < 17; i++)
        for (int a = 0; a < 16; a++)
            for (int b = a + 1; b < 16; b++)
                for (int c = b + 1; c < 16; c++) {
                    total++;
                    if (det2_8(V[i][b][0]^V[i][a][0], V[i][c][0]^V[i][a][0],
                               V[i][b][1]^V[i][a][1], V[i][c][1]^V[i][a][1]) == 0) bad++;
                }
    for (int i1 = 0; i1 < 17; i1++)
        for (int i2 = i1 + 1; i2 < 17; i2++)
            for (int a = 0; a < 16; a++)
                for (int b = a + 1; b < 16; b++) {
                    uint8_t d10 = V[i1][b][0]^V[i1][a][0], d11 = V[i1][b][1]^V[i1][a][1];
                    for (int c = 0; c < 16; c++)
                        for (int d = c + 1; d < 16; d++) {
                            total++;
                            if (det2_8(d10, V[i2][d][0]^V[i2][c][0],
                                       d11, V[i2][d][1]^V[i2][c][1]) == 0) bad++;
                        }
                }
    printf("[TIER 1: h=2, a=1 GF(2^8)] Partial-Spread (n=272, r=16, g=17, q=256<n): checked %" PRIu64 " 2x2 dets, bad=%" PRIu64 "\n", total, bad);
    if (bad != 0) exit(1);
    return total;
}

/* Direct Gaussian-elimination rank of (m x m) matrix over GF(2^8) (m <= 16) */
static int full_rank_gf8(uint8_t A[16][16], int m) {
    int rk = 0;
    for (int c = 0; c < m; c++) {
        int piv = -1;
        for (int r = rk; r < m; r++) if (A[r][c]) { piv = r; break; }
        if (piv < 0) continue;
        if (piv != rk) {
            for (int j = c; j < m; j++) { uint8_t t = A[rk][j]; A[rk][j] = A[piv][j]; A[piv][j] = t; }
        }
        uint8_t ip = inv8(A[rk][c]);
        for (int r = rk + 1; r < m; r++) {
            if (A[r][c]) {
                uint8_t fac = mul8(A[r][c], ip);
                for (int j = c; j < m; j++) A[r][j] ^= mul8(fac, A[rk][j]);
            }
        }
        rk++;
    }
    return rk;
}

/* Direct FULL (g+h) x (g*r) parity-check matrix H verification across ALL MR erasure patterns! */
static uint64_t verify_full_H_matrix_gf8(int g, int r, int h, const uint8_t H[16][64], uint64_t *bad_out) {
    int n = g * r;
    int m = g + h;
    int comb[16];
    for (int i = 0; i < m; i++) comb[i] = i;
    uint64_t checked = 0, bad = 0;
    for (;;) {
        int grp_cnt[8] = {0};
        for (int i = 0; i < m; i++) grp_cnt[comb[i] / r]++;
        int valid = 1;
        for (int i = 0; i < g; i++) if (grp_cnt[i] == 0) { valid = 0; break; }
        if (valid) {
            uint8_t sub[16][16];
            for (int row = 0; row < m; row++)
                for (int c = 0; c < m; c++)
                    sub[row][c] = H[row][comb[c]];
            checked++;
            if (full_rank_gf8(sub, m) != m) bad++;
        }
        int idx = m - 1;
        while (idx >= 0 && comb[idx] == n - m + idx) idx--;
        if (idx < 0) break;
        comb[idx]++;
        for (int j = idx + 1; j < m; j++) comb[j] = comb[j - 1] + 1;
    }
    *bad_out = bad;
    return checked;
}

static uint64_t verify_full_H_h3_gf8(int g, int r, const uint8_t V[32][20][3], uint64_t *bad_out) {
    uint8_t H[16][64];
    memset(H, 0, sizeof(H));
    for (int i = 0; i < g; i++)
        for (int j = 0; j < r; j++) {
            int col = i * r + j;
            H[i][col] = 1;
            for (int u = 0; u < 3; u++) H[g + u][col] = V[i][j][u];
        }
    return verify_full_H_matrix_gf8(g, r, 3, H, bad_out);
}

static uint64_t verify_full_H_h4_gf8(int g, int r, const uint8_t V[8][12][4], uint64_t *bad_out) {
    uint8_t H[16][64];
    memset(H, 0, sizeof(H));
    for (int i = 0; i < g; i++)
        for (int j = 0; j < r; j++) {
            int col = i * r + j;
            H[i][col] = 1;
            for (int u = 0; u < 4; u++) H[g + u][col] = V[i][j][u];
        }
    return verify_full_H_matrix_gf8(g, r, 4, H, bad_out);
}

/* ============================================================================
 * PART 2: Point-by-Point Bitset-Accelerated Greedy for h = 3, a = 1 in GF(2^8)!
 * ============================================================================ */
static inline int proj_id_8(uint8_t x, uint8_t y, uint8_t z) {
    if (z != 0) {
        uint8_t iz = inv8(z);
        return ((int)mul8(x, iz) << 8) | (int)mul8(y, iz);
    } else if (y != 0) {
        uint8_t iy = inv8(y);
        return 65536 + (int)mul8(x, iy);
    } else {
        return 65792;
    }
}

static uint64_t forb_pts[1029];
static uint64_t forb_lines[1029];
static inline void bit_set(uint64_t *arr, int idx) { arr[idx >> 6] |= (1ULL << (idx & 63)); }
static inline int bit_get(const uint64_t *arr, int idx) { return (int)((arr[idx >> 6] >> (idx & 63)) & 1ULL); }

static void mark_line_points(uint8_t n0, uint8_t n1, uint8_t n2) {
    if (n1 != 0) {
        uint8_t inv_n1 = inv8(n1);
        for (int x = 0; x < 256; x++) {
            uint8_t y = mul8(n2 ^ mul8(n0, (uint8_t)x), inv_n1);
            bit_set(forb_pts, (x << 8) | y);
        }
        if (n0 != 0) bit_set(forb_pts, 65536 + mul8(n1, inv8(n0)));
        else bit_set(forb_pts, 65792);
    } else if (n0 != 0) {
        uint8_t x = mul8(n2, inv8(n0));
        for (int y = 0; y < 256; y++) bit_set(forb_pts, (x << 8) | y);
        bit_set(forb_pts, 65536);
    } else {
        for (int x = 0; x < 256; x++) bit_set(forb_pts, 65536 + x);
        bit_set(forb_pts, 65792);
    }
}

static void mark_point_lines(uint8_t p0, uint8_t p1, uint8_t p2) {
    if (p1 != 0) {
        uint8_t inv_p1 = inv8(p1);
        for (int n0 = 0; n0 < 256; n0++) {
            uint8_t n1 = mul8(p2 ^ mul8(p0, (uint8_t)n0), inv_p1);
            bit_set(forb_lines, (n0 << 8) | n1);
        }
        if (p0 != 0) bit_set(forb_lines, 65536 + mul8(p1, inv8(p0)));
        else bit_set(forb_lines, 65792);
    } else if (p0 != 0) {
        uint8_t n0 = mul8(p2, inv8(p0));
        for (int n1 = 0; n1 < 256; n1++) bit_set(forb_lines, (n0 << 8) | n1);
        bit_set(forb_lines, 65536);
    } else {
        for (int n0 = 0; n0 < 256; n0++) bit_set(forb_lines, 65536 + n0);
        bit_set(forb_lines, 65792);
    }
}

static uint64_t exhaustive_verify_h3_gf8(int g, int r, const uint8_t V[32][20][3], uint64_t *bad_out) {
    uint64_t total = 0, bad = 0;
    uint8_t D[32][190][3];
    int npairs = r * (r - 1) / 2;
    for (int i = 0; i < g; i++) {
        int idx = 0;
        for (int a = 0; a < r; a++)
            for (int b = a + 1; b < r; b++) {
                D[i][idx][0] = V[i][b][0] ^ V[i][a][0];
                D[i][idx][1] = V[i][b][1] ^ V[i][a][1];
                D[i][idx][2] = V[i][b][2] ^ V[i][a][2];
                idx++;
            }
    }
    /* (3) */
    for (int i = 0; i < g; i++)
        for (int a = 0; a < r; a++)
            for (int b = a + 1; b < r; b++) {
                uint8_t u[3] = { V[i][b][0]^V[i][a][0], V[i][b][1]^V[i][a][1], V[i][b][2]^V[i][a][2] };
                for (int c = b + 1; c < r; c++) {
                    uint8_t v[3] = { V[i][c][0]^V[i][a][0], V[i][c][1]^V[i][a][1], V[i][c][2]^V[i][a][2] };
                    for (int d = c + 1; d < r; d++) {
                        uint8_t w[3] = { V[i][d][0]^V[i][a][0], V[i][d][1]^V[i][a][1], V[i][d][2]^V[i][a][2] };
                        total++;
                        if (det3_8(u, v, w) == 0) bad++;
                    }
                }
            }
    /* (2,1) */
    for (int i1 = 0; i1 < g; i1++)
        for (int a = 0; a < r; a++)
            for (int b = a + 1; b < r; b++) {
                uint8_t u[3] = { V[i1][b][0]^V[i1][a][0], V[i1][b][1]^V[i1][a][1], V[i1][b][2]^V[i1][a][2] };
                for (int c = b + 1; c < r; c++) {
                    uint8_t v[3] = { V[i1][c][0]^V[i1][a][0], V[i1][c][1]^V[i1][a][1], V[i1][c][2]^V[i1][a][2] };
                    uint8_t n0 = det2_8(u[1], v[1], u[2], v[2]);
                    uint8_t n1 = det2_8(u[0], v[0], u[2], v[2]);
                    uint8_t n2 = det2_8(u[0], v[0], u[1], v[1]);
                    for (int i2 = 0; i2 < g; i2++) {
                        if (i2 == i1) continue;
                        for (int p = 0; p < npairs; p++) {
                            total++;
                            if ((mul8(n0, D[i2][p][0]) ^ mul8(n1, D[i2][p][1]) ^ mul8(n2, D[i2][p][2])) == 0) bad++;
                        }
                    }
                }
            }
    /* (1,1,1) */
    for (int i1 = 0; i1 < g; i1++)
        for (int i2 = i1 + 1; i2 < g; i2++)
            for (int p1 = 0; p1 < npairs; p1++) {
                const uint8_t *u = D[i1][p1];
                for (int p2 = 0; p2 < npairs; p2++) {
                    const uint8_t *v = D[i2][p2];
                    uint8_t n0 = det2_8(u[1], v[1], u[2], v[2]);
                    uint8_t n1 = det2_8(u[0], v[0], u[2], v[2]);
                    uint8_t n2 = det2_8(u[0], v[0], u[1], v[1]);
                    for (int i3 = i2 + 1; i3 < g; i3++)
                        for (int p3 = 0; p3 < npairs; p3++) {
                            total++;
                            if ((mul8(n0, D[i3][p3][0]) ^ mul8(n1, D[i3][p3][1]) ^ mul8(n2, D[i3][p3][2])) == 0) bad++;
                        }
                }
            }
    *bad_out = bad;
    return total;
}

static int build_h3_greedy_gf8(int g_target, int r, uint8_t V_out[32][20][3], int max_restarts_grp, int max_pt_tries) {
    memset(forb_pts, 0, sizeof(forb_pts));
    memset(forb_lines, 0, sizeof(forb_lines));
    uint8_t prev_sec[32][190][3];
    int npairs = r * (r - 1) / 2;
    int g_found = 0;

    for (int grp = 0; grp < g_target; grp++) {
        int grp_ok = 0;
        for (int rest = 0; rest < max_restarts_grp && !grp_ok; rest++) {
            uint8_t P[20][3];
            /* Translation invariance: always fix P[0] = (0, 0, 0)! */
            P[0][0] = 0; P[0][1] = 0; P[0][2] = 0;
            int got = 1;
            /* Precompute current-group triangle normals for fast intra-group coplanarity test */
            uint8_t tri_n[1140][3];
            uint8_t tri_rhs[1140];
            int ntri = 0;

            for (int j = 1; j < r; j++) {
                int pt_ok = 0;
                for (int tr = 0; tr < max_pt_tries; tr++) {
                    uint64_t rnd = xorshift64();
                    uint8_t c0 = (uint8_t)(rnd & 0xFF);
                    uint8_t c1 = (uint8_t)((rnd >> 8) & 0xFF);
                    uint8_t c2 = (uint8_t)((rnd >> 16) & 0xFF);
                    if (c0 == 0 && c1 == 0 && c2 == 0) continue;

                    int ok = 1;
                    /* 1. Check all j new secants against forb_pts and nonzero */
                    for (int a = 0; a < j; a++) {
                        uint8_t dx = c0 ^ P[a][0], dy = c1 ^ P[a][1], dz = c2 ^ P[a][2];
                        if ((dx | dy | dz) == 0) { ok = 0; break; }
                        if (bit_get(forb_pts, proj_id_8(dx, dy, dz))) { ok = 0; break; }
                    }
                    if (!ok) continue;

                    /* 2. Check intra-group non-coplanarity against existing ntri planes */
                    for (int t = 0; t < ntri; t++) {
                        uint8_t dot = mul8(tri_n[t][0], c0) ^ mul8(tri_n[t][1], c1) ^ mul8(tri_n[t][2], c2);
                        if (dot == tri_rhs[t]) { ok = 0; break; }
                    }
                    if (!ok) continue;

                    /* 3. Check all C(j, 2) new triangle normals against forb_lines (and nonzero = no 3 collinear) */
                    for (int a = 0; a < j && ok; a++) {
                        uint8_t u0 = c0 ^ P[a][0], u1 = c1 ^ P[a][1], u2 = c2 ^ P[a][2];
                        for (int b = a + 1; b < j; b++) {
                            uint8_t v0 = P[b][0] ^ P[a][0], v1 = P[b][1] ^ P[a][1], v2 = P[b][2] ^ P[a][2];
                            uint8_t n0 = det2_8(u1, v1, u2, v2);
                            uint8_t n1 = det2_8(u0, v0, u2, v2);
                            uint8_t n2 = det2_8(u0, v0, u1, v1);
                            if ((n0 | n1 | n2) == 0) { ok = 0; break; }
                            if (bit_get(forb_lines, proj_id_8(n0, n1, n2))) { ok = 0; break; }
                        }
                    }
                    if (!ok) continue;

                    /* Point accepted! Add new triangle planes */
                    for (int a = 0; a < j; a++) {
                        uint8_t u0 = c0 ^ P[a][0], u1 = c1 ^ P[a][1], u2 = c2 ^ P[a][2];
                        for (int b = a + 1; b < j; b++) {
                            uint8_t v0 = P[b][0] ^ P[a][0], v1 = P[b][1] ^ P[a][1], v2 = P[b][2] ^ P[a][2];
                            uint8_t n0 = det2_8(u1, v1, u2, v2);
                            uint8_t n1 = det2_8(u0, v0, u2, v2);
                            uint8_t n2 = det2_8(u0, v0, u1, v1);
                            tri_n[ntri][0] = n0; tri_n[ntri][1] = n1; tri_n[ntri][2] = n2;
                            tri_rhs[ntri] = mul8(n0, P[a][0]) ^ mul8(n1, P[a][1]) ^ mul8(n2, P[a][2]);
                            ntri++;
                        }
                    }
                    P[j][0] = c0; P[j][1] = c1; P[j][2] = c2;
                    pt_ok = 1;
                    got++;
                    break;
                }
                if (!pt_ok) break;
            }

            if (got == r) {
                for (int j = 0; j < r; j++)
                    for (int u = 0; u < 3; u++) V_out[grp][j][u] = P[j][u];
                /* Update forb_lines (from secants of grp) and forb_pts (from triangles of grp + cross-secant lines) */
                int idx = 0;
                for (int a = 0; a < r; a++)
                    for (int b = a + 1; b < r; b++) {
                        prev_sec[grp][idx][0] = P[b][0] ^ P[a][0];
                        prev_sec[grp][idx][1] = P[b][1] ^ P[a][1];
                        prev_sec[grp][idx][2] = P[b][2] ^ P[a][2];
                        mark_point_lines(prev_sec[grp][idx][0], prev_sec[grp][idx][1], prev_sec[grp][idx][2]);
                        idx++;
                    }
                for (int t = 0; t < ntri; t++) {
                    mark_line_points(tri_n[t][0], tri_n[t][1], tri_n[t][2]);
                }
                for (int pg = 0; pg < grp; pg++) {
                    for (int p1 = 0; p1 < npairs; p1++) {
                        const uint8_t *u = prev_sec[pg][p1];
                        for (int p2 = 0; p2 < npairs; p2++) {
                            const uint8_t *v = prev_sec[grp][p2];
                            uint8_t n0 = det2_8(u[1], v[1], u[2], v[2]);
                            uint8_t n1 = det2_8(u[0], v[0], u[2], v[2]);
                            uint8_t n2 = det2_8(u[0], v[0], u[1], v[1]);
                            mark_line_points(n0, n1, n2);
                        }
                    }
                }
                grp_ok = 1;
                g_found++;
            }
        }
        if (!grp_ok) break;
    }
    return g_found;
}

/* ============================================================================
 * PART 3: Point-by-Point Greedy for h = 4, a = 1 in BYTE-ALIGNED GF(2^8)!
 * ============================================================================ */
static uint64_t exhaustive_verify_h4_gf8(int g, int r, const uint8_t V[8][12][4], uint64_t *bad_out) {
    uint64_t total = 0, bad = 0;
    int npairs = r * (r - 1) / 2;
    uint8_t D[8][66][4];
    for (int i = 0; i < g; i++) {
        int idx = 0;
        for (int a = 0; a < r; a++)
            for (int b = a + 1; b < r; b++) {
                for (int u = 0; u < 4; u++) D[i][idx][u] = V[i][b][u] ^ V[i][a][u];
                idx++;
            }
    }
    for (int i = 0; i < g; i++)
        for (int a = 0; a < r; a++)
            for (int b = a + 1; b < r; b++) {
                uint8_t d1[4]; for (int u=0;u<4;u++) d1[u]=V[i][b][u]^V[i][a][u];
                for (int c = b + 1; c < r; c++) {
                    uint8_t d2[4]; for (int u=0;u<4;u++) d2[u]=V[i][c][u]^V[i][a][u];
                    for (int d = c + 1; d < r; d++) {
                        uint8_t d3[4]; for (int u=0;u<4;u++) d3[u]=V[i][d][u]^V[i][a][u];
                        for (int e = d + 1; e < r; e++) {
                            uint8_t d4[4]; for (int u=0;u<4;u++) d4[u]=V[i][e][u]^V[i][a][u];
                            total++;
                            if (det4_8(d1, d2, d3, d4) == 0) bad++;
                        }
                    }
                }
            }
    for (int i1 = 0; i1 < g; i1++)
        for (int a = 0; a < r; a++)
            for (int b = a + 1; b < r; b++) {
                uint8_t d1[4]; for (int u=0;u<4;u++) d1[u]=V[i1][b][u]^V[i1][a][u];
                for (int c = b + 1; c < r; c++) {
                    uint8_t d2[4]; for (int u=0;u<4;u++) d2[u]=V[i1][c][u]^V[i1][a][u];
                    for (int d = c + 1; d < r; d++) {
                        uint8_t d3[4]; for (int u=0;u<4;u++) d3[u]=V[i1][d][u]^V[i1][a][u];
                        for (int i2 = 0; i2 < g; i2++) {
                            if (i2 == i1) continue;
                            for (int p = 0; p < npairs; p++) {
                                total++;
                                if (det4_8(d1, d2, d3, D[i2][p]) == 0) bad++;
                            }
                        }
                    }
                }
            }
    for (int i1 = 0; i1 < g; i1++)
        for (int i2 = i1 + 1; i2 < g; i2++)
            for (int a = 0; a < r; a++)
                for (int b = a + 1; b < r; b++) {
                    uint8_t d1[4]; for (int u=0;u<4;u++) d1[u]=V[i1][b][u]^V[i1][a][u];
                    for (int c = b + 1; c < r; c++) {
                        uint8_t d2[4]; for (int u=0;u<4;u++) d2[u]=V[i1][c][u]^V[i1][a][u];
                        for (int a2 = 0; a2 < r; a2++)
                            for (int b2 = a2 + 1; b2 < r; b2++) {
                                uint8_t d3[4]; for (int u=0;u<4;u++) d3[u]=V[i2][b2][u]^V[i2][a2][u];
                                for (int c2 = b2 + 1; c2 < r; c2++) {
                                    uint8_t d4[4]; for (int u=0;u<4;u++) d4[u]=V[i2][c2][u]^V[i2][a2][u];
                                    total++;
                                    if (det4_8(d1, d2, d3, d4) == 0) bad++;
                                }
                            }
                    }
                }
    for (int i1 = 0; i1 < g; i1++)
        for (int a = 0; a < r; a++)
            for (int b = a + 1; b < r; b++) {
                uint8_t d1[4]; for (int u=0;u<4;u++) d1[u]=V[i1][b][u]^V[i1][a][u];
                for (int c = b + 1; c < r; c++) {
                    uint8_t d2[4]; for (int u=0;u<4;u++) d2[u]=V[i1][c][u]^V[i1][a][u];
                    for (int i2 = 0; i2 < g; i2++) {
                        if (i2 == i1) continue;
                        for (int i3 = i2 + 1; i3 < g; i3++) {
                            if (i3 == i1) continue;
                            for (int q1 = 0; q1 < npairs; q1++)
                                for (int q2 = 0; q2 < npairs; q2++) {
                                    total++;
                                    if (det4_8(d1, d2, D[i2][q1], D[i3][q2]) == 0) bad++;
                                }
                        }
                    }
                }
            }
    for (int i1 = 0; i1 < g; i1++)
        for (int i2 = i1 + 1; i2 < g; i2++)
            for (int i3 = i2 + 1; i3 < g; i3++)
                for (int i4 = i3 + 1; i4 < g; i4++)
                    for (int q1 = 0; q1 < npairs; q1++)
                        for (int q2 = 0; q2 < npairs; q2++)
                            for (int q3 = 0; q3 < npairs; q3++)
                                for (int q4 = 0; q4 < npairs; q4++) {
                                    total++;
                                    if (det4_8(D[i1][q1], D[i2][q2], D[i3][q3], D[i4][q4]) == 0) bad++;
                                }
    *bad_out = bad;
    return total;
}

static int build_h4_greedy_gf8(int g_target, int r, uint8_t V_out[8][12][4], int max_pt_tries) {
    /* Build group by group, point by point, checking all new 4x4 determinants involving the new point! */
    int g_found = 0;
    for (int grp = 0; grp < g_target; grp++) {
        int grp_ok = 0;
        for (int rest = 0; rest < 25 && !grp_ok; rest++) {
            for (int u = 0; u < 4; u++) V_out[grp][0][u] = 0;
            int got = 1;
            for (int j = 1; j < r; j++) {
                int pt_ok = 0;
                for (int tr = 0; tr < max_pt_tries; tr++) {
                    uint64_t rnd = xorshift64();
                    uint8_t pt[4] = { (uint8_t)(rnd & 0xFF), (uint8_t)((rnd>>8)&0xFF),
                                      (uint8_t)((rnd>>16)&0xFF), (uint8_t)((rnd>>24)&0xFF) };
                    for (int u = 0; u < 4; u++) V_out[grp][j][u] = pt[u];
                    int ok = 1;
                    /* Check distinct from earlier points in grp */
                    for (int a = 0; a < j; a++) {
                        if (((pt[0] ^ V_out[grp][a][0]) | (pt[1] ^ V_out[grp][a][1]) |
                             (pt[2] ^ V_out[grp][a][2]) | (pt[3] ^ V_out[grp][a][3])) == 0) { ok = 0; break; }
                    }
                    if (!ok) continue;
                    /* (4) within grp involving j */
                    for (int a = 0; a < j && ok; a++)
                        for (int b = a + 1; b < j && ok; b++) {
                            uint8_t d1[4]; for (int u=0;u<4;u++) d1[u]=V_out[grp][b][u]^V_out[grp][a][u];
                            for (int c = b + 1; c < j && ok; c++) {
                                uint8_t d2[4]; for (int u=0;u<4;u++) d2[u]=V_out[grp][c][u]^V_out[grp][a][u];
                                for (int d = c + 1; d < j && ok; d++) {
                                    uint8_t d3[4], d4[4];
                                    for (int u=0;u<4;u++) { d3[u]=V_out[grp][d][u]^V_out[grp][a][u]; d4[u]=pt[u]^V_out[grp][a][u]; }
                                    if (det4_8(d1, d2, d3, d4) == 0) ok = 0;
                                }
                            }
                        }
                    if (!ok) continue;
                    /* (3,1): 1 extra in grp (pair {a,j}) + 3 extra in pg, OR 3 extra in grp ({a,b,c,j}) + 1 extra in pg */
                    for (int pg = 0; pg < grp && ok; pg++) {
                        for (int a = 0; a < j && ok; a++) {
                            uint8_t d4[4]; for (int u=0;u<4;u++) d4[u]=pt[u]^V_out[grp][a][u];
                            for (int x = 0; x < r && ok; x++)
                                for (int y = x + 1; y < r && ok; y++) {
                                    uint8_t d1[4]; for (int u=0;u<4;u++) d1[u]=V_out[pg][y][u]^V_out[pg][x][u];
                                    for (int z = y + 1; z < r && ok; z++) {
                                        uint8_t d2[4]; for (int u=0;u<4;u++) d2[u]=V_out[pg][z][u]^V_out[pg][x][u];
                                        for (int w = z + 1; w < r && ok; w++) {
                                            uint8_t d3[4]; for (int u=0;u<4;u++) d3[u]=V_out[pg][w][u]^V_out[pg][x][u];
                                            if (det4_8(d1, d2, d3, d4) == 0) ok = 0;
                                        }
                                    }
                                }
                        }
                        if (!ok) break;
                        for (int a = 0; a < j && ok; a++)
                            for (int b = a + 1; b < j && ok; b++) {
                                uint8_t d1[4]; for (int u=0;u<4;u++) d1[u]=V_out[grp][b][u]^V_out[grp][a][u];
                                for (int c = b + 1; c < j && ok; c++) {
                                    uint8_t d2[4], d3[4];
                                    for (int u=0;u<4;u++) { d2[u]=V_out[grp][c][u]^V_out[grp][a][u]; d3[u]=pt[u]^V_out[grp][a][u]; }
                                    for (int x = 0; x < r && ok; x++)
                                        for (int y = x + 1; y < r && ok; y++) {
                                            uint8_t d4[4]; for (int u=0;u<4;u++) d4[u]=V_out[pg][y][u]^V_out[pg][x][u];
                                            if (det4_8(d1, d2, d3, d4) == 0) ok = 0;
                                        }
                                }
                            }
                    }
                    if (!ok) continue;
                    /* (2,2): {a,b,j} in grp + {x,y,z} in pg */
                    for (int pg = 0; pg < grp && ok; pg++)
                        for (int a = 0; a < j && ok; a++)
                            for (int b = a + 1; b < j && ok; b++) {
                                uint8_t d1[4], d2[4];
                                for (int u=0;u<4;u++) { d1[u]=V_out[grp][b][u]^V_out[grp][a][u]; d2[u]=pt[u]^V_out[grp][a][u]; }
                                for (int x = 0; x < r && ok; x++)
                                    for (int y = x + 1; y < r && ok; y++) {
                                        uint8_t d3[4]; for (int u=0;u<4;u++) d3[u]=V_out[pg][y][u]^V_out[pg][x][u];
                                        for (int z = y + 1; z < r && ok; z++) {
                                            uint8_t d4[4]; for (int u=0;u<4;u++) d4[u]=V_out[pg][z][u]^V_out[pg][x][u];
                                            if (det4_8(d1, d2, d3, d4) == 0) ok = 0;
                                        }
                                    }
                            }
                    if (!ok) continue;
                    /* (2,1,1) involving j in grp */
                    if (grp >= 2) {
                        /* Case A: 2 extra in grp ({a,b,j}), 1 in pg1, 1 in pg2 */
                        for (int a = 0; a < j && ok; a++)
                            for (int b = a + 1; b < j && ok; b++) {
                                uint8_t d1[4], d2[4];
                                for (int u=0;u<4;u++) { d1[u]=V_out[grp][b][u]^V_out[grp][a][u]; d2[u]=pt[u]^V_out[grp][a][u]; }
                                for (int pg1 = 0; pg1 < grp && ok; pg1++)
                                    for (int pg2 = pg1 + 1; pg2 < grp && ok; pg2++)
                                        for (int x1 = 0; x1 < r && ok; x1++)
                                            for (int y1 = x1 + 1; y1 < r && ok; y1++) {
                                                uint8_t d3[4]; for (int u=0;u<4;u++) d3[u]=V_out[pg1][y1][u]^V_out[pg1][x1][u];
                                                for (int x2 = 0; x2 < r && ok; x2++)
                                                    for (int y2 = x2 + 1; y2 < r && ok; y2++) {
                                                        uint8_t d4[4]; for (int u=0;u<4;u++) d4[u]=V_out[pg2][y2][u]^V_out[pg2][x2][u];
                                                        if (det4_8(d1, d2, d3, d4) == 0) ok = 0;
                                                    }
                                            }
                            }
                        /* Case B: 1 extra in grp ({a,j}), 2 extra in pg1, 1 in pg2 */
                        for (int a = 0; a < j && ok; a++) {
                            uint8_t d4[4]; for (int u=0;u<4;u++) d4[u]=pt[u]^V_out[grp][a][u];
                            for (int pg1 = 0; pg1 < grp && ok; pg1++)
                                for (int pg2 = 0; pg2 < grp && ok; pg2++) {
                                    if (pg2 == pg1) continue;
                                    for (int x1 = 0; x1 < r && ok; x1++)
                                        for (int y1 = x1 + 1; y1 < r && ok; y1++) {
                                            uint8_t d1[4]; for (int u=0;u<4;u++) d1[u]=V_out[pg1][y1][u]^V_out[pg1][x1][u];
                                            for (int z1 = y1 + 1; z1 < r && ok; z1++) {
                                                uint8_t d2[4]; for (int u=0;u<4;u++) d2[u]=V_out[pg1][z1][u]^V_out[pg1][x1][u];
                                                for (int x2 = 0; x2 < r && ok; x2++)
                                                    for (int y2 = x2 + 1; y2 < r && ok; y2++) {
                                                        uint8_t d3[4]; for (int u=0;u<4;u++) d3[u]=V_out[pg2][y2][u]^V_out[pg2][x2][u];
                                                        if (det4_8(d1, d2, d3, d4) == 0) ok = 0;
                                                    }
                                            }
                                        }
                                }
                        }
                    }
                    if (!ok) continue;
                    /* (1,1,1,1) involving j in grp */
                    if (grp >= 3) {
                        for (int a = 0; a < j && ok; a++) {
                            uint8_t d4[4]; for (int u=0;u<4;u++) d4[u]=pt[u]^V_out[grp][a][u];
                            for (int p1 = 0; p1 < grp && ok; p1++)
                                for (int p2 = p1 + 1; p2 < grp && ok; p2++)
                                    for (int p3 = p2 + 1; p3 < grp && ok; p3++)
                                        for (int x1 = 0; x1 < r && ok; x1++)
                                            for (int y1 = x1 + 1; y1 < r && ok; y1++) {
                                                uint8_t d1[4]; for (int u=0;u<4;u++) d1[u]=V_out[p1][y1][u]^V_out[p1][x1][u];
                                                for (int x2 = 0; x2 < r && ok; x2++)
                                                    for (int y2 = x2 + 1; y2 < r && ok; y2++) {
                                                        uint8_t d2[4]; for (int u=0;u<4;u++) d2[u]=V_out[p2][y2][u]^V_out[p2][x2][u];
                                                        for (int x3 = 0; x3 < r && ok; x3++)
                                                            for (int y3 = x3 + 1; y3 < r && ok; y3++) {
                                                                uint8_t d3[4]; for (int u=0;u<4;u++) d3[u]=V_out[p3][y3][u]^V_out[p3][x3][u];
                                                                if (det4_8(d1, d2, d3, d4) == 0) ok = 0;
                                                            }
                                                    }
                                            }
                        }
                    }
                    if (ok) { pt_ok = 1; got++; break; }
                }
                if (!pt_ok) break;
            }
            if (got == r) { grp_ok = 1; g_found++; }
        }
        if (!grp_ok) break;
    }
    return g_found;
}

/* ============================================================================
 * PART 4: h = 3, a = 1 Large-Cluster MR-LRC in GF(2^16) BEATING GG22 O(g^3)!
 * At r = 6, g = 32 (n = 192, k_data = 157, h = 3, a = 1):
 *   GG22 Skew-LRS requires q_0 >= g+1 = 33 -> q_0 = 64 -> q = 64^3 = 2^18 = 262,144 (FAILS GF(2^16)!)
 *   GGY20 BCH requires q = 2^{3*8} = 2^24 = 16,777,216 (FAILS GF(2^16)!)
 * We construct & EXHAUSTIVELY verify g = 32, r = 6 (n = 192) DIRECTLY IN GF(2^16)!
 * ============================================================================ */
/* Pure raw-V exhaustive 3x3 determinant verifier for GF(2^16) h=3 (zero reuse of builder caches!) */
static uint64_t exhaustive_verify_h3_gf16_raw(int g_target, int r, const uint16_t V[40][10][3], uint64_t *bad_out) {
    static uint16_t D_raw[40][45][3];
    int npairs = r * (r - 1) / 2;
    for (int i = 0; i < g_target; i++) {
        int idx = 0;
        for (int a = 0; a < r; a++)
            for (int b = a + 1; b < r; b++) {
                D_raw[i][idx][0] = V[i][b][0] ^ V[i][a][0];
                D_raw[i][idx][1] = V[i][b][1] ^ V[i][a][1];
                D_raw[i][idx][2] = V[i][b][2] ^ V[i][a][2];
                idx++;
            }
    }
    uint64_t total = 0, bad = 0;
    /* (3) */
    for (int i = 0; i < g_target; i++)
        for (int a = 0; a < r; a++)
            for (int b = a + 1; b < r; b++) {
                uint16_t u[3] = { V[i][b][0]^V[i][a][0], V[i][b][1]^V[i][a][1], V[i][b][2]^V[i][a][2] };
                for (int c = b + 1; c < r; c++) {
                    uint16_t v[3] = { V[i][c][0]^V[i][a][0], V[i][c][1]^V[i][a][1], V[i][c][2]^V[i][a][2] };
                    for (int d = c + 1; d < r; d++) {
                        uint16_t w[3] = { V[i][d][0]^V[i][a][0], V[i][d][1]^V[i][a][1], V[i][d][2]^V[i][a][2] };
                        total++;
                        if (det3_16(u, v, w) == 0) bad++;
                    }
                }
            }
    /* (2, 1) purely from V */
    for (int i1 = 0; i1 < g_target; i1++)
        for (int a = 0; a < r; a++)
            for (int b = a + 1; b < r; b++) {
                uint16_t u[3] = { V[i1][b][0]^V[i1][a][0], V[i1][b][1]^V[i1][a][1], V[i1][b][2]^V[i1][a][2] };
                for (int c = b + 1; c < r; c++) {
                    uint16_t v[3] = { V[i1][c][0]^V[i1][a][0], V[i1][c][1]^V[i1][a][1], V[i1][c][2]^V[i1][a][2] };
                    uint16_t n0 = det2_16(u[1], v[1], u[2], v[2]);
                    uint16_t n1 = det2_16(u[0], v[0], u[2], v[2]);
                    uint16_t n2 = det2_16(u[0], v[0], u[1], v[1]);
                    for (int i2 = 0; i2 < g_target; i2++) {
                        if (i2 == i1) continue;
                        for (int p = 0; p < npairs; p++) {
                            total++;
                            if ((mul16(n0, D_raw[i2][p][0]) ^ mul16(n1, D_raw[i2][p][1]) ^ mul16(n2, D_raw[i2][p][2])) == 0) bad++;
                        }
                    }
                }
            }
    /* (1, 1, 1) purely from V */
    for (int i1 = 0; i1 < g_target; i1++)
        for (int i2 = i1 + 1; i2 < g_target; i2++)
            for (int p1 = 0; p1 < npairs; p1++) {
                const uint16_t *u = D_raw[i1][p1];
                for (int p2 = 0; p2 < npairs; p2++) {
                    const uint16_t *v = D_raw[i2][p2];
                    uint16_t n0 = det2_16(u[1], v[1], u[2], v[2]);
                    uint16_t n1 = det2_16(u[0], v[0], u[2], v[2]);
                    uint16_t n2 = det2_16(u[0], v[0], u[1], v[1]);
                    for (int i3 = i2 + 1; i3 < g_target; i3++)
                        for (int p3 = 0; p3 < npairs; p3++) {
                            total++;
                            if ((mul16(n0, D_raw[i3][p3][0]) ^ mul16(n1, D_raw[i3][p3][1]) ^ mul16(n2, D_raw[i3][p3][2])) == 0) bad++;
                        }
                }
            }
    *bad_out = bad;
    return total;
}

static uint64_t build_and_verify_h3_gf16(int g_target, int r, uint16_t V_out[40][10][3]) {
    static uint16_t V[40][10][3];
    static uint16_t Sec[40][45][3];
    static uint16_t Tri[40][120][3];
    static uint16_t Cross[120000][3];
    int npairs = r * (r - 1) / 2;
    int ntris = r * (r - 1) * (r - 2) / 6;
    int ncross = 0;

    rng_state = 0xDEADBEEF98765432ULL;
    for (int grp = 0; grp < g_target; grp++) {
        int grp_ok = 0;
        for (int rest = 0; rest < 60 && !grp_ok; rest++) {
            uint16_t P[10][3];
            P[0][0] = 0; P[0][1] = 0; P[0][2] = 0;
            uint16_t cur_tri[120][3];
            uint16_t cur_tri_rhs[120];
            int nct = 0;
            int got = 1;
            for (int j = 1; j < r; j++) {
                int pt_ok = 0;
                for (int tr = 0; tr < 3000; tr++) {
                    uint64_t rnd = xorshift64();
                    uint16_t c0 = (uint16_t)(rnd & 0xFFFF);
                    uint16_t c1 = (uint16_t)((rnd >> 16) & 0xFFFF);
                    uint16_t c2 = (uint16_t)((rnd >> 32) & 0xFFFF);
                    if ((c0 | c1 | c2) == 0) continue;
                    int ok = 1;
                    /* Distinct & intra-group non-coplanar */
                    for (int a = 0; a < j; a++) {
                        if (((c0 ^ P[a][0]) | (c1 ^ P[a][1]) | (c2 ^ P[a][2])) == 0) { ok = 0; break; }
                    }
                    if (!ok) continue;
                    for (int t = 0; t < nct; t++) {
                        if ((mul16(cur_tri[t][0], c0) ^ mul16(cur_tri[t][1], c1) ^ mul16(cur_tri[t][2], c2)) == cur_tri_rhs[t]) {
                            ok = 0; break;
                        }
                    }
                    if (!ok) continue;
                    /* Check j new secants against earlier triangle planes and cross-secant lines */
                    uint16_t new_sec[10][3];
                    for (int a = 0; a < j; a++) {
                        new_sec[a][0] = c0 ^ P[a][0];
                        new_sec[a][1] = c1 ^ P[a][1];
                        new_sec[a][2] = c2 ^ P[a][2];
                    }
                    for (int pg = 0; pg < grp && ok; pg++)
                        for (int t = 0; t < ntris && ok; t++) {
                            uint16_t n0 = Tri[pg][t][0], n1 = Tri[pg][t][1], n2 = Tri[pg][t][2];
                            for (int a = 0; a < j; a++) {
                                if ((mul16(n0, new_sec[a][0]) ^ mul16(n1, new_sec[a][1]) ^ mul16(n2, new_sec[a][2])) == 0) { ok = 0; break; }
                            }
                        }
                    if (!ok) continue;
                    for (int c = 0; c < ncross && ok; c++) {
                        uint16_t n0 = Cross[c][0], n1 = Cross[c][1], n2 = Cross[c][2];
                        for (int a = 0; a < j; a++) {
                            if ((mul16(n0, new_sec[a][0]) ^ mul16(n1, new_sec[a][1]) ^ mul16(n2, new_sec[a][2])) == 0) { ok = 0; break; }
                        }
                    }
                    if (!ok) continue;
                    /* Check C(j,2) new triangle normals against earlier secants */
                    for (int a = 0; a < j && ok; a++) {
                        uint16_t u0 = new_sec[a][0], u1 = new_sec[a][1], u2 = new_sec[a][2];
                        for (int b = a + 1; b < j && ok; b++) {
                            uint16_t v0 = P[b][0]^P[a][0], v1 = P[b][1]^P[a][1], v2 = P[b][2]^P[a][2];
                            uint16_t n0 = det2_16(u1, v1, u2, v2);
                            uint16_t n1 = det2_16(u0, v0, u2, v2);
                            uint16_t n2 = det2_16(u0, v0, u1, v1);
                            if ((n0 | n1 | n2) == 0) { ok = 0; break; }
                            for (int pg = 0; pg < grp && ok; pg++)
                                for (int p = 0; p < npairs; p++) {
                                    if ((mul16(n0, Sec[pg][p][0]) ^ mul16(n1, Sec[pg][p][1]) ^ mul16(n2, Sec[pg][p][2])) == 0) { ok = 0; break; }
                                }
                        }
                    }
                    if (!ok) continue;
                    /* Accept point j */
                    for (int a = 0; a < j; a++) {
                        uint16_t u0 = new_sec[a][0], u1 = new_sec[a][1], u2 = new_sec[a][2];
                        for (int b = a + 1; b < j; b++) {
                            uint16_t v0 = P[b][0]^P[a][0], v1 = P[b][1]^P[a][1], v2 = P[b][2]^P[a][2];
                            uint16_t n0 = det2_16(u1, v1, u2, v2);
                            uint16_t n1 = det2_16(u0, v0, u2, v2);
                            uint16_t n2 = det2_16(u0, v0, u1, v1);
                            cur_tri[nct][0] = n0; cur_tri[nct][1] = n1; cur_tri[nct][2] = n2;
                            cur_tri_rhs[nct] = mul16(n0, P[a][0]) ^ mul16(n1, P[a][1]) ^ mul16(n2, P[a][2]);
                            nct++;
                        }
                    }
                    P[j][0] = c0; P[j][1] = c1; P[j][2] = c2;
                    pt_ok = 1; got++; break;
                }
                if (!pt_ok) break;
            }
            if (got == r) {
                for (int j = 0; j < r; j++)
                    for (int u = 0; u < 3; u++) V[grp][j][u] = P[j][u];
                int idx = 0;
                for (int a = 0; a < r; a++)
                    for (int b = a + 1; b < r; b++) {
                        Sec[grp][idx][0] = P[b][0]^P[a][0];
                        Sec[grp][idx][1] = P[b][1]^P[a][1];
                        Sec[grp][idx][2] = P[b][2]^P[a][2];
                        idx++;
                    }
                for (int t = 0; t < ntris; t++) {
                    Tri[grp][t][0] = cur_tri[t][0]; Tri[grp][t][1] = cur_tri[t][1]; Tri[grp][t][2] = cur_tri[t][2];
                }
                for (int pg = 0; pg < grp; pg++)
                    for (int p1 = 0; p1 < npairs; p1++) {
                        const uint16_t *u = Sec[pg][p1];
                        for (int p2 = 0; p2 < npairs; p2++) {
                            const uint16_t *v = Sec[grp][p2];
                            Cross[ncross][0] = det2_16(u[1], v[1], u[2], v[2]);
                            Cross[ncross][1] = det2_16(u[0], v[0], u[2], v[2]);
                            Cross[ncross][2] = det2_16(u[0], v[0], u[1], v[1]);
                            ncross++;
                        }
                    }
                grp_ok = 1;
            }
        }
        if (!grp_ok) { printf("Failed at grp=%d\n", grp); exit(1); }
    }

    for (int i = 0; i < g_target; i++)
        for (int j = 0; j < r; j++)
            for (int u = 0; u < 3; u++) V_out[i][j][u] = V[i][j][u];

    /* Independent exhaustive verification PURELY from raw V (zero reuse of builder caches)! */
    uint64_t bad = 0;
    uint64_t total = exhaustive_verify_h3_gf16_raw(g_target, r, V_out, &bad);
    printf("[TIER 4: h=3, a=1 GF(2^16)] Point-Greedy (n=%d, r=%d, g=%d, k_data=%d, q=65536 vs GG22 q=2^18=262144!): "
           "RAW-V EXHAUSTIVE %" PRIu64 " 3x3 dets, bad=%" PRIu64 "\n",
           g_target * r, r, g_target, g_target * (r - 1) - 3, total, bad);
    if (bad != 0) exit(1);
    return total;
}

/* Explicit Skew-LRS h=4, a=1 in GF(2^16) */
static uint64_t verify_h4_lrs_gf16(int g, int r) {
    uint16_t sub16[16];
    sub16[0] = 0;
    for (int k = 0; k < 15; k++) sub16[k + 1] = gf16_exp[(4369 * k) % 65535];
    uint16_t th0 = 1, th1 = gf16_exp[1], th2 = gf16_exp[2], th3 = gf16_exp[3];
    uint16_t w[16];
    for (int j = 0; j < r; j++) {
        uint16_t t1 = sub16[j], t2 = mul16(t1, t1), t3 = mul16(t2, t1), t4 = mul16(t2, t2);
        w[j] = mul16(t1, th0) ^ mul16(t2, th1) ^ mul16(t3, th2) ^ mul16(t4, th3);
    }
    uint16_t V[15][16][4];
    for (int i = 0; i < g; i++) {
        uint16_t c = gf16_exp[i];
        uint16_t N0 = 1, N1 = c, N2 = mul16(c, pow16(c, 16)), N3 = mul16(N2, pow16(c, 256));
        for (int j = 0; j < r; j++) {
            V[i][j][0] = mul16(N0, w[j]);
            V[i][j][1] = mul16(N1, pow16(w[j], 16));
            V[i][j][2] = mul16(N2, pow16(w[j], 256));
            V[i][j][3] = mul16(N3, pow16(w[j], 4096));
        }
    }
    int npairs = r * (r - 1) / 2;
    uint16_t D[15][120][4];
    for (int i = 0; i < g; i++) {
        int idx = 0;
        for (int a = 0; a < r; a++)
            for (int b = a + 1; b < r; b++) {
                for (int u = 0; u < 4; u++) D[i][idx][u] = V[i][b][u] ^ V[i][a][u];
                idx++;
            }
    }
    uint64_t total = 0, bad = 0;
    for (int i = 0; i < g; i++)
        for (int a = 0; a < r; a++)
            for (int b = a + 1; b < r; b++) {
                uint16_t d1[4]; for (int u=0;u<4;u++) d1[u]=V[i][b][u]^V[i][a][u];
                for (int c = b + 1; c < r; c++) {
                    uint16_t d2[4]; for (int u=0;u<4;u++) d2[u]=V[i][c][u]^V[i][a][u];
                    for (int d = c + 1; d < r; d++) {
                        uint16_t d3[4]; for (int u=0;u<4;u++) d3[u]=V[i][d][u]^V[i][a][u];
                        for (int e = d + 1; e < r; e++) {
                            uint16_t d4[4]; for (int u=0;u<4;u++) d4[u]=V[i][e][u]^V[i][a][u];
                            total++;
                            if (det4_16(d1, d2, d3, d4) == 0) bad++;
                        }
                    }
                }
            }
    for (int i1 = 0; i1 < g; i1++)
        for (int a = 0; a < r; a++)
            for (int b = a + 1; b < r; b++) {
                uint16_t d1[4]; for (int u=0;u<4;u++) d1[u]=V[i1][b][u]^V[i1][a][u];
                for (int c = b + 1; c < r; c++) {
                    uint16_t d2[4]; for (int u=0;u<4;u++) d2[u]=V[i1][c][u]^V[i1][a][u];
                    for (int d = c + 1; d < r; d++) {
                        uint16_t d3[4]; for (int u=0;u<4;u++) d3[u]=V[i1][d][u]^V[i1][a][u];
                        for (int i2 = 0; i2 < g; i2++) {
                            if (i2 == i1) continue;
                            for (int p = 0; p < npairs; p++) {
                                total++;
                                if (det4_16(d1, d2, d3, D[i2][p]) == 0) bad++;
                            }
                        }
                    }
                }
            }
    for (int i1 = 0; i1 < g; i1++)
        for (int i2 = i1 + 1; i2 < g; i2++)
            for (int a = 0; a < r; a++)
                for (int b = a + 1; b < r; b++) {
                    uint16_t d1[4]; for (int u=0;u<4;u++) d1[u]=V[i1][b][u]^V[i1][a][u];
                    for (int c = b + 1; c < r; c++) {
                        uint16_t d2[4]; for (int u=0;u<4;u++) d2[u]=V[i1][c][u]^V[i1][a][u];
                        for (int a2 = 0; a2 < r; a2++)
                            for (int b2 = a2 + 1; b2 < r; b2++) {
                                uint16_t d3[4]; for (int u=0;u<4;u++) d3[u]=V[i2][b2][u]^V[i2][a2][u];
                                for (int c2 = b2 + 1; c2 < r; c2++) {
                                    uint16_t d4[4]; for (int u=0;u<4;u++) d4[u]=V[i2][c2][u]^V[i2][a2][u];
                                    total++;
                                    if (det4_16(d1, d2, d3, d4) == 0) bad++;
                                }
                            }
                    }
                }
    for (int i1 = 0; i1 < g; i1++)
        for (int a = 0; a < r; a++)
            for (int b = a + 1; b < r; b++) {
                uint16_t d1[4]; for (int u=0;u<4;u++) d1[u]=V[i1][b][u]^V[i1][a][u];
                for (int c = b + 1; c < r; c++) {
                    uint16_t d2[4]; for (int u=0;u<4;u++) d2[u]=V[i1][c][u]^V[i1][a][u];
                    uint16_t p01 = det2_16(d1[0], d2[0], d1[1], d2[1]);
                    uint16_t p02 = det2_16(d1[0], d2[0], d1[2], d2[2]);
                    uint16_t p03 = det2_16(d1[0], d2[0], d1[3], d2[3]);
                    uint16_t p12 = det2_16(d1[1], d2[1], d1[2], d2[2]);
                    uint16_t p13 = det2_16(d1[1], d2[1], d1[3], d2[3]);
                    uint16_t p23 = det2_16(d1[2], d2[2], d1[3], d2[3]);
                    for (int i2 = 0; i2 < g; i2++) {
                        if (i2 == i1) continue;
                        for (int i3 = i2 + 1; i3 < g; i3++) {
                            if (i3 == i1) continue;
                            for (int q1 = 0; q1 < npairs; q1++) {
                                const uint16_t *u = D[i2][q1];
                                for (int q2 = 0; q2 < npairs; q2++) {
                                    const uint16_t *v = D[i3][q2];
                                    uint16_t det = mul16(p01, det2_16(u[2], v[2], u[3], v[3])) ^
                                                   mul16(p02, det2_16(u[1], v[1], u[3], v[3])) ^
                                                   mul16(p03, det2_16(u[1], v[1], u[2], v[2])) ^
                                                   mul16(p12, det2_16(u[0], v[0], u[3], v[3])) ^
                                                   mul16(p13, det2_16(u[0], v[0], u[2], v[2])) ^
                                                   mul16(p23, det2_16(u[0], v[0], u[1], v[1]));
                                    total++;
                                    if (det == 0) bad++;
                                }
                            }
                        }
                    }
                }
            }
    if (g >= 4) {
        for (int i1 = 0; i1 < g; i1++)
            for (int i2 = i1 + 1; i2 < g; i2++)
                for (int q1 = 0; q1 < npairs; q1++) {
                    const uint16_t *d1 = D[i1][q1];
                    for (int q2 = 0; q2 < npairs; q2++) {
                        const uint16_t *d2 = D[i2][q2];
                        uint16_t p01 = det2_16(d1[0], d2[0], d1[1], d2[1]);
                        uint16_t p02 = det2_16(d1[0], d2[0], d1[2], d2[2]);
                        uint16_t p03 = det2_16(d1[0], d2[0], d1[3], d2[3]);
                        uint16_t p12 = det2_16(d1[1], d2[1], d1[2], d2[2]);
                        uint16_t p13 = det2_16(d1[1], d2[1], d1[3], d2[3]);
                        uint16_t p23 = det2_16(d1[2], d2[2], d1[3], d2[3]);
                        for (int i3 = i2 + 1; i3 < g; i3++)
                            for (int i4 = i3 + 1; i4 < g; i4++)
                                for (int q3 = 0; q3 < npairs; q3++) {
                                    const uint16_t *u = D[i3][q3];
                                    for (int q4 = 0; q4 < npairs; q4++) {
                                        const uint16_t *v = D[i4][q4];
                                        uint16_t det = mul16(p01, det2_16(u[2], v[2], u[3], v[3])) ^
                                                       mul16(p02, det2_16(u[1], v[1], u[3], v[3])) ^
                                                       mul16(p03, det2_16(u[1], v[1], u[2], v[2])) ^
                                                       mul16(p12, det2_16(u[0], v[0], u[3], v[3])) ^
                                                       mul16(p13, det2_16(u[0], v[0], u[2], v[2])) ^
                                                       mul16(p23, det2_16(u[0], v[0], u[1], v[1]));
                                        total++;
                                        if (det == 0) bad++;
                                    }
                                }
                    }
                }
    }
    printf("[TIER 3: h=4, a=1 GF(2^16)] Skew-LRS (n=%d, r=%d, g=%d, k_data=%d, q=65536): EXHAUSTIVELY checked %" PRIu64 " 4x4 dets, bad=%" PRIu64 "\n",
           g * r, r, g, g * (r - 1) - 4, total, bad);
    if (bad != 0) exit(1);
    return total;
}

/* ============================================================================
 * PART 5: Certified Geometric Counterexample to Quadratic-in-r Pencil Bounds:
 *   Valid (16, 8, g=2, h=3, a=1) MR-LRC over GF(2^8) with p=[0:0:1] in D_0 and
 *   S_1 = {(x, x^2, x^3) : x in F_2^3} meeting ONLY 7 = r - 1 lines through p!
 * ============================================================================ */
static void build_and_verify_pencil_counterexample_gf8(uint8_t Vce[32][20][3],
                                                       uint64_t *tot3_out,
                                                       uint64_t *totH_out,
                                                       int *lines_out) {
    memset(Vce, 0, sizeof(uint8_t) * 32 * 20 * 3);
    /* Group 1: twisted cubic over 3-dim F_2-subspace H = {0..7} in GF(2^8) */
    for (int x = 0; x < 8; x++) {
        uint8_t x2 = mul8((uint8_t)x, (uint8_t)x);
        uint8_t x3 = mul8(x2, (uint8_t)x);
        Vce[1][x][0] = (uint8_t)x;
        Vce[1][x][1] = x2;
        Vce[1][x][2] = x3;
    }
    uint8_t D1[28][3], T1[56][3];
    int nd1 = 0, nt1 = 0;
    for (int a = 0; a < 8; a++)
        for (int b = a + 1; b < 8; b++) {
            for (int u = 0; u < 3; u++) D1[nd1][u] = Vce[1][b][u] ^ Vce[1][a][u];
            nd1++;
        }
    for (int a = 0; a < 8; a++)
        for (int b = a + 1; b < 8; b++)
            for (int c = b + 1; c < 8; c++) {
                uint8_t u[3] = {Vce[1][b][0]^Vce[1][a][0], Vce[1][b][1]^Vce[1][a][1], Vce[1][b][2]^Vce[1][a][2]};
                uint8_t v[3] = {Vce[1][c][0]^Vce[1][a][0], Vce[1][c][1]^Vce[1][a][1], Vce[1][c][2]^Vce[1][a][2]};
                T1[nt1][0] = det2_8(u[1], v[1], u[2], v[2]);
                T1[nt1][1] = det2_8(u[0], v[0], u[2], v[2]);
                T1[nt1][2] = det2_8(u[0], v[0], u[1], v[1]);
                nt1++;
            }

    /* Group 0 starts with (0,0,0) and (0,0,1) so p = [0:0:1] in D_0 */
    Vce[0][0][0] = 0; Vce[0][0][1] = 0; Vce[0][0][2] = 0;
    Vce[0][1][0] = 0; Vce[0][1][1] = 0; Vce[0][1][2] = 1;
    rng_state = 0x75B4CE0123456789ULL;
    int got = 2;
    while (got < 8) {
        uint64_t rv = xorshift64();
        uint8_t c0 = (uint8_t)(rv & 0xFF);
        uint8_t c1 = (uint8_t)((rv >> 8) & 0xFF);
        uint8_t c2 = (uint8_t)((rv >> 16) & 0xFF);
        int ok = 1;
        for (int a = 0; a < got && ok; a++) {
            uint8_t d[3] = {c0 ^ Vce[0][a][0], c1 ^ Vce[0][a][1], c2 ^ Vce[0][a][2]};
            if ((d[0] | d[1] | d[2]) == 0) { ok = 0; break; }
            for (int t = 0; t < nt1; t++)
                if ((mul8(T1[t][0], d[0]) ^ mul8(T1[t][1], d[1]) ^ mul8(T1[t][2], d[2])) == 0) { ok = 0; break; }
        }
        for (int a = 0; a < got && ok; a++)
            for (int b = a + 1; b < got && ok; b++) {
                uint8_t u[3] = {c0 ^ Vce[0][a][0], c1 ^ Vce[0][a][1], c2 ^ Vce[0][a][2]};
                uint8_t v[3] = {Vce[0][b][0] ^ Vce[0][a][0], Vce[0][b][1] ^ Vce[0][a][1], Vce[0][b][2] ^ Vce[0][a][2]};
                uint8_t n0 = det2_8(u[1], v[1], u[2], v[2]);
                uint8_t n1 = det2_8(u[0], v[0], u[2], v[2]);
                uint8_t n2 = det2_8(u[0], v[0], u[1], v[1]);
                if ((n0 | n1 | n2) == 0) { ok = 0; break; }
                for (int p = 0; p < nd1; p++)
                    if ((mul8(n0, D1[p][0]) ^ mul8(n1, D1[p][1]) ^ mul8(n2, D1[p][2])) == 0) { ok = 0; break; }
                for (int k = 0; k < got && ok; k++) if (k != a && k != b) {
                    uint8_t w[3] = {Vce[0][k][0] ^ Vce[0][a][0], Vce[0][k][1] ^ Vce[0][a][1], Vce[0][k][2] ^ Vce[0][a][2]};
                    if ((mul8(n0, w[0]) ^ mul8(n1, w[1]) ^ mul8(n2, w[2])) == 0) { ok = 0; break; }
                }
            }
        if (ok) { Vce[0][got][0] = c0; Vce[0][got][1] = c1; Vce[0][got][2] = c2; got++; }
    }
    uint64_t bad3 = 0, badH = 0;
    uint64_t tot3 = exhaustive_verify_h3_gf8(2, 8, Vce, &bad3);
    uint64_t totH = verify_full_H_h3_gf8(2, 8, Vce, &badH);
    int seen_sl[257] = {0}, lines = 0;
    for (int p = 0; p < 28; p++) {
        int sid = (D1[p][0] != 0) ? (int)mul8(D1[p][1], inv8(D1[p][0])) : 256;
        if (!seen_sl[sid]) { seen_sl[sid] = 1; lines++; }
    }
    printf("[THEOREM 4 PENCIL COUNTEREXAMPLE GF(2^8)] Valid (16, 8, g=2, h=3, a=1) MR-LRC:\n"
           "   EXHAUSTIVE %" PRIu64 " 3x3 dets (bad=%" PRIu64 ") | FULL 5x16 H-matrix %" PRIu64 " MR patterns (bad=%" PRIu64 ")\n"
           "   p=[0:0:1] in D_0, S_1={(x,x^2,x^3): x in F_2^3}: D_1 meets ONLY %d = r-1 lines through p!\n",
           tot3, bad3, totH, badH, lines);
    if (bad3 != 0 || badH != 0 || tot3 != 3276 || totH != 4256 || lines != 7) exit(1);
    *tot3_out = tot3;
    *totH_out = totH;
    *lines_out = lines;
}

/* ============================================================================
 * PART 6: Export Certified Greedy Matrices to certified_mrlrc_matrices.json &
 *         Re-verify GF(2^16) (192,6,32) Directly from Disk Artifact!
 * ============================================================================ */
static void write_matrix_u8_h3_json(FILE *fp, const char *key, const char *desc,
                                    int g, int r, uint64_t dets, uint64_t h_pats,
                                    const uint8_t V[32][20][3], int comma) {
    fprintf(fp, "    \"%s\": {\n", key);
    fprintf(fp, "      \"description\": \"%s\",\n", desc);
    fprintf(fp, "      \"field\": \"GF(2^8)\",\n");
    fprintf(fp, "      \"q\": 256,\n");
    fprintf(fp, "      \"primitive_poly_hex\": \"0x11d\",\n");
    fprintf(fp, "      \"n\": %d, \"r\": %d, \"g\": %d, \"h\": 3, \"a\": 1, \"k_data\": %d,\n",
            g * r, r, g, g * (r - 1) - 3);
    fprintf(fp, "      \"dets_checked\": %" PRIu64 ", \"full_H_patterns_checked\": %" PRIu64 ",\n", dets, h_pats);
    fprintf(fp, "      \"V\": [\n");
    for (int i = 0; i < g; i++) {
        fprintf(fp, "        [");
        for (int j = 0; j < r; j++) {
            fprintf(fp, "[%u,%u,%u]%s", V[i][j][0], V[i][j][1], V[i][j][2], (j + 1 < r) ? ", " : "");
        }
        fprintf(fp, "]%s\n", (i + 1 < g) ? "," : "");
    }
    fprintf(fp, "      ]\n");
    fprintf(fp, "    }%s\n", comma ? "," : "");
}

static void write_matrix_u8_h4_json(FILE *fp, const char *key, const char *desc,
                                    int g, int r, uint64_t dets, uint64_t h_pats,
                                    const uint8_t V[8][12][4], int comma) {
    fprintf(fp, "    \"%s\": {\n", key);
    fprintf(fp, "      \"description\": \"%s\",\n", desc);
    fprintf(fp, "      \"field\": \"GF(2^8)\",\n");
    fprintf(fp, "      \"q\": 256,\n");
    fprintf(fp, "      \"primitive_poly_hex\": \"0x11d\",\n");
    fprintf(fp, "      \"n\": %d, \"r\": %d, \"g\": %d, \"h\": 4, \"a\": 1, \"k_data\": %d,\n",
            g * r, r, g, g * (r - 1) - 4);
    fprintf(fp, "      \"dets_checked\": %" PRIu64 ", \"full_H_patterns_checked\": %" PRIu64 ",\n", dets, h_pats);
    fprintf(fp, "      \"V\": [\n");
    for (int i = 0; i < g; i++) {
        fprintf(fp, "        [");
        for (int j = 0; j < r; j++) {
            fprintf(fp, "[%u,%u,%u,%u]%s", V[i][j][0], V[i][j][1], V[i][j][2], V[i][j][3], (j + 1 < r) ? ", " : "");
        }
        fprintf(fp, "]%s\n", (i + 1 < g) ? "," : "");
    }
    fprintf(fp, "      ]\n");
    fprintf(fp, "    }%s\n", comma ? "," : "");
}

static void write_matrix_u16_h3_json(FILE *fp, const char *key, const char *desc,
                                     int g, int r, uint64_t dets,
                                     const uint16_t V[40][10][3], int comma) {
    fprintf(fp, "    \"%s\": {\n", key);
    fprintf(fp, "      \"description\": \"%s\",\n", desc);
    fprintf(fp, "      \"field\": \"GF(2^16)\",\n");
    fprintf(fp, "      \"q\": 65536,\n");
    fprintf(fp, "      \"primitive_poly_hex\": \"0x1100b\",\n");
    fprintf(fp, "      \"n\": %d, \"r\": %d, \"g\": %d, \"h\": 3, \"a\": 1, \"k_data\": %d,\n",
            g * r, r, g, g * (r - 1) - 3);
    fprintf(fp, "      \"dets_checked\": %" PRIu64 ", \"full_H_patterns_checked\": null,\n", dets);
    fprintf(fp, "      \"V\": [\n");
    for (int i = 0; i < g; i++) {
        fprintf(fp, "        [");
        for (int j = 0; j < r; j++) {
            fprintf(fp, "[%u,%u,%u]%s", V[i][j][0], V[i][j][1], V[i][j][2], (j + 1 < r) ? ", " : "");
        }
        fprintf(fp, "]%s\n", (i + 1 < g) ? "," : "");
    }
    fprintf(fp, "      ]\n");
    fprintf(fp, "    }%s\n", comma ? "," : "");
}

static void verify_json_gf16_readback(const char *path, int g, int r) {
    FILE *fp = fopen(path, "r");
    if (!fp) { fprintf(stderr, "Cannot reopen %s!\n", path); exit(1); }
    fseek(fp, 0, SEEK_END);
    long sz = ftell(fp);
    fseek(fp, 0, SEEK_SET);
    if (sz <= 0) { fprintf(stderr, "Invalid JSON file size!\n"); exit(1); }
    char *buf = (char *)malloc((size_t)sz + 1);
    if (!buf) { fprintf(stderr, "OOM!\n"); exit(1); }
    if (fread(buf, 1, (size_t)sz, fp) != (size_t)sz) { fprintf(stderr, "Read failed!\n"); exit(1); }
    buf[sz] = '\0';
    fclose(fp);

    const char *p = strstr(buf, "\"gf65536_n192_r6_g32_h3\"");
    if (!p) { fprintf(stderr, "Key gf65536_n192_r6_g32_h3 missing in JSON!\n"); exit(1); }
    p = strstr(p, "\"V\":");
    if (!p) { fprintf(stderr, "V missing in JSON!\n"); exit(1); }
    p += 4;
    static uint16_t V_disk[40][10][3];
    memset(V_disk, 0, sizeof(V_disk));
    for (int i = 0; i < g; i++) {
        for (int j = 0; j < r; j++) {
            for (int u = 0; u < 3; u++) {
                while (*p && (*p < '0' || *p > '9')) p++;
                if (!*p) { fprintf(stderr, "Unexpected EOF parsing JSON V!\n"); exit(1); }
                char *endp = NULL;
                unsigned long val = strtoul(p, &endp, 10);
                V_disk[i][j][u] = (uint16_t)val;
                p = endp;
            }
        }
    }
    free(buf);
    uint64_t bad = 0;
    uint64_t tot = exhaustive_verify_h3_gf16_raw(g, r, V_disk, &bad);
    printf("[JSON DISK READBACK VERIFY] certified_mrlrc_matrices.json -> gf65536_n192_r6_g32_h3: "
           "RAW-V %" PRIu64 " 3x3 dets, bad=%" PRIu64 "\n", tot, bad);
    if (tot != 17038080ULL || bad != 0) exit(1);
}

int main(int argc, char **argv) {
    const char *json_out = (argc > 1) ? argv[1] : "certified_mrlrc_matrices.json";
    init_gf8();
    init_gf16();
    printf("========================================================================\n");
    printf("EXHAUSTIVE CLOUD MR-LRC ENGINE (GF(2^8) & GF(2^16))\n");
    printf("========================================================================\n\n");

    uint64_t all16_dets = 0, headline_dets = 0, total_full_H = 0;
    uint64_t t1 = verify_h2_partial_spread_gf8();
    all16_dets += t1; headline_dets += t1;
    printf("\n");

    uint8_t V_18_6_3[32][20][3], V_16_8_2[32][20][3], V_20_10_2[32][20][3];
    uint64_t d_18_6_3 = 0, h_18_6_3 = 0, d_16_8_2 = 0, h_16_8_2 = 0, d_20_10_2 = 0, h_20_10_2 = 0;

    printf("--- TIER 2: h = 3, a = 1 MR-LRCs DIRECTLY IN BYTE-ALIGNED GF(2^8) (q = 256) ---\n");
    int r_list[] = {6, 7, 8, 10, 12, 16};
    int g_targets[] = {8, 6, 5, 4, 3, 2};
    for (int k = 0; k < 6; k++) {
        int r = r_list[k];
        int gt = g_targets[k];
        uint8_t V[32][20][3];
        rng_state = 0x13579BDF2468ACE0ULL + (uint64_t)k * 100003ULL;
        int gf = build_h3_greedy_gf8(gt, r, V, 120, 35000);
        uint64_t bad = 0;
        uint64_t tot = exhaustive_verify_h3_gf8(gf, r, V, &bad);
        all16_dets += tot;
        if (gf >= 2) {
            int Lmin = 2 * ((r - 1) / 2) + 1;
            int q_lb = (r - 2) + (gf - 1) * Lmin - 1;
            printf("[GF(2^8) h=3,a=1] r=%2d: achieved g=%2d groups (n=%3d, k_data=%3d)! "
                   "EXHAUSTIVE: %" PRIu64 " 3x3 dets, bad=%" PRIu64 " (pencil LB q>=%d)",
                   r, gf, gf * r, gf * (r - 1) - 3, tot, bad, q_lb);
        } else {
            printf("[GF(2^8) h=3,a=1] r=%2d: achieved g=%2d groups (n=%3d, k_data=%3d)! "
                   "EXHAUSTIVE: %" PRIu64 " 3x3 dets, bad=%" PRIu64 " (pencil LB N/A for g=1)",
                   r, gf, gf * r, gf * (r - 1) - 3, tot, bad);
        }
        if (bad != 0) exit(1);
        if ((r == 6 && gf == 3) || (r == 8 && gf == 2) || (r == 10 && gf == 2)) {
            uint64_t badH = 0;
            uint64_t totH = verify_full_H_h3_gf8(gf, r, V, &badH);
            printf(" | FULL H-matrix: %" PRIu64 " MR patterns, bad=%" PRIu64, totH, badH);
            if (badH != 0) exit(1);
            headline_dets += tot;
            total_full_H += totH;
            if (r == 6) { memcpy(V_18_6_3, V, sizeof(V)); d_18_6_3 = tot; h_18_6_3 = totH; }
            if (r == 8) { memcpy(V_16_8_2, V, sizeof(V)); d_16_8_2 = tot; h_16_8_2 = totH; }
            if (r == 10) { memcpy(V_20_10_2, V, sizeof(V)); d_20_10_2 = tot; h_20_10_2 = totH; }
        }
        printf("\n");
    }
    printf("\n");

    uint8_t V4_16_8_2[8][12][4];
    uint64_t d4_16_8_2 = 0, h4_16_8_2 = 0;

    printf("--- TIER 2B: h = 4, a = 1 MR-LRCs DIRECTLY IN BYTE-ALIGNED GF(2^8) (q = 256) ---\n");
    int h4_r[] = {6, 7, 8};
    int h4_g[] = {3, 3, 2};
    for (int k = 0; k < 3; k++) {
        uint8_t V4[8][12][4];
        rng_state = 0xCAFEBABE11223344ULL + (uint64_t)k * 997ULL;
        int gf = build_h4_greedy_gf8(h4_g[k], h4_r[k], V4, 6000);
        uint64_t bad = 0;
        uint64_t tot = exhaustive_verify_h4_gf8(gf, h4_r[k], V4, &bad);
        all16_dets += tot;
        printf("[GF(2^8) h=4,a=1] r=%2d: achieved g=%2d groups (n=%2d, k_data=%2d)! "
               "EXHAUSTIVE: %" PRIu64 " 4x4 dets, bad=%" PRIu64,
               h4_r[k], gf, gf * h4_r[k], gf * (h4_r[k] - 1) - 4, tot, bad);
        if (bad != 0) exit(1);
        if (h4_r[k] == 8 && gf == 2) {
            uint64_t badH = 0;
            uint64_t totH = verify_full_H_h4_gf8(gf, h4_r[k], V4, &badH);
            printf(" | FULL H-matrix: %" PRIu64 " MR patterns, bad=%" PRIu64, totH, badH);
            if (badH != 0) exit(1);
            headline_dets += tot;
            total_full_H += totH;
            memcpy(V4_16_8_2, V4, sizeof(V4));
            d4_16_8_2 = tot; h4_16_8_2 = totH;
        }
        printf("\n");
    }
    printf("\n");

    printf("--- TIER 3: h = 4, a = 1 Explicit Skew-LRS MR-LRCs in GF(2^16) (q = 65536) ---\n");
    uint64_t t3_24 = verify_h4_lrs_gf16(4, 6);
    uint64_t t3_32 = verify_h4_lrs_gf16(4, 8);
    uint64_t t3_36 = verify_h4_lrs_gf16(3, 12);
    uint64_t t3_32b = verify_h4_lrs_gf16(2, 16);
    uint64_t t3_40 = verify_h4_lrs_gf16(4, 10);
    all16_dets += t3_24 + t3_32 + t3_36 + t3_32b + t3_40;
    headline_dets += t3_32 + t3_36 + t3_32b + t3_40;
    printf("\n");

    printf("--- TIER 4: h = 3, a = 1 Large-Cluster MR-LRC in GF(2^16) BEATING GG22 O(g^3) ---\n");
    static uint16_t V16_192[40][10][3];
    uint64_t t4_192 = build_and_verify_h3_gf16(32, 6, V16_192);
    all16_dets += t4_192;
    headline_dets += t4_192;
    printf("\n");

    printf("--- TIER 5: Single-Point Pencil Geometric Counterexample & Explicit JSON Export ---\n");
    uint8_t Vce[32][20][3];
    uint64_t d_ce = 0, h_ce = 0;
    int ce_lines = 0;
    build_and_verify_pencil_counterexample_gf8(Vce, &d_ce, &h_ce, &ce_lines);
    total_full_H += h_ce;

    FILE *fp = fopen(json_out, "w");
    if (!fp) { fprintf(stderr, "Cannot open %s for writing!\n", json_out); exit(1); }
    fprintf(fp, "{\n");
    fprintf(fp, "  \"format\": \"Certified Cloud MR-LRC Global Parity Matrices V[group][point][parity_row] (a = 1)\",\n");
    fprintf(fp, "  \"parity_check_convention\": \"Local row i (0 <= i < g) has 1s on group i; global row g+u (0 <= u < h) has entry V[i][j][u] at column i*r+j\",\n");
    fprintf(fp, "  \"matrices\": {\n");
    write_matrix_u8_h3_json(fp, "gf256_n18_r6_g3_h3", "Byte-aligned GF(2^8) (18, 6, g=3, h=3, a=1) greedy MR-LRC",
                            3, 6, d_18_6_3, h_18_6_3, V_18_6_3, 1);
    write_matrix_u8_h3_json(fp, "gf256_n16_r8_g2_h3", "Byte-aligned GF(2^8) (16, 8, g=2, h=3, a=1) greedy MR-LRC",
                            2, 8, d_16_8_2, h_16_8_2, V_16_8_2, 1);
    write_matrix_u8_h3_json(fp, "gf256_n20_r10_g2_h3", "Byte-aligned GF(2^8) (20, 10, g=2, h=3, a=1) greedy MR-LRC",
                            2, 10, d_20_10_2, h_20_10_2, V_20_10_2, 1);
    write_matrix_u8_h4_json(fp, "gf256_n16_r8_g2_h4", "Byte-aligned GF(2^8) (16, 8, g=2, h=4, a=1) greedy MR-LRC",
                            2, 8, d4_16_8_2, h4_16_8_2, V4_16_8_2, 1);
    write_matrix_u8_h3_json(fp, "gf256_n16_r8_g2_h3_pencil_counterexample",
                            "Byte-aligned GF(2^8) (16, 8, g=2, h=3, a=1) pencil counterexample: p=[0:0:1] in D_0, S_1={(x,x^2,x^3): x in F_2^3} hits only 7=r-1 lines through p",
                            2, 8, d_ce, h_ce, Vce, 1);
    write_matrix_u16_h3_json(fp, "gf65536_n192_r6_g32_h3", "Large-cluster GF(2^16) (192, 6, g=32, h=3, a=1) greedy MR-LRC",
                             32, 6, t4_192, V16_192, 0);
    fprintf(fp, "  }\n");
    fprintf(fp, "}\n");
    fclose(fp);
    printf("[EXPORT] Wrote 6 certified parity matrices to %s\n", json_out);

    verify_json_gf16_readback(json_out, 32, 6);

    printf("\n[EXACT TOTALS] Table 2.2 (10 headline codes): %" PRIu64 " dets | All 16 cloud codes: %" PRIu64 " dets | "
           "Counterexample: %" PRIu64 " dets | Full H-matrix MR patterns: %" PRIu64 " (ALL bad=0!)\n",
           headline_dets, all16_dets, d_ce, total_full_H);
    printf("\nALL CLOUD MR-LRC EXHAUSTIVE DETERMINANT CHECKS PASSED WITH 0 FAILURES!\n");
    return 0;
}
