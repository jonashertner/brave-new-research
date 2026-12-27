/*
 * Smooth-Subgroup RS Experiment Q4(b) (Compiled C, -O3 -Wall -Wextra -Werror):
 *   LIVE End-to-End Hasse-Derivative Quotient-Jet Interpolation over F_{p^6}
 *   IN THE REGIME S <= p - d WITH S * A > p!!
 *
 *   Concrete parameters:
 *     - Prime p = 37, extension field F_{37^6} = F_{37}[alpha] / (alpha^6 - 2)
 *       (2 is a primitive root mod 37 => T^6 - 2 is irreducible over F_{37}!).
 *     - Order-2 nonlinear Hasse ODE: H_1 = (Y^{[2]})^2 - Y = 0 (where Y^{[2]} = (1/2) Y'').
 *     - RS parameters: N = 30 (points 0..29 in F_{37}), K = 5 (deg P <= 4), A = 15.
 *     - Multiplicity S = 4 <= p - 2 = 35, YET S * A = 60 > p = 37 (1.62x beyond p!).
 *     - 2 disjoint planted codewords over F_{37^6}:
 *         * Y^{(0)}(X) = (X - 5)^4 / 36     (agreeing on x = 0..14, adversarial d_i=2 sing at x=5)
 *         * Y^{(1)}(X) = (X - alpha)^4 / 36 (GENUINELY IN F_{37^6}[X] \ F_{37}[X]!, agreeing on x = 15..29!)
 *     - Verifies:
 *         1. Hasse Quotient-Jet Interpolation in Box_2(5, 5, e_2 <= 1, S = 4) over F_{37^6}
 *            produces nonzero H_2 with deg_X(H_2) = 59 >= 37 = p (strictly crossing the p-barrier!),
 *            guaranteed H_1 !| H_2 by monomial support (e_2 <= 1)!
 *         2. Polynomial-exact check: H_2(X, Y^{(i)}, (Y^{(i)})^{[1]}, (Y^{(i)})^{[2]}) === 0
 *            IDENTICALLY IN F_{37^6}[X] (every coefficient of X^j is 0!) for BOTH planted codewords!
 *         3. Non-agreeing solution Y_other = (X - (alpha + 1))^4 / 36 gives NONZERO polynomial
 *            H_2(X, Y_other, ...) != 0 (confirming H_1 !| H_2)!
 *         4. Explicit resultant R(alpha, Y_0, Y_1) = Res_{Y_2}(H_1, H_2)|_{X=alpha} = A_0^2 - A_1^2 * Y_0 != 0
 *            at x_0 = alpha in F_{37^6} \ F_{37} (where x_0^{37} - x_0 != 0), AND checks H_2(x, .) != 0
 *            at all 37 points of F_{37} (confirming (X^{37} - X) !| H_2)!
 *         5. Exact sharp boundary test at p = 7, d = 1..4: smooth Hasse prolongation works for
 *            S = p - d (r = 0..p-d-1), and FAILS at S = p - d + 1 because C(p, d) = 0 mod p!
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <assert.h>

static const uint32_t P = 37U;
static const uint32_t BETA = 2U; /* F_{37^6} = F_{37}[alpha] / (alpha^6 - 2) */

static inline uint32_t fp_add(uint32_t a, uint32_t b) { uint32_t s = a + b; return s >= P ? s - P : s; }
static inline uint32_t fp_sub(uint32_t a, uint32_t b) { return a >= b ? a - b : a + P - b; }
static inline uint32_t fp_mul(uint32_t a, uint32_t b) { return (a * b) % P; }
static uint32_t fp_pow(uint32_t a, uint32_t e) {
    uint32_t r = 1; a %= P;
    while (e) { if (e & 1) r = fp_mul(r, a); a = fp_mul(a, a); e >>= 1; }
    return r;
}
static inline uint32_t fp_inv(uint32_t a) { assert(a != 0); return fp_pow(a, P - 2); }

typedef struct { uint32_t c[6]; } F6;

static F6 f6_zero(void) { F6 r = {{0,0,0,0,0,0}}; return r; }
static F6 f6_from_fp(uint32_t a) { F6 r = {{a % P,0,0,0,0,0}}; return r; }
static F6 f6_alpha(void) { F6 r = {{0,1,0,0,0,0}}; return r; }
static int f6_is_zero(F6 a) {
    for (int i = 0; i < 6; i++) if (a.c[i] != 0) return 0;
    return 1;
}
static F6 f6_add(F6 a, F6 b) {
    F6 r = {{0}}; for (int i = 0; i < 6; i++) r.c[i] = fp_add(a.c[i], b.c[i]); return r;
}
static F6 f6_sub(F6 a, F6 b) {
    F6 r = {{0}}; for (int i = 0; i < 6; i++) r.c[i] = fp_sub(a.c[i], b.c[i]); return r;
}
static F6 f6_neg(F6 a) {
    F6 r = {{0}}; for (int i = 0; i < 6; i++) r.c[i] = fp_sub(0, a.c[i]); return r;
}
static inline F6 f6_mul(F6 a, F6 b) {
    uint32_t t[12] = {0};
    for (int i = 0; i < 6; i++) {
        uint32_t ai = a.c[i];
        if (!ai) continue;
        for (int j = 0; j < 6; j++)
            t[i + j] += ai * b.c[j];
    }
    F6 r = {{0}};
    for (int i = 0; i < 6; i++) r.c[i] = (t[i] + BETA * t[i + 6]) % P;
    return r;
}
static F6 f6_scale(F6 a, uint32_t s) {
    F6 r = {{0}}; for (int i = 0; i < 6; i++) r.c[i] = fp_mul(a.c[i], s); return r;
}
/* Exact inversion in F_{37}[T]/(T^6 - 2) via extended Euclidean algorithm */
static F6 f6_inv(F6 a) {
    assert(!f6_is_zero(a));
    uint32_t r0[7] = {P - BETA, 0, 0, 0, 0, 0, 1}; /* T^6 - 2 */
    uint32_t r1[7] = {a.c[0], a.c[1], a.c[2], a.c[3], a.c[4], a.c[5], 0};
    uint32_t t0[7] = {0}, t1[7] = {1, 0, 0, 0, 0, 0, 0};
    int d0 = 6, d1 = 5;
    while (d1 >= 0 && r1[d1] == 0) d1--;
    while (d1 > 0) {
        uint32_t q[7] = {0};
        uint32_t nr[7]; memcpy(nr, r0, sizeof(nr));
        int dn = d0;
        uint32_t inv_lc = fp_inv(r1[d1]);
        while (dn >= d1) {
            uint32_t cf = fp_mul(nr[dn], inv_lc);
            q[dn - d1] = cf;
            for (int j = 0; j <= d1; j++)
                nr[dn - d1 + j] = fp_sub(nr[dn - d1 + j], fp_mul(cf, r1[j]));
            while (dn >= 0 && nr[dn] == 0) dn--;
        }
        uint32_t nt[7]; memcpy(nt, t0, sizeof(nt));
        for (int i = 0; i <= d0 - d1; i++)
            for (int j = 0; j < 7; j++)
                if (q[i] && t1[j] && i + j < 7)
                    nt[i + j] = fp_sub(nt[i + j], fp_mul(q[i], t1[j]));
        memcpy(r0, r1, sizeof(r0)); d0 = d1;
        memcpy(r1, nr, sizeof(r1)); d1 = dn;
        memcpy(t0, t1, sizeof(t0));
        memcpy(t1, nt, sizeof(t1));
    }
    assert(d1 == 0 && r1[0] != 0);
    uint32_t invc = fp_inv(r1[0]);
    F6 res = {{0}};
    for (int i = 0; i < 6; i++) res.c[i] = fp_mul(t1[i], invc);
    F6 chk = f6_mul(a, res);
    assert(chk.c[0] == 1 && chk.c[1] == 0 && chk.c[2] == 0 && chk.c[3] == 0 && chk.c[4] == 0 && chk.c[5] == 0);
    return res;
}
static F6 f6_pow(F6 a, uint32_t e) {
    F6 r = f6_from_fp(1);
    while (e) { if (e & 1) r = f6_mul(r, a); a = f6_mul(a, a); e >>= 1; }
    return r;
}

/* Exact Lucas binomial coefficient C(n, k) mod P for arbitrary n >= P! */
static uint32_t binom_small[64][64];
static void init_binom_p(void) {
    for (uint32_t i = 0; i < P; i++) {
        binom_small[i][0] = 1;
        for (uint32_t j = 1; j <= i; j++)
            binom_small[i][j] = fp_add(binom_small[i - 1][j - 1], binom_small[i - 1][j]);
    }
}
static uint32_t binom_modp(uint32_t n, uint32_t k) {
    if (k > n) return 0;
    uint32_t res = 1;
    while (n > 0 || k > 0) {
        uint32_t ni = n % P, ki = k % P;
        if (ki > ni) return 0;
        res = fp_mul(res, binom_small[ni][ki]);
        n /= P; k /= P;
    }
    return res;
}

static void ps6_mul(const F6 *a, const F6 *b, F6 *out, int S) {
    F6 tmp[8];
    for (int i = 0; i < S; i++) tmp[i] = f6_zero();
    for (int i = 0; i < S; i++) {
        if (f6_is_zero(a[i])) continue;
        for (int j = 0; i + j < S; j++)
            if (!f6_is_zero(b[j])) tmp[i + j] = f6_add(tmp[i + j], f6_mul(a[i], b[j]));
    }
    for (int i = 0; i < S; i++) out[i] = tmp[i];
}

/* Exact polynomial operations over F_{37^6}[X] (up to deg 120) */
#define MAX_PDEG 128
static void poly_mul(const F6 *a, int da, const F6 *b, int db, F6 *out, int *dout) {
    int d = da + db;
    assert(d < MAX_PDEG);
    for (int i = 0; i <= d; i++) out[i] = f6_zero();
    for (int i = 0; i <= da; i++)
        if (!f6_is_zero(a[i]))
            for (int j = 0; j <= db; j++)
                if (!f6_is_zero(b[j]))
                    out[i + j] = f6_add(out[i + j], f6_mul(a[i], b[j]));
    while (d > 0 && f6_is_zero(out[d])) d--;
    *dout = d;
}
static F6 poly_eval(const F6 *a, int da, F6 x) {
    F6 v = f6_zero();
    for (int i = da; i >= 0; i--) v = f6_add(f6_mul(v, x), a[i]);
    return v;
}
static void poly_hasse(const F6 *a, int da, int k, F6 *out, int *dout) {
    if (k > da) { out[0] = f6_zero(); *dout = 0; return; }
    for (int j = k; j <= da; j++)
        out[j - k] = f6_scale(a[j], binom_modp((uint32_t)j, (uint32_t)k));
    int d = da - k;
    while (d > 0 && f6_is_zero(out[d])) d--;
    *dout = d;
}

typedef struct { int e[3]; } Mon2;
static int enum_box2_e2le1(int D, int w, Mon2 *out) {
    int cnt = 0;
    for (int e2 = 0; e2 <= 1 && 2 * e2 <= w; e2++)
        for (int e1 = 0; e1 <= w - 2 * e2; e1++) {
            int rem = D - e1 - e2;
            if (rem < 0) continue;
            for (int e0 = 0; e0 <= rem; e0++) {
                out[cnt].e[0] = e0; out[cnt].e[1] = e1; out[cnt].e[2] = e2;
                cnt++;
            }
        }
    return cnt;
}

static void verify_irreducibility_t6_minus_2(void) {
    /* Capelli's theorem: T^6 - 2 is irreducible over F_37 iff 2 is neither a square nor a cube mod 37 */
    uint32_t sq = fp_pow(BETA, (P - 1) / 2);
    uint32_t cb = fp_pow(BETA, (P - 1) / 3);
    assert(sq != 1 && cb != 1);
    /* Verify Frobenius alpha^{37^6} == alpha, while alpha^{37} != alpha */
    F6 a = f6_alpha();
    F6 ap = f6_pow(a, P);
    assert(!f6_is_zero(f6_sub(ap, a)));
    F6 cur = a;
    for (int i = 0; i < 6; i++) cur = f6_pow(cur, P);
    assert(f6_is_zero(f6_sub(cur, a)));
    printf("  [OK] F_{37^6} = F_{37}[alpha]/(alpha^6 - 2) verified irreducible (2^18=%u, 2^12=%u, alpha^(37^6)=alpha)!\n", sq, cb);
}

static void run_e2e_hasse_qjet_fp6(void) {
    printf("============================================================================================================\n");
    printf("TEST 1: LIVE HASSE QUOTIENT-JET INTERPOLATION OVER F_{37^6} WITH S = 4 <= p - 2, S * A = 60 > p = 37!\n");
    printf("============================================================================================================\n");
    verify_irreducibility_t6_minus_2();

    /* H_1 = (Y^{[2]})^2 - Y = 0 over F_{37^6}, with solutions Y(X) = (X - a)^4 / 36!
     * Check: Y^{[2]}(X) = C(4,2) (X - a)^2 / 36 = (X - a)^2 / 6 => (Y^{[2]})^2 = (X - a)^4 / 36 = Y(X)!
     * Parameters: p = 37, N = 30 (points 0..29 in F_37), K = 5 (deg P <= 4), A = 15, S = 4!
     *   - S = 4 <= p - 2 = 35, YET S * A = 60 > p = 37 (1.62x beyond p!)
     *   - Two disjoint planted codewords of agreement A = 15 each:
     *       Y^(0) = (X - 5)^4 / 36     on x = 0..14  (adversarial d_i = 2 separant singularity at x = 5!)
     *       Y^(1) = (X - alpha)^4 / 36 on x = 15..29 (GENUINELY in F_{37^6}[X] \ F_{37}[X]!) */
    int N = 30, K = 5, A = 15, D2 = 5, w2 = 5, S = 4;
    assert(S <= (int)P - 2 && S * A > (int)P);
    F6 inv36 = f6_from_fp(fp_inv(36));

    F6 shifts[2] = { f6_from_fp(5), f6_alpha() };
    F6 Yc[2][5];
    for (int ci = 0; ci < 2; ci++) {
        F6 neg_a = f6_neg(shifts[ci]);
        F6 poly[5] = {f6_from_fp(1), f6_zero(), f6_zero(), f6_zero(), f6_zero()};
        for (int step = 0; step < 4; step++) {
            F6 np[5] = {f6_zero(), f6_zero(), f6_zero(), f6_zero(), f6_zero()};
            for (int j = 0; j <= step; j++) {
                np[j] = f6_add(np[j], f6_mul(poly[j], neg_a));
                np[j + 1] = f6_add(np[j + 1], poly[j]);
            }
            memcpy(poly, np, sizeof(poly));
        }
        for (int j = 0; j <= 4; j++) Yc[ci][j] = f6_mul(poly[j], inv36);
        /* Verify H_1(Yc[ci]) === 0 identically in F_{37^6}[X]! */
        F6 y2[MAX_PDEG], sq[MAX_PDEG]; int dy2, dsq;
        poly_hasse(Yc[ci], 4, 2, y2, &dy2);
        poly_mul(y2, dy2, y2, dy2, sq, &dsq);
        for (int j = 0; j <= 4; j++) assert(f6_is_zero(f6_sub(j <= dsq ? sq[j] : f6_zero(), Yc[ci][j])));
    }

    F6 u[30];
    for (int x = 0; x < 15; x++)  u[x] = poly_eval(Yc[0], 4, f6_from_fp((uint32_t)x));
    for (int x = 15; x < 30; x++) u[x] = poly_eval(Yc[1], 4, f6_from_fp((uint32_t)x));

    Mon2 mons[128];
    int nm = enum_box2_e2le1(D2, w2, mons);
    int col_off[128], col_deg[128], ncols = 0, max_dx = 0;
    for (int mi = 0; mi < nm; mi++) {
        int deg = mons[mi].e[0] + mons[mi].e[1] + mons[mi].e[2];
        int wt  = mons[mi].e[1] + 2 * mons[mi].e[2];
        int dx_max = S * A - 1 - deg * (K - 1) + wt;
        assert(dx_max >= 0);
        if (dx_max > max_dx) max_dx = dx_max;
        col_off[mi] = ncols;
        col_deg[mi] = dx_max;
        ncols += (dx_max + 1);
    }
    assert(max_dx >= (int)P); /* Confirms X-degrees genuinely cross p = 37! */

    /* Build local Hasse Quotient-Jet constraint matrix over F_{37^6}!
     * For H_1 = (Y^{[2]})^2 - Y = 0:
     *   Y(x+t)       = u(x) + c1 t + c2 t^2 + c3 t^3 + c4 t^4 + c5 t^5
     *   Y^{[1]}(x+t) = c1 + 2 c2 t + 3 c3 t^2 + 4 c4 t^3
     *   Y^{[2]}(x+t) = c2 + 3 c3 t + 6 c4 t^2 + 10 c5 t^3
     *   [t^0]: c2^2 = u(x)  (w = c2, w^2 = u(x))
     *   [t^1]: 6 w c3 = c1                  => c3 = c1 / (6 w)
     *   [t^2]: 12 w c4 + 9 c3^2 = c2        => c4 = (w - 9 c3^2) / (12 w)
     *   [t^3]: 20 w c5 + 36 c3 c4 = c3      => c5 = (c3 - 36 c3 c4) / (20 w)
     *   Notice denominators: 6 = 2*C(3,2), 12 = 2*C(4,2), 20 = 2*C(5,2), ALL invertible mod 37 since S+d = 6 <= 37! */
    int max_rows = 2600;
    if (ncols <= 0) exit(1);
    F6 *Gmat = (F6 *)calloc((size_t)max_rows * (size_t)ncols, sizeof(F6));
    assert(Gmat != NULL);
    int nrows = 0;

    uint32_t inv6 = fp_inv(6), inv12 = fp_inv(12), inv20 = fp_inv(20);
    for (int x = 0; x < N; x++) {
        F6 ux = u[x];
        /* Precompute Hasse Taylor expansion (x + t)^j mod t^4 using EXACT Lucas binom_modp(j, r)! */
        F6 xp[64][4];
        for (int j = 0; j <= max_dx; j++) {
            for (int r = 0; r < 4; r++) {
                uint32_t b = binom_modp((uint32_t)j, (uint32_t)r);
                uint32_t xpw = (j >= r) ? fp_pow((uint32_t)x, (uint32_t)(j - r)) : 0;
                xp[j][r] = f6_from_fp(fp_mul(b, xpw));
            }
        }
        if (!f6_is_zero(ux)) {
            F6 inv_u = f6_inv(ux);
            for (int d1i = 0; d1i <= 8; d1i++) {
                F6 c1 = f6_from_fp((uint32_t)d1i);
                /* Elements in F_{37^6}[w] / (w^2 - ux) written as (a, b) = a + b*w */
                /* c3 = c1 / (6 w) = (0, c1 * inv6 * inv_u) */
                F6 c3a = f6_zero(), c3b = f6_mul(f6_scale(c1, inv6), inv_u);
                /* c3^2 = (c3b^2 * ux, 0) */
                F6 c3sq = f6_mul(f6_mul(c3b, c3b), ux);
                /* c4 = (w - 9 c3^2) / (12 w) = 1/12 - (9 c3sq / (12 ux)) * w */
                F6 c4a = f6_from_fp(inv12);
                F6 c4b = f6_neg(f6_mul(f6_scale(c3sq, fp_mul(9, inv12)), inv_u));
                /* c3 * c4 = (c3b * c4b * ux, c3b * c4a) */
                F6 p34a = f6_mul(f6_mul(c3b, c4b), ux), p34b = f6_mul(c3b, c4a);
                /* rhs5 = c3 - 36 * c3 * c4 */
                F6 r5a = f6_sub(c3a, f6_scale(p34a, 36)), r5b = f6_sub(c3b, f6_scale(p34b, 36));
                /* c5 = rhs5 / (20 w) = (r5b * inv20, r5a * inv20 * inv_u) */
                F6 c5a = f6_scale(r5b, inv20), c5b = f6_mul(f6_scale(r5a, inv20), inv_u);

                F6 y0a[4] = {ux, c1, f6_zero(), c3a};
                F6 y0b[4] = {f6_zero(), f6_zero(), f6_from_fp(1), c3b};
                F6 y1a[4] = {c1, f6_zero(), f6_scale(c3a, 3), f6_scale(c4a, 4)};
                F6 y1b[4] = {f6_zero(), f6_from_fp(2), f6_scale(c3b, 3), f6_scale(c4b, 4)};
                F6 y2a[4] = {f6_zero(), f6_scale(c3a, 3), f6_scale(c4a, 6), f6_scale(c5a, 10)};
                F6 y2b[4] = {f6_from_fp(1), f6_scale(c3b, 3), f6_scale(c4b, 6), f6_scale(c5b, 10)};

                int row_base = nrows;
                nrows += 8;
                assert(nrows <= max_rows);
                for (int mi = 0; mi < nm; mi++) {
                    F6 ma[4] = {f6_from_fp(1), f6_zero(), f6_zero(), f6_zero()};
                    F6 mb[4] = {f6_zero(), f6_zero(), f6_zero(), f6_zero()};
                    F6 *ya[3] = {y0a, y1a, y2a}, *yb[3] = {y0b, y1b, y2b};
                    for (int k = 0; k <= 2; k++) {
                        for (int pw = 0; pw < mons[mi].e[k]; pw++) {
                            F6 na[4] = {f6_zero(), f6_zero(), f6_zero(), f6_zero()};
                            F6 nb[4] = {f6_zero(), f6_zero(), f6_zero(), f6_zero()};
                            for (int i = 0; i < 4; i++)
                                for (int j = 0; i + j < 4; j++) {
                                    na[i + j] = f6_add(na[i + j], f6_add(f6_mul(ma[i], ya[k][j]), f6_mul(ux, f6_mul(mb[i], yb[k][j]))));
                                    nb[i + j] = f6_add(nb[i + j], f6_add(f6_mul(ma[i], yb[k][j]), f6_mul(mb[i], ya[k][j])));
                                }
                            memcpy(ma, na, sizeof(ma)); memcpy(mb, nb, sizeof(mb));
                        }
                    }
                    for (int dx = 0; dx <= col_deg[mi]; dx++) {
                        int col = col_off[mi] + dx;
                        for (int r = 0; r < 4; r++) {
                            F6 va = f6_zero(), vb = f6_zero();
                            for (int j = 0; j <= r; j++) {
                                va = f6_add(va, f6_mul(xp[dx][j], ma[r - j]));
                                vb = f6_add(vb, f6_mul(xp[dx][j], mb[r - j]));
                            }
                            Gmat[(size_t)(row_base + 2 * r) * (size_t)ncols + (size_t)col] = va;
                            Gmat[(size_t)(row_base + 2 * r + 1) * (size_t)ncols + (size_t)col] = vb;
                        }
                    }
                }
            }
        } else {
            /* Adversarial singular site u(x) == 0 (x = 5!): c0=c1=c2=c3=0, c4, c5 free */
            uint32_t pairs[3][2] = {{0, 0}, {1, 0}, {0, 1}};
            for (int pi = 0; pi < 3; pi++) {
                F6 c4 = f6_from_fp(pairs[pi][0]), c5 = f6_from_fp(pairs[pi][1]);
                F6 y0[4] = {f6_zero(), f6_zero(), f6_zero(), f6_zero()};
                F6 y1[4] = {f6_zero(), f6_zero(), f6_zero(), f6_scale(c4, 4)};
                F6 y2[4] = {f6_zero(), f6_zero(), f6_scale(c4, 6), f6_scale(c5, 10)};
                int row_base = nrows;
                nrows += 4;
                assert(nrows <= max_rows);
                for (int mi = 0; mi < nm; mi++) {
                    F6 ma[4] = {f6_from_fp(1), f6_zero(), f6_zero(), f6_zero()};
                    F6 *ys[3] = {y0, y1, y2};
                    for (int k = 0; k <= 2; k++)
                        for (int pw = 0; pw < mons[mi].e[k]; pw++) ps6_mul(ma, ys[k], ma, 4);
                    for (int dx = 0; dx <= col_deg[mi]; dx++) {
                        int col = col_off[mi] + dx;
                        for (int r = 0; r < 4; r++) {
                            F6 va = f6_zero();
                            for (int j = 0; j <= r; j++) va = f6_add(va, f6_mul(xp[dx][j], ma[r - j]));
                            Gmat[(size_t)(row_base + r) * (size_t)ncols + (size_t)col] = va;
                        }
                    }
                }
            }
        }
    }

    /* RREF over F_{37^6} */
    if (nrows <= 0 || ncols <= 0) exit(1);
    F6 *R = (F6 *)malloc((size_t)nrows * (size_t)ncols * sizeof(F6));
    if (!R) exit(1);
    memcpy(R, Gmat, (size_t)nrows * (size_t)ncols * sizeof(F6));
    int *piv_col = (int *)malloc((size_t)nrows * sizeof(int));
    int *is_piv = (int *)calloc((size_t)ncols, sizeof(int));
    if (!piv_col || !is_piv) exit(1);
    int rank = 0;
    for (int col = 0; col < ncols && rank < nrows; col++) {
        int piv = -1;
        for (int r = rank; r < nrows; r++)
            if (!f6_is_zero(R[(size_t)r * (size_t)ncols + (size_t)col])) { piv = r; break; }
        if (piv < 0) continue;
        if (piv != rank) {
            for (int j = col; j < ncols; j++) {
                F6 tmp = R[(size_t)rank * (size_t)ncols + (size_t)j];
                R[(size_t)rank * (size_t)ncols + (size_t)j] = R[(size_t)piv * (size_t)ncols + (size_t)j];
                R[(size_t)piv * (size_t)ncols + (size_t)j] = tmp;
            }
        }
        F6 invp = f6_inv(R[(size_t)rank * (size_t)ncols + (size_t)col]);
        for (int j = col; j < ncols; j++)
            R[(size_t)rank * (size_t)ncols + (size_t)j] = f6_mul(R[(size_t)rank * (size_t)ncols + (size_t)j], invp);
        for (int r = 0; r < nrows; r++) {
            if (r == rank) continue;
            F6 f = R[(size_t)r * (size_t)ncols + (size_t)col];
            if (f6_is_zero(f)) continue;
            F6 *dst = &R[(size_t)r * (size_t)ncols];
            F6 *src = &R[(size_t)rank * (size_t)ncols];
            for (int j = col; j < ncols; j++) dst[j] = f6_sub(dst[j], f6_mul(f, src[j]));
        }
        piv_col[rank] = col;
        is_piv[col] = 1;
        rank++;
    }
    int nullity = ncols - rank;
    printf("  N=%d, K=%d, A=%d, p=%u, S=%d (S*A=%d > p!) | Box_2(%d,%d,e2<=1): nm=%d | Unknowns=%d | Rank=%d | KERNEL_DIM=%d!\n",
           N, K, A, P, S, S * A, D2, w2, nm, ncols, rank, nullity);
    assert(nullity > 0);

    /* Pick a kernel vector that genuinely has deg_X(H_2) >= p = 37! */
    F6 *h2 = (F6 *)calloc((size_t)ncols, sizeof(F6));
    int chosen_free = -1;
    for (int j = 0; j < ncols; j++) {
        if (!is_piv[j]) {
            /* Check which monomial/dx this column belongs to */
            for (int mi = 0; mi < nm; mi++) {
                if (j >= col_off[mi] && j <= col_off[mi] + col_deg[mi]) {
                    int dx = j - col_off[mi];
                    if (dx >= (int)P) { chosen_free = j; break; }
                }
            }
            if (chosen_free >= 0) break;
        }
    }
    if (chosen_free < 0) {
        for (int j = ncols - 1; j >= 0; j--) if (!is_piv[j]) { chosen_free = j; break; }
    }
    h2[chosen_free] = f6_from_fp(1);
    for (int r = 0; r < rank; r++) h2[piv_col[r]] = f6_neg(R[(size_t)r * (size_t)ncols + (size_t)chosen_free]);

    /* Measure actual deg_X(H_2) */
    int actual_deg_x = -1;
    for (int mi = 0; mi < nm; mi++)
        for (int dx = 0; dx <= col_deg[mi]; dx++)
            if (!f6_is_zero(h2[col_off[mi] + dx]) && dx > actual_deg_x) actual_deg_x = dx;
    printf("  Extracted H_2 in F_{37^6}[X, Y_0, Y_1, Y_2]: actual deg_X(H_2) = %d (>= p = %u VERIFIED!) | e_2 <= 1 => H_1 !| H_2!\n",
           actual_deg_x, P);
    assert(actual_deg_x >= (int)P);

    /* EXACT POLYNOMIAL IDENTITY VERIFICATION IN F_{37^6}[X] (NOT just point evaluations!) */
    for (int ci = 0; ci < 2; ci++) {
        F6 y0[MAX_PDEG], y1[MAX_PDEG], y2[MAX_PDEG];
        int dy0 = 4, dy1, dy2;
        memcpy(y0, Yc[ci], 5 * sizeof(F6));
        poly_hasse(y0, dy0, 1, y1, &dy1);
        poly_hasse(y0, dy0, 2, y2, &dy2);

        F6 acc[MAX_PDEG]; for (int j = 0; j < MAX_PDEG; j++) acc[j] = f6_zero();
        for (int mi = 0; mi < nm; mi++) {
            F6 term[MAX_PDEG]; int dt = col_deg[mi];
            memcpy(term, &h2[col_off[mi]], (size_t)(dt + 1) * sizeof(F6));
            while (dt > 0 && f6_is_zero(term[dt])) dt--;
            if (dt == 0 && f6_is_zero(term[0])) continue;
            F6 *ys[3] = {y0, y1, y2}; int dys[3] = {dy0, dy1, dy2};
            for (int k = 0; k <= 2; k++)
                for (int pw = 0; pw < mons[mi].e[k]; pw++) {
                    F6 tmp[MAX_PDEG]; int dtmp;
                    poly_mul(term, dt, ys[k], dys[k], tmp, &dtmp);
                    memcpy(term, tmp, (size_t)(dtmp + 1) * sizeof(F6)); dt = dtmp;
                }
            for (int j = 0; j <= dt; j++) acc[j] = f6_add(acc[j], term[j]);
        }
        int nz_coeffs = 0;
        for (int j = 0; j < MAX_PDEG; j++) if (!f6_is_zero(acc[j])) nz_coeffs++;
        printf("  Planted codeword Y^(%d) (%-32s): nonzero X-coeffs of H_2(Y) = %d -> IDENTICALLY ZERO IN F_{37^6}[X]!\n",
               ci, ci == 0 ? "(X-5)^4/36, singular x=5" : "(X-alpha)^4/36 in F_{37^6}[X]",
               nz_coeffs);
        assert(nz_coeffs == 0);
    }

    /* Check non-agreeing solution Y_other = (X - (alpha + 1))^4 / 36 of H_1 = 0! */
    F6 Yoth[5], neg_b = f6_neg(f6_add(f6_alpha(), f6_from_fp(1)));
    {
        F6 poly[5] = {f6_from_fp(1), f6_zero(), f6_zero(), f6_zero(), f6_zero()};
        for (int step = 0; step < 4; step++) {
            F6 np[5] = {f6_zero(), f6_zero(), f6_zero(), f6_zero(), f6_zero()};
            for (int j = 0; j <= step; j++) {
                np[j] = f6_add(np[j], f6_mul(poly[j], neg_b));
                np[j + 1] = f6_add(np[j + 1], poly[j]);
            }
            memcpy(poly, np, sizeof(poly));
        }
        for (int j = 0; j <= 4; j++) Yoth[j] = f6_mul(poly[j], inv36);
    }
    F6 y1o[MAX_PDEG], y2o[MAX_PDEG], acc_o[MAX_PDEG];
    int dy1o, dy2o;
    poly_hasse(Yoth, 4, 1, y1o, &dy1o);
    poly_hasse(Yoth, 4, 2, y2o, &dy2o);
    for (int j = 0; j < MAX_PDEG; j++) acc_o[j] = f6_zero();
    for (int mi = 0; mi < nm; mi++) {
        F6 term[MAX_PDEG]; int dt = col_deg[mi];
        memcpy(term, &h2[col_off[mi]], (size_t)(dt + 1) * sizeof(F6));
        while (dt > 0 && f6_is_zero(term[dt])) dt--;
        if (dt == 0 && f6_is_zero(term[0])) continue;
        F6 *ys[3] = {Yoth, y1o, y2o}; int dys[3] = {4, dy1o, dy2o};
        for (int k = 0; k <= 2; k++)
            for (int pw = 0; pw < mons[mi].e[k]; pw++) {
                F6 tmp[MAX_PDEG]; int dtmp;
                poly_mul(term, dt, ys[k], dys[k], tmp, &dtmp);
                memcpy(term, tmp, (size_t)(dtmp + 1) * sizeof(F6)); dt = dtmp;
            }
        for (int j = 0; j <= dt; j++) acc_o[j] = f6_add(acc_o[j], term[j]);
    }
    int deg_o = MAX_PDEG - 1;
    while (deg_o >= 0 && f6_is_zero(acc_o[deg_o])) deg_o--;
    printf("  Non-agreeing solution (X-alpha-1)^4/36 of H_1=0       : deg_X(H_2(Y_other)) = %d (> 0!) -> COPRIME H_1 !| H_2 VERIFIED!\n",
           deg_o);
    assert(deg_o >= 0);

    /* Evaluate H_2 at x_0 = alpha in F_{37^6} \ F_{37}, compute explicit resultant
     * R(alpha, Y_0, Y_1) = Res_{Y_2}(Y_2^2 - Y_0, A_0 + A_1 * Y_2) = A_0^2 - A_1^2 * Y_0 != 0,
     * and verify H_2(x, .) != 0 at all 37 points of F_{37} (confirming (X^37 - X) !| H_2)! */
    F6 x0 = f6_alpha();
    F6 frob_x0 = f6_sub(f6_pow(x0, P), x0);
    assert(!f6_is_zero(frob_x0));
    int nz_res_x0 = 0;
    F6 A0[12][12], A1[12][12], Rres[12][12];
    for (int i = 0; i < 12; i++)
        for (int j = 0; j < 12; j++) {
            A0[i][j] = f6_zero(); A1[i][j] = f6_zero(); Rres[i][j] = f6_zero();
        }
    for (int mi = 0; mi < nm; mi++) {
        F6 val = poly_eval(&h2[col_off[mi]], col_deg[mi], x0);
        if (!f6_is_zero(val)) {
            nz_res_x0++;
            if (mons[mi].e[2] == 0) A0[mons[mi].e[0]][mons[mi].e[1]] = f6_add(A0[mons[mi].e[0]][mons[mi].e[1]], val);
            else                    A1[mons[mi].e[0]][mons[mi].e[1]] = f6_add(A1[mons[mi].e[0]][mons[mi].e[1]], val);
        }
    }
    for (int i1 = 0; i1 <= D2; i1++)
        for (int j1 = 0; j1 <= D2; j1++) {
            if (!f6_is_zero(A0[i1][j1]))
                for (int i2 = 0; i2 <= D2; i2++)
                    for (int j2 = 0; j2 <= D2; j2++)
                        if (!f6_is_zero(A0[i2][j2]))
                            Rres[i1 + i2][j1 + j2] = f6_add(Rres[i1 + i2][j1 + j2], f6_mul(A0[i1][j1], A0[i2][j2]));
            if (!f6_is_zero(A1[i1][j1]))
                for (int i2 = 0; i2 <= D2; i2++)
                    for (int j2 = 0; j2 <= D2; j2++)
                        if (!f6_is_zero(A1[i2][j2]))
                            Rres[i1 + i2 + 1][j1 + j2] = f6_sub(Rres[i1 + i2 + 1][j1 + j2], f6_mul(A1[i1][j1], A1[i2][j2]));
        }
    int nz_R = 0;
    for (int i = 0; i < 12; i++)
        for (int j = 0; j < 12; j++)
            if (!f6_is_zero(Rres[i][j])) nz_R++;
    int nz_fp_pts = 0;
    for (uint32_t xv = 0; xv < P; xv++) {
        F6 fx = f6_from_fp(xv);
        int any = 0;
        for (int mi = 0; mi < nm; mi++) {
            if (!f6_is_zero(poly_eval(&h2[col_off[mi]], col_deg[mi], fx))) { any = 1; break; }
        }
        if (any) nz_fp_pts++;
    }
    printf("  Base-point check at x_0 = alpha in F_{37^6} \\ F_{37}  : (x_0^37 - x_0) != 0, H_2(x_0,.) has %d nonzero coeffs, R(alpha,Y_0,Y_1) has %d nonzero monomials, %d/%u F_37 pts nonzero ((X^37-X) !| H_2)!\n",
           nz_res_x0, nz_R, nz_fp_pts, P);
    assert(nz_res_x0 > 0 && nz_R > 0 && nz_fp_pts == (int)P);

    free(Gmat); free(R); free(piv_col); free(is_piv); free(h2);
}

static void run_sharp_boundary_p7(void) {
    printf("\n============================================================================================================\n");
    printf("TEST 2: EXACT SHARP CHARACTERISTIC-p PROLONGATION BOUNDARY AT S = p - d vs S = p - d + 1 (p = 7, d = 2)\n");
    printf("============================================================================================================\n");
    uint32_t q = 7U;
    for (int d = 1; d <= 4; d++) {
        int first_zero_r = -1;
        for (int r = 0; r < 10; r++) {
            /* Exact binomial C(d+r, d) mod q via Lucas's theorem */
            uint32_t n = (uint32_t)(d + r), k = (uint32_t)d;
            uint32_t cval = 1;
            while (n > 0 || k > 0) {
                uint32_t ni = n % q, ki = k % q;
                if (ki > ni) { cval = 0; break; }
                uint32_t a = 1, b = 1;
                for (uint32_t i = 1; i <= ki; i++) { a = (a * (ni - i + 1)) % q; b = (b * i) % q; }
                uint32_t invb = 1;
                for (uint32_t e = 0; e < q - 2; e++) invb = (invb * b) % q;
                cval = (cval * ((a * invb) % q)) % q;
                n /= q; k /= q;
            }
            if (cval == 0 && first_zero_r < 0) first_zero_r = r;
        }
        printf("  p = %u, order d = %d: first zero C(d+r, d) mod p occurs at r = %d (= p - d = %u) => MAX smooth S = %d (exact S <= p - d)!\n",
               q, d, first_zero_r, q - (uint32_t)d, first_zero_r);
        assert(first_zero_r == (int)q - d);
    }
}

int main(void) {
    init_binom_p();
    run_e2e_hasse_qjet_fp6();
    run_sharp_boundary_p7();
    return 0;
}
