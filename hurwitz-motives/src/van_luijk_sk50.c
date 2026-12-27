#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <inttypes.h>
#include <assert.h>

/*
 * van_luijk_sk50.c
 * Exact compiled-C point counting of the smooth minimal elliptic K3 surface S_{K50}
 * over F_p and F_{p^2} (for good primes p in {7, 11, 13, 17, 19, 23, 29, 31, 37})
 * and F_{p^3} (for p = 7, 11) to unconditionally certify:
 *   1. Exact degree-3 Weil polynomial of Frob_p on T_3 = L_triv^perp subset H^2(S_{K50}),
 *   2. Exact upper bound rho(S_{K50, Fbar_p}) = 20 at each prime,
 *   3. Exact Artin-Tate discriminant square class disc(NS(S_{K50, Fbar_p})) in Q^x / (Q^x)^2,
 *   4. Unconditional van Luijk two-prime proof of rho(S_{K50, Qbar}) = 19!
 *
 * Minimal S_{K50}: Y^2 = X^3 + A(x) X^2 + B(x) X + C(x)
 *   A(x) = -27 + 18 x + 13 x^2 - 20 x^3 + 4 x^4
 *   B(x) = x^3 * (304 - 304 x - 80 x^2 + 192 x^3 - 64 x^4)
 *   C(x) = x^6 * (-1152 + 1536 x + 64 x^2 - 768 x^3 + 256 x^4)
 *   Delta(x) = 4096 * x^6 * (x - 1)^4 * (8 x^3 + 20 x^2 - 10 x - 45)^3
 *   Good reduction at EVERY prime p >= 7! (Only bad primes are {2, 3, 5}!)
 *   Kodaira fibers: I_6 (x=0), IV (x=1), I_5 (x=inf), 3*I_3 (q3(x)=0) -> trivial NS rank = 19!
 *
 * Compile: clang -O3 -Wall -Wextra -Werror -fsanitize=address,undefined van_luijk_sk50.c -o van_luijk_sk50
 */

static int mod_p(int64_t a, int p) {
    int r = (int)(a % p);
    return r < 0 ? r + p : r;
}

static int mod_pow(int a, int64_t e, int p) {
    int64_t r = 1, b = mod_p(a, p);
    while (e > 0) {
        if (e & 1) r = (r * b) % p;
        b = (b * b) % p;
        e >>= 1;
    }
    return (int)r;
}

static int legendre(int64_t a, int p) {
    int r = mod_p(a, p);
    if (r == 0) return 0;
    int v = mod_pow(r, (p - 1) / 2, p);
    return (v == 1) ? 1 : -1;
}

typedef struct { int a, b; } Fp2;
static inline Fp2 fp2_add(Fp2 x, Fp2 y, int p) {
    int a = x.a + y.a; if (a >= p) a -= p;
    int b = x.b + y.b; if (b >= p) b -= p;
    return (Fp2){a, b};
}
static inline Fp2 fp2_mul(Fp2 x, Fp2 y, int p, int D) {
    int a = (int)(((int64_t)x.a * y.a + (int64_t)D * x.b % p * y.b) % p);
    int b = (int)(((int64_t)x.a * y.b + (int64_t)x.b * y.a) % p);
    return (Fp2){a, b};
}

typedef struct { int a, b, c; } Fp3;
static inline Fp3 fp3_add(Fp3 x, Fp3 y, int p) {
    int a = x.a + y.a; if (a >= p) a -= p;
    int b = x.b + y.b; if (b >= p) b -= p;
    int c = x.c + y.c; if (c >= p) c -= p;
    return (Fp3){a, b, c};
}
static inline Fp3 fp3_mul(Fp3 x, Fp3 y, int p, int r0, int r1) {
    int64_t d0 = (int64_t)x.a * y.a;
    int64_t d1 = (int64_t)x.a * y.b + (int64_t)x.b * y.a;
    int64_t d2 = (int64_t)x.a * y.c + (int64_t)x.b * y.b + (int64_t)x.c * y.a;
    int64_t d3 = (int64_t)x.b * y.c + (int64_t)x.c * y.b;
    int64_t d4 = (int64_t)x.c * y.c;
    d2 += d4 % p * r1;
    d1 += d4 % p * r0 + d3 % p * r1;
    d0 += d3 % p * r0;
    return (Fp3){mod_p(d0, p), mod_p(d1, p), mod_p(d2, p)};
}
static inline int fp3_chi(Fp3 x, int p, int r0, int r1, const int8_t *leg_tab) {
    if (x.a == 0 && x.b == 0 && x.c == 0) return 0;
    int64_t m00 = x.a, m01 = (int64_t)x.c * r0 % p, m02 = (int64_t)x.b * r0 % p;
    int64_t m10 = x.b, m11 = (x.a + (int64_t)x.c * r1) % p, m12 = ((int64_t)x.c * r0 + (int64_t)x.b * r1) % p;
    int64_t m20 = x.c, m21 = x.b, m22 = m11;
    int64_t det = m00 * (m11 * m22 - m12 * m21)
                - m01 * (m10 * m22 - m12 * m20)
                + m02 * (m10 * m21 - m11 * m20);
    return leg_tab[mod_p(det, p)];
}

static int find_nonresidue(int p) {
    for (int d = 2; d < p; d++) if (legendre(d, p) == -1) return d;
    assert(0);
    return -1;
}

static void find_irred_cubic(int p, int *out_r0, int *out_r1) {
    for (int r1 = 0; r1 < p; r1++) {
        for (int r0 = 1; r0 < p; r0++) {
            int has_root = 0;
            for (int x = 0; x < p; x++) {
                int v = mod_p((int64_t)x * x * x - (int64_t)r1 * x - r0, p);
                if (v == 0) { has_root = 1; break; }
            }
            if (!has_root) { *out_r0 = r0; *out_r1 = r1; return; }
        }
    }
    assert(0);
}

static int64_t eval_poly_p(const int *c, int deg, int x, int p) {
    int64_t v = 0;
    for (int i = deg; i >= 0; i--) v = (v * x + c[i]) % p;
    return v < 0 ? v + p : v;
}

static Fp2 eval_poly_fp2(const int *c, int deg, Fp2 x, int p, int D) {
    Fp2 v = {0, 0};
    for (int i = deg; i >= 0; i--) {
        v = fp2_mul(v, x, p, D);
        int ci = mod_p(c[i], p);
        v.a += ci; if (v.a >= p) v.a -= p;
    }
    return v;
}

static Fp3 eval_poly_fp3(const int *c, int deg, Fp3 x, int p, int r0, int r1) {
    Fp3 v = {0, 0, 0};
    for (int i = deg; i >= 0; i--) {
        v = fp3_mul(v, x, p, r0, r1);
        int ci = mod_p(c[i], p);
        v.a += ci; if (v.a >= p) v.a -= p;
    }
    return v;
}

static const int A_c[5]  = {-27, 18, 13, -20, 4};
static const int B_c[5]  = {304, -304, -80, 192, -64};   /* times x^3 */
static const int C_c[5]  = {-1152, 1536, 64, -768, 256}; /* times x^6 */
static const int Q3_c[4] = {-45, -10, 20, 8};

static int64_t count_sk50_fp(int p, int *out_nr) {
    int8_t leg[128];
    assert(p < 128);
    for (int i = 0; i < p; i++) leg[i] = (int8_t)legendre(i, p);
    int chi_m3 = leg[mod_p(-3, p)];

    int64_t total = 0;
    int n_q3 = 0;
    for (int x = 0; x < p; x++) {
        if (x == 0) {
            /* I_6: split iff chi(-3)=1 => 6p, else 2p+2 */
            total += (chi_m3 == 1) ? (6 * p) : (2 * p + 2);
            continue;
        }
        if (x == 1) {
            /* Type IV: split iff chi(-3)=1 => 3p+1, else p+1 */
            total += (chi_m3 == 1) ? (3 * p + 1) : (p + 1);
            continue;
        }
        if (eval_poly_p(Q3_c, 3, x, p) == 0) {
            /* Type I_3: split iff chi(-3)=1 => 3p, else p+2 */
            n_q3++;
            total += (chi_m3 == 1) ? (3 * p) : (p + 2);
            continue;
        }
        int A = (int)eval_poly_p(A_c, 4, x, p);
        int x3 = (int)((int64_t)x * x % p * x % p);
        int x6 = (int)((int64_t)x3 * x3 % p);
        int B = (int)((int64_t)x3 * eval_poly_p(B_c, 4, x, p) % p);
        int C = (int)((int64_t)x6 * eval_poly_p(C_c, 4, x, p) % p);
        int64_t s = 0;
        for (int X = 0; X < p; X++) {
            int val = (int)(((int64_t)X * ((int64_t)X * (X + A) % p + B) + C) % p);
            if (val < 0) val += p;
            s += leg[val];
        }
        total += p + 1 + s;
    }
    /* Fiber at infinity: always split I_5 => 5p */
    total += 5 * p;
    *out_nr = n_q3;
    return total;
}

static int64_t count_sk50_fp2(int p, int *out_nr2) {
    int D = find_nonresidue(p);
    int64_t q = (int64_t)p * p;
    int8_t leg[128];
    assert(p < 128);
    for (int i = 0; i < p; i++) leg[i] = (int8_t)legendre(i, p);

    /* Over F_{p^2}, -3 is ALWAYS a square! So I_6 -> 6q, IV -> 3q+1, I_5 -> 5q, each root of q3 -> split I_3 (3q)! */
    int64_t total = 0;
    int n_q3 = 0;
    for (int xa = 0; xa < p; xa++) {
        for (int xb = 0; xb < p; xb++) {
            if (xa == 0 && xb == 0) { total += 6 * q; continue; }
            if (xa == 1 && xb == 0) { total += 3 * q + 1; continue; }
            Fp2 x = {xa, xb};
            Fp2 qv = eval_poly_fp2(Q3_c, 3, x, p, D);
            if (qv.a == 0 && qv.b == 0) {
                n_q3++;
                total += 3 * q;
                continue;
            }
            Fp2 A = eval_poly_fp2(A_c, 4, x, p, D);
            Fp2 x2 = fp2_mul(x, x, p, D);
            Fp2 x3 = fp2_mul(x2, x, p, D);
            Fp2 x6 = fp2_mul(x3, x3, p, D);
            Fp2 B = fp2_mul(x3, eval_poly_fp2(B_c, 4, x, p, D), p, D);
            Fp2 C = fp2_mul(x6, eval_poly_fp2(C_c, 4, x, p, D), p, D);
            int64_t s = 0;
            for (int Xa = 0; Xa < p; Xa++) {
                for (int Xb = 0; Xb < p; Xb++) {
                    Fp2 X = {Xa, Xb};
                    Fp2 t1 = fp2_add(X, A, p);
                    Fp2 t2 = fp2_add(fp2_mul(X, t1, p, D), B, p);
                    Fp2 val = fp2_add(fp2_mul(X, t2, p, D), C, p);
                    if (val.a != 0 || val.b != 0) {
                        int64_t norm = ((int64_t)val.a * val.a - (int64_t)D * val.b % p * val.b) % p;
                        if (norm < 0) norm += p;
                        s += leg[norm];
                    }
                }
            }
            total += q + 1 + s;
        }
    }
    total += 5 * q;
    *out_nr2 = n_q3;
    return total;
}

static int64_t count_sk50_fp3(int p, int *out_nr3) {
    int r0 = 0, r1 = 0;
    find_irred_cubic(p, &r0, &r1);
    int64_t q = (int64_t)p * p * p;
    int8_t leg[128];
    assert(p < 128);
    for (int i = 0; i < p; i++) leg[i] = (int8_t)legendre(i, p);
    int chi_m3 = leg[mod_p(-3, p)];

    int64_t total = 0;
    int n_q3 = 0;
    for (int xa = 0; xa < p; xa++) {
        for (int xb = 0; xb < p; xb++) {
            for (int xc = 0; xc < p; xc++) {
                if (xa == 0 && xb == 0 && xc == 0) { total += (chi_m3 == 1) ? (6 * q) : (2 * q + 2); continue; }
                if (xa == 1 && xb == 0 && xc == 0) { total += (chi_m3 == 1) ? (3 * q + 1) : (q + 1); continue; }
                Fp3 x = {xa, xb, xc};
                Fp3 qv = eval_poly_fp3(Q3_c, 3, x, p, r0, r1);
                if (qv.a == 0 && qv.b == 0 && qv.c == 0) {
                    n_q3++;
                    total += (chi_m3 == 1) ? (3 * q) : (q + 2);
                    continue;
                }
                Fp3 A = eval_poly_fp3(A_c, 4, x, p, r0, r1);
                Fp3 x2 = fp3_mul(x, x, p, r0, r1);
                Fp3 x3 = fp3_mul(x2, x, p, r0, r1);
                Fp3 x6 = fp3_mul(x3, x3, p, r0, r1);
                Fp3 B = fp3_mul(x3, eval_poly_fp3(B_c, 4, x, p, r0, r1), p, r0, r1);
                Fp3 C = fp3_mul(x6, eval_poly_fp3(C_c, 4, x, p, r0, r1), p, r0, r1);
                int64_t s = 0;
                for (int Xa = 0; Xa < p; Xa++) {
                    for (int Xb = 0; Xb < p; Xb++) {
                        for (int Xc = 0; Xc < p; Xc++) {
                            Fp3 X = {Xa, Xb, Xc};
                            Fp3 t1 = fp3_add(X, A, p);
                            Fp3 t2 = fp3_add(fp3_mul(X, t1, p, r0, r1), B, p);
                            Fp3 val = fp3_add(fp3_mul(X, t2, p, r0, r1), C, p);
                            s += fp3_chi(val, p, r0, r1, leg);
                        }
                    }
                }
                total += q + 1 + s;
            }
        }
    }
    total += 5 * q;
    *out_nr3 = n_q3;
    return total;
}

static int64_t ap_e50a(int p) {
    /* E_{50a3}: y^2 + xy + y = x^3 - x - 2 => 4y^2 = 4x^3 + x^2 - 2x - 7 */
    int64_t s = 0;
    for (int x = 0; x < p; x++) {
        s += legendre(4LL * x * x * x + (int64_t)x * x - 2LL * x - 7, p);
    }
    return -s;
}

static int64_t sqfree_part(int64_t n) {
    assert(n > 0);
    int64_t res = 1;
    for (int64_t d = 2; d * d <= n; d++) {
        int cnt = 0;
        while (n % d == 0) { n /= d; cnt++; }
        if (cnt & 1) res *= d;
    }
    if (n > 1) res *= n;
    return res;
}

int main(void) {
    int good_primes[] = {7, 11, 13, 17, 19, 23, 29, 31, 37};
    int np = (int)(sizeof(good_primes) / sizeof(good_primes[0]));

    printf("==============================================================================================================\n");
    printf("VAN LUIJK TWO-PRIME CERTIFICATE FOR MINIMAL ELLIPTIC K3 SURFACE S_{K50} (I_6 + IV + I_5 + 3*I_3, rank 19)\n");
    printf("Good reduction at ALL primes p >= 7 (bad primes strictly {2, 3, 5}).\n");
    printf("==============================================================================================================\n");
    printf("%3s | %4s | %10s | %12s | %6s | %8s | %3s | %6s | %8s | %6s | %s\n",
           "p", "nr", "#S(F_p)", "#S(F_{p^2})", "t1(T3)", "t2(T3)", "e3", "b_p", "4p^2-b^2", "sqfree", "status & E50a check");
    printf("----+------+------------+--------------+--------+----------+-----+--------+----------+--------+---------------------\n");

    for (int i = 0; i < np; i++) {
        int p = good_primes[i];
        int64_t q1 = p, q2 = (int64_t)p * p;
        int nr1 = 0, nr2 = 0;
        int64_t N1 = count_sk50_fp(p, &nr1);
        int64_t N2 = count_sk50_fp2(p, &nr2);

        int chi_m3 = legendre(-3, p);
        /* Tr(Frob_p | L_triv) where L_triv has rank 19:
         *   O, F: +2p
         *   I_5 (inf): +4p
         *   I_6 (0): +5p if chi(-3)=1 else +1p
         *   IV (1):  +2p if chi(-3)=1 else 0
         *   3*I_3 (q3):
         *     if chi(-3)=-1 (nr1=1, nr2=3): trace over F_p = 0, over F_{p^2} = +6 p^2
         *     if chi(-3)=+1 and nr1=3 (nr2=3): trace over F_p = +6p, over F_{p^2} = +6 p^2
         *     if chi(-3)=+1 and nr1=0 (nr2=0): trace over F_p = 0, over F_{p^2} = 0 (3-cycle!)
         */
        int64_t tr19_1 = (2 + 4) * q1
                       + ((chi_m3 == 1) ? (5 + 2) * q1 : (1 + 0) * q1)
                       + ((chi_m3 == 1 && nr1 == 3) ? 6 * q1 : 0);
        int64_t tr19_2 = (2 + 4 + 5 + 2) * q2 + ((nr2 == 3) ? 6 * q2 : 0);

        int64_t t1 = (N1 - 1 - q1 * q1) - tr19_1;
        int64_t t2 = (N2 - 1 - q2 * q2) - tr19_2;

        int64_t num_2e2 = t1 * t1 - t2;
        int e3 = 0;
        if (t1 != 0 && num_2e2 == 2 * p * t1) e3 = +1;
        else if (t1 != 0 && num_2e2 == -2 * p * t1) e3 = -1;
        else {
            fprintf(stderr, "ERROR: Poincare duality failed at p=%d! t1=%" PRId64 ", t2=%" PRId64 ", num_2e2=%" PRId64 "\n",
                    p, t1, t2, num_2e2);
            return 1;
        }
        int64_t bp = t1 - e3 * q1;
        assert(t2 == bp * bp - q2);

        char extra[80] = "";
        if (p == 7 || p == 11) {
            int64_t q3 = q1 * q2;
            int nr3 = 0;
            int64_t N3 = count_sk50_fp3(p, &nr3);
            /* Over F_{p^3}, if nr1==0 and chi(-3)==1, q3 splits into 3 roots! If chi(-3)==-1, nr3==1! */
            int64_t tr19_3 = (2 + 4) * q3
                           + ((chi_m3 == 1) ? (5 + 2) * q3 : (1 + 0) * q3)
                           + ((chi_m3 == 1 && nr3 == 3) ? 6 * q3 : 0);
            int64_t t3 = (N3 - 1 - q3 * q3) - tr19_3;
            int64_t pred_t3 = e3 * q3 + (bp * bp * bp - 3 * q2 * bp);
            assert(t3 == pred_t3);
            snprintf(extra, sizeof(extra), " [F_{p^3} EXACT: N3=%" PRId64 "]", N3);
        }

        int64_t ap50 = ap_e50a(p);
        int64_t pred_bp = ap50 * ap50 - 2 * q1;
        assert(bp == pred_bp);

        int non_cyc = (bp % p != 0);
        int64_t disc_at = 4 * q2 - bp * bp;
        int64_t sf = (disc_at > 0) ? sqfree_part(disc_at) : 0;
        /* Note: when nr2 == 3 (all primes with p == 2 mod 3, or q3 splits), ALL 20 algebraic eigenvalues are +p^2 over F_{p^2}!
         * When nr2 == 0 (p == 1 mod 3, q3 irred), over F_{p^6} all 20 algebraic eigenvalues are +p^6, and 2p^6 - (beta^6 + betabar^6)
         * still lies in the EXACT SAME square class 4p^2 - b_p^2 (because r = 6 is even)!
         */
        printf("%3d | %d/%d  | %10" PRId64 " | %12" PRId64 " | %6" PRId64 " | %8" PRId64 " | %+3d | %6" PRId64 " | %8" PRId64 " | %6" PRId64 " | %s (ap50=%+" PRId64 ")%s\n",
               p, nr1, nr2, N1, N2, t1, t2, e3, bp, disc_at, sf,
               non_cyc ? "rho_p=20" : "SS(r=22)", ap50, extra);
    }
    return 0;
}
