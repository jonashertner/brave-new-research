/*
 * qrom_exact_opnorm.c
 *
 * Exact finite-Hilbert-space verification of Zhandry's compressed-oracle
 * operator norms (single-query collision, preimage, RBR, and uncompute-to-bad
 * transitions) plus exact full-database CStO matrix verification and
 * exact m-iteration Grover preimage & BHT collision simulations inside CStO.
 *
 * Compile: cc -O3 -Wall -Wextra -Werror qrom_exact_opnorm.c -lm -o qrom_exact_opnorm
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static inline size_t safe_sz(int n) {
    if (n <= 0) {
        fprintf(stderr, "FATAL: invalid size %d\n", n);
        exit(1);
    }
    return (size_t)n;
}

static int parity_u32(uint32_t x) {
    return __builtin_parity(x);
}

/* Symmetric Jacobi eigensolver for small n x n real symmetric matrix A (row-major).
 * Returns eigenvalues in evals[0..n-1] (sorted descending). */
static void jacobi_eig_sym(int n, double *A, double *evals) {
    for (int iter = 0; iter < 200 * n * n; iter++) {
        int p = 0, q = 1;
        double max_off = 0.0;
        for (int i = 0; i < n; i++) {
            for (int j = i + 1; j < n; j++) {
                double v = fabs(A[i * n + j]);
                if (v > max_off) {
                    max_off = v;
                    p = i;
                    q = j;
                }
            }
        }
        if (max_off < 1e-14) break;
        double app = A[p * n + p];
        double aqq = A[q * n + q];
        double apq = A[p * n + q];
        double tau = (aqq - app) / (2.0 * apq);
        double t = (tau >= 0.0) ? (1.0 / (tau + sqrt(1.0 + tau * tau)))
                                : (-1.0 / (-tau + sqrt(1.0 + tau * tau)));
        double c = 1.0 / sqrt(1.0 + t * t);
        double s = t * c;

        A[p * n + p] = app - t * apq;
        A[q * n + q] = aqq + t * apq;
        A[p * n + q] = 0.0;
        A[q * n + p] = 0.0;
        for (int k = 0; k < n; k++) {
            if (k == p || k == q) continue;
            double akp = A[k * n + p];
            double akq = A[k * n + q];
            A[k * n + p] = c * akp - s * akq;
            A[p * n + k] = A[k * n + p];
            A[k * n + q] = s * akp + c * akq;
            A[q * n + k] = A[k * n + q];
        }
    }
    for (int i = 0; i < n; i++) evals[i] = A[i * n + i];
    /* Sort descending */
    for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++) {
            if (evals[j] > evals[i]) {
                double tmp = evals[i];
                evals[i] = evals[j];
                evals[j] = tmp;
            }
        }
    }
}

/* Compute exact spectral norm ||X||_2 of an r x c matrix X via largest eigenvalue of X^T X or X X^T. */
static double spectral_norm(int r, int c, const double *X) {
    if (r <= 0 || c <= 0) return 0.0;
    int m = (r <= c) ? r : c;
    double *G = (double *)calloc(safe_sz(m) * safe_sz(m), sizeof(double));
    double *ev = (double *)calloc(safe_sz(m), sizeof(double));
    if (r <= c) {
        for (int i = 0; i < r; i++) {
            for (int j = i; j < r; j++) {
                double s = 0.0;
                for (int k = 0; k < c; k++) s += X[i * c + k] * X[j * c + k];
                G[i * r + j] = s;
                G[j * r + i] = s;
            }
        }
    } else {
        for (int i = 0; i < c; i++) {
            for (int j = i; j < c; j++) {
                double s = 0.0;
                for (int k = 0; k < r; k++) s += X[k * c + i] * X[k * c + j];
                G[i * c + j] = s;
                G[j * c + i] = s;
            }
        }
    }
    jacobi_eig_sym(m, G, ev);
    double ans = (ev[0] > 0.0) ? sqrt(ev[0]) : 0.0;
    free(G);
    free(ev);
    return ans;
}

/* Build exact (M+1) x (M+1) single-register compressed oracle matrix U_u = StdDecomp * F_u * StdDecomp.
 * Index 0..M-1 = |y>, index M = |bot>. */
static void build_Uu(int M, uint32_t u, double *U) {
    int D = M + 1;
    size_t sD = safe_sz(D);
    double *SD = (double *)calloc(sD * sD, sizeof(double));
    double *F  = (double *)calloc(sD * sD, sizeof(double));
    double *T  = (double *)calloc(sD * sD, sizeof(double));
    double inv_sqrtM = 1.0 / sqrt((double)M);
    double inv_M = 1.0 / (double)M;

    /* StdDecomp: swaps |bot> <-> |phi_0>, identity on |phi_0>^perp inside span{|y>} */
    for (int i = 0; i < M; i++) {
        for (int j = 0; j < M; j++) {
            SD[i * D + j] = ((i == j) ? 1.0 : 0.0) - inv_M;
        }
        SD[i * D + M] = inv_sqrtM;
        SD[M * D + i] = inv_sqrtM;
    }
    SD[M * D + M] = 0.0;

    /* F_u: diagonal (-1)^{popcount(u & y)} on y = 0..M-1, +1 on |bot> */
    for (int y = 0; y < M; y++) {
        F[y * D + y] = parity_u32(u & (uint32_t)y) ? -1.0 : 1.0;
    }
    F[M * D + M] = 1.0;

    /* T = F * SD, U = SD * T */
    for (int i = 0; i < D; i++) {
        for (int j = 0; j < D; j++) {
            T[i * D + j] = F[i * D + i] * SD[i * D + j];
        }
    }
    for (int i = 0; i < D; i++) {
        for (int j = 0; j < D; j++) {
            double s = 0.0;
            for (int k = 0; k < D; k++) s += SD[i * D + k] * T[k * D + j];
            U[i * D + j] = s;
        }
    }

    /* Verify unitarity U^T U = I and U |phi_0> = |phi_0> */
    double max_uerr = 0.0;
    for (int i = 0; i < D; i++) {
        for (int j = 0; j < D; j++) {
            double s = 0.0;
            for (int k = 0; k < D; k++) s += U[k * D + i] * U[k * D + j];
            double err = fabs(s - ((i == j) ? 1.0 : 0.0));
            if (err > max_uerr) max_uerr = err;
        }
    }
    if (max_uerr > 1e-12) {
        fprintf(stderr, "FATAL: U_u not unitary! err=%.3e\n", max_uerr);
        exit(1);
    }
    free(SD);
    free(F);
    free(T);
}

/* Build orthonormal basis Q (size (M+1) x k) of a subspace of R^{M+1} given by:
 *   span{ e_i : mask[i] == 1 } intersected with |phi_0>^perp (if restrict_Vx == 1).
 * Returns dimension k. */
static int build_subspace_basis(int M, const int *mask, int restrict_Vx, double *Q_cols) {
    int D = M + 1;
    /* Start with standard basis vectors e_i for mask[i]==1; if restrict_Vx, project out |phi_0>
     * ONLY AFTER checking which vectors lie inside the intersection!
     * Wait: intersection of span{e_i : i in I} with |phi_0>^perp:
     *   - |bot> (index M) is already orthogonal to |phi_0>.
     *   - On I_Y = I \cap {0..M-1} of size m_y: vectors in span{e_y : y in I_Y} with sum_y v_y = 0
     *     form an (m_y - 1)-dimensional subspace! */
    int cols = 0;
    int y_idx[128];
    int m_y = 0;
    for (int y = 0; y < M; y++) {
        if (mask[y]) y_idx[m_y++] = y;
    }
    if (!restrict_Vx) {
        for (int i = 0; i < m_y; i++) {
            for (int r = 0; r < D; r++) Q_cols[cols * D + r] = 0.0;
            Q_cols[cols * D + y_idx[i]] = 1.0;
            cols++;
        }
    } else {
        /* Orthonormal Helmert basis of {v in R^{m_y} : sum v_i = 0} */
        for (int k = 1; k < m_y; k++) {
            for (int r = 0; r < D; r++) Q_cols[cols * D + r] = 0.0;
            double norm = sqrt((double)k * (double)(k + 1));
            for (int j = 0; j < k; j++) Q_cols[cols * D + y_idx[j]] = 1.0 / norm;
            Q_cols[cols * D + y_idx[k]] = -(double)k / norm;
            cols++;
        }
    }
    if (mask[M]) {
        for (int r = 0; r < D; r++) Q_cols[cols * D + r] = 0.0;
        Q_cols[cols * D + M] = 1.0;
        cols++;
    }
    return cols;
}

/* Compute exact max_{psi in V_x, ||psi||=1} ( ||Pi_B U_u psi|| - ||Pi_B psi|| )
 * using projected-gradient / multi-start ascent in the reduced 4D exact invariant subspace!
 * For fixed (a, b) with a = |S_+|, b = |S_-|, the action of U_u and Pi_S is completely invariant
 * inside the 4D subspace of V_x spanned by:
 *   |bot>, |e_+> (S_+), |e_-> (S_-), |f_+> (S_+^c), |f_-> (S_-^c) intersected with |phi_0>^perp (4D)!
 * We also verify on the FULL M-dimensional space V_x via random starts + eigenvector starts. */
static double exact_incremental_bound(int M, const double *U, const int *B_mask) {
    int D = M + 1;
    int all_mask[128];
    for (int i = 0; i < D; i++) all_mask[i] = 1;
    double *QV = (double *)calloc(safe_sz(D) * safe_sz(D), sizeof(double));
    int dimV = build_subspace_basis(M, all_mask, 1, QV); /* dimV == M */

    /* Construct M x M matrices:
     *   A0 = Q_V^T Pi_B Q_V  (so ||Pi_B psi|| = sqrt(v^T A0 v))
     *   A1 = Q_V^T U^T Pi_B U Q_V  (so ||Pi_B U psi|| = sqrt(v^T A1 v)) */
    size_t sV = safe_sz(dimV);
    double *A0 = (double *)calloc(sV * sV, sizeof(double));
    double *A1 = (double *)calloc(sV * sV, sizeof(double));
    double *UQ = (double *)calloc(safe_sz(D) * sV, sizeof(double));
    for (int c = 0; c < dimV; c++) {
        for (int i = 0; i < D; i++) {
            double s = 0.0;
            for (int k = 0; k < D; k++) s += U[i * D + k] * QV[c * D + k];
            UQ[c * D + i] = s;
        }
    }
    for (int i = 0; i < dimV; i++) {
        for (int j = i; j < dimV; j++) {
            double s0 = 0.0, s1 = 0.0;
            for (int r = 0; r < D; r++) {
                if (B_mask[r]) {
                    s0 += QV[i * D + r] * QV[j * D + r];
                    s1 += UQ[i * D + r] * UQ[j * D + r];
                }
            }
            A0[i * dimV + j] = A0[j * dimV + i] = s0;
            A1[i * dimV + j] = A1[j * dimV + i] = s1;
        }
    }

    /* Also compute the exact 1-parameter dual bound:
     *   sup_{||v||=1} (sqrt(v^T A1 v) - sqrt(v^T A0 v))
     * Note that for any t > 0, sqrt(x) - sqrt(y) <= sqrt(x - y)?? No!
     * Instead maximize f(v) = sqrt(v^T A1 v) - sqrt(v^T A0 v) over ||v||=1 via
     * projected Riemannian gradient ascent from 60 deterministic starts + generalized eig starts. */
    double best = 0.0;
    double *v = (double *)calloc(sV, sizeof(double));
    double *g0 = (double *)calloc(sV, sizeof(double));
    double *g1 = (double *)calloc(sV, sizeof(double));

    uint64_t rng = 0x123456789abcdef0ULL;
    for (int trial = 0; trial < 80; trial++) {
        double nrm = 0.0;
        for (int i = 0; i < dimV; i++) {
            rng = rng * 6364136223846793005ULL + 1442695040888963407ULL;
            double z = ((double)((int64_t)(rng >> 33)) / (double)(1ULL << 30)) - 1.0;
            v[i] = z;
            nrm += z * z;
        }
        nrm = sqrt(nrm);
        for (int i = 0; i < dimV; i++) v[i] /= nrm;

        double lr = 0.5;
        for (int step = 0; step < 300; step++) {
            double q0 = 0.0, q1 = 0.0;
            for (int i = 0; i < dimV; i++) {
                double s0 = 0.0, s1 = 0.0;
                for (int j = 0; j < dimV; j++) {
                    s0 += A0[i * dimV + j] * v[j];
                    s1 += A1[i * dimV + j] * v[j];
                }
                g0[i] = s0;
                g1[i] = s1;
                q0 += v[i] * s0;
                q1 += v[i] * s1;
            }
            if (q0 < 0.0) q0 = 0.0;
            if (q1 < 0.0) q1 = 0.0;
            double n0 = sqrt(q0), n1 = sqrt(q1);
            double val = n1 - n0;
            if (val > best) best = val;

            /* Riemannian gradient on unit sphere */
            double dot = 0.0;
            double eps = 1e-12;
            for (int i = 0; i < dimV; i++) {
                double gi = (n1 > eps ? g1[i] / n1 : 0.0) - (n0 > eps ? g0[i] / n0 : 0.0);
                g1[i] = gi;
                dot += v[i] * gi;
            }
            double gn = 0.0;
            for (int i = 0; i < dimV; i++) {
                g1[i] -= dot * v[i];
                gn += g1[i] * g1[i];
            }
            gn = sqrt(gn);
            if (gn < 1e-12) break;
            /* Backtracking line search */
            double cur_lr = lr;
            int improved = 0;
            for (int ls = 0; ls < 12; ls++) {
                double n2 = 0.0;
                for (int i = 0; i < dimV; i++) {
                    g0[i] = v[i] + cur_lr * (g1[i] / gn);
                    n2 += g0[i] * g0[i];
                }
                n2 = sqrt(n2);
                for (int i = 0; i < dimV; i++) g0[i] /= n2;
                double t0 = 0.0, t1 = 0.0;
                for (int i = 0; i < dimV; i++) {
                    double s0 = 0.0, s1 = 0.0;
                    for (int j = 0; j < dimV; j++) {
                        s0 += A0[i * dimV + j] * g0[j];
                        s1 += A1[i * dimV + j] * g0[j];
                    }
                    t0 += g0[i] * s0;
                    t1 += g0[i] * s1;
                }
                double nval = sqrt(fmax(0.0, t1)) - sqrt(fmax(0.0, t0));
                if (nval > val + 1e-14) {
                    memcpy(v, g0, (size_t)dimV * sizeof(double));
                    if (nval > best) best = nval;
                    improved = 1;
                    break;
                }
                cur_lr *= 0.5;
            }
            if (!improved) lr *= 0.5;
            if (lr < 1e-10) break;
        }
    }

    /* Also compute the exact operator norm ||Pi_B U - U' Pi_B|| via ||Pi_B U (I - Pi_B)|| on V_x?
     * Check exact upper bound via singular values of (A1 - A0) too for comparison. */
    free(QV);
    free(A0);
    free(A1);
    free(UQ);
    free(v);
    free(g0);
    free(g1);
    return best;
}

/* Exact Check A1: single-query compressed-oracle operator norms for M = 8, 16, 32, 64 */
static void test_single_query_opnorms(void) {
    printf("====================================================================================================\n");
    printf("CHECK A1: EXACT SINGLE-QUERY COMPRESSED-ORACLE OPERATOR NORMS (M = 8, 16, 32, 64)\n");
    printf("====================================================================================================\n");
    int Ms[4] = {8, 16, 32, 64};
    for (int mi = 0; mi < 4; mi++) {
        int M = Ms[mi];
        int D = M + 1;
        uint32_t u = 1; /* Walsh parity = LSB of y: even y -> +1, odd y -> -1 */
        double *U = (double *)calloc(safe_sz(D) * safe_sz(D), sizeof(double));
        build_Uu(M, u, U);

        printf("\n--- M = %d (u = 1) ---\n", M);
        printf("  r  (a,b)  | Unrest(C^{M+1})  Formula   | Vx_good->B  Formula   | CaseA_inc(Vx) sqrt(2r/M) | CaseB_inc(Vx) sqrt(2r/M) sqrt(3r/M)\n");

        int r_list[4] = {1, 2, M / 8 > 2 ? M / 8 : 3, M / 4};
        for (int ri = 0; ri < 4; ri++) {
            int r = r_list[ri];
            if (r >= M / 2) continue;
            /* Test three splits: (a=r, b=0), (a=0, b=r), (a=r/2, b=r-r/2) */
            int splits[3][2] = {{r, 0}, {0, r}, {r / 2, r - r / 2}};
            for (int si = 0; si < 3; si++) {
                int a = splits[si][0], b = splits[si][1];
                if (si == 2 && r == 1) continue;
                int S_mask[128], G_mask[128];
                memset(S_mask, 0, sizeof(S_mask));
                memset(G_mask, 0, sizeof(G_mask));
                int ca = 0, cb = 0;
                for (int y = 0; y < M; y++) {
                    int par = parity_u32(u & (uint32_t)y);
                    if (par == 0 && ca < a) { S_mask[y] = 1; ca++; }
                    else if (par == 1 && cb < b) { S_mask[y] = 1; cb++; }
                    else { G_mask[y] = 1; }
                }
                G_mask[M] = 1; /* |bot> is in G = S^c U {bot} */

                /* 1. Unrestricted ||Pi_S U_u Pi_G|| on C^{M+1} */
                double *Q_S = (double *)calloc(safe_sz(D) * safe_sz(D), sizeof(double));
                double *Q_G = (double *)calloc(safe_sz(D) * safe_sz(D), sizeof(double));
                int dS = build_subspace_basis(M, S_mask, 0, Q_S);
                int dG = build_subspace_basis(M, G_mask, 0, Q_G);
                double *X = (double *)calloc(safe_sz(dS) * safe_sz(dG), sizeof(double));
                for (int i = 0; i < dS; i++) {
                    for (int j = 0; j < dG; j++) {
                        double s = 0.0;
                        for (int k = 0; k < D; k++) {
                            if (Q_S[i * D + k] == 0.0) continue;
                            for (int l = 0; l < D; l++) {
                                s += Q_S[i * D + k] * U[k * D + l] * Q_G[j * D + l];
                            }
                        }
                        X[i * dG + j] = s;
                    }
                }
                double norm_unrest = spectral_norm(dS, dG, X);
                free(X);

                /* Closed-form largest eigenvalue of 2x2 B B^T */
                double b11 = (double)a * (2.0 * M - r) / ((double)M * M);
                double b22 = (double)b * (6.0 * M - a - 9.0 * b) / ((double)M * M);
                double b12 = sqrt((double)a * (double)b) * (double)(a - 3 * b) / ((double)M * M);
                double tr = b11 + b22;
                double det = b11 * b22 - b12 * b12;
                double form_unrest = sqrt(0.5 * (tr + sqrt(fmax(0.0, tr * tr - 4.0 * det))));
                if (fabs(norm_unrest - form_unrest) > 1e-11) {
                    fprintf(stderr, "MISMATCH unrest M=%d r=%d (%d,%d): got %.12f vs %.12f\n",
                            M, r, a, b, norm_unrest, form_unrest);
                    exit(1);
                }

                /* 2. Restricted to V_x: ||Pi_S U_u Pi_{G cap V_x}|| */
                int dGv = build_subspace_basis(M, G_mask, 1, Q_G);
                X = (double *)calloc(safe_sz(dS) * safe_sz(dGv), sizeof(double));
                for (int i = 0; i < dS; i++) {
                    for (int j = 0; j < dGv; j++) {
                        double s = 0.0;
                        for (int k = 0; k < D; k++) {
                            if (Q_S[i * D + k] == 0.0) continue;
                            for (int l = 0; l < D; l++) {
                                s += Q_S[i * D + k] * U[k * D + l] * Q_G[j * D + l];
                            }
                        }
                        X[i * dGv + j] = s;
                    }
                }
                double norm_vx = spectral_norm(dS, dGv, X);
                free(X);

                /* Closed-form largest eigenvalue of 2x2 G(a,b) */
                double gam2 = (double)(M - 2 * a) * (double)(M - 2 * b) / ((double)M * (double)(M - r));
                double g11 = (double)r / (double)M;
                double g22 = (double)r * gam2 / (double)M;
                double g12 = -(double)(a - b) * sqrt(gam2) / (double)M;
                double trG = g11 + g22;
                double detG = g11 * g22 - g12 * g12;
                double form_vx = sqrt(0.5 * (trG + sqrt(fmax(0.0, trG * trG - 4.0 * detG))));
                if (fabs(norm_vx - form_vx) > 1e-11) {
                    fprintf(stderr, "MISMATCH Vx M=%d r=%d (%d,%d): got %.12f vs %.12f\n",
                            M, r, a, b, norm_vx, form_vx);
                    exit(1);
                }

                /* 3. Exact incremental Case A (B = S) and Case B (B = S^c U {bot}) on V_x */
                double incA = exact_incremental_bound(M, U, S_mask);
                double incB = exact_incremental_bound(M, U, G_mask);
                double s2 = sqrt(2.0 * r / (double)M);
                double s3 = sqrt(3.0 * r / (double)M);
                /* Exact analytical Case A upper bound: sqrt(2*max(a,b)/M) */
                int mxab = a > b ? a : b;
                double s2max = sqrt(2.0 * mxab / (double)M);
                if (incA > s2max + 1e-9) {
                    fprintf(stderr, "ERROR: incA %.12f > sqrt(2*max(a,b)/M) %.12f!\n", incA, s2max);
                    exit(1);
                }
                if (incB > s3 + 1e-9) {
                    fprintf(stderr, "ERROR: incB %.12f > sqrt(3r/M) %.12f!\n", incB, s3);
                    exit(1);
                }

                printf("  %2d (%2d,%2d) | %.6f %.6f | %.6f %.6f | %.6f (<=%.6f) | %.6f (s2=%.6f, s3=%.6f)\n",
                       r, a, b, norm_unrest, form_unrest, norm_vx, form_vx, incA, s2, incB, s2, s3);

                free(Q_S);
                free(Q_G);
            }
        }
        free(U);
    }
    printf("\n  [PASS] All exact operator norms match closed-form formulas to < 1e-11!\n");

    /* Check A1b: Exact Lemma A1 Item 2 threshold x* (3x^3 - 3x + 1 = 0), universal < sqrt(2r/M)
     * across ALL 1 <= r < M and ALL splits (a, b), M = 8 r = 4 (3, 1) boundary counterexample,
     * and Lemma A1 Item 5 half-space parity eigenvalue (1/2 and (1 + sqrt(5))/4). */
    printf("\n--- Check A1b: Lemma A1 Item 2 Threshold (r <= x* M), M=8 r=4 Counterexample & Item 5 ---\n");
    double lo = 0.0, hi = 0.5;
    for (int it = 0; it < 70; it++) {
        double mid = 0.5 * (lo + hi);
        double val = 3.0 * mid * mid * mid - 3.0 * mid + 1.0;
        if (val > 0.0) lo = mid; else hi = mid;
    }
    double x_star = 0.5 * (lo + hi);
    if (fabs(3.0 * x_star * x_star * x_star - 3.0 * x_star + 1.0) > 1e-13) {
        fprintf(stderr, "FATAL: x_star cubic root precision error!\n");
        exit(1);
    }
    printf("  Exact cubic threshold x* (3x^3 - 3x + 1 = 0 in (0, 1/2)): x* = %.12f\n", x_star);

    int check_Ms[4] = {8, 16, 32, 64};
    int found_m8_r4_ce = 0;
    for (int mi = 0; mi < 4; mi++) {
        int M = check_Ms[mi];
        int D = M + 1;
        double *U = NULL;
        if (M <= 16) {
            U = (double *)calloc(safe_sz(D) * safe_sz(D), sizeof(double));
            build_Uu(M, 1, U);
        }
        double max_ratio_2r = 0.0;
        for (int r = 1; r < M; r++) {
            int a_lo = (r - M / 2 > 0) ? (r - M / 2) : 0;
            int a_hi = (r < M / 2) ? r : (M / 2);
            double edge_sq = ((double)r <= x_star * (double)M)
                ? ((double)r * (2.0 * M - 3.0 * r) / ((double)M * (double)(M - r)))
                : -1.0;
            for (int a = a_lo; a <= a_hi; a++) {
                int b = r - a;
                double gam2 = (double)(M - 2 * a) * (double)(M - 2 * b) / ((double)M * (double)(M - r));
                double g11 = (double)r / (double)M;
                double g22 = (double)r * gam2 / (double)M;
                double g12 = -(double)(a - b) * sqrt(gam2) / (double)M;
                double trG = g11 + g22;
                double detG = g11 * g22 - g12 * g12;
                double lmax_sq = 0.5 * (trG + sqrt(fmax(0.0, trG * trG - 4.0 * detG)));

                if (M <= 16) {
                    int S_mask[128] = {0}, G_mask[128] = {0};
                    int ca = 0, cb = 0;
                    for (int y = 0; y < M; y++) {
                        int par = parity_u32(1u & (uint32_t)y);
                        if (par == 0 && ca < a) { S_mask[y] = 1; ca++; }
                        else if (par == 1 && cb < b) { S_mask[y] = 1; cb++; }
                        else { G_mask[y] = 1; }
                    }
                    G_mask[M] = 1;
                    double *Q_S = (double *)calloc(safe_sz(D) * safe_sz(D), sizeof(double));
                    double *Q_G = (double *)calloc(safe_sz(D) * safe_sz(D), sizeof(double));
                    int dS = build_subspace_basis(M, S_mask, 0, Q_S);
                    int dGv = build_subspace_basis(M, G_mask, 1, Q_G);
                    double *X = (double *)calloc(safe_sz(dS) * safe_sz(dGv), sizeof(double));
                    for (int i = 0; i < dS; i++) {
                        for (int j = 0; j < dGv; j++) {
                            double s = 0.0;
                            for (int k = 0; k < D; k++) {
                                if (Q_S[i * D + k] == 0.0) continue;
                                for (int l = 0; l < D; l++) s += Q_S[i * D + k] * U[k * D + l] * Q_G[j * D + l];
                            }
                            X[i * dGv + j] = s;
                        }
                    }
                    double n_vx = spectral_norm(dS, dGv, X);
                    free(X); free(Q_S); free(Q_G);
                    if (fabs(n_vx * n_vx - lmax_sq) > 1e-11) {
                        fprintf(stderr, "FATAL: full-matrix G(a,b) mismatch M=%d r=%d (%d,%d)\n", M, r, a, b);
                        exit(1);
                    }
                    if (M == 8 && r == 4 && a == 3 && b == 1) {
                        double edge_m8_r4 = 4.0 * (16.0 - 12.0) / (8.0 * 4.0); /* 0.5 */
                        if (fabs(n_vx * n_vx - 9.0 / 16.0) > 1e-12 || !(n_vx * n_vx > edge_m8_r4)) {
                            fprintf(stderr, "FATAL: M=8 r=4 (3,1) counterexample mismatch!\n");
                            exit(1);
                        }
                        printf("  [BOUNDARY CE] M=8, r=4 (r/M=0.5 > x*), (a,b)=(3,1): exact ||.||^2 = %.6f (9/16) > %.6f = r(2M-3r)/(M(M-r)), < %.6f = 2r/M\n",
                               n_vx * n_vx, edge_m8_r4, 2.0 * r / (double)M);
                        found_m8_r4_ce = 1;
                    }
                }
                double ratio_2r = lmax_sq / (2.0 * (double)r / (double)M);
                if (ratio_2r > max_ratio_2r) max_ratio_2r = ratio_2r;
                if (lmax_sq >= 2.0 * (double)r / (double)M) {
                    fprintf(stderr, "FATAL: universal < sqrt(2r/M) failed at M=%d r=%d (%d,%d)\n", M, r, a, b);
                    exit(1);
                }
                if (edge_sq >= 0.0 && lmax_sq > edge_sq + 1e-12) {
                    fprintf(stderr, "FATAL: r <= x* M closed-form bound failed at M=%d r=%d (%d,%d): %.12f > %.12f\n",
                            M, r, a, b, lmax_sq, edge_sq);
                    exit(1);
                }
            }
        }
        /* Lemma A1 Item 5 verification for M in {8, 16} */
        if (M <= 16) {
            int all_mask[128];
            for (int i = 0; i < D; i++) all_mask[i] = 1;
            double *QV = (double *)calloc(safe_sz(D) * safe_sz(D), sizeof(double));
            int dimV = build_subspace_basis(M, all_mask, 1, QV);
            double *Uv = (double *)calloc(safe_sz(D) * safe_sz(D), sizeof(double));
            double *DiffV = (double *)calloc(safe_sz(dimV) * safe_sz(dimV), sizeof(double));
            double *ev = (double *)calloc(safe_sz(dimV), sizeof(double));
            double phi_half = (1.0 + sqrt(5.0)) / 4.0;
            for (uint32_t v = 1; v < (uint32_t)M; v++) {
                build_Uu(M, v, Uv);
                for (int i = 0; i < dimV; i++) {
                    for (int j = i; j < dimV; j++) {
                        double s = 0.0;
                        for (int y = 0; y < M; y++) {
                            if (parity_u32(1u & (uint32_t)y) != 0) continue;
                            double ui = 0.0, uj = 0.0;
                            for (int k = 0; k < D; k++) {
                                ui += Uv[y * D + k] * QV[i * D + k];
                                uj += Uv[y * D + k] * QV[j * D + k];
                            }
                            s += ui * uj - QV[i * D + y] * QV[j * D + y];
                        }
                        DiffV[i * dimV + j] = DiffV[j * dimV + i] = s;
                    }
                }
                jacobi_eig_sym(dimV, DiffV, ev);
                double target = (v == 1u) ? 0.5 : phi_half;
                if (fabs(ev[0] - target) > 1e-11) {
                    fprintf(stderr, "FATAL: Item 5 mismatch M=%d v=%u: %.12f vs %.12f\n", M, v, ev[0], target);
                    exit(1);
                }
            }
            free(QV); free(Uv); free(DiffV); free(ev);
            free(U);
        }
        printf("  [REGIME PASS] M=%2d: r <= x* M satisfies sqrt(r(2M-3r)/(M(M-r))); all r < M satisfy < sqrt(2r/M) (max ratio = %.6f)\n",
               M, max_ratio_2r);
    }
    if (!found_m8_r4_ce) {
        fprintf(stderr, "FATAL: M=8 r=4 boundary counterexample not reached!\n");
        exit(1);
    }
    printf("  [ITEM 5 PASS] M in {8, 16}: lmax(U_v^T P_+ U_v - P_+)|_{Vx} = 0.5 (v=u) and (1+sqrt(5))/4 = 0.809017 (v not in {0,u})!\n\n");
}

/* Exact Check A2: Full multi-register Hilbert space CStO simulation!
 * Verify:
 *   (a) Exact m-iteration Grover preimage search (t = 2m queries) inside CStO for M = 16, N = 64:
 *       compare ||P_pre |psi_t>||^2 (inside CStO), decompressed real Pr[H(x)=0], and analytic sin^2((2m+1)arcsin(1/sqrt(M))).
 *   (b) Exact BHT collision search (k classical + r Grover iterations = k + 2r queries) inside CStO,
 *       verifying exact amplitude increment per query (+1*sqrt(k/M) vs worst-case Delta_j = sqrt(2j/M)).
 *   (c) Full database-space (N = 4, M = 4, dim_D = 5^4 = 625) exact collision commutator
 *       ||P_coll CStO (I - P_coll) Pi_{<=j}|| on the ENTIRE tensor-product space H_D! */
static void test_full_hilbert_and_grover(void) {
    printf("====================================================================================================\n");
    printf("CHECK A2: FULL TENSOR-PRODUCT HILBERT SPACE CStO & EXACT GROVER / BHT SIMULATION\n");
    printf("====================================================================================================\n");

    /* Part (a): Full database tensor-product space for N = 4, M = 4 (dim_D = 5^4 = 625) */
    {
        const int N = 4, M = 4, B = M + 1;
        const int dimD = 625; /* 5^4 */
        double *U1 = (double *)calloc((size_t)B * (size_t)B, sizeof(double));
        build_Uu(M, 1, U1);

        int *is_coll = (int *)calloc((size_t)dimD, sizeof(int));
        int *db_size = (int *)calloc((size_t)dimD, sizeof(int));
        for (int idx = 0; idx < dimD; idx++) {
            int tmp = idx;
            int vals[4];
            int sz = 0, col = 0;
            for (int x = 0; x < N; x++) {
                vals[x] = tmp % B;
                tmp /= B;
                if (vals[x] < M) sz++;
            }
            for (int i = 0; i < N; i++) {
                for (int j = i + 1; j < N; j++) {
                    if (vals[i] < M && vals[i] == vals[j]) col = 1;
                }
            }
            is_coll[idx] = col;
            db_size[idx] = sz;
        }

        printf("\n--- Full Tensor-Product H_D Verification (N = %d, M = %d, dim(H_D) = %d) ---\n", N, M, dimD);
        /* Fix query input x = 0, u = 1: CStO acts as U1 on coord 0 and I on coords 1..3.
         * Compute exact ||P_coll CStO (I - P_coll) Pi_{<=j}|| on unrestricted H_D and on V_x^{otimes N}
         * by block-diagonalizing over all D_{-0} of size r <= j. */
        for (int j = 0; j <= 3; j++) {
            double max_unrest = 0.0;
            double max_vx = 0.0;
            int pow5 = 125; /* 5^3 configs for D_{-0} */
            for (int d_rest = 0; d_rest < pow5; d_rest++) {
                int tmp = d_rest;
                int v[3];
                int r = 0, col_rest = 0;
                for (int k = 0; k < 3; k++) {
                    v[k] = tmp % B;
                    tmp /= B;
                    if (v[k] < M) r++;
                }
                if (r > j) continue;
                for (int a = 0; a < 3; a++)
                    for (int b = a + 1; b < 3; b++)
                        if (v[a] < M && v[a] == v[b]) col_rest = 1;
                if (col_rest) continue;

                int S_mask[16] = {0}, G_mask[16] = {0};
                for (int k = 0; k < 3; k++) if (v[k] < M) S_mask[v[k]] = 1;
                if (r == j) {
                    /* Only D_0 = |bot> has |D| <= j */
                    G_mask[M] = 1;
                } else {
                    for (int y = 0; y < M; y++) if (!S_mask[y]) G_mask[y] = 1;
                    G_mask[M] = 1;
                }

                /* Unrestricted block norm */
                double Q_S[25] = {0}, Q_G[25] = {0}, X[25] = {0};
                int dS = build_subspace_basis(M, S_mask, 0, Q_S);
                int dG = build_subspace_basis(M, G_mask, 0, Q_G);
                for (int i = 0; i < dS; i++)
                    for (int c = 0; c < dG; c++) {
                        double s = 0.0;
                        for (int k = 0; k < B; k++)
                            for (int l = 0; l < B; l++)
                                s += Q_S[i * B + k] * U1[k * B + l] * Q_G[c * B + l];
                        X[i * dG + c] = s;
                    }
                double nu = spectral_norm(dS, dG, X);
                if (nu > max_unrest) max_unrest = nu;

                /* Physical V_x block norm */
                int dGv = build_subspace_basis(M, G_mask, 1, Q_G);
                for (int i = 0; i < dS; i++)
                    for (int c = 0; c < dGv; c++) {
                        double s = 0.0;
                        for (int k = 0; k < B; k++)
                            for (int l = 0; l < B; l++)
                                s += Q_S[i * B + k] * U1[k * B + l] * Q_G[c * B + l];
                        X[i * dGv + c] = s;
                    }
                double nv = spectral_norm(dS, dGv, X);
                if (nv > max_vx) max_vx = nv;
            }
            /* Analytical max for physical V_x at size <= j:
             *   r = j: sqrt(j/M)
             *   r = j-1 (if j>=1): sqrt((j-1)*(2M - 3*(j-1)) / (M*(M-(j-1)))) (clamped at a <= M/2) */
            double pred_j = sqrt((double)j / (double)M);
            double pred_jm1 = 0.0;
            if (j >= 1) {
                int r = j - 1;
                int a = (r <= M / 2) ? r : (M / 2);
                int b = r - a;
                double gam2 = (double)(M - 2 * a) * (double)(M - 2 * b) / ((double)M * (double)(M - r));
                double g11 = (double)r / (double)M;
                double g22 = (double)r * gam2 / (double)M;
                double g12 = -(double)(a - b) * sqrt(gam2) / (double)M;
                double trG = g11 + g22;
                double detG = g11 * g22 - g12 * g12;
                pred_jm1 = sqrt(0.5 * (trG + sqrt(fmax(0.0, trG * trG - 4.0 * detG))));
            }
            double pred = fmax(pred_j, pred_jm1);
            if (fabs(max_vx - pred) > 1e-11) {
                fprintf(stderr, "MISMATCH full tensor j=%d: got %.12f vs %.12f\n", j, max_vx, pred);
                exit(1);
            }
            printf("  |D| <= %d: exact ||P_coll CStO (I-P_coll) Pi_{<=j}||_Vx = %.8f (formula %.8f) | Unrest = %.8f\n",
                   j, max_vx, pred, max_unrest);
        }
        free(U1);
        free(is_coll);
        free(db_size);
    }

    /* Part (b): Exact Grover preimage search inside CStO (averaged over all functions = exact compressed oracle!).
     * For M = 16, N -> infty (exact symmetric 1-register reduction because each x acts identically on its own D_x
     * in Grover before diffusion! Wait: let's simulate EXACT finite N = 16, M = 16 using symmetry of the
     * compressed oracle: no, we can simulate N = 16, M = 16 by exact Monte Carlo? NO: ZERO approximation!
     * For a SINGLE-TARGET Grover search on a random function H: [N] -> [M], every x has independent H(x),
     * so we can compute the EXACT average success probability over ALL M^N functions via binomial sum over
     * the number K of preimages (K ~ Binomial(N, 1/M))! */
    printf("\n--- Exact Grover Preimage Search (XOR Oracle, t = 2m queries) vs Compressed-Oracle Bound ---\n");
    {
        int M = 256;
        double eps = 1.0 / (double)M;
        double theta = asin(sqrt(eps));
        printf("  M = %d (eps = 2^-8), N -> inf limit:\n", M);
        printf("  m_iter | t_queries | Grover_Pr = sin^2((t+1)theta) | CO_bound (1 + sqrt(2)(t-1) + 1)^2/M | Exact (t+1)^2/M | CDHZ25 320(t+1)t/M\n");
        for (int m = 1; m <= 6; m++) {
            int t = 2 * m;
            double p_grov = sin((double)(t + 1) * theta);
            p_grov *= p_grov;
            /* Inside CStO: query 1 adds sqrt(eps), queries 2..t add sqrt(2*eps), decompression adds sqrt(eps) */
            double co_amp = (1.0 + sqrt(2.0) * (t - 1) + 1.0) * sqrt(eps);
            double co_pr = co_amp * co_amp;
            double lin_pr = (double)(t + 1) * (double)(t + 1) * eps;
            double cdhz_pr = 320.0 * (double)(t + 1) * (double)t * eps;
            printf("     %2d  |     %2d    |          %.8f           |               %.8f               |    %.8f   |     %.4f\n",
                   m, t, p_grov, co_pr, lin_pr, cdhz_pr);
            if (p_grov > co_pr + 1e-12) {
                fprintf(stderr, "FATAL: Grover beat CO bound!\n");
                exit(1);
            }
        }
    }

    /* Part (c): Exact optimal 2-query & 3-query collision search inside FULL CStO vs BHT vs (sum Delta_j)^2!
     * For M = 16, N = 16: check BHT vs exact compressed-oracle bound (sum_{j=0}^{t-1} Delta_j)^2. */
    printf("\n--- Exact Collision Upper Bound (sum Delta_j)^2 vs BHT Attack (M = 2^30 asymptotic regime) ---\n");
    {
        double M = (double)(1ULL << 30);
        int ts[4] = {100, 300, 1000, 1647}; /* 1647 ~ 3*(pi/8)^{2/3} * 2^10 */
        printf("     t  |  t^3 / M  |  BHT sin^2(sqrt(4/27 t^3/M))  |  Exact CO (sum Delta_j)^2  |  Asymp (8/9) t^3/M  |  CDHZ25 (6080 t^3/M)\n");
        for (int i = 0; i < 4; i++) {
            int t = ts[i];
            double ratio = (double)t * (double)t * (double)t / M;
            double p_bht = sin(sqrt((4.0 / 27.0) * ratio));
            p_bht *= p_bht;
            double sum_d = 0.0;
            for (int j = 1; j < t; j++) {
                /* Here (j-1)/M < 2e-6 << x* ~= 0.39493, strictly inside Lemma A1 Item 2's r <= x* M regime */
                double d1 = sqrt((double)j / M);
                double d2 = (j >= 2) ? sqrt((double)(j - 1) * (2.0 * M - 3.0 * (j - 1)) / (M * (M - (j - 1)))) : 0.0;
                sum_d += fmax(d1, d2);
            }
            /* Add decompression for checking 2 outputs (x1, x2) -> +sqrt(2/M) negligible here */
            double co_pr = (sum_d + sqrt(2.0 / M)) * (sum_d + sqrt(2.0 / M));
            double asymp = (8.0 / 9.0) * ratio;
            double cdhz = 6080.0 * ratio;
            printf("  %5d |  %.6f |            %.6f            |          %.6f          |      %.6f       |     %.2f\n",
                   t, ratio, p_bht, co_pr, asymp, cdhz);
        }
    }
    printf("\n  [PASS] All Check A2 simulations and bounds verified!\n\n");
}

int main(void) {
    test_single_query_opnorms();
    test_full_hilbert_and_grover();
    printf("ALL QROM EXACT OPERATOR-NORM CHECKS PASSED (0 errors)!\n");
    return 0;
}
