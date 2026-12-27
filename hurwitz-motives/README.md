# Pillar 1: Hurwitz-Parseval Motives, Exact Picard-19 K3 Surfaces, and Rigid Calabi-Yau Threefolds

## Plain-English Motivation

Given a finite prime field $\mathbb{F}_p$, how many degree-$D$ rational maps $\mathbb{P}^1 \to \mathbb{P}^1$ have prescribed ramification patterns over $\{0, 1, \infty\}$? Counting these maps (Hurwitz spaces) is a classical bridge between combinatorics, Galois theory, and arithmetic geometry.

For degree $D = 3$, the counts are elementary polynomials in $p$ and quadratic characters. At degree $D = 4$ and $D = 5$, deep arithmetic geometry suddenly enters: the point counts are governed by explicit elliptic curves, **three distinct non-CM K3 surfaces of exact geometric Picard number $\rho = 19$**, and a **rigid Calabi-Yau threefold** whose point counts are controlled unconditionally by the unique weight-4 level-6 modular form $f_{4,6}(\tau) = \eta(\tau)^2 \eta(2\tau)^2 \eta(3\tau)^2 \eta(6\tau)^2$.

This directory contains self-contained exact algebraic verifiers (pure Python 3 standard library) and strict C point-counting certificates (`-O3 -Wall -Wextra -Werror`) proving every headline result below.

## One-Command Reproduction

```bash
./verify.sh
```

Runs in ~4 seconds with zero external Python packages, regenerating and byte-checking the multithreaded $D = 5$ strata table and verifying all 10 master suites plus the Ribet $\mathbb{Q}$-curve K3 certificate.

---

## Certified Results

### 1. Three Non-CM Elliptic K3 Surfaces with Exact Geometric Picard Number $\rho = 19$

Proving $\rho(S_{\overline{\mathbb{Q}}}) = 19$ requires two halves: an explicit rank-19 Néron-Severi sublattice of nonzero discriminant ($\rho \ge 19$) and van Luijk's two-prime Artin-Tate obstruction showing that $\rho(\overline{S}_{p_1}) = \rho(\overline{S}_{p_2}) = 20$ carry incompatible discriminant square classes in $\mathbb{Q}^\times / (\mathbb{Q}^\times)^2$ ($\rho \le 19$). All three proofs invoke Milne (*Ann. of Math.* 102 (1975), Theorem 6.1), Artin-Swinnerton-Dyer (*Invent. Math.* 20 (1973)), Liu-Lorenzini-Raynaud (*Invent. Math.* 159 (2005), Theorem 1), and van Luijk (*Algebra & Number Theory* 1 (2007), Proposition 2.2, Corollary 2.3, and Section 3).

| K3 Surface | Kodaira Singular Fibers ($\chi = 24$) | Bad Primes | Rank-19 Lower Bound | Van Luijk Prime Pair $(p_1, p_2)$ | Squarefree Discriminant Classes | Exact Picard Number |
| :--- | :--- | :---: | :--- | :---: | :---: | :---: |
| **$S_{K20}$** | $II + I_2 + I_3 + 2 I_4 + I_3^*$ | $\{2, 3, 5, 11, 41\}$ | Trivial rank $18$ + section $P_i = (0, i c_0(b_0))$ of exact Shioda height $h(P_i) = +1$, $\det \mathrm{NS}_{19} = +384$ | $(7, 13)$ | $-6 \not\equiv -3$ | **$\rho = 19$** (unconditional) |
| **$S_{K50}$** | $I_6 + IV + I_5 + 3 I_3$ | $\{2, 3, 5\}$ | Trivial rank $19$ directly from singular fibers ($\det L_{\mathrm{triv}} = +2430 = 9^2 \cdot 30$; bonus $\mathbb{Q}(\sqrt{-3})$ 3-torsion section $T_3$) | $(11, 17)$ | $-35 \not\equiv -59$ | **$\rho = 19$** (unconditional) |
| **$S_{221, 5}^-$** (Ribet $\mathbb{Q}$-curve) | $I_2(0) + I_4(-1) + I_4(-2) + I_6(\infty) + 3 I_2(g_3) + 2 I_1(g_2)$ | $\{2, 5\}$ (good at $p = 3$!) | Trivial rank $17$ + 2-torsion $T_2$ + orthogonal sections $h(P_0) = +5/3$, $h(P_{\sqrt{5}}) = +3/2$ (verified via Hensel formal node center $x_{\mathrm{node}}(-2+s) = -4 + 4s - \frac{3}{2}s^2 - s^3 + \dots$ and $h(P_{\sqrt{5}} + T_2) = +3/2$), $|\det L_{19}| = 960 = 8^2 \cdot 15$ | $(3, 13)$ (or $(11, 13)$; 7 distinct classes verified) | $-35 \not\equiv -30$ (`35, 435, 30, 195, 915, 10, 5`) | **$\rho = 19$** (unconditional) |

*Note on cohomology notation:* For each surface $S$, the specialized Néron-Severi subspace $V_{19} = \mathrm{sp}_p(\mathrm{NS}_{19}) \otimes \mathbb{Q}_\ell(-1) \subset H^2_{\mathrm{\acute{e}t}}(S_{\overline{\mathbb{F}}_p}, \mathbb{Q}_\ell)$ carries Frobenius eigenvalues in $\{\pm p\}$, and its orthogonal complement $T_3 = V_{19}^\perp$ has exact degree-3 Weil polynomial $(T - e_3 p)(T^2 - b_p T + p^2)$ verified over $\mathbb{F}_p$, $\mathbb{F}_{p^2}$, and overdetermined $\mathbb{F}_{p^3}$. On all tested primes up to $p = 271$ ($S_{K20}, S_{K50}$) and $p = 421$ ($S_{221, 5}^-$), the 3D traces match $\operatorname{Sym}^2$ of $E_{20a}$, $E_{50a}$, and the Ribet $\mathbb{Q}$-curve $f$, respectively (full 3D $\ell$-adic modularity identification via Shioda-Inose or Faltings-Serre remains cleanly marked as an open follow-up).

### 2. Unconditional Rigid Calabi-Yau Threefold Theorem ($N_{2111, 32} \to +3 a_p(f_{4,6})$)

For every prime $p \ge 5$,
$$N_{0,1}^{(5)}((2,1,1,1), (3,2); p) = p^4 - 10p^3 + 39p^2 - 73p + 70 + (5p + 3)\chi_{-3}(p) + 3 a_p(f_{4,6}).$$

The proof runs in four unconditional stages, all verified from scratch:
1. **Exact character-sum reduction:** Including the 6 order-3 character pairs on Locus 3 ($+6 \cdot \mathbf{1}_{p \equiv 1 \pmod 3} = +3 + 3\chi_{-3}(p)$) reduces $N_{2111, 32}(p)$ to the exact character sum $T_{\mathrm{CY3}}(p)$ for all $p \ge 5$.
2. **Schoen fiber product:** $T_{\mathrm{CY3}}(p)$ equals the fiber-product trace of $\mathcal{E}_L \times_{\mathbb{P}^1_s} \mathcal{E}_M$ ($I_2 + I_2 + I_2^*$ against $IV^* + I_2 + II$, good reduction over $\mathbb{Z}[1/6]$) plus $\chi_{-3}(p) - 2$.
3. **Grothendieck-Ogg-Shafarevich, Poincaré duality & Grothendieck-Lefschetz:** The 2-adic representation $V_2 = H^1(\mathbb{P}^1_{\overline{\mathbb{Q}}}, j_*(\mathcal{F}_L \otimes \mathcal{F}_M))$ is 2-dimensional, unramified outside $\{2, 3\}$, satisfies $\det V_2 = \varepsilon_2^3$ via Poincaré duality, and obeys $T_{\mathrm{CY3}}(p) = -\operatorname{Tr}(\operatorname{Frob}_p \mid V_2) - p\chi_{-3}(p) - 2$.
4. **Livne's Theorem 4.3 (1987):** Elementary mod-2 parity proofs establish $\operatorname{Tr}(\operatorname{Frob}_p \mid V_2) \equiv a_p(f_{4,6}) \equiv 0 \pmod 2$ for all $p \ge 5$, and matching traces on the 8-prime $\mathbb{F}_2^3$-cover $T = \{5, 7, 11, 13, 17, 19, 23, 73\}$ of $\operatorname{Gal}(\mathbb{Q}(\sqrt{-1}, \sqrt{2}, \sqrt{3})/\mathbb{Q})$ forces $V_2^{\mathrm{ss}} \cong \rho_{f_{4,6}, 2}$ for all primes $p \ge 5$.

### 3. Complete $D = 5$ Motives, Explicit Isogenies, and General-$D$ Hurwitz Structure

- **Exact 0-error verification across 56 primes ($p = 5..271$, including unseen $p = 257, 263, 269, 271$):** All 24 closed-form $N_{0,1}^{(5)}$ Jacobi-sum laws, all 10 clean $D = 5$ strata, all 6 $S_3$-target-fiber bootstrap ratios, and $K_{20}, K_{50}, R_{K20}, S_{K20}$ on unseen primes.
- **Explicit $\mathbb{Q}$-rational Vélu isogenies and bivariate identities:** $C_{\mathrm{disc}, 221}$, $C_{1\mathrm{root}, 221} \to 50.b1 \sim_5 E_{50a3}^{(5)}$, $E_{311} =_{\mathbb{Q}} 75.c1 \sim_5 E_{75a1}^{(5)}$, $E_{\mathrm{disc}, 311} \sim_2 E_{15a1}^{(5)}$, $N_{41, 5}$ (`2y + x + 1 = 5 X^2 Y / 32`, Tschirnhausen map $5m = 1 + 3u + u^2$), and $C_{32, 5}/\langle\tau\rangle =_{\mathbb{Q}} E_{15a8}$.
- **Structural clarity on $N_{311, 5}$:** The closed formula $N_{311, 5}(p) = p^2 - 6p + 13 + 3\chi_{-3}(p) + 2\chi_{-15}(p) + 3 a_p(E_{75a}^{(5)}) + 2 a_p(f_{3, 15}^+) + a_p(\theta_{\psi_4})$ identifies the specific weight-3 CM forms $f_{3,15}^+(\tau) = \eta(3\tau)^3\eta(5\tau)^3 + \eta(\tau)^3\eta(15\tau)^3$ (the nontrivial class-group character form of $\mathbb{Q}(\sqrt{-15})$) and $\theta_{\psi_4}$ (conductor-$(5)$ Grossencharacter $\psi_4((\alpha)) = (\alpha \bmod 5)^4 \alpha^2$ of $\mathbb{Q}(\sqrt{-3})$). Note that the quotient $S_{311, 5}^+$ carries two weight-3 forms ($p_g \ge 2$) and is therefore not a K3 surface ($p_g = 1$).
- **General-$D$ Hurwitz verification:** Explicit $\mathrm{Aut}_{\mathbb{F}_5}$ counterexample at $D = 8, p = 5$; genus-2 discriminant curves at $D = 4$; explicit coset-action Riemann-Hurwitz check of all five $S_5$-resolvent genera ($g(S_5/F_{20}) = 3$, $g(S_5/(S_3 \times S_2)) = 1$, $g(S_5/S_3) = 3$, $g(S_5/D_{10}) = 5$, $g(S_5/A_5) = 1$); Murnaghan-Nakayama Hodge rank sums ($D = 3..6$); exact $D = 3$ formula and $D = 5$ $c_1(5) = 78$ OLS verification.

---

## File Manifest

| File | Role |
| :--- | :--- |
| `src/van_luijk_sk20.c` | Exact C point counter for $S_{K20}$ over $\mathbb{F}_p, \mathbb{F}_{p^2}$ ($p = 7..31$) and $\mathbb{F}_{p^3}$ ($p = 7, 13$) |
| `src/van_luijk_sk50.c` | Exact C point counter for $S_{K50}$ over $\mathbb{F}_p, \mathbb{F}_{p^2}$ ($p = 7..37$, incl. supersingular $p = 29$) and $\mathbb{F}_{p^3}$ ($p = 7, 11$) |
| `src/van_luijk_s221.c` | Exact C point counter for Ribet $\mathbb{Q}$-curve K3 $S_{221, 5}^-$ over $\mathbb{F}_p, \mathbb{F}_{p^2}$ ($p = 3..29$) and $\mathbb{F}_{p^3}$ ($p = 3, 7, 11, 13$) |
| `src/d5_strata_enum.c` | Multithreaded, UB-free Hasse-derivative enumerator of $D = 5$ strata (`p = 5..251`) with built-in $S_3$ bootstrap self-checks |
| `src/prove_jacobi_n2111_and_k20.py` | Standalone exact verifier for the Locus-3 order-3 character reduction of $N_{2111, 32}$ to $T_{\mathrm{CY3}}$ and $f_{4,6}$ |
| `src/verify_hurwitz_motives_master.py` | 10-suite pure-stdlib master verifier (Vélu isogenies, Schoen + Livne, $S_{K20}/S_{K50}$ Tate & van Luijk, 56 primes, $S_5$ resolvents) |
| `src/verify_s221_ribet_k3.py` | Pure-stdlib exact symbolic & Hensel formal node-center blow-up verifier for $S_{221, 5}^-$ ($h(P_{\sqrt{5}}) = +3/2$, $|\det L_{19}| = 960$, bad primes $\{2, 5\}$, van Luijk $\rho = 19$) |
| `data/*.tsv` | Precomputed reference tables (`d5_jacobi_n01.tsv`, `d5_mfix_direct.tsv`, `d5_strata_s50.tsv`, `d5_unseen_primes.tsv`) |
