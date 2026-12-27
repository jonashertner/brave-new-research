# Pillar 6: Smooth-Subgroup Cyclic Reed-Solomon Algebra, Integral Jet-Scheme Rank, and Hasse-Derivative Quotient-Jet Interpolation

## Plain-English Motivation

Real-world FRI and WHIR implementations evaluate Reed-Solomon codes on smooth multiplicative subgroups $H_N = \langle \omega \rangle \subset \mathbb{F}_p^*$ of order $N = 2^m \mid (p - 1)$. Two foundational questions arise for beyond-Johnson proximity proofs over prime extension fields such as `KoalaBear^6` ($\mathbb{F}_{p^6}$):

1. **Can cyclic-subgroup algebra beat the domain-agnostic $O_d(N^{d+1}/|\mathbb{K}|)$ jet exponent?** We settle all three natural mechanisms: dyadic $2^r$-coset decomposition, multiplicative shift-difference operators $\Delta_\omega$ and Casoratians, and log-derivative $\theta = X \frac{d}{dX}$ modulo $X^N - 1$, alongside the Kronecker syndrome matrix-pencil variety.
2. **Can quotient-jet interpolation overcome its two core obstructions:** uniform local integral jet-scheme rank at separant-vanishing singularities $S_1(x) = 0$, and the ordinary-derivative characteristic-$p$ wall $S \cdot A < p$?

This pillar proves exact obstructions where cyclic structure fails to reduce the exponent, establishes the sharp $\nu_{\mathrm{sing}}$ singularity dichotomy for integral jet schemes, and lifts the characteristic-$p$ wall **$177{,}500\times$** on `KoalaBear` from $S \cdot A < p$ to **$S \le p - d$** via Hasse-derivative Quotient-Jet Interpolation, verified live end-to-end in C over $\mathbb{F}_{37^6}$ with $S \cdot A = 60 > p = 37$.

## One-Command Reproduction

```bash
./verify.sh
```

Compiles all 5 C verifiers with `-O3 -Wall -Wextra -Werror` and runs both pure-stdlib `python3 -W error` verifiers.

---

## Certified Results

### Theorem 6.1: Cyclic-Subgroup Mechanisms & Kronecker Syndrome Pencils on $H_N$

| Mechanism | Certified Verdict | Exact Mathematical Result |
| :--- | :--- | :--- |
| **Dyadic $2^r$-Coset Decomposition ($H_N \to H_{N/M}$)** | **Exact Obstruction (strict deficit for all $M \ge 2$)** | Exact local ideal is $\prod_{i=0}^{M-1} (t, v_i)^S$ with coset codimension $M \sum_{b_0=0}^{\min(D,S-1)} (S - b_0)\binom{D - b_0 + M - 1}{M - 1}$; threshold $\alpha_M(\rho) = 1 - t^M$ obeys $\alpha_M(\rho)^2 - \rho = t^M(t^M - Mt + M - 1) > 0$ (strictly worse than Johnson $\sqrt{\rho}$ for all $M \ge 2$). |
| **Shift-Difference $\Delta_\omega$ & Casoratians** | **Linear Equivalence + 3 Obstructions** | Exact linear equivalence to Wronskians for $K \le N$, blocked nonlinearly by: (1) consecutive-window attrition $\max(0, (d+1)A - dN)$ (already `0%` at $d \ge 3$ for KoalaBear $\alpha = 0.67713$); (2) uncoupled shift-jet rank inflation $\sum_{\mathbf{e}} \max(0, S - e_0)$ (`1.33x..1.50x` blowup verified over $\mathbb{F}_{1009}$); (3) exponential prolongation degree $O(b^K)$ vs. linear $O(bK)$ under $\partial_X$. |
| **Log-Derivative $\theta = X \frac{d}{dX}$** | **Exact Isomorphism on $H_N$ + Mod-$(X^N - 1)$ Wall** | Invertible Stirling matrix $T_d(X) \in \mathrm{GL}_d(\mathbb{K}[X, X^{-1}])$ gives bit-exact identical local rank `rk(theta) == rk(d/dX)` across all 9 tested boxes ($d = 1, 2, 3$ on $H_{16} \subset \mathbb{F}_{1009}^*$). Modulo $X^N - 1$, $\theta(X^N - 1) \equiv N \not\equiv 0$ ($\Omega^1 = 0$), and the truncated frequency multiplier fails Leibniz by exact defect $-N \cdot \mathbf{1}_{a+b \ge N} X^{a+b-N}$. |
| **Kronecker Syndrome Pencil $\ker(H(S^{(1)}) + \gamma H(S^{(2)}))$** | **$O(N^2)$ at $a = 1$; Elimination Wall for $a \ge 2$** | Exact companion-matrix characterization $(C_\Lambda)^N = I_t$ (`t` degree-$(A+1)$ equations from column 0). Unconditional $|\Gamma| \le s + \varepsilon_1(A + 1) = O(N^2)$ at generic kernel dimension $a = 1$ ($A = (N + K)/2$); for $a \ge 2$, direct elimination incurs Macaulay resultant $\gamma$-degree $(\sum \varepsilon_k)(A + 1)^a$. |

### Theorem 6.2: Disproof of Uniform Separant-Singularity Jet Rank & Sharp $\nu_{\mathrm{sing}}$ Dichotomy

- **Uniform $O(D_2^2)$ bound disproved:** For irreducible $(Y'')^k - Y^m = 0$ at $u(0) = 0$, whenever $S \le \min(k, m)$, the hyperplane $\{c_2 = 0\} \subset V(h_0, \dots, h_{S-1})$ forces a proved 2-variable lower bound $\Omega(D_2^3)$ and full-box $\mathrm{rk}_{\mathrm{integral}} \ge \mathrm{rk}_{\mathrm{radical}} = \Theta(D_2^4)$ (`0.60..0.81 * rk_free` up to $D = 11$, verified live over $\mathbb{F}_{1009}$). Even linear-in-$Y''$ $(Y')^{k-1} Y'' - Y^m = 0$ embeds $\{c_1 = 0\}$ for $S \le \min(k - 1, 2m)$.
- **Global bypass obstruction for $d \ge 2$:** Irreducible $H_1 = (Y'')^k - (Y' - Y)^m = 0$ forces $\Omega_{\mathrm{sing}} = \Omega$ (`100%` of sites singular) with local radical rank $\Theta(D_2^3)$ at every arbitrary $u_0$.
- **Positive regime ($S > \nu_{\mathrm{sing}}$):** Proved collapse holds on the reduced jet scheme $V_{\mathrm{red}}$ (with an explicit nilpotent gap `rk(V_red) = 7` vs. `rk_INT_slice = 61` at `Box(5, 5, 5)` on $(Y'')^2 - Y^3 = 0$).

### Theorem 6.3: Hasse-Derivative Quotient-Jet Interpolation Lifting `S * A < p` to `S + d <= p`

- **Exact characteristic-$p$ threshold:** Hasse-derivative root counting $(X - x)^S \mid G(X)$ imposes **no** $S \cdot A < p$ restriction; smooth Hasse prolongation requires only $\binom{d+r}{d} \not\equiv 0 \pmod p$ for $0 \le r < S$, giving the exact sharp threshold **$S \le p - d$** (a **`177,500x`** range expansion on `KoalaBear`, $p = 2^{31} - 2^{24} + 1$).
- **Live $\mathbb{F}_{37^6}$ end-to-end C certification (`src/hasse_qjet_fp6.c`):** With $p = 37, N = 30, K = 5, A = 15, S = 4$ (**$S \cdot A = 60 > p = 37$**), extracts coprime $H_2 \in \mathbb{F}_{37^6}[X, Y_0, Y_1, Y_2]$ with $\deg_X(H_2) = 59 > 37$, vanishing identically in $\mathbb{F}_{37^6}[X]$ on both planted codewords (including a singular site at $x = 5$ and an extension-field codeword over $\mathbb{F}_{37^6} \setminus \mathbb{F}_{37}$), nonzero on a non-agreeing solution, nonzero resultant $R(\alpha, Y_0, Y_1)$ (`9` monomials), and $(X^{37} - X) \nmid H_2$.

---

## File Manifest

| File | Role |
| :--- | :--- |
| `src/theta_vs_dx_jet_rank.c` | Live `GF(1009)` C verifier for `rk(theta) == rk(d/dX)` on $H_{16}$ and exact `1.33x..1.50x` uncoupled shift-jet rank inflation |
| `src/verify_cyclic_coset_and_pencil.py` | Exact Python verifier for coset-hyperplane codimension, $\alpha_M(\rho) > \sqrt{\rho}$, mod-$(X^N-1)$ Leibniz defect, and Kronecker syndrome pencils |
| `src/integral_jet_rank.c` | Live `GF(1009)` symbolic integral jet-scheme rank verifier (`Y'Y'' - Y = 0` vs. `Y'Y'' - Y^2 = 0` and `(Y'')^k - Y^m = 0`) |
| `src/deep_integral_jet_rank.c` | Fast per-slice echelon symbolic integral vs. reduced jet-scheme rank verifier up to `Box(5, 5, 5)` |
| `src/linear_separant_jet_rank.c` | Live `GF(1009)` verifier for linear-in-$Y''$ separant collapse, $\Theta(D_2^4)$ scaling up to $D = 11$, and the `100%`-singular global bypass counterexample |
| `src/hasse_qjet_fp6.c` | Live end-to-end $\mathbb{F}_{37^6}$ Hasse-derivative Quotient-Jet Interpolation engine crossing $S \cdot A = 60 > p = 37$ plus sharp $S = p - d$ boundary check |
| `src/verify_koala_hasse_range.py` | Exact-`Fraction` KoalaBear quotient-shell range and Sylvester-degree verifier under $S + d \le p$ |
