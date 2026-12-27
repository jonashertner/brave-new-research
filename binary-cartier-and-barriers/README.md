# Pillar 4: Characteristic-2 Cartier-$X^4$ Projection, Quartic `T4` Polar Square-Root, and Beyond-Pencil Attack Barriers

## Plain-English Motivation

Binary-field Reed-Solomon codes (over $\mathbb{F}_{2^{64}}$ and $\mathbb{F}_{2^{192}}$) face a unique algebraic obstacle: in characteristic 2, ordinary derivatives vanish on every square ($\frac{d}{dX}(X^2) = 0$), breaking standard characteristic-0 / large-prime polynomial-method arguments and creating a steep gap between provable soundness lower bounds (`64.71b` in the 2D Cartier-$X^2$ engine) and explicit upper-bound attacks (`106.24b` on Binary `BF64.Ext3`, `116.13b` on `KoalaBear.Ext6`).

This pillar closes two core characteristic-2 soundness walls on the path from `64.71b` to `65.00b` and `65.50b`, and establishes formal zero-axiom Lean 4.36.0 barriers (plus a new pure-monomial bent-function attack family) on the upper-bound frontier.

## One-Command Reproduction

```bash
./verify.sh
```

Runs all 3 pure-stdlib Python verifiers under `python3 -W error` (plus automatic Lean 4.36.0 kernel verification of `src/AttackBarriers.lean` if `lean` is installed) in ~7 seconds.

---

## Certified Results

### Theorem 4.1: Zero-Truncation $\Phi$-Homogeneous Hasse Cascade Projection (Wall B2 Closed)

In the characteristic-2 Cartier-$X^4$ Codim-3 engine, certifying the vanishing order of Hasse cascade stages previously relied on finite degree truncations at sample sites. Three exact algebraic reductions valid over **every** commutative ring $R$ of characteristic 2 eliminate both restrictions completely:

1. **Unimodular Translation Invariance ($\tau_{x_0, u_0}$):** The Pascal matrix $M(x)$ satisfies $M(x) M(y) = M(x + y)$ in characteristic 2, mapping any site $(x_0, u_0) \in R^2$ algebraically to $(0, 0)$ over $\mathbb{F}_2$ while preserving $\deg_{g_0} \le 3$, total $g$-degree $d_3$, and the Cartier-$X^4$ local site ideal $(s, w_0)^{m_3}$.
2. **$N = d + 4b$ & $\mathrm{ord}_{(s, w_0)}$ Additivity:** Reduces every $w^{4r}$-slice ($r < m_3$) identically to $r = 0$ with $m' = m_3 - r$.
3. **Exact $\Phi$-Homogeneity Grading:** Assigning integer weights $\Phi(s) = 4, \Phi(w_0) = 3, \Phi(h_1) = 2, \Phi(h_2) = 1, \Phi(h_3) = 0$ (making $B_{\mathrm{loc}}$ purely homogeneous of weight 12) splits infinite-degree polynomials into independent finite $\Phi$-slices. Every $\Phi \ge 4 m' + d_3$ satisfies $\Phi - \omega \ge 4 m' - d_3$ automatically, so verifying $0 \le \Phi \le \max(4m' + d_3 - 1, \mathbf{1}_{m'=1}(2d_3 + 1))$ is **100% necessary and sufficient for arbitrary unbounded polynomial degree (`Dmax = infty`)**.

- **Certified coverage:** **`100 / 100` zero-truncation cases (`d3 = 1..10, mp = 1..10`)** pass with `0` failures in 0.50 seconds (`src/wall_b2_phi_exact.py`).

### Theorem 4.2: Characteristic-2 Quartic `T4` Polar Square-Root Theorem (Unlocking `65.50b` Inside $2^{64}$)

Jumping from outer $s = 3$ (ceiling `65.0586b`) to $s = 4$ (ceiling `65.6656b`) introduces quartic factors $F(Y_1) = f_0 + f_1 Y_1 + f_2 Y_1^2 + f_3 Y_1^3 + f_4 Y_1^4 \in \ker(D_1)$. Both branches close cleanly inside the $2^{64}$ ArkLib budget:

1. **Purely-Even Quartics ($\partial_{Y_1} F \equiv 0$):** Collecting coefficients of $1, X, Y_0, X Y_0$ proves $\partial_{Y_1} F \equiv 0 \iff F \in \mathbb{F}[Z][X^2, Y_0^2, Y_1^2]$, so Frobenius descent ($Z \mapsto Z^2$, $q_0 = 2$) reduces $F$ to a `T2` factor fitting inside $2^{64}$ (`0.0493x` to `0.2103x` of $2^{64}$, `4.75x` to `20x` headroom).
2. **Non-Even Quartics ($\partial_{Y_1} F \neq 0$):** Over any commutative ring of characteristic 2, the $6 \times 6$ Sylvester resultant is an **exact square**:
   $$\operatorname{Res}_{Y_1}(F, \partial_{Y_1} F) = \big(R_{\mathrm{sqrt}, T_4}\big)^2, \qquad R_{\mathrm{sqrt}, T_4} := f_0 f_3^2 + f_1 f_2 f_3 + f_1^2 f_4,$$
   with exact char-2 Hasse-derivative Bézout decomposition
   $$R_{\mathrm{sqrt}, T_4} = (H_3 F)^2 F + (H_4 F)(H_1 F)^2 + (H_3 F)(H_2 F)(H_1 F).$$
   At any Cartier-$X^2$ order-$k$ site, $\mathrm{ord}_t(H_{Y_1}^{(b)} F) \ge 2k - b$ implies $\mathrm{ord}_t(R_{\mathrm{sqrt}, T_4}) \ge \max(3, 6k - 6)$ (exact sequence `[3, 7, 12, 18, 24]` for $k = 1..5$), closing **100% of non-even `T4` in Cartier-$X^2$** at `65.50b` (`m = 12, s = 5`, **`0.000025x` of $2^{64}$**, `40,000x` headroom), alongside Tilted `T3` (`m = 25, s = 8`, `0.00288x`) and Direct `T2` (`0.01233x`).

### Theorem 4.3: Beyond-Pencil Attack Barriers & Pure-Monomial Bent-Function `CorePencil`

1. **Zero-Axiom Formal Lean 4.36.0 Barriers (`src/AttackBarriers.lean`):** Pure Lean 4 core proofs (zero external imports, zero `sorry`, zero `native_decide`, `#print axioms` = empty across all 10 theorems):
   - `galois_multipole_collapse`: Any 2-pole denominator with Frobenius-conjugate roots $(\alpha, \sigma(\alpha))$ traps all winning challenges inside a single $K$-line of size $\le |K|$.
   - `mobius_basefield_rigidity`: Any non-degenerate Möbius ratio $(a_1 + \gamma b_1)/(a_2 + \gamma b_2) = k \in K$ caps distinct challenges at $\le |K|$.
   - `type1_type2_type2_overlap` & `bin_a7_grand_total_cliff`: Proves the exact `3.1748x` cliff blocking all `a = 7` (`106.23b`) $9/16$-families sharing $R_{\mathrm{top}} = L_W Y^{8192}$ (`5,810,232,987,420,750,000 * 3 < 2^{64} + 1`).
   - `bin_v8_bent_score_holds` & `bin_v8_bent_score_tight`: Certifies the exact `115.46`-bit score (`A = 1,122,303`) of the newly discovered `V_8` pure-monomial bent-function `CorePencil`, strictly beating DKTZ `h = 4` (`116.80b`) by `1.34` full bits.
   - `kb_palindromic_a9_cliff`, `a10_cliff`, `a11_cliff`, `kb_palindromic_a0_lt_win`: Certifies exact pigeonhole failure of the KoalaBear Palindromic $Z^{r+1}$-pencil (`U = U^{-1}`) at `a = 9, 10, 11` (`> 2^{25}` shortfall) and its peak `139,502 < 139,775` at `a = 0`.
2. **Pure-Monomial Bent-Function `CorePencil` (`src/certify_bent_corepencil.py`):** Every Maiorana-McFarland bent function $S \subset V_{2m}$ ($|S| = M/2 + 2^{m-1}$, trivial stabilizer $\{0\}$, ANF degree $m$) obeys the pure-monomial vanishing gap $V_S(Y) = Y^{M/2 + 2^{m-1}} + O(Y^{M/2})$ with zero subspace factor $L_W(Y)$. Live-certified in literal `BF64.Ext3` across `32 / 32` distinct ANF-degree-3 trivial-stabilizer cubic bent functions on $V_8 \to V_6$ (`147 / 256` exact agreements, $\deg \le 127 < 128$, zero collisions).

---

## File Manifest

| File | Role |
| :--- | :--- |
| `src/wall_b2_phi_exact.py` | Zero-truncation $\Phi$-homogeneous Hasse cascade verifier (`100 / 100` cases `d3 = 1..10, mp = 1..10`) |
| `src/verify_quartic_t4_polar.py` | Pure-stdlib verifier for symbolic $\mathbb{F}_2$ $\operatorname{Res}_{Y_1} = R_{\mathrm{sqrt}, T_4}^2$, Hasse Bézout identity, `GF(2^16)` Cartier-$X^2$ vanishing orders, concavity, and end-to-end `65.50b` $2^{64}$ budgets |
| `src/certify_bent_corepencil.py` | Live `BF64.Ext3` certification of `32 / 32` cubic bent functions inside a single pure-monomial `CorePencil` ($R_{\mathrm{top}} = Y^{36}$) |
| `src/AttackBarriers.lean` | Zero-axiom pure Lean 4.36.0 formalization of 10 barrier and score theorems |
