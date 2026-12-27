# Pillar 2: Degree-Free Kloosterman Rigidity, Universal Lattes Closure, and Sharp Parseval Barriers

## Plain-English Motivation

Normalized classical Kloosterman sums $\mathrm{Kl}_2(a) = p^{-1/2} \sum_{x \in \mathbb{F}_p^*} e_p(x + a x^{-1}) \in [-2, 2]$ are distributed asymptotically according to the Sato-Tate semicircle law on $[-2, 2]$. A natural structural question asks: can a rational map $F \in \mathbb{F}_p(X)$ of linear degree $D = \alpha p$ ($0 < \alpha < 1/3$) force its three special fibers $H_F = F^{-1}(\{0, 1, \infty\}) \cap \mathbb{F}_p^*$ to concentrate so heavily on large positive values of $\mathrm{Kl}_2$ that
$$\Phi_{\mathrm{Kl}}(F) := \frac{1}{D} \sum_{x \in H_F} \big(2 + \mathrm{Kl}_2(x)\big) > 8$$
below the 1D Sato-Tate threshold $\alpha_{\mathrm{ST}} = 0.202902464444$?

Earlier Galois-closure methods hit a factorial $d_1!$ genus wall restricting results to bounded inner degree $d_1 = O(1)$. The four certified theorems in this pillar demolish that barrier across growing-degree compositions, twisted-imprimitive maps, all Lattes maps (including supersingular twists), and non-generic primitive monodromy, while proving an exact **universal function-free barrier** explaining precisely why generic primitive $A_D/S_D$ maps resist every zero-mean $L^q$ target-Parseval or fiber-product energy method.

## One-Command Reproduction

```bash
./verify.sh
```

Compiles all 6 strict C verifiers (`-O3 -Wall -Wextra -Werror`) and runs the full exact analytics, `N = 4000` Fermi-Dirac Sanov quadrature, permutation-index, and adversarial stress suite in ~7 seconds.

---

## Certified Theorems

### Theorem 2.1: Degree-Free $C_\phi$ Second-Moment Rigidity, Almost-Compositional Rigidity & Twisted-Imprimitivity Annihilation

1. **Degree-Free $C_\phi$ Second-Moment Rigidity (No Symmetry, No Galois Closure):** For any $\mathbb{F}_p$-composite map $F = \psi \circ \phi$ ($\deg \phi = d_1 \ge 2$, $\deg \psi = d_2 \ge 2$, $D = d_1 d_2 = \alpha p$, $p > \max(d_1, 3)$), working directly on the reduced bidegree-$(d_1 - 1, d_1 - 1)$ off-diagonal fiber product $C_\phi \subset \mathbb{P}^1 \times \mathbb{P}^1$ yields
   $$\left|\sum_{y \in \mathbb{P}^1(\mathbb{F}_p)} S_\phi(y)^2 - \left(p - 1 - \frac{1}{p}\right)\right| \le (8 d_1^2 - 12 d_1 + 4)\sqrt{p} + 12 d_1^2,$$
   and hence $\Phi_{\mathrm{Kl}}(\psi \circ \phi) \le 6 + \sqrt{\frac{3}{\alpha d_1}\left(1 + \frac{(8d_1^2 - 12d_1 + 4)\sqrt{p} + 12d_1^2}{p}\right)}$. For every fixed $\varepsilon \in (0, 1)$ and $p \ge p_0(\varepsilon)$, this breaks $\alpha_{\mathrm{ST}}$ unconditionally for every $2 \le d_1 \le (1 - \varepsilon)\frac{\alpha}{6}\sqrt{p}$ (with $d_1 \in \{2, 3, 4, 5\}$ covered for $p \ge p_0$), collapsing to $\Phi_{\mathrm{Kl}} \le 6 + o(1) \ll 8$ whenever $\omega(1) \le d_1 \le o(\alpha \sqrt{p})$.
2. **Almost-Compositional Rigidity:** For $\omega(1) \le d_1 \le o(\alpha\sqrt{p})$ and any symmetric-difference defect $|H_F \triangle (\phi^{-1}(H_0) \cap \mathbb{F}_p^*)| \le 3 \eta D$ with $\eta \in [0, 1]$ (ensuring $\frac{3}{2}\eta\alpha < 1/2$), $\Phi_{\mathrm{Kl}}(F)$ strictly beats $8$ up to $\eta_{\mathrm{crit}}(\alpha_{\mathrm{ST}}) = \mathbf{0.42913641}$ (`42.91%` defect).
3. **Complete Twisted-Imprimitivity Annihilation (Zero Degree Cap):** If $F$ is geometrically imprimitive with a non-$\operatorname{Frob}_p$-invariant block system ($\mathcal{B}_2 = \operatorname{Frob}_p(\mathcal{B}_1) \neq \mathcal{B}_1$, meet block size $c \mid d_1, c \le d_1/2$), then $|H_F| \le \frac{3}{2}(1 + c/d_1)D \le \frac{9}{4}D$ (and by coset-Burnside even $|H_F| \le \frac{3c}{d_1}D \le \frac{3}{2}D$, forcing $\Phi_{\mathrm{Kl}} \le 6$ unconditionally!), beating $\alpha_{\mathrm{ST}}$ for all $\alpha \ge \alpha_{\mathrm{ST}}(9/4) = \mathbf{0.05766140}$ (`-71.58%`).
4. **Ramified / Non-Split Outer Map Closure (Zero Degree Cap):** Any defect $|T(\mathbb{F}_p)| = \gamma d_2 < 3 d_2$ lowers the threshold to $\alpha_{\mathrm{ST}}(\gamma) < \alpha_{\mathrm{ST}}$ (and $\gamma \le 2$ gives $\Phi_{\mathrm{Kl}} \le 8$ for all $\alpha \in (0, 1/3)$).

### Theorem 2.2: Multi-Fiber Balanced Cauchy & Zero-Degree-Cap Composite Random-Permutation Closure

1. **Exact Finite-$p$ Single-Line Composite Cauchy Bound:** For all $d_1, d_2 \ge 2$ and $2D < M \le p - 1$,
   $$N_{\mathrm{comp}}(p; d_1, d_2; M) \le \sum_s \frac{\binom{p+1}{2d_2+1} 3^{2d_2+1}}{6\binom{s}{2d_2+1}} \cdot \frac{\binom{p-1}{2d_1+1} s^{2d_1+1}}{\binom{M}{2d_1+1}},$$
   with exact $m$-split Cauchy constant $C_m = 4(1 - 2/m)^{m-2}$ ($C_6 = 64/81 < 1$, $C_\infty = 4e^{-2}$).
2. **Exact Random-Set Containment Past $1/4$ (With $d_1 = 2$ Deck-Involution Rescue):** Handling the single boundary factorization $(d_1 = 2, d_2 = D/2)$ via the unique degree-2 deck involution $\sigma_\phi \in \mathrm{PGL}_2(\mathbb{F}_p)$ (capping $H_F$ at $\le 16 p^2 \cdot 2^{\frac{1}{2} H_2(3\alpha) p + o(p)}$ subsets, yielding $2^{-\frac{1}{2} H_2(3\alpha)p + o(p)} \to 0$ for all $\alpha \in (0, 1/3)$) and applying Part (1) to all $d_1 \ge 3, d_2 \ge 2$ proves $\alpha_{\mathrm{comp}}^{\mathrm{rand}} = \mathbf{0.256659210133} > 1/4$ (`+0.272412 bits/p` margin at $\alpha_{\mathrm{ST}}$).
3. **Full Random-Permutation $K_{\mathrm{sum}}^{\mathrm{lin}}$ Closure Below $\alpha_{\mathrm{ST}}$:** Pairing with the exact Fermi-Dirac Sanov rate closes all composite maps strictly below $\alpha_{\mathrm{ST}}$: `0.19580058` ($d_2 = 2$, and all composite under the $d_1 = 2$ involution bound), `0.19945529` (raw Cauchy worst case), `0.18131736` ($d_2 = 3$), `0.16569532` ($d_2 = 4$), and all $\alpha \in (0, 1/3)$ when $d_1, d_2 \to \infty$.

### Theorem 2.3: Universal Lattes, Product-Type $S_m \wr S_2$, and Rank-3 $A_n/S_n$ on 2-Sets

1. **Universal Deterministic Lattes Rigidity (Including Supersingular & Non-Surjective Twists):** Parametrizing $\mathbb{F}_p$-twists of $\pi_1 : E_1 \to \mathbb{P}^1$ via $c \in H^1(\operatorname{Gal}(\overline{\mathbb{F}}_p/\mathbb{F}_p), \Gamma_1)$ of exact size $m_1 = |\Gamma_1^{\operatorname{Frob}_p}| \le r$ (where $m_1 \in \{1, 2\} < r$ in supersingular cases $r = 4, p \equiv 3 \pmod 4$ and $r \in \{3, 6\}, p \equiv 2 \pmod 3$, cancelling identically when dividing by $m_1 D$) and applying Lang-isogeny character expansion + Grothendieck-Ogg-Shafarevich ($\dim H_c^1 \le 5r$, $G_{\mathrm{geom}}(\mathcal{F}_\chi) = \mu_m \cdot \mathrm{SL}_2$) proves unconditionally
   $$\Phi_{\mathrm{Kl}}(F_{\mathrm{Lat}}) \le 6 + \frac{15 r^2 \sqrt{p}}{D} + O(r^2 / D) \ll 8 \qquad \forall\, \alpha \in (0, 1/3).$$
2. **Product-Type $A_m^2 \trianglelefteq G \le S_m \wr S_2$ ($D = m^2$):** Coset-Burnside closes every inert fiber ($\Phi_{\mathrm{Kl}} \le 8 + 4/\sqrt{D}$); self-contained permutation index inequalities force $g(C_1) \le 2$, $b \le 23 \le 24$, and total count $2^{O(\sqrt{p}\log p)} = 2^{o(p)}$. The explicit genus-0 family $F_{\mathrm{prod}}(x) = (u(w)^{m-1}(u(w) - 1))^2$ ($x = w + 1/w$) has exact monodromy $S_m \wr S_2$ and exactly **3** branch values $\{0, c_0^2, \infty\}$.
3. **Rank-3 $A_n/S_n$ on 2-Sets ($D = \binom{n}{2}$):** Self-contained 4-line proof of $\operatorname{ind}_{\binom{[n]}{2}}(g) \ge \frac{n - 2 + \operatorname{fix}_{[n]}(g)}{2}\operatorname{ind}_{[n]}(g)$, forcing $b \le 16$ and total count $2^{O(\sqrt{p}\log p)} = 2^{o(p)}$.

### Theorem 2.4: Gowers $U^k$ Quasirandomness & Universal Function-Free $L^q$-Target-Parseval Barrier

1. **Quasirandomness of $A_{\mathrm{Kl}}$:** Additive & multiplicative Fourier bounds $O(p^{3/4})$, uniform cross-ratio energy $E_{\mathrm{CR}}(\lambda; A_{\mathrm{Kl}}) = u_{\mathrm{ST}}^4 p^3 + O(p^{17/6})$, and Gowers uniformity $\|\mathrm{Kl}_2\|_{U^k} = O_k(p^{-2^{-k-1}})$, $\|\mathbf{1}_{A_{\mathrm{Kl}}} - u_{\mathrm{ST}}\|_{U^k} = O_k(p^{-c_k})$ for every fixed $k \ge 2$.
2. **Universal Function-Free $L^q$-Target-Parseval Barrier:** For every bounded $\mu_{\mathrm{ST}}$-a.e. continuous zero-mean test function $f : [-2, 2] \to \mathbb{R}$ (or arbitrary discrete zero-mean $f : \mathbb{F}_p^* \to \mathbb{R}$), every $q \ge 2$, and every $\alpha \in (0.18350342, 0.22474487) \ni \alpha_{\mathrm{ST}}$, an explicit harmless bi-split map ($\Phi_{\mathrm{Kl}} < 3.7 \ll 8$) achieves $L^q$-moment at least
   $$2\left(\min\!\left(\frac{\alpha}{1 - 3\alpha},\; \frac{1 - 2\alpha}{6\alpha}\right)\right)^q |S_+|^q p^q,$$
   strictly exceeding the bad tri-split $L^q$-moment even on adversarial non-monotone $f$.
3. **Composite Phase Transition:** The harmless 2-fiber $L^2$ barrier holds at $d_2 \in \{2, 3\}$ and breaks for all $d_2 \ge 4$.

---

## File Manifest

| File | Role |
| :--- | :--- |
| `src/exp1_cphi_second_moment.c` | Live $C_\phi$ second-moment check (`520/520` random zero-symmetry maps, `0` GOS violations) |
| `src/exp2_lattes_and_primitive.c` | Live Lattes (`PRIM-CM-r4/r6`, `FLEX-r2-3FIB`) + explicit $S_n$-on-2-sets & $S_m \wr S_2$ families (with exact removable-singularity handling at $x = 2$) |
| `src/exp3_gowers_and_energy.c` | Live Fourier uniformity, cross-ratio energy $E_{\mathrm{CR}}$, and Gowers $U^3$ diagonal-law checks |
| `src/exp5_fiber_product_gapb.c` | Target-Parseval & Chebyshev $U_k$ barrier checks |
| `src/exp6_twisted_imprim_and_universal_barrier.c` | Live Hilbert-90 twisted-imprimitive witnesses ($G_{\mathrm{geom}} = V_4, G_{\mathrm{arith}} = A_4$) & universal $L^2$ barrier |
| `src/verify_adversarial_kloosterman.c` | Independent adversarial C stress suite: `40/40` pathological/symmetric $\phi$, supersingular `SS-r4`/`SS-r3+T0` Lattes (confirming $m_1 = 2$ and $m_1 = 1$), and non-monotone $f$ for $q = 2, 3, 4$ |
| `src/verify_constants_and_sanov.py` | Pure-stdlib verifier for all 15+ constants, `N = 4000` Sanov quadrature convergence (`< 1e-12`), $d_1 = 2$ deck-involution rescue, finite-$p = 10000$ full Cauchy sums, exhaustive Rank-3 & $S_m \wr S_2$ permutation inequalities, exact 3 branch values of $F_{\mathrm{prod}}$, and $d_2 = 2..10$ phase transition |
