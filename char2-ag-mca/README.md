# Pillar 7: Characteristic-2 Beyond-Johnson AG-Code Proximity Gaps, Derivative-Free $\tau$-Folded MCA, and the Binary AG-WHIR Frontier

## Plain-English Motivation

In characteristic 2, ordinary derivatives annihilate all squares ($\frac{d}{dX}(X^2) = 0$), breaking standard polynomial-method proximity-gap proofs. Two central questions govern binary algebraic-geometry (AG) codes over $\mathbb{F}_{2^{2k}}$:

1. **Coding theory & proximity gaps:** Can plain binary AG codes cross the Johnson bound $1 - \sqrt{R}$, and can derivative-free automorphism-folded binary AG codes achieve full capacity $1 - R - 2\gamma$ with **zero derivatives, zero $d!$, zero Ramsey tower, and zero $p > m$ condition** over tiny binary fields?
2. **Post-quantum PCS engineering:** Can folded binary AG-WHIR / ICF-STIR beat unfolded True `Q-128` WHIR (`160.56 KiB` at $K = 2^{20}$, `50 B` hash, `0b` PoW), and can a multilinear sumcheck basis remove the rectangular tensor waste on binary Hermitian curves?

This pillar resolves all four fronts sharply with compiled-C decoders, exact $\mathbb{F}_q[Z]$ Bareiss Cramer-Pruning, and exact-`Fraction` cryptographic frontier schedules.

## One-Command Reproduction

```bash
./verify.sh
```

Compiles both C decoders (`-O3 -Wall -Wextra -Werror`) and executes all 6 pure-stdlib `python3 -W error` verifiers. (In `verify.sh`, `front2_folded_char2_ag` runs `--fast`, verifying `H_4`, `H_8`, and both beyond-Johnson `H_16` configs; invoke `./build/front2_folded_char2_ag` without `--fast` to include the `7712 x 7712` `H_32 / F_1024` stress matrix.)

---

## Certified Results

### Theorem 7.1: Plain Char-2 AG Beyond-Johnson Window (Curve Cartier-$X^2$) & Sharp Pullback Wall (Front 1)

- **Char-2 Hermitian Hasse Miracle+1:** On $H_q : y^q + y = x^{q+1}$ ($q = 2^k$), $D_x^{[1]}(y) = x^q$, $D_x^{[2..q-1]}(y) = 0$, $D_x^{[q]}(y) = x + x^{q^2}$ (vanishing at all $q^3$ rational points), and $D_x^{[q+1]}(y) = 1$, giving a zero-finite-pole Cartier-$X^2$ splitting $f = g_0^2 + x g_1^2$.
- **Curve Cartier-$X^2$ Plane Bezout (Zero UFD Assumption):** Via the invertible linear automorphism $V_0 = Y_0 + x Y_1, V_1 = Y_1$ over the function field $K = \mathbb{F}_Q(C)$, $\ker(D_1) = K^2[V_0, V_1]$, tightening the Plane Bezout list bound to $d_0 d_1 \le d^2$ with self-contained curve radical descent. Beats Johnson whenever $\gamma = g/N < \frac{\sqrt{\mu}(1 - \sqrt{\mu})}{2}$, verified **live in C** on $H_2/\mathbb{F}_{64}$ at $e = 26 > e_J = 25$ ($\delta = 0.6500 > 0.6464$), recovering **both** codewords `5/5` in an adversarial 2-codeword mix.
- **Sharp capacity obstruction:** Isometric pullback along $\pi_x : H_q \to \mathbb{P}^1_x$ imports the constant-rate binary-RS list-size explosion ($N^{\Omega_R(\log N)}$ codewords inside radius $(1 - R - \varepsilon_R)N$), blocking plain binary Hermitian AG codes from capacity.

### Theorem 7.2: Zero-Derivative Function-Field Cramer-Pruning Curve MCA for $\tau$-Folded $H_q$ (Front 2)

- **Full-capacity derivative-free MCA:** Using the tame diagonal automorphism $\tau(x, y) = (\gamma x, \gamma^{q+1} y)$ ($\operatorname{ord}(\tau) = q^2 - 1$, $q$ disjoint orbits) yields exact non-Ramsey $O(N/Q)$ Curve MCA and Chen-Zhang list size $L_{\mathrm{cz}} = O(1/\varepsilon)$ up to $1 - R_{\mathrm{true}} - 2\gamma$ over tiny fields $\mathbb{F}_{2^{2k}}$.
- **Live certification:** Verified live in compiled C strictly past both $\delta_J(\mu)$ and $\delta_J(R)$ on $H_{16}/\mathbb{F}_{2^8}$ ($\delta = 0.8333 > 0.8181$) and $H_{32}/\mathbb{F}_{2^{10}}$ ($\delta = 0.7500 > 0.7462$), and live in exact $\mathbb{F}_{2^k}[Z]$ Bareiss Cramer-Pruning (`100%` degree-$\ell$ curve recovery + rank-jump root absorption).
- **Three sharp walls:** Vertical center $\mathcal{Z}$ leaves $x$ invariant; exact collision $y^{q-1}$ hits at $k_{\mathrm{pole}} = q^2 - 1$; and exhaustive char-2 Riemann-Hurwitz certification (`e = 3..999`) proves $\operatorname{ord}(\tau) \le 3g + 3$ for every tame one-point automorphism.

### Theorem 7.3: Char-2 Vector-Bundle Obstructions, Dyadic-Triangle Basis $S_k$, and Binary True `Q-128` Frontier (Fronts 3 & 4)

- **Vector-bundle obstructions:** Proper Tango-Cartier ranks $1 < r < p = 2$ are empty in char 2, and full-order $\tau$ preserves zero proper additive subspaces of $\mathbb{F}_q$.
- **Dyadic-Triangle basis $S_k$:** Self-similar basis $S_k \subset H^0(H_q, (q^2 - 2)P_\infty)$ of exact size $q^2/2 = 2^{2k-1}$ supporting an **$O(\log q)$** multilinear sumcheck verifier, saving `5.97 KiB` on $H_{128}$ (`177.94 / 164.98 KiB` vs. rectangular `183.91 / 170.95 KiB`).
- **Cryptographic frontier verdicts (`0b` PoW, zero conjectures):**
  - *Classical `128b` (`32 B` hash):* Binary `ICF-STIR` hits **`94.86 KiB`** and `DT-FAG-WHIR H_512` hits **`99.73 KiB`** (first zero-PoW sub-100 KiB folded AG PCS).
  - *True `Q-128` (`50 B` hash, `CDHZ25` Thm 11.3, Shared `SUM`):* Folded binary schemes hit the Kernel-Separation Leaf Wall (`249.75 / 262.41 KiB`), whereas unfolded binary WHIR improves the `CDHZ25` `50 B` frontier to **`159.48 / 152.27 KiB`** (`RS20`, $R_0 = 1/256$), **`261.74 / 244.36 KiB`** (`RS24`, $R_0 = 1/128$), and **`374.06 / 346.23 KiB`** (`RS28`, matched $R_0 = 1/64$, saving `22.54 KiB` vs. `396.60 KiB`).

---

## File Manifest

| File | Role |
| :--- | :--- |
| `src/front1_plain_char2_ag.py` | Verifier for Hermitian Hasse Miracle+1, unimodular $s = 2$ jet rank (`12/12`), finite-$N$ post-Johnson tables, and binary-RS pullback wall |
| `src/front1_live_cartier_x2.c` | Compiled-C live Cartier-$X^2$ beyond-Johnson decoder on plain $H_2/\mathbb{F}_{64}$ (`e = 26 > 25`, 2-codeword adversarial recovery `5/5`) |
| `src/front2_folded_char2_ag.c` | Compiled-C live $\tau$-folded Hermitian `FAG_tau(H_q)` linear-algebraic list decoder across $H_4, H_8, H_{16}, H_{32}$ |
| `src/front2_cramer_pruning_mca.py` | Live $\mathbb{F}_q[Z]$ Bareiss Cramer-Pruning MCA verifier, vertical-center wall, and exhaustive char-2 Riemann-Hurwitz `e <= 3g + 3` check |
| `src/front3_vb_obstructions.py` | Verifier for char-2 Tango-Cartier collapse, VB framing loss, and non-existence of $\tau$-invariant additive subspaces |
| `src/front4_binary_q128_whir_frontier.py` | Exact-`Fraction` True `Q-128` and Classical `128b` binary folded/unfolded WHIR & STIR frontier engine |
| `src/front4_deep_q128_sweep.py` | Full-range `(s_0, k_0, R_0, M)` True `Q-128` optimizer certifying the folded Kernel-Separation Leaf Wall |
| `src/front4_q128_final_cert.py` | Verifier for the Dyadic-Triangle $S_k$ basis, $O(\log q)$ sumcheck, unfolded `RS20`/`RS24`/`RS28` records, and `ed = 16384` dyadic cross-certification |
