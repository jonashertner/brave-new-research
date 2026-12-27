# Pillar 11: Constant-Base-Field Function-Field Towers and Zero-Derivative Cramer-Pruning MCA

## Plain-English Motivation

Single-curve binary Hermitian AG codes ($\mathrm{FAG}_\tau(H_q)$ in Pillar 7) still require a polynomially growing base field $|\mathbb{F}_{q^2}| \approx N^{2/3}$ and hit the characteristic-2 one-point Riemann-Hurwitz ceiling $\operatorname{ord}(\tau) \le 3g + 3$ (forcing rate $R \le 1/(2q) \to 0$). Can zero-derivative Function-Field Cramer-Pruning Mutual Correlated Agreement (`MCA`) break out of growing base fields onto **asymptotically optimal Garcia-Stichtenoth function-field towers** over a **fixed constant base field** $\mathbb{F}_{q_0} = O(1)$ (e.g., $\mathbb{F}_{16}$, $\mathbb{F}_{64}$, or $\mathbb{F}_{2^{16}}$) as $N \to \infty$?

This pillar systematically classifies all three natural algebraic routes (Route A: arithmetic Frobenius on GS95/GS96 towers; Route B: Carlitz-Hayes cyclotomic function fields; Route C: geometric cyclic automorphisms on fixed-base-field towers), proves sharp obstructions killing Routes B and C plus naive Route A, and delivers the unique positive breakthrough (**Degree-1 Unfolded GX13 Frobenius AG Subcodes + Coprime Challenge-Field Tensor Lift**), live-certified in Python and compiled C all the way to **genuine Level-3 Garcia-Stichtenoth towers** ($g = 57, N = 240$ over $\mathbb{F}_{16}$ and $g = 497, N = 4032$ over $\mathbb{F}_{64}$).

## One-Command Reproduction

```bash
./verify.sh
```

Compiles `front2_tower_beyond_johnson_decoder.c` (`-O3 -Wall -Wextra -Werror -pthread -lm`) and runs all 3 pure-stdlib `python3 -W error` verifiers plus the compiled-C decoder (`--fast` runs Configs 1-3 including genuine Level-3 `GS95 L3/F_16`, `GS96 L2/F_64`, `GS95 L2/F_64` past all three Johnson bounds, and Obstruction A1; omit `--fast` to also run the 8-thread `N = 4032` `GS95 L3/F_64` stress config).

---

## Certified Results

### Theorem 11.1: Complete Classification of Routes A, B, and C (Front 1)

| Route | Mechanism | Certified Verdict | Exact Mathematical Result |
| :--- | :--- | :--- | :--- |
| **Route A (Naive)** | Degree-$r$ places / untwisted Frobenius on GS95/GS96 | **Sharp Walls A0 & A1** | **Wall A0 (Tsfasman-Vladut Collapse):** $\lim_{m \to \infty} B_r(F_m)/g(F_m) = 0$ for every fixed $r \ge 2$ on Drinfeld-Vladut-optimal towers (literally `B_2^aff = B_3^aff = B_4^aff = 0` on GS95/$\mathbb{F}_4$ affine locus at $m = 6, 8$, while certified inert degree-2 places above $x_1 = 0$ give $B_2 \ge 2$). **Wall A1:** Untwisted $\mathcal{L}(f)$ is $F_m$-linear, forcing $\dim \ker(\mathrm{id} + \sigma) = K$ (`16/16` in Python, `15/15` in C). |
| **Route B** | Carlitz-Hayes cyclotomic function fields $K_\Lambda / \mathbb{F}_q(T)$ | **Genus Divergence Wall + Single-Curve MCA** | Exact genus $g(K_\Lambda) = \frac{1}{2}[(d - \frac{q}{q-1})(q^d - 1) - d + 2]$; for all $1 \le e < d$, zero finite places split ($g/N \sim \frac{q-1}{2} d \to +\infty$). When $d \mid e$, $\langle \tau \rangle$-MCA transfers cleanly (`42/42` pts on $K_{T^3+T+1}/\mathbb{F}_{64}$, exact collision wall at $k_{\mathrm{pole}} = 7$). |
| **Route C** | Geometric cyclic automorphisms $\tau_m$ on fixed-$\mathbb{F}_{q_0}$ towers | **Complete Obstruction (Tame & Wild)** | Fixed-point tame automorphisms obey $\operatorname{ord}(\tau) \mid (q_0 - 1) = O(1)$. If $g(X_m/\langle\tau_m\rangle) = O(1)$, ramification forces $g/N_1 = \Omega(\log M_m) \to \infty$; if $g(Y_m) \to \infty$, collision-free dimension $K \le M_m$ forces $R = O(1/g(Y_m)) \to 0$. |

### Theorem 11.2: Degree-1 Unfolded GX13 Frobenius AG Subcodes + Coprime Challenge-Field Tensor Lift (Fronts 1 & 2)

Evaluating **unfolded** ($s = 1$) GX13 Folded-Wronskian subspace-design subcodes at $\mathbb{F}_{q_0}$-rational (degree-1) places $P_1, \dots, P_N \in F_m(\mathbb{F}_{q_0})$ and lifting to the compositum $\mathbb{L} = \mathbb{K} \otimes_{\mathbb{F}_{q_0}} \mathbb{F}_{q_0^r}$ with **$\gcd([\mathbb{K}:\mathbb{F}_{q_0}], r) = 1$** makes relative Frobenius $\sigma_{\mathbb{K}}(x) = x^{|\mathbb{K}|}$ strictly **$\mathbb{K}[Z]$-linear** (zero $Z^{q_0^t}$ blowup!), yielding unconditional zero-derivative Curve MCA up to $1 - R_{\mathrm{AG}} - 2\gamma - \varepsilon$ on **every** tower level $m \ge 1$:

- **Live $\mathbb{F}_{256}[Z]$ Bareiss Cramer-Pruning (`src/front2_live_cramer_pruning_tower_mca.py`):** Passes `4/4` configs (`GS96 L2` with $\ell = 1, 2$ and $H = 0, 2$; genuine **Level-3** `GS95 L3 / F_16`, $g = 57, N = 240$) with `100%` exact degree-$\ell$ curve recovery and rank-jump root absorption.
- **Compiled-C Beyond-Johnson Decoder (`src/front2_tower_beyond_johnson_decoder.c`):** Passes all 4 configs strictly past Johnson with 2-codeword adversarial injection:
  - `GS95 L3 / F_16` ($g = 57, N = 240$): $\delta = 0.4917 > \delta_J(\mu) = 0.4836$.
  - `GS96 L2 / F_64` ($g = 49, N = 455$): $\delta = 0.5758 > \delta_J(\mu) = 0.5039$, 2-CW recovered.
  - `GS95 L2 / F_64` ($g = 28, N = 511$): **$\delta = 0.6106 > \delta_J(R_{\mathrm{true}}) = 0.5991 > \delta_J(R_{\mathrm{AG}}) > \delta_J(\mu)$** (strictly past ALL three Johnson bounds!), 2-CW recovered.
  - `GS95 L3 / F_64` ($g = 497, N = 4032, K = 464$, full mode): $\delta = 0.5298 > \delta_J(\mu) = 0.5120$, 2-CW recovered.

### Theorem 11.3: Fixed-$\mathbb{F}_{2^{16}}$ Binius / Post-Quantum IOP Comparison & Honest Bottlenecks (Front 3)

- Over **fixed 16-bit $\mathbb{F}_{2^{16}}$** ($\gamma = 1/255 = 0.39\%$, Regime 1 $\gamma \in \mathbb{F}_{2^{16}}^*$ keeping $e_{\mathrm{aux}} = 2$ up to $N \le 2^{30.19}..2^{30.9998}$), unfolded GX13 GS96 reaches $\delta = 0.72 > \delta_J(R_{\mathrm{true}}) = 0.7058$ at `130 B/sym` with `100%` $\mathbb{F}_{2^{16}}$ encoding and zero $\mathbb{L} \times \mathbb{L}$ prover/verifier arithmetic.
- **Honest bottlenecks:** Subspace-design pigeonhole forces poly($N$) codeword alphabet $|\mathbb{F}_{q_0^r}|$; shared-line subspaces impose Stage-4 inductive loss of `43.0b-79.7b` (requiring $\mathbb{K} = \mathbb{F}_{2^{256}}$ for `138.8b-181.9b` classical soundness or $\mathbb{F}_{2^{384}}$ for True `Q-128`), and tower levels $m \ge 3$ lack an $O(N \log N)$ Additive FFT.

---

## File Manifest

| File | Role |
| :--- | :--- |
| `src/front1_obstructions_and_carlitz.py` | Live verifier for Tsfasman-Vladut collapse, inert degree-2 places on GS95/$\mathbb{F}_4$, untwisted Frobenius explosion, Regime 1/2 $\gamma$-subfield necessity, Carlitz-Hayes $K_{T^3+T+1}/\mathbb{F}_{64}$, and Route C obstructions |
| `src/front2_live_cramer_pruning_tower_mca.py` | Live exact $\mathbb{F}_{256}[Z]$ Bareiss Cramer-Pruning MCA verifier on `GS96 L2` and genuine Level-3 `GS95 L3 / F_16` |
| `src/front2_tower_beyond_johnson_decoder.c` | Portable multithreaded C11 beyond-Johnson list decoder on Levels 2 & 3 GS95/GS96 towers + Obstruction A1 witness |
| `src/front3_binius_iop_exact_comparison.py` | Exact-`Fraction` Binius / FRS / Hermitian `FAG_tau` / GS96 Tower IOP soundness, rate, and prover-arithmetic comparison |
