# Brave New Research

**Verified Mathematical and Cryptographic Research Hub (`v1.1.0`)** by [Jonas Hertner](https://orcid.org/0009-0009-4575-8521) ([Brave New Cryptography](https://brave.new)).

This repository unites **11 independently verified, self-contained mathematical and cryptographic research pillars** under a single reproducible roof. Every computational theorem comes with exact Python 3 (`python3 -W error`) and strict C (`-O3 -Wall -Wextra -Werror`) verifiers, plus machine-checked Lean 4.36.0 core certificates, all runnable end-to-end with a single command.

## One-Command Verification

```bash
git clone https://github.com/jonashertner/brave-new-research.git
cd brave-new-research
./verify_all.sh
```

`./verify_all.sh` automatically detects `gcc` or `clang`, compiles every C verifier into a gitignored `build/` directory with `-O3 -Wall -Wextra -Werror`, runs every Python verifier under `python3 -W error` (Python 3.11+ standard library only across 10 of 11 pillars, plus automatic `sympy` detection for Pillar 8's symbolic K3 modularity proof, installed automatically in GitHub Actions CI), and runs the optional Lean 4.36.0 kernel check when `lean` is installed.

---

## Ecosystem Map: Live Tools, Upstream PRs & Companion Repositories

### Live Interactive Tools

- **[Proximity Gap & WHIR Explorer (`brave.new/proximity`)](https://brave.new/proximity)**: Interactive exploration of Reed-Solomon, Algebraic-Geometry, and binary proximity gaps, QROM thresholds, and proof-size tradeoffs.
- **[Post-Quantum Cryptography Guide (`brave.new/pqc-guide`)](https://brave.new/pqc-guide)**: Practical post-quantum security guide covering QROM soundness walls, hash sizing, and migration checklists.

### Upstream Ethereum Foundation Contributions

- **[`ethereum/soundcalc#103`](https://github.com/ethereum/soundcalc/pull/103)**: Adds post-quantum QROM soundness (`--qrom`, CDHZ25 Theorem 11.3) and the 50-byte Merkle digest / 512-bit chaining-value (`CV`) guard directly into the Ethereum Foundation's zkVM soundness calculator.
- **[`ethereum/soundcalc#104`](https://github.com/ethereum/soundcalc/pull/104)**: Adds `CramerFoldedWHIR` and `SubHermitianAGWHIR` polynomial commitment schemes to `soundcalc`.

### Companion Engineering Repositories

| Repository | Focus |
| :--- | :--- |
| [`cramer-whir`](https://github.com/jonashertner/cramer-whir) | Cramer-folded WHIR, sub-170 KiB True Q-128 proof schedules, zero-dependency C11 `q128_merkle.h`, freestanding 17 KiB air-gapped WASM verifier SDK, and zkVM migration blueprints (`v1.1.0`) |
| [`soundcalc-qrom-lean`](https://github.com/jonashertner/soundcalc-qrom-lean) | Machine-checked Lean 4.36.0 formalization of `35/54` Second-Moment Database Conservation, Beltrami dual certificates, and tight BCS/CDHZ25 QROM extraction (`v1.1.0`, **177 Lean 4.36.0 theorems**, zero `sorry`, zero custom axioms) |
| [`soundness-gate`](https://github.com/jonashertner/soundness-gate) | Drop-in CI GitHub Action enforcing exact classical and post-quantum soundness floors on zkVM parameters |
| [`pqc-check`](https://github.com/jonashertner/pqc-check) | Practical post-quantum TLS parameter auditor CLI and migration checklist |
| [`monograph6-proximity-and-binary-chasm`](https://github.com/jonashertner/monograph6-proximity-and-binary-chasm) | Monograph and zero-dependency Python 3 verification suites for Twin Monographs 6A and 6B |

---

## Master Research Map (11 Certified Pillars)

| # | Pillar | Plain-English Headline | Key Certified Theorems & Artifacts | Verify Command |
| :---: | :--- | :--- | :--- | :--- |
| **1** | **[`hurwitz-motives/`](hurwitz-motives/README.md)** | Exact modular laws for degree-4/5 Hurwitz spaces, three non-CM K3 surfaces with exact Picard number 19, and a rigid Calabi-Yau threefold | Unconditional $\rho = 19$ for $S_{K20}$, $S_{K50}$, and Ribet $\mathbb{Q}$-curve K3 $S_{221,5}^-$ (`h(P_{sqrt(5)}) = +3/2`, `|det L_{19}| = 960`); unconditional Schoen + Livne (1987) proof of $N_{2111,32}(p) \to +3 a_p(f_{4,6})$; 0/56 prime failures across 24 Jacobi sums & 10 strata | `cd hurwitz-motives && ./verify.sh` |
| **2** | **[`kloosterman-rigidity/`](kloosterman-rigidity/README.md)** | Degree-free Kloosterman sum rigidity for rational maps, universal Lattes closure, and sharp function-free barriers | Degree-free $C_\phi$ second-moment rigidity ($2 \le d_1 \le (1-\varepsilon)\frac{\alpha}{6}\sqrt{p}$), twisted-imprimitivity annihilation ($\alpha \ge 0.05766$), composite random-permutation closure with $d_1=2$ involution rescue ($\alpha_{\mathrm{comp}}^{\mathrm{rand}} = 0.25666$), universal supersingular-safe Lattes rigidity, Gowers $U^k$ uniformity, and universal $L^q$-target-Parseval barrier | `cd kloosterman-rigidity && ./verify.sh` |
| **3** | **[`beyond-johnson-mca/`](beyond-johnson-mca/README.md)** | All-order non-Ramsey prime-field and plain AG-code Mutual Correlated Agreement (MCA) powering sub-193 KiB True Q-128 WHIR | All-order $d \ge 1$ prime-field MCA with exact C 2D-DP (`max_wb` exactness & `GF(1009)` RREF); 75/75 exact-Fraction WHIR schedules (`105.90 KiB` classical `BLS12-381`, `192.45/182.93 KiB` True Q-128 `KB-E12`, `199.62 KiB` `GL-E6`); 9/9 `soundcalc` zkVMs; `B_min = 50 B` & `BLAKE3-400` CV trap; certified 2-adic `p384_NTT`/`p521_NTT`; live $g=1, 2$ plain AG-code Taylor-ODE recovery | `cd beyond-johnson-mca && ./verify.sh` |
| **4** | **[`binary-cartier-and-barriers/`](binary-cartier-and-barriers/README.md)** | Zero-truncation characteristic-2 Cartier-$X^4$ projection, Quartic `T4` Polar Square-Root (`65.50b`), and beyond-pencil attack barriers | 100/100 zero-truncation $\Phi$-homogeneous Hasse cascade cases (`d3=1..10, mp=1..10`); Char-2 Quartic `T4` Polar Square-Root Theorem unlocking `65.50b` end-to-end inside $2^{64}$; live `BF64.Ext3` pure-monomial cubic-bent `CorePencil` (`32/32`); zero-axiom Lean 4.36.0 `AttackBarriers.lean` | `cd binary-cartier-and-barriers && ./verify.sh` |
| **5** | **[`qrom-and-hashes/`](qrom-and-hashes/README.md)** | Tight `35/54` QROM straight-line Merkle extraction and live `Poseidon2` Macaulay/Groebner & True `Q-128` hardware audit | Second-Moment Database Conservation (`35/54`, `3,127x` Merkle & `160x` Fiat-Shamir tightening; `leanVM` `57.84 -> 61.50bQ`; `B_min = 49 B`, `SHA-384` provably not rescued; `177` Lean 4.36.0 theorems in [`soundcalc-qrom-lean v1.1.0`](https://github.com/jonashertner/soundcalc-qrom-lean)); live `GF(p_KoalaBear)` `Poseidon2` Macaulay audit (`syz_ex = 0` for `t = 4, 6, 8`, `t = 3` projective quirk) + `q128_merkle.h` native benchmarks | `cd qrom-and-hashes && ./verify.sh` |
| **6** | **[`smooth-subgroup-hasse/`](smooth-subgroup-hasse/README.md)** | Smooth-subgroup cyclic RS obstructions, integral jet-scheme singularity dichotomy, and Hasse-derivative quotient-jet interpolation | Exact cyclic obstructions (dyadic cosets, $\Delta_\omega$ Casoratians, $\theta = X \frac{d}{dX}$ Stirling isomorphism & mod-$(X^N-1)$ wall, Kronecker syndrome pencils); disproof of uniform separant-singularity jet rank ($\Omega(D_2^3)$ / $\Theta(D_2^4)$ on $S \le \nu_{\mathrm{sing}}$); **177,500x** char-$p$ lift (`S * A < p` to `S + d <= p`), live C verified over $\mathbb{F}_{37^6}$ at $S \cdot A = 60 > 37$ | `cd smooth-subgroup-hasse && ./verify.sh` |
| **7** | **[`char2-ag-mca/`](char2-ag-mca/README.md)** | Characteristic-2 beyond-Johnson plain AG codes, derivative-free $\tau$-folded capacity MCA, and Dyadic-Triangle $S_k$ binary AG-WHIR | Hermitian Hasse Miracle+1 + Curve Cartier-$X^2$ live C decoder on $H_2/\mathbb{F}_{64}$ (`e=26 > 25`, 2-CW `5/5`); derivative-free $\tau$-folded $H_q$ Curve MCA past Johnson (`H_16` `0.8333 > 0.8181`, `H_32` `0.7500 > 0.7462`) + exact $\mathbb{F}_q[Z]$ Bareiss Cramer-Pruning; char-2 Riemann-Hurwitz `ord(tau) <= 3g+3`; $O(\log q)$ Dyadic-Triangle basis $S_k$ (`H_128` `164.98 KiB` True Q-128) | `cd char2-ag-mca && ./verify.sh` |
| **8** | **[`k3-shioda-inose-and-isogenies/`](k3-shioda-inose-and-isogenies/README.md)** | Unconditional all-$\ell$ Shioda-Inose K3 modularity for $S_{K20}$ & $S_{K50}$ and 252-bit `SQIsign2D` Kani-diamond benchmarks | Explicit zero-twist $\mathbb{Q}$-rational modularity chains for $S_{K20}$ ($\det = +96$, $T \cong U(4) \oplus \langle 6 \rangle$) and $S_{K50}$ ($\det = +270$, $T \cong U(3) \oplus \langle 30 \rangle$, Salmon-Fisher pullback $\Psi^* \omega = +2\,\omega_1 \wedge \omega_2$) verified to exact symbolic `diff == 0`; bit-exact 252-bit `SQIsign2D` 128-step Kani diamond (`DMPR` Level-2 Theta `61,566` $\mathbb{F}_p$-muls / `0.937 ms`, `62.4x` faster than Richelot) + candid elliptic-K3 overhead verdict | `cd k3-shioda-inose-and-isogenies && ./verify.sh` |
| **9** | **[`rank-metric-and-mrlrc/`](rank-metric-and-mrlrc/README.md)** | Derivative-free folded-Gabidulin rank-metric capacity MCA, `O(n^2 4^n)` binary `MDS(3)`, and hardware-native cloud `MR-LRC` matrices | Three exact rank-metric obstructions + Weighted-Degree Skew-Cramer MCA up to capacity even at zero extension overhead ($m = N = sn$, `4,096/4,096` in $\mathbb{F}_{2^{12}}[Z]$); 8-line $O(n^2 \cdot 4^n)$ random-RS `MDS(3)` bound + raw BGM23 binary certifications (`[10,3]` over $\mathbb{F}_{2^8}$, `[25,3]` over $\mathbb{F}_{2^{16}}$); ready-to-use `GF(2^8)` / `GF(2^{16})` cloud `MR-LRC` parity matrices (`data/certified_mrlrc_matrices.json`, up to `256x` smaller than `GGY20`) | `cd rank-metric-and-mrlrc && ./verify.sh` |
| **10** | **[`q128-lower-bounds/`](q128-lower-bounds/README.md)** | Exact information-theoretic True `Q-128` proof-size lower bounds, global-minimum pure WHIR frontier (`< 300 KiB` at $K=2^{28}$), and escape-hatch atlas | Universal binary Merkle dominance (`65,535/65,535` subsets); sharp impossibility of `< 100 KiB` zero-PoW hash-only True `Q-128` at $K=2^{20}$ (even under idealized `48 B` Grover+BHT); `54/54` certified global-minimum pure WHIR schedules within `3.3%..7.8%` of IT Johnson floor (`143.24 KiB` at $2^{20}$, `220.52 KiB` at $2^{24}$, first `< 300 KiB` pure WHIR **`298.47 KiB`** at $2^{28}$); complete `PoW` / `Greyhound` / `Q-96` escape-hatch atlas | `cd q128-lower-bounds && ./verify.sh` |
| **11** | **[`constant-alphabet-tower-mca/`](constant-alphabet-tower-mca/README.md)** | Constant-base-field Garcia-Stichtenoth tower MCA (`F_16`, `F_64`, `F_{2^{16}}`) with live compiled-C Level-3 beyond-Johnson decoding | Complete Route A/B/C obstruction classification (Tsfasman-Vladut A0, untwisted A1, Stage-4 Wall A3, Carlitz-Hayes genus divergence B1, cyclic-automorphism ceiling C); Degree-1 Unfolded GX13 Frobenius AG subcodes + coprime challenge-field tensor lift verified live in $\mathbb{F}_{256}[Z]$ Bareiss Cramer-Pruning (`4/4`) and compiled C across genuine Level-3 towers (`GS95 L3/F_16`, `GS96 L2/F_64`, `GS95 L2/F_64` past all 3 Johnson bounds, `GS95 L3/F_64` $N=4032$) | `cd constant-alphabet-tower-mca && ./verify.sh` |

---

## Active Research Index (Next Frontiers)

The following open frontiers build directly on the 11 certified pillars above:

- **Lean `v4.36.0` Filtered Hilbert-Samuel Closure:** Completing the formal Lean `v4.36.0` wiring of the `65.00b` / `65.50b` Cartier-$X^4$ + Quartic `T4` engine (Pillar 4) alongside `soundcalc-qrom-lean v1.1.0`.
- **Upstream `soundcalc` Tight-QROM Integration:** Landing the `35/54` Second-Moment Database Conservation and `49 B` (`386 b`) floor (Pillar 5) into upstream Ethereum Foundation tooling.
- **Fast Tower Encoders & Stage-4 Constant-Alphabet Pruning:** Designing sub-quadratic encoders for fixed-$\mathbb{F}_{2^{16}}$ Garcia-Stichtenoth towers and investigating whether non-linear invariants can bypass the linear Stage-4 inductive loss in constant-alphabet MCA (Pillar 11) and `r >= 1` folded-Gabidulin rank-metric MCA (Pillar 9).

---

## Citation & License

- **License:** [MIT License](LICENSE) (Copyright 2026 Jonas Hertner).
- **Citation metadata:** See [CITATION.cff](CITATION.cff).
