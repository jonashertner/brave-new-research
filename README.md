# Brave New Research

**Verified Mathematical and Cryptographic Research Hub** by [Jonas Hertner](https://orcid.org/0009-0009-4575-8521) ([Brave New Cryptography](https://brave.new)).

This repository unites four independently verified, self-contained mathematical and cryptographic research pillars under a single reproducible roof. Every theorem backed by computation comes with exact, zero-dependency Python 3 (`python3 -W error`) and strict C (`-O3 -Wall -Wextra -Werror`) verifiers, plus a pure Lean 4.36.0 core certificate, all runnable end-to-end in under 30 seconds with a single command.

## One-Command Verification

```bash
git clone https://github.com/jonashertner/brave-new-research.git
cd brave-new-research
./verify_all.sh
```

`./verify_all.sh` automatically detects `gcc` or `clang`, compiles every C verifier into a gitignored `build/` directory with `-O3 -Wall -Wextra -Werror`, runs every Python verifier under `python3 -W error` (Python 3.11+ standard library only, zero `pip` packages required), and runs the optional Lean 4.36.0 kernel check when `lean` is installed.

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
| [`soundness-gate`](https://github.com/jonashertner/soundness-gate) | Drop-in CI GitHub Action enforcing exact classical and post-quantum soundness floors on zkVM parameters |
| [`soundcalc-qrom-lean`](https://github.com/jonashertner/soundcalc-qrom-lean) | Machine-checked Lean 4.36.0 formalizations of QROM and BCS/CDHZ25 soundness reductions |
| [`pqc-check`](https://github.com/jonashertner/pqc-check) | Practical post-quantum TLS parameter auditor CLI and migration checklist |
| [`monograph6-proximity-and-binary-chasm`](https://github.com/jonashertner/monograph6-proximity-and-binary-chasm) | Monograph and zero-dependency Python 3 verification suites for Twin Monographs 6A and 6B |

---

## Certified Research Pillars

| # | Pillar | Plain-English Headline | Key Certified Theorems & Artifacts | Verify Command |
| :---: | :--- | :--- | :--- | :--- |
| **1** | **[`hurwitz-motives/`](hurwitz-motives/README.md)** | Exact modular laws for degree-4/5 Hurwitz spaces, three non-CM K3 surfaces with exact Picard number 19, and a rigid Calabi-Yau threefold | Unconditional $\rho = 19$ for $S_{K20}$, $S_{K50}$, and Ribet $\mathbb{Q}$-curve K3 $S_{221,5}^-$ (`h(P_{sqrt(5)}) = +3/2`, `|det L_{19}| = 960`); unconditional Schoen + Livne (1987) proof of $N_{2111,32}(p) \to +3 a_p(f_{4,6})$; 0/56 prime failures across 24 Jacobi sums & 10 strata | `cd hurwitz-motives && ./verify.sh` |
| **2** | **[`kloosterman-rigidity/`](kloosterman-rigidity/README.md)** | Degree-free Kloosterman sum rigidity for rational maps, universal Lattes closure, and sharp function-free barriers | Degree-free $C_\phi$ second-moment rigidity ($2 \le d_1 \le (1-\varepsilon)\frac{\alpha}{6}\sqrt{p}$), twisted-imprimitivity annihilation ($\alpha \ge 0.05766$), composite random-permutation closure with $d_1=2$ involution rescue ($\alpha_{\mathrm{comp}}^{\mathrm{rand}} = 0.25666$), universal supersingular-safe Lattes rigidity, Gowers $U^k$ uniformity, and universal $L^q$-target-Parseval barrier | `cd kloosterman-rigidity && ./verify.sh` |
| **3** | **[`beyond-johnson-mca/`](beyond-johnson-mca/README.md)** | All-order non-Ramsey prime-field and plain AG-code Mutual Correlated Agreement (MCA) powering sub-193 KiB True Q-128 WHIR | All-order $d \ge 1$ prime-field MCA with exact C 2D-DP (`max_wb` exactness & `GF(1009)` RREF); 75/75 exact-Fraction WHIR schedules (`105.90 KiB` classical `BLS12-381`, `192.45/182.93 KiB` True Q-128 `KB-E12`, `199.62 KiB` `GL-E6`); 9/9 `soundcalc` zkVMs; `B_min = 50 B` & `BLAKE3-400` CV trap; certified 2-adic `p384_NTT`/`p521_NTT`; live $g=1, 2$ plain AG-code Taylor-ODE recovery | `cd beyond-johnson-mca && ./verify.sh` |
| **4** | **[`binary-cartier-and-barriers/`](binary-cartier-and-barriers/README.md)** | Zero-truncation characteristic-2 Cartier-$X^4$ projection, Quartic `T4` Polar Square-Root (`65.50b`), and beyond-pencil attack barriers | 100/100 zero-truncation $\Phi$-homogeneous Hasse cascade cases (`d3=1..10, mp=1..10`); Char-2 Quartic `T4` Polar Square-Root Theorem unlocking `65.50b` end-to-end inside $2^{64}$; live `BF64.Ext3` pure-monomial cubic-bent `CorePencil` (`32/32`); zero-axiom Lean 4.36.0 `AttackBarriers.lean` | `cd binary-cartier-and-barriers && ./verify.sh` |

---

## Active Research Index (Next Frontiers)

The following active research tracks are under development and will enter this hub once fully verified and formally checked:

- **Characteristic-2 AG Proximity Gaps:** Extending derivative-lifting and Cartier-filtration techniques beyond the binary Johnson radius on Hermitian and Artin-Schreier tower curves.
- **Tight QROM Extraction:** Sharpening concrete CDHZ25/QROM multi-round Fiat-Shamir extraction constants to narrow the residual `4.31bQ` gap between provable QROM bounds and ideal Grover attacks.
- **Lean `v4.36.0` Soundness Bounds:** Completing the filtered Hilbert-Samuel closure lemma wiring the `65.00b` / `65.50b` Cartier-$X^4$ + Quartic `T4` engine end-to-end in Lean `v4.36.0`.

---

## Citation & License

- **License:** [MIT License](LICENSE) (Copyright 2026 Jonas Hertner).
- **Citation metadata:** See [CITATION.cff](CITATION.cff).
