# Pillar 5: Tight QROM Straight-Line Merkle Extraction (`35/54` Conservation) and `Poseidon2` Algebraic / Hardware Audit

## Plain-English Motivation

Post-quantum zkVMs and Ethereum L1's hash-based consensus roadmap (`pq.ethereum.org`, `leanVM`, `leanSPHINCS`, `leanXMSS`) face two tightly linked cryptographic bottlenecks:

1. **QROM Merkle extraction looseness:** Conservative `CDHZ25` Theorem 11.3 leaves a `4.31bQ` gap above Grover and requires `50 B` (`398 b`) digests. Can tight compressed-oracle analysis rescue `SHA-384` (`48 B`) for True `Q-128`, or does an irreducible compressed-oracle barrier remain?
2. **Arithmetization-oriented vs. standard hashes at True `Q-128`:** Live L2 zkVMs (`SP1`, `OpenVM`, `Pico`, `ZisK`, `Venus`, `zkDTVM`, `Plonky3`) rely heavily on `Poseidon2`, while Ethereum L1 pivoted to standard hashes (`BLAKE2b` / `SHAKE` / `SHA-512`). How does `Poseidon2` actually perform under live Macaulay/Groebner auditing over literal `KoalaBear`, and what happens to its width, CPU speed, and recursive AIR cost when resized to `>= 400 b` for True `Q-128`?

This pillar resolves both fronts with exact rational arithmetic, compiled-C eigendecomposition and Macaulay/Groebner engines, and self-contained `q128_merkle.h` benchmarks, paired with machine-checked formal proofs in [`soundcalc-qrom-lean`](https://github.com/jonashertner/soundcalc-qrom-lean) (`v1.1.0`, **177 Lean 4.36.0 theorems**, zero `sorry`, zero custom axioms).

## One-Command Reproduction

```bash
./verify.sh
```

Compiles all 3 C engines with `-O3 -Wall -Wextra -Werror` and runs both `python3 -W error` exact verifiers (zero external packages).

---

## Certified Results

### Theorem 5.1: Second-Moment Database Conservation (`35/54` Collision Bound) & Amplitude-Level Straight-Line Extraction

Working inside Zhandry's physical compressed-oracle invariant subspace $\mathcal{V}_x = |\phi_0\rangle^\perp$ (where $\|\Pi_B U_u \Pi_{G \cap \mathcal{V}_x}\| < \sqrt{2r/M}$ for every $1 \le r < M$, with exact threshold $r \le x^* M$, $x^* \approx 0.394931$, and counterexample $M = 8, r = 4, (a, b) = (3, 1)$ giving $9/16 > 1/2$ above $x^* M$), we prove an exact **Second-Moment Database Conservation Identity** coupled with a rational Beltrami dual certificate:
$$\|P_{\mathrm{coll}} |\psi_t\rangle\| \le \sqrt{\frac{35}{54}\frac{t^3}{M}} + \frac{1.01\, t}{\sqrt{M}} \qquad \forall\, t \ge 1,\; M \ge 1.$$

- **3,127x Merkle & 160x Fiat-Shamir tightening (Theorem A2):** For non-interactive leaf-monotone BCS SNARGs with round-indexed chained Fiat-Shamir, deferred final measurement + amplitude-level triangle inequality + Pythagoras cuts the Fiat-Shamir constant `320 -> 2` (reducing the True `Q-128` RBR floor from `265.69b` to **`258.00b..258.38b`**, eliminating **84.9%** of the `4.31bQ` gap to Grover) and cuts the Merkle extraction constant `6080 -> 35/18 = 1.9444`.
- **`leanVM` & live zkVM lift:** `leanVM` rises from `57.84bQ` to **`61.50bQ`** (`+3.66bQ`, within `0.65b` of Grover `62.15bQ`); 128-bit `soundcalc` zkVMs rise from `59.34bQ` to **`63.00bQ`**; `256b` Merkle cap rises from `80.72bQ` to **`84.68bQ`**.
- **Sharp verdict on `SHA-384` (`48 B`) vs. `49 B` vs. `50 B`:**
  - **`SHA-384` (`48 B`) is NOT rescued:** even for plain collision resistance under `35/54`, $\varepsilon_{\mathrm{coll}}(2^{128}, 384) = 0.6481 > 0.50$ (`127.875bQ` max), and Merkle extraction gives $\varepsilon_{\mathrm{Merkle}} = 1.9444 > 0.50$ (`127.347bQ` max).
  - **`B_min` drops from `50 B` (`398 b`) to `49 B` (`386 b` exact bit floor):** at `49 B`, zero-PoW True `Q-128` WHIR shrinks by `5.09 to 7.13 KiB` (`RS20 P1: 169.27 -> 164.17 KiB`, `P3: 160.56 -> 155.28 KiB`, `KB-E11: 203.43 -> 196.30 KiB`).
  - **Formalization:** All core QROM inequalities, Beltrami rational identities, and BCS Theorem A2 bounds are machine-checked in [`jonashertner/soundcalc-qrom-lean`](https://github.com/jonashertner/soundcalc-qrom-lean) (`v1.1.0`, **177 Lean 4.36.0 theorems**).

### Theorem 5.2: Live `Poseidon2` Macaulay/Groebner Audit, `t = 3` Projective Quirk, and True `Q-128` Width/AIR Bifurcation

| Finding | Exact Certified Result |
| :--- | :--- |
| **Live `GF(p_KoalaBear)` Macaulay Audit (`t = 4, 6, 8`)** | Zero unexpected syzygies (`syz_ex = 0`), exact agreement with `Poseidon1` dense Cauchy MDS, exact Semi-Regularity Conjecture `d_reg`, and full Bezout affine ideal degree across `KoalaBear` ($d = 3$), `M31` ($d = 5$), and `BabyBear` ($d = 7$). Positive-control broken diagonals ($\mu_1 = \mu_2$) and Vandermonde subspace trails $\mathcal{S}_{t-1}$ trigger immediate syzygy explosions (`syz_ex = 15..162`). |
| **`t = 3` Projective Infinity Quirk** | For `t = 3`, $\mu_0 = -2$, $M_E = \mathrm{circ}(2, 1, 1)$, and any odd S-box $x^d$, $2(-1)^d + 1^d + 1^d = 0$ creates a projective root at infinity $(0:\dots:0:1)$, dropping `RF_end = 1` CICO-1 degree by the exact factor $(d^2 - d + 1)/d^2$ (`7/9` for $d = 3$). Completely heals at `RF_end >= 2` (production uses `4`) and never occurs on production widths `t = 4k`. |
| **True `Q-128` `Poseidon2-400` Width Trap & CPU vs. AIR** | A `403b` `KoalaBear` digest needs `13` field elements (`13 + 13 = 26 > 24`), so `t = 24` cannot do 1-permutation 2-to-1 compression (a safe `c = 13` sponge requires 3 permutations, `25.9x` slower than `BLAKE2b-400` on Apple Silicon NEON). 1-permutation `Poseidon2-KB-400 t = 32` (`R_F = 8, R_P = 24..32`) is `11.6x` slower on CPU (`578.6` vs. `49.9 ns/parent`) yet **`~59x` smaller in recursive STARK AIR** (`6,240` vs. `~370,000` cells per 20-level Merkle path). Raising $R_P: 24 \to 32$ costs `+2.56%` AIR cells while lifting `CICO-5` `CheapLunch` past `201.7b`. |

---

## File Manifest

| File | Role |
| :--- | :--- |
| `src/qrom_exact_opnorm.c` | Exact Jacobi eigendecomposition verifier for Lemma A1 operator norms, $x^* \approx 0.394931$ threshold, `625`-dim database tensor space, and XOR-Grover parity |
| `src/verify_front_a_qrom.py` | Exact-`Fraction` verifier for Beltrami rational integrals (`35/54`), discrete summation-by-parts bounds, Theorem A2 (`35/18`), `SHA-384` impossibility, and `49 B` WHIR impact |
| `src/poseidon2_groebner_audit.c` | Literal `KoalaBear`/`BabyBear`/`M31`/`Goldilocks` `Poseidon2` matrix/Krylov/subspace-trail verifier and live exact `GF(p)` Macaulay/Groebner syzygy audit |
| `src/q128_merkle.h` | Self-contained zero-dependency C11 50-byte Merkle library (`BLAKE2b-400`, `SHAKE256-400`, `SHA-512/400`) with compile-time `Q128_ASSERT_CV_BITS` guard |
| `src/bench_poseidon2_vs_blake2b400.c` | Scalar/NEON bit-exact `Poseidon2` parity check and head-to-head 2-to-1 Merkle parent benchmark vs. `BLAKE2b-400`, `SHAKE256-400`, and `SHA-512/400` |
| `src/verify_front_b_poseidon2.py` | Exact verifier for `t = 3` projective-infinity factorization, Fulton/Resultant quotient-ring algebraic margins, `CICO-5` `R_P = 32` sizing, and recursive AIR cell counts |
