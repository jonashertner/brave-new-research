# Pillar 9: Derivative-Free Rank-Metric / Folded-Gabidulin MCA, Binary `MDS(3)`, and Hardware-Native Cloud `MR-LRC` Codes

## Plain-English Motivation

Beyond Hamming-metric Reed-Solomon codes, three algebraic coding frontiers directly impact post-quantum rank-metric cryptography, distributed cloud storage, and small-field coding theory:

1. **Rank-metric & sum-rank proximity gaps:** Prior work on Gabidulin proximity gaps stopped at unique decoding $(1 - R)/2$ and went vacuous at zero extension overhead ($m = n$). Can derivative-free Cramer-Pruning reach full **list-decoding capacity** past Johnson $1 - \sqrt{R}$ over $\mathbb{F}_{q^m}$ even at $m = N = sn$?
2. **Higher-order MDS (`MDS(3)`) codes over byte/word binary fields:** Can elementary Cauchy double-counting cut random-RS `MDS(3)` union bounds from $7^n/8^n$ down to $4^n$, and can explicit binary codes over $\mathbb{F}_{2^8}$ and $\mathbb{F}_{2^{16}}$ be exhaustively certified under the full raw Brakensiek-Gopi-Makam (BGM23) definition?
3. **Hardware-native cloud Maximally Recoverable Locally Repairable Codes (`MR-LRC`):** Production cloud storage operates over byte-aligned $\mathbb{F}_{2^8}$ and 16-bit $\mathbb{F}_{2^{16}}$, whereas prior algebraic `MR-LRC` constructions (`GGY20`, `GG22`) frequently blow up to $2^{18}..2^{24}$. We provide ready-to-use, exhaustively verified `GF(2^8)` and `GF(2^{16})` parity matrices (`data/certified_mrlrc_matrices.json`) beating `GG22` by up to `16x` and `GGY20` by up to `256x`.

## One-Command Reproduction

```bash
./verify.sh
```

Compiles all 3 C engines (`-O3 -Wall -Wextra -Werror`), verifies byte-exact regeneration of `data/certified_mrlrc_matrices.json`, and runs the 5-group exact Python suite (`python3 -W error`, stdlib-only) in ~4 seconds.

---

## Certified Results

### Theorem 9.1: Three Exact Rank-Metric Obstructions & Weighted-Degree Skew-Cramer Capacity MCA

- **Three proved obstructions:**
  1. *Frobenius-Shift Commutator Wall:* Naive $(f(\beta_i), f(\beta_i^q), \dots)$ folding collapses root-finding onto the entire $q^k$-size subfield subcode $\mathcal{L}_q(\mathbb{F}_q)[X]_{<k}$ (`16/16` live in $\mathbb{F}_{2^8}$).
  2. *Partial-Fraction Subspace-Design Wall:* Unrestricted $\gamma$-Folded Gabidulin fails the subspace-design bound for every $s \ge 2$ via $\beta_c = (1 + ct)^{-1}$ (`5/5` blocks hit in $\mathbb{F}_{5^{16}}$, avg kernel `0.50 >> R`).
  3. *Universal $q^e / q^m$ Lower Bound & Base-Field Rotation Wall:* Every rank-metric code obeys $\varepsilon_{\mathrm{MCA}}^{\mathrm{rk}} \ge q^e / q^m$ over $\mathbb{F}_{q^m}$ (ruling out $O(N/q^m)$ once $q^e \gg N$), and right-kernel rank-metric CA is false over $\mathbb{F}_q$ even at $e = 1$ (`16/16` live in $\mathbb{F}_{2^4} \subset \mathbb{F}_{2^{12}}$).
- **Weighted-Degree Skew-Cramer Capacity MCA ($\gamma$-Folded Gabidulin):** Using exact weighted $Z$-degree budget $T = \max(\ell, \lfloor \frac{m_{\mathrm{int}} \ell (q^D - 1)}{\Delta(q-1)} \rfloor)$, true Frobenius $\phi(P(Z)) = P(Z)^q$, and Block-Moore minimal-support equivalence (`0/1,800` mismatches), proves regular-regime exact-subspace rank-metric MCA up to capacity $1 - \frac{s}{s - m_{\mathrm{int}} + 1} R$ with error $O(\frac{t m_{\mathrm{int}} \ell}{\Delta(q-1)^2}) q^{D + k + t - m}$. Even at **zero extension overhead ($m = N = sn$)**, achieves `353.77b` to `727.37b` soundness at $N = 512..1024$; certified over ALL `4,096/4,096` points of $\mathbb{F}_{2^{12}}[Z]$ and `460/460` live dense rank-error decodings up to $\mathbb{F}_{2^{32}}$ ($\delta = 0.6667 > J = 0.6349$).
- **$\eta$-CFLRS MSRD & Sharp Sum-Rank Counterexample:** $\eta$-CFLRS achieves exact MSRD sum-rank distance and $\sigma(Z) = Z$ regular-regime block-Hamming MCA with zero $q^t$ blowup ($H_{\min} = 0$ certified on `17/17` challenges in $\mathbb{F}_{17^3}$), while an explicit $\ell = 2$ curve $u(Z) = (\alpha + Z\beta)(1, Z)$ proves sum-rank proximity gap is **false** under $\sigma(Z) = Z$ (`17/17` challenges at distance `1`, exact $d_{\mathrm{sr}}(u^{(1)}, C) = 2$).

### Theorem 9.2: 8-Line $O(n^2 \cdot 4^n)$ Random-RS `MDS(3)` Bound & Exhaustively Certified Binary `MDS(3)` Codes

- **Universal $4^n$ bound:** Elementary Cauchy double-counting with $\gcd(p_1, p_2)$ stripping proves $\Pr[\mathrm{RS}_k(A) \notin \mathrm{MDS}(3)] < \frac{n^2}{288(q - 2k_{\mathrm{eff}} + 1)} \cdot 4^n$ universally (`3.477^n` at $R = 1/4$, `2.263^n` at $R = 1/8$, saving `47.85b` to `104.28b` at $n = 64$), plus exact multiplicative $B_2/B_3$-Sidon equivalence accelerating verification from $O(n^8)$ to $O(n^5)$.
- **Full raw BGM23 binary certifications (0 failures):** $\mathbb{F}_{2^8}$ Frobenius-Hyperoval **`[10, 3]`-`MDS(3)`** (`924,176` raw triples, `857,675` overlapping, beating $\mathbb{F}_{2^8}$ RS `[9, 3]`), $\mathbb{F}_{2^8}$ RS `[8, 4]` (`735,130` raw triples), $\mathbb{F}_{2^{16}}$ RS `[25, 3]` (`2,656,500` brute `3x3` dets), and $\mathbb{F}_{2^{16}}$ RS `[14, 4]` (`885,885` brute dets).

### Theorem 9.3: Single-Point Pencil Lower Bound & Ready-to-Use Hardware-Native Cloud `MR-LRC` Matrices

| Code `(n, r, g, h, a=1)` | Host Field | Gain vs. `GG22` / `GGY20` | Exhaustive Determinants Checked (`0` bad) | Full-$H$ MR Patterns (`0` bad) |
| :--- | :---: | :---: | :---: | :---: |
| **`(18, 6, 3, h=3)`** | **`GF(2^8)`** | `2x` / `128x` smaller | `5,220` | `15,795` |
| **`(16, 8, 2, h=3)`** | **`GF(2^8)`** | matched / `256x` smaller | `3,276` | `4,256` |
| **`(20, 10, 2, h=3)`** | **`GF(2^8)`** | **`16x`** / `128x` smaller | `11,220` | `15,000` |
| **`(16, 8, 2, h=4)`** | **`GF(2^8)`** | **`16x`** / `65,536x` smaller | `7,168` | `7,952` |
| **`(192, 6, 32, h=3)`** (`k_data = 157`) | **`GF(2^{16})`** | **`4x`** / **`256x`** smaller | **`17,038,080`** | raw-$V$ + JSON readback |

All 6 ready-to-use matrices (including the exact `(16, 8, g=2, h=3)` geometric pencil counterexample hitting only `7 = r - 1` lines through $p = [0:0:1]$) are exported and byte-verified in `data/certified_mrlrc_matrices.json` (`31,529,276` total 16-code determinants + `47,259` full-$H$ MR patterns, `0` failures).

---

## File Manifest

| File | Role |
| :--- | :--- |
| `src/exp_fgab_rank_mca.c` | Compiled-C Folded-Gabidulin & Skew-Cramer rank-metric MCA verifier (`4,096/4,096` points, `460/460` live decodings, Block-Moore & obstructions) |
| `src/exp_mds3_binary.c` | Exhaustive raw-BGM23 binary `MDS(3)` verifier over `GF(2^8)`, `GF(2^9)`, and `GF(2^{16})` |
| `src/exp_mrlrc_cloud.c` | Exhaustive `GF(2^8)` & `GF(2^{16})` Cloud `MR-LRC` engine (`31.5M+` dets, `47,259` full-$H$ patterns) and JSON exporter/verifier |
| `src/verify_rank_mds_exact.py` | 5-group exact Python suite (`Fraction` bounds, $\mathbb{F}_{5^{16}}$ obstruction 1B, $\mathbb{F}_{17^3}$ $\eta$-CFLRS counterexample, $4^n$ bound, independent JSON full-$H$ check) |
| `data/certified_mrlrc_matrices.json` | Ready-to-use byte-aligned `GF(2^8)` and 16-bit `GF(2^{16})` Cloud `MR-LRC` parity matrices |
