# Pillar 10: Information-Theoretic True `Q-128` Proof-Size Lower Bounds, Global-Minimum Frontier, and Escape-Hatch Atlas

## Plain-English Motivation

What is the absolute smallest post-quantum proof size achievable by **any** hash-based Polynomial Commitment Scheme (WHIR, STIR, FRI, BaseFold, Brakedown, Binius-RS) at **True `Q-128`** ($T = 2^{128}$ quantum queries, error $\le 1/2$, `0b` PoW, zero unproven conjectures)? And can hash-based schemes ever break `< 100 KiB` at $K = 2^{20}$ field elements?

This pillar proves the exact information-theoretic floor across all three QROM ceilings (`CDHZ25` `50 B`, Tight Theorem A2 `49 B`, and Physical Grover + BHT `48 B`), certifies `54/54` global-minimum concrete schedules landing within `3.3% to 7.8%` of the absolute Johnson floor (including the first certified **sub-300 KiB pure WHIR PCS at $K = 2^{28}$**), and maps out every real engineering escape hatch (`PoW`, `Greyhound`/`LaBRADOR`, and `Q-80 / Q-96 / Q-100`).

## One-Command Reproduction

```bash
./verify.sh
```

Runs all 3 zero-dependency exact-`Fraction` Python 3 verifiers (`python3 -W error`, stdlib-only).

---

## Certified Results

### Theorem 10.1: Universal Binary Merkle Dominance & Exact Information-Theoretic Impossibility of Sub-100 KiB True `Q-128` (Front 1)

- **Universal Binary Merkle Dominance ($a = 2$ vs. $a = 3, 4, 8, 16$):** Exhaustively certified over all `65,535` non-empty subsets of $N = 16$ leaves ($S(a=2) \le S(a=4)$ on `100%`, strictly smaller on `55,734`) and non-power-of-$a$ balanced trees $N \in \{6, 8, 9, 10, 12\}$; QROM extraction multiplicity obeys $c_{\mathrm{target}}(a) = a + 1$ (`3` at $a = 2$ vs. `4, 5, 9, 17`). Random-query de-duplication saves strictly `< 0.89` hashes/query over worst-case cap-layer pruning.
- **Closed-Form Analytical Round-0 Convex Balance:** Optimal leaf payload is fixed at $u^* = B_H / \ln 2$ independently of $s_0$, proving why Kernel-Separation ($s_0 \cdot 2^{k_0}$) steals exactly $\log_2 s_0$ folding bits and combines with Low-Rate Cauchy-Schwarz ($s = \Omega(1/R)$) into a double wall (`>= 204.83 KiB`).
- **Sharp `< 100 KiB` Impossibility Theorem ($K = 2^{20}$ field elements, `0b` PoW, zero conjectures, hash-only):** Mathematically **impossible** even under the idealized Physical Grover + BHT (`48 B`) ceiling with zero algebraic error, zero sumcheck/OOD bytes, and $R_0 = 1/512$:
  - *Ideal Unfolded Johnson:* `131.87 - 152.68 KiB` (Thm A2 `49 B` WC, $R_0 \ge 1/128$; `>= 121.34 KiB` even at $R_0 = 1/512$).
  - *Magic $(1 - R)$ Folded + Kernel-Sep ($s_0 = 16$):* `167.01 - 180.89 KiB` (even $s_0 = 8$: `>= 142.32 KiB`).
  - *Exact Folded-RS + Kernel-Sep:* `204.83 - 226.64 KiB`.
  - *1-Round Tensor / Brakedown:* `125.59 - 251.12 KiB` ($O(\sqrt{K})$).
  - Only **unproven** Ideal Unfolded Capacity (`74.30 - 87.96 KiB`) clears `< 100 KiB` at $K = 2^{20}$ (and still fails at $K \ge 2^{24}$: `>= 107.26 KiB`!).

### Theorem 10.2: Certified Global-Minimum True `Q-128` Pure WHIR Frontier & True-`DegCor` STIR Comparison (Front 2)

| Size $K$ | Certified Pure WHIR Champion (`0b` PoW, Zero Conj.) | `CDHZ25` (`50 B`) WC | **Thm A2 (`49 B`) WC** | **Thm A2 (`49 B`) Exp** | Gap to IT Johnson Floor |
| :---: | :--- | :---: | :---: | :---: | :---: |
| **$2^{20}$** ($R_0 = 1/128$) | **`RS20-320` P3 WHIR** | `154.39 KiB` | **`148.64 KiB`** | **`144.28 KiB`** | `+7.1%` |
| **$2^{20}$** ($R_0 = 1/256$) | **`RS21-315` P3 WHIR** *(beats Hyb-STIR `143.42`)* | `153.56 KiB` | **`143.24 KiB`** | **`139.13 KiB`** | `+6.8%` |
| **$2^{20}$** *(native KB)* | **`KB-E12` $d \le 2$** / **`KB-E10` ($X^{10}+X+6$)** P3 WHIR | `169.89 KiB` | **`164.61 KiB`** | **`160.39 KiB`** | `+7.8%` |
| **$2^{24}$** ($R_0 = 1/256$) | **`RS24-336` P3 WHIR** | `229.47 KiB` | **`220.52 KiB`** | **`215.48 KiB`** | `+7.2%` |
| **$2^{28}$** ($R_0 = 1/256$) | **`RS32-352` P3 WHIR** *(first `< 300 KiB` pure WHIR!)* | `311.08 KiB` | **`298.47 KiB`** | **`292.43 KiB`** | `+3.3%` |

- **Field impossibility boundaries (`0b` PoW):** `F_{2^{128}}` (`<= 49.90 bQ`), `KB-E6` (`<= 78.86 bQ`), `BLS12-381` (`<= 113.32 bQ`), and `F_{2^{256}}` (`<= 113.90 bQ`) are provably impossible; `KB-E9` is non-succinct (`4.54 MiB`), making **`KB-E10` (`309.89 b`)** the true succinct KoalaBear floor.
- **Pure WHIR vs. exact true-`DegCor` STIR:** Enforcing ACFY24's exact pre-fold `DegCor` curve degree $\ell = d_{\mathrm{comb}}$ shows Pure WHIR beats Univ-STIR on `GL-E5` (`189.76` vs. `189.95 KiB`), clears `Q-128` on `GL-E6` and `p384_NTT` where `d<=2` STIR fails, beats Hybrid STIR PCS on `RS21-315`, and crushes folded STIR by `33 to 90 KiB`.

### Theorem 10.3: Escape-Hatch Atlas (PoW Grinding Wall & `Q-80 / Q-96 / Q-100` Ladder, Front 3)

- **PoW grinding barrier (`+w/2 bQ`):** Moderate `16b - 24b` PoW trims `RS20 P3` by only `-7.70 to -10.86 KiB`; breaking `< 100 KiB` WC via PoW alone requires **`w >= 105b`** (`RS20` $1/128$) or **`w >= 97b`** (`RS21` $1/256$), physically impossible.
- **Realistic quantum budgets shatter `< 100 KiB` hash-only:**
  - **`Q-80` (`32 B` `SHA-256` works!):** `KB-E7` P3 **`83.54 / 81.79 KiB`**, `RS20` P3 **`76.52 / 74.77 KiB`** (`0b` PoW).
  - **`Q-96` (`37 B` Thm A2):** `RS20` P3 **`96.22 / 93.73 KiB`** (`0b` PoW); `KB-E8` P3 **`99.67 / 97.41 KiB`** (`16b` PoW, beating Univ-STIR).
  - **`Q-100` ($\mathbb{F}_{2^{260}}$):** `38 B` beats `39 B` at `0b` PoW (`102.17 / 99.39 KiB` pure WHIR, `< 100 KiB` Exp!); `39 B` beats `38 B` at `16b` PoW (`96.00 / 93.50 KiB`).

---

## File Manifest

| File | Role |
| :--- | :--- |
| `src/verify_front1_lower_bound.py` | Exact-`Fraction` verifier for Binary Merkle dominance (`65,535` subsets), 3-regime QROM floors, Round-0 convex balance, and exhaustive DP lower bounds |
| `src/verify_front2_global_min.py` | Exact-`Fraction` verifier for Rabin irreducibles, impossible-field ceilings, and `54/54` global-minimum Pure WHIR vs. true-`DegCor` STIR schedules |
| `src/verify_front3_escape_hatches.py` | Exact-`Fraction` verifier for `0b..116b` QROM PoW grinding sweep, Rabin irreducibles (`KB-E7/8`, `GL-E4`), and `Q-64..Q-128` ladder |
