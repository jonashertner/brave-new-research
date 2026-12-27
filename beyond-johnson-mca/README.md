# Pillar 3: All-Order Non-Ramsey Prime-Field & Plain AG-Code MCA and True Post-Quantum (`Q-128`) WHIR

## Plain-English Motivation

Hash-based zero-knowledge virtual machines (zkVMs) such as RISC0, SP1, OpenVM, Pico, and ZisK rely on Reed-Solomon proximity tests (FRI, STIR, WHIR) compiled with Fiat-Shamir over Merkle trees. Two stark realities collide when moving to provable 128-bit post-quantum security (`True Q-128`) under CDHZ25 Theorem 11.3 in the Quantum Random Oracle Model (`QROM`):

1. **Every 128-bit zkVM tracked in `ethereum/soundcalc` (`aa65454`) currently delivers at most 59.34 provable bits of QROM security** (and 47.34 to 51.34 bits without PoW grinding), because Grover halves round-by-round soundness while 32-byte Merkle trees hit a cubic collision wall (`O(t^3 / 2^256)`).
2. **Crossing the classical Johnson radius $1 - \sqrt{R}$ provably over prime fields** (without conjectures and without folding the code) was long blocked by Ramsey-type / exponential list-size bounds.

This pillar delivers: (i) an **All-Order $d \ge 1$ Non-Ramsey Prime-Field Mutual Correlated Agreement (`MCA`)** engine verified in C and exact rational Python; (ii) **exact-Fraction certification of 75/75 WHIR schedules** (including sub-170 KiB True `Q-128` Johnson schedules and Beyond-Johnson unfolded prime-field schedules cutting `BLS12-381` to `105.90 KiB`, `KoalaBear^{12}` to `192.45 / 182.93 KiB`, and `Goldilocks^6` to `199.62 KiB`), the exact **`B_min = 50 B` / `BLAKE3-400` 256-bit CV trap**, and certified 2-adic prime replacements `p384_NTT` and `p521_NTT`; and (iii) a **Plain One-Point AG-Code Beyond-Johnson MCA** lift verified live over $\mathbb{F}_{1009}$ for both elliptic ($g = 1$) and hyperelliptic ($g = 2$) curves.

## One-Command Reproduction

```bash
./verify.sh
```

Compiles the C 2D-DP engine (`-O3 -Wall -Wextra -Werror -shared -fPIC`) and executes all 3 Python verifiers (`python3 -W error`, stdlib-only) in ~3 seconds.

---

## Certified Results

### Theorem 3.1: All-Order ($d \ge 1$, Arbitrary $\ell \ge 1$) Non-Ramsey Pole-Order Prime-Field MCA

Over any finite field $\mathbb{F}_q$ of characteristic $p > \max(K - 1, B_{\mathrm{tot}})$ (covering prime fields $\mathbb{F}_p$ and native prime extensions such as `KoalaBear^{11}`, `KoalaBear^{12}`, `Goldilocks^6`), Split Pole-Order Curve Descent + sequential proper $r = 2$ Cartier cuts in the Chow ring $A^*(\mathbb{P}^1_Z \times \mathbb{P}^{s+1}_a)$ + single-cut degree-tree collapse yields explicit non-Ramsey bad-set bounds:
$$|\mathrm{Bad}_d(N, K, A, \ell)| = O\!\Big(\big(B^2(2K) + \rho_{\mathrm{gap}}\big)\big(d \rho_{\mathrm{gap}}^d B^{d+1} D_Z (2K)^d + \ell \rho_{\mathrm{gap}}^{d-1} B^{d+1} N (2K)^{d-1}\big)\Big) = O_{d, R, \varepsilon}(\ell \cdot N^{d+1}).$$

- **Exact C 2D-DP Engine (`src/rbm_allorder.c`):** Uses the exact LP maximum `max_wb = ((d - 1) * cap) / (alpha_w + beta_w * (d - 1))`, verified bit-for-bit (`==`) against brute-force simplex enumeration across all 7 multi-variable remainder edge cases, verified `5/5` against live `GF(1009)` RREF for $d = 1..5$, and verified across all 6 orders $d = 1..6$ at $N = 2^{20}, R = 1/32$ (`delta = 0.8396 -> 0.8754`, `67.33b -> 226.33b`, zero `u128` overflow).

### Theorem 3.2: QROM zkVM Audit, `B_min = 50 B` / `BLAKE3-400` CV Trap & 75/75 Exact-Fraction WHIR Schedules

| Domain / Finding | Exact Certified Result |
| :--- | :--- |
| **9 Live `ethereum/soundcalc` (`aa65454`) zkVMs** | Provable CDHZ25 QROM security ranges from `19.34b` (`RISC0`) to `59.34b` (`Pico`, `Venus`, `ZisK`, `zkDTVM`), and `47.34b..51.34b` without PoW; `leanVM` calibrates at `57.84b` QROM / `62.15b` Grover ceiling. |
| **Dual Q-128 Wall & `B_min = 50 B`** | Exact bit floor `398b` (`49.75 B`), byte floor **`50 B` (`400b`)** for both shared (`min RBR = 265.69b`) and domain-separated (`265.62b`) oracles; `32 B`, `48 B` (`SHA-384`), and `49 B` hashes are provably impossible for True `Q-128`. `SHA-512` achieves `eps_Merkle = 2.16e-35` (shared) / `1.79e-35` (domain-separated). |
| **`BLAKE3-400` 256-bit CV Trap** | Truncating an XOF built on a 256-bit internal chaining value (`BLAKE3-400`) collapses to BHT collisions at `2^{86.02}` (breaking `Q-128`), whereas 512-bit CV/capacity hashes (`BLAKE2b-400`, `SHAKE256-400`, `SHA-512/400` with FIPS 180-4 Sec. 5.3.6 IV) stay safe at `2^{171.35}`. |
| **2-Adicity Guard (`p384_NTT`, `p521_NTT`)** | Literal NIST `P-384` and `P-521` have $v_2(p - 1) = 1$, making standard multiplicative RS-WHIR impossible. Drop-in Miller-Rabin-certified 2-adic primes `p384_NTT = 2^{384} - 369 * 2^{32} + 1` and `p521_NTT = 2^{521} - 245 * 2^{32} + 1` ($v_2 = 32$) preserve exact byte widths (`48 B`, `66 B`) and soundness. |
| **Zero-Conjecture True `Q-128` Johnson WHIR** | Sub-170 KiB (`169.27 KiB` fast prover `P1`, `160.56 KiB` size-minimal `P3`, `0b` PoW, `50 B` hash). |
| **Beyond-Johnson Unfolded WHIR (Classical `128b`, `+24 B` PoW nonces)** | `BLS12-381`: **`105.90 KiB`** (vs `117.34 KiB` unbounded-$s$ `[LXYZ26]` J); `p384_NTT`: **`136.66 KiB`** (vs `154.98 KiB`); `p521_NTT`: **`173.95 KiB`** (vs `197.32 KiB`). |
| **Beyond-Johnson Unfolded WHIR (True `Q-128`, `50 B` hash, `0b` PoW)** | `KB-E11` (R0 interleaved; P3 R1-2 interleaved/4-coset): **`195.38 / 185.90 KiB`** (vs `203.43 / 190.29 KiB` J); `KB-E12` (R0 interleaved): **`192.45 / 182.93 KiB`** (vs `207.94 / 193.92 KiB` J); `GL-E6` (all smooth): **`207.39 / 199.62 KiB`** (vs `226.31 / 216.17 KiB` J); `p384_NTT`: **`278.18 / 266.65 KiB`** (vs `304.93 / 290.01 KiB` J); `p521_NTT`: **`321.61 / 306.79 KiB`** (vs `365.58 / 343.87 KiB` J). |

### Theorem 3.3: Plain One-Point AG-Code Beyond-Johnson Non-Ramsey MCA

Let $C / \mathbb{F}_q$ ($\operatorname{char}(\mathbb{F}_q) = p > \max(m, B_{\mathrm{tot}})$) be a smooth projective curve of genus $g$ with meromorphic differential $\omega$ whose effective canonical divisor $K_C = \operatorname{div}(\omega) = e_\infty P_\infty + \sum_{Q \in S_{\mathrm{fin}}} k_Q Q$ is disjoint from the evaluation set $D \subseteq C(\mathbb{F}_q) \setminus \{P_\infty\}$.

- **Exact canonical-derivation pole order:** For every $j \ge 1$,
  $$D_\omega^{[j]}\big(H^0(C, m P_\infty)\big) \subseteq H^0\!\Big(C,\; (m + j)P_\infty + j K_C + (j - 1)\sum_{Q \in S_{\mathrm{fin}}} Q\Big), \qquad w_j = m + j(2g - 1) + (j - 1)|S_{\mathrm{fin}}|.$$
  The clean bound $w_j = m + j(2g - 1)$ holds verbatim if and only if $S_{\mathrm{fin}} = \emptyset$, i.e., $\operatorname{div}(\omega) = (2g - 2)P_\infty$ (automatically satisfied by every elliptic curve $g = 1$, every odd-degree hyperelliptic curve $y^2 = f_{2g+1}(x)$, and every Hermitian curve $y^r + y = x^{r+1}$).
- **Exact regime distinction for $N > p$:** Static list decoding ($D_Z = 0$) works directly over $\mathbb{F}_p$ with $N \approx p + 2g\sqrt{p} > p$ (giving polynomial list size $|L_d| = O_d(N^d)$ beyond the Johnson radius), whereas non-vacuous curve-MCA ($|\mathrm{Bad}_d|/q \ll 1$) breaking the base-field $N \le p$ evaluation barrier uses subfield evaluation points $D \subseteq C(\mathbb{F}_p)$ inside an extension field $\mathbb{F}_q = \mathbb{F}_{p^e}$ ($e \ge d + 2$, preserving $p > \max(m, B_{\mathrm{tot}})$).
- **Live $\mathbb{F}_{1009}$ verification:** Confirmed exact local constraint rank $\le R_{\mathrm{BM}}$ (`23 <= 23` at $d=1$, `30 <= 30` at $d=2$) and **`40 / 40` bit-exact nonlinear Taylor-ODE codeword reconstructions** via Kopparty's regular map $\Phi_{\gamma^*}$ on both $E : y^2 = x^3 + x + 1$ ($g = 1$) and $C_2 : y^2 = x^5 + x + 1$ ($g = 2$).

---

## File Manifest

| File | Role |
| :--- | :--- |
| `src/rbm_allorder.c` | Fast exact all-order ($d = 1..6$) Block-Min & 2D-DP C library with exact `max_wb` ceiling and `GF(p)` RREF verifier |
| `src/verify_rbm_allorder_dp.py` | `ctypes` verifier checking `7/7` bit-exact DP-vs-brute edge cases, `5/5` `GF(1009)` RREF, and `6/6` $d = 1..6$ frontier configs |
| `src/verify_q128_and_beyond_johnson_whir.py` | Zero-dependency exact-`Fraction` verifier for all 75/75 WHIR schedules, 9/9 `soundcalc` zkVMs, `B_min = 50 B`, `BLAKE3-400` CV trap, and 2-adic primes |
| `src/verify_plain_ag_mca.py` | Live $\mathbb{F}_{1009}$ verifier for Gorenstein vs. finite-zero pole orders, local RREF rank $\le R_{\mathrm{BM}}$, and `40/40` nonlinear Taylor-ODE recoveries ($g = 1, 2$) |
