# Pillar 8: Explicit Shioda-Inose K3 Modularity Proofs ($S_{K20}$, $S_{K50}$) and 252-Bit `SQIsign2D` Isogeny Benchmarks

## Plain-English Motivation

This pillar unites two deep sides of explicit K3 surface and abelian-surface arithmetic:

1. **Pure arithmetic geometry (Unconditional 3D Modularity):** Pillar 1 established unconditional Picard number $\rho = 19$ for the two non-CM Hurwitz K3 surfaces $S_{K20}$ and $S_{K50}$, leaving full all-$\ell$ Galois-representation modularity open. Neither $S_{K20}$ nor $S_{K50}$ is itself a Kummer or Shioda-Inose surface ($T(S_{K20}) \cong U(4) \oplus \langle 6 \rangle$, $T(S_{K50}) \cong U(3) \oplus \langle 30 \rangle$). By constructing explicit, zero-twist $\mathbb{Q}$-rational chains of Hermite degree-4 maps, 2-neighbor elliptic fibrations, and Velu 2- and 3-isogenies to $\mathrm{Km}(E_{20a2} \times E_{20a3})$ and $\operatorname{Inose}(E_{50a3} \times E_{50a4})$, we prove full 3-dimensional modularity **unconditionally for every prime $\ell$**!
2. **Post-quantum isogeny cryptography (`SQIsign2D`):** Can explicit elliptic-K3 / Shioda-Inose $(2,2)$-isogeny formulas (van Geemen-Sarti, Kuwata Kummer pencil, or Hermite 2-neighbor maps) beat Dartois-Maino-Pope-Robert (`DMPR` 2024) Level-2 Theta $(2,2)$-isogenies over a real 252-bit `SQIsign2D` prime $p = 2^{142} \cdot 3^{69} - 1$? We build, cross-verify bit-for-bit in C and Python, and benchmark all three engines on an authentic 128-step Kani diamond, delivering a rigorous, candid negative verdict.

## One-Command Reproduction

```bash
./verify.sh
```

Compiles `sqisign2d_isogeny_bench.c` in both `-DCOUNT_OPS=1` and `-DCOUNT_OPS=0` modes (`-O3 -Wall -Wextra -Werror`), runs the 128-step Kani diamond + K3 exact op-count verifier and independent Python reference cross-verifier, and automatically executes the full symbolic `sympy` modularity proof verifier when `sympy` is installed (installed automatically in GitHub Actions CI).

---

## Certified Results

### Theorem 8.1: Unconditional Zero-Twist All-$\ell$ Modularity of $S_{K20}$ and $S_{K50}$

Every birational step, Velu isogeny, Hermite quartic syzygy, Salmon-Fisher covariant pullback, and fiber saturation argument is verified to exact symbolic `diff == 0` in `src/verify_objective1_modularity.py`:

1. **$S_{K20}$ Full 3D Modularity:** Exact saturated lattice $\det \mathrm{NS}(S_{K20,\overline{\mathbb{Q}}}) = +96$, $T(S_{K20}) \cong U(4) \oplus \langle 6 \rangle$ (via the explicit half-section $Q$ with $2Q = \pm P_i$, $h(Q) = +1/4$). Explicit zero-twist $\mathbb{Q}$-rational chain:
   $$S_{K20} \xrightarrow{4:1} E_w \cong_{\mathbb{Q}} E_{t,1} \xrightarrow{2:1} E_{t,1}' \cong_{\mathbb{Q}} K_1 \xrightarrow{2:1} K_1' \xleftarrow{4:1} \mathrm{Km}(E_{20a2} \times E_{20a3}) \xleftarrow{2:1} E_{20a2} \times E_{20a3},$$
   proving $T(S_{K20}) \otimes \mathbb{Q}_\ell \cong_{G_{\mathbb{Q}}} \operatorname{Sym}^2(H^1_{\text{\'et}}(E_{20a}, \mathbb{Q}_\ell))$ for **every prime $\ell$** and unconditionally eliminating spurious primes $11$ and $41$ via the good-reduction model $E_{t,2}$ ($\Delta(t) = 64000000\, t^8(t-256)(t-16)^3(t+64)^2$).
2. **$S_{K50}$ Full 3D Modularity:** Exact saturated lattice $\det \mathrm{NS}(S_{K50,\overline{\mathbb{Q}}}) = +270$, $T(S_{K50}) \cong U(3) \oplus \langle 30 \rangle$. Explicit zero-twist $\mathbb{Q}$-rational chain:
   $$S_{K50} \xrightarrow{3:1} S_{K50}' \cong_{\mathbb{Q}} E_U \xrightarrow{2:1} E' \cong_{\mathbb{Q}} E_W \xrightarrow{2:1} E_v \cong_{\mathbb{Q}} C_s \cong_{\mathbb{Q}} \operatorname{Inose}(E_{50a3} \times E_{50a4}) \xleftarrow{36:1} E_{50a3} \times E_{50a4},$$
   with explicit Salmon-Fisher covariant map $\Psi$ satisfying $\Psi^*(\omega_{\mathrm{Inose}}) = +2\,\omega_{E_{50a3}} \wedge \omega_{E_{50a4}}$, proving $T(S_{K50}) \otimes \mathbb{Q}_\ell \cong_{G_{\mathbb{Q}}} \operatorname{Sym}^2(H^1_{\text{\'et}}(E_{50a}, \mathbb{Q}_\ell))$ for **every prime $\ell$**.

### Theorem 8.2: 252-Bit `SQIsign2D` Kani Diamond Cross-Verification & Candid Elliptic-K3 Verdict

Over the 252-bit `SQIsign2D` prime $p = 2^{142} \cdot 3^{69} - 1$ ($\mathbb{F}_{p^2} = \mathbb{F}_p[i]/(i^2 + 1)$) with exact 128-step Kani diamond $2^{128} = 3^{69} + u^2 + v^2$:

| Engine / Primitive | Exact $\mathbb{F}_{p^2}$ Ops (M, S, a, I) | Exact $\mathbb{F}_p$ Muls | Apple Silicon Timing | Verdict |
| :--- | :---: | :---: | :---: | :--- |
| **DMPR (2024) Level-2 Theta: Full Chain (Steps 2..128)** | `0` generic inversions | **`61,566`** | **`0.937 ms`** | **62.4x faster** than affine-Cantor Richelot; exact `{1728, j(E_3)}` bit-match |
| **Classical Richelot: Full Chain (Steps 2..128)** | `8,843 I` | `3,885,207` | `58.474 ms` | Exact `{1728, j(E_3)}` bit-match in C & Python |
| **DMPR Theta Point Eval (proj / norm)** | `4M+4S+16a` / `3M+4S+16a` | `20` / `17` | `321.2 ns` / `275.8 ns` | Strict winner for generic $(2,2)$-isogeny chains |
| **K3 van Geemen-Sarti 1D Kummer-line `(X:Z)`** | `3M + 2S + 2a` | `13` | `193.0 ns` | Fixed 1D fiber only (cannot chain distinct $(2,2)$ steps without fibration jump) |
| **K3 Kuwata Split `(2,2)` / Hermite 2-Neighbor** | `8M+2S+4a` / `16M+2S+40a` | `28` / `52` | `423.8 ns` / `893.2 ns` | **Candid Negative:** strictly slower than DMPR Level-2 Theta |

---

## File Manifest

| File | Role |
| :--- | :--- |
| `src/verify_objective1_modularity.py` | Zero-black-box `sympy` proof verifier checking every saturation, Hermite/Velu/2-neighbor/Inose identity (`diff == 0`) for $S_{K20}$ and $S_{K50}$ |
| `src/verify_sqisign2d_reference.py` | Independent zero-dependency Python 3 reference over $p = 2^{142} \cdot 3^{69} - 1$ verifying Richelot, DMPR Theta, and K3 formulas bit-for-bit |
| `src/sqisign2d_isogeny_bench.c` | Portable C11 4-limb CIOS Montgomery implementation, exact op counter (`-DCOUNT_OPS=1`), and timing suite (`-DCOUNT_OPS=0`) |
| `src/sqisign2d_testvec.h` | Authentic 128-step Kani diamond and K3 test vectors over $p = 2^{142} \cdot 3^{69} - 1$ |
