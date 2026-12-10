# Coupled Schur–Blaschke Rigidity and Sharp Two-Sided Bounds on Harald Bohr's Bidisk Radius $K_2$

**Author:** Lluis Eriksson  
**License:** MIT  

This repository contains the complete, zero-float verification triad (pure `__int128` C, AST-audited exact-rational Python, and standalone `Init`-only Lean 4.36.0) and LaTeX manuscript for the paper:

> **Coupled Schur–Blaschke Rigidity and Sharp Two-Sided Bounds on Harald Bohr's Bidisk Radius $K_2$**

## Main Results

1. **Theorem 1 (New World-Record Lower Bound):**
   $$K_2 > \frac{3021}{10000} = 0.302100$$
   Improves the standing late-2026 lower bound ($0.301665$) by **$+0.000435$** (closing $37.5\%$ of the remaining gap $[0.301665, 0.30282528]$) using only $S_2 = \sqrt{2}$, $S_3 = 5/3$, $S_4 \le 2$, and the elementary 4-line root-of-unity bound $S_k \le \sqrt{k}$ ($k \ge 5$). Certified over all `1,285,413` leaves (`1,285,397` dyadic splits, `1,094,018` certified, `191,395` infeasible, `FAILURES=0`, max leaf UB `8,796,075,428,343 / 2^{44} < 1/2` by `17,593,865` ulps).

2. **Theorem 2 (Bidegree-$(1,1)$ Rational Inner Extremizer & Pure-Kernel Upper Bounds):**
   $$h_\lambda(z_1, z_2) = \frac{\frac{z_1 + z_2}{2} - \lambda z_1 z_2}{1 - \lambda \frac{z_1 + z_2}{2}} \qquad (|\lambda| = 1)$$
   with 1-line algebraic Schur identity, explicit $U(3)$ Agler unitary realization, and Lean 4.36.0 pure-kernel Pythagorean witnesses:
   - $(20, 99, 101)$, $M = 40 \implies K_2 < \dfrac{3028255}{10^7} = 0.3028255$;
   - $(245, 1188, 1213)$, $M = 45 \implies K_2 < \dfrac{302825285}{10^9} = 0.302825285$.

3. **Theorem 3 (Exact Boundary Rigidity on $a + b = 1$ & $D = 5$ Pure-Kernel Bound):**
   $$K_2\big|_{\partial,\, a = b = 1/2} > \frac{3025}{10000} = 0.302500$$
   certified by an exhaustive tiling of $[0, 1] \times [-1, 1]$ into **75** exact-integer 2D affine-arithmetic boxes (`certs/thm3_boundary_cert_3025.json`, max UB `2,147,465,494 / 2^{32} < 1/2` by `18,154` ulps), verified directly inside the pure Lean 4.36.0 kernel.

## Reproducing All Three Verification Layers

### 1. Zero-Float, Zero-`libm` Pure `__int128` C Verifier ($B = 2^{44}$)
```bash
gcc -O3 -Wall -Wextra -Werror src/verify_tree_exact_int.c -o src/verify_tree_exact_int
gunzip -k certs/bohr_k2_cert_3021.bin.gz
./src/verify_tree_exact_int certs/bohr_k2_cert_3021.bin
```
Expected SHA-256 of `certs/bohr_k2_cert_3021.bin`:  
`ebc537d3eea1745474484677968a9cb0f975526ac95290ca4b04e5c5f050f37b`

### 2. AST-Audited Zero-Float Exact-Rational Python Suite (`6/6 pytest`)
```bash
pytest -v
```
Audits `src/verify_all.py` (zero float literals, zero `/` true-division, zero numeric imports) and `src/verify_tree_exact_int.c` (zero `float`, `double`, `math.h`), then independently verifies Theorems 1, 2, and 3 plus the full binary certificate tree.

### 3. Standalone `Init`-Only Lean 4.36.0 Formalization (15/15 Theorems)
```bash
lean -DwarningAsError=true lean/BohrBidiskRigidity.lean
```
Verifies all 15 theorems (7 universal symbolic ring/inequality lemmas + Vandermonde inverse + $LDL^H$ spectral norm + Region A/B closures + both Pythagorean upper bounds + all 75 boxes of Theorem 3) with **0 warnings**, **0 `sorryAx`**, and **0 `Lean.ofReduceBool`**.

## Repository Layout
- `paper/bohr_bidisk_coupled_rigidity.tex`, `paper/bohr_bidisk_coupled_rigidity.pdf`: Complete A4 manuscript with verbatim exact-$\mathbb{Q}/\mathbb{Z}$ certificates in Appendix A.
- `lean/BohrBidiskRigidity.lean`, `lean/lean-toolchain`: Standalone Lean 4.36.0 formalization.
- `src/verify_tree_exact_int.c`: Zero-float, zero-`libm` `__int128` tree verifier.
- `src/verify_all.py`: AST-audited zero-float exact-rational verifier.
- `src/bohr_k2_polar_aa1.c`, `src/bohr_k2_gen_tree.c`, `src/gen_thm3_boundary_cert.py`, `src/emit_lean_bohr.py`: Certificate generators.
- `certs/bohr_k2_cert_3021.bin.gz`, `certs/thm3_boundary_cert_3025.json`: Compressed Theorem 1 split tree and Theorem 3 75-box certificate.
- `tests/test_bohr_k2.py`: Full `pytest` test suite.
