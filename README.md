# Boundary Inverses of Legendre-Symbol Matrices and Resolutions of Conjectures of Sun, Chapman, and Ren

[![Formal Verification & Manuscript Build](https://github.com/zxc676767/legendre-determinants-boundary-inverses/actions/workflows/verify.yml/badge.svg)](https://github.com/zxc676767/legendre-determinants-boundary-inverses/actions/workflows/verify.yml)
[![Lean 4.37.1 + Mathlib4](https://img.shields.io/badge/Lean-4.37.1%20%2B%20Mathlib4-blue)](lean/)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)

This repository contains the complete `amsart` LaTeX manuscript, an end-to-end **Lean 4 + Mathlib4 (`v4.37.1`)** formalization (**14,349 lines**, **0 `sorry`s**, **0 custom axioms**, **0 warnings**), a standalone zero-dependency core-Lean algebraic verification file, and an exact 128-bit rational verification suite in Rust for the paper:

> **Boundary Inverses of Legendre-Symbol Matrices and Resolutions of Conjectures of Sun, Chapman, and Ren**

---

## Mathematical Highlights

Let $p = 2n + 1 > 3$ be an odd prime and $\chi(a) = \left(\frac{a}{p}\right)$ be the Legendre symbol modulo $p$ (with $\chi(0) = 0$). By establishing a **Universal Bordered-Minor Reduction Identity** (**Theorem 1.1**), explicit **Master Boundary Inverse Theorems** for the Hankel–Legendre matrices $H_p = [\chi(j+k)]_{0\le j,k\le n}$ and $H_p^{(-1)} = [\chi(j+k-1)]_{0\le j,k\le n}$ (**Theorem 1.2(A)–(B)**) and the Toeplitz–Legendre matrix $E_p = [\chi(j-k)]_{0\le j,k\le n}$ (**Theorems 1.3–1.4**), and a unified **cyclotomic $q$-binomial shifted-vector decomposition** of $E_p^{-1}\mathbf{u}_+$ (**Lemma 4.2**), we simultaneously settle **19 open conjectures** and prove **3 new closed-form theorems**:

1. **17 Open Four-Variable Determinant Conjectures of Z.-W. Sun** (`arXiv:2405.03626`):
   - Conjectures **3.1(i)**, **3.1(ii)**, **3.3**, **3.5(i)**, **3.5(ii)**, **3.6(i)**, **3.6(ii)** (together with unified two-line recoveries of **3.2(i)** and **3.2(ii)**);
   - **All** shifted Hankel and shifted Toeplitz conjectures in Section 4: Conjectures **4.1(i)**, **4.1(ii)**, **4.2**, **4.3**, **4.4**, **4.5**, **4.6(i)–(ii)**, **4.7**, **4.8**, and **4.9**.
2. **Robin Chapman's 2003 Conjecture**:
   $$\det\left[\left(\frac{j - i}{p}\right)\right]_{1 \le i, j \le \frac{p-3}{2}} = 1 \qquad \text{for every prime } p > 3 \text{ with } p \equiv 3 \pmod 4.$$
3. **C.-K. Ren & Z.-W. Sun's Conjecture 1.1** (`arXiv:2507.18589`, 2025) on the row-modified Toeplitz matrix $C_p(x)$ for all primes $p > 3$.
4. **Three New Closed-Form Theorems**:
   - **Exact closed form & strict positivity of Sun's constant $n_p$** (and full 4-variable extension of Conjecture 4.6(i) for $p \equiv 1 \pmod 4$):
     $$n_p = \frac{p(p-1)b_p - 2(p-3)a_p - 4}{4} \in \mathbb{Z}_{>0}.$$
   - **Exact closed form & integrality of Ren–Sun's constant $d_p$** ($p \equiv 1 \pmod 4$):
     $$d_p = \frac{p+1}{2}a_p' - p b_p' \in \mathbb{Z}.$$
   - **New 4-variable closed-form evaluation of $\det[\Phi_{-1}^+(j,k)]_{0 \le j,k \le n-1}$ for $p \equiv 1 \pmod 4$** (the missing counterpart to Sun's Conjecture 4.4).

---

## Repository Architecture & Lean 4 + Mathlib4 Module Map

| File / Module | Lines | Paper Sections & Theorems Formalized |
| :--- | ---: | :--- |
| [`main.tex`](main.tex) | 1,076 | Complete journal-ready `amsart` LaTeX manuscript (Sections 1–6 & bibliography) |
| [`lean/LegendreDeterminants/ArithmeticInvariants.lean`](lean/LegendreDeterminants/ArithmeticInvariants.lean) | 555 | Genuine Mathlib `Matrix` definitions (`Hp`, `HpM1`, `Ep`, `PhiPlus`, `PhiMinus`, `RenSunMatrix`), symmetries, `Dp_pos`, `np_integrality_and_positivity`, `dp_integrality`, `dirichlet_half_interval_sum` |
| [`lean/LegendreDeterminants/BorderedMinor.lean`](lean/LegendreDeterminants/BorderedMinor.lean) | 1,034 | Section 2: **Theorem 1.1** (`bordered_minor_reduction` for arbitrary dimension $N$ and deletion rank $r$), `bordered_minor_r0`, `bordered_minor_r1`, `bordered_minor_r2`, `cyclic_col_shift_rank3_reduction` |
| [`lean/LegendreDeterminants/CyclotomicResidues.lean`](lean/LegendreDeterminants/CyclotomicResidues.lean) | 3,983 | Section 3: **Lemmas 3.1–3.3** and **Theorem 1.2(A)–(B)** (`thm_1_2A_mod1`, `thm_1_2B_mod1`, `thm_1_2A_mod3`, `thm_1_2B_mod3`) |
| [`lean/LegendreDeterminants/ToeplitzKernels.lean`](lean/LegendreDeterminants/ToeplitzKernels.lean) | 6,455 | Sections 4–5: Vsemirnov's factorizations of `Ep`, **Lemma 4.1** (`KInvMat`), **Lemma 4.2** (unified $q$-binomial shifted-vector decomposition of $E_p^{-1}\mathbf{u}_+$), **Lemma 5.1** (`KtildeInvMat` & `KPlusInvMat`), **Theorems 1.3 & 1.4** (`thm_1_3_mod3`, `thm_1_4_mod1`) |
| [`lean/LegendreDeterminants/MainTheorems.lean`](lean/LegendreDeterminants/MainTheorems.lean) | 2,053 | Section 6: All **40 `Matrix.det` branches** of **Theorems 1.5–1.9** (`thm_1_5_*` .. `thm_1_9_*`, `chapman_2003_conjecture`), `neg_chiK_two_eq_pow_mod3`, and unconditional polynomial matrix evaluations at $p = 5, 7$ |
| [`lean/LegendreDeterminants/AxiomAudit.lean`](lean/LegendreDeterminants/AxiomAudit.lean) | 269 | Compile-time `#guard_msgs in #print axioms` audit across **62 theorems** verifying exclusive dependence on `[propext, Classical.choice, Quot.sound]` |
| [`FormalProofs.lean`](FormalProofs.lean) | 846 | Standalone core-Lean (`v4.37.1`, zero external dependencies) verification of all 40 rational bordered Gram-determinant reductions |
| [`verify_paper.rs`](verify_paper.rs) | 826 | Exact 128-bit rational verification of all master boundary inverses and all 40 polynomial identities across odd primes $5 \le p \le 37$ |

---

## Reproducing the Verifications Locally

### 1. Full Lean 4 + Mathlib4 Formal Verification (including Kernel Axiom Audit)

Requires [`elan`](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.37.1` from [`lean/lean-toolchain`](lean/lean-toolchain)):

```bash
cd lean
lake exe cache get
lake build
```

Every build compiles [`AxiomAudit.lean`](lean/LegendreDeterminants/AxiomAudit.lean), which enforces via `#guard_msgs in #print axioms` that all 62 audited theorems use **zero `sorryAx`** and **zero custom axioms** (`[propext, Classical.choice, Quot.sound]` only).

### 2. Standalone Core-Lean Rational Reduction Check

```bash
lean FormalProofs.lean
```

### 3. Rust 128-bit Exact Rational Verification ($5 \le p \le 37$)

```bash
rustc verify_paper.rs -O -o verify_paper
./verify_paper
```

### 4. Compiling the LaTeX Manuscript

```bash
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
```

---

## License

Released under the [MIT License](LICENSE).
