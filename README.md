# Boundary Inverses of Toeplitz–Legendre Matrices and Resolutions of Conjectures of Chapman, Sun, and Ren–Sun

[![Formal Verification & Manuscript Build](https://github.com/zxc676767/legendre-determinants-boundary-inverses/actions/workflows/verify.yml/badge.svg)](https://github.com/zxc676767/legendre-determinants-boundary-inverses/actions/workflows/verify.yml)
[![Lean 4.37.1 + Mathlib4](https://img.shields.io/badge/Lean-4.37.1%20%2B%20Mathlib4-blue)](lean/)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)

This repository contains the complete `amsart` LaTeX manuscript, a **Lean 4 + Mathlib4 (`v4.37.1`)** formalization (**14,962 lines**, **505 theorems & lemmas**, **76 `#print axioms` checks**, **0 `sorry`s**, **0 custom axioms**, **0 warnings**) over Mathlib's `Matrix.det`, `legendreSym`, and canonical cyclotomic field `CyclotomicField p ℚ`, a standalone zero-dependency core-Lean algebraic verification file, and an exact 128-bit rational verification suite in Rust for the paper:

> **Boundary Inverses of Toeplitz–Legendre Matrices and Resolutions of Conjectures of Chapman, Sun, and Ren–Sun**

---

## Primary Mathematical Breakthroughs (Toeplitz–Legendre Matrices)

Let $p = 2n + 1 > 3$ be an odd prime and $\chi(a) = \left(\frac{a}{p}\right)$ be the Legendre symbol modulo $p$ (with $\chi(0) = 0$). By establishing a **Universal Bordered-Minor Reduction Identity** (**Theorem 1.1**), explicit **Master Boundary Inverse Theorems** for Chapman's "evil" Toeplitz–Legendre matrix $E_p = [\chi(j-k)]_{0\le j,k\le n}$ via Schur's Pfaffian two-point Cauchy kernel for $p \equiv 3 \pmod 4$ (**Theorem 1.2**) and a new rank-$1$ augmented symmetric Cauchy kernel $\widetilde{K}_+^{-1}$ for $p \equiv 1 \pmod 4$ (**Theorem 1.3**), together with a unified **cyclotomic $q$-binomial shifted-vector decomposition** of $E_p^{-1}\mathbf{u}_+$ (**Lemma 3.2**), we resolve:

1. **Robin Chapman's 23-Year-Old 2003 Conjecture**:
   $$\det\left[\left(\frac{j - k}{p}\right)\right]_{0 \le j, k \le \frac{p-5}{2}} = 1 \qquad \text{for every prime } p \ge 5 \text{ with } p \equiv 3 \pmod 4.$$
2. **All 7 Open Four-Variable Toeplitz Conjectures of Z.-W. Sun** (`arXiv:2405.03626`, **Theorem 1.4**):
   - Unshifted Toeplitz conjectures **3.1(ii)**, **3.3**, **3.5(ii)**, and **3.6(ii)** (together with a short recovery of **3.2(ii)**, cf. Liu–Sun–Wang 2027);
   - Shifted Toeplitz conjectures **4.7**, **4.8**, and **4.9**.
3. **C.-K. Ren & Z.-W. Sun's Conjecture 1.1 (`arXiv:2507.18589`, 2025) & Discovery of $d_p \in \mathbb{Z}$** (**Theorem 1.5**):
   - Exact evaluation of the row-modified Toeplitz determinant $\det C_p(x)$ for all primes $p > 3$, together with the discovery and proof of the previously unknown integer linear coefficient for $p \equiv 1 \pmod 4$:
     $$d_p = \frac{p+1}{2}a_p' - p b_p' \in \mathbb{Z}.$$

### Companion Unified-Framework Results (Hankel–Legendre Matrices)

Applying the same bordered-minor reduction to the cyclotomic Vandermonde–Gauss decompositions of $H_p = [\chi(j+k)]_{0\le j,k\le n}$ and $H_p^{(-1)} = [\chi(j+k-1)]_{0\le j,k\le n}$ (**Theorem 1.6(A)–(B)**) yields self-contained companion proofs of **Theorems 1.7–1.9** (Conjectures **3.1(i)**, **3.2(i)**, **3.5(i)**, **3.6(i)**, and **4.1–4.6**, including the closed form $n_p = \frac{p(p-1)b_p - 2(p-3)a_p - 4}{4} \in \mathbb{Z}_{>0}$ and the $p \equiv 1 \pmod 4$ counterpart to Conjecture 4.4; see Section 1.4 of [`main.tex`](main.tex) for full scholarly attribution of Le Lan–Liu (`arXiv:2611.33667`) on 3.2(i) and concurrent December 2026 independent work on the eight Hankel conjectures 3.5(i)–3.6(i) and 4.1–4.6).

---

## Lean 4 + Mathlib4 Formalization Architecture & Hypothesis Specification

All general-prime theorems are formalized over Mathlib's genuine `Matrix.det`, `legendreSym`, and canonical cyclotomic number field `CyclotomicField p ℚ` (`Mathlib.NumberTheory.Cyclotomic.Basic`):

| File / Module | Lines | Formalized Content & Exact Hypothesis Boundary |
| :--- | ---: | :--- |
| [`main.tex`](main.tex) | 1,104 | Complete `amsart` LaTeX manuscript (Sections 1–6, Table 1 formalization spec, & bibliography) |
| [`lean/LegendreDeterminants/ArithmeticInvariants.lean`](lean/LegendreDeterminants/ArithmeticInvariants.lean) | 555 | **Unconditional:** `Matrix` definitions (`Ep`, `Hp`, `HpM1`, `PhiMinus`, `PhiPlus`, `RenSunMatrix`), symmetries, `Dp_pos`, `dp_integrality` ($d_p \in \mathbb{Z}$), `np_integrality_and_positivity` ($n_p \in \mathbb{Z}_{>0}$), `dirichlet_half_interval_sum` |
| [`lean/LegendreDeterminants/BorderedMinor.lean`](lean/LegendreDeterminants/BorderedMinor.lean) | 1,034 | **Unconditional:** **Theorem 1.1** (`bordered_minor_reduction` for arbitrary dimension $N$ and deletion rank $r$), `bordered_minor_r0`, `bordered_minor_r1`, `bordered_minor_r2`, `cyclic_col_shift_rank3_reduction` |
| [`lean/LegendreDeterminants/ToeplitzKernels.lean`](lean/LegendreDeterminants/ToeplitzKernels.lean) | 6,443 | **Unconditional over `CyclotomicField p ℚ`:** Vsemirnov's factorizations of `Ep`, **Lemma 3.1** (`KInvMat`), **Lemma 3.2** ($q$-binomial shifted-vector decomposition of $E_p^{-1}\mathbf{u}_+$), **Lemma 4.1** (`KtildeInvMat` & `KPlusInvMat`). **Theorems 1.2 & 1.3** (`thm_1_2_mod3`, `thm_1_3_mod1`) take ONLY the `Type 0` structures `ToeplitzBridgeMod3/1` packaging Vsemirnov's `det E_p` and Dirichlet's cyclotomic evaluations at `cycloZeta p ∈ CyclotomicField p ℚ` |
| [`lean/LegendreDeterminants/CyclotomicResidues.lean`](lean/LegendreDeterminants/CyclotomicResidues.lean) | 3,986 | **Unconditional over `CyclotomicField p ℚ`:** `gaussTau_sq`, Vandermonde–Gauss decompositions of `Hp`/`HpM1`, residue sums $S_{-1},\dots,S_4$. **Theorem 1.6(A)–(B)** (`thm_1_6A_mod*`, `thm_1_6B_mod*`) take ONLY the `Type 0` structures `HankelBridgeMod3/1` packaging Chapman's `det H_p` and Dirichlet's $F'(1)$ evaluation at `cycloZeta p` |
| [`lean/LegendreDeterminants/MainTheorems.lean`](lean/LegendreDeterminants/MainTheorems.lean) | 2,613 | All **40 `Matrix.det` branches** of **Theorems 1.4–1.5 & 1.7–1.9** (`thm_1_4_*` .. `thm_1_9_*`, `chapman_2003_conjecture`), **concrete zero-hypothesis `Bridge` inhabitants over `CyclotomicField p ℚ`** at $p \in \{5, 7, 11, 13\}$, and **zero-hypothesis `Matrix.det` polynomial identities** up to $7 \times 7$ four-variable Toeplitz determinants (`d_13 = 61`) |
| [`lean/LegendreDeterminants/AxiomAudit.lean`](lean/LegendreDeterminants/AxiomAudit.lean) | 323 | Compile-time `#guard_msgs in #print axioms` audit across **76 declarations** verifying exclusive dependence on `[propext, Classical.choice, Quot.sound]` |
| [`FormalProofs.lean`](FormalProofs.lean) | 846 | Standalone core-Lean (`v4.37.1`, zero external dependencies) verification of all 40 rational bordered Gram-determinant reductions |
| [`verify_paper.rs`](verify_paper.rs) | 891 | Exact 128-bit rational verification of all master boundary inverses and all 40 polynomial identities across odd primes $5 \le p \le 37$ |

---

## Reproducing the Verifications Locally

### 1. Full Lean 4 + Mathlib4 Formal Verification (including 76-Declaration Kernel Axiom Audit)

Requires [`elan`](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.37.1` from [`lean/lean-toolchain`](lean/lean-toolchain)):

```bash
cd lean
lake exe cache get
lake build
```

### 2. Standalone Core-Lean Rational Reduction Check

```bash
lean FormalProofs.lean
```

### 3. Rust 128-bit Exact Rational Verification ($5 \le p \le 37$)

```bash
rustc --edition 2021 -O -D warnings verify_paper.rs -o verify_paper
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
