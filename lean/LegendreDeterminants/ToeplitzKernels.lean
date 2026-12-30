module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import LegendreDeterminants.ArithmeticInvariants
public import LegendreDeterminants.BorderedMinor
public import LegendreDeterminants.CyclotomicResidues

@[expose] public section

/-!
# Sections 3 & 4: Vsemirnov Toeplitz Kernels and Master Boundary Inverses of `E_p`

This module formalizes Sections 3 and 4 of the paper (**Lemmas 3.1, 3.2, 4.1** and
**Theorems 1.2 & 1.3**):
* Vsemirnov's cyclotomic nodes `a_i`, `y_i = a_i² = q^i`, `g(Y) = ∏ (Y - y_k)`,
  `g̃(Y) = ∏_{k=1}^n (Y - q^{-k})`, `g(Y) g̃(Y) = Y^p - 1`, and the reciprocal value formula
  for `g(y_r⁻¹)`;
* Matrices `V, D, G`, explicit Lagrange inverse `V⁻¹ = D * DInvVInvMat`, and the five basis
  evaluations `G D⁻¹ V⁻¹ *ᵥ {1, e_n, e_{n-1}, e_0, e_1}` (`eq:GDV-basis`);
* First-principles proofs of Vsemirnov's factorizations `E_p = λ V D G⁻¹ 𝒦 G⁻¹ D V` for both
  `p ≡ 3 (mod 4)` (`𝒦 = K`) and `p ≡ 1 (mod 4)` (`𝒦 = K_+`);
* Cauchy's `q`-binomial theorem and **Lemma 3.2** (unified shifted-vector decomposition of
  `E_p⁻¹ u_+`);
* **Lemma 3.1** (two-point rational kernel `K⁻¹` for `p ≡ 3 (mod 4)`) and **Lemma 4.1**
  (rank-`1` augmented symmetric Cauchy kernel `K̃_+⁻¹` and Sherman–Morrison reduction to `K_+⁻¹`
  for `p ≡ 1 (mod 4)`);
* **Theorems 1.2 & 1.3** (`thm_1_2_mod3`, `thm_1_3_mod1`) over Mathlib's canonical cyclotomic
  field `CyclotomicField p ℚ`: complete boundary inverse evaluations of `(Ep ℚ p n)⁻¹` over `ℚ`.
-/

namespace LegendreDeterminants

noncomputable section

open Matrix Polynomial BigOperators

local instance instNeZeroPrimeTK {p : ℕ} [Fact p.Prime] : NeZero p :=
  ⟨(Fact.out : p.Prime).ne_zero⟩

/-- Index `n - 1` inside `Fin (n + 1)` when `1 ≤ n`. -/
def finSubOne {n : ℕ} (hn : 1 ≤ n) : Fin (n + 1) :=
  ⟨n - 1, by omega⟩

@[simp]
lemma finSubOne_val {n : ℕ} (hn : 1 ≤ n) :
    (finSubOne hn).val = n - 1 := rfl

section ElementarySymmetricTwo

variable {E : Type*} [CommRing E]

/-- First three coefficients (`coeff 0`, `coeff 1`, `2 * coeff 2`) of `∏_{m ∈ S} (1 - d_m X)`. -/
lemma prod_one_sub_C_mul_X_coeffs {ι : Type*} [DecidableEq ι] (S : Finset ι) (d : ι → E) :
    let P : E[X] := ∏ m ∈ S, (1 - C (d m) * X)
    P.coeff 0 = 1 ∧
    P.coeff 1 = -(∑ m ∈ S, d m) ∧
    2 * P.coeff 2 = (∑ m ∈ S, d m) ^ 2 - ∑ m ∈ S, (d m) ^ 2 := by
  intro P
  change (∏ m ∈ S, (1 - C (d m) * X)).coeff 0 = 1 ∧
    (∏ m ∈ S, (1 - C (d m) * X)).coeff 1 = -(∑ m ∈ S, d m) ∧
    2 * (∏ m ∈ S, (1 - C (d m) * X)).coeff 2 = (∑ m ∈ S, d m) ^ 2 - ∑ m ∈ S, (d m) ^ 2
  induction S using Finset.induction_on with
  | empty =>
    simp [Polynomial.coeff_one]
  | @insert a T ha ih =>
    rcases ih with ⟨hc0, hc1, hc2⟩
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    set PT : E[X] := ∏ m ∈ T, (1 - C (d m) * X)
    have hmul : ∀ k : ℕ, ((1 - C (d a) * X) * PT).coeff k =
        PT.coeff k - d a * (X * PT).coeff k := fun k => by
      rw [sub_mul, one_mul, mul_assoc, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    refine ⟨?_, ?_, ?_⟩
    · rw [hmul 0, hc0, Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul,
        mul_zero, sub_zero]
    · rw [hmul 1, mul_comm X PT, Polynomial.coeff_mul_X, hc1, hc0]
      ring
    · rw [hmul 2, mul_comm X PT, Polynomial.coeff_mul_X, hc1]
      calc
        2 * (PT.coeff 2 - d a * -(∑ m ∈ T, d m))
            = 2 * PT.coeff 2 + 2 * d a * (∑ m ∈ T, d m) := by ring
        _ = ((∑ m ∈ T, d m) ^ 2 - ∑ m ∈ T, d m ^ 2) + 2 * d a * (∑ m ∈ T, d m) := by rw [hc2]
        _ = (d a + ∑ m ∈ T, d m) ^ 2 - (d a ^ 2 + ∑ m ∈ T, d m ^ 2) := by ring

/-- Cauchy's `q`-binomial identity in `E[X]`:
`(1 - X) * f_M(q X) = (1 - q^M X) * f_M(X)` for `f_M(X) = ∏_{r=0}^{M-1} (1 - q^r X)`. -/
theorem q_binomial_functional_eq (q : E) (M : ℕ) :
    let f : ℕ → E[X] := fun m => ∏ r ∈ Finset.range m, (1 - C (q ^ r) * X)
    (1 - X) * (f M).comp (C q * X) = (1 - C (q ^ M) * X) * f M := by
  intro f
  induction M with
  | zero =>
    simp [f]
  | succ m ih =>
    have hfm : f (m + 1) = f m * (1 - C (q ^ m) * X) := Finset.prod_range_succ _ m
    rw [hfm, Polynomial.mul_comp, ← mul_assoc, ih]
    have hcomp_last : (1 - C (q ^ m) * X).comp (C q * X) = 1 - C (q ^ (m + 1)) * X := by
      simp [pow_succ, mul_assoc]
    rw [hcomp_last]
    ring

end ElementarySymmetricTwo

section VsemirnovNodesAndFactorization

set_option linter.unusedSectionVars false

variable {E : Type*} [Field E] [CharZero E]

/-- Squared primitive root `q = ζ²`, also a primitive `p`-th root of unity for odd prime `p`. -/
def qRoot (ζ : E) : E := ζ ^ 2

lemma qRoot_isPrimitiveRoot {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    IsPrimitiveRoot (qRoot ζ) p := by
  unfold qRoot
  apply hζ.pow_of_coprime 2
  apply Nat.Coprime.symm
  rw [(Fact.out : p.Prime).coprime_iff_not_dvd]
  intro hdvd
  have := Nat.le_of_dvd (by decide : 0 < 2) hdvd
  omega

lemma qRoot_ne_zero {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    qRoot ζ ≠ 0 := by
  have hq := qRoot_isPrimitiveRoot hpn hn hζ
  intro h0
  have h1 := hq.pow_eq_one
  rw [h0, zero_pow (by omega : p ≠ 0)] at h1
  exact zero_ne_one h1

lemma qRoot_pow_p {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    (qRoot ζ) ^ p = 1 :=
  (qRoot_isPrimitiveRoot hpn hn hζ).pow_eq_one

lemma qRoot_zpow_add_p {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) (m : ℤ) :
    (qRoot ζ) ^ (m + (p : ℤ)) = (qRoot ζ) ^ m := by
  rw [zpow_add₀ (qRoot_ne_zero hpn hn hζ), zpow_natCast, qRoot_pow_p hpn hn hζ, mul_one]

/-- Vsemirnov's cyclotomic node `a_0 = 1`, `a_i = χ(i) ζ^i` for `1 ≤ i ≤ n` (eq. `4.1`). -/
def aiNode (p n : ℕ) [Fact p.Prime] (ζ : E) (i : Fin (n + 1)) : E :=
  if i = 0 then 1 else chiK E p (i.val : ℤ) * zetaMod p ζ (i.val : ZMod p)

/-- Squared cyclotomic node `y_i = a_i² = q^i` (`0 ≤ i ≤ n`). -/
def yiNode (_p n : ℕ) (ζ : E) (i : Fin (n + 1)) : E :=
  (qRoot ζ) ^ i.val

@[simp]
lemma aiNode_zero (p n : ℕ) [Fact p.Prime] (ζ : E) :
    aiNode p n ζ 0 = 1 := by
  simp [aiNode]

@[simp]
lemma yiNode_zero (_p n : ℕ) (ζ : E) :
    yiNode _p n ζ 0 = 1 := by
  simp [yiNode]

lemma zetaMod_nat_of_lt {p : ℕ} (ζ : E) {k : ℕ} (hk : k < p) :
    zetaMod p ζ (k : ZMod p) = ζ ^ k := by
  have : NeZero p := ⟨by omega⟩
  unfold zetaMod
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk]

lemma aiNode_of_ne_zero {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (ζ : E)
    {i : Fin (n + 1)} (hi : i ≠ 0) :
    aiNode p n ζ i = chiK E p (i.val : ℤ) * ζ ^ i.val := by
  unfold aiNode
  simp only [hi, ↓reduceIte]
  have := i.isLt
  rw [zetaMod_nat_of_lt ζ (by omega : i.val < p)]

lemma chiK_sq_of_ne_zero_fin {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1)
    {i : Fin (n + 1)} (hi : i ≠ 0) :
    chiK E p (i.val : ℤ) * chiK E p (i.val : ℤ) = 1 := by
  apply chiK_sq_one E p
  intro hdvd
  have hi_pos : 0 < i.val := Nat.pos_of_ne_zero fun h => hi (Fin.ext h)
  have hdvd_nat : p ∣ i.val := Int.natCast_dvd_natCast.mp hdvd
  have hle : p ≤ i.val := Nat.le_of_dvd hi_pos hdvd_nat
  have := i.isLt
  omega

lemma aiNode_sq {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (ζ : E) (i : Fin (n + 1)) :
    (aiNode p n ζ i) ^ 2 = yiNode p n ζ i := by
  by_cases hi : i = 0
  · subst hi; simp
  · rw [aiNode_of_ne_zero hpn ζ hi, yiNode, qRoot]
    calc
      (chiK E p (i.val : ℤ) * ζ ^ i.val) ^ 2
          = (chiK E p (i.val : ℤ) * chiK E p (i.val : ℤ)) * (ζ ^ 2) ^ i.val := by
            rw [mul_pow, sq (chiK E p (i.val : ℤ)), ← pow_mul, mul_comm i.val 2, pow_mul]
      _ = (ζ ^ 2) ^ i.val := by rw [chiK_sq_of_ne_zero_fin hpn hi, one_mul]

lemma aiNode_ne_zero {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) (i : Fin (n + 1)) :
    aiNode p n ζ i ≠ 0 := by
  intro h0
  have hsq := aiNode_sq hpn ζ i
  rw [h0, zero_pow two_ne_zero] at hsq
  exact pow_ne_zero i.val (qRoot_ne_zero hpn hn hζ) hsq.symm

lemma yiNode_ne_zero {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) (i : Fin (n + 1)) :
    yiNode p n ζ i ≠ 0 :=
  pow_ne_zero i.val (qRoot_ne_zero hpn hn hζ)

lemma yiNode_pow_p {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) (i : Fin (n + 1)) :
    (yiNode p n ζ i) ^ p = 1 := by
  unfold yiNode
  rw [← pow_mul, mul_comm, pow_mul, qRoot_pow_p hpn hn hζ, one_pow]

lemma qRoot_pow_eq_one_iff {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) (m : ℕ) :
    (qRoot ζ) ^ m = 1 ↔ p ∣ m :=
  (qRoot_isPrimitiveRoot hpn hn hζ).pow_eq_one_iff_dvd m

lemma yiNode_injective {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    Function.Injective (yiNode p n ζ) := by
  intro i j hij
  have hi_lt := i.isLt
  have hj_lt := j.isLt
  unfold yiNode at hij
  by_cases hle : j.val ≤ i.val
  · have hmul : (qRoot ζ) ^ (i.val - j.val) * (qRoot ζ) ^ j.val = 1 * (qRoot ζ) ^ j.val := by
      rw [← pow_add, Nat.sub_add_cancel hle, hij, one_mul]
    have h1 := mul_right_cancel₀ (pow_ne_zero j.val (qRoot_ne_zero hpn hn hζ)) hmul
    have hdvd := (qRoot_pow_eq_one_iff hpn hn hζ _).mp h1
    by_cases hdiff : i.val - j.val = 0
    · ext; omega
    · exfalso
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hdiff) hdvd
      omega
  · have hle' : i.val ≤ j.val := by omega
    have hmul : (qRoot ζ) ^ (j.val - i.val) * (qRoot ζ) ^ i.val = 1 * (qRoot ζ) ^ i.val := by
      rw [← pow_add, Nat.sub_add_cancel hle', ← hij, one_mul]
    have h1 := mul_right_cancel₀ (pow_ne_zero i.val (qRoot_ne_zero hpn hn hζ)) hmul
    have hdvd := (qRoot_pow_eq_one_iff hpn hn hζ _).mp h1
    by_cases hdiff : j.val - i.val = 0
    · ext; omega
    · exfalso
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hdiff) hdvd
      omega

lemma aiNode_injective {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    Function.Injective (aiNode p n ζ) := by
  intro i j hij
  apply yiNode_injective hpn hn hζ
  rw [← aiNode_sq hpn ζ i, ← aiNode_sq hpn ζ j, hij]

lemma yiNode_mul_eq_one_iff {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) (i j : Fin (n + 1)) :
    yiNode p n ζ i * yiNode p n ζ j = 1 ↔ i = 0 ∧ j = 0 := by
  constructor
  · intro hmul
    have hi_lt := i.isLt
    have hj_lt := j.isLt
    unfold yiNode at hmul
    rw [← pow_add, qRoot_pow_eq_one_iff hpn hn hζ] at hmul
    by_cases hsum : i.val + j.val = 0
    · exact ⟨Fin.ext (by rw [Fin.val_zero]; omega), Fin.ext (by rw [Fin.val_zero]; omega)⟩
    · exfalso
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hsum) hmul
      omega
  · rintro ⟨rfl, rfl⟩
    simp

lemma one_add_aiNode_mul_ne_zero {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) (i j : Fin (n + 1)) :
    1 + aiNode p n ζ i * aiNode p n ζ j ≠ 0 := by
  intro h0
  have hneg : aiNode p n ζ i * aiNode p n ζ j = -1 := by linear_combination h0
  have hsq : yiNode p n ζ i * yiNode p n ζ j = 1 := by
    rw [← aiNode_sq hpn ζ i, ← aiNode_sq hpn ζ j]
    calc
      (aiNode p n ζ i) ^ 2 * (aiNode p n ζ j) ^ 2
          = (aiNode p n ζ i * aiNode p n ζ j) ^ 2 := by ring
      _ = (-1 : E) ^ 2 := by rw [hneg]
      _ = 1 := by ring
  rcases (yiNode_mul_eq_one_iff hpn hn hζ i j).mp hsq with ⟨rfl, rfl⟩
  simp at h0

lemma one_sub_aiNode_mul_ne_zero {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) {i j : Fin (n + 1)} (hij : ¬ (i = 0 ∧ j = 0)) :
    1 - aiNode p n ζ i * aiNode p n ζ j ≠ 0 := by
  intro h0
  have hpos : aiNode p n ζ i * aiNode p n ζ j = 1 := by linear_combination -h0
  have hsq : yiNode p n ζ i * yiNode p n ζ j = 1 := by
    rw [← aiNode_sq hpn ζ i, ← aiNode_sq hpn ζ j]
    calc
      (aiNode p n ζ i) ^ 2 * (aiNode p n ζ j) ^ 2
          = (aiNode p n ζ i * aiNode p n ζ j) ^ 2 := by ring
      _ = 1 := by rw [hpos]; ring
  exact hij ((yiNode_mul_eq_one_iff hpn hn hζ i j).mp hsq)

lemma one_sub_yiNode_mul_ne_zero {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) {i j : Fin (n + 1)} (hij : ¬ (i = 0 ∧ j = 0)) :
    1 - yiNode p n ζ i * yiNode p n ζ j ≠ 0 := by
  intro h0
  have hpos : yiNode p n ζ i * yiNode p n ζ j = 1 := by linear_combination -h0
  exact hij ((yiNode_mul_eq_one_iff hpn hn hζ i j).mp hpos)

lemma aiNode_ne_one {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) {i : Fin (n + 1)} (hi : i ≠ 0) :
    aiNode p n ζ i ≠ 1 := by
  intro h1
  apply hi
  apply aiNode_injective hpn hn hζ
  rw [h1, aiNode_zero]

lemma aiNode_ne_neg_one {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) (i : Fin (n + 1)) :
    aiNode p n ζ i ≠ -1 := by
  intro hm1
  have h0 := one_add_aiNode_mul_ne_zero hpn hn hζ 0 i
  rw [aiNode_zero, one_mul, hm1, add_neg_cancel] at h0
  exact h0 rfl

lemma yiNode_ne_one {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) {i : Fin (n + 1)} (hi : i ≠ 0) :
    yiNode p n ζ i ≠ 1 := by
  intro h1
  apply hi
  apply yiNode_injective hpn hn hζ
  rw [h1, yiNode_zero]

lemma yiNode_inv_ne_yiNode {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) {r : Fin (n + 1)} (hr : r ≠ 0) (k : Fin (n + 1)) :
    (yiNode p n ζ r)⁻¹ ≠ yiNode p n ζ k := by
  intro heq
  have hmul : yiNode p n ζ r * yiNode p n ζ k = 1 := by
    rw [← heq, mul_inv_cancel₀ (yiNode_ne_zero hpn hn hζ r)]
  exact hr ((yiNode_mul_eq_one_iff hpn hn hζ r k).mp hmul).1

/-- Product `Δ = ∏_{i=0}^n a_i`, `S = ∑_{i=0}^n y_i`, `S̄ = ∑_{i=0}^n y_i⁻¹`, and `v_m = (a_i^m)`. -/
def DeltaVal (p n : ℕ) [Fact p.Prime] (ζ : E) : E :=
  ∏ i : Fin (n + 1), aiNode p n ζ i

def SVal (_p n : ℕ) (ζ : E) : E :=
  ∑ i : Fin (n + 1), yiNode _p n ζ i

def SBarVal (_p n : ℕ) (ζ : E) : E :=
  ∑ i : Fin (n + 1), (yiNode _p n ζ i)⁻¹

def vPowVec (p n : ℕ) [Fact p.Prime] (ζ : E) (m : ℤ) : Fin (n + 1) → E :=
  fun i => (aiNode p n ζ i) ^ m

lemma DeltaVal_ne_zero {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    DeltaVal p n ζ ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => aiNode_ne_zero hpn hn hζ i

lemma DeltaVal_sq {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (ζ : E) :
    (DeltaVal p n ζ) ^ 2 = ∏ i : Fin (n + 1), yiNode p n ζ i := by
  unfold DeltaVal
  rw [← Finset.prod_pow]
  exact Finset.prod_congr rfl fun i _ => aiNode_sq hpn ζ i

lemma DeltaVal_sq_eq_qRoot_pow {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (ζ : E) :
    (DeltaVal p n ζ) ^ 2 = (qRoot ζ) ^ (n * (n + 1) / 2) := by
  rw [DeltaVal_sq hpn ζ]
  unfold yiNode
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun i => i), Finset.sum_range_id, mul_comm]
  simp

/-- Partition of `ZMod p` into `{0}`, `{+k : 1 ≤ k ≤ n}`, and `{-k : 1 ≤ k ≤ n}` (or `{2k, -2k}`). -/
lemma sum_zmod_half_split {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (f : ZMod p → E) :
    (∑ a : ZMod p, f a) =
      f 0 + ∑ k ∈ Finset.Icc 1 n, (f (k : ZMod p) + f (-(k : ZMod p))) := by
  have hbij : (∑ a : ZMod p, f a) = ∑ m ∈ Finset.range p, f (m : ZMod p) := by
    refine Finset.sum_bij (fun a _ => a.val) (fun a _ => Finset.mem_range.mpr a.val_lt) ?_ ?_ ?_
    · intro a₁ _ a₂ _ h; exact (ZMod.val_injective p) h
    · intro m hm
      refine ⟨(m : ZMod p), Finset.mem_univ _, ?_⟩
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hm)]
    · intro a _; simp
  rw [hbij]
  have hrange : Finset.range p = insert 0 (Finset.Icc 1 n ∪ Finset.Icc (n + 1) (2 * n)) := by
    ext m
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Icc]
    omega
  have h0_not : 0 ∉ Finset.Icc 1 n ∪ Finset.Icc (n + 1) (2 * n) := by
    simp [Finset.mem_Icc]
  have hdisj : Disjoint (Finset.Icc 1 n) (Finset.Icc (n + 1) (2 * n)) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2; simp only [Finset.mem_Icc] at hm1 hm2; omega
  rw [hrange, Finset.sum_insert h0_not, Finset.sum_union hdisj, Nat.cast_zero]
  congr 1
  have hrefl : ∑ m ∈ Finset.Icc (n + 1) (2 * n), f (m : ZMod p) =
      ∑ k ∈ Finset.Icc 1 n, f (-(k : ZMod p)) := by
    refine Finset.sum_bij (fun m _ => p - m) ?_ ?_ ?_ ?_
    · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
    · intro m₁ hm₁ m₂ hm₂ h; simp only [Finset.mem_Icc] at hm₁ hm₂; omega
    · intro k hk; simp only [Finset.mem_Icc] at hk
      exact ⟨p - k, by simp only [Finset.mem_Icc]; omega, by omega⟩
    · intro m hm
      simp only [Finset.mem_Icc] at hm
      have hcast : ((p - m : ℕ) : ZMod p) = -(m : ZMod p) := by
        rw [Nat.cast_sub (by omega : m ≤ p), CharP.cast_eq_zero (ZMod p) p, zero_sub]
      rw [hcast, neg_neg]
  rw [hrefl, ← Finset.sum_add_distrib]

lemma SVal_add_SBarVal {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    SVal p n ζ + SBarVal p n ζ = 1 := by
  have hq := qRoot_isPrimitiveRoot hpn hn hζ
  have hsum0 := sum_zetaMod_eq_zero hq
  rw [sum_zmod_half_split hpn] at hsum0
  rw [zetaMod_zero] at hsum0
  have hS : SVal p n ζ = 1 + ∑ k ∈ Finset.Icc 1 n, zetaMod p (qRoot ζ) (k : ZMod p) := by
    unfold SVal
    rw [Fin.sum_univ_succ, yiNode_zero]
    congr 1
    refine Finset.sum_bij (fun i _ => i.val + 1) ?_ ?_ ?_ ?_
    · intro i _; have := i.isLt; simp only [Finset.mem_Icc]; omega
    · intro i₁ _ i₂ _ h; ext; omega
    · intro k hk; simp only [Finset.mem_Icc] at hk
      refine ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, ?_⟩
      dsimp; omega
    · intro i _
      have := i.isLt
      change yiNode p n ζ i.succ = zetaMod p (qRoot ζ) ((i.val + 1 : ℕ) : ZMod p)
      rw [zetaMod_nat_of_lt (qRoot ζ) (by omega : i.val + 1 < p)]
      rfl
  have hSB : SBarVal p n ζ = 1 + ∑ k ∈ Finset.Icc 1 n, zetaMod p (qRoot ζ) (-(k : ZMod p)) := by
    unfold SBarVal
    rw [Fin.sum_univ_succ, yiNode_zero, inv_one]
    congr 1
    refine Finset.sum_bij (fun i _ => i.val + 1) ?_ ?_ ?_ ?_
    · intro i _; have := i.isLt; simp only [Finset.mem_Icc]; omega
    · intro i₁ _ i₂ _ h; ext; omega
    · intro k hk; simp only [Finset.mem_Icc] at hk
      refine ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, ?_⟩
      dsimp; omega
    · intro i _
      have := i.isLt
      change (yiNode p n ζ i.succ)⁻¹ = zetaMod p (qRoot ζ) (-((i.val + 1 : ℕ) : ZMod p))
      apply inv_eq_of_mul_eq_one_right
      have h1 : yiNode p n ζ i.succ = zetaMod p (qRoot ζ) ((i.val + 1 : ℕ) : ZMod p) := by
        rw [zetaMod_nat_of_lt (qRoot ζ) (by omega : i.val + 1 < p)]; rfl
      rw [h1, ← zetaMod_add hq, add_neg_cancel, zetaMod_zero]
  rw [hS, hSB]
  have hsum_comb :
      (∑ k ∈ Finset.Icc 1 n, zetaMod p (qRoot ζ) (k : ZMod p)) +
        (∑ k ∈ Finset.Icc 1 n, zetaMod p (qRoot ζ) (-(k : ZMod p))) =
      ∑ k ∈ Finset.Icc 1 n,
        (zetaMod p (qRoot ζ) (k : ZMod p) + zetaMod p (qRoot ζ) (-(k : ZMod p))) :=
    Finset.sum_add_distrib.symm
  linear_combination hsum0 + hsum_comb

/-- Sum of `a_m + (-1)^n a_m⁻¹` over `1 ≤ m ≤ n` equals the Gauss sum `τ_p`. -/
lemma sum_aiNode_pm_inv_eq_gaussTau {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    ∑ i ∈ Finset.univ.erase (0 : Fin (n + 1)),
      (aiNode p n ζ i + (-1 : E) ^ n * (aiNode p n ζ i)⁻¹) = gaussTau p ζ := by
  have hτ : gaussTau p ζ =
      ∑ k ∈ Finset.Icc 1 n,
        (chiMod E p (k : ZMod p) * zetaMod p ζ (k : ZMod p) +
         chiMod E p (-(k : ZMod p)) * zetaMod p ζ (-(k : ZMod p))) := by
    unfold gaussTau
    rw [sum_zmod_half_split hpn, chiMod_zero, zero_mul, zero_add]
  rw [hτ]
  refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
  · intro i hi
    have hi0 : i ≠ 0 := Finset.ne_of_mem_erase hi
    have : 0 < i.val := Nat.pos_of_ne_zero fun h => hi0 (Fin.ext h)
    have := i.isLt
    simp only [Finset.mem_Icc]; omega
  · intro i₁ _ i₂ _ h; exact Fin.ext h
  · intro k hk; simp only [Finset.mem_Icc] at hk
    refine ⟨⟨k, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, rfl⟩
    intro h0; have := congrArg Fin.val h0; dsimp at this; omega
  · intro i hi
    have hi0 : i ≠ 0 := Finset.ne_of_mem_erase hi
    have hchi_pos : chiMod E p (i.val : ZMod p) = chiK E p (i.val : ℤ) := chiMod_natCast i.val
    have hchi_neg : chiMod E p (-(i.val : ZMod p)) = (-1 : E) ^ n * chiK E p (i.val : ℤ) := by
      have hm : (-(i.val : ZMod p)) = (-1 : ZMod p) * (i.val : ZMod p) := by ring
      rw [hm, chiMod_mul, chiMod_neg_one hpn, hchi_pos]
    have hai : aiNode p n ζ i = chiK E p (i.val : ℤ) * zetaMod p ζ (i.val : ZMod p) := by
      unfold aiNode; simp [hi0]
    have hai_inv : (aiNode p n ζ i)⁻¹ = chiK E p (i.val : ℤ) * zetaMod p ζ (-(i.val : ZMod p)) := by
      apply inv_eq_of_mul_eq_one_right
      rw [hai]
      calc
        (chiK E p (i.val : ℤ) * zetaMod p ζ (i.val : ZMod p)) *
            (chiK E p (i.val : ℤ) * zetaMod p ζ (-(i.val : ZMod p)))
            = (chiK E p (i.val : ℤ) * chiK E p (i.val : ℤ)) *
                (zetaMod p ζ (i.val : ZMod p) * zetaMod p ζ (-(i.val : ZMod p))) := by ring
        _ = 1 := by
              rw [chiK_sq_of_ne_zero_fin hpn hi0, ← zetaMod_add hζ, add_neg_cancel,
                zetaMod_zero, one_mul]
    rw [hai_inv, hai, hchi_pos, hchi_neg]
    ring

/-- Character Gauss expansion `τ_p χ(m) = χ(2) ∑_{r=1}^n χ(r) (y_r^m + (-1)^n y_r^{-m})`
for every integer `m : ℤ`. -/
lemma gaussTau_mul_chiK_eq_yiNode_sum {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) (m : ℤ) :
    gaussTau p ζ * chiK E p m =
      chiK E p 2 * ∑ r ∈ Finset.univ.erase (0 : Fin (n + 1)),
        chiK E p (r.val : ℤ) *
          ((yiNode p n ζ r) ^ m + (-1 : E) ^ n * (yiNode p n ζ r) ^ (-m)) := by
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have := Nat.le_of_dvd (by decide) hdvd
    omega
  have hgauss := sum_chiMod_zetaMod_mul (E := E) hpn (ζ := ζ) (m : ZMod p)
  rw [chiMod_intCast, mul_comm (chiK E p m)] at hgauss
  rw [← hgauss]
  have hcomp := (Equiv.sum_comp (Equiv.mulLeft₀ (2 : ZMod p) h2_ne)
    (fun a : ZMod p => chiMod E p a * zetaMod p ζ ((m : ZMod p) * a))).symm
  rw [hcomp, sum_zmod_half_split hpn]
  simp only [Equiv.mulLeft₀_apply, mul_zero, chiMod_zero, zero_mul, zero_add]
  have hchi2 : chiMod E p (2 : ZMod p) = chiK E p 2 := chiMod_natCast 2
  have hzeta_zpow : ∀ (r : Fin (n + 1)) (s : ℤ),
      zetaMod p ζ ((s : ZMod p) * (2 * (r.val : ZMod p))) = (yiNode p n ζ r) ^ s := by
    intro r s
    have hq := qRoot_isPrimitiveRoot hpn hn hζ
    have hstep1 : zetaMod p ζ ((s : ZMod p) * (2 * (r.val : ZMod p))) =
        zetaMod p (qRoot ζ) ((s * (r.val : ℤ) : ℤ) : ZMod p) := by
      unfold zetaMod qRoot
      have harg : ((s : ZMod p) * (2 * (r.val : ZMod p))) =
          ((2 : ZMod p) * ((s * (r.val : ℤ) : ℤ) : ZMod p)) := by push_cast; ring
      rw [harg, ZMod.val_mul]
      set u := (((s * (r.val : ℤ) : ℤ) : ZMod p)).val
      have h2val : (2 : ZMod p).val = 2 := by
        rw [ZMod.val_ofNat, Nat.mod_eq_of_lt (by omega : 2 < p)]
      rw [h2val]
      have hdiv := Nat.mod_add_div (2 * u) p
      calc
        ζ ^ ((2 * u) % p)
            = ζ ^ ((2 * u) % p) * (ζ ^ p) ^ ((2 * u) / p) := by
              rw [hζ.pow_eq_one, one_pow, mul_one]
        _ = ζ ^ (2 * u) := by rw [← pow_mul, ← pow_add, hdiv]
        _ = (ζ ^ 2) ^ u := pow_mul ζ 2 u
    rw [hstep1]
    unfold zetaMod yiNode
    set a : ZMod p := ((s * (r.val : ℤ) : ℤ) : ZMod p)
    have hmod : ((a.val : ℤ) : ZMod p) = ((s * (r.val : ℤ) : ℤ) : ZMod p) := by
      simp [a]
    have hdvd : (p : ℤ) ∣ ((a.val : ℤ) - s * (r.val : ℤ)) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp hmod.symm
    rcases hdvd with ⟨t, ht⟩
    have hexp : (a.val : ℤ) = s * (r.val : ℤ) + (p : ℤ) * t := by omega
    have hq0 := qRoot_ne_zero hpn hn hζ
    calc
      (qRoot ζ) ^ a.val = (qRoot ζ) ^ (a.val : ℤ) := (zpow_natCast _ _).symm
      _ = (qRoot ζ) ^ (s * (r.val : ℤ) + (p : ℤ) * t) := by rw [hexp]
      _ = (qRoot ζ) ^ (s * (r.val : ℤ)) * ((qRoot ζ) ^ (p : ℤ)) ^ t := by
            rw [zpow_add₀ hq0, zpow_mul (qRoot ζ) (p : ℤ) t]
      _ = ((qRoot ζ) ^ r.val) ^ s := by
            rw [zpow_natCast, qRoot_pow_p hpn hn hζ, one_zpow, mul_one, mul_comm s (r.val : ℤ),
              zpow_mul, zpow_natCast]
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun k hk => (⟨k, by simp only [Finset.mem_Icc] at hk; omega⟩ : Fin (n + 1)))
    ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro h0; have := congrArg Fin.val h0; dsimp at this; omega
  · intro k₁ _ k₂ _ h; exact congrArg Fin.val h
  · intro r hr
    have hr0 : r ≠ 0 := Finset.ne_of_mem_erase hr
    have : 0 < r.val := Nat.pos_of_ne_zero fun h => hr0 (Fin.ext h)
    have := r.isLt
    exact ⟨r.val, by simp only [Finset.mem_Icc]; omega, Fin.ext rfl⟩
  · intro k hk
    let r : Fin (n + 1) := ⟨k, by simp only [Finset.mem_Icc] at hk; omega⟩
    have hpos_zeta := hzeta_zpow r m
    have hneg_zeta := hzeta_zpow r (-m)
    have harg_neg : (m : ZMod p) * (2 * -(k : ZMod p)) =
        ((-m : ℤ) : ZMod p) * (2 * (r.val : ZMod p)) := by
      dsimp [r]; push_cast; ring
    have hchi_pos : chiMod E p (2 * (k : ZMod p)) = chiK E p 2 * chiK E p (r.val : ℤ) := by
      dsimp [r]; rw [chiMod_mul, hchi2, chiMod_natCast]
    have hchi_neg : chiMod E p (2 * -(k : ZMod p)) =
        chiK E p 2 * ((-1 : E) ^ n * chiK E p (r.val : ℤ)) := by
      dsimp [r]
      have hm : (2 : ZMod p) * -(k : ZMod p) = (2 : ZMod p) * ((-1 : ZMod p) * (k : ZMod p)) := by
        ring
      rw [hm, chiMod_mul, chiMod_mul, hchi2, chiMod_neg_one hpn, chiMod_natCast]
    rw [hchi_pos, hchi_neg, harg_neg, hneg_zeta]
    dsimp [r] at hpos_zeta ⊢
    rw [hpos_zeta]
    ring

/-! ### Polynomials `g(Y)`, `g̃(Y)`, and Matrices `V, D, G` -/

/-- Node polynomial `g(Y) = ∏_{k=0}^n (Y - y_k)` of degree `n + 1`. -/
def gPoly (_p n : ℕ) (ζ : E) : E[X] :=
  ∏ k : Fin (n + 1), (X - C (yiNode _p n ζ k))

/-- Complementary polynomial `g̃(Y) = ∏_{k=1}^n (Y - y_k⁻¹)` of degree `n`. -/
def gTildePoly (_p n : ℕ) (ζ : E) : E[X] :=
  ∏ k ∈ Finset.univ.erase (0 : Fin (n + 1)), (X - C ((yiNode _p n ζ k)⁻¹))

/-- Reduced Lagrange numerator `g_i(Y) = ∏_{k ≠ i} (Y - y_k)` satisfying `(Y - y_i) g_i(Y) = g(Y)`. -/
def gLagrange (_p n : ℕ) (ζ : E) (i : Fin (n + 1)) : E[X] :=
  ∏ k ∈ Finset.univ.erase i, (X - C (yiNode _p n ζ k))

lemma X_sub_yi_mul_gLagrange (_p n : ℕ) (ζ : E) (i : Fin (n + 1)) :
    (X - C (yiNode _p n ζ i)) * gLagrange _p n ζ i = gPoly _p n ζ :=
  Finset.mul_prod_erase Finset.univ (fun k => X - C (yiNode _p n ζ k)) (Finset.mem_univ i)

lemma gPoly_eval_yi (_p n : ℕ) (ζ : E) (i : Fin (n + 1)) :
    (gPoly _p n ζ).eval (yiNode _p n ζ i) = 0 := by
  rw [← X_sub_yi_mul_gLagrange _p n ζ i, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul]

lemma gLagrange_natDegree (_p n : ℕ) (ζ : E) (i : Fin (n + 1)) :
    (gLagrange _p n ζ i).natDegree = n := by
  unfold gLagrange
  rw [prod_X_sub_C_natDegree]
  simp

lemma gLagrange_coeff_n (_p n : ℕ) (ζ : E) (i : Fin (n + 1)) :
    (gLagrange _p n ζ i).coeff n = 1 := by
  unfold gLagrange
  have hcard : (Finset.univ.erase i).card = n := by simp
  have hc := prod_X_sub_C_coeff_card (Finset.univ.erase i) (yiNode _p n ζ)
  rwa [hcard] at hc

lemma gLagrange_eval_yi (_p n : ℕ) (ζ : E) (i k : Fin (n + 1)) :
    (gLagrange _p n ζ i).eval (yiNode _p n ζ k) =
      if k = i then (derivative (gPoly _p n ζ)).eval (yiNode _p n ζ i) else 0 := by
  by_cases hki : k = i
  · subst hki
    simp only [↓reduceIte]
    have h := congrArg Polynomial.derivative (X_sub_yi_mul_gLagrange _p n ζ k)
    rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul] at h
    have hev := congrArg (Polynomial.eval (yiNode _p n ζ k)) h
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero] at hev
    exact hev
  · simp only [hki, ↓reduceIte]
    unfold gLagrange
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩) (by simp)

/-- Exact factorization `g(Y) * g̃(Y) = Y^p - 1`. -/
theorem gPoly_mul_gTildePoly {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    gPoly p n ζ * gTildePoly p n ζ = X ^ p - 1 := by
  classical
  have hq := qRoot_isPrimitiveRoot hpn hn hζ
  have hXp : (X ^ p - 1 : E[X]) = ∏ a : ZMod p, (X - C (zetaMod p (qRoot ζ) a)) := by
    let rhs : E[X] := ∏ a : ZMod p, (X - C (zetaMod p (qRoot ζ) a))
    have hrhs_monic : rhs.Monic := prod_X_sub_C_monic Finset.univ (zetaMod p (qRoot ζ))
    have hrhs_deg : rhs.natDegree = p := by
      rw [prod_X_sub_C_natDegree, Finset.card_univ, ZMod.card]
    have hlhs_monic : (X ^ p - (1 : E[X])).Monic := by
      rw [show (1 : E[X]) = C (1 : E) from rfl]
      exact Polynomial.monic_X_pow_sub_C (1 : E) (Fact.out : p.Prime).ne_zero
    have hlhs_deg : (X ^ p - (1 : E[X])).natDegree = p := by
      rw [show (1 : E[X]) = C (1 : E) from rfl]
      exact Polynomial.natDegree_X_pow_sub_C (n := p) (a := (1 : E))
    symm
    apply Polynomial.eq_of_degree_sub_lt_of_eval_index_eq (s := (Finset.univ : Finset (ZMod p)))
      (v := zetaMod p (qRoot ζ)) (fun a _ b _ h => zetaMod_injective hq h)
    · rw [Finset.card_univ, ZMod.card]
      have hdeg_r : rhs.degree = (p : WithBot ℕ) := by
        rw [Polynomial.degree_eq_natDegree hrhs_monic.ne_zero, hrhs_deg]
      have hdeg_l : (X ^ p - (1 : E[X])).degree = (p : WithBot ℕ) := by
        rw [Polynomial.degree_eq_natDegree hlhs_monic.ne_zero, hlhs_deg]
      have hdeg_eq : rhs.degree = (X ^ p - (1 : E[X])).degree := hdeg_r.trans hdeg_l.symm
      have hlc_eq : rhs.leadingCoeff = (X ^ p - (1 : E[X])).leadingCoeff := by
        rw [hrhs_monic.leadingCoeff, hlhs_monic.leadingCoeff]
      calc
        (rhs - (X ^ p - 1)).degree < rhs.degree :=
          degree_sub_lt_left hdeg_eq hrhs_monic.ne_zero hlc_eq
        _ = (p : WithBot ℕ) := hdeg_r
    · intro a _
      have hr0 : rhs.eval (zetaMod p (qRoot ζ) a) = 0 := by
        dsimp [rhs]
        rw [Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp)
      rw [hr0, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
        zetaMod_pow_p hq a, sub_self]
  rw [hXp]
  have hinj1 : Set.InjOn (fun k : Fin (n + 1) => (k.val : ZMod p))
      ↑(Finset.univ : Finset (Fin (n + 1))) := by
    intro i _ j _ hij
    have := i.isLt; have := j.isLt
    have hv := congrArg ZMod.val hij
    rw [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
    exact Fin.ext hv
  have hinj2 : Set.InjOn (fun k : Fin (n + 1) => -(k.val : ZMod p))
      ↑(Finset.univ.erase (0 : Fin (n + 1))) := by
    intro i _ j _ hij
    have := i.isLt; have := j.isLt
    have hv := congrArg ZMod.val (neg_inj.mp hij)
    rw [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
    exact Fin.ext hv
  have hdisj : Disjoint
      ((Finset.univ : Finset (Fin (n + 1))).image (fun k : Fin (n + 1) => (k.val : ZMod p)))
      ((Finset.univ.erase (0 : Fin (n + 1))).image (fun k : Fin (n + 1) => -(k.val : ZMod p))) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨j, hj, heq⟩
    have := i.isLt; have := j.isLt
    have hj0 : j ≠ 0 := Finset.ne_of_mem_erase hj
    have hj_pos : 0 < j.val := Nat.pos_of_ne_zero fun h => hj0 (Fin.ext h)
    have hsum0 : ((i.val + j.val : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_add, ← heq, neg_add_cancel]
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ p).mp hsum0)
    omega
  have hpos_set :
      (Finset.univ : Finset (Fin (n + 1))).image (fun k : Fin (n + 1) => (k.val : ZMod p)) ∪
        (Finset.univ.erase (0 : Fin (n + 1))).image (fun k : Fin (n + 1) => -(k.val : ZMod p)) =
      (Finset.univ : Finset (ZMod p)) := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injOn hinj1, Finset.card_image_of_injOn hinj2,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin,
      Finset.card_univ, ZMod.card]
    omega
  rw [← hpos_set, Finset.prod_union hdisj,
    Finset.prod_image hinj1, Finset.prod_image hinj2]
  congr 1
  · unfold gPoly
    refine Finset.prod_congr rfl fun k _ => ?_
    have := k.isLt
    rw [zetaMod_nat_of_lt (qRoot ζ) (by omega : k.val < p)]
    rfl
  · unfold gTildePoly
    refine Finset.prod_congr rfl fun k _ => ?_
    have := k.isLt
    congr 2
    apply inv_eq_of_mul_eq_one_right
    have hk : yiNode p n ζ k = zetaMod p (qRoot ζ) (k.val : ZMod p) := by
      rw [zetaMod_nat_of_lt (qRoot ζ) (by omega : k.val < p)]; rfl
    rw [hk, ← zetaMod_add hq, add_neg_cancel, zetaMod_zero]

lemma gPoly_deriv_mul_gTilde_eval {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) (i : Fin (n + 1)) :
    (derivative (gPoly p n ζ)).eval (yiNode p n ζ i) *
      (gTildePoly p n ζ).eval (yiNode p n ζ i) = (p : E) * (yiNode p n ζ i)⁻¹ := by
  have hderiv := congrArg Polynomial.derivative (gPoly_mul_gTildePoly hpn hn hζ)
  rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
    Polynomial.derivative_one, sub_zero] at hderiv
  have hev := congrArg (Polynomial.eval (yiNode p n ζ i)) hderiv
  simp only [Polynomial.eval_add, Polynomial.eval_mul, gPoly_eval_yi, zero_mul, add_zero,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] at hev
  rw [hev]
  congr 1
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_succ, Nat.sub_add_cancel (Fact.out : p.Prime).pos]
  exact yiNode_pow_p hpn hn hζ i

lemma gPoly_deriv_eval_ne_zero {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) (i : Fin (n + 1)) :
    (derivative (gPoly p n ζ)).eval (yiNode p n ζ i) ≠ 0 := by
  intro h0
  have h := gPoly_deriv_mul_gTilde_eval hpn hn hζ i
  rw [h0, zero_mul] at h
  have hp0 : (p : E) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  exact mul_ne_zero hp0 (inv_ne_zero (yiNode_ne_zero hpn hn hζ i)) h.symm

lemma gPoly_eval_zero {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (ζ : E) :
    (gPoly p n ζ).eval 0 = -(-1 : E) ^ n * (DeltaVal p n ζ) ^ 2 := by
  unfold gPoly
  rw [Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub]
  have hneg : (∏ k : Fin (n + 1), -yiNode p n ζ k) =
      (-1 : E) ^ (n + 1) * ∏ k : Fin (n + 1), yiNode p n ζ k := by
    conv_lhs => arg 2; ext k; rw [show -yiNode p n ζ k = (-1 : E) * yiNode p n ζ k by ring]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hneg, pow_succ, ← DeltaVal_sq hpn ζ]
  ring

/-- Key reciprocal evaluation of `g(y_r⁻¹)` for `1 ≤ r ≤ n`:
`g(y_r⁻¹) = -(-1)^n p Δ² χ(r) a_r (y_r - 1) / (y_r² g'(y_r))`. -/
lemma gPoly_eval_yiNode_inv {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) {r : Fin (n + 1)} (hr : r ≠ 0) :
    (gPoly p n ζ).eval ((yiNode p n ζ r)⁻¹) =
      -(-1 : E) ^ n * (p : E) * (DeltaVal p n ζ) ^ 2 * chiK E p (r.val : ℤ) *
        aiNode p n ζ r * (yiNode p n ζ r - 1) /
        ((yiNode p n ζ r) ^ 2 * (derivative (gPoly p n ζ)).eval (yiNode p n ζ r)) := by
  have hprod : (gPoly p n ζ).eval ((yiNode p n ζ r)⁻¹) =
      ((yiNode p n ζ r)⁻¹ - 1) *
        ∏ k : Fin n, ((yiNode p n ζ r)⁻¹ - yiNode p n ζ k.succ) := by
    unfold gPoly
    rw [Polynomial.eval_prod, Fin.prod_univ_succ]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, yiNode_zero]
  rw [hprod]
  have hfactor : ∀ k : Fin n,
      (yiNode p n ζ r)⁻¹ - yiNode p n ζ k.succ =
        (-yiNode p n ζ k.succ * (yiNode p n ζ r)⁻¹) *
          (yiNode p n ζ r - (yiNode p n ζ k.succ)⁻¹) := fun k => by
    have hyr0 := yiNode_ne_zero hpn hn hζ r
    have hyk0 := yiNode_ne_zero hpn hn hζ k.succ
    field_simp [hyr0, hyk0]
    ring
  simp_rw [hfactor]
  rw [Finset.prod_mul_distrib]
  have htilde : (∏ k : Fin n, (yiNode p n ζ r - (yiNode p n ζ k.succ)⁻¹)) =
      (gTildePoly p n ζ).eval (yiNode p n ζ r) := by
    unfold gTildePoly
    rw [Polynomial.eval_prod]
    refine Finset.prod_bij (fun k _ => k.succ) ?_ ?_ ?_ ?_
    · intro k _; exact Finset.mem_erase.mpr ⟨Fin.succ_ne_zero k, Finset.mem_univ _⟩
    · intro k₁ _ k₂ _ h; exact Fin.succ_injective _ h
    · intro j hj
      rcases Fin.exists_succ_eq.mpr (Finset.ne_of_mem_erase hj) with ⟨k, rfl⟩
      exact ⟨k, Finset.mem_univ _, rfl⟩
    · intro k _; simp
  have hlead : (∏ k : Fin n, (-yiNode p n ζ k.succ * (yiNode p n ζ r)⁻¹)) =
      (-1 : E) ^ n * (DeltaVal p n ζ) ^ 2 * ((yiNode p n ζ r)⁻¹) ^ n := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hneg : (∏ k : Fin n, -yiNode p n ζ k.succ) =
        (-1 : E) ^ n * ∏ k : Fin n, yiNode p n ζ k.succ := by
      conv_lhs => arg 2; ext k; rw [show -yiNode p n ζ k.succ = (-1 : E) * yiNode p n ζ k.succ by ring]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hprod_y : (∏ k : Fin n, yiNode p n ζ k.succ) = (DeltaVal p n ζ) ^ 2 := by
      rw [DeltaVal_sq hpn ζ, Fin.prod_univ_succ, yiNode_zero, one_mul]
    rw [hneg, hprod_y]
  have hyr_inv_n : ((yiNode p n ζ r)⁻¹) ^ n = chiK E p (r.val : ℤ) * aiNode p n ζ r := by
    rw [aiNode_of_ne_zero hpn ζ hr, ← mul_assoc, chiK_sq_of_ne_zero_fin hpn hr, one_mul]
    apply mul_right_cancel₀ (pow_ne_zero n (yiNode_ne_zero hpn hn hζ r))
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero n (yiNode_ne_zero hpn hn hζ r))]
    symm
    unfold yiNode qRoot
    calc
      ζ ^ r.val * ((ζ ^ 2) ^ r.val) ^ n
          = ζ ^ r.val * ζ ^ (2 * r.val * n) := by rw [← pow_mul, ← pow_mul, ← mul_assoc]
      _ = (ζ ^ (1 + 2 * n)) ^ r.val := by
            rw [← pow_add, ← pow_mul]
            congr 1; ring
      _ = 1 := by
            rw [show 1 + 2 * n = p by omega, hζ.pow_eq_one, one_pow]
  have hgt_eval : (gTildePoly p n ζ).eval (yiNode p n ζ r) =
      (p : E) * (yiNode p n ζ r)⁻¹ / (derivative (gPoly p n ζ)).eval (yiNode p n ζ r) := by
    rw [eq_div_iff (gPoly_deriv_eval_ne_zero hpn hn hζ r), mul_comm]
    exact gPoly_deriv_mul_gTilde_eval hpn hn hζ r
  rw [hlead, htilde, hyr_inv_n, hgt_eval]
  have hyr0 := yiNode_ne_zero hpn hn hζ r
  have hgp0 := gPoly_deriv_eval_ne_zero hpn hn hζ r
  field_simp [hyr0, hgp0]
  ring

/-! ### Matrices `V, D, G`, Explicit Inverse `V⁻¹`, and Basis Evaluations (`eq:GDV-basis`) -/

def VMat (_p n : ℕ) (ζ : E) : Matrix (Fin (n + 1)) (Fin (n + 1)) E :=
  Matrix.of fun i j => (yiNode _p n ζ i) ^ j.val

def DMat (_p n : ℕ) (ζ : E) : Matrix (Fin (n + 1)) (Fin (n + 1)) E :=
  Matrix.diagonal fun i => ((derivative (gPoly _p n ζ)).eval (yiNode _p n ζ i))⁻¹

def DInvMat (_p n : ℕ) (ζ : E) : Matrix (Fin (n + 1)) (Fin (n + 1)) E :=
  Matrix.diagonal fun i => (derivative (gPoly _p n ζ)).eval (yiNode _p n ζ i)

def GMat (p n : ℕ) [Fact p.Prime] (ζ : E) : Matrix (Fin (n + 1)) (Fin (n + 1)) E :=
  Matrix.diagonal fun i => aiNode p n ζ i

def GInvMat (p n : ℕ) [Fact p.Prime] (ζ : E) : Matrix (Fin (n + 1)) (Fin (n + 1)) E :=
  Matrix.diagonal fun i => (aiNode p n ζ i)⁻¹

/-- `D⁻¹ V⁻¹ = [[Y^j] gLagrange_i(Y)]_{0 ≤ i, j ≤ n}`. -/
def DInvVInvMat (_p n : ℕ) (ζ : E) : Matrix (Fin (n + 1)) (Fin (n + 1)) E :=
  Matrix.of fun i j => (gLagrange _p n ζ i).coeff j.val

/-- Explicit inverse `V⁻¹ = D * (D⁻¹ V⁻¹)` of `V`. -/
def VInvMat (_p n : ℕ) (ζ : E) : Matrix (Fin (n + 1)) (Fin (n + 1)) E :=
  DMat _p n ζ * DInvVInvMat _p n ζ

/-- Product `G * D⁻¹ * V⁻¹`. -/
def GDVInvMat (p n : ℕ) [Fact p.Prime] (ζ : E) : Matrix (Fin (n + 1)) (Fin (n + 1)) E :=
  GMat p n ζ * DInvVInvMat p n ζ

lemma VMat_transpose (_p n : ℕ) (ζ : E) :
    (VMat _p n ζ)ᵀ = VMat _p n ζ := by
  ext i j
  simp only [VMat, Matrix.transpose_apply, Matrix.of_apply, yiNode]
  rw [← pow_mul, ← pow_mul, mul_comm]

lemma DMat_mul_DInvMat {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    DMat p n ζ * DInvMat p n ζ = 1 := by
  ext i j
  unfold DMat DInvMat
  rw [Matrix.diagonal_mul_diagonal]
  by_cases hij : i = j
  · subst hij
    simp [inv_mul_cancel₀ (gPoly_deriv_eval_ne_zero hpn hn hζ i)]
  · simp [hij]

lemma GMat_mul_GInvMat {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    GMat p n ζ * GInvMat p n ζ = 1 := by
  ext i j
  unfold GMat GInvMat
  rw [Matrix.diagonal_mul_diagonal]
  by_cases hij : i = j
  · subst hij
    simp [mul_inv_cancel₀ (aiNode_ne_zero hpn hn hζ i)]
  · simp [hij]

lemma DInvVInvMat_mulVec_pow (_p n : ℕ) (ζ : E) (x : E) (i : Fin (n + 1)) :
    (DInvVInvMat _p n ζ *ᵥ fun j : Fin (n + 1) => x ^ j.val) i = (gLagrange _p n ζ i).eval x := by
  simp only [DInvVInvMat, mulVec, dotProduct, Matrix.of_apply]
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (le_of_eq (gLagrange_natDegree _p n ζ i))),
    ← Fin.sum_univ_eq_sum_range]

lemma DInvVInvMat_mul_VMat (_p n : ℕ) (ζ : E) :
    DInvVInvMat _p n ζ * VMat _p n ζ = DInvMat _p n ζ := by
  ext i k
  have h := DInvVInvMat_mulVec_pow _p n ζ (yiNode _p n ζ k) i
  simp only [mulVec, dotProduct] at h
  have hsymm : ∀ j : Fin (n + 1), VMat _p n ζ j k = (yiNode _p n ζ k) ^ j.val := fun j => by
    rw [← VMat_transpose]; rfl
  change (∑ j : Fin (n + 1), DInvVInvMat _p n ζ i j * VMat _p n ζ j k) = DInvMat _p n ζ i k
  simp_rw [hsymm]
  change (∑ j : Fin (n + 1), DInvVInvMat _p n ζ i j * (yiNode _p n ζ k) ^ j.val) = _ at h
  rw [h, gLagrange_eval_yi]
  unfold DInvMat
  by_cases hik : i = k
  · subst hik; simp
  · have hki : k ≠ i := Ne.symm hik
    simp [hik, hki]

lemma VInvMat_mul_VMat {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    VInvMat p n ζ * VMat p n ζ = 1 := by
  unfold VInvMat
  rw [Matrix.mul_assoc, DInvVInvMat_mul_VMat, DMat_mul_DInvMat hpn hn hζ]

lemma VMat_mul_VInvMat {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    VMat p n ζ * VInvMat p n ζ = 1 :=
  mul_eq_one_comm.mp (VInvMat_mul_VMat hpn hn hζ)

lemma VInvMat_transpose {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    (VInvMat p n ζ)ᵀ = VInvMat p n ζ := by
  have h1 : (VMat p n ζ)ᵀ * (VInvMat p n ζ)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, VInvMat_mul_VMat hpn hn hζ, Matrix.transpose_one]
  rw [VMat_transpose] at h1
  calc
    (VInvMat p n ζ)ᵀ = (VInvMat p n ζ * VMat p n ζ) * (VInvMat p n ζ)ᵀ := by
      rw [VInvMat_mul_VMat hpn hn hζ, Matrix.one_mul]
    _ = VInvMat p n ζ * (VMat p n ζ * (VInvMat p n ζ)ᵀ) := Matrix.mul_assoc _ _ _
    _ = VInvMat p n ζ := by rw [h1, Matrix.mul_one]

lemma GDVInvMat_eq {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    GDVInvMat p n ζ = GMat p n ζ * DInvMat p n ζ * VInvMat p n ζ := by
  unfold GDVInvMat VInvMat
  rw [Matrix.mul_assoc (GMat p n ζ), ← Matrix.mul_assoc (DInvMat p n ζ),
    mul_eq_one_comm.mp (DMat_mul_DInvMat hpn hn hζ), Matrix.one_mul]

/-- `(V D G⁻¹) * (G D⁻¹ V⁻¹) = I`. -/
lemma VDGInv_mul_GDVInv {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    (VMat p n ζ * DMat p n ζ * GInvMat p n ζ) * GDVInvMat p n ζ = 1 := by
  unfold GDVInvMat
  calc
    (VMat p n ζ * DMat p n ζ * GInvMat p n ζ) * (GMat p n ζ * DInvVInvMat p n ζ)
        = (VMat p n ζ * DMat p n ζ) *
            ((GInvMat p n ζ * GMat p n ζ) * DInvVInvMat p n ζ) := by
          simp only [Matrix.mul_assoc]
    _ = VMat p n ζ * (DMat p n ζ * DInvVInvMat p n ζ) := by
          rw [mul_eq_one_comm.mp (GMat_mul_GInvMat hpn hn hζ), Matrix.one_mul, Matrix.mul_assoc]
    _ = 1 := VMat_mul_VInvMat hpn hn hζ

/-- `(V⁻¹ D⁻¹ G)` equals `(GDVInvMat)ᵀ` because `V, D, G` are symmetric. -/
lemma GDVInvMat_transpose {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    (GDVInvMat p n ζ)ᵀ = VInvMat p n ζ * DInvMat p n ζ * GMat p n ζ := by
  rw [GDVInvMat_eq hpn hn hζ, Matrix.transpose_mul, Matrix.transpose_mul,
    VInvMat_transpose hpn hn hζ]
  unfold DInvMat GMat
  rw [Matrix.diagonal_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- The five basis identities `G D⁻¹ V⁻¹ *ᵥ {1, e_n, e_{n-1}, e_0, e_1}` (`eq:GDV-basis`). -/
lemma GDVInv_basis {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    GDVInvMat p n ζ *ᵥ oneVec E n =
      (derivative (gPoly p n ζ)).eval 1 • Pi.single 0 1 ∧
    GDVInvMat p n ζ *ᵥ Pi.single (Fin.last n) 1 = vPowVec p n ζ 1 ∧
    GDVInvMat p n ζ *ᵥ Pi.single (finSubOne hn) 1 =
      vPowVec p n ζ 3 - SVal p n ζ • vPowVec p n ζ 1 ∧
    GDVInvMat p n ζ *ᵥ Pi.single 0 1 =
      ((-1 : E) ^ n * (DeltaVal p n ζ) ^ 2) • vPowVec p n ζ (-1) ∧
    GDVInvMat p n ζ *ᵥ Pi.single (finOne hn) 1 =
      ((-1 : E) ^ n * (DeltaVal p n ζ) ^ 2) •
        (vPowVec p n ζ (-3) - SBarVal p n ζ • vPowVec p n ζ (-1)) := by
  have hGDV_apply : ∀ (v : Fin (n + 1) → E) (i : Fin (n + 1)),
      (GDVInvMat p n ζ *ᵥ v) i = aiNode p n ζ i * (DInvVInvMat p n ζ *ᵥ v) i := fun v i => by
    unfold GDVInvMat GMat
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
  have hD_ej : ∀ (k : Fin (n + 1)) (i : Fin (n + 1)),
      (DInvVInvMat p n ζ *ᵥ Pi.single k 1) i = (gLagrange p n ζ i).coeff k.val := fun k i => by
    rw [mulVec_single_one_apply]
    rfl
  -- Helper: `(gLagrange i).coeff 0 = (-1)^n * Δ^2 * y_i⁻¹`
  have hgL_c0 : ∀ i : Fin (n + 1),
      (gLagrange p n ζ i).coeff 0 = (-1 : E) ^ n * (DeltaVal p n ζ) ^ 2 * (yiNode p n ζ i)⁻¹ := by
    intro i
    have hmul := congrArg (Polynomial.eval 0) (X_sub_yi_mul_gLagrange p n ζ i)
    rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      zero_sub, gPoly_eval_zero hpn ζ, ← Polynomial.coeff_zero_eq_eval_zero] at hmul
    rw [eq_mul_inv_iff_mul_eq₀ (yiNode_ne_zero hpn hn hζ i)]
    linear_combination -hmul
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- 1. `GDVInv *ᵥ 1 = g'(1) • e_0`
    ext i
    rw [hGDV_apply]
    have hone : oneVec E n = fun j : Fin (n + 1) => (1 : E) ^ j.val := by
      ext j; simp [oneVec]
    rw [hone, DInvVInvMat_mulVec_pow, ← yiNode_zero p n ζ, gLagrange_eval_yi]
    by_cases hi : i = 0
    · subst hi; simp
    · have h0i : (0 : Fin (n + 1)) ≠ i := Ne.symm hi
      simp [hi, h0i]
  · -- 2. `GDVInv *ᵥ e_n = v_1`
    ext i
    rw [hGDV_apply, hD_ej (Fin.last n) i, Fin.val_last, gLagrange_coeff_n, mul_one]
    simp [vPowVec]
  · -- 3. `GDVInv *ᵥ e_{n-1} = v_3 - S • v_1`
    ext i
    rw [hGDV_apply, hD_ej (finSubOne hn) i, finSubOne_val]
    have hc_nm1 : (gLagrange p n ζ i).coeff (n - 1) = yiNode p n ζ i - SVal p n ζ := by
      unfold gLagrange
      have hcard_er : (Finset.univ.erase i).card = n := by simp
      have h1_er : 1 ≤ (Finset.univ.erase i).card := by rw [hcard_er]; exact hn
      have hc := prod_X_sub_C_coeff_pred (Finset.univ.erase i) (yiNode p n ζ) h1_er
      rw [hcard_er] at hc
      rw [hc]
      unfold SVal
      have hsum_er := Finset.add_sum_erase Finset.univ (yiNode p n ζ) (Finset.mem_univ i)
      linear_combination -hsum_er
    rw [hc_nm1, ← aiNode_sq hpn ζ i]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, vPowVec, zpow_one,
      show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast]
    ring
  · -- 4. `GDVInv *ᵥ e_0 = (-1)^n Δ² • v_{-1}`
    ext i
    rw [hGDV_apply, hD_ej 0 i, Fin.val_zero, hgL_c0 i, ← aiNode_sq hpn ζ i]
    have hai0 := aiNode_ne_zero hpn hn hζ i
    simp only [Pi.smul_apply, smul_eq_mul, vPowVec, zpow_neg_one]
    field_simp [hai0]
  · -- 5. `GDVInv *ᵥ e_1 = (-1)^n Δ² • (v_{-3} - S̄ • v_{-1})`
    ext i
    rw [hGDV_apply, hD_ej (finOne hn) i]
    change aiNode p n ζ i * (gLagrange p n ζ i).coeff 1 = _
    have hg_c1 : (gPoly p n ζ).coeff 1 = (-1 : E) ^ n * (DeltaVal p n ζ) ^ 2 * SBarVal p n ζ := by
      unfold gPoly
      have hc := prod_X_sub_C_coeff_one (Finset.univ : Finset (Fin (n + 1))) (yiNode p n ζ)
        (fun s _ => yiNode_ne_zero hpn hn hζ s)
      rw [Finset.card_fin, pow_succ, ← DeltaVal_sq hpn ζ] at hc
      rw [hc]; unfold SBarVal; ring
    have hrel_c1 : (gPoly p n ζ).coeff 1 =
        (gLagrange p n ζ i).coeff 0 - yiNode p n ζ i * (gLagrange p n ζ i).coeff 1 := by
      rw [← X_sub_yi_mul_gLagrange p n ζ i, sub_mul, Polynomial.coeff_sub,
        mul_comm X (gLagrange p n ζ i), Polynomial.coeff_mul_X, Polynomial.coeff_C_mul]
    have hgL_c1 : (gLagrange p n ζ i).coeff 1 =
        (-1 : E) ^ n * (DeltaVal p n ζ) ^ 2 *
          ((yiNode p n ζ i)⁻¹ - SBarVal p n ζ) * (yiNode p n ζ i)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ (yiNode_ne_zero hpn hn hζ i)]
      rw [hg_c1, hgL_c0 i] at hrel_c1
      linear_combination hrel_c1
    rw [hgL_c1, ← aiNode_sq hpn ζ i]
    have hai0 := aiNode_ne_zero hpn hn hζ i
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, vPowVec,
      show (-(3 : ℤ)) = -((3 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]
    field_simp [hai0]

/-! ### Kernel Matrices `K`, `K̃_+`, `K_+` and Vsemirnov's Factorizations of `E_p` -/

/-- Vsemirnov's skew-symmetric Cauchy kernel `K_{i,j} = (a_j - a_i)/(1 - a_i a_j)` (`K_{i,i} = 0`). -/
def KMat (p n : ℕ) [Fact p.Prime] (ζ : E) : Matrix (Fin (n + 1)) (Fin (n + 1)) E :=
  Matrix.of fun i j =>
    if i = j then 0 else (aiNode p n ζ j - aiNode p n ζ i) / (1 - aiNode p n ζ i * aiNode p n ζ j)

/-- Rank-`1` augmented symmetric Cauchy kernel `(K̃_+)_{i,j} = (a_i + a_j)/(1 + a_i a_j)`. -/
def KtildeMat (p n : ℕ) [Fact p.Prime] (ζ : E) : Matrix (Fin (n + 1)) (Fin (n + 1)) E :=
  Matrix.of fun i j => (aiNode p n ζ i + aiNode p n ζ j) / (1 + aiNode p n ζ i * aiNode p n ζ j)

/-- Vsemirnov's symmetric Cauchy kernel `K_+` (`(K_+)_{0,0} = 0`, else `(a_i + a_j)/(1 + a_i a_j)`). -/
def KPlusMat (p n : ℕ) [Fact p.Prime] (ζ : E) : Matrix (Fin (n + 1)) (Fin (n + 1)) E :=
  Matrix.of fun i j =>
    if i = 0 ∧ j = 0 then 0
    else (aiNode p n ζ i + aiNode p n ζ j) / (1 + aiNode p n ζ i * aiNode p n ζ j)

/-- Scaling factor `λ = χ(2) τ_p Δ²` in `E_p = λ V D G⁻¹ 𝒦 G⁻¹ D V` (`eq:Ep-unified-factor`). -/
def lambdaVal (p n : ℕ) [Fact p.Prime] (ζ : E) : E :=
  chiK E p 2 * gaussTau p ζ * (DeltaVal p n ζ) ^ 2

lemma lambdaVal_ne_zero {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    lambdaVal p n ζ ≠ 0 := by
  unfold lambdaVal
  have hc2 : chiK E p 2 ≠ 0 := by
    intro h0
    have hsq := chiK_two_sq E p (by omega : 2 < p)
    rw [h0, mul_zero] at hsq
    exact zero_ne_one hsq
  exact mul_ne_zero (mul_ne_zero hc2 (gaussTau_ne_zero hpn hζ))
    (pow_ne_zero 2 (DeltaVal_ne_zero hpn hn hζ))

lemma KMat_transpose (p n : ℕ) [Fact p.Prime] (ζ : E) :
    (KMat p n ζ)ᵀ = -KMat p n ζ := by
  ext i j
  simp only [KMat, Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]
  by_cases hij : j = i
  · subst hij; simp
  · have hji : i ≠ j := Ne.symm hij
    simp only [hij, hji, ↓reduceIte]
    rw [mul_comm (aiNode p n ζ j), ← neg_div, neg_sub]

lemma KtildeMat_transpose (p n : ℕ) [Fact p.Prime] (ζ : E) :
    (KtildeMat p n ζ)ᵀ = KtildeMat p n ζ := by
  ext i j
  simp only [KtildeMat, Matrix.transpose_apply, Matrix.of_apply]
  rw [add_comm (aiNode p n ζ j), mul_comm (aiNode p n ζ j)]

lemma KPlusMat_transpose (p n : ℕ) [Fact p.Prime] (ζ : E) :
    (KPlusMat p n ζ)ᵀ = KPlusMat p n ζ := by
  ext i j
  simp only [KPlusMat, Matrix.transpose_apply, Matrix.of_apply]
  by_cases h0 : j = 0 ∧ i = 0
  · rcases h0 with ⟨rfl, rfl⟩; simp
  · have h0' : ¬ (i = 0 ∧ j = 0) := fun ⟨hi, hj⟩ => h0 ⟨hj, hi⟩
    simp only [h0, h0', ↓reduceIte]
    rw [add_comm (aiNode p n ζ j), mul_comm (aiNode p n ζ j)]

lemma KPlusMat_eq_KtildeMat_sub_e0 {p n : ℕ} [Fact p.Prime] (ζ : E) :
    KPlusMat p n ζ = KtildeMat p n ζ - outerMat (Pi.single 0 (1 : E)) (Pi.single 0 (1 : E)) := by
  ext i j
  simp only [KPlusMat, KtildeMat, outerMat, Matrix.sub_apply, Matrix.of_apply, Pi.single_apply]
  by_cases h0 : i = 0 ∧ j = 0
  · rcases h0 with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte, aiNode_zero, mul_one]
    have h2 : ((1 : E) + 1) / (1 + 1) = 1 := by norm_num
    rw [h2, sub_self]
  · simp only [h0, ↓reduceIte]
    by_cases hi : i = 0
    · have hj : j ≠ 0 := fun hj => h0 ⟨hi, hj⟩
      simp [hi, hj]
    · simp [hi]

/-- Unified entry evaluation of `(G D⁻¹ V⁻¹) * E_p * (G D⁻¹ V⁻¹)ᵀ`:
equals `0` at `(0,0)`, `λ` at `(i,0)` (`i ≠ 0`), `(-1)^n λ` at `(0,j)` (`j ≠ 0`),
and `-λ * (a_j (a_i² - 1) + (-1)^n a_i (a_j² - 1)) / (1 - a_i² a_j²)` for `i ≠ 0, j ≠ 0`. -/
lemma GDVInv_Ep_GDVInvT_entry {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) (i j : Fin (n + 1)) :
    (GDVInvMat p n ζ * Ep E p n * (GDVInvMat p n ζ)ᵀ) i j =
      if i = 0 ∧ j = 0 then 0
      else if j = 0 then lambdaVal p n ζ
      else if i = 0 then (-1 : E) ^ n * lambdaVal p n ζ
      else -lambdaVal p n ζ *
        (aiNode p n ζ j * ((aiNode p n ζ i) ^ 2 - 1) +
          (-1 : E) ^ n * aiNode p n ζ i * ((aiNode p n ζ j) ^ 2 - 1)) /
        (1 - (aiNode p n ζ i) ^ 2 * (aiNode p n ζ j) ^ 2) := by
  have hτ0 := gaussTau_ne_zero hpn hζ
  have hτ2 := gaussTau_sq hpn hζ
  have hε2 : (-1 : E) ^ n * (-1 : E) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hε_n2 : (-1 : E) ^ (n * 2) = 1 := by
    rw [mul_comm, pow_mul, neg_one_sq, one_pow]
  -- Evaluate `gLagrange k` at `(yiNode r)⁻¹` for `r ≠ 0`
  have hgL_inv : ∀ (k : Fin (n + 1)) {r : Fin (n + 1)} (hr : r ≠ 0),
      (gLagrange p n ζ k).eval ((yiNode p n ζ r)⁻¹) =
        -(-1 : E) ^ n * (p : E) * (DeltaVal p n ζ) ^ 2 * chiK E p (r.val : ℤ) *
          aiNode p n ζ r * (yiNode p n ζ r - 1) /
          (yiNode p n ζ r * (derivative (gPoly p n ζ)).eval (yiNode p n ζ r) *
            (1 - yiNode p n ζ k * yiNode p n ζ r)) := by
    intro k r hr
    have hmul := congrArg (Polynomial.eval ((yiNode p n ζ r)⁻¹)) (X_sub_yi_mul_gLagrange p n ζ k)
    rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      gPoly_eval_yiNode_inv hpn hn hζ hr] at hmul
    have hsub_ne : (yiNode p n ζ r)⁻¹ - yiNode p n ζ k ≠ 0 :=
      sub_ne_zero.mpr (yiNode_inv_ne_yiNode hpn hn hζ hr k)
    have hyr0 := yiNode_ne_zero hpn hn hζ r
    have hgp0 := gPoly_deriv_eval_ne_zero hpn hn hζ r
    have h1_sub : 1 - yiNode p n ζ k * yiNode p n ζ r ≠ 0 :=
      one_sub_yiNode_mul_ne_zero hpn hn hζ (fun ⟨_, hr0⟩ => hr hr0)
    rw [mul_comm, ← eq_div_iff hsub_ne] at hmul
    rw [hmul]
    field_simp [hsub_ne, hyr0, hgp0, h1_sub]
  -- Multiply by `gaussTau p ζ` and expand `(DInvVInvMat * (τ_p • Ep) * DInvVInvMatᵀ) i j`
  apply mul_left_cancel₀ hτ0
  have hEntry : gaussTau p ζ * (GDVInvMat p n ζ * Ep E p n * (GDVInvMat p n ζ)ᵀ) i j =
      aiNode p n ζ i * aiNode p n ζ j *
        ∑ s : Fin (n + 1), ∑ t : Fin (n + 1),
          (gLagrange p n ζ i).coeff s.val * (gLagrange p n ζ j).coeff t.val *
            (gaussTau p ζ * chiK E p ((s.val : ℤ) - (t.val : ℤ))) := by
    have hdiagL : ∀ x : Fin (n + 1),
        (∑ u : Fin (n + 1), (if i = u then aiNode p n ζ i else 0) * (gLagrange p n ζ u).coeff x.val) =
          aiNode p n ζ i * (gLagrange p n ζ i).coeff x.val := fun x => by simp
    have hdiagR : ∀ y : Fin (n + 1),
        (∑ v : Fin (n + 1), (if j = v then aiNode p n ζ j else 0) * (gLagrange p n ζ v).coeff y.val) =
          aiNode p n ζ j * (gLagrange p n ζ j).coeff y.val := fun y => by simp
    simp only [GDVInvMat, GMat, DInvVInvMat, Ep, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.diagonal_apply, Matrix.of_apply]
    rw [Finset.mul_sum]
    conv_lhs => arg 2; ext t; rw [Finset.sum_mul, Finset.mul_sum]
    calc
      ∑ t : Fin (n + 1), ∑ s : Fin (n + 1),
          gaussTau p ζ *
            ((∑ u : Fin (n + 1),
                (if i = u then aiNode p n ζ i else 0) * (gLagrange p n ζ u).coeff s.val) *
              chiK E p ((s.val : ℤ) - (t.val : ℤ)) *
              (∑ v : Fin (n + 1),
                (if j = v then aiNode p n ζ j else 0) * (gLagrange p n ζ v).coeff t.val))
          = ∑ t : Fin (n + 1), ∑ s : Fin (n + 1),
              aiNode p n ζ i * aiNode p n ζ j *
                ((gLagrange p n ζ i).coeff s.val * (gLagrange p n ζ j).coeff t.val *
                  (gaussTau p ζ * chiK E p ((s.val : ℤ) - (t.val : ℤ)))) := by
            refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
            rw [hdiagL s, hdiagR t]; ring
      _ = ∑ s : Fin (n + 1), ∑ t : Fin (n + 1),
            aiNode p n ζ i * aiNode p n ζ j *
              ((gLagrange p n ζ i).coeff s.val * (gLagrange p n ζ j).coeff t.val *
                (gaussTau p ζ * chiK E p ((s.val : ℤ) - (t.val : ℤ)))) := Finset.sum_comm
      _ = _ := by
            simp_rw [← Finset.mul_sum]
  rw [hEntry]
  -- Substitute `gaussTau_mul_chiK_eq_yiNode_sum` and factor sums over `s` and `t`!
  have hDouble :
      (∑ s : Fin (n + 1), ∑ t : Fin (n + 1),
        (gLagrange p n ζ i).coeff s.val * (gLagrange p n ζ j).coeff t.val *
          (gaussTau p ζ * chiK E p ((s.val : ℤ) - (t.val : ℤ)))) =
      chiK E p 2 * ∑ r ∈ Finset.univ.erase (0 : Fin (n + 1)),
        chiK E p (r.val : ℤ) *
          ((gLagrange p n ζ i).eval (yiNode p n ζ r) *
             (gLagrange p n ζ j).eval ((yiNode p n ζ r)⁻¹) +
           (-1 : E) ^ n * (gLagrange p n ζ i).eval ((yiNode p n ζ r)⁻¹) *
             (gLagrange p n ζ j).eval (yiNode p n ζ r)) := by
    simp_rw [gaussTau_mul_chiK_eq_yiNode_sum hpn hn hζ]
    have hpull_c2 :
        (∑ s : Fin (n + 1), ∑ t : Fin (n + 1),
          (gLagrange p n ζ i).coeff s.val * (gLagrange p n ζ j).coeff t.val *
            (chiK E p 2 * ∑ r ∈ Finset.univ.erase (0 : Fin (n + 1)),
              chiK E p (r.val : ℤ) *
                ((yiNode p n ζ r) ^ ((s.val : ℤ) - (t.val : ℤ)) +
                 (-1 : E) ^ n * (yiNode p n ζ r) ^ (-((s.val : ℤ) - (t.val : ℤ)))))) =
        chiK E p 2 * ∑ r ∈ Finset.univ.erase (0 : Fin (n + 1)),
          chiK E p (r.val : ℤ) *
            ∑ s : Fin (n + 1), ∑ t : Fin (n + 1),
              (gLagrange p n ζ i).coeff s.val * (gLagrange p n ζ j).coeff t.val *
                ((yiNode p n ζ r) ^ ((s.val : ℤ) - (t.val : ℤ)) +
                 (-1 : E) ^ n * (yiNode p n ζ r) ^ (-((s.val : ℤ) - (t.val : ℤ)))) := by
      calc
        (∑ s : Fin (n + 1), ∑ t : Fin (n + 1),
            (gLagrange p n ζ i).coeff s.val * (gLagrange p n ζ j).coeff t.val *
              (chiK E p 2 * ∑ r ∈ Finset.univ.erase (0 : Fin (n + 1)),
                chiK E p (r.val : ℤ) *
                  ((yiNode p n ζ r) ^ ((s.val : ℤ) - (t.val : ℤ)) +
                   (-1 : E) ^ n * (yiNode p n ζ r) ^ (-((s.val : ℤ) - (t.val : ℤ))))))
            = ∑ s : Fin (n + 1), ∑ t : Fin (n + 1), ∑ r ∈ Finset.univ.erase (0 : Fin (n + 1)),
                chiK E p 2 * (chiK E p (r.val : ℤ) *
                  ((gLagrange p n ζ i).coeff s.val * (gLagrange p n ζ j).coeff t.val *
                    ((yiNode p n ζ r) ^ ((s.val : ℤ) - (t.val : ℤ)) +
                     (-1 : E) ^ n * (yiNode p n ζ r) ^ (-((s.val : ℤ) - (t.val : ℤ)))))) := by
              refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ => by ring
        _ = ∑ r ∈ Finset.univ.erase (0 : Fin (n + 1)), ∑ s : Fin (n + 1), ∑ t : Fin (n + 1),
              chiK E p 2 * (chiK E p (r.val : ℤ) *
                ((gLagrange p n ζ i).coeff s.val * (gLagrange p n ζ j).coeff t.val *
                  ((yiNode p n ζ r) ^ ((s.val : ℤ) - (t.val : ℤ)) +
                   (-1 : E) ^ n * (yiNode p n ζ r) ^ (-((s.val : ℤ) - (t.val : ℤ)))))) := by
              rw [Finset.sum_comm]
              conv_lhs => arg 2; ext t; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
        _ = _ := by
              simp_rw [← Finset.mul_sum]
    rw [hpull_c2]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 1
    have hyr0 := yiNode_ne_zero hpn hn hζ r
    have hsplit_st : ∀ (s t : Fin (n + 1)),
        (gLagrange p n ζ i).coeff s.val * (gLagrange p n ζ j).coeff t.val *
          ((yiNode p n ζ r) ^ ((s.val : ℤ) - (t.val : ℤ)) +
           (-1 : E) ^ n * (yiNode p n ζ r) ^ (-((s.val : ℤ) - (t.val : ℤ)))) =
        ((gLagrange p n ζ i).coeff s.val * (yiNode p n ζ r) ^ s.val) *
          ((gLagrange p n ζ j).coeff t.val * ((yiNode p n ζ r)⁻¹) ^ t.val) +
        (-1 : E) ^ n *
          ((gLagrange p n ζ i).coeff s.val * ((yiNode p n ζ r)⁻¹) ^ s.val) *
          ((gLagrange p n ζ j).coeff t.val * (yiNode p n ζ r) ^ t.val) := by
      intro s t
      have hp1 : (yiNode p n ζ r) ^ ((s.val : ℤ) - (t.val : ℤ)) =
          (yiNode p n ζ r) ^ s.val * ((yiNode p n ζ r)⁻¹) ^ t.val := by
        rw [sub_eq_add_neg, zpow_add₀ hyr0, zpow_natCast, zpow_neg, zpow_natCast, inv_pow]
      have hp2 : (yiNode p n ζ r) ^ (-((s.val : ℤ) - (t.val : ℤ))) =
          ((yiNode p n ζ r)⁻¹) ^ s.val * (yiNode p n ζ r) ^ t.val := by
        rw [neg_sub, sub_eq_add_neg, add_comm, zpow_add₀ hyr0, zpow_natCast, zpow_neg,
          zpow_natCast, inv_pow]
      rw [hp1, hp2]; ring
    simp_rw [hsplit_st, Finset.sum_add_distrib]
    have hev_y : ∀ k : Fin (n + 1), ∀ x : E,
        (∑ u : Fin (n + 1), (gLagrange p n ζ k).coeff u.val * x ^ u.val) =
          (gLagrange p n ζ k).eval x := fun k x =>
      DInvVInvMat_mulVec_pow p n ζ x k
    have h1 :
        (∑ s : Fin (n + 1), ∑ t : Fin (n + 1),
          ((gLagrange p n ζ i).coeff s.val * (yiNode p n ζ r) ^ s.val) *
            ((gLagrange p n ζ j).coeff t.val * ((yiNode p n ζ r)⁻¹) ^ t.val)) =
        (gLagrange p n ζ i).eval (yiNode p n ζ r) *
          (gLagrange p n ζ j).eval ((yiNode p n ζ r)⁻¹) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hev_y]
    have h2 :
        (∑ s : Fin (n + 1), ∑ t : Fin (n + 1),
          (-1 : E) ^ n * ((gLagrange p n ζ i).coeff s.val * ((yiNode p n ζ r)⁻¹) ^ s.val) *
            ((gLagrange p n ζ j).coeff t.val * (yiNode p n ζ r) ^ t.val)) =
        (-1 : E) ^ n * (gLagrange p n ζ i).eval ((yiNode p n ζ r)⁻¹) *
          (gLagrange p n ζ j).eval (yiNode p n ζ r) := by
      conv_lhs => arg 2; ext s; arg 2; ext t; rw [mul_assoc ((-1 : E) ^ n)]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hev_y]
      ring
    rw [h1, h2]
  rw [hDouble]
  -- Evaluate the two sparse sums `∑_{r ≠ 0} χ(r) gLagrange_i(y_r) gLagrange_j(y_r⁻¹)`!
  have hSparse : ∀ (u v : Fin (n + 1)),
      (∑ r ∈ Finset.univ.erase (0 : Fin (n + 1)),
        chiK E p (r.val : ℤ) *
          ((gLagrange p n ζ u).eval (yiNode p n ζ r) *
            (gLagrange p n ζ v).eval ((yiNode p n ζ r)⁻¹))) =
      if u = 0 then 0
      else -(-1 : E) ^ n * (p : E) * (DeltaVal p n ζ) ^ 2 * aiNode p n ζ u *
        (yiNode p n ζ u - 1) /
        (yiNode p n ζ u * (1 - yiNode p n ζ v * yiNode p n ζ u)) := by
    intro u v
    by_cases hu0 : u = 0
    · subst hu0
      simp only [↓reduceIte]
      refine Finset.sum_eq_zero fun r hr => ?_
      have hr0 : r ≠ 0 := Finset.ne_of_mem_erase hr
      rw [gLagrange_eval_yi]
      simp only [hr0, ↓reduceIte, zero_mul, mul_zero]
    · simp only [hu0, ↓reduceIte]
      have hu_mem : u ∈ Finset.univ.erase (0 : Fin (n + 1)) :=
        Finset.mem_erase.mpr ⟨hu0, Finset.mem_univ u⟩
      rw [← Finset.add_sum_erase _ _ hu_mem]
      have hrest : ∑ r ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase u,
          chiK E p (r.val : ℤ) *
            ((gLagrange p n ζ u).eval (yiNode p n ζ r) *
              (gLagrange p n ζ v).eval ((yiNode p n ζ r)⁻¹)) = 0 := by
        refine Finset.sum_eq_zero fun r hr => ?_
        have hru : r ≠ u := Finset.ne_of_mem_erase hr
        rw [gLagrange_eval_yi]
        simp only [hru, ↓reduceIte, zero_mul, mul_zero]
      rw [hrest, add_zero, gLagrange_eval_yi]
      simp only [↓reduceIte]
      rw [hgL_inv v hu0]
      have hyu0 := yiNode_ne_zero hpn hn hζ u
      have hgpu0 := gPoly_deriv_eval_ne_zero hpn hn hζ u
      have h1_sub : 1 - yiNode p n ζ v * yiNode p n ζ u ≠ 0 :=
        one_sub_yiNode_mul_ne_zero hpn hn hζ (fun ⟨_, hu⟩ => hu0 hu)
      have hchi_sq : (chiK E p (u.val : ℤ)) ^ 2 = 1 := by
        rw [sq]; exact chiK_sq_of_ne_zero_fin (E := E) hpn hu0
      field_simp [hyu0, hgpu0, h1_sub]
      ring_nf
      simp (config := { failIfUnchanged := false }) only [hchi_sq]
      ring
  have hsum_split :
      (∑ r ∈ Finset.univ.erase (0 : Fin (n + 1)),
        chiK E p (r.val : ℤ) *
          ((gLagrange p n ζ i).eval (yiNode p n ζ r) *
             (gLagrange p n ζ j).eval ((yiNode p n ζ r)⁻¹) +
           (-1 : E) ^ n * (gLagrange p n ζ i).eval ((yiNode p n ζ r)⁻¹) *
             (gLagrange p n ζ j).eval (yiNode p n ζ r))) =
      (∑ r ∈ Finset.univ.erase (0 : Fin (n + 1)),
        chiK E p (r.val : ℤ) *
          ((gLagrange p n ζ i).eval (yiNode p n ζ r) *
            (gLagrange p n ζ j).eval ((yiNode p n ζ r)⁻¹))) +
      (-1 : E) ^ n *
        (∑ r ∈ Finset.univ.erase (0 : Fin (n + 1)),
          chiK E p (r.val : ℤ) *
            ((gLagrange p n ζ j).eval (yiNode p n ζ r) *
              (gLagrange p n ζ i).eval ((yiNode p n ζ r)⁻¹))) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [hsum_split, hSparse i j, hSparse j i]
  by_cases hi0 : i = 0
  · subst hi0
    by_cases hj0 : j = 0
    · subst hj0; simp
    · simp only [hj0, true_and, ↓reduceIte, aiNode_zero, one_mul, yiNode_zero]
      unfold lambdaVal
      have h1_sub_j : 1 - aiNode p n ζ j ≠ 0 :=
        sub_ne_zero.mpr (Ne.symm (aiNode_ne_one hpn hn hζ hj0))
      have h1_add_j : 1 + aiNode p n ζ j ≠ 0 := by
        simpa using one_add_aiNode_mul_ne_zero hpn hn hζ 0 j
      have haj0 := aiNode_ne_zero hpn hn hζ j
      rw [← aiNode_sq hpn ζ j,
        show 1 - (aiNode p n ζ j) ^ 2 = (1 - aiNode p n ζ j) * (1 + aiNode p n ζ j) by ring]
      field_simp [haj0, h1_sub_j, h1_add_j]
      ring_nf
      rw [hτ2]
      ring_nf
  · by_cases hj0 : j = 0
    · subst hj0
      simp only [hi0, false_and, ↓reduceIte, aiNode_zero, mul_one, yiNode_zero, one_mul]
      unfold lambdaVal
      have h1_sub_i : 1 - aiNode p n ζ i ≠ 0 :=
        sub_ne_zero.mpr (Ne.symm (aiNode_ne_one hpn hn hζ hi0))
      have h1_add_i : 1 + aiNode p n ζ i ≠ 0 := by
        simpa using one_add_aiNode_mul_ne_zero hpn hn hζ 0 i
      have hai0 := aiNode_ne_zero hpn hn hζ i
      rw [← aiNode_sq hpn ζ i,
        show 1 - (aiNode p n ζ i) ^ 2 = (1 - aiNode p n ζ i) * (1 + aiNode p n ζ i) by ring]
      field_simp [hai0, h1_sub_i, h1_add_i]
      ring_nf
      rw [hτ2]
      ring
    · simp only [hi0, hj0, false_and, ↓reduceIte]
      unfold lambdaVal
      have h1_sub_a : 1 - aiNode p n ζ i * aiNode p n ζ j ≠ 0 :=
        one_sub_aiNode_mul_ne_zero hpn hn hζ (fun ⟨hi, _⟩ => hi0 hi)
      have h1_add_a : 1 + aiNode p n ζ i * aiNode p n ζ j ≠ 0 :=
        one_add_aiNode_mul_ne_zero hpn hn hζ i j
      have h1_sub_ba : 1 - aiNode p n ζ j * aiNode p n ζ i ≠ 0 := by
        rw [mul_comm]; exact h1_sub_a
      have h1_add_ba : 1 + aiNode p n ζ j * aiNode p n ζ i ≠ 0 := by
        rw [mul_comm]; exact h1_add_a
      have hai0 := aiNode_ne_zero hpn hn hζ i
      have haj0 := aiNode_ne_zero hpn hn hζ j
      rw [← aiNode_sq hpn ζ i, ← aiNode_sq hpn ζ j,
        show 1 - (aiNode p n ζ i) ^ 2 * (aiNode p n ζ j) ^ 2 =
          (1 - aiNode p n ζ i * aiNode p n ζ j) * (1 + aiNode p n ζ i * aiNode p n ζ j) by ring,
        show 1 - (aiNode p n ζ j) ^ 2 * (aiNode p n ζ i) ^ 2 =
          (1 - aiNode p n ζ j * aiNode p n ζ i) * (1 + aiNode p n ζ j * aiNode p n ζ i) by ring]
      field_simp [hai0, haj0, h1_sub_a, h1_add_a, h1_sub_ba, h1_add_ba]
      ring_nf
      rw [hτ2]
      ring_nf

/-- **Vsemirnov's Decomposition for `p ≡ 3 (mod 4)`** (`eq:Ep-factor-mod3`):
`(G D⁻¹ V⁻¹) E_p (G D⁻¹ V⁻¹)ᵀ = λ K`, and `E_p = λ V D G⁻¹ K G⁻¹ D V`. -/
theorem GDVInv_Ep_GDVInvT_mod3 {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    (hp_mod : p % 4 = 3) {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    GDVInvMat p n ζ * Ep E p n * (GDVInvMat p n ζ)ᵀ = lambdaVal p n ζ • KMat p n ζ := by
  have hn_odd : ∃ m : ℕ, n = 2 * m + 1 := ⟨n / 2, by omega⟩
  have hεm1 : (-1 : E) ^ n = -1 := by
    rcases hn_odd with ⟨m, rfl⟩
    rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
  ext i j
  rw [GDVInv_Ep_GDVInvT_entry hpn hn hζ i j, hεm1]
  simp only [KMat, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  by_cases hi0 : i = 0
  · subst hi0
    by_cases hj0 : j = 0
    · subst hj0; simp
    · have h0j : (0 : Fin (n + 1)) ≠ j := Ne.symm hj0
      simp only [hj0, h0j, and_false, ↓reduceIte, aiNode_zero, one_mul]
      have hsub : 1 - aiNode p n ζ j ≠ 0 := sub_ne_zero.mpr (Ne.symm (aiNode_ne_one hpn hn hζ hj0))
      rw [← mul_div_assoc, eq_div_iff hsub]
      ring
  · by_cases hj0 : j = 0
    · subst hj0
      simp only [hi0, false_and, ↓reduceIte, aiNode_zero, mul_one]
      have hsub : 1 - aiNode p n ζ i ≠ 0 := sub_ne_zero.mpr (Ne.symm (aiNode_ne_one hpn hn hζ hi0))
      rw [div_self hsub, mul_one]
    · simp only [hi0, hj0, false_and, ↓reduceIte]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, mul_zero]
        have hnum : aiNode p n ζ i * ((aiNode p n ζ i) ^ 2 - 1) +
            (-1 : E) * aiNode p n ζ i * ((aiNode p n ζ i) ^ 2 - 1) = 0 := by ring
        rw [hnum, mul_zero, zero_div]
      · simp only [hij, ↓reduceIte]
        have h1_sub : 1 - aiNode p n ζ i * aiNode p n ζ j ≠ 0 :=
          one_sub_aiNode_mul_ne_zero hpn hn hζ (fun ⟨hi, _⟩ => hi0 hi)
        have h1_add : 1 + aiNode p n ζ i * aiNode p n ζ j ≠ 0 :=
          one_add_aiNode_mul_ne_zero hpn hn hζ i j
        have h1_sq : 1 - (aiNode p n ζ i) ^ 2 * (aiNode p n ζ j) ^ 2 ≠ 0 := by
          rw [show 1 - (aiNode p n ζ i) ^ 2 * (aiNode p n ζ j) ^ 2 =
            (1 - aiNode p n ζ i * aiNode p n ζ j) * (1 + aiNode p n ζ i * aiNode p n ζ j) by ring]
          exact mul_ne_zero h1_sub h1_add
        rw [← mul_div_assoc, div_eq_div_iff h1_sq h1_sub]
        ring

/-- **Vsemirnov's Decomposition for `p ≡ 1 (mod 4)`** (`eq:Ep-factor-mod1`):
`(G D⁻¹ V⁻¹) E_p (G D⁻¹ V⁻¹)ᵀ = λ K_+`, and `E_p = λ V D G⁻¹ K_+ G⁻¹ D V`. -/
theorem GDVInv_Ep_GDVInvT_mod1 {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    (hp_mod : p % 4 = 1) {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    GDVInvMat p n ζ * Ep E p n * (GDVInvMat p n ζ)ᵀ = lambdaVal p n ζ • KPlusMat p n ζ := by
  have hn_even : ∃ m : ℕ, n = 2 * m := ⟨n / 2, by omega⟩
  have hε1 : (-1 : E) ^ n = 1 := by
    rcases hn_even with ⟨m, rfl⟩
    rw [pow_mul, neg_one_sq, one_pow]
  ext i j
  rw [GDVInv_Ep_GDVInvT_entry hpn hn hζ i j, hε1]
  simp only [KPlusMat, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  by_cases hi0 : i = 0
  · subst hi0
    by_cases hj0 : j = 0
    · subst hj0; simp
    · simp only [hj0, and_false, ↓reduceIte, aiNode_zero, one_mul]
      have hadd : 1 + aiNode p n ζ j ≠ 0 := by
        simpa using one_add_aiNode_mul_ne_zero hpn hn hζ 0 j
      rw [div_self hadd, mul_one]
  · by_cases hj0 : j = 0
    · subst hj0
      simp only [hi0, false_and, ↓reduceIte, aiNode_zero, mul_one]
      have hadd : 1 + aiNode p n ζ i ≠ 0 := by
        simpa [mul_one] using one_add_aiNode_mul_ne_zero hpn hn hζ i 0
      have hadd' : aiNode p n ζ i + 1 = 1 + aiNode p n ζ i := add_comm _ _
      rw [hadd', div_self hadd, mul_one]
    · simp only [hi0, hj0, false_and, ↓reduceIte]
      have h1_sub : 1 - aiNode p n ζ i * aiNode p n ζ j ≠ 0 :=
        one_sub_aiNode_mul_ne_zero hpn hn hζ (fun ⟨hi, _⟩ => hi0 hi)
      have h1_add : 1 + aiNode p n ζ i * aiNode p n ζ j ≠ 0 :=
        one_add_aiNode_mul_ne_zero hpn hn hζ i j
      have h1_sq : 1 - (aiNode p n ζ i) ^ 2 * (aiNode p n ζ j) ^ 2 ≠ 0 := by
        rw [show 1 - (aiNode p n ζ i) ^ 2 * (aiNode p n ζ j) ^ 2 =
          (1 - aiNode p n ζ i * aiNode p n ζ j) * (1 + aiNode p n ζ i * aiNode p n ζ j) by ring]
        exact mul_ne_zero h1_sub h1_add
      rw [← mul_div_assoc, div_eq_div_iff h1_sq h1_add]
      ring

/-- Inverting Vsemirnov's factorization: given `KInv * 𝒦 = 1`, the matrix
`EpInv := λ⁻¹ • (GDVInvMat)ᵀ * KInv * GDVInvMat` satisfies `EpInv * Ep = 1`. -/
lemma Ep_left_inv_of_kernel_inv {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p)
    (𝒦 KInv : Matrix (Fin (n + 1)) (Fin (n + 1)) E)
    (hfac : GDVInvMat p n ζ * Ep E p n * (GDVInvMat p n ζ)ᵀ = lambdaVal p n ζ • 𝒦)
    (hK_inv : KInv * 𝒦 = 1) :
    ((lambdaVal p n ζ)⁻¹ • ((GDVInvMat p n ζ)ᵀ * KInv * GDVInvMat p n ζ)) * Ep E p n = 1 := by
  have hGDV_right : GDVInvMat p n ζ * (VMat p n ζ * DMat p n ζ * GInvMat p n ζ) = 1 :=
    mul_eq_one_comm.mp (VDGInv_mul_GDVInv hpn hn hζ)
  have hGDVT_right :
      (GDVInvMat p n ζ)ᵀ * (GInvMat p n ζ * DMat p n ζ * VMat p n ζ) = 1 := by
    have ht := congrArg Matrix.transpose (VDGInv_mul_GDVInv hpn hn hζ)
    rw [Matrix.transpose_mul, Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_mul,
      VMat_transpose] at ht
    unfold DMat GInvMat at ht ⊢
    rw [Matrix.diagonal_transpose, Matrix.diagonal_transpose] at ht
    simp only [Matrix.mul_assoc] at ht ⊢
    exact ht
  have hEp_eq : Ep E p n =
      lambdaVal p n ζ •
        ((VMat p n ζ * DMat p n ζ * GInvMat p n ζ) * 𝒦 *
          (GInvMat p n ζ * DMat p n ζ * VMat p n ζ)) := by
    calc
      Ep E p n = (VMat p n ζ * DMat p n ζ * GInvMat p n ζ) *
          (GDVInvMat p n ζ * Ep E p n * (GDVInvMat p n ζ)ᵀ) *
          (GInvMat p n ζ * DMat p n ζ * VMat p n ζ) := by
        calc
          Ep E p n = ((VMat p n ζ * DMat p n ζ * GInvMat p n ζ) * GDVInvMat p n ζ) *
              Ep E p n *
              ((GDVInvMat p n ζ)ᵀ * (GInvMat p n ζ * DMat p n ζ * VMat p n ζ)) := by
            rw [VDGInv_mul_GDVInv hpn hn hζ, hGDVT_right, Matrix.one_mul, Matrix.mul_one]
          _ = _ := by simp only [Matrix.mul_assoc]
      _ = lambdaVal p n ζ •
          ((VMat p n ζ * DMat p n ζ * GInvMat p n ζ) * 𝒦 *
            (GInvMat p n ζ * DMat p n ζ * VMat p n ζ)) := by
        rw [hfac, Matrix.mul_smul, Matrix.smul_mul]
  rw [hEp_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    inv_mul_cancel₀ (lambdaVal_ne_zero hpn hn hζ), one_smul]
  calc
    ((GDVInvMat p n ζ)ᵀ * KInv * GDVInvMat p n ζ) *
        ((VMat p n ζ * DMat p n ζ * GInvMat p n ζ) * 𝒦 *
          (GInvMat p n ζ * DMat p n ζ * VMat p n ζ))
        = (GDVInvMat p n ζ)ᵀ * KInv *
            (GDVInvMat p n ζ * (VMat p n ζ * DMat p n ζ * GInvMat p n ζ)) *
            𝒦 * (GInvMat p n ζ * DMat p n ζ * VMat p n ζ) := by
          simp only [Matrix.mul_assoc]
    _ = (GDVInvMat p n ζ)ᵀ * (KInv * 𝒦) *
          (GInvMat p n ζ * DMat p n ζ * VMat p n ζ) := by
          rw [hGDV_right, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = 1 := by
          rw [hK_inv, Matrix.mul_one, hGDVT_right]

/-! ### Lemma 4.2: Unified Shifted-Vector Decomposition of `E_p⁻¹ u_+` -/

/-- Vectors `h = G⁻¹ D (y_s⁻¹)` and `c = V⁻¹ (y_s⁻¹)` and scalar `μ = 1/g(0) = -(-1)^n Δ⁻²`
from **Lemma 4.2**. -/
def hVec (p n : ℕ) [Fact p.Prime] (ζ : E) : Fin (n + 1) → E :=
  fun s => (aiNode p n ζ s * yiNode p n ζ s *
    (derivative (gPoly p n ζ)).eval (yiNode p n ζ s))⁻¹

def cVec (_p n : ℕ) (ζ : E) : Fin (n + 1) → E :=
  VInvMat _p n ζ *ᵥ fun s => (yiNode _p n ζ s)⁻¹

def muVal (p n : ℕ) [Fact p.Prime] (ζ : E) : E :=
  -(-1 : E) ^ n * ((DeltaVal p n ζ) ^ 2)⁻¹

lemma muVal_eq_inv_gPoly_zero {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    muVal p n ζ = ((gPoly p n ζ).eval 0)⁻¹ := by
  rw [gPoly_eval_zero hpn ζ]
  unfold muVal
  have hε_2n : (-1 : E) ^ (2 * n) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
  have hε_n2 : (-1 : E) ^ (n * 2) = 1 := by rw [mul_comm, hε_2n]
  have hΔ1 := DeltaVal_ne_zero hpn hn hζ
  apply eq_inv_of_mul_eq_one_left
  field_simp [hΔ1]
  ring_nf
  rw [hε_n2]

lemma GDVInv_mulVec_cVec {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    (GDVInvMat p n ζ)ᵀ *ᵥ hVec p n ζ = cVec p n ζ := by
  rw [GDVInvMat_transpose hpn hn hζ]
  unfold cVec
  have hDG : (DInvMat p n ζ * GMat p n ζ) *ᵥ hVec p n ζ = fun s => (yiNode p n ζ s)⁻¹ := by
    ext s
    unfold DInvMat GMat hVec
    rw [Matrix.diagonal_mul_diagonal, Matrix.mulVec_diagonal]
    have has0 := aiNode_ne_zero hpn hn hζ s
    have hys0 := yiNode_ne_zero hpn hn hζ s
    have hgs0 := gPoly_deriv_eval_ne_zero hpn hn hζ s
    field_simp [has0, hys0, hgs0]
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hDG]

/-- Polynomial `C(Y) = (1 - g(Y)/g(0)) / Y` of degree `n` whose coefficient vector is `cVec`. -/
lemma cVec_props {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    dotProduct (oneVec E n) (cVec p n ζ) = 1 ∧
    cVec p n ζ 0 = SBarVal p n ζ ∧
    cVec p n ζ (Fin.last n) = -muVal p n ζ ∧
    (∀ x : E, (∑ j : Fin (n + 1), x ^ (j.val + 1) * cVec p n ζ j) =
      1 - (gPoly p n ζ).eval x / (gPoly p n ζ).eval 0) := by
  have hg0_ne : (gPoly p n ζ).eval 0 ≠ 0 := by
    rw [gPoly_eval_zero hpn ζ]
    exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero n (by norm_num)))
      (pow_ne_zero 2 (DeltaVal_ne_zero hpn hn hζ))
  let A : E[X] := 1 - C (((gPoly p n ζ).eval 0)⁻¹) * gPoly p n ζ
  have hA_def : A = 1 - C (((gPoly p n ζ).eval 0)⁻¹) * gPoly p n ζ := rfl
  have hA0 : A.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hA_def]
    simp [inv_mul_cancel₀ hg0_ne]
  have hA_deg : A.natDegree ≤ n + 1 := by
    rw [hA_def]
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) ?_)
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    unfold gPoly
    rw [prod_X_sub_C_natDegree, Finset.card_fin]
  rcases exists_div_X_pow (A := A) (k := 1) (d := n)
    (fun i hi => by have hi0 : i = 0 := (by omega); rw [hi0]; exact hA0) hA_deg with
    ⟨CPoly, hA_eq, hC_deg, hC_top⟩
  rw [pow_one] at hA_eq
  have hV_C : VMat p n ζ *ᵥ (fun j : Fin (n + 1) => CPoly.coeff j.val) =
      fun s => (yiNode p n ζ s)⁻¹ := by
    ext s
    have hev : CPoly.eval (yiNode p n ζ s) =
        (VMat p n ζ *ᵥ fun j : Fin (n + 1) => CPoly.coeff j.val) s := by
      simp only [VMat, mulVec, dotProduct, Matrix.of_apply]
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hC_deg), ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [← hev]
    have hmul := congrArg (Polynomial.eval (yiNode p n ζ s)) hA_eq
    rw [hA_def, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      gPoly_eval_yi, mul_zero, sub_zero, Polynomial.eval_mul, Polynomial.eval_X] at hmul
    exact eq_inv_of_mul_eq_one_right hmul.symm
  have hc_eq : cVec p n ζ = fun j : Fin (n + 1) => CPoly.coeff j.val := by
    unfold cVec
    rw [← hV_C, Matrix.mulVec_mulVec, VInvMat_mul_VMat hpn hn hζ, Matrix.one_mulVec]
  have hxC : ∀ x : E,
      (∑ j : Fin (n + 1), x ^ (j.val + 1) * cVec p n ζ j) =
        1 - (gPoly p n ζ).eval x / (gPoly p n ζ).eval 0 := by
    intro x
    rw [hc_eq]
    have hevC : CPoly.eval x = ∑ j : Fin (n + 1), CPoly.coeff j.val * x ^ j.val := by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hC_deg), ← Fin.sum_univ_eq_sum_range]
    have hsum_x : (∑ j : Fin (n + 1), x ^ (j.val + 1) * CPoly.coeff j.val) = x * CPoly.eval x := by
      rw [hevC, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [pow_succ]; ring
    rw [hsum_x]
    have hmul := congrArg (Polynomial.eval x) hA_eq
    rw [hA_def, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval_X] at hmul
    rw [← hmul, div_eq_inv_mul]
  refine ⟨?_, ?_, ?_, hxC⟩
  · have h1 := hxC 1
    have hg1 : (gPoly p n ζ).eval 1 = 0 := by
      rw [← yiNode_zero p n ζ]; exact gPoly_eval_yi p n ζ 0
    rw [hg1, zero_div, sub_zero] at h1
    simpa [oneVec, dotProduct] using h1
  · rw [hc_eq]
    dsimp only
    have hc1A : A.coeff 1 = CPoly.coeff 0 := by
      rw [hA_eq, mul_comm X CPoly, show (1 : ℕ) = 0 + 1 from rfl, Polynomial.coeff_mul_X]
    rw [Fin.val_zero, ← hc1A, hA_def, Polynomial.coeff_sub, Polynomial.coeff_one]
    simp only [one_ne_zero, ↓reduceIte, zero_sub, Polynomial.coeff_C_mul]
    have hg_c1 : (gPoly p n ζ).coeff 1 = -((gPoly p n ζ).eval 0) * SBarVal p n ζ := by
      rw [gPoly_eval_zero hpn ζ]
      unfold gPoly
      have hc := prod_X_sub_C_coeff_one (Finset.univ : Finset (Fin (n + 1))) (yiNode p n ζ)
        (fun s _ => yiNode_ne_zero hpn hn hζ s)
      rw [Finset.card_fin, pow_succ, ← DeltaVal_sq hpn ζ] at hc
      rw [hc]; unfold SBarVal; ring
    rw [hg_c1]
    field_simp [hg0_ne]
  · rw [hc_eq]
    dsimp only
    rw [Fin.val_last, hC_top, hA_def, Polynomial.coeff_sub, Polynomial.coeff_one]
    have hnp1_ne : n + 1 ≠ 0 := by omega
    simp only [hnp1_ne, ↓reduceIte, zero_sub, Polynomial.coeff_C_mul]
    have hg_top : (gPoly p n ζ).coeff (n + 1) = 1 := by
      unfold gPoly
      have hc := prod_X_sub_C_coeff_card (Finset.univ : Finset (Fin (n + 1))) (yiNode p n ζ)
      simpa using hc
    rw [hg_top, mul_one, muVal_eq_inv_gPoly_zero hpn hn hζ]

/-- Lagrange interpolation of `1` over the `n + 1` nodes `y_0, ..., y_n`:
`∑_{r=0}^n g(x) / (g'(y_r) (x - y_r)) = 1` for every `x` disjoint from `{y_0, ..., y_n}`. -/
lemma sum_gPoly_div_deriv_sub_eq_one {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) (x : E) (hx : ∀ r : Fin (n + 1), x ≠ yiNode p n ζ r) :
    ∑ r : Fin (n + 1),
      (gPoly p n ζ).eval x /
        ((derivative (gPoly p n ζ)).eval (yiNode p n ζ r) * (x - yiNode p n ζ r)) = 1 := by
  have hterm : ∀ r : Fin (n + 1),
      (gPoly p n ζ).eval x /
        ((derivative (gPoly p n ζ)).eval (yiNode p n ζ r) * (x - yiNode p n ζ r)) =
      (VInvMat p n ζ *ᵥ fun j : Fin (n + 1) => x ^ j.val) r := by
    intro r
    unfold VInvMat DMat
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, DInvVInvMat_mulVec_pow]
    have hmul := congrArg (Polynomial.eval x) (X_sub_yi_mul_gLagrange p n ζ r)
    rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hmul
    have hsub : x - yiNode p n ζ r ≠ 0 := sub_ne_zero.mpr (hx r)
    have hgp0 := gPoly_deriv_eval_ne_zero hpn hn hζ r
    rw [← hmul]
    field_simp [hsub, hgp0]
  simp_rw [hterm]
  have hV_e0 : VMat p n ζ *ᵥ Pi.single 0 1 = oneVec E n := by
    ext i
    rw [mulVec_single_one_apply]
    simp [VMat, oneVec]
  have hVInv_1 : VInvMat p n ζ *ᵥ oneVec E n = Pi.single 0 1 := by
    rw [← hV_e0, Matrix.mulVec_mulVec, VInvMat_mul_VMat hpn hn hζ, Matrix.one_mulVec]
  calc
    ∑ r : Fin (n + 1), (VInvMat p n ζ *ᵥ fun j : Fin (n + 1) => x ^ j.val) r
        = dotProduct (oneVec E n) (VInvMat p n ζ *ᵥ fun j : Fin (n + 1) => x ^ j.val) := by
          simp [dotProduct, oneVec]
    _ = dotProduct ((VInvMat p n ζ)ᵀ *ᵥ oneVec E n) (fun j : Fin (n + 1) => x ^ j.val) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    _ = (x : E) ^ (0 : ℕ) := by
          rw [VInvMat_transpose hpn hn hζ, hVInv_1, single_one_dotProduct]; rfl
    _ = 1 := pow_zero x

/-- **Lemma 4.2** (`eq:GDV-uplus-unified`): unified shifted-vector decomposition of
`G D⁻¹ V⁻¹ u_+` for both `p ≡ 3 (mod 4)` (`𝒦 = K`) and `p ≡ 1 (mod 4)` (`𝒦 = K_+`). -/
theorem GDVInv_mulVec_uPlus_mod3 {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    (hp_mod : p % 4 = 3) {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    GDVInvMat p n ζ *ᵥ uPlusVec E p n =
      lambdaVal p n ζ •
        (KMat p n ζ *ᵥ hVec p n ζ + muVal p n ζ • (oneVec E n - vPowVec p n ζ 2)) := by
  have hn_odd : ∃ m : ℕ, n = 2 * m + 1 := ⟨n / 2, by omega⟩
  have hεm1 : (-1 : E) ^ n = -1 := by
    rcases hn_odd with ⟨m, rfl⟩
    rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
  have hτ0 := gaussTau_ne_zero hpn hζ
  have hτ2 : (gaussTau p ζ) ^ 2 = -(p : E) := by
    have h := gaussTau_sq hpn hζ; rw [hεm1, neg_one_mul] at h; exact h
  have hc2_sq := chiK_two_sq E p (by omega : 2 < p)
  ext i
  apply mul_left_cancel₀ hτ0
  -- Compute `τ_p * (GDVInvMat *ᵥ uPlusVec) i`
  have hlhs : gaussTau p ζ * (GDVInvMat p n ζ *ᵥ uPlusVec E p n) i =
      aiNode p n ζ i * chiK E p 2 *
        ∑ r ∈ Finset.univ.erase (0 : Fin (n + 1)),
          chiK E p (r.val : ℤ) *
            (yiNode p n ζ r * (gLagrange p n ζ i).eval (yiNode p n ζ r) -
             (yiNode p n ζ r)⁻¹ * (gLagrange p n ζ i).eval ((yiNode p n ζ r)⁻¹)) := by
    unfold GDVInvMat GMat
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
    simp only [DInvVInvMat, uPlusVec, mulVec, dotProduct, Matrix.of_apply]
    rw [← mul_assoc, mul_comm (gaussTau p ζ), mul_assoc, Finset.mul_sum]
    have hterm_j : ∀ j : Fin (n + 1),
        gaussTau p ζ * ((gLagrange p n ζ i).coeff j.val * chiK E p ((j.val : ℤ) + 1)) =
          (gLagrange p n ζ i).coeff j.val *
            (chiK E p 2 * ∑ r ∈ Finset.univ.erase (0 : Fin (n + 1)),
              chiK E p (r.val : ℤ) *
                ((yiNode p n ζ r) ^ ((j.val : ℤ) + 1) -
                 (yiNode p n ζ r) ^ (-((j.val : ℤ) + 1)))) := fun j => by
      have hg := gaussTau_mul_chiK_eq_yiNode_sum (E := E) hpn hn hζ ((j.val : ℤ) + 1)
      rw [hεm1] at hg
      calc
        gaussTau p ζ * ((gLagrange p n ζ i).coeff j.val * chiK E p ((j.val : ℤ) + 1))
            = (gLagrange p n ζ i).coeff j.val * (gaussTau p ζ * chiK E p ((j.val : ℤ) + 1)) := by
              ring
        _ = _ := by
              rw [hg]
              congr 2
              refine Finset.sum_congr rfl fun r _ => by ring
    calc
      aiNode p n ζ i * ∑ j : Fin (n + 1),
          gaussTau p ζ * ((gLagrange p n ζ i).coeff j.val * chiK E p ((j.val : ℤ) + 1))
          = aiNode p n ζ i * ∑ j : Fin (n + 1), ∑ r ∈ Finset.univ.erase (0 : Fin (n + 1)),
              chiK E p 2 * (chiK E p (r.val : ℤ) *
                ((gLagrange p n ζ i).coeff j.val *
                  ((yiNode p n ζ r) ^ ((j.val : ℤ) + 1) -
                   (yiNode p n ζ r) ^ (-((j.val : ℤ) + 1))))) := by
            congr 1
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hterm_j j, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => by ring
      _ = aiNode p n ζ i * (chiK E p 2 * ∑ r ∈ Finset.univ.erase (0 : Fin (n + 1)),
            chiK E p (r.val : ℤ) * ∑ j : Fin (n + 1),
              (gLagrange p n ζ i).coeff j.val *
                ((yiNode p n ζ r) ^ ((j.val : ℤ) + 1) -
                 (yiNode p n ζ r) ^ (-((j.val : ℤ) + 1)))) := by
            congr 1
            rw [Finset.sum_comm]
            simp_rw [← Finset.mul_sum]
      _ = _ := by
            rw [← mul_assoc (aiNode p n ζ i)]
            congr 1
            refine Finset.sum_congr rfl fun r _ => ?_
            congr 1
            have hyr0 := yiNode_ne_zero hpn hn hζ r
            have hpow_j : ∀ j : Fin (n + 1),
                (gLagrange p n ζ i).coeff j.val *
                  ((yiNode p n ζ r) ^ ((j.val : ℤ) + 1) -
                   (yiNode p n ζ r) ^ (-((j.val : ℤ) + 1))) =
                yiNode p n ζ r *
                    ((gLagrange p n ζ i).coeff j.val * (yiNode p n ζ r) ^ j.val) -
                  (yiNode p n ζ r)⁻¹ *
                    ((gLagrange p n ζ i).coeff j.val * ((yiNode p n ζ r)⁻¹) ^ j.val) := by
              intro j
              have hp1 : (yiNode p n ζ r) ^ ((j.val : ℤ) + 1) =
                  yiNode p n ζ r * (yiNode p n ζ r) ^ j.val := by
                rw [add_comm, zpow_add₀ hyr0, zpow_one, zpow_natCast]
              have hp2 : (yiNode p n ζ r) ^ (-((j.val : ℤ) + 1)) =
                  (yiNode p n ζ r)⁻¹ * ((yiNode p n ζ r)⁻¹) ^ j.val := by
                rw [neg_add, add_comm, zpow_add₀ hyr0, zpow_neg_one, zpow_neg, zpow_natCast,
                  inv_pow]
              rw [hp1, hp2]; ring
            simp_rw [hpow_j, Finset.sum_sub_distrib, ← Finset.mul_sum]
            have hev1 := DInvVInvMat_mulVec_pow p n ζ (yiNode p n ζ r) i
            have hev2 := DInvVInvMat_mulVec_pow p n ζ ((yiNode p n ζ r)⁻¹) i
            simp only [DInvVInvMat, mulVec, dotProduct, Matrix.of_apply] at hev1 hev2
            rw [hev1, hev2]
  rw [hlhs]
  by_cases hi0 : i = 0
  · -- At `i = 0`, both sides are `- τ_p * λ * (∑_{r=1}^n h_r)`!
    subst hi0
    have hlhs0 :
        aiNode p n ζ 0 * chiK E p 2 *
          (∑ r ∈ Finset.univ.erase (0 : Fin (n + 1)),
            chiK E p (r.val : ℤ) *
              (yiNode p n ζ r * (gLagrange p n ζ 0).eval (yiNode p n ζ r) -
               (yiNode p n ζ r)⁻¹ * (gLagrange p n ζ 0).eval ((yiNode p n ζ r)⁻¹))) =
        gaussTau p ζ * (lambdaVal p n ζ * (KMat p n ζ *ᵥ hVec p n ζ) 0) := by
      rw [aiNode_zero, one_mul]
      unfold KMat
      simp only [mulVec, dotProduct, Matrix.of_apply]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 1)))]
      simp only [↓reduceIte, zero_mul, zero_add]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr0 : r ≠ 0 := Finset.ne_of_mem_erase hr
      have h0r : (0 : Fin (n + 1)) ≠ r := Ne.symm hr0
      rw [gLagrange_eval_yi]
      simp only [hr0, h0r, ↓reduceIte, mul_zero, zero_sub, aiNode_zero, one_mul]
      have hmul0 := congrArg (Polynomial.eval ((yiNode p n ζ r)⁻¹)) (X_sub_yi_mul_gLagrange p n ζ 0)
      rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        yiNode_zero, gPoly_eval_yiNode_inv hpn hn hζ hr0, hεm1] at hmul0
      have hsub_inv : (yiNode p n ζ r)⁻¹ - 1 ≠ 0 :=
        sub_ne_zero.mpr (fun h => yiNode_ne_one hpn hn hζ hr0 (inv_eq_one.mp h))
      have h1_sub_a : 1 - aiNode p n ζ r ≠ 0 :=
        sub_ne_zero.mpr (Ne.symm (aiNode_ne_one hpn hn hζ hr0))
      have h1_add_a : 1 + aiNode p n ζ r ≠ 0 := by
        simpa using one_add_aiNode_mul_ne_zero hpn hn hζ 0 r
      have har0 := aiNode_ne_zero hpn hn hζ r
      have hgpr0 := gPoly_deriv_eval_ne_zero hpn hn hζ r
      have hchi_sq : (chiK E p (r.val : ℤ)) ^ 2 = 1 := by
        rw [sq]; exact chiK_sq_of_ne_zero_fin (E := E) hpn hr0
      rw [mul_comm, ← eq_div_iff hsub_inv] at hmul0
      rw [hmul0]
      unfold lambdaVal hVec
      rw [← aiNode_sq hpn ζ r] at hsub_inv ⊢
      have hsub_inv' : ((aiNode p n ζ r) ^ 2)⁻¹ - 1 =
          -(aiNode p n ζ r - 1) * (1 + aiNode p n ζ r) / (aiNode p n ζ r) ^ 2 := by
        field_simp [har0]; ring
      rw [hsub_inv']
      have har_m1 : aiNode p n ζ r - 1 ≠ 0 := sub_ne_zero.mpr (aiNode_ne_one hpn hn hζ hr0)
      field_simp [h1_sub_a, h1_add_a, har_m1, har0, hgpr0]
      ring_nf
      simp (config := { failIfUnchanged := false }) only [hτ2, hchi_sq]
      ring
    rw [hlhs0]
    simp [oneVec, vPowVec]
  · -- At `1 ≤ i ≤ n`: use Lagrange partial fractions of `1 / g(Y)` at `Y = 0` and `Y = y_i⁻¹`!
    have hi_mem : i ∈ Finset.univ.erase (0 : Fin (n + 1)) :=
      Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩
    have hPart1 :
        (∑ r ∈ Finset.univ.erase (0 : Fin (n + 1)),
          chiK E p (r.val : ℤ) * (yiNode p n ζ r * (gLagrange p n ζ i).eval (yiNode p n ζ r))) =
        chiK E p (i.val : ℤ) * yiNode p n ζ i *
          (derivative (gPoly p n ζ)).eval (yiNode p n ζ i) := by
      rw [← Finset.add_sum_erase _ _ hi_mem]
      have hrest : ∑ r ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase i,
          chiK E p (r.val : ℤ) *
            (yiNode p n ζ r * (gLagrange p n ζ i).eval (yiNode p n ζ r)) = 0 := by
        refine Finset.sum_eq_zero fun r hr => ?_
        have hri : r ≠ i := Finset.ne_of_mem_erase hr
        rw [gLagrange_eval_yi]
        simp only [hri, ↓reduceIte, mul_zero]
      rw [hrest, add_zero, gLagrange_eval_yi]
      simp only [↓reduceIte, mul_assoc]
    have hPart2_term : ∀ r ∈ Finset.univ.erase (0 : Fin (n + 1)),
        aiNode p n ζ i * chiK E p 2 *
          (chiK E p (r.val : ℤ) *
            (-((yiNode p n ζ r)⁻¹ * (gLagrange p n ζ i).eval ((yiNode p n ζ r)⁻¹)))) =
        gaussTau p ζ * lambdaVal p n ζ *
          ((if i = r then 0
            else (aiNode p n ζ r - aiNode p n ζ i) / (1 - aiNode p n ζ i * aiNode p n ζ r)) *
            hVec p n ζ r -
           (1 - yiNode p n ζ i) /
             (yiNode p n ζ r * (derivative (gPoly p n ζ)).eval (yiNode p n ζ r) *
               (1 - yiNode p n ζ i * yiNode p n ζ r))) := by
      intro r hr
      have hr0 : r ≠ 0 := Finset.ne_of_mem_erase hr
      have hmul_i := congrArg (Polynomial.eval ((yiNode p n ζ r)⁻¹)) (X_sub_yi_mul_gLagrange p n ζ i)
      rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        gPoly_eval_yiNode_inv hpn hn hζ hr0, hεm1] at hmul_i
      have hsub_inv : (yiNode p n ζ r)⁻¹ - yiNode p n ζ i ≠ 0 :=
        sub_ne_zero.mpr (yiNode_inv_ne_yiNode hpn hn hζ hr0 i)
      rw [mul_comm, ← eq_div_iff hsub_inv] at hmul_i
      rw [hmul_i]
      have har0 := aiNode_ne_zero hpn hn hζ r
      have hgpr0 := gPoly_deriv_eval_ne_zero hpn hn hζ r
      have h1_sub_a : 1 - aiNode p n ζ i * aiNode p n ζ r ≠ 0 :=
        one_sub_aiNode_mul_ne_zero hpn hn hζ (fun ⟨hi, _⟩ => hi0 hi)
      have h1_add_a : 1 + aiNode p n ζ i * aiNode p n ζ r ≠ 0 :=
        one_add_aiNode_mul_ne_zero hpn hn hζ i r
      have hchi_sq : (chiK E p (r.val : ℤ)) ^ 2 = 1 := by
        rw [sq]; exact chiK_sq_of_ne_zero_fin (E := E) hpn hr0
      unfold lambdaVal hVec
      by_cases hir : i = r
      · subst hir
        simp only [↓reduceIte, zero_mul, zero_sub]
        rw [← aiNode_sq hpn ζ i]
        have hai0 := aiNode_ne_zero hpn hn hζ i
        have hgpi0 := gPoly_deriv_eval_ne_zero hpn hn hζ i
        have hfac_ii : 1 - (aiNode p n ζ i) ^ 2 * (aiNode p n ζ i) ^ 2 =
            (1 - aiNode p n ζ i * aiNode p n ζ i) * (1 + aiNode p n ζ i * aiNode p n ζ i) := by
          ring
        have hsub_ii : ((aiNode p n ζ i) ^ 2)⁻¹ - (aiNode p n ζ i) ^ 2 =
            (1 - aiNode p n ζ i * aiNode p n ζ i) * (1 + aiNode p n ζ i * aiNode p n ζ i) /
              (aiNode p n ζ i) ^ 2 := by
          field_simp [hai0]; ring
        rw [hfac_ii, hsub_ii]
        field_simp [h1_sub_a, h1_add_a, hai0, hgpi0]
        ring_nf
        simp (config := { failIfUnchanged := false }) only [hτ2, hchi_sq]
        ring
      · simp only [hir, ↓reduceIte]
        rw [← aiNode_sq hpn ζ i, ← aiNode_sq hpn ζ r]
        have hfac_ir : 1 - (aiNode p n ζ i) ^ 2 * (aiNode p n ζ r) ^ 2 =
            (1 - aiNode p n ζ i * aiNode p n ζ r) * (1 + aiNode p n ζ i * aiNode p n ζ r) := by
          ring
        have hsub_ir : ((aiNode p n ζ r) ^ 2)⁻¹ - (aiNode p n ζ i) ^ 2 =
            (1 - aiNode p n ζ i * aiNode p n ζ r) * (1 + aiNode p n ζ i * aiNode p n ζ r) /
              (aiNode p n ζ r) ^ 2 := by
          field_simp [har0]; ring
        rw [hfac_ir, hsub_ir]
        field_simp [h1_sub_a, h1_add_a, har0, hgpr0]
        ring_nf
        simp (config := { failIfUnchanged := false }) only [hτ2, hchi_sq]
        ring
    -- Split the sum over `r ∈ erase 0` into `hPart1` and `hPart2_term`
    have hsplit_main :
        aiNode p n ζ i * chiK E p 2 *
          (∑ r ∈ Finset.univ.erase (0 : Fin (n + 1)),
            chiK E p (r.val : ℤ) *
              (yiNode p n ζ r * (gLagrange p n ζ i).eval (yiNode p n ζ r) -
               (yiNode p n ζ r)⁻¹ * (gLagrange p n ζ i).eval ((yiNode p n ζ r)⁻¹))) =
        aiNode p n ζ i * chiK E p 2 *
          (chiK E p (i.val : ℤ) * yiNode p n ζ i *
            (derivative (gPoly p n ζ)).eval (yiNode p n ζ i)) +
        gaussTau p ζ * lambdaVal p n ζ *
          ((KMat p n ζ *ᵥ hVec p n ζ) i -
            ∑ r : Fin (n + 1),
              (1 - yiNode p n ζ i) /
                (yiNode p n ζ r * (derivative (gPoly p n ζ)).eval (yiNode p n ζ r) *
                  (1 - yiNode p n ζ i * yiNode p n ζ r))) := by
      have h1 :
          (∑ r ∈ Finset.univ.erase (0 : Fin (n + 1)),
            chiK E p (r.val : ℤ) *
              (yiNode p n ζ r * (gLagrange p n ζ i).eval (yiNode p n ζ r) -
               (yiNode p n ζ r)⁻¹ * (gLagrange p n ζ i).eval ((yiNode p n ζ r)⁻¹))) =
          (∑ r ∈ Finset.univ.erase (0 : Fin (n + 1)),
            chiK E p (r.val : ℤ) * (yiNode p n ζ r * (gLagrange p n ζ i).eval (yiNode p n ζ r))) +
          (∑ r ∈ Finset.univ.erase (0 : Fin (n + 1)),
            chiK E p (r.val : ℤ) *
              (-((yiNode p n ζ r)⁻¹ * (gLagrange p n ζ i).eval ((yiNode p n ζ r)⁻¹)))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => by ring
      rw [h1, mul_add, hPart1, Finset.mul_sum, Finset.sum_congr rfl hPart2_term,
        ← Finset.mul_sum, Finset.sum_sub_distrib]
      congr 2
      -- Match the `r = 0` term! At `r = 0`: `K_{i, 0} * h_0 = 1 * 1 / g'(1) = (1 - y_i) / (1 * g'(1) * (1 - y_i))`!
      unfold KMat
      simp only [mulVec, dotProduct, Matrix.of_apply]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 1)))]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 1)))]
      have hr0_eq :
          (if i = 0 then (0 : E)
           else (aiNode p n ζ 0 - aiNode p n ζ i) / (1 - aiNode p n ζ i * aiNode p n ζ 0)) *
            hVec p n ζ 0 =
          (1 - yiNode p n ζ i) /
            (yiNode p n ζ 0 * (derivative (gPoly p n ζ)).eval (yiNode p n ζ 0) *
              (1 - yiNode p n ζ i * yiNode p n ζ 0)) := by
        simp only [hi0, ↓reduceIte, aiNode_zero, yiNode_zero, mul_one, one_mul, hVec]
        have h1a : 1 - aiNode p n ζ i ≠ 0 :=
          sub_ne_zero.mpr (Ne.symm (aiNode_ne_one hpn hn hζ hi0))
        have h1y : 1 - yiNode p n ζ i ≠ 0 :=
          sub_ne_zero.mpr (Ne.symm (yiNode_ne_one hpn hn hζ hi0))
        have hgp1 : (derivative (gPoly p n ζ)).eval 1 ≠ 0 := by
          simpa using gPoly_deriv_eval_ne_zero hpn hn hζ 0
        rw [div_self h1a, one_mul]
        field_simp [h1y, hgp1]
      rw [hr0_eq]
      ring
    rw [hsplit_main]
    -- Evaluate `∑_{r=0}^n (1 - y_i) / (y_r g'(y_r) (1 - y_i y_r))` via `sum_gPoly_div_deriv_sub_eq_one` at `0` and `y_i⁻¹`!
    have hLag0 := sum_gPoly_div_deriv_sub_eq_one hpn hn hζ 0
      (fun r => (yiNode_ne_zero hpn hn hζ r).symm)
    have hLagi := sum_gPoly_div_deriv_sub_eq_one hpn hn hζ ((yiNode p n ζ i)⁻¹)
      (fun r => yiNode_inv_ne_yiNode hpn hn hζ hi0 r)
    have hg0_ne : (gPoly p n ζ).eval 0 ≠ 0 := by
      rw [gPoly_eval_zero hpn ζ]
      exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero n (by norm_num)))
        (pow_ne_zero 2 (DeltaVal_ne_zero hpn hn hζ))
    have hgi_ne : (gPoly p n ζ).eval ((yiNode p n ζ i)⁻¹) ≠ 0 := by
      rw [gPoly_eval_yiNode_inv hpn hn hζ hi0]
      have hp0 : (p : E) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
      have hchi0 : chiK E p (i.val : ℤ) ≠ 0 := fun h => by
        have hsq := chiK_sq_of_ne_zero_fin (E := E) hpn hi0
        rw [h, mul_zero] at hsq; exact zero_ne_one hsq
      exact div_ne_zero
        (mul_ne_zero
          (mul_ne_zero
            (mul_ne_zero
              (mul_ne_zero (mul_ne_zero (by rw [hεm1]; norm_num) hp0)
                (pow_ne_zero 2 (DeltaVal_ne_zero hpn hn hζ)))
              hchi0)
            (aiNode_ne_zero hpn hn hζ i))
          (sub_ne_zero.mpr (yiNode_ne_one hpn hn hζ hi0)))
        (mul_ne_zero (pow_ne_zero 2 (yiNode_ne_zero hpn hn hζ i))
          (gPoly_deriv_eval_ne_zero hpn hn hζ i))
    have hSumR :
        (∑ r : Fin (n + 1),
          (1 - yiNode p n ζ i) /
            (yiNode p n ζ r * (derivative (gPoly p n ζ)).eval (yiNode p n ζ r) *
              (1 - yiNode p n ζ i * yiNode p n ζ r))) =
        (1 - yiNode p n ζ i) * (-muVal p n ζ + ((gPoly p n ζ).eval ((yiNode p n ζ i)⁻¹))⁻¹) := by
      have hpf : ∀ r : Fin (n + 1),
          (1 - yiNode p n ζ i) /
            (yiNode p n ζ r * (derivative (gPoly p n ζ)).eval (yiNode p n ζ r) *
              (1 - yiNode p n ζ i * yiNode p n ζ r)) =
          (1 - yiNode p n ζ i) *
            (-((gPoly p n ζ).eval 0)⁻¹ *
               ((gPoly p n ζ).eval 0 /
                 ((derivative (gPoly p n ζ)).eval (yiNode p n ζ r) * (0 - yiNode p n ζ r))) +
             ((gPoly p n ζ).eval ((yiNode p n ζ i)⁻¹))⁻¹ *
               ((gPoly p n ζ).eval ((yiNode p n ζ i)⁻¹) /
                 ((derivative (gPoly p n ζ)).eval (yiNode p n ζ r) *
                   ((yiNode p n ζ i)⁻¹ - yiNode p n ζ r)))) := by
        intro r
        have hyr0 := yiNode_ne_zero hpn hn hζ r
        have hyi0 := yiNode_ne_zero hpn hn hζ i
        have hgpr0 := gPoly_deriv_eval_ne_zero hpn hn hζ r
        have h1_sub_y : 1 - yiNode p n ζ i * yiNode p n ζ r ≠ 0 :=
          one_sub_yiNode_mul_ne_zero hpn hn hζ (fun ⟨hi, _⟩ => hi0 hi)
        have hsub_inv : (yiNode p n ζ i)⁻¹ - yiNode p n ζ r ≠ 0 :=
          sub_ne_zero.mpr (yiNode_inv_ne_yiNode hpn hn hζ hi0 r)
        have hsub_eq : (yiNode p n ζ i)⁻¹ - yiNode p n ζ r =
            (1 - yiNode p n ζ i * yiNode p n ζ r) / yiNode p n ζ i := by
          field_simp [hyi0]
        rw [hsub_eq]
        field_simp [hyr0, hyi0, hgpr0, h1_sub_y, hg0_ne, hgi_ne]
        ring
      simp_rw [hpf, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
        hLag0, hLagi, mul_one, muVal_eq_inv_gPoly_zero hpn hn hζ]
    rw [hSumR]
    -- Substitute `g(y_i⁻¹)` and observe exact cancellation of the first term!
    have hgi_inv :
        (1 - yiNode p n ζ i) * ((gPoly p n ζ).eval ((yiNode p n ζ i)⁻¹))⁻¹ =
        -(yiNode p n ζ i) ^ 2 * (derivative (gPoly p n ζ)).eval (yiNode p n ζ i) /
          ((p : E) * (DeltaVal p n ζ) ^ 2 * chiK E p (i.val : ℤ) * aiNode p n ζ i) := by
      rw [gPoly_eval_yiNode_inv hpn hn hζ hi0, hεm1]
      have hp0 : (p : E) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
      have hΔ0 := pow_ne_zero 2 (DeltaVal_ne_zero hpn hn hζ)
      have hchi0 : chiK E p (i.val : ℤ) ≠ 0 := fun h => by
        have hsq := chiK_sq_of_ne_zero_fin (E := E) hpn hi0
        rw [h, mul_zero] at hsq; exact zero_ne_one hsq
      have hai0 := aiNode_ne_zero hpn hn hζ i
      have hyi1 : yiNode p n ζ i - 1 ≠ 0 := sub_ne_zero.mpr (yiNode_ne_one hpn hn hζ hi0)
      have hyi0 := pow_ne_zero 2 (yiNode_ne_zero hpn hn hζ i)
      have hgpi0 := gPoly_deriv_eval_ne_zero hpn hn hζ i
      field_simp [hp0, hΔ0, hchi0, hai0, hyi1, hyi0, hgpi0]
      ring
    rw [mul_add (1 - yiNode p n ζ i), hgi_inv]
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, oneVec, vPowVec,
      show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, aiNode_sq hpn ζ i]
    unfold lambdaVal muVal
    have hp0 : (p : E) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    have hΔ1 := DeltaVal_ne_zero hpn hn hζ
    have hchi0 : chiK E p (i.val : ℤ) ≠ 0 := fun h => by
      have hsq := chiK_sq_of_ne_zero_fin (E := E) hpn hi0
      rw [h, mul_zero] at hsq; exact zero_ne_one hsq
    have hai0 := aiNode_ne_zero hpn hn hζ i
    have hchi_sq : (chiK E p (i.val : ℤ)) ^ 2 = 1 := by
      rw [sq]; exact chiK_sq_of_ne_zero_fin (E := E) hpn hi0
    rw [hεm1, ← aiNode_sq hpn ζ i]
    field_simp [hp0, hΔ1, hchi0, hai0]
    ring_nf
    simp (config := { failIfUnchanged := false }) only [hchi_sq, hτ2]
    ring

/-- **Lemma 4.2 for `p ≡ 1 (mod 4)`** (`eq:GDV-uplus-unified` with `𝒦 = K_+`). -/
theorem GDVInv_mulVec_uPlus_mod1 {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    (hp_mod : p % 4 = 1) {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    GDVInvMat p n ζ *ᵥ uPlusVec E p n =
      lambdaVal p n ζ •
        (KPlusMat p n ζ *ᵥ hVec p n ζ + muVal p n ζ • (oneVec E n - vPowVec p n ζ 2)) := by
  have hn_even : ∃ m : ℕ, n = 2 * m := ⟨n / 2, by omega⟩
  have hε1 : (-1 : E) ^ n = 1 := by
    rcases hn_even with ⟨m, rfl⟩
    rw [pow_mul, neg_one_sq, one_pow]
  have hτ0 := gaussTau_ne_zero hpn hζ
  have hτ2 : (gaussTau p ζ) ^ 2 = (p : E) := by
    have h := gaussTau_sq hpn hζ; rw [hε1, one_mul] at h; exact h
  ext i
  apply mul_left_cancel₀ hτ0
  have hlhs : gaussTau p ζ * (GDVInvMat p n ζ *ᵥ uPlusVec E p n) i =
      aiNode p n ζ i * chiK E p 2 *
        ∑ r ∈ Finset.univ.erase (0 : Fin (n + 1)),
          chiK E p (r.val : ℤ) *
            (yiNode p n ζ r * (gLagrange p n ζ i).eval (yiNode p n ζ r) +
             (yiNode p n ζ r)⁻¹ * (gLagrange p n ζ i).eval ((yiNode p n ζ r)⁻¹)) := by
    unfold GDVInvMat GMat
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
    simp only [DInvVInvMat, uPlusVec, mulVec, dotProduct, Matrix.of_apply]
    rw [← mul_assoc, mul_comm (gaussTau p ζ), mul_assoc, Finset.mul_sum]
    have hterm_j : ∀ j : Fin (n + 1),
        gaussTau p ζ * ((gLagrange p n ζ i).coeff j.val * chiK E p ((j.val : ℤ) + 1)) =
          (gLagrange p n ζ i).coeff j.val *
            (chiK E p 2 * ∑ r ∈ Finset.univ.erase (0 : Fin (n + 1)),
              chiK E p (r.val : ℤ) *
                ((yiNode p n ζ r) ^ ((j.val : ℤ) + 1) +
                 (yiNode p n ζ r) ^ (-((j.val : ℤ) + 1)))) := fun j => by
      have hg := gaussTau_mul_chiK_eq_yiNode_sum (E := E) hpn hn hζ ((j.val : ℤ) + 1)
      rw [hε1] at hg
      calc
        gaussTau p ζ * ((gLagrange p n ζ i).coeff j.val * chiK E p ((j.val : ℤ) + 1))
            = (gLagrange p n ζ i).coeff j.val * (gaussTau p ζ * chiK E p ((j.val : ℤ) + 1)) := by
              ring
        _ = _ := by
              rw [hg]
              congr 2
              refine Finset.sum_congr rfl fun r _ => by ring
    calc
      aiNode p n ζ i * ∑ j : Fin (n + 1),
          gaussTau p ζ * ((gLagrange p n ζ i).coeff j.val * chiK E p ((j.val : ℤ) + 1))
          = aiNode p n ζ i * ∑ j : Fin (n + 1), ∑ r ∈ Finset.univ.erase (0 : Fin (n + 1)),
              chiK E p 2 * (chiK E p (r.val : ℤ) *
                ((gLagrange p n ζ i).coeff j.val *
                  ((yiNode p n ζ r) ^ ((j.val : ℤ) + 1) +
                   (yiNode p n ζ r) ^ (-((j.val : ℤ) + 1))))) := by
            congr 1
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hterm_j j, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => by ring
      _ = aiNode p n ζ i * (chiK E p 2 * ∑ r ∈ Finset.univ.erase (0 : Fin (n + 1)),
            chiK E p (r.val : ℤ) * ∑ j : Fin (n + 1),
              (gLagrange p n ζ i).coeff j.val *
                ((yiNode p n ζ r) ^ ((j.val : ℤ) + 1) +
                 (yiNode p n ζ r) ^ (-((j.val : ℤ) + 1)))) := by
            congr 1
            rw [Finset.sum_comm]
            simp_rw [← Finset.mul_sum]
      _ = _ := by
            rw [← mul_assoc (aiNode p n ζ i)]
            congr 1
            refine Finset.sum_congr rfl fun r _ => ?_
            congr 1
            have hyr0 := yiNode_ne_zero hpn hn hζ r
            have hpow_j : ∀ j : Fin (n + 1),
                (gLagrange p n ζ i).coeff j.val *
                  ((yiNode p n ζ r) ^ ((j.val : ℤ) + 1) +
                   (yiNode p n ζ r) ^ (-((j.val : ℤ) + 1))) =
                yiNode p n ζ r *
                    ((gLagrange p n ζ i).coeff j.val * (yiNode p n ζ r) ^ j.val) +
                  (yiNode p n ζ r)⁻¹ *
                    ((gLagrange p n ζ i).coeff j.val * ((yiNode p n ζ r)⁻¹) ^ j.val) := by
              intro j
              have hp1 : (yiNode p n ζ r) ^ ((j.val : ℤ) + 1) =
                  yiNode p n ζ r * (yiNode p n ζ r) ^ j.val := by
                rw [add_comm, zpow_add₀ hyr0, zpow_one, zpow_natCast]
              have hp2 : (yiNode p n ζ r) ^ (-((j.val : ℤ) + 1)) =
                  (yiNode p n ζ r)⁻¹ * ((yiNode p n ζ r)⁻¹) ^ j.val := by
                rw [neg_add, add_comm, zpow_add₀ hyr0, zpow_neg_one, zpow_neg, zpow_natCast,
                  inv_pow]
              rw [hp1, hp2]; ring
            simp_rw [hpow_j, Finset.sum_add_distrib, ← Finset.mul_sum]
            have hev1 := DInvVInvMat_mulVec_pow p n ζ (yiNode p n ζ r) i
            have hev2 := DInvVInvMat_mulVec_pow p n ζ ((yiNode p n ζ r)⁻¹) i
            simp only [DInvVInvMat, mulVec, dotProduct, Matrix.of_apply] at hev1 hev2
            rw [hev1, hev2]
  rw [hlhs]
  by_cases hi0 : i = 0
  · subst hi0
    have hlhs0 :
        aiNode p n ζ 0 * chiK E p 2 *
          (∑ r ∈ Finset.univ.erase (0 : Fin (n + 1)),
            chiK E p (r.val : ℤ) *
              (yiNode p n ζ r * (gLagrange p n ζ 0).eval (yiNode p n ζ r) +
               (yiNode p n ζ r)⁻¹ * (gLagrange p n ζ 0).eval ((yiNode p n ζ r)⁻¹))) =
        gaussTau p ζ * (lambdaVal p n ζ * (KPlusMat p n ζ *ᵥ hVec p n ζ) 0) := by
      rw [aiNode_zero, one_mul]
      unfold KPlusMat
      simp only [mulVec, dotProduct, Matrix.of_apply]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 1)))]
      simp only [and_self, ↓reduceIte, zero_mul, zero_add]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr0 : r ≠ 0 := Finset.ne_of_mem_erase hr
      rw [gLagrange_eval_yi]
      simp only [hr0, and_false, ↓reduceIte, mul_zero, zero_add, aiNode_zero, one_mul]
      have hmul0 := congrArg (Polynomial.eval ((yiNode p n ζ r)⁻¹)) (X_sub_yi_mul_gLagrange p n ζ 0)
      rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        yiNode_zero, gPoly_eval_yiNode_inv hpn hn hζ hr0, hε1] at hmul0
      have hsub_inv : (yiNode p n ζ r)⁻¹ - 1 ≠ 0 :=
        sub_ne_zero.mpr (fun h => yiNode_ne_one hpn hn hζ hr0 (inv_eq_one.mp h))
      have h1_add_a : 1 + aiNode p n ζ r ≠ 0 := by
        simpa using one_add_aiNode_mul_ne_zero hpn hn hζ 0 r
      have har_m1 : aiNode p n ζ r - 1 ≠ 0 := sub_ne_zero.mpr (aiNode_ne_one hpn hn hζ hr0)
      have har0 := aiNode_ne_zero hpn hn hζ r
      have hgpr0 := gPoly_deriv_eval_ne_zero hpn hn hζ r
      have hchi_sq : (chiK E p (r.val : ℤ)) ^ 2 = 1 := by
        rw [sq]; exact chiK_sq_of_ne_zero_fin (E := E) hpn hr0
      rw [mul_comm, ← eq_div_iff hsub_inv] at hmul0
      rw [hmul0]
      unfold lambdaVal hVec
      rw [← aiNode_sq hpn ζ r] at hsub_inv ⊢
      have hsub_inv' : ((aiNode p n ζ r) ^ 2)⁻¹ - 1 =
          -(aiNode p n ζ r - 1) * (1 + aiNode p n ζ r) / (aiNode p n ζ r) ^ 2 := by
        field_simp [har0]; ring
      rw [hsub_inv']
      field_simp [h1_add_a, har_m1, har0, hgpr0]
      ring_nf
      simp (config := { failIfUnchanged := false }) only [hτ2, hchi_sq]
      ring
    rw [hlhs0]
    simp [oneVec, vPowVec]
  · have hi_mem : i ∈ Finset.univ.erase (0 : Fin (n + 1)) :=
      Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩
    have hPart1 :
        (∑ r ∈ Finset.univ.erase (0 : Fin (n + 1)),
          chiK E p (r.val : ℤ) * (yiNode p n ζ r * (gLagrange p n ζ i).eval (yiNode p n ζ r))) =
        chiK E p (i.val : ℤ) * yiNode p n ζ i *
          (derivative (gPoly p n ζ)).eval (yiNode p n ζ i) := by
      rw [← Finset.add_sum_erase _ _ hi_mem]
      have hrest : ∑ r ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase i,
          chiK E p (r.val : ℤ) *
            (yiNode p n ζ r * (gLagrange p n ζ i).eval (yiNode p n ζ r)) = 0 := by
        refine Finset.sum_eq_zero fun r hr => ?_
        have hri : r ≠ i := Finset.ne_of_mem_erase hr
        rw [gLagrange_eval_yi]
        simp only [hri, ↓reduceIte, mul_zero]
      rw [hrest, add_zero, gLagrange_eval_yi]
      simp only [↓reduceIte, mul_assoc]
    have hPart2_term : ∀ r ∈ Finset.univ.erase (0 : Fin (n + 1)),
        aiNode p n ζ i * chiK E p 2 *
          (chiK E p (r.val : ℤ) *
            ((yiNode p n ζ r)⁻¹ * (gLagrange p n ζ i).eval ((yiNode p n ζ r)⁻¹))) =
        gaussTau p ζ * lambdaVal p n ζ *
          (((aiNode p n ζ i + aiNode p n ζ r) / (1 + aiNode p n ζ i * aiNode p n ζ r)) *
            hVec p n ζ r -
           (1 - yiNode p n ζ i) /
             (yiNode p n ζ r * (derivative (gPoly p n ζ)).eval (yiNode p n ζ r) *
               (1 - yiNode p n ζ i * yiNode p n ζ r))) := by
      intro r hr
      have hr0 : r ≠ 0 := Finset.ne_of_mem_erase hr
      have hmul_i := congrArg (Polynomial.eval ((yiNode p n ζ r)⁻¹)) (X_sub_yi_mul_gLagrange p n ζ i)
      rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        gPoly_eval_yiNode_inv hpn hn hζ hr0, hε1] at hmul_i
      have hsub_inv : (yiNode p n ζ r)⁻¹ - yiNode p n ζ i ≠ 0 :=
        sub_ne_zero.mpr (yiNode_inv_ne_yiNode hpn hn hζ hr0 i)
      rw [mul_comm, ← eq_div_iff hsub_inv] at hmul_i
      rw [hmul_i]
      have har0 := aiNode_ne_zero hpn hn hζ r
      have hgpr0 := gPoly_deriv_eval_ne_zero hpn hn hζ r
      have h1_sub_a : 1 - aiNode p n ζ i * aiNode p n ζ r ≠ 0 :=
        one_sub_aiNode_mul_ne_zero hpn hn hζ (fun ⟨hi, _⟩ => hi0 hi)
      have h1_add_a : 1 + aiNode p n ζ i * aiNode p n ζ r ≠ 0 :=
        one_add_aiNode_mul_ne_zero hpn hn hζ i r
      have hchi_sq : (chiK E p (r.val : ℤ)) ^ 2 = 1 := by
        rw [sq]; exact chiK_sq_of_ne_zero_fin (E := E) hpn hr0
      unfold lambdaVal hVec
      rw [← aiNode_sq hpn ζ i, ← aiNode_sq hpn ζ r]
      have hfac_ir : 1 - (aiNode p n ζ i) ^ 2 * (aiNode p n ζ r) ^ 2 =
          (1 - aiNode p n ζ i * aiNode p n ζ r) * (1 + aiNode p n ζ i * aiNode p n ζ r) := by
        ring
      have hsub_ir : ((aiNode p n ζ r) ^ 2)⁻¹ - (aiNode p n ζ i) ^ 2 =
          (1 - aiNode p n ζ i * aiNode p n ζ r) * (1 + aiNode p n ζ i * aiNode p n ζ r) /
            (aiNode p n ζ r) ^ 2 := by
        field_simp [har0]; ring
      rw [hfac_ir, hsub_ir]
      field_simp [h1_sub_a, h1_add_a, har0, hgpr0]
      ring_nf
      simp (config := { failIfUnchanged := false }) only [hτ2, hchi_sq]
      ring
    have hsplit_main :
        aiNode p n ζ i * chiK E p 2 *
          (∑ r ∈ Finset.univ.erase (0 : Fin (n + 1)),
            chiK E p (r.val : ℤ) *
              (yiNode p n ζ r * (gLagrange p n ζ i).eval (yiNode p n ζ r) +
               (yiNode p n ζ r)⁻¹ * (gLagrange p n ζ i).eval ((yiNode p n ζ r)⁻¹))) =
        aiNode p n ζ i * chiK E p 2 *
          (chiK E p (i.val : ℤ) * yiNode p n ζ i *
            (derivative (gPoly p n ζ)).eval (yiNode p n ζ i)) +
        gaussTau p ζ * lambdaVal p n ζ *
          ((KPlusMat p n ζ *ᵥ hVec p n ζ) i -
            ∑ r : Fin (n + 1),
              (1 - yiNode p n ζ i) /
                (yiNode p n ζ r * (derivative (gPoly p n ζ)).eval (yiNode p n ζ r) *
                  (1 - yiNode p n ζ i * yiNode p n ζ r))) := by
      have h1 :
          (∑ r ∈ Finset.univ.erase (0 : Fin (n + 1)),
            chiK E p (r.val : ℤ) *
              (yiNode p n ζ r * (gLagrange p n ζ i).eval (yiNode p n ζ r) +
               (yiNode p n ζ r)⁻¹ * (gLagrange p n ζ i).eval ((yiNode p n ζ r)⁻¹))) =
          (∑ r ∈ Finset.univ.erase (0 : Fin (n + 1)),
            chiK E p (r.val : ℤ) * (yiNode p n ζ r * (gLagrange p n ζ i).eval (yiNode p n ζ r))) +
          (∑ r ∈ Finset.univ.erase (0 : Fin (n + 1)),
            chiK E p (r.val : ℤ) *
              ((yiNode p n ζ r)⁻¹ * (gLagrange p n ζ i).eval ((yiNode p n ζ r)⁻¹))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => by ring
      rw [h1, mul_add, hPart1, Finset.mul_sum,
        Finset.sum_congr rfl hPart2_term, ← Finset.mul_sum, Finset.sum_sub_distrib]
      congr 2
      unfold KPlusMat
      simp only [mulVec, dotProduct, Matrix.of_apply]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 1)))]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 1)))]
      have hr0_eq :
          (if i = 0 ∧ (0 : Fin (n + 1)) = 0 then (0 : E)
           else (aiNode p n ζ i + aiNode p n ζ 0) / (1 + aiNode p n ζ i * aiNode p n ζ 0)) *
            hVec p n ζ 0 =
          (1 - yiNode p n ζ i) /
            (yiNode p n ζ 0 * (derivative (gPoly p n ζ)).eval (yiNode p n ζ 0) *
              (1 - yiNode p n ζ i * yiNode p n ζ 0)) := by
        simp only [hi0, false_and, ↓reduceIte, aiNode_zero, yiNode_zero, mul_one, one_mul, hVec]
        have h1a : 1 + aiNode p n ζ i ≠ 0 := by
          simpa using one_add_aiNode_mul_ne_zero hpn hn hζ 0 i
        have h1y : 1 - yiNode p n ζ i ≠ 0 :=
          sub_ne_zero.mpr (Ne.symm (yiNode_ne_one hpn hn hζ hi0))
        have hgp1 : (derivative (gPoly p n ζ)).eval 1 ≠ 0 := by
          simpa using gPoly_deriv_eval_ne_zero hpn hn hζ 0
        rw [add_comm (aiNode p n ζ i) 1, div_self h1a, one_mul]
        field_simp [h1y, hgp1]
      rw [hr0_eq]
      have hrest_eq :
          (∑ x ∈ Finset.univ.erase (0 : Fin (n + 1)),
            ((aiNode p n ζ i + aiNode p n ζ x) / (1 + aiNode p n ζ i * aiNode p n ζ x)) *
              hVec p n ζ x) =
          (∑ x ∈ Finset.univ.erase (0 : Fin (n + 1)),
            (if i = 0 ∧ x = 0 then (0 : E)
             else (aiNode p n ζ i + aiNode p n ζ x) / (1 + aiNode p n ζ i * aiNode p n ζ x)) *
              hVec p n ζ x) := by
        refine Finset.sum_congr rfl fun x _ => by simp [hi0]
      rw [hrest_eq]
      ring
    rw [hsplit_main]
    have hLag0 := sum_gPoly_div_deriv_sub_eq_one hpn hn hζ 0
      (fun r => (yiNode_ne_zero hpn hn hζ r).symm)
    have hLagi := sum_gPoly_div_deriv_sub_eq_one hpn hn hζ ((yiNode p n ζ i)⁻¹)
      (fun r => yiNode_inv_ne_yiNode hpn hn hζ hi0 r)
    have hg0_ne : (gPoly p n ζ).eval 0 ≠ 0 := by
      rw [gPoly_eval_zero hpn ζ]
      exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero n (by norm_num)))
        (pow_ne_zero 2 (DeltaVal_ne_zero hpn hn hζ))
    have hgi_ne : (gPoly p n ζ).eval ((yiNode p n ζ i)⁻¹) ≠ 0 := by
      rw [gPoly_eval_yiNode_inv hpn hn hζ hi0]
      have hp0 : (p : E) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
      have hchi0 : chiK E p (i.val : ℤ) ≠ 0 := fun h => by
        have hsq := chiK_sq_of_ne_zero_fin (E := E) hpn hi0
        rw [h, mul_zero] at hsq; exact zero_ne_one hsq
      exact div_ne_zero
        (mul_ne_zero
          (mul_ne_zero
            (mul_ne_zero
              (mul_ne_zero (mul_ne_zero (by rw [hε1]; norm_num) hp0)
                (pow_ne_zero 2 (DeltaVal_ne_zero hpn hn hζ)))
              hchi0)
            (aiNode_ne_zero hpn hn hζ i))
          (sub_ne_zero.mpr (yiNode_ne_one hpn hn hζ hi0)))
        (mul_ne_zero (pow_ne_zero 2 (yiNode_ne_zero hpn hn hζ i))
          (gPoly_deriv_eval_ne_zero hpn hn hζ i))
    have hSumR :
        (∑ r : Fin (n + 1),
          (1 - yiNode p n ζ i) /
            (yiNode p n ζ r * (derivative (gPoly p n ζ)).eval (yiNode p n ζ r) *
              (1 - yiNode p n ζ i * yiNode p n ζ r))) =
        (1 - yiNode p n ζ i) * (-muVal p n ζ + ((gPoly p n ζ).eval ((yiNode p n ζ i)⁻¹))⁻¹) := by
      have hpf : ∀ r : Fin (n + 1),
          (1 - yiNode p n ζ i) /
            (yiNode p n ζ r * (derivative (gPoly p n ζ)).eval (yiNode p n ζ r) *
              (1 - yiNode p n ζ i * yiNode p n ζ r)) =
          (1 - yiNode p n ζ i) *
            (-((gPoly p n ζ).eval 0)⁻¹ *
               ((gPoly p n ζ).eval 0 /
                 ((derivative (gPoly p n ζ)).eval (yiNode p n ζ r) * (0 - yiNode p n ζ r))) +
             ((gPoly p n ζ).eval ((yiNode p n ζ i)⁻¹))⁻¹ *
               ((gPoly p n ζ).eval ((yiNode p n ζ i)⁻¹) /
                 ((derivative (gPoly p n ζ)).eval (yiNode p n ζ r) *
                   ((yiNode p n ζ i)⁻¹ - yiNode p n ζ r)))) := by
        intro r
        have hyr0 := yiNode_ne_zero hpn hn hζ r
        have hyi0 := yiNode_ne_zero hpn hn hζ i
        have hgpr0 := gPoly_deriv_eval_ne_zero hpn hn hζ r
        have h1_sub_y : 1 - yiNode p n ζ i * yiNode p n ζ r ≠ 0 :=
          one_sub_yiNode_mul_ne_zero hpn hn hζ (fun ⟨hi, _⟩ => hi0 hi)
        have hsub_eq : (yiNode p n ζ i)⁻¹ - yiNode p n ζ r =
            (1 - yiNode p n ζ i * yiNode p n ζ r) / yiNode p n ζ i := by
          field_simp [hyi0]
        rw [hsub_eq]
        field_simp [hyr0, hyi0, hgpr0, h1_sub_y, hg0_ne, hgi_ne]
        ring
      simp_rw [hpf, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
        hLag0, hLagi, mul_one, muVal_eq_inv_gPoly_zero hpn hn hζ]
    rw [hSumR]
    have hgi_inv :
        (1 - yiNode p n ζ i) * ((gPoly p n ζ).eval ((yiNode p n ζ i)⁻¹))⁻¹ =
        (yiNode p n ζ i) ^ 2 * (derivative (gPoly p n ζ)).eval (yiNode p n ζ i) /
          ((p : E) * (DeltaVal p n ζ) ^ 2 * chiK E p (i.val : ℤ) * aiNode p n ζ i) := by
      rw [gPoly_eval_yiNode_inv hpn hn hζ hi0, hε1]
      have hp0 : (p : E) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
      have hΔ0 := pow_ne_zero 2 (DeltaVal_ne_zero hpn hn hζ)
      have hchi0 : chiK E p (i.val : ℤ) ≠ 0 := fun h => by
        have hsq := chiK_sq_of_ne_zero_fin (E := E) hpn hi0
        rw [h, mul_zero] at hsq; exact zero_ne_one hsq
      have hai0 := aiNode_ne_zero hpn hn hζ i
      have hyi1 : yiNode p n ζ i - 1 ≠ 0 := sub_ne_zero.mpr (yiNode_ne_one hpn hn hζ hi0)
      have hyi0 := pow_ne_zero 2 (yiNode_ne_zero hpn hn hζ i)
      have hgpi0 := gPoly_deriv_eval_ne_zero hpn hn hζ i
      field_simp [hp0, hΔ0, hchi0, hai0, hyi1, hyi0, hgpi0]
      ring
    rw [mul_add (1 - yiNode p n ζ i), hgi_inv]
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, oneVec, vPowVec,
      show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, aiNode_sq hpn ζ i]
    unfold lambdaVal muVal
    have hp0 : (p : E) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    have hΔ1 := DeltaVal_ne_zero hpn hn hζ
    have hchi0 : chiK E p (i.val : ℤ) ≠ 0 := fun h => by
      have hsq := chiK_sq_of_ne_zero_fin (E := E) hpn hi0
      rw [h, mul_zero] at hsq; exact zero_ne_one hsq
    have hai0 := aiNode_ne_zero hpn hn hζ i
    have hchi_sq : (chiK E p (i.val : ℤ)) ^ 2 = 1 := by
      rw [sq]; exact chiK_sq_of_ne_zero_fin (E := E) hpn hi0
    rw [hε1, ← aiNode_sq hpn ζ i]
    field_simp [hp0, hΔ1, hchi0, hai0]
    ring_nf
    simp (config := { failIfUnchanged := false }) only [hchi_sq, hτ2]
    ring

end VsemirnovNodesAndFactorization

/-! ### Univariate Polynomial Spanning and Exact Linear-Factor Division Helpers -/

section PolynomialDivisionAndDegreeHelpers

set_option linter.unusedSectionVars false

variable {E : Type*} [Field E] [CharZero E]

/-- Over a characteristic-`0` field `E`, two polynomials agreeing on all `u ≠ 0` are equal. -/
lemma poly_eq_of_eval_ne_zero {P Q : E[X]}
    (h : ∀ u : E, u ≠ 0 → P.eval u = Q.eval u) : P = Q := by
  let N : ℕ := (P - Q).natDegree + 1
  apply Polynomial.eq_of_degree_sub_lt_of_eval_index_eq
    (s := Finset.Icc 1 N) (v := fun k : ℕ => (k : E))
    (fun _ _ _ _ hab => Nat.cast_injective hab)
  · have hcard : (Finset.Icc 1 N).card = N := by simp [N]
    rw [hcard]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _))
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    exact h (k : E) (Nat.cast_ne_zero.mpr (by omega))

lemma poly_eq_of_eval_all {P Q : E[X]}
    (h : ∀ u : E, P.eval u = Q.eval u) : P = Q :=
  poly_eq_of_eval_ne_zero fun u _ => h u

lemma poly_eq_zero_of_natDegree_le_of_eval_fin {D : E[X]} {n : ℕ}
    (hdeg : D.natDegree ≤ n) (v : Fin (n + 1) → E) (hv : Function.Injective v)
    (heval : ∀ i : Fin (n + 1), D.eval (v i) = 0) : D = 0 := by
  apply Polynomial.eq_of_degree_sub_lt_of_eval_index_eq
    (f := D) (g := 0) (s := (Finset.univ : Finset (Fin (n + 1)))) (v := v)
    (fun _ _ _ _ h => hv h)
  · rw [sub_zero, Finset.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hdeg))
  · intro i _
    simp [heval i]

lemma poly_natDegree_sum_le {ι : Type*} (S : Finset ι) (f : ι → E[X]) (n : ℕ)
    (h : ∀ i ∈ S, (f i).natDegree ≤ n) :
    (∑ i ∈ S, f i).natDegree ≤ n := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (Polynomial.natDegree_add_le _ _)
      (max_le (h a (Finset.mem_insert_self a T))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma prod_one_sub_C_mul_X_natDegree_le {ι : Type*} (S : Finset ι) (d : ι → E) :
    (∏ m ∈ S, (1 - C (d m) * X)).natDegree ≤ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have h1 : (1 - C (d a) * X).natDegree ≤ 1 := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) ?_)
      exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
    have hm := Polynomial.natDegree_mul_le (p := 1 - C (d a) * X) (q := ∏ m ∈ T, (1 - C (d m) * X))
    omega

lemma prod_one_add_C_mul_X_natDegree_le {ι : Type*} (S : Finset ι) (d : ι → E) :
    (∏ m ∈ S, (1 + C (d m) * X)).natDegree ≤ S.card := by
  have heq : (∏ m ∈ S, (1 + C (d m) * X)) = ∏ m ∈ S, (1 - C (-d m) * X) := by
    refine Finset.prod_congr rfl fun m _ => by rw [map_neg, neg_mul, sub_neg_eq_add]
  rw [heq]
  exact prod_one_sub_C_mul_X_natDegree_le S (fun m => -d m)

lemma prod_one_sub_C_mul_X_coeff_card {ι : Type*} (S : Finset ι) (d : ι → E) :
    (∏ m ∈ S, (1 - C (d m) * X)).coeff S.card = (-1 : E) ^ S.card * ∏ m ∈ S, d m := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hdegT : (∏ m ∈ T, (1 - C (d m) * X)).natDegree < T.card + 1 :=
      lt_of_le_of_lt (prod_one_sub_C_mul_X_natDegree_le T d) (Nat.lt_succ_self T.card)
    rw [sub_mul, one_mul, mul_assoc, Polynomial.coeff_sub,
      Polynomial.coeff_eq_zero_of_natDegree_lt hdegT, zero_sub,
      Polynomial.coeff_C_mul, mul_comm X _, Polynomial.coeff_mul_X, ih, pow_succ]
    ring

lemma prod_one_add_C_mul_X_coeff_card {ι : Type*} (S : Finset ι) (d : ι → E) :
    (∏ m ∈ S, (1 + C (d m) * X)).coeff S.card = ∏ m ∈ S, d m := by
  have heq : (∏ m ∈ S, (1 + C (d m) * X)) = ∏ m ∈ S, (1 - C (-d m) * X) := by
    refine Finset.prod_congr rfl fun m _ => by rw [map_neg, neg_mul, sub_neg_eq_add]
  rw [heq, prod_one_sub_C_mul_X_coeff_card]
  have hneg : (∏ m ∈ S, -d m) = (-1 : E) ^ S.card * ∏ m ∈ S, d m := by
    conv_lhs => arg 2; ext m; rw [show -d m = (-1 : E) * d m by ring]
    rw [Finset.prod_mul_distrib, Finset.prod_const]
  rw [hneg, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

/-- Exact quotient of `G` by `1 - w X` when `G.natDegree ≤ n + 1`, `G(w⁻¹) = 0` for `w ≠ 0`,
and `G.natDegree ≤ n` at `w = 0`. -/
lemma exists_quo_one_sub_C_mul_X {G : E[X]} {w : E} {n : ℕ}
    (h0 : w = 0 → G.natDegree ≤ n)
    (hdeg : G.natDegree ≤ n + 1)
    (hroot : w ≠ 0 → G.eval (w⁻¹) = 0) :
    ∃ J : E[X], (1 - C w * X) * J = G ∧ J.natDegree ≤ n := by
  by_cases hw : w = 0
  · subst hw
    exact ⟨G, by simp, h0 rfl⟩
  · have hdvd : (X - C (w⁻¹)) ∣ G := Polynomial.dvd_iff_isRoot.mpr (hroot hw)
    rcases hdvd with ⟨Q, hQ⟩
    refine ⟨C (-w⁻¹) * Q, ?_, ?_⟩
    · have hlin : (1 - C w * X) * C (-w⁻¹) = X - C (w⁻¹) := by
        rw [sub_mul, one_mul, mul_assoc, mul_comm X (C (-w⁻¹)), ← mul_assoc, ← C_mul]
        have hw1 : w * (-w⁻¹) = -1 := by field_simp [hw]
        rw [hw1]
        simp only [map_neg, map_one]
        ring
      rw [← mul_assoc, hlin, ← hQ]
    · refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
      by_cases hQ0 : Q = 0
      · subst hQ0; simp
      · have hmul_deg := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero (w⁻¹)) hQ0
        rw [← hQ, Polynomial.natDegree_X_sub_C] at hmul_deg
        omega

/-- Exact quotient of `F` by `1 + w X` when `F.natDegree ≤ n + 1`, `F(-w⁻¹) = 0` for `w ≠ 0`,
and `F.natDegree ≤ n` at `w = 0`. -/
lemma exists_quo_one_add_C_mul_X {F : E[X]} {w : E} {n : ℕ}
    (h0 : w = 0 → F.natDegree ≤ n)
    (hdeg : F.natDegree ≤ n + 1)
    (hroot : w ≠ 0 → F.eval (-w⁻¹) = 0) :
    ∃ H : E[X], (1 + C w * X) * H = F ∧ H.natDegree ≤ n := by
  have heq : (1 + C w * X : E[X]) = 1 - C (-w) * X := by
    rw [map_neg, neg_mul, sub_neg_eq_add]
  rw [heq]
  refine exists_quo_one_sub_C_mul_X (fun h => h0 (neg_eq_zero.mp h)) hdeg fun h => ?_
  rw [inv_neg]
  exact hroot (neg_ne_zero.mp h)

lemma one_sub_X_ne_zero_poly : (1 - X : E[X]) ≠ 0 := by
  intro h
  have := congrArg (Polynomial.eval 0) h
  simp at this

lemma one_add_X_ne_zero_poly : (1 + X : E[X]) ≠ 0 := by
  intro h
  have := congrArg (Polynomial.eval 0) h
  simp at this

end PolynomialDivisionAndDegreeHelpers

/-! ### Lemma 4.1: Two-Point Skew-Symmetric Kernel `K⁻¹` for `p ≡ 3 (mod 4)` -/

section SkewCauchyKernelMod3

set_option linter.unusedSectionVars false

variable {E : Type*} [Field E] [CharZero E]

def E1Poly (p n : ℕ) [Fact p.Prime] (ζ : E) : E[X] :=
  ∏ m ∈ Finset.univ.erase (0 : Fin (n + 1)), (1 - C (aiNode p n ζ m) * X)

def RnumPoly (p n : ℕ) [Fact p.Prime] (ζ : E) : E[X] :=
  - ∏ m ∈ Finset.univ.erase (0 : Fin (n + 1)), (X - C (aiNode p n ζ m))

def CBasis (p n : ℕ) [Fact p.Prime] (ζ : E) (j : Fin (n + 1)) : E[X] :=
  if j = 0 then -E1Poly p n ζ
  else (X - C (aiNode p n ζ j)) *
    ∏ m ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase j, (1 - C (aiNode p n ζ m) * X)

def CRevPoly (p n : ℕ) [Fact p.Prime] (ζ : E) (j : Fin (n + 1)) : E[X] :=
  if j = 0 then RnumPoly p n ζ
  else (1 - C (aiNode p n ζ j) * X) *
    ∏ m ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase j, (X - C (aiNode p n ζ m))

def cCoord (p n : ℕ) [Fact p.Prime] (ζ : E) (P : E[X]) (j : Fin (n + 1)) : E :=
  if j = 0 then
    -(P.eval 1 / (E1Poly p n ζ).eval 1 + P.eval (-1) / (E1Poly p n ζ).eval (-1)) / 2
  else
    P.eval ((aiNode p n ζ j)⁻¹) / (CBasis p n ζ j).eval ((aiNode p n ζ j)⁻¹)

lemma E1Poly_natDegree_le (p n : ℕ) [Fact p.Prime] (ζ : E) :
    (E1Poly p n ζ).natDegree ≤ n := by
  unfold E1Poly
  have h := prod_one_sub_C_mul_X_natDegree_le (Finset.univ.erase (0 : Fin (n + 1))) (aiNode p n ζ)
  simpa using h

lemma RnumPoly_natDegree (p n : ℕ) [Fact p.Prime] (ζ : E) :
    (RnumPoly p n ζ).natDegree = n := by
  unfold RnumPoly
  rw [Polynomial.natDegree_neg, prod_X_sub_C_natDegree]
  simp

lemma CBasis_natDegree_le (p n : ℕ) [Fact p.Prime] (ζ : E) (j : Fin (n + 1)) :
    (CBasis p n ζ j).natDegree ≤ n := by
  unfold CBasis
  by_cases hj : j = 0
  · simp only [hj, ↓reduceIte, Polynomial.natDegree_neg]
    exact E1Poly_natDegree_le p n ζ
  · simp only [hj, ↓reduceIte]
    have h1 : (X - C (aiNode p n ζ j)).natDegree ≤ 1 := le_of_eq (Polynomial.natDegree_X_sub_C _)
    have h2 := prod_one_sub_C_mul_X_natDegree_le
      ((Finset.univ.erase (0 : Fin (n + 1))).erase j) (aiNode p n ζ)
    have hcard : ((Finset.univ.erase (0 : Fin (n + 1))).erase j).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)]
      simp
    have hm := Polynomial.natDegree_mul_le (p := X - C (aiNode p n ζ j))
      (q := ∏ m ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase j, (1 - C (aiNode p n ζ m) * X))
    have hj_pos : 1 ≤ n := by
      have := j.isLt
      have : 0 < j.val := Nat.pos_of_ne_zero fun h => hj (Fin.ext h)
      omega
    omega

lemma one_sub_mul_CBasis (p n : ℕ) [Fact p.Prime] (ζ : E) (j : Fin (n + 1)) :
    (1 - C (aiNode p n ζ j) * X) * CBasis p n ζ j =
      (X - C (aiNode p n ζ j)) * E1Poly p n ζ := by
  unfold CBasis E1Poly
  by_cases hj : j = 0
  · subst hj; simp; ring
  · simp only [hj, ↓reduceIte]
    have hmem : j ∈ Finset.univ.erase (0 : Fin (n + 1)) :=
      Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
    have hm := Finset.mul_prod_erase (Finset.univ.erase (0 : Fin (n + 1)))
      (fun m => 1 - C (aiNode p n ζ m) * X) hmem
    rw [← mul_assoc, mul_comm (1 - C (aiNode p n ζ j) * X), mul_assoc, hm]

lemma X_sub_mul_CRevPoly (p n : ℕ) [Fact p.Prime] (ζ : E) (j : Fin (n + 1)) :
    (X - C (aiNode p n ζ j)) * CRevPoly p n ζ j =
      (C (aiNode p n ζ j) * X - 1) * RnumPoly p n ζ := by
  unfold CRevPoly RnumPoly
  by_cases hj : j = 0
  · subst hj; simp
  · simp only [hj, ↓reduceIte]
    have hmem : j ∈ Finset.univ.erase (0 : Fin (n + 1)) :=
      Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
    have hm := Finset.mul_prod_erase (Finset.univ.erase (0 : Fin (n + 1)))
      (fun m => X - C (aiNode p n ζ m)) hmem
    calc
      (X - C (aiNode p n ζ j)) *
          ((1 - C (aiNode p n ζ j) * X) *
            ∏ m ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase j, (X - C (aiNode p n ζ m)))
          = (1 - C (aiNode p n ζ j) * X) *
              ((X - C (aiNode p n ζ j)) *
                ∏ m ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase j, (X - C (aiNode p n ζ m))) := by
            ring
      _ = (1 - C (aiNode p n ζ j) * X) *
            ∏ m ∈ Finset.univ.erase (0 : Fin (n + 1)), (X - C (aiNode p n ζ m)) := by
            rw [hm]
      _ = (C (aiNode p n ζ j) * X - 1) *
            (- ∏ m ∈ Finset.univ.erase (0 : Fin (n + 1)), (X - C (aiNode p n ζ m))) := by
            ring

lemma E1Poly_eval_one_ne_zero {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    (E1Poly p n ζ).eval 1 ≠ 0 := by
  unfold E1Poly
  rw [Polynomial.eval_prod]
  refine Finset.prod_ne_zero_iff.mpr fun m hm => ?_
  have hm0 : m ≠ 0 := Finset.ne_of_mem_erase hm
  simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, mul_one]
  exact sub_ne_zero.mpr (Ne.symm (aiNode_ne_one hpn hn hζ hm0))

lemma E1Poly_eval_neg_one_ne_zero {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    (E1Poly p n ζ).eval (-1) ≠ 0 := by
  unfold E1Poly
  rw [Polynomial.eval_prod]
  refine Finset.prod_ne_zero_iff.mpr fun m _ => ?_
  simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, mul_neg, mul_one, sub_neg_eq_add]
  simpa using one_add_aiNode_mul_ne_zero hpn hn hζ 0 m

lemma E1Poly_eval_aiNode_ne_zero {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) {i : Fin (n + 1)} (hi : i ≠ 0) :
    (E1Poly p n ζ).eval (aiNode p n ζ i) ≠ 0 := by
  unfold E1Poly
  rw [Polynomial.eval_prod]
  refine Finset.prod_ne_zero_iff.mpr fun m _ => ?_
  simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  exact one_sub_aiNode_mul_ne_zero hpn hn hζ (fun ⟨_, hi0⟩ => hi hi0)

lemma E1Poly_eval_zero (p n : ℕ) [Fact p.Prime] (ζ : E) :
    (E1Poly p n ζ).eval 0 = 1 := by
  unfold E1Poly
  rw [Polynomial.eval_prod]
  simp

lemma RnumPoly_eval_zero {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hp_mod : p % 4 = 3)
    (ζ : E) :
    (RnumPoly p n ζ).eval 0 = DeltaVal p n ζ := by
  have hn_odd : ∃ m : ℕ, n = 2 * m + 1 := ⟨n / 2, by omega⟩
  have hεm1 : (-1 : E) ^ n = -1 := by
    rcases hn_odd with ⟨m, rfl⟩
    rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
  unfold RnumPoly
  rw [Polynomial.eval_neg, ← Polynomial.coeff_zero_eq_eval_zero, prod_X_sub_C_coeff_zero]
  have hcard : (Finset.univ.erase (0 : Fin (n + 1))).card = n := by simp
  have hprod : ∏ s ∈ Finset.univ.erase (0 : Fin (n + 1)), aiNode p n ζ s = DeltaVal p n ζ := by
    unfold DeltaVal
    have hm := Finset.mul_prod_erase Finset.univ (aiNode p n ζ) (Finset.mem_univ 0)
    rw [aiNode_zero, one_mul] at hm
    exact hm
  rw [hcard, hεm1, hprod]
  ring

lemma RnumPoly_eval_one (p n : ℕ) [Fact p.Prime] (ζ : E) :
    (RnumPoly p n ζ).eval 1 = -(E1Poly p n ζ).eval 1 := by
  unfold RnumPoly E1Poly
  rw [Polynomial.eval_neg, Polynomial.eval_prod, Polynomial.eval_prod]
  congr 1
  refine Finset.prod_congr rfl fun m _ => by simp

lemma RnumPoly_eval_neg_one {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hp_mod : p % 4 = 3)
    (ζ : E) :
    (RnumPoly p n ζ).eval (-1) = (E1Poly p n ζ).eval (-1) := by
  have hn_odd : ∃ m : ℕ, n = 2 * m + 1 := ⟨n / 2, by omega⟩
  have hεm1 : (-1 : E) ^ n = -1 := by
    rcases hn_odd with ⟨m, rfl⟩
    rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
  unfold RnumPoly E1Poly
  rw [Polynomial.eval_neg, Polynomial.eval_prod, Polynomial.eval_prod]
  have hfac : (∏ m ∈ Finset.univ.erase (0 : Fin (n + 1)), (-1 - aiNode p n ζ m)) =
      (-1 : E) ^ (Finset.univ.erase (0 : Fin (n + 1))).card *
        ∏ m ∈ Finset.univ.erase (0 : Fin (n + 1)), (1 + aiNode p n ζ m) := by
    conv_lhs => arg 2; ext m; rw [show -1 - aiNode p n ζ m = (-1 : E) * (1 + aiNode p n ζ m) by ring]
    rw [Finset.prod_mul_distrib, Finset.prod_const]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one,
    Polynomial.eval_mul, mul_neg, mul_one, sub_neg_eq_add]
  rw [hfac, show (Finset.univ.erase (0 : Fin (n + 1))).card = n by simp, hεm1]
  ring

lemma CBasis_eval_one (p n : ℕ) [Fact p.Prime] (ζ : E) (j : Fin (n + 1)) :
    (CBasis p n ζ j).eval 1 =
      (if j = 0 then -1 else 1) * (E1Poly p n ζ).eval 1 := by
  unfold CBasis E1Poly
  by_cases hj : j = 0
  · subst hj; simp
  · simp only [hj, ↓reduceIte, one_mul, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_one, mul_one]
    have hmem : j ∈ Finset.univ.erase (0 : Fin (n + 1)) :=
      Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
    have hm := Finset.mul_prod_erase (Finset.univ.erase (0 : Fin (n + 1)))
      (fun m => 1 - aiNode p n ζ m) hmem
    exact hm

lemma CBasis_eval_neg_one (p n : ℕ) [Fact p.Prime] (ζ : E) (j : Fin (n + 1)) :
    (CBasis p n ζ j).eval (-1) = -(E1Poly p n ζ).eval (-1) := by
  unfold CBasis E1Poly
  by_cases hj : j = 0
  · subst hj; simp
  · simp only [hj, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_one, mul_neg, mul_one,
      sub_neg_eq_add]
    have hmem : j ∈ Finset.univ.erase (0 : Fin (n + 1)) :=
      Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
    have hm := Finset.mul_prod_erase (Finset.univ.erase (0 : Fin (n + 1)))
      (fun m => 1 + aiNode p n ζ m) hmem
    rw [show (-1 - aiNode p n ζ j) = -(1 + aiNode p n ζ j) by ring, neg_mul, hm]

lemma CBasis_eval_inv_of_ne {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) {r : Fin (n + 1)} (hr : r ≠ 0)
    {j : Fin (n + 1)} (hjr : j ≠ r) :
    (CBasis p n ζ j).eval ((aiNode p n ζ r)⁻¹) = 0 := by
  have har0 := aiNode_ne_zero hpn hn hζ r
  unfold CBasis E1Poly
  by_cases hj : j = 0
  · subst hj
    simp only [↓reduceIte, Polynomial.eval_neg, Polynomial.eval_prod, neg_eq_zero]
    refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩) ?_
    simp [mul_inv_cancel₀ har0]
  · simp only [hj, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_prod]
    have hmem : r ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase j :=
      Finset.mem_erase.mpr ⟨Ne.symm hjr, Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩⟩
    rw [Finset.prod_eq_zero hmem (by simp [mul_inv_cancel₀ har0]), mul_zero]

lemma CBasis_eval_inv_self_ne_zero {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) {r : Fin (n + 1)} (hr : r ≠ 0) :
    (CBasis p n ζ r).eval ((aiNode p n ζ r)⁻¹) ≠ 0 := by
  have har0 := aiNode_ne_zero hpn hn hζ r
  unfold CBasis
  simp only [hr, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_prod]
  refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun m hm => ?_)
  · intro h0
    have heq : (aiNode p n ζ r)⁻¹ = aiNode p n ζ r := sub_eq_zero.mp h0
    have hsq : yiNode p n ζ r = 1 := by
      calc
        yiNode p n ζ r = aiNode p n ζ r * aiNode p n ζ r := by rw [← aiNode_sq hpn ζ r, sq]
        _ = (aiNode p n ζ r)⁻¹ * aiNode p n ζ r := by nth_rw 1 [← heq]
        _ = 1 := inv_mul_cancel₀ har0
    exact yiNode_ne_one hpn hn hζ hr hsq
  · have hmr : m ≠ r := Finset.ne_of_mem_erase hm
    intro h0
    have hmul : aiNode p n ζ m * (aiNode p n ζ r)⁻¹ = 1 := by linear_combination -h0
    have heq : aiNode p n ζ m = aiNode p n ζ r := (mul_inv_eq_one₀ har0).mp hmul
    exact hmr (aiNode_injective hpn hn hζ heq)

lemma E1Poly_eval_inv_eq_zero {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) {r : Fin (n + 1)} (hr : r ≠ 0) :
    (E1Poly p n ζ).eval ((aiNode p n ζ r)⁻¹) = 0 := by
  have h := CBasis_eval_inv_of_ne hpn hn hζ hr (j := 0) (Ne.symm hr)
  unfold CBasis at h
  simpa using h

lemma cCoord_add (p n : ℕ) [Fact p.Prime] (ζ : E) (P Q : E[X]) (j : Fin (n + 1)) :
    cCoord p n ζ (P + Q) j = cCoord p n ζ P j + cCoord p n ζ Q j := by
  unfold cCoord
  by_cases hj : j = 0
  · subst hj; simp only [↓reduceIte, Polynomial.eval_add]; ring
  · simp only [hj, ↓reduceIte, Polynomial.eval_add]; ring

lemma cCoord_sub (p n : ℕ) [Fact p.Prime] (ζ : E) (P Q : E[X]) (j : Fin (n + 1)) :
    cCoord p n ζ (P - Q) j = cCoord p n ζ P j - cCoord p n ζ Q j := by
  unfold cCoord
  by_cases hj : j = 0
  · subst hj; simp only [↓reduceIte, Polynomial.eval_sub]; ring
  · simp only [hj, ↓reduceIte, Polynomial.eval_sub]; ring

lemma cCoord_C_mul (p n : ℕ) [Fact p.Prime] (ζ : E) (a : E) (P : E[X]) (j : Fin (n + 1)) :
    cCoord p n ζ (C a * P) j = a * cCoord p n ζ P j := by
  unfold cCoord
  by_cases hj : j = 0
  · subst hj; simp only [↓reduceIte, Polynomial.eval_mul, Polynomial.eval_C]; ring
  · simp only [hj, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_C]; ring

lemma cCoord_sum {ι : Type*} (p n : ℕ) [Fact p.Prime] (ζ : E)
    (S : Finset ι) (f : ι → E[X]) (j : Fin (n + 1)) :
    cCoord p n ζ (∑ i ∈ S, f i) j = ∑ i ∈ S, cCoord p n ζ (f i) j := by
  classical
  induction S using Finset.induction_on with
  | empty => unfold cCoord; by_cases hj : j = 0 <;> simp [hj]
  | @insert a T ha ih => rw [Finset.sum_insert ha, cCoord_add, ih, Finset.sum_insert ha]

lemma cCoord_CBasis {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) (k j : Fin (n + 1)) :
    cCoord p n ζ (CBasis p n ζ k) j = if k = j then 1 else 0 := by
  have h1 := E1Poly_eval_one_ne_zero hpn hn hζ
  have hm1 := E1Poly_eval_neg_one_ne_zero hpn hn hζ
  unfold cCoord
  by_cases hj : j = 0
  · subst hj
    simp only [↓reduceIte, CBasis_eval_one, CBasis_eval_neg_one]
    by_cases hk : k = 0
    · subst hk; simp only [↓reduceIte]; field_simp [h1, hm1]; norm_num
    · simp only [hk, ↓reduceIte]; field_simp [h1, hm1]; ring
  · simp only [hj, ↓reduceIte]
    by_cases hkj : k = j
    · subst hkj
      simp only [↓reduceIte, div_self (CBasis_eval_inv_self_ne_zero hpn hn hζ hj)]
    · simp only [hkj, ↓reduceIte, CBasis_eval_inv_of_ne hpn hn hζ hj hkj, zero_div]

/-- Exact basis decomposition `P = ∑_{j=0}^n cCoord(P)_j * CBasis_j` for every `P` of degree `≤ n`. -/
lemma CBasis_spanning {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) {P : E[X]} (hdeg : P.natDegree ≤ n) :
    P = ∑ j : Fin (n + 1), C (cCoord p n ζ P j) * CBasis p n ζ j := by
  let D : E[X] := P - ∑ j : Fin (n + 1), C (cCoord p n ζ P j) * CBasis p n ζ j
  suffices hD : D = 0 by exact sub_eq_zero.mp hD
  have hD_deg : D.natDegree ≤ n := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le hdeg ?_)
    refine poly_natDegree_sum_le _ _ n fun j _ => ?_
    exact le_trans (Polynomial.natDegree_C_mul_le _ _) (CBasis_natDegree_le p n ζ j)
  have hD_coord : ∀ j : Fin (n + 1), cCoord p n ζ D j = 0 := fun j => by
    dsimp only [D]
    rw [cCoord_sub, cCoord_sum]
    simp_rw [cCoord_C_mul, cCoord_CBasis hpn hn hζ]
    simp
  have hD_inv : ∀ r : Fin (n + 1), r ≠ 0 → D.eval ((aiNode p n ζ r)⁻¹) = 0 := fun r hr => by
    have hc := hD_coord r
    unfold cCoord at hc
    simp only [hr, ↓reduceIte] at hc
    exact (div_eq_zero_iff.mp hc).resolve_right (CBasis_eval_inv_self_ne_zero hpn hn hζ hr)
  have hE1_1 := E1Poly_eval_one_ne_zero hpn hn hζ
  let c : E := D.eval 1 / (E1Poly p n ζ).eval 1
  let D_sub : E[X] := D - C c * E1Poly p n ζ
  have hDsub_deg : D_sub.natDegree ≤ n := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le hD_deg ?_)
    exact le_trans (Polynomial.natDegree_C_mul_le _ _) (E1Poly_natDegree_le p n ζ)
  have hDsub_zero : D_sub = 0 := by
    refine poly_eq_zero_of_natDegree_le_of_eval_fin hDsub_deg
      (fun i => (aiNode p n ζ i)⁻¹)
      (fun i j h => aiNode_injective hpn hn hζ (inv_injective h)) fun i => ?_
    dsimp only [D_sub]
    rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
    by_cases hi : i = 0
    · subst hi
      simp only [aiNode_zero, inv_one]
      dsimp only [c]
      rw [div_mul_cancel₀ _ hE1_1, sub_self]
    · rw [hD_inv i hi, E1Poly_eval_inv_eq_zero hpn hn hζ hi, mul_zero, sub_zero]
  have hD_eq : D = C (-c) * CBasis p n ζ 0 := by
    have h1 : D = C c * E1Poly p n ζ := sub_eq_zero.mp hDsub_zero
    rw [h1]
    unfold CBasis
    simp only [↓reduceIte, map_neg, neg_mul, mul_neg, neg_neg]
  have hc0 := hD_coord 0
  rw [hD_eq, cCoord_C_mul, cCoord_CBasis hpn hn hζ 0 0] at hc0
  simp only [↓reduceIte, mul_one, neg_eq_zero] at hc0
  rw [hD_eq, hc0, neg_zero, map_zero, zero_mul]

lemma CBasis_eval_aiNode_of_ne_zero {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) {i : Fin (n + 1)} (hi : i ≠ 0) (j : Fin (n + 1)) :
    (CBasis p n ζ j).eval (aiNode p n ζ i) =
      - KMat p n ζ i j * (E1Poly p n ζ).eval (aiNode p n ζ i) := by
  unfold KMat
  simp only [Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, neg_zero, zero_mul]
    unfold CBasis
    simp only [hi, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_self, zero_mul]
  · simp only [hij, ↓reduceIte]
    have h1_sub : 1 - aiNode p n ζ j * aiNode p n ζ i ≠ 0 := by
      rw [mul_comm]
      exact one_sub_aiNode_mul_ne_zero hpn hn hζ (fun ⟨hi0, _⟩ => hi hi0)
    have hmul := congrArg (Polynomial.eval (aiNode p n ζ i)) (one_sub_mul_CBasis p n ζ j)
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_C,
      Polynomial.eval_X] at hmul
    rw [mul_comm, ← eq_div_iff h1_sub] at hmul
    rw [hmul, mul_comm (aiNode p n ζ j) (aiNode p n ζ i)]
    ring

lemma E1Poly_eval_inv_mul_pow {p n : ℕ} [Fact p.Prime] (ζ : E) {w : E} (hw : w ≠ 0) :
    w ^ n * (E1Poly p n ζ).eval (w⁻¹) = -(RnumPoly p n ζ).eval w := by
  unfold E1Poly RnumPoly
  rw [Polynomial.eval_neg, neg_neg, Polynomial.eval_prod, Polynomial.eval_prod]
  have hcard : n = (Finset.univ.erase (0 : Fin (n + 1))).card := by simp
  conv_lhs => arg 1; rw [hcard]
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun m _ => ?_
  simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  field_simp [hw]

lemma RnumPoly_eval_inv_mul_pow {p n : ℕ} [Fact p.Prime] (ζ : E) {w : E} (hw : w ≠ 0) :
    w ^ n * (RnumPoly p n ζ).eval (w⁻¹) = -(E1Poly p n ζ).eval w := by
  unfold RnumPoly E1Poly
  rw [Polynomial.eval_neg, mul_neg, neg_inj, Polynomial.eval_prod, Polynomial.eval_prod]
  have hcard : n = (Finset.univ.erase (0 : Fin (n + 1))).card := by simp
  conv_lhs => arg 1; rw [hcard]
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun m _ => ?_
  simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  field_simp [hw]

lemma CRevPoly_eval_eq {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n) (ζ : E) (j : Fin (n + 1))
    {u : E} (hu : u ≠ 0) :
    (CRevPoly p n ζ j).eval u = u ^ n * (CBasis p n ζ j).eval (u⁻¹) := by
  unfold CRevPoly CBasis
  by_cases hj : j = 0
  · subst hj
    simp only [↓reduceIte, Polynomial.eval_neg, mul_neg]
    rw [E1Poly_eval_inv_mul_pow ζ hu, neg_neg]
  · simp only [hj, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_prod]
    have hcard : ((Finset.univ.erase (0 : Fin (n + 1))).erase j).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)]
      simp
    have hpow : u ^ n = u * u ^ ((Finset.univ.erase (0 : Fin (n + 1))).erase j).card := by
      rw [hcard, ← pow_succ', Nat.sub_add_cancel hn]
    rw [hpow]
    calc
      (1 - aiNode p n ζ j * u) *
          (∏ x ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase j, (u - aiNode p n ζ x))
          = (u * (u⁻¹ - aiNode p n ζ j)) *
              (u ^ ((Finset.univ.erase (0 : Fin (n + 1))).erase j).card *
                ∏ x ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase j,
                  (1 - aiNode p n ζ x * u⁻¹)) := by
            congr 1
            · field_simp [hu]
            · rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl fun m _ => by field_simp [hu]
      _ = _ := by ring

def GwPoly (p n : ℕ) [Fact p.Prime] (ζ : E) (w : E) : E[X] :=
  (C w - X) *
    (C ((RnumPoly p n ζ).eval w) * RnumPoly p n ζ -
      C ((E1Poly p n ζ).eval w) * E1Poly p n ζ)

lemma exists_JwPoly {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    (hp_mod : p % 4 = 3) (ζ : E) (w : E) :
    ∃ J : E[X], (1 - C w * X) * J = GwPoly p n ζ w ∧ J.natDegree ≤ n := by
  have hn_odd : ∃ m : ℕ, n = 2 * m + 1 := ⟨n / 2, by omega⟩
  have hεm1 : (-1 : E) ^ n = -1 := by
    rcases hn_odd with ⟨m, rfl⟩
    rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
  refine exists_quo_one_sub_C_mul_X ?_ ?_ ?_
  · intro hw
    subst hw
    unfold GwPoly
    rw [map_zero, zero_sub, neg_mul, Polynomial.natDegree_neg, E1Poly_eval_zero,
      RnumPoly_eval_zero hpn hp_mod ζ, map_one, one_mul]
    set Diff : E[X] := C (DeltaVal p n ζ) * RnumPoly p n ζ - E1Poly p n ζ
    have hDiff_deg : Diff.natDegree ≤ n - 1 := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro N hN
      have hle_n : Diff.natDegree ≤ n := by
        refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (E1Poly_natDegree_le p n ζ))
        exact le_trans (Polynomial.natDegree_C_mul_le _ _) (le_of_eq (RnumPoly_natDegree p n ζ))
      rcases eq_or_lt_of_le (show n ≤ N by omega) with rfl | hgt
      · dsimp only [Diff]
        rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        have hR_top : (RnumPoly p n ζ).coeff n = -1 := by
          unfold RnumPoly
          rw [Polynomial.coeff_neg]
          have hc := prod_X_sub_C_coeff_card (Finset.univ.erase (0 : Fin (n + 1))) (aiNode p n ζ)
          simpa using congrArg Neg.neg hc
        have hE_top : (E1Poly p n ζ).coeff n = -DeltaVal p n ζ := by
          unfold E1Poly
          have hcard : (Finset.univ.erase (0 : Fin (n + 1))).card = n := by simp
          have hc := prod_one_sub_C_mul_X_coeff_card
            (Finset.univ.erase (0 : Fin (n + 1))) (aiNode p n ζ)
          rw [hcard, hεm1] at hc
          rw [hc]
          have hprod : ∏ s ∈ Finset.univ.erase (0 : Fin (n + 1)), aiNode p n ζ s =
              DeltaVal p n ζ := by
            unfold DeltaVal
            have hm := Finset.mul_prod_erase Finset.univ (aiNode p n ζ) (Finset.mem_univ 0)
            rw [aiNode_zero, one_mul] at hm
            exact hm
          rw [hprod]; ring
        rw [hR_top, hE_top]; ring
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hle_n hgt)
    have hm := Polynomial.natDegree_mul_le (p := X) (q := Diff)
    rw [Polynomial.natDegree_X] at hm
    omega
  · unfold GwPoly
    have h1 : (C w - X).natDegree ≤ 1 := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) (by simp))
    have h2 : (C ((RnumPoly p n ζ).eval w) * RnumPoly p n ζ -
        C ((E1Poly p n ζ).eval w) * E1Poly p n ζ).natDegree ≤ n := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
      · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (le_of_eq (RnumPoly_natDegree p n ζ))
      · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (E1Poly_natDegree_le p n ζ)
    have hm := Polynomial.natDegree_mul_le (p := C w - X)
      (q := C ((RnumPoly p n ζ).eval w) * RnumPoly p n ζ - C ((E1Poly p n ζ).eval w) * E1Poly p n ζ)
    omega
  · intro hw
    unfold GwPoly
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
    apply mul_left_cancel₀ (pow_ne_zero n hw)
    rw [mul_zero]
    calc
      w ^ n * ((w - w⁻¹) *
          ((RnumPoly p n ζ).eval w * (RnumPoly p n ζ).eval (w⁻¹) -
            (E1Poly p n ζ).eval w * (E1Poly p n ζ).eval (w⁻¹)))
          = (w - w⁻¹) *
              ((RnumPoly p n ζ).eval w * (w ^ n * (RnumPoly p n ζ).eval (w⁻¹)) -
                (E1Poly p n ζ).eval w * (w ^ n * (E1Poly p n ζ).eval (w⁻¹))) := by ring
      _ = 0 := by
            rw [RnumPoly_eval_inv_mul_pow ζ hw, E1Poly_eval_inv_mul_pow ζ hw]
            ring

def JwPoly {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    (hp_mod : p % 4 = 3) (ζ : E) (w : E) : E[X] :=
  Classical.choose (exists_JwPoly hpn hn hp_mod ζ w)

lemma JwPoly_mul {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    (hp_mod : p % 4 = 3) (ζ : E) (w : E) :
    (1 - C w * X) * JwPoly hpn hn hp_mod ζ w = GwPoly p n ζ w :=
  (Classical.choose_spec (exists_JwPoly hpn hn hp_mod ζ w)).1

lemma JwPoly_natDegree_le {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    (hp_mod : p % 4 = 3) (ζ : E) (w : E) :
    (JwPoly hpn hn hp_mod ζ w).natDegree ≤ n :=
  (Classical.choose_spec (exists_JwPoly hpn hn hp_mod ζ w)).2

lemma JwPoly_eval_one {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    (hp_mod : p % 4 = 3) (ζ : E) (w : E) :
    (JwPoly hpn hn hp_mod ζ w).eval 1 =
      (E1Poly p n ζ).eval 1 * ((RnumPoly p n ζ).eval w + (E1Poly p n ζ).eval w) := by
  by_cases hw1 : w = 1
  · subst hw1
    have hmul := JwPoly_mul hpn hn hp_mod ζ 1
    unfold GwPoly at hmul
    rw [map_one, one_mul, RnumPoly_eval_one] at hmul
    have hfac : (1 - X) * JwPoly hpn hn hp_mod ζ 1 =
        (1 - X) * (-C ((E1Poly p n ζ).eval 1) * (RnumPoly p n ζ + E1Poly p n ζ)) := by
      rw [hmul, map_neg]; ring
    have hJ := mul_left_cancel₀ (one_sub_X_ne_zero_poly (E := E)) hfac
    rw [hJ]
    simp [RnumPoly_eval_one]
  · have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw1)
    apply mul_left_cancel₀ h1w
    have hev := congrArg (Polynomial.eval 1) (JwPoly_mul hpn hn hp_mod ζ w)
    unfold GwPoly at hev
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_C,
      Polynomial.eval_X, mul_one, RnumPoly_eval_one] at hev
    linear_combination hev

lemma JwPoly_eval_neg_one {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    (hp_mod : p % 4 = 3) (ζ : E) (w : E) :
    (JwPoly hpn hn hp_mod ζ w).eval (-1) =
      (E1Poly p n ζ).eval (-1) * ((RnumPoly p n ζ).eval w - (E1Poly p n ζ).eval w) := by
  by_cases hwm1 : w = -1
  · subst hwm1
    have hmul := JwPoly_mul hpn hn hp_mod ζ (-1)
    unfold GwPoly at hmul
    rw [RnumPoly_eval_neg_one hpn hp_mod ζ] at hmul
    have hfac : (1 + X) * JwPoly hpn hn hp_mod ζ (-1) =
        (1 + X) * (-C ((E1Poly p n ζ).eval (-1)) * (RnumPoly p n ζ - E1Poly p n ζ)) := by
      have h1 : (1 - C (-1 : E) * X : E[X]) = 1 + X := by rw [map_neg, map_one]; ring
      rw [← h1, hmul, map_neg, map_one]; ring
    have hJ := mul_left_cancel₀ (one_add_X_ne_zero_poly (E := E)) hfac
    rw [hJ]
    simp [RnumPoly_eval_neg_one hpn hp_mod ζ]
  · have h1w : 1 + w ≠ 0 := fun h => hwm1 (by linear_combination h)
    apply mul_left_cancel₀ h1w
    have hev := congrArg (Polynomial.eval (-1)) (JwPoly_mul hpn hn hp_mod ζ w)
    unfold GwPoly at hev
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_C,
      Polynomial.eval_X, mul_neg, mul_one, sub_neg_eq_add,
      RnumPoly_eval_neg_one hpn hp_mod ζ] at hev
    linear_combination hev

lemma cCoord_JwPoly_zero {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    (hp_mod : p % 4 = 3) {ζ : E} (hζ : IsPrimitiveRoot ζ p) (w : E) :
    cCoord p n ζ (JwPoly hpn hn hp_mod ζ w) 0 = -(RnumPoly p n ζ).eval w := by
  have h1 := E1Poly_eval_one_ne_zero hpn hn hζ
  have hm1 := E1Poly_eval_neg_one_ne_zero hpn hn hζ
  unfold cCoord
  simp only [↓reduceIte, JwPoly_eval_one, JwPoly_eval_neg_one]
  field_simp [h1, hm1]
  ring

lemma sum_erase_zero_cCoord_JwPoly {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    (hp_mod : p % 4 = 3) {ζ : E} (hζ : IsPrimitiveRoot ζ p) (w : E) :
    ∑ r ∈ Finset.univ.erase (0 : Fin (n + 1)), cCoord p n ζ (JwPoly hpn hn hp_mod ζ w) r =
      (E1Poly p n ζ).eval w := by
  have hspan := CBasis_spanning hpn hn hζ (JwPoly_natDegree_le hpn hn hp_mod ζ w)
  have hev1 := congrArg (Polynomial.eval 1) hspan
  rw [poly_eval_sum, Finset.add_sum_erase _ _ (Finset.mem_univ 0) |> Eq.symm] at hev1
  simp only [Polynomial.eval_mul, Polynomial.eval_C, CBasis_eval_one, ↓reduceIte] at hev1
  have hrest :
      (∑ x ∈ Finset.univ.erase (0 : Fin (n + 1)),
        cCoord p n ζ (JwPoly hpn hn hp_mod ζ w) x *
          ((if x = 0 then (-1 : E) else 1) * (E1Poly p n ζ).eval 1)) =
      (E1Poly p n ζ).eval 1 *
        ∑ x ∈ Finset.univ.erase (0 : Fin (n + 1)),
          cCoord p n ζ (JwPoly hpn hn hp_mod ζ w) x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx0 : x ≠ 0 := Finset.ne_of_mem_erase hx
    simp only [hx0, ↓reduceIte, one_mul, mul_comm]
  rw [hrest, JwPoly_eval_one, cCoord_JwPoly_zero hpn hn hp_mod hζ w] at hev1
  apply mul_left_cancel₀ (E1Poly_eval_one_ne_zero hpn hn hζ)
  linear_combination -hev1

/-- Core exact identity: `K *ᵥ cCoord(Jw(w)) = (CBasis_i(w))_{i=0}^n` for ALL `w : E`. -/
lemma KMat_mulVec_cCoord_JwPoly {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    (hp_mod : p % 4 = 3) {ζ : E} (hζ : IsPrimitiveRoot ζ p) (w : E) (i : Fin (n + 1)) :
    (KMat p n ζ *ᵥ fun j => cCoord p n ζ (JwPoly hpn hn hp_mod ζ w) j) i =
      (CBasis p n ζ i).eval w := by
  by_cases hi0 : i = 0
  · subst hi0
    unfold KMat CBasis
    simp only [mulVec, dotProduct, Matrix.of_apply, ↓reduceIte, Polynomial.eval_neg]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 1)))]
    simp only [↓reduceIte, zero_mul, zero_add]
    have hterm : ∀ r ∈ Finset.univ.erase (0 : Fin (n + 1)),
        (if (0 : Fin (n + 1)) = r then (0 : E)
         else (aiNode p n ζ r - aiNode p n ζ 0) / (1 - aiNode p n ζ 0 * aiNode p n ζ r)) *
          cCoord p n ζ (JwPoly hpn hn hp_mod ζ w) r =
        - cCoord p n ζ (JwPoly hpn hn hp_mod ζ w) r := by
      intro r hr
      have hr0 : r ≠ 0 := Finset.ne_of_mem_erase hr
      have h0r : (0 : Fin (n + 1)) ≠ r := Ne.symm hr0
      have hsub : 1 - aiNode p n ζ r ≠ 0 :=
        sub_ne_zero.mpr (Ne.symm (aiNode_ne_one hpn hn hζ hr0))
      simp only [h0r, ↓reduceIte, aiNode_zero, one_mul]
      field_simp [hsub]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib,
      sum_erase_zero_cCoord_JwPoly hpn hn hp_mod hζ w]
  · -- Row `i ≠ 0`: first relate `(JwPoly w).eval (a_i)` to `(KMat *ᵥ cCoord (JwPoly w)) i`
    have hE1_ai := E1Poly_eval_aiNode_ne_zero hpn hn hζ hi0
    have hJ_eval_ai :
        (JwPoly hpn hn hp_mod ζ w).eval (aiNode p n ζ i) =
          -(E1Poly p n ζ).eval (aiNode p n ζ i) *
            (KMat p n ζ *ᵥ fun j => cCoord p n ζ (JwPoly hpn hn hp_mod ζ w) j) i := by
      have hspan := congrArg (Polynomial.eval (aiNode p n ζ i))
        (CBasis_spanning hpn hn hζ (JwPoly_natDegree_le hpn hn hp_mod ζ w))
      rw [poly_eval_sum] at hspan
      rw [hspan]
      simp only [Polynomial.eval_mul, Polynomial.eval_C,
        CBasis_eval_aiNode_of_ne_zero hpn hn hζ hi0, mulVec, dotProduct]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hR_ai : (RnumPoly p n ζ).eval (aiNode p n ζ i) = 0 := by
      unfold RnumPoly
      rw [Polynomial.eval_neg, Polynomial.eval_prod, neg_eq_zero]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩) (by simp)
    by_cases h1_wa : 1 - w * aiNode p n ζ i ≠ 0
    · apply mul_left_cancel₀ h1_wa
      apply mul_left_cancel₀ hE1_ai
      have hev := congrArg (Polynomial.eval (aiNode p n ζ i)) (JwPoly_mul hpn hn hp_mod ζ w)
      unfold GwPoly at hev
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_C,
        Polynomial.eval_X, hR_ai, mul_zero, zero_sub] at hev
      rw [hJ_eval_ai] at hev
      have hCB := congrArg (Polynomial.eval w) (one_sub_mul_CBasis p n ζ i)
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_C,
        Polynomial.eval_X] at hCB
      linear_combination -hev - (E1Poly p n ζ).eval (aiNode p n ζ i) * hCB
    · -- `1 - w * a_i = 0`, i.e., `w = (a_i)⁻¹`
      rw [Classical.not_not] at h1_wa
      have hai0 := aiNode_ne_zero hpn hn hζ i
      have hw_eq : w = (aiNode p n ζ i)⁻¹ := by
        apply eq_inv_of_mul_eq_one_left
        linear_combination -h1_wa
      subst hw_eq
      have hmul := JwPoly_mul hpn hn hp_mod ζ ((aiNode p n ζ i)⁻¹)
      unfold GwPoly at hmul
      rw [E1Poly_eval_inv_eq_zero hpn hn hζ hi0, map_zero, zero_mul, sub_zero] at hmul
      have hlin_L : (1 - C ((aiNode p n ζ i)⁻¹) * X : E[X]) =
          (X - C (aiNode p n ζ i)) * C (-(aiNode p n ζ i)⁻¹) := by
        rw [sub_mul, mul_comm X _, ← C_mul]
        have h1 : aiNode p n ζ i * -(aiNode p n ζ i)⁻¹ = -1 := by field_simp [hai0]
        rw [h1]
        simp only [map_neg, map_one]
        ring
      have hR_split : RnumPoly p n ζ =
          (X - C (aiNode p n ζ i)) *
            (- ∏ m ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase i,
              (X - C (aiNode p n ζ m))) := by
        unfold RnumPoly
        have hmem : i ∈ Finset.univ.erase (0 : Fin (n + 1)) :=
          Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩
        rw [← Finset.mul_prod_erase _ _ hmem]
        ring
      have hcancel_poly :
          C (-(aiNode p n ζ i)⁻¹) * JwPoly hpn hn hp_mod ζ ((aiNode p n ζ i)⁻¹) =
            (C ((aiNode p n ζ i)⁻¹) - X) *
              C ((RnumPoly p n ζ).eval ((aiNode p n ζ i)⁻¹)) *
              (- ∏ m ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase i,
                (X - C (aiNode p n ζ m))) := by
        apply mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero (aiNode p n ζ i))
        have hL : (X - C (aiNode p n ζ i)) *
            (C (-(aiNode p n ζ i)⁻¹) * JwPoly hpn hn hp_mod ζ ((aiNode p n ζ i)⁻¹)) =
            (1 - C ((aiNode p n ζ i)⁻¹) * X) *
              JwPoly hpn hn hp_mod ζ ((aiNode p n ζ i)⁻¹) := by
          rw [← mul_assoc, ← hlin_L]
        rw [hL, hmul, hR_split]
        ring
      have hev_ai := congrArg (Polynomial.eval (aiNode p n ζ i)) hcancel_poly
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_neg, Polynomial.eval_prod] at hev_ai
      rw [hJ_eval_ai] at hev_ai
      have hR_inv_eval :
          (RnumPoly p n ζ).eval ((aiNode p n ζ i)⁻¹) =
            -((aiNode p n ζ i)⁻¹ - aiNode p n ζ i) *
              ∏ m ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase i,
                ((aiNode p n ζ i)⁻¹ - aiNode p n ζ m) := by
        have hev := congrArg (Polynomial.eval ((aiNode p n ζ i)⁻¹)) hR_split
        simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
          Polynomial.eval_neg, Polynomial.eval_prod] at hev
        rw [hev]; ring
      have hpair :
          (∏ m ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase i,
              ((aiNode p n ζ i)⁻¹ - aiNode p n ζ m)) *
            (∏ m ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase i,
              (aiNode p n ζ i - aiNode p n ζ m)) =
          (∏ m ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase i,
              (1 - aiNode p n ζ m * aiNode p n ζ i)) *
            (∏ m ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase i,
              (1 - aiNode p n ζ m * (aiNode p n ζ i)⁻¹)) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun m _ => by field_simp [hai0]
      have hE1_split : (E1Poly p n ζ).eval (aiNode p n ζ i) =
          (1 - (aiNode p n ζ i) ^ 2) *
            ∏ m ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase i,
              (1 - aiNode p n ζ m * aiNode p n ζ i) := by
        unfold E1Poly
        rw [Polynomial.eval_prod]
        have hmem : i ∈ Finset.univ.erase (0 : Fin (n + 1)) :=
          Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩
        rw [← Finset.mul_prod_erase _ _ hmem]
        simp [sq]
      have hCB_split : (CBasis p n ζ i).eval ((aiNode p n ζ i)⁻¹) =
          ((aiNode p n ζ i)⁻¹ - aiNode p n ζ i) *
            ∏ m ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase i,
              (1 - aiNode p n ζ m * (aiNode p n ζ i)⁻¹) := by
        unfold CBasis
        simp [hi0, Polynomial.eval_prod]
      rw [hR_inv_eval] at hev_ai
      have hrhs_eq :
          ((aiNode p n ζ i)⁻¹ - aiNode p n ζ i) *
            (-((aiNode p n ζ i)⁻¹ - aiNode p n ζ i) *
              ∏ m ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase i,
                ((aiNode p n ζ i)⁻¹ - aiNode p n ζ m)) *
            -(∏ m ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase i,
                (aiNode p n ζ i - aiNode p n ζ m)) =
          (aiNode p n ζ i)⁻¹ * (E1Poly p n ζ).eval (aiNode p n ζ i) *
            (CBasis p n ζ i).eval ((aiNode p n ζ i)⁻¹) := by
        calc
          ((aiNode p n ζ i)⁻¹ - aiNode p n ζ i) *
              (-((aiNode p n ζ i)⁻¹ - aiNode p n ζ i) *
                ∏ m ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase i,
                  ((aiNode p n ζ i)⁻¹ - aiNode p n ζ m)) *
              -(∏ m ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase i,
                  (aiNode p n ζ i - aiNode p n ζ m))
              = ((aiNode p n ζ i)⁻¹ - aiNode p n ζ i) ^ 2 *
                  ((∏ m ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase i,
                      ((aiNode p n ζ i)⁻¹ - aiNode p n ζ m)) *
                    (∏ m ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase i,
                      (aiNode p n ζ i - aiNode p n ζ m))) := by ring
          _ = ((aiNode p n ζ i)⁻¹ * (1 - (aiNode p n ζ i) ^ 2)) *
                ((aiNode p n ζ i)⁻¹ - aiNode p n ζ i) *
                ((∏ m ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase i,
                    (1 - aiNode p n ζ m * aiNode p n ζ i)) *
                  (∏ m ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase i,
                    (1 - aiNode p n ζ m * (aiNode p n ζ i)⁻¹))) := by
                rw [hpair]
                congr 1
                field_simp [hai0]
          _ = _ := by rw [hE1_split, hCB_split]; ring
      rw [hrhs_eq] at hev_ai
      apply mul_left_cancel₀ (mul_ne_zero (inv_ne_zero hai0) hE1_ai)
      linear_combination hev_ai

/-- Explicit inverse matrix `K⁻¹` of Vsemirnov's skew-symmetric Cauchy matrix `K`. -/
def KInvMat {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    (hp_mod : p % 4 = 3) (ζ : E) : Matrix (Fin (n + 1)) (Fin (n + 1)) E :=
  Matrix.of fun j k =>
    if k = 0 then
      -(cCoord p n ζ (JwPoly hpn hn hp_mod ζ 1) j / (E1Poly p n ζ).eval 1 +
        cCoord p n ζ (JwPoly hpn hn hp_mod ζ (-1)) j / (E1Poly p n ζ).eval (-1)) / 2
    else
      cCoord p n ζ (JwPoly hpn hn hp_mod ζ ((aiNode p n ζ k)⁻¹)) j /
        (CBasis p n ζ k).eval ((aiNode p n ζ k)⁻¹)

lemma KMat_mul_KInvMat {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    (hp_mod : p % 4 = 3) {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    KMat p n ζ * KInvMat hpn hn hp_mod ζ = 1 := by
  ext i k
  have hcol : (KMat p n ζ * KInvMat hpn hn hp_mod ζ) i k =
      (KMat p n ζ *ᵥ fun j => KInvMat hpn hn hp_mod ζ j k) i := rfl
  rw [hcol]
  by_cases hk0 : k = 0
  · subst hk0
    have hvec : (fun j => KInvMat hpn hn hp_mod ζ j 0) =
        (-(2 * (E1Poly p n ζ).eval 1)⁻¹) •
          (fun j => cCoord p n ζ (JwPoly hpn hn hp_mod ζ 1) j) +
        (-(2 * (E1Poly p n ζ).eval (-1))⁻¹) •
          (fun j => cCoord p n ζ (JwPoly hpn hn hp_mod ζ (-1)) j) := by
      ext j
      simp only [KInvMat, Matrix.of_apply, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [E1Poly_eval_one_ne_zero hpn hn hζ, E1Poly_eval_neg_one_ne_zero hpn hn hζ]
      ring
    rw [hvec, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      KMat_mulVec_cCoord_JwPoly hpn hn hp_mod hζ 1 i,
      KMat_mulVec_cCoord_JwPoly hpn hn hp_mod hζ (-1) i,
      CBasis_eval_one, CBasis_eval_neg_one]
    have h1 := E1Poly_eval_one_ne_zero hpn hn hζ
    have hm1 := E1Poly_eval_neg_one_ne_zero hpn hn hζ
    by_cases hi0 : i = 0
    · subst hi0
      simp only [↓reduceIte, Matrix.one_apply_eq]
      field_simp [h1, hm1]; norm_num
    · simp only [hi0, ↓reduceIte, Matrix.one_apply_ne hi0]
      field_simp [h1, hm1]; ring
  · have hvec : (fun j => KInvMat hpn hn hp_mod ζ j k) =
        ((CBasis p n ζ k).eval ((aiNode p n ζ k)⁻¹))⁻¹ •
          (fun j => cCoord p n ζ (JwPoly hpn hn hp_mod ζ ((aiNode p n ζ k)⁻¹)) j) := by
      ext j
      simp only [KInvMat, Matrix.of_apply, hk0, ↓reduceIte, Pi.smul_apply, smul_eq_mul,
        div_eq_inv_mul]
    rw [hvec, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
      KMat_mulVec_cCoord_JwPoly hpn hn hp_mod hζ ((aiNode p n ζ k)⁻¹) i]
    by_cases hik : i = k
    · subst hik
      simp only [Matrix.one_apply_eq]
      exact inv_mul_cancel₀ (CBasis_eval_inv_self_ne_zero hpn hn hζ hk0)
    · simp only [Matrix.one_apply_ne hik, CBasis_eval_inv_of_ne hpn hn hζ hk0 hik, mul_zero]

lemma KInvMat_mul_KMat {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    (hp_mod : p % 4 = 3) {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    KInvMat hpn hn hp_mod ζ * KMat p n ζ = 1 :=
  mul_eq_one_comm.mp (KMat_mul_KInvMat hpn hn hp_mod hζ)

lemma KInvMat_transpose {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    (hp_mod : p % 4 = 3) {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    (KInvMat hpn hn hp_mod ζ)ᵀ = -KInvMat hpn hn hp_mod ζ := by
  have ht := congrArg Matrix.transpose (KInvMat_mul_KMat hpn hn hp_mod hζ)
  rw [Matrix.transpose_mul, KMat_transpose, Matrix.transpose_one, Matrix.neg_mul] at ht
  have h1 : KMat p n ζ * (KInvMat hpn hn hp_mod ζ)ᵀ = -1 := by
    ext i j
    have h := congrArg (fun M => M i j) ht
    simp only [Matrix.neg_apply, Matrix.one_apply] at h ⊢
    linear_combination -h
  calc
    (KInvMat hpn hn hp_mod ζ)ᵀ
        = (KInvMat hpn hn hp_mod ζ * KMat p n ζ) * (KInvMat hpn hn hp_mod ζ)ᵀ := by
          rw [KInvMat_mul_KMat hpn hn hp_mod hζ, Matrix.one_mul]
    _ = KInvMat hpn hn hp_mod ζ * (KMat p n ζ * (KInvMat hpn hn hp_mod ζ)ᵀ) :=
          Matrix.mul_assoc _ _ _
    _ = -KInvMat hpn hn hp_mod ζ := by rw [h1, Matrix.mul_neg, Matrix.mul_one]

/-- **Lemma 4.1** in polynomial form: exact action of `K⁻¹` on `(CBasis_i(w))_{i=0}^n`,
giving both `(K⁻¹ CBasis(w))_0 = -RnumPoly(w)` (`eq:e0-Kinv-ku-true`) and the two-point
skew-symmetric kernel `(1 - z w) CBasis(z)ᵀ K⁻¹ CBasis(w) = Gw(w)(z)` (`eq:schur-kernel`). -/
theorem KInvMat_mulVec_CBasis_eval {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    (hp_mod : p % 4 = 3) {ζ : E} (hζ : IsPrimitiveRoot ζ p) (w : E) :
    (KInvMat hpn hn hp_mod ζ *ᵥ fun i => (CBasis p n ζ i).eval w) =
      fun j => cCoord p n ζ (JwPoly hpn hn hp_mod ζ w) j := by
  have hv : (fun i => (CBasis p n ζ i).eval w) =
      KMat p n ζ *ᵥ fun j => cCoord p n ζ (JwPoly hpn hn hp_mod ζ w) j := by
    ext i; exact (KMat_mulVec_cCoord_JwPoly hpn hn hp_mod hζ w i).symm
  rw [hv, Matrix.mulVec_mulVec, KInvMat_mul_KMat hpn hn hp_mod hζ, Matrix.one_mulVec]

theorem KInvMat_e0_CBasis_eval {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    (hp_mod : p % 4 = 3) {ζ : E} (hζ : IsPrimitiveRoot ζ p) (w : E) :
    dotProduct (Pi.single 0 (1 : E))
      (KInvMat hpn hn hp_mod ζ *ᵥ fun i => (CBasis p n ζ i).eval w) =
      -(RnumPoly p n ζ).eval w := by
  rw [single_one_dotProduct, KInvMat_mulVec_CBasis_eval hpn hn hp_mod hζ w]
  exact cCoord_JwPoly_zero hpn hn hp_mod hζ w

theorem KInvMat_two_point_CBasis_eval {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    (hp_mod : p % 4 = 3) {ζ : E} (hζ : IsPrimitiveRoot ζ p) (z w : E) :
    (1 - z * w) *
      dotProduct (fun l => (CBasis p n ζ l).eval z)
        (KInvMat hpn hn hp_mod ζ *ᵥ fun i => (CBasis p n ζ i).eval w) =
      (w - z) *
        ((RnumPoly p n ζ).eval z * (RnumPoly p n ζ).eval w -
          (E1Poly p n ζ).eval z * (E1Poly p n ζ).eval w) := by
  rw [KInvMat_mulVec_CBasis_eval hpn hn hp_mod hζ w]
  have hsum : dotProduct (fun l => (CBasis p n ζ l).eval z)
      (fun j => cCoord p n ζ (JwPoly hpn hn hp_mod ζ w) j) =
      (JwPoly hpn hn hp_mod ζ w).eval z := by
    have hspan := congrArg (Polynomial.eval z)
      (CBasis_spanning hpn hn hζ (JwPoly_natDegree_le hpn hn hp_mod ζ w))
    rw [poly_eval_sum] at hspan
    rw [hspan]
    simp only [dotProduct, Polynomial.eval_mul, Polynomial.eval_C, mul_comm]
  rw [hsum]
  have hev := congrArg (Polynomial.eval z) (JwPoly_mul hpn hn hp_mod ζ w)
  unfold GwPoly at hev
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_C,
    Polynomial.eval_X] at hev
  linear_combination hev

end SkewCauchyKernelMod3

/-! ### Lemma 5.1: Rank-`1` Augmented Symmetric Cauchy Kernel `K̃_+⁻¹` and `K_+⁻¹` (`p ≡ 1 mod 4`) -/

section SymmetricCauchyKernelMod1

set_option linter.unusedSectionVars false

variable {E : Type*} [Field E] [CharZero E]

def D1Poly (p n : ℕ) [Fact p.Prime] (ζ : E) : E[X] :=
  ∏ m ∈ Finset.univ.erase (0 : Fin (n + 1)), (1 + C (aiNode p n ζ m) * X)

def Q1Poly (p n : ℕ) [Fact p.Prime] (ζ : E) : E[X] :=
  ∏ m ∈ Finset.univ.erase (0 : Fin (n + 1)), (X - C (aiNode p n ζ m))

def PnumPoly (p n : ℕ) [Fact p.Prime] (ζ : E) : E[X] :=
  (X - 1) * Q1Poly p n ζ

def DRevPoly (p n : ℕ) [Fact p.Prime] (ζ : E) : E[X] :=
  ∏ m ∈ Finset.univ.erase (0 : Fin (n + 1)), (X + C (aiNode p n ζ m))

def QRevPoly (p n : ℕ) [Fact p.Prime] (ζ : E) : E[X] :=
  ∏ m ∈ Finset.univ.erase (0 : Fin (n + 1)), (1 - C (aiNode p n ζ m) * X)

def BBasis (p n : ℕ) [Fact p.Prime] (ζ : E) (j : Fin (n + 1)) : E[X] :=
  if j = 0 then D1Poly p n ζ
  else (C (aiNode p n ζ j) + X) *
    ∏ m ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase j, (1 + C (aiNode p n ζ m) * X)

def BRevPoly (p n : ℕ) [Fact p.Prime] (ζ : E) (j : Fin (n + 1)) : E[X] :=
  if j = 0 then DRevPoly p n ζ
  else (C (aiNode p n ζ j) * X + 1) *
    ∏ m ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase j, (X + C (aiNode p n ζ m))

def bCoord (p n : ℕ) [Fact p.Prime] (ζ : E) (P : E[X]) (j : Fin (n + 1)) : E :=
  if j = 0 then
    (P.eval 1 / (D1Poly p n ζ).eval 1 + P.eval (-1) / (D1Poly p n ζ).eval (-1)) / 2
  else
    P.eval (-(aiNode p n ζ j)⁻¹) / (BBasis p n ζ j).eval (-(aiNode p n ζ j)⁻¹)

lemma D1Poly_natDegree_le (p n : ℕ) [Fact p.Prime] (ζ : E) :
    (D1Poly p n ζ).natDegree ≤ n := by
  unfold D1Poly
  have h := prod_one_add_C_mul_X_natDegree_le (Finset.univ.erase (0 : Fin (n + 1))) (aiNode p n ζ)
  simpa using h

lemma Q1Poly_natDegree (p n : ℕ) [Fact p.Prime] (ζ : E) :
    (Q1Poly p n ζ).natDegree = n := by
  unfold Q1Poly
  rw [prod_X_sub_C_natDegree]
  simp

lemma PnumPoly_natDegree (p n : ℕ) [Fact p.Prime] (ζ : E) :
    (PnumPoly p n ζ).natDegree = n + 1 := by
  unfold PnumPoly
  have h1 : (X - (1 : E[X])) = X - C (1 : E) := by simp
  have hQ_monic : (Q1Poly p n ζ).Monic :=
    prod_X_sub_C_monic (Finset.univ.erase (0 : Fin (n + 1))) (aiNode p n ζ)
  rw [h1, (Polynomial.monic_X_sub_C (1 : E)).natDegree_mul hQ_monic,
    Polynomial.natDegree_X_sub_C, Q1Poly_natDegree, add_comm]

lemma BBasis_natDegree_le (p n : ℕ) [Fact p.Prime] (ζ : E) (j : Fin (n + 1)) :
    (BBasis p n ζ j).natDegree ≤ n := by
  unfold BBasis
  by_cases hj : j = 0
  · simp only [hj, ↓reduceIte]
    exact D1Poly_natDegree_le p n ζ
  · simp only [hj, ↓reduceIte]
    have h1 : (C (aiNode p n ζ j) + X).natDegree ≤ 1 := by
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) (by simp))
    have h2 := prod_one_add_C_mul_X_natDegree_le
      ((Finset.univ.erase (0 : Fin (n + 1))).erase j) (aiNode p n ζ)
    have hcard : ((Finset.univ.erase (0 : Fin (n + 1))).erase j).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)]
      simp
    have hm := Polynomial.natDegree_mul_le (p := C (aiNode p n ζ j) + X)
      (q := ∏ m ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase j, (1 + C (aiNode p n ζ m) * X))
    have hj_pos : 1 ≤ n := by
      have := j.isLt
      have : 0 < j.val := Nat.pos_of_ne_zero fun h => hj (Fin.ext h)
      omega
    omega

lemma one_add_mul_BBasis (p n : ℕ) [Fact p.Prime] (ζ : E) (j : Fin (n + 1)) :
    (1 + C (aiNode p n ζ j) * X) * BBasis p n ζ j =
      (C (aiNode p n ζ j) + X) * D1Poly p n ζ := by
  unfold BBasis D1Poly
  by_cases hj : j = 0
  · subst hj; simp
  · simp only [hj, ↓reduceIte]
    have hmem : j ∈ Finset.univ.erase (0 : Fin (n + 1)) :=
      Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
    have hm := Finset.mul_prod_erase (Finset.univ.erase (0 : Fin (n + 1)))
      (fun m => 1 + C (aiNode p n ζ m) * X) hmem
    rw [← mul_assoc, mul_comm (1 + C (aiNode p n ζ j) * X), mul_assoc, hm]

lemma X_add_mul_BRevPoly (p n : ℕ) [Fact p.Prime] (ζ : E) (j : Fin (n + 1)) :
    (X + C (aiNode p n ζ j)) * BRevPoly p n ζ j =
      (C (aiNode p n ζ j) * X + 1) * DRevPoly p n ζ := by
  unfold BRevPoly DRevPoly
  by_cases hj : j = 0
  · subst hj; simp
  · simp only [hj, ↓reduceIte]
    have hmem : j ∈ Finset.univ.erase (0 : Fin (n + 1)) :=
      Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
    have hm := Finset.mul_prod_erase (Finset.univ.erase (0 : Fin (n + 1)))
      (fun m => X + C (aiNode p n ζ m)) hmem
    rw [← mul_assoc, mul_comm (X + C (aiNode p n ζ j)), mul_assoc, hm]

lemma D1Poly_eval_one_ne_zero {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    (D1Poly p n ζ).eval 1 ≠ 0 := by
  unfold D1Poly
  rw [Polynomial.eval_prod]
  refine Finset.prod_ne_zero_iff.mpr fun m _ => ?_
  simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, mul_one]
  simpa using one_add_aiNode_mul_ne_zero hpn hn hζ 0 m

lemma D1Poly_eval_neg_one_ne_zero {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    (D1Poly p n ζ).eval (-1) ≠ 0 := by
  unfold D1Poly
  rw [Polynomial.eval_prod]
  refine Finset.prod_ne_zero_iff.mpr fun m hm => ?_
  have hm0 : m ≠ 0 := Finset.ne_of_mem_erase hm
  simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, mul_neg, mul_one, ← sub_eq_add_neg]
  exact sub_ne_zero.mpr (Ne.symm (aiNode_ne_one hpn hn hζ hm0))

lemma D1Poly_eval_aiNode_ne_zero {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) (i : Fin (n + 1)) :
    (D1Poly p n ζ).eval (aiNode p n ζ i) ≠ 0 := by
  unfold D1Poly
  rw [Polynomial.eval_prod]
  refine Finset.prod_ne_zero_iff.mpr fun m _ => ?_
  simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  exact one_add_aiNode_mul_ne_zero hpn hn hζ m i

lemma D1Poly_eval_zero (p n : ℕ) [Fact p.Prime] (ζ : E) :
    (D1Poly p n ζ).eval 0 = 1 := by
  unfold D1Poly
  rw [Polynomial.eval_prod]
  simp

lemma Q1Poly_eval_zero {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hp_mod : p % 4 = 1)
    (ζ : E) :
    (Q1Poly p n ζ).eval 0 = DeltaVal p n ζ := by
  have hn_even : ∃ m : ℕ, n = 2 * m := ⟨n / 2, by omega⟩
  have hε1 : (-1 : E) ^ n = 1 := by
    rcases hn_even with ⟨m, rfl⟩
    rw [pow_mul, neg_one_sq, one_pow]
  unfold Q1Poly
  rw [← Polynomial.coeff_zero_eq_eval_zero, prod_X_sub_C_coeff_zero]
  have hcard : (Finset.univ.erase (0 : Fin (n + 1))).card = n := by simp
  have hprod : ∏ s ∈ Finset.univ.erase (0 : Fin (n + 1)), aiNode p n ζ s = DeltaVal p n ζ := by
    unfold DeltaVal
    have hm := Finset.mul_prod_erase Finset.univ (aiNode p n ζ) (Finset.mem_univ 0)
    rw [aiNode_zero, one_mul] at hm
    exact hm
  rw [hcard, hε1, one_mul, hprod]

lemma DRevPoly_eval_zero (p n : ℕ) [Fact p.Prime] (ζ : E) :
    (DRevPoly p n ζ).eval 0 = DeltaVal p n ζ := by
  unfold DRevPoly
  rw [Polynomial.eval_prod]
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add]
  unfold DeltaVal
  have hm := Finset.mul_prod_erase Finset.univ (aiNode p n ζ) (Finset.mem_univ 0)
  rw [aiNode_zero, one_mul] at hm
  exact hm

lemma QRevPoly_eval_zero (p n : ℕ) [Fact p.Prime] (ζ : E) :
    (QRevPoly p n ζ).eval 0 = 1 := by
  unfold QRevPoly
  rw [Polynomial.eval_prod]
  simp

lemma PnumPoly_eval_zero {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hp_mod : p % 4 = 1)
    (ζ : E) :
    (PnumPoly p n ζ).eval 0 = -DeltaVal p n ζ := by
  unfold PnumPoly
  rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
    Q1Poly_eval_zero hpn hp_mod ζ]
  ring

lemma Q1Poly_eval_one (p n : ℕ) [Fact p.Prime] (ζ : E) :
    (Q1Poly p n ζ).eval 1 = (D1Poly p n ζ).eval (-1) := by
  unfold Q1Poly D1Poly
  rw [Polynomial.eval_prod, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun m _ => by simp [sub_eq_add_neg]

lemma Q1Poly_eval_neg_one {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hp_mod : p % 4 = 1)
    (ζ : E) :
    (Q1Poly p n ζ).eval (-1) = (D1Poly p n ζ).eval 1 := by
  have hn_even : ∃ m : ℕ, n = 2 * m := ⟨n / 2, by omega⟩
  have hε1 : (-1 : E) ^ n = 1 := by
    rcases hn_even with ⟨m, rfl⟩
    rw [pow_mul, neg_one_sq, one_pow]
  unfold Q1Poly D1Poly
  rw [Polynomial.eval_prod, Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_add,
    Polynomial.eval_one, Polynomial.eval_mul, mul_one]
  calc
    ∏ m ∈ Finset.univ.erase (0 : Fin (n + 1)), (-1 - aiNode p n ζ m)
        = ∏ m ∈ Finset.univ.erase (0 : Fin (n + 1)), ((-1 : E) * (1 + aiNode p n ζ m)) := by
          refine Finset.prod_congr rfl fun m _ => by ring
    _ = _ := by
          rw [Finset.prod_mul_distrib, Finset.prod_const,
            show (Finset.univ.erase (0 : Fin (n + 1))).card = n by simp, hε1, one_mul]

lemma PnumPoly_eval_one (p n : ℕ) [Fact p.Prime] (ζ : E) :
    (PnumPoly p n ζ).eval 1 = 0 := by
  unfold PnumPoly; simp

lemma PnumPoly_eval_neg_one {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hp_mod : p % 4 = 1)
    (ζ : E) :
    (PnumPoly p n ζ).eval (-1) = -2 * (D1Poly p n ζ).eval 1 := by
  unfold PnumPoly
  rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
    Q1Poly_eval_neg_one hpn hp_mod ζ]
  ring

lemma BBasis_eval_one (p n : ℕ) [Fact p.Prime] (ζ : E) (j : Fin (n + 1)) :
    (BBasis p n ζ j).eval 1 = (D1Poly p n ζ).eval 1 := by
  unfold BBasis D1Poly
  by_cases hj : j = 0
  · subst hj; simp
  · simp only [hj, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_prod, Polynomial.eval_one, mul_one]
    have hmem : j ∈ Finset.univ.erase (0 : Fin (n + 1)) :=
      Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
    have hm := Finset.mul_prod_erase (Finset.univ.erase (0 : Fin (n + 1)))
      (fun m => 1 + aiNode p n ζ m) hmem
    rw [add_comm (aiNode p n ζ j) 1, hm]

lemma BBasis_eval_neg_one (p n : ℕ) [Fact p.Prime] (ζ : E) (j : Fin (n + 1)) :
    (BBasis p n ζ j).eval (-1) =
      (if j = 0 then 1 else -1) * (D1Poly p n ζ).eval (-1) := by
  unfold BBasis D1Poly
  by_cases hj : j = 0
  · subst hj; simp
  · simp only [hj, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_prod, Polynomial.eval_one, mul_neg, mul_one,
      ← sub_eq_add_neg]
    have hmem : j ∈ Finset.univ.erase (0 : Fin (n + 1)) :=
      Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
    have hm := Finset.mul_prod_erase (Finset.univ.erase (0 : Fin (n + 1)))
      (fun m => 1 - aiNode p n ζ m) hmem
    rw [show aiNode p n ζ j - 1 = -(1 - aiNode p n ζ j) by ring, neg_mul, hm]
    ring

lemma BBasis_eval_neg_inv_of_ne {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) {r : Fin (n + 1)} (hr : r ≠ 0)
    {j : Fin (n + 1)} (hjr : j ≠ r) :
    (BBasis p n ζ j).eval (-(aiNode p n ζ r)⁻¹) = 0 := by
  have har0 := aiNode_ne_zero hpn hn hζ r
  unfold BBasis D1Poly
  by_cases hj : j = 0
  · subst hj
    simp only [↓reduceIte, Polynomial.eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩) ?_
    simp [mul_inv_cancel₀ har0]
  · simp only [hj, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_prod]
    have hmem : r ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase j :=
      Finset.mem_erase.mpr ⟨Ne.symm hjr, Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩⟩
    rw [Finset.prod_eq_zero hmem (by simp [mul_inv_cancel₀ har0]), mul_zero]

lemma BBasis_eval_neg_inv_self_ne_zero {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) {r : Fin (n + 1)} (hr : r ≠ 0) :
    (BBasis p n ζ r).eval (-(aiNode p n ζ r)⁻¹) ≠ 0 := by
  have har0 := aiNode_ne_zero hpn hn hζ r
  unfold BBasis
  simp only [hr, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_prod]
  refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun m hm => ?_)
  · intro h0
    have heq : (aiNode p n ζ r)⁻¹ = aiNode p n ζ r := by linear_combination -h0
    have hsq : yiNode p n ζ r = 1 := by
      calc
        yiNode p n ζ r = aiNode p n ζ r * aiNode p n ζ r := by rw [← aiNode_sq hpn ζ r, sq]
        _ = (aiNode p n ζ r)⁻¹ * aiNode p n ζ r := by nth_rw 1 [← heq]
        _ = 1 := inv_mul_cancel₀ har0
    exact yiNode_ne_one hpn hn hζ hr hsq
  · have hmr : m ≠ r := Finset.ne_of_mem_erase hm
    intro h0
    have hmul : aiNode p n ζ m * (aiNode p n ζ r)⁻¹ = 1 := by linear_combination -h0
    have heq : aiNode p n ζ m = aiNode p n ζ r := (mul_inv_eq_one₀ har0).mp hmul
    exact hmr (aiNode_injective hpn hn hζ heq)

lemma D1Poly_eval_neg_inv_eq_zero {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) {r : Fin (n + 1)} (hr : r ≠ 0) :
    (D1Poly p n ζ).eval (-(aiNode p n ζ r)⁻¹) = 0 := by
  have h := BBasis_eval_neg_inv_of_ne hpn hn hζ hr (j := 0) (Ne.symm hr)
  unfold BBasis at h
  simpa using h

lemma bCoord_add (p n : ℕ) [Fact p.Prime] (ζ : E) (P Q : E[X]) (j : Fin (n + 1)) :
    bCoord p n ζ (P + Q) j = bCoord p n ζ P j + bCoord p n ζ Q j := by
  unfold bCoord
  by_cases hj : j = 0 <;> simp only [hj, ↓reduceIte, Polynomial.eval_add] <;> ring

lemma bCoord_sub (p n : ℕ) [Fact p.Prime] (ζ : E) (P Q : E[X]) (j : Fin (n + 1)) :
    bCoord p n ζ (P - Q) j = bCoord p n ζ P j - bCoord p n ζ Q j := by
  unfold bCoord
  by_cases hj : j = 0 <;> simp only [hj, ↓reduceIte, Polynomial.eval_sub] <;> ring

lemma bCoord_C_mul (p n : ℕ) [Fact p.Prime] (ζ : E) (a : E) (P : E[X]) (j : Fin (n + 1)) :
    bCoord p n ζ (C a * P) j = a * bCoord p n ζ P j := by
  unfold bCoord
  by_cases hj : j = 0 <;> simp only [hj, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_C] <;> ring

lemma bCoord_sum {ι : Type*} (p n : ℕ) [Fact p.Prime] (ζ : E)
    (S : Finset ι) (f : ι → E[X]) (j : Fin (n + 1)) :
    bCoord p n ζ (∑ i ∈ S, f i) j = ∑ i ∈ S, bCoord p n ζ (f i) j := by
  classical
  induction S using Finset.induction_on with
  | empty => unfold bCoord; by_cases hj : j = 0 <;> simp [hj]
  | @insert a T ha ih => rw [Finset.sum_insert ha, bCoord_add, ih, Finset.sum_insert ha]

lemma bCoord_BBasis {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) (k j : Fin (n + 1)) :
    bCoord p n ζ (BBasis p n ζ k) j = if k = j then 1 else 0 := by
  have h1 := D1Poly_eval_one_ne_zero hpn hn hζ
  have hm1 := D1Poly_eval_neg_one_ne_zero hpn hn hζ
  unfold bCoord
  by_cases hj : j = 0
  · subst hj
    simp only [↓reduceIte, BBasis_eval_one, BBasis_eval_neg_one]
    by_cases hk : k = 0
    · subst hk; simp only [↓reduceIte]; field_simp [h1, hm1]; norm_num
    · simp only [hk, ↓reduceIte]; field_simp [h1, hm1]; ring
  · simp only [hj, ↓reduceIte]
    by_cases hkj : k = j
    · subst hkj
      simp only [↓reduceIte, div_self (BBasis_eval_neg_inv_self_ne_zero hpn hn hζ hj)]
    · simp only [hkj, ↓reduceIte, BBasis_eval_neg_inv_of_ne hpn hn hζ hj hkj, zero_div]

/-- Exact basis decomposition `P = ∑_{j=0}^n bCoord(P)_j * BBasis_j` for every `P` of degree `≤ n`. -/
lemma BBasis_spanning {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) {P : E[X]} (hdeg : P.natDegree ≤ n) :
    P = ∑ j : Fin (n + 1), C (bCoord p n ζ P j) * BBasis p n ζ j := by
  let D : E[X] := P - ∑ j : Fin (n + 1), C (bCoord p n ζ P j) * BBasis p n ζ j
  suffices hD : D = 0 by exact sub_eq_zero.mp hD
  have hD_deg : D.natDegree ≤ n := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le hdeg ?_)
    refine poly_natDegree_sum_le _ _ n fun j _ => ?_
    exact le_trans (Polynomial.natDegree_C_mul_le _ _) (BBasis_natDegree_le p n ζ j)
  have hD_coord : ∀ j : Fin (n + 1), bCoord p n ζ D j = 0 := fun j => by
    dsimp only [D]
    rw [bCoord_sub, bCoord_sum]
    simp_rw [bCoord_C_mul, bCoord_BBasis hpn hn hζ]
    simp
  have hD_inv : ∀ r : Fin (n + 1), r ≠ 0 → D.eval (-(aiNode p n ζ r)⁻¹) = 0 := fun r hr => by
    have hc := hD_coord r
    unfold bCoord at hc
    simp only [hr, ↓reduceIte] at hc
    exact (div_eq_zero_iff.mp hc).resolve_right (BBasis_eval_neg_inv_self_ne_zero hpn hn hζ hr)
  have hD1_m1 := D1Poly_eval_neg_one_ne_zero hpn hn hζ
  let c : E := D.eval (-1) / (D1Poly p n ζ).eval (-1)
  let D_sub : E[X] := D - C c * D1Poly p n ζ
  have hDsub_deg : D_sub.natDegree ≤ n := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le hD_deg ?_)
    exact le_trans (Polynomial.natDegree_C_mul_le _ _) (D1Poly_natDegree_le p n ζ)
  have hDsub_zero : D_sub = 0 := by
    refine poly_eq_zero_of_natDegree_le_of_eval_fin hDsub_deg
      (fun i => -(aiNode p n ζ i)⁻¹)
      (fun i j h => aiNode_injective hpn hn hζ (inv_injective (neg_inj.mp h))) fun i => ?_
    dsimp only [D_sub]
    rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
    by_cases hi : i = 0
    · subst hi
      simp only [aiNode_zero, inv_one]
      dsimp only [c]
      rw [div_mul_cancel₀ _ hD1_m1, sub_self]
    · rw [hD_inv i hi, D1Poly_eval_neg_inv_eq_zero hpn hn hζ hi, mul_zero, sub_zero]
  have hD_eq : D = C c * BBasis p n ζ 0 := by
    have h1 : D = C c * D1Poly p n ζ := sub_eq_zero.mp hDsub_zero
    rw [h1]; unfold BBasis; simp
  have hc0 := hD_coord 0
  rw [hD_eq, bCoord_C_mul, bCoord_BBasis hpn hn hζ 0 0] at hc0
  simp only [↓reduceIte, mul_one] at hc0
  rw [hD_eq, hc0, map_zero, zero_mul]

lemma BBasis_eval_aiNode {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) (i j : Fin (n + 1)) :
    (BBasis p n ζ j).eval (aiNode p n ζ i) =
      KtildeMat p n ζ i j * (D1Poly p n ζ).eval (aiNode p n ζ i) := by
  unfold KtildeMat
  simp only [Matrix.of_apply]
  have h1_add : 1 + aiNode p n ζ j * aiNode p n ζ i ≠ 0 :=
    one_add_aiNode_mul_ne_zero hpn hn hζ j i
  have hmul := congrArg (Polynomial.eval (aiNode p n ζ i)) (one_add_mul_BBasis p n ζ j)
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_C,
    Polynomial.eval_X] at hmul
  rw [mul_comm, ← eq_div_iff h1_add] at hmul
  rw [hmul, add_comm (aiNode p n ζ j), mul_comm (aiNode p n ζ j)]
  ring

lemma D1Poly_eval_neg_inv_mul_pow {p n : ℕ} [Fact p.Prime] (ζ : E) {w : E} (hw : w ≠ 0) :
    w ^ n * (D1Poly p n ζ).eval (-w⁻¹) = (Q1Poly p n ζ).eval w := by
  unfold D1Poly Q1Poly
  rw [Polynomial.eval_prod, Polynomial.eval_prod]
  have hcard : n = (Finset.univ.erase (0 : Fin (n + 1))).card := by simp
  conv_lhs => arg 1; rw [hcard]
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun m _ => ?_
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X]
  field_simp [hw]
  ring

lemma Q1Poly_eval_neg_inv_mul_pow {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1)
    (hp_mod : p % 4 = 1) (ζ : E) {w : E} (hw : w ≠ 0) :
    w ^ n * (Q1Poly p n ζ).eval (-w⁻¹) = (D1Poly p n ζ).eval w := by
  have hn_even : ∃ m : ℕ, n = 2 * m := ⟨n / 2, by omega⟩
  have hε1 : (-1 : E) ^ n = 1 := by
    rcases hn_even with ⟨m, rfl⟩
    rw [pow_mul, neg_one_sq, one_pow]
  unfold Q1Poly D1Poly
  rw [Polynomial.eval_prod, Polynomial.eval_prod]
  have hcard : (Finset.univ.erase (0 : Fin (n + 1))).card = n := by simp
  conv_lhs => arg 1; rw [← hcard]
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
  calc
    ∏ x ∈ Finset.univ.erase (0 : Fin (n + 1)),
        (w * (Polynomial.eval (-w⁻¹) (X - C (aiNode p n ζ x))))
        = ∏ x ∈ Finset.univ.erase (0 : Fin (n + 1)),
            ((-1 : E) * (Polynomial.eval w (1 + C (aiNode p n ζ x) * X))) := by
          refine Finset.prod_congr rfl fun m _ => ?_
          simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_one,
            Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
          field_simp [hw]; ring
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, hcard, hε1, one_mul]

lemma PnumPoly_eval_neg_inv_mul_pow {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1)
    (hp_mod : p % 4 = 1) (ζ : E) {w : E} (hw : w ≠ 0) :
    w ^ (n + 1) * (PnumPoly p n ζ).eval (-w⁻¹) = -(1 + w) * (D1Poly p n ζ).eval w := by
  unfold PnumPoly
  rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
  have hassoc :
      w ^ (n + 1) * ((-w⁻¹ - 1) * (Q1Poly p n ζ).eval (-w⁻¹)) =
        (w * (-w⁻¹ - 1)) * (w ^ n * (Q1Poly p n ζ).eval (-w⁻¹)) := by
    rw [pow_succ']; ring
  rw [hassoc, Q1Poly_eval_neg_inv_mul_pow hpn hp_mod ζ hw]
  congr 1
  field_simp [hw]; ring

lemma D1Poly_eval_inv_mul_pow {p n : ℕ} [Fact p.Prime] (ζ : E) {u : E} (hu : u ≠ 0) :
    u ^ n * (D1Poly p n ζ).eval (u⁻¹) = (DRevPoly p n ζ).eval u := by
  unfold D1Poly DRevPoly
  rw [Polynomial.eval_prod, Polynomial.eval_prod]
  have hcard : n = (Finset.univ.erase (0 : Fin (n + 1))).card := by simp
  conv_lhs => arg 1; rw [hcard]
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun m _ => ?_
  simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  field_simp [hu]

lemma Q1Poly_eval_inv_mul_pow {p n : ℕ} [Fact p.Prime] (ζ : E) {u : E} (hu : u ≠ 0) :
    u ^ n * (Q1Poly p n ζ).eval (u⁻¹) = (QRevPoly p n ζ).eval u := by
  unfold Q1Poly QRevPoly
  rw [Polynomial.eval_prod, Polynomial.eval_prod]
  have hcard : n = (Finset.univ.erase (0 : Fin (n + 1))).card := by simp
  conv_lhs => arg 1; rw [hcard]
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun m _ => ?_
  simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  field_simp [hu]

lemma BRevPoly_eval_eq {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n) (ζ : E) (j : Fin (n + 1))
    {u : E} (hu : u ≠ 0) :
    (BRevPoly p n ζ j).eval u = u ^ n * (BBasis p n ζ j).eval (u⁻¹) := by
  unfold BRevPoly BBasis
  by_cases hj : j = 0
  · subst hj
    simp only [↓reduceIte]
    exact (D1Poly_eval_inv_mul_pow ζ hu).symm
  · simp only [hj, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_prod]
    have hcard : ((Finset.univ.erase (0 : Fin (n + 1))).erase j).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)]
      simp
    have hpow : u ^ n = u * u ^ ((Finset.univ.erase (0 : Fin (n + 1))).erase j).card := by
      rw [hcard, ← pow_succ', Nat.sub_add_cancel hn]
    rw [hpow]
    calc
      (aiNode p n ζ j * u + 1) *
          (∏ x ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase j, (u + aiNode p n ζ x))
          = (u * (aiNode p n ζ j + u⁻¹)) *
              (u ^ ((Finset.univ.erase (0 : Fin (n + 1))).erase j).card *
                ∏ x ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase j,
                  (1 + aiNode p n ζ x * u⁻¹)) := by
            congr 1
            · field_simp [hu]
            · rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl fun m _ => by field_simp [hu]
      _ = _ := by ring

def FwPoly (p n : ℕ) [Fact p.Prime] (ζ : E) (w : E) : E[X] :=
  (X + C w) * C ((D1Poly p n ζ).eval w) * D1Poly p n ζ +
    C ((PnumPoly p n ζ).eval w) * PnumPoly p n ζ

lemma exists_HwPoly {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (_hn : 1 ≤ n)
    (hp_mod : p % 4 = 1) (ζ : E) (w : E) :
    ∃ H : E[X], (1 + C w * X) * H = FwPoly p n ζ w ∧ H.natDegree ≤ n := by
  refine exists_quo_one_add_C_mul_X ?_ ?_ ?_
  · intro hw
    subst hw
    unfold FwPoly
    rw [map_zero, add_zero, D1Poly_eval_zero, map_one, mul_one,
      PnumPoly_eval_zero hpn hp_mod ζ]
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    have hle_np1 : (X * D1Poly p n ζ + C (-DeltaVal p n ζ) * PnumPoly p n ζ).natDegree ≤ n + 1 := by
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · have hm := Polynomial.natDegree_mul_le (p := (X : E[X])) (q := D1Poly p n ζ)
        have hd := D1Poly_natDegree_le p n ζ
        rw [Polynomial.natDegree_X] at hm
        omega
      · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (le_of_eq (PnumPoly_natDegree p n ζ))
    rcases eq_or_lt_of_le (show n + 1 ≤ N by omega) with rfl | hgt
    · rw [Polynomial.coeff_add, mul_comm X _, Polynomial.coeff_mul_X, Polynomial.coeff_C_mul]
      have hD_top : (D1Poly p n ζ).coeff n = DeltaVal p n ζ := by
        unfold D1Poly
        have hcard : (Finset.univ.erase (0 : Fin (n + 1))).card = n := by simp
        have hc := prod_one_add_C_mul_X_coeff_card
          (Finset.univ.erase (0 : Fin (n + 1))) (aiNode p n ζ)
        rw [hcard] at hc; rw [hc]
        unfold DeltaVal
        have hm := Finset.mul_prod_erase Finset.univ (aiNode p n ζ) (Finset.mem_univ 0)
        rw [aiNode_zero, one_mul] at hm
        exact hm
      have hP_top : (PnumPoly p n ζ).coeff (n + 1) = 1 := by
        rw [← PnumPoly_natDegree p n ζ]
        unfold PnumPoly Q1Poly
        have h1 : (X - (1 : E[X])) = X - C (1 : E) := by simp
        rw [h1]
        exact ((Polynomial.monic_X_sub_C (1 : E)).mul
          (prod_X_sub_C_monic _ _)).leadingCoeff
      rw [hD_top, hP_top]; ring
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hle_np1 hgt)
  · unfold FwPoly
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · have h1 : ((X + C w) * C ((D1Poly p n ζ).eval w)).natDegree ≤ 1 := by
        refine le_trans (Polynomial.natDegree_mul_le (p := X + C w) (q := _)) ?_
        have hx : (X + C w).natDegree ≤ 1 :=
          le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) (by simp))
        have hc : (C ((D1Poly p n ζ).eval w)).natDegree = 0 := Polynomial.natDegree_C _
        omega
      have hm := Polynomial.natDegree_mul_le
        (p := (X + C w) * C ((D1Poly p n ζ).eval w)) (q := D1Poly p n ζ)
      have hd := D1Poly_natDegree_le p n ζ
      omega
    · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (le_of_eq (PnumPoly_natDegree p n ζ))
  · intro hw
    unfold FwPoly
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    apply mul_left_cancel₀ (pow_ne_zero (n + 1) hw)
    rw [mul_zero]
    calc
      w ^ (n + 1) *
          ((-w⁻¹ + w) * (D1Poly p n ζ).eval w * (D1Poly p n ζ).eval (-w⁻¹) +
            (PnumPoly p n ζ).eval w * (PnumPoly p n ζ).eval (-w⁻¹))
          = (w * (-w⁻¹ + w)) * (D1Poly p n ζ).eval w * (w ^ n * (D1Poly p n ζ).eval (-w⁻¹)) +
              (PnumPoly p n ζ).eval w * (w ^ (n + 1) * (PnumPoly p n ζ).eval (-w⁻¹)) := by
            rw [pow_succ']; ring
      _ = 0 := by
            rw [D1Poly_eval_neg_inv_mul_pow ζ hw,
              PnumPoly_eval_neg_inv_mul_pow hpn hp_mod ζ hw]
            unfold PnumPoly
            simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
              Polynomial.eval_one]
            field_simp [hw]; ring

def HwPoly {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    (hp_mod : p % 4 = 1) (ζ : E) (w : E) : E[X] :=
  Classical.choose (exists_HwPoly hpn hn hp_mod ζ w)

lemma HwPoly_mul {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    (hp_mod : p % 4 = 1) (ζ : E) (w : E) :
    (1 + C w * X) * HwPoly hpn hn hp_mod ζ w = FwPoly p n ζ w :=
  (Classical.choose_spec (exists_HwPoly hpn hn hp_mod ζ w)).1

lemma HwPoly_natDegree_le {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    (hp_mod : p % 4 = 1) (ζ : E) (w : E) :
    (HwPoly hpn hn hp_mod ζ w).natDegree ≤ n :=
  (Classical.choose_spec (exists_HwPoly hpn hn hp_mod ζ w)).2

lemma HwPoly_eval_one {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    (hp_mod : p % 4 = 1) (ζ : E) (w : E) :
    (HwPoly hpn hn hp_mod ζ w).eval 1 =
      (D1Poly p n ζ).eval 1 * (D1Poly p n ζ).eval w := by
  by_cases hwm1 : w = -1
  · subst hwm1
    have hmul := HwPoly_mul hpn hn hp_mod ζ (-1)
    unfold FwPoly at hmul
    rw [PnumPoly_eval_neg_one hpn hp_mod ζ] at hmul
    unfold PnumPoly at hmul
    have hfac : (1 - X) * HwPoly hpn hn hp_mod ζ (-1) =
        (1 - X) *
          (-C ((D1Poly p n ζ).eval (-1)) * D1Poly p n ζ -
            C (-2 * (D1Poly p n ζ).eval 1) * Q1Poly p n ζ) := by
      have h1 : (1 + C (-1 : E) * X : E[X]) = 1 - X := by rw [map_neg, map_one]; ring
      rw [← h1, hmul, map_neg, map_one]; ring
    have hH := mul_left_cancel₀ (one_sub_X_ne_zero_poly (E := E)) hfac
    rw [hH]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C,
      Q1Poly_eval_one]
    ring
  · have h1w : 1 + w ≠ 0 := fun h => hwm1 (by linear_combination h)
    apply mul_left_cancel₀ h1w
    have hev := congrArg (Polynomial.eval 1) (HwPoly_mul hpn hn hp_mod ζ w)
    unfold FwPoly at hev
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_C,
      Polynomial.eval_X, mul_one, PnumPoly_eval_one, mul_zero, add_zero] at hev
    linear_combination hev

lemma HwPoly_eval_neg_one {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    (hp_mod : p % 4 = 1) (ζ : E) (w : E) :
    (HwPoly hpn hn hp_mod ζ w).eval (-1) =
      -(D1Poly p n ζ).eval (-1) * (D1Poly p n ζ).eval w +
        2 * (D1Poly p n ζ).eval 1 * (Q1Poly p n ζ).eval w := by
  by_cases hw1 : w = 1
  · subst hw1
    have hmul := HwPoly_mul hpn hn hp_mod ζ 1
    unfold FwPoly at hmul
    rw [map_one, one_mul, PnumPoly_eval_one, map_zero, zero_mul, add_zero] at hmul
    have hfac : (1 + X) * HwPoly hpn hn hp_mod ζ 1 =
        (1 + X) * (C ((D1Poly p n ζ).eval 1) * D1Poly p n ζ) := by
      rw [hmul]; ring
    have hH := mul_left_cancel₀ (one_add_X_ne_zero_poly (E := E)) hfac
    rw [hH]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Q1Poly_eval_one]
    ring
  · have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw1)
    apply mul_left_cancel₀ h1w
    have hev := congrArg (Polynomial.eval (-1)) (HwPoly_mul hpn hn hp_mod ζ w)
    unfold FwPoly at hev
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_C,
      Polynomial.eval_X, mul_neg, mul_one, ← sub_eq_add_neg,
      PnumPoly_eval_neg_one hpn hp_mod ζ] at hev
    have hP_w : (PnumPoly p n ζ).eval w = (w - 1) * (Q1Poly p n ζ).eval w := by
      unfold PnumPoly; simp
    rw [hP_w] at hev
    linear_combination hev

lemma bCoord_HwPoly_zero {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    (hp_mod : p % 4 = 1) {ζ : E} (hζ : IsPrimitiveRoot ζ p) (w : E) :
    bCoord p n ζ (HwPoly hpn hn hp_mod ζ w) 0 =
      ((D1Poly p n ζ).eval 1 / (D1Poly p n ζ).eval (-1)) * (Q1Poly p n ζ).eval w := by
  have h1 := D1Poly_eval_one_ne_zero hpn hn hζ
  have hm1 := D1Poly_eval_neg_one_ne_zero hpn hn hζ
  unfold bCoord
  simp only [↓reduceIte, HwPoly_eval_one, HwPoly_eval_neg_one]
  field_simp [h1, hm1]
  ring

/-- Core exact identity: `K̃_+ *ᵥ bCoord(Hw(w)) = (BBasis_i(w))_{i=0}^n` for ALL `w : E`. -/
lemma KtildeMat_mulVec_bCoord_HwPoly {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    (hp_mod : p % 4 = 1) {ζ : E} (hζ : IsPrimitiveRoot ζ p) (w : E) (i : Fin (n + 1)) :
    (KtildeMat p n ζ *ᵥ fun j => bCoord p n ζ (HwPoly hpn hn hp_mod ζ w) j) i =
      (BBasis p n ζ i).eval w := by
  have hD1_ai := D1Poly_eval_aiNode_ne_zero hpn hn hζ i
  have hH_eval_ai :
      (HwPoly hpn hn hp_mod ζ w).eval (aiNode p n ζ i) =
        (D1Poly p n ζ).eval (aiNode p n ζ i) *
          (KtildeMat p n ζ *ᵥ fun j => bCoord p n ζ (HwPoly hpn hn hp_mod ζ w) j) i := by
    have hspan := congrArg (Polynomial.eval (aiNode p n ζ i))
      (BBasis_spanning hpn hn hζ (HwPoly_natDegree_le hpn hn hp_mod ζ w))
    rw [poly_eval_sum] at hspan
    rw [hspan]
    simp only [Polynomial.eval_mul, Polynomial.eval_C,
      BBasis_eval_aiNode hpn hn hζ i, mulVec, dotProduct]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  by_cases hi0 : i = 0
  · subst hi0
    simp only [aiNode_zero] at hH_eval_ai hD1_ai
    rw [HwPoly_eval_one] at hH_eval_ai
    unfold BBasis
    simp only [↓reduceIte]
    exact mul_left_cancel₀ hD1_ai hH_eval_ai.symm
  · have hP_ai : (PnumPoly p n ζ).eval (aiNode p n ζ i) = 0 := by
      unfold PnumPoly Q1Poly
      rw [Polynomial.eval_mul, Polynomial.eval_prod]
      rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩) (by simp),
        mul_zero]
    by_cases h1_wa : 1 + w * aiNode p n ζ i ≠ 0
    · apply mul_left_cancel₀ h1_wa
      apply mul_left_cancel₀ hD1_ai
      have hev := congrArg (Polynomial.eval (aiNode p n ζ i)) (HwPoly_mul hpn hn hp_mod ζ w)
      unfold FwPoly at hev
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_C,
        Polynomial.eval_X, hP_ai, mul_zero, add_zero] at hev
      rw [hH_eval_ai] at hev
      have hBB := congrArg (Polynomial.eval w) (one_add_mul_BBasis p n ζ i)
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_C,
        Polynomial.eval_X] at hBB
      linear_combination hev - (D1Poly p n ζ).eval (aiNode p n ζ i) * hBB
    · -- `1 + w * a_i = 0`, i.e., `w = -(a_i)⁻¹`
      rw [Classical.not_not] at h1_wa
      have hai0 := aiNode_ne_zero hpn hn hζ i
      have hw_eq : w = -(aiNode p n ζ i)⁻¹ := by
        have hm : (-w) * aiNode p n ζ i = 1 := by linear_combination -h1_wa
        have hw' : -w = (aiNode p n ζ i)⁻¹ := eq_inv_of_mul_eq_one_left hm
        linear_combination -hw'
      subst hw_eq
      have hmul := HwPoly_mul hpn hn hp_mod ζ (-(aiNode p n ζ i)⁻¹)
      unfold FwPoly at hmul
      rw [D1Poly_eval_neg_inv_eq_zero hpn hn hζ hi0, map_zero, mul_zero, zero_mul,
        zero_add] at hmul
      have hlin_L : (1 + C (-(aiNode p n ζ i)⁻¹) * X : E[X]) =
          (X - C (aiNode p n ζ i)) * C (-(aiNode p n ζ i)⁻¹) := by
        rw [sub_mul, mul_comm X _, ← C_mul]
        have h1 : aiNode p n ζ i * -(aiNode p n ζ i)⁻¹ = -1 := by field_simp [hai0]
        rw [h1]
        simp only [map_neg, map_one]
        ring
      have hP_split : PnumPoly p n ζ =
          (X - C (aiNode p n ζ i)) *
            ((X - 1) *
              ∏ m ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase i,
                (X - C (aiNode p n ζ m))) := by
        unfold PnumPoly Q1Poly
        have hmem : i ∈ Finset.univ.erase (0 : Fin (n + 1)) :=
          Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩
        rw [← Finset.mul_prod_erase _ _ hmem]
        ring
      have hcancel_poly :
          C (-(aiNode p n ζ i)⁻¹) * HwPoly hpn hn hp_mod ζ (-(aiNode p n ζ i)⁻¹) =
            C ((PnumPoly p n ζ).eval (-(aiNode p n ζ i)⁻¹)) *
              ((X - 1) *
                ∏ m ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase i,
                  (X - C (aiNode p n ζ m))) := by
        apply mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero (aiNode p n ζ i))
        have hL : (X - C (aiNode p n ζ i)) *
            (C (-(aiNode p n ζ i)⁻¹) * HwPoly hpn hn hp_mod ζ (-(aiNode p n ζ i)⁻¹)) =
            (1 + C (-(aiNode p n ζ i)⁻¹) * X) *
              HwPoly hpn hn hp_mod ζ (-(aiNode p n ζ i)⁻¹) := by
          rw [← mul_assoc, ← hlin_L]
        rw [hL, hmul, hP_split]
        ring
      have hev_ai := congrArg (Polynomial.eval (aiNode p n ζ i)) hcancel_poly
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_one, Polynomial.eval_prod] at hev_ai
      rw [hH_eval_ai] at hev_ai
      have hP_inv_eval :
          (PnumPoly p n ζ).eval (-(aiNode p n ζ i)⁻¹) =
            (-(aiNode p n ζ i)⁻¹ - aiNode p n ζ i) * (-(aiNode p n ζ i)⁻¹ - 1) *
              ∏ m ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase i,
                (-(aiNode p n ζ i)⁻¹ - aiNode p n ζ m) := by
        have hev := congrArg (Polynomial.eval (-(aiNode p n ζ i)⁻¹)) hP_split
        simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
          Polynomial.eval_one, Polynomial.eval_prod] at hev
        rw [hev]; ring
      have hn_even : ∃ m : ℕ, n = 2 * m := ⟨n / 2, by omega⟩
      have hcard_odd : (-1 : E) ^ ((Finset.univ.erase (0 : Fin (n + 1))).erase i).card = -1 := by
        have hcard : ((Finset.univ.erase (0 : Fin (n + 1))).erase i).card = n - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩)]
          simp
        rw [hcard]
        rcases hn_even with ⟨m, rfl⟩
        have hm1 : 1 ≤ m := by omega
        have hsub : 2 * m - 1 = 2 * (m - 1) + 1 := by omega
        rw [hsub, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
      have hpair :
          (∏ m ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase i,
              (-(aiNode p n ζ i)⁻¹ - aiNode p n ζ m)) *
            (∏ m ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase i,
              (aiNode p n ζ i - aiNode p n ζ m)) =
          - ((∏ m ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase i,
                (1 + aiNode p n ζ m * aiNode p n ζ i)) *
              (∏ m ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase i,
                (1 - aiNode p n ζ m * (aiNode p n ζ i)⁻¹))) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        calc
          ∏ m ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase i,
              ((-(aiNode p n ζ i)⁻¹ - aiNode p n ζ m) * (aiNode p n ζ i - aiNode p n ζ m))
              = ∏ m ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase i,
                  ((-1 : E) * ((1 + aiNode p n ζ m * aiNode p n ζ i) *
                    (1 - aiNode p n ζ m * (aiNode p n ζ i)⁻¹))) := by
                refine Finset.prod_congr rfl fun m _ => by field_simp [hai0]; ring
          _ = _ := by
                rw [Finset.prod_mul_distrib, Finset.prod_const, hcard_odd, neg_one_mul]
      have hD1_split : (D1Poly p n ζ).eval (aiNode p n ζ i) =
          (1 + (aiNode p n ζ i) ^ 2) *
            ∏ m ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase i,
              (1 + aiNode p n ζ m * aiNode p n ζ i) := by
        unfold D1Poly
        rw [Polynomial.eval_prod]
        have hmem : i ∈ Finset.univ.erase (0 : Fin (n + 1)) :=
          Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩
        rw [← Finset.mul_prod_erase _ _ hmem]
        simp [sq]
      have hBB_split : (BBasis p n ζ i).eval (-(aiNode p n ζ i)⁻¹) =
          (aiNode p n ζ i - (aiNode p n ζ i)⁻¹) *
            ∏ m ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase i,
              (1 - aiNode p n ζ m * (aiNode p n ζ i)⁻¹) := by
        unfold BBasis
        simp [hi0, Polynomial.eval_prod, sub_eq_add_neg, mul_neg]
      rw [hP_inv_eval] at hev_ai
      have hrhs_eq :
          ((-(aiNode p n ζ i)⁻¹ - aiNode p n ζ i) * (-(aiNode p n ζ i)⁻¹ - 1) *
              ∏ m ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase i,
                (-(aiNode p n ζ i)⁻¹ - aiNode p n ζ m)) *
            ((aiNode p n ζ i - 1) *
              ∏ m ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase i,
                (aiNode p n ζ i - aiNode p n ζ m)) =
          -(aiNode p n ζ i)⁻¹ * (D1Poly p n ζ).eval (aiNode p n ζ i) *
            (BBasis p n ζ i).eval (-(aiNode p n ζ i)⁻¹) := by
        calc
          ((-(aiNode p n ζ i)⁻¹ - aiNode p n ζ i) * (-(aiNode p n ζ i)⁻¹ - 1) *
              ∏ m ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase i,
                (-(aiNode p n ζ i)⁻¹ - aiNode p n ζ m)) *
              ((aiNode p n ζ i - 1) *
                ∏ m ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase i,
                  (aiNode p n ζ i - aiNode p n ζ m))
              = ((-(aiNode p n ζ i)⁻¹ - aiNode p n ζ i) *
                  ((-(aiNode p n ζ i)⁻¹ - 1) * (aiNode p n ζ i - 1))) *
                ((∏ m ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase i,
                    (-(aiNode p n ζ i)⁻¹ - aiNode p n ζ m)) *
                  (∏ m ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase i,
                    (aiNode p n ζ i - aiNode p n ζ m))) := by ring
          _ = ((aiNode p n ζ i)⁻¹ * (1 + (aiNode p n ζ i) ^ 2) *
                (aiNode p n ζ i - (aiNode p n ζ i)⁻¹)) *
              (- ((∏ m ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase i,
                    (1 + aiNode p n ζ m * aiNode p n ζ i)) *
                  (∏ m ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase i,
                    (1 - aiNode p n ζ m * (aiNode p n ζ i)⁻¹)))) := by
                rw [hpair]
                congr 1
                field_simp [hai0]; ring
          _ = _ := by rw [hD1_split, hBB_split]; ring
      rw [hrhs_eq] at hev_ai
      apply mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hai0)) hD1_ai)
      linear_combination hev_ai

/-- Explicit inverse matrix `K̃_+⁻¹` of the rank-`1` augmented symmetric Cauchy matrix `K̃_+`. -/
def KtildeInvMat {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    (hp_mod : p % 4 = 1) (ζ : E) : Matrix (Fin (n + 1)) (Fin (n + 1)) E :=
  Matrix.of fun j k =>
    if k = 0 then
      (bCoord p n ζ (HwPoly hpn hn hp_mod ζ 1) j / (D1Poly p n ζ).eval 1 +
        bCoord p n ζ (HwPoly hpn hn hp_mod ζ (-1)) j / (D1Poly p n ζ).eval (-1)) / 2
    else
      bCoord p n ζ (HwPoly hpn hn hp_mod ζ (-(aiNode p n ζ k)⁻¹)) j /
        (BBasis p n ζ k).eval (-(aiNode p n ζ k)⁻¹)

lemma KtildeMat_mul_KtildeInvMat {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    (hp_mod : p % 4 = 1) {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    KtildeMat p n ζ * KtildeInvMat hpn hn hp_mod ζ = 1 := by
  ext i k
  have hcol : (KtildeMat p n ζ * KtildeInvMat hpn hn hp_mod ζ) i k =
      (KtildeMat p n ζ *ᵥ fun j => KtildeInvMat hpn hn hp_mod ζ j k) i := rfl
  rw [hcol]
  by_cases hk0 : k = 0
  · subst hk0
    have hvec : (fun j => KtildeInvMat hpn hn hp_mod ζ j 0) =
        ((2 * (D1Poly p n ζ).eval 1)⁻¹) •
          (fun j => bCoord p n ζ (HwPoly hpn hn hp_mod ζ 1) j) +
        ((2 * (D1Poly p n ζ).eval (-1))⁻¹) •
          (fun j => bCoord p n ζ (HwPoly hpn hn hp_mod ζ (-1)) j) := by
      ext j
      simp only [KtildeInvMat, Matrix.of_apply, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [D1Poly_eval_one_ne_zero hpn hn hζ, D1Poly_eval_neg_one_ne_zero hpn hn hζ]
    rw [hvec, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      KtildeMat_mulVec_bCoord_HwPoly hpn hn hp_mod hζ 1 i,
      KtildeMat_mulVec_bCoord_HwPoly hpn hn hp_mod hζ (-1) i,
      BBasis_eval_one, BBasis_eval_neg_one]
    have h1 := D1Poly_eval_one_ne_zero hpn hn hζ
    have hm1 := D1Poly_eval_neg_one_ne_zero hpn hn hζ
    by_cases hi0 : i = 0
    · subst hi0
      simp only [↓reduceIte, Matrix.one_apply_eq]
      field_simp [h1, hm1]; norm_num
    · simp only [hi0, ↓reduceIte, Matrix.one_apply_ne hi0]
      field_simp [h1, hm1]; ring
  · have hvec : (fun j => KtildeInvMat hpn hn hp_mod ζ j k) =
        ((BBasis p n ζ k).eval (-(aiNode p n ζ k)⁻¹))⁻¹ •
          (fun j => bCoord p n ζ (HwPoly hpn hn hp_mod ζ (-(aiNode p n ζ k)⁻¹)) j) := by
      ext j
      simp only [KtildeInvMat, Matrix.of_apply, hk0, ↓reduceIte, Pi.smul_apply, smul_eq_mul,
        div_eq_inv_mul]
    rw [hvec, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
      KtildeMat_mulVec_bCoord_HwPoly hpn hn hp_mod hζ (-(aiNode p n ζ k)⁻¹) i]
    by_cases hik : i = k
    · subst hik
      simp only [Matrix.one_apply_eq]
      exact inv_mul_cancel₀ (BBasis_eval_neg_inv_self_ne_zero hpn hn hζ hk0)
    · simp only [Matrix.one_apply_ne hik, BBasis_eval_neg_inv_of_ne hpn hn hζ hk0 hik, mul_zero]

lemma KtildeInvMat_mul_KtildeMat {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    (hp_mod : p % 4 = 1) {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    KtildeInvMat hpn hn hp_mod ζ * KtildeMat p n ζ = 1 :=
  mul_eq_one_comm.mp (KtildeMat_mul_KtildeInvMat hpn hn hp_mod hζ)

lemma KtildeInvMat_transpose {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    (hp_mod : p % 4 = 1) {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    (KtildeInvMat hpn hn hp_mod ζ)ᵀ = KtildeInvMat hpn hn hp_mod ζ := by
  have ht := congrArg Matrix.transpose (KtildeInvMat_mul_KtildeMat hpn hn hp_mod hζ)
  rw [Matrix.transpose_mul, KtildeMat_transpose, Matrix.transpose_one] at ht
  calc
    (KtildeInvMat hpn hn hp_mod ζ)ᵀ
        = (KtildeInvMat hpn hn hp_mod ζ * KtildeMat p n ζ) * (KtildeInvMat hpn hn hp_mod ζ)ᵀ := by
          rw [KtildeInvMat_mul_KtildeMat hpn hn hp_mod hζ, Matrix.one_mul]
    _ = KtildeInvMat hpn hn hp_mod ζ * (KtildeMat p n ζ * (KtildeInvMat hpn hn hp_mod ζ)ᵀ) :=
          Matrix.mul_assoc _ _ _
    _ = KtildeInvMat hpn hn hp_mod ζ := by rw [ht, Matrix.mul_one]

theorem KtildeInvMat_mulVec_BBasis_eval {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    (hp_mod : p % 4 = 1) {ζ : E} (hζ : IsPrimitiveRoot ζ p) (w : E) :
    (KtildeInvMat hpn hn hp_mod ζ *ᵥ fun i => (BBasis p n ζ i).eval w) =
      fun j => bCoord p n ζ (HwPoly hpn hn hp_mod ζ w) j := by
  have hv : (fun i => (BBasis p n ζ i).eval w) =
      KtildeMat p n ζ *ᵥ fun j => bCoord p n ζ (HwPoly hpn hn hp_mod ζ w) j := by
    ext i; exact (KtildeMat_mulVec_bCoord_HwPoly hpn hn hp_mod hζ w i).symm
  rw [hv, Matrix.mulVec_mulVec, KtildeInvMat_mul_KtildeMat hpn hn hp_mod hζ, Matrix.one_mulVec]

theorem KtildeInvMat_e0_BBasis_eval {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    (hp_mod : p % 4 = 1) {ζ : E} (hζ : IsPrimitiveRoot ζ p) (w : E) :
    dotProduct (Pi.single 0 (1 : E))
      (KtildeInvMat hpn hn hp_mod ζ *ᵥ fun i => (BBasis p n ζ i).eval w) =
      ((D1Poly p n ζ).eval 1 / (D1Poly p n ζ).eval (-1)) * (Q1Poly p n ζ).eval w := by
  rw [single_one_dotProduct, KtildeInvMat_mulVec_BBasis_eval hpn hn hp_mod hζ w]
  exact bCoord_HwPoly_zero hpn hn hp_mod hζ w

theorem KtildeInvMat_zero_zero {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    (hp_mod : p % 4 = 1) {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    KtildeInvMat hpn hn hp_mod ζ 0 0 =
      (1 + ((D1Poly p n ζ).eval 1 / (D1Poly p n ζ).eval (-1)) ^ 2) / 2 := by
  have h1 := D1Poly_eval_one_ne_zero hpn hn hζ
  have hm1 := D1Poly_eval_neg_one_ne_zero hpn hn hζ
  change KtildeInvMat hpn hn hp_mod ζ 0 0 = _
  unfold KtildeInvMat
  simp only [Matrix.of_apply, ↓reduceIte,
    bCoord_HwPoly_zero hpn hn hp_mod hζ 1,
    bCoord_HwPoly_zero hpn hn hp_mod hζ (-1),
    Q1Poly_eval_one, Q1Poly_eval_neg_one hpn hp_mod ζ]
  field_simp [h1, hm1]

theorem KtildeInvMat_two_point_BBasis_eval {p n : ℕ} [Fact p.Prime]
    (hpn : p = 2 * n + 1) (hn : 1 ≤ n) (hp_mod : p % 4 = 1)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) (z w : E) :
    (1 + z * w) *
      dotProduct (fun l => (BBasis p n ζ l).eval z)
        (KtildeInvMat hpn hn hp_mod ζ *ᵥ fun i => (BBasis p n ζ i).eval w) =
      (z + w) * (D1Poly p n ζ).eval z * (D1Poly p n ζ).eval w +
        (z - 1) * (w - 1) * (Q1Poly p n ζ).eval z * (Q1Poly p n ζ).eval w := by
  rw [KtildeInvMat_mulVec_BBasis_eval hpn hn hp_mod hζ w]
  have hsum : dotProduct (fun l => (BBasis p n ζ l).eval z)
      (fun j => bCoord p n ζ (HwPoly hpn hn hp_mod ζ w) j) =
      (HwPoly hpn hn hp_mod ζ w).eval z := by
    have hspan := congrArg (Polynomial.eval z)
      (BBasis_spanning hpn hn hζ (HwPoly_natDegree_le hpn hn hp_mod ζ w))
    rw [poly_eval_sum] at hspan
    rw [hspan]
    simp only [dotProduct, Polynomial.eval_mul, Polynomial.eval_C, mul_comm]
  rw [hsum]
  have hev := congrArg (Polynomial.eval z) (HwPoly_mul hpn hn hp_mod ζ w)
  unfold FwPoly PnumPoly at hev
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_C, Polynomial.eval_X] at hev
  linear_combination hev

/-- **Lemma 5.1** (`eq:Kplus-e0-e0`–`eq:Kplus-kz-kw`): Sherman–Morrison reduction from `K̃_+` to
`K_+ = K̃_+ - e_0 e_0ᵀ` when `D1Poly(1) = η' * D1Poly(-1)` with `η' = a_p' + b_p' τ_p`
and `(a_p')² - p (b_p')² = -1`. -/
def KPlusInvMat {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    (hp_mod : p % 4 = 1) (ζ : E) : Matrix (Fin (n + 1)) (Fin (n + 1)) E :=
  smInvMat (KtildeInvMat hpn hn hp_mod ζ) 1 1

theorem KPlusInvMat_props {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    (hp_mod : p % 4 = 1) {ζ : E} (hζ : IsPrimitiveRoot ζ p)
    {apE bpE : E} (hap0 : apE ≠ 0) (hpellE : apE ^ 2 - (p : E) * bpE ^ 2 = -1)
    (heta' : (D1Poly p n ζ).eval 1 = (apE + bpE * gaussTau p ζ) * (D1Poly p n ζ).eval (-1)) :
    let η' : E := apE + bpE * gaussTau p ζ
    KPlusInvMat hpn hn hp_mod ζ * KPlusMat p n ζ = 1 ∧
    (KPlusInvMat hpn hn hp_mod ζ)ᵀ = KPlusInvMat hpn hn hp_mod ζ ∧
    KPlusInvMat hpn hn hp_mod ζ 0 0 = -bpE * gaussTau p ζ / apE ∧
    (∀ w : E,
      dotProduct (Pi.single 0 (1 : E))
        (KPlusInvMat hpn hn hp_mod ζ *ᵥ fun i => (BBasis p n ζ i).eval w) =
        -(Q1Poly p n ζ).eval w / apE) ∧
    (∀ z w : E,
      (1 + z * w) *
        dotProduct (fun l => (BBasis p n ζ l).eval z)
          (KPlusInvMat hpn hn hp_mod ζ *ᵥ fun i => (BBasis p n ζ i).eval w) =
        (z + w) * (D1Poly p n ζ).eval z * (D1Poly p n ζ).eval w +
          ((z - 1) * (w - 1) - (1 + z * w) * (η' / apE)) *
            (Q1Poly p n ζ).eval z * (Q1Poly p n ζ).eval w) := by
  intro η'
  have hn_even : ∃ m : ℕ, n = 2 * m := ⟨n / 2, by omega⟩
  have hε1 : (-1 : E) ^ n = 1 := by
    rcases hn_even with ⟨m, rfl⟩
    rw [pow_mul, neg_one_sq, one_pow]
  have hτ2 : (gaussTau p ζ) ^ 2 = (p : E) := by
    have h := gaussTau_sq hpn hζ; rw [hε1, one_mul] at h; exact h
  have hap2 : bpE ^ 2 * (p : E) = apE ^ 2 + 1 := by linear_combination -hpellE
  have hm1 := D1Poly_eval_neg_one_ne_zero hpn hn hζ
  have hratio : (D1Poly p n ζ).eval 1 / (D1Poly p n ζ).eval (-1) = η' := by
    rw [heta']; exact mul_div_cancel_right₀ η' hm1
  have hnorm : (bpE * gaussTau p ζ - apE) * η' = 1 := by
    dsimp only [η']
    ring_nf; rw [hτ2, hap2]; ring
  have hη_ne : η' ≠ 0 := by
    intro h0
    have hn1 := hnorm
    rw [h0, mul_zero] at hn1
    exact zero_ne_one hn1
  have hη_inv : η'⁻¹ = bpE * gaussTau p ζ - apE :=
    (eq_inv_of_mul_eq_one_left hnorm).symm
  have hKt00 : KtildeInvMat hpn hn hp_mod ζ 0 0 = 1 + apE * η' := by
    rw [KtildeInvMat_zero_zero hpn hn hp_mod hζ, hratio]
    dsimp only [η']
    field_simp
    ring_nf; rw [hτ2, hap2]; ring
  have hδ_eq : 1 - (1 : E) * KtildeInvMat hpn hn hp_mod ζ 0 0 = -apE * η' := by
    rw [one_mul, hKt00]; ring
  have hδ_ne : 1 - (1 : E) * KtildeInvMat hpn hn hp_mod ζ 0 0 ≠ 0 := by
    rw [hδ_eq]
    exact mul_ne_zero (neg_ne_zero.mpr hap0) hη_ne
  have hdecomp : (1 : E) • KPlusMat p n ζ =
      KtildeMat p n ζ - (1 : E) • outerMat (Pi.single 0 (1 : E)) (Pi.single 0 (1 : E)) := by
    rw [one_smul, one_smul, KPlusMat_eq_KtildeMat_sub_e0]
  rcases sherman_morrison_e0 (KtildeMat p n ζ) (KtildeInvMat hpn hn hp_mod ζ)
    (KPlusMat p n ζ) 1 1 one_ne_zero
    (KtildeInvMat_mul_KtildeMat hpn hn hp_mod hζ)
    (KtildeInvMat_transpose hpn hn hp_mod hζ) hdecomp hδ_ne with
    ⟨hKP_inv_sm, _, hKP_dot⟩
  have hKP_inv : KPlusInvMat hpn hn hp_mod ζ * KPlusMat p n ζ = 1 := hKP_inv_sm
  have hKP_symm : (KPlusInvMat hpn hn hp_mod ζ)ᵀ = KPlusInvMat hpn hn hp_mod ζ := by
    have ht := congrArg Matrix.transpose hKP_inv
    rw [Matrix.transpose_mul, KPlusMat_transpose, Matrix.transpose_one] at ht
    calc
      (KPlusInvMat hpn hn hp_mod ζ)ᵀ
          = (KPlusInvMat hpn hn hp_mod ζ * KPlusMat p n ζ) * (KPlusInvMat hpn hn hp_mod ζ)ᵀ := by
            rw [hKP_inv, Matrix.one_mul]
      _ = KPlusInvMat hpn hn hp_mod ζ * (KPlusMat p n ζ * (KPlusInvMat hpn hn hp_mod ζ)ᵀ) :=
            Matrix.mul_assoc _ _ _
      _ = KPlusInvMat hpn hn hp_mod ζ := by rw [ht, Matrix.mul_one]
  have he0_symm : ∀ a : Fin (n + 1) → E,
      dotProduct a (KtildeInvMat hpn hn hp_mod ζ *ᵥ Pi.single 0 (1 : E)) =
        dotProduct (Pi.single 0 (1 : E)) (KtildeInvMat hpn hn hp_mod ζ *ᵥ a) := fun a => by
    calc
      dotProduct a (KtildeInvMat hpn hn hp_mod ζ *ᵥ Pi.single 0 (1 : E))
          = dotProduct ((KtildeInvMat hpn hn hp_mod ζ)ᵀ *ᵥ a) (Pi.single 0 (1 : E)) := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = dotProduct (Pi.single 0 (1 : E)) (KtildeInvMat hpn hn hp_mod ζ *ᵥ a) := by
            rw [KtildeInvMat_transpose hpn hn hp_mod hζ, dotProduct_comm]
  refine ⟨hKP_inv, hKP_symm, ?_, ?_, ?_⟩
  · -- `KPlusInv 0 0 = -bpE * τ_p / apE`
    rw [← single_dotProduct_mulVec_single (KPlusInvMat hpn hn hp_mod ζ) 0 0]
    unfold KPlusInvMat
    rw [hKP_dot, hδ_eq,
      single_dotProduct_mulVec_single (KtildeInvMat hpn hn hp_mod ζ) 0 0, hKt00]
    have hsimp :
        1 * (1 + apE * η' + 1 / (-apE * η') * (1 + apE * η') * (1 + apE * η')) =
          -1 - apE⁻¹ * η'⁻¹ := by
      field_simp [hap0, hη_ne]; ring
    rw [hsimp, hη_inv]
    field_simp [hap0]; ring
  · -- `e_0^T KPlusInv BBasis(w) = -Q1Poly(w) / apE`
    intro w
    unfold KPlusInvMat
    rw [hKP_dot, hδ_eq,
      single_dotProduct_mulVec_single (KtildeInvMat hpn hn hp_mod ζ) 0 0,
      KtildeInvMat_e0_BBasis_eval hpn hn hp_mod hζ w, hKt00, hratio]
    field_simp [hap0, hη_ne]; ring
  · -- `(1 + z w) BBasis(z)^T KPlusInv BBasis(w) = ...`
    intro z w
    unfold KPlusInvMat
    rw [hKP_dot, hδ_eq, one_mul,
      he0_symm (fun l => (BBasis p n ζ l).eval z),
      KtildeInvMat_e0_BBasis_eval hpn hn hp_mod hζ z,
      KtildeInvMat_e0_BBasis_eval hpn hn hp_mod hζ w, hratio]
    rw [mul_add (1 + z * w), KtildeInvMat_two_point_BBasis_eval hpn hn hp_mod hζ z w]
    have hrank1 :
        (1 + z * w) *
          (1 / (-apE * η') * (η' * (Q1Poly p n ζ).eval z) * (η' * (Q1Poly p n ζ).eval w)) =
          -(1 + z * w) * (η' / apE) * (Q1Poly p n ζ).eval z * (Q1Poly p n ζ).eval w := by
      field_simp [hap0, hη_ne]
    rw [hrank1]; ring

end SymmetricCauchyKernelMod1

/-! ### Master Boundary Inverse Theorems 1.3 & 1.4 (`thm_1_3_mod3`, `thm_1_4_mod1`) -/

section MasterToeplitzTheorems

set_option linter.unusedSectionVars false

section ToeplitzPersymmetryAndTransfer

lemma map_Ep_rat {E : Type*} [Field E] [CharZero E] (p n : ℕ) [Fact p.Prime] :
    (Ep ℚ p n).map (Rat.castHom E) = Ep E p n := by
  ext j k
  simp [Ep, chiK]

lemma cast_uPlusVec_rat {E : Type*} [Field E] [CharZero E] (p n : ℕ) [Fact p.Prime] :
    (fun j => (uPlusVec ℚ p n j : E)) = uPlusVec E p n := by
  ext j
  simp [uPlusVec, chiK]

/-- Order-reversing involution `i ↦ n - i` on `Fin (n + 1)` expressing Toeplitz persymmetry. -/
def revFin (n : ℕ) (i : Fin (n + 1)) : Fin (n + 1) :=
  ⟨n - i.val, by omega⟩

lemma revFin_involutive (n : ℕ) : Function.Involutive (revFin n) := fun i => by
  ext; dsimp only [revFin]; have := i.isLt; omega

@[simp]
lemma revFin_zero (n : ℕ) : revFin n 0 = Fin.last n := by
  ext; simp [revFin]

@[simp]
lemma revFin_last (n : ℕ) : revFin n (Fin.last n) = 0 := by
  ext; simp [revFin]

@[simp]
lemma revFin_finOne {n : ℕ} (hn : 1 ≤ n) : revFin n (finOne hn) = finSubOne hn := by
  ext; simp [revFin, finOne, finSubOne]

@[simp]
lemma revFin_finSubOne {n : ℕ} (hn : 1 ≤ n) : revFin n (finSubOne hn) = finOne hn := by
  ext; dsimp only [revFin, finOne, finSubOne]; omega

def revPerm (n : ℕ) : Equiv.Perm (Fin (n + 1)) where
  toFun := revFin n
  invFun := revFin n
  left_inv := revFin_involutive n
  right_inv := revFin_involutive n

@[simp]
lemma revPerm_apply (n : ℕ) (i : Fin (n + 1)) : revPerm n i = revFin n i := rfl

lemma submatrix_perm_mul {R : Type*} [CommRing R] {m : Type*} [Fintype m]
    (A B : Matrix m m R) (e : Equiv.Perm m) :
    A.submatrix e e * B.submatrix e e = (A * B).submatrix e e := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e (fun k => A (e i) k * B k (e j))

lemma submatrix_perm_one {R : Type*} [CommRing R] {m : Type*} [DecidableEq m]
    (e : Equiv.Perm m) :
    (1 : Matrix m m R).submatrix e e = 1 := by
  ext i j
  simp [Matrix.one_apply, e.injective.eq_iff]

lemma Ep_submatrix_revPerm {K : Type*} [CommRing K] (p n : ℕ) [Fact p.Prime] :
    (Ep K p n).submatrix (revPerm n) (revPerm n) = (Ep K p n)ᵀ := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.transpose_apply, revPerm_apply,
    revFin, Ep, Matrix.of_apply]
  have hi : i.val ≤ n := Nat.le_of_lt_succ i.isLt
  have hj : j.val ≤ n := Nat.le_of_lt_succ j.isLt
  congr 1
  rw [Nat.cast_sub hi, Nat.cast_sub hj]
  ring

/-- Persymmetry of `(Ep ℚ p n)⁻¹`: reversing both indices equals transposition. -/
lemma Ep_inv_submatrix_revPerm {p n : ℕ} [Fact p.Prime]
    (hdet : IsUnit (Ep ℚ p n).det) :
    ((Ep ℚ p n)⁻¹).submatrix (revPerm n) (revPerm n) = ((Ep ℚ p n)⁻¹)ᵀ := by
  have hleft :
      ((Ep ℚ p n)⁻¹).submatrix (revPerm n) (revPerm n) * (Ep ℚ p n)ᵀ = 1 := by
    rw [← Ep_submatrix_revPerm p n, submatrix_perm_mul,
      Matrix.nonsing_inv_mul _ hdet, submatrix_perm_one]
  have hright : (Ep ℚ p n)ᵀ * ((Ep ℚ p n)⁻¹)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hdet, Matrix.transpose_one]
  calc
    ((Ep ℚ p n)⁻¹).submatrix (revPerm n) (revPerm n)
        = ((Ep ℚ p n)⁻¹).submatrix (revPerm n) (revPerm n) *
            ((Ep ℚ p n)ᵀ * ((Ep ℚ p n)⁻¹)ᵀ) := by rw [hright, Matrix.mul_one]
    _ = (((Ep ℚ p n)⁻¹).submatrix (revPerm n) (revPerm n) * (Ep ℚ p n)ᵀ) *
          ((Ep ℚ p n)⁻¹)ᵀ := (Matrix.mul_assoc _ _ _).symm
    _ = ((Ep ℚ p n)⁻¹)ᵀ := by rw [hleft, Matrix.one_mul]

lemma Ep_inv_rev_apply {p n : ℕ} [Fact p.Prime]
    (hdet : IsUnit (Ep ℚ p n).det) (i j : Fin (n + 1)) :
    (Ep ℚ p n)⁻¹ (revFin n i) (revFin n j) = (Ep ℚ p n)⁻¹ j i :=
  congrArg (fun M => M i j) (Ep_inv_submatrix_revPerm hdet)

lemma Ep_inv_mulVec_one_rev {p n : ℕ} [Fact p.Prime]
    (hdet : IsUnit (Ep ℚ p n).det) (i : Fin (n + 1)) :
    ((Ep ℚ p n)⁻¹ *ᵥ oneVec ℚ n) (revFin n i) = (((Ep ℚ p n)⁻¹)ᵀ *ᵥ oneVec ℚ n) i := by
  simp only [mulVec, dotProduct, oneVec, mul_one, Matrix.transpose_apply]
  rw [← Equiv.sum_comp (revPerm n) (fun j => (Ep ℚ p n)⁻¹ (revFin n i) j)]
  refine Finset.sum_congr rfl fun j _ => Ep_inv_rev_apply hdet i j

lemma skew_inv_transpose_rat {m : ℕ} {M : Matrix (Fin m) (Fin m) ℚ}
    (hdet : IsUnit M.det) (hskew : Mᵀ = -M) :
    (M⁻¹)ᵀ = -M⁻¹ := by
  have ht := congrArg Matrix.transpose (Matrix.nonsing_inv_mul M hdet)
  rw [Matrix.transpose_mul, hskew, Matrix.transpose_one, Matrix.neg_mul] at ht
  have h1 : M * (M⁻¹)ᵀ = -1 := by
    ext i j
    have h := congrArg (fun A => A i j) ht
    simp only [Matrix.neg_apply, Matrix.one_apply] at h ⊢
    linear_combination -h
  calc
    (M⁻¹)ᵀ = (M⁻¹ * M) * (M⁻¹)ᵀ := by rw [Matrix.nonsing_inv_mul M hdet, Matrix.one_mul]
    _ = M⁻¹ * (M * (M⁻¹)ᵀ) := Matrix.mul_assoc _ _ _
    _ = -M⁻¹ := by rw [h1, Matrix.mul_neg, Matrix.mul_one]

lemma symm_inv_transpose_rat {m : ℕ} {M : Matrix (Fin m) (Fin m) ℚ}
    (hdet : IsUnit M.det) (hsymm : Mᵀ = M) :
    (M⁻¹)ᵀ = M⁻¹ := by
  have ht := congrArg Matrix.transpose (Matrix.nonsing_inv_mul M hdet)
  rw [Matrix.transpose_mul, hsymm, Matrix.transpose_one] at ht
  calc
    (M⁻¹)ᵀ = (M⁻¹ * M) * (M⁻¹)ᵀ := by rw [Matrix.nonsing_inv_mul M hdet, Matrix.one_mul]
    _ = M⁻¹ * (M * (M⁻¹)ᵀ) := Matrix.mul_assoc _ _ _
    _ = M⁻¹ := by rw [ht, Matrix.mul_one]

lemma dotProduct_skew_self_eq_zero {m : ℕ} {N : Matrix (Fin m) (Fin m) ℚ}
    (hskew : Nᵀ = -N) (v : Fin m → ℚ) :
    dotProduct v (N *ᵥ v) = 0 := by
  have h : dotProduct v (N *ᵥ v) = -dotProduct v (N *ᵥ v) := by
    calc
      dotProduct v (N *ᵥ v) = dotProduct (Nᵀ *ᵥ v) v := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = dotProduct ((-N) *ᵥ v) v := by rw [hskew]
      _ = -dotProduct v (N *ᵥ v) := by
        rw [Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]
  linarith

end ToeplitzPersymmetryAndTransfer

section CyclotomicToeplitzHelpers

variable {E : Type*} [Field E] [CharZero E]

/-- Candidate inverse `λ⁻¹ (GDVInvMat)ᵀ KInv GDVInvMat` of `Ep E p n` over `E`. -/
def EpInvE (p n : ℕ) [Fact p.Prime] (ζ : E)
    (KInv : Matrix (Fin (n + 1)) (Fin (n + 1)) E) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) E :=
  (lambdaVal p n ζ)⁻¹ • ((GDVInvMat p n ζ)ᵀ * KInv * GDVInvMat p n ζ)

lemma dotProduct_EpInvE_mulVec {p n : ℕ} [Fact p.Prime] (ζ : E)
    (KInv : Matrix (Fin (n + 1)) (Fin (n + 1)) E) (u v : Fin (n + 1) → E) :
    dotProduct u (EpInvE p n ζ KInv *ᵥ v) =
      (lambdaVal p n ζ)⁻¹ *
        dotProduct (GDVInvMat p n ζ *ᵥ u) (KInv *ᵥ (GDVInvMat p n ζ *ᵥ v)) := by
  unfold EpInvE
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]

lemma EpInvE_mulVec_uPlus_of_decomp {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p)
    (𝒦 KInv : Matrix (Fin (n + 1)) (Fin (n + 1)) E)
    (hK_inv : KInv * 𝒦 = 1)
    (hdecomp : GDVInvMat p n ζ *ᵥ uPlusVec E p n =
      lambdaVal p n ζ • (𝒦 *ᵥ hVec p n ζ + muVal p n ζ • (oneVec E n - vPowVec p n ζ 2))) :
    EpInvE p n ζ KInv *ᵥ uPlusVec E p n =
      cVec p n ζ +
        muVal p n ζ • ((GDVInvMat p n ζ)ᵀ *ᵥ (KInv *ᵥ (oneVec E n - vPowVec p n ζ 2))) := by
  unfold EpInvE
  rw [Matrix.smul_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    hdecomp, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_smul,
    inv_mul_cancel₀ (lambdaVal_ne_zero hpn hn hζ), one_smul,
    Matrix.mulVec_add, Matrix.mulVec_mulVec, hK_inv, Matrix.one_mulVec,
    Matrix.mulVec_add, GDVInv_mulVec_cVec hpn hn hζ,
    Matrix.mulVec_smul, Matrix.mulVec_smul]

lemma dotProduct_EpInvE_uPlus_of_decomp {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p)
    (𝒦 KInv : Matrix (Fin (n + 1)) (Fin (n + 1)) E)
    (hK_inv : KInv * 𝒦 = 1)
    (hdecomp : GDVInvMat p n ζ *ᵥ uPlusVec E p n =
      lambdaVal p n ζ • (𝒦 *ᵥ hVec p n ζ + muVal p n ζ • (oneVec E n - vPowVec p n ζ 2)))
    (w : Fin (n + 1) → E) :
    dotProduct w (EpInvE p n ζ KInv *ᵥ uPlusVec E p n) =
      dotProduct w (cVec p n ζ) +
        muVal p n ζ *
          dotProduct (GDVInvMat p n ζ *ᵥ w) (KInv *ᵥ (oneVec E n - vPowVec p n ζ 2)) := by
  rw [EpInvE_mulVec_uPlus_of_decomp hpn hn hζ 𝒦 KInv hK_inv hdecomp,
    dotProduct_add, dotProduct_smul, smul_eq_mul,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]

lemma sum_erase_zero_chiK_mod1 {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    (hp_mod : p % 4 = 1) {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    ∑ r ∈ Finset.univ.erase (0 : Fin (n + 1)), chiK E p (r.val : ℤ) = 0 := by
  have hn_even : ∃ m : ℕ, n = 2 * m := ⟨n / 2, by omega⟩
  have hε1 : (-1 : E) ^ n = 1 := by
    rcases hn_even with ⟨m, rfl⟩
    rw [pow_mul, neg_one_sq, one_pow]
  have h0 := gaussTau_mul_chiK_eq_yiNode_sum (E := E) hpn hn hζ 0
  rw [chiK_zero, mul_zero, hε1] at h0
  simp only [zpow_zero, neg_zero, one_mul] at h0
  have hrhs :
      chiK E p 2 *
        (∑ r ∈ Finset.univ.erase (0 : Fin (n + 1)), chiK E p (r.val : ℤ) * (1 + 1)) =
      (2 * chiK E p 2) * ∑ r ∈ Finset.univ.erase (0 : Fin (n + 1)), chiK E p (r.val : ℤ) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [hrhs] at h0
  have hc2_ne : 2 * chiK E p 2 ≠ 0 := by
    refine mul_ne_zero two_ne_zero fun h => ?_
    have hsq := chiK_two_sq E p (by omega : 2 < p)
    rw [h, mul_zero] at hsq
    exact zero_ne_one hsq
  exact mul_left_cancel₀ hc2_ne (by rw [mul_zero]; exact h0.symm)

/-- Key quadratic identity for `u_+ᵀ cVec` when `p ≡ 1 (mod 4)`. -/
lemma dotProduct_uPlus_cVec_mod1 {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    (hp_mod : p % 4 = 1) {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    dotProduct (uPlusVec E p n) (cVec p n ζ) =
      -lambdaVal p n ζ * muVal p n ζ *
        dotProduct (oneVec E n - vPowVec p n ζ 2) (hVec p n ζ) := by
  have hn_even : ∃ m : ℕ, n = 2 * m := ⟨n / 2, by omega⟩
  have hε1 : (-1 : E) ^ n = 1 := by
    rcases hn_even with ⟨m, rfl⟩
    rw [pow_mul, neg_one_sq, one_pow]
  have hτ0 := gaussTau_ne_zero hpn hζ
  have hτ2 : (gaussTau p ζ) ^ 2 = (p : E) := by
    have h := gaussTau_sq hpn hζ; rw [hε1, one_mul] at h; exact h
  rcases cVec_props hpn hn hζ with ⟨_, _, _, hc_eval⟩
  apply mul_left_cancel₀ hτ0
  have hlhs :
      gaussTau p ζ * dotProduct (uPlusVec E p n) (cVec p n ζ) =
        chiK E p 2 *
          ∑ r ∈ Finset.univ.erase (0 : Fin (n + 1)),
            chiK E p (r.val : ℤ) *
              (2 - (gPoly p n ζ).eval ((yiNode p n ζ r)⁻¹) / (gPoly p n ζ).eval 0) := by
    simp only [dotProduct, uPlusVec]
    rw [Finset.mul_sum]
    have hterm : ∀ j : Fin (n + 1),
        gaussTau p ζ * (chiK E p ((j.val : ℤ) + 1) * cVec p n ζ j) =
          chiK E p 2 * ∑ r ∈ Finset.univ.erase (0 : Fin (n + 1)),
            chiK E p (r.val : ℤ) *
              (((yiNode p n ζ r) ^ (j.val + 1) * cVec p n ζ j) +
               (((yiNode p n ζ r)⁻¹) ^ (j.val + 1) * cVec p n ζ j)) := fun j => by
      have hg := gaussTau_mul_chiK_eq_yiNode_sum (E := E) hpn hn hζ ((j.val : ℤ) + 1)
      rw [hε1] at hg
      have hp1 : ∀ r : Fin (n + 1),
          (yiNode p n ζ r) ^ ((j.val : ℤ) + 1) = (yiNode p n ζ r) ^ (j.val + 1) := fun r => by
        rw [show ((j.val : ℤ) + 1) = ((j.val + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
      have hp2 : ∀ r : Fin (n + 1),
          (yiNode p n ζ r) ^ (-((j.val : ℤ) + 1)) = ((yiNode p n ζ r)⁻¹) ^ (j.val + 1) := fun r => by
        rw [show (-((j.val : ℤ) + 1)) = -((j.val + 1 : ℕ) : ℤ) by push_cast; rfl,
          zpow_neg, zpow_natCast, inv_pow]
      calc
        gaussTau p ζ * (chiK E p ((j.val : ℤ) + 1) * cVec p n ζ j)
            = (gaussTau p ζ * chiK E p ((j.val : ℤ) + 1)) * cVec p n ζ j := by ring
        _ = _ := by
              rw [hg, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ => by rw [one_mul, hp1 r, hp2 r]; ring
    calc
      ∑ x : Fin (n + 1), gaussTau p ζ * (chiK E p ((x.val : ℤ) + 1) * cVec p n ζ x)
          = ∑ x : Fin (n + 1), ∑ r ∈ Finset.univ.erase (0 : Fin (n + 1)),
              chiK E p 2 * (chiK E p (r.val : ℤ) *
                ((yiNode p n ζ r) ^ (x.val + 1) * cVec p n ζ x +
                 ((yiNode p n ζ r)⁻¹) ^ (x.val + 1) * cVec p n ζ x)) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hterm j, Finset.mul_sum]
      _ = chiK E p 2 * ∑ r ∈ Finset.univ.erase (0 : Fin (n + 1)),
            chiK E p (r.val : ℤ) *
              ∑ x : Fin (n + 1),
                ((yiNode p n ζ r) ^ (x.val + 1) * cVec p n ζ x +
                 ((yiNode p n ζ r)⁻¹) ^ (x.val + 1) * cVec p n ζ x) := by
            rw [Finset.sum_comm]
            simp_rw [← Finset.mul_sum]
      _ = _ := by
            congr 1
            refine Finset.sum_congr rfl fun r _ => ?_
            congr 1
            rw [Finset.sum_add_distrib, hc_eval (yiNode p n ζ r),
              hc_eval ((yiNode p n ζ r)⁻¹), gPoly_eval_yi, zero_div, sub_zero]
            ring
  rw [hlhs]
  have hsplit :
      (∑ r ∈ Finset.univ.erase (0 : Fin (n + 1)),
        chiK E p (r.val : ℤ) *
          (2 - (gPoly p n ζ).eval ((yiNode p n ζ r)⁻¹) / (gPoly p n ζ).eval 0)) =
      2 * (∑ r ∈ Finset.univ.erase (0 : Fin (n + 1)), chiK E p (r.val : ℤ)) -
        muVal p n ζ *
          ∑ r ∈ Finset.univ.erase (0 : Fin (n + 1)),
            chiK E p (r.val : ℤ) * (gPoly p n ζ).eval ((yiNode p n ζ r)⁻¹) := by
    rw [muVal_eq_inv_gPoly_zero hpn hn hζ, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => by rw [div_eq_inv_mul]; ring
  rw [hsplit, sum_erase_zero_chiK_mod1 hpn hn hp_mod hζ, mul_zero, zero_sub]
  have hdot_erase :
      dotProduct (oneVec E n - vPowVec p n ζ 2) (hVec p n ζ) =
        ∑ r ∈ Finset.univ.erase (0 : Fin (n + 1)),
          (1 - (aiNode p n ζ r) ^ 2) * hVec p n ζ r := by
    simp only [dotProduct]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 1)))]
    have h0 : (oneVec E n - vPowVec p n ζ 2) 0 * hVec p n ζ 0 = 0 := by
      simp [oneVec, vPowVec]
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun r _ => by
      simp only [Pi.sub_apply, oneVec, vPowVec]
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
  rw [hdot_erase]
  have hr_term : ∀ r ∈ Finset.univ.erase (0 : Fin (n + 1)),
      chiK E p (r.val : ℤ) * (gPoly p n ζ).eval ((yiNode p n ζ r)⁻¹) =
        (p : E) * (DeltaVal p n ζ) ^ 2 * ((1 - (aiNode p n ζ r) ^ 2) * hVec p n ζ r) := by
    intro r hr
    have hr0 : r ≠ 0 := Finset.ne_of_mem_erase hr
    rw [gPoly_eval_yiNode_inv hpn hn hζ hr0, hε1]
    unfold hVec
    have har0 := aiNode_ne_zero hpn hn hζ r
    have hgpr0 := gPoly_deriv_eval_ne_zero hpn hn hζ r
    have hchi_sq : (chiK E p (r.val : ℤ)) ^ 2 = 1 := by
      rw [sq]; exact chiK_sq_of_ne_zero_fin (E := E) hpn hr0
    rw [← aiNode_sq hpn ζ r]
    field_simp [har0, hgpr0]
    ring_nf
    simp (config := { failIfUnchanged := false }) only [hchi_sq]
    ring
  rw [Finset.sum_congr rfl hr_term, ← Finset.mul_sum]
  unfold lambdaVal
  rw [← hτ2]
  ring

/-- Exact reduction of `u_+ᵀ EpInvE u_+` for `p ≡ 1 (mod 4)` to `(1 - v_2)ᵀ K_+⁻¹ (1 - v_2)`. -/
lemma dotProduct_uPlus_EpInvE_uPlus_mod1 {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    (hp_mod : p % 4 = 1) {ζ : E} (hζ : IsPrimitiveRoot ζ p)
    (KInv : Matrix (Fin (n + 1)) (Fin (n + 1)) E)
    (hK_inv : KInv * KPlusMat p n ζ = 1) :
    dotProduct (uPlusVec E p n) (EpInvE p n ζ KInv *ᵥ uPlusVec E p n) =
      lambdaVal p n ζ * (muVal p n ζ) ^ 2 *
        dotProduct (oneVec E n - vPowVec p n ζ 2)
          (KInv *ᵥ (oneVec E n - vPowVec p n ζ 2)) := by
  rw [dotProduct_EpInvE_uPlus_of_decomp hpn hn hζ (KPlusMat p n ζ) KInv hK_inv
      (GDVInv_mulVec_uPlus_mod1 hpn hn hp_mod hζ),
    dotProduct_uPlus_cVec_mod1 hpn hn hp_mod hζ,
    GDVInv_mulVec_uPlus_mod1 hpn hn hp_mod hζ,
    smul_dotProduct, smul_eq_mul, add_dotProduct, smul_dotProduct, smul_eq_mul]
  have hcancel :
      dotProduct (KPlusMat p n ζ *ᵥ hVec p n ζ)
        (KInv *ᵥ (oneVec E n - vPowVec p n ζ 2)) =
        dotProduct (oneVec E n - vPowVec p n ζ 2) (hVec p n ζ) := by
    calc
      dotProduct (KPlusMat p n ζ *ᵥ hVec p n ζ)
          (KInv *ᵥ (oneVec E n - vPowVec p n ζ 2))
          = dotProduct (KInv *ᵥ (oneVec E n - vPowVec p n ζ 2))
              (KPlusMat p n ζ *ᵥ hVec p n ζ) := dotProduct_comm _ _
      _ = dotProduct ((KPlusMat p n ζ)ᵀ *ᵥ (KInv *ᵥ (oneVec E n - vPowVec p n ζ 2)))
            (hVec p n ζ) := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = dotProduct (oneVec E n - vPowVec p n ζ 2) (hVec p n ζ) := by
            rw [KPlusMat_transpose, Matrix.mulVec_mulVec,
              mul_eq_one_comm.mp hK_inv, Matrix.one_mulVec]
  rw [hcancel]
  ring

/-! #### Elementary Symmetric Sums `σ_1`, `σ_{-1}` and First Three Coefficients of Kernel Polynomials -/

def sigmaPos (p n : ℕ) [Fact p.Prime] (ζ : E) : E :=
  ∑ m ∈ Finset.univ.erase (0 : Fin (n + 1)), aiNode p n ζ m

def sigmaNeg (p n : ℕ) [Fact p.Prime] (ζ : E) : E :=
  ∑ m ∈ Finset.univ.erase (0 : Fin (n + 1)), (aiNode p n ζ m)⁻¹

lemma sigmaPos_pm_sigmaNeg {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    sigmaPos p n ζ + (-1 : E) ^ n * sigmaNeg p n ζ = gaussTau p ζ := by
  rw [← sum_aiNode_pm_inv_eq_gaussTau hpn hζ]
  unfold sigmaPos sigmaNeg
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]

lemma sum_erase_zero_aiNode_sq {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    ∑ m ∈ Finset.univ.erase (0 : Fin (n + 1)), (aiNode p n ζ m) ^ 2 = -SBarVal p n ζ := by
  have h1 := Finset.add_sum_erase Finset.univ (fun m : Fin (n + 1) => yiNode p n ζ m)
    (Finset.mem_univ 0)
  rw [yiNode_zero] at h1
  have h2 : ∑ m ∈ Finset.univ.erase (0 : Fin (n + 1)), (aiNode p n ζ m) ^ 2 =
      ∑ m ∈ Finset.univ.erase (0 : Fin (n + 1)), yiNode p n ζ m :=
    Finset.sum_congr rfl fun m _ => aiNode_sq hpn ζ m
  rw [h2]
  have hS := SVal_add_SBarVal hpn hn hζ
  unfold SVal at hS
  linear_combination h1 + hS

lemma sum_erase_zero_aiNode_inv_sq {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1)
    (ζ : E) :
    ∑ m ∈ Finset.univ.erase (0 : Fin (n + 1)), ((aiNode p n ζ m)⁻¹) ^ 2 =
      SBarVal p n ζ - 1 := by
  have h1 := Finset.add_sum_erase Finset.univ (fun m : Fin (n + 1) => (yiNode p n ζ m)⁻¹)
    (Finset.mem_univ 0)
  rw [yiNode_zero, inv_one] at h1
  have h2 : ∑ m ∈ Finset.univ.erase (0 : Fin (n + 1)), ((aiNode p n ζ m)⁻¹) ^ 2 =
      ∑ m ∈ Finset.univ.erase (0 : Fin (n + 1)), (yiNode p n ζ m)⁻¹ :=
    Finset.sum_congr rfl fun m _ => by rw [inv_pow, aiNode_sq hpn ζ m]
  rw [h2]
  unfold SBarVal
  linear_combination h1

lemma prod_erase_zero_aiNode (p n : ℕ) [Fact p.Prime] (ζ : E) :
    ∏ m ∈ Finset.univ.erase (0 : Fin (n + 1)), aiNode p n ζ m = DeltaVal p n ζ := by
  unfold DeltaVal
  have hm := Finset.mul_prod_erase Finset.univ (aiNode p n ζ) (Finset.mem_univ 0)
  rw [aiNode_zero, one_mul] at hm
  exact hm

lemma prod_X_sub_C_eq_C_mul_prod_one_sub {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (d : ι → E) (hd : ∀ m ∈ S, d m ≠ 0) :
    (∏ m ∈ S, (X - C (d m))) =
      C ((-1 : E) ^ S.card * ∏ m ∈ S, d m) * ∏ m ∈ S, (1 - C ((d m)⁻¹) * X) := by
  have hfac : ∀ m ∈ S, (X - C (d m)) = C (-d m) * (1 - C ((d m)⁻¹) * X) := fun m hm => by
    rw [mul_sub, mul_one, ← mul_assoc, ← C_mul]
    have h1 : (-d m) * (d m)⁻¹ = -1 := by field_simp [hd m hm]
    rw [h1]
    simp only [map_neg, map_one]
    ring
  rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib]
  congr 1
  have hC : (∏ m ∈ S, C (-d m)) = C (∏ m ∈ S, -d m) := (map_prod C _ S).symm
  rw [hC]
  congr 1
  conv_lhs => arg 2; ext m; rw [show -d m = (-1 : E) * d m by ring]
  rw [Finset.prod_mul_distrib, Finset.prod_const]

lemma prod_X_add_C_eq_C_mul_prod_one_sub {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (d : ι → E) (hd : ∀ m ∈ S, d m ≠ 0) :
    (∏ m ∈ S, (X + C (d m))) =
      C (∏ m ∈ S, d m) * ∏ m ∈ S, (1 - C (-(d m)⁻¹) * X) := by
  have heq : (∏ m ∈ S, (X + C (d m))) = ∏ m ∈ S, (X - C (-d m)) := by
    refine Finset.prod_congr rfl fun m _ => by rw [map_neg, sub_neg_eq_add]
  rw [heq, prod_X_sub_C_eq_C_mul_prod_one_sub S (fun m => -d m)
    (fun m hm => neg_ne_zero.mpr (hd m hm))]
  congr 1
  · congr 1
    have hneg : (∏ m ∈ S, -d m) = (-1 : E) ^ S.card * ∏ m ∈ S, d m := by
      conv_lhs => arg 2; ext m; rw [show -d m = (-1 : E) * d m by ring]
      rw [Finset.prod_mul_distrib, Finset.prod_const]
    rw [hneg, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  · refine Finset.prod_congr rfl fun m _ => by rw [inv_neg]

lemma coeff_X_mul_zero (P : E[X]) : (X * P).coeff 0 = 0 := by
  rw [Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul]

lemma coeff_X_mul_succ (P : E[X]) (k : ℕ) : (X * P).coeff (k + 1) = P.coeff k := by
  rw [mul_comm X P, Polynomial.coeff_mul_X]

lemma coeff_X_mul_one (P : E[X]) : (X * P).coeff 1 = P.coeff 0 :=
  coeff_X_mul_succ P 0

lemma coeff_X_mul_two (P : E[X]) : (X * P).coeff 2 = P.coeff 1 :=
  coeff_X_mul_succ P 1

lemma coeff_sum_C_mulVec_transpose {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) E)
    (u : Fin (n + 1) → E) (F : Fin (n + 1) → E[X]) (m : ℕ) :
    (∑ j : Fin (n + 1), C ((Mᵀ *ᵥ u) j) * F j).coeff m =
      dotProduct u (M *ᵥ fun j => (F j).coeff m) := by
  rw [poly_coeff_sum]
  simp_rw [Polynomial.coeff_C_mul]
  have hdot : dotProduct (Mᵀ *ᵥ u) (fun j => (F j).coeff m) =
      dotProduct u (M *ᵥ fun j => (F j).coeff m) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  exact hdot

lemma eval_sum_C_mulVec_transpose {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) E)
    (u : Fin (n + 1) → E) (F : Fin (n + 1) → E[X]) (w : E) :
    (∑ j : Fin (n + 1), C ((Mᵀ *ᵥ u) j) * F j).eval w =
      dotProduct u (M *ᵥ fun j => (F j).eval w) := by
  rw [poly_eval_sum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C]
  have hdot : dotProduct (Mᵀ *ᵥ u) (fun j => (F j).eval w) =
      dotProduct u (M *ᵥ fun j => (F j).eval w) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  exact hdot

/-! #### Coefficient & Generating-Polynomial Identities for `p ≡ 3 (mod 4)` -/

def kVec (p n : ℕ) [Fact p.Prime] (ζ : E) (m : ℕ) : Fin (n + 1) → E :=
  fun j => (CBasis p n ζ j).coeff m

def kRevVec (p n : ℕ) [Fact p.Prime] (ζ : E) (m : ℕ) : Fin (n + 1) → E :=
  fun j => (CRevPoly p n ζ j).coeff m

lemma E1Poly_coeffs {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    (E1Poly p n ζ).coeff 0 = 1 ∧
    (E1Poly p n ζ).coeff 1 = -sigmaPos p n ζ ∧
    2 * (E1Poly p n ζ).coeff 2 = (sigmaPos p n ζ) ^ 2 + SBarVal p n ζ := by
  unfold E1Poly
  rcases prod_one_sub_C_mul_X_coeffs
    (Finset.univ.erase (0 : Fin (n + 1))) (aiNode p n ζ) with ⟨hc0, hc1, hc2⟩
  refine ⟨hc0, hc1, ?_⟩
  rw [hc2, sum_erase_zero_aiNode_sq hpn hn hζ]
  unfold sigmaPos; ring

lemma RnumPoly_coeffs {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    (hp_mod : p % 4 = 3) {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    (RnumPoly p n ζ).coeff 0 = DeltaVal p n ζ ∧
    (RnumPoly p n ζ).coeff 1 = -DeltaVal p n ζ * sigmaNeg p n ζ ∧
    2 * (RnumPoly p n ζ).coeff 2 =
      DeltaVal p n ζ * ((sigmaNeg p n ζ) ^ 2 + 1 - SBarVal p n ζ) := by
  have hn_odd : ∃ m : ℕ, n = 2 * m + 1 := ⟨n / 2, by omega⟩
  have hεm1 : (-1 : E) ^ n = -1 := by
    rcases hn_odd with ⟨m, rfl⟩
    rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
  have hR_eq : RnumPoly p n ζ =
      C (DeltaVal p n ζ) *
        ∏ m ∈ Finset.univ.erase (0 : Fin (n + 1)), (1 - C ((aiNode p n ζ m)⁻¹) * X) := by
    unfold RnumPoly
    rw [prod_X_sub_C_eq_C_mul_prod_one_sub _ _ (fun m _ => aiNode_ne_zero hpn hn hζ m),
      show (Finset.univ.erase (0 : Fin (n + 1))).card = n by simp,
      hεm1, prod_erase_zero_aiNode, neg_one_mul, map_neg, neg_mul, neg_neg]
  rw [hR_eq]
  rcases prod_one_sub_C_mul_X_coeffs
    (Finset.univ.erase (0 : Fin (n + 1))) (fun m => (aiNode p n ζ m)⁻¹) with ⟨hc0, hc1, hc2⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [Polynomial.coeff_C_mul, hc0, mul_one]
  · rw [Polynomial.coeff_C_mul, hc1]; unfold sigmaNeg; ring
  · rw [Polynomial.coeff_C_mul]
    calc
      2 * (DeltaVal p n ζ * (∏ m ∈ Finset.univ.erase 0, (1 - C (aiNode p n ζ m)⁻¹ * X)).coeff 2)
          = DeltaVal p n ζ *
              (2 * (∏ m ∈ Finset.univ.erase 0, (1 - C (aiNode p n ζ m)⁻¹ * X)).coeff 2) := by ring
      _ = _ := by
            rw [hc2, sum_erase_zero_aiNode_inv_sq hpn ζ]
            unfold sigmaNeg; ring

lemma kVec_basis_rels {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    vPowVec p n ζ 1 = -kVec p n ζ 0 ∧
    oneVec E n - vPowVec p n ζ 2 = kVec p n ζ 1 + sigmaPos p n ζ • kVec p n ζ 0 := by
  rcases E1Poly_coeffs hpn hn hζ with ⟨he0, he1, _⟩
  have hk0 : ∀ j : Fin (n + 1), kVec p n ζ 0 j = -aiNode p n ζ j := fun j => by
    have hc0 := congrArg (fun P => P.coeff 0) (one_sub_mul_CBasis p n ζ j)
    rw [sub_mul, one_mul, mul_assoc, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      coeff_X_mul_zero, mul_zero, sub_zero,
      sub_mul, Polynomial.coeff_sub, coeff_X_mul_zero, zero_sub, Polynomial.coeff_C_mul,
      he0, mul_one] at hc0
    exact hc0
  refine ⟨?_, ?_⟩
  · ext j
    simp [vPowVec, hk0 j]
  · ext j
    have hc1 := congrArg (fun P => P.coeff 1) (one_sub_mul_CBasis p n ζ j)
    rw [sub_mul, one_mul, mul_assoc, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      coeff_X_mul_one, sub_mul, Polynomial.coeff_sub, coeff_X_mul_one, Polynomial.coeff_C_mul,
      he0, he1] at hc1
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, oneVec, vPowVec]
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
    change kVec p n ζ 1 j - aiNode p n ζ j * kVec p n ζ 0 j =
      1 - aiNode p n ζ j * (-sigmaPos p n ζ) at hc1
    rw [hk0 j] at hc1 ⊢
    linear_combination -hc1

lemma kRevVec_basis_rels {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    (hp_mod : p % 4 = 3) {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    kRevVec p n ζ 0 = DeltaVal p n ζ • vPowVec p n ζ (-1) ∧
    (2 * DeltaVal p n ζ) • (vPowVec p n ζ (-3) - SBarVal p n ζ • vPowVec p n ζ (-1)) =
      (2 : E) • kRevVec p n ζ 2 + (2 * sigmaNeg p n ζ) • kRevVec p n ζ 1 +
        (1 - SBarVal p n ζ + (sigmaNeg p n ζ) ^ 2) • kRevVec p n ζ 0 := by
  rcases RnumPoly_coeffs hpn hn hp_mod hζ with ⟨hr0, hr1, hr2⟩
  have hE0 : ∀ j : Fin (n + 1), aiNode p n ζ j * kRevVec p n ζ 0 j = DeltaVal p n ζ := fun j => by
    have hc0 := congrArg (fun P => P.coeff 0) (X_sub_mul_CRevPoly p n ζ j)
    rw [sub_mul, Polynomial.coeff_sub, coeff_X_mul_zero, zero_sub, Polynomial.coeff_C_mul,
      sub_mul, mul_assoc, one_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      coeff_X_mul_zero, mul_zero, zero_sub, hr0] at hc0
    exact neg_inj.mp hc0
  refine ⟨?_, ?_⟩
  · ext j
    have hai0 := aiNode_ne_zero hpn hn hζ j
    simp only [Pi.smul_apply, smul_eq_mul, vPowVec, zpow_neg_one]
    rw [eq_mul_inv_iff_mul_eq₀ hai0, mul_comm]
    exact hE0 j
  · ext j
    have hai0 := aiNode_ne_zero hpn hn hζ j
    apply mul_left_cancel₀ (pow_ne_zero 3 hai0)
    have hE1 : aiNode p n ζ j * kRevVec p n ζ 1 j - kRevVec p n ζ 0 j =
        -DeltaVal p n ζ * aiNode p n ζ j - DeltaVal p n ζ * sigmaNeg p n ζ := by
      have hc1 := congrArg (fun P => P.coeff 1) (X_sub_mul_CRevPoly p n ζ j)
      rw [sub_mul, Polynomial.coeff_sub, coeff_X_mul_one,
        Polynomial.coeff_C_mul, sub_mul, mul_assoc, one_mul, Polynomial.coeff_sub,
        Polynomial.coeff_C_mul, coeff_X_mul_one, hr0, hr1] at hc1
      change kRevVec p n ζ 0 j - aiNode p n ζ j * kRevVec p n ζ 1 j = _ at hc1
      linear_combination -hc1
    have hE2 : 2 * aiNode p n ζ j * kRevVec p n ζ 2 j - 2 * kRevVec p n ζ 1 j =
        2 * DeltaVal p n ζ * sigmaNeg p n ζ * aiNode p n ζ j +
          DeltaVal p n ζ * ((sigmaNeg p n ζ) ^ 2 + 1 - SBarVal p n ζ) := by
      have hc2 := congrArg (fun P => P.coeff 2) (X_sub_mul_CRevPoly p n ζ j)
      rw [sub_mul, Polynomial.coeff_sub, coeff_X_mul_two,
        Polynomial.coeff_C_mul, sub_mul, mul_assoc, one_mul, Polynomial.coeff_sub,
        Polynomial.coeff_C_mul, coeff_X_mul_two, hr1] at hc2
      change kRevVec p n ζ 1 j - aiNode p n ζ j * kRevVec p n ζ 2 j =
        aiNode p n ζ j * (-DeltaVal p n ζ * sigmaNeg p n ζ) - (RnumPoly p n ζ).coeff 2 at hc2
      linear_combination -2 * hc2 + hr2
    have hlhs :
        (aiNode p n ζ j) ^ 3 *
          (((2 * DeltaVal p n ζ) •
            (vPowVec p n ζ (-3) - SBarVal p n ζ • vPowVec p n ζ (-1))) j) =
        2 * DeltaVal p n ζ * (1 - SBarVal p n ζ * (aiNode p n ζ j) ^ 2) := by
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, vPowVec,
        show (-(3 : ℤ)) = -((3 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]
      field_simp [hai0]
    rw [hlhs]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination
      -(aiNode p n ζ j) ^ 2 * hE2 -
      (2 * aiNode p n ζ j + 2 * sigmaNeg p n ζ * (aiNode p n ζ j) ^ 2) * hE1 -
      (2 + 2 * sigmaNeg p n ζ * aiNode p n ζ j +
        (1 - SBarVal p n ζ + (sigmaNeg p n ζ) ^ 2) * (aiNode p n ζ j) ^ 2) * (hE0 j)

lemma KInv_gen_polys {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    (hp_mod : p % 4 = 3) {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    let KInv := KInvMat hpn hn hp_mod ζ
    (∑ j : Fin (n + 1), C ((KInvᵀ *ᵥ Pi.single 0 1) j) * CBasis p n ζ j) = -RnumPoly p n ζ ∧
    (∑ j : Fin (n + 1), C ((KInvᵀ *ᵥ Pi.single 0 1) j) * CRevPoly p n ζ j) = E1Poly p n ζ ∧
    (∑ j : Fin (n + 1), C ((KInvᵀ *ᵥ kVec p n ζ 0) j) * CBasis p n ζ j) =
      X * (C (DeltaVal p n ζ) * RnumPoly p n ζ - E1Poly p n ζ) ∧
    X * (∑ j : Fin (n + 1), C ((KInvᵀ *ᵥ kRevVec p n ζ 0) j) * CBasis p n ζ j) =
      C (DeltaVal p n ζ) * E1Poly p n ζ - RnumPoly p n ζ ∧
    (∑ j : Fin (n + 1), C ((KInvᵀ *ᵥ kRevVec p n ζ 0) j) * CRevPoly p n ζ j) =
      X * (E1Poly p n ζ - C (DeltaVal p n ζ) * RnumPoly p n ζ) := by
  intro KInv
  have h1 :
      (∑ j : Fin (n + 1), C ((KInvᵀ *ᵥ Pi.single 0 1) j) * CBasis p n ζ j) = -RnumPoly p n ζ := by
    apply poly_eq_of_eval_all fun w => ?_
    rw [eval_sum_C_mulVec_transpose, Polynomial.eval_neg]
    exact KInvMat_e0_CBasis_eval hpn hn hp_mod hζ w
  have h2 :
      (∑ j : Fin (n + 1), C ((KInvᵀ *ᵥ Pi.single 0 1) j) * CRevPoly p n ζ j) = E1Poly p n ζ := by
    apply poly_eq_of_eval_ne_zero fun w hw => ?_
    rw [eval_sum_C_mulVec_transpose]
    have hv : (fun j => (CRevPoly p n ζ j).eval w) =
        (w ^ n) • fun j => (CBasis p n ζ j).eval (w⁻¹) := by
      ext j; exact CRevPoly_eval_eq hn ζ j hw
    rw [hv, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
      KInvMat_e0_CBasis_eval hpn hn hp_mod hζ (w⁻¹), mul_neg,
      RnumPoly_eval_inv_mul_pow ζ hw, neg_neg]
  have h3 :
      (∑ j : Fin (n + 1), C ((KInvᵀ *ᵥ kVec p n ζ 0) j) * CBasis p n ζ j) =
        X * (C (DeltaVal p n ζ) * RnumPoly p n ζ - E1Poly p n ζ) := by
    apply poly_eq_of_eval_all fun w => ?_
    rw [eval_sum_C_mulVec_transpose, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
    have hk0 : kVec p n ζ 0 = fun l => (CBasis p n ζ l).eval 0 := by
      ext l; exact Polynomial.coeff_zero_eq_eval_zero _
    have htp := KInvMat_two_point_CBasis_eval hpn hn hp_mod hζ 0 w
    rw [zero_mul, sub_zero, one_mul, sub_zero,
      RnumPoly_eval_zero hpn hp_mod ζ, E1Poly_eval_zero, one_mul, ← hk0] at htp
    exact htp
  -- Auxiliary identity in `z` for fixed `w` to evaluate `kRevVec 0 ⬝ᵥ (KInv *ᵥ CBasis(w))`
  have h4_eval : ∀ w : E,
      w * dotProduct (kRevVec p n ζ 0) (KInv *ᵥ fun j => (CBasis p n ζ j).eval w) =
        DeltaVal p n ζ * (E1Poly p n ζ).eval w - (RnumPoly p n ζ).eval w := fun w => by
    have hz_poly :
        (X - C w) * (∑ l : Fin (n + 1), C ((KInv *ᵥ fun j => (CBasis p n ζ j).eval w) l) *
            CRevPoly p n ζ l) =
          (C w * X - 1) *
            (C ((E1Poly p n ζ).eval w) * RnumPoly p n ζ -
              C ((RnumPoly p n ζ).eval w) * E1Poly p n ζ) := by
      apply poly_eq_of_eval_ne_zero fun z hz => ?_
      rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        poly_eval_sum]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, CRevPoly_eval_eq hn ζ _ hz]
      have hdot_z :
          (∑ x : Fin (n + 1),
            (KInv *ᵥ fun j => (CBasis p n ζ j).eval w) x *
              (z ^ n * (CBasis p n ζ x).eval (z⁻¹))) =
          z ^ n * dotProduct (fun l => (CBasis p n ζ l).eval (z⁻¹))
            (KInv *ᵥ fun j => (CBasis p n ζ j).eval w) := by
        simp only [dotProduct]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [hdot_z]
      have htp := KInvMat_two_point_CBasis_eval hpn hn hp_mod hζ (z⁻¹) w
      have hmul_z := congrArg (fun t => z ^ (n + 1) * t) htp
      have hlhs_z :
          z ^ (n + 1) *
            ((1 - z⁻¹ * w) *
              dotProduct (fun l => (CBasis p n ζ l).eval (z⁻¹))
                (KInv *ᵥ fun i => (CBasis p n ζ i).eval w)) =
          (z - w) *
            (z ^ n *
              dotProduct (fun l => (CBasis p n ζ l).eval (z⁻¹))
                (KInv *ᵥ fun j => (CBasis p n ζ j).eval w)) := by
        rw [pow_succ']
        have hz1 : z * (1 - z⁻¹ * w) = z - w := by field_simp [hz]
        calc
          z * z ^ n *
              ((1 - z⁻¹ * w) *
                dotProduct (fun l => (CBasis p n ζ l).eval (z⁻¹))
                  (KInv *ᵥ fun i => (CBasis p n ζ i).eval w))
              = (z * (1 - z⁻¹ * w)) *
                  (z ^ n *
                    dotProduct (fun l => (CBasis p n ζ l).eval (z⁻¹))
                      (KInv *ᵥ fun i => (CBasis p n ζ i).eval w)) := by ring
          _ = _ := by rw [hz1]
      have hrhs_z :
          z ^ (n + 1) *
            ((w - z⁻¹) *
              ((RnumPoly p n ζ).eval (z⁻¹) * (RnumPoly p n ζ).eval w -
                (E1Poly p n ζ).eval (z⁻¹) * (E1Poly p n ζ).eval w)) =
          ((C w * X - 1) *
            (C ((E1Poly p n ζ).eval w) * RnumPoly p n ζ -
              C ((RnumPoly p n ζ).eval w) * E1Poly p n ζ)).eval z := by
        rw [pow_succ',
          show z * z ^ n *
              ((w - z⁻¹) *
                ((RnumPoly p n ζ).eval (z⁻¹) * (RnumPoly p n ζ).eval w -
                  (E1Poly p n ζ).eval (z⁻¹) * (E1Poly p n ζ).eval w)) =
            (z * (w - z⁻¹)) *
              ((z ^ n * (RnumPoly p n ζ).eval (z⁻¹)) * (RnumPoly p n ζ).eval w -
                (z ^ n * (E1Poly p n ζ).eval (z⁻¹)) * (E1Poly p n ζ).eval w) by ring,
          RnumPoly_eval_inv_mul_pow ζ hz, E1Poly_eval_inv_mul_pow ζ hz]
        simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
          Polynomial.eval_C, Polynomial.eval_X]
        field_simp [hz]
        ring
      rw [hlhs_z, hrhs_z, Polynomial.eval_mul] at hmul_z
      exact hmul_z
    have hev0 := congrArg (Polynomial.eval 0) hz_poly
    rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      zero_sub, poly_eval_sum] at hev0
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one, mul_zero, zero_sub,
      RnumPoly_eval_zero hpn hp_mod ζ, E1Poly_eval_zero, mul_one] at hev0
    have hdot0 :
        (∑ x : Fin (n + 1),
          (KInv *ᵥ fun j => (CBasis p n ζ j).eval w) x * (CRevPoly p n ζ x).eval 0) =
        dotProduct (kRevVec p n ζ 0) (KInv *ᵥ fun j => (CBasis p n ζ j).eval w) := by
      simp only [dotProduct, kRevVec, Polynomial.coeff_zero_eq_eval_zero]
      exact Finset.sum_congr rfl fun x _ => mul_comm _ _
    rw [hdot0] at hev0
    linear_combination -hev0
  have h4 :
      X * (∑ j : Fin (n + 1), C ((KInvᵀ *ᵥ kRevVec p n ζ 0) j) * CBasis p n ζ j) =
        C (DeltaVal p n ζ) * E1Poly p n ζ - RnumPoly p n ζ := by
    apply poly_eq_of_eval_all fun w => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_X, eval_sum_C_mulVec_transpose,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
    exact h4_eval w
  have h5 :
      (∑ j : Fin (n + 1), C ((KInvᵀ *ᵥ kRevVec p n ζ 0) j) * CRevPoly p n ζ j) =
        X * (E1Poly p n ζ - C (DeltaVal p n ζ) * RnumPoly p n ζ) := by
    apply poly_eq_of_eval_ne_zero fun w hw => ?_
    rw [eval_sum_C_mulVec_transpose, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
    have hv : (fun j => (CRevPoly p n ζ j).eval w) =
        (w ^ n) • fun j => (CBasis p n ζ j).eval (w⁻¹) := by
      ext j; exact CRevPoly_eval_eq hn ζ j hw
    rw [hv, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
    have h4w := congrArg (fun t => w ^ (n + 1) * t) (h4_eval (w⁻¹))
    have hl : w ^ (n + 1) *
        (w⁻¹ * dotProduct (kRevVec p n ζ 0) (KInv *ᵥ fun j => (CBasis p n ζ j).eval (w⁻¹))) =
        w ^ n * dotProduct (kRevVec p n ζ 0) (KInv *ᵥ fun j => (CBasis p n ζ j).eval (w⁻¹)) := by
      rw [pow_succ', ← mul_assoc, mul_comm w (w ^ n), mul_assoc (w ^ n),
        mul_inv_cancel₀ hw, mul_one]
    have hr : w ^ (n + 1) *
        (DeltaVal p n ζ * (E1Poly p n ζ).eval (w⁻¹) - (RnumPoly p n ζ).eval (w⁻¹)) =
        w * ((E1Poly p n ζ).eval w - DeltaVal p n ζ * (RnumPoly p n ζ).eval w) := by
      rw [pow_succ',
        show w * w ^ n *
            (DeltaVal p n ζ * (E1Poly p n ζ).eval (w⁻¹) - (RnumPoly p n ζ).eval (w⁻¹)) =
          w * (DeltaVal p n ζ * (w ^ n * (E1Poly p n ζ).eval (w⁻¹)) -
            (w ^ n * (RnumPoly p n ζ).eval (w⁻¹))) by ring,
        E1Poly_eval_inv_mul_pow ζ hw, RnumPoly_eval_inv_mul_pow ζ hw]
      ring
    rw [hl, hr] at h4w
    exact h4w
  exact ⟨h1, h2, h3, h4, h5⟩

/-! #### Coefficient & Generating-Polynomial Identities for `p ≡ 1 (mod 4)` -/

def bVec (p n : ℕ) [Fact p.Prime] (ζ : E) (m : ℕ) : Fin (n + 1) → E :=
  fun j => (BBasis p n ζ j).coeff m

def bRevVec (p n : ℕ) [Fact p.Prime] (ζ : E) (m : ℕ) : Fin (n + 1) → E :=
  fun j => (BRevPoly p n ζ j).coeff m

lemma D1Poly_coeffs {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    (D1Poly p n ζ).coeff 0 = 1 ∧
    (D1Poly p n ζ).coeff 1 = sigmaPos p n ζ ∧
    2 * (D1Poly p n ζ).coeff 2 = (sigmaPos p n ζ) ^ 2 + SBarVal p n ζ := by
  have hD_eq : D1Poly p n ζ =
      ∏ m ∈ Finset.univ.erase (0 : Fin (n + 1)), (1 - C (-aiNode p n ζ m) * X) := by
    unfold D1Poly
    refine Finset.prod_congr rfl fun m _ => by rw [map_neg, neg_mul, sub_neg_eq_add]
  rw [hD_eq]
  rcases prod_one_sub_C_mul_X_coeffs
    (Finset.univ.erase (0 : Fin (n + 1))) (fun m => -aiNode p n ζ m) with ⟨hc0, hc1, hc2⟩
  have hsum_neg : (∑ m ∈ Finset.univ.erase (0 : Fin (n + 1)), -aiNode p n ζ m) =
      -sigmaPos p n ζ := by
    unfold sigmaPos; rw [Finset.sum_neg_distrib]
  have hsq_neg : (∑ m ∈ Finset.univ.erase (0 : Fin (n + 1)), (-aiNode p n ζ m) ^ 2) =
      -SBarVal p n ζ := by
    rw [← sum_erase_zero_aiNode_sq hpn hn hζ]
    exact Finset.sum_congr rfl fun m _ => neg_sq _
  refine ⟨hc0, ?_, ?_⟩
  · rw [hc1, hsum_neg, neg_neg]
  · rw [hc2, hsum_neg, hsq_neg]; ring

lemma Q1Poly_coeffs {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    (hp_mod : p % 4 = 1) {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    (Q1Poly p n ζ).coeff 0 = DeltaVal p n ζ ∧
    (Q1Poly p n ζ).coeff 1 = -DeltaVal p n ζ * sigmaNeg p n ζ ∧
    2 * (Q1Poly p n ζ).coeff 2 =
      DeltaVal p n ζ * ((sigmaNeg p n ζ) ^ 2 + 1 - SBarVal p n ζ) := by
  have hn_even : ∃ m : ℕ, n = 2 * m := ⟨n / 2, by omega⟩
  have hε1 : (-1 : E) ^ n = 1 := by
    rcases hn_even with ⟨m, rfl⟩
    rw [pow_mul, neg_one_sq, one_pow]
  have hQ_eq : Q1Poly p n ζ =
      C (DeltaVal p n ζ) *
        ∏ m ∈ Finset.univ.erase (0 : Fin (n + 1)), (1 - C ((aiNode p n ζ m)⁻¹) * X) := by
    unfold Q1Poly
    rw [prod_X_sub_C_eq_C_mul_prod_one_sub _ _ (fun m _ => aiNode_ne_zero hpn hn hζ m),
      show (Finset.univ.erase (0 : Fin (n + 1))).card = n by simp,
      hε1, one_mul, prod_erase_zero_aiNode]
  rw [hQ_eq]
  rcases prod_one_sub_C_mul_X_coeffs
    (Finset.univ.erase (0 : Fin (n + 1))) (fun m => (aiNode p n ζ m)⁻¹) with ⟨hc0, hc1, hc2⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [Polynomial.coeff_C_mul, hc0, mul_one]
  · rw [Polynomial.coeff_C_mul, hc1]; unfold sigmaNeg; ring
  · rw [Polynomial.coeff_C_mul]
    calc
      2 * (DeltaVal p n ζ * (∏ m ∈ Finset.univ.erase 0, (1 - C (aiNode p n ζ m)⁻¹ * X)).coeff 2)
          = DeltaVal p n ζ *
              (2 * (∏ m ∈ Finset.univ.erase 0, (1 - C (aiNode p n ζ m)⁻¹ * X)).coeff 2) := by ring
      _ = _ := by
            rw [hc2, sum_erase_zero_aiNode_inv_sq hpn ζ]
            unfold sigmaNeg; ring

lemma DRevPoly_coeffs {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    (DRevPoly p n ζ).coeff 0 = DeltaVal p n ζ ∧
    (DRevPoly p n ζ).coeff 1 = DeltaVal p n ζ * sigmaNeg p n ζ ∧
    2 * (DRevPoly p n ζ).coeff 2 =
      DeltaVal p n ζ * ((sigmaNeg p n ζ) ^ 2 + 1 - SBarVal p n ζ) := by
  have hDR_eq : DRevPoly p n ζ =
      C (DeltaVal p n ζ) *
        ∏ m ∈ Finset.univ.erase (0 : Fin (n + 1)), (1 - C (-(aiNode p n ζ m)⁻¹) * X) := by
    unfold DRevPoly
    rw [prod_X_add_C_eq_C_mul_prod_one_sub _ _ (fun m _ => aiNode_ne_zero hpn hn hζ m),
      prod_erase_zero_aiNode]
  rw [hDR_eq]
  rcases prod_one_sub_C_mul_X_coeffs
    (Finset.univ.erase (0 : Fin (n + 1))) (fun m => -(aiNode p n ζ m)⁻¹) with ⟨hc0, hc1, hc2⟩
  have hsum_neg : (∑ m ∈ Finset.univ.erase (0 : Fin (n + 1)), -(aiNode p n ζ m)⁻¹) =
      -sigmaNeg p n ζ := by
    unfold sigmaNeg; rw [Finset.sum_neg_distrib]
  have hsq_neg : (∑ m ∈ Finset.univ.erase (0 : Fin (n + 1)), (-(aiNode p n ζ m)⁻¹) ^ 2) =
      SBarVal p n ζ - 1 := by
    rw [← sum_erase_zero_aiNode_inv_sq hpn ζ]
    exact Finset.sum_congr rfl fun m _ => neg_sq _
  refine ⟨?_, ?_, ?_⟩
  · rw [Polynomial.coeff_C_mul, hc0, mul_one]
  · rw [Polynomial.coeff_C_mul, hc1, hsum_neg, neg_neg]
  · rw [Polynomial.coeff_C_mul]
    calc
      2 * (DeltaVal p n ζ * (∏ m ∈ Finset.univ.erase 0, (1 - C (-(aiNode p n ζ m)⁻¹) * X)).coeff 2)
          = DeltaVal p n ζ *
              (2 * (∏ m ∈ Finset.univ.erase 0, (1 - C (-(aiNode p n ζ m)⁻¹) * X)).coeff 2) := by ring
      _ = _ := by rw [hc2, hsum_neg, hsq_neg]; ring

lemma QRevPoly_coeffs {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    (QRevPoly p n ζ).coeff 0 = 1 ∧
    (QRevPoly p n ζ).coeff 1 = -sigmaPos p n ζ ∧
    2 * (QRevPoly p n ζ).coeff 2 = (sigmaPos p n ζ) ^ 2 + SBarVal p n ζ := by
  have heq : QRevPoly p n ζ = E1Poly p n ζ := rfl
  rw [heq]
  exact E1Poly_coeffs hpn hn hζ

lemma bVec_basis_rels {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    vPowVec p n ζ 1 = bVec p n ζ 0 ∧
    oneVec E n - vPowVec p n ζ 2 = bVec p n ζ 1 - sigmaPos p n ζ • bVec p n ζ 0 := by
  rcases D1Poly_coeffs hpn hn hζ with ⟨hd0, hd1, _⟩
  have hb0 : ∀ j : Fin (n + 1), bVec p n ζ 0 j = aiNode p n ζ j := fun j => by
    have hc0 := congrArg (fun P => P.coeff 0) (one_add_mul_BBasis p n ζ j)
    rw [add_mul, one_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      coeff_X_mul_zero, mul_zero, add_zero,
      add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, coeff_X_mul_zero,
      add_zero, hd0, mul_one] at hc0
    exact hc0
  refine ⟨?_, ?_⟩
  · ext j
    simp [vPowVec, hb0 j]
  · ext j
    have hc1 := congrArg (fun P => P.coeff 1) (one_add_mul_BBasis p n ζ j)
    rw [add_mul, one_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      coeff_X_mul_one, add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, coeff_X_mul_one,
      hd0, hd1] at hc1
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, oneVec, vPowVec]
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
    change bVec p n ζ 1 j + aiNode p n ζ j * bVec p n ζ 0 j =
      aiNode p n ζ j * sigmaPos p n ζ + 1 at hc1
    rw [hb0 j] at hc1 ⊢
    linear_combination -hc1

lemma bRevVec_basis_rels {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    bRevVec p n ζ 0 = DeltaVal p n ζ • vPowVec p n ζ (-1) ∧
    (2 * DeltaVal p n ζ) • (vPowVec p n ζ (-3) - SBarVal p n ζ • vPowVec p n ζ (-1)) =
      (2 : E) • bRevVec p n ζ 2 - (2 * sigmaNeg p n ζ) • bRevVec p n ζ 1 +
        (1 - SBarVal p n ζ + (sigmaNeg p n ζ) ^ 2) • bRevVec p n ζ 0 := by
  rcases DRevPoly_coeffs hpn hn hζ with ⟨hdr0, hdr1, hdr2⟩
  have hF0 : ∀ j : Fin (n + 1), aiNode p n ζ j * bRevVec p n ζ 0 j = DeltaVal p n ζ := fun j => by
    have hc0 := congrArg (fun P => P.coeff 0) (X_add_mul_BRevPoly p n ζ j)
    rw [add_mul, Polynomial.coeff_add, coeff_X_mul_zero, zero_add, Polynomial.coeff_C_mul,
      add_mul, mul_assoc, one_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      coeff_X_mul_zero, mul_zero, zero_add, hdr0] at hc0
    exact hc0
  refine ⟨?_, ?_⟩
  · ext j
    have hai0 := aiNode_ne_zero hpn hn hζ j
    simp only [Pi.smul_apply, smul_eq_mul, vPowVec, zpow_neg_one]
    rw [eq_mul_inv_iff_mul_eq₀ hai0, mul_comm]
    exact hF0 j
  · ext j
    have hai0 := aiNode_ne_zero hpn hn hζ j
    apply mul_left_cancel₀ (pow_ne_zero 3 hai0)
    have hF1 : bRevVec p n ζ 0 j + aiNode p n ζ j * bRevVec p n ζ 1 j =
        DeltaVal p n ζ * aiNode p n ζ j + DeltaVal p n ζ * sigmaNeg p n ζ := by
      have hc1 := congrArg (fun P => P.coeff 1) (X_add_mul_BRevPoly p n ζ j)
      rw [add_mul, Polynomial.coeff_add, coeff_X_mul_one,
        Polynomial.coeff_C_mul, add_mul, mul_assoc, one_mul, Polynomial.coeff_add,
        Polynomial.coeff_C_mul, coeff_X_mul_one, hdr0, hdr1] at hc1
      change bRevVec p n ζ 0 j + aiNode p n ζ j * bRevVec p n ζ 1 j = _ at hc1
      linear_combination hc1
    have hF2 : 2 * bRevVec p n ζ 1 j + 2 * aiNode p n ζ j * bRevVec p n ζ 2 j =
        2 * DeltaVal p n ζ * sigmaNeg p n ζ * aiNode p n ζ j +
          DeltaVal p n ζ * ((sigmaNeg p n ζ) ^ 2 + 1 - SBarVal p n ζ) := by
      have hc2 := congrArg (fun P => P.coeff 2) (X_add_mul_BRevPoly p n ζ j)
      rw [add_mul, Polynomial.coeff_add, coeff_X_mul_two,
        Polynomial.coeff_C_mul, add_mul, mul_assoc, one_mul, Polynomial.coeff_add,
        Polynomial.coeff_C_mul, coeff_X_mul_two, hdr1] at hc2
      change bRevVec p n ζ 1 j + aiNode p n ζ j * bRevVec p n ζ 2 j =
        aiNode p n ζ j * (DeltaVal p n ζ * sigmaNeg p n ζ) + (DRevPoly p n ζ).coeff 2 at hc2
      linear_combination 2 * hc2 + hdr2
    have hlhs :
        (aiNode p n ζ j) ^ 3 *
          (((2 * DeltaVal p n ζ) •
            (vPowVec p n ζ (-3) - SBarVal p n ζ • vPowVec p n ζ (-1))) j) =
        2 * DeltaVal p n ζ * (1 - SBarVal p n ζ * (aiNode p n ζ j) ^ 2) := by
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, vPowVec,
        show (-(3 : ℤ)) = -((3 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]
      field_simp [hai0]
    rw [hlhs]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination
      -(aiNode p n ζ j) ^ 2 * hF2 +
      (2 * aiNode p n ζ j + 2 * sigmaNeg p n ζ * (aiNode p n ζ j) ^ 2) * hF1 -
      (2 + 2 * sigmaNeg p n ζ * aiNode p n ζ j +
        (1 - SBarVal p n ζ + (sigmaNeg p n ζ) ^ 2) * (aiNode p n ζ j) ^ 2) * (hF0 j)

lemma KPlusInv_gen_polys {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    (hp_mod : p % 4 = 1) {ζ : E} (hζ : IsPrimitiveRoot ζ p)
    {apE bpE : E} (hap0 : apE ≠ 0) (hpellE : apE ^ 2 - (p : E) * bpE ^ 2 = -1)
    (heta' : (D1Poly p n ζ).eval 1 = (apE + bpE * gaussTau p ζ) * (D1Poly p n ζ).eval (-1)) :
    let KInv := KPlusInvMat hpn hn hp_mod ζ
    let β : E := -bpE * gaussTau p ζ / apE
    (∑ j : Fin (n + 1), C ((KInvᵀ *ᵥ Pi.single 0 1) j) * BBasis p n ζ j) =
      -C (apE⁻¹) * Q1Poly p n ζ ∧
    (∑ j : Fin (n + 1), C ((KInvᵀ *ᵥ Pi.single 0 1) j) * BRevPoly p n ζ j) =
      -C (apE⁻¹) * QRevPoly p n ζ ∧
    (∑ j : Fin (n + 1), C ((KInvᵀ *ᵥ bVec p n ζ 0) j) * BBasis p n ζ j) =
      X * (D1Poly p n ζ - C (DeltaVal p n ζ) * Q1Poly p n ζ) +
        C (β * DeltaVal p n ζ) * Q1Poly p n ζ ∧
    dotProduct (bVec p n ζ 1) (KInv *ᵥ bVec p n ζ 1) =
      2 * sigmaPos p n ζ + 2 * (DeltaVal p n ζ) ^ 2 * sigmaNeg p n ζ +
        β * (DeltaVal p n ζ) ^ 2 * (sigmaNeg p n ζ) ^ 2 ∧
    X * (∑ j : Fin (n + 1), C ((KInvᵀ *ᵥ bRevVec p n ζ 0) j) * BBasis p n ζ j) =
      C (DeltaVal p n ζ) * D1Poly p n ζ - Q1Poly p n ζ + C β * X * Q1Poly p n ζ ∧
    (∑ j : Fin (n + 1), C ((KInvᵀ *ᵥ bRevVec p n ζ 0) j) * BRevPoly p n ζ j) =
      X * (C (DeltaVal p n ζ) * DRevPoly p n ζ - QRevPoly p n ζ) + C β * QRevPoly p n ζ := by
  intro KInv β
  rcases KPlusInvMat_props hpn hn hp_mod hζ hap0 hpellE heta' with
    ⟨_, hKP_symm, _, he0_B, htp_raw⟩
  have htp : ∀ z w : E,
      (1 + z * w) *
        dotProduct (fun l => (BBasis p n ζ l).eval z)
          (KInv *ᵥ fun i => (BBasis p n ζ i).eval w) =
        (z + w) *
          ((D1Poly p n ζ).eval z * (D1Poly p n ζ).eval w -
            (Q1Poly p n ζ).eval z * (Q1Poly p n ζ).eval w) +
          β * (1 + z * w) * (Q1Poly p n ζ).eval z * (Q1Poly p n ζ).eval w := by
    intro z w
    change (1 + z * w) *
      dotProduct (fun l => (BBasis p n ζ l).eval z)
        (KPlusInvMat hpn hn hp_mod ζ *ᵥ fun i => (BBasis p n ζ i).eval w) = _
    rw [htp_raw z w]
    dsimp only [β]
    have hcoeff :
        ((z - 1) * (w - 1) - (1 + z * w) * ((apE + bpE * gaussTau p ζ) / apE)) =
          -(z + w) + (-bpE * gaussTau p ζ / apE) * (1 + z * w) := by
      field_simp [hap0]; ring
    rw [hcoeff]; ring
  have h1 :
      (∑ j : Fin (n + 1), C ((KInvᵀ *ᵥ Pi.single 0 1) j) * BBasis p n ζ j) =
        -C (apE⁻¹) * Q1Poly p n ζ := by
    apply poly_eq_of_eval_all fun w => ?_
    rw [eval_sum_C_mulVec_transpose, he0_B w, Polynomial.eval_mul, Polynomial.eval_neg,
      Polynomial.eval_C, div_eq_inv_mul]
    ring
  have h2 :
      (∑ j : Fin (n + 1), C ((KInvᵀ *ᵥ Pi.single 0 1) j) * BRevPoly p n ζ j) =
        -C (apE⁻¹) * QRevPoly p n ζ := by
    apply poly_eq_of_eval_ne_zero fun w hw => ?_
    rw [eval_sum_C_mulVec_transpose]
    have hv : (fun j => (BRevPoly p n ζ j).eval w) =
        (w ^ n) • fun j => (BBasis p n ζ j).eval (w⁻¹) := by
      ext j; exact BRevPoly_eval_eq hn ζ j hw
    rw [hv, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, he0_B (w⁻¹),
      Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C]
    have hQ : w ^ n * (Q1Poly p n ζ).eval (w⁻¹) = (QRevPoly p n ζ).eval w :=
      Q1Poly_eval_inv_mul_pow ζ hw
    calc
      w ^ n * (-(Q1Poly p n ζ).eval (w⁻¹) / apE)
          = -apE⁻¹ * (w ^ n * (Q1Poly p n ζ).eval (w⁻¹)) := by rw [div_eq_mul_inv]; ring
      _ = -apE⁻¹ * (QRevPoly p n ζ).eval w := by rw [hQ]
  have h3 :
      (∑ j : Fin (n + 1), C ((KInvᵀ *ᵥ bVec p n ζ 0) j) * BBasis p n ζ j) =
        X * (D1Poly p n ζ - C (DeltaVal p n ζ) * Q1Poly p n ζ) +
          C (β * DeltaVal p n ζ) * Q1Poly p n ζ := by
    apply poly_eq_of_eval_all fun w => ?_
    rw [eval_sum_C_mulVec_transpose, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval_C]
    have hb0 : bVec p n ζ 0 = fun l => (BBasis p n ζ l).eval 0 := by
      ext l; exact Polynomial.coeff_zero_eq_eval_zero _
    have htp0 := htp 0 w
    rw [zero_mul, add_zero, one_mul, zero_add, D1Poly_eval_zero, one_mul,
      Q1Poly_eval_zero hpn hp_mod ζ, ← hb0] at htp0
    linear_combination htp0
  -- Extract `bVec 1 ⬝ᵥ (KInv *ᵥ bVec 1)` from `[z^1]` of `htp`
  have h4 :
      dotProduct (bVec p n ζ 1) (KInv *ᵥ bVec p n ζ 1) =
        2 * sigmaPos p n ζ + 2 * (DeltaVal p n ζ) ^ 2 * sigmaNeg p n ζ +
          β * (DeltaVal p n ζ) ^ 2 * (sigmaNeg p n ζ) ^ 2 := by
    rcases D1Poly_coeffs hpn hn hζ with ⟨hd0, hd1, _⟩
    rcases Q1Poly_coeffs hpn hn hp_mod hζ with ⟨hq0, hq1, _⟩
    have hb1_poly :
        (∑ j : Fin (n + 1), C ((KInvᵀ *ᵥ bVec p n ζ 1) j) * BBasis p n ζ j) =
          (D1Poly p n ζ - C (DeltaVal p n ζ) * Q1Poly p n ζ) +
          X * (C (sigmaPos p n ζ) * D1Poly p n ζ +
                C (DeltaVal p n ζ * sigmaNeg p n ζ) * Q1Poly p n ζ) +
          C β * (C (-DeltaVal p n ζ * sigmaNeg p n ζ) * Q1Poly p n ζ +
                  X * (C (DeltaVal p n ζ) * Q1Poly p n ζ)) -
          X * (∑ j : Fin (n + 1), C ((KInvᵀ *ᵥ bVec p n ζ 0) j) * BBasis p n ζ j) := by
      apply poly_eq_of_eval_all fun w => ?_
      have hz_poly :
          (1 + C w * X) *
            (∑ l : Fin (n + 1), C ((KInv *ᵥ fun i => (BBasis p n ζ i).eval w) l) *
              BBasis p n ζ l) =
          (X + C w) *
            (C ((D1Poly p n ζ).eval w) * D1Poly p n ζ -
              C ((Q1Poly p n ζ).eval w) * Q1Poly p n ζ) +
          C (β * (Q1Poly p n ζ).eval w) * ((1 + C w * X) * Q1Poly p n ζ) := by
        apply poly_eq_of_eval_all fun z => ?_
        rw [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, poly_eval_sum]
        simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
          Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X]
        have hdot_z :
            (∑ x : Fin (n + 1),
              (KInv *ᵥ fun i => (BBasis p n ζ i).eval w) x * (BBasis p n ζ x).eval z) =
            dotProduct (fun l => (BBasis p n ζ l).eval z)
              (KInv *ᵥ fun i => (BBasis p n ζ i).eval w) := by
          simp only [dotProduct]
          exact Finset.sum_congr rfl fun x _ => mul_comm _ _
        rw [mul_comm w z, hdot_z, htp z w]
        ring
      have hc1 := congrArg (fun P => P.coeff 1) hz_poly
      rw [add_mul, one_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        coeff_X_mul_one] at hc1
      have hl1 :
          (∑ l : Fin (n + 1),
            C ((KInv *ᵥ fun i => (BBasis p n ζ i).eval w) l) * BBasis p n ζ l).coeff 1 =
          dotProduct (bVec p n ζ 1) (KInv *ᵥ fun i => (BBasis p n ζ i).eval w) := by
        rw [poly_coeff_sum]
        simp only [Polynomial.coeff_C_mul, dotProduct, bVec]
        exact Finset.sum_congr rfl fun l _ => mul_comm _ _
      have hl0 :
          (∑ l : Fin (n + 1),
            C ((KInv *ᵥ fun i => (BBasis p n ζ i).eval w) l) * BBasis p n ζ l).coeff 0 =
          dotProduct (bVec p n ζ 0) (KInv *ᵥ fun i => (BBasis p n ζ i).eval w) := by
        rw [poly_coeff_sum]
        simp only [Polynomial.coeff_C_mul, dotProduct, bVec]
        exact Finset.sum_congr rfl fun l _ => mul_comm _ _
      rw [hl1, hl0] at hc1
      rw [Polynomial.coeff_add, add_mul, Polynomial.coeff_add,
        coeff_X_mul_one, Polynomial.coeff_C_mul,
        Polynomial.coeff_sub, Polynomial.coeff_sub,
        Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
        Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
        Polynomial.coeff_C_mul, add_mul, one_mul,
        show C w * X * Q1Poly p n ζ = C w * (X * Q1Poly p n ζ) by rw [mul_assoc],
        Polynomial.coeff_add,
        Polynomial.coeff_C_mul, coeff_X_mul_one,
        hd0, hd1, hq0, hq1] at hc1
      rw [eval_sum_C_mulVec_transpose]
      simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, eval_sum_C_mulVec_transpose]
      linear_combination hc1
    have hc1_w := congrArg (fun P => P.coeff 1) hb1_poly
    rw [coeff_sum_C_mulVec_transpose, h3] at hc1_w
    change dotProduct (bVec p n ζ 1) (KInv *ᵥ bVec p n ζ 1) = _ at hc1_w
    rw [hc1_w]
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      coeff_X_mul_one, coeff_X_mul_zero, hd0, hd1, hq0, hq1]
    ring
  -- Reciprocal identities `h5` (`bRevVec 0` with `BBasis`) and `h6` (`bRevVec 0` with `BRevPoly`)
  have h5_eval : ∀ w : E,
      w * dotProduct (bRevVec p n ζ 0) (KInv *ᵥ fun j => (BBasis p n ζ j).eval w) =
        DeltaVal p n ζ * (D1Poly p n ζ).eval w - (Q1Poly p n ζ).eval w +
          β * w * (Q1Poly p n ζ).eval w := fun w => by
    have hz_poly :
        (X + C w) * (∑ l : Fin (n + 1), C ((KInv *ᵥ fun j => (BBasis p n ζ j).eval w) l) *
            BRevPoly p n ζ l) =
          (1 + C w * X) *
            (C ((D1Poly p n ζ).eval w) * DRevPoly p n ζ -
              C ((Q1Poly p n ζ).eval w) * QRevPoly p n ζ) +
          C (β * (Q1Poly p n ζ).eval w) * ((X + C w) * QRevPoly p n ζ) := by
      apply poly_eq_of_eval_ne_zero fun z hz => ?_
      rw [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
        poly_eval_sum]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, BRevPoly_eval_eq hn ζ _ hz]
      have hdot_z :
          (∑ x : Fin (n + 1),
            (KInv *ᵥ fun j => (BBasis p n ζ j).eval w) x *
              (z ^ n * (BBasis p n ζ x).eval (z⁻¹))) =
          z ^ n * dotProduct (fun l => (BBasis p n ζ l).eval (z⁻¹))
            (KInv *ᵥ fun j => (BBasis p n ζ j).eval w) := by
        simp only [dotProduct]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [hdot_z]
      have hmul_z := congrArg (fun t => z ^ (n + 1) * t) (htp (z⁻¹) w)
      have hlhs_z :
          z ^ (n + 1) *
            ((1 + z⁻¹ * w) *
              dotProduct (fun l => (BBasis p n ζ l).eval (z⁻¹))
                (KInv *ᵥ fun i => (BBasis p n ζ i).eval w)) =
          (z + w) *
            (z ^ n *
              dotProduct (fun l => (BBasis p n ζ l).eval (z⁻¹))
                (KInv *ᵥ fun j => (BBasis p n ζ j).eval w)) := by
        rw [pow_succ']
        have hz1 : z * (1 + z⁻¹ * w) = z + w := by field_simp [hz]
        calc
          z * z ^ n *
              ((1 + z⁻¹ * w) *
                dotProduct (fun l => (BBasis p n ζ l).eval (z⁻¹))
                  (KInv *ᵥ fun i => (BBasis p n ζ i).eval w))
              = (z * (1 + z⁻¹ * w)) *
                  (z ^ n *
                    dotProduct (fun l => (BBasis p n ζ l).eval (z⁻¹))
                      (KInv *ᵥ fun i => (BBasis p n ζ i).eval w)) := by ring
          _ = _ := by rw [hz1]
      have hrhs_z :
          z ^ (n + 1) *
            ((z⁻¹ + w) *
              ((D1Poly p n ζ).eval (z⁻¹) * (D1Poly p n ζ).eval w -
                (Q1Poly p n ζ).eval (z⁻¹) * (Q1Poly p n ζ).eval w) +
              β * (1 + z⁻¹ * w) * (Q1Poly p n ζ).eval (z⁻¹) * (Q1Poly p n ζ).eval w) =
          ((1 + C w * X) *
            (C ((D1Poly p n ζ).eval w) * DRevPoly p n ζ -
              C ((Q1Poly p n ζ).eval w) * QRevPoly p n ζ) +
            C (β * (Q1Poly p n ζ).eval w) * ((X + C w) * QRevPoly p n ζ)).eval z := by
        rw [pow_succ',
          show z * z ^ n *
              ((z⁻¹ + w) *
                ((D1Poly p n ζ).eval (z⁻¹) * (D1Poly p n ζ).eval w -
                  (Q1Poly p n ζ).eval (z⁻¹) * (Q1Poly p n ζ).eval w) +
                β * (1 + z⁻¹ * w) * (Q1Poly p n ζ).eval (z⁻¹) * (Q1Poly p n ζ).eval w) =
            (z * (z⁻¹ + w)) *
              ((z ^ n * (D1Poly p n ζ).eval (z⁻¹)) * (D1Poly p n ζ).eval w -
                (z ^ n * (Q1Poly p n ζ).eval (z⁻¹)) * (Q1Poly p n ζ).eval w) +
            β * (z * (1 + z⁻¹ * w)) *
              (z ^ n * (Q1Poly p n ζ).eval (z⁻¹)) * (Q1Poly p n ζ).eval w by ring,
          D1Poly_eval_inv_mul_pow ζ hz, Q1Poly_eval_inv_mul_pow ζ hz]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X]
        field_simp [hz]
      rw [hlhs_z, hrhs_z] at hmul_z
      exact hmul_z
    have hev0 := congrArg (Polynomial.eval 0) hz_poly
    rw [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      zero_add, poly_eval_sum] at hev0
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X, mul_zero, add_zero,
      zero_add, one_mul, DRevPoly_eval_zero, QRevPoly_eval_zero, mul_one] at hev0
    have hdot0 :
        (∑ x : Fin (n + 1),
          (KInv *ᵥ fun j => (BBasis p n ζ j).eval w) x * (BRevPoly p n ζ x).eval 0) =
        dotProduct (bRevVec p n ζ 0) (KInv *ᵥ fun j => (BBasis p n ζ j).eval w) := by
      simp only [dotProduct, bRevVec, Polynomial.coeff_zero_eq_eval_zero]
      exact Finset.sum_congr rfl fun x _ => mul_comm _ _
    rw [hdot0] at hev0
    linear_combination hev0
  have h5 :
      X * (∑ j : Fin (n + 1), C ((KInvᵀ *ᵥ bRevVec p n ζ 0) j) * BBasis p n ζ j) =
        C (DeltaVal p n ζ) * D1Poly p n ζ - Q1Poly p n ζ + C β * X * Q1Poly p n ζ := by
    apply poly_eq_of_eval_all fun w => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_X, eval_sum_C_mulVec_transpose,
      Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    exact h5_eval w
  have h6 :
      (∑ j : Fin (n + 1), C ((KInvᵀ *ᵥ bRevVec p n ζ 0) j) * BRevPoly p n ζ j) =
        X * (C (DeltaVal p n ζ) * DRevPoly p n ζ - QRevPoly p n ζ) + C β * QRevPoly p n ζ := by
    apply poly_eq_of_eval_ne_zero fun w hw => ?_
    rw [eval_sum_C_mulVec_transpose, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval_C]
    have hv : (fun j => (BRevPoly p n ζ j).eval w) =
        (w ^ n) • fun j => (BBasis p n ζ j).eval (w⁻¹) := by
      ext j; exact BRevPoly_eval_eq hn ζ j hw
    rw [hv, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
    have h5w := congrArg (fun t => w ^ (n + 1) * t) (h5_eval (w⁻¹))
    have hl : w ^ (n + 1) *
        (w⁻¹ * dotProduct (bRevVec p n ζ 0) (KInv *ᵥ fun j => (BBasis p n ζ j).eval (w⁻¹))) =
        w ^ n * dotProduct (bRevVec p n ζ 0) (KInv *ᵥ fun j => (BBasis p n ζ j).eval (w⁻¹)) := by
      rw [pow_succ', ← mul_assoc, mul_comm w (w ^ n), mul_assoc (w ^ n),
        mul_inv_cancel₀ hw, mul_one]
    have hr : w ^ (n + 1) *
        (DeltaVal p n ζ * (D1Poly p n ζ).eval (w⁻¹) - (Q1Poly p n ζ).eval (w⁻¹) +
          β * w⁻¹ * (Q1Poly p n ζ).eval (w⁻¹)) =
        w * (DeltaVal p n ζ * (DRevPoly p n ζ).eval w - (QRevPoly p n ζ).eval w) +
          β * (QRevPoly p n ζ).eval w := by
      rw [pow_succ',
        show w * w ^ n *
            (DeltaVal p n ζ * (D1Poly p n ζ).eval (w⁻¹) - (Q1Poly p n ζ).eval (w⁻¹) +
              β * w⁻¹ * (Q1Poly p n ζ).eval (w⁻¹)) =
          w * (DeltaVal p n ζ * (w ^ n * (D1Poly p n ζ).eval (w⁻¹)) -
            (w ^ n * (Q1Poly p n ζ).eval (w⁻¹))) +
          β * (w * w⁻¹) * (w ^ n * (Q1Poly p n ζ).eval (w⁻¹)) by ring,
        D1Poly_eval_inv_mul_pow ζ hw, Q1Poly_eval_inv_mul_pow ζ hw,
        mul_inv_cancel₀ hw, mul_one]
    rw [hl, hr] at h5w
    exact h5w
  exact ⟨h1, h2, h3, h4, h5, h6⟩

end CyclotomicToeplitzHelpers

/-! #### Bridge Structures and Theorems 1.2 & 1.3 (`thm_1_2_mod3`, `thm_1_3_mod1`) -/

def ToeplitzG1Mod3 {E : Type*} [Field E] (p n : ℕ) [Fact p.Prime] (ζ : E) (etap : ℚ) : Prop :=
  (derivative (gPoly p n ζ)).eval 1 =
    -(etap : E) * chiK E p 2 * gaussTau p ζ * DeltaVal p n ζ

def ToeplitzG1Mod1 {E : Type*} [Field E] (p n : ℕ) [Fact p.Prime] (ζ : E) : Prop :=
  (derivative (gPoly p n ζ)).eval 1 = gaussTau p ζ * DeltaVal p n ζ

def ToeplitzD1RatioMod1 {E : Type*} [Field E] (p n : ℕ) [Fact p.Prime] (ζ : E)
    (ap' bp' : ℚ) : Prop :=
  (D1Poly p n ζ).eval 1 =
    ((ap' : E) + (bp' : E) * gaussTau p ζ) * (D1Poly p n ζ).eval (-1)

/-- Classical Vsemirnov / Dirichlet class-number arithmetic input for `E_p` when `p ≡ 3 (mod 4)`
over Mathlib's canonical cyclotomic field `CyclotomicField p ℚ`: packages ONLY the class-number
parity sign `η_p ∈ {±1}`, Dirichlet's evaluation `g'(1) = -η_p χ(2) τ_p Δ` at `ζ_p = cycloZeta p`,
and Vsemirnov's `det E_p = 1`. -/
structure ToeplitzBridgeMod3 (p n : ℕ) [Fact p.Prime] : Type where
  hpn : p = 2 * n + 1
  hn : 2 ≤ n
  hp_mod : p % 4 = 3
  etap : ℚ
  hetap_sq : etap ^ 2 = 1
  hg1 : ToeplitzG1Mod3 p n (cycloZeta p) etap
  hdetEp : (Ep ℚ p n).det = 1

/-- Cyclotomic Pell / Vsemirnov arithmetic bridge for `E_p` when `p ≡ 1 (mod 4)`
over Mathlib's canonical cyclotomic field `CyclotomicField p ℚ`: packages the Pell pair
`(a_p', b_p')` (`a_p' ≠ 0`, `0 < b_p'`, `(a_p')² - p (b_p')² = -1`), the cyclotomic product
evaluations `g'(1) = τ_p Δ` and `D_1(1) = (a_p' + b_p' τ_p) D_1(-1)` at `ζ_p = cycloZeta p`,
and Vsemirnov's `det E_p = -a_p'`. Unconditionally inhabited for every prime
`p = 2n + 1 ≡ 1 (mod 4)` (`n ≥ 2`) in `UnconditionalBridges.lean`. -/
structure ToeplitzBridgeMod1 (p n : ℕ) [Fact p.Prime] : Type where
  hpn : p = 2 * n + 1
  hn : 2 ≤ n
  hp_mod : p % 4 = 1
  ap' : ℚ
  bp' : ℚ
  hap' : ap' ≠ 0
  hbp' : 0 < bp'
  hpell' : ap' ^ 2 - (p : ℚ) * bp' ^ 2 = -1
  hg1 : ToeplitzG1Mod1 p n (cycloZeta p)
  heta' : ToeplitzD1RatioMod1 p n (cycloZeta p) ap' bp'
  hdetEp : (Ep ℚ p n).det = -ap'

set_option linter.unusedSimpArgs false in
/-- **Theorem 1.2**: Master Boundary Inverse of `E_p` over `ℚ` for `p ≡ 3 (mod 4)`. -/
theorem thm_1_2_mod3 {p n : ℕ} [Fact p.Prime] (B : ToeplitzBridgeMod3 p n) :
    let hn1 : 1 ≤ n := by have := B.hn; omega
    let Einv := (Ep ℚ p n)⁻¹
    IsUnit (Ep ℚ p n).det ∧
    (Ep ℚ p n).det = 1 ∧
    Einvᵀ = -Einv ∧
    Einv *ᵥ uVec ℚ p n = Pi.single 0 1 ∧
    dotProduct (oneVec ℚ n) (Einv *ᵥ oneVec ℚ n) = 0 ∧
    (Einv *ᵥ oneVec ℚ n) 0 = -B.etap ∧
    (Einv *ᵥ oneVec ℚ n) (finOne hn1) = (n : ℚ) * B.etap ∧
    (Einv *ᵥ oneVec ℚ n) (finSubOne hn1) = -(n : ℚ) * B.etap ∧
    (Einv *ᵥ oneVec ℚ n) (Fin.last n) = B.etap ∧
    Einv 0 0 = 0 ∧
    Einv (Fin.last n) (Fin.last n) = 0 ∧
    Einv 0 (finOne hn1) = -chiK ℚ p 2 ∧
    Einv 0 (Fin.last n) = -chiK ℚ p 2 ∧
    Einv (finSubOne hn1) (Fin.last n) = -chiK ℚ p 2 ∧
    (Einv *ᵥ uPlusVec ℚ p n) 0 = -(n : ℚ) ∧
    (Einv *ᵥ uPlusVec ℚ p n) (Fin.last n) = -1 ∧
    dotProduct (oneVec ℚ n) (Einv *ᵥ uPlusVec ℚ p n) =
      1 - (p : ℚ) * chiK ℚ p 2 * B.etap ∧
    dotProduct (uPlusVec ℚ p n) (Einv *ᵥ uPlusVec ℚ p n) = 0 := by
  have : CharZero (CycloField p) := inferInstance
  intro hn1 Einv
  have hpn := B.hpn
  have hn := B.hn
  have hp_mod := B.hp_mod
  have hζ : IsPrimitiveRoot (cycloZeta p) p := cycloZeta_isPrimitiveRoot p
  have hg1 : (derivative (gPoly p n (cycloZeta p))).eval 1 =
      -(B.etap : (CycloField p)) * chiK (CycloField p) p 2 * gaussTau p (cycloZeta p) * DeltaVal p n (cycloZeta p) := B.hg1
  have hn_odd : ∃ m : ℕ, n = 2 * m + 1 := ⟨n / 2, by omega⟩
  have hεm1 : (-1 : (CycloField p)) ^ n = -1 := by
    rcases hn_odd with ⟨m, rfl⟩
    rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
  have hτ0 : gaussTau p (cycloZeta p) ≠ 0 := gaussTau_ne_zero hpn hζ
  have hτ2 : (gaussTau p (cycloZeta p)) ^ 2 = -(p : (CycloField p)) := by
    have h := gaussTau_sq (E := (CycloField p)) hpn hζ
    rw [hεm1, neg_one_mul] at h; exact h
  have hΔ0 : DeltaVal p n (cycloZeta p) ≠ 0 := DeltaVal_ne_zero hpn hn1 hζ
  have hc2_sq : chiK (CycloField p) p 2 * chiK (CycloField p) p 2 = 1 := chiK_two_sq (CycloField p) p (by omega : 2 < p)
  have hc2_ne : chiK (CycloField p) p 2 ≠ 0 := fun h => by rw [h, mul_zero] at hc2_sq; exact zero_ne_one hc2_sq
  have hchi2_cast : ((chiK ℚ p 2 : ℚ) : (CycloField p)) = chiK (CycloField p) p 2 := by simp [chiK]
  have hp_eq_2n1 : (p : (CycloField p)) = 2 * (n : (CycloField p)) + 1 := by exact_mod_cast hpn
  have hdiff_sig : sigmaPos p n (cycloZeta p) - sigmaNeg p n (cycloZeta p) = gaussTau p (cycloZeta p) := by
    have h := sigmaPos_pm_sigmaNeg (E := (CycloField p)) hpn hζ
    rw [hεm1, neg_one_mul, ← sub_eq_add_neg] at h; exact h
  let KInv := KInvMat (E := (CycloField p)) hpn hn1 hp_mod (cycloZeta p)
  have hKInv_mul : KInv * KMat p n (cycloZeta p) = 1 := KInvMat_mul_KMat hpn hn1 hp_mod hζ
  have hKInv_tr : KInvᵀ = -KInv := KInvMat_transpose hpn hn1 hp_mod hζ
  have hKInv_skew : ∀ a b : Fin (n + 1) → (CycloField p),
      dotProduct a (KInv *ᵥ b) = -dotProduct b (KInv *ᵥ a) := fun a b => by
    calc
      dotProduct a (KInv *ᵥ b) = dotProduct (KInvᵀ *ᵥ a) b := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = -dotProduct b (KInv *ᵥ a) := by
        rw [hKInv_tr, Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]
  have hEpE_inv : EpInvE p n (cycloZeta p) KInv * (Ep ℚ p n).map (Rat.castHom (CycloField p)) = 1 := by
    rw [map_Ep_rat]
    exact Ep_left_inv_of_kernel_inv hpn hn1 hζ (KMat p n (cycloZeta p)) KInv
      (GDVInv_Ep_GDVInvT_mod3 hpn hn1 hp_mod hζ) hKInv_mul
  rcases rat_matrix_inv_transfer (Ep ℚ p n) (EpInvE p n (cycloZeta p) KInv) hEpE_inv with
    ⟨hEp_unit, hEinv_map⟩
  have hEinv_skew : Einvᵀ = -Einv :=
    skew_inv_transpose_rat hEp_unit (Ep_transpose_mod3 ℚ p n hp_mod)
  have c_u : Einv *ᵥ uVec ℚ p n = Pi.single 0 1 := Ep_inv_mulVec_u p n hEp_unit
  have c_11 : dotProduct (oneVec ℚ n) (Einv *ᵥ oneVec ℚ n) = 0 :=
    dotProduct_skew_self_eq_zero hEinv_skew _
  have c_up_up : dotProduct (uPlusVec ℚ p n) (Einv *ᵥ uPlusVec ℚ p n) = 0 :=
    dotProduct_skew_self_eq_zero hEinv_skew _
  have c_00 : Einv 0 0 = 0 := by
    rw [← single_dotProduct_mulVec_single Einv 0 0]
    exact dotProduct_skew_self_eq_zero hEinv_skew _
  have c_nn : Einv (Fin.last n) (Fin.last n) = 0 := by
    rw [← single_dotProduct_mulVec_single Einv (Fin.last n) (Fin.last n)]
    exact dotProduct_skew_self_eq_zero hEinv_skew _
  rcases GDVInv_basis (E := (CycloField p)) hpn hn1 hζ with ⟨hb_1, hb_en, _, hb_e0, hb_e1⟩
  rw [hεm1] at hb_e0 hb_e1
  rcases E1Poly_coeffs (E := (CycloField p)) hpn hn1 hζ with ⟨he0_c, he1_c, he2_c⟩
  rcases RnumPoly_coeffs (E := (CycloField p)) hpn hn1 hp_mod hζ with ⟨hr0_c, hr1_c, hr2_c⟩
  rcases kVec_basis_rels (E := (CycloField p)) hpn hn1 hζ with ⟨hv1_k, h1v2_k⟩
  rcases kRevVec_basis_rels (E := (CycloField p)) hpn hn1 hp_mod hζ with ⟨hkRev0_eq, hkRev_comb⟩
  rcases KInv_gen_polys (E := (CycloField p)) hpn hn1 hp_mod hζ with ⟨hP1, hP2, hP3, hP4, hP5⟩
  rcases cVec_props (E := (CycloField p)) hpn hn1 hζ with ⟨hc_1, hc_0, hc_n, _⟩
  -- Extract the exact scalar pairings from `hP1..hP5`
  have hlam_inv :
      (lambdaVal p n (cycloZeta p))⁻¹ =
        chiK (CycloField p) p 2 * (gaussTau p (cycloZeta p) * (DeltaVal p n (cycloZeta p)) ^ 2)⁻¹ := by
    apply inv_eq_of_mul_eq_one_right
    unfold lambdaVal
    field_simp [hτ0, hΔ0]
    linear_combination hc2_sq
  have he0_k0 : dotProduct (Pi.single 0 (1 : (CycloField p))) (KInv *ᵥ kVec p n (cycloZeta p) 0) =
      -DeltaVal p n (cycloZeta p) := by
    have h := congrArg (fun P => P.coeff 0) hP1
    rw [coeff_sum_C_mulVec_transpose, Polynomial.coeff_neg, hr0_c] at h
    exact h
  have he0_k1 : dotProduct (Pi.single 0 (1 : (CycloField p))) (KInv *ᵥ kVec p n (cycloZeta p) 1) =
      DeltaVal p n (cycloZeta p) * sigmaNeg p n (cycloZeta p) := by
    have h := congrArg (fun P => P.coeff 1) hP1
    rw [coeff_sum_C_mulVec_transpose, Polynomial.coeff_neg, hr1_c] at h
    change dotProduct (Pi.single 0 (1 : (CycloField p))) (KInv *ᵥ kVec p n (cycloZeta p) 1) = _ at h
    linear_combination h
  have he0_kr0 : dotProduct (Pi.single 0 (1 : (CycloField p))) (KInv *ᵥ kRevVec p n (cycloZeta p) 0) = 1 := by
    have h := congrArg (fun P => P.coeff 0) hP2
    rw [coeff_sum_C_mulVec_transpose, he0_c] at h
    exact h
  have he0_kr1 : dotProduct (Pi.single 0 (1 : (CycloField p))) (KInv *ᵥ kRevVec p n (cycloZeta p) 1) =
      -sigmaPos p n (cycloZeta p) := by
    have h := congrArg (fun P => P.coeff 1) hP2
    rw [coeff_sum_C_mulVec_transpose, he1_c] at h
    exact h
  have he0_kr2 : 2 * dotProduct (Pi.single 0 (1 : (CycloField p))) (KInv *ᵥ kRevVec p n (cycloZeta p) 2) =
      (sigmaPos p n (cycloZeta p)) ^ 2 + SBarVal p n (cycloZeta p) := by
    have h := congrArg (fun P => 2 * P.coeff 2) hP2
    rw [coeff_sum_C_mulVec_transpose, he2_c] at h
    exact h
  have hk0_k0 : dotProduct (kVec p n (cycloZeta p) 0) (KInv *ᵥ kVec p n (cycloZeta p) 0) = 0 := by
    have h := congrArg (fun P => P.coeff 0) hP3
    rw [coeff_sum_C_mulVec_transpose, coeff_X_mul_zero] at h
    exact h
  have hk0_k1 : dotProduct (kVec p n (cycloZeta p) 0) (KInv *ᵥ kVec p n (cycloZeta p) 1) =
      (DeltaVal p n (cycloZeta p)) ^ 2 - 1 := by
    have h := congrArg (fun P => P.coeff 1) hP3
    rw [coeff_sum_C_mulVec_transpose, coeff_X_mul_one,
      Polynomial.coeff_sub, Polynomial.coeff_C_mul, hr0_c, he0_c] at h
    change dotProduct (kVec p n (cycloZeta p) 0) (KInv *ᵥ kVec p n (cycloZeta p) 1) = _ at h
    linear_combination h
  have hkr0_k0 : dotProduct (kRevVec p n (cycloZeta p) 0) (KInv *ᵥ kVec p n (cycloZeta p) 0) =
      -DeltaVal p n (cycloZeta p) * gaussTau p (cycloZeta p) := by
    have h := congrArg (fun P => P.coeff 1) hP4
    rw [coeff_X_mul_one, coeff_sum_C_mulVec_transpose,
      Polynomial.coeff_sub, Polynomial.coeff_C_mul, he1_c, hr1_c] at h
    change dotProduct (kRevVec p n (cycloZeta p) 0) (KInv *ᵥ kVec p n (cycloZeta p) 0) = _ at h
    rw [← hdiff_sig]; linear_combination h
  have hkr0_k1 : 2 * dotProduct (kRevVec p n (cycloZeta p) 0) (KInv *ᵥ kVec p n (cycloZeta p) 1) =
      DeltaVal p n (cycloZeta p) *
        ((sigmaPos p n (cycloZeta p)) ^ 2 - (sigmaNeg p n (cycloZeta p)) ^ 2 + 2 * SBarVal p n (cycloZeta p) - 1) := by
    have h := congrArg (fun P => 2 * P.coeff 2) hP4
    rw [coeff_X_mul_two, coeff_sum_C_mulVec_transpose,
      Polynomial.coeff_sub, Polynomial.coeff_C_mul] at h
    change 2 * dotProduct (kRevVec p n (cycloZeta p) 0) (KInv *ᵥ kVec p n (cycloZeta p) 1) =
      2 * (DeltaVal p n (cycloZeta p) * (E1Poly p n (cycloZeta p)).coeff 2 - (RnumPoly p n (cycloZeta p)).coeff 2) at h
    linear_combination h + DeltaVal p n (cycloZeta p) * he2_c - hr2_c
  have hkr0_kr0 : dotProduct (kRevVec p n (cycloZeta p) 0) (KInv *ᵥ kRevVec p n (cycloZeta p) 0) = 0 := by
    have h := congrArg (fun P => P.coeff 0) hP5
    rw [coeff_sum_C_mulVec_transpose, coeff_X_mul_zero] at h
    exact h
  have hkr0_kr1 : dotProduct (kRevVec p n (cycloZeta p) 0) (KInv *ᵥ kRevVec p n (cycloZeta p) 1) =
      1 - (DeltaVal p n (cycloZeta p)) ^ 2 := by
    have h := congrArg (fun P => P.coeff 1) hP5
    rw [coeff_sum_C_mulVec_transpose, coeff_X_mul_one,
      Polynomial.coeff_sub, Polynomial.coeff_C_mul, he0_c, hr0_c] at h
    change dotProduct (kRevVec p n (cycloZeta p) 0) (KInv *ᵥ kRevVec p n (cycloZeta p) 1) = _ at h
    linear_combination h
  have hkr0_kr2 : dotProduct (kRevVec p n (cycloZeta p) 0) (KInv *ᵥ kRevVec p n (cycloZeta p) 2) =
      (DeltaVal p n (cycloZeta p)) ^ 2 * sigmaNeg p n (cycloZeta p) - sigmaPos p n (cycloZeta p) := by
    have h := congrArg (fun P => P.coeff 2) hP5
    rw [coeff_sum_C_mulVec_transpose, coeff_X_mul_two,
      Polynomial.coeff_sub, Polynomial.coeff_C_mul, he1_c, hr1_c] at h
    change dotProduct (kRevVec p n (cycloZeta p) 0) (KInv *ᵥ kRevVec p n (cycloZeta p) 2) = _ at h
    linear_combination h
  -- Rewrite `GDVInv *ᵥ e_0` and `2 • (GDVInv *ᵥ e_1)` in terms of `kRevVec`
  have hGDV_e0 : GDVInvMat p n (cycloZeta p) *ᵥ Pi.single 0 (1 : (CycloField p)) =
      (-DeltaVal p n (cycloZeta p)) • kRevVec p n (cycloZeta p) 0 := by
    rw [hb_e0, hkRev0_eq, smul_smul]; congr 1; ring
  have hGDV_e1 : (2 : (CycloField p)) • (GDVInvMat p n (cycloZeta p) *ᵥ Pi.single (finOne hn1) (1 : (CycloField p))) =
      (-DeltaVal p n (cycloZeta p)) •
        ((2 : (CycloField p)) • kRevVec p n (cycloZeta p) 2 + (2 * sigmaNeg p n (cycloZeta p)) • kRevVec p n (cycloZeta p) 1 +
          (1 - SBarVal p n (cycloZeta p) + (sigmaNeg p n (cycloZeta p)) ^ 2) • kRevVec p n (cycloZeta p) 0) := by
    rw [hb_e1, ← hkRev_comb, smul_smul, smul_smul]; congr 1; ring
  have c_1_0 : (Einv *ᵥ oneVec ℚ n) 0 = -B.etap := by
    refine rat_inv_mulVec_apply_of_transfer hEinv_map 0 _ ?_
    rw [cast_oneVec_rat, dotProduct_EpInvE_mulVec, hGDV_e0, hb_1,
      Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      hKInv_skew (kRevVec p n (cycloZeta p) 0) (Pi.single 0 1), he0_kr0, hg1]
    unfold lambdaVal
    push_cast
    field_simp [hc2_ne, hτ0, hΔ0]
  have c_1_1 : (Einv *ᵥ oneVec ℚ n) (finOne hn1) = (n : ℚ) * B.etap := by
    refine rat_inv_mulVec_apply_of_transfer hEinv_map (finOne hn1) _ ?_
    apply mul_left_cancel₀ (two_ne_zero (α := (CycloField p)))
    rw [cast_oneVec_rat, dotProduct_EpInvE_mulVec]
    have hpull2 :
        2 * ((lambdaVal p n (cycloZeta p))⁻¹ *
          dotProduct (GDVInvMat p n (cycloZeta p) *ᵥ Pi.single (finOne hn1) 1)
            (KInv *ᵥ (GDVInvMat p n (cycloZeta p) *ᵥ oneVec (CycloField p) n))) =
        (lambdaVal p n (cycloZeta p))⁻¹ *
          dotProduct ((2 : (CycloField p)) • (GDVInvMat p n (cycloZeta p) *ᵥ Pi.single (finOne hn1) 1))
            (KInv *ᵥ (GDVInvMat p n (cycloZeta p) *ᵥ oneVec (CycloField p) n)) := by
      rw [smul_dotProduct, smul_eq_mul]; ring
    rw [hpull2, hGDV_e1, hb_1, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, smul_eq_mul, hKInv_skew _ (Pi.single 0 1),
      Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_smul, dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      he0_kr2, he0_kr1, he0_kr0, hg1]
    have hquad :
        (sigmaPos p n (cycloZeta p)) ^ 2 + SBarVal p n (cycloZeta p) +
          2 * sigmaNeg p n (cycloZeta p) * (-sigmaPos p n (cycloZeta p)) +
          (1 - SBarVal p n (cycloZeta p) + (sigmaNeg p n (cycloZeta p)) ^ 2) * 1 =
        -2 * (n : (CycloField p)) := by
      have hsq : (sigmaPos p n (cycloZeta p) - sigmaNeg p n (cycloZeta p)) ^ 2 = -(p : (CycloField p)) := by
        rw [hdiff_sig, hτ2]
      linear_combination hsq - hp_eq_2n1
    rw [hquad]
    unfold lambdaVal
    push_cast
    field_simp [hc2_ne, hτ0, hΔ0]
  have c_1_n : (Einv *ᵥ oneVec ℚ n) (Fin.last n) = B.etap := by
    change ((Ep ℚ p n)⁻¹ *ᵥ oneVec ℚ n) (Fin.last n) = _
    rw [← revFin_zero n, Ep_inv_mulVec_one_rev hEp_unit 0]
    change (Einvᵀ *ᵥ oneVec ℚ n) 0 = _
    rw [hEinv_skew, Matrix.neg_mulVec, Pi.neg_apply, c_1_0, neg_neg]
  have c_1_nm1 : (Einv *ᵥ oneVec ℚ n) (finSubOne hn1) = -(n : ℚ) * B.etap := by
    change ((Ep ℚ p n)⁻¹ *ᵥ oneVec ℚ n) (finSubOne hn1) = _
    rw [← revFin_finOne hn1, Ep_inv_mulVec_one_rev hEp_unit (finOne hn1)]
    change (Einvᵀ *ᵥ oneVec ℚ n) (finOne hn1) = _
    rw [hEinv_skew, Matrix.neg_mulVec, Pi.neg_apply, c_1_1, neg_mul]
  have c_0_1 : Einv 0 (finOne hn1) = -chiK ℚ p 2 := by
    refine rat_inv_entry_eq_of_transfer hEinv_map 0 (finOne hn1) ?_
    apply mul_left_cancel₀ (two_ne_zero (α := (CycloField p)))
    rw [dotProduct_EpInvE_mulVec]
    have hpull2 :
        2 * ((lambdaVal p n (cycloZeta p))⁻¹ *
          dotProduct (GDVInvMat p n (cycloZeta p) *ᵥ Pi.single 0 1)
            (KInv *ᵥ (GDVInvMat p n (cycloZeta p) *ᵥ Pi.single (finOne hn1) 1))) =
        (lambdaVal p n (cycloZeta p))⁻¹ *
          dotProduct (GDVInvMat p n (cycloZeta p) *ᵥ Pi.single 0 1)
            (KInv *ᵥ ((2 : (CycloField p)) • (GDVInvMat p n (cycloZeta p) *ᵥ Pi.single (finOne hn1) 1))) := by
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]; ring
    rw [hpull2, hGDV_e0, hGDV_e1, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, smul_eq_mul, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_add, dotProduct_add,
      dotProduct_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      hkr0_kr2, hkr0_kr1, hkr0_kr0]
    have hlin :
        2 * ((DeltaVal p n (cycloZeta p)) ^ 2 * sigmaNeg p n (cycloZeta p) - sigmaPos p n (cycloZeta p)) +
          2 * sigmaNeg p n (cycloZeta p) * (1 - (DeltaVal p n (cycloZeta p)) ^ 2) +
          (1 - SBarVal p n (cycloZeta p) + (sigmaNeg p n (cycloZeta p)) ^ 2) * 0 =
        -2 * gaussTau p (cycloZeta p) := by
      linear_combination -2 * hdiff_sig
    rw [hlin, hlam_inv]
    push_cast; rw [hchi2_cast]
    field_simp [hτ0, hΔ0]
  have c_0_n : Einv 0 (Fin.last n) = -chiK ℚ p 2 := by
    refine rat_inv_entry_eq_of_transfer hEinv_map 0 (Fin.last n) ?_
    rw [dotProduct_EpInvE_mulVec, hGDV_e0, hb_en, hv1_k,
      Matrix.mulVec_neg, dotProduct_neg, smul_dotProduct, smul_eq_mul, hkr0_k0, hlam_inv]
    push_cast; rw [hchi2_cast]
    field_simp [hτ0, hΔ0]
  have c_nm1_n : Einv (finSubOne hn1) (Fin.last n) = -chiK ℚ p 2 := by
    change (Ep ℚ p n)⁻¹ (finSubOne hn1) (Fin.last n) = _
    rw [← revFin_finOne hn1, ← revFin_zero n, Ep_inv_rev_apply hEp_unit (finOne hn1) 0]
    exact c_0_1
  -- Shifted vector `Einv *ᵥ uPlusVec`
  have c_up_0 : (Einv *ᵥ uPlusVec ℚ p n) 0 = -(n : ℚ) := by
    refine rat_inv_mulVec_apply_of_transfer hEinv_map 0 _ ?_
    apply mul_left_cancel₀ (two_ne_zero (α := (CycloField p)))
    rw [cast_uPlusVec_rat,
      dotProduct_EpInvE_uPlus_of_decomp hpn hn1 hζ (KMat p n (cycloZeta p)) KInv hKInv_mul
        (GDVInv_mulVec_uPlus_mod3 hpn hn1 hp_mod hζ),
      single_one_dotProduct, hc_0, hGDV_e0, h1v2_k,
      smul_dotProduct, smul_eq_mul, Matrix.mulVec_add, Matrix.mulVec_smul,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hmu : muVal p n (cycloZeta p) * (-DeltaVal p n (cycloZeta p)) = -(DeltaVal p n (cycloZeta p))⁻¹ := by
      unfold muVal; rw [hεm1]; field_simp [hΔ0]
    have hsum_k :
        2 * (dotProduct (kRevVec p n (cycloZeta p) 0) (KInv *ᵥ kVec p n (cycloZeta p) 1) +
          sigmaPos p n (cycloZeta p) * dotProduct (kRevVec p n (cycloZeta p) 0) (KInv *ᵥ kVec p n (cycloZeta p) 0)) =
        DeltaVal p n (cycloZeta p) * (2 * SBarVal p n (cycloZeta p) + 2 * (n : (CycloField p))) := by
      rw [mul_add, hkr0_k1, hkr0_k0, ← hdiff_sig]
      have hsq : (sigmaPos p n (cycloZeta p) - sigmaNeg p n (cycloZeta p)) ^ 2 = -(p : (CycloField p)) := by
        rw [hdiff_sig, hτ2]
      linear_combination DeltaVal p n (cycloZeta p) * (-hsq + hp_eq_2n1)
    calc
      2 * (SBarVal p n (cycloZeta p) +
          muVal p n (cycloZeta p) *
            (-DeltaVal p n (cycloZeta p) *
              (dotProduct (kRevVec p n (cycloZeta p) 0) (KInv *ᵥ kVec p n (cycloZeta p) 1) +
                sigmaPos p n (cycloZeta p) * dotProduct (kRevVec p n (cycloZeta p) 0) (KInv *ᵥ kVec p n (cycloZeta p) 0))))
          = 2 * SBarVal p n (cycloZeta p) +
              (muVal p n (cycloZeta p) * (-DeltaVal p n (cycloZeta p))) *
                (2 * (dotProduct (kRevVec p n (cycloZeta p) 0) (KInv *ᵥ kVec p n (cycloZeta p) 1) +
                  sigmaPos p n (cycloZeta p) * dotProduct (kRevVec p n (cycloZeta p) 0) (KInv *ᵥ kVec p n (cycloZeta p) 0))) := by
            ring
      _ = 2 * SBarVal p n (cycloZeta p) +
            (-(DeltaVal p n (cycloZeta p))⁻¹) * (DeltaVal p n (cycloZeta p) * (2 * SBarVal p n (cycloZeta p) + 2 * (n : (CycloField p)))) := by
            rw [hmu, hsum_k]
      _ = 2 * ((-(n : ℚ) : ℚ) : (CycloField p)) := by
            push_cast; field_simp [hΔ0]; ring
  have c_up_n : (Einv *ᵥ uPlusVec ℚ p n) (Fin.last n) = -1 := by
    refine rat_inv_mulVec_apply_of_transfer hEinv_map (Fin.last n) _ ?_
    rw [cast_uPlusVec_rat,
      dotProduct_EpInvE_uPlus_of_decomp hpn hn1 hζ (KMat p n (cycloZeta p)) KInv hKInv_mul
        (GDVInv_mulVec_uPlus_mod3 hpn hn1 hp_mod hζ),
      single_one_dotProduct, hc_n, hb_en, hv1_k, h1v2_k,
      neg_dotProduct, Matrix.mulVec_add, Matrix.mulVec_smul,
      dotProduct_add, dotProduct_smul, smul_eq_mul, hk0_k1, hk0_k0]
    unfold muVal
    rw [hεm1]
    push_cast
    field_simp [hΔ0]; ring
  have c_1_up : dotProduct (oneVec ℚ n) (Einv *ᵥ uPlusVec ℚ p n) =
      1 - (p : ℚ) * chiK ℚ p 2 * B.etap := by
    refine rat_inv_dot_eq_of_transfer hEinv_map _ _ ?_
    rw [cast_oneVec_rat, cast_uPlusVec_rat,
      dotProduct_EpInvE_uPlus_of_decomp hpn hn1 hζ (KMat p n (cycloZeta p)) KInv hKInv_mul
        (GDVInv_mulVec_uPlus_mod3 hpn hn1 hp_mod hζ),
      hc_1, hb_1, h1v2_k, smul_dotProduct, smul_eq_mul,
      Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul,
      he0_k1, he0_k0, hg1]
    have hlin : DeltaVal p n (cycloZeta p) * sigmaNeg p n (cycloZeta p) + sigmaPos p n (cycloZeta p) * (-DeltaVal p n (cycloZeta p)) =
        -DeltaVal p n (cycloZeta p) * gaussTau p (cycloZeta p) := by
      linear_combination -DeltaVal p n (cycloZeta p) * hdiff_sig
    rw [hlin]
    unfold muVal
    rw [hεm1]
    push_cast; rw [hchi2_cast]
    field_simp [hΔ0]
    ring_nf; rw [hτ2]; ring
  exact ⟨hEp_unit, B.hdetEp, hEinv_skew, c_u, c_11, c_1_0, c_1_1, c_1_nm1, c_1_n,
    c_00, c_nn, c_0_1, c_0_n, c_nm1_n, c_up_0, c_up_n, c_1_up, c_up_up⟩

set_option linter.unusedSimpArgs false in
/-- **Theorem 1.3**: Master Boundary Inverse of `E_p` over `ℚ` for `p ≡ 1 (mod 4)`. -/
theorem thm_1_3_mod1 {p n : ℕ} [Fact p.Prime] (B : ToeplitzBridgeMod1 p n) :
    let hn1 : 1 ≤ n := by have := B.hn; omega
    let Einv := (Ep ℚ p n)⁻¹
    IsUnit (Ep ℚ p n).det ∧
    (Ep ℚ p n).det = -B.ap' ∧
    Einvᵀ = Einv ∧
    Einv *ᵥ uVec ℚ p n = Pi.single 0 1 ∧
    dotProduct (oneVec ℚ n) (Einv *ᵥ oneVec ℚ n) = -chiK ℚ p 2 * (p : ℚ) * B.bp' / B.ap' ∧
    (Einv *ᵥ oneVec ℚ n) 0 = -chiK ℚ p 2 / B.ap' ∧
    (Einv *ᵥ oneVec ℚ n) (Fin.last n) = -chiK ℚ p 2 / B.ap' ∧
    (Einv *ᵥ oneVec ℚ n) (finOne hn1) = -chiK ℚ p 2 * ((p : ℚ) + 1) / (2 * B.ap') ∧
    (Einv *ᵥ oneVec ℚ n) (finSubOne hn1) = -chiK ℚ p 2 * ((p : ℚ) + 1) / (2 * B.ap') ∧
    Einv 0 0 = -chiK ℚ p 2 * B.bp' / B.ap' ∧
    Einv (Fin.last n) (Fin.last n) = -chiK ℚ p 2 * B.bp' / B.ap' ∧
    Einv 0 (Fin.last n) = chiK ℚ p 2 * (B.ap' - B.bp') / B.ap' ∧
    Einv (Fin.last n) 0 = chiK ℚ p 2 * (B.ap' - B.bp') / B.ap' ∧
    Einv 0 (finOne hn1) = chiK ℚ p 2 * (B.ap' - ((p : ℚ) + 1) / 2 * B.bp') / B.ap' ∧
    Einv (finSubOne hn1) (Fin.last n) =
      chiK ℚ p 2 * (B.ap' - ((p : ℚ) + 1) / 2 * B.bp') / B.ap' ∧
    (Einv *ᵥ uPlusVec ℚ p n) 0 = (((p : ℚ) + 1) / 2 * B.ap' - (p : ℚ) * B.bp') / B.ap' ∧
    (Einv *ᵥ uPlusVec ℚ p n) (Fin.last n) = (B.ap' - (p : ℚ) * B.bp') / B.ap' ∧
    dotProduct (oneVec ℚ n) (Einv *ᵥ uPlusVec ℚ p n) = 1 - (p : ℚ) / B.ap' ∧
    dotProduct (uPlusVec ℚ p n) (Einv *ᵥ uPlusVec ℚ p n) =
      -chiK ℚ p 2 * (p : ℚ) * ((p : ℚ) * B.bp' - 2 * B.ap') / B.ap' := by
  have : CharZero (CycloField p) := inferInstance
  intro hn1 Einv
  have hpn := B.hpn
  have hn := B.hn
  have hp_mod := B.hp_mod
  have hζ : IsPrimitiveRoot (cycloZeta p) p := cycloZeta_isPrimitiveRoot p
  have hg1 : (derivative (gPoly p n (cycloZeta p))).eval 1 = gaussTau p (cycloZeta p) * DeltaVal p n (cycloZeta p) := B.hg1
  have heta' : (D1Poly p n (cycloZeta p)).eval 1 =
      ((B.ap' : (CycloField p)) + (B.bp' : (CycloField p)) * gaussTau p (cycloZeta p)) * (D1Poly p n (cycloZeta p)).eval (-1) := B.heta'
  have hap0 : (B.ap' : (CycloField p)) ≠ 0 := by exact_mod_cast B.hap'
  have hpellE : (B.ap' : (CycloField p)) ^ 2 - (p : (CycloField p)) * (B.bp' : (CycloField p)) ^ 2 = -1 := by
    exact_mod_cast B.hpell'
  have hn_even : ∃ m : ℕ, n = 2 * m := ⟨n / 2, by omega⟩
  have hε1 : (-1 : (CycloField p)) ^ n = 1 := by
    rcases hn_even with ⟨m, rfl⟩
    rw [pow_mul, neg_one_sq, one_pow]
  have hτ0 : gaussTau p (cycloZeta p) ≠ 0 := gaussTau_ne_zero hpn hζ
  have hτ2 : (gaussTau p (cycloZeta p)) ^ 2 = (p : (CycloField p)) := by
    have h := gaussTau_sq (E := (CycloField p)) hpn hζ
    rw [hε1, one_mul] at h; exact h
  have hΔ0 : DeltaVal p n (cycloZeta p) ≠ 0 := DeltaVal_ne_zero hpn hn1 hζ
  have hc2_sq : chiK (CycloField p) p 2 * chiK (CycloField p) p 2 = 1 := chiK_two_sq (CycloField p) p (by omega : 2 < p)
  have hc2_ne : chiK (CycloField p) p 2 ≠ 0 := fun h => by rw [h, mul_zero] at hc2_sq; exact zero_ne_one hc2_sq
  have hchi2_cast : ((chiK ℚ p 2 : ℚ) : (CycloField p)) = chiK (CycloField p) p 2 := by simp [chiK]
  have hsum_sig : sigmaPos p n (cycloZeta p) + sigmaNeg p n (cycloZeta p) = gaussTau p (cycloZeta p) := by
    have h := sigmaPos_pm_sigmaNeg (E := (CycloField p)) hpn hζ
    rw [hε1, one_mul] at h; exact h
  let KInv := KPlusInvMat (E := (CycloField p)) hpn hn1 hp_mod (cycloZeta p)
  let β : (CycloField p) := -(B.bp' : (CycloField p)) * gaussTau p (cycloZeta p) / (B.ap' : (CycloField p))
  rcases KPlusInvMat_props hpn hn1 hp_mod hζ hap0 hpellE heta' with
    ⟨hKP_inv, hKP_symm, hKP_00, _, _⟩
  have hEpE_inv : EpInvE p n (cycloZeta p) KInv * (Ep ℚ p n).map (Rat.castHom (CycloField p)) = 1 := by
    rw [map_Ep_rat]
    exact Ep_left_inv_of_kernel_inv hpn hn1 hζ (KPlusMat p n (cycloZeta p)) KInv
      (GDVInv_Ep_GDVInvT_mod1 hpn hn1 hp_mod hζ) hKP_inv
  rcases rat_matrix_inv_transfer (Ep ℚ p n) (EpInvE p n (cycloZeta p) KInv) hEpE_inv with
    ⟨hEp_unit, hEinv_map⟩
  have hEinv_symm : Einvᵀ = Einv :=
    symm_inv_transpose_rat hEp_unit (Ep_transpose_mod1 ℚ p n hp_mod)
  have c_u : Einv *ᵥ uVec ℚ p n = Pi.single 0 1 := Ep_inv_mulVec_u p n hEp_unit
  rcases GDVInv_basis (E := (CycloField p)) hpn hn1 hζ with ⟨hb_1, hb_en, _, hb_e0, hb_e1⟩
  rw [hε1, one_mul] at hb_e0 hb_e1
  rcases D1Poly_coeffs (E := (CycloField p)) hpn hn1 hζ with ⟨hd0_c, hd1_c, hd2_c⟩
  rcases Q1Poly_coeffs (E := (CycloField p)) hpn hn1 hp_mod hζ with ⟨hq0_c, hq1_c, hq2_c⟩
  rcases DRevPoly_coeffs (E := (CycloField p)) hpn hn1 hζ with ⟨hdr0_c, hdr1_c, _⟩
  rcases QRevPoly_coeffs (E := (CycloField p)) hpn hn1 hζ with ⟨hqr0_c, hqr1_c, hqr2_c⟩
  rcases bVec_basis_rels (E := (CycloField p)) hpn hn1 hζ with ⟨hv1_b, h1v2_b⟩
  rcases bRevVec_basis_rels (E := (CycloField p)) hpn hn1 hζ with ⟨hbRev0_eq, hbRev_comb⟩
  rcases KPlusInv_gen_polys hpn hn1 hp_mod hζ hap0 hpellE heta' with
    ⟨hP1, hP2, hP3, hB11, hP5, hP6⟩
  rcases cVec_props (E := (CycloField p)) hpn hn1 hζ with ⟨hc_1, hc_0, hc_n, _⟩
  -- Extract scalar pairings from `hP1..hP6`
  have hlam_inv :
      (lambdaVal p n (cycloZeta p))⁻¹ =
        chiK (CycloField p) p 2 * (gaussTau p (cycloZeta p) * (DeltaVal p n (cycloZeta p)) ^ 2)⁻¹ := by
    apply inv_eq_of_mul_eq_one_right
    unfold lambdaVal
    field_simp [hτ0, hΔ0]
    linear_combination hc2_sq
  have he0_b0 : dotProduct (Pi.single 0 (1 : (CycloField p))) (KInv *ᵥ bVec p n (cycloZeta p) 0) =
      -DeltaVal p n (cycloZeta p) / (B.ap' : (CycloField p)) := by
    have h := congrArg (fun P => P.coeff 0) hP1
    rw [coeff_sum_C_mulVec_transpose, neg_mul, Polynomial.coeff_neg,
      Polynomial.coeff_C_mul, hq0_c] at h
    change dotProduct (Pi.single 0 (1 : (CycloField p))) (KInv *ᵥ bVec p n (cycloZeta p) 0) = _ at h
    rw [h]; field_simp [hap0]
  have he0_b1 : dotProduct (Pi.single 0 (1 : (CycloField p))) (KInv *ᵥ bVec p n (cycloZeta p) 1) =
      DeltaVal p n (cycloZeta p) * sigmaNeg p n (cycloZeta p) / (B.ap' : (CycloField p)) := by
    have h := congrArg (fun P => P.coeff 1) hP1
    rw [coeff_sum_C_mulVec_transpose, neg_mul, Polynomial.coeff_neg,
      Polynomial.coeff_C_mul, hq1_c] at h
    change dotProduct (Pi.single 0 (1 : (CycloField p))) (KInv *ᵥ bVec p n (cycloZeta p) 1) = _ at h
    rw [h]; field_simp [hap0]
  have he0_br0 : dotProduct (Pi.single 0 (1 : (CycloField p))) (KInv *ᵥ bRevVec p n (cycloZeta p) 0) =
      -1 / (B.ap' : (CycloField p)) := by
    have h := congrArg (fun P => P.coeff 0) hP2
    rw [coeff_sum_C_mulVec_transpose, neg_mul, Polynomial.coeff_neg,
      Polynomial.coeff_C_mul, hqr0_c, mul_one] at h
    change dotProduct (Pi.single 0 (1 : (CycloField p))) (KInv *ᵥ bRevVec p n (cycloZeta p) 0) = _ at h
    rw [h]; field_simp [hap0]
  have he0_br1 : dotProduct (Pi.single 0 (1 : (CycloField p))) (KInv *ᵥ bRevVec p n (cycloZeta p) 1) =
      sigmaPos p n (cycloZeta p) / (B.ap' : (CycloField p)) := by
    have h := congrArg (fun P => P.coeff 1) hP2
    rw [coeff_sum_C_mulVec_transpose, neg_mul, Polynomial.coeff_neg,
      Polynomial.coeff_C_mul, hqr1_c] at h
    change dotProduct (Pi.single 0 (1 : (CycloField p))) (KInv *ᵥ bRevVec p n (cycloZeta p) 1) = _ at h
    rw [h]; field_simp [hap0]
  have he0_br2 : 2 * dotProduct (Pi.single 0 (1 : (CycloField p))) (KInv *ᵥ bRevVec p n (cycloZeta p) 2) =
      -((sigmaPos p n (cycloZeta p)) ^ 2 + SBarVal p n (cycloZeta p)) / (B.ap' : (CycloField p)) := by
    have h := congrArg (fun P => 2 * P.coeff 2) hP2
    rw [coeff_sum_C_mulVec_transpose, neg_mul, Polynomial.coeff_neg,
      Polynomial.coeff_C_mul] at h
    change 2 * dotProduct (Pi.single 0 (1 : (CycloField p))) (KInv *ᵥ bRevVec p n (cycloZeta p) 2) = _ at h
    have h2 : 2 * (-((B.ap' : (CycloField p))⁻¹ * (QRevPoly p n (cycloZeta p)).coeff 2)) =
        -((B.ap' : (CycloField p))⁻¹ * (2 * (QRevPoly p n (cycloZeta p)).coeff 2)) := by ring
    rw [h, h2, hqr2_c]; field_simp [hap0]
  have hB00 : dotProduct (bVec p n (cycloZeta p) 0) (KInv *ᵥ bVec p n (cycloZeta p) 0) =
      β * (DeltaVal p n (cycloZeta p)) ^ 2 := by
    have h := congrArg (fun P => P.coeff 0) hP3
    rw [coeff_sum_C_mulVec_transpose, Polynomial.coeff_add, coeff_X_mul_zero, zero_add,
      Polynomial.coeff_C_mul, hq0_c] at h
    change dotProduct (bVec p n (cycloZeta p) 0) (KInv *ᵥ bVec p n (cycloZeta p) 0) = _ at h
    rw [h]; ring
  have hB01 : dotProduct (bVec p n (cycloZeta p) 0) (KInv *ᵥ bVec p n (cycloZeta p) 1) =
      1 - (DeltaVal p n (cycloZeta p)) ^ 2 - β * (DeltaVal p n (cycloZeta p)) ^ 2 * sigmaNeg p n (cycloZeta p) := by
    have h := congrArg (fun P => P.coeff 1) hP3
    rw [coeff_sum_C_mulVec_transpose, Polynomial.coeff_add, coeff_X_mul_one,
      Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      hd0_c, hq0_c, hq1_c] at h
    change dotProduct (bVec p n (cycloZeta p) 0) (KInv *ᵥ bVec p n (cycloZeta p) 1) = _ at h
    rw [h]; ring
  have hB10 : dotProduct (bVec p n (cycloZeta p) 1) (KInv *ᵥ bVec p n (cycloZeta p) 0) =
      dotProduct (bVec p n (cycloZeta p) 0) (KInv *ᵥ bVec p n (cycloZeta p) 1) := by
    calc
      dotProduct (bVec p n (cycloZeta p) 1) (KInv *ᵥ bVec p n (cycloZeta p) 0)
          = dotProduct (KInvᵀ *ᵥ bVec p n (cycloZeta p) 1) (bVec p n (cycloZeta p) 0) := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = _ := by rw [hKP_symm, dotProduct_comm]
  have hbr0_b0 : dotProduct (bRevVec p n (cycloZeta p) 0) (KInv *ᵥ bVec p n (cycloZeta p) 0) =
      DeltaVal p n (cycloZeta p) * (gaussTau p (cycloZeta p) + β) := by
    have h := congrArg (fun P => P.coeff 1) hP5
    rw [coeff_X_mul_one, coeff_sum_C_mulVec_transpose,
      Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      mul_assoc, Polynomial.coeff_C_mul, coeff_X_mul_one,
      hd1_c, hq1_c, hq0_c] at h
    change dotProduct (bRevVec p n (cycloZeta p) 0) (KInv *ᵥ bVec p n (cycloZeta p) 0) = _ at h
    rw [h]
    dsimp only [β]
    linear_combination DeltaVal p n (cycloZeta p) * hsum_sig
  have hbr0_b1 : 2 * dotProduct (bRevVec p n (cycloZeta p) 0) (KInv *ᵥ bVec p n (cycloZeta p) 1) =
      DeltaVal p n (cycloZeta p) *
        ((sigmaPos p n (cycloZeta p)) ^ 2 - (sigmaNeg p n (cycloZeta p)) ^ 2 + 2 * SBarVal p n (cycloZeta p) - 1 -
          2 * β * sigmaNeg p n (cycloZeta p)) := by
    have h := congrArg (fun P => 2 * P.coeff 2) hP5
    rw [coeff_X_mul_two, coeff_sum_C_mulVec_transpose,
      Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      mul_assoc, Polynomial.coeff_C_mul, coeff_X_mul_two] at h
    change 2 * dotProduct (bRevVec p n (cycloZeta p) 0) (KInv *ᵥ bVec p n (cycloZeta p) 1) =
      2 * (DeltaVal p n (cycloZeta p) * (D1Poly p n (cycloZeta p)).coeff 2 - (Q1Poly p n (cycloZeta p)).coeff 2 +
        β * (Q1Poly p n (cycloZeta p)).coeff 1) at h
    rw [hq1_c] at h
    linear_combination h + DeltaVal p n (cycloZeta p) * hd2_c - hq2_c
  have hbr0_br0 : dotProduct (bRevVec p n (cycloZeta p) 0) (KInv *ᵥ bRevVec p n (cycloZeta p) 0) = β := by
    have h := congrArg (fun P => P.coeff 0) hP6
    rw [coeff_sum_C_mulVec_transpose, Polynomial.coeff_add, coeff_X_mul_zero, zero_add,
      Polynomial.coeff_C_mul, hqr0_c, mul_one] at h
    exact h
  have hbr0_br1 : dotProduct (bRevVec p n (cycloZeta p) 0) (KInv *ᵥ bRevVec p n (cycloZeta p) 1) =
      (DeltaVal p n (cycloZeta p)) ^ 2 - 1 - β * sigmaPos p n (cycloZeta p) := by
    have h := congrArg (fun P => P.coeff 1) hP6
    rw [coeff_sum_C_mulVec_transpose, Polynomial.coeff_add, coeff_X_mul_one,
      Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      hdr0_c, hqr0_c, hqr1_c] at h
    change dotProduct (bRevVec p n (cycloZeta p) 0) (KInv *ᵥ bRevVec p n (cycloZeta p) 1) = _ at h
    rw [h]; ring
  have hbr0_br2 : 2 * dotProduct (bRevVec p n (cycloZeta p) 0) (KInv *ᵥ bRevVec p n (cycloZeta p) 2) =
      2 * (DeltaVal p n (cycloZeta p)) ^ 2 * sigmaNeg p n (cycloZeta p) + 2 * sigmaPos p n (cycloZeta p) +
        β * ((sigmaPos p n (cycloZeta p)) ^ 2 + SBarVal p n (cycloZeta p)) := by
    have h := congrArg (fun P => 2 * P.coeff 2) hP6
    rw [coeff_sum_C_mulVec_transpose, Polynomial.coeff_add, coeff_X_mul_two,
      Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul] at h
    change 2 * dotProduct (bRevVec p n (cycloZeta p) 0) (KInv *ᵥ bRevVec p n (cycloZeta p) 2) =
      2 * (DeltaVal p n (cycloZeta p) * (DRevPoly p n (cycloZeta p)).coeff 1 - (QRevPoly p n (cycloZeta p)).coeff 1 +
        β * (QRevPoly p n (cycloZeta p)).coeff 2) at h
    rw [hdr1_c, hqr1_c] at h
    linear_combination h + β * hqr2_c
  have hGDV_e0 : GDVInvMat p n (cycloZeta p) *ᵥ Pi.single 0 (1 : (CycloField p)) =
      DeltaVal p n (cycloZeta p) • bRevVec p n (cycloZeta p) 0 := by
    rw [hb_e0, hbRev0_eq, smul_smul]; congr 1; ring
  have hGDV_e1 : (2 : (CycloField p)) • (GDVInvMat p n (cycloZeta p) *ᵥ Pi.single (finOne hn1) (1 : (CycloField p))) =
      DeltaVal p n (cycloZeta p) •
        ((2 : (CycloField p)) • bRevVec p n (cycloZeta p) 2 - (2 * sigmaNeg p n (cycloZeta p)) • bRevVec p n (cycloZeta p) 1 +
          (1 - SBarVal p n (cycloZeta p) + (sigmaNeg p n (cycloZeta p)) ^ 2) • bRevVec p n (cycloZeta p) 0) := by
    rw [hb_e1, ← hbRev_comb, smul_smul, smul_smul]; congr 1; ring
  have hKInv_symm : ∀ a b : Fin (n + 1) → (CycloField p),
      dotProduct a (KInv *ᵥ b) = dotProduct b (KInv *ᵥ a) := fun a b => by
    calc
      dotProduct a (KInv *ᵥ b) = dotProduct (KInvᵀ *ᵥ a) b := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = dotProduct b (KInv *ᵥ a) := by rw [hKP_symm, dotProduct_comm]
  -- Evaluate every rational boundary entry
  have c_11 : dotProduct (oneVec ℚ n) (Einv *ᵥ oneVec ℚ n) =
      -chiK ℚ p 2 * (p : ℚ) * B.bp' / B.ap' := by
    refine rat_inv_dot_eq_of_transfer hEinv_map _ _ ?_
    rw [cast_oneVec_rat, dotProduct_EpInvE_mulVec, hb_1,
      Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      single_dotProduct_mulVec_single KInv 0 0]
    change (lambdaVal p n (cycloZeta p))⁻¹ *
      ((derivative (gPoly p n (cycloZeta p))).eval 1 *
        ((derivative (gPoly p n (cycloZeta p))).eval 1 * KPlusInvMat hpn hn1 hp_mod (cycloZeta p) 0 0)) = _
    rw [hKP_00, hg1, hlam_inv]
    push_cast; rw [hchi2_cast]
    field_simp [hτ0, hΔ0, hap0]
    ring_nf; rw [hτ2]; ring
  have c_1_0 : (Einv *ᵥ oneVec ℚ n) 0 = -chiK ℚ p 2 / B.ap' := by
    refine rat_inv_mulVec_apply_of_transfer hEinv_map 0 _ ?_
    rw [cast_oneVec_rat, dotProduct_EpInvE_mulVec, hGDV_e0, hb_1,
      Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      hKInv_symm (bRevVec p n (cycloZeta p) 0) (Pi.single 0 1), he0_br0, hg1, hlam_inv]
    push_cast; rw [hchi2_cast]
    field_simp [hτ0, hΔ0, hap0]
  have c_1_n : (Einv *ᵥ oneVec ℚ n) (Fin.last n) = -chiK ℚ p 2 / B.ap' := by
    change ((Ep ℚ p n)⁻¹ *ᵥ oneVec ℚ n) (Fin.last n) = _
    rw [← revFin_zero n, Ep_inv_mulVec_one_rev hEp_unit 0]
    change (Einvᵀ *ᵥ oneVec ℚ n) 0 = _
    rw [hEinv_symm, c_1_0]
  have c_1_1 : (Einv *ᵥ oneVec ℚ n) (finOne hn1) =
      -chiK ℚ p 2 * ((p : ℚ) + 1) / (2 * B.ap') := by
    refine rat_inv_mulVec_apply_of_transfer hEinv_map (finOne hn1) _ ?_
    apply mul_left_cancel₀ (two_ne_zero (α := (CycloField p)))
    rw [cast_oneVec_rat, dotProduct_EpInvE_mulVec]
    have hpull2 :
        2 * ((lambdaVal p n (cycloZeta p))⁻¹ *
          dotProduct (GDVInvMat p n (cycloZeta p) *ᵥ Pi.single (finOne hn1) 1)
            (KInv *ᵥ (GDVInvMat p n (cycloZeta p) *ᵥ oneVec (CycloField p) n))) =
        (lambdaVal p n (cycloZeta p))⁻¹ *
          dotProduct ((2 : (CycloField p)) • (GDVInvMat p n (cycloZeta p) *ᵥ Pi.single (finOne hn1) 1))
            (KInv *ᵥ (GDVInvMat p n (cycloZeta p) *ᵥ oneVec (CycloField p) n)) := by
      rw [smul_dotProduct, smul_eq_mul]; ring
    rw [hpull2, hGDV_e1, hb_1, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, smul_eq_mul, hKInv_symm _ (Pi.single 0 1),
      Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_smul, dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      he0_br2, he0_br1, he0_br0, hg1]
    have hquad :
        -((sigmaPos p n (cycloZeta p)) ^ 2 + SBarVal p n (cycloZeta p)) / (B.ap' : (CycloField p)) -
          2 * sigmaNeg p n (cycloZeta p) * (sigmaPos p n (cycloZeta p) / (B.ap' : (CycloField p))) +
          (1 - SBarVal p n (cycloZeta p) + (sigmaNeg p n (cycloZeta p)) ^ 2) * (-1 / (B.ap' : (CycloField p))) =
        -((p : (CycloField p)) + 1) / (B.ap' : (CycloField p)) := by
      have hsq : (sigmaPos p n (cycloZeta p) + sigmaNeg p n (cycloZeta p)) ^ 2 = (p : (CycloField p)) := by
        rw [hsum_sig, hτ2]
      field_simp [hap0]
      linear_combination -hsq
    rw [hquad, hlam_inv]
    push_cast; rw [hchi2_cast]
    field_simp [hτ0, hΔ0, hap0]
  have c_1_nm1 : (Einv *ᵥ oneVec ℚ n) (finSubOne hn1) =
      -chiK ℚ p 2 * ((p : ℚ) + 1) / (2 * B.ap') := by
    change ((Ep ℚ p n)⁻¹ *ᵥ oneVec ℚ n) (finSubOne hn1) = _
    rw [← revFin_finOne hn1, Ep_inv_mulVec_one_rev hEp_unit (finOne hn1)]
    change (Einvᵀ *ᵥ oneVec ℚ n) (finOne hn1) = _
    rw [hEinv_symm, c_1_1]
  have c_00 : Einv 0 0 = -chiK ℚ p 2 * B.bp' / B.ap' := by
    refine rat_inv_entry_eq_of_transfer hEinv_map 0 0 ?_
    rw [dotProduct_EpInvE_mulVec, hGDV_e0, Matrix.mulVec_smul, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, smul_eq_mul, hbr0_br0, hlam_inv]
    dsimp only [β]
    push_cast; rw [hchi2_cast]
    field_simp [hτ0, hΔ0, hap0]
  have c_nn : Einv (Fin.last n) (Fin.last n) = -chiK ℚ p 2 * B.bp' / B.ap' := by
    change (Ep ℚ p n)⁻¹ (Fin.last n) (Fin.last n) = _
    rw [← revFin_zero n, Ep_inv_rev_apply hEp_unit 0 0]
    exact c_00
  have c_0_n : Einv 0 (Fin.last n) = chiK ℚ p 2 * (B.ap' - B.bp') / B.ap' := by
    refine rat_inv_entry_eq_of_transfer hEinv_map 0 (Fin.last n) ?_
    rw [dotProduct_EpInvE_mulVec, hGDV_e0, hb_en, hv1_b, smul_dotProduct, smul_eq_mul,
      hbr0_b0, hlam_inv]
    dsimp only [β]
    push_cast; rw [hchi2_cast]
    field_simp [hτ0, hΔ0, hap0]
    ring
  have c_n_0 : Einv (Fin.last n) 0 = chiK ℚ p 2 * (B.ap' - B.bp') / B.ap' := by
    calc
      Einv (Fin.last n) 0 = Einvᵀ 0 (Fin.last n) := rfl
      _ = Einv 0 (Fin.last n) := by rw [hEinv_symm]
      _ = _ := c_0_n
  have c_0_1 : Einv 0 (finOne hn1) =
      chiK ℚ p 2 * (B.ap' - ((p : ℚ) + 1) / 2 * B.bp') / B.ap' := by
    refine rat_inv_entry_eq_of_transfer hEinv_map 0 (finOne hn1) ?_
    apply mul_left_cancel₀ (two_ne_zero (α := (CycloField p)))
    rw [dotProduct_EpInvE_mulVec]
    have hpull2 :
        2 * ((lambdaVal p n (cycloZeta p))⁻¹ *
          dotProduct (GDVInvMat p n (cycloZeta p) *ᵥ Pi.single 0 1)
            (KInv *ᵥ (GDVInvMat p n (cycloZeta p) *ᵥ Pi.single (finOne hn1) 1))) =
        (lambdaVal p n (cycloZeta p))⁻¹ *
          dotProduct (GDVInvMat p n (cycloZeta p) *ᵥ Pi.single 0 1)
            (KInv *ᵥ ((2 : (CycloField p)) • (GDVInvMat p n (cycloZeta p) *ᵥ Pi.single (finOne hn1) 1))) := by
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]; ring
    rw [hpull2, hGDV_e0, hGDV_e1, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, smul_eq_mul, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul,
      Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_add, dotProduct_sub,
      dotProduct_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      hbr0_br2, hbr0_br1, hbr0_br0]
    have hquad :
        2 * (DeltaVal p n (cycloZeta p)) ^ 2 * sigmaNeg p n (cycloZeta p) + 2 * sigmaPos p n (cycloZeta p) +
          β * ((sigmaPos p n (cycloZeta p)) ^ 2 + SBarVal p n (cycloZeta p)) -
          2 * sigmaNeg p n (cycloZeta p) * ((DeltaVal p n (cycloZeta p)) ^ 2 - 1 - β * sigmaPos p n (cycloZeta p)) +
          (1 - SBarVal p n (cycloZeta p) + (sigmaNeg p n (cycloZeta p)) ^ 2) * β =
        2 * gaussTau p (cycloZeta p) + β * ((p : (CycloField p)) + 1) := by
      have hsq : (sigmaPos p n (cycloZeta p) + sigmaNeg p n (cycloZeta p)) ^ 2 = (p : (CycloField p)) := by
        rw [hsum_sig, hτ2]
      linear_combination 2 * hsum_sig + β * hsq
    rw [hquad, hlam_inv]
    dsimp only [β]
    push_cast; rw [hchi2_cast]
    field_simp [hτ0, hΔ0, hap0]
    ring
  have c_nm1_n : Einv (finSubOne hn1) (Fin.last n) =
      chiK ℚ p 2 * (B.ap' - ((p : ℚ) + 1) / 2 * B.bp') / B.ap' := by
    change (Ep ℚ p n)⁻¹ (finSubOne hn1) (Fin.last n) = _
    rw [← revFin_finOne hn1, ← revFin_zero n, Ep_inv_rev_apply hEp_unit (finOne hn1) 0]
    exact c_0_1
  -- Shifted vector `Einv *ᵥ uPlusVec`
  have c_up_0 : (Einv *ᵥ uPlusVec ℚ p n) 0 =
      (((p : ℚ) + 1) / 2 * B.ap' - (p : ℚ) * B.bp') / B.ap' := by
    refine rat_inv_mulVec_apply_of_transfer hEinv_map 0 _ ?_
    apply mul_left_cancel₀ (two_ne_zero (α := (CycloField p)))
    rw [cast_uPlusVec_rat,
      dotProduct_EpInvE_uPlus_of_decomp hpn hn1 hζ (KPlusMat p n (cycloZeta p)) KInv hKP_inv
        (GDVInv_mulVec_uPlus_mod1 hpn hn1 hp_mod hζ),
      single_one_dotProduct, hc_0, hGDV_e0, h1v2_b,
      smul_dotProduct, smul_eq_mul, Matrix.mulVec_sub, Matrix.mulVec_smul,
      dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have hmu : muVal p n (cycloZeta p) * DeltaVal p n (cycloZeta p) = -(DeltaVal p n (cycloZeta p))⁻¹ := by
      unfold muVal; rw [hε1]; field_simp [hΔ0]
    have hsum_b :
        2 * (dotProduct (bRevVec p n (cycloZeta p) 0) (KInv *ᵥ bVec p n (cycloZeta p) 1) -
          sigmaPos p n (cycloZeta p) * dotProduct (bRevVec p n (cycloZeta p) 0) (KInv *ᵥ bVec p n (cycloZeta p) 0)) =
        DeltaVal p n (cycloZeta p) * (2 * SBarVal p n (cycloZeta p) - (p : (CycloField p)) - 1 - 2 * β * gaussTau p (cycloZeta p)) := by
      rw [mul_sub, hbr0_b1, hbr0_b0, ← hsum_sig]
      have hsq : (sigmaPos p n (cycloZeta p) + sigmaNeg p n (cycloZeta p)) ^ 2 = (p : (CycloField p)) := by
        rw [hsum_sig, hτ2]
      linear_combination -DeltaVal p n (cycloZeta p) * hsq
    calc
      2 * (SBarVal p n (cycloZeta p) +
          muVal p n (cycloZeta p) *
            (DeltaVal p n (cycloZeta p) *
              (dotProduct (bRevVec p n (cycloZeta p) 0) (KInv *ᵥ bVec p n (cycloZeta p) 1) -
                sigmaPos p n (cycloZeta p) * dotProduct (bRevVec p n (cycloZeta p) 0) (KInv *ᵥ bVec p n (cycloZeta p) 0))))
          = 2 * SBarVal p n (cycloZeta p) +
              (muVal p n (cycloZeta p) * DeltaVal p n (cycloZeta p)) *
                (2 * (dotProduct (bRevVec p n (cycloZeta p) 0) (KInv *ᵥ bVec p n (cycloZeta p) 1) -
                  sigmaPos p n (cycloZeta p) * dotProduct (bRevVec p n (cycloZeta p) 0) (KInv *ᵥ bVec p n (cycloZeta p) 0))) := by
            ring
      _ = 2 * SBarVal p n (cycloZeta p) +
            (-(DeltaVal p n (cycloZeta p))⁻¹) *
              (DeltaVal p n (cycloZeta p) * (2 * SBarVal p n (cycloZeta p) - (p : (CycloField p)) - 1 - 2 * β * gaussTau p (cycloZeta p))) := by
            rw [hmu, hsum_b]
      _ = 2 * (((((p : ℚ) + 1) / 2 * B.ap' - (p : ℚ) * B.bp') / B.ap' : ℚ) : (CycloField p)) := by
            dsimp only [β]
            push_cast
            field_simp [hΔ0, hap0]
            ring_nf; rw [hτ2]; ring
  have c_up_n : (Einv *ᵥ uPlusVec ℚ p n) (Fin.last n) =
      (B.ap' - (p : ℚ) * B.bp') / B.ap' := by
    refine rat_inv_mulVec_apply_of_transfer hEinv_map (Fin.last n) _ ?_
    rw [cast_uPlusVec_rat,
      dotProduct_EpInvE_uPlus_of_decomp hpn hn1 hζ (KPlusMat p n (cycloZeta p)) KInv hKP_inv
        (GDVInv_mulVec_uPlus_mod1 hpn hn1 hp_mod hζ),
      single_one_dotProduct, hc_n, hb_en, hv1_b, h1v2_b,
      Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      hB01, hB00]
    have hlin :
        1 - (DeltaVal p n (cycloZeta p)) ^ 2 - β * (DeltaVal p n (cycloZeta p)) ^ 2 * sigmaNeg p n (cycloZeta p) -
          sigmaPos p n (cycloZeta p) * (β * (DeltaVal p n (cycloZeta p)) ^ 2) =
        1 - (DeltaVal p n (cycloZeta p)) ^ 2 - β * (DeltaVal p n (cycloZeta p)) ^ 2 * gaussTau p (cycloZeta p) := by
      linear_combination -β * (DeltaVal p n (cycloZeta p)) ^ 2 * hsum_sig
    rw [hlin]
    dsimp only [β]
    unfold muVal
    rw [hε1]
    push_cast
    field_simp [hΔ0, hap0]
    ring_nf; rw [hτ2]
  have c_1_up : dotProduct (oneVec ℚ n) (Einv *ᵥ uPlusVec ℚ p n) =
      1 - (p : ℚ) / B.ap' := by
    refine rat_inv_dot_eq_of_transfer hEinv_map _ _ ?_
    rw [cast_oneVec_rat, cast_uPlusVec_rat,
      dotProduct_EpInvE_uPlus_of_decomp hpn hn1 hζ (KPlusMat p n (cycloZeta p)) KInv hKP_inv
        (GDVInv_mulVec_uPlus_mod1 hpn hn1 hp_mod hζ),
      hc_1, hb_1, h1v2_b, smul_dotProduct, smul_eq_mul,
      Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      he0_b1, he0_b0, hg1]
    have hlin :
        DeltaVal p n (cycloZeta p) * sigmaNeg p n (cycloZeta p) / (B.ap' : (CycloField p)) -
          sigmaPos p n (cycloZeta p) * (-DeltaVal p n (cycloZeta p) / (B.ap' : (CycloField p))) =
        DeltaVal p n (cycloZeta p) * gaussTau p (cycloZeta p) / (B.ap' : (CycloField p)) := by
      field_simp [hap0]
      linear_combination hsum_sig
    rw [hlin]
    unfold muVal
    rw [hε1]
    push_cast
    field_simp [hΔ0, hap0]
    ring_nf; rw [hτ2]
  have c_up_up : dotProduct (uPlusVec ℚ p n) (Einv *ᵥ uPlusVec ℚ p n) =
      -chiK ℚ p 2 * (p : ℚ) * ((p : ℚ) * B.bp' - 2 * B.ap') / B.ap' := by
    refine rat_inv_dot_eq_of_transfer hEinv_map _ _ ?_
    rw [cast_uPlusVec_rat, dotProduct_uPlus_EpInvE_uPlus_mod1 hpn hn1 hp_mod hζ KInv hKP_inv,
      h1v2_b, Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
      dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_dotProduct, smul_dotProduct,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      hB11, hB10, hB01, hB00]
    have hquad :
        2 * sigmaPos p n (cycloZeta p) + 2 * (DeltaVal p n (cycloZeta p)) ^ 2 * sigmaNeg p n (cycloZeta p) +
          β * (DeltaVal p n (cycloZeta p)) ^ 2 * (sigmaNeg p n (cycloZeta p)) ^ 2 -
          sigmaPos p n (cycloZeta p) *
            (1 - (DeltaVal p n (cycloZeta p)) ^ 2 - β * (DeltaVal p n (cycloZeta p)) ^ 2 * sigmaNeg p n (cycloZeta p)) -
          (sigmaPos p n (cycloZeta p) *
            (1 - (DeltaVal p n (cycloZeta p)) ^ 2 - β * (DeltaVal p n (cycloZeta p)) ^ 2 * sigmaNeg p n (cycloZeta p)) -
            sigmaPos p n (cycloZeta p) * (sigmaPos p n (cycloZeta p) * (β * (DeltaVal p n (cycloZeta p)) ^ 2))) =
        (DeltaVal p n (cycloZeta p)) ^ 2 * (2 * gaussTau p (cycloZeta p) + β * (p : (CycloField p))) := by
      have hsq : (sigmaPos p n (cycloZeta p) + sigmaNeg p n (cycloZeta p)) ^ 2 = (p : (CycloField p)) := by
        rw [hsum_sig, hτ2]
      linear_combination
        2 * (DeltaVal p n (cycloZeta p)) ^ 2 * hsum_sig + β * (DeltaVal p n (cycloZeta p)) ^ 2 * hsq
    rw [hquad]
    dsimp only [β]
    unfold lambdaVal muVal
    rw [hε1]
    push_cast; rw [hchi2_cast]
    field_simp [hΔ0, hap0]
    ring_nf; rw [hτ2]; ring
  exact ⟨hEp_unit, B.hdetEp, hEinv_symm, c_u, c_11, c_1_0, c_1_n, c_1_1, c_1_nm1,
    c_00, c_nn, c_0_n, c_n_0, c_0_1, c_nm1_n, c_up_0, c_up_n, c_1_up, c_up_up⟩

end MasterToeplitzTheorems

end

end LegendreDeterminants
