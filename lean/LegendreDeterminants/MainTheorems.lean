module

public import LegendreDeterminants.ArithmeticInvariants
public import LegendreDeterminants.BorderedMinor
public import LegendreDeterminants.CyclotomicResidues
public import LegendreDeterminants.ToeplitzKernels

@[expose] public section

/-!
# Section 6: Main Matrix Determinant Theorems and Resolutions of Conjectures

This module combines the Universal Bordered-Minor Reduction Identity (**Theorem 1.1**,
`BorderedMinor.lean`) with the four Master Boundary Inverse Theorems (**Theorems 1.2(A), 1.2(B),
1.3, and 1.4**, `CyclotomicResidues.lean` and `ToeplitzKernels.lean`) to prove directly over `ℚ`
as `Matrix.det` evaluations of `PhiPlus`, `PhiMinus`, and `RenSunMatrix` all **20 theorem and
conjecture items (40 determinant branches)** in Section 6 of the paper:

* **Theorem 1.5(i)–(iv)**: Z.-W. Sun's Conjectures `3.1(i)`, `3.2(i)`, `3.5(i)`, and `3.6(i)`
  (`arXiv:2405.03626`);
* **Theorem 1.6(i)–(v)**: Z.-W. Sun's Conjectures `4.1(i)`, `4.1(ii)`, `4.2`, `4.3`, `4.4`,
  together with our **new closed-form `p ≡ 1 (mod 4)` evaluation** of `det [Φ_{-1}^+(j,k)]_{0 ≤ j,k ≤ n-1}`;
* **Theorem 1.7(i)–(ii)**: Z.-W. Sun's Conjectures `4.5`, `4.6(i)` (with **new closed form of
  `n_p ∈ ℤ_{>0}`** and `4`-variable generalization), and `4.6(ii)`;
* **Theorem 1.8(i)–(viii)**: Z.-W. Sun's Conjectures `3.1(ii)`, `3.2(ii)`, `3.3` (including
  **Robin Chapman's 2003 Conjecture**), `3.5(ii)`, `3.6(ii)`, `4.7`, `4.8`, and `4.9`;
* **Theorem 1.9**: C.-K. Ren & Z.-W. Sun's Conjecture `1.1` (`arXiv:2507.18589`), together with
  the **exact closed form `d_p = ((p + 1)/2) a_p' - p b_p' ∈ ℤ`**;
* **Unconditional Small-Prime Matrix Verifications**: zero-hypothesis `Matrix.det` polynomial
  identities over `ℚ` at `p = 5` and `p = 7`.
-/

namespace LegendreDeterminants

open Matrix BigOperators

section AlgebraicAndMatrixHelpers

lemma sq_one_pows {a : ℚ} (h : a ^ 2 = 1) :
    a ^ 2 = 1 ∧ a ^ 3 = a ∧ a ^ 4 = 1 :=
  ⟨h, by linear_combination a * h, by rw [show a ^ 4 = (a ^ 2) ^ 2 by ring, h, one_pow]⟩

lemma pell_pows {p a b : ℚ} (h : a ^ 2 - p * b ^ 2 = -1) :
    a ^ 2 = p * b ^ 2 - 1 ∧
    a ^ 3 = (p * b ^ 2 - 1) * a ∧
    a ^ 4 = (p * b ^ 2 - 1) ^ 2 ∧
    a ^ 5 = (p * b ^ 2 - 1) ^ 2 * a ∧
    a ^ 6 = (p * b ^ 2 - 1) ^ 3 := by
  have h2 : a ^ 2 = p * b ^ 2 - 1 := by linarith
  refine ⟨h2, ?_, ?_, ?_, ?_⟩
  · rw [show a ^ 3 = a ^ 2 * a by ring, h2]
  · rw [show a ^ 4 = (a ^ 2) ^ 2 by ring, h2]
  · rw [show a ^ 5 = (a ^ 2) ^ 2 * a by ring, h2]
  · rw [show a ^ 6 = (a ^ 2) ^ 3 by ring, h2]

lemma chiK_two_sq_rat {p : ℕ} [Fact p.Prime] (hp : 2 < p) :
    (chiK ℚ p 2) ^ 2 = 1 := by
  rw [sq]
  exact chiK_two_sq ℚ p hp

lemma neg_one_pow_mod1 {p n : ℕ} (hpn : p = 2 * n + 1) (hp1 : p % 4 = 1) :
    (-1 : ℚ) ^ n = 1 := by
  have hev : ∃ k : ℕ, n = 2 * k := ⟨n / 2, by omega⟩
  rcases hev with ⟨k, rfl⟩
  rw [pow_mul, neg_one_sq, one_pow]

lemma neg_one_pow_mod3 {p n : ℕ} (hpn : p = 2 * n + 1) (hp3 : p % 4 = 3) :
    (-1 : ℚ) ^ n = -1 := by
  have hodd : ∃ k : ℕ, n = 2 * k + 1 := ⟨n / 2, by omega⟩
  rcases hodd with ⟨k, rfl⟩
  rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]

lemma neg_one_pow_succ_mod3 {p n : ℕ} (hpn : p = 2 * n + 1) (hp3 : p % 4 = 3) :
    (-1 : ℚ) ^ (n + 1) = 1 := by
  rw [pow_succ, neg_one_pow_mod3 hpn hp3]
  norm_num

lemma neg_one_pow_add_self (k : ℕ) : (-1 : ℚ) ^ (k + k) = 1 := by
  rw [← two_mul, pow_mul, neg_one_sq, one_pow]

lemma pow2_eq_two_mul {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℚ) ^ n = 2 * (2 : ℚ) ^ (n - 1) := by
  have h : n = (n - 1) + 1 := by omega
  conv_lhs => rw [h, pow_succ']

lemma pow2_eq_four_mul {n : ℕ} (hn : 2 ≤ n) :
    (2 : ℚ) ^ n = 4 * (2 : ℚ) ^ (n - 2) := by
  have h : n = (n - 2) + 2 := by omega
  conv_lhs => rw [h]
  rw [pow_add]
  ring

lemma pow2_nm1_eq_two_mul {n : ℕ} (hn : 2 ≤ n) :
    (2 : ℚ) ^ (n - 1) = 2 * (2 : ℚ) ^ (n - 2) := by
  have h : n - 1 = (n - 2) + 1 := by omega
  conv_lhs => rw [h, pow_succ']

lemma zpow2_sub_three_eq {n : ℕ} (hn : 2 ≤ n) :
    (2 : ℚ) ^ ((n : ℤ) - 3) = (2 : ℚ) ^ (n - 2) / 2 := by
  have h : (n : ℤ) - 3 = ((n - 2 : ℕ) : ℤ) - 1 := by omega
  rw [h, zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_natCast, zpow_one]

lemma nat_n_eq_p_sub_one_div_two {p n : ℕ} (hpn : p = 2 * n + 1) :
    (n : ℚ) = ((p : ℚ) - 1) / 2 := by
  have h : (p : ℚ) = 2 * (n : ℚ) + 1 := by exact_mod_cast hpn
  linarith

/-- Supplementary quadratic reciprocity identity for `p ≡ 3 (mod 4)`:
`-χ(2) = (-1)^((p - 3) / 4)`. -/
theorem neg_chiK_two_eq_pow_mod3 (p : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3) :
    -chiK ℚ p 2 = (-1 : ℚ) ^ ((p - 3) / 4) := by
  have hp_ge3 : 3 ≤ p := by omega
  have hp_ne2 : p ≠ 2 := by omega
  have h2_ne0 : ((2 : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : (p : ℤ) ∣ 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp h0
    have hle : (p : ℤ) ≤ 2 := Int.le_of_dvd (by decide : (0 : ℤ) < 2) hdvd
    omega
  have hp8 : p % 8 = 3 ∨ p % 8 = 7 := by omega
  rcases hp8 with hp8_3 | hp8_7
  · have hnsq : ¬ IsSquare (2 : ZMod p) := by
      rw [ZMod.exists_sq_eq_two_iff hp_ne2]
      omega
    have hleg : legendreSym p 2 = -1 := by
      rw [legendreSym.eq_neg_one_iff p]
      simpa using hnsq
    have hexp : (p - 3) / 4 = 2 * (p / 8) := by omega
    unfold chiK
    rw [hleg, hexp, pow_mul, neg_one_sq, one_pow]
    norm_num
  · have hsq : IsSquare (2 : ZMod p) :=
      (ZMod.exists_sq_eq_two_iff hp_ne2).mpr (Or.inr hp8_7)
    have hleg : legendreSym p 2 = 1 := by
      rw [legendreSym.eq_one_iff p h2_ne0]
      simpa using hsq
    have hexp : (p - 3) / 4 = 2 * (p / 8) + 1 := by omega
    unfold chiK
    rw [hleg, hexp, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
    norm_num

lemma dotProduct_col_eq_transpose_mulVec {m : ℕ} (M : Matrix (Fin m) (Fin m) ℚ)
    (v : Fin m → ℚ) (i : Fin m) :
    dotProduct v (fun k => M k i) = (Mᵀ *ᵥ v) i := by
  simp only [dotProduct, mulVec, transpose_apply]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

lemma symm_dot_col {m : ℕ} {M : Matrix (Fin m) (Fin m) ℚ} (hM : Mᵀ = M)
    (v : Fin m → ℚ) (i : Fin m) :
    dotProduct v (fun k => M k i) = (M *ᵥ v) i := by
  rw [dotProduct_col_eq_transpose_mulVec, hM]

lemma symm_dot_swap {m : ℕ} {M : Matrix (Fin m) (Fin m) ℚ} (hM : Mᵀ = M)
    (u v : Fin m → ℚ) :
    dotProduct v (M *ᵥ u) = dotProduct u (M *ᵥ v) := by
  calc
    dotProduct v (M *ᵥ u) = dotProduct (Mᵀ *ᵥ v) u := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    _ = dotProduct u (M *ᵥ v) := by rw [hM, dotProduct_comm]

lemma skew_dot_col {m : ℕ} {M : Matrix (Fin m) (Fin m) ℚ} (hM : Mᵀ = -M)
    (v : Fin m → ℚ) (i : Fin m) :
    dotProduct v (fun k => M k i) = -(M *ᵥ v) i := by
  rw [dotProduct_col_eq_transpose_mulVec, hM, Matrix.neg_mulVec, Pi.neg_apply]

lemma skew_dot_swap {m : ℕ} {M : Matrix (Fin m) (Fin m) ℚ} (hM : Mᵀ = -M)
    (u v : Fin m → ℚ) :
    dotProduct v (M *ᵥ u) = -dotProduct u (M *ᵥ v) := by
  calc
    dotProduct v (M *ᵥ u) = dotProduct (Mᵀ *ᵥ v) u := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    _ = -dotProduct u (M *ᵥ v) := by
      rw [hM, Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]

lemma skew_entry_swap {m : ℕ} {M : Matrix (Fin m) (Fin m) ℚ} (hM : Mᵀ = -M)
    (i j : Fin m) :
    M i j = -M j i := by
  have h := congrFun (congrFun hM j) i
  simpa using h

lemma inv_neg_of_isUnit {m : ℕ} (M : Matrix (Fin m) (Fin m) ℚ)
    (hM : IsUnit M.det) (hnegM : IsUnit (-M).det) :
    (-M)⁻¹ = -M⁻¹ := by
  have hmul : (-M) * (-M⁻¹) = 1 := by
    rw [neg_mul_neg, Matrix.mul_nonsing_inv M hM]
  calc
    (-M)⁻¹ = (-M)⁻¹ * ((-M) * (-M⁻¹)) := by rw [hmul, Matrix.mul_one]
    _ = ((-M)⁻¹ * (-M)) * (-M⁻¹) := by rw [Matrix.mul_assoc]
    _ = -M⁻¹ := by rw [Matrix.nonsing_inv_mul (-M) hnegM, Matrix.one_mul]

/-- Order-reversing permutation `s ↦ m - 1 - s` on `Fin m`. -/
def revEquiv (m : ℕ) : Equiv.Perm (Fin m) where
  toFun i := ⟨m - 1 - i.val, by omega⟩
  invFun i := ⟨m - 1 - i.val, by omega⟩
  left_inv i := by ext; dsimp; omega
  right_inv i := by ext; dsimp; omega

@[simp]
lemma revEquiv_val {m : ℕ} (i : Fin m) :
    ((revEquiv m i) : ℕ) = m - 1 - i.val := rfl

/-- Simultaneous row-and-column reversal preserves `Matrix.det` with sign `+1`. -/
lemma det_submatrix_revEquiv {m : ℕ} (M : Matrix (Fin m) (Fin m) ℚ) :
    (M.submatrix (revEquiv m) (revEquiv m)).det = M.det :=
  Matrix.det_reindex_self (revEquiv m) M

/-- `r = 2` bordered-minor specialization deleting `{0, n}` (`1 ≤ j, k ≤ n - 1`). -/
lemma bordered_minor_r2_zero_last {n : ℕ} (hn : 1 ≤ n)
      (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) (hA : IsUnit A.det)
      (u₁ u₂ v₁ v₂ : Fin (n + 1) → ℚ) (x y z w : ℚ)
      (M : Matrix (Fin (n - 1)) (Fin (n - 1)) ℚ)
      (hM : ∀ s t : Fin (n - 1),
        M s t = (A + twoCols u₁ u₂ * coeffMat x y z w * (twoCols v₁ v₂)ᵀ)
          ⟨s.val + 1, by omega⟩ ⟨t.val + 1, by omega⟩) :
      M.det = A.det * gram2
        (dotProduct v₁ (A⁻¹ *ᵥ u₁)) (dotProduct v₁ (A⁻¹ *ᵥ u₂))
        (dotProduct v₂ (A⁻¹ *ᵥ u₁)) (dotProduct v₂ (A⁻¹ *ᵥ u₂))
        (dotProduct v₁ (fun k => A⁻¹ k 0)) (dotProduct v₁ (fun k => A⁻¹ k (Fin.last n)))
        (dotProduct v₂ (fun k => A⁻¹ k 0)) (dotProduct v₂ (fun k => A⁻¹ k (Fin.last n)))
        ((A⁻¹ *ᵥ u₁) 0) ((A⁻¹ *ᵥ u₂) 0)
        ((A⁻¹ *ᵥ u₁) (Fin.last n)) ((A⁻¹ *ᵥ u₂) (Fin.last n))
        (A⁻¹ 0 0) (A⁻¹ 0 (Fin.last n))
        (A⁻¹ (Fin.last n) 0) (A⁻¹ (Fin.last n) (Fin.last n))
        x y z w := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  let P := A + twoCols u₁ u₂ * coeffMat x y z w * (twoCols v₁ v₂)ᵀ
  let i₁ : Fin (m + 2) := 0
  let i₂ : Fin (m + 2) := Fin.last (m + 1)
  have hi : i₁ < i₂ := by simp [i₁, i₂, Fin.lt_def]
  let I : Fin 2 ↪o Fin (m + 2) := pairOrderEmb i₁ i₂ hi
  have hEq : M = deletedSubmatrix (N := m) (r := 2) P I I := by
    ext s t
    rw [hM s t]
    change P ⟨s.val + 1, _⟩ ⟨t.val + 1, _⟩ =
      P ((I (Fin.last 1)).succAbove ((initOrderEmb I (Fin.last 0)).succAbove s))
        ((I (Fin.last 1)).succAbove ((initOrderEmb I (Fin.last 0)).succAbove t))
    have hlast : I (Fin.last 1) = Fin.last (m + 1) := rfl
    have hinit : initOrderEmb I (Fin.last 0) = (0 : Fin (m + 1)) := by
      ext; simp [I, i₁]
    have idx_eq : ∀ a : Fin m,
        (⟨a.val + 1, by omega⟩ : Fin (m + 2)) =
          (I (Fin.last 1)).succAbove ((initOrderEmb I (Fin.last 0)).succAbove a) := fun a => by
      rw [hlast, hinit, Fin.succAbove_of_le_castSucc 0 a (Fin.zero_le _),
        Fin.succAbove_of_castSucc_lt (Fin.last (m + 1)) a.succ (Fin.castSucc_lt_last a.succ)]
      rfl
    rw [← idx_eq s, ← idx_eq t]
  rw [hEq]
  have hbm := bordered_minor_r2 (m := m) A hA u₁ u₂ v₁ v₂ i₁ i₂ i₁ i₂ hi hi x y z w
  change (deletedSubmatrix (N := m) (r := 2) P I I).det = _ at hbm
  rw [hbm]
  have hsign : (-1 : ℚ) ^ ((i₁ : ℕ) + (i₂ : ℕ) + (i₁ : ℕ) + (i₂ : ℕ)) = 1 := by
    have hexp : (i₁ : ℕ) + (i₂ : ℕ) + (i₁ : ℕ) + (i₂ : ℕ) = 2 * (m + 1) := by
      simp [i₁, i₂]; omega
    rw [hexp, pow_mul, neg_one_sq, one_pow]
  rw [hsign, one_mul]

/-- `r = 2` bordered-minor specialization deleting `{0, 1}` (`2 ≤ s', t' ≤ n`). -/
lemma bordered_minor_r2_zero_one {n : ℕ} (hn : 2 ≤ n)
      (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) (hA : IsUnit A.det)
      (u₁ u₂ v₁ v₂ : Fin (n + 1) → ℚ) (x y z w : ℚ)
      (M : Matrix (Fin (n - 1)) (Fin (n - 1)) ℚ)
      (hM : ∀ s t : Fin (n - 1),
        M s t = (A + twoCols u₁ u₂ * coeffMat x y z w * (twoCols v₁ v₂)ᵀ)
          ⟨s.val + 2, by omega⟩ ⟨t.val + 2, by omega⟩) :
      let hn1 : 1 ≤ n := by omega
      M.det = A.det * gram2
        (dotProduct v₁ (A⁻¹ *ᵥ u₁)) (dotProduct v₁ (A⁻¹ *ᵥ u₂))
        (dotProduct v₂ (A⁻¹ *ᵥ u₁)) (dotProduct v₂ (A⁻¹ *ᵥ u₂))
        (dotProduct v₁ (fun k => A⁻¹ k 0)) (dotProduct v₁ (fun k => A⁻¹ k (finOne hn1)))
        (dotProduct v₂ (fun k => A⁻¹ k 0)) (dotProduct v₂ (fun k => A⁻¹ k (finOne hn1)))
        ((A⁻¹ *ᵥ u₁) 0) ((A⁻¹ *ᵥ u₂) 0)
        ((A⁻¹ *ᵥ u₁) (finOne hn1)) ((A⁻¹ *ᵥ u₂) (finOne hn1))
        (A⁻¹ 0 0) (A⁻¹ 0 (finOne hn1))
        (A⁻¹ (finOne hn1) 0) (A⁻¹ (finOne hn1) (finOne hn1))
        x y z w := by
  intro hn1
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  let P := A + twoCols u₁ u₂ * coeffMat x y z w * (twoCols v₁ v₂)ᵀ
  let i₁ : Fin (m + 2) := 0
  let i₂ : Fin (m + 2) := finOne hn1
  have hi : i₁ < i₂ := by simp [i₁, i₂, finOne]
  let I : Fin 2 ↪o Fin (m + 2) := pairOrderEmb i₁ i₂ hi
  have hEq : M = deletedSubmatrix (N := m) (r := 2) P I I := by
    ext s t
    rw [hM s t]
    change P ⟨s.val + 2, _⟩ ⟨t.val + 2, _⟩ =
      P ((I (Fin.last 1)).succAbove ((initOrderEmb I (Fin.last 0)).succAbove s))
        ((I (Fin.last 1)).succAbove ((initOrderEmb I (Fin.last 0)).succAbove t))
    have hlast : I (Fin.last 1) = finOne hn1 := rfl
    have hinit : initOrderEmb I (Fin.last 0) = (0 : Fin (m + 1)) := by
      ext; simp [I, i₁]
    have idx_eq : ∀ a : Fin m,
        (⟨a.val + 2, by omega⟩ : Fin (m + 2)) =
          (I (Fin.last 1)).succAbove ((initOrderEmb I (Fin.last 0)).succAbove a) := fun a => by
      rw [hlast, hinit, Fin.succAbove_of_le_castSucc 0 a (Fin.zero_le _)]
      have hle : finOne hn1 ≤ a.succ.castSucc := by
        simp only [Fin.le_iff_val_le_val, finOne, Fin.val_castSucc, Fin.val_succ]
        omega
      rw [Fin.succAbove_of_le_castSucc (finOne hn1) a.succ hle]
      ext
      simp
    rw [← idx_eq s, ← idx_eq t]
  rw [hEq]
  have hbm := bordered_minor_r2 (m := m) A hA u₁ u₂ v₁ v₂ i₁ i₂ i₁ i₂ hi hi x y z w
  change (deletedSubmatrix (N := m) (r := 2) P I I).det = _ at hbm
  rw [hbm]
  have hsign : (-1 : ℚ) ^ ((i₁ : ℕ) + (i₂ : ℕ) + (i₁ : ℕ) + (i₂ : ℕ)) = 1 := by
    have hexp : (i₁ : ℕ) + (i₂ : ℕ) + (i₁ : ℕ) + (i₂ : ℕ) = 2 := by
      simp [i₁, i₂, finOne]
    rw [hexp]; norm_num
  rw [hsign, one_mul]

/-- Signed Hankel master matrix `(-1)^n • H_p` over `ℚ`. -/
def HpSigned (p n : ℕ) [Fact p.Prime] : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
  (-1 : ℚ) ^ n • Hp ℚ p n

/-- Reversed-and-shifted Legendre vector `u_{e_n}(s) = χ(n + 1 - s)` (`0 ≤ s ≤ n`). -/
def uEn (p n : ℕ) [Fact p.Prime] : Fin (n + 1) → ℚ :=
  fun s => chiK ℚ p ((n : ℤ) + 1 - (s : ℤ))

/-- Shifted-by-`(-1)` Legendre vector `u_{-1}(s) = χ(s - 1)` (`0 ≤ s ≤ n`). -/
def uM1 (p n : ℕ) [Fact p.Prime] : Fin (n + 1) → ℚ :=
  fun s => chiK ℚ p ((s : ℤ) - 1)

lemma chiK_p_sub_eq_signed {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (a : ℤ) :
    chiK ℚ p ((p : ℤ) - a) = (-1 : ℚ) ^ n * chiK ℚ p a := by
  have hmod : (((p : ℤ) - a : ℤ) : ZMod p) = ((-a : ℤ) : ZMod p) := by simp
  rw [chiK_mod ℚ p ((p : ℤ) - a) (-a) hmod, chiK_neg_pow ℚ p n hpn a]

lemma HpSigned_mulVec_en {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) :
    HpSigned p n *ᵥ Pi.single (Fin.last n) 1 = uEn p n := by
  ext s
  unfold HpSigned uEn Hp
  simp only [mulVec, dotProduct_single, mul_one, Matrix.smul_apply, of_apply,
    Fin.val_last, smul_eq_mul]
  have hp_eq : (n : ℤ) + 1 - (s : ℤ) = (p : ℤ) - ((s : ℤ) + (n : ℤ)) := by omega
  rw [hp_eq, chiK_p_sub_eq_signed hpn]

lemma HpSigned_inv_mulVec_uEn {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1)
    (hdet : IsUnit (HpSigned p n).det) :
    (HpSigned p n)⁻¹ *ᵥ uEn p n = Pi.single (Fin.last n) 1 := by
  rw [← HpSigned_mulVec_en hpn, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

@[simp]
lemma uEn_last (p n : ℕ) [Fact p.Prime] :
    uEn p n (Fin.last n) = 1 := by
  simp [uEn]

lemma HpSigned_eq_mod1 {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hp1 : p % 4 = 1) :
    HpSigned p n = Hp ℚ p n := by
  unfold HpSigned
  rw [neg_one_pow_mod1 hpn hp1, one_smul]

lemma HpSigned_eq_mod3 {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hp3 : p % 4 = 3) :
    HpSigned p n = -Hp ℚ p n := by
  unfold HpSigned
  rw [neg_one_pow_mod3 hpn hp3, neg_one_smul]

lemma det_neg_Hp_mod3 {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hp3 : p % 4 = 3) :
    (-Hp ℚ p n).det = (Hp ℚ p n).det := by
  have h : (-Hp ℚ p n) = (-1 : ℚ) • Hp ℚ p n := (neg_one_smul ℚ _).symm
  rw [h, Matrix.det_smul, Fintype.card_fin, neg_one_pow_succ_mod3 hpn hp3, one_mul]

lemma Ep_mulVec_e1 {p n : ℕ} [Fact p.Prime] (hn1 : 1 ≤ n) :
    Ep ℚ p n *ᵥ Pi.single (finOne hn1) 1 = uM1 p n := by
  ext s
  simp [Ep, uM1, finOne, mulVec, dotProduct_single]

lemma Ep_inv_mulVec_uM1 {p n : ℕ} [Fact p.Prime] (hn1 : 1 ≤ n)
    (hdet : IsUnit (Ep ℚ p n).det) :
    (Ep ℚ p n)⁻¹ *ᵥ uM1 p n = Pi.single (finOne hn1) 1 := by
  rw [← Ep_mulVec_e1 hn1, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

end AlgebraicAndMatrixHelpers

/-! ## Matrix Perturbation Decompositions Connecting `PhiPlus`, `PhiMinus`, and `RenSunMatrix` -/

section MatrixDecompositions

lemma phiPlus_0_0_np1_eq (p n : ℕ) [Fact p.Prime] (x y z w : ℚ) :
    PhiPlus p 0 0 (n + 1) x y z w =
      Hp ℚ p n + twoCols (oneVec ℚ n) (uVec ℚ p n) * coeffMat x y z w *
        (twoCols (oneVec ℚ n) (uVec ℚ p n))ᵀ := by
  ext j k
  rw [rank2Perturb_apply]
  simp only [PhiPlus, Hp, oneVec, uVec, of_apply, zero_add, add_zero, chiK_mul]
  ring

lemma phiPlus_0_0_n_eq (p n : ℕ) [Fact p.Prime] (x y z w : ℚ) :
    PhiPlus p 0 0 n x y z w =
      (Hp ℚ p n + twoCols (oneVec ℚ n) (uVec ℚ p n) * coeffMat x y z w *
        (twoCols (oneVec ℚ n) (uVec ℚ p n))ᵀ).submatrix
          (Fin.last n).succAbove (Fin.last n).succAbove := by
  ext j k
  simp only [submatrix_apply,
    Fin.succAbove_of_castSucc_lt (Fin.last n) _ (Fin.castSucc_lt_last _)]
  rw [rank2Perturb_apply]
  simp only [PhiPlus, Hp, oneVec, uVec, of_apply, Fin.val_castSucc, zero_add, add_zero, chiK_mul]
  ring

lemma phiPlus_0_1_n_eq (p n : ℕ) [Fact p.Prime] (x y z w : ℚ) :
    PhiPlus p 0 1 n x y z w =
      (Hp ℚ p n + twoCols (oneVec ℚ n) (uVec ℚ p n) * coeffMat x y z w *
        (twoCols (oneVec ℚ n) (uVec ℚ p n))ᵀ).submatrix
          (0 : Fin (n + 1)).succAbove (0 : Fin (n + 1)).succAbove := by
  ext j k
  simp only [submatrix_apply, Fin.succAbove_of_le_castSucc 0 _ (Fin.zero_le _)]
  rw [rank2Perturb_apply]
  simp only [PhiPlus, Hp, oneVec, uVec, of_apply, Fin.val_succ, add_zero, chiK_mul]
  push_cast
  ring_nf

lemma phiPlus_0_1_nm1_entry (p n : ℕ) [Fact p.Prime] (hn : 1 ≤ n) (x y z w : ℚ)
    (s t : Fin (n - 1)) :
    PhiPlus p 0 1 (n - 1) x y z w s t =
      (Hp ℚ p n + twoCols (oneVec ℚ n) (uVec ℚ p n) * coeffMat x y z w *
        (twoCols (oneVec ℚ n) (uVec ℚ p n))ᵀ) ⟨s.val + 1, by omega⟩ ⟨t.val + 1, by omega⟩ := by
  rw [rank2Perturb_apply]
  simp only [PhiPlus, Hp, oneVec, uVec, of_apply, add_zero, chiK_mul]
  push_cast
  ring_nf

lemma phiPlus_m1_1_np1_rev_eq {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (x y z w : ℚ) :
    (PhiPlus p (-1) 1 (n + 1) x y z w).submatrix (revEquiv (n + 1)) (revEquiv (n + 1)) =
      HpSigned p n + twoCols (oneVec ℚ n) (uEn p n) * coeffMat x y z w *
        (twoCols (oneVec ℚ n) (uEn p n))ᵀ := by
  ext s t
  rw [rank2Perturb_apply]
  simp only [submatrix_apply, PhiPlus, HpSigned, Hp, oneVec, uEn, of_apply,
    Matrix.smul_apply, smul_eq_mul, chiK_mul]
  have hs : (1 : ℤ) + ((revEquiv (n + 1) s : ℕ) : ℤ) = (n : ℤ) + 1 - (s : ℤ) := by
    simp; omega
  have ht : (1 : ℤ) + ((revEquiv (n + 1) t : ℕ) : ℤ) = (n : ℤ) + 1 - (t : ℤ) := by
    simp; omega
  have hst : ((1 : ℤ) + ((revEquiv (n + 1) s : ℕ) : ℤ)) +
      ((1 : ℤ) + ((revEquiv (n + 1) t : ℕ) : ℤ)) + (-1) =
      (p : ℤ) - ((s : ℤ) + (t : ℤ)) := by
    rw [hs, ht]; omega
  rw [hst, hs, ht, chiK_p_sub_eq_signed hpn]
  ring

lemma phiPlus_m1_1_n_rev_eq {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (x y z w : ℚ) :
    (PhiPlus p (-1) 1 n x y z w).submatrix (revEquiv n) (revEquiv n) =
      (HpSigned p n + twoCols (oneVec ℚ n) (uEn p n) * coeffMat x y z w *
        (twoCols (oneVec ℚ n) (uEn p n))ᵀ).submatrix
          (0 : Fin (n + 1)).succAbove (0 : Fin (n + 1)).succAbove := by
  ext s t
  simp only [submatrix_apply, Fin.succAbove_of_le_castSucc 0 _ (Fin.zero_le _)]
  rw [rank2Perturb_apply]
  simp only [PhiPlus, HpSigned, Hp, oneVec, uEn, of_apply, Fin.val_succ,
    Matrix.smul_apply, smul_eq_mul, chiK_mul]
  have hs : (1 : ℤ) + ((revEquiv n s : ℕ) : ℤ) = (n : ℤ) + 1 - ((s.val + 1 : ℕ) : ℤ) := by
    simp; omega
  have ht : (1 : ℤ) + ((revEquiv n t : ℕ) : ℤ) = (n : ℤ) + 1 - ((t.val + 1 : ℕ) : ℤ) := by
    simp; omega
  have hst : ((1 : ℤ) + ((revEquiv n s : ℕ) : ℤ)) +
      ((1 : ℤ) + ((revEquiv n t : ℕ) : ℤ)) + (-1) =
      (p : ℤ) - (((s.val + 1 : ℕ) : ℤ) + ((t.val + 1 : ℕ) : ℤ)) := by
    rw [hs, ht]; omega
  rw [hst, hs, ht, chiK_p_sub_eq_signed hpn]
  ring

lemma phiPlus_m1_1_nm1_rev_entry {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 2 ≤ n)
    (x y z w : ℚ) (s t : Fin (n - 1)) :
    ((PhiPlus p (-1) 1 (n - 1) x y z w).submatrix (revEquiv (n - 1)) (revEquiv (n - 1))) s t =
      (HpSigned p n + twoCols (oneVec ℚ n) (uEn p n) * coeffMat x y z w *
        (twoCols (oneVec ℚ n) (uEn p n))ᵀ) ⟨s.val + 2, by omega⟩ ⟨t.val + 2, by omega⟩ := by
  rw [rank2Perturb_apply]
  simp only [submatrix_apply, PhiPlus, HpSigned, Hp, oneVec, uEn, of_apply,
    Matrix.smul_apply, smul_eq_mul, chiK_mul]
  have hs : (1 : ℤ) + ((revEquiv (n - 1) s : ℕ) : ℤ) =
      (n : ℤ) + 1 - ((s.val + 2 : ℕ) : ℤ) := by
    simp; omega
  have ht : (1 : ℤ) + ((revEquiv (n - 1) t : ℕ) : ℤ) =
      (n : ℤ) + 1 - ((t.val + 2 : ℕ) : ℤ) := by
    simp; omega
  have hst : ((1 : ℤ) + ((revEquiv (n - 1) s : ℕ) : ℤ)) +
      ((1 : ℤ) + ((revEquiv (n - 1) t : ℕ) : ℤ)) + (-1) =
      (p : ℤ) - (((s.val + 2 : ℕ) : ℤ) + ((t.val + 2 : ℕ) : ℤ)) := by
    rw [hs, ht]; omega
  rw [hst, hs, ht, chiK_p_sub_eq_signed hpn]
  ring

lemma phiPlus_m1_0_np1_eq (p n : ℕ) [Fact p.Prime] (x y z w : ℚ) :
    PhiPlus p (-1) 0 (n + 1) x y z w =
      HpM1 ℚ p n + twoCols (oneVec ℚ n) (uVec ℚ p n) * coeffMat x y z w *
        (twoCols (oneVec ℚ n) (uVec ℚ p n))ᵀ := by
  ext j k
  rw [rank2Perturb_apply]
  simp only [PhiPlus, HpM1, oneVec, uVec, of_apply, zero_add, chiK_mul, ← sub_eq_add_neg]
  ring

lemma phiPlus_m1_0_n_eq (p n : ℕ) [Fact p.Prime] (x y z w : ℚ) :
    PhiPlus p (-1) 0 n x y z w =
      (HpM1 ℚ p n + twoCols (oneVec ℚ n) (uVec ℚ p n) * coeffMat x y z w *
        (twoCols (oneVec ℚ n) (uVec ℚ p n))ᵀ).submatrix
          (Fin.last n).succAbove (Fin.last n).succAbove := by
  ext j k
  simp only [submatrix_apply,
    Fin.succAbove_of_castSucc_lt (Fin.last n) _ (Fin.castSucc_lt_last _)]
  rw [rank2Perturb_apply]
  simp only [PhiPlus, HpM1, oneVec, uVec, of_apply, Fin.val_castSucc, zero_add,
    chiK_mul, ← sub_eq_add_neg]
  ring

lemma phiPlus_1_0_np1_rev_eq {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (x y z w : ℚ) :
    (PhiPlus p 1 0 (n + 1) x y z w).submatrix (revEquiv (n + 1)) (revEquiv (n + 1)) =
      HpSigned p n + twoCols (oneVec ℚ n) (revUVec ℚ p n) * coeffMat x y z w *
        (twoCols (oneVec ℚ n) (revUVec ℚ p n))ᵀ := by
  ext s t
  rw [rank2Perturb_apply]
  simp only [submatrix_apply, PhiPlus, HpSigned, Hp, oneVec, revUVec, of_apply,
    zero_add, Matrix.smul_apply, smul_eq_mul, chiK_mul]
  have hs : ((revEquiv (n + 1) s : ℕ) : ℤ) = (n : ℤ) - (s : ℤ) := by simp; omega
  have ht : ((revEquiv (n + 1) t : ℕ) : ℤ) = (n : ℤ) - (t : ℤ) := by simp; omega
  have hst : ((revEquiv (n + 1) s : ℕ) : ℤ) + ((revEquiv (n + 1) t : ℕ) : ℤ) + 1 =
      (p : ℤ) - ((s : ℤ) + (t : ℤ)) := by
    rw [hs, ht]; omega
  rw [hst, hs, ht, chiK_p_sub_eq_signed hpn]
  ring

lemma phiPlus_1_1_n_rev_eq {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (x y z w : ℚ) :
    (PhiPlus p 1 1 n x y z w).submatrix (revEquiv n) (revEquiv n) =
      (HpSigned p n + twoCols (oneVec ℚ n) (revUVec ℚ p n) * coeffMat x y z w *
        (twoCols (oneVec ℚ n) (revUVec ℚ p n))ᵀ).submatrix
          (Fin.last n).succAbove (Fin.last n).succAbove := by
  ext s t
  simp only [submatrix_apply,
    Fin.succAbove_of_castSucc_lt (Fin.last n) _ (Fin.castSucc_lt_last _)]
  rw [rank2Perturb_apply]
  simp only [PhiPlus, HpSigned, Hp, oneVec, revUVec, of_apply, Fin.val_castSucc,
    Matrix.smul_apply, smul_eq_mul, chiK_mul]
  have hs : (1 : ℤ) + ((revEquiv n s : ℕ) : ℤ) = (n : ℤ) - (s : ℤ) := by simp; omega
  have ht : (1 : ℤ) + ((revEquiv n t : ℕ) : ℤ) = (n : ℤ) - (t : ℤ) := by simp; omega
  have hst : ((1 : ℤ) + ((revEquiv n s : ℕ) : ℤ)) +
      ((1 : ℤ) + ((revEquiv n t : ℕ) : ℤ)) + 1 =
      (p : ℤ) - ((s : ℤ) + (t : ℤ)) := by
    rw [hs, ht]; omega
  rw [hst, hs, ht, chiK_p_sub_eq_signed hpn]
  ring

lemma phiMinus_0_0_np1_eq (p n : ℕ) [Fact p.Prime] (x y z w : ℚ) :
    PhiMinus p 0 0 (n + 1) x y z w =
      Ep ℚ p n + twoCols (oneVec ℚ n) (uVec ℚ p n) * coeffMat x y z w *
        (twoCols (oneVec ℚ n) (uVec ℚ p n))ᵀ := by
  ext j k
  rw [rank2Perturb_apply]
  simp only [PhiMinus, Ep, oneVec, uVec, of_apply, zero_add, add_zero, chiK_mul]
  ring

lemma phiMinus_0_0_n_eq (p n : ℕ) [Fact p.Prime] (x y z w : ℚ) :
    PhiMinus p 0 0 n x y z w =
      (Ep ℚ p n + twoCols (oneVec ℚ n) (uVec ℚ p n) * coeffMat x y z w *
        (twoCols (oneVec ℚ n) (uVec ℚ p n))ᵀ).submatrix
          (Fin.last n).succAbove (Fin.last n).succAbove := by
  ext j k
  simp only [submatrix_apply,
    Fin.succAbove_of_castSucc_lt (Fin.last n) _ (Fin.castSucc_lt_last _)]
  rw [rank2Perturb_apply]
  simp only [PhiMinus, Ep, oneVec, uVec, of_apply, Fin.val_castSucc, zero_add, add_zero, chiK_mul]
  ring

lemma phiMinus_0_0_nm1_entry (p n : ℕ) [Fact p.Prime] (hn : 1 ≤ n) (x y z w : ℚ)
    (s t : Fin (n - 1)) :
    PhiMinus p 0 0 (n - 1) x y z w s t =
      (Ep ℚ p n + twoCols (oneVec ℚ n) (uM1 p n) * coeffMat x y z w *
        (twoCols (oneVec ℚ n) (uM1 p n))ᵀ) ⟨s.val + 1, by omega⟩ ⟨t.val + 1, by omega⟩ := by
  rw [rank2Perturb_apply]
  simp only [PhiMinus, Ep, oneVec, uM1, of_apply, zero_add, add_zero, chiK_mul]
  push_cast
  ring_nf

lemma phiMinus_0_1_n_eq (p n : ℕ) [Fact p.Prime] (x y z w : ℚ) :
    PhiMinus p 0 1 n x y z w =
      (Ep ℚ p n + twoCols (oneVec ℚ n) (uVec ℚ p n) * coeffMat x y z w *
        (twoCols (oneVec ℚ n) (uVec ℚ p n))ᵀ).submatrix
          (0 : Fin (n + 1)).succAbove (0 : Fin (n + 1)).succAbove := by
  ext j k
  simp only [submatrix_apply, Fin.succAbove_of_le_castSucc 0 _ (Fin.zero_le _)]
  rw [rank2Perturb_apply]
  simp only [PhiMinus, Ep, oneVec, uVec, of_apply, Fin.val_succ, add_zero, chiK_mul]
  push_cast
  ring_nf

lemma phiMinus_0_1_nm1_entry (p n : ℕ) [Fact p.Prime] (hn : 1 ≤ n) (x y z w : ℚ)
    (s t : Fin (n - 1)) :
    PhiMinus p 0 1 (n - 1) x y z w s t =
      (Ep ℚ p n + twoCols (oneVec ℚ n) (uVec ℚ p n) * coeffMat x y z w *
        (twoCols (oneVec ℚ n) (uVec ℚ p n))ᵀ) ⟨s.val + 1, by omega⟩ ⟨t.val + 1, by omega⟩ := by
  rw [rank2Perturb_apply]
  simp only [PhiMinus, Ep, oneVec, uVec, of_apply, add_zero, chiK_mul]
  push_cast
  ring_nf

lemma phiMinus_1_0_n_eq (p n : ℕ) [Fact p.Prime] (x y z w : ℚ) :
    PhiMinus p 1 0 n x y z w =
      (Ep ℚ p n + twoCols (oneVec ℚ n) (uM1 p n) * coeffMat x y z w *
        (twoCols (oneVec ℚ n) (uVec ℚ p n))ᵀ).submatrix
          (0 : Fin (n + 1)).succAbove (Fin.last n).succAbove := by
  ext j k
  simp only [submatrix_apply, Fin.succAbove_of_le_castSucc 0 _ (Fin.zero_le _),
    Fin.succAbove_of_castSucc_lt (Fin.last n) _ (Fin.castSucc_lt_last _)]
  rw [rank2Perturb_apply]
  simp only [PhiMinus, Ep, oneVec, uM1, uVec, of_apply, Fin.val_succ, Fin.val_castSucc,
    zero_add, chiK_mul]
  push_cast
  ring_nf

lemma phiMinus_1_1_n_eq (p n : ℕ) [Fact p.Prime] (x y z w : ℚ) :
    PhiMinus p 1 1 n x y z w =
      (Ep ℚ p n + twoCols (oneVec ℚ n) (uVec ℚ p n) * coeffMat x y z w *
        (twoCols (oneVec ℚ n) (uPlusVec ℚ p n))ᵀ).submatrix
          (0 : Fin (n + 1)).succAbove (Fin.last n).succAbove := by
  ext j k
  simp only [submatrix_apply, Fin.succAbove_of_le_castSucc 0 _ (Fin.zero_le _),
    Fin.succAbove_of_castSucc_lt (Fin.last n) _ (Fin.castSucc_lt_last _)]
  rw [rank2Perturb_apply]
  simp only [PhiMinus, Ep, oneVec, uVec, uPlusVec, of_apply, Fin.val_succ, Fin.val_castSucc,
    chiK_mul]
  push_cast
  ring_nf

lemma renSunMatrix_eq_mod1 {p n : ℕ} [Fact p.Prime] (hn1 : 1 ≤ n) (hp1 : p % 4 = 1) (x : ℚ) :
    RenSunMatrix p n x =
      (Ep ℚ p n + twoCols (oneVec ℚ n) 0 * coeffMat x 0 0 0 *
        (twoCols (oneVec ℚ n) 0)ᵀ).submatrix
          (finOne hn1).succAbove (0 : Fin (n + 1)).succAbove := by
  ext i j
  simp only [submatrix_apply, Fin.succAbove_of_le_castSucc 0 j (Fin.zero_le _)]
  rw [rank2Perturb_apply]
  simp only [RenSunMatrix, Ep, oneVec, of_apply, Pi.zero_apply, Fin.val_succ,
    mul_zero, add_zero, mul_one]
  by_cases hi0 : (i : ℕ) = 0
  · have hlt : i.castSucc < finOne hn1 := by
      simp only [Fin.lt_def, Fin.val_castSucc, finOne]; omega
    simp only [hi0, ↓reduceIte]
    rw [Fin.succAbove_of_castSucc_lt (finOne hn1) i hlt]
    simp only [Fin.val_castSucc, hi0, Nat.cast_zero, zero_sub]
    push_cast
    rw [chiK_neg_mod1 ℚ p hp1]
    ring
  · have hle : finOne hn1 ≤ i.castSucc := by
      simp only [Fin.le_iff_val_le_val, finOne, Fin.val_castSucc]; omega
    simp only [hi0, ↓reduceIte]
    rw [Fin.succAbove_of_le_castSucc (finOne hn1) i hle]
    simp only [Fin.val_succ]
    push_cast
    ring_nf

lemma renSunMatrix_det_eq_mod3 {p n : ℕ} [Fact p.Prime] (hn1 : 1 ≤ n) (hp3 : p % 4 = 3) (x : ℚ) :
    let tildeOne : Fin (n + 1) → ℚ := oneVec ℚ n - (2 : ℚ) • Pi.single 0 1
    (RenSunMatrix p n x).det =
      -((Ep ℚ p n + twoCols tildeOne 0 * coeffMat x 0 0 0 *
          (twoCols (oneVec ℚ n) 0)ᵀ).submatrix
            (finOne hn1).succAbove (0 : Fin (n + 1)).succAbove).det := by
  intro tildeOne
  let M' := (Ep ℚ p n + twoCols tildeOne 0 * coeffMat x 0 0 0 *
    (twoCols (oneVec ℚ n) 0)ᵀ).submatrix (finOne hn1).succAbove (0 : Fin (n + 1)).succAbove
  let i0 : Fin n := ⟨0, by omega⟩
  have hupd : M' = (RenSunMatrix p n x).updateRow i0 ((-1 : ℚ) • RenSunMatrix p n x i0) := by
    ext i j
    simp only [M', submatrix_apply, Fin.succAbove_of_le_castSucc 0 j (Fin.zero_le _)]
    rw [rank2Perturb_apply]
    simp only [Ep, oneVec, of_apply, Pi.zero_apply, Fin.val_succ, mul_zero, add_zero]
    by_cases hi0 : i = i0
    · subst hi0
      rw [congrFun Matrix.updateRow_self j]
      have hlt : i0.castSucc < finOne hn1 := by
        simp only [i0, Fin.lt_def, Fin.val_castSucc, finOne]; omega
      rw [Fin.succAbove_of_castSucc_lt (finOne hn1) i0 hlt]
      have hc0 : i0.castSucc = (0 : Fin (n + 1)) := rfl
      rw [hc0]
      simp only [tildeOne, oneVec, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
        RenSunMatrix, i0, of_apply, ↓reduceIte, Fin.val_zero, Nat.cast_zero, zero_sub]
      push_cast
      rw [chiK_neg_mod3 ℚ p hp3]
      ring
    · rw [congrFun (Matrix.updateRow_ne hi0) j]
      have hval : (i : ℕ) ≠ 0 := fun hv => hi0 (Fin.ext hv)
      have hle : finOne hn1 ≤ i.castSucc := by
        simp only [Fin.le_iff_val_le_val, finOne, Fin.val_castSucc]; omega
      rw [Fin.succAbove_of_le_castSucc (finOne hn1) i hle]
      have hne0 : i.succ ≠ (0 : Fin (n + 1)) := Fin.succ_ne_zero i
      simp only [tildeOne, oneVec, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_of_ne hne0,
        smul_eq_mul, mul_zero, sub_zero, RenSunMatrix, of_apply, hval, ↓reduceIte, Fin.val_succ]
      push_cast
      ring_nf
  have hdet : M'.det = (-1 : ℚ) * (RenSunMatrix p n x).det := by
    rw [hupd, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
  change (RenSunMatrix p n x).det = -M'.det
  linarith

end MatrixDecompositions

/-! ## Theorem 1.5: Hankel–Legendre Determinants (Sun's Conjectures 3.1(i), 3.2(i), 3.5(i), 3.6(i)) -/

section Theorem1_5_HankelZero

set_option linter.unusedSimpArgs false in
/-- **Theorem 1.5(i), `p ≡ 1 (mod 4)`** (Sun's Conjecture `3.1(i)`):
`det [Φ_0^+(j, k)]_{0 ≤ j, k ≤ n}`. -/
theorem thm_1_5_i_mod1 {p n : ℕ} [Fact p.Prime] (B : HankelBridgeMod1 p n) (x y z w : ℚ) :
    (PhiPlus p 0 0 (n + 1) x y z w).det =
      chiK ℚ p 2 * (2 : ℚ) ^ n *
        ((p : ℚ) * B.bp * x + B.ap * (w * x - (y + 1) * (z + 1))) := by
  rcases thm_1_2A_mod1 B with ⟨hU, hu, h11, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  have hHsymm : (Hp ℚ p n)⁻¹ᵀ = (Hp ℚ p n)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Hp_transpose]
  have h1u : dotProduct (oneVec ℚ n) ((Hp ℚ p n)⁻¹ *ᵥ uVec ℚ p n) = 1 := by
    rw [hu]; simp [oneVec, dotProduct_single]
  have hu1 : dotProduct (uVec ℚ p n) ((Hp ℚ p n)⁻¹ *ᵥ oneVec ℚ n) = 1 := by
    rw [symm_dot_swap hHsymm, h1u]
  have huu : dotProduct (uVec ℚ p n) ((Hp ℚ p n)⁻¹ *ᵥ uVec ℚ p n) = 0 := by
    rw [hu]; simp [uVec, dotProduct_single]
  rw [phiPlus_0_0_np1_eq, bordered_minor_r0 (Hp ℚ p n) hU, B.hdetHp, h11, h1u, hu1, huu]
  have hap0 : B.ap ≠ 0 := ne_of_gt B.hap
  unfold gram0 gram0Scaled det2
  field_simp [hap0]
  ring

/-- **Theorem 1.5(i), `p ≡ 3 (mod 4)`** (Sun's Conjecture `3.1(i)`):
`det [Φ_0^+(j, k)]_{0 ≤ j, k ≤ n}`. -/
theorem thm_1_5_i_mod3 {p n : ℕ} [Fact p.Prime] (B : HankelBridgeMod3 p n) (x y z w : ℚ) :
    (PhiPlus p 0 0 (n + 1) x y z w).det =
      (2 : ℚ) ^ n * ((y + 1) * (z + 1) - w * x) := by
  rcases thm_1_2A_mod3 B with ⟨hU, hu, h11, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  have hHsymm : (Hp ℚ p n)⁻¹ᵀ = (Hp ℚ p n)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Hp_transpose]
  have h1u : dotProduct (oneVec ℚ n) ((Hp ℚ p n)⁻¹ *ᵥ uVec ℚ p n) = 1 := by
    rw [hu]; simp [oneVec, dotProduct_single]
  have hu1 : dotProduct (uVec ℚ p n) ((Hp ℚ p n)⁻¹ *ᵥ oneVec ℚ n) = 1 := by
    rw [symm_dot_swap hHsymm, h1u]
  have huu : dotProduct (uVec ℚ p n) ((Hp ℚ p n)⁻¹ *ᵥ uVec ℚ p n) = 0 := by
    rw [hu]; simp [uVec, dotProduct_single]
  rw [phiPlus_0_0_np1_eq, bordered_minor_r0 (Hp ℚ p n) hU, B.hdetHp, h11, h1u, hu1, huu]
  unfold gram0 gram0Scaled det2
  ring

set_option linter.unusedSimpArgs false in
/-- **Theorem 1.5(ii), `p ≡ 1 (mod 4)`** (Sun's Conjecture `3.2(i)`):
`det [Φ_0^+(j, k)]_{0 ≤ j, k ≤ n - 1}`. -/
theorem thm_1_5_ii_mod1 {p n : ℕ} [Fact p.Prime] (B : HankelBridgeMod1 p n) (x y z w : ℚ) :
    (PhiPlus p 0 0 n x y z w).det =
      chiK ℚ p 2 * (2 : ℚ) ^ (n - 1) *
        (((p : ℚ) * B.bp - 2 * B.ap) * x + (B.ap - 2 * B.bp) * (w * x - (y + 1) * (z + 1))) := by
  have hn1 : 1 ≤ n := by have := B.hn; omega
  have hlast_ne0 : (Fin.last n) ≠ 0 := by
    intro h; have : n = 0 := congrArg Fin.val h; omega
  rcases thm_1_2A_mod1 B with
    ⟨hU, hu, h11, _, _, h1n, _, _, _, _, _, _, _, _, hnn, _, _, _, _, _⟩
  have hHsymm : (Hp ℚ p n)⁻¹ᵀ = (Hp ℚ p n)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Hp_transpose]
  have h1u : dotProduct (oneVec ℚ n) ((Hp ℚ p n)⁻¹ *ᵥ uVec ℚ p n) = 1 := by
    rw [hu]; simp [oneVec, dotProduct_single]
  have hu1 : dotProduct (uVec ℚ p n) ((Hp ℚ p n)⁻¹ *ᵥ oneVec ℚ n) = 1 := by
    rw [symm_dot_swap hHsymm, h1u]
  have huu : dotProduct (uVec ℚ p n) ((Hp ℚ p n)⁻¹ *ᵥ uVec ℚ p n) = 0 := by
    rw [hu]; simp [uVec, dotProduct_single]
  have hun : ((Hp ℚ p n)⁻¹ *ᵥ uVec ℚ p n) (Fin.last n) = 0 := by
    rw [hu, Pi.single_eq_of_ne hlast_ne0]
  rw [phiPlus_0_0_n_eq, bordered_minor_r1 (Hp ℚ p n) hU, neg_one_pow_add_self, one_mul,
    B.hdetHp, pow2_eq_two_mul hn1, symm_dot_col hHsymm, symm_dot_col hHsymm,
    h11, h1u, hu1, huu, h1n, hun, hnn]
  have hap0 : B.ap ≠ 0 := ne_of_gt B.hap
  rcases pell_pows B.hpell with ⟨ha2, ha3, ha4, ha5, ha6⟩
  unfold gram1 gram1Scaled det3 det2
  field_simp [hap0]
  ring_nf
  simp (config := { failIfUnchanged := false }) only [ha6, ha5, ha4, ha3, ha2]
  ring

set_option linter.unusedSimpArgs false in
/-- **Theorem 1.5(ii), `p ≡ 3 (mod 4)`** (Sun's Conjecture `3.2(i)`):
`det [Φ_0^+(j, k)]_{0 ≤ j, k ≤ n - 1}`. -/
theorem thm_1_5_ii_mod3 {p n : ℕ} [Fact p.Prime] (B : HankelBridgeMod3 p n) (x y z w : ℚ) :
    (PhiPlus p 0 0 n x y z w).det =
      (2 : ℚ) ^ (n - 1) * ((w * x - (y + 1) * (z + 1)) - 2 * x) := by
  have hn1 : 1 ≤ n := by have := B.hn; omega
  have hlast_ne0 : (Fin.last n) ≠ 0 := by
    intro h; have : n = 0 := congrArg Fin.val h; omega
  rcases thm_1_2A_mod3 B with
    ⟨hU, hu, h11, _, _, h1n, _, _, _, _, _, _, _, _, hnn, _, _, _, _, _⟩
  have hHsymm : (Hp ℚ p n)⁻¹ᵀ = (Hp ℚ p n)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Hp_transpose]
  have h1u : dotProduct (oneVec ℚ n) ((Hp ℚ p n)⁻¹ *ᵥ uVec ℚ p n) = 1 := by
    rw [hu]; simp [oneVec, dotProduct_single]
  have hu1 : dotProduct (uVec ℚ p n) ((Hp ℚ p n)⁻¹ *ᵥ oneVec ℚ n) = 1 := by
    rw [symm_dot_swap hHsymm, h1u]
  have huu : dotProduct (uVec ℚ p n) ((Hp ℚ p n)⁻¹ *ᵥ uVec ℚ p n) = 0 := by
    rw [hu]; simp [uVec, dotProduct_single]
  have hun : ((Hp ℚ p n)⁻¹ *ᵥ uVec ℚ p n) (Fin.last n) = 0 := by
    rw [hu, Pi.single_eq_of_ne hlast_ne0]
  rw [phiPlus_0_0_n_eq, bordered_minor_r1 (Hp ℚ p n) hU, neg_one_pow_add_self, one_mul,
    B.hdetHp, pow2_eq_two_mul hn1, symm_dot_col hHsymm, symm_dot_col hHsymm,
    h11, h1u, hu1, huu, h1n, hun, hnn]
  rcases sq_one_pows B.hetap_sq with ⟨he2, he3, he4⟩
  unfold gram1 gram1Scaled det3 det2
  ring_nf
  simp (config := { failIfUnchanged := false }) only [he4, he3, he2]
  ring

set_option linter.unusedSimpArgs false in
/-- **Theorem 1.5(iii), `p ≡ 1 (mod 4)`** (Sun's Conjecture `3.5(i)`):
`det [Φ_0^+(j, k)]_{1 ≤ j, k ≤ n}`. -/
theorem thm_1_5_iii_mod1 {p n : ℕ} [Fact p.Prime] (B : HankelBridgeMod1 p n) (x y z w : ℚ) :
    (PhiPlus p 0 1 n x y z w).det =
      chiK ℚ p 2 * (2 : ℚ) ^ n *
        (B.ap * (w - x) + B.bp + (B.bp - 1) * (y + z) -
          (((p : ℚ) + 1) * B.bp - 2) * (w * x - y * z)) := by
  rcases thm_1_2A_mod1 B with
    ⟨hU, hu, h11, h10, _, _, h00, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  have hHsymm : (Hp ℚ p n)⁻¹ᵀ = (Hp ℚ p n)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Hp_transpose]
  have h1u : dotProduct (oneVec ℚ n) ((Hp ℚ p n)⁻¹ *ᵥ uVec ℚ p n) = 1 := by
    rw [hu]; simp [oneVec, dotProduct_single]
  have hu1 : dotProduct (uVec ℚ p n) ((Hp ℚ p n)⁻¹ *ᵥ oneVec ℚ n) = 1 := by
    rw [symm_dot_swap hHsymm, h1u]
  have huu : dotProduct (uVec ℚ p n) ((Hp ℚ p n)⁻¹ *ᵥ uVec ℚ p n) = 0 := by
    rw [hu]; simp [uVec, dotProduct_single]
  have hu0 : ((Hp ℚ p n)⁻¹ *ᵥ uVec ℚ p n) 0 = 1 := by
    rw [hu, Pi.single_eq_same]
  rw [phiPlus_0_1_n_eq, bordered_minor_r1 (Hp ℚ p n) hU, neg_one_pow_add_self, one_mul,
    B.hdetHp, symm_dot_col hHsymm, symm_dot_col hHsymm,
    h11, h1u, hu1, huu, h10, hu0, h00]
  have hap0 : B.ap ≠ 0 := ne_of_gt B.hap
  rcases pell_pows B.hpell with ⟨ha2, ha3, ha4, ha5, ha6⟩
  unfold gram1 gram1Scaled det3 det2
  field_simp [hap0]
  ring_nf
  simp (config := { failIfUnchanged := false }) only [ha6, ha5, ha4, ha3, ha2]
  ring

set_option linter.unusedSimpArgs false in
/-- **Theorem 1.5(iii), `p ≡ 3 (mod 4)`** (Sun's Conjecture `3.5(i)`):
`det [Φ_0^+(j, k)]_{1 ≤ j, k ≤ n}`. -/
theorem thm_1_5_iii_mod3 {p n : ℕ} [Fact p.Prime] (B : HankelBridgeMod3 p n) (x y z w : ℚ) :
    (PhiPlus p 0 1 n x y z w).det =
      -(2 : ℚ) ^ n * (w + x + B.etap * (y + z + 2 * y * z - 2 * w * x)) := by
  rcases thm_1_2A_mod3 B with
    ⟨hU, hu, h11, h10, _, _, h00, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  have hHsymm : (Hp ℚ p n)⁻¹ᵀ = (Hp ℚ p n)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Hp_transpose]
  have h1u : dotProduct (oneVec ℚ n) ((Hp ℚ p n)⁻¹ *ᵥ uVec ℚ p n) = 1 := by
    rw [hu]; simp [oneVec, dotProduct_single]
  have hu1 : dotProduct (uVec ℚ p n) ((Hp ℚ p n)⁻¹ *ᵥ oneVec ℚ n) = 1 := by
    rw [symm_dot_swap hHsymm, h1u]
  have huu : dotProduct (uVec ℚ p n) ((Hp ℚ p n)⁻¹ *ᵥ uVec ℚ p n) = 0 := by
    rw [hu]; simp [uVec, dotProduct_single]
  have hu0 : ((Hp ℚ p n)⁻¹ *ᵥ uVec ℚ p n) 0 = 1 := by
    rw [hu, Pi.single_eq_same]
  rw [phiPlus_0_1_n_eq, bordered_minor_r1 (Hp ℚ p n) hU, neg_one_pow_add_self, one_mul,
    B.hdetHp, symm_dot_col hHsymm, symm_dot_col hHsymm,
    h11, h1u, hu1, huu, h10, hu0, h00]
  rcases sq_one_pows B.hetap_sq with ⟨he2, he3, he4⟩
  unfold gram1 gram1Scaled det3 det2
  ring_nf
  simp (config := { failIfUnchanged := false }) only [he4, he3, he2]
  ring

set_option linter.unusedSimpArgs false in
/-- **Theorem 1.5(iv), `p ≡ 1 (mod 4)`** (Sun's Conjecture `3.6(i)`):
`det [Φ_0^+(j, k)]_{1 ≤ j, k ≤ n - 1}`. -/
theorem thm_1_5_iv_mod1 {p n : ℕ} [Fact p.Prime] (B : HankelBridgeMod1 p n) (x y z w : ℚ) :
    (PhiPlus p 0 1 (n - 1) x y z w).det =
      chiK ℚ p 2 * (2 : ℚ) ^ (n - 1) *
        (B.bp - B.ap * x + (B.ap - 2 * B.bp) * w + (B.bp - 1) * (y + z) +
          (((p : ℚ) + 1) * B.bp - 2 * (B.ap + 1)) * (y * z - w * x)) := by
  have hn1 : 1 ≤ n := by have := B.hn; omega
  have hlast_ne0 : (Fin.last n) ≠ 0 := by
    intro h; have : n = 0 := congrArg Fin.val h; omega
  rcases thm_1_2A_mod1 B with
    ⟨hU, hu, h11, h10, _, h1n, h00, _, _, h0n, hn0, _, _, _, hnn, _, _, _, _, _⟩
  have hHsymm : (Hp ℚ p n)⁻¹ᵀ = (Hp ℚ p n)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Hp_transpose]
  have h1u : dotProduct (oneVec ℚ n) ((Hp ℚ p n)⁻¹ *ᵥ uVec ℚ p n) = 1 := by
    rw [hu]; simp [oneVec, dotProduct_single]
  have hu1 : dotProduct (uVec ℚ p n) ((Hp ℚ p n)⁻¹ *ᵥ oneVec ℚ n) = 1 := by
    rw [symm_dot_swap hHsymm, h1u]
  have huu : dotProduct (uVec ℚ p n) ((Hp ℚ p n)⁻¹ *ᵥ uVec ℚ p n) = 0 := by
    rw [hu]; simp [uVec, dotProduct_single]
  have hu0 : ((Hp ℚ p n)⁻¹ *ᵥ uVec ℚ p n) 0 = 1 := by rw [hu, Pi.single_eq_same]
  have hun : ((Hp ℚ p n)⁻¹ *ᵥ uVec ℚ p n) (Fin.last n) = 0 := by
    rw [hu, Pi.single_eq_of_ne hlast_ne0]
  rw [bordered_minor_r2_zero_last hn1 (Hp ℚ p n) hU _ _ _ _ x y z w _
      (phiPlus_0_1_nm1_entry p n hn1 x y z w),
    B.hdetHp, pow2_eq_two_mul hn1,
    symm_dot_col hHsymm, symm_dot_col hHsymm, symm_dot_col hHsymm, symm_dot_col hHsymm,
    h11, h1u, hu1, huu, h10, h1n, hu0, hun, h00, h0n, hn0, hnn]
  have hap0 : B.ap ≠ 0 := ne_of_gt B.hap
  rcases pell_pows B.hpell with ⟨ha2, ha3, ha4, ha5, ha6⟩
  unfold gram2 gram2Scaled det4 det3 det2
  field_simp [hap0]
  ring_nf
  simp (config := { failIfUnchanged := false }) only [ha6, ha5, ha4, ha3, ha2]
  ring

set_option linter.unusedSimpArgs false in
/-- **Theorem 1.5(iv), `p ≡ 3 (mod 4)`** (Sun's Conjecture `3.6(i)`):
`det [Φ_0^+(j, k)]_{1 ≤ j, k ≤ n - 1}`. -/
theorem thm_1_5_iv_mod3 {p n : ℕ} [Fact p.Prime] (B : HankelBridgeMod3 p n) (x y z w : ℚ) :
    (PhiPlus p 0 1 (n - 1) x y z w).det =
      (2 : ℚ) ^ (n - 1) *
        (w + x + 2 * (w * x - y * z) + B.etap * (y + z + 2 * y * z - 2 * w * x)) := by
  have hn1 : 1 ≤ n := by have := B.hn; omega
  have hlast_ne0 : (Fin.last n) ≠ 0 := by
    intro h; have : n = 0 := congrArg Fin.val h; omega
  rcases thm_1_2A_mod3 B with
    ⟨hU, hu, h11, h10, _, h1n, h00, _, _, h0n, hn0, _, _, _, hnn, _, _, _, _, _⟩
  have hHsymm : (Hp ℚ p n)⁻¹ᵀ = (Hp ℚ p n)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Hp_transpose]
  have h1u : dotProduct (oneVec ℚ n) ((Hp ℚ p n)⁻¹ *ᵥ uVec ℚ p n) = 1 := by
    rw [hu]; simp [oneVec, dotProduct_single]
  have hu1 : dotProduct (uVec ℚ p n) ((Hp ℚ p n)⁻¹ *ᵥ oneVec ℚ n) = 1 := by
    rw [symm_dot_swap hHsymm, h1u]
  have huu : dotProduct (uVec ℚ p n) ((Hp ℚ p n)⁻¹ *ᵥ uVec ℚ p n) = 0 := by
    rw [hu]; simp [uVec, dotProduct_single]
  have hu0 : ((Hp ℚ p n)⁻¹ *ᵥ uVec ℚ p n) 0 = 1 := by rw [hu, Pi.single_eq_same]
  have hun : ((Hp ℚ p n)⁻¹ *ᵥ uVec ℚ p n) (Fin.last n) = 0 := by
    rw [hu, Pi.single_eq_of_ne hlast_ne0]
  rw [bordered_minor_r2_zero_last hn1 (Hp ℚ p n) hU _ _ _ _ x y z w _
      (phiPlus_0_1_nm1_entry p n hn1 x y z w),
    B.hdetHp, pow2_eq_two_mul hn1,
    symm_dot_col hHsymm, symm_dot_col hHsymm, symm_dot_col hHsymm, symm_dot_col hHsymm,
    h11, h1u, hu1, huu, h10, h1n, hu0, hun, h00, h0n, hn0, hnn]
  rcases sq_one_pows B.hetap_sq with ⟨he2, he3, he4⟩
  unfold gram2 gram2Scaled det4 det3 det2
  ring_nf
  simp (config := { failIfUnchanged := false }) only [he4, he3, he2]
  ring

end Theorem1_5_HankelZero

/-! ## Theorem 1.6: Shifted Hankel `χ(j + k - 1)` Family (Conjectures 4.1–4.4 + New Theorem) -/

section Theorem1_6_ShiftedHankelMinusOne

set_option linter.unusedSimpArgs false in
/-- **Theorem 1.6(i), `p ≡ 1 (mod 4)`** (Sun's Conjecture `4.1(i)`):
`det [Φ_{-1}^+(j, k)]_{1 ≤ j, k ≤ n}`. -/
theorem thm_1_6_i_mod1 {p n : ℕ} [Fact p.Prime] (B : HankelBridgeMod1 p n) (x y z w : ℚ) :
    (PhiPlus p (-1) 1 n x y z w).det =
      chiK ℚ p 2 * (2 : ℚ) ^ n *
        ((y * z - (w + 1) * x) * B.ap + (w * (1 - x) + (y + 1) * (z + 1)) * B.bp) := by
  have h0_ne_last : (0 : Fin (n + 1)) ≠ Fin.last n := by
    intro h; have := B.hn; have : 0 = n := congrArg Fin.val h; omega
  rcases thm_1_2A_mod1 B with
    ⟨hU, _, h11, h10, _, _, h00, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  have hHS_eq := HpSigned_eq_mod1 B.hpn B.hp_mod
  have hU_S : IsUnit (HpSigned p n).det := by rwa [hHS_eq]
  have huEn := HpSigned_inv_mulVec_uEn B.hpn hU_S
  rw [hHS_eq] at huEn
  have hHsymm : (Hp ℚ p n)⁻¹ᵀ = (Hp ℚ p n)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Hp_transpose]
  have h1u : dotProduct (oneVec ℚ n) ((Hp ℚ p n)⁻¹ *ᵥ uEn p n) = 1 := by
    rw [huEn]; simp [oneVec, dotProduct_single]
  have hu1 : dotProduct (uEn p n) ((Hp ℚ p n)⁻¹ *ᵥ oneVec ℚ n) = 1 := by
    rw [symm_dot_swap hHsymm, h1u]
  have huu : dotProduct (uEn p n) ((Hp ℚ p n)⁻¹ *ᵥ uEn p n) = 1 := by
    rw [huEn]; simp [dotProduct_single]
  have hu0 : ((Hp ℚ p n)⁻¹ *ᵥ uEn p n) 0 = 0 := by
    rw [huEn, Pi.single_eq_of_ne h0_ne_last]
  rw [← det_submatrix_revEquiv (PhiPlus p (-1) 1 n x y z w),
    phiPlus_m1_1_n_rev_eq B.hpn, hHS_eq,
    bordered_minor_r1 (Hp ℚ p n) hU, neg_one_pow_add_self, one_mul, B.hdetHp,
    symm_dot_col hHsymm, symm_dot_col hHsymm,
    h11, h1u, hu1, huu, h10, hu0, h00]
  have hap0 : B.ap ≠ 0 := ne_of_gt B.hap
  rcases pell_pows B.hpell with ⟨ha2, ha3, ha4, ha5, ha6⟩
  unfold gram1 gram1Scaled det3 det2
  field_simp [hap0]
  ring_nf
  simp (config := { failIfUnchanged := false }) only [ha6, ha5, ha4, ha3, ha2]
  ring

set_option linter.unusedSimpArgs false in
/-- **Theorem 1.6(i), `p ≡ 3 (mod 4)`** (Sun's Conjecture `4.1(i)`):
`det [Φ_{-1}^+(j, k)]_{1 ≤ j, k ≤ n}`. -/
theorem thm_1_6_i_mod3 {p n : ℕ} [Fact p.Prime] (B : HankelBridgeMod3 p n) (x y z w : ℚ) :
    (PhiPlus p (-1) 1 n x y z w).det =
      (2 : ℚ) ^ n * (y * z - (w + 1) * x) := by
  have h0_ne_last : (0 : Fin (n + 1)) ≠ Fin.last n := by
    intro h; have := B.hn; have : 0 = n := congrArg Fin.val h; omega
  rcases thm_1_2A_mod3 B with
    ⟨hU, _, h11, h10, _, _, h00, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  have hHS_eq := HpSigned_eq_mod3 B.hpn B.hp_mod
  have hdet_S : (-Hp ℚ p n).det = (Hp ℚ p n).det := det_neg_Hp_mod3 B.hpn B.hp_mod
  have hU_neg : IsUnit (-Hp ℚ p n).det := by rwa [hdet_S]
  have hU_S : IsUnit (HpSigned p n).det := by rwa [hHS_eq]
  have huEn := HpSigned_inv_mulVec_uEn B.hpn hU_S
  rw [hHS_eq] at huEn
  have hSsymm : (-Hp ℚ p n)⁻¹ᵀ = (-Hp ℚ p n)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_neg, Hp_transpose]
  have hinv_neg := inv_neg_of_isUnit (Hp ℚ p n) hU hU_neg
  have h11_S : dotProduct (oneVec ℚ n) ((-Hp ℚ p n)⁻¹ *ᵥ oneVec ℚ n) = 0 := by
    rw [hinv_neg, Matrix.neg_mulVec, dotProduct_neg, h11, neg_zero]
  have h10_S : ((-Hp ℚ p n)⁻¹ *ᵥ oneVec ℚ n) 0 = -B.etap := by
    rw [hinv_neg, Matrix.neg_mulVec, Pi.neg_apply, h10]
  have h00_S : (-Hp ℚ p n)⁻¹ 0 0 = 0 := by
    rw [hinv_neg, Matrix.neg_apply, h00, neg_zero]
  have h1u : dotProduct (oneVec ℚ n) ((-Hp ℚ p n)⁻¹ *ᵥ uEn p n) = 1 := by
    rw [huEn]; simp [oneVec, dotProduct_single]
  have hu1 : dotProduct (uEn p n) ((-Hp ℚ p n)⁻¹ *ᵥ oneVec ℚ n) = 1 := by
    rw [symm_dot_swap hSsymm, h1u]
  have huu : dotProduct (uEn p n) ((-Hp ℚ p n)⁻¹ *ᵥ uEn p n) = 1 := by
    rw [huEn]; simp [dotProduct_single]
  have hu0 : ((-Hp ℚ p n)⁻¹ *ᵥ uEn p n) 0 = 0 := by
    rw [huEn, Pi.single_eq_of_ne h0_ne_last]
  rw [← det_submatrix_revEquiv (PhiPlus p (-1) 1 n x y z w),
    phiPlus_m1_1_n_rev_eq B.hpn, hHS_eq,
    bordered_minor_r1 (-Hp ℚ p n) hU_neg, neg_one_pow_add_self, one_mul, hdet_S, B.hdetHp,
    symm_dot_col hSsymm, symm_dot_col hSsymm,
    h11_S, h1u, hu1, huu, h10_S, hu0, h00_S]
  rcases sq_one_pows B.hetap_sq with ⟨he2, he3, he4⟩
  unfold gram1 gram1Scaled det3 det2
  ring_nf
  simp (config := { failIfUnchanged := false }) only [he4, he3, he2]
  ring

set_option linter.unusedSimpArgs false in
/-- **Theorem 1.6(ii), `p ≡ 1 (mod 4)`** (Sun's Conjecture `4.1(ii)`):
`det [Φ_{-1}^+(j, k)]_{1 ≤ j, k ≤ n + 1}`. -/
theorem thm_1_6_ii_mod1 {p n : ℕ} [Fact p.Prime] (B : HankelBridgeMod1 p n) (x y z w : ℚ) :
    (PhiPlus p (-1) 1 (n + 1) x y z w).det =
      chiK ℚ p 2 * (2 : ℚ) ^ n *
        ((p : ℚ) * B.bp * ((w + 1) * x - y * z) + B.ap * (w * (x - 1) - (y + 1) * (z + 1))) := by
  rcases thm_1_2A_mod1 B with
    ⟨hU, _, h11, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  have hHS_eq := HpSigned_eq_mod1 B.hpn B.hp_mod
  have hU_S : IsUnit (HpSigned p n).det := by rwa [hHS_eq]
  have huEn := HpSigned_inv_mulVec_uEn B.hpn hU_S
  rw [hHS_eq] at huEn
  have hHsymm : (Hp ℚ p n)⁻¹ᵀ = (Hp ℚ p n)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Hp_transpose]
  have h1u : dotProduct (oneVec ℚ n) ((Hp ℚ p n)⁻¹ *ᵥ uEn p n) = 1 := by
    rw [huEn]; simp [oneVec, dotProduct_single]
  have hu1 : dotProduct (uEn p n) ((Hp ℚ p n)⁻¹ *ᵥ oneVec ℚ n) = 1 := by
    rw [symm_dot_swap hHsymm, h1u]
  have huu : dotProduct (uEn p n) ((Hp ℚ p n)⁻¹ *ᵥ uEn p n) = 1 := by
    rw [huEn]; simp [dotProduct_single]
  rw [← det_submatrix_revEquiv (PhiPlus p (-1) 1 (n + 1) x y z w),
    phiPlus_m1_1_np1_rev_eq B.hpn, hHS_eq,
    bordered_minor_r0 (Hp ℚ p n) hU, B.hdetHp, h11, h1u, hu1, huu]
  have hap0 : B.ap ≠ 0 := ne_of_gt B.hap
  unfold gram0 gram0Scaled det2
  field_simp [hap0]
  ring

/-- **Theorem 1.6(ii), `p ≡ 3 (mod 4)`** (Sun's Conjecture `4.1(ii)`):
`det [Φ_{-1}^+(j, k)]_{1 ≤ j, k ≤ n + 1}`. -/
theorem thm_1_6_ii_mod3 {p n : ℕ} [Fact p.Prime] (B : HankelBridgeMod3 p n) (x y z w : ℚ) :
    (PhiPlus p (-1) 1 (n + 1) x y z w).det =
      (2 : ℚ) ^ n * (w * (1 - x) + (y + 1) * (z + 1)) := by
  rcases thm_1_2A_mod3 B with
    ⟨hU, _, h11, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  have hHS_eq := HpSigned_eq_mod3 B.hpn B.hp_mod
  have hdet_S : (-Hp ℚ p n).det = (Hp ℚ p n).det := det_neg_Hp_mod3 B.hpn B.hp_mod
  have hU_neg : IsUnit (-Hp ℚ p n).det := by rwa [hdet_S]
  have hU_S : IsUnit (HpSigned p n).det := by rwa [hHS_eq]
  have huEn := HpSigned_inv_mulVec_uEn B.hpn hU_S
  rw [hHS_eq] at huEn
  have hSsymm : (-Hp ℚ p n)⁻¹ᵀ = (-Hp ℚ p n)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_neg, Hp_transpose]
  have hinv_neg := inv_neg_of_isUnit (Hp ℚ p n) hU hU_neg
  have h11_S : dotProduct (oneVec ℚ n) ((-Hp ℚ p n)⁻¹ *ᵥ oneVec ℚ n) = 0 := by
    rw [hinv_neg, Matrix.neg_mulVec, dotProduct_neg, h11, neg_zero]
  have h1u : dotProduct (oneVec ℚ n) ((-Hp ℚ p n)⁻¹ *ᵥ uEn p n) = 1 := by
    rw [huEn]; simp [oneVec, dotProduct_single]
  have hu1 : dotProduct (uEn p n) ((-Hp ℚ p n)⁻¹ *ᵥ oneVec ℚ n) = 1 := by
    rw [symm_dot_swap hSsymm, h1u]
  have huu : dotProduct (uEn p n) ((-Hp ℚ p n)⁻¹ *ᵥ uEn p n) = 1 := by
    rw [huEn]; simp [dotProduct_single]
  rw [← det_submatrix_revEquiv (PhiPlus p (-1) 1 (n + 1) x y z w),
    phiPlus_m1_1_np1_rev_eq B.hpn, hHS_eq,
    bordered_minor_r0 (-Hp ℚ p n) hU_neg, hdet_S, B.hdetHp, h11_S, h1u, hu1, huu]
  unfold gram0 gram0Scaled det2
  ring

set_option linter.unusedSimpArgs false in
/-- **Theorem 1.6(iii), `p ≡ 1 (mod 4)`** (Sun's Conjecture `4.2`):
`det [Φ_{-1}^+(j, k)]_{1 ≤ j, k ≤ n - 1}`. -/
theorem thm_1_6_iii_mod1 {p n : ℕ} [Fact p.Prime] (B : HankelBridgeMod1 p n) (x y z w : ℚ) :
    (PhiPlus p (-1) 1 (n - 1) x y z w).det =
      chiK ℚ p 2 * (2 : ℚ) ^ (n - 2) *
        (((2 - chiK ℚ p 2) * B.ap - (p : ℚ) * B.bp) * x +
          (B.ap + (chiK ℚ p 2 - 2) * B.bp) * (w + y + z + 1) +
          (((p : ℚ) - 1) * B.bp + (chiK ℚ p 2 - 1) * (B.ap + B.bp)) * (y * z - w * x)) := by
  have hn1 : 1 ≤ n := by have := B.hn; omega
  have h0_ne_last : (0 : Fin (n + 1)) ≠ Fin.last n := by
    intro h; have := B.hn; have : 0 = n := congrArg Fin.val h; omega
  have h1_ne_last : finOne hn1 ≠ Fin.last n := by
    intro h; have := B.hn; have : 1 = n := congrArg Fin.val h; omega
  rcases thm_1_2A_mod1 B with
    ⟨hU, _, h11, h10, h11_row, _, h00, h01, h10_ent, _, _, h11_ent, _, _, _, _, _, _, _, _⟩
  have hHS_eq := HpSigned_eq_mod1 B.hpn B.hp_mod
  have hU_S : IsUnit (HpSigned p n).det := by rwa [hHS_eq]
  have huEn := HpSigned_inv_mulVec_uEn B.hpn hU_S
  rw [hHS_eq] at huEn
  have hHsymm : (Hp ℚ p n)⁻¹ᵀ = (Hp ℚ p n)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Hp_transpose]
  have h1u : dotProduct (oneVec ℚ n) ((Hp ℚ p n)⁻¹ *ᵥ uEn p n) = 1 := by
    rw [huEn]; simp [oneVec, dotProduct_single]
  have hu1 : dotProduct (uEn p n) ((Hp ℚ p n)⁻¹ *ᵥ oneVec ℚ n) = 1 := by
    rw [symm_dot_swap hHsymm, h1u]
  have huu : dotProduct (uEn p n) ((Hp ℚ p n)⁻¹ *ᵥ uEn p n) = 1 := by
    rw [huEn]; simp [dotProduct_single]
  have hu0 : ((Hp ℚ p n)⁻¹ *ᵥ uEn p n) 0 = 0 := by
    rw [huEn, Pi.single_eq_of_ne h0_ne_last]
  have hu_one : ((Hp ℚ p n)⁻¹ *ᵥ uEn p n) (finOne hn1) = 0 := by
    rw [huEn, Pi.single_eq_of_ne h1_ne_last]
  have hentry : ∀ s t : Fin (n - 1),
      ((PhiPlus p (-1) 1 (n - 1) x y z w).submatrix (revEquiv (n - 1)) (revEquiv (n - 1))) s t =
        (Hp ℚ p n + twoCols (oneVec ℚ n) (uEn p n) * coeffMat x y z w *
          (twoCols (oneVec ℚ n) (uEn p n))ᵀ) ⟨s.val + 2, by omega⟩ ⟨t.val + 2, by omega⟩ := by
    intro s t
    rw [phiPlus_m1_1_nm1_rev_entry B.hpn B.hn x y z w s t, hHS_eq]
  rw [← det_submatrix_revEquiv (PhiPlus p (-1) 1 (n - 1) x y z w),
    bordered_minor_r2_zero_one B.hn (Hp ℚ p n) hU _ _ _ _ x y z w _ hentry,
    B.hdetHp, pow2_eq_four_mul B.hn,
    symm_dot_col hHsymm, symm_dot_col hHsymm, symm_dot_col hHsymm, symm_dot_col hHsymm,
    h11, h1u, hu1, huu, h10, h11_row, hu0, hu_one, h00, h01, h10_ent, h11_ent]
  have hap0 : B.ap ≠ 0 := ne_of_gt B.hap
  have hp2 : 2 < p := by have := B.hpn; have := B.hn; omega
  rcases pell_pows B.hpell with ⟨ha2, ha3, ha4, ha5, ha6⟩
  rcases sq_one_pows (chiK_two_sq_rat hp2) with ⟨hc2, hc3, hc4⟩
  unfold gram2 gram2Scaled det4 det3 det2
  field_simp [hap0]
  ring_nf
  simp (config := { failIfUnchanged := false }) only [ha6, ha5, ha4, ha3, ha2, hc4, hc3, hc2]
  ring

set_option linter.unusedSimpArgs false in
/-- **Theorem 1.6(iii), `p ≡ 3 (mod 4)`** (Sun's Conjecture `4.2`):
`det [Φ_{-1}^+(j, k)]_{1 ≤ j, k ≤ n - 1}`. -/
theorem thm_1_6_iii_mod3 {p n : ℕ} [Fact p.Prime] (B : HankelBridgeMod3 p n) (x y z w : ℚ) :
    (PhiPlus p (-1) 1 (n - 1) x y z w).det =
      (2 : ℚ) ^ (n - 2) *
        ((chiK ℚ p 2 - 2) * x - (w + y + z + 1) + (1 - chiK ℚ p 2) * (y * z - w * x)) := by
  have hn1 : 1 ≤ n := by have := B.hn; omega
  have h0_ne_last : (0 : Fin (n + 1)) ≠ Fin.last n := by
    intro h; have := B.hn; have : 0 = n := congrArg Fin.val h; omega
  have h1_ne_last : finOne hn1 ≠ Fin.last n := by
    intro h; have := B.hn; have : 1 = n := congrArg Fin.val h; omega
  rcases thm_1_2A_mod3 B with
    ⟨hU, _, h11, h10, h11_row, _, h00, h01, h10_ent, _, _, h11_ent, _, _, _, _, _, _, _, _⟩
  have hHS_eq := HpSigned_eq_mod3 B.hpn B.hp_mod
  have hdet_S : (-Hp ℚ p n).det = (Hp ℚ p n).det := det_neg_Hp_mod3 B.hpn B.hp_mod
  have hU_neg : IsUnit (-Hp ℚ p n).det := by rwa [hdet_S]
  have hU_S : IsUnit (HpSigned p n).det := by rwa [hHS_eq]
  have huEn := HpSigned_inv_mulVec_uEn B.hpn hU_S
  rw [hHS_eq] at huEn
  have hSsymm : (-Hp ℚ p n)⁻¹ᵀ = (-Hp ℚ p n)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_neg, Hp_transpose]
  have hinv_neg := inv_neg_of_isUnit (Hp ℚ p n) hU hU_neg
  have h11_S : dotProduct (oneVec ℚ n) ((-Hp ℚ p n)⁻¹ *ᵥ oneVec ℚ n) = 0 := by
    rw [hinv_neg, Matrix.neg_mulVec, dotProduct_neg, h11, neg_zero]
  have h10_S : ((-Hp ℚ p n)⁻¹ *ᵥ oneVec ℚ n) 0 = -B.etap := by
    rw [hinv_neg, Matrix.neg_mulVec, Pi.neg_apply, h10]
  have h11_row_S : ((-Hp ℚ p n)⁻¹ *ᵥ oneVec ℚ n) (finOne hn1) = -(B.etap / 2) := by
    rw [hinv_neg, Matrix.neg_mulVec, Pi.neg_apply, h11_row]
  have h00_S : (-Hp ℚ p n)⁻¹ 0 0 = 0 := by
    rw [hinv_neg, Matrix.neg_apply, h00, neg_zero]
  have h01_S : (-Hp ℚ p n)⁻¹ 0 (finOne hn1) = -(1 / 2) := by
    rw [hinv_neg, Matrix.neg_apply, h01]
  have h10_ent_S : (-Hp ℚ p n)⁻¹ (finOne hn1) 0 = -(1 / 2) := by
    rw [hinv_neg, Matrix.neg_apply, h10_ent]
  have h11_ent_S : (-Hp ℚ p n)⁻¹ (finOne hn1) (finOne hn1) = -(chiK ℚ p 2 / 4) := by
    rw [hinv_neg, Matrix.neg_apply, h11_ent]
  have h1u : dotProduct (oneVec ℚ n) ((-Hp ℚ p n)⁻¹ *ᵥ uEn p n) = 1 := by
    rw [huEn]; simp [oneVec, dotProduct_single]
  have hu1 : dotProduct (uEn p n) ((-Hp ℚ p n)⁻¹ *ᵥ oneVec ℚ n) = 1 := by
    rw [symm_dot_swap hSsymm, h1u]
  have huu : dotProduct (uEn p n) ((-Hp ℚ p n)⁻¹ *ᵥ uEn p n) = 1 := by
    rw [huEn]; simp [dotProduct_single]
  have hu0 : ((-Hp ℚ p n)⁻¹ *ᵥ uEn p n) 0 = 0 := by
    rw [huEn, Pi.single_eq_of_ne h0_ne_last]
  have hu_one : ((-Hp ℚ p n)⁻¹ *ᵥ uEn p n) (finOne hn1) = 0 := by
    rw [huEn, Pi.single_eq_of_ne h1_ne_last]
  have hentry : ∀ s t : Fin (n - 1),
      ((PhiPlus p (-1) 1 (n - 1) x y z w).submatrix (revEquiv (n - 1)) (revEquiv (n - 1))) s t =
        ((-Hp ℚ p n) + twoCols (oneVec ℚ n) (uEn p n) * coeffMat x y z w *
          (twoCols (oneVec ℚ n) (uEn p n))ᵀ) ⟨s.val + 2, by omega⟩ ⟨t.val + 2, by omega⟩ := by
    intro s t
    rw [phiPlus_m1_1_nm1_rev_entry B.hpn B.hn x y z w s t, hHS_eq]
  rw [← det_submatrix_revEquiv (PhiPlus p (-1) 1 (n - 1) x y z w),
    bordered_minor_r2_zero_one B.hn (-Hp ℚ p n) hU_neg _ _ _ _ x y z w _ hentry,
    hdet_S, B.hdetHp, pow2_eq_four_mul B.hn,
    symm_dot_col hSsymm, symm_dot_col hSsymm, symm_dot_col hSsymm, symm_dot_col hSsymm,
    h11_S, h1u, hu1, huu, h10_S, h11_row_S, hu0, hu_one,
    h00_S, h01_S, h10_ent_S, h11_ent_S]
  rcases sq_one_pows B.hetap_sq with ⟨he2, he3, he4⟩
  unfold gram2 gram2Scaled det4 det3 det2
  ring_nf
  simp (config := { failIfUnchanged := false }) only [he4, he3, he2]
  ring

set_option linter.unusedSimpArgs false in
/-- **Theorem 1.6(iv), `p ≡ 1 (mod 4)`** (Sun's Conjecture `4.3`):
`det [Φ_{-1}^+(j, k)]_{0 ≤ j, k ≤ n}`. -/
theorem thm_1_6_iv_mod1 {p n : ℕ} [Fact p.Prime] (B : HankelBridgeMod1 p n) (x y z w : ℚ) :
    (PhiPlus p (-1) 0 (n + 1) x y z w).det =
      chiK ℚ p 2 * (2 : ℚ) ^ (n - 1) *
        (((p : ℚ) * B.bp - 2 * B.ap) * (w + y + z + 1) +
          (2 * B.bp - B.ap) * (p : ℚ) * x +
          (((p : ℚ) - 2) * B.ap - (p : ℚ) * B.bp) * (y * z - w * x)) := by
  rcases thm_1_2B_mod1 B with ⟨hDp_pos, hU, hdet, hu, h11, _, _⟩
  have hDp0 : (p : ℚ) * B.bp - 2 * B.ap ≠ 0 := ne_of_gt hDp_pos
  have hsymm : (HpM1 ℚ p n)⁻¹ᵀ = (HpM1 ℚ p n)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, HpM1_transpose]
  have h1u : dotProduct (oneVec ℚ n) ((HpM1 ℚ p n)⁻¹ *ᵥ uVec ℚ p n) = 1 := by
    rw [hu]; simp [oneVec, dotProduct_single]
  have hu1 : dotProduct (uVec ℚ p n) ((HpM1 ℚ p n)⁻¹ *ᵥ oneVec ℚ n) = 1 := by
    rw [symm_dot_swap hsymm, h1u]
  have huu : dotProduct (uVec ℚ p n) ((HpM1 ℚ p n)⁻¹ *ᵥ uVec ℚ p n) = 1 := by
    rw [hu]; simp [uVec, finOne, dotProduct_single]
  rw [phiPlus_m1_0_np1_eq, bordered_minor_r0 (HpM1 ℚ p n) hU, hdet, h11, h1u, hu1, huu]
  unfold gram0 gram0Scaled det2
  field_simp [hDp0]
  ring

/-- **Theorem 1.6(iv), `p ≡ 3 (mod 4)`** (Sun's Conjecture `4.3`):
`det [Φ_{-1}^+(j, k)]_{0 ≤ j, k ≤ n}`. -/
theorem thm_1_6_iv_mod3 {p n : ℕ} [Fact p.Prime] (B : HankelBridgeMod3 p n) (x y z w : ℚ) :
    (PhiPlus p (-1) 0 (n + 1) x y z w).det =
      (2 : ℚ) ^ (n - 1) *
        (2 * w * (1 - x) + 2 * (y + 1) * (z + 1) + (p : ℚ) * ((w + 1) * x - y * z)) := by
  have hn1 : 1 ≤ n := by have := B.hn; omega
  rcases thm_1_2B_mod3 B with ⟨hU, hdet, hu, h11, _, _⟩
  have hsymm : (HpM1 ℚ p n)⁻¹ᵀ = (HpM1 ℚ p n)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, HpM1_transpose]
  have h1u : dotProduct (oneVec ℚ n) ((HpM1 ℚ p n)⁻¹ *ᵥ uVec ℚ p n) = 1 := by
    rw [hu]; simp [oneVec, dotProduct_single]
  have hu1 : dotProduct (uVec ℚ p n) ((HpM1 ℚ p n)⁻¹ *ᵥ oneVec ℚ n) = 1 := by
    rw [symm_dot_swap hsymm, h1u]
  have huu : dotProduct (uVec ℚ p n) ((HpM1 ℚ p n)⁻¹ *ᵥ uVec ℚ p n) = 1 := by
    rw [hu]; simp [uVec, finOne, dotProduct_single]
  rw [phiPlus_m1_0_np1_eq, bordered_minor_r0 (HpM1 ℚ p n) hU, hdet,
    pow2_eq_two_mul hn1, h11, h1u, hu1, huu]
  unfold gram0 gram0Scaled det2
  ring

set_option linter.unusedSimpArgs false in
/-- **Theorem 1.6(v), `p ≡ 1 (mod 4)` (New Closed-Form Theorem, eq. `(1.18)`)**:
exact evaluation of `det [Φ_{-1}^+(j, k)]_{0 ≤ j, k ≤ n - 1}` for `p ≡ 1 (mod 4)`
(complementing Sun's Conjecture `4.4`). -/
theorem thm_1_6_v_new_mod1 {p n : ℕ} [Fact p.Prime] (B : HankelBridgeMod1 p n) (x y z w : ℚ) :
    let αp : ℚ := ((2 - chiK ℚ p 2) * (p : ℚ) - 8) * B.ap -
      (p : ℚ) * ((p : ℚ) - 4 - 2 * chiK ℚ p 2) * B.bp
    let βp : ℚ := ((p : ℚ) - 4 - 2 * chiK ℚ p 2) * B.ap -
      ((2 - chiK ℚ p 2) * (p : ℚ) - 8) * B.bp
    (PhiPlus p (-1) 0 n x y z w).det =
      chiK ℚ p 2 * (2 : ℚ) ^ ((n : ℤ) - 3) *
        (αp * x + βp * (w + y + z + 1) + (βp - αp) * (y * z - w * x)) := by
  intro αp βp
  have hn1 : 1 ≤ n := by have := B.hn; omega
  have hlast_ne1 : Fin.last n ≠ finOne hn1 := by
    intro h; have := B.hn; have : n = 1 := congrArg Fin.val h; omega
  rcases thm_1_2B_mod1 B with ⟨hDp_pos, hU, hdet, hu, h11, h1n, hnn⟩
  have hDp0 : (p : ℚ) * B.bp - 2 * B.ap ≠ 0 := ne_of_gt hDp_pos
  have hsymm : (HpM1 ℚ p n)⁻¹ᵀ = (HpM1 ℚ p n)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, HpM1_transpose]
  have h1u : dotProduct (oneVec ℚ n) ((HpM1 ℚ p n)⁻¹ *ᵥ uVec ℚ p n) = 1 := by
    rw [hu]; simp [oneVec, dotProduct_single]
  have hu1 : dotProduct (uVec ℚ p n) ((HpM1 ℚ p n)⁻¹ *ᵥ oneVec ℚ n) = 1 := by
    rw [symm_dot_swap hsymm, h1u]
  have huu : dotProduct (uVec ℚ p n) ((HpM1 ℚ p n)⁻¹ *ᵥ uVec ℚ p n) = 1 := by
    rw [hu]; simp [uVec, finOne, dotProduct_single]
  have hun : ((HpM1 ℚ p n)⁻¹ *ᵥ uVec ℚ p n) (Fin.last n) = 0 := by
    rw [hu, Pi.single_eq_of_ne hlast_ne1]
  rw [phiPlus_m1_0_n_eq, bordered_minor_r1 (HpM1 ℚ p n) hU, neg_one_pow_add_self, one_mul,
    hdet, pow2_nm1_eq_two_mul B.hn, zpow2_sub_three_eq B.hn,
    symm_dot_col hsymm, symm_dot_col hsymm,
    h11, h1u, hu1, huu, h1n, hun, hnn]
  dsimp only [αp, βp]
  have hp2 : 2 < p := by have := B.hpn; have := B.hn; omega
  rcases pell_pows B.hpell with ⟨ha2, ha3, ha4, ha5, ha6⟩
  rcases sq_one_pows (chiK_two_sq_rat hp2) with ⟨hc2, hc3, hc4⟩
  unfold gram1 gram1Scaled det3 det2
  field_simp [hDp0]
  ring_nf
  simp (config := { failIfUnchanged := false }) only [ha6, ha5, ha4, ha3, ha2, hc4, hc3, hc2]
  ring

set_option linter.unusedSimpArgs false in
/-- **Theorem 1.6(v), `p ≡ 3 (mod 4)`** (Sun's Conjecture `4.4`):
`det [Φ_{-1}^+(j, k)]_{0 ≤ j, k ≤ n - 1}`. -/
theorem thm_1_6_v_mod3 {p n : ℕ} [Fact p.Prime] (B : HankelBridgeMod3 p n) (x y z w : ℚ) :
    (PhiPlus p (-1) 0 n x y z w).det =
      (2 : ℚ) ^ (n - 2) *
        ((((p : ℚ) / 2) * (2 - chiK ℚ p 2) - 4) * x +
          ((p : ℚ) / 2 - 2 - chiK ℚ p 2) * (w + y + z + 1) +
          (((p : ℚ) / 2) * (chiK ℚ p 2 - 1) + 2 - chiK ℚ p 2) * (y * z - w * x)) := by
  have hn1 : 1 ≤ n := by have := B.hn; omega
  have hlast_ne1 : Fin.last n ≠ finOne hn1 := by
    intro h; have := B.hn; have : n = 1 := congrArg Fin.val h; omega
  rcases thm_1_2B_mod3 B with ⟨hU, hdet, hu, h11, h1n, hnn⟩
  have hsymm : (HpM1 ℚ p n)⁻¹ᵀ = (HpM1 ℚ p n)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, HpM1_transpose]
  have h1u : dotProduct (oneVec ℚ n) ((HpM1 ℚ p n)⁻¹ *ᵥ uVec ℚ p n) = 1 := by
    rw [hu]; simp [oneVec, dotProduct_single]
  have hu1 : dotProduct (uVec ℚ p n) ((HpM1 ℚ p n)⁻¹ *ᵥ oneVec ℚ n) = 1 := by
    rw [symm_dot_swap hsymm, h1u]
  have huu : dotProduct (uVec ℚ p n) ((HpM1 ℚ p n)⁻¹ *ᵥ uVec ℚ p n) = 1 := by
    rw [hu]; simp [uVec, finOne, dotProduct_single]
  have hun : ((HpM1 ℚ p n)⁻¹ *ᵥ uVec ℚ p n) (Fin.last n) = 0 := by
    rw [hu, Pi.single_eq_of_ne hlast_ne1]
  rw [phiPlus_m1_0_n_eq, bordered_minor_r1 (HpM1 ℚ p n) hU, neg_one_pow_add_self, one_mul,
    hdet, pow2_eq_four_mul B.hn, symm_dot_col hsymm, symm_dot_col hsymm,
    h11, h1u, hu1, huu, h1n, hun, hnn]
  rcases sq_one_pows B.hetap_sq with ⟨he2, he3, he4⟩
  unfold gram1 gram1Scaled det3 det2
  ring_nf
  simp (config := { failIfUnchanged := false }) only [he4, he3, he2]
  ring

end Theorem1_6_ShiftedHankelMinusOne

/-! ## Theorem 1.7: Shifted Hankel `χ(j + k + 1)` Family (Conjectures 4.5, 4.6 + Exact `n_p`) -/

section Theorem1_7_ShiftedHankelPlusOne

set_option linter.unusedSimpArgs false in
/-- **Theorem 1.7(i), `p ≡ 1 (mod 4)`** (Sun's Conjecture `4.5`):
`det [Φ_1^+(j, k)]_{0 ≤ j, k ≤ n}`. -/
theorem thm_1_7_i_mod1 {p n : ℕ} [Fact p.Prime] (B : HankelBridgeMod1 p n) (x y z w : ℚ) :
    (PhiPlus p 1 0 (n + 1) x y z w).det =
      chiK ℚ p 2 * (2 : ℚ) ^ n *
        ((p : ℚ) * B.bp * (x + (((p : ℚ) - 2) / 2) * (y * z - w * x)) +
          B.ap * (w * (x + ((p : ℚ) - 2) / 2) - (y + 1) * (z + 1))) := by
  rcases thm_1_2A_mod1 B with
    ⟨hU, _, h11, _, _, _, _, _, _, _, _, _, _, _, _, h1q, hrq, _, _, _⟩
  have hHS_eq := HpSigned_eq_mod1 B.hpn B.hp_mod
  have hHsymm : (Hp ℚ p n)⁻¹ᵀ = (Hp ℚ p n)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Hp_transpose]
  have hq1 : dotProduct (revUVec ℚ p n) ((Hp ℚ p n)⁻¹ *ᵥ oneVec ℚ n) = 1 := by
    rw [symm_dot_swap hHsymm]; exact h1q
  rw [← det_submatrix_revEquiv (PhiPlus p 1 0 (n + 1) x y z w),
    phiPlus_1_0_np1_rev_eq B.hpn, hHS_eq,
    bordered_minor_r0 (Hp ℚ p n) hU, B.hdetHp, h11, h1q, hq1, hrq]
  have hap0 : B.ap ≠ 0 := ne_of_gt B.hap
  unfold gram0 gram0Scaled det2
  field_simp [hap0]
  ring

/-- **Theorem 1.7(i), `p ≡ 3 (mod 4)`** (Sun's Conjecture `4.5`):
`det [Φ_1^+(j, k)]_{0 ≤ j, k ≤ n}`. -/
theorem thm_1_7_i_mod3 {p n : ℕ} [Fact p.Prime] (B : HankelBridgeMod3 p n) (x y z w : ℚ) :
    (PhiPlus p 1 0 (n + 1) x y z w).det =
      (2 : ℚ) ^ n * (w * (((p : ℚ) - 2) / 2 - x) + (y + 1) * (z + 1)) := by
  rcases thm_1_2A_mod3 B with
    ⟨hU, _, h11, _, _, _, _, _, _, _, _, _, _, _, _, h1q, hrq, _, _, _⟩
  have hHS_eq := HpSigned_eq_mod3 B.hpn B.hp_mod
  have hdet_S : (-Hp ℚ p n).det = (Hp ℚ p n).det := det_neg_Hp_mod3 B.hpn B.hp_mod
  have hU_neg : IsUnit (-Hp ℚ p n).det := by rwa [hdet_S]
  have hSsymm : (-Hp ℚ p n)⁻¹ᵀ = (-Hp ℚ p n)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_neg, Hp_transpose]
  have hinv_neg := inv_neg_of_isUnit (Hp ℚ p n) hU hU_neg
  have h11_S : dotProduct (oneVec ℚ n) ((-Hp ℚ p n)⁻¹ *ᵥ oneVec ℚ n) = 0 := by
    rw [hinv_neg, Matrix.neg_mulVec, dotProduct_neg, h11, neg_zero]
  have h1q_S : dotProduct (oneVec ℚ n) ((-Hp ℚ p n)⁻¹ *ᵥ revUVec ℚ p n) = 1 := by
    rw [hinv_neg, Matrix.neg_mulVec, dotProduct_neg, h1q]; norm_num
  have hq1_S : dotProduct (revUVec ℚ p n) ((-Hp ℚ p n)⁻¹ *ᵥ oneVec ℚ n) = 1 := by
    rw [symm_dot_swap hSsymm, h1q_S]
  have hrq_S : dotProduct (revUVec ℚ p n) ((-Hp ℚ p n)⁻¹ *ᵥ revUVec ℚ p n) =
      ((p : ℚ) - 2) / 2 := by
    rw [hinv_neg, Matrix.neg_mulVec, dotProduct_neg, hrq, neg_neg]
  rw [← det_submatrix_revEquiv (PhiPlus p 1 0 (n + 1) x y z w),
    phiPlus_1_0_np1_rev_eq B.hpn, hHS_eq,
    bordered_minor_r0 (-Hp ℚ p n) hU_neg, hdet_S, B.hdetHp, h11_S, h1q_S, hq1_S, hrq_S]
  unfold gram0 gram0Scaled det2
  ring

set_option linter.unusedSimpArgs false in
/-- **Theorem 1.7(ii), `p ≡ 1 (mod 4)`** (Sun's Conjecture `4.6(i)` + **New Closed Form of `n_p`
and `4`-Variable Generalization**, eqs. `(1.19)–(1.20)`):
`det [Φ_1^+(j, k)]_{1 ≤ j, k ≤ n}`, where `n_p = (p(p-1) b_p - 2(p-3) a_p - 4) / 4 ∈ ℤ_{>0}`
(integrality and positivity proved in `np_integrality_and_positivity`). -/
theorem thm_1_7_ii_new_np_mod1 {p n : ℕ} [Fact p.Prime] (B : HankelBridgeMod1 p n)
    (x y z w : ℚ) :
    let np : ℚ := ((p : ℚ) * ((p : ℚ) - 1) * B.bp - 2 * ((p : ℚ) - 3) * B.ap - 4) / 4
    let cw : ℚ := (((p : ℚ) - 1) * B.ap - 2 * ((p : ℚ) - 2) * B.bp) / 2
    (PhiPlus p 1 1 n x y z w).det =
      chiK ℚ p 2 * (2 : ℚ) ^ (n - 1) *
        (((p : ℚ) * B.bp - 2 * B.ap) * x + cw * w +
          2 * (np + B.bp - B.ap) * (y * z - w * x) +
          (2 * B.bp - B.ap - 1) * (y + z + 1) + 1) := by
  intro np cw
  have hn1 : 1 ≤ n := by have := B.hn; omega
  rcases thm_1_2A_mod1 B with
    ⟨hU, _, h11, _, _, h1n, _, _, _, _, _, _, _, _, hnn, h1q, hrq, _, _, hqn⟩
  have hHS_eq := HpSigned_eq_mod1 B.hpn B.hp_mod
  have hHsymm : (Hp ℚ p n)⁻¹ᵀ = (Hp ℚ p n)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Hp_transpose]
  have hq1 : dotProduct (revUVec ℚ p n) ((Hp ℚ p n)⁻¹ *ᵥ oneVec ℚ n) = 1 := by
    rw [symm_dot_swap hHsymm]; exact h1q
  rw [← det_submatrix_revEquiv (PhiPlus p 1 1 n x y z w),
    phiPlus_1_1_n_rev_eq B.hpn, hHS_eq,
    bordered_minor_r1 (Hp ℚ p n) hU, neg_one_pow_add_self, one_mul,
    B.hdetHp, pow2_eq_two_mul hn1, symm_dot_col hHsymm, symm_dot_col hHsymm,
    h11, h1q, hq1, hrq, h1n, hqn, hnn]
  dsimp only [np, cw]
  have hap0 : B.ap ≠ 0 := ne_of_gt B.hap
  rcases pell_pows B.hpell with ⟨ha2, ha3, ha4, ha5, ha6⟩
  unfold gram1 gram1Scaled det3 det2
  field_simp [hap0]
  ring_nf
  simp (config := { failIfUnchanged := false }) only [ha6, ha5, ha4, ha3, ha2]
  ring

set_option linter.unusedSimpArgs false in
/-- **Theorem 1.7(ii), `p ≡ 3 (mod 4)`** (Sun's Conjecture `4.6(ii)`):
`det [Φ_1^+(j, k)]_{1 ≤ j, k ≤ n}`. -/
theorem thm_1_7_ii_mod3 {p n : ℕ} [Fact p.Prime] (B : HankelBridgeMod3 p n) (x y z w : ℚ) :
    (PhiPlus p 1 1 n x y z w).det =
      (2 : ℚ) ^ (n - 1) *
        ((1 - B.etap) * (y + z + 2 * (y * z - w * x)) +
          ((p : ℚ) - 3) * (y * z - w * x + w / 2) - 2 * x + 1) := by
  have hn1 : 1 ≤ n := by have := B.hn; omega
  rcases thm_1_2A_mod3 B with
    ⟨hU, _, h11, _, _, h1n, _, _, _, _, _, _, _, _, hnn, h1q, hrq, _, _, hqn⟩
  have hHS_eq := HpSigned_eq_mod3 B.hpn B.hp_mod
  have hdet_S : (-Hp ℚ p n).det = (Hp ℚ p n).det := det_neg_Hp_mod3 B.hpn B.hp_mod
  have hU_neg : IsUnit (-Hp ℚ p n).det := by rwa [hdet_S]
  have hSsymm : (-Hp ℚ p n)⁻¹ᵀ = (-Hp ℚ p n)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_neg, Hp_transpose]
  have hinv_neg := inv_neg_of_isUnit (Hp ℚ p n) hU hU_neg
  have h11_S : dotProduct (oneVec ℚ n) ((-Hp ℚ p n)⁻¹ *ᵥ oneVec ℚ n) = 0 := by
    rw [hinv_neg, Matrix.neg_mulVec, dotProduct_neg, h11, neg_zero]
  have h1q_S : dotProduct (oneVec ℚ n) ((-Hp ℚ p n)⁻¹ *ᵥ revUVec ℚ p n) = 1 := by
    rw [hinv_neg, Matrix.neg_mulVec, dotProduct_neg, h1q]; norm_num
  have hq1_S : dotProduct (revUVec ℚ p n) ((-Hp ℚ p n)⁻¹ *ᵥ oneVec ℚ n) = 1 := by
    rw [symm_dot_swap hSsymm, h1q_S]
  have hrq_S : dotProduct (revUVec ℚ p n) ((-Hp ℚ p n)⁻¹ *ᵥ revUVec ℚ p n) =
      ((p : ℚ) - 2) / 2 := by
    rw [hinv_neg, Matrix.neg_mulVec, dotProduct_neg, hrq, neg_neg]
  have h1n_S : ((-Hp ℚ p n)⁻¹ *ᵥ oneVec ℚ n) (Fin.last n) = B.etap := by
    rw [hinv_neg, Matrix.neg_mulVec, Pi.neg_apply, h1n, neg_neg]
  have hqn_S : ((-Hp ℚ p n)⁻¹ *ᵥ revUVec ℚ p n) (Fin.last n) = 1 / 2 := by
    rw [hinv_neg, Matrix.neg_mulVec, Pi.neg_apply, hqn, neg_neg]
  have hnn_S : (-Hp ℚ p n)⁻¹ (Fin.last n) (Fin.last n) = 1 / 2 := by
    rw [hinv_neg, Matrix.neg_apply, hnn, neg_neg]
  rw [← det_submatrix_revEquiv (PhiPlus p 1 1 n x y z w),
    phiPlus_1_1_n_rev_eq B.hpn, hHS_eq,
    bordered_minor_r1 (-Hp ℚ p n) hU_neg, neg_one_pow_add_self, one_mul,
    hdet_S, B.hdetHp, pow2_eq_two_mul hn1, symm_dot_col hSsymm, symm_dot_col hSsymm,
    h11_S, h1q_S, hq1_S, hrq_S, h1n_S, hqn_S, hnn_S]
  rcases sq_one_pows B.hetap_sq with ⟨he2, he3, he4⟩
  unfold gram1 gram1Scaled det3 det2
  ring_nf
  simp (config := { failIfUnchanged := false }) only [he4, he3, he2]
  ring

end Theorem1_7_ShiftedHankelPlusOne

/-! ## Theorem 1.8: Toeplitz–Legendre Family & Resolution of Chapman's 2003 Conjecture -/

section Theorem1_8_ToeplitzAndChapman

/-- **Theorem 1.8(i), `p ≡ 1 (mod 4)`** (Sun's Conjecture `3.1(ii)`):
`det [Φ_0^-(j, k)]_{0 ≤ j, k ≤ n}`. -/
theorem thm_1_8_i_mod1 {p n : ℕ} [Fact p.Prime] (B : ToeplitzBridgeMod1 p n) (x y z w : ℚ) :
    (PhiMinus p 0 0 (n + 1) x y z w).det =
      B.ap' * (w * x - (y + 1) * (z + 1)) + chiK ℚ p 2 * (p : ℚ) * B.bp' * x := by
  rcases thm_1_4_mod1 B with
    ⟨hU, hdet, hsymm, hu, h11, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  have h1u : dotProduct (oneVec ℚ n) ((Ep ℚ p n)⁻¹ *ᵥ uVec ℚ p n) = 1 := by
    rw [hu]; simp [oneVec, dotProduct_single]
  have hu1 : dotProduct (uVec ℚ p n) ((Ep ℚ p n)⁻¹ *ᵥ oneVec ℚ n) = 1 := by
    rw [symm_dot_swap hsymm, h1u]
  have huu : dotProduct (uVec ℚ p n) ((Ep ℚ p n)⁻¹ *ᵥ uVec ℚ p n) = 0 := by
    rw [hu]; simp [uVec, dotProduct_single]
  rw [phiMinus_0_0_np1_eq, bordered_minor_r0 (Ep ℚ p n) hU, hdet, h11, h1u, hu1, huu]
  have hap0 : B.ap' ≠ 0 := ne_of_gt B.hap'
  unfold gram0 gram0Scaled det2
  field_simp [hap0]
  ring

/-- **Theorem 1.8(i), `p ≡ 3 (mod 4)`** (Sun's Conjecture `3.1(ii)`):
`det [Φ_0^-(j, k)]_{0 ≤ j, k ≤ n}`. -/
theorem thm_1_8_i_mod3 {p n : ℕ} [Fact p.Prime] (B : ToeplitzBridgeMod3 p n) (x y z w : ℚ) :
    (PhiMinus p 0 0 (n + 1) x y z w).det =
      w * x + (1 + y) * (1 - z) := by
  rcases thm_1_3_mod3 B with
    ⟨hU, hdet, hskew, hu, h11, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  have h1u : dotProduct (oneVec ℚ n) ((Ep ℚ p n)⁻¹ *ᵥ uVec ℚ p n) = 1 := by
    rw [hu]; simp [oneVec, dotProduct_single]
  have hu1 : dotProduct (uVec ℚ p n) ((Ep ℚ p n)⁻¹ *ᵥ oneVec ℚ n) = -1 := by
    rw [skew_dot_swap hskew, h1u]
  have huu : dotProduct (uVec ℚ p n) ((Ep ℚ p n)⁻¹ *ᵥ uVec ℚ p n) = 0 := by
    rw [hu]; simp [uVec, dotProduct_single]
  rw [phiMinus_0_0_np1_eq, bordered_minor_r0 (Ep ℚ p n) hU, hdet, h11, h1u, hu1, huu]
  unfold gram0 gram0Scaled det2
  ring

set_option linter.unusedSimpArgs false in
/-- **Theorem 1.8(ii), `p ≡ 1 (mod 4)`** (Sun's Conjecture `3.2(ii)`):
`det [Φ_0^-(j, k)]_{0 ≤ j, k ≤ n - 1}`. -/
theorem thm_1_8_ii_mod1 {p n : ℕ} [Fact p.Prime] (B : ToeplitzBridgeMod1 p n) (x y z w : ℚ) :
    (PhiMinus p 0 0 n x y z w).det =
      -B.ap' * x - chiK ℚ p 2 * B.bp' * (w * x - (y + 1) * (z + 1)) := by
  have hlast_ne0 : (Fin.last n) ≠ 0 := by
    intro h; have := B.hn; have : n = 0 := congrArg Fin.val h; omega
  rcases thm_1_4_mod1 B with
    ⟨hU, hdet, hsymm, hu, h11, _, h1n, _, _, _, hnn, _, _, _, _, _, _, _, _⟩
  have h1u : dotProduct (oneVec ℚ n) ((Ep ℚ p n)⁻¹ *ᵥ uVec ℚ p n) = 1 := by
    rw [hu]; simp [oneVec, dotProduct_single]
  have hu1 : dotProduct (uVec ℚ p n) ((Ep ℚ p n)⁻¹ *ᵥ oneVec ℚ n) = 1 := by
    rw [symm_dot_swap hsymm, h1u]
  have huu : dotProduct (uVec ℚ p n) ((Ep ℚ p n)⁻¹ *ᵥ uVec ℚ p n) = 0 := by
    rw [hu]; simp [uVec, dotProduct_single]
  have hun : ((Ep ℚ p n)⁻¹ *ᵥ uVec ℚ p n) (Fin.last n) = 0 := by
    rw [hu, Pi.single_eq_of_ne hlast_ne0]
  rw [phiMinus_0_0_n_eq, bordered_minor_r1 (Ep ℚ p n) hU, neg_one_pow_add_self, one_mul,
    hdet, symm_dot_col hsymm, symm_dot_col hsymm,
    h11, h1u, hu1, huu, h1n, hun, hnn]
  have hap0 : B.ap' ≠ 0 := ne_of_gt B.hap'
  have hp2 : 2 < p := by have := B.hpn; have := B.hn; omega
  rcases pell_pows B.hpell' with ⟨ha2, ha3, ha4, ha5, ha6⟩
  rcases sq_one_pows (chiK_two_sq_rat hp2) with ⟨hc2, hc3, hc4⟩
  unfold gram1 gram1Scaled det3 det2
  field_simp [hap0]
  ring_nf
  simp (config := { failIfUnchanged := false }) only [ha6, ha5, ha4, ha3, ha2, hc4, hc3, hc2]
  ring

set_option linter.unusedSimpArgs false in
/-- **Theorem 1.8(ii), `p ≡ 3 (mod 4)`** (Sun's Conjecture `3.2(ii)`):
`det [Φ_0^-(j, k)]_{0 ≤ j, k ≤ n - 1}`. -/
theorem thm_1_8_ii_mod3 {p n : ℕ} [Fact p.Prime] (B : ToeplitzBridgeMod3 p n) (x y z w : ℚ) :
    (PhiMinus p 0 0 n x y z w).det = x := by
  have hlast_ne0 : (Fin.last n) ≠ 0 := by
    intro h; have := B.hn; have : n = 0 := congrArg Fin.val h; omega
  rcases thm_1_3_mod3 B with
    ⟨hU, hdet, hskew, hu, h11, _, _, _, h1n, _, hnn, _, _, _, _, _, _, _⟩
  have h1u : dotProduct (oneVec ℚ n) ((Ep ℚ p n)⁻¹ *ᵥ uVec ℚ p n) = 1 := by
    rw [hu]; simp [oneVec, dotProduct_single]
  have hu1 : dotProduct (uVec ℚ p n) ((Ep ℚ p n)⁻¹ *ᵥ oneVec ℚ n) = -1 := by
    rw [skew_dot_swap hskew, h1u]
  have huu : dotProduct (uVec ℚ p n) ((Ep ℚ p n)⁻¹ *ᵥ uVec ℚ p n) = 0 := by
    rw [hu]; simp [uVec, dotProduct_single]
  have hun : ((Ep ℚ p n)⁻¹ *ᵥ uVec ℚ p n) (Fin.last n) = 0 := by
    rw [hu, Pi.single_eq_of_ne hlast_ne0]
  rw [phiMinus_0_0_n_eq, bordered_minor_r1 (Ep ℚ p n) hU, neg_one_pow_add_self, one_mul,
    hdet, skew_dot_col hskew, skew_dot_col hskew,
    h11, h1u, hu1, huu, h1n, hun, hnn]
  rcases sq_one_pows B.hetap_sq with ⟨he2, he3, he4⟩
  unfold gram1 gram1Scaled det3 det2
  ring_nf
  simp (config := { failIfUnchanged := false }) only [he4, he3, he2]
  ring

set_option linter.unusedSimpArgs false in
/-- **Theorem 1.8(iii), `p ≡ 1 (mod 4)`** (Sun's Conjecture `3.3`):
`det [Φ_0^-(j, k)]_{0 ≤ j, k ≤ n - 2}`. -/
theorem thm_1_8_iii_mod1 {p n : ℕ} [Fact p.Prime] (B : ToeplitzBridgeMod1 p n) (x y z w : ℚ) :
    (PhiMinus p 0 0 (n - 1) x y z w).det =
      chiK ℚ p 2 * (2 * B.ap' - (p : ℚ) * B.bp') * x +
        (B.ap' - 2 * B.bp') * ((1 + y) * (1 + z) - w * x) := by
  have hn1 : 1 ≤ n := by have := B.hn; omega
  have h0_ne1 : (0 : Fin (n + 1)) ≠ finOne hn1 := by
    intro h; have : 0 = 1 := congrArg Fin.val h; omega
  have hlast_ne1 : Fin.last n ≠ finOne hn1 := by
    intro h; have := B.hn; have : n = 1 := congrArg Fin.val h; omega
  rcases thm_1_4_mod1 B with
    ⟨hU, hdet, hsymm, _, h11, h10, h1n, _, _, h00, hnn, h0n, hn0, _, _, _, _, _, _⟩
  have huM1 := Ep_inv_mulVec_uM1 hn1 hU
  have h1u : dotProduct (oneVec ℚ n) ((Ep ℚ p n)⁻¹ *ᵥ uM1 p n) = 1 := by
    rw [huM1]; simp [oneVec, dotProduct_single]
  have hu1 : dotProduct (uM1 p n) ((Ep ℚ p n)⁻¹ *ᵥ oneVec ℚ n) = 1 := by
    rw [symm_dot_swap hsymm, h1u]
  have huu : dotProduct (uM1 p n) ((Ep ℚ p n)⁻¹ *ᵥ uM1 p n) = 0 := by
    rw [huM1]; simp [uM1, finOne, dotProduct_single]
  have hu0 : ((Ep ℚ p n)⁻¹ *ᵥ uM1 p n) 0 = 0 := by
    rw [huM1, Pi.single_eq_of_ne h0_ne1]
  have hun : ((Ep ℚ p n)⁻¹ *ᵥ uM1 p n) (Fin.last n) = 0 := by
    rw [huM1, Pi.single_eq_of_ne hlast_ne1]
  rw [bordered_minor_r2_zero_last hn1 (Ep ℚ p n) hU _ _ _ _ x y z w _
      (phiMinus_0_0_nm1_entry p n hn1 x y z w),
    hdet, symm_dot_col hsymm, symm_dot_col hsymm, symm_dot_col hsymm, symm_dot_col hsymm,
    h11, h1u, hu1, huu, h10, h1n, hu0, hun, h00, h0n, hn0, hnn]
  have hap0 : B.ap' ≠ 0 := ne_of_gt B.hap'
  have hp2 : 2 < p := by have := B.hpn; have := B.hn; omega
  rcases pell_pows B.hpell' with ⟨ha2, ha3, ha4, ha5, ha6⟩
  rcases sq_one_pows (chiK_two_sq_rat hp2) with ⟨hc2, hc3, hc4⟩
  unfold gram2 gram2Scaled det4 det3 det2
  field_simp [hap0]
  ring_nf
  simp (config := { failIfUnchanged := false }) only [ha6, ha5, ha4, ha3, ha2, hc4, hc3, hc2]
  ring

set_option linter.unusedSimpArgs false in
/-- **Theorem 1.8(iii), `p ≡ 3 (mod 4)`** (Sun's Conjecture `3.3`):
`det [Φ_0^-(j, k)]_{0 ≤ j, k ≤ n - 2}`. -/
theorem thm_1_8_iii_mod3 {p n : ℕ} [Fact p.Prime] (B : ToeplitzBridgeMod3 p n) (x y z w : ℚ) :
    (PhiMinus p 0 0 (n - 1) x y z w).det =
      w * x + (1 + y) * (1 - z) := by
  have hn1 : 1 ≤ n := by have := B.hn; omega
  have h0_ne1 : (0 : Fin (n + 1)) ≠ finOne hn1 := by
    intro h; have : 0 = 1 := congrArg Fin.val h; omega
  have hlast_ne1 : Fin.last n ≠ finOne hn1 := by
    intro h; have := B.hn; have : n = 1 := congrArg Fin.val h; omega
  rcases thm_1_3_mod3 B with
    ⟨hU, hdet, hskew, _, h11, h10, _, _, h1n, h00, hnn, _, h0n, _, _, _, _, _⟩
  have hn0 : (Ep ℚ p n)⁻¹ (Fin.last n) 0 = chiK ℚ p 2 := by
    rw [skew_entry_swap hskew (Fin.last n) 0, h0n, neg_neg]
  have huM1 := Ep_inv_mulVec_uM1 hn1 hU
  have h1u : dotProduct (oneVec ℚ n) ((Ep ℚ p n)⁻¹ *ᵥ uM1 p n) = 1 := by
    rw [huM1]; simp [oneVec, dotProduct_single]
  have hu1 : dotProduct (uM1 p n) ((Ep ℚ p n)⁻¹ *ᵥ oneVec ℚ n) = -1 := by
    rw [skew_dot_swap hskew, h1u]
  have huu : dotProduct (uM1 p n) ((Ep ℚ p n)⁻¹ *ᵥ uM1 p n) = 0 := by
    rw [huM1]; simp [uM1, finOne, dotProduct_single]
  have hu0 : ((Ep ℚ p n)⁻¹ *ᵥ uM1 p n) 0 = 0 := by
    rw [huM1, Pi.single_eq_of_ne h0_ne1]
  have hun : ((Ep ℚ p n)⁻¹ *ᵥ uM1 p n) (Fin.last n) = 0 := by
    rw [huM1, Pi.single_eq_of_ne hlast_ne1]
  rw [bordered_minor_r2_zero_last hn1 (Ep ℚ p n) hU _ _ _ _ x y z w _
      (phiMinus_0_0_nm1_entry p n hn1 x y z w),
    hdet, skew_dot_col hskew, skew_dot_col hskew, skew_dot_col hskew, skew_dot_col hskew,
    h11, h1u, hu1, huu, h10, h1n, hu0, hun, h00, h0n, hn0, hnn]
  have hp2 : 2 < p := by have := B.hpn; have := B.hn; omega
  rcases sq_one_pows (chiK_two_sq_rat hp2) with ⟨hc2, hc3, hc4⟩
  unfold gram2 gram2Scaled det4 det3 det2
  ring_nf
  simp (config := { failIfUnchanged := false }) only [hc4, hc3, hc2]
  ring

/-- **Resolution of Robin Chapman's 2003 Conjecture** (`Chapman2003`, eq. `(1.2)`):
for every prime `p = 2n + 1 > 3` with `p ≡ 3 (mod 4)`,
`det [((j - i) / p)]_{1 ≤ i, j ≤ (p - 3) / 2} = det [((i - j) / p)]_{0 ≤ i, j < n - 1} = 1`. -/
theorem chapman_2003_conjecture {p n : ℕ} [Fact p.Prime] (B : ToeplitzBridgeMod3 p n) :
    (Matrix.of fun (i j : Fin (n - 1)) => chiK ℚ p ((j : ℤ) - (i : ℤ))).det = 1 := by
  have htr : (Matrix.of fun (i j : Fin (n - 1)) => chiK ℚ p ((j : ℤ) - (i : ℤ))) =
      (PhiMinus p 0 0 (n - 1) 0 0 0 0)ᵀ := by
    ext i j
    simp [PhiMinus]
  rw [htr, Matrix.det_transpose, thm_1_8_iii_mod3 B 0 0 0 0]
  ring

set_option linter.unusedSimpArgs false in
/-- **Theorem 1.8(iv), `p ≡ 1 (mod 4)`** (Sun's Conjecture `3.5(ii)`):
`det [Φ_0^-(j, k)]_{1 ≤ j, k ≤ n}`. -/
theorem thm_1_8_iv_mod1 {p n : ℕ} [Fact p.Prime] (B : ToeplitzBridgeMod1 p n) (x y z w : ℚ) :
    (PhiMinus p 0 1 n x y z w).det =
      B.ap' * (w - x) + chiK ℚ p 2 *
        (B.bp' + (B.bp' - 1) * (y + z) + (((p : ℚ) + 1) * B.bp' - 2) * (y * z - w * x)) := by
  rcases thm_1_4_mod1 B with
    ⟨hU, hdet, hsymm, hu, h11, h10, _, _, _, h00, _, _, _, _, _, _, _, _, _⟩
  have h1u : dotProduct (oneVec ℚ n) ((Ep ℚ p n)⁻¹ *ᵥ uVec ℚ p n) = 1 := by
    rw [hu]; simp [oneVec, dotProduct_single]
  have hu1 : dotProduct (uVec ℚ p n) ((Ep ℚ p n)⁻¹ *ᵥ oneVec ℚ n) = 1 := by
    rw [symm_dot_swap hsymm, h1u]
  have huu : dotProduct (uVec ℚ p n) ((Ep ℚ p n)⁻¹ *ᵥ uVec ℚ p n) = 0 := by
    rw [hu]; simp [uVec, dotProduct_single]
  have hu0 : ((Ep ℚ p n)⁻¹ *ᵥ uVec ℚ p n) 0 = 1 := by rw [hu, Pi.single_eq_same]
  rw [phiMinus_0_1_n_eq, bordered_minor_r1 (Ep ℚ p n) hU, neg_one_pow_add_self, one_mul,
    hdet, symm_dot_col hsymm, symm_dot_col hsymm,
    h11, h1u, hu1, huu, h10, hu0, h00]
  have hap0 : B.ap' ≠ 0 := ne_of_gt B.hap'
  have hp2 : 2 < p := by have := B.hpn; have := B.hn; omega
  rcases pell_pows B.hpell' with ⟨ha2, ha3, ha4, ha5, ha6⟩
  rcases sq_one_pows (chiK_two_sq_rat hp2) with ⟨hc2, hc3, hc4⟩
  unfold gram1 gram1Scaled det3 det2
  field_simp [hap0]
  ring_nf
  simp (config := { failIfUnchanged := false }) only [ha6, ha5, ha4, ha3, ha2, hc4, hc3, hc2]
  ring

set_option linter.unusedSimpArgs false in
/-- **Theorem 1.8(iv), `p ≡ 3 (mod 4)`** (Sun's Conjecture `3.5(ii)`):
`det [Φ_0^-(j, k)]_{1 ≤ j, k ≤ n}`. -/
theorem thm_1_8_iv_mod3 {p n : ℕ} [Fact p.Prime] (B : ToeplitzBridgeMod3 p n) (x y z w : ℚ) :
    (PhiMinus p 0 1 n x y z w).det =
      w + x - B.etap * (y + z) := by
  rcases thm_1_3_mod3 B with
    ⟨hU, hdet, hskew, hu, h11, h10, _, _, _, h00, _, _, _, _, _, _, _, _⟩
  have h1u : dotProduct (oneVec ℚ n) ((Ep ℚ p n)⁻¹ *ᵥ uVec ℚ p n) = 1 := by
    rw [hu]; simp [oneVec, dotProduct_single]
  have hu1 : dotProduct (uVec ℚ p n) ((Ep ℚ p n)⁻¹ *ᵥ oneVec ℚ n) = -1 := by
    rw [skew_dot_swap hskew, h1u]
  have huu : dotProduct (uVec ℚ p n) ((Ep ℚ p n)⁻¹ *ᵥ uVec ℚ p n) = 0 := by
    rw [hu]; simp [uVec, dotProduct_single]
  have hu0 : ((Ep ℚ p n)⁻¹ *ᵥ uVec ℚ p n) 0 = 1 := by rw [hu, Pi.single_eq_same]
  rw [phiMinus_0_1_n_eq, bordered_minor_r1 (Ep ℚ p n) hU, neg_one_pow_add_self, one_mul,
    hdet, skew_dot_col hskew, skew_dot_col hskew,
    h11, h1u, hu1, huu, h10, hu0, h00]
  rcases sq_one_pows B.hetap_sq with ⟨he2, he3, he4⟩
  unfold gram1 gram1Scaled det3 det2
  ring_nf
  simp (config := { failIfUnchanged := false }) only [he4, he3, he2]
  ring

set_option linter.unusedSimpArgs false in
/-- **Theorem 1.8(v), `p ≡ 1 (mod 4)`** (Sun's Conjecture `3.6(ii)`):
`det [Φ_0^-(j, k)]_{1 ≤ j, k ≤ n - 1}`. -/
theorem thm_1_8_v_mod1 {p n : ℕ} [Fact p.Prime] (B : ToeplitzBridgeMod1 p n) (x y z w : ℚ) :
    let ep' : ℚ := B.ap' - 2 * B.bp'
    (PhiMinus p 0 1 (n - 1) x y z w).det =
      ep' + chiK ℚ p 2 * ((2 * B.ap' - (p : ℚ) * B.bp') * x - B.bp' * w) +
        (ep' + 1) * (y + z) + 2 * (B.bp' - 1) * (w * x - y * z) := by
  intro ep'
  have hn1 : 1 ≤ n := by have := B.hn; omega
  have hlast_ne0 : (Fin.last n) ≠ 0 := by
    intro h; have : n = 0 := congrArg Fin.val h; omega
  rcases thm_1_4_mod1 B with
    ⟨hU, hdet, hsymm, hu, h11, h10, h1n, _, _, h00, hnn, h0n, hn0, _, _, _, _, _, _⟩
  have h1u : dotProduct (oneVec ℚ n) ((Ep ℚ p n)⁻¹ *ᵥ uVec ℚ p n) = 1 := by
    rw [hu]; simp [oneVec, dotProduct_single]
  have hu1 : dotProduct (uVec ℚ p n) ((Ep ℚ p n)⁻¹ *ᵥ oneVec ℚ n) = 1 := by
    rw [symm_dot_swap hsymm, h1u]
  have huu : dotProduct (uVec ℚ p n) ((Ep ℚ p n)⁻¹ *ᵥ uVec ℚ p n) = 0 := by
    rw [hu]; simp [uVec, dotProduct_single]
  have hu0 : ((Ep ℚ p n)⁻¹ *ᵥ uVec ℚ p n) 0 = 1 := by rw [hu, Pi.single_eq_same]
  have hun : ((Ep ℚ p n)⁻¹ *ᵥ uVec ℚ p n) (Fin.last n) = 0 := by
    rw [hu, Pi.single_eq_of_ne hlast_ne0]
  rw [bordered_minor_r2_zero_last hn1 (Ep ℚ p n) hU _ _ _ _ x y z w _
      (phiMinus_0_1_nm1_entry p n hn1 x y z w),
    hdet, symm_dot_col hsymm, symm_dot_col hsymm, symm_dot_col hsymm, symm_dot_col hsymm,
    h11, h1u, hu1, huu, h10, h1n, hu0, hun, h00, h0n, hn0, hnn]
  dsimp only [ep']
  have hap0 : B.ap' ≠ 0 := ne_of_gt B.hap'
  have hp2 : 2 < p := by have := B.hpn; have := B.hn; omega
  rcases pell_pows B.hpell' with ⟨ha2, ha3, ha4, ha5, ha6⟩
  rcases sq_one_pows (chiK_two_sq_rat hp2) with ⟨hc2, hc3, hc4⟩
  unfold gram2 gram2Scaled det4 det3 det2
  field_simp [hap0]
  ring_nf
  simp (config := { failIfUnchanged := false }) only [ha6, ha5, ha4, ha3, ha2, hc4, hc3, hc2]
  ring

set_option linter.unusedSimpArgs false in
/-- **Theorem 1.8(v), `p ≡ 3 (mod 4)`** (Sun's Conjecture `3.6(ii)`):
`det [Φ_0^-(j, k)]_{1 ≤ j, k ≤ n - 1}`. -/
theorem thm_1_8_v_mod3 {p n : ℕ} [Fact p.Prime] (B : ToeplitzBridgeMod3 p n) (x y z w : ℚ) :
    (PhiMinus p 0 1 (n - 1) x y z w).det =
      1 + (1 - B.etap * chiK ℚ p 2) * (2 * (w * x - y * z) + y - z) := by
  have hn1 : 1 ≤ n := by have := B.hn; omega
  have hlast_ne0 : (Fin.last n) ≠ 0 := by
    intro h; have : n = 0 := congrArg Fin.val h; omega
  rcases thm_1_3_mod3 B with
    ⟨hU, hdet, hskew, hu, h11, h10, _, _, h1n, h00, hnn, _, h0n, _, _, _, _, _⟩
  have hn0 : (Ep ℚ p n)⁻¹ (Fin.last n) 0 = chiK ℚ p 2 := by
    rw [skew_entry_swap hskew (Fin.last n) 0, h0n, neg_neg]
  have h1u : dotProduct (oneVec ℚ n) ((Ep ℚ p n)⁻¹ *ᵥ uVec ℚ p n) = 1 := by
    rw [hu]; simp [oneVec, dotProduct_single]
  have hu1 : dotProduct (uVec ℚ p n) ((Ep ℚ p n)⁻¹ *ᵥ oneVec ℚ n) = -1 := by
    rw [skew_dot_swap hskew, h1u]
  have huu : dotProduct (uVec ℚ p n) ((Ep ℚ p n)⁻¹ *ᵥ uVec ℚ p n) = 0 := by
    rw [hu]; simp [uVec, dotProduct_single]
  have hu0 : ((Ep ℚ p n)⁻¹ *ᵥ uVec ℚ p n) 0 = 1 := by rw [hu, Pi.single_eq_same]
  have hun : ((Ep ℚ p n)⁻¹ *ᵥ uVec ℚ p n) (Fin.last n) = 0 := by
    rw [hu, Pi.single_eq_of_ne hlast_ne0]
  rw [bordered_minor_r2_zero_last hn1 (Ep ℚ p n) hU _ _ _ _ x y z w _
      (phiMinus_0_1_nm1_entry p n hn1 x y z w),
    hdet, skew_dot_col hskew, skew_dot_col hskew, skew_dot_col hskew, skew_dot_col hskew,
    h11, h1u, hu1, huu, h10, h1n, hu0, hun, h00, h0n, hn0, hnn]
  have hp2 : 2 < p := by have := B.hpn; have := B.hn; omega
  rcases sq_one_pows B.hetap_sq with ⟨he2, he3, he4⟩
  rcases sq_one_pows (chiK_two_sq_rat hp2) with ⟨hc2, hc3, hc4⟩
  unfold gram2 gram2Scaled det4 det3 det2
  ring_nf
  simp (config := { failIfUnchanged := false }) only [he4, he3, he2, hc4, hc3, hc2]
  ring

set_option linter.unusedSimpArgs false in
/-- **Theorem 1.8(vi), `p ≡ 1 (mod 4)`** (Sun's Conjecture `4.7`):
`det [Φ_1^-(j, k)]_{0 ≤ j, k ≤ n}`. -/
theorem thm_1_8_vi_mod1 {p n : ℕ} [Fact p.Prime] (B : ToeplitzBridgeMod1 p n) (x y z w : ℚ) :
    (PhiMinus p 1 0 (n + 1) x y z w).det =
      ((p : ℚ) * B.bp' - B.ap') * (w * (1 - x) + (y + 1) * (z + 1)) +
        (p : ℚ) * (w * x - (y + 1) * z +
          chiK ℚ p 2 * (B.bp' - B.ap') * ((w + 1) * x - y * z)) := by
  have hn0 : 0 < n := by have := B.hn; omega
  rcases thm_1_4_mod1 B with
    ⟨hU, hdet, hsymm, hu, h11, _, h1n, _, _, _, _, _, _, _, _, _, hup_n, h1_up, hup_up⟩
  have hcol0 : ∀ j : Fin (n + 1),
      PhiMinus p 1 0 (n + 1) x y z w j 0 =
        uPlusVec ℚ p n j + oneVec ℚ n j * x + uVec ℚ p n j * y := by
    intro j
    simp only [PhiMinus, uPlusVec, oneVec, uVec, of_apply, Fin.val_zero, Nat.cast_zero,
      zero_add, sub_zero, mul_zero, chiK_zero, add_zero]
    ring
  have hcolSucc : ∀ (j : Fin (n + 1)) (l : Fin n),
      PhiMinus p 1 0 (n + 1) x y z w j l.succ =
        Ep ℚ p n j l.castSucc + oneVec ℚ n j * x + uVec ℚ p n j * y +
          oneVec ℚ n j * uPlusVec ℚ p n l.castSucc * z +
          uVec ℚ p n j * uPlusVec ℚ p n l.castSucc * w := by
    intro j l
    simp only [PhiMinus, Ep, oneVec, uVec, uPlusVec, of_apply, Fin.val_succ, Fin.val_castSucc,
      zero_add, chiK_mul]
    push_cast
    ring_nf
  have hup0 : uPlusVec ℚ p n 0 = 1 := by simp [uPlusVec]
  rw [cyclic_col_shift_rank3_reduction (Ep ℚ p n) hU (oneVec ℚ n) (uVec ℚ p n) (uPlusVec ℚ p n)
      (fun _ => rfl) hu hup0 hn0 x y z w _ hcol0 hcolSucc,
    neg_one_pow_mod1 B.hpn B.hp_mod, one_mul, hdet,
    symm_dot_swap hsymm (oneVec ℚ n) (uPlusVec ℚ p n),
    h11, h1_up, hup_up, h1n, hup_n]
  have hap0 : B.ap' ≠ 0 := ne_of_gt B.hap'
  have hp2 : 2 < p := by have := B.hpn; have := B.hn; omega
  rcases pell_pows B.hpell' with ⟨ha2, ha3, ha4, ha5, ha6⟩
  rcases sq_one_pows (chiK_two_sq_rat hp2) with ⟨hc2, hc3, hc4⟩
  unfold gram1 gram1Scaled det3 det2
  field_simp [hap0]
  ring_nf
  simp (config := { failIfUnchanged := false }) only [ha6, ha5, ha4, ha3, ha2, hc4, hc3, hc2]
  ring

set_option linter.unusedSimpArgs false in
/-- **Theorem 1.8(vi), `p ≡ 3 (mod 4)`** (Sun's Conjecture `4.7`):
`det [Φ_1^-(j, k)]_{0 ≤ j, k ≤ n}`. -/
theorem thm_1_8_vi_mod3 {p n : ℕ} [Fact p.Prime] (B : ToeplitzBridgeMod3 p n) (x y z w : ℚ) :
    (PhiMinus p 1 0 (n + 1) x y z w).det =
      1 - chiK ℚ p 2 * (p : ℚ) * x + w + y + ((p : ℚ) * chiK ℚ p 2 * B.etap - 1) * z +
        ((p : ℚ) * chiK ℚ p 2 * (1 + B.etap) - 1) * (y * z - w * x) := by
  have hn0 : 0 < n := by have := B.hn; omega
  rcases thm_1_3_mod3 B with
    ⟨hU, hdet, hskew, hu, h11, _, _, _, h1n, _, _, _, _, _, _, hup_n, h1_up, hup_up⟩
  have hcol0 : ∀ j : Fin (n + 1),
      PhiMinus p 1 0 (n + 1) x y z w j 0 =
        uPlusVec ℚ p n j + oneVec ℚ n j * x + uVec ℚ p n j * y := by
    intro j
    simp only [PhiMinus, uPlusVec, oneVec, uVec, of_apply, Fin.val_zero, Nat.cast_zero,
      zero_add, sub_zero, mul_zero, chiK_zero, add_zero]
    ring
  have hcolSucc : ∀ (j : Fin (n + 1)) (l : Fin n),
      PhiMinus p 1 0 (n + 1) x y z w j l.succ =
        Ep ℚ p n j l.castSucc + oneVec ℚ n j * x + uVec ℚ p n j * y +
          oneVec ℚ n j * uPlusVec ℚ p n l.castSucc * z +
          uVec ℚ p n j * uPlusVec ℚ p n l.castSucc * w := by
    intro j l
    simp only [PhiMinus, Ep, oneVec, uVec, uPlusVec, of_apply, Fin.val_succ, Fin.val_castSucc,
      zero_add, chiK_mul]
    push_cast
    ring_nf
  have hup0 : uPlusVec ℚ p n 0 = 1 := by simp [uPlusVec]
  rw [cyclic_col_shift_rank3_reduction (Ep ℚ p n) hU (oneVec ℚ n) (uVec ℚ p n) (uPlusVec ℚ p n)
      (fun _ => rfl) hu hup0 hn0 x y z w _ hcol0 hcolSucc,
    neg_one_pow_mod3 B.hpn B.hp_mod, hdet,
    skew_dot_swap hskew (oneVec ℚ n) (uPlusVec ℚ p n),
    h11, h1_up, hup_up, h1n, hup_n]
  rcases sq_one_pows B.hetap_sq with ⟨he2, he3, he4⟩
  unfold gram1 gram1Scaled det3 det2
  ring_nf
  simp (config := { failIfUnchanged := false }) only [he4, he3, he2]
  ring

set_option linter.unusedSimpArgs false in
/-- **Theorem 1.8(vii), `p ≡ 1 (mod 4)`** (Sun's Conjecture `4.8`):
`det [Φ_1^-(j, k)]_{0 ≤ j, k ≤ n - 1}`. -/
theorem thm_1_8_vii_mod1 {p n : ℕ} [Fact p.Prime] (B : ToeplitzBridgeMod1 p n) (x y z w : ℚ) :
    (PhiMinus p 1 0 n x y z w).det =
      ((p : ℚ) * B.bp' - B.ap') * ((w + 1) * x - y * z) +
        chiK ℚ p 2 * (w * x - (y + 1) * z) +
        chiK ℚ p 2 * (B.bp' - B.ap') * (w * (1 - x) + (y + 1) * (z + 1)) := by
  have hn1 : 1 ≤ n := by have := B.hn; omega
  have hlast_ne1 : Fin.last n ≠ finOne hn1 := by
    intro h; have := B.hn; have : n = 1 := congrArg Fin.val h; omega
  rcases thm_1_4_mod1 B with
    ⟨hU, hdet, hsymm, hu, h11, h10, h1n, _, _, _, _, _, hn0, _, _, _, _, _, _⟩
  have huM1 := Ep_inv_mulVec_uM1 hn1 hU
  have h1_uM1 : dotProduct (oneVec ℚ n) ((Ep ℚ p n)⁻¹ *ᵥ uM1 p n) = 1 := by
    rw [huM1]; simp [oneVec, dotProduct_single]
  have hu_1 : dotProduct (uVec ℚ p n) ((Ep ℚ p n)⁻¹ *ᵥ oneVec ℚ n) = 1 := by
    rw [symm_dot_swap hsymm, hu]; simp [oneVec, dotProduct_single]
  have hu_uM1 : dotProduct (uVec ℚ p n) ((Ep ℚ p n)⁻¹ *ᵥ uM1 p n) = 1 := by
    rw [huM1]; simp [uVec, finOne, dotProduct_single]
  have hu0 : ((Ep ℚ p n)⁻¹ *ᵥ uVec ℚ p n) 0 = 1 := by rw [hu, Pi.single_eq_same]
  have huM1_n : ((Ep ℚ p n)⁻¹ *ᵥ uM1 p n) (Fin.last n) = 0 := by
    rw [huM1, Pi.single_eq_of_ne hlast_ne1]
  have hsign : (-1 : ℚ) ^ (((0 : Fin (n + 1)) : ℕ) + (Fin.last n : ℕ)) = 1 := by
    simp [neg_one_pow_mod1 B.hpn B.hp_mod]
  rw [phiMinus_1_0_n_eq, bordered_minor_r1 (Ep ℚ p n) hU, hsign, one_mul, hdet,
    symm_dot_col hsymm, symm_dot_col hsymm,
    h11, h1_uM1, hu_1, hu_uM1, h10, hu0, h1n, huM1_n, hn0]
  have hap0 : B.ap' ≠ 0 := ne_of_gt B.hap'
  have hp2 : 2 < p := by have := B.hpn; have := B.hn; omega
  rcases pell_pows B.hpell' with ⟨ha2, ha3, ha4, ha5, ha6⟩
  rcases sq_one_pows (chiK_two_sq_rat hp2) with ⟨hc2, hc3, hc4⟩
  unfold gram1 gram1Scaled det3 det2
  field_simp [hap0]
  ring_nf
  simp (config := { failIfUnchanged := false }) only [ha6, ha5, ha4, ha3, ha2, hc4, hc3, hc2]
  ring

set_option linter.unusedSimpArgs false in
/-- **Theorem 1.8(vii), `p ≡ 3 (mod 4)`** (Sun's Conjecture `4.8`):
`det [Φ_1^-(j, k)]_{0 ≤ j, k ≤ n - 1}`. -/
theorem thm_1_8_vii_mod3 {p n : ℕ} [Fact p.Prime] (B : ToeplitzBridgeMod3 p n) (x y z w : ℚ) :
    (PhiMinus p 1 0 n x y z w).det =
      x - chiK ℚ p 2 * (w + y - z + 1) - B.etap * z +
        (1 + B.etap - chiK ℚ p 2) * (w * x - y * z) := by
  have hn1 : 1 ≤ n := by have := B.hn; omega
  have hlast_ne1 : Fin.last n ≠ finOne hn1 := by
    intro h; have := B.hn; have : n = 1 := congrArg Fin.val h; omega
  rcases thm_1_3_mod3 B with
    ⟨hU, hdet, hskew, hu, h11, h10, _, _, h1n, _, _, _, h0n, _, _, _, _, _⟩
  have hn0 : (Ep ℚ p n)⁻¹ (Fin.last n) 0 = chiK ℚ p 2 := by
    rw [skew_entry_swap hskew (Fin.last n) 0, h0n, neg_neg]
  have huM1 := Ep_inv_mulVec_uM1 hn1 hU
  have h1_uM1 : dotProduct (oneVec ℚ n) ((Ep ℚ p n)⁻¹ *ᵥ uM1 p n) = 1 := by
    rw [huM1]; simp [oneVec, dotProduct_single]
  have hu_1 : dotProduct (uVec ℚ p n) ((Ep ℚ p n)⁻¹ *ᵥ oneVec ℚ n) = -1 := by
    rw [skew_dot_swap hskew, hu]; simp [oneVec, dotProduct_single]
  have hu_uM1 : dotProduct (uVec ℚ p n) ((Ep ℚ p n)⁻¹ *ᵥ uM1 p n) = 1 := by
    rw [huM1]; simp [uVec, finOne, dotProduct_single]
  have hu0 : ((Ep ℚ p n)⁻¹ *ᵥ uVec ℚ p n) 0 = 1 := by rw [hu, Pi.single_eq_same]
  have huM1_n : ((Ep ℚ p n)⁻¹ *ᵥ uM1 p n) (Fin.last n) = 0 := by
    rw [huM1, Pi.single_eq_of_ne hlast_ne1]
  have hsign : (-1 : ℚ) ^ (((0 : Fin (n + 1)) : ℕ) + (Fin.last n : ℕ)) = -1 := by
    simp [neg_one_pow_mod3 B.hpn B.hp_mod]
  rw [phiMinus_1_0_n_eq, bordered_minor_r1 (Ep ℚ p n) hU, hsign, hdet,
    skew_dot_col hskew, skew_dot_col hskew,
    h11, h1_uM1, hu_1, hu_uM1, h10, hu0, h1n, huM1_n, hn0]
  rcases sq_one_pows B.hetap_sq with ⟨he2, he3, he4⟩
  unfold gram1 gram1Scaled det3 det2
  ring_nf
  simp (config := { failIfUnchanged := false }) only [he4, he3, he2]
  ring

set_option linter.unusedSimpArgs false in
/-- **Theorem 1.8(viii), `p ≡ 1 (mod 4)`** (Sun's Conjecture `4.9`):
`det [Φ_1^-(j, k)]_{1 ≤ j, k ≤ n}`. -/
theorem thm_1_8_viii_mod1 {p n : ℕ} [Fact p.Prime] (B : ToeplitzBridgeMod1 p n) (x y z w : ℚ) :
    (PhiMinus p 1 1 n x y z w).det =
      chiK ℚ p 2 * (((p : ℚ) - 1) / 2) * ((y + 1) * z - w * x) +
        ((p : ℚ) * B.bp' - B.ap') * ((w + 1) * x - y * z) +
        chiK ℚ p 2 * (B.bp' - B.ap') * (w * (1 - x) + (y + 1) * (z + 1)) := by
  have hlast_ne0 : (Fin.last n) ≠ 0 := by
    intro h; have := B.hn; have : n = 0 := congrArg Fin.val h; omega
  rcases thm_1_4_mod1 B with
    ⟨hU, hdet, hsymm, hu, h11, h10, h1n, _, _, _, _, _, hn0, _, _, hup0, _, h1_up, _⟩
  have h1u : dotProduct (oneVec ℚ n) ((Ep ℚ p n)⁻¹ *ᵥ uVec ℚ p n) = 1 := by
    rw [hu]; simp [oneVec, dotProduct_single]
  have hup_1 : dotProduct (uPlusVec ℚ p n) ((Ep ℚ p n)⁻¹ *ᵥ oneVec ℚ n) =
      1 - (p : ℚ) / B.ap' := by
    rw [symm_dot_swap hsymm, h1_up]
  have hup_u : dotProduct (uPlusVec ℚ p n) ((Ep ℚ p n)⁻¹ *ᵥ uVec ℚ p n) = 1 := by
    rw [hu]; simp [uPlusVec, dotProduct_single]
  have hun : ((Ep ℚ p n)⁻¹ *ᵥ uVec ℚ p n) (Fin.last n) = 0 := by
    rw [hu, Pi.single_eq_of_ne hlast_ne0]
  have hsign : (-1 : ℚ) ^ (((0 : Fin (n + 1)) : ℕ) + (Fin.last n : ℕ)) = 1 := by
    simp [neg_one_pow_mod1 B.hpn B.hp_mod]
  rw [phiMinus_1_1_n_eq, bordered_minor_r1 (Ep ℚ p n) hU, hsign, one_mul, hdet,
    symm_dot_col hsymm, symm_dot_col hsymm,
    h11, h1u, hup_1, hup_u, h10, hup0, h1n, hun, hn0]
  have hap0 : B.ap' ≠ 0 := ne_of_gt B.hap'
  have hp2 : 2 < p := by have := B.hpn; have := B.hn; omega
  rcases pell_pows B.hpell' with ⟨ha2, ha3, ha4, ha5, ha6⟩
  rcases sq_one_pows (chiK_two_sq_rat hp2) with ⟨hc2, hc3, hc4⟩
  unfold gram1 gram1Scaled det3 det2
  field_simp [hap0]
  ring_nf
  simp (config := { failIfUnchanged := false }) only [ha6, ha5, ha4, ha3, ha2, hc4, hc3, hc2]
  ring

set_option linter.unusedSimpArgs false in
/-- **Theorem 1.8(viii), `p ≡ 3 (mod 4)`** (Sun's Conjecture `4.9`):
`det [Φ_1^-(j, k)]_{1 ≤ j, k ≤ n}`. -/
theorem thm_1_8_viii_mod3 {p n : ℕ} [Fact p.Prime] (B : ToeplitzBridgeMod3 p n) (x y z w : ℚ) :
    (PhiMinus p 1 1 n x y z w).det =
      (w + 1) * x - y * z + chiK ℚ p 2 * ((y + 1) * (z - 1) - w * (x + 1)) +
        B.etap * (((p : ℚ) + 1) / 2) * (w * x - (y + 1) * z) := by
  have hlast_ne0 : (Fin.last n) ≠ 0 := by
    intro h; have := B.hn; have : n = 0 := congrArg Fin.val h; omega
  rcases thm_1_3_mod3 B with
    ⟨hU, hdet, hskew, hu, h11, h10, _, _, h1n, _, _, _, h0n, _, hup0, _, h1_up, _⟩
  have hn0 : (Ep ℚ p n)⁻¹ (Fin.last n) 0 = chiK ℚ p 2 := by
    rw [skew_entry_swap hskew (Fin.last n) 0, h0n, neg_neg]
  have h1u : dotProduct (oneVec ℚ n) ((Ep ℚ p n)⁻¹ *ᵥ uVec ℚ p n) = 1 := by
    rw [hu]; simp [oneVec, dotProduct_single]
  have hup_1 : dotProduct (uPlusVec ℚ p n) ((Ep ℚ p n)⁻¹ *ᵥ oneVec ℚ n) =
      (p : ℚ) * chiK ℚ p 2 * B.etap - 1 := by
    rw [skew_dot_swap hskew, h1_up]; ring
  have hup_u : dotProduct (uPlusVec ℚ p n) ((Ep ℚ p n)⁻¹ *ᵥ uVec ℚ p n) = 1 := by
    rw [hu]; simp [uPlusVec, dotProduct_single]
  have hun : ((Ep ℚ p n)⁻¹ *ᵥ uVec ℚ p n) (Fin.last n) = 0 := by
    rw [hu, Pi.single_eq_of_ne hlast_ne0]
  have hsign : (-1 : ℚ) ^ (((0 : Fin (n + 1)) : ℕ) + (Fin.last n : ℕ)) = -1 := by
    simp [neg_one_pow_mod3 B.hpn B.hp_mod]
  rw [phiMinus_1_1_n_eq, bordered_minor_r1 (Ep ℚ p n) hU, hsign, hdet,
    skew_dot_col hskew, skew_dot_col hskew,
    h11, h1u, hup_1, hup_u, h10, hup0, h1n, hun, hn0,
    nat_n_eq_p_sub_one_div_two B.hpn]
  have hp2 : 2 < p := by have := B.hpn; have := B.hn; omega
  rcases sq_one_pows B.hetap_sq with ⟨he2, he3, he4⟩
  rcases sq_one_pows (chiK_two_sq_rat hp2) with ⟨hc2, hc3, hc4⟩
  unfold gram1 gram1Scaled det3 det2
  ring_nf
  simp (config := { failIfUnchanged := false }) only [he4, he3, he2, hc4, hc3, hc2]
  ring

end Theorem1_8_ToeplitzAndChapman

/-! ## Theorem 1.9: Resolution of Ren & Sun's Conjecture 1.1 and Exact Closed Form of `d_p` -/

section Theorem1_9_RenSun

set_option linter.unusedSimpArgs false in
/-- **Theorem 1.9, `p ≡ 1 (mod 4)`** (Ren & Sun's Conjecture `1.1`, `arXiv:2507.18589`,
with **Exact Closed Form `d_p = ((p + 1)/2) a_p' - p b_p' ∈ ℤ`**, eqs. `(1.21)–(1.22)`):
integrality of `d_p` is proved in `dp_integrality`. -/
theorem thm_1_9_ren_sun_new_dp_mod1 {p n : ℕ} [Fact p.Prime] (B : ToeplitzBridgeMod1 p n)
    (x : ℚ) :
    let dp : ℚ := (((p : ℚ) + 1) / 2) * B.ap' - (p : ℚ) * B.bp'
    (RenSunMatrix p n x).det =
      chiK ℚ p 2 * (B.ap' - (((p : ℚ) + 1) / 2) * B.bp') + dp * x := by
  intro dp
  have hn1 : 1 ≤ n := by have := B.hn; omega
  rcases thm_1_4_mod1 B with
    ⟨hU, hdet, hsymm, _, h11, h10, _, h11_row, _, _, _, _, _, h01, _, _, _, _, _⟩
  have hsign : (-1 : ℚ) ^ (((finOne hn1 : Fin (n + 1)) : ℕ) + ((0 : Fin (n + 1)) : ℕ)) = -1 := by
    simp [finOne]
  rw [renSunMatrix_eq_mod1 hn1 B.hp_mod x,
    bordered_minor_r1 (Ep ℚ p n) hU, hsign, hdet,
    Matrix.mulVec_zero, dotProduct_zero, zero_dotProduct, Pi.zero_apply,
    symm_dot_col hsymm, h11, h11_row, h10, h01]
  dsimp only [dp]
  have hap0 : B.ap' ≠ 0 := ne_of_gt B.hap'
  have hp2 : 2 < p := by have := B.hpn; have := B.hn; omega
  rcases pell_pows B.hpell' with ⟨ha2, ha3, ha4, ha5, ha6⟩
  rcases sq_one_pows (chiK_two_sq_rat hp2) with ⟨hc2, hc3, hc4⟩
  unfold gram1 gram1Scaled det3 det2
  field_simp [hap0]
  ring_nf
  simp (config := { failIfUnchanged := false }) only [ha6, ha5, ha4, ha3, ha2, hc4, hc3, hc2]
  ring

set_option linter.unusedSimpArgs false in
/-- **Theorem 1.9, `p ≡ 3 (mod 4)`** (Ren & Sun's Conjecture `1.1`, character form):
`det C_p(x) = -χ(2) + (2 χ(2) η_p - (p - 1)/2) x`. -/
theorem thm_1_9_ren_sun_mod3 {p n : ℕ} [Fact p.Prime] (B : ToeplitzBridgeMod3 p n) (x : ℚ) :
    (RenSunMatrix p n x).det =
      -chiK ℚ p 2 + (2 * chiK ℚ p 2 * B.etap - ((p : ℚ) - 1) / 2) * x := by
  have hn1 : 1 ≤ n := by have := B.hn; omega
  rcases thm_1_3_mod3 B with
    ⟨hU, hdet, hskew, _, h11, h10, h11_row, _, _, h00, _, h01, _, _, _, _, _, _⟩
  let tildeOne : Fin (n + 1) → ℚ := oneVec ℚ n - (2 : ℚ) • Pi.single 0 1
  have h1_tilde : dotProduct (oneVec ℚ n) ((Ep ℚ p n)⁻¹ *ᵥ tildeOne) = -2 * B.etap := by
    dsimp only [tildeOne]
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      h11, skew_dot_swap hskew (Pi.single 0 1) (oneVec ℚ n), single_dotProduct, one_mul, h10]
    ring
  have htilde_0 : ((Ep ℚ p n)⁻¹ *ᵥ tildeOne) 0 = -B.etap := by
    dsimp only [tildeOne]
    have he00 : ((Ep ℚ p n)⁻¹ *ᵥ Pi.single 0 (1 : ℚ)) 0 = (Ep ℚ p n)⁻¹ 0 0 := by
      simp [mulVec, dotProduct_single]
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      he00, h10, h00]
    ring
  have hsign : (-1 : ℚ) ^ (((finOne hn1 : Fin (n + 1)) : ℕ) + ((0 : Fin (n + 1)) : ℕ)) = -1 := by
    simp [finOne]
  rw [renSunMatrix_det_eq_mod3 hn1 B.hp_mod x,
    bordered_minor_r1 (Ep ℚ p n) hU, hsign, hdet,
    Matrix.mulVec_zero, dotProduct_zero, zero_dotProduct, Pi.zero_apply,
    skew_dot_col hskew, h1_tilde, h11_row, htilde_0, h01,
    nat_n_eq_p_sub_one_div_two B.hpn]
  rcases sq_one_pows B.hetap_sq with ⟨he2, he3, he4⟩
  unfold gram1 gram1Scaled det3 det2
  ring_nf
  simp (config := { failIfUnchanged := false }) only [he4, he3, he2]
  ring

/-- **Theorem 1.9, `p ≡ 3 (mod 4)`** (Ren & Sun's Conjecture `1.1`, `(-1)^((p - 3) / 4)` form,
eq. `(1.21)`):
`det C_p(x) = (-1)^((p - 3)/4) + (2 χ(2) η_p - (p - 1)/2) x`. -/
theorem thm_1_9_ren_sun_mod3_pow {p n : ℕ} [Fact p.Prime] (B : ToeplitzBridgeMod3 p n) (x : ℚ) :
    (RenSunMatrix p n x).det =
      (-1 : ℚ) ^ ((p - 3) / 4) + (2 * chiK ℚ p 2 * B.etap - ((p : ℚ) - 1) / 2) * x := by
  rw [thm_1_9_ren_sun_mod3 B x, ← neg_chiK_two_eq_pow_mod3 p B.hp_mod]

end Theorem1_9_RenSun

/-! ## Unconditional Small-Prime Matrix Verifications (`p = 5`, `p = 7`)

Concrete zero-hypothesis `Matrix.det` polynomial evaluations over `ℚ` directly verifying
the definitions of `PhiPlus`, `PhiMinus`, and `RenSunMatrix` against our closed-form theorems
at `p = 5` (`n = 2`, `a_5 = b_5 = 1/2`, `a_5' = b_5' = 2`, `n_5 = 1`, `d_5 = -4`) and
`p = 7` (`n = 3`, `η_7 = 1`).
-/

section UnconditionalSmallPrimeVerifications

instance fact_prime_5 : Fact (Nat.Prime 5) := ⟨by decide⟩

instance fact_prime_7 : Fact (Nat.Prime 7) := ⟨by decide⟩

private lemma chiK_5_vals :
    chiK ℚ 5 (-1) = 1 ∧ chiK ℚ 5 0 = 0 ∧ chiK ℚ 5 1 = 1 ∧
    chiK ℚ 5 2 = -1 ∧ chiK ℚ 5 3 = -1 ∧ chiK ℚ 5 4 = 1 := by
  unfold chiK
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact_mod_cast (by decide : legendreSym 5 _ = _)

private lemma chiK_7_vals :
    chiK ℚ 7 (-2) = -1 ∧ chiK ℚ 7 (-1) = -1 ∧ chiK ℚ 7 0 = 0 ∧
    chiK ℚ 7 1 = 1 ∧ chiK ℚ 7 2 = 1 ∧ chiK ℚ 7 3 = -1 := by
  unfold chiK
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact_mod_cast (by decide : legendreSym 7 _ = _)

/-- Unconditional verification of our **new `p ≡ 1 (mod 4)` Theorem 1.6(v)** at `p = 5` (`n = 2`,
`a_5 = b_5 = 1/2`, `χ(2) = -1`, `α_5 = -4`, `β_5 = -2`, `β_5 - α_5 = 2`, `2^{2-3} = 1/2`). -/
theorem unconditional_p5_new_thm_1_6_v (x y z w : ℚ) :
    (PhiPlus 5 (-1) 0 2 x y z w).det =
      (-1 : ℚ) * (1 / 2) *
        ((-4) * x + (-2) * (w + y + z + 1) + 2 * (y * z - w * x)) := by
  rcases chiK_5_vals with ⟨hm1, h0, h1, _, _, _⟩
  rw [Matrix.det_fin_two]
  simp only [PhiPlus, of_apply, Fin.val_zero, Fin.val_one]
  norm_num [hm1, h0, h1]
  ring

/-- Unconditional verification of **Theorem 1.7(ii) (`n_5 = 1`)** at `p = 5` (`n = 2`,
`a_5 = b_5 = 1/2`, `χ(2) = -1`, `n_5 = 1`, `c_w = -1/2`). -/
theorem unconditional_p5_thm_1_7_ii_np (x y z w : ℚ) :
    (PhiPlus 5 1 1 2 x y z w).det =
      (-1 : ℚ) * 2 *
        ((3 / 2) * x + (-1 / 2) * w + 2 * (1 : ℚ) * (y * z - w * x) +
          (-1 / 2) * (y + z + 1) + 1) := by
  rcases chiK_5_vals with ⟨_, _, h1, h2, h3, h4⟩
  have h5 : chiK ℚ 5 5 = 0 := chiK_eq_zero_of_dvd ℚ 5 ⟨1, by ring⟩
  rw [Matrix.det_fin_two]
  simp only [PhiPlus, of_apply, Fin.val_zero, Fin.val_one]
  norm_num [h1, h2, h3, h4, h5]
  ring

/-- Unconditional verification of **Theorem 1.9 (`d_5 = 1`)** at `p = 5` (`n = 2`,
`a_5' = 2, b_5' = 1`, `χ(2) = -1`, `d_5 = 3 · 2 - 5 · 1 = 1`). -/
theorem unconditional_p5_ren_sun (x : ℚ) :
    (RenSunMatrix 5 2 x).det = 1 + x := by
  rcases chiK_5_vals with ⟨_, h0, h1, h2, _, _⟩
  rw [Matrix.det_fin_two]
  simp only [RenSunMatrix, of_apply, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]
  norm_num [h0, h1, h2]
  ring

/-- Unconditional verification of **Robin Chapman's 2003 Conjecture** and **Theorem 1.8(iii)**
at `p = 7` (`n = 3`, `n - 1 = 2`). -/
theorem unconditional_p7_chapman_and_conj_3_3 (x y z w : ℚ) :
    (PhiMinus 7 0 0 2 x y z w).det = w * x + (1 + y) * (1 - z) := by
  rcases chiK_7_vals with ⟨_, hm1, h0, h1, _, _⟩
  rw [Matrix.det_fin_two]
  simp only [PhiMinus, of_apply, Fin.val_zero, Fin.val_one]
  norm_num [hm1, h0, h1]
  ring

/-- Unconditional verification of **Theorem 1.9 (Ren–Sun Conjecture `1.1`)** at `p = 7`
(`n = 3`, `χ(2) = 1`, `η_7 = 1`, `(-1)^((7-3)/4) = -1`, `2 · 1 · 1 - 3 = -1`). -/
theorem unconditional_p7_ren_sun (x : ℚ) :
    (RenSunMatrix 7 3 x).det = -1 - x := by
  rcases chiK_7_vals with ⟨_, hm1, h0, h1, h2, h3⟩
  rw [Matrix.det_fin_three]
  have v2 : ((2 : Fin 3) : ℕ) = 2 := rfl
  simp only [RenSunMatrix, of_apply, Fin.val_zero, Fin.val_one, v2, ↓reduceIte,
    one_ne_zero, (by decide : (2 : ℕ) ≠ 0)]
  norm_num [hm1, h0, h1, h2, h3]
  ring

end UnconditionalSmallPrimeVerifications

end LegendreDeterminants
