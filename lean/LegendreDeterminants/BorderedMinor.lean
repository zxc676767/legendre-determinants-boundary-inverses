module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

/-!
# Universal Bordered-Minor Reduction Identity (Theorem 1.1)

This module gives a complete, self-contained matrix-level proof in Lean 4 + Mathlib4 of
**Theorem 1.1** (`thm:bordered-minor` in the paper) for arbitrary remaining matrix dimension `N`,
arbitrary deletion rank `r` (total matrix dimension `N + r`), and any commutative ring `R`
(when `[Invertible A]`) or field `K` (when `IsUnit A.det`), together with the explicit
`r = 0`, `r = 1`, `r = 2`, and cyclic rank-`3` specializations used in Section 6.
-/

namespace LegendreDeterminants

open Matrix BigOperators

section GramOperators

variable {R : Type*} [CommRing R]

/-- Explicit `2 × 2` determinant formula over any commutative ring. -/
def det2 (a11 a12 a21 a22 : R) : R :=
  a11 * a22 - a12 * a21

/-- Explicit `3 × 3` determinant formula over any commutative ring. -/
def det3 (a11 a12 a13 a21 a22 a23 a31 a32 a33 : R) : R :=
  a11 * det2 a22 a23 a32 a33
  - a12 * det2 a21 a23 a31 a33
  + a13 * det2 a21 a22 a31 a32

/-- Explicit `4 × 4` determinant formula over any commutative ring. -/
def det4
    (a11 a12 a13 a14
     a21 a22 a23 a24
     a31 a32 a33 a34
     a41 a42 a43 a44 : R) : R :=
  a11 * det3 a22 a23 a24 a32 a33 a34 a42 a43 a44
  - a12 * det3 a21 a23 a24 a31 a33 a34 a41 a43 a44
  + a13 * det3 a21 a22 a24 a31 a32 a34 a41 a42 a44
  - a14 * det3 a21 a22 a23 a31 a32 a33 a41 a42 a43

/-- Scaled `r = 0` Gram determinant `det (d * I_2 + (V^T (d A⁻¹) U) C)`. -/
def gram0Scaled (d vu11 vu12 vu21 vu22 x y z w : R) : R :=
  det2
    (d + vu11 * x + vu12 * y) (vu11 * z + vu12 * w)
    (vu21 * x + vu22 * y)     (d + vu21 * z + vu22 * w)

/-- Unscaled `r = 0` Gram determinant `det (I_2 + (V^T A⁻¹ U) C)` from Theorem 1.1 (`I = J = ∅`). -/
def gram0 (a11 a12 a21 a22 x y z w : R) : R :=
  gram0Scaled 1 a11 a12 a21 a22 x y z w

/-- Scaled `r = 1` bordered Gram determinant (`3 × 3`) from Theorem 1.1 (`|I| = |J| = 1`). -/
def gram1Scaled (d vu11 vu12 vu21 vu22 vp1 vp2 qu1 qu2 qp x y z w : R) : R :=
  det3
    (d + vu11 * x + vu12 * y) (vu11 * z + vu12 * w) vp1
    (vu21 * x + vu22 * y)     (d + vu21 * z + vu22 * w) vp2
    (qu1 * x + qu2 * y)       (qu1 * z + qu2 * w) qp

/-- Unscaled `r = 1` bordered Gram determinant (`3 × 3`) from Theorem 1.1 (`|I| = |J| = 1`). -/
def gram1 (a11 a12 a21 a22 p1 p2 q1 q2 h x y z w : R) : R :=
  gram1Scaled 1 a11 a12 a21 a22 p1 p2 q1 q2 h x y z w

/-- Scaled `r = 2` bordered Gram determinant (`4 × 4`) from Theorem 1.1 (`|I| = |J| = 2`). -/
def gram2Scaled
    (d vu11 vu12 vu21 vu22
     vp11 vp12 vp21 vp22
     qu11 qu12 qu21 qu22
     qp11 qp12 qp21 qp22
     x y z w : R) : R :=
  det4
    (d + vu11 * x + vu12 * y) (vu11 * z + vu12 * w) vp11 vp12
    (vu21 * x + vu22 * y)     (d + vu21 * z + vu22 * w) vp21 vp22
    (qu11 * x + qu12 * y)     (qu11 * z + qu12 * w) qp11 qp12
    (qu21 * x + qu22 * y)     (qu21 * z + qu22 * w) qp21 qp22

/-- Unscaled `r = 2` bordered Gram determinant (`4 × 4`) from Theorem 1.1 (`|I| = |J| = 2`). -/
def gram2
    (a11 a12 a21 a22
     p11 p12 p21 p22
     q11 q12 q21 q22
     h11 h12 h21 h22
     x y z w : R) : R :=
  gram2Scaled 1 a11 a12 a21 a22 p11 p12 p21 p22 q11 q12 q21 q22 h11 h12 h21 h22 x y z w

lemma det_fin2_eq_det2 (M : Matrix (Fin 2) (Fin 2) R) :
    M.det = det2 (M 0 0) (M 0 1) (M 1 0) (M 1 1) := by
  rw [Matrix.det_fin_two]; rfl

lemma det_fin3_eq_det3 (M : Matrix (Fin 3) (Fin 3) R) :
    M.det = det3 (M 0 0) (M 0 1) (M 0 2)
                 (M 1 0) (M 1 1) (M 1 2)
                 (M 2 0) (M 2 1) (M 2 2) := by
  rw [Matrix.det_fin_three]
  unfold det3 det2
  ring

lemma det_fin4_eq_det4 (M : Matrix (Fin 4) (Fin 4) R) :
    M.det = det4 (M 0 0) (M 0 1) (M 0 2) (M 0 3)
                 (M 1 0) (M 1 1) (M 1 2) (M 1 3)
                 (M 2 0) (M 2 1) (M 2 2) (M 2 3)
                 (M 3 0) (M 3 1) (M 3 2) (M 3 3) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Fin.val_zero, pow_zero, one_mul]
  have h1 : (1 : Fin 4).val = 1 := rfl
  have h2 : (2 : Fin 4).val = 2 := rfl
  have h3 : (3 : Fin 4).val = 3 := rfl
  rw [h1, h2, h3, det_fin3_eq_det3, det_fin3_eq_det3, det_fin3_eq_det3, det_fin3_eq_det3]
  unfold det4 det3 det2
  simp only [submatrix_apply]
  have s00 : (0 : Fin 4).succAbove 0 = 1 := rfl
  have s01 : (0 : Fin 4).succAbove 1 = 2 := rfl
  have s02 : (0 : Fin 4).succAbove 2 = 3 := rfl
  have s10 : (1 : Fin 4).succAbove 0 = 0 := rfl
  have s11 : (1 : Fin 4).succAbove 1 = 2 := rfl
  have s12 : (1 : Fin 4).succAbove 2 = 3 := rfl
  have s20 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have s21 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have s22 : (2 : Fin 4).succAbove 2 = 3 := rfl
  have s30 : (3 : Fin 4).succAbove 0 = 0 := rfl
  have s31 : (3 : Fin 4).succAbove 1 = 1 := rfl
  have s32 : (3 : Fin 4).succAbove 2 = 2 := rfl
  have f0 : Fin.succ (0 : Fin 3) = 1 := rfl
  have f1 : Fin.succ (1 : Fin 3) = 2 := rfl
  have f2 : Fin.succ (2 : Fin 3) = 3 := rfl
  simp only [s00, s01, s02, s10, s11, s12, s20, s21, s22, s30, s31, s32, f0, f1, f2]
  ring

end GramOperators

section GeneralBorderedMinor

variable {R : Type*} [CommRing R]

/-- Selection matrix `P_I = [e_{I(0)}, ..., e_{I(r-1)}] ∈ R^{M × r}`. -/
def basisCols {M r : ℕ} (I : Fin r ↪o Fin M) : Matrix (Fin M) (Fin r) R :=
  Matrix.of fun i s => if i = I s then 1 else 0

/-- Selection matrix `Q_Jᵀ ∈ R^{r × M}`. -/
def basisRows {M r : ℕ} (J : Fin r ↪o Fin M) : Matrix (Fin r) (Fin M) R :=
  (basisCols J)ᵀ

/-- Preimage of the first `r` points of `I : Fin (r + 1) ↪o Fin (m + 1)` under
`(I (Fin.last r)).succAbove`. -/
def initOrderEmbFun {m r : ℕ} (I : Fin (r + 1) ↪o Fin (m + 1)) (s : Fin r) : Fin m :=
  ⟨(I s.castSucc).val, by
    have hlt : I s.castSucc < I (Fin.last r) := I.strictMono (Fin.castSucc_lt_last s)
    exact lt_of_lt_of_le hlt (Nat.le_of_lt_succ (I (Fin.last r)).isLt)⟩

def initOrderEmb {m r : ℕ} (I : Fin (r + 1) ↪o Fin (m + 1)) : Fin r ↪o Fin m :=
  OrderEmbedding.ofStrictMono (initOrderEmbFun I) fun a b hab => by
    change (I a.castSucc).val < (I b.castSucc).val
    exact I.strictMono (Fin.castSucc_lt_castSucc_iff.mpr hab)

@[simp]
lemma initOrderEmb_val {m r : ℕ} (I : Fin (r + 1) ↪o Fin (m + 1)) (s : Fin r) :
    ((initOrderEmb I s) : ℕ) = (I s.castSucc : ℕ) := rfl

lemma succAbove_initOrderEmb {m r : ℕ} (I : Fin (r + 1) ↪o Fin (m + 1)) (s : Fin r) :
    (I (Fin.last r)).succAbove (initOrderEmb I s) = I s.castSucc := by
  have hlt : (initOrderEmb I s).castSucc < I (Fin.last r) := by
    rw [Fin.lt_def, Fin.val_castSucc, initOrderEmb_val]
    exact I.strictMono (Fin.castSucc_lt_last s)
  rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
  ext
  exact initOrderEmb_val I s

/-- Recursive minor `M[\widehat{I}, \widehat{J}] ∈ R^{N × N}` obtained from an `(N + r) × (N + r)`
matrix `M` by deleting the `r` ordered rows `I` and `r` ordered columns `J` from largest to smallest. -/
def deletedSubmatrix {N : ℕ} : {r : ℕ} → (M : Matrix (Fin (N + r)) (Fin (N + r)) R) →
    (I J : Fin r ↪o Fin (N + r)) → Matrix (Fin N) (Fin N) R
  | 0, M, _, _ => M
  | r + 1, M, I, J =>
      deletedSubmatrix
        (M.submatrix (I (Fin.last r)).succAbove (J (Fin.last r)).succAbove)
        (initOrderEmb I) (initOrderEmb J)

/-- Single-step Laplace expansion on an `(m + 2) × (m + 2)` matrix bordered by unit column `e_{i₀}`
on the right and negative unit row `-e_{j₀}ᵀ` at the bottom. -/
theorem det_border_one_step {m : ℕ} (B : Matrix (Fin (m + 2)) (Fin (m + 2)) R)
    (i₀ j₀ : Fin (m + 1))
    (hcol : ∀ i : Fin (m + 2), B i (Fin.last (m + 1)) = if i = i₀.castSucc then 1 else 0)
    (hrow : ∀ j : Fin (m + 2), B (Fin.last (m + 1)) j = if j = j₀.castSucc then -1 else 0) :
    B.det = (-1 : R) ^ ((i₀ : ℕ) + (j₀ : ℕ)) *
      ((B.submatrix Fin.castSucc Fin.castSucc).submatrix i₀.succAbove j₀.succAbove).det := by
  rw [Matrix.det_succ_column B (Fin.last (m + 1))]
  rw [Fintype.sum_eq_single i₀.castSucc]
  · simp only [hcol i₀.castSucc, ↓reduceIte, mul_one]
    let B' := B.submatrix i₀.castSucc.succAbove (Fin.last (m + 1)).succAbove
    change (-1 : R) ^ ((i₀.castSucc : ℕ) + (Fin.last (m + 1) : ℕ)) * B'.det = _
    have h1 : i₀.castSucc.succAbove (Fin.last m) = Fin.last (m + 1) := by
      have hle : i₀.castSucc ≤ (Fin.last m).castSucc := by
        simp only [Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_last]
        exact Nat.le_of_lt_succ i₀.isLt
      rw [Fin.succAbove_of_le_castSucc _ _ hle]
      ext
      simp
    rw [Matrix.det_succ_row B' (Fin.last m)]
    rw [Fintype.sum_eq_single j₀]
    · have hB'_entry : B' (Fin.last m) j₀ = -1 := by
        simp only [B', submatrix_apply, h1]
        have h2 : (Fin.last (m + 1)).succAbove j₀ = j₀.castSucc :=
          Fin.succAbove_of_castSucc_lt (Fin.last (m + 1)) j₀ (Fin.castSucc_lt_last j₀)
        simp [h2, hrow j₀.castSucc]
      rw [hB'_entry]
      have hB'_sub : B'.submatrix (Fin.last m).succAbove j₀.succAbove =
          (B.submatrix Fin.castSucc Fin.castSucc).submatrix i₀.succAbove j₀.succAbove := by
        ext a b
        simp only [B', submatrix_apply]
        have ha : i₀.castSucc.succAbove ((Fin.last m).succAbove a) = (i₀.succAbove a).castSucc := by
          rw [Fin.succAbove_of_castSucc_lt (Fin.last m) a (Fin.castSucc_lt_last a)]
          by_cases hlt : a.castSucc < i₀
          · have hlt' : a.castSucc.castSucc < i₀.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hlt
            rw [Fin.succAbove_of_castSucc_lt _ _ hlt', Fin.succAbove_of_castSucc_lt _ _ hlt]
          · have hle : i₀ ≤ a.castSucc := le_of_not_gt hlt
            have hle' : i₀.castSucc ≤ a.castSucc.castSucc := Fin.castSucc_le_castSucc_iff.mpr hle
            rw [Fin.succAbove_of_le_castSucc _ _ hle', Fin.succAbove_of_le_castSucc _ _ hle]
            rfl
        have hb : (Fin.last (m + 1)).succAbove (j₀.succAbove b) = (j₀.succAbove b).castSucc :=
          Fin.succAbove_of_castSucc_lt (Fin.last (m + 1)) _ (Fin.castSucc_lt_last _)
        rw [ha, hb]
      rw [hB'_sub]
      have hsign : (-1 : R) ^ ((i₀.castSucc : ℕ) + (Fin.last (m + 1) : ℕ)) *
          ((-1 : R) ^ ((Fin.last m : ℕ) + (j₀ : ℕ)) * -1) =
          (-1 : R) ^ ((i₀ : ℕ) + (j₀ : ℕ)) := by
        simp only [Fin.val_castSucc, Fin.val_last]
        have hexp : (i₀ : ℕ) + (m + 1) + (m + (j₀ : ℕ)) + 1 =
            ((i₀ : ℕ) + (j₀ : ℕ)) + 2 * (m + 1) := by omega
        calc
          (-1 : R) ^ ((i₀ : ℕ) + (m + 1)) * ((-1 : R) ^ (m + (j₀ : ℕ)) * -1)
              = (-1 : R) ^ ((i₀ : ℕ) + (m + 1) + (m + (j₀ : ℕ)) + 1) := by
                rw [pow_succ, pow_add]; ring
          _ = (-1 : R) ^ (((i₀ : ℕ) + (j₀ : ℕ)) + 2 * (m + 1)) := by rw [hexp]
          _ = (-1 : R) ^ ((i₀ : ℕ) + (j₀ : ℕ)) := by
                rw [pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
      calc
        (-1 : R) ^ ((i₀.castSucc : ℕ) + (Fin.last (m + 1) : ℕ)) *
            ((-1 : R) ^ ((Fin.last m : ℕ) + (j₀ : ℕ)) * -1 *
              ((B.submatrix Fin.castSucc Fin.castSucc).submatrix i₀.succAbove j₀.succAbove).det)
            = ((-1 : R) ^ ((i₀.castSucc : ℕ) + (Fin.last (m + 1) : ℕ)) *
                ((-1 : R) ^ ((Fin.last m : ℕ) + (j₀ : ℕ)) * -1)) *
              ((B.submatrix Fin.castSucc Fin.castSucc).submatrix i₀.succAbove j₀.succAbove).det := by
                ring
        _ = (-1 : R) ^ ((i₀ : ℕ) + (j₀ : ℕ)) *
              ((B.submatrix Fin.castSucc Fin.castSucc).submatrix i₀.succAbove j₀.succAbove).det := by
                rw [hsign]
    · intro j hj
      have hB'_zero : B' (Fin.last m) j = 0 := by
        simp only [B', submatrix_apply, h1]
        have h2 : (Fin.last (m + 1)).succAbove j = j.castSucc :=
          Fin.succAbove_of_castSucc_lt (Fin.last (m + 1)) j (Fin.castSucc_lt_last j)
        have hne : j.castSucc ≠ j₀.castSucc := fun h => hj (Fin.castSucc_injective _ h)
        simp [h2, hrow j.castSucc, hne]
      rw [hB'_zero, mul_zero, zero_mul]
  · intro i hi
    simp [hcol i, hi]

/-- Inductive evaluation of `det [M, P_I; -Q_Jᵀ, 0_r]` for arbitrary `N, r` and ordered `I, J`. -/
theorem det_fromBlocks_bordered {N : ℕ} :
    ∀ {r : ℕ} (M : Matrix (Fin (N + r)) (Fin (N + r)) R) (I J : Fin r ↪o Fin (N + r)),
      (Matrix.fromBlocks M (basisCols I) (-basisRows J) (0 : Matrix (Fin r) (Fin r) R)).det =
        (-1 : R) ^ (∑ s : Fin r, ((I s : ℕ) + (J s : ℕ))) * (deletedSubmatrix M I J).det
  | 0, M, I, J => by
      simp only [Finset.univ_eq_empty, Finset.sum_empty, pow_zero, one_mul, deletedSubmatrix]
      let e : Fin N ⊕ Fin 0 ≃ Fin N := Equiv.sumEmpty (Fin N) (Fin 0)
      rw [← Matrix.det_reindex_self e]
      refine congrArg Matrix.det ?_
      ext i j
      simp [e]
  | r + 1, M, I, J => by
      let m := N + r
      change (Matrix.fromBlocks M (basisCols I) (-basisRows J)
        (0 : Matrix (Fin (r + 1)) (Fin (r + 1)) R)).det = _
      let hlen : (m + 1) + (r + 1) = (m + r) + 2 := by omega
      let e : Fin (m + 1) ⊕ Fin (r + 1) ≃ Fin ((m + r) + 2) :=
        (@finSumFinEquiv (m + 1) (r + 1)).trans (finCongr hlen)
      let B0 : Matrix (Fin (m + 1) ⊕ Fin (r + 1)) (Fin (m + 1) ⊕ Fin (r + 1)) R :=
        Matrix.fromBlocks M (basisCols I) (-basisRows J) (0 : Matrix (Fin (r + 1)) (Fin (r + 1)) R)
      let B : Matrix (Fin ((m + r) + 2)) (Fin ((m + r) + 2)) R := B0.reindex e e
      have hB_det : B0.det = B.det := (Matrix.det_reindex_self e B0).symm
      change B0.det = _
      rw [hB_det]
      let iLast : Fin (m + 1) := I (Fin.last r)
      let jLast : Fin (m + 1) := J (Fin.last r)
      let i₀ : Fin (m + r + 1) := ⟨iLast.val, by omega⟩
      let j₀ : Fin (m + r + 1) := ⟨jLast.val, by omega⟩
      have hlast_symm : e.symm (Fin.last (m + r + 1)) = Sum.inr (Fin.last r) := by
        apply e.injective
        ext
        simp [e, finSumFinEquiv_apply_right]
      have hcast_symm : ∀ x : Fin (m + r + 1),
          e.symm x.castSucc =
            if h : x.val < m + 1 then Sum.inl ⟨x.val, h⟩
            else Sum.inr ⟨x.val - (m + 1), by omega⟩ := by
        intro x
        apply e.injective
        ext
        split_ifs with h
        · simp [e, finSumFinEquiv_apply_left]
        · simp [e, finSumFinEquiv_apply_right]; omega
      have hB_apply : ∀ a b : Fin ((m + r) + 2), B a b = B0 (e.symm a) (e.symm b) :=
        fun _ _ => rfl
      have hcol : ∀ i : Fin (m + r + 2),
          B i (Fin.last (m + r + 1)) = if i = i₀.castSucc then 1 else 0 := by
        intro i
        refine Fin.lastCases ?_ (fun x => ?_) i
        · have hne : Fin.last (m + r + 1) ≠ i₀.castSucc := (Fin.castSucc_lt_last i₀).ne'
          simp [hne, hB_apply, hlast_symm, B0]
        · rw [hB_apply, hlast_symm, hcast_symm x]
          split_ifs with h hxi hxi2
          · simp only [B0, fromBlocks_apply₁₂, basisCols, of_apply]
            have hx_eq : (⟨x.val, h⟩ : Fin (m + 1)) = I (Fin.last r) := by
              ext; simpa [Fin.ext_iff, i₀, iLast] using hxi
            simp [hx_eq]
          · simp only [B0, fromBlocks_apply₁₂, basisCols, of_apply]
            have hx_ne : (⟨x.val, h⟩ : Fin (m + 1)) ≠ I (Fin.last r) := by
              intro hcontra
              apply hxi
              ext
              simpa [i₀, iLast] using congrArg Fin.val hcontra
            simp [hx_ne]
          · exfalso
            have : x.val = iLast.val := by simpa [Fin.ext_iff, i₀] using hxi2
            omega
          · simp [B0]
      have hrow : ∀ j : Fin (m + r + 2),
          B (Fin.last (m + r + 1)) j = if j = j₀.castSucc then -1 else 0 := by
        intro j
        refine Fin.lastCases ?_ (fun x => ?_) j
        · have hne : Fin.last (m + r + 1) ≠ j₀.castSucc := (Fin.castSucc_lt_last j₀).ne'
          simp [hne, hB_apply, hlast_symm, B0]
        · rw [hB_apply, hlast_symm, hcast_symm x]
          split_ifs with h hxj hxj2
          · simp [B0, basisRows, basisCols]
            have hx_eq : (⟨x.val, h⟩ : Fin (m + 1)) = J (Fin.last r) := by
              ext; simpa [Fin.ext_iff, j₀, jLast] using hxj
            simp [hx_eq]
          · simp [B0, basisRows, basisCols]
            have hx_ne : (⟨x.val, h⟩ : Fin (m + 1)) ≠ J (Fin.last r) := by
              intro hcontra
              apply hxj
              ext
              simpa [j₀, jLast] using congrArg Fin.val hcontra
            simp [hx_ne]
          · exfalso
            have : x.val = jLast.val := by simpa [Fin.ext_iff, j₀] using hxj2
            omega
          · simp [B0]
      rw [det_border_one_step B i₀ j₀ hcol hrow]
      let M' : Matrix (Fin m) (Fin m) R := M.submatrix iLast.succAbove jLast.succAbove
      let I' : Fin r ↪o Fin m := initOrderEmb I
      let J' : Fin r ↪o Fin m := initOrderEmb J
      let B0' : Matrix (Fin m ⊕ Fin r) (Fin m ⊕ Fin r) R :=
        Matrix.fromBlocks M' (basisCols I') (-basisRows J') (0 : Matrix (Fin r) (Fin r) R)
      let e' : Fin m ⊕ Fin r ≃ Fin (m + r) := @finSumFinEquiv m r
      have hsub_eq : (B.submatrix Fin.castSucc Fin.castSucc).submatrix i₀.succAbove j₀.succAbove =
          B0'.reindex e' e' := by
        ext a b
        change B (i₀.succAbove a).castSucc (j₀.succAbove b).castSucc = B0' (e'.symm a) (e'.symm b)
        rw [hB_apply, hcast_symm (i₀.succAbove a), hcast_symm (j₀.succAbove b)]
        cases ha_sum : e'.symm a with
        | inl ia =>
          have ha_val : a.val = ia.val := by
            have := congrArg (fun z => (e' z).val) ha_sum
            simpa [e', finSumFinEquiv_apply_left] using this
          have hia_succ : (i₀.succAbove a).val = (iLast.succAbove ia).val := by
            by_cases hlt : ia.castSucc < iLast
            · have hlt0 : a.castSucc < i₀ := by
                simp only [Fin.lt_def, Fin.val_castSucc, ha_val]; exact hlt
              rw [Fin.succAbove_of_castSucc_lt _ _ hlt0, Fin.succAbove_of_castSucc_lt _ _ hlt]
              exact ha_val
            · have hle : iLast ≤ ia.castSucc := le_of_not_gt hlt
              have hle0 : i₀ ≤ a.castSucc := by
                simp only [Fin.le_iff_val_le_val, Fin.val_castSucc, ha_val]; exact hle
              rw [Fin.succAbove_of_le_castSucc _ _ hle0, Fin.succAbove_of_le_castSucc _ _ hle]
              simp [ha_val]
          have hia_lt : (i₀.succAbove a).val < m + 1 := by
            rw [hia_succ]; exact (iLast.succAbove ia).isLt
          simp only [hia_lt, ↓reduceDIte]
          have hia_fin : (⟨(i₀.succAbove a).val, hia_lt⟩ : Fin (m + 1)) = iLast.succAbove ia := by
            ext; exact hia_succ
          cases hb_sum : e'.symm b with
          | inl jb =>
            have hb_val : b.val = jb.val := by
              have := congrArg (fun z => (e' z).val) hb_sum
              simpa [e', finSumFinEquiv_apply_left] using this
            have hjb_succ : (j₀.succAbove b).val = (jLast.succAbove jb).val := by
              by_cases hlt : jb.castSucc < jLast
              · have hlt0 : b.castSucc < j₀ := by
                  simp only [Fin.lt_def, Fin.val_castSucc, hb_val]; exact hlt
                rw [Fin.succAbove_of_castSucc_lt _ _ hlt0, Fin.succAbove_of_castSucc_lt _ _ hlt]
                exact hb_val
              · have hle : jLast ≤ jb.castSucc := le_of_not_gt hlt
                have hle0 : j₀ ≤ b.castSucc := by
                  simp only [Fin.le_iff_val_le_val, Fin.val_castSucc, hb_val]; exact hle
                rw [Fin.succAbove_of_le_castSucc _ _ hle0, Fin.succAbove_of_le_castSucc _ _ hle]
                simp [hb_val]
            have hjb_lt : (j₀.succAbove b).val < m + 1 := by
              rw [hjb_succ]; exact (jLast.succAbove jb).isLt
            simp only [hjb_lt, ↓reduceDIte]
            have hjb_fin : (⟨(j₀.succAbove b).val, hjb_lt⟩ : Fin (m + 1)) = jLast.succAbove jb := by
              ext; exact hjb_succ
            simp [B0, B0', M', hia_fin, hjb_fin]
          | inr sb =>
            have hb_val : b.val = m + sb.val := by
              have := congrArg (fun z => (e' z).val) hb_sum
              simpa [e', finSumFinEquiv_apply_right] using this
            have hle0 : j₀ ≤ b.castSucc := by
              simp only [Fin.le_iff_val_le_val, Fin.val_castSucc, hb_val, j₀]; omega
            have hjb_val : (j₀.succAbove b).val = (m + 1) + sb.val := by
              rw [Fin.succAbove_of_le_castSucc _ _ hle0]; simp [hb_val]; omega
            have hjb_nlt : ¬ (j₀.succAbove b).val < m + 1 := by omega
            simp only [hjb_nlt, ↓reduceDIte]
            have hsb_fin : (⟨(j₀.succAbove b).val - (m + 1), by omega⟩ : Fin (r + 1)) = sb.castSucc := by
              ext; simp [hjb_val]
            simp only [B0, B0', hia_fin, hsb_fin, fromBlocks_apply₁₂, basisCols, of_apply]
            have hI_eq : I sb.castSucc = iLast.succAbove (I' sb) :=
              (succAbove_initOrderEmb I sb).symm
            rw [hI_eq]
            by_cases heq : ia = I' sb
            · subst heq; simp
            · have hne : iLast.succAbove ia ≠ iLast.succAbove (I' sb) :=
                fun h => heq (Fin.succAbove_right_injective h)
              simp [heq, hne]
        | inr sa =>
          have ha_val : a.val = m + sa.val := by
            have := congrArg (fun z => (e' z).val) ha_sum
            simpa [e', finSumFinEquiv_apply_right] using this
          have hle0 : i₀ ≤ a.castSucc := by
            simp only [Fin.le_iff_val_le_val, Fin.val_castSucc, ha_val, i₀]; omega
          have hia_val : (i₀.succAbove a).val = (m + 1) + sa.val := by
            rw [Fin.succAbove_of_le_castSucc _ _ hle0]; simp [ha_val]; omega
          have hia_nlt : ¬ (i₀.succAbove a).val < m + 1 := by omega
          simp only [hia_nlt, ↓reduceDIte]
          have hsa_fin : (⟨(i₀.succAbove a).val - (m + 1), by omega⟩ : Fin (r + 1)) = sa.castSucc := by
            ext; simp [hia_val]
          cases hb_sum : e'.symm b with
          | inl jb =>
            have hb_val : b.val = jb.val := by
              have := congrArg (fun z => (e' z).val) hb_sum
              simpa [e', finSumFinEquiv_apply_left] using this
            have hjb_succ : (j₀.succAbove b).val = (jLast.succAbove jb).val := by
              by_cases hlt : jb.castSucc < jLast
              · have hlt0 : b.castSucc < j₀ := by
                  simp only [Fin.lt_def, Fin.val_castSucc, hb_val]; exact hlt
                rw [Fin.succAbove_of_castSucc_lt _ _ hlt0, Fin.succAbove_of_castSucc_lt _ _ hlt]
                exact hb_val
              · have hle : jLast ≤ jb.castSucc := le_of_not_gt hlt
                have hle0 : j₀ ≤ b.castSucc := by
                  simp only [Fin.le_iff_val_le_val, Fin.val_castSucc, hb_val]; exact hle
                rw [Fin.succAbove_of_le_castSucc _ _ hle0, Fin.succAbove_of_le_castSucc _ _ hle]
                simp [hb_val]
            have hjb_lt : (j₀.succAbove b).val < m + 1 := by
              rw [hjb_succ]; exact (jLast.succAbove jb).isLt
            simp only [hjb_lt, ↓reduceDIte]
            have hjb_fin : (⟨(j₀.succAbove b).val, hjb_lt⟩ : Fin (m + 1)) = jLast.succAbove jb := by
              ext; exact hjb_succ
            simp only [B0, B0', hsa_fin, hjb_fin, fromBlocks_apply₂₁]
            change -(if jLast.succAbove jb = J sa.castSucc then (1 : R) else 0) =
              -(if jb = J' sa then (1 : R) else 0)
            have hJ_eq : J sa.castSucc = jLast.succAbove (J' sa) :=
              (succAbove_initOrderEmb J sa).symm
            rw [hJ_eq]
            by_cases heq : jb = J' sa
            · subst heq; simp
            · have hne : jLast.succAbove jb ≠ jLast.succAbove (J' sa) :=
                fun h => heq (Fin.succAbove_right_injective h)
              simp [heq, hne]
          | inr sb =>
            have hb_val : b.val = m + sb.val := by
              have := congrArg (fun z => (e' z).val) hb_sum
              simpa [e', finSumFinEquiv_apply_right] using this
            have hle0 : j₀ ≤ b.castSucc := by
              simp only [Fin.le_iff_val_le_val, Fin.val_castSucc, hb_val, j₀]; omega
            have hjb_val : (j₀.succAbove b).val = (m + 1) + sb.val := by
              rw [Fin.succAbove_of_le_castSucc _ _ hle0]; simp [hb_val]; omega
            have hjb_nlt : ¬ (j₀.succAbove b).val < m + 1 := by omega
            simp only [hjb_nlt, ↓reduceDIte, B0, B0', fromBlocks_apply₂₂]
            rfl
      rw [hsub_eq, Matrix.det_reindex_self, det_fromBlocks_bordered M' I' J']
      change (-1 : R) ^ ((iLast : ℕ) + (jLast : ℕ)) *
        ((-1 : R) ^ (∑ s : Fin r, ((I' s : ℕ) + (J' s : ℕ))) * (deletedSubmatrix M' I' J').det) =
        (-1 : R) ^ (∑ s : Fin (r + 1), ((I s : ℕ) + (J s : ℕ))) * (deletedSubmatrix M' I' J').det
      rw [← mul_assoc, ← pow_add]
      congr 2
      rw [Fin.sum_univ_castSucc]
      simp only [initOrderEmb_val, iLast, jLast, I', J']
      omega

/-- **Theorem 1.1 (Universal Bordered-Minor Reduction Identity)** over any commutative ring `R`
for an invertible `(N + r) × (N + r)` matrix `A`, rank-`2` perturbation `M = A + U * C * Vᵀ`,
and arbitrary ordered deleted row and column index sets `I, J : Fin r ↪o Fin (N + r)`. -/
theorem bordered_minor_reduction {N r : ℕ}
    (A : Matrix (Fin (N + r)) (Fin (N + r)) R) [Invertible A]
    (U V : Matrix (Fin (N + r)) (Fin 2) R) (C : Matrix (Fin 2) (Fin 2) R)
    (I J : Fin r ↪o Fin (N + r)) :
    (deletedSubmatrix (A + U * C * Vᵀ) I J).det =
      (-1 : R) ^ (∑ s : Fin r, ((I s : ℕ) + (J s : ℕ))) * A.det *
        (Matrix.fromBlocks
          ((1 : Matrix (Fin 2) (Fin 2) R) + (Vᵀ * ⅟A * U) * C)
          (Vᵀ * ⅟A * basisCols (R := R) I)
          ((basisRows (R := R) J * ⅟A * U) * C)
          (basisRows (R := R) J * ⅟A * basisCols (R := R) I) :
            Matrix (Fin 2 ⊕ Fin r) (Fin 2 ⊕ Fin r) R).det := by
  let M := N + r
  let P : Matrix (Fin M) (Fin r) R := basisCols (R := R) I
  let QT : Matrix (Fin r) (Fin M) R := basisRows (R := R) J
  let B₁₂ : Matrix (Fin M) (Fin 2 ⊕ Fin r) R :=
    Matrix.of fun i col => Sum.elim (fun k => (U * C) i k) (fun s => P i s) col
  let B₂₁ : Matrix (Fin 2 ⊕ Fin r) (Fin M) R :=
    Matrix.of fun row j => Sum.elim (fun k => -Vᵀ k j) (fun s => -QT s j) row
  let D : Matrix (Fin 2 ⊕ Fin r) (Fin 2 ⊕ Fin r) R :=
    Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) R) 0 0 0
  let B : Matrix (Fin M ⊕ (Fin 2 ⊕ Fin r)) (Fin M ⊕ (Fin 2 ⊕ Fin r)) R :=
    Matrix.fromBlocks A B₁₂ B₂₁ D
  -- Way 1: Schur complement of `A`
  have hWay1 : B.det = A.det *
      (Matrix.fromBlocks
        ((1 : Matrix (Fin 2) (Fin 2) R) + (Vᵀ * ⅟A * U) * C)
        (Vᵀ * ⅟A * P)
        ((QT * ⅟A * U) * C)
        (QT * ⅟A * P) : Matrix (Fin 2 ⊕ Fin r) (Fin 2 ⊕ Fin r) R).det := by
    change (Matrix.fromBlocks A B₁₂ B₂₁ D).det = _
    rw [Matrix.det_fromBlocks₁₁]
    refine congrArg (A.det * ·) (congrArg Matrix.det ?_)
    rw [Matrix.mul_assoc (Vᵀ * ⅟A) U C, Matrix.mul_assoc (QT * ⅟A) U C]
    ext (i | i) (j | j) <;>
      simp [M, D, B₂₁, B₁₂, Matrix.mul_apply, sub_neg_eq_add]
  -- Way 2: Left-multiply `B` by unit upper-triangular elimination matrix `E` (subtracting `UC * row 2`)
  let E₁₂ : Matrix (Fin M) (Fin 2 ⊕ Fin r) R :=
    Matrix.of fun i col => Sum.elim (fun k => -(U * C) i k) (fun _ => 0) col
  let E : Matrix (Fin M ⊕ (Fin 2 ⊕ Fin r)) (Fin M ⊕ (Fin 2 ⊕ Fin r)) R :=
    Matrix.fromBlocks 1 E₁₂ 0 1
  have hE_det : E.det = 1 := by
    change (Matrix.fromBlocks (1 : Matrix (Fin M) (Fin M) R) E₁₂ 0 1).det = 1
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]
  have hEB_det : (E * B).det = B.det := by
    rw [Matrix.det_mul, hE_det, one_mul]
  let σ : (Fin M ⊕ (Fin 2 ⊕ Fin r)) ≃ ((Fin M ⊕ Fin r) ⊕ Fin 2) :=
    { toFun := fun
        | Sum.inl i => Sum.inl (Sum.inl i)
        | Sum.inr (Sum.inl k) => Sum.inr k
        | Sum.inr (Sum.inr s) => Sum.inl (Sum.inr s)
      invFun := fun
        | Sum.inl (Sum.inl i) => Sum.inl i
        | Sum.inl (Sum.inr s) => Sum.inr (Sum.inr s)
        | Sum.inr k => Sum.inr (Sum.inl k)
      left_inv := by rintro (i | (k | s)) <;> rfl
      right_inv := by rintro ((i | s) | k) <;> rfl }
  let C₂₁ : Matrix (Fin 2) (Fin M ⊕ Fin r) R :=
    Matrix.of fun k col => Sum.elim (fun j => -Vᵀ k j) (fun _ => 0) col
  have hReindex : ((E * B).reindex σ σ).det =
      (Matrix.fromBlocks (A + U * C * Vᵀ) P (-QT) (0 : Matrix (Fin r) (Fin r) R)).det := by
    have hblk : (E * B).reindex σ σ =
        Matrix.fromBlocks
          (Matrix.fromBlocks (A + U * C * Vᵀ) P (-QT) (0 : Matrix (Fin r) (Fin r) R))
          (0 : Matrix (Fin M ⊕ Fin r) (Fin 2) R)
          C₂₁
          (1 : Matrix (Fin 2) (Fin 2) R) := by
      have hEB : E * B = Matrix.fromBlocks (A + E₁₂ * B₂₁) (B₁₂ + E₁₂ * D) B₂₁ D := by
        change Matrix.fromBlocks 1 E₁₂ 0 1 * Matrix.fromBlocks A B₁₂ B₂₁ D = _
        rw [Matrix.fromBlocks_multiply]
        simp only [Matrix.one_mul, Matrix.zero_mul, zero_add]
      rw [hEB]
      ext ((i | s) | k) ((j | t) | l)
      · simp [σ, Matrix.mul_apply, Fintype.sum_sum_type, E₁₂, B₂₁]; ring
      · simp [σ, Matrix.mul_apply, Fintype.sum_sum_type, B₁₂, E₁₂, D]
      · fin_cases l <;>
          simp [σ, Matrix.mul_apply, Fintype.sum_sum_type, B₁₂, E₁₂, D]
      · simp [σ, B₂₁, fromBlocks_apply₂₁]
      · simp [σ, D, fromBlocks_apply₂₂]
      · simp [σ, D, fromBlocks_apply₂₂]
      · simp [σ, B₂₁, C₂₁]
      · simp [σ, D, C₂₁]
      · simp [σ, D]
    rw [hblk, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
  have hWay2 : B.det =
      (-1 : R) ^ (∑ s : Fin r, ((I s : ℕ) + (J s : ℕ))) *
        (deletedSubmatrix (A + U * C * Vᵀ) I J).det := by
    rw [← hEB_det, ← Matrix.det_reindex_self σ (E * B), hReindex]
    exact det_fromBlocks_bordered (A + U * C * Vᵀ) I J
  have hEq := hWay2.symm.trans hWay1
  let eSum := ∑ s : Fin r, ((I s : ℕ) + (J s : ℕ))
  have hinv_sign : (-1 : R) ^ eSum * (-1 : R) ^ eSum = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc
    (deletedSubmatrix (A + U * C * Vᵀ) I J).det
        = ((-1 : R) ^ eSum * (-1 : R) ^ eSum) *
            (deletedSubmatrix (A + U * C * Vᵀ) I J).det := by
          rw [hinv_sign, one_mul]
    _ = (-1 : R) ^ eSum *
          ((-1 : R) ^ eSum * (deletedSubmatrix (A + U * C * Vᵀ) I J).det) := by
          rw [mul_assoc]
    _ = (-1 : R) ^ eSum * A.det *
          (Matrix.fromBlocks
            ((1 : Matrix (Fin 2) (Fin 2) R) + (Vᵀ * ⅟A * U) * C)
            (Vᵀ * ⅟A * P)
            ((QT * ⅟A * U) * C)
            (QT * ⅟A * P)).det := by
          rw [hEq, mul_assoc]

end GeneralBorderedMinor

section FieldSpecializations

variable {K : Type*} [Field K]

/-- Two-column helper matrix `[u₁, u₂] ∈ K^{M × 2}`. -/
def twoCols {M : ℕ} (u₁ u₂ : Fin M → K) : Matrix (Fin M) (Fin 2) K :=
  Matrix.of fun i k => if k = 0 then u₁ i else u₂ i

/-- Perturbation coefficient matrix `C = [[x, z], [y, w]] ∈ K^{2 × 2}`. -/
def coeffMat (x y z w : K) : Matrix (Fin 2) (Fin 2) K :=
  !![x, z; y, w]

@[simp]
lemma twoCols_transpose_mul_twoCols {M : ℕ} (B : Matrix (Fin M) (Fin M) K)
    (u₁ u₂ v₁ v₂ : Fin M → K) (a b : Fin 2) :
    ((twoCols v₁ v₂)ᵀ * (B * twoCols u₁ u₂)) a b =
      dotProduct (if a = 0 then v₁ else v₂) (B *ᵥ (if b = 0 then u₁ else u₂)) := by
  fin_cases a <;> fin_cases b <;>
    simp [twoCols, Matrix.mul_apply, dotProduct, mulVec]

@[simp]
lemma twoCols_transpose_mul_basisCols {M r : ℕ} (B : Matrix (Fin M) (Fin M) K)
    (v₁ v₂ : Fin M → K) (I : Fin r ↪o Fin M) (a : Fin 2) (s : Fin r) :
    ((twoCols v₁ v₂)ᵀ * (B * basisCols (R := K) I)) a s =
      dotProduct (if a = 0 then v₁ else v₂) (fun k => B k (I s)) := by
  fin_cases a <;>
    simp [twoCols, basisCols, Matrix.mul_apply, dotProduct]

@[simp]
lemma basisRows_mul_twoCols {M r : ℕ} (B : Matrix (Fin M) (Fin M) K)
    (u₁ u₂ : Fin M → K) (J : Fin r ↪o Fin M) (s : Fin r) (b : Fin 2) :
    (basisRows (R := K) J * (B * twoCols u₁ u₂)) s b =
      (B *ᵥ (if b = 0 then u₁ else u₂)) (J s) := by
  fin_cases b <;>
    simp [twoCols, basisRows, basisCols, Matrix.mul_apply, mulVec, dotProduct]

@[simp]
lemma basisRows_mul_basisCols {M r : ℕ} (B : Matrix (Fin M) (Fin M) K)
    (J I : Fin r ↪o Fin M) (s t : Fin r) :
    (basisRows (R := K) J * B * basisCols (R := K) I) s t = B (J s) (I t) := by
  rw [Matrix.mul_assoc]
  simp [basisRows, basisCols, Matrix.mul_apply]

@[simp]
lemma mul_coeffMat_apply {m : ℕ} (M : Matrix (Fin m) (Fin 2) K)
    (x y z w : K) (i : Fin m) (b : Fin 2) :
    (M * coeffMat x y z w) i b =
      if b = 0 then M i 0 * x + M i 1 * y else M i 0 * z + M i 1 * w := by
  fin_cases b <;>
    simp [coeffMat, Matrix.mul_apply, Fin.sum_univ_two]

lemma rank2Perturb_apply {M : ℕ} (A : Matrix (Fin M) (Fin M) K)
    (uR vC : Fin M → K) (oneR oneC : Fin M → K) (x y z w : K) (i j : Fin M) :
    (A + twoCols oneR uR * coeffMat x y z w * (twoCols oneC vC)ᵀ) i j =
      A i j + oneR i * oneC j * x + uR i * oneC j * y + oneR i * vC j * z + uR i * vC j * w := by
  simp [Matrix.mul_apply, Fin.sum_univ_two, twoCols, coeffMat]
  ring

/-- `r = 0` specialization of **Theorem 1.1** (`I = J = ∅`):
`det (A + U C Vᵀ) = det A * gram0 ...`. -/
theorem bordered_minor_r0 {N : ℕ}
    (A : Matrix (Fin N) (Fin N) K) (hA : IsUnit A.det)
    (u₁ u₂ v₁ v₂ : Fin N → K) (x y z w : K) :
    (A + twoCols u₁ u₂ * coeffMat x y z w * (twoCols v₁ v₂)ᵀ).det =
      A.det * gram0
        (dotProduct v₁ (A⁻¹ *ᵥ u₁)) (dotProduct v₁ (A⁻¹ *ᵥ u₂))
        (dotProduct v₂ (A⁻¹ *ᵥ u₁)) (dotProduct v₂ (A⁻¹ *ᵥ u₂))
        x y z w := by
  let _ : Invertible A := A.invertibleOfIsUnitDet hA
  have h := bordered_minor_reduction (N := N) (r := 0) A
    (twoCols u₁ u₂) (twoCols v₁ v₂) (coeffMat x y z w)
    (OrderEmbedding.ofIsEmpty : Fin 0 ↪o Fin N) (OrderEmbedding.ofIsEmpty : Fin 0 ↪o Fin N)
  change (A + twoCols u₁ u₂ * coeffMat x y z w * (twoCols v₁ v₂)ᵀ).det = _ at h
  simp only [Finset.univ_eq_empty, Finset.sum_empty, pow_zero, one_mul, invOf_eq_nonsing_inv] at h
  rw [Matrix.mul_assoc (twoCols v₁ v₂)ᵀ A⁻¹ (twoCols u₁ u₂)] at h
  rw [h]
  congr 1
  let e : Fin 2 ⊕ Fin 0 ≃ Fin 2 := Equiv.sumEmpty (Fin 2) (Fin 0)
  rw [← Matrix.det_reindex_self e, det_fin2_eq_det2]
  unfold gram0 gram0Scaled det2
  simp [e, twoCols, coeffMat, Matrix.mul_apply, Fin.sum_univ_two, dotProduct, mulVec]
  ring

/-- Order embedding `{i₀} : Fin 1 ↪o Fin (m + 1)`. -/
def singleOrderEmb {m : ℕ} (i₀ : Fin (m + 1)) : Fin 1 ↪o Fin (m + 1) :=
  OrderEmbedding.ofStrictMono (fun _ => i₀) fun a b hab => by
    fin_cases a; fin_cases b
    exact False.elim (lt_irrefl _ hab)

@[simp]
lemma singleOrderEmb_apply {m : ℕ} (i₀ : Fin (m + 1)) (s : Fin 1) :
    singleOrderEmb i₀ s = i₀ := rfl

/-- `r = 1` specialization of **Theorem 1.1** (`I = {i₀}`, `J = {j₀}`):
deleting row `i₀` and column `j₀` reduces `det M[\widehat{i₀}, \widehat{j₀}]`
to `(-1)^(i₀ + j₀) * det A * gram1 ...`. -/
theorem bordered_minor_r1 {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (hA : IsUnit A.det)
    (u₁ u₂ v₁ v₂ : Fin (m + 1) → K) (i₀ j₀ : Fin (m + 1)) (x y z w : K) :
    ((A + twoCols u₁ u₂ * coeffMat x y z w * (twoCols v₁ v₂)ᵀ).submatrix
        i₀.succAbove j₀.succAbove).det =
      (-1 : K) ^ ((i₀ : ℕ) + (j₀ : ℕ)) * A.det * gram1
        (dotProduct v₁ (A⁻¹ *ᵥ u₁)) (dotProduct v₁ (A⁻¹ *ᵥ u₂))
        (dotProduct v₂ (A⁻¹ *ᵥ u₁)) (dotProduct v₂ (A⁻¹ *ᵥ u₂))
        (dotProduct v₁ (fun k => A⁻¹ k i₀)) (dotProduct v₂ (fun k => A⁻¹ k i₀))
        ((A⁻¹ *ᵥ u₁) j₀) ((A⁻¹ *ᵥ u₂) j₀)
        (A⁻¹ j₀ i₀)
        x y z w := by
  let _ : Invertible A := A.invertibleOfIsUnitDet hA
  have h := bordered_minor_reduction (N := m) (r := 1) A
    (twoCols u₁ u₂) (twoCols v₁ v₂) (coeffMat x y z w)
    (singleOrderEmb i₀) (singleOrderEmb j₀)
  change ((A + twoCols u₁ u₂ * coeffMat x y z w * (twoCols v₁ v₂)ᵀ).submatrix
      i₀.succAbove j₀.succAbove).det = _ at h
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    invOf_eq_nonsing_inv] at h
  rw [Matrix.mul_assoc (twoCols v₁ v₂)ᵀ A⁻¹ (twoCols u₁ u₂),
      Matrix.mul_assoc (twoCols v₁ v₂)ᵀ A⁻¹ (basisCols (singleOrderEmb i₀)),
      Matrix.mul_assoc (basisRows (singleOrderEmb j₀)) A⁻¹ (twoCols u₁ u₂)] at h
  rw [h]
  have hs : ((singleOrderEmb i₀ 0 : ℕ) + (singleOrderEmb j₀ 0 : ℕ)) = (i₀ : ℕ) + (j₀ : ℕ) := rfl
  rw [hs]
  congr 1
  let e : Fin 2 ⊕ Fin 1 ≃ Fin 3 := @finSumFinEquiv 2 1
  rw [← Matrix.det_reindex_self e, det_fin3_eq_det3]
  have e0 : e.symm 0 = Sum.inl 0 := by decide
  have e1 : e.symm 1 = Sum.inl 1 := by decide
  have e2 : e.symm 2 = Sum.inr 0 := by decide
  unfold gram1 gram1Scaled det3 det2
  simp [e0, e1, e2]
  ring

/-- Order embedding `{i₁ < i₂} : Fin 2 ↪o Fin (m + 2)`. -/
def pairOrderEmb {m : ℕ} (i₁ i₂ : Fin (m + 2)) (hlt : i₁ < i₂) : Fin 2 ↪o Fin (m + 2) :=
  OrderEmbedding.ofStrictMono (fun s : Fin 2 => if s = 0 then i₁ else i₂) fun a b hab => by
    fin_cases a <;> fin_cases b
    · exact False.elim (lt_irrefl _ hab)
    · simpa using hlt
    · exact False.elim (not_lt_of_ge (by decide : (0 : Fin 2) ≤ 1) hab)
    · exact False.elim (lt_irrefl _ hab)

@[simp]
lemma pairOrderEmb_apply {m : ℕ} (i₁ i₂ : Fin (m + 2)) (hlt : i₁ < i₂) (s : Fin 2) :
    pairOrderEmb i₁ i₂ hlt s = if s = 0 then i₁ else i₂ := rfl

/-- `r = 2` specialization of **Theorem 1.1** (`I = {i₁ < i₂}`, `J = {j₁ < j₂}`):
deleting rows `{i₁, i₂}` and columns `{j₁, j₂}` reduces to `(-1)^(i₁+i₂+j₁+j₂) * det A * gram2 ...`. -/
theorem bordered_minor_r2 {m : ℕ}
    (A : Matrix (Fin (m + 2)) (Fin (m + 2)) K) (hA : IsUnit A.det)
    (u₁ u₂ v₁ v₂ : Fin (m + 2) → K)
    (i₁ i₂ j₁ j₂ : Fin (m + 2)) (hi : i₁ < i₂) (hj : j₁ < j₂) (x y z w : K) :
    (deletedSubmatrix (A + twoCols u₁ u₂ * coeffMat x y z w * (twoCols v₁ v₂)ᵀ)
        (pairOrderEmb i₁ i₂ hi) (pairOrderEmb j₁ j₂ hj)).det =
      (-1 : K) ^ ((i₁ : ℕ) + (i₂ : ℕ) + (j₁ : ℕ) + (j₂ : ℕ)) * A.det * gram2
        (dotProduct v₁ (A⁻¹ *ᵥ u₁)) (dotProduct v₁ (A⁻¹ *ᵥ u₂))
        (dotProduct v₂ (A⁻¹ *ᵥ u₁)) (dotProduct v₂ (A⁻¹ *ᵥ u₂))
        (dotProduct v₁ (fun k => A⁻¹ k i₁)) (dotProduct v₁ (fun k => A⁻¹ k i₂))
        (dotProduct v₂ (fun k => A⁻¹ k i₁)) (dotProduct v₂ (fun k => A⁻¹ k i₂))
        ((A⁻¹ *ᵥ u₁) j₁) ((A⁻¹ *ᵥ u₂) j₁)
        ((A⁻¹ *ᵥ u₁) j₂) ((A⁻¹ *ᵥ u₂) j₂)
        (A⁻¹ j₁ i₁) (A⁻¹ j₁ i₂)
        (A⁻¹ j₂ i₁) (A⁻¹ j₂ i₂)
        x y z w := by
  let _ : Invertible A := A.invertibleOfIsUnitDet hA
  have h := bordered_minor_reduction (N := m) (r := 2) A
    (twoCols u₁ u₂) (twoCols v₁ v₂) (coeffMat x y z w)
    (pairOrderEmb i₁ i₂ hi) (pairOrderEmb j₁ j₂ hj)
  simp only [invOf_eq_nonsing_inv] at h
  rw [Matrix.mul_assoc (twoCols v₁ v₂)ᵀ A⁻¹ (twoCols u₁ u₂),
      Matrix.mul_assoc (twoCols v₁ v₂)ᵀ A⁻¹ (basisCols (pairOrderEmb i₁ i₂ hi)),
      Matrix.mul_assoc (basisRows (pairOrderEmb j₁ j₂ hj)) A⁻¹ (twoCols u₁ u₂)] at h
  rw [h]
  have hs : (∑ s : Fin 2, (((pairOrderEmb i₁ i₂ hi s) : ℕ) + ((pairOrderEmb j₁ j₂ hj s) : ℕ))) =
      (i₁ : ℕ) + (i₂ : ℕ) + (j₁ : ℕ) + (j₂ : ℕ) := by
    rw [Fin.sum_univ_two]
    simp
    omega
  rw [hs]
  congr 1
  let e : Fin 2 ⊕ Fin 2 ≃ Fin 4 := @finSumFinEquiv 2 2
  rw [← Matrix.det_reindex_self e, det_fin4_eq_det4]
  have e0 : e.symm 0 = Sum.inl 0 := by decide
  have e1 : e.symm 1 = Sum.inl 1 := by decide
  have e2 : e.symm 2 = Sum.inr 0 := by decide
  have e3 : e.symm 3 = Sum.inr 1 := by decide
  unfold gram2 gram2Scaled det4 det3 det2
  simp [e0, e1, e2, e3]
  ring

/-- Rank-`3` cyclic column-shift reduction used to reduce Sun's Conjecture 4.7
(`0 ≤ j, k ≤ n` of `Φ₁⁻(j, k)`) to `(-1)^n * det A * gram1 ...`. -/
theorem cyclic_col_shift_rank3_reduction {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (hA : IsUnit A.det)
    (oneV uR uPlus : Fin (n + 1) → K)
    (h_one : ∀ i : Fin (n + 1), oneV i = 1)
    (h_A_uR : A⁻¹ *ᵥ uR = Pi.single 0 1)
    (h_uPlus_0 : uPlus 0 = 1)
    (h_n_pos : 0 < n) (x y z w : K)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    (hM_col0 : ∀ j : Fin (n + 1), M j 0 = uPlus j + oneV j * x + uR j * y)
    (hM_colSucc : ∀ (j : Fin (n + 1)) (l : Fin n),
      M j l.succ = A j l.castSucc + oneV j * x + uR j * y +
        oneV j * uPlus l.castSucc * z + uR j * uPlus l.castSucc * w) :
    M.det = (-1 : K) ^ n * A.det * gram1
      (dotProduct oneV (A⁻¹ *ᵥ oneV)) 1
      (dotProduct uPlus (A⁻¹ *ᵥ oneV)) 1
      (dotProduct oneV (A⁻¹ *ᵥ uPlus) - 1) (dotProduct uPlus (A⁻¹ *ᵥ uPlus))
      ((A⁻¹ *ᵥ oneV) (Fin.last n)) 0
      ((A⁻¹ *ᵥ uPlus) (Fin.last n))
      x y z w := by
  have h_one_0 : oneV 0 = 1 := h_one 0
  have h_one_last : oneV (Fin.last n) = 1 := h_one (Fin.last n)
  -- `(Fin.last n).cycleRange` maps `Fin.last n ↦ 0` and `l.castSucc ↦ l.succ` with sign `(-1)^n`
  let σ : Equiv.Perm (Fin (n + 1)) := (Fin.last n).cycleRange
  have hσ_last : σ (Fin.last n) = 0 := Fin.cycleRange_self (Fin.last n)
  have hσ_cast : ∀ l : Fin n, σ l.castSucc = l.succ := fun l => by
    have hc := Fin.cycleRange_of_lt (Fin.castSucc_lt_last l)
    change σ l.castSucc = l.succ
    dsimp [σ]
    rw [hc]
    ext
    simp
  have hsign : ((Equiv.Perm.sign σ : ℤ) : K) = (-1 : K) ^ n := by
    have h1 : Equiv.Perm.sign σ = (-1 : ℤˣ) ^ (Fin.last n : ℕ) := Fin.sign_cycleRange (Fin.last n)
    rw [h1, Fin.val_last]
    push_cast
    rfl
  have hM_perm : (M.submatrix id σ).det = (-1 : K) ^ n * M.det := by
    rw [← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute,
      Matrix.det_transpose, hsign]
  -- Decompose `M.submatrix id σ = A + U₃ * V₃`
  let cLast : K := uPlus (Fin.last n)
  let uTilde : Fin (n + 1) → K := fun l => if l = Fin.last n then 0 else uPlus l
  let eLast : Fin (n + 1) → K := Pi.single (Fin.last n) 1
  let U₃ : Matrix (Fin (n + 1)) (Fin 3) K := Matrix.of fun j (k : Fin 3) =>
    if k = 0 then oneV j * x + uR j * y
    else if k = 1 then oneV j * z + uR j * w
    else uPlus j - (A *ᵥ eLast) j
  let V₃ : Matrix (Fin 3) (Fin (n + 1)) K := Matrix.of fun (k : Fin 3) l =>
    if k = 0 then oneV l
    else if k = 1 then uTilde l
    else eLast l
  have hAe : ∀ j : Fin (n + 1), (A *ᵥ eLast) j = A j (Fin.last n) := by
    intro j
    simp [mulVec, eLast, dotProduct_single]
  have hDecomp : M.submatrix id σ = A + U₃ * V₃ := by
    ext j l
    refine Fin.lastCases ?_ (fun l₀ => ?_) l
    · change M j (σ (Fin.last n)) =
        A j (Fin.last n) + ∑ k : Fin 3, U₃ j k * V₃ k (Fin.last n)
      rw [hσ_last, hM_col0, Fin.sum_univ_three]
      have hut : uTilde (Fin.last n) = 0 := by simp [uTilde]
      have hel : eLast (Fin.last n) = 1 := Pi.single_eq_same (Fin.last n) 1
      simp only [U₃, V₃, of_apply, Fin.isValue, ↓reduceIte, one_ne_zero,
        (by decide : (2 : Fin 3) ≠ 0), (by decide : (2 : Fin 3) ≠ 1),
        hut, hel, h_one_last, hAe j]
      ring
    · have hne : l₀.castSucc ≠ Fin.last n := (Fin.castSucc_lt_last l₀).ne
      change M j (σ l₀.castSucc) =
        A j l₀.castSucc + ∑ k : Fin 3, U₃ j k * V₃ k l₀.castSucc
      rw [hσ_cast l₀, hM_colSucc, Fin.sum_univ_three]
      have hut : uTilde l₀.castSucc = uPlus l₀.castSucc := by simp [uTilde, hne]
      have hel : eLast l₀.castSucc = 0 := Pi.single_eq_of_ne hne 1
      simp only [U₃, V₃, of_apply, Fin.isValue, ↓reduceIte, one_ne_zero,
        (by decide : (2 : Fin 3) ≠ 0), (by decide : (2 : Fin 3) ≠ 1),
        hut, hel, h_one l₀.castSucc]
      ring
  have hSylvester : (A + U₃ * V₃).det = A.det * (1 + V₃ * A⁻¹ * U₃).det :=
    Matrix.det_add_mul U₃ V₃ hA
  let G₃ : Matrix (Fin 3) (Fin 3) K := 1 + V₃ * A⁻¹ * U₃
  have hRowOp : G₃.det = (G₃.updateRow 1 (G₃ 1 + cLast • G₃ 2)).det :=
    (Matrix.det_updateRow_add_smul_self G₃ (by decide : (1 : Fin 3) ≠ 2) cLast).symm
  let G₃' : Matrix (Fin 3) (Fin 3) K := G₃.updateRow 1 (G₃ 1 + cLast • G₃ 2)
  have hLast_ne_zero : Fin.last n ≠ 0 := by
    intro hcontra
    have : n = 0 := congrArg Fin.val hcontra
    omega
  have hAinv_eLast : A⁻¹ *ᵥ (A *ᵥ eLast) = eLast := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA, Matrix.one_mulVec]
  have hAinv_U0 : A⁻¹ *ᵥ (fun j => oneV j * x + uR j * y) =
      x • (A⁻¹ *ᵥ oneV) + y • Pi.single 0 1 := by
    have hlin : (fun j => oneV j * x + uR j * y) = x • oneV + y • uR := by
      ext j; simp [mul_comm]
    rw [hlin, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, h_A_uR]
  have hAinv_U1 : A⁻¹ *ᵥ (fun j => oneV j * z + uR j * w) =
      z • (A⁻¹ *ᵥ oneV) + w • Pi.single 0 1 := by
    have hlin : (fun j => oneV j * z + uR j * w) = z • oneV + w • uR := by
      ext j; simp [mul_comm]
    rw [hlin, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, h_A_uR]
  have hAinv_U2 : A⁻¹ *ᵥ (fun j => uPlus j - (A *ᵥ eLast) j) =
      A⁻¹ *ᵥ uPlus - eLast := by
    have hlin : (fun j => uPlus j - (A *ᵥ eLast) j) = uPlus - (A *ᵥ eLast) := rfl
    rw [hlin, Matrix.mulVec_sub, hAinv_eLast]
  have hV_U : ∀ (r c : Fin 3), (V₃ * A⁻¹ * U₃) r c =
      dotProduct (fun l => V₃ r l) (A⁻¹ *ᵥ (fun j => U₃ j c)) := by
    intro r c
    rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply, mulVec, dotProduct]
  have huTilde_add : uTilde + cLast • eLast = uPlus := by
    ext l
    by_cases hl : l = Fin.last n
    · subst hl; simp [uTilde, cLast, eLast]
    · simp [uTilde, eLast, hl]
  have hV0 : (fun l => V₃ 0 l) = oneV := by ext l; simp [V₃]
  have hV1 : (fun l => V₃ 1 l) = uTilde := by ext l; simp [V₃]
  have hV2 : (fun l => V₃ 2 l) = eLast := by
    ext l; simp [V₃, (by decide : (2 : Fin 3) ≠ 0), (by decide : (2 : Fin 3) ≠ 1)]
  have hU0 : (fun j => U₃ j 0) = (fun j => oneV j * x + uR j * y) := by ext j; simp [U₃]
  have hU1 : (fun j => U₃ j 1) = (fun j => oneV j * z + uR j * w) := by ext j; simp [U₃]
  have hU2 : (fun j => U₃ j 2) = (fun j => uPlus j - (A *ᵥ eLast) j) := by
    ext j; simp [U₃, (by decide : (2 : Fin 3) ≠ 0), (by decide : (2 : Fin 3) ≠ 1)]
  have hG_entry : ∀ (r c : Fin 3), G₃ r c =
      (1 : Matrix (Fin 3) (Fin 3) K) r c +
        dotProduct (fun l => V₃ r l) (A⁻¹ *ᵥ (fun j => U₃ j c)) := by
    intro r c
    change ((1 : Matrix (Fin 3) (Fin 3) K) + V₃ * A⁻¹ * U₃) r c = _
    rw [Matrix.add_apply, hV_U r c]
  have hG'_row : ∀ {r : Fin 3} (hr : r ≠ 1) (c : Fin 3), G₃' r c = G₃ r c := by
    intro r hr c
    exact congrFun (Matrix.updateRow_ne hr) c
  have hG'_row1 : ∀ c : Fin 3, G₃' 1 c = G₃ 1 c + cLast * G₃ 2 c := by
    intro c
    change (G₃.updateRow 1 (G₃ 1 + cLast • G₃ 2)) 1 c = _
    rw [congrFun Matrix.updateRow_self c]
    rfl
  have h00 : G₃' 0 0 = 1 + dotProduct oneV (A⁻¹ *ᵥ oneV) * x + 1 * y := by
    rw [hG'_row (by decide : (0 : Fin 3) ≠ 1) 0, hG_entry 0 0,
      Matrix.one_apply_eq, hV0, hU0, hAinv_U0, dotProduct_add, dotProduct_smul,
      dotProduct_smul, dotProduct_single, mul_one, h_one_0, smul_eq_mul, smul_eq_mul]
    ring
  have h01 : G₃' 0 1 = dotProduct oneV (A⁻¹ *ᵥ oneV) * z + 1 * w := by
    rw [hG'_row (by decide : (0 : Fin 3) ≠ 1) 1, hG_entry 0 1,
      Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 1), zero_add, hV0, hU1,
      hAinv_U1, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_single,
      mul_one, h_one_0, smul_eq_mul, smul_eq_mul]
    ring
  have h02 : G₃' 0 2 = dotProduct oneV (A⁻¹ *ᵥ uPlus) - 1 := by
    rw [hG'_row (by decide : (0 : Fin 3) ≠ 1) 2, hG_entry 0 2,
      Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 2), zero_add, hV0, hU2,
      hAinv_U2, dotProduct_sub]
    have hone_e : dotProduct oneV eLast = 1 := by
      simp [eLast, dotProduct_single, h_one_last]
    rw [hone_e]
  have he_oneV : dotProduct eLast (A⁻¹ *ᵥ oneV) = (A⁻¹ *ᵥ oneV) (Fin.last n) := by
    change dotProduct (Pi.single (Fin.last n) 1) (A⁻¹ *ᵥ oneV) = _
    rw [single_dotProduct, one_mul]
  have he_e0 : dotProduct eLast (Pi.single (0 : Fin (n + 1)) (1 : K)) = 0 := by
    change dotProduct (Pi.single (Fin.last n) 1) (Pi.single 0 1) = 0
    rw [single_dotProduct, one_mul, Pi.single_eq_of_ne hLast_ne_zero]
  have h20 : G₃' 2 0 = (A⁻¹ *ᵥ oneV) (Fin.last n) * x + 0 * y := by
    rw [hG'_row (by decide : (2 : Fin 3) ≠ 1) 0, hG_entry 2 0,
      Matrix.one_apply_ne (by decide : (2 : Fin 3) ≠ 0), zero_add, hV2, hU0,
      hAinv_U0, dotProduct_add, dotProduct_smul, dotProduct_smul,
      he_oneV, he_e0, smul_eq_mul, smul_eq_mul]
    ring
  have h21 : G₃' 2 1 = (A⁻¹ *ᵥ oneV) (Fin.last n) * z + 0 * w := by
    rw [hG'_row (by decide : (2 : Fin 3) ≠ 1) 1, hG_entry 2 1,
      Matrix.one_apply_ne (by decide : (2 : Fin 3) ≠ 1), zero_add, hV2, hU1,
      hAinv_U1, dotProduct_add, dotProduct_smul, dotProduct_smul,
      he_oneV, he_e0, smul_eq_mul, smul_eq_mul]
    ring
  have h22 : G₃' 2 2 = (A⁻¹ *ᵥ uPlus) (Fin.last n) := by
    rw [hG'_row (by decide : (2 : Fin 3) ≠ 1) 2, hG_entry 2 2,
      Matrix.one_apply_eq, hV2, hU2, hAinv_U2, dotProduct_sub]
    have he1 : dotProduct eLast (A⁻¹ *ᵥ uPlus) = (A⁻¹ *ᵥ uPlus) (Fin.last n) := by
      change dotProduct (Pi.single (Fin.last n) 1) (A⁻¹ *ᵥ uPlus) = _
      rw [single_dotProduct, one_mul]
    have he2 : dotProduct eLast eLast = 1 := by
      change dotProduct (Pi.single (Fin.last n) 1) (Pi.single (Fin.last n) 1) = 1
      rw [single_dotProduct, one_mul, Pi.single_eq_same]
    rw [he1, he2]
    ring
  have h10 : G₃' 1 0 = dotProduct uPlus (A⁻¹ *ᵥ oneV) * x + 1 * y := by
    rw [hG'_row1 0, hG_entry 1 0, hG_entry 2 0,
      Matrix.one_apply_ne (by decide : (1 : Fin 3) ≠ 0),
      Matrix.one_apply_ne (by decide : (2 : Fin 3) ≠ 0), zero_add, zero_add,
      hV1, hV2, hU0]
    have hcomb : dotProduct uTilde (A⁻¹ *ᵥ fun j => oneV j * x + uR j * y) +
        cLast * dotProduct eLast (A⁻¹ *ᵥ fun j => oneV j * x + uR j * y) =
        dotProduct uPlus (A⁻¹ *ᵥ fun j => oneV j * x + uR j * y) := by
      rw [← huTilde_add, add_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [hcomb, hAinv_U0, dotProduct_add, dotProduct_smul, dotProduct_smul,
      dotProduct_single, mul_one, h_uPlus_0, smul_eq_mul, smul_eq_mul]
    ring
  have h11 : G₃' 1 1 = 1 + dotProduct uPlus (A⁻¹ *ᵥ oneV) * z + 1 * w := by
    rw [hG'_row1 1, hG_entry 1 1, hG_entry 2 1,
      Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (2 : Fin 3) ≠ 1), zero_add,
      hV1, hV2, hU1]
    have hcomb : 1 + dotProduct uTilde (A⁻¹ *ᵥ fun j => oneV j * z + uR j * w) +
        cLast * dotProduct eLast (A⁻¹ *ᵥ fun j => oneV j * z + uR j * w) =
        1 + dotProduct uPlus (A⁻¹ *ᵥ fun j => oneV j * z + uR j * w) := by
      rw [add_assoc, ← huTilde_add, add_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [hcomb, hAinv_U1, dotProduct_add, dotProduct_smul, dotProduct_smul,
      dotProduct_single, mul_one, h_uPlus_0, smul_eq_mul, smul_eq_mul]
    ring
  have h12 : G₃' 1 2 = dotProduct uPlus (A⁻¹ *ᵥ uPlus) := by
    rw [hG'_row1 2, hG_entry 1 2, hG_entry 2 2,
      Matrix.one_apply_ne (by decide : (1 : Fin 3) ≠ 2), zero_add,
      Matrix.one_apply_eq, hV1, hV2, hU2, hAinv_U2, dotProduct_sub, dotProduct_sub]
    have hut_e : dotProduct uTilde eLast = 0 := by
      simp [eLast, dotProduct_single, uTilde]
    have hel_e : dotProduct eLast eLast = 1 := by
      simp [eLast, dotProduct_single]
    rw [hut_e, sub_zero, hel_e]
    have hring : 1 + (dotProduct eLast (A⁻¹ *ᵥ uPlus) - 1) =
        dotProduct eLast (A⁻¹ *ᵥ uPlus) := by ring
    rw [hring, ← huTilde_add, add_dotProduct, smul_dotProduct, smul_eq_mul]
  have hG3'_det : G₃'.det = gram1
      (dotProduct oneV (A⁻¹ *ᵥ oneV)) 1
      (dotProduct uPlus (A⁻¹ *ᵥ oneV)) 1
      (dotProduct oneV (A⁻¹ *ᵥ uPlus) - 1) (dotProduct uPlus (A⁻¹ *ᵥ uPlus))
      ((A⁻¹ *ᵥ oneV) (Fin.last n)) 0
      ((A⁻¹ *ᵥ uPlus) (Fin.last n))
      x y z w := by
    rw [det_fin3_eq_det3, h00, h01, h02, h10, h11, h12, h20, h21, h22]
    rfl
  have hPermDet : (M.submatrix id σ).det = A.det * G₃'.det := by
    rw [hDecomp, hSylvester]
    exact congrArg (A.det * ·) hRowOp
  have hsign_sq : (-1 : K) ^ n * (-1 : K) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc
    M.det = ((-1 : K) ^ n * (-1 : K) ^ n) * M.det := by rw [hsign_sq, one_mul]
    _ = (-1 : K) ^ n * ((-1 : K) ^ n * M.det) := by rw [mul_assoc]
    _ = (-1 : K) ^ n * (M.submatrix id σ).det := by rw [hM_perm]
    _ = (-1 : K) ^ n * A.det * G₃'.det := by rw [hPermDet, mul_assoc]
    _ = _ := by rw [hG3'_det]

end FieldSpecializations

end LegendreDeterminants
