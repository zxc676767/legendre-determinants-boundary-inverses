module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import LegendreDeterminants.ArithmeticInvariants
public import LegendreDeterminants.BorderedMinor

@[expose] public section

/-!
# Section 6 (Part I): Cyclotomic Residue Generating Functions and Hankel Master Inverses

This module formalizes the cyclotomic residue generating-function theory and Companion Hankel
Master Boundary Inverses (**Theorem 1.6(A)–(B)**):
* `ZMod p`-indexed primitive roots of unity `zetaMod`, quadratic Gauss sum `gaussTau`,
  `gaussTau^2 = (-1)^n p`, and half-interval quadratic-residue power sums;
* Vandermonde–Gauss decompositions of `Hp`, `HpM1`, and `revUVec`;
* `F(X) * P_N(X) = X^p - 1` and `F'(x_r) * P_N(x_r) = p * x_r⁻¹`;
* Explicit Lagrange inverse `V0InvMat` of `V0Mat` and basis formulas for `V0⁻¹ *ᵥ {1, e_0, e_1, e_n}`;
* All six cyclotomic residue power sums `S_{-1}, S_0, S_1, S_2, S_3, S_4` via
  Euler–Lagrange polynomial interpolation and exact Taylor division;
* **Theorem 1.6(A) & (B)** over Mathlib's canonical cyclotomic field `CyclotomicField p ℚ`:
  Sherman–Morrison and `2 × 2` Woodbury boundary inverse formulas for `(Hp ℚ p n)⁻¹` and
  `(HpM1 ℚ p n)⁻¹`, plus `(HpM1 ℚ p n).det`.
-/

namespace LegendreDeterminants

noncomputable section

open Matrix Polynomial BigOperators

local instance instNeZeroOfFactPrime {p : ℕ} [Fact p.Prime] : NeZero p :=
  ⟨(Fact.out : p.Prime).ne_zero⟩

private lemma int_eq_zero_of_dvd_of_lt {p : ℕ} {m : ℤ}
    (hdvd : (p : ℤ) ∣ m) (hlo : -(p : ℤ) < m) (hhi : m < (p : ℤ)) :
    m = 0 := by
  rcases hdvd with ⟨q, rfl⟩
  by_cases hq0 : q = 0
  · simp [hq0]
  · exfalso
    rcases lt_or_gt_of_ne hq0 with hq_neg | hq_pos
    · have hq_le : q ≤ -1 := by omega
      have hp_nonneg : (0 : ℤ) ≤ (p : ℤ) := Nat.cast_nonneg p
      nlinarith
    · have hq_ge : 1 ≤ q := by omega
      have hp_nonneg : (0 : ℤ) ≤ (p : ℤ) := Nat.cast_nonneg p
      nlinarith

section CyclotomicGeneralField

variable {E : Type*} [Field E]

/-- `ZMod p`-indexed power `ζ^(a.val)` of a `p`-th root of unity `ζ ∈ E`. -/
def zetaMod (p : ℕ) (ζ : E) (a : ZMod p) : E :=
  ζ ^ a.val

lemma zetaMod_zero (p : ℕ) [Fact p.Prime] (ζ : E) :
    zetaMod p ζ 0 = 1 := by
  simp [zetaMod]

lemma zetaMod_ne_zero {p : ℕ} [Fact p.Prime] {ζ : E} (hζ : IsPrimitiveRoot ζ p) (a : ZMod p) :
    zetaMod p ζ a ≠ 0 := by
  have hζ0 : ζ ≠ 0 := by
    intro h0
    have hp_pos : 0 < p := (Fact.out : p.Prime).pos
    have h1 := hζ.pow_eq_one
    rw [h0, zero_pow hp_pos.ne'] at h1
    exact zero_ne_one h1
  exact pow_ne_zero _ hζ0

lemma zetaMod_add {p : ℕ} [Fact p.Prime] {ζ : E} (hζ : IsPrimitiveRoot ζ p) (a b : ZMod p) :
    zetaMod p ζ (a + b) = zetaMod p ζ a * zetaMod p ζ b := by
  unfold zetaMod
  rw [ZMod.val_add]
  have hdiv : (a.val + b.val) % p + p * ((a.val + b.val) / p) = a.val + b.val :=
    Nat.mod_add_div (a.val + b.val) p
  calc
    ζ ^ ((a.val + b.val) % p)
        = ζ ^ ((a.val + b.val) % p) * (ζ ^ p) ^ ((a.val + b.val) / p) := by
          rw [hζ.pow_eq_one, one_pow, mul_one]
    _ = ζ ^ ((a.val + b.val) % p + p * ((a.val + b.val) / p)) := by
          rw [← pow_mul, ← pow_add]
    _ = ζ ^ (a.val + b.val) := by rw [hdiv]
    _ = ζ ^ a.val * ζ ^ b.val := pow_add ζ a.val b.val

lemma zetaMod_sum {ι : Type*} {p : ℕ} [Fact p.Prime] {ζ : E} (hζ : IsPrimitiveRoot ζ p)
    (s : Finset ι) (f : ι → ZMod p) :
    zetaMod p ζ (∑ i ∈ s, f i) = ∏ i ∈ s, zetaMod p ζ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zetaMod_zero]
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, zetaMod_add hζ, ih]

lemma zetaMod_neg {p : ℕ} [Fact p.Prime] {ζ : E} (hζ : IsPrimitiveRoot ζ p) (a : ZMod p) :
    zetaMod p ζ (-a) = (zetaMod p ζ a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [← zetaMod_add hζ, add_neg_cancel, zetaMod_zero]

lemma zetaMod_zpow {p : ℕ} [Fact p.Prime] {ζ : E} (hζ : IsPrimitiveRoot ζ p)
    (a : ZMod p) (m : ℤ) :
    (zetaMod p ζ a) ^ m = zetaMod p ζ ((m : ZMod p) * a) := by
  induction m using Int.induction_on with
  | zero =>
    simp [zetaMod_zero]
  | succ k ih =>
    rw [zpow_add_one₀ (zetaMod_ne_zero hζ a), ih]
    push_cast
    rw [add_mul, one_mul, zetaMod_add hζ]
  | pred k ih =>
    rw [zpow_sub_one₀ (zetaMod_ne_zero hζ a), ih]
    push_cast
    rw [sub_mul, one_mul, sub_eq_add_neg, zetaMod_add hζ, zetaMod_neg hζ]

lemma zetaMod_natPow {p : ℕ} [Fact p.Prime] {ζ : E} (hζ : IsPrimitiveRoot ζ p)
    (a : ZMod p) (k : ℕ) :
    (zetaMod p ζ a) ^ k = zetaMod p ζ ((k : ZMod p) * a) := by
  simpa using zetaMod_zpow hζ a (k : ℤ)

lemma zetaMod_pow_p {p : ℕ} [Fact p.Prime] {ζ : E} (hζ : IsPrimitiveRoot ζ p) (a : ZMod p) :
    (zetaMod p ζ a) ^ p = 1 := by
  rw [zetaMod_natPow hζ, CharP.cast_eq_zero (ZMod p) p, zero_mul, zetaMod_zero]

lemma zetaMod_injective {p : ℕ} [Fact p.Prime] {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    Function.Injective (zetaMod p ζ) := by
  intro a b hab
  have hval : a.val = b.val := hζ.pow_inj a.val_lt b.val_lt hab
  exact ZMod.val_injective p hval

lemma sum_zetaMod_eq_zero {p : ℕ} [Fact p.Prime] {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    ∑ a : ZMod p, zetaMod p ζ a = 0 := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have h1_ne : zetaMod p ζ 1 ≠ 1 := by
    intro h
    rw [← zetaMod_zero p ζ] at h
    have h10 : (1 : ZMod p) = 0 := zetaMod_injective hζ h
    have : p = 1 := (ZMod.one_eq_zero_iff).mp h10
    omega
  have hmul : zetaMod p ζ 1 * (∑ a : ZMod p, zetaMod p ζ a) =
      ∑ a : ZMod p, zetaMod p ζ a := by
    rw [Finset.mul_sum]
    conv_lhs =>
      arg 2; ext a
      rw [← zetaMod_add hζ 1 a, add_comm]
    exact Equiv.sum_comp (Equiv.addRight (1 : ZMod p)) (fun b => zetaMod p ζ b)
  have hsub : (zetaMod p ζ 1 - 1) * (∑ a : ZMod p, zetaMod p ζ a) = 0 := by
    rw [sub_mul, one_mul, hmul, sub_self]
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr h1_ne)

lemma sum_zetaMod_mul {p : ℕ} [Fact p.Prime] {ζ : E} (hζ : IsPrimitiveRoot ζ p) (c : ZMod p) :
    ∑ a : ZMod p, zetaMod p ζ (c * a) = if c = 0 then (p : E) else 0 := by
  by_cases hc : c = 0
  · subst hc
    simp [zetaMod_zero, ZMod.card]
  · simp only [hc, ↓reduceIte]
    have hcomp := Equiv.sum_comp (Equiv.mulLeft₀ c hc) (fun b => zetaMod p ζ b)
    simpa using hcomp.trans (sum_zetaMod_eq_zero hζ)

/-- Quadratic character `(a / p)` on `ZMod p` cast into `E`. -/
def chiMod (E : Type*) [CommRing E] (p : ℕ) [Fact p.Prime] (a : ZMod p) : E :=
  chiK E p (a.val : ℤ)

lemma chiMod_intCast {p : ℕ} [Fact p.Prime] (k : ℤ) :
    chiMod E p (k : ZMod p) = chiK E p k := by
  apply chiK_mod
  simp

lemma chiMod_natCast {p : ℕ} [Fact p.Prime] (k : ℕ) :
    chiMod E p (k : ZMod p) = chiK E p (k : ℤ) := by
  simpa using chiMod_intCast (E := E) (p := p) (k : ℤ)

@[simp]
lemma chiMod_zero {p : ℕ} [Fact p.Prime] :
    chiMod E p 0 = 0 := by
  simp [chiMod]

@[simp]
lemma chiMod_one {p : ℕ} [Fact p.Prime] :
    chiMod E p 1 = 1 := by
  simpa using chiMod_intCast (E := E) (p := p) 1

lemma chiMod_mul {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    chiMod E p (a * b) = chiMod E p a * chiMod E p b := by
  have hab : ((((a.val : ℤ) * (b.val : ℤ)) : ℤ) : ZMod p) = a * b := by
    simp
  rw [← hab, chiMod_intCast, chiK_mul]
  rfl

lemma chiMod_sq_one {p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) :
    chiMod E p a * chiMod E p a = 1 := by
  apply chiK_sq_one E p
  intro hdvd
  have hz : ((a.val : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
  simp at hz
  exact ha hz

lemma chiMod_neg_one {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) :
    chiMod E p (-1) = (-1 : E) ^ n := by
  rw [show (-1 : ZMod p) = ((-1 : ℤ) : ZMod p) by simp, chiMod_intCast,
    chiK_neg_pow E p n hpn 1, chiK_one, mul_one]

/-- Map `i ↦ (i + 1)² mod p` sending `Fin n` onto the `n` nonzero quadratic residues in `ZMod p`. -/
def sqMap (p n : ℕ) (i : Fin n) : ZMod p :=
  (((i.val + 1 : ℕ) : ZMod p)) ^ 2

lemma sqMap_ne_zero {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (i : Fin n) :
    sqMap p n i ≠ 0 := by
  unfold sqMap
  apply pow_ne_zero 2
  intro h0
  have hdvd : p ∣ (i.val + 1) := (ZMod.natCast_eq_zero_iff (i.val + 1) p).mp h0
  have hle : p ≤ i.val + 1 := Nat.le_of_dvd (Nat.succ_pos _) hdvd
  omega

lemma sqMap_injective {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) :
    Function.Injective (sqMap p n) := by
  intro i j hij
  unfold sqMap at hij
  have hprod : (((i.val + 1 : ℕ) : ZMod p) - ((j.val + 1 : ℕ) : ZMod p)) *
      (((i.val + 1 : ℕ) : ZMod p) + ((j.val + 1 : ℕ) : ZMod p)) = 0 := by
    linear_combination hij
  rcases mul_eq_zero.mp hprod with hsub | hadd
  · have heq : ((i.val + 1 : ℕ) : ZMod p) = ((j.val + 1 : ℕ) : ZMod p) := sub_eq_zero.mp hsub
    have hval : (i.val + 1) % p = (j.val + 1) % p := by
      have hv := congrArg ZMod.val heq
      rwa [ZMod.val_natCast, ZMod.val_natCast] at hv
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
    ext; omega
  · exfalso
    have hz : (((i.val + 1 + (j.val + 1) : ℕ) : ZMod p)) = 0 := by
      rw [Nat.cast_add]; exact hadd
    have hdvd : p ∣ (i.val + 1 + (j.val + 1)) := (ZMod.natCast_eq_zero_iff _ p).mp hz
    have hle : p ≤ i.val + 1 + (j.val + 1) := Nat.le_of_dvd (by omega) hdvd
    omega

/-- Finset `R ⊆ (ZMod p)ˣ` of the `n` nonzero quadratic residues modulo `p = 2n + 1`. -/
def resFinset (p : ℕ) [Fact p.Prime] : Finset (ZMod p) :=
  Finset.univ.filter fun a : ZMod p => a ≠ 0 ∧ legendreSym p (a.val : ℤ) = 1

/-- Finset `N ⊆ (ZMod p)ˣ` of the `n` quadratic nonresidues modulo `p = 2n + 1`. -/
def nonresFinset (p : ℕ) [Fact p.Prime] : Finset (ZMod p) :=
  Finset.univ.filter fun b : ZMod p => b ≠ 0 ∧ legendreSym p (b.val : ℤ) = -1

lemma resFinset_eq_image_sqMap {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) :
    resFinset p = Finset.univ.image (sqMap p n) := by
  ext a
  simp only [resFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨ha0, hleg⟩
    have ha_cast : ((a.val : ℤ) : ZMod p) = a := by simp
    have ha_cast0 : ((a.val : ℤ) : ZMod p) ≠ 0 := by rwa [ha_cast]
    have hsq : IsSquare a := by
      have hsq' := (legendreSym.eq_one_iff p ha_cast0).mp hleg
      rwa [ha_cast] at hsq'
    rcases hsq with ⟨y, rfl⟩
    have hy0 : y ≠ 0 := fun h => by subst h; simp at ha0
    have hy_pos : 0 < y.val := Nat.pos_of_ne_zero fun h => hy0 ((ZMod.val_eq_zero y).mp h)
    have hy_lt : y.val < p := y.val_lt
    by_cases hle : y.val ≤ n
    · refine ⟨⟨y.val - 1, by omega⟩, ?_⟩
      unfold sqMap
      have h1 : y.val - 1 + 1 = y.val := by omega
      rw [h1, ZMod.natCast_zmod_val, sq]
    · refine ⟨⟨p - y.val - 1, by omega⟩, ?_⟩
      unfold sqMap
      have h1 : p - y.val - 1 + 1 = p - y.val := by omega
      rw [h1]
      have hneg : ((p - y.val : ℕ) : ZMod p) = -y := by
        rw [Nat.cast_sub (le_of_lt hy_lt), CharP.cast_eq_zero (ZMod p) p, zero_sub,
          ZMod.natCast_zmod_val]
      rw [hneg, neg_sq, sq]
  · rintro ⟨i, rfl⟩
    refine ⟨sqMap_ne_zero hpn i, ?_⟩
    have hcast : (((sqMap p n i).val : ℤ) : ZMod p) = sqMap p n i := by simp
    have hne0 : (((sqMap p n i).val : ℤ) : ZMod p) ≠ 0 := by
      rw [hcast]; exact sqMap_ne_zero hpn i
    rw [legendreSym.eq_one_iff p hne0, hcast]
    exact ⟨((i.val + 1 : ℕ) : ZMod p), by unfold sqMap; ring⟩

lemma card_resFinset {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) :
    (resFinset p).card = n := by
  rw [resFinset_eq_image_sqMap hpn, Finset.card_image_of_injective _ (sqMap_injective hpn),
    Finset.card_univ, Fintype.card_fin]

lemma univ_zmod_partition {p : ℕ} [Fact p.Prime] :
    Disjoint ({(0 : ZMod p)} : Finset (ZMod p)) (resFinset p) ∧
    Disjoint ({(0 : ZMod p)} ∪ resFinset p) (nonresFinset p) ∧
    ({(0 : ZMod p)} ∪ resFinset p) ∪ nonresFinset p = (Finset.univ : Finset (ZMod p)) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [resFinset]
  · rw [Finset.disjoint_left]
    intro a ha hb
    simp only [nonresFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hb
    simp only [resFinset, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
      Finset.mem_univ, true_and] at ha
    rcases ha with rfl | ⟨_, h1⟩
    · exact hb.1 rfl
    · omega
  · ext a
    simp only [Finset.mem_union, Finset.mem_singleton, resFinset, nonresFinset,
      Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    by_cases ha0 : a = 0
    · exact Or.inl (Or.inl ha0)
    · have ha_cast0 : ((a.val : ℤ) : ZMod p) ≠ 0 := by simpa using ha0
      rcases legendreSym.eq_one_or_neg_one p ha_cast0 with h1 | hm1
      · exact Or.inl (Or.inr ⟨ha0, h1⟩)
      · exact Or.inr ⟨ha0, hm1⟩

lemma card_nonresFinset {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) :
    (nonresFinset p).card = n := by
  rcases univ_zmod_partition (p := p) with ⟨hd1, hd2, hunion⟩
  have hcard : (({(0 : ZMod p)} ∪ resFinset p) ∪ nonresFinset p).card =
      (Finset.univ : Finset (ZMod p)).card := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
    Finset.card_singleton, card_resFinset hpn, Finset.card_univ, ZMod.card] at hcard
  omega

lemma sum_zmod_decomp {p : ℕ} [Fact p.Prime] (f : ZMod p → E) :
    (∑ a : ZMod p, f a) = f 0 + (∑ a ∈ resFinset p, f a) + (∑ b ∈ nonresFinset p, f b) := by
  rcases univ_zmod_partition (p := p) with ⟨hd1, hd2, hunion⟩
  rw [← hunion, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]

lemma prod_zmod_decomp {M : Type*} [CommMonoid M] {p : ℕ} [Fact p.Prime] (f : ZMod p → M) :
    (∏ a : ZMod p, f a) = f 0 * (∏ a ∈ resFinset p, f a) * (∏ b ∈ nonresFinset p, f b) := by
  rcases univ_zmod_partition (p := p) with ⟨hd1, hd2, hunion⟩
  rw [← hunion, Finset.prod_union hd2, Finset.prod_union hd1, Finset.prod_singleton]

lemma chiMod_eq_one_of_mem_res {p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : a ∈ resFinset p) :
    chiMod E p a = 1 := by
  simp only [resFinset, Finset.mem_filter, Finset.mem_univ, true_and] at ha
  unfold chiMod chiK
  rw [ha.2]; simp

lemma chiMod_eq_neg_one_of_mem_nonres {p : ℕ} [Fact p.Prime] {b : ZMod p}
    (hb : b ∈ nonresFinset p) :
    chiMod E p b = -1 := by
  simp only [nonresFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hb
  unfold chiMod chiK
  rw [hb.2]; simp

lemma sum_chiMod_eq_zero {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) :
    ∑ a : ZMod p, chiMod E p a = 0 := by
  rw [sum_zmod_decomp (fun a => chiMod E p a), chiMod_zero, zero_add]
  have hr : ∑ a ∈ resFinset p, chiMod E p a = (n : E) := by
    rw [Finset.sum_congr rfl fun a ha => chiMod_eq_one_of_mem_res ha]
    simp [card_resFinset hpn]
  have hn : ∑ b ∈ nonresFinset p, chiMod E p b = -(n : E) := by
    rw [Finset.sum_congr rfl fun b hb => chiMod_eq_neg_one_of_mem_nonres hb]
    simp [card_nonresFinset hpn]
  rw [hr, hn, add_neg_cancel]

/-- Quadratic Gauss sum `τ_p = ∑_{a ∈ ZMod p} χ(a) ζ^a`. -/
def gaussTau (p : ℕ) [Fact p.Prime] (ζ : E) : E :=
  ∑ a : ZMod p, chiMod E p a * zetaMod p ζ a

lemma sum_chiMod_zetaMod_mul {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1)
    {ζ : E} (c : ZMod p) :
    ∑ a : ZMod p, chiMod E p a * zetaMod p ζ (c * a) = chiMod E p c * gaussTau p ζ := by
  by_cases hc : c = 0
  · subst hc
    simp [zetaMod_zero, sum_chiMod_eq_zero hpn]
  · have hsq : chiMod E p c * chiMod E p c = 1 := chiMod_sq_one hc
    calc
      ∑ a : ZMod p, chiMod E p a * zetaMod p ζ (c * a)
          = ∑ a : ZMod p, chiMod E p c * (chiMod E p (c * a) * zetaMod p ζ (c * a)) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [chiMod_mul c a, ← mul_assoc, ← mul_assoc, hsq, one_mul]
      _ = chiMod E p c * ∑ a : ZMod p, (chiMod E p (c * a) * zetaMod p ζ (c * a)) := by
            rw [← Finset.mul_sum]
      _ = chiMod E p c * gaussTau p ζ := by
            congr 1
            exact Equiv.sum_comp (Equiv.mulLeft₀ c hc) (fun b => chiMod E p b * zetaMod p ζ b)

/-- Quadratic Gauss sum square identity `τ_p² = (-1)^n p` (`p = 2n + 1`). -/
theorem gaussTau_sq {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    (gaussTau p ζ) ^ 2 = (-1 : E) ^ n * (p : E) := by
  have hdouble : (gaussTau p ζ) ^ 2 =
      ∑ b : ZMod p, ∑ a : ZMod p, chiMod E p a * chiMod E p b * zetaMod p ζ (a + b) := by
    rw [sq, gaussTau, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    rw [zetaMod_add hζ]; ring
  have hinner : ∀ b : ZMod p,
      (∑ a : ZMod p, chiMod E p a * chiMod E p b * zetaMod p ζ (a + b)) =
        ∑ c : ZMod p, chiMod E p c * (if b = 0 then 0 else zetaMod p ζ ((c + 1) * b)) := by
    intro b
    by_cases hb : b = 0
    · subst hb; simp
    · simp only [hb, ↓reduceIte]
      rw [← Equiv.sum_comp (Equiv.mulRight₀ b hb)
        (fun a => chiMod E p a * chiMod E p b * zetaMod p ζ (a + b))]
      refine Finset.sum_congr rfl fun c _ => ?_
      change chiMod E p (c * b) * chiMod E p b * zetaMod p ζ (c * b + b) =
        chiMod E p c * zetaMod p ζ ((c + 1) * b)
      rw [chiMod_mul c b, mul_assoc (chiMod E p c), chiMod_sq_one hb, mul_one,
        show c * b + b = (c + 1) * b by ring]
  rw [hdouble, Finset.sum_congr rfl fun b _ => hinner b, Finset.sum_comm]
  have hsum_b : ∀ c : ZMod p,
      (∑ b : ZMod p, if b = 0 then (0 : E) else zetaMod p ζ ((c + 1) * b)) =
        (if c = -1 then (p : E) else 0) - 1 := by
    intro c
    have hfull := sum_zetaMod_mul hζ (c + 1)
    have hsplit : (∑ b : ZMod p, zetaMod p ζ ((c + 1) * b)) =
        1 + ∑ b : ZMod p, if b = 0 then (0 : E) else zetaMod p ζ ((c + 1) * b) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
      simp only [mul_zero, zetaMod_zero]
      congr 1
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod p))]
      simp only [↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hb0 : b ≠ 0 := Finset.ne_of_mem_erase hb
      simp [hb0]
    have hiff : c + 1 = 0 ↔ c = -1 := by
      constructor <;> intro h
      · linear_combination h
      · subst h; ring
    rw [hsplit] at hfull
    simp only [hiff] at hfull
    linear_combination hfull
  calc
    ∑ c : ZMod p, ∑ b : ZMod p, chiMod E p c * (if b = 0 then 0 else zetaMod p ζ ((c + 1) * b))
        = ∑ c : ZMod p, chiMod E p c * ((if c = -1 then (p : E) else 0) - 1) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [← Finset.mul_sum, hsum_b c]
    _ = (∑ c : ZMod p, if c = -1 then chiMod E p c * (p : E) else 0) -
          ∑ c : ZMod p, chiMod E p c := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun c _ => ?_
          split_ifs <;> ring
    _ = chiMod E p (-1) * (p : E) := by
          simp [sum_chiMod_eq_zero hpn]
    _ = (-1 : E) ^ n * (p : E) := by
          rw [chiMod_neg_one hpn]

lemma sum_res_add_nonres {p : ℕ} [Fact p.Prime] {ζ : E} (hζ : IsPrimitiveRoot ζ p)
    (c : ZMod p) :
    (∑ a ∈ resFinset p, zetaMod p ζ (c * a)) + (∑ b ∈ nonresFinset p, zetaMod p ζ (c * b)) =
      (if c = 0 then (p : E) else 0) - 1 := by
  have h := sum_zmod_decomp (p := p) (fun a => zetaMod p ζ (c * a))
  rw [sum_zetaMod_mul hζ c, mul_zero, zetaMod_zero] at h
  linear_combination -h

lemma sum_res_sub_nonres {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1)
    {ζ : E} (c : ZMod p) :
    (∑ a ∈ resFinset p, zetaMod p ζ (c * a)) - (∑ b ∈ nonresFinset p, zetaMod p ζ (c * b)) =
      chiMod E p c * gaussTau p ζ := by
  have h := sum_zmod_decomp (p := p) (fun a => chiMod E p a * zetaMod p ζ (c * a))
  rw [sum_chiMod_zetaMod_mul hpn c, chiMod_zero, zero_mul, zero_add] at h
  have hr : ∑ a ∈ resFinset p, chiMod E p a * zetaMod p ζ (c * a) =
      ∑ a ∈ resFinset p, zetaMod p ζ (c * a) := by
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [chiMod_eq_one_of_mem_res ha, one_mul]
  have hn : ∑ b ∈ nonresFinset p, chiMod E p b * zetaMod p ζ (c * b) =
      - ∑ b ∈ nonresFinset p, zetaMod p ζ (c * b) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [chiMod_eq_neg_one_of_mem_nonres hb, neg_one_mul]
  rw [hr, hn] at h
  linear_combination -h

lemma two_mul_sum_res {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) (c : ZMod p) :
    2 * (∑ a ∈ resFinset p, zetaMod p ζ (c * a)) =
      (if c = 0 then (p : E) else 0) - 1 + chiMod E p c * gaussTau p ζ := by
  have h1 := sum_res_add_nonres hζ c
  have h2 := sum_res_sub_nonres hpn (ζ := ζ) c
  linear_combination h1 + h2

lemma two_mul_sum_nonres {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) (c : ZMod p) :
    2 * (∑ b ∈ nonresFinset p, zetaMod p ζ (c * b)) =
      (if c = 0 then (p : E) else 0) - 1 - chiMod E p c * gaussTau p ζ := by
  have h1 := sum_res_add_nonres hζ c
  have h2 := sum_res_sub_nonres hpn (ζ := ζ) c
  linear_combination h1 - h2

/-- Half-interval quadratic residue nodes `x_0 = 1` and `x_r = ζ^(r²)` (`0 ≤ r ≤ n`). -/
def xr (p n : ℕ) (ζ : E) (r : Fin (n + 1)) : E :=
  zetaMod p ζ (((r.val : ZMod p)) ^ 2)

@[simp]
lemma xr_zero (p n : ℕ) [Fact p.Prime] (ζ : E) :
    xr p n ζ 0 = 1 := by
  simp [xr, zetaMod_zero]

lemma xr_succ (p n : ℕ) (ζ : E) (i : Fin n) :
    xr p n ζ i.succ = zetaMod p ζ (sqMap p n i) := by
  simp [xr, sqMap]

lemma xr_ne_zero {p n : ℕ} [Fact p.Prime] {ζ : E} (hζ : IsPrimitiveRoot ζ p)
    (r : Fin (n + 1)) :
    xr p n ζ r ≠ 0 :=
  zetaMod_ne_zero hζ _

lemma xr_pow_p {p n : ℕ} [Fact p.Prime] {ζ : E} (hζ : IsPrimitiveRoot ζ p)
    (r : Fin (n + 1)) :
    (xr p n ζ r) ^ p = 1 :=
  zetaMod_pow_p hζ _

lemma xr_injective {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    Function.Injective (xr p n ζ) := by
  intro r s
  refine Fin.cases ?_ (fun i => ?_) r <;> refine Fin.cases ?_ (fun j => ?_) s
  · intro _; rfl
  · intro h
    exfalso
    rw [xr_zero, xr_succ, ← zetaMod_zero p ζ] at h
    exact sqMap_ne_zero hpn j (zetaMod_injective hζ h).symm
  · intro h
    exfalso
    rw [xr_succ, xr_zero, ← zetaMod_zero p ζ] at h
    exact sqMap_ne_zero hpn i (zetaMod_injective hζ h)
  · intro h
    rw [xr_succ, xr_succ] at h
    exact congrArg Fin.succ (sqMap_injective hpn (zetaMod_injective hζ h))

lemma sum_weighted_xr_zpow {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) (m : ℤ) :
    (∑ r : Fin (n + 1), (if r = 0 then (1 : E) else 2) * (xr p n ζ r) ^ m) =
      gaussTau p ζ * chiK E p m + if (m : ZMod p) = 0 then (p : E) else 0 := by
  rw [Fin.sum_univ_succ]
  simp only [↓reduceIte, xr_zero, one_zpow, mul_one, Fin.succ_ne_zero]
  rw [← Finset.mul_sum]
  have hsum : (∑ i : Fin n, (xr p n ζ i.succ) ^ m) =
      ∑ a ∈ resFinset p, zetaMod p ζ ((m : ZMod p) * a) := by
    rw [resFinset_eq_image_sqMap hpn, Finset.sum_image fun i _ j _ h => sqMap_injective hpn h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [xr_succ, zetaMod_zpow hζ]
  rw [hsum, two_mul_sum_res hpn hζ (m : ZMod p), chiMod_intCast]
  ring

/-- Vandermonde matrix `V_0 = [x_r^j]_{0 ≤ j, r ≤ n}` of Section 3. -/
def V0Mat (p n : ℕ) (ζ : E) : Matrix (Fin (n + 1)) (Fin (n + 1)) E :=
  Matrix.of fun j r => (xr p n ζ r) ^ j.val

/-- Diagonal weight matrix `Λ_c = diag(1, 2 x_1^c, ..., 2 x_n^c)`. -/
def LambdaMat (p n : ℕ) (ζ : E) (c : ℤ) : Matrix (Fin (n + 1)) (Fin (n + 1)) E :=
  Matrix.diagonal fun r => if r = 0 then 1 else 2 * (xr p n ζ r) ^ c

/-- Rank-`1` outer product `u vᵀ`. -/
def outerMat {m : ℕ} (u v : Fin m → E) : Matrix (Fin m) (Fin m) E :=
  Matrix.of fun i j => u i * v j

/-- Weight vector `λ_{n+1} = (1, 2 x_1^{n+1}, ..., 2 x_n^{n+1})ᵀ`. -/
def lambdaVecNp1 (p n : ℕ) (ζ : E) : Fin (n + 1) → E :=
  fun r => if r = 0 then 1 else 2 * (xr p n ζ r) ^ (n + 1)

/-- **Lemma 3.1 (eq. 3.2)**: `τ_p H_p = V_0 Λ_0 V_0ᵀ - p e_0 e_0ᵀ`. -/
theorem Hp_vandermonde_decomp {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    gaussTau p ζ • Hp E p n =
      V0Mat p n ζ * LambdaMat p n ζ 0 * (V0Mat p n ζ)ᵀ -
        (p : E) • outerMat (Pi.single 0 1) (Pi.single 0 1) := by
  ext j k
  have hprod : (V0Mat p n ζ * LambdaMat p n ζ 0 * (V0Mat p n ζ)ᵀ) j k =
      ∑ r : Fin (n + 1), (if r = 0 then (1 : E) else 2) *
        (xr p n ζ r) ^ ((j : ℤ) + (k : ℤ)) := by
    rw [Matrix.mul_assoc]
    simp only [V0Mat, LambdaMat, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
      Matrix.of_apply, zpow_zero, mul_one]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [zpow_add₀ (xr_ne_zero hζ r), zpow_natCast, zpow_natCast]
    split_ifs <;> ring
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
    hprod, sum_weighted_xr_zpow hpn hζ ((j : ℤ) + (k : ℤ))]
  have hdiv0 : (((j : ℤ) + (k : ℤ) : ℤ) : ZMod p) = 0 ↔ j = 0 ∧ k = 0 := by
    constructor
    · intro hz
      have hdvd : (p : ℤ) ∣ ((j : ℤ) + (k : ℤ)) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz
      have hj_le : j.val ≤ n := Nat.le_of_lt_succ j.isLt
      have hk_le : k.val ≤ n := Nat.le_of_lt_succ k.isLt
      have h0 := int_eq_zero_of_dvd_of_lt hdvd (by omega) (by omega)
      exact ⟨Fin.ext (by rw [Fin.val_zero]; omega), Fin.ext (by rw [Fin.val_zero]; omega)⟩
    · rintro ⟨rfl, rfl⟩; simp
  rw [if_congr hdiv0 rfl rfl]
  simp only [Hp, outerMat, Matrix.of_apply, Pi.single_apply]
  by_cases hj : j = 0 <;> by_cases hk : k = 0 <;> simp [hj, hk]

/-- **Lemma 3.1 (eq. 3.3)**: `τ_p H_p^{(-1)} = V_0 Λ_{-1} V_0ᵀ - p (e_0 e_1ᵀ + e_1 e_0ᵀ)`. -/
theorem HpM1_vandermonde_decomp {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    let e1 : Fin (n + 1) := ⟨1, Nat.lt_succ_of_le hn⟩
    gaussTau p ζ • HpM1 E p n =
      V0Mat p n ζ * LambdaMat p n ζ (-1) * (V0Mat p n ζ)ᵀ -
        (p : E) • (outerMat (Pi.single 0 1) (Pi.single e1 1) +
          outerMat (Pi.single e1 1) (Pi.single 0 1)) := by
  intro e1
  have he1_ne0 : e1 ≠ 0 := by simp [e1, Fin.ext_iff]
  ext j k
  have hprod : (V0Mat p n ζ * LambdaMat p n ζ (-1) * (V0Mat p n ζ)ᵀ) j k =
      ∑ r : Fin (n + 1), (if r = 0 then (1 : E) else 2) *
        (xr p n ζ r) ^ ((j : ℤ) + (k : ℤ) - 1) := by
    rw [Matrix.mul_assoc]
    simp only [V0Mat, LambdaMat, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
      Matrix.of_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    by_cases hr : r = 0
    · subst hr; simp
    · simp only [hr, ↓reduceIte]
      rw [show (j : ℤ) + (k : ℤ) - 1 = (j : ℤ) + (-1 + (k : ℤ)) by ring,
        zpow_add₀ (xr_ne_zero hζ r), zpow_add₀ (xr_ne_zero hζ r), zpow_natCast, zpow_natCast]
      ring
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.add_apply,
    smul_eq_mul, smul_eq_mul, hprod, sum_weighted_xr_zpow hpn hζ ((j : ℤ) + (k : ℤ) - 1)]
  have hdiv1 : (((j : ℤ) + (k : ℤ) - 1 : ℤ) : ZMod p) = 0 ↔
      (j = 0 ∧ k = e1) ∨ (j = e1 ∧ k = 0) := by
    constructor
    · intro hz
      have hdvd : (p : ℤ) ∣ ((j : ℤ) + (k : ℤ) - 1) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz
      have hj_le : j.val ≤ n := Nat.le_of_lt_succ j.isLt
      have hk_le : k.val ≤ n := Nat.le_of_lt_succ k.isLt
      have h0 := int_eq_zero_of_dvd_of_lt hdvd (by omega) (by omega)
      by_cases hj0 : j.val = 0
      · left; exact ⟨Fin.ext (by rw [Fin.val_zero]; exact hj0), Fin.ext (by simp [e1]; omega)⟩
      · right; exact ⟨Fin.ext (by simp [e1]; omega), Fin.ext (by rw [Fin.val_zero]; omega)⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [e1]
  rw [if_congr hdiv1 rfl rfl]
  simp only [HpM1, outerMat, Matrix.of_apply, Pi.single_apply]
  by_cases hj0 : j = 0
  · subst hj0
    by_cases hk1 : k = e1 <;> simp [hk1, he1_ne0, Ne.symm he1_ne0]
  · by_cases hj1 : j = e1
    · subst hj1
      by_cases hk0 : k = 0 <;> simp [hk0, he1_ne0, Ne.symm he1_ne0]
    · simp [hj0, hj1]

/-- **Lemma 3.1 (reversed vector identity)**:
`τ_p (-1)^n (ℛ u) = V_0 λ_{n+1} - p e_n`. -/
theorem revUVec_vandermonde_decomp {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    (gaussTau p ζ * (-1 : E) ^ n) • revUVec E p n =
      V0Mat p n ζ *ᵥ lambdaVecNp1 p n ζ - (p : E) • Pi.single (Fin.last n) 1 := by
  ext j
  have hmul : (V0Mat p n ζ *ᵥ lambdaVecNp1 p n ζ) j =
      ∑ r : Fin (n + 1), (if r = 0 then (1 : E) else 2) *
        (xr p n ζ r) ^ ((j : ℤ) + (n : ℤ) + 1) := by
    simp only [V0Mat, lambdaVecNp1, mulVec, dotProduct, Matrix.of_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : r = 0
    · subst hr; simp
    · simp only [hr, ↓reduceIte]
      rw [show (j : ℤ) + (n : ℤ) + 1 = (j : ℤ) + ((n + 1 : ℕ) : ℤ) by push_cast; ring,
        zpow_add₀ (xr_ne_zero hζ r), zpow_natCast, zpow_natCast]
      ring
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hmul,
    sum_weighted_xr_zpow hpn hζ ((j : ℤ) + (n : ℤ) + 1), revUVec, Pi.single_apply]
  have hchi : chiK E p ((j : ℤ) + (n : ℤ) + 1) = (-1 : E) ^ n * chiK E p ((n : ℤ) - (j : ℤ)) := by
    have hmod : (((j : ℤ) + (n : ℤ) + 1 : ℤ) : ZMod p) = ((-((n : ℤ) - (j : ℤ)) : ℤ) : ZMod p) := by
      have hpz : ((p : ℤ) : ZMod p) = 0 := by simp
      have hdiff : ((j : ℤ) + (n : ℤ) + 1) - (-((n : ℤ) - (j : ℤ))) = (p : ℤ) := by omega
      have : ((((j : ℤ) + (n : ℤ) + 1) - (-((n : ℤ) - (j : ℤ))) : ℤ) : ZMod p) = 0 := by
        rw [hdiff, hpz]
      simpa [sub_eq_zero] using this
    rw [chiK_mod E p _ _ hmod, chiK_neg_pow E p n hpn]
  have hdivn : (((j : ℤ) + (n : ℤ) + 1 : ℤ) : ZMod p) = 0 ↔ j = Fin.last n := by
    constructor
    · intro hz
      have hdvd : (p : ℤ) ∣ (((j : ℤ) + (n : ℤ) + 1) - (p : ℤ)) :=
        dvd_sub ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz) (dvd_refl _)
      have hj_le : j.val ≤ n := Nat.le_of_lt_succ j.isLt
      have h0 := int_eq_zero_of_dvd_of_lt hdvd (by omega) (by omega)
      ext; simp [Fin.val_last]; omega
    · rintro rfl
      have hsum : ((Fin.last n : ℕ) : ℤ) + (n : ℤ) + 1 = (p : ℤ) := by
        simp [Fin.val_last]; omega
      rw [hsum]; simp
  rw [hchi, if_congr hdivn rfl rfl]
  by_cases hjn : j = Fin.last n
  · subst hjn; simp
  · simp only [hjn, ↓reduceIte, mul_zero, sub_zero, add_zero]
    ring

/-- Helper identity `6 * ∑_{k=0}^m k² = m (m + 1) (2m + 1)`. -/
private lemma six_mul_sum_sq (m : ℕ) :
    6 * (∑ k ∈ Finset.range (m + 1), k ^ 2) = m * (m + 1) * (2 * m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

lemma prod_xr_eq_one {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 2 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    ∏ r : Fin (n + 1), xr p n ζ r = 1 := by
  unfold xr
  rw [← zetaMod_sum hζ]
  have hsum : (∑ r : Fin (n + 1), ((r.val : ZMod p)) ^ 2) = 0 := by
    have h6 : (6 : ZMod p) * (∑ r : Fin (n + 1), ((r.val : ZMod p)) ^ 2) = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => ((k : ZMod p)) ^ 2) (n + 1)]
      have hcast : ((6 * ∑ k ∈ Finset.range (n + 1), k ^ 2 : ℕ) : ZMod p) =
          ((n * (n + 1) * p : ℕ) : ZMod p) := by
        rw [six_mul_sum_sq n, ← hpn]
      simp only [Nat.cast_mul, Nat.cast_sum, Nat.cast_pow,
        CharP.cast_eq_zero (ZMod p) p, mul_zero] at hcast
      simpa using hcast
    have h6_ne : (6 : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ 6 := (ZMod.natCast_eq_zero_iff 6 p).mp h0
      have hle : p ≤ 6 := Nat.le_of_dvd (by decide) hdvd
      interval_cases p
      all_goals omega
    exact (mul_eq_zero.mp h6).resolve_left h6_ne
  rw [hsum, zetaMod_zero]

lemma prod_nonres_eq_one {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 2 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    ∏ b ∈ nonresFinset p, zetaMod p ζ b = 1 := by
  have hsum_all : (∑ a : ZMod p, a) = 0 := by
    have h2 : (2 : ZMod p) * (∑ a : ZMod p, a) = 0 := by
      rw [two_mul]
      conv_lhs =>
        arg 2
        rw [← Equiv.sum_comp (Equiv.neg (ZMod p)) (fun a => a)]
      rw [← Finset.sum_add_distrib]
      simp
    have h2_ne : (2 : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
      have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
      omega
    exact (mul_eq_zero.mp h2).resolve_left h2_ne
  have hprod_all : ∏ a : ZMod p, zetaMod p ζ a = 1 := by
    rw [← zetaMod_sum hζ, hsum_all, zetaMod_zero]
  rw [prod_zmod_decomp (p := p) (fun a => zetaMod p ζ a), zetaMod_zero, one_mul] at hprod_all
  have hprod_res : ∏ a ∈ resFinset p, zetaMod p ζ a = 1 := by
    have hxr := prod_xr_eq_one hpn hn hζ
    rw [Fin.prod_univ_succ, xr_zero, one_mul] at hxr
    rw [resFinset_eq_image_sqMap hpn, Finset.prod_image fun i _ j _ h => sqMap_injective hpn h]
    simpa [xr_succ] using hxr
  rw [hprod_res, one_mul] at hprod_all
  exact hprod_all

/-- Universal elementary symmetric coefficient formulas for `∏_{s ∈ S} (X - C (u s))`. -/
lemma prod_X_sub_C_monic {α : Type*} (S : Finset α) (u : α → E) :
    (∏ s ∈ S, (X - C (u s))).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun s _ => Polynomial.monic_X_sub_C (u s)

lemma prod_X_sub_C_natDegree {α : Type*} (S : Finset α) (u : α → E) :
    (∏ s ∈ S, (X - C (u s))).natDegree = S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
      (Polynomial.monic_X_sub_C (u a)).natDegree_mul (prod_X_sub_C_monic T u),
      Polynomial.natDegree_X_sub_C, ih, add_comm]

lemma prod_X_sub_C_coeff_card {α : Type*} (S : Finset α) (u : α → E) :
    (∏ s ∈ S, (X - C (u s))).coeff S.card = 1 := by
  rw [← prod_X_sub_C_natDegree S u]
  exact (prod_X_sub_C_monic S u).leadingCoeff

lemma prod_X_sub_C_coeff_pred {α : Type*} (S : Finset α) (u : α → E) (h1 : 1 ≤ S.card) :
    (∏ s ∈ S, (X - C (u s))).coeff (S.card - 1) = - ∑ s ∈ S, u s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp at h1
  | @insert a T ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    simp only [Nat.add_sub_cancel]
    by_cases hT : T.card = 0
    · rw [Finset.card_eq_zero.mp hT]
      simp
    · have hT1 : 1 ≤ T.card := Nat.pos_of_ne_zero hT
      have hmul : ((X - C (u a)) * ∏ s ∈ T, (X - C (u s))).coeff T.card =
          (∏ s ∈ T, (X - C (u s))).coeff (T.card - 1) -
            u a * (∏ s ∈ T, (X - C (u s))).coeff T.card := by
        rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        congr 1
        have hTc : T.card = (T.card - 1) + 1 := by omega
        conv_lhs => rw [hTc, mul_comm X _, Polynomial.coeff_mul_X]
      rw [hmul, ih hT1, prod_X_sub_C_coeff_card T u]
      ring

lemma two_mul_prod_X_sub_C_coeff_sub_two {α : Type*} (S : Finset α) (u : α → E)
    (h2 : 2 ≤ S.card) :
    2 * (∏ s ∈ S, (X - C (u s))).coeff (S.card - 2) =
      (∑ s ∈ S, u s) ^ 2 - ∑ s ∈ S, (u s) ^ 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp at h2
  | @insert a T ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.sum_insert ha,
      Finset.card_insert_of_notMem ha]
    by_cases hT2 : 2 ≤ T.card
    · have hsub : T.card + 1 - 2 = T.card - 1 := by omega
      rw [hsub]
      have hmul : ((X - C (u a)) * ∏ s ∈ T, (X - C (u s))).coeff (T.card - 1) =
          (∏ s ∈ T, (X - C (u s))).coeff (T.card - 2) -
            u a * (∏ s ∈ T, (X - C (u s))).coeff (T.card - 1) := by
        rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        congr 1
        have hTc : T.card - 1 = (T.card - 2) + 1 := by omega
        conv_lhs => rw [hTc, mul_comm X _, Polynomial.coeff_mul_X]
      rw [hmul, mul_sub, ih hT2, prod_X_sub_C_coeff_pred T u (by omega)]
      ring
    · have hT1 : T.card = 1 := by
        have := Finset.card_insert_of_notMem ha
        omega
      rcases Finset.card_eq_one.mp hT1 with ⟨b, rfl⟩
      simp only [Finset.card_singleton, Nat.reduceAdd, Nat.sub_self, Finset.prod_singleton,
        Finset.sum_singleton]
      have hc0 : ((X - C (u a)) * (X - C (u b))).coeff 0 = u a * u b := by
        rw [Polynomial.mul_coeff_zero, Polynomial.coeff_sub, Polynomial.coeff_X_zero,
          Polynomial.coeff_C_zero, Polynomial.coeff_sub, Polynomial.coeff_X_zero,
          Polynomial.coeff_C_zero]
        ring
      rw [hc0]; ring

lemma prod_X_sub_C_coeff_zero {α : Type*} (S : Finset α) (u : α → E) :
    (∏ s ∈ S, (X - C (u s))).coeff 0 = (-1 : E) ^ S.card * ∏ s ∈ S, u s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
      Polynomial.mul_coeff_zero, ih, Polynomial.coeff_sub, Polynomial.coeff_X_zero,
      Polynomial.coeff_C_zero, pow_succ]
    ring

lemma prod_X_sub_C_coeff_one {α : Type*} (S : Finset α) (u : α → E)
    (hu : ∀ s ∈ S, u s ≠ 0) :
    (∏ s ∈ S, (X - C (u s))).coeff 1 =
      -(-1 : E) ^ S.card * (∏ s ∈ S, u s) * (∑ s ∈ S, (u s)⁻¹) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Polynomial.coeff_one]
  | @insert a T ha ih =>
    have ha0 : u a ≠ 0 := hu a (Finset.mem_insert_self a T)
    have huT : ∀ s ∈ T, u s ≠ 0 := fun s hs => hu s (Finset.mem_insert_of_mem hs)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha,
      Finset.card_insert_of_notMem ha]
    have hc1 : ((X - C (u a)) * ∏ s ∈ T, (X - C (u s))).coeff 1 =
        (∏ s ∈ T, (X - C (u s))).coeff 0 - u a * (∏ s ∈ T, (X - C (u s))).coeff 1 := by
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, mul_comm X _,
        Polynomial.coeff_mul_X]
    rw [hc1, prod_X_sub_C_coeff_zero T u, ih huT, pow_succ]
    have hainv : u a * (u a)⁻¹ = 1 := mul_inv_cancel₀ ha0
    calc
      (-1 : E) ^ T.card * (∏ s ∈ T, u s) -
          u a * (-(-1 : E) ^ T.card * (∏ s ∈ T, u s) * (∑ s ∈ T, (u s)⁻¹))
          = (-1 : E) ^ T.card * (∏ s ∈ T, u s) * ((u a * (u a)⁻¹) + u a * (∑ s ∈ T, (u s)⁻¹)) := by
            rw [hainv]; ring
      _ = -((-1 : E) ^ T.card * -1) * (u a * ∏ s ∈ T, u s) * ((u a)⁻¹ + ∑ s ∈ T, (u s)⁻¹) := by
            ring

lemma two_mul_prod_X_sub_C_coeff_two {α : Type*} (S : Finset α) (u : α → E)
    (hu : ∀ s ∈ S, u s ≠ 0) :
    2 * (∏ s ∈ S, (X - C (u s))).coeff 2 =
      (-1 : E) ^ S.card * (∏ s ∈ S, u s) *
        ((∑ s ∈ S, (u s)⁻¹) ^ 2 - ∑ s ∈ S, ((u s)⁻¹) ^ 2) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Polynomial.coeff_one]
  | @insert a T ha ih =>
    have ha0 : u a ≠ 0 := hu a (Finset.mem_insert_self a T)
    have huT : ∀ s ∈ T, u s ≠ 0 := fun s hs => hu s (Finset.mem_insert_of_mem hs)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha, Finset.sum_insert ha,
      Finset.card_insert_of_notMem ha]
    have hc2 : ((X - C (u a)) * ∏ s ∈ T, (X - C (u s))).coeff 2 =
        (∏ s ∈ T, (X - C (u s))).coeff 1 - u a * (∏ s ∈ T, (X - C (u s))).coeff 2 := by
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        show (2 : ℕ) = 1 + 1 from rfl, mul_comm X _, Polynomial.coeff_mul_X]
    have hih := ih huT
    have hc1 := prod_X_sub_C_coeff_one T u huT
    have hainv : u a * (u a)⁻¹ = 1 := mul_inv_cancel₀ ha0
    rw [hc2, pow_succ]
    linear_combination -u a * hih + 2 * hc1 +
      2 * (-1 : E) ^ T.card * (∏ s ∈ T, u s) * (∑ s ∈ T, (u s)⁻¹) * hainv

/-- Cyclotomic quadratic-residue polynomial `F(X) = ∏_{r=0}^n (X - x_r)`. -/
def F_poly (p n : ℕ) (ζ : E) : E[X] :=
  ∏ r : Fin (n + 1), (X - C (xr p n ζ r))

/-- Cyclotomic nonresidue polynomial `P_N(X) = ∏_{b ∈ N} (X - ζ^b)`. -/
def PN_poly (p : ℕ) [Fact p.Prime] (ζ : E) : E[X] :=
  ∏ b ∈ nonresFinset p, (X - C (zetaMod p ζ b))

lemma F_poly_eval_xr (p n : ℕ) (ζ : E) (r : Fin (n + 1)) :
    (F_poly p n ζ).eval (xr p n ζ r) = 0 := by
  unfold F_poly
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp)

/-- Factorization `F(X) * P_N(X) = X^p - 1` (eq. 3.1). -/
theorem F_poly_mul_PN_poly {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    F_poly p n ζ * PN_poly p ζ = X ^ p - 1 := by
  have hF : F_poly p n ζ =
      (X - 1) * ∏ a ∈ resFinset p, (X - C (zetaMod p ζ a)) := by
    unfold F_poly
    rw [Fin.prod_univ_succ, xr_zero, map_one]
    congr 1
    rw [resFinset_eq_image_sqMap hpn, Finset.prod_image fun i _ j _ h => sqMap_injective hpn h]
    exact Finset.prod_congr rfl fun i _ => by rw [xr_succ]
  have hall : F_poly p n ζ * PN_poly p ζ = ∏ a : ZMod p, (X - C (zetaMod p ζ a)) := by
    rw [prod_zmod_decomp (p := p) (fun a => X - C (zetaMod p ζ a)),
      zetaMod_zero, map_one, hF]
    rfl
  rw [hall]
  let lhs : E[X] := ∏ a : ZMod p, (X - C (zetaMod p ζ a))
  have hlhs_monic : lhs.Monic := prod_X_sub_C_monic Finset.univ (zetaMod p ζ)
  have hlhs_deg : lhs.natDegree = p := by
    rw [prod_X_sub_C_natDegree, Finset.card_univ, ZMod.card]
  have hrhs_monic : (X ^ p - (1 : E[X])).Monic := by
    rw [show (1 : E[X]) = C (1 : E) from rfl]
    exact Polynomial.monic_X_pow_sub_C (1 : E) (Fact.out : p.Prime).ne_zero
  have hrhs_deg : (X ^ p - (1 : E[X])).natDegree = p := by
    rw [show (1 : E[X]) = C (1 : E) from rfl]
    exact Polynomial.natDegree_X_pow_sub_C (n := p) (a := (1 : E))
  apply Polynomial.eq_of_degree_sub_lt_of_eval_index_eq (s := (Finset.univ : Finset (ZMod p)))
    (v := zetaMod p ζ) (fun a _ b _ h => zetaMod_injective hζ h)
  · rw [Finset.card_univ, ZMod.card]
    have hdeg_lhs : lhs.degree = (p : WithBot ℕ) := by
      rw [Polynomial.degree_eq_natDegree hlhs_monic.ne_zero, hlhs_deg]
    have hdeg_rhs : (X ^ p - (1 : E[X])).degree = (p : WithBot ℕ) := by
      rw [Polynomial.degree_eq_natDegree hrhs_monic.ne_zero, hrhs_deg]
    have hdeg_eq : lhs.degree = (X ^ p - (1 : E[X])).degree := hdeg_lhs.trans hdeg_rhs.symm
    have hlc_eq : lhs.leadingCoeff = (X ^ p - (1 : E[X])).leadingCoeff := by
      rw [hlhs_monic.leadingCoeff, hrhs_monic.leadingCoeff]
    calc
      (lhs - (X ^ p - 1)).degree < lhs.degree :=
        degree_sub_lt_left hdeg_eq hlhs_monic.ne_zero hlc_eq
      _ = (p : WithBot ℕ) := hdeg_lhs
  · intro a _
    have hl0 : lhs.eval (zetaMod p ζ a) = 0 := by
      dsimp [lhs]
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp)
    rw [hl0, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      zetaMod_pow_p hζ a, sub_self]

/-- **Lemma 3.2(a)**: `F'(x_r) * P_N(x_r) = p * x_r⁻¹` for every `0 ≤ r ≤ n`. -/
theorem F_poly_deriv_mul_PN_eval {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) (r : Fin (n + 1)) :
    (derivative (F_poly p n ζ)).eval (xr p n ζ r) * (PN_poly p ζ).eval (xr p n ζ r) =
      (p : E) * (xr p n ζ r)⁻¹ := by
  have hderiv := congrArg Polynomial.derivative (F_poly_mul_PN_poly hpn hζ)
  rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
    Polynomial.derivative_one, sub_zero] at hderiv
  have heval := congrArg (Polynomial.eval (xr p n ζ r)) hderiv
  simp only [Polynomial.eval_add, Polynomial.eval_mul, F_poly_eval_xr, zero_mul, add_zero,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] at heval
  rw [heval]
  congr 1
  apply eq_inv_of_mul_eq_one_left
  have hp_pos : 1 ≤ p := (Fact.out : p.Prime).pos
  rw [← pow_succ, Nat.sub_add_cancel hp_pos]
  exact xr_pow_p hζ r

/-- Reduced polynomial `F_r(X) = ∏_{s ≠ r} (X - x_s)` satisfying `(X - x_r) * F_r(X) = F(X)`. -/
def Fr_poly (p n : ℕ) (ζ : E) (r : Fin (n + 1)) : E[X] :=
  ∏ s ∈ Finset.univ.erase r, (X - C (xr p n ζ s))

lemma X_sub_xr_mul_Fr_poly (p n : ℕ) (ζ : E) (r : Fin (n + 1)) :
    (X - C (xr p n ζ r)) * Fr_poly p n ζ r = F_poly p n ζ := by
  unfold Fr_poly F_poly
  exact Finset.mul_prod_erase Finset.univ (fun s => X - C (xr p n ζ s)) (Finset.mem_univ r)

lemma Fr_poly_eval_self {p n : ℕ} (ζ : E) (r : Fin (n + 1)) :
    (Fr_poly p n ζ r).eval (xr p n ζ r) = (derivative (F_poly p n ζ)).eval (xr p n ζ r) := by
  have h := congrArg Polynomial.derivative (X_sub_xr_mul_Fr_poly p n ζ r)
  rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
    Polynomial.derivative_C, sub_zero, one_mul] at h
  have hev := congrArg (Polynomial.eval (xr p n ζ r)) h
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, sub_self, zero_mul, add_zero] at hev
  exact hev

lemma Fr_poly_coeff_n (p n : ℕ) (ζ : E) (r : Fin (n + 1)) :
    (Fr_poly p n ζ r).coeff n = 1 := by
  unfold Fr_poly
  have hcard : (Finset.univ.erase r).card = n := by simp
  have hc := prod_X_sub_C_coeff_card (Finset.univ.erase r) (xr p n ζ)
  rwa [hcard] at hc

/-- Lagrange basis polynomial `L_r(X) = F_r(X) / F'(x_r)` of degree `n`. -/
def L_basis (p n : ℕ) (ζ : E) (r : Fin (n + 1)) : E[X] :=
  C ((derivative (F_poly p n ζ)).eval (xr p n ζ r))⁻¹ * Fr_poly p n ζ r

lemma L_basis_natDegree_le (p n : ℕ) (ζ : E) (r : Fin (n + 1)) :
    (L_basis p n ζ r).natDegree ≤ n := by
  unfold L_basis
  refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
  unfold Fr_poly
  rw [prod_X_sub_C_natDegree]
  simp

/-- Explicit inverse matrix `V_0⁻¹ = [[X^j] L_r(X)]_{0 ≤ r, j ≤ n}` of `V_0`. -/
def V0InvMat (p n : ℕ) (ζ : E) : Matrix (Fin (n + 1)) (Fin (n + 1)) E :=
  Matrix.of fun r j => (L_basis p n ζ r).coeff j.val

lemma V0InvMat_mulVec_en (p n : ℕ) (ζ : E) (r : Fin (n + 1)) :
    (V0InvMat p n ζ *ᵥ Pi.single (Fin.last n) 1) r =
      ((derivative (F_poly p n ζ)).eval (xr p n ζ r))⁻¹ := by
  simp only [V0InvMat, mulVec, dotProduct_single, mul_one, Matrix.of_apply, Fin.val_last,
    L_basis, Polynomial.coeff_C_mul, Fr_poly_coeff_n, mul_one]

/-- Helper: evaluation and `coeff` commute with `Finset.sum` on `E[X]`. -/
lemma poly_eval_sum {ι : Type*} (S : Finset ι) (f : ι → E[X]) (x : E) :
    (∑ i ∈ S, f i).eval x = ∑ i ∈ S, (f i).eval x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih => rw [Finset.sum_insert ha, Polynomial.eval_add, ih, Finset.sum_insert ha]

lemma poly_coeff_sum {ι : Type*} (S : Finset ι) (f : ι → E[X]) (k : ℕ) :
    (∑ i ∈ S, f i).coeff k = ∑ i ∈ S, (f i).coeff k := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih => rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]

/-- Helper lemma: dividing a polynomial `A` whose first `k` coefficients vanish (`coeff 0 .. k-1`)
by `X^k` produces a quotient `Q` with `A = X^k * Q`, `Q.coeff j = A.coeff (j + k)`,
and `Q.natDegree ≤ d` whenever `A.natDegree ≤ d + k`. -/
lemma exists_div_X_pow {A : E[X]} :
    ∀ {k d : ℕ}, (∀ i < k, A.coeff i = 0) → A.natDegree ≤ d + k →
      ∃ Q : E[X], A = X ^ k * Q ∧ Q.natDegree ≤ d ∧ Q.coeff d = A.coeff (d + k)
  | 0, d, _, hdeg =>
    ⟨A, by simp, by simpa using hdeg, by simp⟩
  | k + 1, d, hzero, hdeg => by
    have hA0 : A.coeff 0 = 0 := hzero 0 (Nat.zero_lt_succ k)
    let A1 : E[X] := A.divX
    have hA_eq : A = X * A1 := by
      have := Polynomial.X_mul_divX_add A
      rw [hA0, map_zero, add_zero] at this
      exact this.symm
    have hA1_coeff : ∀ j : ℕ, A1.coeff j = A.coeff (j + 1) := fun _ => Polynomial.coeff_divX
    have hzero1 : ∀ i < k, A1.coeff i = 0 := fun i hi => by
      rw [hA1_coeff]; exact hzero (i + 1) (Nat.succ_lt_succ hi)
    have hdeg1 : A1.natDegree ≤ d + k := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [hA1_coeff]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rcases exists_div_X_pow hzero1 hdeg1 with ⟨Q, hQ_eq, hQ_deg, hQ_coeff⟩
    refine ⟨Q, ?_, hQ_deg, ?_⟩
    · rw [hA_eq, hQ_eq, pow_succ', mul_assoc]
    · rw [hQ_coeff, hA1_coeff, add_assoc]

end CyclotomicGeneralField

section CyclotomicCharZero

variable {E : Type*} [Field E] [CharZero E]

lemma gaussTau_ne_zero {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    gaussTau p ζ ≠ 0 := by
  intro h0
  have hsq := gaussTau_sq hpn hζ
  rw [h0, sq, zero_mul] at hsq
  have hp0 : (p : E) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hm1 : (-1 : E) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  exact mul_ne_zero hm1 hp0 hsq.symm

lemma F_poly_deriv_eval_ne_zero {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) (r : Fin (n + 1)) :
    (derivative (F_poly p n ζ)).eval (xr p n ζ r) ≠ 0 := by
  intro h0
  have h := F_poly_deriv_mul_PN_eval hpn hζ r
  rw [h0, zero_mul] at h
  have hp0 : (p : E) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  exact mul_ne_zero hp0 (inv_ne_zero (xr_ne_zero hζ r)) h.symm

lemma L_basis_eval {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) (r s : Fin (n + 1)) :
    (L_basis p n ζ r).eval (xr p n ζ s) = if r = s then 1 else 0 := by
  unfold L_basis
  rw [Polynomial.eval_C_mul]
  by_cases hrs : r = s
  · subst hrs
    simp only [↓reduceIte, Fr_poly_eval_self]
    exact inv_mul_cancel₀ (F_poly_deriv_eval_ne_zero hpn hζ r)
  · simp only [hrs, ↓reduceIte]
    have hs_mem : s ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨Ne.symm hrs, Finset.mem_univ s⟩
    unfold Fr_poly
    rw [Polynomial.eval_prod]
    rw [Finset.prod_eq_zero hs_mem (by simp), mul_zero]

theorem V0InvMat_mul_V0Mat {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    V0InvMat p n ζ * V0Mat p n ζ = 1 := by
  ext r s
  simp only [V0InvMat, V0Mat, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  have heval : (L_basis p n ζ r).eval (xr p n ζ s) =
      ∑ j : Fin (n + 1), (L_basis p n ζ r).coeff j.val * (xr p n ζ s) ^ j.val := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (L_basis_natDegree_le p n ζ r)),
      ← Fin.sum_univ_eq_sum_range]
  rw [← heval, L_basis_eval hpn hζ r s]

theorem V0Mat_mul_V0InvMat {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    V0Mat p n ζ * V0InvMat p n ζ = 1 :=
  mul_eq_one_comm.mp (V0InvMat_mul_V0Mat hpn hζ)

/-- Euler–Lagrange leading-coefficient sum: for every polynomial `Q(X)` of degree `≤ n`,
`∑_{r=0}^n Q(x_r) / F'(x_r) = [X^n] Q(X)`. -/
theorem euler_lagrange_sum {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) (Q : E[X]) (hdeg : Q.natDegree ≤ n) :
    ∑ r : Fin (n + 1), Q.eval (xr p n ζ r) / (derivative (F_poly p n ζ)).eval (xr p n ζ r) =
      Q.coeff n := by
  let P : E[X] := ∑ r : Fin (n + 1), C (Q.eval (xr p n ζ r)) * L_basis p n ζ r
  have hQ_eq_P : Q = P := by
    apply Polynomial.eq_of_degrees_lt_of_eval_index_eq (s := (Finset.univ : Finset (Fin (n + 1))))
      (v := xr p n ζ) (fun r _ s _ h => xr_injective hpn hζ h)
    · rw [Finset.card_univ, Fintype.card_fin]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree
        (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hdeg))
    · rw [Finset.card_univ, Fintype.card_fin]
      refine lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr ?_)
      refine Nat.lt_succ_of_le (le_trans (Polynomial.natDegree_sum_le _ _) ?_)
      rw [Finset.fold_max_le]
      exact ⟨Nat.zero_le n, fun r _ =>
        le_trans (Polynomial.natDegree_C_mul_le _ _) (L_basis_natDegree_le p n ζ r)⟩
    · intro s _
      dsimp [P]
      rw [poly_eval_sum]
      simp_rw [Polynomial.eval_C_mul, L_basis_eval hpn hζ]
      simp
  have hcoeff : Q.coeff n = P.coeff n := congrArg (fun f => f.coeff n) hQ_eq_P
  rw [hcoeff]
  dsimp [P]
  rw [poly_coeff_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold L_basis
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Fr_poly_coeff_n, mul_one, div_eq_mul_inv]

/-- Sum of reciprocal nodes `Σ_{-1} = ∑_{s=0}^n x_s⁻¹ = (1 + (-1)^n τ_p) / 2` (eq. 3.6). -/
def SigmaM1 (p n : ℕ) (ζ : E) : E :=
  ∑ s : Fin (n + 1), (xr p n ζ s)⁻¹

lemma SigmaM1_eq {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    SigmaM1 p n ζ = (1 + (-1 : E) ^ n * gaussTau p ζ) / 2 := by
  have h := sum_weighted_xr_zpow hpn hζ (-1)
  have hm1_ne : ((-1 : ℤ) : ZMod p) ≠ 0 := by
    intro hz
    have hdvd : (p : ℤ) ∣ -1 := (ZMod.intCast_zmod_eq_zero_iff_dvd (-1) p).mp hz
    have hle : (p : ℤ) ≤ 1 := Int.le_of_dvd (by decide) (dvd_neg.mp hdvd)
    have hp2 := (Fact.out : p.Prime).two_le
    omega
  simp only [zpow_neg_one, hm1_ne, ↓reduceIte, add_zero] at h
  rw [chiK_neg_pow E p n hpn 1, chiK_one, mul_one] at h
  have hsplit : (∑ r : Fin (n + 1), (if r = 0 then (1 : E) else 2) * (xr p n ζ r)⁻¹) =
      2 * SigmaM1 p n ζ - 1 := by
    unfold SigmaM1
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [↓reduceIte, xr_zero, inv_one, mul_one, Fin.succ_ne_zero]
    rw [← Finset.mul_sum]
    ring
  rw [hsplit] at h
  linear_combination (1 / (2 : E)) * h

lemma V0InvMat_mulVec_one {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    V0InvMat p n ζ *ᵥ oneVec E n = Pi.single 0 1 := by
  have hV0_e0 : V0Mat p n ζ *ᵥ Pi.single 0 1 = oneVec E n := by
    ext j
    simp [V0Mat, oneVec, mulVec, dotProduct_single]
  rw [← hV0_e0, Matrix.mulVec_mulVec, V0InvMat_mul_V0Mat hpn hζ, Matrix.one_mulVec]

lemma V0InvMat_mulVec_e0 {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 2 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) (r : Fin (n + 1)) :
    (V0InvMat p n ζ *ᵥ Pi.single 0 1) r =
      (-1 : E) ^ n * (xr p n ζ r)⁻¹ / (derivative (F_poly p n ζ)).eval (xr p n ζ r) := by
  simp only [V0InvMat, mulVec, dotProduct_single, mul_one, Matrix.of_apply, Fin.val_zero,
    L_basis, Polynomial.coeff_C_mul]
  unfold Fr_poly
  have hcard : (Finset.univ.erase r).card = n := by simp
  rw [prod_X_sub_C_coeff_zero, hcard]
  have hprod_erase : (xr p n ζ r) * (∏ s ∈ Finset.univ.erase r, xr p n ζ s) = 1 := by
    rw [Finset.mul_prod_erase Finset.univ (xr p n ζ) (Finset.mem_univ r),
      prod_xr_eq_one hpn hn hζ]
  have hpe : (∏ s ∈ Finset.univ.erase r, xr p n ζ s) = (xr p n ζ r)⁻¹ :=
    eq_inv_of_mul_eq_one_right hprod_erase
  rw [hpe, div_eq_mul_inv]
  ring

lemma V0InvMat_mulVec_e1 {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 2 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) (r : Fin (n + 1)) :
    let e1 : Fin (n + 1) := ⟨1, Nat.lt_succ_of_le (by omega)⟩
    (V0InvMat p n ζ *ᵥ Pi.single e1 1) r =
      (-1 : E) ^ (n - 1) * (SigmaM1 p n ζ * (xr p n ζ r)⁻¹ - ((xr p n ζ r)⁻¹) ^ 2) /
        (derivative (F_poly p n ζ)).eval (xr p n ζ r) := by
  intro e1
  simp only [V0InvMat, mulVec, dotProduct_single, mul_one, Matrix.of_apply, e1,
    L_basis, Polynomial.coeff_C_mul]
  unfold Fr_poly
  have hcard : (Finset.univ.erase r).card = n := by simp
  rw [prod_X_sub_C_coeff_one _ _ (fun s _ => xr_ne_zero hζ s), hcard]
  have hprod_erase : (xr p n ζ r) * (∏ s ∈ Finset.univ.erase r, xr p n ζ s) = 1 := by
    rw [Finset.mul_prod_erase Finset.univ (xr p n ζ) (Finset.mem_univ r),
      prod_xr_eq_one hpn hn hζ]
  have hpe : (∏ s ∈ Finset.univ.erase r, xr p n ζ s) = (xr p n ζ r)⁻¹ :=
    eq_inv_of_mul_eq_one_right hprod_erase
  have hsum_erase : (∑ s ∈ Finset.univ.erase r, (xr p n ζ s)⁻¹) =
      SigmaM1 p n ζ - (xr p n ζ r)⁻¹ := by
    have hadd := Finset.add_sum_erase Finset.univ (fun s => (xr p n ζ s)⁻¹) (Finset.mem_univ r)
    change (xr p n ζ r)⁻¹ + (∑ s ∈ Finset.univ.erase r, (xr p n ζ s)⁻¹) = SigmaM1 p n ζ at hadd
    linear_combination hadd
  have hpow : -(-1 : E) ^ n = (-1 : E) ^ (n - 1) := by
    have hn_eq : n = (n - 1) + 1 := by omega
    conv_lhs => rw [hn_eq, pow_succ]
    ring
  rw [hpe, hsum_erase, hpow, div_eq_mul_inv]
  ring

/-- Cyclotomic residue power sums `S_m = ∑_{r=0}^n x_r^{-m} / F'(x_r)²` (**Lemma 3.3**). -/
def SmSum (p n : ℕ) (ζ : E) (m : ℤ) : E :=
  ∑ r : Fin (n + 1), (xr p n ζ r) ^ (-m) / ((derivative (F_poly p n ζ)).eval (xr p n ζ r)) ^ 2

lemma p_mul_SmSum {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) (m : ℤ) :
    (p : E) * SmSum p n ζ m =
      ∑ r : Fin (n + 1),
        ((xr p n ζ r) ^ (1 - m) * (PN_poly p ζ).eval (xr p n ζ r)) /
          (derivative (F_poly p n ζ)).eval (xr p n ζ r) := by
  unfold SmSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hFp0 := F_poly_deriv_eval_ne_zero hpn hζ r
  have hxr0 := xr_ne_zero hζ r
  have hrel := F_poly_deriv_mul_PN_eval hpn hζ r
  have hPN : (PN_poly p ζ).eval (xr p n ζ r) =
      (p : E) * (xr p n ζ r)⁻¹ / (derivative (F_poly p n ζ)).eval (xr p n ζ r) := by
    rw [eq_div_iff hFp0, mul_comm, hrel]
  rw [hPN, show (1 - m : ℤ) = 1 + (-m) by ring, zpow_add₀ hxr0, zpow_one]
  field_simp [hFp0, hxr0]

/-- Elementary symmetric coefficients of `F_poly` and `PN_poly` needed in Lemma 3.3. -/
private lemma F_and_PN_top_bottom_coeffs {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1)
    (hn : 2 ≤ n) {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    (F_poly p n ζ).natDegree = n + 1 ∧
    (PN_poly p ζ).natDegree = n ∧
    (F_poly p n ζ).coeff (n + 1) = 1 ∧
    (PN_poly p ζ).coeff n = 1 ∧
    (F_poly p n ζ).coeff n = -((gaussTau p ζ + 1) / 2) ∧
    (PN_poly p ζ).coeff (n - 1) = (gaussTau p ζ + 1) / 2 ∧
    (PN_poly p ζ).coeff (n - 2) - (F_poly p n ζ).coeff (n - 1) =
      (1 + chiK E p 2 * gaussTau p ζ) / 2 ∧
    (F_poly p n ζ).coeff 0 = (-1 : E) ^ (n + 1) ∧
    (PN_poly p ζ).coeff 0 = (-1 : E) ^ n ∧
    (F_poly p n ζ).coeff 1 = (-1 : E) ^ n * ((1 + (-1 : E) ^ n * gaussTau p ζ) / 2) ∧
    (PN_poly p ζ).coeff 1 = (-1 : E) ^ n * ((1 + (-1 : E) ^ n * gaussTau p ζ) / 2) ∧
    (PN_poly p ζ).coeff 2 + (F_poly p n ζ).coeff 2 =
      (-1 : E) ^ n * (1 + (-1 : E) ^ n * chiK E p 2 * gaussTau p ζ) / 2 := by
  have h1z : (1 : ZMod p) ≠ 0 := by
    intro h
    have : p = 1 := (ZMod.one_eq_zero_iff).mp h
    omega
  have h2z : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have := Nat.le_of_dvd (by decide) hdvd
    omega
  have hm1z : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr h1z
  have hm2z : (-2 : ZMod p) ≠ 0 := neg_ne_zero.mpr h2z
  have h1_ne0 : ((1 : ℤ) : ZMod p) ≠ 0 := by simp [h1z]
  have h2_ne0 : ((2 : ℤ) : ZMod p) ≠ 0 := by exact_mod_cast h2z
  have hm2_ne0 : ((-2 : ℤ) : ZMod p) ≠ 0 := by exact_mod_cast hm2z
  have hp1_F : ∑ r : Fin (n + 1), xr p n ζ r = (gaussTau p ζ + 1) / 2 := by
    have h := sum_weighted_xr_zpow hpn hζ 1
    simp only [zpow_one, chiK_one, mul_one, h1_ne0, ↓reduceIte, add_zero] at h
    have hsplit : (∑ r : Fin (n + 1), (if r = 0 then (1 : E) else 2) * xr p n ζ r) =
        2 * (∑ r : Fin (n + 1), xr p n ζ r) - 1 := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp [← Finset.mul_sum]; ring
    rw [hsplit] at h
    linear_combination (1 / (2 : E)) * h
  have hp1_PN : ∑ b ∈ nonresFinset p, zetaMod p ζ b = -(gaussTau p ζ + 1) / 2 := by
    have h := two_mul_sum_nonres hpn hζ 1
    simp only [one_mul, h1z, ↓reduceIte, zero_sub, chiMod_one] at h
    linear_combination (1 / (2 : E)) * h
  have hp2_F : ∑ r : Fin (n + 1), (xr p n ζ r) ^ 2 = (1 + chiK E p 2 * gaussTau p ζ) / 2 := by
    have h := sum_weighted_xr_zpow hpn hζ 2
    rw [ite_eq_right_iff.mpr fun h0 => False.elim (h2_ne0 h0), add_zero] at h
    have hsplit : (∑ r : Fin (n + 1), (if r = 0 then (1 : E) else 2) * (xr p n ζ r) ^ (2 : ℤ)) =
        2 * (∑ r : Fin (n + 1), (xr p n ζ r) ^ 2) - 1 := by
      have hz2 : ∀ r : Fin (n + 1), (xr p n ζ r) ^ (2 : ℤ) = (xr p n ζ r) ^ 2 := fun r => by
        rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
      simp_rw [hz2]
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp [← Finset.mul_sum]; ring
    rw [hsplit] at h
    linear_combination (1 / (2 : E)) * h
  have hp2_PN : ∑ b ∈ nonresFinset p, (zetaMod p ζ b) ^ 2 = (-1 - chiK E p 2 * gaussTau p ζ) / 2 := by
    have h := two_mul_sum_nonres hpn hζ 2
    have hchi2 : chiMod E p 2 = chiK E p 2 := by simpa using chiMod_natCast (E := E) (p := p) 2
    simp only [h2z, ↓reduceIte, zero_sub, hchi2] at h
    have hpow : ∑ b ∈ nonresFinset p, (zetaMod p ζ b) ^ 2 =
        ∑ b ∈ nonresFinset p, zetaMod p ζ (2 * b) :=
      Finset.sum_congr rfl fun b _ => by simpa using zetaMod_natPow hζ b 2
    rw [hpow]
    linear_combination (1 / (2 : E)) * h
  have hpm1_F : ∑ r : Fin (n + 1), (xr p n ζ r)⁻¹ = (1 + (-1 : E) ^ n * gaussTau p ζ) / 2 :=
    SigmaM1_eq hpn hζ
  have hpm1_PN : ∑ b ∈ nonresFinset p, (zetaMod p ζ b)⁻¹ = (-1 - (-1 : E) ^ n * gaussTau p ζ) / 2 := by
    have h := two_mul_sum_nonres hpn hζ (-1)
    simp only [hm1z, ↓reduceIte, zero_sub, chiMod_neg_one hpn] at h
    have hinv : ∑ b ∈ nonresFinset p, (zetaMod p ζ b)⁻¹ =
        ∑ b ∈ nonresFinset p, zetaMod p ζ (-1 * b) :=
      Finset.sum_congr rfl fun b _ => by simp [← zetaMod_neg hζ b]
    rw [hinv]
    linear_combination (1 / (2 : E)) * h
  have hpm2_F : ∑ r : Fin (n + 1), ((xr p n ζ r)⁻¹) ^ 2 =
      (1 + (-1 : E) ^ n * chiK E p 2 * gaussTau p ζ) / 2 := by
    have h := sum_weighted_xr_zpow hpn hζ (-2)
    rw [ite_eq_right_iff.mpr fun h0 => False.elim (hm2_ne0 h0), add_zero,
      chiK_neg_pow E p n hpn 2] at h
    have hsplit : (∑ r : Fin (n + 1), (if r = 0 then (1 : E) else 2) * (xr p n ζ r) ^ (-2 : ℤ)) =
        2 * (∑ r : Fin (n + 1), ((xr p n ζ r)⁻¹) ^ 2) - 1 := by
      have hz2 : ∀ r : Fin (n + 1), (xr p n ζ r) ^ (-2 : ℤ) = ((xr p n ζ r)⁻¹) ^ 2 := fun r => by
        rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, inv_pow]
      simp_rw [hz2]
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp [← Finset.mul_sum]; ring
    rw [hsplit] at h
    linear_combination (1 / (2 : E)) * h
  have hpm2_PN : ∑ b ∈ nonresFinset p, ((zetaMod p ζ b)⁻¹) ^ 2 =
      (-1 - (-1 : E) ^ n * chiK E p 2 * gaussTau p ζ) / 2 := by
    have h := two_mul_sum_nonres hpn hζ (-2)
    have hchim2 : chiMod E p (-2) = (-1 : E) ^ n * chiK E p 2 := by
      rw [show (-2 : ZMod p) = ((-2 : ℤ) : ZMod p) by simp, chiMod_intCast,
        chiK_neg_pow E p n hpn 2]
    simp only [hm2z, ↓reduceIte, zero_sub, hchim2] at h
    have hinv2 : ∑ b ∈ nonresFinset p, ((zetaMod p ζ b)⁻¹) ^ 2 =
        ∑ b ∈ nonresFinset p, zetaMod p ζ (-2 * b) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      have hz := zetaMod_zpow hζ b (-2)
      rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, ← inv_pow] at hz
      simpa using hz
    rw [hinv2]
    linear_combination (1 / (2 : E)) * h
  have hcardF : (Finset.univ : Finset (Fin (n + 1))).card = n + 1 := by simp
  have hcardPN : (nonresFinset p).card = n := card_nonresFinset hpn
  have hdegF : (F_poly p n ζ).natDegree = n + 1 := by
    unfold F_poly; rw [prod_X_sub_C_natDegree, hcardF]
  have hdegPN : (PN_poly p ζ).natDegree = n := by
    unfold PN_poly; rw [prod_X_sub_C_natDegree, hcardPN]
  have hcF_top : (F_poly p n ζ).coeff (n + 1) = 1 := by
    unfold F_poly
    have hc := prod_X_sub_C_coeff_card (Finset.univ : Finset (Fin (n + 1))) (xr p n ζ)
    rwa [hcardF] at hc
  have hcPN_top : (PN_poly p ζ).coeff n = 1 := by
    unfold PN_poly
    have hc := prod_X_sub_C_coeff_card (nonresFinset p) (zetaMod p ζ)
    rwa [hcardPN] at hc
  have hcF_n : (F_poly p n ζ).coeff n = -((gaussTau p ζ + 1) / 2) := by
    unfold F_poly
    have := prod_X_sub_C_coeff_pred (Finset.univ : Finset (Fin (n + 1))) (xr p n ζ) (by simp)
    simpa [hcardF, hp1_F] using this
  have hcPN_nm1 : (PN_poly p ζ).coeff (n - 1) = (gaussTau p ζ + 1) / 2 := by
    unfold PN_poly
    have hc := prod_X_sub_C_coeff_pred (nonresFinset p) (zetaMod p ζ) (by omega)
    rw [hcardPN, hp1_PN] at hc
    linear_combination hc
  have hc_sub2 : (PN_poly p ζ).coeff (n - 2) - (F_poly p n ζ).coeff (n - 1) =
      (1 + chiK E p 2 * gaussTau p ζ) / 2 := by
    have hF2 := two_mul_prod_X_sub_C_coeff_sub_two
      (Finset.univ : Finset (Fin (n + 1))) (xr p n ζ) (by simp; omega)
    have hPN2 := two_mul_prod_X_sub_C_coeff_sub_two
      (nonresFinset p) (zetaMod p ζ) (by omega)
    simp only [hcardF, show n + 1 - 2 = n - 1 by omega] at hF2
    rw [hcardPN] at hPN2
    change 2 * (F_poly p n ζ).coeff (n - 1) = _ at hF2
    change 2 * (PN_poly p ζ).coeff (n - 2) = _ at hPN2
    rw [hp1_F, hp2_F] at hF2
    rw [hp1_PN, hp2_PN] at hPN2
    linear_combination (1 / (2 : E)) * hPN2 - (1 / (2 : E)) * hF2
  have hcF_0 : (F_poly p n ζ).coeff 0 = (-1 : E) ^ (n + 1) := by
    unfold F_poly
    rw [prod_X_sub_C_coeff_zero, hcardF, prod_xr_eq_one hpn hn hζ, mul_one]
  have hcPN_0 : (PN_poly p ζ).coeff 0 = (-1 : E) ^ n := by
    unfold PN_poly
    rw [prod_X_sub_C_coeff_zero, hcardPN, prod_nonres_eq_one hpn hn hζ, mul_one]
  have hcF_1 : (F_poly p n ζ).coeff 1 =
      (-1 : E) ^ n * ((1 + (-1 : E) ^ n * gaussTau p ζ) / 2) := by
    unfold F_poly
    rw [prod_X_sub_C_coeff_one _ _ (fun r _ => xr_ne_zero hζ r), hcardF,
      prod_xr_eq_one hpn hn hζ, hpm1_F, pow_succ]
    ring
  have hcPN_1 : (PN_poly p ζ).coeff 1 =
      (-1 : E) ^ n * ((1 + (-1 : E) ^ n * gaussTau p ζ) / 2) := by
    unfold PN_poly
    rw [prod_X_sub_C_coeff_one _ _ (fun b _ => zetaMod_ne_zero hζ b), hcardPN,
      prod_nonres_eq_one hpn hn hζ, hpm1_PN]
    ring
  have hc_bot2 : (PN_poly p ζ).coeff 2 + (F_poly p n ζ).coeff 2 =
      (-1 : E) ^ n * (1 + (-1 : E) ^ n * chiK E p 2 * gaussTau p ζ) / 2 := by
    have hF_c2 := two_mul_prod_X_sub_C_coeff_two
      (Finset.univ : Finset (Fin (n + 1))) (xr p n ζ) (fun r _ => xr_ne_zero hζ r)
    have hPN_c2 := two_mul_prod_X_sub_C_coeff_two
      (nonresFinset p) (zetaMod p ζ) (fun b _ => zetaMod_ne_zero hζ b)
    change 2 * (F_poly p n ζ).coeff 2 = _ at hF_c2
    change 2 * (PN_poly p ζ).coeff 2 = _ at hPN_c2
    rw [hcardF, prod_xr_eq_one hpn hn hζ, hpm1_F, hpm2_F, pow_succ] at hF_c2
    rw [hcardPN, prod_nonres_eq_one hpn hn hζ, hpm1_PN, hpm2_PN] at hPN_c2
    linear_combination (1 / (2 : E)) * hPN_c2 + (1 / (2 : E)) * hF_c2
  exact ⟨hdegF, hdegPN, hcF_top, hcPN_top, hcF_n, hcPN_nm1, hc_sub2,
    hcF_0, hcPN_0, hcF_1, hcPN_1, hc_bot2⟩

/-- **Lemma 3.3**: All six cyclotomic residue power sums `S_{-1}, S_0, S_1, S_2, S_3, S_4`. -/
theorem SmSum_evaluations {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 2 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    SmSum p n ζ 1 = 1 / (p : E) ∧
    SmSum p n ζ 0 = (gaussTau p ζ + 1) / (p : E) ∧
    SmSum p n ζ (-1) =
      (2 + (-1 : E) ^ n * (p : E) + (chiK E p 2 + 2) * gaussTau p ζ) / (2 * (p : E)) ∧
    SmSum p n ζ 2 = 1 / (p : E) ∧
    SmSum p n ζ 3 = (1 + (-1 : E) ^ n * gaussTau p ζ) / (p : E) ∧
    SmSum p n ζ 4 =
      (2 + (-1 : E) ^ n * (p : E) + (-1 : E) ^ n * (chiK E p 2 + 2) * gaussTau p ζ) /
        (2 * (p : E)) := by
  have hp0 : (p : E) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have htau2 : (gaussTau p ζ) ^ 2 = (-1 : E) ^ n * (p : E) := gaussTau_sq hpn hζ
  have hm1_sq : (-1 : E) ^ n * (-1 : E) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  rcases F_and_PN_top_bottom_coeffs hpn hn hζ with
    ⟨hdegF, hdegPN, hcF_top, hcPN_top, hcF_n, hcPN_nm1, hc_sub2,
     hcF_0, hcPN_0, hcF_1, hcPN_1, hc_bot2⟩
  have hS1 : SmSum p n ζ 1 = 1 / (p : E) := by
    rw [eq_div_iff hp0, mul_comm, p_mul_SmSum hpn hζ 1]
    simp only [sub_self, zpow_zero, one_mul]
    rw [euler_lagrange_sum hpn hζ (PN_poly p ζ) (le_of_eq hdegPN), hcPN_top]
  have hS0 : SmSum p n ζ 0 = (gaussTau p ζ + 1) / (p : E) := by
    rw [eq_div_iff hp0, mul_comm, p_mul_SmSum hpn hζ 0]
    simp only [sub_zero, zpow_one]
    let Q0 : E[X] := X * PN_poly p ζ - F_poly p n ζ
    have hQ0_deg : Q0.natDegree ≤ n := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro N hN
      change (X * PN_poly p ζ - F_poly p n ζ).coeff N = 0
      rw [Polynomial.coeff_sub]
      by_cases hNeq : N = n + 1
      · subst hNeq
        rw [mul_comm X _, Polynomial.coeff_mul_X, hcPN_top, hcF_top, sub_self]
      · have hgtF : (F_poly p n ζ).natDegree < N := by omega
        have hgtXPN : (X * PN_poly p ζ).natDegree < N := by
          refine lt_of_le_of_lt Polynomial.natDegree_mul_le ?_
          rw [Polynomial.natDegree_X, hdegPN]; omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgtXPN,
          Polynomial.coeff_eq_zero_of_natDegree_lt hgtF, sub_self]
    have hQ0_eval : ∀ r : Fin (n + 1),
        xr p n ζ r * (PN_poly p ζ).eval (xr p n ζ r) = Q0.eval (xr p n ζ r) := fun r => by
      dsimp [Q0]
      simp [F_poly_eval_xr]
    simp_rw [hQ0_eval]
    rw [euler_lagrange_sum hpn hζ Q0 hQ0_deg]
    change (X * PN_poly p ζ - F_poly p n ζ).coeff n = gaussTau p ζ + 1
    have hXPN : (X * PN_poly p ζ).coeff n = (PN_poly p ζ).coeff (n - 1) := by
      have hn1 : n = (n - 1) + 1 := by omega
      conv_lhs => rw [hn1, mul_comm X _, Polynomial.coeff_mul_X]
    rw [Polynomial.coeff_sub, hXPN, hcPN_nm1, hcF_n]
    ring
  have hSm1 : SmSum p n ζ (-1) =
      (2 + (-1 : E) ^ n * (p : E) + (chiK E p 2 + 2) * gaussTau p ζ) / (2 * (p : E)) := by
    have h2p0 : (2 * (p : E)) ≠ 0 := mul_ne_zero two_ne_zero hp0
    rw [eq_div_iff h2p0]
    have hpSm1 : (p : E) * SmSum p n ζ (-1) =
        (2 + (-1 : E) ^ n * (p : E) + (chiK E p 2 + 2) * gaussTau p ζ) / 2 := by
      rw [p_mul_SmSum hpn hζ (-1)]
      let Qm1 : E[X] := X ^ 2 * PN_poly p ζ - (X + C (gaussTau p ζ + 1)) * F_poly p n ζ
      have hQm1_deg : Qm1.natDegree ≤ n := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro N hN
        change (X ^ 2 * PN_poly p ζ - (X + C (gaussTau p ζ + 1)) * F_poly p n ζ).coeff N = 0
        rw [Polynomial.coeff_sub]
        by_cases hN2 : N = n + 2
        · subst hN2
          rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul,
            show X ^ 2 * PN_poly p ζ = PN_poly p ζ * X * X by ring,
            Polynomial.coeff_mul_X, Polynomial.coeff_mul_X, hcPN_top,
            mul_comm X _, Polynomial.coeff_mul_X, hcF_top,
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (F_poly p n ζ).natDegree < n + 2)]
          ring
        · by_cases hN1 : N = n + 1
          · subst hN1
            have hn1 : n + 1 = (n - 1) + 1 + 1 := by omega
            have hlhs : (X ^ 2 * PN_poly p ζ).coeff (n + 1) = (PN_poly p ζ).coeff (n - 1) := by
              conv_lhs =>
                rw [hn1, show X ^ 2 * PN_poly p ζ = PN_poly p ζ * X * X by ring,
                  Polynomial.coeff_mul_X, Polynomial.coeff_mul_X]
            rw [hlhs, add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul,
              mul_comm X _, Polynomial.coeff_mul_X, hcF_n, hcF_top, hcPN_nm1]
            ring
          · have hgt1 : (X ^ 2 * PN_poly p ζ).natDegree < N := by
              refine lt_of_le_of_lt Polynomial.natDegree_mul_le ?_
              rw [Polynomial.natDegree_X_pow, hdegPN]; omega
            have hgt2 : ((X + C (gaussTau p ζ + 1)) * F_poly p n ζ).natDegree < N := by
              refine lt_of_le_of_lt Polynomial.natDegree_mul_le ?_
              have hlin : (X + C (gaussTau p ζ + 1)).natDegree ≤ 1 := by
                refine le_trans (Polynomial.natDegree_add_le _ _) ?_
                simp
              omega
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt1,
              Polynomial.coeff_eq_zero_of_natDegree_lt hgt2, sub_self]
      have hQm1_eval : ∀ r : Fin (n + 1),
          (xr p n ζ r) ^ (1 - (-1 : ℤ)) * (PN_poly p ζ).eval (xr p n ζ r) =
            Qm1.eval (xr p n ζ r) := fun r => by
        have hz2 : (xr p n ζ r) ^ (1 - (-1 : ℤ)) = (xr p n ζ r) ^ 2 := by norm_num
        rw [hz2]
        dsimp [Qm1]
        simp [F_poly_eval_xr]
      simp_rw [hQm1_eval]
      rw [euler_lagrange_sum hpn hζ Qm1 hQm1_deg]
      change (X ^ 2 * PN_poly p ζ - (X + C (gaussTau p ζ + 1)) * F_poly p n ζ).coeff n = _
      have hlhs : (X ^ 2 * PN_poly p ζ).coeff n = (PN_poly p ζ).coeff (n - 2) := by
        have hn2 : n = (n - 2) + 1 + 1 := by omega
        conv_lhs =>
          rw [hn2, show X ^ 2 * PN_poly p ζ = PN_poly p ζ * X * X by ring,
            Polynomial.coeff_mul_X, Polynomial.coeff_mul_X]
      have hrhs_X : (X * F_poly p n ζ).coeff n = (F_poly p n ζ).coeff (n - 1) := by
        rw [mul_comm X _]
        simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using
          Polynomial.coeff_mul_X (F_poly p n ζ) (n - 1)
      rw [Polynomial.coeff_sub, add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        hlhs, hrhs_X, hcF_n]
      linear_combination hc_sub2 + (1 / (2 : E)) * htau2
    calc
      SmSum p n ζ (-1) * (2 * (p : E)) = 2 * ((p : E) * SmSum p n ζ (-1)) := by ring
      _ = 2 + (-1 : E) ^ n * (p : E) + (chiK E p 2 + 2) * gaussTau p ζ := by
        rw [hpSm1]; ring
  let c1 : E := 1 + (-1 : E) ^ n * gaussTau p ζ
  let c2 : E := (2 + (-1 : E) ^ n * (p : E) + (-1 : E) ^ n * (chiK E p 2 + 2) * gaussTau p ζ) / 2
  have hA2_0 : (PN_poly p ζ + F_poly p n ζ).coeff 0 = 0 := by
    rw [Polynomial.coeff_add, hcPN_0, hcF_0, pow_succ]; ring
  have hS2 : SmSum p n ζ 2 = 1 / (p : E) := by
    rw [eq_div_iff hp0, mul_comm, p_mul_SmSum hpn hζ 2]
    have hdegA2 : (PN_poly p ζ + F_poly p n ζ).natDegree ≤ n + 1 := by
      refine le_trans (Polynomial.natDegree_add_le _ _) ?_
      rw [hdegPN, hdegF]; omega
    rcases exists_div_X_pow (A := PN_poly p ζ + F_poly p n ζ) (k := 1) (d := n)
      (fun i hi => by interval_cases i; exact hA2_0) hdegA2
      with ⟨Q2, hQ2_eq, hQ2_deg, hQ2_coeff⟩
    have hQ2_eval : ∀ r : Fin (n + 1),
        (xr p n ζ r) ^ (1 - (2 : ℤ)) * (PN_poly p ζ).eval (xr p n ζ r) =
          Q2.eval (xr p n ζ r) := fun r => by
      have hev := congrArg (Polynomial.eval (xr p n ζ r)) hQ2_eq
      simp only [Polynomial.eval_add, F_poly_eval_xr, add_zero, Polynomial.eval_mul,
        Polynomial.eval_X, pow_one] at hev
      have hxr0 := xr_ne_zero hζ r
      rw [show (1 - (2 : ℤ)) = -1 by ring, zpow_neg_one, hev]
      field_simp [hxr0]
    simp_rw [hQ2_eval]
    rw [euler_lagrange_sum hpn hζ Q2 hQ2_deg, hQ2_coeff, Polynomial.coeff_add,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (PN_poly p ζ).natDegree < n + 1),
      hcF_top, zero_add]
  have hA3_0 : (PN_poly p ζ + (1 + C c1 * X) * F_poly p n ζ).coeff 0 = 0 := by
    rw [Polynomial.coeff_add, add_mul, one_mul, Polynomial.coeff_add,
      Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero,
      mul_zero, zero_mul, add_zero, hcPN_0, hcF_0, pow_succ]
    ring
  have hA3_1 : (PN_poly p ζ + (1 + C c1 * X) * F_poly p n ζ).coeff 1 = 0 := by
    rw [Polynomial.coeff_add, add_mul, one_mul, Polynomial.coeff_add,
      mul_assoc, mul_comm X _, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X,
      hcPN_1, hcF_1, hcF_0, pow_succ]
    dsimp [c1]; ring
  have hS3 : SmSum p n ζ 3 = c1 / (p : E) := by
    rw [eq_div_iff hp0, mul_comm, p_mul_SmSum hpn hζ 3]
    have hdegA3 : (PN_poly p ζ + (1 + C c1 * X) * F_poly p n ζ).natDegree ≤ n + 2 := by
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by omega) ?_)
      refine le_trans Polynomial.natDegree_mul_le ?_
      have hlin : (1 + C c1 * X).natDegree ≤ 1 := by
        refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
        exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
      omega
    rcases exists_div_X_pow (A := PN_poly p ζ + (1 + C c1 * X) * F_poly p n ζ) (k := 2) (d := n)
      (fun i hi => by interval_cases i <;> [exact hA3_0; exact hA3_1]) hdegA3
      with ⟨Q3, hQ3_eq, hQ3_deg, hQ3_coeff⟩
    have hQ3_eval : ∀ r : Fin (n + 1),
        (xr p n ζ r) ^ (1 - (3 : ℤ)) * (PN_poly p ζ).eval (xr p n ζ r) =
          Q3.eval (xr p n ζ r) := fun r => by
      have hev := congrArg (Polynomial.eval (xr p n ζ r)) hQ3_eq
      simp only [Polynomial.eval_add, Polynomial.eval_mul, F_poly_eval_xr, mul_zero, add_zero,
        Polynomial.eval_pow, Polynomial.eval_X] at hev
      have hxr0 := xr_ne_zero hζ r
      rw [show (1 - (3 : ℤ)) = -((2 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, hev]
      field_simp [hxr0]
    simp_rw [hQ3_eval]
    rw [euler_lagrange_sum hpn hζ Q3 hQ3_deg, hQ3_coeff, Polynomial.coeff_add,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (PN_poly p ζ).natDegree < n + 2),
      zero_add, add_mul, one_mul, Polynomial.coeff_add,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (F_poly p n ζ).natDegree < n + 2),
      zero_add, mul_assoc, mul_comm X _, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X,
      hcF_top, mul_one]
  have hS4 : SmSum p n ζ 4 =
      (2 + (-1 : E) ^ n * (p : E) + (-1 : E) ^ n * (chiK E p 2 + 2) * gaussTau p ζ) /
        (2 * (p : E)) := by
    have h2p0 : (2 * (p : E)) ≠ 0 := mul_ne_zero two_ne_zero hp0
    suffices hpS4 : (p : E) * SmSum p n ζ 4 = c2 by
      rw [eq_div_iff h2p0]
      calc
        SmSum p n ζ 4 * (2 * (p : E)) = 2 * ((p : E) * SmSum p n ζ 4) := by ring
        _ = 2 + (-1 : E) ^ n * (p : E) + (-1 : E) ^ n * (chiK E p 2 + 2) * gaussTau p ζ := by
          rw [hpS4]; dsimp [c2]; ring
    rw [p_mul_SmSum hpn hζ 4]
    let A4 : E[X] := PN_poly p ζ + (1 + C c1 * X + C c2 * X ^ 2) * F_poly p n ζ
    have hA4_eq : A4 = (PN_poly p ζ + (1 + C c1 * X) * F_poly p n ζ) +
        C c2 * (F_poly p n ζ * X * X) := by
      dsimp [A4]; ring
    have hA4_0 : A4.coeff 0 = 0 := by
      rw [hA4_eq, Polynomial.coeff_add, hA3_0, zero_add, Polynomial.coeff_C_mul,
        Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, mul_zero, mul_zero]
    have hA4_1 : A4.coeff 1 = 0 := by
      rw [hA4_eq, Polynomial.coeff_add, hA3_1, zero_add, Polynomial.coeff_C_mul,
        show (1 : ℕ) = 0 + 1 from rfl, Polynomial.coeff_mul_X,
        Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, mul_zero, mul_zero]
    have hA4_2 : A4.coeff 2 = 0 := by
      change (PN_poly p ζ + (1 + C c1 * X + C c2 * X ^ 2) * F_poly p n ζ).coeff 2 = 0
      rw [Polynomial.coeff_add, add_mul, add_mul, one_mul, Polynomial.coeff_add,
        Polynomial.coeff_add, mul_assoc (C c1), mul_comm X _, Polynomial.coeff_C_mul,
        show (2 : ℕ) = 1 + 1 from rfl, Polynomial.coeff_mul_X,
        show C c2 * X ^ 2 * F_poly p n ζ = C c2 * (F_poly p n ζ * X * X) by ring,
        Polynomial.coeff_C_mul, Polynomial.coeff_mul_X, Polynomial.coeff_mul_X,
        hcF_1, hcF_0, pow_succ]
      have hrearr : (PN_poly p ζ).coeff 2 +
          (((F_poly p n ζ).coeff 2 +
            c1 * ((-1 : E) ^ n * ((1 + (-1 : E) ^ n * gaussTau p ζ) / 2))) +
            c2 * ((-1 : E) ^ n * -1)) =
          ((PN_poly p ζ).coeff 2 + (F_poly p n ζ).coeff 2) +
            c1 * ((-1 : E) ^ n * ((1 + (-1 : E) ^ n * gaussTau p ζ) / 2)) -
            c2 * (-1 : E) ^ n := by
        ring
      rw [hrearr, hc_bot2]
      dsimp [c1, c2]
      calc
        (-1 : E) ^ n * (1 + (-1 : E) ^ n * chiK E p 2 * gaussTau p ζ) / 2 +
            (1 + (-1 : E) ^ n * gaussTau p ζ) *
              ((-1 : E) ^ n * ((1 + (-1 : E) ^ n * gaussTau p ζ) / 2)) -
            ((2 + (-1 : E) ^ n * (p : E) + (-1 : E) ^ n * (chiK E p 2 + 2) * gaussTau p ζ) / 2) *
              (-1 : E) ^ n
            = (-1 : E) ^ n * (((-1 : E) ^ n * (-1 : E) ^ n) * (gaussTau p ζ) ^ 2 -
                (-1 : E) ^ n * (p : E)) / 2 := by
              ring
        _ = 0 := by rw [hm1_sq, one_mul, htau2, sub_self, mul_zero, zero_div]
    have hdegA4 : A4.natDegree ≤ n + 3 := by
      rw [hA4_eq]
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by omega) ?_)
        refine le_trans Polynomial.natDegree_mul_le ?_
        have hlin : (1 + C c1 * X).natDegree ≤ 1 := by
          refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
          exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
        omega
      · refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
        refine le_trans Polynomial.natDegree_mul_le ?_
        refine le_trans (Nat.add_le_add_right Polynomial.natDegree_mul_le _) ?_
        rw [hdegF, Polynomial.natDegree_X]
    rcases exists_div_X_pow (A := A4) (k := 3) (d := n)
      (fun i hi => by interval_cases i <;> [exact hA4_0; exact hA4_1; exact hA4_2]) hdegA4
      with ⟨Q4, hQ4_eq, hQ4_deg, hQ4_coeff⟩
    have hQ4_eval : ∀ r : Fin (n + 1),
        (xr p n ζ r) ^ (1 - (4 : ℤ)) * (PN_poly p ζ).eval (xr p n ζ r) =
          Q4.eval (xr p n ζ r) := fun r => by
      have hev := congrArg (Polynomial.eval (xr p n ζ r)) hQ4_eq
      dsimp [A4] at hev
      simp only [Polynomial.eval_add, Polynomial.eval_mul, F_poly_eval_xr, mul_zero, add_zero,
        Polynomial.eval_pow, Polynomial.eval_X] at hev
      have hxr0 := xr_ne_zero hζ r
      rw [show (1 - (4 : ℤ)) = -((3 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, hev]
      field_simp [hxr0]
    simp_rw [hQ4_eval]
    rw [euler_lagrange_sum hpn hζ Q4 hQ4_deg, hQ4_coeff, hA4_eq, Polynomial.coeff_add]
    have hlt3 : (PN_poly p ζ + (1 + C c1 * X) * F_poly p n ζ).natDegree < n + 3 := by
      refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt (by omega) ?_)
      refine lt_of_le_of_lt Polynomial.natDegree_mul_le ?_
      have hlin : (1 + C c1 * X).natDegree ≤ 1 := by
        refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
        exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
      omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt3, zero_add, Polynomial.coeff_C_mul,
      show n + 3 = (n + 1) + 1 + 1 by omega, Polynomial.coeff_mul_X, Polynomial.coeff_mul_X,
      hcF_top]
    ring
  exact ⟨hS1, hS0, hSm1, hS2, hS3, hS4⟩

end CyclotomicCharZero
section HankelMasterBoundaryInverses

/-- Index `1 : Fin (n + 1)` when `1 ≤ n`. -/
def finOne {n : ℕ} (hn : 1 ≤ n) : Fin (n + 1) :=
  ⟨1, Nat.lt_succ_of_le hn⟩

section MatrixAlgebraHelpers

variable {E : Type*} [Field E]

/-- Explicit inverse `Λ_c⁻¹ = diag(1, (1/2) x_1^{-c}, ..., (1/2) x_n^{-c})`. -/
def LambdaInvMat (p n : ℕ) (ζ : E) (c : ℤ) : Matrix (Fin (n + 1)) (Fin (n + 1)) E :=
  Matrix.diagonal fun r => if r = 0 then 1 else (2 : E)⁻¹ * (xr p n ζ r) ^ (-c)

/-- Weighted Vandermonde product `W_c = V_0 Λ_c V_0ᵀ`. -/
def WcMat (p n : ℕ) (ζ : E) (c : ℤ) : Matrix (Fin (n + 1)) (Fin (n + 1)) E :=
  V0Mat p n ζ * LambdaMat p n ζ c * (V0Mat p n ζ)ᵀ

/-- Explicit inverse `W_c⁻¹ = V_0^{-T} Λ_c⁻¹ V_0⁻¹`. -/
def WcInvMat (p n : ℕ) (ζ : E) (c : ℤ) : Matrix (Fin (n + 1)) (Fin (n + 1)) E :=
  (V0InvMat p n ζ)ᵀ * LambdaInvMat p n ζ c * V0InvMat p n ζ

lemma WcInvMat_transpose (p n : ℕ) (ζ : E) (c : ℤ) :
    (WcInvMat p n ζ c)ᵀ = WcInvMat p n ζ c := by
  unfold WcInvMat
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hdiagT : (LambdaInvMat p n ζ c)ᵀ = LambdaInvMat p n ζ c := Matrix.diagonal_transpose _
  rw [hdiagT, Matrix.mul_assoc]

lemma dotProduct_WcInvMat_symm (p n : ℕ) (ζ : E) (c : ℤ) (a b : Fin (n + 1) → E) :
    dotProduct a (WcInvMat p n ζ c *ᵥ b) = dotProduct b (WcInvMat p n ζ c *ᵥ a) := by
  conv_lhs => rw [← WcInvMat_transpose p n ζ c]
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]

lemma WcMat_det_m1_eq_zero {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 2 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    (WcMat p n ζ (-1)).det = (WcMat p n ζ 0).det := by
  unfold WcMat
  simp only [Matrix.det_mul]
  suffices hL : (LambdaMat p n ζ (-1)).det = (LambdaMat p n ζ 0).det by rw [hL]
  unfold LambdaMat
  rw [Matrix.det_diagonal, Matrix.det_diagonal, Fin.prod_univ_succ, Fin.prod_univ_succ]
  simp only [↓reduceIte, one_mul, Fin.succ_ne_zero, zpow_zero, mul_one, zpow_neg_one]
  rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  have hprod1 : ∏ i : Fin n, xr p n ζ i.succ = 1 := by
    have h := prod_xr_eq_one hpn hn hζ
    rw [Fin.prod_univ_succ, xr_zero, one_mul] at h
    exact h
  rw [hprod1, inv_one, mul_one]

/-- Reciprocal derivative `f_0 = 1 / F'(1)` at `x_0 = 1`. -/
def f0Val (p n : ℕ) (ζ : E) : E :=
  ((derivative (F_poly p n ζ)).eval 1)⁻¹

/-- Explicit Sherman–Morrison inverse matrix for `τ • H = W - p • e_0 e_0ᵀ`. -/
def smInvMat {m : ℕ} (W_inv : Matrix (Fin (m + 1)) (Fin (m + 1)) E) (τ pE : E) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) E :=
  let e0v : Fin (m + 1) → E := Pi.single 0 1
  let δ0 : E := 1 - pE * W_inv 0 0
  let w0 : Fin (m + 1) → E := W_inv *ᵥ e0v
  τ • (W_inv + (pE / δ0) • outerMat w0 w0)

/-- Explicit `2 × 2` Woodbury inverse matrix for `τ • Hm1 = W - p • (e_0 e_1ᵀ + e_1 e_0ᵀ)`. -/
def wbInvMat {m : ℕ} (hm : 1 ≤ m) (W_inv : Matrix (Fin (m + 1)) (Fin (m + 1)) E) (τ pE : E) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) E :=
  let e1 : Fin (m + 1) := finOne hm
  let e0v : Fin (m + 1) → E := Pi.single 0 1
  let e1v : Fin (m + 1) → E := Pi.single e1 1
  let Δ : E := (1 - pE * W_inv 0 e1) ^ 2 - pE ^ 2 * W_inv 0 0 * W_inv e1 e1
  let w0 : Fin (m + 1) → E := W_inv *ᵥ e0v
  let w1 : Fin (m + 1) → E := W_inv *ᵥ e1v
  τ • (W_inv + (pE / Δ) •
    ((pE * W_inv e1 e1) • outerMat w0 w0 +
     (1 - pE * W_inv 0 e1) • (outerMat w0 w1 + outerMat w1 w0) +
     (pE * W_inv 0 0) • outerMat w1 w1))

lemma cast_oneVec_rat (n : ℕ) :
    (fun i : Fin (n + 1) => ((oneVec ℚ n i : ℚ) : E)) = oneVec E n := by
  funext _; simp [oneVec]

lemma cast_revUVec_rat (p n : ℕ) [Fact p.Prime] :
    (fun i : Fin (n + 1) => ((revUVec ℚ p n i : ℚ) : E)) = revUVec E p n := by
  funext i; simp [revUVec, chiK]

lemma cast_single_rat {m : ℕ} (i : Fin m) :
    (fun k : Fin m => (((Pi.single i (1 : ℚ) : Fin m → ℚ) k : ℚ) : E)) =
      (Pi.single i (1 : E) : Fin m → E) := by
  funext k; by_cases hk : k = i <;> simp [hk]

end MatrixAlgebraHelpers

section MatrixCharZeroHelpers

variable {E : Type*} [Field E] [CharZero E]

lemma LambdaInvMat_mul_LambdaMat {p n : ℕ} [Fact p.Prime] {ζ : E} (hζ : IsPrimitiveRoot ζ p)
    (c : ℤ) :
    LambdaInvMat p n ζ c * LambdaMat p n ζ c = 1 := by
  unfold LambdaInvMat LambdaMat
  rw [Matrix.diagonal_mul_diagonal]
  suffices hdiag : (fun r : Fin (n + 1) =>
      (if r = 0 then (1 : E) else (2 : E)⁻¹ * (xr p n ζ r) ^ (-c)) *
        (if r = 0 then 1 else 2 * (xr p n ζ r) ^ c)) = fun _ => 1 by
    rw [hdiag, Matrix.diagonal_one]
  funext r
  by_cases hr : r = 0
  · simp [hr]
  · simp only [hr, ↓reduceIte]
    have hxr0 := xr_ne_zero hζ r
    have hpow : (xr p n ζ r) ^ (-c) * (xr p n ζ r) ^ c = 1 := by
      rw [← zpow_add₀ hxr0, neg_add_cancel, zpow_zero]
    calc
      (2 : E)⁻¹ * (xr p n ζ r) ^ (-c) * (2 * (xr p n ζ r) ^ c)
          = ((2 : E)⁻¹ * 2) * ((xr p n ζ r) ^ (-c) * (xr p n ζ r) ^ c) := by ring
      _ = 1 := by rw [inv_mul_cancel₀ two_ne_zero, hpow, mul_one]

lemma WcInvMat_mul_WcMat {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) (c : ℤ) :
    WcInvMat p n ζ c * WcMat p n ζ c = 1 := by
  unfold WcInvMat WcMat
  have hV : V0InvMat p n ζ * V0Mat p n ζ = 1 := V0InvMat_mul_V0Mat hpn hζ
  have hVT : (V0InvMat p n ζ)ᵀ * (V0Mat p n ζ)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, V0Mat_mul_V0InvMat hpn hζ, Matrix.transpose_one]
  calc
    (V0InvMat p n ζ)ᵀ * LambdaInvMat p n ζ c * V0InvMat p n ζ *
        (V0Mat p n ζ * LambdaMat p n ζ c * (V0Mat p n ζ)ᵀ)
        = (V0InvMat p n ζ)ᵀ * LambdaInvMat p n ζ c *
            (V0InvMat p n ζ * V0Mat p n ζ) * LambdaMat p n ζ c * (V0Mat p n ζ)ᵀ := by
          simp only [Matrix.mul_assoc]
    _ = (V0InvMat p n ζ)ᵀ * (LambdaInvMat p n ζ c * LambdaMat p n ζ c) * (V0Mat p n ζ)ᵀ := by
          rw [hV, Matrix.mul_one, Matrix.mul_assoc ((V0InvMat p n ζ)ᵀ)]
    _ = 1 := by rw [LambdaInvMat_mul_LambdaMat hζ c, Matrix.mul_one, hVT]

lemma dotProduct_WcInvMat {p n : ℕ} [Fact p.Prime]
    {ζ : E} (c : ℤ) (a b : Fin (n + 1) → E) :
    dotProduct a (WcInvMat p n ζ c *ᵥ b) =
      (1 / (2 : E)) * (∑ r : Fin (n + 1),
        (xr p n ζ r) ^ (-c) * (V0InvMat p n ζ *ᵥ a) r * (V0InvMat p n ζ *ᵥ b) r) +
        (1 / (2 : E)) * ((V0InvMat p n ζ *ᵥ a) 0 * (V0InvMat p n ζ *ᵥ b) 0) := by
  let α := V0InvMat p n ζ *ᵥ a
  let β := V0InvMat p n ζ *ᵥ b
  have lhs_eq : dotProduct a (WcInvMat p n ζ c *ᵥ b) =
      ∑ r : Fin (n + 1),
        (if r = 0 then (1 : E) else (2 : E)⁻¹ * (xr p n ζ r) ^ (-c)) * (α r * β r) := by
    unfold WcInvMat
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose]
    change dotProduct α (LambdaInvMat p n ζ c *ᵥ β) = _
    unfold LambdaInvMat
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun r _ => by ring
  rw [lhs_eq, Fin.sum_univ_succ]
  conv_rhs => rw [Fin.sum_univ_succ]
  simp only [↓reduceIte, Fin.succ_ne_zero, xr_zero, one_zpow]
  rw [mul_add, Finset.mul_sum]
  have htail : ∑ i : Fin n, (2 : E)⁻¹ * (xr p n ζ i.succ) ^ (-c) * (α i.succ * β i.succ) =
      ∑ i : Fin n, 1 / (2 : E) * ((xr p n ζ i.succ) ^ (-c) * α i.succ * β i.succ) :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [htail]
  change 1 * ((V0InvMat p n ζ *ᵥ a) 0 * (V0InvMat p n ζ *ᵥ b) 0) +
      ∑ i : Fin n, 1 / (2 : E) *
        ((xr p n ζ i.succ) ^ (-c) * (V0InvMat p n ζ *ᵥ a) i.succ * (V0InvMat p n ζ *ᵥ b) i.succ) = _
  ring

lemma mulVec_single_one_apply {R : Type*} [NonAssocSemiring R] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) R) (a i : Fin m) :
    (M *ᵥ (Pi.single a (1 : R) : Fin m → R)) i = M i a := by
  simp [mulVec, dotProduct, Pi.single_apply]

lemma single_one_dotProduct {R : Type*} [NonAssocSemiring R] {m : ℕ}
    (i : Fin m) (v : Fin m → R) :
    dotProduct (Pi.single i (1 : R) : Fin m → R) v = v i := by
  simp [dotProduct, Pi.single_apply]

lemma single_dotProduct_mulVec_single {R : Type*} [NonAssocSemiring R] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) R) (i j : Fin m) :
    dotProduct (Pi.single i (1 : R) : Fin m → R)
      (M *ᵥ (Pi.single j (1 : R) : Fin m → R)) = M i j := by
  rw [single_one_dotProduct, mulVec_single_one_apply]

lemma map_rat_det {m : ℕ} (M : Matrix (Fin m) (Fin m) ℚ) :
    (M.map (Rat.castHom E)).det = (M.det : E) := by
  simpa using ((Rat.castHom E).map_det M).symm

/-- Rank-`1` Sherman–Morrison inverse, bilinear form, and determinant
for `τ • H = W - p • e_0 e_0ᵀ`. -/
lemma sherman_morrison_e0 {m : ℕ}
    (W W_inv H : Matrix (Fin (m + 1)) (Fin (m + 1)) E)
    (τ pE : E) (hτ : τ ≠ 0)
    (hW : W_inv * W = 1) (hWT : W_invᵀ = W_inv)
    (hH : τ • H = W - pE • outerMat (Pi.single 0 (1 : E)) (Pi.single 0 (1 : E)))
    (hδ : 1 - pE * W_inv 0 0 ≠ 0) :
    smInvMat W_inv τ pE * H = 1 ∧
    (τ • H).det = W.det * (1 - pE * W_inv 0 0) ∧
    (∀ a b : Fin (m + 1) → E,
      dotProduct a (smInvMat W_inv τ pE *ᵥ b) =
        τ * (dotProduct a (W_inv *ᵥ b) +
          (pE / (1 - pE * W_inv 0 0)) *
            dotProduct a (W_inv *ᵥ (Pi.single 0 (1 : E) : Fin (m + 1) → E)) *
            dotProduct (Pi.single 0 (1 : E) : Fin (m + 1) → E) (W_inv *ᵥ b))) := by
  let e0v : Fin (m + 1) → E := Pi.single 0 1
  let w0 : Fin (m + 1) → E := W_inv *ᵥ e0v
  have hWW : W * W_inv = 1 := mul_eq_one_comm.mp hW
  have hw0_apply : ∀ i : Fin (m + 1), w0 i = W_inv i 0 :=
    fun i => mulVec_single_one_apply W_inv 0 i
  have hw0_symm : ∀ j : Fin (m + 1), W_inv 0 j = w0 j := fun j => by
    calc
      W_inv 0 j = W_invᵀ j 0 := rfl
      _ = W_inv j 0 := by rw [hWT]
      _ = w0 j := (hw0_apply j).symm
  have hW_det : IsUnit W.det := by
    have hd : W_inv.det * W.det = 1 := by rw [← Matrix.det_mul, hW, Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr fun h0 => by rw [h0, mul_zero] at hd; exact zero_ne_one hd
  have hW_inv_eq : W⁻¹ = W_inv := by
    calc
      W⁻¹ = W⁻¹ * (W * W_inv) := by rw [hWW, Matrix.mul_one]
      _ = (W⁻¹ * W) * W_inv := by rw [Matrix.mul_assoc]
      _ = W_inv := by rw [Matrix.nonsing_inv_mul _ hW_det, Matrix.one_mul]
  refine ⟨?_, ?_, ?_⟩
  · have hmul_τ : smInvMat W_inv τ pE * (τ • H) =
        τ • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) E) := by
      rw [hH]
      change (smInvMat W_inv τ pE * (W - pE • outerMat e0v e0v)) =
        τ • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) E)
      ext i j
      have h1 : (W_inv * outerMat e0v e0v) i j = w0 i * (if j = 0 then 1 else 0) := by
        simp [outerMat, e0v, Matrix.mul_apply, hw0_apply, Pi.single_apply]
      have h2 : (outerMat w0 w0 * W) i j = w0 i * (if j = 0 then 1 else 0) := by
        have hsum : ∑ k : Fin (m + 1), w0 k * W k j = (W_inv * W) 0 j := by
          simp [Matrix.mul_apply, hw0_symm]
        rw [hW] at hsum
        simp only [outerMat, Matrix.mul_apply, Matrix.of_apply]
        calc
          ∑ k : Fin (m + 1), w0 i * w0 k * W k j
              = w0 i * ∑ k : Fin (m + 1), w0 k * W k j := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
          _ = w0 i * (if j = 0 then 1 else 0) := by
                rw [hsum, Matrix.one_apply]
                by_cases hj : j = 0 <;> simp [hj, eq_comm]
      have h3 : (outerMat w0 w0 * outerMat e0v e0v) i j =
          W_inv 0 0 * w0 i * (if j = 0 then 1 else 0) := by
        have hsum : (outerMat w0 w0 * outerMat e0v e0v) i j =
            w0 i * w0 0 * (if j = 0 then 1 else 0) := by
          simp [outerMat, e0v, Matrix.mul_apply, Pi.single_apply]
        rw [hsum, hw0_apply 0]; ring
      have hcalc : (smInvMat W_inv τ pE * (W - pE • outerMat e0v e0v)) i j =
          τ * ((W_inv * W) i j - pE * (W_inv * outerMat e0v e0v) i j +
            (pE / (1 - pE * W_inv 0 0)) * (outerMat w0 w0 * W) i j -
            (pE / (1 - pE * W_inv 0 0)) * pE * (outerMat w0 w0 * outerMat e0v e0v) i j) := by
        unfold smInvMat
        change ((τ • (W_inv + (pE / (1 - pE * W_inv 0 0)) • outerMat w0 w0)) *
          (W - pE • outerMat e0v e0v)) i j = _
        simp only [Matrix.smul_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_smul,
          Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
        ring
      rw [hcalc, hW, h1, h2, h3]
      simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      field_simp [hδ]
      ring
    ext i j
    have hentry := congrArg (fun M => M i j) hmul_τ
    simp only [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul] at hentry
    exact mul_left_cancel₀ hτ hentry
  · have hpert : τ • H =
        W + twoCols e0v 0 * coeffMat (-pE) 0 0 0 * (twoCols e0v 0)ᵀ := by
      rw [hH]
      ext i j
      rw [rank2Perturb_apply]
      simp [outerMat, e0v, Pi.single_apply]
      ring
    rw [hpert, bordered_minor_r0 W hW_det, hW_inv_eq]
    congr 1
    unfold gram0 gram0Scaled det2
    have hd : dotProduct e0v (W_inv *ᵥ e0v) = W_inv 0 0 := by
      simp [e0v, dotProduct, mulVec, Pi.single_apply]
    have hz1 : dotProduct e0v (W_inv *ᵥ (0 : Fin (m + 1) → E)) = 0 := by simp
    have hz2 : dotProduct (0 : Fin (m + 1) → E) (W_inv *ᵥ e0v) = 0 := by simp
    have hz3 : dotProduct (0 : Fin (m + 1) → E) (W_inv *ᵥ (0 : Fin (m + 1) → E)) = 0 := by simp
    rw [hd, hz1, hz2, hz3]
    ring
  · intro a b
    have houter_mv : ∀ u v x : Fin (m + 1) → E,
        dotProduct a (outerMat u v *ᵥ x) = dotProduct a u * dotProduct v x := fun u v x => by
      simp only [outerMat, mulVec, dotProduct, Matrix.of_apply]
      simp_rw [mul_assoc, ← Finset.mul_sum, ← mul_assoc, ← Finset.sum_mul]
    have hw0_b : dotProduct w0 b = dotProduct e0v (W_inv *ᵥ b) := by
      calc
        dotProduct w0 b = dotProduct b (W_inv *ᵥ e0v) := dotProduct_comm _ _
        _ = dotProduct (W_invᵀ *ᵥ b) e0v := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = dotProduct e0v (W_inv *ᵥ b) := by rw [hWT, dotProduct_comm]
    unfold smInvMat
    change dotProduct a ((τ • (W_inv + (pE / (1 - pE * W_inv 0 0)) • outerMat w0 w0)) *ᵥ b) = _
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.add_mulVec, dotProduct_add,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, houter_mv, hw0_b]
    change τ * (dotProduct a (W_inv *ᵥ b) +
      pE / (1 - pE * W_inv 0 0) * (dotProduct a (W_inv *ᵥ e0v) * dotProduct e0v (W_inv *ᵥ b))) = _
    ring

/-- Rank-`2` Woodbury inverse, bilinear form, and determinant for
`τ • Hm1 = W - p • (e_0 e_1ᵀ + e_1 e_0ᵀ)`. -/
lemma woodbury_e0_e1 {m : ℕ} (hm : 1 ≤ m)
    (W W_inv Hm1 : Matrix (Fin (m + 1)) (Fin (m + 1)) E)
    (τ pE : E) (hτ : τ ≠ 0)
    (hW : W_inv * W = 1) (hWT : W_invᵀ = W_inv)
    (hH : τ • Hm1 = W - pE • (outerMat (Pi.single 0 (1 : E)) (Pi.single (finOne hm) (1 : E)) +
            outerMat (Pi.single (finOne hm) (1 : E)) (Pi.single 0 (1 : E))))
    (hΔ : (1 - pE * W_inv 0 (finOne hm)) ^ 2 - pE ^ 2 * W_inv 0 0 * W_inv (finOne hm) (finOne hm) ≠ 0) :
    wbInvMat hm W_inv τ pE * Hm1 = 1 ∧
    (τ • Hm1).det =
      W.det * ((1 - pE * W_inv 0 (finOne hm)) ^ 2 -
        pE ^ 2 * W_inv 0 0 * W_inv (finOne hm) (finOne hm)) ∧
    (∀ a b : Fin (m + 1) → E,
      dotProduct a (wbInvMat hm W_inv τ pE *ᵥ b) =
        τ * (dotProduct a (W_inv *ᵥ b) +
          (pE / ((1 - pE * W_inv 0 (finOne hm)) ^ 2 -
              pE ^ 2 * W_inv 0 0 * W_inv (finOne hm) (finOne hm))) *
            (pE * W_inv (finOne hm) (finOne hm) *
                dotProduct a (W_inv *ᵥ (Pi.single 0 (1 : E) : Fin (m + 1) → E)) *
                dotProduct (Pi.single 0 (1 : E) : Fin (m + 1) → E) (W_inv *ᵥ b) +
             (1 - pE * W_inv 0 (finOne hm)) *
               (dotProduct a (W_inv *ᵥ (Pi.single 0 (1 : E) : Fin (m + 1) → E)) *
                  dotProduct (Pi.single (finOne hm) (1 : E) : Fin (m + 1) → E) (W_inv *ᵥ b) +
                dotProduct a (W_inv *ᵥ (Pi.single (finOne hm) (1 : E) : Fin (m + 1) → E)) *
                  dotProduct (Pi.single 0 (1 : E) : Fin (m + 1) → E) (W_inv *ᵥ b)) +
             pE * W_inv 0 0 *
                dotProduct a (W_inv *ᵥ (Pi.single (finOne hm) (1 : E) : Fin (m + 1) → E)) *
                dotProduct (Pi.single (finOne hm) (1 : E) : Fin (m + 1) → E) (W_inv *ᵥ b)))) := by
  let e1 : Fin (m + 1) := finOne hm
  let e0v : Fin (m + 1) → E := Pi.single 0 1
  let e1v : Fin (m + 1) → E := Pi.single e1 1
  let w0 : Fin (m + 1) → E := W_inv *ᵥ e0v
  let w1 : Fin (m + 1) → E := W_inv *ᵥ e1v
  have hWW : W * W_inv = 1 := mul_eq_one_comm.mp hW
  have hw_apply : ∀ (a i : Fin (m + 1)),
      (W_inv *ᵥ (Pi.single a (1 : E) : Fin (m + 1) → E)) i = W_inv i a :=
    fun a i => mulVec_single_one_apply W_inv a i
  have hw_symm : ∀ (a j : Fin (m + 1)), W_inv a j = W_inv j a := fun a j => by
    calc
      W_inv a j = W_invᵀ j a := rfl
      _ = W_inv j a := by rw [hWT]
  have hW_det : IsUnit W.det := by
    have hd : W_inv.det * W.det = 1 := by rw [← Matrix.det_mul, hW, Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr fun h0 => by rw [h0, mul_zero] at hd; exact zero_ne_one hd
  have hW_inv_eq : W⁻¹ = W_inv := by
    calc
      W⁻¹ = W⁻¹ * (W * W_inv) := by rw [hWW, Matrix.mul_one]
      _ = (W⁻¹ * W) * W_inv := by rw [Matrix.mul_assoc]
      _ = W_inv := by rw [Matrix.nonsing_inv_mul _ hW_det, Matrix.one_mul]
  refine ⟨?_, ?_, ?_⟩
  · have hmul_τ : wbInvMat hm W_inv τ pE * (τ • Hm1) =
        τ • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) E) := by
      rw [hH]
      have houter_W : ∀ (a b : Fin (m + 1)) (i j : Fin (m + 1)),
          (outerMat (W_inv *ᵥ (Pi.single a (1 : E) : Fin (m + 1) → E))
            (W_inv *ᵥ (Pi.single b (1 : E) : Fin (m + 1) → E)) * W) i j =
            W_inv i a * (if j = b then 1 else 0) := by
        intro a b i j
        have hsum : ∑ k : Fin (m + 1), W_inv k b * W k j = (W_inv * W) b j := by
          simp [Matrix.mul_apply, hw_symm b]
        rw [hW] at hsum
        simp only [outerMat, Matrix.mul_apply, Matrix.of_apply, hw_apply]
        calc
          ∑ k : Fin (m + 1), W_inv i a * W_inv k b * W k j
              = W_inv i a * ∑ k : Fin (m + 1), W_inv k b * W k j := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
          _ = W_inv i a * (if j = b then 1 else 0) := by
                rw [hsum, Matrix.one_apply]
                by_cases hj : j = b
                · subst hj; simp
                · have hbj : b ≠ j := Ne.symm hj
                  simp [hj, hbj]
      have houter_outer : ∀ (a b c d : Fin (m + 1)) (i j : Fin (m + 1)),
          (outerMat (W_inv *ᵥ (Pi.single a (1 : E) : Fin (m + 1) → E))
            (W_inv *ᵥ (Pi.single b (1 : E) : Fin (m + 1) → E)) *
            outerMat (Pi.single c (1 : E) : Fin (m + 1) → E)
              (Pi.single d (1 : E) : Fin (m + 1) → E)) i j =
            W_inv c b * W_inv i a * (if j = d then 1 else 0) := by
        intro a b c d i j
        have hs : (outerMat (W_inv *ᵥ (Pi.single a (1 : E) : Fin (m + 1) → E))
            (W_inv *ᵥ (Pi.single b (1 : E) : Fin (m + 1) → E)) *
            outerMat (Pi.single c (1 : E) : Fin (m + 1) → E)
              (Pi.single d (1 : E) : Fin (m + 1) → E)) i j =
            W_inv i a * W_inv c b * (if j = d then 1 else 0) := by
          simp [outerMat, Matrix.mul_apply, Pi.single_apply, hw_apply]
        rw [hs]; ring
      ext i j
      let P01 := outerMat e0v e1v
      let P10 := outerMat e1v e0v
      let K2 := (pE * W_inv e1 e1) • outerMat w0 w0 +
        (1 - pE * W_inv 0 e1) • (outerMat w0 w1 + outerMat w1 w0) +
        (pE * W_inv 0 0) • outerMat w1 w1
      have hexp : (wbInvMat hm W_inv τ pE * (W - pE • (P01 + P10))) i j =
          τ * ((W_inv * W) i j - pE * ((W_inv * P01) i j + (W_inv * P10) i j) +
            (pE / ((1 - pE * W_inv 0 e1) ^ 2 - pE ^ 2 * W_inv 0 0 * W_inv e1 e1)) *
              ((K2 * W) i j - pE * ((K2 * P01) i j + (K2 * P10) i j))) := by
        unfold wbInvMat
        change ((τ • (W_inv +
          (pE / ((1 - pE * W_inv 0 e1) ^ 2 - pE ^ 2 * W_inv 0 0 * W_inv e1 e1)) • K2)) *
          (W - pE • (P01 + P10))) i j = _
        simp only [Matrix.smul_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
          Matrix.mul_smul, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
        ring
      change (wbInvMat hm W_inv τ pE * (W - pE • (P01 + P10))) i j = (τ • (1 : Matrix _ _ E)) i j
      rw [hexp, hW]
      have hK2P : ∀ P : Matrix (Fin (m + 1)) (Fin (m + 1)) E,
          (K2 * P) i j =
            pE * W_inv e1 e1 * (outerMat w0 w0 * P) i j +
            (1 - pE * W_inv 0 e1) * ((outerMat w0 w1 * P) i j + (outerMat w1 w0 * P) i j) +
            pE * W_inv 0 0 * (outerMat w1 w1 * P) i j := fun P => by
        change (((pE * W_inv e1 e1) • outerMat w0 w0 +
          (1 - pE * W_inv 0 e1) • (outerMat w0 w1 + outerMat w1 w0) +
          (pE * W_inv 0 0) • outerMat w1 w1) * P) i j = _
        simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply,
          smul_eq_mul]
      have hWP01 : (W_inv * P01) i j = W_inv i 0 * (if j = e1 then 1 else 0) := by
        simp [P01, e0v, e1v, outerMat, Matrix.mul_apply, Pi.single_apply]
      have hWP10 : (W_inv * P10) i j = W_inv i e1 * (if j = 0 then 1 else 0) := by
        simp [P10, e0v, e1v, outerMat, Matrix.mul_apply, Pi.single_apply]
      have hw00_W : (outerMat w0 w0 * W) i j = W_inv i 0 * (if j = 0 then 1 else 0) :=
        houter_W 0 0 i j
      have hw01_W : (outerMat w0 w1 * W) i j = W_inv i 0 * (if j = e1 then 1 else 0) :=
        houter_W 0 e1 i j
      have hw10_W : (outerMat w1 w0 * W) i j = W_inv i e1 * (if j = 0 then 1 else 0) :=
        houter_W e1 0 i j
      have hw11_W : (outerMat w1 w1 * W) i j = W_inv i e1 * (if j = e1 then 1 else 0) :=
        houter_W e1 e1 i j
      have hw00_01 : (outerMat w0 w0 * P01) i j = W_inv 0 0 * W_inv i 0 * (if j = e1 then 1 else 0) :=
        houter_outer 0 0 0 e1 i j
      have hw01_01 : (outerMat w0 w1 * P01) i j = W_inv 0 e1 * W_inv i 0 * (if j = e1 then 1 else 0) :=
        houter_outer 0 e1 0 e1 i j
      have hw10_01 : (outerMat w1 w0 * P01) i j = W_inv 0 0 * W_inv i e1 * (if j = e1 then 1 else 0) :=
        houter_outer e1 0 0 e1 i j
      have hw11_01 : (outerMat w1 w1 * P01) i j = W_inv 0 e1 * W_inv i e1 * (if j = e1 then 1 else 0) :=
        houter_outer e1 e1 0 e1 i j
      have hw00_10 : (outerMat w0 w0 * P10) i j = W_inv e1 0 * W_inv i 0 * (if j = 0 then 1 else 0) :=
        houter_outer 0 0 e1 0 i j
      have hw01_10 : (outerMat w0 w1 * P10) i j = W_inv e1 e1 * W_inv i 0 * (if j = 0 then 1 else 0) :=
        houter_outer 0 e1 e1 0 i j
      have hw10_10 : (outerMat w1 w0 * P10) i j = W_inv e1 0 * W_inv i e1 * (if j = 0 then 1 else 0) :=
        houter_outer e1 0 e1 0 i j
      have hw11_10 : (outerMat w1 w1 * P10) i j = W_inv e1 e1 * W_inv i e1 * (if j = 0 then 1 else 0) :=
        houter_outer e1 e1 e1 0 i j
      rw [hK2P W, hK2P P01, hK2P P10, hWP01, hWP10,
        hw00_W, hw01_W, hw10_W, hw11_W,
        hw00_01, hw01_01, hw10_01, hw11_01,
        hw00_10, hw01_10, hw10_10, hw11_10, hw_symm e1 0]
      simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      have hΔ' : (1 - pE * W_inv 0 e1) ^ 2 - pE ^ 2 * W_inv 0 0 * W_inv e1 e1 ≠ 0 := hΔ
      field_simp [hΔ']
      ring
    ext i j
    have hentry := congrArg (fun M => M i j) hmul_τ
    simp only [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul] at hentry
    exact mul_left_cancel₀ hτ hentry
  · have hpert : τ • Hm1 =
        W + twoCols e0v e1v * coeffMat 0 (-pE) (-pE) 0 * (twoCols e0v e1v)ᵀ := by
      rw [hH]
      ext i j
      rw [rank2Perturb_apply]
      simp [outerMat, e0v, e1v, e1, Pi.single_apply]
      ring
    rw [hpert, bordered_minor_r0 W hW_det, hW_inv_eq]
    congr 1
    unfold gram0 gram0Scaled det2
    have hd00 : dotProduct e0v (W_inv *ᵥ e0v) = W_inv 0 0 :=
      single_dotProduct_mulVec_single W_inv 0 0
    have hd01 : dotProduct e0v (W_inv *ᵥ e1v) = W_inv 0 e1 :=
      single_dotProduct_mulVec_single W_inv 0 e1
    have hd10 : dotProduct e1v (W_inv *ᵥ e0v) = W_inv 0 e1 := by
      rw [single_dotProduct_mulVec_single W_inv e1 0, hw_symm e1 0]
    have hd11 : dotProduct e1v (W_inv *ᵥ e1v) = W_inv e1 e1 :=
      single_dotProduct_mulVec_single W_inv e1 e1
    rw [hd00, hd01, hd10, hd11]
    change _ = (1 - pE * W_inv 0 e1) ^ 2 - pE ^ 2 * W_inv 0 0 * W_inv e1 e1
    ring
  · intro a b
    have houter_mv : ∀ u v x : Fin (m + 1) → E,
        dotProduct a (outerMat u v *ᵥ x) = dotProduct a u * dotProduct v x := fun u v x => by
      simp only [outerMat, mulVec, dotProduct, Matrix.of_apply]
      simp_rw [mul_assoc, ← Finset.mul_sum, ← mul_assoc, ← Finset.sum_mul]
    have hw0_b : dotProduct w0 b = dotProduct e0v (W_inv *ᵥ b) := by
      calc
        dotProduct w0 b = dotProduct b (W_inv *ᵥ e0v) := dotProduct_comm _ _
        _ = dotProduct (W_invᵀ *ᵥ b) e0v := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = dotProduct e0v (W_inv *ᵥ b) := by rw [hWT, dotProduct_comm]
    have hw1_b : dotProduct w1 b = dotProduct e1v (W_inv *ᵥ b) := by
      calc
        dotProduct w1 b = dotProduct b (W_inv *ᵥ e1v) := dotProduct_comm _ _
        _ = dotProduct (W_invᵀ *ᵥ b) e1v := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = dotProduct e1v (W_inv *ᵥ b) := by rw [hWT, dotProduct_comm]
    unfold wbInvMat
    change dotProduct a ((τ • (W_inv +
      (pE / ((1 - pE * W_inv 0 e1) ^ 2 - pE ^ 2 * W_inv 0 0 * W_inv e1 e1)) •
        ((pE * W_inv e1 e1) • outerMat w0 w0 +
         (1 - pE * W_inv 0 e1) • (outerMat w0 w1 + outerMat w1 w0) +
         (pE * W_inv 0 0) • outerMat w1 w1))) *ᵥ b) = _
    simp only [Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add,
      smul_eq_mul, houter_mv, hw0_b, hw1_b]
    change τ * (dotProduct a (W_inv *ᵥ b) +
      pE / ((1 - pE * W_inv 0 e1) ^ 2 - pE ^ 2 * W_inv 0 0 * W_inv e1 e1) *
        (pE * W_inv e1 e1 * (dotProduct a w0 * dotProduct e0v (W_inv *ᵥ b)) +
         (1 - pE * W_inv 0 e1) *
           (dotProduct a w0 * dotProduct e1v (W_inv *ᵥ b) +
            dotProduct a w1 * dotProduct e0v (W_inv *ᵥ b)) +
         pE * W_inv 0 0 * (dotProduct a w1 * dotProduct e1v (W_inv *ᵥ b)))) = _
    ring

/-- Transferring an explicit left inverse over a characteristic-`0` extension field `E`
to `ℚ`: proves `IsUnit M.det` over `ℚ` and `(M⁻¹).map (Rat.castHom E) = N_E`. -/
lemma rat_matrix_inv_transfer {m : ℕ}
    (M : Matrix (Fin m) (Fin m) ℚ) (N_E : Matrix (Fin m) (Fin m) E)
    (h_inv : N_E * M.map (Rat.castHom E) = 1) :
    IsUnit M.det ∧ (M⁻¹).map (Rat.castHom E) = N_E := by
  let M_E := M.map (Rat.castHom E)
  have hdet_prod : N_E.det * M_E.det = 1 := by
    rw [← Matrix.det_mul, h_inv, Matrix.det_one]
  have hME_det : M_E.det = (M.det : E) := by
    simpa [M_E] using ((Rat.castHom E).map_det M).symm
  have hM_det_ne : M.det ≠ 0 := by
    intro h0
    rw [hME_det, h0, Rat.cast_zero, mul_zero] at hdet_prod
    exact zero_ne_one hdet_prod
  have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr hM_det_ne
  refine ⟨hM_unit, ?_⟩
  have hM_right : M_E * N_E = 1 := mul_eq_one_comm.mp h_inv
  have hM_rat : (M⁻¹).map (Rat.castHom E) * M_E = 1 := by
    have : (M⁻¹ * M).map (Rat.castHom E) = 1 := by
      rw [Matrix.nonsing_inv_mul M hM_unit, Matrix.map_one _ (map_zero _) (map_one _)]
    rwa [Matrix.map_mul] at this
  calc
    (M⁻¹).map (Rat.castHom E)
        = ((M⁻¹).map (Rat.castHom E) * M_E) * N_E := by
          rw [Matrix.mul_assoc, hM_right, Matrix.mul_one]
    _ = N_E := by rw [hM_rat, Matrix.one_mul]

lemma rat_inv_dot_eq_of_transfer {m : ℕ}
    {M : Matrix (Fin m) (Fin m) ℚ} {N_E : Matrix (Fin m) (Fin m) E}
    (hmap : (M⁻¹).map (Rat.castHom E) = N_E) (u v : Fin m → ℚ) {q : ℚ}
    (hq : dotProduct (fun i => (u i : E)) (N_E *ᵥ fun j => (v j : E)) = (q : E)) :
    dotProduct u (M⁻¹ *ᵥ v) = q := by
  apply Rat.cast_injective (α := E)
  rw [← hq, ← hmap]
  simp [dotProduct, mulVec, Rat.cast_sum, Rat.cast_mul]

lemma rat_inv_entry_eq_of_transfer {m : ℕ}
    {M : Matrix (Fin m) (Fin m) ℚ} {N_E : Matrix (Fin m) (Fin m) E}
    (hmap : (M⁻¹).map (Rat.castHom E) = N_E) (i j : Fin m) {q : ℚ}
    (hq : dotProduct (Pi.single i (1 : E) : Fin m → E)
      (N_E *ᵥ (Pi.single j (1 : E) : Fin m → E)) = (q : E)) :
    M⁻¹ i j = q := by
  have hd : dotProduct (Pi.single i (1 : ℚ) : Fin m → ℚ)
      (M⁻¹ *ᵥ (Pi.single j (1 : ℚ) : Fin m → ℚ)) = M⁻¹ i j :=
    single_dotProduct_mulVec_single M⁻¹ i j
  rw [← hd]
  refine rat_inv_dot_eq_of_transfer hmap _ _ ?_
  rwa [cast_single_rat i, cast_single_rat j]

lemma rat_inv_mulVec_apply_of_transfer {m : ℕ}
    {M : Matrix (Fin m) (Fin m) ℚ} {N_E : Matrix (Fin m) (Fin m) E}
    (hmap : (M⁻¹).map (Rat.castHom E) = N_E) (i : Fin m) (v : Fin m → ℚ) {q : ℚ}
    (hq : dotProduct (Pi.single i (1 : E) : Fin m → E) (N_E *ᵥ fun j => (v j : E)) = (q : E)) :
    (M⁻¹ *ᵥ v) i = q := by
  have hd : dotProduct (Pi.single i (1 : ℚ) : Fin m → ℚ) (M⁻¹ *ᵥ v) = (M⁻¹ *ᵥ v) i :=
    single_one_dotProduct i (M⁻¹ *ᵥ v)
  rw [← hd]
  refine rat_inv_dot_eq_of_transfer hmap _ v ?_
  rwa [cast_single_rat i]

lemma map_Hp_rat (p n : ℕ) [Fact p.Prime] :
    (Hp ℚ p n).map (Rat.castHom E) = Hp E p n := by
  ext j k
  simp [Hp, chiK]

lemma map_HpM1_rat (p n : ℕ) [Fact p.Prime] :
    (HpM1 ℚ p n).map (Rat.castHom E) = HpM1 E p n := by
  ext j k
  simp [HpM1, chiK]

lemma dotProduct_one_WcInvMat {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) (c : ℤ) (b : Fin (n + 1) → E) :
    dotProduct (oneVec E n) (WcInvMat p n ζ c *ᵥ b) = (V0InvMat p n ζ *ᵥ b) 0 := by
  rw [dotProduct_WcInvMat, V0InvMat_mulVec_one hpn hζ]
  rw [Fin.sum_univ_succ]
  simp only [Pi.single_apply, ↓reduceIte, Fin.succ_ne_zero, xr_zero, one_zpow,
    mul_zero, zero_mul, Finset.sum_const_zero, add_zero, mul_one, one_mul]
  ring

set_option linter.unusedSimpArgs false in
/-- Complete evaluation of `W_0⁻¹` on `{1, e_0, e_1, e_n, ℛ u}` (eq. `3.7` and `q`-sums). -/
lemma W0Inv_bilinear_entries {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 2 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    let hn1 : 1 ≤ n := by omega
    dotProduct (oneVec E n) (WcInvMat p n ζ 0 *ᵥ oneVec E n) = 1 ∧
    dotProduct (oneVec E n) (WcInvMat p n ζ 0 *ᵥ Pi.single 0 1) =
      (-1 : E) ^ n * f0Val p n ζ ∧
    dotProduct (oneVec E n) (WcInvMat p n ζ 0 *ᵥ Pi.single (Fin.last n) 1) =
      f0Val p n ζ ∧
    dotProduct (oneVec E n) (WcInvMat p n ζ 0 *ᵥ Pi.single (finOne hn1) 1) =
      -(-1 : E) ^ n * (SigmaM1 p n ζ - 1) * f0Val p n ζ ∧
    dotProduct (Pi.single 0 1) (WcInvMat p n ζ 0 *ᵥ Pi.single 0 1) =
      (1 + (p : E) * (f0Val p n ζ) ^ 2) / (2 * (p : E)) ∧
    dotProduct (Pi.single 0 1) (WcInvMat p n ζ 0 *ᵥ Pi.single (Fin.last n) 1) =
      (-1 : E) ^ n * (1 + (p : E) * (f0Val p n ζ) ^ 2) / (2 * (p : E)) ∧
    dotProduct (Pi.single (Fin.last n) 1) (WcInvMat p n ζ 0 *ᵥ Pi.single (Fin.last n) 1) =
      (gaussTau p ζ + 1 + (p : E) * (f0Val p n ζ) ^ 2) / (2 * (p : E)) ∧
    dotProduct (Pi.single 0 1) (WcInvMat p n ζ 0 *ᵥ Pi.single (finOne hn1) 1) =
      (SigmaM1 p n ζ - (SigmaM1 p n ζ - 1) * (p : E) * (f0Val p n ζ) ^ 2) / (2 * (p : E)) ∧
    dotProduct (Pi.single (Fin.last n) 1) (WcInvMat p n ζ 0 *ᵥ Pi.single (finOne hn1) 1) =
      -(-1 : E) ^ n * (SigmaM1 p n ζ - 1) * (1 + (p : E) * (f0Val p n ζ) ^ 2) / (2 * (p : E)) ∧
    dotProduct (Pi.single (finOne hn1) 1) (WcInvMat p n ζ 0 *ᵥ Pi.single (finOne hn1) 1) =
      (1 - (-1 : E) ^ n * (p : E) + 2 * (-1 : E) ^ n * (chiK E p 2 - 1) * gaussTau p ζ) /
        (8 * (p : E)) + (SigmaM1 p n ζ - 1) ^ 2 * (f0Val p n ζ) ^ 2 / 2 ∧
    dotProduct (oneVec E n) (WcInvMat p n ζ 0 *ᵥ revUVec E p n) =
      (-1 : E) ^ n * (1 - (p : E) * f0Val p n ζ) / gaussTau p ζ ∧
    dotProduct (Pi.single 0 1) (WcInvMat p n ζ 0 *ᵥ revUVec E p n) =
      (1 - (p : E) * (f0Val p n ζ) ^ 2) / (2 * gaussTau p ζ) ∧
    dotProduct (Pi.single (finOne hn1) 1) (WcInvMat p n ζ 0 *ᵥ revUVec E p n) =
      (-SigmaM1 p n ζ + (SigmaM1 p n ζ - 1) * (1 + (p : E) * (f0Val p n ζ) ^ 2) / 2) /
        gaussTau p ζ ∧
    dotProduct (Pi.single (Fin.last n) 1) (WcInvMat p n ζ 0 *ᵥ revUVec E p n) =
      -(-1 : E) ^ n * (p : E) * (f0Val p n ζ) ^ 2 / (2 * gaussTau p ζ) ∧
    dotProduct (revUVec E p n) (WcInvMat p n ζ 0 *ᵥ revUVec E p n) =
      (2 * gaussTau p ζ - 2 * (p : E) * (gaussTau p ζ + 1) +
        (p : E) * (gaussTau p ζ + 1 + (p : E) * (f0Val p n ζ) ^ 2)) /
        (2 * (gaussTau p ζ) ^ 2) := by
  intro hn1
  have hp0 : (p : E) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hτ0 : gaussTau p ζ ≠ 0 := gaussTau_ne_zero hpn hζ
  have hτ2 : (gaussTau p ζ) ^ 2 = (-1 : E) ^ n * (p : E) := gaussTau_sq hpn hζ
  have hε2 : (-1 : E) ^ n * (-1 : E) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hε_sq : ((-1 : E) ^ n) ^ 2 = 1 := by rw [sq, hε2]
  have hε3 : ((-1 : E) ^ n) ^ 3 = (-1 : E) ^ n := by
    rw [show ((-1 : E) ^ n) ^ 3 = ((-1 : E) ^ n) ^ 2 * (-1 : E) ^ n by ring, hε_sq, one_mul]
  have hε4 : ((-1 : E) ^ n) ^ 4 = 1 := by
    rw [show ((-1 : E) ^ n) ^ 4 = (((-1 : E) ^ n) ^ 2) ^ 2 by ring, hε_sq, one_pow]
  have hε_n2 : (-1 : E) ^ (n * 2) = 1 := by rw [pow_mul, hε_sq]
  have hε_2n : (-1 : E) ^ (2 * n) = 1 := by rw [mul_comm, hε_n2]
  have hε_n3 : (-1 : E) ^ (n * 3) = (-1 : E) ^ n := by
    rw [show n * 3 = n * 2 + n by omega, pow_add, hε_n2, one_mul]
  have hε_3n : (-1 : E) ^ (3 * n) = (-1 : E) ^ n := by rw [mul_comm, hε_n3]
  have hε_n4 : (-1 : E) ^ (n * 4) = 1 := by
    rw [show n * 4 = (n * 2) * 2 by omega, pow_mul, hε_n2, one_pow]
  have hε_4n : (-1 : E) ^ (4 * n) = 1 := by rw [mul_comm, hε_n4]
  have hε_ne0 : (-1 : E) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hpow_nm1 : (-1 : E) ^ (n - 1) = -(-1 : E) ^ n := by
    have hn_eq : n = (n - 1) + 1 := by omega
    conv_rhs => rw [hn_eq, pow_succ]
    ring
  have hSig : SigmaM1 p n ζ = (1 + (-1 : E) ^ n * gaussTau p ζ) / 2 := SigmaM1_eq hpn hζ
  rcases SmSum_evaluations hpn hn hζ with ⟨hS1, hS0, _, hS2, hS3, hS4⟩
  have hf0_def : ((derivative (F_poly p n ζ)).eval 1)⁻¹ = f0Val p n ζ := rfl
  have hf0_eval : (derivative (F_poly p n ζ)).eval 1 = (f0Val p n ζ)⁻¹ := by
    unfold f0Val; rw [inv_inv]
  have hv1_apply : ∀ r : Fin (n + 1),
      (V0InvMat p n ζ *ᵥ Pi.single (finOne hn1) 1) r =
        -(-1 : E) ^ n * (SigmaM1 p n ζ * (xr p n ζ r)⁻¹ - ((xr p n ζ r)⁻¹) ^ 2) /
          (derivative (F_poly p n ζ)).eval (xr p n ζ r) := fun r => by
    have hv := V0InvMat_mulVec_e1 hpn hn hζ r
    change (V0InvMat p n ζ *ᵥ Pi.single (finOne hn1) 1) r = _ at hv
    rw [hv, hpow_nm1]
  have h_one_one : dotProduct (oneVec E n) (WcInvMat p n ζ 0 *ᵥ oneVec E n) = 1 := by
    rw [dotProduct_one_WcInvMat hpn hζ, V0InvMat_mulVec_one hpn hζ]; simp
  have h_one_e0 : dotProduct (oneVec E n) (WcInvMat p n ζ 0 *ᵥ Pi.single 0 1) =
      (-1 : E) ^ n * f0Val p n ζ := by
    rw [dotProduct_one_WcInvMat hpn hζ, V0InvMat_mulVec_e0 hpn hn hζ 0,
      xr_zero, inv_one, mul_one, hf0_eval, div_inv_eq_mul]
  have h_one_en : dotProduct (oneVec E n) (WcInvMat p n ζ 0 *ᵥ Pi.single (Fin.last n) 1) =
      f0Val p n ζ := by
    rw [dotProduct_one_WcInvMat hpn hζ, V0InvMat_mulVec_en, xr_zero, hf0_def]
  have h_one_e1 : dotProduct (oneVec E n) (WcInvMat p n ζ 0 *ᵥ Pi.single (finOne hn1) 1) =
      -(-1 : E) ^ n * (SigmaM1 p n ζ - 1) * f0Val p n ζ := by
    rw [dotProduct_one_WcInvMat hpn hζ, hv1_apply 0, xr_zero, inv_one, one_pow, mul_one,
      hf0_eval, div_inv_eq_mul]
  have h_e0_e0 : dotProduct (Pi.single 0 1) (WcInvMat p n ζ 0 *ᵥ Pi.single 0 1) =
      (1 + (p : E) * (f0Val p n ζ) ^ 2) / (2 * (p : E)) := by
    rw [dotProduct_WcInvMat]
    have hsum : (∑ r : Fin (n + 1),
        (xr p n ζ r) ^ (-(0 : ℤ)) * (V0InvMat p n ζ *ᵥ Pi.single 0 1) r *
          (V0InvMat p n ζ *ᵥ Pi.single 0 1) r) = SmSum p n ζ 2 := by
      unfold SmSum
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [V0InvMat_mulVec_e0 hpn hn hζ r, neg_zero, zpow_zero, one_mul,
        show (-(2 : ℤ)) = -((2 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, ← inv_pow]
      calc
        ((-1 : E) ^ n * (xr p n ζ r)⁻¹ / (derivative (F_poly p n ζ)).eval (xr p n ζ r)) *
            ((-1 : E) ^ n * (xr p n ζ r)⁻¹ / (derivative (F_poly p n ζ)).eval (xr p n ζ r))
            = ((-1 : E) ^ n * (-1 : E) ^ n) *
                ((xr p n ζ r)⁻¹ ^ 2 / ((derivative (F_poly p n ζ)).eval (xr p n ζ r)) ^ 2) := by
              ring
        _ = (xr p n ζ r)⁻¹ ^ 2 / ((derivative (F_poly p n ζ)).eval (xr p n ζ r)) ^ 2 := by
              rw [hε2, one_mul]
    rw [hsum, hS2, V0InvMat_mulVec_e0 hpn hn hζ 0, xr_zero, inv_one, mul_one,
      hf0_eval, div_inv_eq_mul]
    field_simp [hp0]
    ring_nf
    simp (config := { failIfUnchanged := false }) only [hε_n2, hε_2n, hε_sq]
    ring
  have h_e0_en : dotProduct (Pi.single 0 1) (WcInvMat p n ζ 0 *ᵥ Pi.single (Fin.last n) 1) =
      (-1 : E) ^ n * (1 + (p : E) * (f0Val p n ζ) ^ 2) / (2 * (p : E)) := by
    rw [dotProduct_WcInvMat]
    have hsum : (∑ r : Fin (n + 1),
        (xr p n ζ r) ^ (-(0 : ℤ)) * (V0InvMat p n ζ *ᵥ Pi.single 0 1) r *
          (V0InvMat p n ζ *ᵥ Pi.single (Fin.last n) 1) r) =
        (-1 : E) ^ n * SmSum p n ζ 1 := by
      unfold SmSum
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [V0InvMat_mulVec_e0 hpn hn hζ r, V0InvMat_mulVec_en, neg_zero, zpow_zero, one_mul,
        zpow_neg_one]
      ring
    rw [hsum, hS1, V0InvMat_mulVec_e0 hpn hn hζ 0, V0InvMat_mulVec_en,
      xr_zero, inv_one, mul_one, hf0_eval, div_inv_eq_mul, inv_inv]
    field_simp [hp0]
  have h_en_en : dotProduct (Pi.single (Fin.last n) 1)
      (WcInvMat p n ζ 0 *ᵥ Pi.single (Fin.last n) 1) =
      (gaussTau p ζ + 1 + (p : E) * (f0Val p n ζ) ^ 2) / (2 * (p : E)) := by
    rw [dotProduct_WcInvMat]
    have hsum : (∑ r : Fin (n + 1),
        (xr p n ζ r) ^ (-(0 : ℤ)) * (V0InvMat p n ζ *ᵥ Pi.single (Fin.last n) 1) r *
          (V0InvMat p n ζ *ᵥ Pi.single (Fin.last n) 1) r) = SmSum p n ζ 0 := by
      unfold SmSum
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [V0InvMat_mulVec_en, neg_zero, zpow_zero]
      ring
    rw [hsum, hS0, V0InvMat_mulVec_en, xr_zero, hf0_def]
    field_simp [hp0]
  have h_e0_e1 : dotProduct (Pi.single 0 1) (WcInvMat p n ζ 0 *ᵥ Pi.single (finOne hn1) 1) =
      (SigmaM1 p n ζ - (SigmaM1 p n ζ - 1) * (p : E) * (f0Val p n ζ) ^ 2) / (2 * (p : E)) := by
    rw [dotProduct_WcInvMat]
    have hsum : (∑ r : Fin (n + 1),
        (xr p n ζ r) ^ (-(0 : ℤ)) * (V0InvMat p n ζ *ᵥ Pi.single 0 1) r *
          (V0InvMat p n ζ *ᵥ Pi.single (finOne hn1) 1) r) =
        -(SigmaM1 p n ζ * SmSum p n ζ 2 - SmSum p n ζ 3) := by
      have hterm : ∀ r : Fin (n + 1),
          (xr p n ζ r) ^ (-(0 : ℤ)) * (V0InvMat p n ζ *ᵥ Pi.single 0 1) r *
            (V0InvMat p n ζ *ᵥ Pi.single (finOne hn1) 1) r =
            -(SigmaM1 p n ζ *
                ((xr p n ζ r) ^ (-(2 : ℤ)) /
                  ((derivative (F_poly p n ζ)).eval (xr p n ζ r)) ^ 2) -
              (xr p n ζ r) ^ (-(3 : ℤ)) /
                ((derivative (F_poly p n ζ)).eval (xr p n ζ r)) ^ 2) := by
        intro r
        rw [V0InvMat_mulVec_e0 hpn hn hζ r, hv1_apply r, neg_zero, zpow_zero, one_mul,
          show (-(2 : ℤ)) = -((2 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, ← inv_pow,
          show (-(3 : ℤ)) = -((3 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, ← inv_pow]
        ring_nf
        simp (config := { failIfUnchanged := false }) only [hε_n2, hε_2n, hε_sq]
        ring
      simp_rw [hterm]
      rw [Finset.sum_neg_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rfl
    rw [hsum, hS2, hS3, V0InvMat_mulVec_e0 hpn hn hζ 0, hv1_apply 0,
      xr_zero, inv_one, one_pow, mul_one, hf0_eval, div_inv_eq_mul, hSig]
    field_simp [hp0]
    ring_nf
    simp (config := { failIfUnchanged := false }) only [hε_n3, hε_3n, hε_n2, hε_2n, hε3, hε_sq]
    ring
  have h_en_e1 : dotProduct (Pi.single (Fin.last n) 1)
      (WcInvMat p n ζ 0 *ᵥ Pi.single (finOne hn1) 1) =
      -(-1 : E) ^ n * (SigmaM1 p n ζ - 1) * (1 + (p : E) * (f0Val p n ζ) ^ 2) / (2 * (p : E)) := by
    rw [dotProduct_WcInvMat]
    have hsum : (∑ r : Fin (n + 1),
        (xr p n ζ r) ^ (-(0 : ℤ)) * (V0InvMat p n ζ *ᵥ Pi.single (Fin.last n) 1) r *
          (V0InvMat p n ζ *ᵥ Pi.single (finOne hn1) 1) r) =
        -(-1 : E) ^ n * (SigmaM1 p n ζ * SmSum p n ζ 1 - SmSum p n ζ 2) := by
      have hterm : ∀ r : Fin (n + 1),
          (xr p n ζ r) ^ (-(0 : ℤ)) * (V0InvMat p n ζ *ᵥ Pi.single (Fin.last n) 1) r *
            (V0InvMat p n ζ *ᵥ Pi.single (finOne hn1) 1) r =
            -(-1 : E) ^ n * (SigmaM1 p n ζ * ((xr p n ζ r) ^ (-(1 : ℤ)) /
                ((derivative (F_poly p n ζ)).eval (xr p n ζ r)) ^ 2) -
              (xr p n ζ r) ^ (-(2 : ℤ)) / ((derivative (F_poly p n ζ)).eval (xr p n ζ r)) ^ 2) := by
        intro r
        rw [V0InvMat_mulVec_en, hv1_apply r, neg_zero, zpow_zero, one_mul, zpow_neg_one,
          show (-(2 : ℤ)) = -((2 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, ← inv_pow]
        ring
      simp_rw [hterm]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rfl
    rw [hsum, hS1, hS2, V0InvMat_mulVec_en, hv1_apply 0,
      xr_zero, inv_one, one_pow, mul_one, hf0_eval, div_inv_eq_mul, inv_inv]
    field_simp [hp0]
    ring
  have h_e1_e1 : dotProduct (Pi.single (finOne hn1) 1)
      (WcInvMat p n ζ 0 *ᵥ Pi.single (finOne hn1) 1) =
      (1 - (-1 : E) ^ n * (p : E) + 2 * (-1 : E) ^ n * (chiK E p 2 - 1) * gaussTau p ζ) /
        (8 * (p : E)) + (SigmaM1 p n ζ - 1) ^ 2 * (f0Val p n ζ) ^ 2 / 2 := by
    rw [dotProduct_WcInvMat]
    have hsum : (∑ r : Fin (n + 1),
        (xr p n ζ r) ^ (-(0 : ℤ)) * (V0InvMat p n ζ *ᵥ Pi.single (finOne hn1) 1) r *
          (V0InvMat p n ζ *ᵥ Pi.single (finOne hn1) 1) r) =
        (SigmaM1 p n ζ) ^ 2 * SmSum p n ζ 2 - 2 * SigmaM1 p n ζ * SmSum p n ζ 3 +
          SmSum p n ζ 4 := by
      have hterm : ∀ r : Fin (n + 1),
          (xr p n ζ r) ^ (-(0 : ℤ)) * (V0InvMat p n ζ *ᵥ Pi.single (finOne hn1) 1) r *
            (V0InvMat p n ζ *ᵥ Pi.single (finOne hn1) 1) r =
            (SigmaM1 p n ζ) ^ 2 * ((xr p n ζ r) ^ (-(2 : ℤ)) /
                ((derivative (F_poly p n ζ)).eval (xr p n ζ r)) ^ 2) -
              2 * SigmaM1 p n ζ * ((xr p n ζ r) ^ (-(3 : ℤ)) /
                ((derivative (F_poly p n ζ)).eval (xr p n ζ r)) ^ 2) +
              (xr p n ζ r) ^ (-(4 : ℤ)) / ((derivative (F_poly p n ζ)).eval (xr p n ζ r)) ^ 2 := by
        intro r
        rw [hv1_apply r, neg_zero, zpow_zero, one_mul,
          show (-(2 : ℤ)) = -((2 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, ← inv_pow,
          show (-(3 : ℤ)) = -((3 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, ← inv_pow,
          show (-(4 : ℤ)) = -((4 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, ← inv_pow]
        ring_nf
        simp (config := { failIfUnchanged := false }) only [hε_n2, hε_2n, hε_sq]
        ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      rfl
    rw [hsum, hS2, hS3, hS4, hv1_apply 0, xr_zero, inv_one, one_pow, mul_one,
      hf0_eval, div_inv_eq_mul, hSig]
    field_simp [hp0]
    ring_nf
    simp (config := { failIfUnchanged := false }) only [hτ2, hε_n4, hε_4n, hε_n3, hε_3n, hε_n2, hε_2n, hε4, hε3, hε_sq]
    ring
  -- Now the 5 inner products with `revUVec`
  have hLambda_np1 : LambdaInvMat p n ζ 0 *ᵥ lambdaVecNp1 p n ζ =
      fun r => (xr p n ζ r) ^ (n + 1) := by
    ext r
    unfold LambdaInvMat lambdaVecNp1
    rw [Matrix.mulVec_diagonal]
    by_cases hr : r = 0
    · subst hr; simp
    · simp only [hr, ↓reduceIte, neg_zero, zpow_zero, mul_one]
      calc
        (2 : E)⁻¹ * (2 * (xr p n ζ r) ^ (n + 1)) = ((2 : E)⁻¹ * 2) * (xr p n ζ r) ^ (n + 1) := by ring
        _ = (xr p n ζ r) ^ (n + 1) := by rw [inv_mul_cancel₀ two_ne_zero, one_mul]
  have hW0_V0_lam : WcInvMat p n ζ 0 *ᵥ (V0Mat p n ζ *ᵥ lambdaVecNp1 p n ζ) =
      (V0InvMat p n ζ)ᵀ *ᵥ fun r => (xr p n ζ r) ^ (n + 1) := by
    unfold WcInvMat
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc ((V0InvMat p n ζ)ᵀ * LambdaInvMat p n ζ 0),
      V0InvMat_mul_V0Mat hpn hζ, Matrix.mul_one, ← Matrix.mulVec_mulVec, hLambda_np1]
  have hdot_rev : ∀ a : Fin (n + 1) → E,
      (gaussTau p ζ * (-1 : E) ^ n) * dotProduct a (WcInvMat p n ζ 0 *ᵥ revUVec E p n) =
        (∑ r : Fin (n + 1), (V0InvMat p n ζ *ᵥ a) r * (xr p n ζ r) ^ (n + 1)) -
          (p : E) * dotProduct a (WcInvMat p n ζ 0 *ᵥ Pi.single (Fin.last n) 1) := by
    intro a
    have hrev := revUVec_vandermonde_decomp (E := E) hpn hζ
    have hw := congrArg (WcInvMat p n ζ 0 *ᵥ ·) hrev
    rw [Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, hW0_V0_lam] at hw
    have hd := congrArg (dotProduct a) hw
    have hv_tr : dotProduct a ((V0InvMat p n ζ)ᵀ *ᵥ fun r => (xr p n ζ r) ^ (n + 1)) =
        ∑ r : Fin (n + 1), (V0InvMat p n ζ *ᵥ a) r * (xr p n ζ r) ^ (n + 1) := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]; rfl
    rw [dotProduct_smul, smul_eq_mul, dotProduct_sub, dotProduct_smul, smul_eq_mul, hv_tr] at hd
    exact hd
  have h_one_rev : dotProduct (oneVec E n) (WcInvMat p n ζ 0 *ᵥ revUVec E p n) =
      (-1 : E) ^ n * (1 - (p : E) * f0Val p n ζ) / gaussTau p ζ := by
    have hd := hdot_rev (oneVec E n)
    rw [V0InvMat_mulVec_one hpn hζ, h_one_en] at hd
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, xr_zero, one_pow] at hd
    rw [eq_div_iff hτ0]
    apply mul_left_cancel₀ hε_ne0
    calc
      (-1 : E) ^ n * (dotProduct (oneVec E n) (WcInvMat p n ζ 0 *ᵥ revUVec E p n) * gaussTau p ζ)
          = (gaussTau p ζ * (-1 : E) ^ n) *
              dotProduct (oneVec E n) (WcInvMat p n ζ 0 *ᵥ revUVec E p n) := by ring
      _ = 1 - (p : E) * f0Val p n ζ := hd
      _ = ((-1 : E) ^ n * (-1 : E) ^ n) * (1 - (p : E) * f0Val p n ζ) := by rw [hε2, one_mul]
      _ = (-1 : E) ^ n * ((-1 : E) ^ n * (1 - (p : E) * f0Val p n ζ)) := by ring
  have h_e0_rev : dotProduct (Pi.single 0 1) (WcInvMat p n ζ 0 *ᵥ revUVec E p n) =
      (1 - (p : E) * (f0Val p n ζ) ^ 2) / (2 * gaussTau p ζ) := by
    have hd := hdot_rev (Pi.single 0 1)
    have hsum : (∑ r : Fin (n + 1),
        (V0InvMat p n ζ *ᵥ Pi.single 0 1) r * (xr p n ζ r) ^ (n + 1)) = (-1 : E) ^ n := by
      have hterm : ∀ r : Fin (n + 1),
          (V0InvMat p n ζ *ᵥ Pi.single 0 1) r * (xr p n ζ r) ^ (n + 1) =
            (-1 : E) ^ n * ((X ^ n : E[X]).eval (xr p n ζ r) /
              (derivative (F_poly p n ζ)).eval (xr p n ζ r)) := by
        intro r
        rw [V0InvMat_mulVec_e0 hpn hn hζ r, Polynomial.eval_pow, Polynomial.eval_X, pow_succ]
        have hxr0 := xr_ne_zero hζ r
        field_simp [hxr0, F_poly_deriv_eval_ne_zero hpn hζ r]
      simp_rw [hterm]
      rw [← Finset.mul_sum, euler_lagrange_sum hpn hζ (X ^ n) (by simp),
        Polynomial.coeff_X_pow_self, mul_one]
    rw [hsum, h_e0_en] at hd
    have h2τ0 : 2 * gaussTau p ζ ≠ 0 := mul_ne_zero two_ne_zero hτ0
    rw [eq_div_iff h2τ0]
    apply mul_left_cancel₀ hε_ne0
    have hd2 := congrArg (2 * ·) hd
    field_simp [hp0] at hd2 ⊢
    linear_combination hd2
  have h_e1_rev : dotProduct (Pi.single (finOne hn1) 1) (WcInvMat p n ζ 0 *ᵥ revUVec E p n) =
      (-SigmaM1 p n ζ + (SigmaM1 p n ζ - 1) * (1 + (p : E) * (f0Val p n ζ) ^ 2) / 2) /
        gaussTau p ζ := by
    have hd := hdot_rev (Pi.single (finOne hn1) 1)
    have hsum : (∑ r : Fin (n + 1),
        (V0InvMat p n ζ *ᵥ Pi.single (finOne hn1) 1) r * (xr p n ζ r) ^ (n + 1)) =
        -(-1 : E) ^ n * SigmaM1 p n ζ := by
      let Q1 : E[X] := C (SigmaM1 p n ζ) * X ^ n - X ^ (n - 1)
      have hQ1_deg : Q1.natDegree ≤ n := by
        dsimp [Q1]
        refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
        · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
        · simp
      have hterm : ∀ r : Fin (n + 1),
          (V0InvMat p n ζ *ᵥ Pi.single (finOne hn1) 1) r * (xr p n ζ r) ^ (n + 1) =
            -(-1 : E) ^ n * (Q1.eval (xr p n ζ r) /
              (derivative (F_poly p n ζ)).eval (xr p n ζ r)) := by
        intro r
        rw [hv1_apply r]
        dsimp [Q1]
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        have hxr0 := xr_ne_zero hζ r
        have hpow2 : (xr p n ζ r) ^ (n + 1) = (xr p n ζ r) ^ (n - 1) * (xr p n ζ r) ^ 2 := by
          rw [← pow_add, show (n - 1) + 2 = n + 1 by omega]
        have hpow1 : (xr p n ζ r) ^ (n + 1) = (xr p n ζ r) ^ n * xr p n ζ r := pow_succ _ _
        have hmul_num :
            (SigmaM1 p n ζ * (xr p n ζ r)⁻¹ - ((xr p n ζ r)⁻¹) ^ 2) * (xr p n ζ r) ^ (n + 1) =
              SigmaM1 p n ζ * (xr p n ζ r) ^ n - (xr p n ζ r) ^ (n - 1) := by
          calc
            (SigmaM1 p n ζ * (xr p n ζ r)⁻¹ - ((xr p n ζ r)⁻¹) ^ 2) * (xr p n ζ r) ^ (n + 1)
                = SigmaM1 p n ζ * (xr p n ζ r)⁻¹ * ((xr p n ζ r) ^ n * xr p n ζ r) -
                    ((xr p n ζ r)⁻¹) ^ 2 * ((xr p n ζ r) ^ (n - 1) * (xr p n ζ r) ^ 2) := by
                  rw [← hpow1, ← hpow2]; ring
            _ = SigmaM1 p n ζ * (xr p n ζ r) ^ n - (xr p n ζ r) ^ (n - 1) := by
                  field_simp [hxr0]
        calc
          (-(-1 : E) ^ n * (SigmaM1 p n ζ * (xr p n ζ r)⁻¹ - ((xr p n ζ r)⁻¹) ^ 2) /
              (derivative (F_poly p n ζ)).eval (xr p n ζ r)) * (xr p n ζ r) ^ (n + 1)
              = -(-1 : E) ^ n *
                  (((SigmaM1 p n ζ * (xr p n ζ r)⁻¹ - ((xr p n ζ r)⁻¹) ^ 2) *
                    (xr p n ζ r) ^ (n + 1)) /
                  (derivative (F_poly p n ζ)).eval (xr p n ζ r)) := by ring
          _ = -(-1 : E) ^ n * ((SigmaM1 p n ζ * (xr p n ζ r) ^ n - (xr p n ζ r) ^ (n - 1)) /
                  (derivative (F_poly p n ζ)).eval (xr p n ζ r)) := by rw [hmul_num]
      simp_rw [hterm]
      rw [← Finset.mul_sum, euler_lagrange_sum hpn hζ Q1 hQ1_deg]
      have hQ1_c : Q1.coeff n = SigmaM1 p n ζ := by
        change (C (SigmaM1 p n ζ) * X ^ n - X ^ (n - 1)).coeff n = SigmaM1 p n ζ
        rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one,
          Polynomial.coeff_X_pow, ite_eq_right_iff.mpr fun h => False.elim ((by omega : n ≠ n - 1) h),
          sub_zero]
      rw [hQ1_c]
    have h_e1_en : dotProduct (Pi.single (finOne hn1) 1)
        (WcInvMat p n ζ 0 *ᵥ Pi.single (Fin.last n) 1) =
        -(-1 : E) ^ n * (SigmaM1 p n ζ - 1) * (1 + (p : E) * (f0Val p n ζ) ^ 2) / (2 * (p : E)) := by
      rw [dotProduct_WcInvMat_symm]; exact h_en_e1
    rw [hsum, h_e1_en] at hd
    rw [eq_div_iff hτ0]
    apply mul_left_cancel₀ hε_ne0
    field_simp [hp0] at hd ⊢
    linear_combination hd
  have hsum_en_np1 : (∑ r : Fin (n + 1),
      (V0InvMat p n ζ *ᵥ Pi.single (Fin.last n) 1) r * (xr p n ζ r) ^ (n + 1)) =
      (gaussTau p ζ + 1) / 2 := by
    let Qn : E[X] := X ^ (n + 1) - F_poly p n ζ
    rcases F_and_PN_top_bottom_coeffs hpn hn hζ with
      ⟨hdegF, _, hcF_top, _, hcF_n, _, _, _, _, _, _, _⟩
    have hQn_deg : Qn.natDegree ≤ n := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro N hN
      change (X ^ (n + 1) - F_poly p n ζ).coeff N = 0
      rw [Polynomial.coeff_sub]
      by_cases hN1 : N = n + 1
      · subst hN1
        rw [Polynomial.coeff_X_pow_self, hcF_top, sub_self]
      · rw [Polynomial.coeff_X_pow, ite_eq_right_iff.mpr fun h => False.elim (hN1 h),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (F_poly p n ζ).natDegree < N),
          sub_self]
    have hterm : ∀ r : Fin (n + 1),
        (V0InvMat p n ζ *ᵥ Pi.single (Fin.last n) 1) r * (xr p n ζ r) ^ (n + 1) =
          Qn.eval (xr p n ζ r) / (derivative (F_poly p n ζ)).eval (xr p n ζ r) := by
      intro r
      rw [V0InvMat_mulVec_en]
      dsimp [Qn]
      simp [F_poly_eval_xr, div_eq_inv_mul]
    simp_rw [hterm]
    rw [euler_lagrange_sum hpn hζ Qn hQn_deg]
    change (X ^ (n + 1) - F_poly p n ζ).coeff n = (gaussTau p ζ + 1) / 2
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      ite_eq_right_iff.mpr fun h => False.elim ((by omega : n ≠ n + 1) h), hcF_n]
    ring
  have h_en_rev : dotProduct (Pi.single (Fin.last n) 1) (WcInvMat p n ζ 0 *ᵥ revUVec E p n) =
      -(-1 : E) ^ n * (p : E) * (f0Val p n ζ) ^ 2 / (2 * gaussTau p ζ) := by
    have hd := hdot_rev (Pi.single (Fin.last n) 1)
    rw [hsum_en_np1, h_en_en] at hd
    have h2τ0 : 2 * gaussTau p ζ ≠ 0 := mul_ne_zero two_ne_zero hτ0
    rw [eq_div_iff h2τ0]
    calc
      dotProduct (Pi.single (Fin.last n) 1) (WcInvMat p n ζ 0 *ᵥ revUVec E p n) *
          (2 * gaussTau p ζ)
          = 2 * (-1 : E) ^ n * ((gaussTau p ζ * (-1 : E) ^ n) *
              dotProduct (Pi.single (Fin.last n) 1) (WcInvMat p n ζ 0 *ᵥ revUVec E p n)) := by
            ring_nf
            simp (config := { failIfUnchanged := false }) only [hε_n2, hε_2n, hε_sq]
            ring
      _ = 2 * (-1 : E) ^ n *
            ((gaussTau p ζ + 1) / 2 -
              (p : E) * ((gaussTau p ζ + 1 + (p : E) * (f0Val p n ζ) ^ 2) / (2 * (p : E)))) := by
            rw [hd]
      _ = -(-1 : E) ^ n * (p : E) * (f0Val p n ζ) ^ 2 := by
            field_simp [hp0]; ring
  have h_rev_rev : dotProduct (revUVec E p n) (WcInvMat p n ζ 0 *ᵥ revUVec E p n) =
      (2 * gaussTau p ζ - 2 * (p : E) * (gaussTau p ζ + 1) +
        (p : E) * (gaussTau p ζ + 1 + (p : E) * (f0Val p n ζ) ^ 2)) /
        (2 * (gaussTau p ζ) ^ 2) := by
    have hd := hdot_rev (revUVec E p n)
    have hrev := revUVec_vandermonde_decomp (E := E) hpn hζ
    have hv_rev : (gaussTau p ζ * (-1 : E) ^ n) • (V0InvMat p n ζ *ᵥ revUVec E p n) =
        lambdaVecNp1 p n ζ - (p : E) • (V0InvMat p n ζ *ᵥ Pi.single (Fin.last n) 1) := by
      have hv := congrArg (V0InvMat p n ζ *ᵥ ·) hrev
      rw [Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        V0InvMat_mul_V0Mat hpn hζ, Matrix.one_mulVec] at hv
      exact hv
    have hlam_sum :
        (∑ r : Fin (n + 1), lambdaVecNp1 p n ζ r * (xr p n ζ r) ^ (n + 1)) = gaussTau p ζ := by
      have hsq_xr : ∀ r : Fin (n + 1),
          (xr p n ζ r) ^ (n + 1) * (xr p n ζ r) ^ (n + 1) = xr p n ζ r := fun r => by
        rw [← pow_add, show (n + 1) + (n + 1) = p + 1 by omega, pow_succ, xr_pow_p hζ r, one_mul]
      have hw1 := sum_weighted_xr_zpow (E := E) hpn hζ 1
      have h1z : (1 : ZMod p) ≠ 0 := by
        intro h; have : p = 1 := (ZMod.one_eq_zero_iff).mp h; omega
      have h1_ne0 : ((1 : ℤ) : ZMod p) ≠ 0 := by simp [h1z]
      simp only [zpow_one, chiK_one, mul_one, h1_ne0, ↓reduceIte, add_zero] at hw1
      rw [← hw1]
      refine Finset.sum_congr rfl fun r _ => ?_
      unfold lambdaVecNp1
      by_cases hr : r = 0
      · subst hr; simp
      · simp only [hr, ↓reduceIte]
        rw [mul_assoc, hsq_xr r]
    have hsum_rev : (gaussTau p ζ * (-1 : E) ^ n) * (∑ r : Fin (n + 1),
        (V0InvMat p n ζ *ᵥ revUVec E p n) r * (xr p n ζ r) ^ (n + 1)) =
        gaussTau p ζ - (p : E) * ((gaussTau p ζ + 1) / 2) := by
      rw [Finset.mul_sum]
      have hpt : ∀ r : Fin (n + 1),
          (gaussTau p ζ * (-1 : E) ^ n) *
            ((V0InvMat p n ζ *ᵥ revUVec E p n) r * (xr p n ζ r) ^ (n + 1)) =
            lambdaVecNp1 p n ζ r * (xr p n ζ r) ^ (n + 1) -
              (p : E) *
                ((V0InvMat p n ζ *ᵥ Pi.single (Fin.last n) 1) r * (xr p n ζ r) ^ (n + 1)) := by
        intro r
        have hvr := congrArg (fun f => f r) hv_rev
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hvr
        calc
          (gaussTau p ζ * (-1 : E) ^ n) *
              ((V0InvMat p n ζ *ᵥ revUVec E p n) r * (xr p n ζ r) ^ (n + 1))
              = ((gaussTau p ζ * (-1 : E) ^ n) * (V0InvMat p n ζ *ᵥ revUVec E p n) r) *
                  (xr p n ζ r) ^ (n + 1) := by ring
          _ = _ := by rw [hvr]; ring
      simp_rw [hpt]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hlam_sum, hsum_en_np1]
    have h_rev_en : dotProduct (revUVec E p n) (WcInvMat p n ζ 0 *ᵥ Pi.single (Fin.last n) 1) =
        -(-1 : E) ^ n * (p : E) * (f0Val p n ζ) ^ 2 / (2 * gaussTau p ζ) := by
      rw [dotProduct_WcInvMat_symm]; exact h_en_rev
    have h2τ2_0 : 2 * (gaussTau p ζ) ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hτ0)
    rw [eq_div_iff h2τ2_0]
    calc
      dotProduct (revUVec E p n) (WcInvMat p n ζ 0 *ᵥ revUVec E p n) * (2 * (gaussTau p ζ) ^ 2)
          = 2 * ((gaussTau p ζ * (-1 : E) ^ n) *
              ((gaussTau p ζ * (-1 : E) ^ n) *
                dotProduct (revUVec E p n) (WcInvMat p n ζ 0 *ᵥ revUVec E p n))) := by
            ring_nf
            simp (config := { failIfUnchanged := false }) only [hε_n2, hε_2n, hε_sq]
            ring
      _ = 2 * ((gaussTau p ζ * (-1 : E) ^ n) *
            ((∑ r : Fin (n + 1),
                (V0InvMat p n ζ *ᵥ revUVec E p n) r * (xr p n ζ r) ^ (n + 1)) -
              (p : E) *
                dotProduct (revUVec E p n) (WcInvMat p n ζ 0 *ᵥ Pi.single (Fin.last n) 1))) := by
            rw [hd]
      _ = 2 * ((gaussTau p ζ - (p : E) * ((gaussTau p ζ + 1) / 2)) -
            (gaussTau p ζ * (-1 : E) ^ n) *
              ((p : E) * (-(-1 : E) ^ n * (p : E) * (f0Val p n ζ) ^ 2 / (2 * gaussTau p ζ)))) := by
            rw [mul_sub, hsum_rev, h_rev_en]
      _ = 2 * gaussTau p ζ - 2 * (p : E) * (gaussTau p ζ + 1) +
            (p : E) * (gaussTau p ζ + 1 + (p : E) * (f0Val p n ζ) ^ 2) := by
            field_simp [hτ0]
            ring_nf
            simp (config := { failIfUnchanged := false }) only [hε_n2, hε_2n, hε_sq]
            ring
  exact ⟨h_one_one, h_one_e0, h_one_en, h_one_e1, h_e0_e0, h_e0_en, h_en_en,
    h_e0_e1, h_en_e1, h_e1_e1, h_one_rev, h_e0_rev, h_e1_rev, h_en_rev, h_rev_rev⟩

set_option linter.unusedSimpArgs false in
/-- Complete evaluation of `W_{-1}⁻¹` on `{1, e_0, e_1, e_n}` (Section 3, Part (B)). -/
lemma Wm1Inv_bilinear_entries {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 2 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    let hn1 : 1 ≤ n := by omega
    dotProduct (oneVec E n) (WcInvMat p n ζ (-1) *ᵥ oneVec E n) = 1 ∧
    dotProduct (oneVec E n) (WcInvMat p n ζ (-1) *ᵥ Pi.single 0 1) =
      (-1 : E) ^ n * f0Val p n ζ ∧
    dotProduct (oneVec E n) (WcInvMat p n ζ (-1) *ᵥ Pi.single (finOne hn1) 1) =
      -(-1 : E) ^ n * (SigmaM1 p n ζ - 1) * f0Val p n ζ ∧
    dotProduct (oneVec E n) (WcInvMat p n ζ (-1) *ᵥ Pi.single (Fin.last n) 1) =
      f0Val p n ζ ∧
    dotProduct (Pi.single 0 1) (WcInvMat p n ζ (-1) *ᵥ Pi.single 0 1) =
      (1 + (p : E) * (f0Val p n ζ) ^ 2) / (2 * (p : E)) ∧
    dotProduct (Pi.single 0 1) (WcInvMat p n ζ (-1) *ᵥ Pi.single (finOne hn1) 1) =
      (1 - SigmaM1 p n ζ - (SigmaM1 p n ζ - 1) * (p : E) * (f0Val p n ζ) ^ 2) / (2 * (p : E)) ∧
    dotProduct (Pi.single (finOne hn1) 1) (WcInvMat p n ζ (-1) *ᵥ Pi.single (finOne hn1) 1) =
      ((SigmaM1 p n ζ) ^ 2 + (SigmaM1 p n ζ - 1) ^ 2 * (p : E) * (f0Val p n ζ) ^ 2) /
        (2 * (p : E)) ∧
    dotProduct (Pi.single 0 1) (WcInvMat p n ζ (-1) *ᵥ Pi.single (Fin.last n) 1) =
      (-1 : E) ^ n * (gaussTau p ζ + 1 + (p : E) * (f0Val p n ζ) ^ 2) / (2 * (p : E)) ∧
    dotProduct (Pi.single (finOne hn1) 1) (WcInvMat p n ζ (-1) *ᵥ Pi.single (Fin.last n) 1) =
      -(-1 : E) ^ n *
        (SigmaM1 p n ζ * (gaussTau p ζ + 1) - 1 +
          (SigmaM1 p n ζ - 1) * (p : E) * (f0Val p n ζ) ^ 2) / (2 * (p : E)) ∧
    dotProduct (Pi.single (Fin.last n) 1) (WcInvMat p n ζ (-1) *ᵥ Pi.single (Fin.last n) 1) =
      (2 + (-1 : E) ^ n * (p : E) + (chiK E p 2 + 2) * gaussTau p ζ +
        2 * (p : E) * (f0Val p n ζ) ^ 2) / (4 * (p : E)) := by
  intro hn1
  have hp0 : (p : E) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hε2 : (-1 : E) ^ n * (-1 : E) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hε_sq : ((-1 : E) ^ n) ^ 2 = 1 := by rw [sq, hε2]
  have hε_n2 : (-1 : E) ^ (n * 2) = 1 := by rw [pow_mul, hε_sq]
  have hε_2n : (-1 : E) ^ (2 * n) = 1 := by rw [mul_comm, hε_n2]
  have hpow_nm1 : (-1 : E) ^ (n - 1) = -(-1 : E) ^ n := by
    have hn_eq : n = (n - 1) + 1 := by omega
    conv_rhs => rw [hn_eq, pow_succ]
    ring
  have hSig : SigmaM1 p n ζ = (1 + (-1 : E) ^ n * gaussTau p ζ) / 2 := SigmaM1_eq hpn hζ
  rcases SmSum_evaluations hpn hn hζ with ⟨hS1, hS0, hSm1, hS2, hS3, _⟩
  have hf0_def : ((derivative (F_poly p n ζ)).eval 1)⁻¹ = f0Val p n ζ := rfl
  have hf0_eval : (derivative (F_poly p n ζ)).eval 1 = (f0Val p n ζ)⁻¹ := by
    unfold f0Val; rw [inv_inv]
  have hv1_apply : ∀ r : Fin (n + 1),
      (V0InvMat p n ζ *ᵥ Pi.single (finOne hn1) 1) r =
        -(-1 : E) ^ n * (SigmaM1 p n ζ * (xr p n ζ r)⁻¹ - ((xr p n ζ r)⁻¹) ^ 2) /
          (derivative (F_poly p n ζ)).eval (xr p n ζ r) := fun r => by
    have hv := V0InvMat_mulVec_e1 hpn hn hζ r
    change (V0InvMat p n ζ *ᵥ Pi.single (finOne hn1) 1) r = _ at hv
    rw [hv, hpow_nm1]
  have h_one_one : dotProduct (oneVec E n) (WcInvMat p n ζ (-1) *ᵥ oneVec E n) = 1 := by
    rw [dotProduct_one_WcInvMat hpn hζ, V0InvMat_mulVec_one hpn hζ]; simp
  have h_one_e0 : dotProduct (oneVec E n) (WcInvMat p n ζ (-1) *ᵥ Pi.single 0 1) =
      (-1 : E) ^ n * f0Val p n ζ := by
    rw [dotProduct_one_WcInvMat hpn hζ, V0InvMat_mulVec_e0 hpn hn hζ 0,
      xr_zero, inv_one, mul_one, hf0_eval, div_inv_eq_mul]
  have h_one_en : dotProduct (oneVec E n) (WcInvMat p n ζ (-1) *ᵥ Pi.single (Fin.last n) 1) =
      f0Val p n ζ := by
    rw [dotProduct_one_WcInvMat hpn hζ, V0InvMat_mulVec_en, xr_zero, hf0_def]
  have h_one_e1 : dotProduct (oneVec E n) (WcInvMat p n ζ (-1) *ᵥ Pi.single (finOne hn1) 1) =
      -(-1 : E) ^ n * (SigmaM1 p n ζ - 1) * f0Val p n ζ := by
    rw [dotProduct_one_WcInvMat hpn hζ, hv1_apply 0, xr_zero, inv_one, one_pow, mul_one,
      hf0_eval, div_inv_eq_mul]
  have h_e0_e0 : dotProduct (Pi.single 0 1) (WcInvMat p n ζ (-1) *ᵥ Pi.single 0 1) =
      (1 + (p : E) * (f0Val p n ζ) ^ 2) / (2 * (p : E)) := by
    rw [dotProduct_WcInvMat]
    have hsum : (∑ r : Fin (n + 1),
        (xr p n ζ r) ^ (-(-1 : ℤ)) * (V0InvMat p n ζ *ᵥ Pi.single 0 1) r *
          (V0InvMat p n ζ *ᵥ Pi.single 0 1) r) = SmSum p n ζ 1 := by
      unfold SmSum
      refine Finset.sum_congr rfl fun r _ => ?_
      have hxr0 := xr_ne_zero hζ r
      rw [V0InvMat_mulVec_e0 hpn hn hζ r, neg_neg, zpow_one, zpow_neg_one]
      calc
        xr p n ζ r * ((-1 : E) ^ n * (xr p n ζ r)⁻¹ / (derivative (F_poly p n ζ)).eval (xr p n ζ r)) *
            ((-1 : E) ^ n * (xr p n ζ r)⁻¹ / (derivative (F_poly p n ζ)).eval (xr p n ζ r))
            = ((-1 : E) ^ n * (-1 : E) ^ n) * (xr p n ζ r * (xr p n ζ r)⁻¹) *
                ((xr p n ζ r)⁻¹ / ((derivative (F_poly p n ζ)).eval (xr p n ζ r)) ^ 2) := by ring
        _ = (xr p n ζ r)⁻¹ / ((derivative (F_poly p n ζ)).eval (xr p n ζ r)) ^ 2 := by
              rw [hε2, mul_inv_cancel₀ hxr0, one_mul, one_mul]
    rw [hsum, hS1, V0InvMat_mulVec_e0 hpn hn hζ 0, xr_zero, inv_one, mul_one,
      hf0_eval, div_inv_eq_mul]
    field_simp [hp0]
    ring_nf
    simp (config := { failIfUnchanged := false }) only [hε_n2, hε_2n, hε_sq]
    ring
  have h_e0_e1 : dotProduct (Pi.single 0 1) (WcInvMat p n ζ (-1) *ᵥ Pi.single (finOne hn1) 1) =
      (1 - SigmaM1 p n ζ - (SigmaM1 p n ζ - 1) * (p : E) * (f0Val p n ζ) ^ 2) / (2 * (p : E)) := by
    rw [dotProduct_WcInvMat]
    have hsum : (∑ r : Fin (n + 1),
        (xr p n ζ r) ^ (-(-1 : ℤ)) * (V0InvMat p n ζ *ᵥ Pi.single 0 1) r *
          (V0InvMat p n ζ *ᵥ Pi.single (finOne hn1) 1) r) =
        -(SigmaM1 p n ζ * SmSum p n ζ 1 - SmSum p n ζ 2) := by
      have hterm : ∀ r : Fin (n + 1),
          (xr p n ζ r) ^ (-(-1 : ℤ)) * (V0InvMat p n ζ *ᵥ Pi.single 0 1) r *
            (V0InvMat p n ζ *ᵥ Pi.single (finOne hn1) 1) r =
            -(SigmaM1 p n ζ *
                ((xr p n ζ r) ^ (-(1 : ℤ)) /
                  ((derivative (F_poly p n ζ)).eval (xr p n ζ r)) ^ 2) -
              (xr p n ζ r) ^ (-(2 : ℤ)) /
                ((derivative (F_poly p n ζ)).eval (xr p n ζ r)) ^ 2) := by
        intro r
        have hxr0 := xr_ne_zero hζ r
        rw [V0InvMat_mulVec_e0 hpn hn hζ r, hv1_apply r, neg_neg, zpow_one, zpow_neg_one,
          show (-(2 : ℤ)) = -((2 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, ← inv_pow]
        calc
          xr p n ζ r *
              ((-1 : E) ^ n * (xr p n ζ r)⁻¹ / (derivative (F_poly p n ζ)).eval (xr p n ζ r)) *
              (-(-1 : E) ^ n * (SigmaM1 p n ζ * (xr p n ζ r)⁻¹ - (xr p n ζ r)⁻¹ ^ 2) /
                (derivative (F_poly p n ζ)).eval (xr p n ζ r))
              = -((-1 : E) ^ n * (-1 : E) ^ n) * (xr p n ζ r * (xr p n ζ r)⁻¹) *
                  (SigmaM1 p n ζ *
                      ((xr p n ζ r)⁻¹ / ((derivative (F_poly p n ζ)).eval (xr p n ζ r)) ^ 2) -
                    (xr p n ζ r)⁻¹ ^ 2 / ((derivative (F_poly p n ζ)).eval (xr p n ζ r)) ^ 2) := by
                ring
          _ = _ := by rw [hε2, mul_inv_cancel₀ hxr0]; ring
      simp_rw [hterm]
      rw [Finset.sum_neg_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rfl
    rw [hsum, hS1, hS2, V0InvMat_mulVec_e0 hpn hn hζ 0, hv1_apply 0,
      xr_zero, inv_one, one_pow, mul_one, hf0_eval, div_inv_eq_mul]
    field_simp [hp0]
    ring_nf
    simp (config := { failIfUnchanged := false }) only [hε_n2, hε_2n, hε_sq]
    ring
  have h_e1_e1 : dotProduct (Pi.single (finOne hn1) 1)
      (WcInvMat p n ζ (-1) *ᵥ Pi.single (finOne hn1) 1) =
      ((SigmaM1 p n ζ) ^ 2 + (SigmaM1 p n ζ - 1) ^ 2 * (p : E) * (f0Val p n ζ) ^ 2) /
        (2 * (p : E)) := by
    rw [dotProduct_WcInvMat]
    have hsum : (∑ r : Fin (n + 1),
        (xr p n ζ r) ^ (-(-1 : ℤ)) * (V0InvMat p n ζ *ᵥ Pi.single (finOne hn1) 1) r *
          (V0InvMat p n ζ *ᵥ Pi.single (finOne hn1) 1) r) =
        (SigmaM1 p n ζ) ^ 2 * SmSum p n ζ 1 - 2 * SigmaM1 p n ζ * SmSum p n ζ 2 +
          SmSum p n ζ 3 := by
      have hterm : ∀ r : Fin (n + 1),
          (xr p n ζ r) ^ (-(-1 : ℤ)) * (V0InvMat p n ζ *ᵥ Pi.single (finOne hn1) 1) r *
            (V0InvMat p n ζ *ᵥ Pi.single (finOne hn1) 1) r =
            (SigmaM1 p n ζ) ^ 2 * ((xr p n ζ r) ^ (-(1 : ℤ)) /
                ((derivative (F_poly p n ζ)).eval (xr p n ζ r)) ^ 2) -
              2 * SigmaM1 p n ζ * ((xr p n ζ r) ^ (-(2 : ℤ)) /
                ((derivative (F_poly p n ζ)).eval (xr p n ζ r)) ^ 2) +
              (xr p n ζ r) ^ (-(3 : ℤ)) / ((derivative (F_poly p n ζ)).eval (xr p n ζ r)) ^ 2 := by
        intro r
        have hxr0 := xr_ne_zero hζ r
        rw [hv1_apply r, neg_neg, zpow_one, zpow_neg_one,
          show (-(2 : ℤ)) = -((2 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, ← inv_pow,
          show (-(3 : ℤ)) = -((3 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, ← inv_pow]
        calc
          xr p n ζ r *
              (-(-1 : E) ^ n * (SigmaM1 p n ζ * (xr p n ζ r)⁻¹ - (xr p n ζ r)⁻¹ ^ 2) /
                (derivative (F_poly p n ζ)).eval (xr p n ζ r)) *
              (-(-1 : E) ^ n * (SigmaM1 p n ζ * (xr p n ζ r)⁻¹ - (xr p n ζ r)⁻¹ ^ 2) /
                (derivative (F_poly p n ζ)).eval (xr p n ζ r))
              = ((-1 : E) ^ n * (-1 : E) ^ n) * (xr p n ζ r * (xr p n ζ r)⁻¹) *
                  ((SigmaM1 p n ζ) ^ 2 * ((xr p n ζ r)⁻¹ /
                      ((derivative (F_poly p n ζ)).eval (xr p n ζ r)) ^ 2) -
                    2 * SigmaM1 p n ζ * ((xr p n ζ r)⁻¹ ^ 2 /
                      ((derivative (F_poly p n ζ)).eval (xr p n ζ r)) ^ 2) +
                    (xr p n ζ r)⁻¹ ^ 3 / ((derivative (F_poly p n ζ)).eval (xr p n ζ r)) ^ 2) := by
                ring
          _ = _ := by rw [hε2, mul_inv_cancel₀ hxr0]; ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      rfl
    have h2Sig : 1 + (-1 : E) ^ n * gaussTau p ζ = 2 * SigmaM1 p n ζ := by rw [hSig]; ring
    rw [hsum, hS1, hS2, hS3, h2Sig, hv1_apply 0, xr_zero, inv_one, one_pow, mul_one,
      hf0_eval, div_inv_eq_mul]
    field_simp [hp0]
    ring_nf
    simp (config := { failIfUnchanged := false }) only [hε_n2, hε_2n, hε_sq]
    ring
  have h_e0_en : dotProduct (Pi.single 0 1)
      (WcInvMat p n ζ (-1) *ᵥ Pi.single (Fin.last n) 1) =
      (-1 : E) ^ n * (gaussTau p ζ + 1 + (p : E) * (f0Val p n ζ) ^ 2) / (2 * (p : E)) := by
    rw [dotProduct_WcInvMat]
    have hsum : (∑ r : Fin (n + 1),
        (xr p n ζ r) ^ (-(-1 : ℤ)) * (V0InvMat p n ζ *ᵥ Pi.single 0 1) r *
          (V0InvMat p n ζ *ᵥ Pi.single (Fin.last n) 1) r) =
        (-1 : E) ^ n * SmSum p n ζ 0 := by
      unfold SmSum
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hxr0 := xr_ne_zero hζ r
      rw [V0InvMat_mulVec_e0 hpn hn hζ r, V0InvMat_mulVec_en, neg_neg, zpow_one, neg_zero,
        zpow_zero]
      calc
        xr p n ζ r * ((-1 : E) ^ n * (xr p n ζ r)⁻¹ / (derivative (F_poly p n ζ)).eval (xr p n ζ r)) *
            ((derivative (F_poly p n ζ)).eval (xr p n ζ r))⁻¹
            = (-1 : E) ^ n * (xr p n ζ r * (xr p n ζ r)⁻¹) /
                ((derivative (F_poly p n ζ)).eval (xr p n ζ r)) ^ 2 := by ring
        _ = (-1 : E) ^ n * (1 / ((derivative (F_poly p n ζ)).eval (xr p n ζ r)) ^ 2) := by
              rw [mul_inv_cancel₀ hxr0]; ring
    rw [hsum, hS0, V0InvMat_mulVec_e0 hpn hn hζ 0, V0InvMat_mulVec_en,
      xr_zero, inv_one, mul_one, hf0_eval, div_inv_eq_mul, inv_inv]
    field_simp [hp0]
  have h_e1_en : dotProduct (Pi.single (finOne hn1) 1)
      (WcInvMat p n ζ (-1) *ᵥ Pi.single (Fin.last n) 1) =
      -(-1 : E) ^ n *
        (SigmaM1 p n ζ * (gaussTau p ζ + 1) - 1 +
          (SigmaM1 p n ζ - 1) * (p : E) * (f0Val p n ζ) ^ 2) / (2 * (p : E)) := by
    rw [dotProduct_WcInvMat]
    have hsum : (∑ r : Fin (n + 1),
        (xr p n ζ r) ^ (-(-1 : ℤ)) * (V0InvMat p n ζ *ᵥ Pi.single (finOne hn1) 1) r *
          (V0InvMat p n ζ *ᵥ Pi.single (Fin.last n) 1) r) =
        -(-1 : E) ^ n * (SigmaM1 p n ζ * SmSum p n ζ 0 - SmSum p n ζ 1) := by
      have hterm : ∀ r : Fin (n + 1),
          (xr p n ζ r) ^ (-(-1 : ℤ)) * (V0InvMat p n ζ *ᵥ Pi.single (finOne hn1) 1) r *
            (V0InvMat p n ζ *ᵥ Pi.single (Fin.last n) 1) r =
            -(-1 : E) ^ n * (SigmaM1 p n ζ * ((xr p n ζ r) ^ (-(0 : ℤ)) /
                ((derivative (F_poly p n ζ)).eval (xr p n ζ r)) ^ 2) -
              (xr p n ζ r) ^ (-(1 : ℤ)) / ((derivative (F_poly p n ζ)).eval (xr p n ζ r)) ^ 2) := by
        intro r
        have hxr0 := xr_ne_zero hζ r
        rw [hv1_apply r, V0InvMat_mulVec_en, neg_neg, zpow_one, neg_zero, zpow_zero,
          zpow_neg_one]
        calc
          xr p n ζ r * (-(-1 : E) ^ n * (SigmaM1 p n ζ * (xr p n ζ r)⁻¹ - (xr p n ζ r)⁻¹ ^ 2) /
              (derivative (F_poly p n ζ)).eval (xr p n ζ r)) *
              ((derivative (F_poly p n ζ)).eval (xr p n ζ r))⁻¹
              = -(-1 : E) ^ n * (xr p n ζ r * (xr p n ζ r)⁻¹) *
                  (SigmaM1 p n ζ * (1 / ((derivative (F_poly p n ζ)).eval (xr p n ζ r)) ^ 2) -
                    (xr p n ζ r)⁻¹ / ((derivative (F_poly p n ζ)).eval (xr p n ζ r)) ^ 2) := by
                ring
          _ = _ := by rw [mul_inv_cancel₀ hxr0]; ring
      simp_rw [hterm]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rfl
    rw [hsum, hS0, hS1, hv1_apply 0, V0InvMat_mulVec_en,
      xr_zero, inv_one, one_pow, mul_one, hf0_eval, div_inv_eq_mul, inv_inv]
    field_simp [hp0]
    ring
  have h_en_en : dotProduct (Pi.single (Fin.last n) 1)
      (WcInvMat p n ζ (-1) *ᵥ Pi.single (Fin.last n) 1) =
      (2 + (-1 : E) ^ n * (p : E) + (chiK E p 2 + 2) * gaussTau p ζ +
        2 * (p : E) * (f0Val p n ζ) ^ 2) / (4 * (p : E)) := by
    rw [dotProduct_WcInvMat]
    have hsum : (∑ r : Fin (n + 1),
        (xr p n ζ r) ^ (-(-1 : ℤ)) * (V0InvMat p n ζ *ᵥ Pi.single (Fin.last n) 1) r *
          (V0InvMat p n ζ *ᵥ Pi.single (Fin.last n) 1) r) = SmSum p n ζ (-1) := by
      unfold SmSum
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [V0InvMat_mulVec_en]; ring
    rw [hsum, hSm1, V0InvMat_mulVec_en, xr_zero, hf0_def]
    field_simp [hp0]
    ring
  exact ⟨h_one_one, h_one_e0, h_one_e1, h_one_en, h_e0_e0, h_e0_e1, h_e1_e1,
    h_e0_en, h_e1_en, h_en_en⟩

end MatrixCharZeroHelpers

section MasterHankelTheorems

/-- The canonical `p`-th cyclotomic number field `ℚ(ζ_p)` from Mathlib (`CyclotomicField p ℚ`),
equipped automatically with `Field` and `CharZero` instances. -/
abbrev CycloField (p : ℕ) : Type := CyclotomicField p ℚ

/-- Canonical primitive `p`-th root of unity `ζ_p ∈ CyclotomicField p ℚ`. -/
noncomputable def cycloZeta (p : ℕ) [Fact p.Prime] : CycloField p :=
  ((CyclotomicField.isCyclotomicExtension p ℚ).exists_isPrimitiveRoot
    (Set.mem_singleton p) (Fact.out : p.Prime).ne_zero).choose

/-- `cycloZeta p` is a primitive `p`-th root of unity in `CyclotomicField p ℚ`. -/
lemma cycloZeta_isPrimitiveRoot (p : ℕ) [Fact p.Prime] :
    IsPrimitiveRoot (cycloZeta p) p :=
  ((CyclotomicField.isCyclotomicExtension p ℚ).exists_isPrimitiveRoot
    (Set.mem_singleton p) (Fact.out : p.Prime).ne_zero).choose_spec

/-- Cyclotomic Pell / Chapman arithmetic bridge for `H_p` when `p ≡ 1 (mod 4)`
over Mathlib's canonical cyclotomic field `CyclotomicField p ℚ`: packages the Pell pair
`(a_p, b_p)` (`a_p ≠ 0`, `0 < b_p`, `a_p² - p b_p² = -1`), the derivative evaluation
`F'(1) = τ_p (b_p τ_p - a_p)` at `ζ_p = cycloZeta p`, and Chapman's `det H_p = -χ(2) 2^n a_p`.
Unconditionally inhabited for every prime `p = 2n + 1 ≡ 1 (mod 4)` (`n ≥ 2`) in
`UnconditionalBridges.lean`. -/
structure HankelBridgeMod1 (p n : ℕ) [Fact p.Prime] : Type where
  hpn : p = 2 * n + 1
  hn : 2 ≤ n
  hp_mod : p % 4 = 1
  ap : ℚ
  bp : ℚ
  hap : ap ≠ 0
  hbp : 0 < bp
  hpell : ap ^ 2 - (p : ℚ) * bp ^ 2 = -1
  hFp1 : (derivative (F_poly p n (cycloZeta p))).eval 1 =
    gaussTau p (cycloZeta p) *
      ((bp : CycloField p) * gaussTau p (cycloZeta p) - (ap : CycloField p))
  hdetHp : (Hp ℚ p n).det = -chiK ℚ p 2 * (2 : ℚ) ^ n * ap

/-- Classical Dirichlet class-number / Chapman arithmetic input for `H_p` when `p ≡ 3 (mod 4)`
over Mathlib's canonical cyclotomic field `CyclotomicField p ℚ`: packages ONLY the class-number
parity sign `η_p ∈ {±1}`, Dirichlet's derivative evaluation `F'(1) = -η_p τ_p` at
`ζ_p = cycloZeta p`, and Chapman's `det H_p = 2^n`. -/
structure HankelBridgeMod3 (p n : ℕ) [Fact p.Prime] : Type where
  hpn : p = 2 * n + 1
  hn : 2 ≤ n
  hp_mod : p % 4 = 3
  etap : ℚ
  hetap_sq : etap ^ 2 = 1
  hFp1 : (derivative (F_poly p n (cycloZeta p))).eval 1 =
    -(etap : CycloField p) * gaussTau p (cycloZeta p)
  hdetHp : (Hp ℚ p n).det = (2 : ℚ) ^ n

set_option linter.unusedSimpArgs false in
/-- **Theorem 1.6(A) for `p ≡ 1 (mod 4)`**: complete rational boundary inverse of `H_p⁻¹` over `ℚ`. -/
theorem thm_1_6A_mod1 {p n : ℕ} [Fact p.Prime] (B : HankelBridgeMod1 p n) :
    let hn1 : 1 ≤ n := by have := B.hn; omega
    let Hinv := (Hp ℚ p n)⁻¹
    let q := Hinv *ᵥ revUVec ℚ p n
    let θp : ℚ := -B.bp / B.ap
    let s0 : ℚ := -1 / B.ap
    IsUnit (Hp ℚ p n).det ∧
    Hinv *ᵥ uVec ℚ p n = Pi.single 0 1 ∧
    dotProduct (oneVec ℚ n) (Hinv *ᵥ oneVec ℚ n) = (p : ℚ) * θp ∧
    (Hinv *ᵥ oneVec ℚ n) 0 = s0 ∧
    (Hinv *ᵥ oneVec ℚ n) (finOne hn1) = s0 / 2 ∧
    (Hinv *ᵥ oneVec ℚ n) (Fin.last n) = s0 ∧
    Hinv 0 0 = θp ∧
    Hinv 0 (finOne hn1) = θp / 2 + 1 / 2 ∧
    Hinv (finOne hn1) 0 = θp / 2 + 1 / 2 ∧
    Hinv 0 (Fin.last n) = θp ∧
    Hinv (Fin.last n) 0 = θp ∧
    Hinv (finOne hn1) (finOne hn1) = θp / 4 + chiK ℚ p 2 / 4 ∧
    Hinv (finOne hn1) (Fin.last n) = θp / 2 ∧
    Hinv (Fin.last n) (finOne hn1) = θp / 2 ∧
    Hinv (Fin.last n) (Fin.last n) = θp + 1 / 2 ∧
    dotProduct (oneVec ℚ n) q = 1 ∧
    dotProduct (revUVec ℚ p n) q = -(((p : ℚ) - 2) / 2) ∧
    q 0 = 1 ∧
    q (finOne hn1) = -(1 / 2) ∧
    q (Fin.last n) = 1 / 2 := by
  have : CharZero (CycloField p) := inferInstance
  intro hn1 Hinv q θp s0
  have hpn := B.hpn
  have hn := B.hn
  have hp_mod := B.hp_mod
  have hζ : IsPrimitiveRoot (cycloZeta p) p := cycloZeta_isPrimitiveRoot p
  have hp0 : (p : (CycloField p)) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hap0 : (B.ap : (CycloField p)) ≠ 0 := by exact_mod_cast B.hap
  have hn_even : ∃ m : ℕ, n = 2 * m := ⟨n / 2, by omega⟩
  have hε1 : (-1 : (CycloField p)) ^ n = 1 := by
    rcases hn_even with ⟨m, rfl⟩
    rw [pow_mul, neg_one_sq, one_pow]
  have hτ0 : gaussTau p (cycloZeta p) ≠ 0 := gaussTau_ne_zero hpn hζ
  have hτ2 : (gaussTau p (cycloZeta p)) ^ 2 = (p : (CycloField p)) := by
    have h := gaussTau_sq (E := (CycloField p)) hpn hζ
    rw [hε1, one_mul] at h; exact h
  have hτ3 : (gaussTau p (cycloZeta p)) ^ 3 = (p : (CycloField p)) * gaussTau p (cycloZeta p) := by
    rw [show (gaussTau p (cycloZeta p)) ^ 3 = (gaussTau p (cycloZeta p)) ^ 2 * gaussTau p (cycloZeta p) by ring, hτ2]
  have hτ4 : (gaussTau p (cycloZeta p)) ^ 4 = (p : (CycloField p)) ^ 2 := by
    rw [show (gaussTau p (cycloZeta p)) ^ 4 = ((gaussTau p (cycloZeta p)) ^ 2) ^ 2 by ring, hτ2]
  have hτ5 : (gaussTau p (cycloZeta p)) ^ 5 = (p : (CycloField p)) ^ 2 * gaussTau p (cycloZeta p) := by
    rw [show (gaussTau p (cycloZeta p)) ^ 5 = (gaussTau p (cycloZeta p)) ^ 4 * gaussTau p (cycloZeta p) by ring, hτ4]
  have hτ6 : (gaussTau p (cycloZeta p)) ^ 6 = (p : (CycloField p)) ^ 3 := by
    rw [show (gaussTau p (cycloZeta p)) ^ 6 = ((gaussTau p (cycloZeta p)) ^ 2) ^ 3 by ring, hτ2]
  have hτ7 : (gaussTau p (cycloZeta p)) ^ 7 = (p : (CycloField p)) ^ 3 * gaussTau p (cycloZeta p) := by
    rw [show (gaussTau p (cycloZeta p)) ^ 7 = (gaussTau p (cycloZeta p)) ^ 6 * gaussTau p (cycloZeta p) by ring, hτ6]
  have hτ8 : (gaussTau p (cycloZeta p)) ^ 8 = (p : (CycloField p)) ^ 4 := by
    rw [show (gaussTau p (cycloZeta p)) ^ 8 = ((gaussTau p (cycloZeta p)) ^ 4) ^ 2 by ring, hτ4]; ring
  have hτ9 : (gaussTau p (cycloZeta p)) ^ 9 = (p : (CycloField p)) ^ 4 * gaussTau p (cycloZeta p) := by
    rw [show (gaussTau p (cycloZeta p)) ^ 9 = (gaussTau p (cycloZeta p)) ^ 8 * gaussTau p (cycloZeta p) by ring, hτ8]
  have hτ10 : (gaussTau p (cycloZeta p)) ^ 10 = (p : (CycloField p)) ^ 5 := by
    rw [show (gaussTau p (cycloZeta p)) ^ 10 = (gaussTau p (cycloZeta p)) ^ 8 * (gaussTau p (cycloZeta p)) ^ 2 by ring, hτ8, hτ2]; ring
  have hpellE : (B.ap : (CycloField p)) ^ 2 - (p : (CycloField p)) * (B.bp : (CycloField p)) ^ 2 = -1 := by
    exact_mod_cast B.hpell
  have hap2 : (B.ap : (CycloField p)) ^ 2 = (p : (CycloField p)) * (B.bp : (CycloField p)) ^ 2 - 1 := by
    linear_combination hpellE
  have hap3 : (B.ap : (CycloField p)) ^ 3 = ((p : (CycloField p)) * (B.bp : (CycloField p)) ^ 2 - 1) * (B.ap : (CycloField p)) := by
    rw [show (B.ap : (CycloField p)) ^ 3 = (B.ap : (CycloField p)) ^ 2 * (B.ap : (CycloField p)) by ring, hap2]
  have hap4 : (B.ap : (CycloField p)) ^ 4 = ((p : (CycloField p)) * (B.bp : (CycloField p)) ^ 2 - 1) ^ 2 := by
    rw [show (B.ap : (CycloField p)) ^ 4 = ((B.ap : (CycloField p)) ^ 2) ^ 2 by ring, hap2]
  have hap5 : (B.ap : (CycloField p)) ^ 5 = ((p : (CycloField p)) * (B.bp : (CycloField p)) ^ 2 - 1) ^ 2 * (B.ap : (CycloField p)) := by
    rw [show (B.ap : (CycloField p)) ^ 5 = (B.ap : (CycloField p)) ^ 4 * (B.ap : (CycloField p)) by ring, hap4]
  have hap6 : (B.ap : (CycloField p)) ^ 6 = ((p : (CycloField p)) * (B.bp : (CycloField p)) ^ 2 - 1) ^ 3 := by
    rw [show (B.ap : (CycloField p)) ^ 6 = ((B.ap : (CycloField p)) ^ 2) ^ 3 by ring, hap2]
  have hap7 : (B.ap : (CycloField p)) ^ 7 = ((p : (CycloField p)) * (B.bp : (CycloField p)) ^ 2 - 1) ^ 3 * (B.ap : (CycloField p)) := by
    rw [show (B.ap : (CycloField p)) ^ 7 = (B.ap : (CycloField p)) ^ 6 * (B.ap : (CycloField p)) by ring, hap6]
  have hap8 : (B.ap : (CycloField p)) ^ 8 = ((p : (CycloField p)) * (B.bp : (CycloField p)) ^ 2 - 1) ^ 4 := by
    rw [show (B.ap : (CycloField p)) ^ 8 = ((B.ap : (CycloField p)) ^ 4) ^ 2 by ring, hap4]; ring
  have hnorm :
      ((B.bp : (CycloField p)) * gaussTau p (cycloZeta p) - (B.ap : (CycloField p))) *
        ((B.ap : (CycloField p)) + (B.bp : (CycloField p)) * gaussTau p (cycloZeta p)) = 1 := by
    ring_nf; simp (config := { failIfUnchanged := false }) only [hτ2, hap2]
    ring
  have hap_bp_τ_ne0 : (B.ap : (CycloField p)) + (B.bp : (CycloField p)) * gaussTau p (cycloZeta p) ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hnorm; exact zero_ne_one hnorm
  have hf0_eq : f0Val p n (cycloZeta p) =
      ((B.ap : (CycloField p)) + (B.bp : (CycloField p)) * gaussTau p (cycloZeta p)) / gaussTau p (cycloZeta p) := by
    unfold f0Val
    rw [B.hFp1]
    apply inv_eq_of_mul_eq_one_right
    field_simp [hτ0]
    linear_combination hnorm
  have hSig : SigmaM1 p n (cycloZeta p) = (1 + gaussTau p (cycloZeta p)) / 2 := by
    have h := SigmaM1_eq (E := (CycloField p)) hpn hζ
    rw [hε1, one_mul] at h; exact h
  rcases W0Inv_bilinear_entries (E := (CycloField p)) hpn hn hζ with
    ⟨h11, h1_e0, h1_en, h1_e1, he0_e0, he0_en, hen_en, he0_e1, hen_e1, he1_e1,
     h1_rev, he0_rev, he1_rev, hen_rev, hrev_rev⟩
  have hW0_00 : (WcInvMat p n (cycloZeta p) 0) 0 0 =
      (1 + (p : (CycloField p)) * (f0Val p n (cycloZeta p)) ^ 2) / (2 * (p : (CycloField p))) := by
    rw [← single_dotProduct_mulVec_single (WcInvMat p n (cycloZeta p) 0) 0 0]; exact he0_e0
  have hδ0_eq : 1 - (p : (CycloField p)) * (WcInvMat p n (cycloZeta p) 0) 0 0 =
      -(B.ap : (CycloField p)) * ((B.ap : (CycloField p)) + (B.bp : (CycloField p)) * gaussTau p (cycloZeta p)) := by
    rw [hW0_00, hf0_eq]
    field_simp [hp0, hτ0]
    ring_nf; simp (config := { failIfUnchanged := false }) only [hτ4, hτ3, hτ2, hap2]
    ring
  have hδ0_ne : 1 - (p : (CycloField p)) * (WcInvMat p n (cycloZeta p) 0) 0 0 ≠ 0 := by
    rw [hδ0_eq]
    exact mul_ne_zero (neg_ne_zero.mpr hap0) hap_bp_τ_ne0
  have hδ0_div : (p : (CycloField p)) / (1 - (p : (CycloField p)) * (WcInvMat p n (cycloZeta p) 0) 0 0) =
      (p : (CycloField p)) * ((B.ap : (CycloField p)) - (B.bp : (CycloField p)) * gaussTau p (cycloZeta p)) / (B.ap : (CycloField p)) := by
    have hden : -(B.ap : (CycloField p)) * ((B.ap : (CycloField p)) + (B.bp : (CycloField p)) * gaussTau p (cycloZeta p)) ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr hap0) hap_bp_τ_ne0
    rw [hδ0_eq]
    field_simp [hden, hap0]
    ring_nf; simp (config := { failIfUnchanged := false }) only [hτ4, hτ3, hτ2, hap4, hap3, hap2]
    ring
  rcases sherman_morrison_e0 (WcMat p n (cycloZeta p) 0) (WcInvMat p n (cycloZeta p) 0) (Hp (CycloField p) p n)
    (gaussTau p (cycloZeta p)) (p : (CycloField p)) hτ0 (WcInvMat_mul_WcMat hpn hζ 0)
    (WcInvMat_transpose p n (cycloZeta p) 0) (Hp_vandermonde_decomp hpn hζ) hδ0_ne with
    ⟨hSM_inv, _, hSM_dot⟩
  have hmap_inv :
      smInvMat (WcInvMat p n (cycloZeta p) 0) (gaussTau p (cycloZeta p)) (p : (CycloField p)) *
        (Hp ℚ p n).map (Rat.castHom (CycloField p)) = 1 := by
    rw [map_Hp_rat]; exact hSM_inv
  rcases rat_matrix_inv_transfer (Hp ℚ p n)
    (smInvMat (WcInvMat p n (cycloZeta p) 0) (gaussTau p (cycloZeta p)) (p : (CycloField p))) hmap_inv with
    ⟨hHp_unit, hHinv_map⟩
  have hHinv_symm : (Hp ℚ p n)⁻¹ᵀ = (Hp ℚ p n)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Hp_transpose]
  have he0_1 : dotProduct (Pi.single 0 (1 : (CycloField p))) (WcInvMat p n (cycloZeta p) 0 *ᵥ oneVec (CycloField p) n) =
      f0Val p n (cycloZeta p) := by
    rw [dotProduct_WcInvMat_symm, h1_e0, hε1, one_mul]
  have hchi2_cast : ((chiK ℚ p 2 : ℚ) : (CycloField p)) = chiK (CycloField p) p 2 := by simp [chiK]
  have c_u : Hinv *ᵥ uVec ℚ p n = Pi.single 0 1 := Hp_inv_mulVec_u p n hHp_unit
  have c_11 : dotProduct (oneVec ℚ n) (Hinv *ᵥ oneVec ℚ n) = (p : ℚ) * θp := by
    refine rat_inv_dot_eq_of_transfer hHinv_map _ _ ?_
    rw [cast_oneVec_rat, hSM_dot, hδ0_div, h11, h1_e0, he0_1, hε1, one_mul, hf0_eq]
    change _ = (((p : ℚ) * (-B.bp / B.ap) : ℚ) : (CycloField p))
    push_cast
    field_simp [hτ0, hap0]
    ring_nf
    simp (config := { failIfUnchanged := false }) only [hτ10, hτ9, hτ8, hτ7, hτ6, hτ5, hτ4, hτ3, hτ2, hap8, hap7, hap6, hap5, hap4, hap3, hap2]
    ring
  have c_1_e0 : (Hinv *ᵥ oneVec ℚ n) 0 = s0 := by
    refine rat_inv_mulVec_apply_of_transfer hHinv_map 0 _ ?_
    rw [cast_oneVec_rat, hSM_dot, hδ0_div, he0_1, he0_e0, hf0_eq]
    change _ = ((-1 / B.ap : ℚ) : (CycloField p))
    push_cast
    field_simp [hp0, hτ0, hap0]
    ring_nf
    simp (config := { failIfUnchanged := false }) only [hτ10, hτ9, hτ8, hτ7, hτ6, hτ5, hτ4, hτ3, hτ2, hap8, hap7, hap6, hap5, hap4, hap3, hap2]
    ring
  have c_1_e1 : (Hinv *ᵥ oneVec ℚ n) (finOne hn1) = s0 / 2 := by
    refine rat_inv_mulVec_apply_of_transfer hHinv_map (finOne hn1) _ ?_
    rw [cast_oneVec_rat, hSM_dot, hδ0_div,
      dotProduct_WcInvMat_symm p n (cycloZeta p) 0 (Pi.single (finOne hn1) 1) (oneVec (CycloField p) n),
      h1_e1,
      dotProduct_WcInvMat_symm p n (cycloZeta p) 0 (Pi.single (finOne hn1) 1) (Pi.single 0 1),
      he0_e1, he0_1, hε1, hSig, hf0_eq]
    change _ = (((-1 / B.ap) / 2 : ℚ) : (CycloField p))
    push_cast
    field_simp [hp0, hτ0, hap0]
    ring_nf
    simp (config := { failIfUnchanged := false }) only [hτ10, hτ9, hτ8, hτ7, hτ6, hτ5, hτ4, hτ3, hτ2, hap8, hap7, hap6, hap5, hap4, hap3, hap2]
    ring
  have c_1_en : (Hinv *ᵥ oneVec ℚ n) (Fin.last n) = s0 := by
    refine rat_inv_mulVec_apply_of_transfer hHinv_map (Fin.last n) _ ?_
    rw [cast_oneVec_rat, hSM_dot, hδ0_div,
      dotProduct_WcInvMat_symm p n (cycloZeta p) 0 (Pi.single (Fin.last n) 1) (oneVec (CycloField p) n),
      h1_en,
      dotProduct_WcInvMat_symm p n (cycloZeta p) 0 (Pi.single (Fin.last n) 1) (Pi.single 0 1),
      he0_en, he0_1, hε1, hf0_eq]
    change _ = ((-1 / B.ap : ℚ) : (CycloField p))
    push_cast
    field_simp [hp0, hτ0, hap0]
    ring_nf
    simp (config := { failIfUnchanged := false }) only [hτ10, hτ9, hτ8, hτ7, hτ6, hτ5, hτ4, hτ3, hτ2, hap8, hap7, hap6, hap5, hap4, hap3, hap2]
    ring
  have c_e0_e0 : Hinv 0 0 = θp := by
    refine rat_inv_entry_eq_of_transfer hHinv_map 0 0 ?_
    rw [hSM_dot, hδ0_div, he0_e0, hf0_eq]
    change _ = ((-B.bp / B.ap : ℚ) : (CycloField p))
    push_cast
    field_simp [hp0, hτ0, hap0]
    ring_nf
    simp (config := { failIfUnchanged := false }) only [hτ10, hτ9, hτ8, hτ7, hτ6, hτ5, hτ4, hτ3, hτ2, hap8, hap7, hap6, hap5, hap4, hap3, hap2]
    ring
  have c_e0_e1 : Hinv 0 (finOne hn1) = θp / 2 + 1 / 2 := by
    refine rat_inv_entry_eq_of_transfer hHinv_map 0 (finOne hn1) ?_
    rw [hSM_dot, hδ0_div, he0_e1, he0_e0, hSig, hf0_eq]
    change _ = (((-B.bp / B.ap) / 2 + 1 / 2 : ℚ) : (CycloField p))
    push_cast
    field_simp [hp0, hτ0, hap0]
    ring_nf
    simp (config := { failIfUnchanged := false }) only [hτ10, hτ9, hτ8, hτ7, hτ6, hτ5, hτ4, hτ3, hτ2, hap8, hap7, hap6, hap5, hap4, hap3, hap2]
    ring
  have c_e1_e0 : Hinv (finOne hn1) 0 = θp / 2 + 1 / 2 := by
    have ht : (Hp ℚ p n)⁻¹ (finOne hn1) 0 = (Hp ℚ p n)⁻¹ᵀ (finOne hn1) 0 := by rw [hHinv_symm]
    exact ht.trans c_e0_e1
  have c_e0_en : Hinv 0 (Fin.last n) = θp := by
    refine rat_inv_entry_eq_of_transfer hHinv_map 0 (Fin.last n) ?_
    rw [hSM_dot, hδ0_div, he0_en, he0_e0, hε1, hf0_eq]
    change _ = ((-B.bp / B.ap : ℚ) : (CycloField p))
    push_cast
    field_simp [hp0, hτ0, hap0]
    ring_nf
    simp (config := { failIfUnchanged := false }) only [hτ10, hτ9, hτ8, hτ7, hτ6, hτ5, hτ4, hτ3, hτ2, hap8, hap7, hap6, hap5, hap4, hap3, hap2]
    ring
  have c_en_e0 : Hinv (Fin.last n) 0 = θp := by
    have ht : (Hp ℚ p n)⁻¹ (Fin.last n) 0 = (Hp ℚ p n)⁻¹ᵀ (Fin.last n) 0 := by rw [hHinv_symm]
    exact ht.trans c_e0_en
  have c_e1_e1 : Hinv (finOne hn1) (finOne hn1) = θp / 4 + chiK ℚ p 2 / 4 := by
    refine rat_inv_entry_eq_of_transfer hHinv_map (finOne hn1) (finOne hn1) ?_
    rw [hSM_dot, hδ0_div, he1_e1,
      dotProduct_WcInvMat_symm p n (cycloZeta p) 0 (Pi.single (finOne hn1) 1) (Pi.single 0 1),
      he0_e1, hε1, hSig, hf0_eq]
    change _ = (((-B.bp / B.ap) / 4 + chiK ℚ p 2 / 4 : ℚ) : (CycloField p))
    push_cast; rw [hchi2_cast]
    field_simp [hp0, hτ0, hap0]
    ring_nf
    simp (config := { failIfUnchanged := false }) only [hτ10, hτ9, hτ8, hτ7, hτ6, hτ5, hτ4, hτ3, hτ2, hap8, hap7, hap6, hap5, hap4, hap3, hap2]
    ring
  have c_en_e1 : Hinv (Fin.last n) (finOne hn1) = θp / 2 := by
    refine rat_inv_entry_eq_of_transfer hHinv_map (Fin.last n) (finOne hn1) ?_
    rw [hSM_dot, hδ0_div, hen_e1,
      dotProduct_WcInvMat_symm p n (cycloZeta p) 0 (Pi.single (Fin.last n) 1) (Pi.single 0 1),
      he0_en, he0_e1, hε1, hSig, hf0_eq]
    change _ = (((-B.bp / B.ap) / 2 : ℚ) : (CycloField p))
    push_cast
    field_simp [hp0, hτ0, hap0]
    ring_nf
    simp (config := { failIfUnchanged := false }) only [hτ10, hτ9, hτ8, hτ7, hτ6, hτ5, hτ4, hτ3, hτ2, hap8, hap7, hap6, hap5, hap4, hap3, hap2]
    ring
  have c_e1_en : Hinv (finOne hn1) (Fin.last n) = θp / 2 := by
    have ht : (Hp ℚ p n)⁻¹ (finOne hn1) (Fin.last n) =
        (Hp ℚ p n)⁻¹ᵀ (finOne hn1) (Fin.last n) := by rw [hHinv_symm]
    exact ht.trans c_en_e1
  have c_en_en : Hinv (Fin.last n) (Fin.last n) = θp + 1 / 2 := by
    refine rat_inv_entry_eq_of_transfer hHinv_map (Fin.last n) (Fin.last n) ?_
    rw [hSM_dot, hδ0_div, hen_en,
      dotProduct_WcInvMat_symm p n (cycloZeta p) 0 (Pi.single (Fin.last n) 1) (Pi.single 0 1),
      he0_en, hε1, hf0_eq]
    change _ = ((-B.bp / B.ap + 1 / 2 : ℚ) : (CycloField p))
    push_cast
    field_simp [hp0, hτ0, hap0]
    ring_nf
    simp (config := { failIfUnchanged := false }) only [hτ10, hτ9, hτ8, hτ7, hτ6, hτ5, hτ4, hτ3, hτ2, hap8, hap7, hap6, hap5, hap4, hap3, hap2]
    ring
  have c_1_q : dotProduct (oneVec ℚ n) q = 1 := by
    refine rat_inv_dot_eq_of_transfer hHinv_map _ _ ?_
    rw [cast_oneVec_rat, cast_revUVec_rat, hSM_dot, hδ0_div, h1_rev, h1_e0, he0_rev, hε1, hf0_eq]
    push_cast
    field_simp [hp0, hτ0, hap0]
    ring_nf
    simp (config := { failIfUnchanged := false }) only [hτ10, hτ9, hτ8, hτ7, hτ6, hτ5, hτ4, hτ3, hτ2, hap8, hap7, hap6, hap5, hap4, hap3, hap2]
    ring
  have c_rev_q : dotProduct (revUVec ℚ p n) q = -(((p : ℚ) - 2) / 2) := by
    refine rat_inv_dot_eq_of_transfer hHinv_map _ _ ?_
    rw [cast_revUVec_rat, hSM_dot, hδ0_div, hrev_rev,
      dotProduct_WcInvMat_symm p n (cycloZeta p) 0 (revUVec (CycloField p) p n) (Pi.single 0 1), he0_rev, hf0_eq]
    push_cast
    field_simp [hp0, hτ0, hap0]
    ring_nf
    simp (config := { failIfUnchanged := false }) only [hτ10, hτ9, hτ8, hτ7, hτ6, hτ5, hτ4, hτ3, hτ2, hap8, hap7, hap6, hap5, hap4, hap3, hap2]
    ring
  have c_q0 : q 0 = 1 := by
    refine rat_inv_mulVec_apply_of_transfer hHinv_map 0 _ ?_
    rw [cast_revUVec_rat, hSM_dot, hδ0_div, he0_rev, he0_e0, hf0_eq]
    push_cast
    field_simp [hp0, hτ0, hap0]
    ring_nf
    simp (config := { failIfUnchanged := false }) only [hτ10, hτ9, hτ8, hτ7, hτ6, hτ5, hτ4, hτ3, hτ2, hap8, hap7, hap6, hap5, hap4, hap3, hap2]
    ring
  have c_q1 : q (finOne hn1) = -(1 / 2) := by
    refine rat_inv_mulVec_apply_of_transfer hHinv_map (finOne hn1) _ ?_
    rw [cast_revUVec_rat, hSM_dot, hδ0_div, he1_rev,
      dotProduct_WcInvMat_symm p n (cycloZeta p) 0 (Pi.single (finOne hn1) 1) (Pi.single 0 1),
      he0_e1, he0_rev, hSig, hf0_eq]
    push_cast
    field_simp [hp0, hτ0, hap0]
    ring_nf
    simp (config := { failIfUnchanged := false }) only [hτ10, hτ9, hτ8, hτ7, hτ6, hτ5, hτ4, hτ3, hτ2, hap8, hap7, hap6, hap5, hap4, hap3, hap2]
    ring
  have c_qn : q (Fin.last n) = 1 / 2 := by
    refine rat_inv_mulVec_apply_of_transfer hHinv_map (Fin.last n) _ ?_
    rw [cast_revUVec_rat, hSM_dot, hδ0_div, hen_rev,
      dotProduct_WcInvMat_symm p n (cycloZeta p) 0 (Pi.single (Fin.last n) 1) (Pi.single 0 1),
      he0_en, he0_rev, hε1, hf0_eq]
    push_cast
    field_simp [hp0, hτ0, hap0]
    ring_nf
    simp (config := { failIfUnchanged := false }) only [hτ10, hτ9, hτ8, hτ7, hτ6, hτ5, hτ4, hτ3, hτ2, hap8, hap7, hap6, hap5, hap4, hap3, hap2]
    ring
  exact ⟨hHp_unit, c_u, c_11, c_1_e0, c_1_e1, c_1_en, c_e0_e0, c_e0_e1, c_e1_e0,
    c_e0_en, c_en_e0, c_e1_e1, c_e1_en, c_en_e1, c_en_en,
    c_1_q, c_rev_q, c_q0, c_q1, c_qn⟩

set_option linter.unusedSimpArgs false in
/-- **Theorem 1.6(B) for `p ≡ 1 (mod 4)`**: determinant and boundary inverse of `H_p^{(-1)}` over `ℚ`. -/
theorem thm_1_6B_mod1 {p n : ℕ} [Fact p.Prime] (B : HankelBridgeMod1 p n) :
    let hn1 : 1 ≤ n := by have := B.hn; omega
    let Hm1_inv := (HpM1 ℚ p n)⁻¹
    let Dp : ℚ := (p : ℚ) * B.bp - 2 * B.ap
    0 < Dp ∧
    IsUnit (HpM1 ℚ p n).det ∧
    (HpM1 ℚ p n).det = chiK ℚ p 2 * (2 : ℚ) ^ (n - 1) * Dp ∧
    Hm1_inv *ᵥ uVec ℚ p n = Pi.single (finOne hn1) 1 ∧
    dotProduct (oneVec ℚ n) (Hm1_inv *ᵥ oneVec ℚ n) = (p : ℚ) * (2 * B.bp - B.ap) / Dp ∧
    (Hm1_inv *ᵥ oneVec ℚ n) (Fin.last n) = -(((p : ℚ) - 4) / (2 * Dp)) ∧
    Hm1_inv (Fin.last n) (Fin.last n) =
      (((p : ℚ) - 4 - 2 * chiK ℚ p 2) * B.ap - ((2 - chiK ℚ p 2) * (p : ℚ) - 8) * B.bp) /
        (4 * Dp) := by
  have : CharZero (CycloField p) := inferInstance
  intro hn1 Hm1_inv Dp
  have hpn := B.hpn
  have hn := B.hn
  have hp_mod := B.hp_mod
  have hζ : IsPrimitiveRoot (cycloZeta p) p := cycloZeta_isPrimitiveRoot p
  have hp5_rat : (5 : ℚ) ≤ (p : ℚ) := by
    have : 5 ≤ p := by omega
    exact_mod_cast this
  have hDp_pos : 0 < Dp := Dp_pos hp5_rat B.hbp B.hpell
  have hDpE_ne : (Dp : (CycloField p)) ≠ 0 := by exact_mod_cast (ne_of_gt hDp_pos)
  have hDpE_eq : (Dp : (CycloField p)) = (p : (CycloField p)) * (B.bp : (CycloField p)) - 2 * (B.ap : (CycloField p)) := by
    change (((p : ℚ) * B.bp - 2 * B.ap : ℚ) : (CycloField p)) = _
    push_cast; ring
  have hp0 : (p : (CycloField p)) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hap0 : (B.ap : (CycloField p)) ≠ 0 := by exact_mod_cast B.hap
  have hn_even : ∃ m : ℕ, n = 2 * m := ⟨n / 2, by omega⟩
  have hε1 : (-1 : (CycloField p)) ^ n = 1 := by
    rcases hn_even with ⟨m, rfl⟩
    rw [pow_mul, neg_one_sq, one_pow]
  have hτ0 : gaussTau p (cycloZeta p) ≠ 0 := gaussTau_ne_zero hpn hζ
  have hτ2 : (gaussTau p (cycloZeta p)) ^ 2 = (p : (CycloField p)) := by
    have h := gaussTau_sq (E := (CycloField p)) hpn hζ
    rw [hε1, one_mul] at h; exact h
  have hτ3 : (gaussTau p (cycloZeta p)) ^ 3 = (p : (CycloField p)) * gaussTau p (cycloZeta p) := by
    rw [show (gaussTau p (cycloZeta p)) ^ 3 = (gaussTau p (cycloZeta p)) ^ 2 * gaussTau p (cycloZeta p) by ring, hτ2]
  have hτ4 : (gaussTau p (cycloZeta p)) ^ 4 = (p : (CycloField p)) ^ 2 := by
    rw [show (gaussTau p (cycloZeta p)) ^ 4 = ((gaussTau p (cycloZeta p)) ^ 2) ^ 2 by ring, hτ2]
  have hτ5 : (gaussTau p (cycloZeta p)) ^ 5 = (p : (CycloField p)) ^ 2 * gaussTau p (cycloZeta p) := by
    rw [show (gaussTau p (cycloZeta p)) ^ 5 = (gaussTau p (cycloZeta p)) ^ 4 * gaussTau p (cycloZeta p) by ring, hτ4]
  have hτ6 : (gaussTau p (cycloZeta p)) ^ 6 = (p : (CycloField p)) ^ 3 := by
    rw [show (gaussTau p (cycloZeta p)) ^ 6 = ((gaussTau p (cycloZeta p)) ^ 2) ^ 3 by ring, hτ2]
  have hτ7 : (gaussTau p (cycloZeta p)) ^ 7 = (p : (CycloField p)) ^ 3 * gaussTau p (cycloZeta p) := by
    rw [show (gaussTau p (cycloZeta p)) ^ 7 = (gaussTau p (cycloZeta p)) ^ 6 * gaussTau p (cycloZeta p) by ring, hτ6]
  have hτ8 : (gaussTau p (cycloZeta p)) ^ 8 = (p : (CycloField p)) ^ 4 := by
    rw [show (gaussTau p (cycloZeta p)) ^ 8 = ((gaussTau p (cycloZeta p)) ^ 4) ^ 2 by ring, hτ4]; ring
  have hτ9 : (gaussTau p (cycloZeta p)) ^ 9 = (p : (CycloField p)) ^ 4 * gaussTau p (cycloZeta p) := by
    rw [show (gaussTau p (cycloZeta p)) ^ 9 = (gaussTau p (cycloZeta p)) ^ 8 * gaussTau p (cycloZeta p) by ring, hτ8]
  have hτ10 : (gaussTau p (cycloZeta p)) ^ 10 = (p : (CycloField p)) ^ 5 := by
    rw [show (gaussTau p (cycloZeta p)) ^ 10 = (gaussTau p (cycloZeta p)) ^ 8 * (gaussTau p (cycloZeta p)) ^ 2 by ring, hτ8, hτ2]; ring
  have hτ11 : (gaussTau p (cycloZeta p)) ^ 11 = (p : (CycloField p)) ^ 5 * gaussTau p (cycloZeta p) := by
    rw [show (gaussTau p (cycloZeta p)) ^ 11 = (gaussTau p (cycloZeta p)) ^ 10 * gaussTau p (cycloZeta p) by ring, hτ10]
  have hτ12 : (gaussTau p (cycloZeta p)) ^ 12 = (p : (CycloField p)) ^ 6 := by
    rw [show (gaussTau p (cycloZeta p)) ^ 12 = ((gaussTau p (cycloZeta p)) ^ 6) ^ 2 by ring, hτ6]; ring
  have hpellE : (B.ap : (CycloField p)) ^ 2 - (p : (CycloField p)) * (B.bp : (CycloField p)) ^ 2 = -1 := by
    exact_mod_cast B.hpell
  have hap2 : (B.ap : (CycloField p)) ^ 2 = (p : (CycloField p)) * (B.bp : (CycloField p)) ^ 2 - 1 := by
    linear_combination hpellE
  have hap3 : (B.ap : (CycloField p)) ^ 3 = ((p : (CycloField p)) * (B.bp : (CycloField p)) ^ 2 - 1) * (B.ap : (CycloField p)) := by
    rw [show (B.ap : (CycloField p)) ^ 3 = (B.ap : (CycloField p)) ^ 2 * (B.ap : (CycloField p)) by ring, hap2]
  have hap4 : (B.ap : (CycloField p)) ^ 4 = ((p : (CycloField p)) * (B.bp : (CycloField p)) ^ 2 - 1) ^ 2 := by
    rw [show (B.ap : (CycloField p)) ^ 4 = ((B.ap : (CycloField p)) ^ 2) ^ 2 by ring, hap2]
  have hap5 : (B.ap : (CycloField p)) ^ 5 = ((p : (CycloField p)) * (B.bp : (CycloField p)) ^ 2 - 1) ^ 2 * (B.ap : (CycloField p)) := by
    rw [show (B.ap : (CycloField p)) ^ 5 = (B.ap : (CycloField p)) ^ 4 * (B.ap : (CycloField p)) by ring, hap4]
  have hap6 : (B.ap : (CycloField p)) ^ 6 = ((p : (CycloField p)) * (B.bp : (CycloField p)) ^ 2 - 1) ^ 3 := by
    rw [show (B.ap : (CycloField p)) ^ 6 = ((B.ap : (CycloField p)) ^ 2) ^ 3 by ring, hap2]
  have hap7 : (B.ap : (CycloField p)) ^ 7 = ((p : (CycloField p)) * (B.bp : (CycloField p)) ^ 2 - 1) ^ 3 * (B.ap : (CycloField p)) := by
    rw [show (B.ap : (CycloField p)) ^ 7 = (B.ap : (CycloField p)) ^ 6 * (B.ap : (CycloField p)) by ring, hap6]
  have hap8 : (B.ap : (CycloField p)) ^ 8 = ((p : (CycloField p)) * (B.bp : (CycloField p)) ^ 2 - 1) ^ 4 := by
    rw [show (B.ap : (CycloField p)) ^ 8 = ((B.ap : (CycloField p)) ^ 4) ^ 2 by ring, hap4]; ring
  have hnorm :
      ((B.bp : (CycloField p)) * gaussTau p (cycloZeta p) - (B.ap : (CycloField p))) *
        ((B.ap : (CycloField p)) + (B.bp : (CycloField p)) * gaussTau p (cycloZeta p)) = 1 := by
    ring_nf; simp (config := { failIfUnchanged := false }) only [hτ2, hap2]
    ring
  have hap_bp_τ_ne0 : (B.ap : (CycloField p)) + (B.bp : (CycloField p)) * gaussTau p (cycloZeta p) ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hnorm; exact zero_ne_one hnorm
  have hf0_eq : f0Val p n (cycloZeta p) =
      ((B.ap : (CycloField p)) + (B.bp : (CycloField p)) * gaussTau p (cycloZeta p)) / gaussTau p (cycloZeta p) := by
    unfold f0Val; rw [B.hFp1]
    apply inv_eq_of_mul_eq_one_right
    field_simp [hτ0]
    linear_combination hnorm
  have hSig : SigmaM1 p n (cycloZeta p) = (1 + gaussTau p (cycloZeta p)) / 2 := by
    have h := SigmaM1_eq (E := (CycloField p)) hpn hζ
    rw [hε1, one_mul] at h; exact h
  rcases Wm1Inv_bilinear_entries (E := (CycloField p)) hpn hn hζ with
    ⟨h11, h1_e0, h1_e1, h1_en, he0_e0, he0_e1, he1_e1, he0_en, he1_en, hen_en⟩
  have hWm1_00 : (WcInvMat p n (cycloZeta p) (-1)) 0 0 =
      (1 + (p : (CycloField p)) * (f0Val p n (cycloZeta p)) ^ 2) / (2 * (p : (CycloField p))) := by
    rw [← single_dotProduct_mulVec_single (WcInvMat p n (cycloZeta p) (-1)) 0 0]; exact he0_e0
  have hWm1_01 : (WcInvMat p n (cycloZeta p) (-1)) 0 (finOne hn1) =
      (1 - SigmaM1 p n (cycloZeta p) - (SigmaM1 p n (cycloZeta p) - 1) * (p : (CycloField p)) * (f0Val p n (cycloZeta p)) ^ 2) /
        (2 * (p : (CycloField p))) := by
    rw [← single_dotProduct_mulVec_single (WcInvMat p n (cycloZeta p) (-1)) 0 (finOne hn1)]; exact he0_e1
  have hWm1_11 : (WcInvMat p n (cycloZeta p) (-1)) (finOne hn1) (finOne hn1) =
      ((SigmaM1 p n (cycloZeta p)) ^ 2 +
        (SigmaM1 p n (cycloZeta p) - 1) ^ 2 * (p : (CycloField p)) * (f0Val p n (cycloZeta p)) ^ 2) / (2 * (p : (CycloField p))) := by
    rw [← single_dotProduct_mulVec_single (WcInvMat p n (cycloZeta p) (-1)) (finOne hn1) (finOne hn1)]
    exact he1_e1
  have hΔ_eq :
      (1 - (p : (CycloField p)) * (WcInvMat p n (cycloZeta p) (-1)) 0 (finOne hn1)) ^ 2 -
        (p : (CycloField p)) ^ 2 * (WcInvMat p n (cycloZeta p) (-1)) 0 0 *
          (WcInvMat p n (cycloZeta p) (-1)) (finOne hn1) (finOne hn1) =
      (Dp : (CycloField p)) * ((B.ap : (CycloField p)) + (B.bp : (CycloField p)) * gaussTau p (cycloZeta p)) / 2 := by
    rw [hWm1_01, hWm1_00, hWm1_11, hSig, hf0_eq, hDpE_eq]
    field_simp [hp0, hτ0]
    ring_nf
    simp (config := { failIfUnchanged := false }) only [hτ12, hτ11, hτ10, hτ9, hτ8, hτ7, hτ6, hτ5, hτ4, hτ3, hτ2, hap8, hap7, hap6, hap5, hap4, hap3, hap2]
    ring
  have hΔ_ne :
      (1 - (p : (CycloField p)) * (WcInvMat p n (cycloZeta p) (-1)) 0 (finOne hn1)) ^ 2 -
        (p : (CycloField p)) ^ 2 * (WcInvMat p n (cycloZeta p) (-1)) 0 0 *
          (WcInvMat p n (cycloZeta p) (-1)) (finOne hn1) (finOne hn1) ≠ 0 := by
    rw [hΔ_eq]
    exact div_ne_zero (mul_ne_zero hDpE_ne hap_bp_τ_ne0) two_ne_zero
  have hΔ_div :
      (p : (CycloField p)) / ((1 - (p : (CycloField p)) * (WcInvMat p n (cycloZeta p) (-1)) 0 (finOne hn1)) ^ 2 -
        (p : (CycloField p)) ^ 2 * (WcInvMat p n (cycloZeta p) (-1)) 0 0 *
          (WcInvMat p n (cycloZeta p) (-1)) (finOne hn1) (finOne hn1)) =
      2 * (p : (CycloField p)) * ((B.bp : (CycloField p)) * gaussTau p (cycloZeta p) - (B.ap : (CycloField p))) / (Dp : (CycloField p)) := by
    have hden : (Dp : (CycloField p)) * ((B.ap : (CycloField p)) + (B.bp : (CycloField p)) * gaussTau p (cycloZeta p)) / 2 ≠ 0 :=
      div_ne_zero (mul_ne_zero hDpE_ne hap_bp_τ_ne0) two_ne_zero
    rw [hΔ_eq]
    field_simp [hden, hDpE_ne]
    ring_nf; simp (config := { failIfUnchanged := false }) only [hτ4, hτ3, hτ2, hap4, hap3, hap2]
    ring
  rcases woodbury_e0_e1 hn1 (WcMat p n (cycloZeta p) (-1)) (WcInvMat p n (cycloZeta p) (-1)) (HpM1 (CycloField p) p n)
    (gaussTau p (cycloZeta p)) (p : (CycloField p)) hτ0 (WcInvMat_mul_WcMat hpn hζ (-1))
    (WcInvMat_transpose p n (cycloZeta p) (-1)) (HpM1_vandermonde_decomp hpn hn1 hζ) hΔ_ne with
    ⟨hWB_inv, hWB_det, hWB_dot⟩
  have hmap_inv :
      wbInvMat hn1 (WcInvMat p n (cycloZeta p) (-1)) (gaussTau p (cycloZeta p)) (p : (CycloField p)) *
        (HpM1 ℚ p n).map (Rat.castHom (CycloField p)) = 1 := by
    rw [map_HpM1_rat]; exact hWB_inv
  rcases rat_matrix_inv_transfer (HpM1 ℚ p n)
    (wbInvMat hn1 (WcInvMat p n (cycloZeta p) (-1)) (gaussTau p (cycloZeta p)) (p : (CycloField p))) hmap_inv with
    ⟨hHm1_unit, hHm1_map⟩
  have hdet_Hm1 : (HpM1 ℚ p n).det = chiK ℚ p 2 * (2 : ℚ) ^ (n - 1) * Dp := by
    rcases W0Inv_bilinear_entries (E := (CycloField p)) hpn hn hζ with
      ⟨_, _, _, _, hW0_e0e0, _, _, _, _, _, _, _, _, _, _⟩
    have hW0_00 : (WcInvMat p n (cycloZeta p) 0) 0 0 =
        (1 + (p : (CycloField p)) * (f0Val p n (cycloZeta p)) ^ 2) / (2 * (p : (CycloField p))) := by
      rw [← single_dotProduct_mulVec_single (WcInvMat p n (cycloZeta p) 0) 0 0]; exact hW0_e0e0
    have hδ0_eq : 1 - (p : (CycloField p)) * (WcInvMat p n (cycloZeta p) 0) 0 0 =
        -(B.ap : (CycloField p)) * ((B.ap : (CycloField p)) + (B.bp : (CycloField p)) * gaussTau p (cycloZeta p)) := by
      rw [hW0_00, hf0_eq]; field_simp [hp0, hτ0]
      ring_nf; simp (config := { failIfUnchanged := false }) only [hτ4, hτ3, hτ2, hap2]
      ring
    have hδ0_ne : 1 - (p : (CycloField p)) * (WcInvMat p n (cycloZeta p) 0) 0 0 ≠ 0 := by
      rw [hδ0_eq]; exact mul_ne_zero (neg_ne_zero.mpr hap0) hap_bp_τ_ne0
    rcases sherman_morrison_e0 (WcMat p n (cycloZeta p) 0) (WcInvMat p n (cycloZeta p) 0) (Hp (CycloField p) p n)
      (gaussTau p (cycloZeta p)) (p : (CycloField p)) hτ0 (WcInvMat_mul_WcMat hpn hζ 0)
      (WcInvMat_transpose p n (cycloZeta p) 0) (Hp_vandermonde_decomp hpn hζ) hδ0_ne with
      ⟨_, hSM_det, _⟩
    have hdet_HpE : (gaussTau p (cycloZeta p) • Hp (CycloField p) p n).det =
        (gaussTau p (cycloZeta p)) ^ (n + 1) * ((Hp ℚ p n).det : (CycloField p)) := by
      rw [Matrix.det_smul, Fintype.card_fin, ← map_Hp_rat (E := (CycloField p)), map_rat_det]
    have hdet_Hm1E : (gaussTau p (cycloZeta p) • HpM1 (CycloField p) p n).det =
        (gaussTau p (cycloZeta p)) ^ (n + 1) * ((HpM1 ℚ p n).det : (CycloField p)) := by
      rw [Matrix.det_smul, Fintype.card_fin, ← map_HpM1_rat (E := (CycloField p)), map_rat_det]
    rw [WcMat_det_m1_eq_zero hpn hn hζ] at hWB_det
    let δ0 := 1 - (p : (CycloField p)) * (WcInvMat p n (cycloZeta p) 0) 0 0
    let Δ := (1 - (p : (CycloField p)) * (WcInvMat p n (cycloZeta p) (-1)) 0 (finOne hn1)) ^ 2 -
        (p : (CycloField p)) ^ 2 * (WcInvMat p n (cycloZeta p) (-1)) 0 0 *
          (WcInvMat p n (cycloZeta p) (-1)) (finOne hn1) (finOne hn1)
    have hratio : (gaussTau p (cycloZeta p)) ^ (n + 1) * (((HpM1 ℚ p n).det : (CycloField p)) * δ0) =
        (gaussTau p (cycloZeta p)) ^ (n + 1) * (((Hp ℚ p n).det : (CycloField p)) * Δ) := by
      calc
        (gaussTau p (cycloZeta p)) ^ (n + 1) * (((HpM1 ℚ p n).det : (CycloField p)) * δ0)
            = (gaussTau p (cycloZeta p) • HpM1 (CycloField p) p n).det * δ0 := by rw [hdet_Hm1E]; ring
        _ = ((WcMat p n (cycloZeta p) 0).det * δ0) * Δ := by
              rw [hWB_det]; ring
        _ = (gaussTau p (cycloZeta p) • Hp (CycloField p) p n).det * Δ := by
              change ((WcMat p n (cycloZeta p) 0).det * (1 - (p : (CycloField p)) * (WcInvMat p n (cycloZeta p) 0) 0 0)) * Δ = _
              rw [hSM_det]
        _ = (gaussTau p (cycloZeta p)) ^ (n + 1) * (((Hp ℚ p n).det : (CycloField p)) * Δ) := by
              rw [hdet_HpE]; ring
    have hrel := mul_left_cancel₀ (pow_ne_zero (n + 1) hτ0) hratio
    apply Rat.cast_injective (α := (CycloField p))
    apply mul_right_cancel₀ hδ0_ne
    change ((HpM1 ℚ p n).det : (CycloField p)) * δ0 = ((chiK ℚ p 2 * (2 : ℚ) ^ (n - 1) * Dp : ℚ) : (CycloField p)) * δ0
    rw [hrel, B.hdetHp]
    change (((-chiK ℚ p 2 * (2 : ℚ) ^ n * B.ap : ℚ) : (CycloField p)) *
        ((1 - (p : (CycloField p)) * (WcInvMat p n (cycloZeta p) (-1)) 0 (finOne hn1)) ^ 2 -
          (p : (CycloField p)) ^ 2 * (WcInvMat p n (cycloZeta p) (-1)) 0 0 *
            (WcInvMat p n (cycloZeta p) (-1)) (finOne hn1) (finOne hn1))) =
      ((chiK ℚ p 2 * (2 : ℚ) ^ (n - 1) * Dp : ℚ) : (CycloField p)) *
        (1 - (p : (CycloField p)) * (WcInvMat p n (cycloZeta p) 0) 0 0)
    rw [hδ0_eq, hΔ_eq]
    have h2pow : (2 : ℚ) ^ n = 2 * (2 : ℚ) ^ (n - 1) := by
      have hn_eq : n = (n - 1) + 1 := by omega
      conv_lhs => rw [hn_eq, pow_succ']
    rw [h2pow]
    push_cast
    ring
  have c_u : Hm1_inv *ᵥ uVec ℚ p n = Pi.single (finOne hn1) 1 :=
    HpM1_inv_mulVec_u p n hn1 hHm1_unit
  have hchi2_cast : ((chiK ℚ p 2 : ℚ) : (CycloField p)) = chiK (CycloField p) p 2 := by simp [chiK]
  have hDpE_val_ne : (p : (CycloField p)) * (B.bp : (CycloField p)) - 2 * (B.ap : (CycloField p)) ≠ 0 := by
    rw [← hDpE_eq]; exact hDpE_ne
  have he0_1 : dotProduct (Pi.single 0 (1 : (CycloField p))) (WcInvMat p n (cycloZeta p) (-1) *ᵥ oneVec (CycloField p) n) =
      f0Val p n (cycloZeta p) := by
    rw [dotProduct_WcInvMat_symm, h1_e0, hε1, one_mul]
  have he1_1 : dotProduct (Pi.single (finOne hn1) (1 : (CycloField p)))
      (WcInvMat p n (cycloZeta p) (-1) *ᵥ oneVec (CycloField p) n) = -(SigmaM1 p n (cycloZeta p) - 1) * f0Val p n (cycloZeta p) := by
    rw [dotProduct_WcInvMat_symm, h1_e1, hε1]; ring
  have c_11 : dotProduct (oneVec ℚ n) (Hm1_inv *ᵥ oneVec ℚ n) =
      (p : ℚ) * (2 * B.bp - B.ap) / Dp := by
    refine rat_inv_dot_eq_of_transfer hHm1_map _ _ ?_
    rw [cast_oneVec_rat, hWB_dot, hΔ_div, h11, h1_e0, h1_e1, he0_1, he1_1,
      hWm1_00, hWm1_01, hWm1_11, hε1, hSig, hf0_eq]
    change _ = (((p : ℚ) * (2 * B.bp - B.ap) / ((p : ℚ) * B.bp - 2 * B.ap) : ℚ) : (CycloField p))
    rw [hDpE_eq]
    push_cast
    field_simp [hp0, hτ0, hDpE_val_ne]
    ring_nf
    simp (config := { failIfUnchanged := false }) only [hτ12, hτ11, hτ10, hτ9, hτ8, hτ7, hτ6, hτ5, hτ4, hτ3, hτ2, hap8, hap7, hap6, hap5, hap4, hap3, hap2]
    ring
  have c_1_en : (Hm1_inv *ᵥ oneVec ℚ n) (Fin.last n) = -(((p : ℚ) - 4) / (2 * Dp)) := by
    refine rat_inv_mulVec_apply_of_transfer hHm1_map (Fin.last n) _ ?_
    rw [cast_oneVec_rat, hWB_dot, hΔ_div,
      dotProduct_WcInvMat_symm p n (cycloZeta p) (-1) (Pi.single (Fin.last n) 1) (oneVec (CycloField p) n), h1_en,
      dotProduct_WcInvMat_symm p n (cycloZeta p) (-1) (Pi.single (Fin.last n) 1) (Pi.single 0 1), he0_en,
      dotProduct_WcInvMat_symm p n (cycloZeta p) (-1) (Pi.single (Fin.last n) 1) (Pi.single (finOne hn1) 1),
      he1_en, he0_1, he1_1, hWm1_00, hWm1_01, hWm1_11, hε1, hSig, hf0_eq]
    have hrhs_cast : ((-(((p : ℚ) - 4) / (2 * Dp)) : ℚ) : (CycloField p)) =
        (4 - (p : (CycloField p))) / (2 * (Dp : (CycloField p))) := by
      push_cast; ring
    rw [hrhs_cast]
    field_simp [hp0, hτ0, hDpE_ne]
    rw [hDpE_eq]
    ring_nf
    simp (config := { failIfUnchanged := false }) only [hτ12, hτ11, hτ10, hτ9, hτ8, hτ7, hτ6, hτ5, hτ4, hτ3, hτ2, hap8, hap7, hap6, hap5, hap4, hap3, hap2]
    ring
  have c_en_en : Hm1_inv (Fin.last n) (Fin.last n) =
      (((p : ℚ) - 4 - 2 * chiK ℚ p 2) * B.ap - ((2 - chiK ℚ p 2) * (p : ℚ) - 8) * B.bp) /
        (4 * Dp) := by
    refine rat_inv_entry_eq_of_transfer hHm1_map (Fin.last n) (Fin.last n) ?_
    rw [hWB_dot, hΔ_div, hen_en,
      dotProduct_WcInvMat_symm p n (cycloZeta p) (-1) (Pi.single (Fin.last n) 1) (Pi.single 0 1), he0_en,
      dotProduct_WcInvMat_symm p n (cycloZeta p) (-1) (Pi.single (Fin.last n) 1) (Pi.single (finOne hn1) 1),
      he1_en, hWm1_00, hWm1_01, hWm1_11, hε1, hSig, hf0_eq]
    change _ = (((((p : ℚ) - 4 - 2 * chiK ℚ p 2) * B.ap -
      ((2 - chiK ℚ p 2) * (p : ℚ) - 8) * B.bp) /
        (4 * ((p : ℚ) * B.bp - 2 * B.ap)) : ℚ) : (CycloField p))
    rw [hDpE_eq]
    push_cast; rw [hchi2_cast]
    field_simp [hp0, hτ0, hDpE_val_ne]
    ring_nf
    simp (config := { failIfUnchanged := false }) only [hτ12, hτ11, hτ10, hτ9, hτ8, hτ7, hτ6, hτ5, hτ4, hτ3, hτ2, hap8, hap7, hap6, hap5, hap4, hap3, hap2]
    ring
  exact ⟨hDp_pos, hHm1_unit, hdet_Hm1, c_u, c_11, c_1_en, c_en_en⟩

set_option linter.unusedSimpArgs false in
/-- **Theorem 1.6(A) for `p ≡ 3 (mod 4)`**: complete rational boundary inverse of `H_p⁻¹` over `ℚ`. -/
theorem thm_1_6A_mod3 {p n : ℕ} [Fact p.Prime] (B : HankelBridgeMod3 p n) :
    let hn1 : 1 ≤ n := by have := B.hn; omega
    let Hinv := (Hp ℚ p n)⁻¹
    let q := Hinv *ᵥ revUVec ℚ p n
    IsUnit (Hp ℚ p n).det ∧
    Hinv *ᵥ uVec ℚ p n = Pi.single 0 1 ∧
    dotProduct (oneVec ℚ n) (Hinv *ᵥ oneVec ℚ n) = 0 ∧
    (Hinv *ᵥ oneVec ℚ n) 0 = B.etap ∧
    (Hinv *ᵥ oneVec ℚ n) (finOne hn1) = B.etap / 2 ∧
    (Hinv *ᵥ oneVec ℚ n) (Fin.last n) = -B.etap ∧
    Hinv 0 0 = 0 ∧
    Hinv 0 (finOne hn1) = 1 / 2 ∧
    Hinv (finOne hn1) 0 = 1 / 2 ∧
    Hinv 0 (Fin.last n) = 0 ∧
    Hinv (Fin.last n) 0 = 0 ∧
    Hinv (finOne hn1) (finOne hn1) = chiK ℚ p 2 / 4 ∧
    Hinv (finOne hn1) (Fin.last n) = 0 ∧
    Hinv (Fin.last n) (finOne hn1) = 0 ∧
    Hinv (Fin.last n) (Fin.last n) = -(1 / 2) ∧
    dotProduct (oneVec ℚ n) q = -1 ∧
    dotProduct (revUVec ℚ p n) q = -(((p : ℚ) - 2) / 2) ∧
    q 0 = 1 ∧
    q (finOne hn1) = -(1 / 2) ∧
    q (Fin.last n) = -(1 / 2) := by
  have : CharZero (CycloField p) := inferInstance
  intro hn1 Hinv q
  have hpn := B.hpn
  have hn := B.hn
  have hp_mod := B.hp_mod
  have hζ : IsPrimitiveRoot (cycloZeta p) p := cycloZeta_isPrimitiveRoot p
  have hp0 : (p : (CycloField p)) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hn_odd : ∃ m : ℕ, n = 2 * m + 1 := ⟨n / 2, by omega⟩
  have hεm1 : (-1 : (CycloField p)) ^ n = -1 := by
    rcases hn_odd with ⟨m, rfl⟩
    rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
  have hτ0 : gaussTau p (cycloZeta p) ≠ 0 := gaussTau_ne_zero hpn hζ
  have hτ2 : (gaussTau p (cycloZeta p)) ^ 2 = -(p : (CycloField p)) := by
    have h := gaussTau_sq (E := (CycloField p)) hpn hζ
    rw [hεm1, neg_one_mul] at h; exact h
  have hτ3 : (gaussTau p (cycloZeta p)) ^ 3 = -(p : (CycloField p)) * gaussTau p (cycloZeta p) := by
    rw [show (gaussTau p (cycloZeta p)) ^ 3 = (gaussTau p (cycloZeta p)) ^ 2 * gaussTau p (cycloZeta p) by ring, hτ2]
  have hτ4 : (gaussTau p (cycloZeta p)) ^ 4 = (p : (CycloField p)) ^ 2 := by
    rw [show (gaussTau p (cycloZeta p)) ^ 4 = ((gaussTau p (cycloZeta p)) ^ 2) ^ 2 by ring, hτ2]; ring
  have hτ5 : (gaussTau p (cycloZeta p)) ^ 5 = (p : (CycloField p)) ^ 2 * gaussTau p (cycloZeta p) := by
    rw [show (gaussTau p (cycloZeta p)) ^ 5 = (gaussTau p (cycloZeta p)) ^ 4 * gaussTau p (cycloZeta p) by ring, hτ4]
  have hτ6 : (gaussTau p (cycloZeta p)) ^ 6 = -(p : (CycloField p)) ^ 3 := by
    rw [show (gaussTau p (cycloZeta p)) ^ 6 = (gaussTau p (cycloZeta p)) ^ 4 * (gaussTau p (cycloZeta p)) ^ 2 by ring, hτ4, hτ2]; ring
  have hτ7 : (gaussTau p (cycloZeta p)) ^ 7 = -(p : (CycloField p)) ^ 3 * gaussTau p (cycloZeta p) := by
    rw [show (gaussTau p (cycloZeta p)) ^ 7 = (gaussTau p (cycloZeta p)) ^ 6 * gaussTau p (cycloZeta p) by ring, hτ6]
  have hτ8 : (gaussTau p (cycloZeta p)) ^ 8 = (p : (CycloField p)) ^ 4 := by
    rw [show (gaussTau p (cycloZeta p)) ^ 8 = ((gaussTau p (cycloZeta p)) ^ 4) ^ 2 by ring, hτ4]; ring
  have hetapE : (B.etap : (CycloField p)) ^ 2 = 1 := by exact_mod_cast B.hetap_sq
  have hetap3 : (B.etap : (CycloField p)) ^ 3 = (B.etap : (CycloField p)) := by
    rw [show (B.etap : (CycloField p)) ^ 3 = (B.etap : (CycloField p)) ^ 2 * (B.etap : (CycloField p)) by ring, hetapE, one_mul]
  have hetap4 : (B.etap : (CycloField p)) ^ 4 = 1 := by
    rw [show (B.etap : (CycloField p)) ^ 4 = ((B.etap : (CycloField p)) ^ 2) ^ 2 by ring, hetapE, one_pow]
  have hf0_eq : f0Val p n (cycloZeta p) = -(B.etap : (CycloField p)) / gaussTau p (cycloZeta p) := by
    unfold f0Val; rw [B.hFp1]
    apply inv_eq_of_mul_eq_one_right
    field_simp [hτ0]
    ring_nf; simp (config := { failIfUnchanged := false }) only [hetapE]
  have hpf0_sq : (p : (CycloField p)) * (f0Val p n (cycloZeta p)) ^ 2 = -1 := by
    rw [hf0_eq]; field_simp [hτ0]
    ring_nf; simp (config := { failIfUnchanged := false }) only [hτ2, hetapE]
    ring
  have hSig : SigmaM1 p n (cycloZeta p) = (1 - gaussTau p (cycloZeta p)) / 2 := by
    have h := SigmaM1_eq (E := (CycloField p)) hpn hζ
    rw [hεm1] at h; linear_combination h
  rcases W0Inv_bilinear_entries (E := (CycloField p)) hpn hn hζ with
    ⟨h11, h1_e0, h1_en, h1_e1, he0_e0, he0_en, hen_en, he0_e1, hen_e1, he1_e1,
     h1_rev, he0_rev, he1_rev, hen_rev, hrev_rev⟩
  have hW0_00 : (WcInvMat p n (cycloZeta p) 0) 0 0 = 0 := by
    rw [← single_dotProduct_mulVec_single (WcInvMat p n (cycloZeta p) 0) 0 0, he0_e0, hpf0_sq]; ring
  have hδ0_eq : 1 - (p : (CycloField p)) * (WcInvMat p n (cycloZeta p) 0) 0 0 = 1 := by
    rw [hW0_00, mul_zero, sub_zero]
  have hδ0_ne : 1 - (p : (CycloField p)) * (WcInvMat p n (cycloZeta p) 0) 0 0 ≠ 0 := by
    rw [hδ0_eq]; exact one_ne_zero
  rcases sherman_morrison_e0 (WcMat p n (cycloZeta p) 0) (WcInvMat p n (cycloZeta p) 0) (Hp (CycloField p) p n)
    (gaussTau p (cycloZeta p)) (p : (CycloField p)) hτ0 (WcInvMat_mul_WcMat hpn hζ 0)
    (WcInvMat_transpose p n (cycloZeta p) 0) (Hp_vandermonde_decomp hpn hζ) hδ0_ne with
    ⟨hSM_inv, _, hSM_dot⟩
  have hmap_inv :
      smInvMat (WcInvMat p n (cycloZeta p) 0) (gaussTau p (cycloZeta p)) (p : (CycloField p)) *
        (Hp ℚ p n).map (Rat.castHom (CycloField p)) = 1 := by
    rw [map_Hp_rat]; exact hSM_inv
  rcases rat_matrix_inv_transfer (Hp ℚ p n)
    (smInvMat (WcInvMat p n (cycloZeta p) 0) (gaussTau p (cycloZeta p)) (p : (CycloField p))) hmap_inv with
    ⟨hHp_unit, hHinv_map⟩
  have hHinv_symm : (Hp ℚ p n)⁻¹ᵀ = (Hp ℚ p n)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Hp_transpose]
  have he0_1 : dotProduct (Pi.single 0 (1 : (CycloField p))) (WcInvMat p n (cycloZeta p) 0 *ᵥ oneVec (CycloField p) n) =
      -f0Val p n (cycloZeta p) := by
    rw [dotProduct_WcInvMat_symm, h1_e0, hεm1, neg_one_mul]
  have hchi2_cast : ((chiK ℚ p 2 : ℚ) : (CycloField p)) = chiK (CycloField p) p 2 := by simp [chiK]
  have c_u : Hinv *ᵥ uVec ℚ p n = Pi.single 0 1 := Hp_inv_mulVec_u p n hHp_unit
  have c_11 : dotProduct (oneVec ℚ n) (Hinv *ᵥ oneVec ℚ n) = 0 := by
    refine rat_inv_dot_eq_of_transfer hHinv_map _ _ ?_
    rw [cast_oneVec_rat, hSM_dot, hδ0_eq, h11, h1_e0, he0_1, hεm1]
    push_cast; simp only [div_one]
    linear_combination (gaussTau p (cycloZeta p)) * hpf0_sq
  have c_1_e0 : (Hinv *ᵥ oneVec ℚ n) 0 = B.etap := by
    refine rat_inv_mulVec_apply_of_transfer hHinv_map 0 _ ?_
    rw [cast_oneVec_rat, hSM_dot, hδ0_eq, he0_1, he0_e0, hf0_eq]
    field_simp [hp0, hτ0]
    ring_nf; simp (config := { failIfUnchanged := false }) only [hτ8, hτ7, hτ6, hτ5, hτ4, hτ3, hτ2, hetap4, hetap3, hetapE]; ring
  have c_1_e1 : (Hinv *ᵥ oneVec ℚ n) (finOne hn1) = B.etap / 2 := by
    refine rat_inv_mulVec_apply_of_transfer hHinv_map (finOne hn1) _ ?_
    rw [cast_oneVec_rat, hSM_dot, hδ0_eq,
      dotProduct_WcInvMat_symm p n (cycloZeta p) 0 (Pi.single (finOne hn1) 1) (oneVec (CycloField p) n), h1_e1,
      dotProduct_WcInvMat_symm p n (cycloZeta p) 0 (Pi.single (finOne hn1) 1) (Pi.single 0 1),
      he0_e1, he0_1, hεm1, hSig, hf0_eq]
    push_cast; field_simp [hp0, hτ0]
    ring_nf; simp (config := { failIfUnchanged := false }) only [hτ8, hτ7, hτ6, hτ5, hτ4, hτ3, hτ2, hetap4, hetap3, hetapE]; ring
  have c_1_en : (Hinv *ᵥ oneVec ℚ n) (Fin.last n) = -B.etap := by
    refine rat_inv_mulVec_apply_of_transfer hHinv_map (Fin.last n) _ ?_
    rw [cast_oneVec_rat, hSM_dot, hδ0_eq,
      dotProduct_WcInvMat_symm p n (cycloZeta p) 0 (Pi.single (Fin.last n) 1) (oneVec (CycloField p) n), h1_en,
      dotProduct_WcInvMat_symm p n (cycloZeta p) 0 (Pi.single (Fin.last n) 1) (Pi.single 0 1),
      he0_en, he0_1, hεm1, hf0_eq]
    push_cast; field_simp [hp0, hτ0]
    ring_nf; simp (config := { failIfUnchanged := false }) only [hτ8, hτ7, hτ6, hτ5, hτ4, hτ3, hτ2, hetap4, hetap3, hetapE]; ring
  have c_e0_e0 : Hinv 0 0 = 0 := by
    refine rat_inv_entry_eq_of_transfer hHinv_map 0 0 ?_
    rw [hSM_dot, hδ0_eq, he0_e0, hpf0_sq]; push_cast; ring
  have c_e0_e1 : Hinv 0 (finOne hn1) = 1 / 2 := by
    refine rat_inv_entry_eq_of_transfer hHinv_map 0 (finOne hn1) ?_
    rw [hSM_dot, hδ0_eq, he0_e1, he0_e0, hSig, hf0_eq]
    push_cast; field_simp [hp0, hτ0]
    ring_nf; simp (config := { failIfUnchanged := false }) only [hτ8, hτ7, hτ6, hτ5, hτ4, hτ3, hτ2, hetap4, hetap3, hetapE]; ring
  have c_e1_e0 : Hinv (finOne hn1) 0 = 1 / 2 := by
    have ht : (Hp ℚ p n)⁻¹ (finOne hn1) 0 = (Hp ℚ p n)⁻¹ᵀ (finOne hn1) 0 := by rw [hHinv_symm]
    exact ht.trans c_e0_e1
  have c_e0_en : Hinv 0 (Fin.last n) = 0 := by
    refine rat_inv_entry_eq_of_transfer hHinv_map 0 (Fin.last n) ?_
    rw [hSM_dot, hδ0_eq, he0_en, he0_e0, hpf0_sq]; push_cast; ring
  have c_en_e0 : Hinv (Fin.last n) 0 = 0 := by
    have ht : (Hp ℚ p n)⁻¹ (Fin.last n) 0 = (Hp ℚ p n)⁻¹ᵀ (Fin.last n) 0 := by rw [hHinv_symm]
    exact ht.trans c_e0_en
  have c_e1_e1 : Hinv (finOne hn1) (finOne hn1) = chiK ℚ p 2 / 4 := by
    refine rat_inv_entry_eq_of_transfer hHinv_map (finOne hn1) (finOne hn1) ?_
    rw [hSM_dot, hδ0_eq, he1_e1,
      dotProduct_WcInvMat_symm p n (cycloZeta p) 0 (Pi.single (finOne hn1) 1) (Pi.single 0 1),
      he0_e1, hεm1, hSig, hf0_eq]
    push_cast; rw [hchi2_cast]
    field_simp [hp0, hτ0]
    ring_nf; simp (config := { failIfUnchanged := false }) only [hτ8, hτ7, hτ6, hτ5, hτ4, hτ3, hτ2, hetap4, hetap3, hetapE]; ring
  have c_en_e1 : Hinv (Fin.last n) (finOne hn1) = 0 := by
    refine rat_inv_entry_eq_of_transfer hHinv_map (Fin.last n) (finOne hn1) ?_
    rw [hSM_dot, hδ0_eq, hen_e1,
      dotProduct_WcInvMat_symm p n (cycloZeta p) 0 (Pi.single (Fin.last n) 1) (Pi.single 0 1),
      he0_en, he0_e1, hpf0_sq]; push_cast; ring
  have c_e1_en : Hinv (finOne hn1) (Fin.last n) = 0 := by
    have ht : (Hp ℚ p n)⁻¹ (finOne hn1) (Fin.last n) =
        (Hp ℚ p n)⁻¹ᵀ (finOne hn1) (Fin.last n) := by rw [hHinv_symm]
    exact ht.trans c_en_e1
  have c_en_en : Hinv (Fin.last n) (Fin.last n) = -(1 / 2) := by
    refine rat_inv_entry_eq_of_transfer hHinv_map (Fin.last n) (Fin.last n) ?_
    rw [hSM_dot, hδ0_eq, hen_en,
      dotProduct_WcInvMat_symm p n (cycloZeta p) 0 (Pi.single (Fin.last n) 1) (Pi.single 0 1),
      he0_en, hpf0_sq]
    push_cast; field_simp [hp0]
    ring_nf; simp (config := { failIfUnchanged := false }) only [hτ2]; ring
  have c_1_q : dotProduct (oneVec ℚ n) q = -1 := by
    refine rat_inv_dot_eq_of_transfer hHinv_map _ _ ?_
    rw [cast_oneVec_rat, cast_revUVec_rat, hSM_dot, hδ0_eq, h1_rev, h1_e0, he0_rev,
      hεm1, hpf0_sq]
    push_cast; field_simp [hτ0]; ring
  have c_rev_q : dotProduct (revUVec ℚ p n) q = -(((p : ℚ) - 2) / 2) := by
    refine rat_inv_dot_eq_of_transfer hHinv_map _ _ ?_
    rw [cast_revUVec_rat, hSM_dot, hδ0_eq, hrev_rev,
      dotProduct_WcInvMat_symm p n (cycloZeta p) 0 (revUVec (CycloField p) p n) (Pi.single 0 1),
      he0_rev, hpf0_sq]
    push_cast; field_simp [hτ0]; ring
  have c_q0 : q 0 = 1 := by
    refine rat_inv_mulVec_apply_of_transfer hHinv_map 0 _ ?_
    rw [cast_revUVec_rat, hSM_dot, hδ0_eq, he0_rev, he0_e0, hpf0_sq]
    push_cast; field_simp [hp0, hτ0]; ring
  have c_q1 : q (finOne hn1) = -(1 / 2) := by
    refine rat_inv_mulVec_apply_of_transfer hHinv_map (finOne hn1) _ ?_
    rw [cast_revUVec_rat, hSM_dot, hδ0_eq, he1_rev,
      dotProduct_WcInvMat_symm p n (cycloZeta p) 0 (Pi.single (finOne hn1) 1) (Pi.single 0 1),
      he0_e1, he0_rev, hSig, hf0_eq]
    push_cast; field_simp [hp0, hτ0]
    ring_nf; simp (config := { failIfUnchanged := false }) only [hτ8, hτ7, hτ6, hτ5, hτ4, hτ3, hτ2, hetap4, hetap3, hetapE]; ring
  have c_qn : q (Fin.last n) = -(1 / 2) := by
    refine rat_inv_mulVec_apply_of_transfer hHinv_map (Fin.last n) _ ?_
    rw [cast_revUVec_rat, hSM_dot, hδ0_eq, hen_rev,
      dotProduct_WcInvMat_symm p n (cycloZeta p) 0 (Pi.single (Fin.last n) 1) (Pi.single 0 1),
      he0_en, he0_rev, hεm1, hf0_eq]
    push_cast; field_simp [hp0, hτ0]
    ring_nf; simp (config := { failIfUnchanged := false }) only [hτ8, hτ7, hτ6, hτ5, hτ4, hτ3, hτ2, hetap4, hetap3, hetapE]; ring
  exact ⟨hHp_unit, c_u, c_11, c_1_e0, c_1_e1, c_1_en, c_e0_e0, c_e0_e1, c_e1_e0,
    c_e0_en, c_en_e0, c_e1_e1, c_e1_en, c_en_e1, c_en_en,
    c_1_q, c_rev_q, c_q0, c_q1, c_qn⟩

set_option linter.unusedSimpArgs false in
/-- **Theorem 1.6(B) for `p ≡ 3 (mod 4)`**: determinant and boundary inverse of `H_p^{(-1)}` over `ℚ`. -/
theorem thm_1_6B_mod3 {p n : ℕ} [Fact p.Prime] (B : HankelBridgeMod3 p n) :
    let hn1 : 1 ≤ n := by have := B.hn; omega
    let Hm1_inv := (HpM1 ℚ p n)⁻¹
    IsUnit (HpM1 ℚ p n).det ∧
    (HpM1 ℚ p n).det = (2 : ℚ) ^ n ∧
    Hm1_inv *ᵥ uVec ℚ p n = Pi.single (finOne hn1) 1 ∧
    dotProduct (oneVec ℚ n) (Hm1_inv *ᵥ oneVec ℚ n) = (p : ℚ) / 2 ∧
    (Hm1_inv *ᵥ oneVec ℚ n) (Fin.last n) = B.etap * ((p : ℚ) - 4) / 4 ∧
    Hm1_inv (Fin.last n) (Fin.last n) = ((p : ℚ) - 4 - 2 * chiK ℚ p 2) / 8 := by
  have : CharZero (CycloField p) := inferInstance
  intro hn1 Hm1_inv
  have hpn := B.hpn
  have hn := B.hn
  have hp_mod := B.hp_mod
  have hζ : IsPrimitiveRoot (cycloZeta p) p := cycloZeta_isPrimitiveRoot p
  have hp0 : (p : (CycloField p)) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hn_odd : ∃ m : ℕ, n = 2 * m + 1 := ⟨n / 2, by omega⟩
  have hεm1 : (-1 : (CycloField p)) ^ n = -1 := by
    rcases hn_odd with ⟨m, rfl⟩
    rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
  have hτ0 : gaussTau p (cycloZeta p) ≠ 0 := gaussTau_ne_zero hpn hζ
  have hτ2 : (gaussTau p (cycloZeta p)) ^ 2 = -(p : (CycloField p)) := by
    have h := gaussTau_sq (E := (CycloField p)) hpn hζ
    rw [hεm1, neg_one_mul] at h; exact h
  have hτ3 : (gaussTau p (cycloZeta p)) ^ 3 = -(p : (CycloField p)) * gaussTau p (cycloZeta p) := by
    rw [show (gaussTau p (cycloZeta p)) ^ 3 = (gaussTau p (cycloZeta p)) ^ 2 * gaussTau p (cycloZeta p) by ring, hτ2]
  have hτ4 : (gaussTau p (cycloZeta p)) ^ 4 = (p : (CycloField p)) ^ 2 := by
    rw [show (gaussTau p (cycloZeta p)) ^ 4 = ((gaussTau p (cycloZeta p)) ^ 2) ^ 2 by ring, hτ2]; ring
  have hτ5 : (gaussTau p (cycloZeta p)) ^ 5 = (p : (CycloField p)) ^ 2 * gaussTau p (cycloZeta p) := by
    rw [show (gaussTau p (cycloZeta p)) ^ 5 = (gaussTau p (cycloZeta p)) ^ 4 * gaussTau p (cycloZeta p) by ring, hτ4]
  have hτ6 : (gaussTau p (cycloZeta p)) ^ 6 = -(p : (CycloField p)) ^ 3 := by
    rw [show (gaussTau p (cycloZeta p)) ^ 6 = (gaussTau p (cycloZeta p)) ^ 4 * (gaussTau p (cycloZeta p)) ^ 2 by ring, hτ4, hτ2]; ring
  have hτ7 : (gaussTau p (cycloZeta p)) ^ 7 = -(p : (CycloField p)) ^ 3 * gaussTau p (cycloZeta p) := by
    rw [show (gaussTau p (cycloZeta p)) ^ 7 = (gaussTau p (cycloZeta p)) ^ 6 * gaussTau p (cycloZeta p) by ring, hτ6]
  have hτ8 : (gaussTau p (cycloZeta p)) ^ 8 = (p : (CycloField p)) ^ 4 := by
    rw [show (gaussTau p (cycloZeta p)) ^ 8 = ((gaussTau p (cycloZeta p)) ^ 4) ^ 2 by ring, hτ4]; ring
  have hetapE : (B.etap : (CycloField p)) ^ 2 = 1 := by exact_mod_cast B.hetap_sq
  have hetap3 : (B.etap : (CycloField p)) ^ 3 = (B.etap : (CycloField p)) := by
    rw [show (B.etap : (CycloField p)) ^ 3 = (B.etap : (CycloField p)) ^ 2 * (B.etap : (CycloField p)) by ring, hetapE, one_mul]
  have hetap4 : (B.etap : (CycloField p)) ^ 4 = 1 := by
    rw [show (B.etap : (CycloField p)) ^ 4 = ((B.etap : (CycloField p)) ^ 2) ^ 2 by ring, hetapE, one_pow]
  have hf0_eq : f0Val p n (cycloZeta p) = -(B.etap : (CycloField p)) / gaussTau p (cycloZeta p) := by
    unfold f0Val; rw [B.hFp1]
    apply inv_eq_of_mul_eq_one_right
    field_simp [hτ0]
    ring_nf; simp (config := { failIfUnchanged := false }) only [hetapE]
  have hpf0_sq : (p : (CycloField p)) * (f0Val p n (cycloZeta p)) ^ 2 = -1 := by
    rw [hf0_eq]; field_simp [hτ0]
    ring_nf; simp (config := { failIfUnchanged := false }) only [hτ2, hetapE]
    ring
  have hSig : SigmaM1 p n (cycloZeta p) = (1 - gaussTau p (cycloZeta p)) / 2 := by
    have h := SigmaM1_eq (E := (CycloField p)) hpn hζ
    rw [hεm1] at h; linear_combination h
  rcases Wm1Inv_bilinear_entries (E := (CycloField p)) hpn hn hζ with
    ⟨h11, h1_e0, h1_e1, h1_en, he0_e0, he0_e1, he1_e1, he0_en, he1_en, hen_en⟩
  have hWm1_00 : (WcInvMat p n (cycloZeta p) (-1)) 0 0 = 0 := by
    rw [← single_dotProduct_mulVec_single (WcInvMat p n (cycloZeta p) (-1)) 0 0, he0_e0, hpf0_sq]; ring
  have hWm1_01 : (WcInvMat p n (cycloZeta p) (-1)) 0 (finOne hn1) = 0 := by
    rw [← single_dotProduct_mulVec_single (WcInvMat p n (cycloZeta p) (-1)) 0 (finOne hn1), he0_e1, hf0_eq]
    field_simp [hp0, hτ0]
    ring_nf; simp (config := { failIfUnchanged := false }) only [hτ8, hτ7, hτ6, hτ5, hτ4, hτ3, hτ2, hetap4, hetap3, hetapE]; ring
  have hWm1_11 : (WcInvMat p n (cycloZeta p) (-1)) (finOne hn1) (finOne hn1) =
      (2 * SigmaM1 p n (cycloZeta p) - 1) / (2 * (p : (CycloField p))) := by
    rw [← single_dotProduct_mulVec_single (WcInvMat p n (cycloZeta p) (-1)) (finOne hn1) (finOne hn1),
      he1_e1, hf0_eq]
    field_simp [hp0, hτ0]
    ring_nf; simp (config := { failIfUnchanged := false }) only [hτ8, hτ7, hτ6, hτ5, hτ4, hτ3, hτ2, hetap4, hetap3, hetapE]; ring
  have hΔ_eq :
      (1 - (p : (CycloField p)) * (WcInvMat p n (cycloZeta p) (-1)) 0 (finOne hn1)) ^ 2 -
        (p : (CycloField p)) ^ 2 * (WcInvMat p n (cycloZeta p) (-1)) 0 0 *
          (WcInvMat p n (cycloZeta p) (-1)) (finOne hn1) (finOne hn1) = 1 := by
    rw [hWm1_01, hWm1_00]; ring
  have hΔ_ne :
      (1 - (p : (CycloField p)) * (WcInvMat p n (cycloZeta p) (-1)) 0 (finOne hn1)) ^ 2 -
        (p : (CycloField p)) ^ 2 * (WcInvMat p n (cycloZeta p) (-1)) 0 0 *
          (WcInvMat p n (cycloZeta p) (-1)) (finOne hn1) (finOne hn1) ≠ 0 := by
    rw [hΔ_eq]; exact one_ne_zero
  rcases woodbury_e0_e1 hn1 (WcMat p n (cycloZeta p) (-1)) (WcInvMat p n (cycloZeta p) (-1)) (HpM1 (CycloField p) p n)
    (gaussTau p (cycloZeta p)) (p : (CycloField p)) hτ0 (WcInvMat_mul_WcMat hpn hζ (-1))
    (WcInvMat_transpose p n (cycloZeta p) (-1)) (HpM1_vandermonde_decomp hpn hn1 hζ) hΔ_ne with
    ⟨hWB_inv, hWB_det, hWB_dot⟩
  have hmap_inv :
      wbInvMat hn1 (WcInvMat p n (cycloZeta p) (-1)) (gaussTau p (cycloZeta p)) (p : (CycloField p)) *
        (HpM1 ℚ p n).map (Rat.castHom (CycloField p)) = 1 := by
    rw [map_HpM1_rat]; exact hWB_inv
  rcases rat_matrix_inv_transfer (HpM1 ℚ p n)
    (wbInvMat hn1 (WcInvMat p n (cycloZeta p) (-1)) (gaussTau p (cycloZeta p)) (p : (CycloField p))) hmap_inv with
    ⟨hHm1_unit, hHm1_map⟩
  have hdet_Hm1 : (HpM1 ℚ p n).det = (2 : ℚ) ^ n := by
    rcases W0Inv_bilinear_entries (E := (CycloField p)) hpn hn hζ with
      ⟨_, _, _, _, hW0_e0e0, _, _, _, _, _, _, _, _, _, _⟩
    have hW0_00 : (WcInvMat p n (cycloZeta p) 0) 0 0 = 0 := by
      rw [← single_dotProduct_mulVec_single (WcInvMat p n (cycloZeta p) 0) 0 0, hW0_e0e0, hpf0_sq]; ring
    have hδ0_ne : 1 - (p : (CycloField p)) * (WcInvMat p n (cycloZeta p) 0) 0 0 ≠ 0 := by rw [hW0_00]; norm_num
    rcases sherman_morrison_e0 (WcMat p n (cycloZeta p) 0) (WcInvMat p n (cycloZeta p) 0) (Hp (CycloField p) p n)
      (gaussTau p (cycloZeta p)) (p : (CycloField p)) hτ0 (WcInvMat_mul_WcMat hpn hζ 0)
      (WcInvMat_transpose p n (cycloZeta p) 0) (Hp_vandermonde_decomp hpn hζ) hδ0_ne with
      ⟨_, hSM_det, _⟩
    rw [hW0_00, mul_zero, sub_zero, mul_one] at hSM_det
    rw [hΔ_eq, mul_one, WcMat_det_m1_eq_zero hpn hn hζ, ← hSM_det] at hWB_det
    have hdet_HpE : (gaussTau p (cycloZeta p) • Hp (CycloField p) p n).det =
        (gaussTau p (cycloZeta p)) ^ (n + 1) * ((Hp ℚ p n).det : (CycloField p)) := by
      rw [Matrix.det_smul, Fintype.card_fin, ← map_Hp_rat (E := (CycloField p)), map_rat_det]
    have hdet_Hm1E : (gaussTau p (cycloZeta p) • HpM1 (CycloField p) p n).det =
        (gaussTau p (cycloZeta p)) ^ (n + 1) * ((HpM1 ℚ p n).det : (CycloField p)) := by
      rw [Matrix.det_smul, Fintype.card_fin, ← map_HpM1_rat (E := (CycloField p)), map_rat_det]
    rw [hdet_Hm1E, hdet_HpE] at hWB_det
    have heq := mul_left_cancel₀ (pow_ne_zero (n + 1) hτ0) hWB_det
    rw [← B.hdetHp]
    exact Rat.cast_injective (α := (CycloField p)) heq
  have c_u : Hm1_inv *ᵥ uVec ℚ p n = Pi.single (finOne hn1) 1 :=
    HpM1_inv_mulVec_u p n hn1 hHm1_unit
  have hchi2_cast : ((chiK ℚ p 2 : ℚ) : (CycloField p)) = chiK (CycloField p) p 2 := by simp [chiK]
  have he0_1 : dotProduct (Pi.single 0 (1 : (CycloField p))) (WcInvMat p n (cycloZeta p) (-1) *ᵥ oneVec (CycloField p) n) =
      -f0Val p n (cycloZeta p) := by
    rw [dotProduct_WcInvMat_symm, h1_e0, hεm1, neg_one_mul]
  have he1_1 : dotProduct (Pi.single (finOne hn1) (1 : (CycloField p)))
      (WcInvMat p n (cycloZeta p) (-1) *ᵥ oneVec (CycloField p) n) = (SigmaM1 p n (cycloZeta p) - 1) * f0Val p n (cycloZeta p) := by
    rw [dotProduct_WcInvMat_symm, h1_e1, hεm1]; ring
  have c_11 : dotProduct (oneVec ℚ n) (Hm1_inv *ᵥ oneVec ℚ n) = (p : ℚ) / 2 := by
    refine rat_inv_dot_eq_of_transfer hHm1_map _ _ ?_
    rw [cast_oneVec_rat, hWB_dot, hΔ_eq, h11, h1_e0, h1_e1, he0_1, he1_1,
      hWm1_00, hWm1_01, hWm1_11, hεm1, hSig, hf0_eq]
    push_cast; field_simp [hp0, hτ0]
    ring_nf; simp (config := { failIfUnchanged := false }) only [hτ8, hτ7, hτ6, hτ5, hτ4, hτ3, hτ2, hetap4, hetap3, hetapE]; ring
  have c_1_en : (Hm1_inv *ᵥ oneVec ℚ n) (Fin.last n) = B.etap * ((p : ℚ) - 4) / 4 := by
    refine rat_inv_mulVec_apply_of_transfer hHm1_map (Fin.last n) _ ?_
    rw [cast_oneVec_rat, hWB_dot, hΔ_eq,
      dotProduct_WcInvMat_symm p n (cycloZeta p) (-1) (Pi.single (Fin.last n) 1) (oneVec (CycloField p) n), h1_en,
      dotProduct_WcInvMat_symm p n (cycloZeta p) (-1) (Pi.single (Fin.last n) 1) (Pi.single 0 1), he0_en,
      dotProduct_WcInvMat_symm p n (cycloZeta p) (-1) (Pi.single (Fin.last n) 1) (Pi.single (finOne hn1) 1),
      he1_en, he0_1, he1_1, hWm1_00, hWm1_01, hWm1_11, hεm1, hSig, hf0_eq]
    push_cast; field_simp [hp0, hτ0]
    ring_nf; simp (config := { failIfUnchanged := false }) only [hτ8, hτ7, hτ6, hτ5, hτ4, hτ3, hτ2, hetap4, hetap3, hetapE]; ring
  have c_en_en : Hm1_inv (Fin.last n) (Fin.last n) = ((p : ℚ) - 4 - 2 * chiK ℚ p 2) / 8 := by
    refine rat_inv_entry_eq_of_transfer hHm1_map (Fin.last n) (Fin.last n) ?_
    rw [hWB_dot, hΔ_eq, hen_en,
      dotProduct_WcInvMat_symm p n (cycloZeta p) (-1) (Pi.single (Fin.last n) 1) (Pi.single 0 1), he0_en,
      dotProduct_WcInvMat_symm p n (cycloZeta p) (-1) (Pi.single (Fin.last n) 1) (Pi.single (finOne hn1) 1),
      he1_en, hWm1_00, hWm1_01, hWm1_11, hεm1, hSig, hf0_eq]
    push_cast; rw [hchi2_cast]
    field_simp [hp0, hτ0]
    ring_nf; simp (config := { failIfUnchanged := false }) only [hτ8, hτ7, hτ6, hτ5, hτ4, hτ3, hτ2, hetap4, hetap3, hetapE]; ring
  exact ⟨hHm1_unit, hdet_Hm1, c_u, c_11, c_1_en, c_en_en⟩

end MasterHankelTheorems

end HankelMasterBoundaryInverses

end

end LegendreDeterminants
