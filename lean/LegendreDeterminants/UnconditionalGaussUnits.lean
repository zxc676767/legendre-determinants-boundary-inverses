module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.NumberTheory.Wilson
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import LegendreDeterminants.ArithmeticInvariants
public import LegendreDeterminants.CyclotomicResidues
public import LegendreDeterminants.ToeplitzKernels

@[expose] public section

/-!
# Unconditional Gauss Sum Sign, Cyclotomic Derivatives, and Cyclotomic Pell Units

This module eliminates all conditional evaluation and Pell-unit hypotheses from
`HankelBridgeMod3`, `ToeplitzBridgeMod3`, `HankelBridgeMod1`, and `ToeplitzBridgeMod1`
for every odd prime `p = 2n + 1 ≥ 5` (`n ≥ 2`):

1. **Kronecker's Cyclotomic Product & Gauss Sum Sign** (`kronecker_product_gaussTau`):
   pure algebraic `(ZMod p)[X]` proof of
   `∏_{k=1}^n (ζ_p^k - ζ_p^{(p-1)k}) = (-1)^n χ(2) τ_p` in `CyclotomicField p ℚ`,
   immediately yielding `g'(1)` (`toeplitzG1Mod1_unconditional`, `toeplitzG1Mod3_unconditional`),
   together with the elementary parity theorem `(-1)^((classNumNegP p n - 1)/2) = etaP p n`.
2. **Canonical Complex Embedding & Exact Gauss Sum Evaluation** (`cycloToComplex`):
   embeds `CyclotomicField p ℚ →+* ℂ` via `ζ_p ↦ exp(2πi/p)` and evaluates `τ_p` as `√p`
   (`p ≡ 1 mod 4`) and `i √p` (`p ≡ 3 mod 4`), proving `F'(1) = -η_p τ_p`
   (`F_poly_deriv_eval_one_mod3_unconditional`) via `dirichlet_half_interval_sum`.
3. **Unconditional Cyclotomic Pell Units for `p ≡ 1 (mod 4)`** (`apCyclo`, `bpCyclo`,
   `apPrimeCyclo`, `bpPrimeCyclo`):
   constructs `(a_p, b_p)` and `(a_p', b_p')` via Galois invariance over `ℚ(ζ_p)` and
   positivity under `cycloToComplex`, proving the Pell equations, `b_p > 0`, `a_p ≠ 0`,
   half-integrality / integrality (`2 a_p, 2 b_p, a_p', b_p', d_p ∈ ℤ`, `n_p ∈ ℤ_{>0}`),
   `F'(1) = τ_p (b_p τ_p - a_p)`, and `D_1(1) = (a_p' + b_p' τ_p) D_1(-1)`.
-/

namespace LegendreDeterminants

noncomputable section

open Matrix Polynomial BigOperators

local instance instNeZeroPrime {p : ℕ} [Fact p.Prime] : NeZero p :=
  ⟨(Fact.out : Nat.Prime p).ne_zero⟩

private lemma add_pred_mul {p : ℕ} (hp : 1 ≤ p) (m : ℕ) : m + (p - 1) * m = p * m := by
  calc
    m + (p - 1) * m = (1 + (p - 1)) * m := by ring
    _ = p * m := by rw [Nat.add_sub_of_le hp]

private lemma pred_mul_add_two_mul {p : ℕ} (hp : 1 ≤ p) (m : ℕ) :
    (p - 1) * m + 2 * m = p * m + m := by
  calc
    (p - 1) * m + 2 * m = (m + (p - 1) * m) + m := by ring
    _ = p * m + m := by rw [add_pred_mul hp]

private lemma geom_sum_sub_one {R : Type*} [CommRing R] (z : R) :
    ∀ m : ℕ, (∑ k ∈ Finset.range m, z ^ k) * (z - 1) = z ^ m - 1
  | 0 => by simp
  | m + 1 => by rw [Finset.sum_range_succ, add_mul, geom_sum_sub_one z m, pow_succ]; ring

private lemma one_sub_mul_geom_sum {R : Type*} [CommRing R] (z : R) :
    ∀ m : ℕ, (1 - z) * (∑ k ∈ Finset.range m, z ^ k) = 1 - z ^ m
  | 0 => by simp
  | m + 1 => by rw [Finset.sum_range_succ, mul_add, one_sub_mul_geom_sum z m, pow_succ]; ring

private lemma sum_Icc_mul_two :
    ∀ t : ℕ, (∑ k ∈ Finset.Icc 1 t, (k : ℤ)) * 2 = (t : ℤ) * ((t : ℤ) + 1)
  | 0 => by simp
  | t + 1 => by
    have hIcc : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : (t + 1) ∉ Finset.Icc 1 t := by simp
    rw [hIcc, Finset.sum_insert hnot, add_mul]
    have ih := sum_Icc_mul_two t
    push_cast at ih ⊢
    linarith

private lemma zmod_val_pos_of_ne_zero {p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) :
    0 < a.val :=
  Nat.pos_of_ne_zero fun h => ha ((ZMod.val_eq_zero a).mp h)

lemma chiMod_eq_one_or_neg_one (p : ℕ) [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) :
    chiMod ℤ p a = 1 ∨ chiMod ℤ p a = -1 := by
  have ha_cast : ((a.val : ℤ) : ZMod p) ≠ 0 := by simpa using ha
  simpa [chiMod, chiK] using legendreSym.eq_one_or_neg_one p ha_cast

lemma mem_resFinset_iff (p : ℕ) [Fact p.Prime] (a : ZMod p) :
    a ∈ resFinset p ↔ a ≠ 0 ∧ chiMod ℤ p a = 1 := by
  simp [resFinset, chiMod, chiK]

lemma mem_nonresFinset_iff (p : ℕ) [Fact p.Prime] (a : ZMod p) :
    a ∈ nonresFinset p ↔ a ≠ 0 ∧ chiMod ℤ p a = -1 := by
  simp [nonresFinset, chiMod, chiK]

lemma chiMod_int_zero (p : ℕ) [Fact p.Prime] : chiMod ℤ p 0 = 0 := by
  simp [chiMod, chiK]

lemma chiMod_int_mul {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    chiMod ℤ p (a * b) = chiMod ℤ p a * chiMod ℤ p b := by
  apply Int.cast_injective (α := ℚ)
  simpa [chiMod, chiK] using chiMod_mul (E := ℚ) a b

lemma chiMod_int_neg_one {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) :
    chiMod ℤ p (-1) = (-1 : ℤ) ^ n := by
  apply Int.cast_injective (α := ℚ)
  simpa [chiMod, chiK] using chiMod_neg_one (E := ℚ) hpn

private lemma sum_chiMod_int_eq_zero {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) :
    ∑ a : ZMod p, chiMod ℤ p a = 0 := by
  apply Int.cast_injective (α := ℚ)
  push_cast
  simpa [chiMod, chiK] using sum_chiMod_eq_zero (E := ℚ) hpn

private lemma poly_sum_coeff {R : Type*} [CommSemiring R] {α : Type*}
    (s : Finset α) (f : α → R[X]) (m : ℕ) :
    (∑ a ∈ s, f a).coeff m = ∑ a ∈ s, (f a).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

private lemma poly_sum_comp {R : Type*} [CommSemiring R] {α : Type*}
    (s : Finset α) (f : α → R[X]) (Q : R[X]) :
    (∑ a ∈ s, f a).comp Q = ∑ a ∈ s, (f a).comp Q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.add_comp, ih]

private lemma one_add_X_pow_coeff_choose {R : Type*} [CommRing R] (a m : ℕ) :
    ((1 + X : R[X]) ^ a).coeff m = (Nat.choose a m : R) := by
  have hpow : (1 + X : R[X]) ^ a = ∑ k ∈ Finset.range (a + 1), C (Nat.choose a k : R) * X ^ k := by
    rw [add_comm (1 : R[X]) X, add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [mul_comm]
  rw [hpow, poly_sum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hm : m < a + 1
  · rw [Finset.sum_eq_single m]
    · simp
    · intro k _ hkm; simp [Ne.symm hkm]
    · intro hnot; exact absurd (Finset.mem_range.mpr hm) hnot
  · rw [Finset.sum_eq_zero]
    · rw [Nat.choose_eq_zero_of_lt (by omega : a < m), Nat.cast_zero]
    · intro k hk
      have hne : m ≠ k := by rw [Finset.mem_range] at hk; omega
      simp [hne]

private lemma not_prime_dvd_factorial_of_lt {p : ℕ} (hp : Nat.Prime p) :
    ∀ {m : ℕ}, m < p → ¬ (p ∣ m.factorial)
  | 0, _, hd => hp.not_dvd_one (by simpa using hd)
  | m + 1, hlt, hd => by
    rw [Nat.factorial_succ] at hd
    rcases hp.dvd_mul.mp hd with h1 | h2
    · have := Nat.le_of_dvd (Nat.succ_pos m) h1
      omega
    · exact not_prime_dvd_factorial_of_lt hp (by omega) h2

private lemma one_add_X_pow_prime_zmod (p : ℕ) [Fact p.Prime] :
    (1 + X : (ZMod p)[X]) ^ p = 1 + X ^ p := by
  have hp_prime : Nat.Prime p := Fact.out
  have hp_ne0 : p ≠ 0 := hp_prime.ne_zero
  ext k
  rw [one_add_X_pow_coeff_choose, Polynomial.coeff_add, Polynomial.coeff_one,
    Polynomial.coeff_X_pow]
  by_cases hk0 : k = 0
  · subst hk0; simp [hp_ne0.symm]
  · by_cases hkp : k = p
    · subst hkp; simp [hp_ne0]
    · simp only [hk0, hkp, ↓reduceIte, add_zero]
      by_cases hlt : k < p
      · have hdvd : p ∣ p.choose k := by
          have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
          have hfac : p.choose k * k.factorial * (p - k).factorial = p.factorial :=
            Nat.choose_mul_factorial_mul_factorial (le_of_lt hlt)
          have hdvd_p : p ∣ p.choose k * k.factorial * (p - k).factorial :=
            hfac ▸ Nat.dvd_factorial hp_prime.pos le_rfl
          rcases hp_prime.dvd_mul.mp hdvd_p with hd1 | hd2
          · rcases hp_prime.dvd_mul.mp hd1 with hd0 | hdk
            · exact hd0
            · exact False.elim (not_prime_dvd_factorial_of_lt hp_prime hlt hdk)
          · exact False.elim (not_prime_dvd_factorial_of_lt hp_prime (by omega : p - k < p) hd2)
        exact (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
      · rw [Nat.choose_eq_zero_of_lt (by omega : p < k), Nat.cast_zero]

private lemma neg_one_zpow_even {K : Type*} [Field K] (k : ℤ) :
    (-1 : K) ^ (2 * k) = 1 := by
  rw [zpow_mul, show (-1 : K) ^ (2 : ℤ) = 1 by norm_num, one_zpow]

private lemma neg_one_zpow_eq_of_add_even {K : Type*} [Field K] {a b k : ℤ}
    (h : a + b = 2 * k) : (-1 : K) ^ a = (-1 : K) ^ b := by
  have hprod : (-1 : K) ^ a * (-1 : K) ^ b = 1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : K) ≠ 0), h, neg_one_zpow_even]
  have hsq : (-1 : K) ^ b * (-1 : K) ^ b = 1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : K) ≠ 0), ← two_mul, neg_one_zpow_even]
  calc
    (-1 : K) ^ a = ((-1 : K) ^ a * (-1 : K) ^ b) * (-1 : K) ^ b := by
      rw [mul_assoc, hsq, mul_one]
    _ = (-1 : K) ^ b := by rw [hprod, one_mul]

/-! ## Part 1: Kronecker's Product Identity, Gauss Sum Sign, and `g'(1)` -/

section KroneckerAndG1

/-- Kronecker's cyclotomic difference product `∏_{k=1}^n (ζ^k - ζ^{(p-1)k})`. -/
def kroneckerProd {E : Type*} [Field E] (p n : ℕ) (ζ : E) : E :=
  ∏ k ∈ Finset.Icc 1 n, (ζ ^ k - ζ ^ ((p - 1) * k))

private lemma finEquivZMod_apply_val (p : ℕ) [Fact p.Prime] (i : Fin p) :
    ((i.val : ZMod p)).val = i.val := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]

private def finEquivZMod' (p : ℕ) [Fact p.Prime] : Fin p ≃ ZMod p where
  toFun i := (i.val : ZMod p)
  invFun a := ⟨a.val, a.val_lt⟩
  left_inv i := by ext; exact finEquivZMod_apply_val p i
  right_inv a := by simp

lemma gaussTau_eq_sum_range_nat {E : Type*} [Field E] (p : ℕ) [Fact p.Prime] (ζ : E) :
    gaussTau p ζ = ∑ k ∈ Finset.range p, (legendreSym p (k : ℤ) : E) * ζ ^ k := by
  unfold gaussTau chiMod chiK zetaMod
  rw [← Equiv.sum_comp (finEquivZMod' p)]
  have hcongr : (∑ i : Fin p,
      (legendreSym p (((finEquivZMod' p i).val : ℤ)) : E) * ζ ^ (finEquivZMod' p i).val) =
      ∑ i : Fin p, (legendreSym p (i.val : ℤ) : E) * ζ ^ i.val := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hv : (finEquivZMod' p i).val = i.val := finEquivZMod_apply_val p i
    rw [hv]
  rw [hcongr]
  exact Fin.sum_univ_eq_sum_range (fun k : ℕ => (legendreSym p (k : ℤ) : E) * ζ ^ k) p

private lemma prod_univ_erase_zero_eq_Icc {M : Type*} [CommMonoid M] {n : ℕ}
    (f : ℕ → M) :
    ∏ s ∈ Finset.univ.erase (0 : Fin (n + 1)), f s.val = ∏ k ∈ Finset.Icc 1 n, f k := by
  refine Finset.prod_bij (fun s _ => s.val) ?_ ?_ ?_ ?_
  · intro s hs
    have hs0 : s ≠ 0 := Finset.ne_of_mem_erase hs
    have hpos : 0 < s.val := Nat.pos_of_ne_zero fun h => hs0 (Fin.ext h)
    have hlt := s.isLt
    simp only [Finset.mem_Icc]; omega
  · intro s₁ _ s₂ _ h; exact Fin.ext h
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    refine ⟨⟨k, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, rfl⟩
    intro h0; have := congrArg Fin.val h0; dsimp at this; omega
  · intro _ _; rfl

lemma gPoly_deriv_eval_one_eq_Icc {E : Type*} [Field E] [CharZero E] (p n : ℕ) (ζ : E) :
    (derivative (gPoly p n ζ)).eval 1 = ∏ k ∈ Finset.Icc 1 n, (1 - ζ ^ (2 * k)) := by
  have h0 : yiNode p n ζ 0 = 1 := yiNode_zero p n ζ
  have hev := gLagrange_eval_yi p n ζ 0 0
  simp only [↓reduceIte, h0] at hev
  rw [← hev]
  unfold gLagrange
  rw [Polynomial.eval_prod]
  have hcongr : (∏ s ∈ Finset.univ.erase (0 : Fin (n + 1)),
      Polynomial.eval (1 : E) (X - C (yiNode p n ζ s))) =
      ∏ s ∈ Finset.univ.erase (0 : Fin (n + 1)), (1 - ζ ^ (2 * s.val)) := by
    refine Finset.prod_congr rfl fun s _ => ?_
    simp [yiNode, qRoot, pow_mul]
  rw [hcongr]
  exact prod_univ_erase_zero_eq_Icc (fun k => 1 - ζ ^ (2 * k))

lemma gTildePoly_eval_one_eq_Icc {E : Type*} [Field E] [CharZero E] {p n : ℕ} [Fact p.Prime]
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    (gTildePoly p n ζ).eval 1 = ∏ k ∈ Finset.Icc 1 n, (1 - ζ ^ ((p - 1) * (2 * k))) := by
  have hp_pos : 1 ≤ p := (Fact.out : Nat.Prime p).pos
  unfold gTildePoly
  rw [Polynomial.eval_prod]
  have hcongr : (∏ s ∈ Finset.univ.erase (0 : Fin (n + 1)),
      Polynomial.eval (1 : E) (X - C ((yiNode p n ζ s)⁻¹))) =
      ∏ s ∈ Finset.univ.erase (0 : Fin (n + 1)), (1 - ζ ^ ((p - 1) * (2 * s.val))) := by
    refine Finset.prod_congr rfl fun s _ => ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    congr 1
    apply inv_eq_of_mul_eq_one_right
    simp only [yiNode, qRoot]
    calc
      (ζ ^ 2) ^ s.val * ζ ^ ((p - 1) * (2 * s.val))
          = ζ ^ (2 * s.val + (p - 1) * (2 * s.val)) := by rw [← pow_mul, ← pow_add]
      _ = ζ ^ (p * (2 * s.val)) := by rw [add_pred_mul hp_pos]
      _ = 1 := by rw [pow_mul, hζ.pow_eq_one, one_pow]
  rw [hcongr]
  exact prod_univ_erase_zero_eq_Icc (fun k => 1 - ζ ^ ((p - 1) * (2 * k)))

lemma kroneckerProd_sq {E : Type*} [Field E] [CharZero E] {p n : ℕ} [Fact p.Prime]
    (hpn : p = 2 * n + 1) (hn : 1 ≤ n) {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    (kroneckerProd p n ζ) ^ 2 = (-1 : E) ^ n * (p : E) := by
  have hp_pos : 1 ≤ p := (Fact.out : Nat.Prime p).pos
  have hprod_p : (derivative (gPoly p n ζ)).eval 1 * (gTildePoly p n ζ).eval 1 = (p : E) := by
    have h := gPoly_deriv_mul_gTilde_eval hpn hn hζ 0
    simpa [yiNode_zero] using h
  rw [gPoly_deriv_eval_one_eq_Icc, gTildePoly_eval_one_eq_Icc hζ] at hprod_p
  unfold kroneckerProd
  rw [← Finset.prod_pow]
  have hterm : ∀ k ∈ Finset.Icc 1 n,
      (ζ ^ k - ζ ^ ((p - 1) * k)) ^ 2 =
        (-1 : E) * ((1 - ζ ^ (2 * k)) * (1 - ζ ^ ((p - 1) * (2 * k)))) := by
    intro k _
    have h1 : ζ ^ k * ζ ^ ((p - 1) * k) = 1 := by
      rw [← pow_add, add_pred_mul hp_pos, pow_mul, hζ.pow_eq_one, one_pow]
    have h2 : (ζ ^ k) ^ 2 = ζ ^ (2 * k) := by rw [← pow_mul, mul_comm]
    have h3 : (ζ ^ ((p - 1) * k)) ^ 2 = ζ ^ ((p - 1) * (2 * k)) := by
      rw [← pow_mul]; congr 1; ring
    have h4 : ζ ^ (2 * k) * ζ ^ ((p - 1) * (2 * k)) = 1 := by
      rw [← pow_add, add_pred_mul hp_pos, pow_mul, hζ.pow_eq_one, one_pow]
    calc
      (ζ ^ k - ζ ^ ((p - 1) * k)) ^ 2
          = (ζ ^ k) ^ 2 - 2 * (ζ ^ k * ζ ^ ((p - 1) * k)) + (ζ ^ ((p - 1) * k)) ^ 2 := by ring
      _ = ζ ^ (2 * k) - 2 + ζ ^ ((p - 1) * (2 * k)) := by rw [h1, h2, h3]; ring
      _ = (-1 : E) * ((1 - ζ ^ (2 * k)) * (1 - ζ ^ ((p - 1) * (2 * k)))) := by
          rw [mul_sub, sub_mul, sub_mul, h4]; ring
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const,
    Nat.card_Icc, show n + 1 - 1 = n by omega, Finset.prod_mul_distrib, hprod_p]

private lemma one_add_X_pow_coeff_zero_one (R : Type*) [CommRing R] :
    ∀ m : ℕ, ((1 + X : R[X]) ^ m).coeff 0 = 1 ∧ ((1 + X : R[X]) ^ m).coeff 1 = (m : R)
  | 0 => by simp [Polynomial.coeff_one]
  | m + 1 => by
    rcases one_add_X_pow_coeff_zero_one R m with ⟨h0, h1⟩
    rw [pow_succ, mul_add, mul_one]
    refine ⟨?_, ?_⟩
    · rw [Polynomial.coeff_add, h0, Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero,
        mul_zero, add_zero]
    · rw [Polynomial.coeff_add, h1, show (1 : ℕ) = 0 + 1 from rfl,
        Polynomial.coeff_mul_X, h0, Nat.cast_add, Nat.cast_one]

private lemma prod_coeff_zero_vanish_and_card {R : Type*} [CommRing R] {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → R[X]) (hf0 : ∀ a ∈ s, (f a).coeff 0 = 0) :
    (∀ j < s.card, (∏ a ∈ s, f a).coeff j = 0) ∧
      (∏ a ∈ s, f a).coeff s.card = ∏ a ∈ s, (f a).coeff 1 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun j hj => by simp at hj, by simp⟩
  | @insert a t ha ih =>
    have hf_a : (f a).coeff 0 = 0 := hf0 a (Finset.mem_insert_self a t)
    have hf_t : ∀ b ∈ t, (f b).coeff 0 = 0 := fun b hb => hf0 b (Finset.mem_insert_of_mem hb)
    rcases ih hf_t with ⟨ih_lt, ih_eq⟩
    rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, Finset.prod_insert ha]
    refine ⟨?_, ?_⟩
    · intro j hj
      rw [Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun uv huv => ?_
      rw [Finset.mem_antidiagonal] at huv
      by_cases hu0 : uv.1 = 0
      · rw [hu0, hf_a, zero_mul]
      · have hv_lt : uv.2 < t.card := by omega
        rw [ih_lt uv.2 hv_lt, mul_zero]
    · rw [Polynomial.coeff_mul]
      have hmem : ((1 : ℕ), t.card) ∈ Finset.antidiagonal (t.card + 1) := by
        rw [Finset.mem_antidiagonal]; omega
      rw [Finset.sum_eq_single (1, t.card)]
      · simp [ih_eq]
      · intro uv huv hne
        rw [Finset.mem_antidiagonal] at huv
        by_cases hu0 : uv.1 = 0
        · rw [hu0, hf_a, zero_mul]
        · have hu_ge2 : 2 ≤ uv.1 := by
            by_cases hu1 : uv.1 = 1
            · exfalso; apply hne; ext <;> omega
            · omega
          have hv_lt : uv.2 < t.card := by omega
          rw [ih_lt uv.2 hv_lt, mul_zero]
      · intro hnot; exact absurd hmem hnot

private lemma descFactorial_cast_eq_prod {R : Type*} [CommRing R] :
    ∀ (m a : ℕ), ((Nat.descFactorial a m : ℕ) : R) = ∏ j ∈ Finset.range m, ((a : R) - (j : R))
  | 0, _ => by simp
  | m + 1, a => by
    rw [Nat.descFactorial_succ, Nat.cast_mul, descFactorial_cast_eq_prod m a,
      Finset.prod_range_succ, mul_comm]
    by_cases hle : m ≤ a
    · rw [Nat.cast_sub hle]
    · have hlt : a < m := by omega
      have hsub : a - m = 0 := Nat.sub_eq_zero_of_le (le_of_lt hlt)
      rw [hsub, Nat.cast_zero, mul_zero]
      symm
      refine mul_eq_zero_of_left ?_ _
      exact Finset.prod_eq_zero (Finset.mem_range.mpr hlt) (sub_self _)

private lemma factorial_mul_one_add_X_pow_coeff {R : Type*} [CommRing R] (a m : ℕ) :
    (Nat.factorial m : R) * ((1 + X : R[X]) ^ a).coeff m =
      ∏ j ∈ Finset.range m, ((a : R) - (j : R)) := by
  rw [one_add_X_pow_coeff_choose, ← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose]
  exact descFactorial_cast_eq_prod m a

private lemma sum_zmod_pow_eq {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    (m : ℕ) (hm : m ≤ 2 * n) :
    (∑ x : ZMod p, x ^ m) = if m = 2 * n then (-1 : ZMod p) else 0 := by
  by_cases hm0 : m = 0
  · subst hm0
    have hne : 0 ≠ 2 * n := by omega
    simp only [hne, ↓reduceIte, pow_zero, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, mul_one, CharP.cast_eq_zero]
  · by_cases hm_top : m = 2 * n
    · subst hm_top
      simp only [↓reduceIte]
      have h0 : (Finset.univ : Finset (ZMod p)) = insert 0 (Finset.univ.erase 0) := by
        rw [Finset.insert_erase (Finset.mem_univ 0)]
      rw [h0, Finset.sum_insert (Finset.notMem_erase 0 _), zero_pow hm0, zero_add]
      have h1 : ∀ x ∈ Finset.univ.erase (0 : ZMod p), x ^ (2 * n) = 1 := by
        intro x hx
        have hx0 : x ≠ 0 := Finset.ne_of_mem_erase hx
        rw [show 2 * n = p - 1 by omega]
        exact ZMod.pow_card_sub_one_eq_one hx0
      rw [Finset.sum_congr rfl h1, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card,
        nsmul_eq_mul, mul_one, show p - 1 = 2 * n by omega]
      have hp0 : (((2 * n + 1 : ℕ) : ZMod p)) = 0 := by
        rw [← hpn]; exact CharP.cast_eq_zero (ZMod p) p
      push_cast at hp0 ⊢
      linear_combination hp0
    · simp only [hm_top, ↓reduceIte]
      have hm_lt : m < p - 1 := by omega
      rcases IsCyclic.exists_generator (α := (ZMod p)ˣ) with ⟨g, hg⟩
      have hord : orderOf g = p - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
          ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out : Nat.Prime p)]
      have hgm_ne1 : g ^ m ≠ 1 := by
        intro h1
        have hdvd : orderOf g ∣ m := orderOf_dvd_iff_pow_eq_one.mpr h1
        rw [hord] at hdvd
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdvd
        omega
      have hgm_val_ne1 : ((g : ZMod p) ^ m) ≠ 1 := by
        intro hv
        apply hgm_ne1
        ext
        simpa using hv
      have hsum_units : (∑ x : ZMod p, x ^ m) = ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ m := by
        have h0 : (Finset.univ : Finset (ZMod p)) = insert 0 (Finset.univ.erase 0) := by
          rw [Finset.insert_erase (Finset.mem_univ 0)]
        rw [h0, Finset.sum_insert (Finset.notMem_erase 0 _), zero_pow hm0, zero_add]
        symm
        refine Finset.sum_bij (fun u _ => (u : ZMod p)) ?_ ?_ ?_ ?_
        · intro u _; exact Finset.mem_erase.mpr ⟨Units.ne_zero u, Finset.mem_univ _⟩
        · intro u₁ _ u₂ _ h; exact Units.ext h
        · intro x hx
          exact ⟨Units.mk0 x (Finset.ne_of_mem_erase hx), Finset.mem_univ _, rfl⟩
        · intro _ _; rfl
      rw [hsum_units]
      have hmul : ((g : ZMod p) ^ m - 1) * (∑ u : (ZMod p)ˣ, (u : ZMod p) ^ m) = 0 := by
        rw [sub_mul, one_mul, Finset.mul_sum]
        have hbij : (∑ u : (ZMod p)ˣ, (g : ZMod p) ^ m * (u : ZMod p) ^ m) =
            ∑ v : (ZMod p)ˣ, (v : ZMod p) ^ m := by
          refine Finset.sum_bij (fun u _ => g * u) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
          · intro u₁ _ u₂ _ h; exact mul_left_cancel h
          · intro v _; exact ⟨g⁻¹ * v, Finset.mem_univ _, by simp⟩
          · intro u _; simp [mul_pow]
        rw [hbij, sub_self]
      exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hgm_val_ne1)

private lemma prod_Icc_one_eq_factorial {R : Type*} [CommSemiring R] :
    ∀ n : ℕ, ∏ k ∈ Finset.Icc 1 n, (k : R) = (Nat.factorial n : R)
  | 0 => by simp
  | m + 1 => by
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : (m + 1) ∉ Finset.Icc 1 m := by simp
    rw [hIcc, Finset.prod_insert hnot, prod_Icc_one_eq_factorial m, Nat.factorial_succ,
      Nat.cast_mul]

/-- **Kronecker's Cyclotomic Product & Gauss Sum Sign Theorem**:
for every odd prime `p = 2n + 1` (`n ≥ 1`), in Mathlib's `CyclotomicField p ℚ`,
`∏_{k=1}^n (ζ_p^k - ζ_p^{(p-1)k}) = (-1)^n χ(2) τ_p`. -/
theorem kronecker_product_gaussTau {p n : ℕ} [Fact p.Prime]
    (hpn : p = 2 * n + 1) (hn : 1 ≤ n) :
    kroneckerProd p n (cycloZeta p) =
      (-1 : CycloField p) ^ n * chiK (CycloField p) p 2 * gaussTau p (cycloZeta p) := by
  have : CharZero (CycloField p) := inferInstance
  have hζ : IsPrimitiveRoot (cycloZeta p) p := cycloZeta_isPrimitiveRoot p
  have hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
  let P := kroneckerProd p n (cycloZeta p)
  let R := (-1 : CycloField p) ^ n * chiK (CycloField p) p 2 * gaussTau p (cycloZeta p)
  have hsq : P ^ 2 = R ^ 2 := by
    dsimp [P, R]
    rw [kroneckerProd_sq hpn hn hζ]
    have hc2 : chiK (CycloField p) p 2 * chiK (CycloField p) p 2 = 1 :=
      chiK_two_sq (CycloField p) p (by omega : 2 < p)
    have hε : ((-1 : CycloField p) ^ n) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    calc
      (-1 : CycloField p) ^ n * (p : CycloField p)
          = ((-1 : CycloField p) ^ n) ^ 2 *
              (chiK (CycloField p) p 2 * chiK (CycloField p) p 2) *
              (gaussTau p (cycloZeta p)) ^ 2 := by
            rw [hε, hc2, gaussTau_sq hpn hζ]; ring
      _ = ((-1 : CycloField p) ^ n * chiK (CycloField p) p 2 * gaussTau p (cycloZeta p)) ^ 2 := by
            ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with heq | hneg
  · exact heq
  · exfalso
    have hsum_zero : P + R = 0 := by rw [hneg]; ring
    let A_int : ℤ[X] := ∏ k ∈ Finset.Icc 1 n, (X ^ k - X ^ ((p - 1) * k))
    let B_int : ℤ[X] :=
      C ((-1 : ℤ) ^ n * legendreSym p 2) *
        ∑ a ∈ Finset.range p, C (legendreSym p (a : ℤ)) * X ^ a
    have haeval_A : Polynomial.aeval (cycloZeta p) A_int = P := by
      dsimp [A_int, P, kroneckerProd]
      rw [map_prod]
      refine Finset.prod_congr rfl fun k _ => ?_
      simp
    have haeval_B : Polynomial.aeval (cycloZeta p) B_int = R := by
      dsimp [B_int, R]
      rw [map_mul, Polynomial.aeval_C, eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_neg,
        Int.cast_one, map_sum, gaussTau_eq_sum_range_nat]
      unfold chiK
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      simp
    have haeval_zero : Polynomial.aeval (cycloZeta p) (A_int + B_int) = 0 := by
      rw [map_add, haeval_A, haeval_B, hsum_zero]
    have hdvd_cyc : Polynomial.cyclotomic p ℤ ∣ (A_int + B_int) := by
      rw [Polynomial.cyclotomic_eq_minpoly hζ hp_pos]
      exact minpoly.isIntegrallyClosed_dvd (hζ.isIntegral hp_pos) haeval_zero
    have hXp_dvd : (X ^ p - 1 : ℤ[X]) ∣ (X - 1) * (A_int + B_int) := by
      have hmul_cyc : (X - 1 : ℤ[X]) * Polynomial.cyclotomic p ℤ = X ^ p - 1 := by
        rw [Polynomial.cyclotomic_prime (R := ℤ) (p := p), mul_comm]
        exact geom_sum_sub_one (X : ℤ[X]) p
      rcases hdvd_cyc with ⟨Q, hQ⟩
      refine ⟨Q, ?_⟩
      rw [hQ, ← mul_assoc, hmul_cyc]
    let fZMod : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
    let A_mod : (ZMod p)[X] := A_int.map fZMod
    let B_mod : (ZMod p)[X] := B_int.map fZMod
    have hdvd_mod : ((X ^ p - 1 : (ZMod p)[X]).comp (1 + X)) ∣
        (((X - 1 : (ZMod p)[X]) * (A_mod + B_mod)).comp (1 + X)) := by
      rcases hXp_dvd with ⟨Q, hQ⟩
      have hmap := congrArg (fun P : ℤ[X] => (P.map fZMod).comp (1 + X)) hQ
      refine ⟨(Q.map fZMod).comp (1 + X), ?_⟩
      simpa [A_mod, B_mod, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub,
        Polynomial.mul_comp] using hmap
    have hlhs_comp : ((X ^ p - 1 : (ZMod p)[X]).comp (1 + X)) = X ^ p := by
      simp only [Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.one_comp]
      rw [one_add_X_pow_prime_zmod p, add_sub_cancel_left]
    have hrhs_comp : (((X - 1 : (ZMod p)[X]) * (A_mod + B_mod)).comp (1 + X)) =
        X * (A_mod.comp (1 + X) + B_mod.comp (1 + X)) := by
      simp only [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.sub_comp,
        Polynomial.X_comp, Polynomial.one_comp]
      ring
    rw [hlhs_comp, hrhs_comp] at hdvd_mod
    have hcoeff_n_zero : (A_mod.comp (1 + X) + B_mod.comp (1 + X)).coeff n = 0 := by
      rcases hdvd_mod with ⟨R_mod, hR⟩
      have hc := congrArg (fun P : (ZMod p)[X] => P.coeff (n + 1)) hR
      have hl : (X * (A_mod.comp (1 + X) + B_mod.comp (1 + X))).coeff (n + 1) =
          (A_mod.comp (1 + X) + B_mod.comp (1 + X)).coeff n := by
        rw [mul_comm, Polynomial.coeff_mul_X]
      have hr : (X ^ p * R_mod).coeff (n + 1) = 0 := by
        rw [Polynomial.coeff_X_pow_mul']
        have hlt : ¬ (p ≤ n + 1) := by omega
        simp [hlt]
      rw [hl, hr] at hc
      exact hc
    -- Compute `(A_mod.comp (1 + X)).coeff n`
    have hA_coeff : (A_mod.comp (1 + X)).coeff n =
        (2 : ZMod p) ^ n * (Nat.factorial n : ZMod p) := by
      have hA_comp : A_mod.comp (1 + X) =
          ∏ k ∈ Finset.Icc 1 n, ((1 + X : (ZMod p)[X]) ^ k - (1 + X) ^ ((p - 1) * k)) := by
        dsimp [A_mod, A_int]
        rw [Polynomial.map_prod, Polynomial.prod_comp]
        refine Finset.prod_congr rfl fun k _ => ?_
        simp
      rw [hA_comp]
      have hcard : (Finset.Icc 1 n).card = n := by rw [Nat.card_Icc]; omega
      conv_lhs => arg 2; rw [← hcard]
      have hc0 : ∀ k ∈ Finset.Icc 1 n,
          (((1 + X : (ZMod p)[X]) ^ k - (1 + X) ^ ((p - 1) * k))).coeff 0 = 0 := by
        intro k _
        rw [Polynomial.coeff_sub, (one_add_X_pow_coeff_zero_one (ZMod p) k).1,
          (one_add_X_pow_coeff_zero_one (ZMod p) ((p - 1) * k)).1, sub_self]
      rw [(prod_coeff_zero_vanish_and_card (Finset.Icc 1 n) _ hc0).2]
      have hc1 : ∀ k ∈ Finset.Icc 1 n,
          (((1 + X : (ZMod p)[X]) ^ k - (1 + X) ^ ((p - 1) * k))).coeff 1 =
            2 * (k : ZMod p) := by
        intro k _
        rw [Polynomial.coeff_sub, (one_add_X_pow_coeff_zero_one (ZMod p) k).2,
          (one_add_X_pow_coeff_zero_one (ZMod p) ((p - 1) * k)).2, Nat.cast_mul,
          Nat.cast_sub (by omega : 1 ≤ p), CharP.cast_eq_zero (ZMod p) p]
        ring
      rw [Finset.prod_congr rfl hc1, Finset.prod_mul_distrib, Finset.prod_const, hcard,
        prod_Icc_one_eq_factorial]
    -- Compute `(n ! : ZMod p) * (B_mod.comp (1 + X)).coeff n`
    have hB_coeff : (Nat.factorial n : ZMod p) * (B_mod.comp (1 + X)).coeff n =
        (-1 : ZMod p) ^ (n + 1) * (legendreSym p 2 : ZMod p) := by
      have hB_comp : B_mod.comp (1 + X) =
          C ((-1 : ZMod p) ^ n * (legendreSym p 2 : ZMod p)) *
            ∑ a ∈ Finset.range p,
              C (legendreSym p (a : ℤ) : ZMod p) * (1 + X : (ZMod p)[X]) ^ a := by
        dsimp [B_mod, B_int, fZMod]
        rw [Polynomial.map_mul, Polynomial.map_C, eq_intCast, Int.cast_mul, Int.cast_pow,
          Int.cast_neg, Int.cast_one, Polynomial.map_sum, Polynomial.mul_comp, Polynomial.C_comp,
          poly_sum_comp]
        congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        simp
      rw [hB_comp, Polynomial.coeff_C_mul, poly_sum_coeff]
      simp_rw [Polynomial.coeff_C_mul]
      rw [← mul_assoc, mul_comm (Nat.factorial n : ZMod p) _, mul_assoc, Finset.mul_sum]
      have hsum_term : (∑ a ∈ Finset.range p,
          (Nat.factorial n : ZMod p) *
            ((legendreSym p (a : ℤ) : ZMod p) * ((1 + X : (ZMod p)[X]) ^ a).coeff n)) =
          ∑ x : ZMod p,
            (X ^ n * ∏ j ∈ Finset.range n, (X - C (j : ZMod p))).eval x := by
        rw [← Fin.sum_univ_eq_sum_range, ← Equiv.sum_comp (finEquivZMod' p).symm]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hv : ((finEquivZMod' p).symm x).val = x.val := rfl
        rw [hv, legendreSym.eq_pow p (x.val : ℤ), show p / 2 = n by omega,
          Int.cast_natCast, ZMod.natCast_zmod_val]
        have hfac := factorial_mul_one_add_X_pow_coeff (R := ZMod p) x.val n
        rw [ZMod.natCast_zmod_val] at hfac
        calc
          (Nat.factorial n : ZMod p) * (x ^ n * ((1 + X : (ZMod p)[X]) ^ x.val).coeff n)
              = x ^ n * ((Nat.factorial n : ZMod p) * ((1 + X : (ZMod p)[X]) ^ x.val).coeff n) := by
                ring
          _ = x ^ n * ∏ j ∈ Finset.range n, (x - (j : ZMod p)) := by rw [hfac]
          _ = (X ^ n * ∏ j ∈ Finset.range n, (X - C (j : ZMod p))).eval x := by
                simp [Polynomial.eval_prod]
      rw [hsum_term]
      let P_fall : (ZMod p)[X] := X ^ n * ∏ j ∈ Finset.range n, (X - C (j : ZMod p))
      have hP_monic : P_fall.Monic :=
        (Polynomial.monic_X_pow n).mul (prod_X_sub_C_monic (Finset.range n) (fun j : ℕ => (j : ZMod p)))
      have hP_deg : P_fall.natDegree = 2 * n := by
        dsimp [P_fall]
        rw [(Polynomial.monic_X_pow n).natDegree_mul
          (prod_X_sub_C_monic (Finset.range n) (fun j : ℕ => (j : ZMod p))),
          Polynomial.natDegree_X_pow, prod_X_sub_C_natDegree, Finset.card_range, two_mul]
      have hP_eval_sum : (∑ x : ZMod p, P_fall.eval x) = -1 := by
        have hexp : ∀ x : ZMod p,
            P_fall.eval x = ∑ m ∈ Finset.range (2 * n + 1), P_fall.coeff m * x ^ m := fun x =>
          Polynomial.eval_eq_sum_range' (by omega : P_fall.natDegree < 2 * n + 1) x
        simp_rw [hexp]
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum]
        rw [Finset.sum_eq_single (2 * n)]
        · rw [sum_zmod_pow_eq hpn hn (2 * n) le_rfl]
          simp only [↓reduceIte]
          have hlc : P_fall.coeff (2 * n) = 1 := by
            rw [← hP_deg]; exact hP_monic.leadingCoeff
          rw [hlc, one_mul]
        · intro m hm hne
          have hle : m ≤ 2 * n := by rw [Finset.mem_range] at hm; omega
          rw [sum_zmod_pow_eq hpn hn m hle]
          simp [hne]
        · intro hnot
          exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self (2 * n))) hnot
      change ((-1 : ZMod p) ^ n * (legendreSym p 2 : ZMod p)) * (∑ x : ZMod p, P_fall.eval x) = _
      rw [hP_eval_sum, pow_succ]
      ring
    -- Combine via Euler's criterion for `2^n` and Wilson's half-factorial square
    have hfac_sq : (Nat.factorial n : ZMod p) ^ 2 = (-1 : ZMod p) ^ (n + 1) := by
      have hodd : Odd p := ⟨n, hpn⟩
      have hw := ZMod.factorial_eq_neg_one_pow_mul_half_factorial_sq (p := p) hodd
      rw [ZMod.wilsons_lemma p, show (p - 1) / 2 = n by omega] at hw
      have hε : (-1 : ZMod p) ^ n * (-1 : ZMod p) ^ n = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      calc
        (Nat.factorial n : ZMod p) ^ 2
            = (-1 : ZMod p) ^ n * ((-1 : ZMod p) ^ n * (Nat.factorial n : ZMod p) ^ 2) := by
              rw [← mul_assoc, hε, one_mul]
        _ = (-1 : ZMod p) ^ n * (-1 : ZMod p) := by rw [← hw]
        _ = (-1 : ZMod p) ^ (n + 1) := (pow_succ _ _).symm
    have h2_pow : (2 : ZMod p) ^ n = (legendreSym p 2 : ZMod p) := by
      have he := legendreSym.eq_pow p 2
      rw [show p / 2 = n by omega] at he
      simpa using he.symm
    have hcomb : (Nat.factorial n : ZMod p) *
        (A_mod.comp (1 + X) + B_mod.comp (1 + X)).coeff n =
        2 * (-1 : ZMod p) ^ (n + 1) * (legendreSym p 2 : ZMod p) := by
      rw [Polynomial.coeff_add, mul_add, hA_coeff, hB_coeff, h2_pow]
      calc
        (Nat.factorial n : ZMod p) * ((legendreSym p 2 : ZMod p) * (Nat.factorial n : ZMod p)) +
            (-1 : ZMod p) ^ (n + 1) * (legendreSym p 2 : ZMod p)
            = (Nat.factorial n : ZMod p) ^ 2 * (legendreSym p 2 : ZMod p) +
                (-1 : ZMod p) ^ (n + 1) * (legendreSym p 2 : ZMod p) := by ring
        _ = 2 * (-1 : ZMod p) ^ (n + 1) * (legendreSym p 2 : ZMod p) := by rw [hfac_sq]; ring
    rw [hcoeff_n_zero, mul_zero] at hcomb
    have h2_ne : (2 : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
      have := Nat.le_of_dvd (by decide : 0 < 2) hdvd
      omega
    have hsign_ne : (-1 : ZMod p) ^ (n + 1) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    have hleg_ne : (legendreSym p 2 : ZMod p) ≠ 0 := by
      have hsq : (legendreSym p 2 : ZMod p) * (legendreSym p 2 : ZMod p) = 1 :=
        chiK_two_sq (ZMod p) p (by omega : 2 < p)
      intro h0; rw [h0, mul_zero] at hsq; exact zero_ne_one hsq
    exact mul_ne_zero (mul_ne_zero h2_ne hsign_ne) hleg_ne hcomb.symm

/-- Universal cyclotomic evaluation of `g'(1)` in `CyclotomicField p ℚ`. -/
theorem gPoly_deriv_eval_one_cyclo {p n : ℕ} [Fact p.Prime]
    (hpn : p = 2 * n + 1) (hn : 1 ≤ n) :
    (derivative (gPoly p n (cycloZeta p))).eval 1 =
      chiK (CycloField p) p 2 * gaussTau p (cycloZeta p) *
        ∏ k ∈ Finset.Icc 1 n, (cycloZeta p) ^ k := by
  have : CharZero (CycloField p) := inferInstance
  have hζ : IsPrimitiveRoot (cycloZeta p) p := cycloZeta_isPrimitiveRoot p
  rw [gPoly_deriv_eval_one_eq_Icc]
  have hfac : ∀ k ∈ Finset.Icc 1 n,
      (1 - (cycloZeta p) ^ (2 * k)) =
        (-1 : CycloField p) * (cycloZeta p) ^ k *
          ((cycloZeta p) ^ k - (cycloZeta p) ^ ((p - 1) * k)) := by
    intro k _
    have h1 : (cycloZeta p) ^ k * (cycloZeta p) ^ ((p - 1) * k) = 1 := by
      rw [← pow_add, add_pred_mul (by omega : 1 ≤ p), pow_mul, hζ.pow_eq_one, one_pow]
    have h2 : (cycloZeta p) ^ k * (cycloZeta p) ^ k = (cycloZeta p) ^ (2 * k) := by
      rw [← pow_add, two_mul]
    linear_combination -h1 + h2
  rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_const, Nat.card_Icc, show n + 1 - 1 = n by omega]
  change (-1 : CycloField p) ^ n * (∏ k ∈ Finset.Icc 1 n, (cycloZeta p) ^ k) *
      kroneckerProd p n (cycloZeta p) = _
  rw [kronecker_product_gaussTau hpn hn]
  have hε : (-1 : CycloField p) ^ n * (-1 : CycloField p) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc
    (-1 : CycloField p) ^ n * (∏ k ∈ Finset.Icc 1 n, (cycloZeta p) ^ k) *
        ((-1 : CycloField p) ^ n * chiK (CycloField p) p 2 * gaussTau p (cycloZeta p))
        = ((-1 : CycloField p) ^ n * (-1 : CycloField p) ^ n) *
            chiK (CycloField p) p 2 * gaussTau p (cycloZeta p) *
            ∏ k ∈ Finset.Icc 1 n, (cycloZeta p) ^ k := by ring
    _ = _ := by rw [hε, one_mul]

lemma DeltaVal_eq_prod_chi_mul_prod_pow {E : Type*} [Field E] [CharZero E]
    {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (ζ : E) :
    DeltaVal p n ζ =
      (∏ k ∈ Finset.Icc 1 n, chiK E p (k : ℤ)) * (∏ k ∈ Finset.Icc 1 n, ζ ^ k) := by
  unfold DeltaVal
  rw [← Finset.mul_prod_erase Finset.univ (aiNode p n ζ) (Finset.mem_univ 0),
    aiNode_zero, one_mul]
  have hcongr : (∏ s ∈ Finset.univ.erase (0 : Fin (n + 1)), aiNode p n ζ s) =
      ∏ s ∈ Finset.univ.erase (0 : Fin (n + 1)), (chiK E p (s.val : ℤ) * ζ ^ s.val) := by
    refine Finset.prod_congr rfl fun s hs => aiNode_of_ne_zero hpn ζ (Finset.ne_of_mem_erase hs)
  rw [hcongr, prod_univ_erase_zero_eq_Icc (fun k => chiK E p (k : ℤ) * ζ ^ k),
    Finset.prod_mul_distrib]

/-- Half-interval character sum and product decomposition over `{1, ..., n}`:
splitting into quadratic residues and nonresidues relates `∑_{k=1}^n χ(k)` and `∏_{k=1}^n χ(k)`. -/
lemma half_interval_chi_sum_and_prod {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) :
    ∃ ν : ℕ, ν ≤ n ∧
      (∑ k ∈ Finset.Icc 1 n, legendreSym p (k : ℤ)) = (n : ℤ) - 2 * (ν : ℤ) ∧
      (∏ k ∈ Finset.Icc 1 n, legendreSym p (k : ℤ)) = (-1 : ℤ) ^ ν := by
  let Rset := (Finset.Icc 1 n).filter (fun k : ℕ => legendreSym p (k : ℤ) = 1)
  let Nset := (Finset.Icc 1 n).filter (fun k : ℕ => legendreSym p (k : ℤ) ≠ 1)
  have hdisj : Disjoint Rset Nset := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    exact (Finset.mem_filter.mp hk2).2 (Finset.mem_filter.mp hk1).2
  have hunion : Rset ∪ Nset = Finset.Icc 1 n := Finset.filter_union_filter_not_eq _ _
  have hN_eq : ∀ k ∈ Nset, legendreSym p (k : ℤ) = -1 := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    have hk_ne0 : ((k : ℤ) : ZMod p) ≠ 0 := by
      intro h0
      rw [Int.cast_natCast] at h0
      have hdvd : p ∣ k := (ZMod.natCast_eq_zero_iff k p).mp h0
      have := Nat.le_of_dvd (by omega : 0 < k) hdvd
      omega
    rcases legendreSym.eq_one_or_neg_one p hk_ne0 with h1 | hm1
    · exact absurd h1 hk.2
    · exact hm1
  have hcard : Rset.card + Nset.card = n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Nat.card_Icc]
    omega
  refine ⟨Nset.card, by omega, ?_, ?_⟩
  · rw [← hunion, Finset.sum_union hdisj,
      Finset.sum_congr rfl (fun k hk => (Finset.mem_filter.mp hk).2),
      Finset.sum_congr rfl hN_eq]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg]
    have hcard_int : (Rset.card : ℤ) + (Nset.card : ℤ) = (n : ℤ) := by exact_mod_cast hcard
    linarith
  · rw [← hunion, Finset.prod_union hdisj,
      Finset.prod_congr rfl (fun k hk => (Finset.mem_filter.mp hk).2),
      Finset.prod_congr rfl hN_eq, Finset.prod_const_one, one_mul, Finset.prod_const]

lemma legendreSym_two_mod1 {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hp1 : p % 4 = 1) :
    legendreSym p 2 = (-1 : ℤ) ^ (n / 2) := by
  have hp_ne2 : p ≠ 2 := by omega
  have h2_ne0 : ((2 : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : (p : ℤ) ∣ 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp h0
    have hle := Int.le_of_dvd (by decide : (0 : ℤ) < 2) hdvd
    have hp2 := (Fact.out : Nat.Prime p).two_le
    omega
  have hp8 : p % 8 = 1 ∨ p % 8 = 5 := by omega
  rcases hp8 with hp8_1 | hp8_5
  · have hsq : IsSquare (2 : ZMod p) := (ZMod.exists_sq_eq_two_iff hp_ne2).mpr (Or.inl hp8_1)
    have hleg : legendreSym p 2 = 1 := (legendreSym.eq_one_iff p h2_ne0).mpr (by simpa using hsq)
    have hexp : n / 2 = 2 * (p / 8) := by omega
    rw [hleg, hexp, pow_mul, neg_one_sq, one_pow]
  · have hnsq : ¬ IsSquare (2 : ZMod p) := by
      rw [ZMod.exists_sq_eq_two_iff hp_ne2]; omega
    have hleg : legendreSym p 2 = -1 := (legendreSym.eq_neg_one_iff p).mpr (by simpa using hnsq)
    have hexp : n / 2 = 2 * (p / 8) + 1 := by omega
    rw [hleg, hexp, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]

/-- For `p = 2n + 1 ≡ 1 (mod 4)`, `∑_{k=1}^n χ(k) = 0` and `∏_{k=1}^n χ(k) = (-1)^(n/2) = χ(2)`. -/
lemma prod_half_legendreSym_mod1 {p n : ℕ} [Fact p.Prime]
    (hpn : p = 2 * n + 1) (hp1 : p % 4 = 1) :
    (∑ k ∈ Finset.Icc 1 n, legendreSym p (k : ℤ)) = 0 ∧
    (∏ k ∈ Finset.Icc 1 n, legendreSym p (k : ℤ)) = (-1 : ℤ) ^ (n / 2) ∧
    (∏ k ∈ Finset.Icc 1 n, legendreSym p (k : ℤ)) = legendreSym p 2 := by
  have hsum_all : (∑ k ∈ Finset.Icc 1 (2 * n), legendreSym p (k : ℤ)) = 0 := by
    have hz : (∑ a : ZMod p, chiMod ℤ p a) = 0 := sum_chiMod_int_eq_zero hpn
    have h0 : (Finset.univ : Finset (ZMod p)) = insert 0 (Finset.univ.erase 0) := by
      rw [Finset.insert_erase (Finset.mem_univ 0)]
    rw [h0, Finset.sum_insert (Finset.notMem_erase 0 _), chiMod_int_zero p, zero_add] at hz
    have hbij : (∑ k ∈ Finset.Icc 1 (2 * n), legendreSym p (k : ℤ)) =
        ∑ a ∈ Finset.univ.erase (0 : ZMod p), chiMod ℤ p a := by
      refine Finset.sum_bij (fun k _ => (k : ZMod p)) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro h0k
        have hdvd := (ZMod.natCast_eq_zero_iff k p).mp h0k
        have := Nat.le_of_dvd (by omega : 0 < k) hdvd
        omega
      · intro k₁ hk₁ k₂ hk₂ h
        simp only [Finset.mem_Icc] at hk₁ hk₂
        have hv := congrArg ZMod.val h
        rw [ZMod.val_natCast, ZMod.val_natCast,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
        exact hv
      · intro a ha
        have ha0 : a ≠ 0 := Finset.ne_of_mem_erase ha
        have hpos : 0 < a.val := Nat.pos_of_ne_zero fun h => ha0 ((ZMod.val_eq_zero _).mp h)
        have hlt := a.val_lt
        exact ⟨a.val, by simp only [Finset.mem_Icc]; omega, ZMod.natCast_zmod_val a⟩
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        unfold chiMod chiK
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        simp
    rw [hbij, hz]
  have hpart : Finset.Icc 1 (2 * n) = Finset.Icc 1 n ∪ Finset.Icc (n + 1) (2 * n) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 n) (Finset.Icc (n + 1) (2 * n)) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2; simp only [Finset.mem_Icc] at hk1 hk2; omega
  rw [hpart, Finset.sum_union hdisj] at hsum_all
  have hrefl : (∑ k ∈ Finset.Icc (n + 1) (2 * n), legendreSym p (k : ℤ)) =
      ∑ i ∈ Finset.Icc 1 n, legendreSym p (i : ℤ) := by
    refine Finset.sum_bij (fun k _ => p - k) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ h; simp only [Finset.mem_Icc] at hk₁ hk₂; omega
    · intro i hi; simp only [Finset.mem_Icc] at hi
      exact ⟨p - i, by simp only [Finset.mem_Icc]; omega, by omega⟩
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      have hpk : ((p - k : ℕ) : ℤ) = (p : ℤ) - (k : ℤ) := by omega
      have hmod : (((p : ℤ) - (k : ℤ) : ℤ) : ZMod p) = ((-(k : ℤ) : ℤ) : ZMod p) := by simp
      have h1 : chiK ℤ p ((p - k : ℕ) : ℤ) = chiK ℤ p (k : ℤ) := by
        rw [hpk, chiK_mod ℤ p _ _ hmod, chiK_neg_mod1 ℤ p hp1]
      simpa [chiK] using h1.symm
  rw [hrefl] at hsum_all
  have hsum0 : (∑ k ∈ Finset.Icc 1 n, legendreSym p (k : ℤ)) = 0 := by omega
  rcases half_interval_chi_sum_and_prod hpn with ⟨ν, _, hsum_ν, hprod_ν⟩
  have hν : ν = n / 2 := by omega
  rw [hν] at hprod_ν
  exact ⟨hsum0, hprod_ν, hprod_ν.trans (legendreSym_two_mod1 hpn hp1).symm⟩

/-- Unconditional proof of `ToeplitzG1Mod1`: `g'(1) = τ_p Δ` for every `p = 2n + 1 ≡ 1 (mod 4)`. -/
theorem toeplitzG1Mod1_unconditional {p n : ℕ} [Fact p.Prime]
    (hpn : p = 2 * n + 1) (hn : 1 ≤ n) (hp1 : p % 4 = 1) :
    ToeplitzG1Mod1 p n (cycloZeta p) := by
  have : CharZero (CycloField p) := inferInstance
  unfold ToeplitzG1Mod1
  rw [gPoly_deriv_eval_one_cyclo hpn hn, DeltaVal_eq_prod_chi_mul_prod_pow hpn]
  have hchi_prod : (∏ k ∈ Finset.Icc 1 n, chiK (CycloField p) p (k : ℤ)) =
      chiK (CycloField p) p 2 := by
    have hint := (prod_half_legendreSym_mod1 hpn hp1).2.2
    have hcast := congrArg (Int.cast : ℤ → CycloField p) hint
    rw [Int.cast_prod] at hcast
    simpa [chiK] using hcast
  rw [hchi_prod]
  ring

/-- Class-number parity sign `η_p = -∏_{k=1}^n χ(k) ∈ {±1}` for `p = 2n + 1 ≡ 3 (mod 4)`. -/
def etaP (p n : ℕ) [Fact p.Prime] : ℚ :=
  - ∏ k ∈ Finset.Icc 1 n, chiK ℚ p (k : ℤ)

lemma etaP_sq {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) :
    (etaP p n) ^ 2 = 1 := by
  rcases half_interval_chi_sum_and_prod hpn with ⟨ν, _, _, hprod⟩
  have hcast : (∏ k ∈ Finset.Icc 1 n, chiK ℚ p (k : ℤ)) = (-1 : ℚ) ^ ν := by
    have hc := congrArg (Int.cast : ℤ → ℚ) hprod
    rw [Int.cast_prod] at hc
    simpa [chiK] using hc
  unfold etaP
  rw [hcast, neg_sq, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]

/-- Unconditional proof of `ToeplitzG1Mod3`: `g'(1) = -η_p χ(2) τ_p Δ` for `p ≡ 3 (mod 4)`. -/
theorem toeplitzG1Mod3_unconditional {p n : ℕ} [Fact p.Prime]
    (hpn : p = 2 * n + 1) (hn : 1 ≤ n) :
    ToeplitzG1Mod3 p n (cycloZeta p) (etaP p n) := by
  have : CharZero (CycloField p) := inferInstance
  unfold ToeplitzG1Mod3
  rw [gPoly_deriv_eval_one_cyclo hpn hn, DeltaVal_eq_prod_chi_mul_prod_pow hpn]
  have hprod_eq : (∏ k ∈ Finset.Icc 1 n, chiK (CycloField p) p (k : ℤ)) =
      -(etaP p n : CycloField p) := by
    unfold etaP
    push_cast
    simp [chiK]
  have heta_sq : (etaP p n : CycloField p) ^ 2 = 1 := by
    exact_mod_cast etaP_sq hpn
  rw [hprod_eq]
  calc
    chiK (CycloField p) p 2 * gaussTau p (cycloZeta p) *
        ∏ k ∈ Finset.Icc 1 n, (cycloZeta p) ^ k
        = (etaP p n : CycloField p) ^ 2 * chiK (CycloField p) p 2 *
            gaussTau p (cycloZeta p) * ∏ k ∈ Finset.Icc 1 n, (cycloZeta p) ^ k := by
          rw [heta_sq, one_mul]
    _ = -(etaP p n : CycloField p) * chiK (CycloField p) p 2 * gaussTau p (cycloZeta p) *
          (-(etaP p n : CycloField p) * ∏ k ∈ Finset.Icc 1 n, (cycloZeta p) ^ k) := by
          ring

/-- Algebraic Dirichlet class-number invariant `h(-p) = (∑_{k=1}^n χ(k)) / (2 - χ(2))`
for `p = 2n + 1 > 3` with `p ≡ 3 (mod 4)`. -/
def classNumNegP (p n : ℕ) [Fact p.Prime] : ℤ :=
  (∑ i ∈ Finset.Icc 1 n, chi p (i : ℤ)) / (2 - chi p 2)

/-- For `p = 2n + 1 ≡ 3 (mod 4)` (`n ≥ 2`), `classNumNegP p n` divides `∑_{i=1}^n χ(i)` exactly,
is an odd integer `2m + 1`, satisfies `(-1)^m = etaP p n`, and evaluates the quadratic residue sum
`∑_{a ∈ R} a.val = p * ((n - classNumNegP p n) / 2)`. -/
theorem classNumNegP_props_mod3 {p n : ℕ} [Fact p.Prime]
    (hpn : p = 2 * n + 1) (hn : 2 ≤ n) (hp3 : p % 4 = 3) :
    (2 - chi p 2) * classNumNegP p n = (∑ i ∈ Finset.Icc 1 n, chi p (i : ℤ)) ∧
    (∃ m : ℤ, classNumNegP p n = 2 * m + 1 ∧ (-1 : ℚ) ^ m = etaP p n) ∧
    (∃ M : ℤ, 2 * M = (n : ℤ) - classNumNegP p n ∧
      (∑ a ∈ resFinset p, (a.val : ℤ)) = (p : ℤ) * M ∧
      (-1 : ℚ) ^ ((n / 2 : ℕ) : ℤ) * (-1 : ℚ) ^ M = etaP p n) := by
  have hp_ge7 : 7 ≤ p := by omega
  have hp_ne2 : p ≠ 2 := by omega
  have h2_ne0 : ((2 : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : (p : ℤ) ∣ 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp h0
    have := Int.le_of_dvd (by decide : (0 : ℤ) < 2) hdvd
    omega
  have hdir := dirichlet_half_interval_sum p n hpn hp3
  let Shalf : ℤ := ∑ i ∈ Finset.Icc 1 n, chi p (i : ℤ)
  let S1 : ℤ := ∑ k ∈ Finset.Icc 1 (2 * n), (k : ℤ) * chi p (k : ℤ)
  change (2 - chi p 2) * S1 = -(p : ℤ) * Shalf at hdir
  have hdvd : (2 - chi p 2) ∣ Shalf := by
    have hp8 : p % 8 = 3 ∨ p % 8 = 7 := by omega
    rcases hp8 with hp8_3 | hp8_7
    · have hnsq : ¬ IsSquare (2 : ZMod p) := by
        rw [ZMod.exists_sq_eq_two_iff hp_ne2]; omega
      have hleg : chi p 2 = -1 := by
        unfold chi; exact (legendreSym.eq_neg_one_iff p).mpr (by simpa using hnsq)
      rw [hleg] at hdir ⊢
      norm_num at hdir ⊢
      have hdvd_pS : (3 : ℤ) ∣ (p : ℤ) * Shalf := ⟨-S1, by linarith⟩
      have hcop : IsCoprime (3 : ℤ) (p : ℤ) := by
        have hndvd : ¬ (3 ∣ p) := by
          intro h3
          rcases (Fact.out : Nat.Prime p).eq_one_or_self_of_dvd 3 h3 with h1 | hself <;> omega
        exact (Prime.coprime_iff_not_dvd Int.prime_three).mpr (Int.natCast_dvd_natCast.not.mpr hndvd)
      exact hcop.dvd_of_dvd_mul_left hdvd_pS
    · have hsq : IsSquare (2 : ZMod p) :=
        (ZMod.exists_sq_eq_two_iff hp_ne2).mpr (Or.inr hp8_7)
      have hleg : chi p 2 = 1 := by
        unfold chi; exact (legendreSym.eq_one_iff p h2_ne0).mpr (by simpa using hsq)
      rw [hleg]; norm_num
  have hmul_class : (2 - chi p 2) * classNumNegP p n = Shalf := by
    unfold classNumNegP
    exact Int.mul_ediv_cancel' hdvd
  have h2c_ne : (2 - chi p 2) ≠ 0 := by
    have hc2 : chi p 2 = 1 ∨ chi p 2 = -1 := by
      unfold chi; exact legendreSym.eq_one_or_neg_one p h2_ne0
    rcases hc2 with h1 | hm1 <;> omega
  have hS1_eq : S1 = -(p : ℤ) * classNumNegP p n := by
    apply mul_left_cancel₀ h2c_ne
    calc
      (2 - chi p 2) * S1 = -(p : ℤ) * Shalf := hdir
      _ = -(p : ℤ) * ((2 - chi p 2) * classNumNegP p n) := by rw [hmul_class]
      _ = (2 - chi p 2) * (-(p : ℤ) * classNumNegP p n) := by ring
  rcases half_interval_chi_sum_and_prod hpn with ⟨ν, hν_le, hsum_ν, hprod_ν⟩
  have hShalf_eq : Shalf = (n : ℤ) - 2 * (ν : ℤ) := hsum_ν
  have heta_eq : etaP p n = (-1 : ℚ) ^ (ν + 1) := by
    unfold etaP
    have hc : (∏ k ∈ Finset.Icc 1 n, chiK ℚ p (k : ℤ)) = (-1 : ℚ) ^ ν := by
      have hcast := congrArg (Int.cast : ℤ → ℚ) hprod_ν
      rw [Int.cast_prod] at hcast
      simpa [chiK] using hcast
    rw [hc, pow_succ]
    ring
  have hodd_eta : ∃ m : ℤ, classNumNegP p n = 2 * m + 1 ∧ (-1 : ℚ) ^ m = etaP p n := by
    have hp8 : p % 8 = 3 ∨ p % 8 = 7 := by omega
    rcases hp8 with hp8_3 | hp8_7
    · have hnsq : ¬ IsSquare (2 : ZMod p) := by
        rw [ZMod.exists_sq_eq_two_iff hp_ne2]; omega
      have hleg : chi p 2 = -1 := by
        unfold chi; exact (legendreSym.eq_neg_one_iff p).mpr (by simpa using hnsq)
      have h3h : 3 * classNumNegP p n = (n : ℤ) - 2 * (ν : ℤ) := by
        rw [← hShalf_eq, ← hmul_class, hleg]; ring
      have hn4 : (n : ℤ) = 4 * ((n / 4 : ℕ) : ℤ) + 1 := by omega
      have h_odd : ∃ m : ℤ, classNumNegP p n = 2 * m + 1 := by
        rcases Int.even_or_odd (classNumNegP p n) with ⟨m, hm⟩ | ⟨m, hm⟩
        · exfalso; omega
        · exact ⟨m, hm⟩
      rcases h_odd with ⟨m, hm⟩
      refine ⟨m, hm, ?_⟩
      have hpar : m + ((ν + 1 : ℕ) : ℤ) = 2 * (((n / 4 : ℕ) : ℤ) - m) := by omega
      rw [heta_eq, ← zpow_natCast (-1 : ℚ) (ν + 1)]
      exact neg_one_zpow_eq_of_add_even hpar
    · have hsq : IsSquare (2 : ZMod p) :=
        (ZMod.exists_sq_eq_two_iff hp_ne2).mpr (Or.inr hp8_7)
      have hleg : chi p 2 = 1 := by
        unfold chi; exact (legendreSym.eq_one_iff p h2_ne0).mpr (by simpa using hsq)
      have h1h : classNumNegP p n = (n : ℤ) - 2 * (ν : ℤ) := by
        have := hmul_class; rw [hleg, hShalf_eq] at this; linarith
      have hn4 : (n : ℤ) = 4 * ((n / 4 : ℕ) : ℤ) + 3 := by omega
      let m : ℤ := 2 * ((n / 4 : ℕ) : ℤ) + 1 - (ν : ℤ)
      have hm : classNumNegP p n = 2 * m + 1 := by dsimp [m]; omega
      refine ⟨m, hm, ?_⟩
      have hpar : m + ((ν + 1 : ℕ) : ℤ) = 2 * (((n / 4 : ℕ) : ℤ) + 1) := by dsimp [m]; omega
      rw [heta_eq, ← zpow_natCast (-1 : ℚ) (ν + 1)]
      exact neg_one_zpow_eq_of_add_even hpar
  rcases hodd_eta with ⟨m, hm, heta_m⟩
  refine ⟨hmul_class, ⟨m, hm, heta_m⟩, ?_⟩
  let q : ℕ := n / 2
  have hn_odd : (n : ℤ) = 2 * (q : ℤ) + 1 := by dsimp [q]; omega
  let M : ℤ := (q : ℤ) - m
  have h2M : 2 * M = (n : ℤ) - classNumNegP p n := by dsimp [M]; omega
  refine ⟨M, h2M, ?_, ?_⟩
  · -- Compute `2 * ∑_{a ∈ R} a.val = n * p + S1 = p * (n - classNumNegP)`
    have htot : (∑ k ∈ Finset.Icc 1 (2 * n), (k : ℤ)) = (n : ℤ) * (p : ℤ) := by
      have h2 := sum_Icc_mul_two (2 * n)
      have hp_int : (p : ℤ) = ((2 * n : ℕ) : ℤ) + 1 := by exact_mod_cast hpn
      rw [← hp_int] at h2
      push_cast at h2
      linarith
    have hres_sum : 2 * (∑ a ∈ resFinset p, (a.val : ℤ)) =
        (∑ k ∈ Finset.Icc 1 (2 * n), (k : ℤ)) + S1 := by
      dsimp [S1]
      rw [← Finset.sum_add_distrib]
      have hbij : (∑ k ∈ Finset.Icc 1 (2 * n), ((k : ℤ) + (k : ℤ) * chi p (k : ℤ))) =
          ∑ a ∈ Finset.univ.erase (0 : ZMod p),
            ((a.val : ℤ) + (a.val : ℤ) * chiMod ℤ p a) := by
        refine Finset.sum_bij (fun k _ => (k : ZMod p)) ?_ ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_Icc] at hk
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
          intro h0k
          have hdvd0 := (ZMod.natCast_eq_zero_iff k p).mp h0k
          have := Nat.le_of_dvd (by omega : 0 < k) hdvd0
          omega
        · intro k₁ hk₁ k₂ hk₂ h
          simp only [Finset.mem_Icc] at hk₁ hk₂
          have hv := congrArg ZMod.val h
          rw [ZMod.val_natCast, ZMod.val_natCast,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
          exact hv
        · intro a ha
          have ha0 : a ≠ 0 := Finset.ne_of_mem_erase ha
          have hpos : 0 < a.val := Nat.pos_of_ne_zero fun h => ha0 ((ZMod.val_eq_zero _).mp h)
          have hlt := a.val_lt
          exact ⟨a.val, by simp only [Finset.mem_Icc]; omega, ZMod.natCast_zmod_val a⟩
        · intro k hk
          simp only [Finset.mem_Icc] at hk
          have hv : ((k : ZMod p)).val = k := by
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
          rw [hv]
          unfold chiMod chiK chi
          rw [hv]
          simp
      rw [hbij]
      have hunion : Finset.univ.erase (0 : ZMod p) = resFinset p ∪ nonresFinset p := by
        ext a
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union]
        constructor
        · intro ha0
          rcases chiMod_eq_one_or_neg_one p ha0 with h1 | hm1
          · exact Or.inl ((mem_resFinset_iff p a).mpr ⟨ha0, h1⟩)
          · exact Or.inr ((mem_nonresFinset_iff p a).mpr ⟨ha0, hm1⟩)
        · rintro (hr | hn')
          · exact ((mem_resFinset_iff p a).mp hr).1
          · exact ((mem_nonresFinset_iff p a).mp hn').1
      have hdisj_RN : Disjoint (resFinset p) (nonresFinset p) := by
        rw [Finset.disjoint_left]
        intro a hr hn'
        have h1 := ((mem_resFinset_iff p a).mp hr).2
        have hm1 := ((mem_nonresFinset_iff p a).mp hn').2
        omega
      rw [hunion, Finset.sum_union hdisj_RN]
      have hR : (∑ a ∈ resFinset p, ((a.val : ℤ) + (a.val : ℤ) * chiMod ℤ p a)) =
          2 * (∑ a ∈ resFinset p, (a.val : ℤ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [((mem_resFinset_iff p a).mp ha).2]
        ring
      have hN : (∑ b ∈ nonresFinset p, ((b.val : ℤ) + (b.val : ℤ) * chiMod ℤ p b)) = 0 := by
        refine Finset.sum_eq_zero fun b hb => ?_
        rw [((mem_nonresFinset_iff p b).mp hb).2]
        ring
      rw [hR, hN, add_zero]
    have h2 : 2 * (∑ a ∈ resFinset p, (a.val : ℤ)) = 2 * ((p : ℤ) * M) := by
      rw [hres_sum, htot, hS1_eq]
      linear_combination -(p : ℤ) * h2M
    omega
  · rw [← zpow_add₀ (by norm_num : (-1 : ℚ) ≠ 0), ← heta_m]
    exact neg_one_zpow_eq_of_add_even (k := (n / 2 : ℕ)) (by dsimp [q, M]; ring)

end KroneckerAndG1

/-! ## Part 2: Canonical Complex Embedding, Gauss Sum Evaluation, and `F'(1)` (`p ≡ 3 mod 4`) -/

section ComplexEmbeddingAndMod3Fp1

/-- `CyclotomicField p ℚ` is a `{p}`-cyclotomic extension of `ℚ` under the standard
`DivisionRing.toRatAlgebra` instance (avoiding any `Algebra ℚ` instance diamond). -/
lemma cycloIsCyclotomicExtension (p : ℕ) [Fact p.Prime] :
    IsCyclotomicExtension {p} ℚ (CycloField p) := by
  have halg : CyclotomicField.algebra p ℚ = (inferInstance : Algebra ℚ (CycloField p)) :=
    Algebra.algebra_ext _ _ fun q =>
      (map_ratCast (@algebraMap ℚ (CycloField p) _ _ (CyclotomicField.algebra p ℚ)) q).trans
        (map_ratCast (algebraMap ℚ (CycloField p)) q).symm
  exact @Eq.ndrec (Algebra ℚ (CycloField p)) (CyclotomicField.algebra p ℚ)
    (fun alg => @IsCyclotomicExtension ({p} : Set ℕ) ℚ (CycloField p) _ _ alg)
    (CyclotomicField.isCyclotomicExtension p ℚ) _ halg

/-- Canonical `ℚ`-power basis `1, ζ_p, ..., ζ_p^{p-2}` of `CyclotomicField p ℚ`. -/
noncomputable def cycloPowerBasis (p : ℕ) [Fact p.Prime] : PowerBasis ℚ (CycloField p) :=
  have : IsCyclotomicExtension {p} ℚ (CycloField p) := cycloIsCyclotomicExtension p
  (cycloZeta_isPrimitiveRoot p).powerBasis ℚ

lemma cycloPowerBasis_gen (p : ℕ) [Fact p.Prime] :
    (cycloPowerBasis p).gen = cycloZeta p := by
  have : IsCyclotomicExtension {p} ℚ (CycloField p) := cycloIsCyclotomicExtension p
  exact (cycloZeta_isPrimitiveRoot p).powerBasis_gen ℚ

lemma cycloPowerBasis_dim (p : ℕ) [Fact p.Prime] :
    (cycloPowerBasis p).dim = p - 1 := by
  have : CharZero (CycloField p) := inferInstance
  have hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
  rw [← (cycloPowerBasis p).natDegree_minpoly, cycloPowerBasis_gen,
    ← Polynomial.cyclotomic_eq_minpoly_rat (cycloZeta_isPrimitiveRoot p) hp_pos,
    Polynomial.natDegree_cyclotomic, Nat.totient_prime (Fact.out : Nat.Prime p)]

/-- Distinguished complex primitive `p`-th root of unity `exp(2πi / p) ∈ ℂ`. -/
noncomputable def complexZeta (p : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (p : ℂ))

lemma complexZeta_isPrimitiveRoot (p : ℕ) [Fact p.Prime] :
    IsPrimitiveRoot (complexZeta p) p :=
  Complex.isPrimitiveRoot_exp p (Fact.out : Nat.Prime p).ne_zero

lemma aeval_minpoly_cyclo_of_isPrimitiveRoot {L : Type*} [Field L] [CharZero L]
    (p : ℕ) [Fact p.Prime] {z : L} (hz : IsPrimitiveRoot z p) :
    Polynomial.aeval z (minpoly ℚ (cycloPowerBasis p).gen) = 0 := by
  have : CharZero (CycloField p) := inferInstance
  have hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
  rw [cycloPowerBasis_gen,
    ← Polynomial.cyclotomic_eq_minpoly_rat (cycloZeta_isPrimitiveRoot p) hp_pos,
    Polynomial.cyclotomic_eq_minpoly_rat hz hp_pos]
  exact minpoly.aeval ℚ z

/-- Canonical `ℚ`-algebra embedding `CyclotomicField p ℚ →ₐ[ℚ] ℂ` sending `cycloZeta p ↦ exp(2πi/p)`. -/
noncomputable def cycloToComplexAlg (p : ℕ) [Fact p.Prime] : CycloField p →ₐ[ℚ] ℂ :=
  (cycloPowerBasis p).lift (complexZeta p)
    (aeval_minpoly_cyclo_of_isPrimitiveRoot p (complexZeta_isPrimitiveRoot p))

/-- Canonical ring embedding `CyclotomicField p ℚ →+* ℂ` sending `cycloZeta p ↦ exp(2πi/p)`. -/
noncomputable def cycloToComplex (p : ℕ) [Fact p.Prime] : CycloField p →+* ℂ :=
  (cycloToComplexAlg p).toRingHom

@[simp]
lemma cycloToComplex_zeta (p : ℕ) [Fact p.Prime] :
    cycloToComplex p (cycloZeta p) = complexZeta p := by
  change cycloToComplexAlg p (cycloZeta p) = complexZeta p
  rw [← cycloPowerBasis_gen p]
  exact (cycloPowerBasis p).lift_gen _ _

lemma cycloToComplex_injective (p : ℕ) [Fact p.Prime] :
    Function.Injective (cycloToComplex p) :=
  (cycloToComplex p).injective

@[simp]
lemma cycloToComplex_ratCast (p : ℕ) [Fact p.Prime] (q : ℚ) :
    cycloToComplex p (q : CycloField p) = (q : ℂ) :=
  map_ratCast (cycloToComplex p) q

@[simp]
lemma cycloToComplex_chiK (p : ℕ) [Fact p.Prime] (m : ℤ) :
    cycloToComplex p (chiK (CycloField p) p m) = chiK ℂ p m := by
  simp [chiK]

private lemma complex_exp_sub_neg_I (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-((θ : ℂ) * Complex.I)) =
      2 * Complex.I * (Real.sin θ : ℂ) := by
  have h1 : Complex.exp ((θ : ℂ) * Complex.I) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have h2 : Complex.exp (-((θ : ℂ) * Complex.I)) =
      (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    have hn : -((θ : ℂ) * Complex.I) = (((-θ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [hn, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [h1, h2]; ring

private lemma complex_exp_add_neg_I (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-((θ : ℂ) * Complex.I)) =
      2 * (Real.cos θ : ℂ) := by
  have h1 : Complex.exp ((θ : ℂ) * Complex.I) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have h2 : Complex.exp (-((θ : ℂ) * Complex.I)) =
      (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    have hn : -((θ : ℂ) * Complex.I) = (((-θ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [hn, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [h1, h2]; ring

private lemma one_sub_complex_exp_two_I (θ : ℝ) :
    1 - Complex.exp (2 * (θ : ℂ) * Complex.I) =
      -2 * Complex.I * (Real.sin θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
  have hmul : Complex.exp (-((θ : ℂ) * Complex.I)) * Complex.exp ((θ : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have h2 : Complex.exp (2 * (θ : ℂ) * Complex.I) =
      Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; ring
  calc
    1 - Complex.exp (2 * (θ : ℂ) * Complex.I)
        = -(Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-((θ : ℂ) * Complex.I))) *
            Complex.exp ((θ : ℂ) * Complex.I) := by
          rw [h2]; linear_combination -hmul
    _ = -2 * Complex.I * (Real.sin θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
          rw [complex_exp_sub_neg_I]; ring

private lemma one_add_complex_exp_two_I (θ : ℝ) :
    1 + Complex.exp (2 * (θ : ℂ) * Complex.I) =
      2 * (Real.cos θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
  have hmul : Complex.exp (-((θ : ℂ) * Complex.I)) * Complex.exp ((θ : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have h2 : Complex.exp (2 * (θ : ℂ) * Complex.I) =
      Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; ring
  calc
    1 + Complex.exp (2 * (θ : ℂ) * Complex.I)
        = (Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-((θ : ℂ) * Complex.I))) *
            Complex.exp ((θ : ℂ) * Complex.I) := by
          rw [h2]; linear_combination -hmul
    _ = 2 * (Real.cos θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
          rw [complex_exp_add_neg_I]

private lemma complexZeta_pow (p k : ℕ) :
    (complexZeta p) ^ k =
      Complex.exp (((2 * Real.pi * (k : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I) := by
  unfold complexZeta
  rw [← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

private lemma real_eq_sqrt_of_pos_of_sq {r pR : ℝ} (hr : 0 < r)
    (hsq : r ^ 2 = pR) : r = Real.sqrt pR := by
  rw [← hsq, Real.sqrt_sq (le_of_lt hr)]

/-- Exact Gauss sum evaluation under `cycloToComplex`:
for `p = 2n + 1 ≡ 1 (mod 4)`, `cycloToComplex p (gaussTau p (cycloZeta p)) = √p`. -/
theorem cycloToComplex_gaussTau_mod1 {p n : ℕ} [Fact p.Prime]
    (hpn : p = 2 * n + 1) (hn : 1 ≤ n) (hp1 : p % 4 = 1) :
    cycloToComplex p (gaussTau p (cycloZeta p)) = (Real.sqrt (p : ℝ) : ℂ) := by
  have : CharZero (CycloField p) := inferInstance
  have hζc := complexZeta_isPrimitiveRoot p
  have hkron := congrArg (cycloToComplex p) (kronecker_product_gaussTau hpn hn)
  rw [map_mul, map_mul, map_pow, map_neg, map_one, cycloToComplex_chiK] at hkron
  unfold kroneckerProd at hkron
  rw [map_prod] at hkron
  have hterm : ∀ k ∈ Finset.Icc 1 n,
      cycloToComplex p ((cycloZeta p) ^ k - (cycloZeta p) ^ ((p - 1) * k)) =
        Complex.I * ((2 * Real.sin (2 * Real.pi * (k : ℝ) / (p : ℝ)) : ℝ) : ℂ) := by
    intro k _
    rw [map_sub, map_pow, map_pow, cycloToComplex_zeta]
    have hinv' : (complexZeta p) ^ k * (complexZeta p) ^ ((p - 1) * k) = 1 := by
      rw [← pow_add, add_pred_mul (by omega : 1 ≤ p), pow_mul, hζc.pow_eq_one, one_pow]
    have heq_inv : (complexZeta p) ^ ((p - 1) * k) =
        Complex.exp (-(((2 * Real.pi * (k : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I)) := by
      apply mul_left_cancel₀ (pow_ne_zero k (hζc.ne_zero (Fact.out : Nat.Prime p).ne_zero))
      rw [hinv', complexZeta_pow p k, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    rw [complexZeta_pow p k, heq_inv, complex_exp_sub_neg_I]
    push_cast; ring
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const,
    Nat.card_Icc, show n + 1 - 1 = n by omega] at hkron
  let S : ℝ := ∏ k ∈ Finset.Icc 1 n, (2 * Real.sin (2 * Real.pi * (k : ℝ) / (p : ℝ)))
  have hS_pos : 0 < S := by
    dsimp [S]
    refine Finset.prod_pos fun k hk => ?_
    simp only [Finset.mem_Icc] at hk
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : Nat.Prime p).pos
    have h1 : 0 < 2 * Real.pi * (k : ℝ) / (p : ℝ) := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      positivity
    have h2 : 2 * Real.pi * (k : ℝ) / (p : ℝ) < Real.pi := by
      rw [div_lt_iff₀ hp_pos]
      have h2k_lt : (2 * (k : ℝ)) < (p : ℝ) := by
        exact_mod_cast (by omega : 2 * k < p)
      nlinarith [Real.pi_pos]
    exact mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi h1 h2)
  have hS_cast : (∏ k ∈ Finset.Icc 1 n,
      ((2 * Real.sin (2 * Real.pi * (k : ℝ) / (p : ℝ)) : ℝ) : ℂ)) = (S : ℂ) := by
    dsimp [S]; push_cast; rfl
  rw [hS_cast] at hkron
  have hn_even : (-1 : ℂ) ^ n = 1 := by
    have : ∃ m : ℕ, n = 2 * m := ⟨n / 2, by omega⟩
    rcases this with ⟨m, rfl⟩
    rw [pow_mul, neg_one_sq, one_pow]
  have hIn : Complex.I ^ n = chiK ℂ p 2 := by
    have : ∃ m : ℕ, n = 2 * m := ⟨n / 2, by omega⟩
    rcases this with ⟨m, hm⟩
    have hm_div : m = n / 2 := by omega
    rw [hm, pow_mul, Complex.I_sq, hm_div]
    unfold chiK
    rw [legendreSym_two_mod1 hpn hp1]
    push_cast; rfl
  have hc2_sq : chiK ℂ p 2 * chiK ℂ p 2 = 1 := chiK_two_sq ℂ p (by omega : 2 < p)
  rw [hn_even, one_mul, hIn] at hkron
  have hτ_eq_S : cycloToComplex p (gaussTau p (cycloZeta p)) = (S : ℂ) := by
    have hmul := congrArg (fun z => chiK ℂ p 2 * z) hkron
    change chiK ℂ p 2 * (chiK ℂ p 2 * (S : ℂ)) =
      chiK ℂ p 2 * (chiK ℂ p 2 * cycloToComplex p (gaussTau p (cycloZeta p))) at hmul
    rw [← mul_assoc, ← mul_assoc, hc2_sq, one_mul, one_mul] at hmul
    exact hmul.symm
  have hS_sq : S ^ 2 = (p : ℝ) := by
    have hτ2 := congrArg (cycloToComplex p) (gaussTau_sq hpn (cycloZeta_isPrimitiveRoot p))
    rw [map_pow, map_mul, map_pow, map_neg, map_one, map_natCast, hn_even, one_mul,
      hτ_eq_S] at hτ2
    exact Complex.ofReal_injective (by simpa using hτ2)
  rw [hτ_eq_S, real_eq_sqrt_of_pos_of_sq hS_pos hS_sq]

/-- Exact Gauss sum evaluation under `cycloToComplex`:
for `p = 2n + 1 ≡ 3 (mod 4)`, `cycloToComplex p (gaussTau p (cycloZeta p)) = i √p`. -/
theorem cycloToComplex_gaussTau_mod3 {p n : ℕ} [Fact p.Prime]
    (hpn : p = 2 * n + 1) (hn : 1 ≤ n) (hp3 : p % 4 = 3) :
    cycloToComplex p (gaussTau p (cycloZeta p)) = Complex.I * (Real.sqrt (p : ℝ) : ℂ) := by
  have : CharZero (CycloField p) := inferInstance
  have hζc := complexZeta_isPrimitiveRoot p
  have hkron := congrArg (cycloToComplex p) (kronecker_product_gaussTau hpn hn)
  rw [map_mul, map_mul, map_pow, map_neg, map_one, cycloToComplex_chiK] at hkron
  unfold kroneckerProd at hkron
  rw [map_prod] at hkron
  have hterm : ∀ k ∈ Finset.Icc 1 n,
      cycloToComplex p ((cycloZeta p) ^ k - (cycloZeta p) ^ ((p - 1) * k)) =
        Complex.I * ((2 * Real.sin (2 * Real.pi * (k : ℝ) / (p : ℝ)) : ℝ) : ℂ) := by
    intro k _
    rw [map_sub, map_pow, map_pow, cycloToComplex_zeta]
    have hinv' : (complexZeta p) ^ k * (complexZeta p) ^ ((p - 1) * k) = 1 := by
      rw [← pow_add, add_pred_mul (by omega : 1 ≤ p), pow_mul, hζc.pow_eq_one, one_pow]
    have heq_inv : (complexZeta p) ^ ((p - 1) * k) =
        Complex.exp (-(((2 * Real.pi * (k : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I)) := by
      apply mul_left_cancel₀ (pow_ne_zero k (hζc.ne_zero (Fact.out : Nat.Prime p).ne_zero))
      rw [hinv', complexZeta_pow p k, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    rw [complexZeta_pow p k, heq_inv, complex_exp_sub_neg_I]
    push_cast; ring
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const,
    Nat.card_Icc, show n + 1 - 1 = n by omega] at hkron
  let S : ℝ := ∏ k ∈ Finset.Icc 1 n, (2 * Real.sin (2 * Real.pi * (k : ℝ) / (p : ℝ)))
  have hS_pos : 0 < S := by
    dsimp [S]
    refine Finset.prod_pos fun k hk => ?_
    simp only [Finset.mem_Icc] at hk
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : Nat.Prime p).pos
    have h1 : 0 < 2 * Real.pi * (k : ℝ) / (p : ℝ) := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      positivity
    have h2 : 2 * Real.pi * (k : ℝ) / (p : ℝ) < Real.pi := by
      rw [div_lt_iff₀ hp_pos]
      have h2k_lt : (2 * (k : ℝ)) < (p : ℝ) := by
        exact_mod_cast (by omega : 2 * k < p)
      nlinarith [Real.pi_pos]
    exact mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi h1 h2)
  have hS_cast : (∏ k ∈ Finset.Icc 1 n,
      ((2 * Real.sin (2 * Real.pi * (k : ℝ) / (p : ℝ)) : ℝ) : ℂ)) = (S : ℂ) := by
    dsimp [S]; push_cast; rfl
  rw [hS_cast] at hkron
  have hn_odd : (-1 : ℂ) ^ n = -1 := by
    have : ∃ m : ℕ, n = 2 * m + 1 := ⟨n / 2, by omega⟩
    rcases this with ⟨m, rfl⟩
    rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
  have hIn : Complex.I ^ n = -chiK ℂ p 2 * Complex.I := by
    have hp_ne2 : p ≠ 2 := by omega
    have h2_ne0 : ((2 : ℤ) : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : (p : ℤ) ∣ 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp h0
      have := Int.le_of_dvd (by decide : (0 : ℤ) < 2) hdvd
      omega
    have hp8 : p % 8 = 3 ∨ p % 8 = 7 := by omega
    rcases hp8 with hp8_3 | hp8_7
    · have hnsq : ¬ IsSquare (2 : ZMod p) := by
        rw [ZMod.exists_sq_eq_two_iff hp_ne2]; omega
      have hleg : legendreSym p 2 = -1 := (legendreSym.eq_neg_one_iff p).mpr (by simpa using hnsq)
      have hn4 : n = 4 * (p / 8) + 1 := by omega
      rw [hn4, pow_add, pow_mul,
        show Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 by ring, Complex.I_sq]
      unfold chiK; rw [hleg]; norm_num
    · have hsq : IsSquare (2 : ZMod p) :=
        (ZMod.exists_sq_eq_two_iff hp_ne2).mpr (Or.inr hp8_7)
      have hleg : legendreSym p 2 = 1 :=
        (legendreSym.eq_one_iff p h2_ne0).mpr (by simpa using hsq)
      have hn4 : n = 4 * (p / 8) + 3 := by omega
      rw [hn4, pow_add, pow_mul,
        show Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 by ring,
        show Complex.I ^ 3 = Complex.I ^ 2 * Complex.I by ring, Complex.I_sq]
      unfold chiK; rw [hleg]; norm_num
  have hc2_sq : chiK ℂ p 2 * chiK ℂ p 2 = 1 := chiK_two_sq ℂ p (by omega : 2 < p)
  rw [hn_odd, hIn] at hkron
  have hτ_eq_IS : cycloToComplex p (gaussTau p (cycloZeta p)) = Complex.I * (S : ℂ) := by
    have hmul := congrArg (fun z => -chiK ℂ p 2 * z) hkron
    change -chiK ℂ p 2 * (-chiK ℂ p 2 * Complex.I * (S : ℂ)) =
      -chiK ℂ p 2 * (-1 * chiK ℂ p 2 * cycloToComplex p (gaussTau p (cycloZeta p))) at hmul
    have hsimp1 : -chiK ℂ p 2 * (-chiK ℂ p 2 * Complex.I * (S : ℂ)) = Complex.I * (S : ℂ) := by
      calc
        -chiK ℂ p 2 * (-chiK ℂ p 2 * Complex.I * (S : ℂ))
            = (chiK ℂ p 2 * chiK ℂ p 2) * Complex.I * (S : ℂ) := by ring
        _ = Complex.I * (S : ℂ) := by rw [hc2_sq, one_mul]
    have hsimp2 : -chiK ℂ p 2 * (-1 * chiK ℂ p 2 * cycloToComplex p (gaussTau p (cycloZeta p))) =
        cycloToComplex p (gaussTau p (cycloZeta p)) := by
      calc
        -chiK ℂ p 2 * (-1 * chiK ℂ p 2 * cycloToComplex p (gaussTau p (cycloZeta p)))
            = (chiK ℂ p 2 * chiK ℂ p 2) * cycloToComplex p (gaussTau p (cycloZeta p)) := by ring
        _ = _ := by rw [hc2_sq, one_mul]
    rw [hsimp1, hsimp2] at hmul
    exact hmul.symm
  have hS_sq : S ^ 2 = (p : ℝ) := by
    have hτ2 := congrArg (cycloToComplex p) (gaussTau_sq hpn (cycloZeta_isPrimitiveRoot p))
    rw [map_pow, map_mul, map_pow, map_neg, map_one, map_natCast, hn_odd,
      hτ_eq_IS, mul_pow, Complex.I_sq] at hτ2
    have hneg : ((S ^ 2 : ℝ) : ℂ) = ((p : ℝ) : ℂ) := by
      push_cast; linear_combination -hτ2
    exact Complex.ofReal_injective hneg
  rw [hτ_eq_IS, real_eq_sqrt_of_pos_of_sq hS_pos hS_sq]

lemma F_poly_deriv_eval_one_eq_resFinset {E : Type*} [Field E] {p n : ℕ} [Fact p.Prime]
    (hpn : p = 2 * n + 1) (ζ : E) :
    (derivative (F_poly p n ζ)).eval 1 = ∏ a ∈ resFinset p, (1 - zetaMod p ζ a) := by
  have h0 : xr p n ζ 0 = 1 := xr_zero p n ζ
  rw [← h0, ← Fr_poly_eval_self ζ 0, h0]
  unfold Fr_poly
  rw [Polynomial.eval_prod]
  have h1 : (∏ s ∈ Finset.univ.erase (0 : Fin (n + 1)),
      Polynomial.eval (1 : E) (X - C (xr p n ζ s))) =
      ∏ i : Fin n, (1 - xr p n ζ i.succ) := by
    let g : Fin (n + 1) → E := fun s => if s = 0 then 1 else 1 - xr p n ζ s
    have ha : ∏ s : Fin (n + 1), g s =
        ∏ s ∈ Finset.univ.erase (0 : Fin (n + 1)), (1 - xr p n ζ s) := by
      rw [← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ 0)]
      simp only [g, ↓reduceIte, one_mul]
      exact Finset.prod_congr rfl fun s hs => by simp [Finset.ne_of_mem_erase hs]
    have hb : ∏ s : Fin (n + 1), g s = ∏ i : Fin n, (1 - xr p n ζ i.succ) := by
      rw [Fin.prod_univ_succ]; simp [g, Fin.succ_ne_zero]
    simpa using ha.symm.trans hb
  rw [h1, resFinset_eq_image_sqMap hpn, Finset.prod_image fun i _ j _ h => sqMap_injective hpn h]
  exact Finset.prod_congr rfl fun i _ => by rw [xr_succ]

lemma PN_poly_eval_one_eq_nonresFinset {E : Type*} [Field E] (p : ℕ) [Fact p.Prime] (ζ : E) :
    (PN_poly p ζ).eval 1 = ∏ b ∈ nonresFinset p, (1 - zetaMod p ζ b) := by
  unfold PN_poly
  rw [Polynomial.eval_prod]
  exact Finset.prod_congr rfl fun b _ => by simp

/-- **Unconditional Dirichlet Evaluation of `F'(1)` for `p ≡ 3 (mod 4)`**:
`(derivative (F_poly p n (cycloZeta p))).eval 1 = -η_p τ_p`. -/
theorem F_poly_deriv_eval_one_mod3_unconditional {p n : ℕ} [Fact p.Prime]
    (hpn : p = 2 * n + 1) (hn : 2 ≤ n) (hp3 : p % 4 = 3) :
    (derivative (F_poly p n (cycloZeta p))).eval 1 =
      -(etaP p n : CycloField p) * gaussTau p (cycloZeta p) := by
  have : CharZero (CycloField p) := inferInstance
  have hζ : IsPrimitiveRoot (cycloZeta p) p := cycloZeta_isPrimitiveRoot p
  have hζc : IsPrimitiveRoot (complexZeta p) p := complexZeta_isPrimitiveRoot p
  apply cycloToComplex_injective p
  rw [map_mul, map_neg, cycloToComplex_ratCast, cycloToComplex_gaussTau_mod3 hpn (by omega) hp3]
  let z : ℂ := cycloToComplex p ((derivative (F_poly p n (cycloZeta p))).eval 1)
  change z = -(etaP p n : ℂ) * (Complex.I * (Real.sqrt (p : ℝ) : ℂ))
  have hz_prod : z = ∏ a ∈ resFinset p, (1 - (complexZeta p) ^ a.val) := by
    dsimp [z]
    rw [F_poly_deriv_eval_one_eq_resFinset hpn, map_prod]
    refine Finset.prod_congr rfl fun a _ => ?_
    simp [zetaMod]
  -- Conjugation sends `z` to `cycloToComplex p (P_N(1))` since `-a ∈ N` for `a ∈ R` when `p % 4 = 3`
  have hconj_z : starRingEnd ℂ z = cycloToComplex p ((PN_poly p (cycloZeta p)).eval 1) := by
    rw [hz_prod, PN_poly_eval_one_eq_nonresFinset, map_prod, map_prod]
    have hconj_zeta : ∀ a ∈ resFinset p,
        starRingEnd ℂ (1 - (complexZeta p) ^ a.val) = 1 - (complexZeta p) ^ (-a).val := by
      intro a ha
      have ha0 : a ≠ 0 := ((mem_resFinset_iff p a).mp ha).1
      rw [map_sub, map_one]
      congr 1
      have hconj_base : starRingEnd ℂ ((complexZeta p) ^ a.val) * (complexZeta p) ^ a.val = 1 := by
        rw [complexZeta_pow, ← Complex.exp_conj, map_mul, Complex.conj_I,
          Complex.conj_ofReal, mul_neg, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
      have hneg_base : (complexZeta p) ^ (-a).val * (complexZeta p) ^ a.val = 1 := by
        change zetaMod p (complexZeta p) (-a) * zetaMod p (complexZeta p) a = 1
        rw [← zetaMod_add hζc, neg_add_cancel, zetaMod_zero]
      exact mul_right_cancel₀ (pow_ne_zero a.val (hζc.ne_zero (Fact.out : Nat.Prime p).ne_zero))
        (hconj_base.trans hneg_base.symm)
    rw [Finset.prod_congr rfl hconj_zeta]
    refine Finset.prod_bij (fun a _ => -a) ?_ ?_ ?_ ?_
    · intro a ha
      rcases (mem_resFinset_iff p a).mp ha with ⟨ha0, hchi⟩
      refine (mem_nonresFinset_iff p (-a)).mpr ⟨neg_ne_zero.mpr ha0, ?_⟩
      have hm1 : chiMod ℤ p (-1) = -1 := by
        rw [chiMod_int_neg_one hpn]
        have : ∃ m : ℕ, n = 2 * m + 1 := ⟨n / 2, by omega⟩
        rcases this with ⟨m, rfl⟩
        rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
      rw [show (-a : ZMod p) = (-1 : ZMod p) * a by ring, chiMod_int_mul, hm1, hchi]
      ring
    · intro a₁ _ a₂ _ h; exact neg_inj.mp h
    · intro b hb
      rcases (mem_nonresFinset_iff p b).mp hb with ⟨hb0, hchi⟩
      refine ⟨-b, (mem_resFinset_iff p (-b)).mpr ⟨neg_ne_zero.mpr hb0, ?_⟩, neg_neg b⟩
      have hm1 : chiMod ℤ p (-1) = -1 := by
        rw [chiMod_int_neg_one hpn]
        have : ∃ m : ℕ, n = 2 * m + 1 := ⟨n / 2, by omega⟩
        rcases this with ⟨m, rfl⟩
        rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
      rw [show (-b : ZMod p) = (-1 : ZMod p) * b by ring, chiMod_int_mul, hm1, hchi]
      ring
    · intro b _; simp [zetaMod]
  have hz_norm : z * starRingEnd ℂ z = (p : ℂ) := by
    rw [hconj_z]
    dsimp [z]
    rw [← map_mul]
    have hprod := F_poly_deriv_mul_PN_eval hpn hζ 0
    rw [xr_zero, inv_one, mul_one] at hprod
    rw [hprod, map_natCast]
  -- Evaluate phase and positive real factor of `z`
  have hfactor : ∀ a ∈ resFinset p,
      1 - (complexZeta p) ^ a.val =
        (-Complex.I) * ((2 * Real.sin (Real.pi * (a.val : ℝ) / (p : ℝ)) : ℝ) : ℂ) *
          Complex.exp (((Real.pi * (a.val : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I) := by
    intro a _
    rw [complexZeta_pow,
      show (((2 * Real.pi * (a.val : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I) =
        2 * (((Real.pi * (a.val : ℝ) / (p : ℝ) : ℝ) : ℂ)) * Complex.I by push_cast; ring,
      one_sub_complex_exp_two_I]
    push_cast; ring
  rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_const, card_resFinset hpn, ← Complex.exp_sum] at hz_prod
  let S_res : ℝ := ∏ a ∈ resFinset p, (2 * Real.sin (Real.pi * (a.val : ℝ) / (p : ℝ)))
  have hS_pos : 0 < S_res := by
    dsimp [S_res]
    refine Finset.prod_pos fun a ha => ?_
    have ha0 : a ≠ 0 := ((mem_resFinset_iff p a).mp ha).1
    have ha_pos : 0 < a.val := Nat.pos_of_ne_zero fun h => ha0 ((ZMod.val_eq_zero _).mp h)
    have ha_lt : a.val < p := a.val_lt
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : Nat.Prime p).pos
    have h1 : 0 < Real.pi * (a.val : ℝ) / (p : ℝ) := by
      have : (0 : ℝ) < (a.val : ℝ) := by exact_mod_cast ha_pos
      positivity
    have h2 : Real.pi * (a.val : ℝ) / (p : ℝ) < Real.pi := by
      rw [div_lt_iff₀ hp_pos]
      have : (a.val : ℝ) < (p : ℝ) := by exact_mod_cast ha_lt
      nlinarith [Real.pi_pos]
    exact mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi h1 h2)
  have hS_cast : (∏ a ∈ resFinset p,
      ((2 * Real.sin (Real.pi * (a.val : ℝ) / (p : ℝ)) : ℝ) : ℂ)) = (S_res : ℂ) := by
    dsimp [S_res]; push_cast; rfl
  rcases (classNumNegP_props_mod3 hpn hn hp3).2.2 with ⟨M, _, hsum_M, heta_M⟩
  have hexp_M : Complex.exp
      (∑ a ∈ resFinset p, (((Real.pi * (a.val : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I)) =
      (-1 : ℂ) ^ M := by
    have hsum_eq : (∑ a ∈ resFinset p,
        (((Real.pi * (a.val : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I)) =
        (M : ℂ) * ((Real.pi : ℂ) * Complex.I) := by
      have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero
      have hcast_M : (∑ a ∈ resFinset p, (a.val : ℂ)) = (p : ℂ) * (M : ℂ) := by
        exact_mod_cast hsum_M
      calc
        (∑ a ∈ resFinset p, (((Real.pi * (a.val : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I))
            = ((Real.pi : ℂ) * Complex.I / (p : ℂ)) * (∑ a ∈ resFinset p, (a.val : ℂ)) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => ?_
              push_cast; ring
        _ = ((Real.pi : ℂ) * Complex.I / (p : ℂ)) * ((p : ℂ) * (M : ℂ)) := by rw [hcast_M]
        _ = (M : ℂ) * ((Real.pi : ℂ) * Complex.I) := by field_simp [hp_ne]
    rw [hsum_eq, Complex.exp_intCast_mul, Complex.exp_pi_mul_I]
  have hnegI_pow : (-Complex.I) ^ n = -((-1 : ℂ) ^ ((n / 2 : ℕ) : ℤ)) * Complex.I := by
    have hn_eq : n = 2 * (n / 2) + 1 := by omega
    conv_lhs => rw [hn_eq]
    rw [pow_add, pow_mul, show (-Complex.I) ^ 2 = (-1 : ℂ) by simp [sq], pow_one, zpow_natCast]
    ring
  have hphase : (-Complex.I) ^ n * (-1 : ℂ) ^ M = -(etaP p n : ℂ) * Complex.I := by
    rw [hnegI_pow]
    have hcast_eta : (-1 : ℂ) ^ ((n / 2 : ℕ) : ℤ) * (-1 : ℂ) ^ M = (etaP p n : ℂ) := by
      have hc := congrArg (Rat.cast : ℚ → ℂ) heta_M
      simpa using hc
    calc
      -((-1 : ℂ) ^ ((n / 2 : ℕ) : ℤ)) * Complex.I * (-1 : ℂ) ^ M
          = -((-1 : ℂ) ^ ((n / 2 : ℕ) : ℤ) * (-1 : ℂ) ^ M) * Complex.I := by ring
      _ = -(etaP p n : ℂ) * Complex.I := by rw [hcast_eta]
  rw [hS_cast, hexp_M,
    show (-Complex.I) ^ n * (S_res : ℂ) * (-1 : ℂ) ^ M =
      ((-Complex.I) ^ n * (-1 : ℂ) ^ M) * (S_res : ℂ) by ring,
    hphase] at hz_prod
  have hS_sq : S_res ^ 2 = (p : ℝ) := by
    rw [hz_prod, map_mul, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal,
      ← Complex.ofReal_ratCast, Complex.conj_ofReal, Complex.ofReal_ratCast] at hz_norm
    have heta2 : (etaP p n : ℂ) ^ 2 = 1 := by exact_mod_cast etaP_sq hpn
    have hcalc : (-(etaP p n : ℂ) * Complex.I * (S_res : ℂ)) *
        (-(etaP p n : ℂ) * -Complex.I * (S_res : ℂ)) = ((S_res ^ 2 : ℝ) : ℂ) := by
      push_cast
      calc
        -(etaP p n : ℂ) * Complex.I * (S_res : ℂ) *
            (-(etaP p n : ℂ) * -Complex.I * (S_res : ℂ))
            = -(etaP p n : ℂ) ^ 2 * Complex.I ^ 2 * (S_res : ℂ) ^ 2 := by ring
        _ = (S_res : ℂ) ^ 2 := by rw [heta2, Complex.I_sq]; ring
    rw [hcalc] at hz_norm
    exact Complex.ofReal_injective (by simpa using hz_norm)
  rw [hz_prod, real_eq_sqrt_of_pos_of_sq hS_pos hS_sq]
  ring

end ComplexEmbeddingAndMod3Fp1

/-! ## Part 3: Galois Theory of `ℚ(ζ_p)` and Unconditional Cyclotomic Pell Units (`p ≡ 1 mod 4`) -/

section CyclotomicPellUnitsMod1

lemma zeta_pow_unit_isPrimitiveRoot (p : ℕ) [Fact p.Prime] (c : (ZMod p)ˣ) :
    IsPrimitiveRoot ((cycloZeta p) ^ (c : ZMod p).val) p := by
  apply (cycloZeta_isPrimitiveRoot p).pow_of_coprime (c : ZMod p).val
  apply Nat.Coprime.symm
  rw [(Fact.out : Nat.Prime p).coprime_iff_not_dvd]
  intro hdvd
  have hc0 : (c : ZMod p) ≠ 0 := Units.ne_zero c
  have hv_pos : 0 < (c : ZMod p).val :=
    Nat.pos_of_ne_zero fun h => hc0 ((ZMod.val_eq_zero _).mp h)
  have hlt := (c : ZMod p).val_lt
  have := Nat.le_of_dvd hv_pos hdvd
  omega

/-- Canonical Galois automorphism `σ_c ∈ Gal(ℚ(ζ_p)/ℚ)` (`c ∈ (ZMod p)ˣ`) sending `ζ_p ↦ ζ_p^c`. -/
noncomputable def galoisAut (p : ℕ) [Fact p.Prime] (c : (ZMod p)ˣ) :
    CycloField p →ₐ[ℚ] CycloField p :=
  (cycloPowerBasis p).lift ((cycloZeta p) ^ (c : ZMod p).val)
    (aeval_minpoly_cyclo_of_isPrimitiveRoot p (zeta_pow_unit_isPrimitiveRoot p c))

@[simp]
lemma galoisAut_zeta (p : ℕ) [Fact p.Prime] (c : (ZMod p)ˣ) :
    galoisAut p c (cycloZeta p) = (cycloZeta p) ^ (c : ZMod p).val := by
  conv_lhs => rw [← cycloPowerBasis_gen p]
  exact (cycloPowerBasis p).lift_gen _ _

@[simp]
lemma galoisAut_ratCast (p : ℕ) [Fact p.Prime] (c : (ZMod p)ˣ) (q : ℚ) :
    galoisAut p c (q : CycloField p) = (q : CycloField p) :=
  map_ratCast (galoisAut p c) q

lemma galoisAut_zetaMod (p : ℕ) [Fact p.Prime] (c : (ZMod p)ˣ) (a : ZMod p) :
    galoisAut p c (zetaMod p (cycloZeta p) a) =
      zetaMod p (cycloZeta p) ((c : ZMod p) * a) := by
  have hζ := cycloZeta_isPrimitiveRoot p
  unfold zetaMod
  rw [map_pow, galoisAut_zeta]
  change (zetaMod p (cycloZeta p) (c : ZMod p)) ^ a.val =
    zetaMod p (cycloZeta p) ((c : ZMod p) * a)
  rw [← zpow_natCast, zetaMod_zpow hζ]
  simp [mul_comm]

lemma galoisAut_gaussTau (p : ℕ) [Fact p.Prime] (c : (ZMod p)ˣ) :
    galoisAut p c (gaussTau p (cycloZeta p)) =
      chiMod (CycloField p) p (c : ZMod p) * gaussTau p (cycloZeta p) := by
  have hc_sq : chiMod (CycloField p) p (c : ZMod p) * chiMod (CycloField p) p (c : ZMod p) = 1 :=
    chiMod_sq_one (Units.ne_zero c)
  have hc_inv_mul : ((c : ZMod p) * ((c⁻¹ : (ZMod p)ˣ) : ZMod p)) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  unfold gaussTau
  rw [map_sum, Finset.mul_sum]
  have hmap_chi : ∀ a : ZMod p,
      galoisAut p c (chiMod (CycloField p) p a) = chiMod (CycloField p) p a := by
    intro a; simp [chiMod, chiK]
  simp_rw [map_mul, hmap_chi, galoisAut_zetaMod]
  refine Finset.sum_bij (fun a _ => (c : ZMod p) * a) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro a₁ _ a₂ _ h
    have h' := congrArg (fun x => ((c⁻¹ : (ZMod p)ˣ) : ZMod p) * x) h
    have h1 : ((c⁻¹ : (ZMod p)ˣ) : ZMod p) * ((c : ZMod p) * a₁) = a₁ := by
      rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    have h2 : ((c⁻¹ : (ZMod p)ˣ) : ZMod p) * ((c : ZMod p) * a₂) = a₂ := by
      rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    rwa [h1, h2] at h'
  · intro b _
    refine ⟨((c⁻¹ : (ZMod p)ˣ) : ZMod p) * b, Finset.mem_univ _, ?_⟩
    rw [← mul_assoc, hc_inv_mul, one_mul]
  · intro a _
    rw [chiMod_mul (c : ZMod p) a, ← mul_assoc, ← mul_assoc, hc_sq, one_mul]

lemma galoisAut_F_deriv_one {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (c : (ZMod p)ˣ) :
    galoisAut p c ((derivative (F_poly p n (cycloZeta p))).eval 1) =
      if chiMod ℤ p (c : ZMod p) = 1 then
        (derivative (F_poly p n (cycloZeta p))).eval 1
      else
        (PN_poly p (cycloZeta p)).eval 1 := by
  rw [F_poly_deriv_eval_one_eq_resFinset hpn, map_prod]
  simp_rw [map_sub, map_one, galoisAut_zetaMod]
  have hc_inv_mul : ((c : ZMod p) * ((c⁻¹ : (ZMod p)ˣ) : ZMod p)) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  rcases chiMod_eq_one_or_neg_one p (Units.ne_zero c) with hc1 | hcm1
  · simp only [hc1, ↓reduceIte]
    refine Finset.prod_bij (fun a _ => (c : ZMod p) * a) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro a ha
      rcases (mem_resFinset_iff p a).mp ha with ⟨ha0, hca⟩
      exact (mem_resFinset_iff p _).mpr
        ⟨mul_ne_zero (Units.ne_zero c) ha0, by rw [chiMod_int_mul, hc1, hca, mul_one]⟩
    · intro a₁ _ a₂ _ h
      have h' := congrArg (fun x => ((c⁻¹ : (ZMod p)ˣ) : ZMod p) * x) h
      have h1 : ((c⁻¹ : (ZMod p)ˣ) : ZMod p) * ((c : ZMod p) * a₁) = a₁ := by
        rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      have h2 : ((c⁻¹ : (ZMod p)ˣ) : ZMod p) * ((c : ZMod p) * a₂) = a₂ := by
        rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      rwa [h1, h2] at h'
    · intro b hb
      rcases (mem_resFinset_iff p b).mp hb with ⟨hb0, hcb⟩
      have hcinv : chiMod ℤ p ((c⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := by
        have h1 : chiMod ℤ p ((c : ZMod p) * ((c⁻¹ : (ZMod p)ˣ) : ZMod p)) = 1 := by
          rw [hc_inv_mul]; unfold chiMod chiK; rw [ZMod.val_one p]; simp
        rw [chiMod_int_mul, hc1, one_mul] at h1
        exact h1
      refine ⟨((c⁻¹ : (ZMod p)ˣ) : ZMod p) * b, ?_, ?_⟩
      · exact (mem_resFinset_iff p _).mpr ⟨mul_ne_zero (Units.ne_zero _) hb0,
          by rw [chiMod_int_mul, hcinv, hcb, mul_one]⟩
      · rw [← mul_assoc, hc_inv_mul, one_mul]
  · have hne1 : chiMod ℤ p (c : ZMod p) ≠ 1 := by omega
    simp only [hne1, ↓reduceIte, PN_poly_eval_one_eq_nonresFinset]
    refine Finset.prod_bij (fun a _ => (c : ZMod p) * a) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro a ha
      rcases (mem_resFinset_iff p a).mp ha with ⟨ha0, hca⟩
      exact (mem_nonresFinset_iff p _).mpr
        ⟨mul_ne_zero (Units.ne_zero c) ha0, by rw [chiMod_int_mul, hcm1, hca, mul_one]⟩
    · intro a₁ _ a₂ _ h
      have h' := congrArg (fun x => ((c⁻¹ : (ZMod p)ˣ) : ZMod p) * x) h
      have h1 : ((c⁻¹ : (ZMod p)ˣ) : ZMod p) * ((c : ZMod p) * a₁) = a₁ := by
        rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      have h2 : ((c⁻¹ : (ZMod p)ˣ) : ZMod p) * ((c : ZMod p) * a₂) = a₂ := by
        rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      rwa [h1, h2] at h'
    · intro b hb
      rcases (mem_nonresFinset_iff p b).mp hb with ⟨hb0, hcb⟩
      have hcinv : chiMod ℤ p ((c⁻¹ : (ZMod p)ˣ) : ZMod p) = -1 := by
        have h1 : chiMod ℤ p ((c : ZMod p) * ((c⁻¹ : (ZMod p)ˣ) : ZMod p)) = 1 := by
          rw [hc_inv_mul]; unfold chiMod chiK; rw [ZMod.val_one p]; simp
        rw [chiMod_int_mul, hcm1] at h1
        linarith
      refine ⟨((c⁻¹ : (ZMod p)ˣ) : ZMod p) * b, ?_, ?_⟩
      · exact (mem_resFinset_iff p _).mpr ⟨mul_ne_zero (Units.ne_zero _) hb0,
          by rw [chiMod_int_mul, hcinv, hcb]; ring⟩
      · rw [← mul_assoc, hc_inv_mul, one_mul]

lemma galoisAut_PN_eval_one {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (c : (ZMod p)ˣ) :
    galoisAut p c ((PN_poly p (cycloZeta p)).eval 1) =
      if chiMod ℤ p (c : ZMod p) = 1 then
        (PN_poly p (cycloZeta p)).eval 1
      else
        (derivative (F_poly p n (cycloZeta p))).eval 1 := by
  have : CharZero (CycloField p) := inferInstance
  have hζ := cycloZeta_isPrimitiveRoot p
  have hprod := F_poly_deriv_mul_PN_eval hpn hζ 0
  rw [xr_zero, inv_one, mul_one] at hprod
  have hmap := congrArg (galoisAut p c) hprod
  rw [map_mul, map_natCast, galoisAut_F_deriv_one hpn c] at hmap
  have hF0 : (derivative (F_poly p n (cycloZeta p))).eval 1 ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hprod
    exact Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero hprod.symm
  have hPN0 : (PN_poly p (cycloZeta p)).eval 1 ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hprod
    exact Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero hprod.symm
  split_ifs with hc
  · simp only [hc, ↓reduceIte] at hmap
    exact mul_left_cancel₀ hF0 (hmap.trans hprod.symm)
  · simp only [hc, ↓reduceIte] at hmap
    have hprod_comm :
        (PN_poly p (cycloZeta p)).eval 1 * (derivative (F_poly p n (cycloZeta p))).eval 1 =
          (p : CycloField p) := by
      rw [mul_comm]; exact hprod
    exact mul_left_cancel₀ hPN0 (hmap.trans hprod_comm.symm)

/-- Explicit rational extraction functional `ℚ(ζ_p) → ℚ` for Galois-invariant elements,
defined directly from the coordinates of `cycloPowerBasis p`. -/
noncomputable def ratOfGaloisInv (p : ℕ) [Fact p.Prime] (x : CycloField p) : ℚ :=
  let pb := cycloPowerBasis p
  have hdim_pos : 0 < pb.dim := by
    dsimp [pb]
    rw [cycloPowerBasis_dim]
    have := (Fact.out : Nat.Prime p).two_le
    omega
  ((p : ℚ) * pb.basis.repr x ⟨0, hdim_pos⟩ - ∑ i : Fin pb.dim, pb.basis.repr x i) /
    ((p : ℚ) - 1)

/-- Every `Gal(ℚ(ζ_p)/ℚ)`-invariant element of `CyclotomicField p ℚ` equals `(ratOfGaloisInv p x : CycloField p)`. -/
theorem ratOfGaloisInv_spec (p : ℕ) [Fact p.Prime] {x : CycloField p}
    (hinv : ∀ c : (ZMod p)ˣ, galoisAut p c x = x) :
    (ratOfGaloisInv p x : CycloField p) = x := by
  have : CharZero (CycloField p) := inferInstance
  have hζ := cycloZeta_isPrimitiveRoot p
  let pb := cycloPowerBasis p
  have hdim : pb.dim = p - 1 := cycloPowerBasis_dim p
  have hp_ge2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  have hdim_pos : 0 < pb.dim := by omega
  have hrepr : x = ∑ i : Fin pb.dim, (pb.basis.repr x i : CycloField p) * (cycloZeta p) ^ i.val := by
    conv_lhs => rw [← pb.basis.sum_repr x]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pb.basis_eq_pow, cycloPowerBasis_gen, Algebra.smul_def]
    exact congrArg (· * (cycloZeta p) ^ i.val)
      (map_ratCast (algebraMap ℚ (CycloField p)) (pb.basis.repr x i))
  have hcard_units : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out : Nat.Prime p)]
  have htrace : (((p : CycloField p) - 1) * x) =
      ∑ i : Fin pb.dim, (pb.basis.repr x i : CycloField p) *
        (∑ c : (ZMod p)ˣ, zetaMod p (cycloZeta p) ((c : ZMod p) * (i.val : ZMod p))) := by
    calc
      ((p : CycloField p) - 1) * x
          = (((p - 1 : ℕ) : CycloField p)) * x := by
            rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
      _ = ∑ c : (ZMod p)ˣ, x := by
            rw [Finset.sum_const, Finset.card_univ, hcard_units, nsmul_eq_mul]
      _ = ∑ c : (ZMod p)ˣ, galoisAut p c x :=
            Finset.sum_congr rfl fun c _ => (hinv c).symm
      _ = ∑ c : (ZMod p)ˣ,
            ∑ i : Fin pb.dim, (pb.basis.repr x i : CycloField p) *
              zetaMod p (cycloZeta p) ((c : ZMod p) * (i.val : ZMod p)) := by
            refine Finset.sum_congr rfl fun c _ => ?_
            conv_lhs => arg 2; rw [hrepr]
            rw [map_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_mul, galoisAut_ratCast]
            congr 1
            have hi_lt : i.val < p := by omega
            have hzeta_i : (cycloZeta p) ^ i.val = zetaMod p (cycloZeta p) (i.val : ZMod p) := by
              unfold zetaMod; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hi_lt]
            rw [hzeta_i, galoisAut_zetaMod]
      _ = _ := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  have hsum_zeta_zero : (∑ a : ZMod p, zetaMod p (cycloZeta p) a) = 0 := by
    have hne1 : cycloZeta p - 1 ≠ 0 := sub_ne_zero.mpr (hζ.ne_one (by omega : 1 < p))
    have hrng : (∑ k ∈ Finset.range p, (cycloZeta p) ^ k) = 0 := by
      apply mul_right_cancel₀ hne1
      rw [geom_sum_sub_one (cycloZeta p) p, hζ.pow_eq_one, sub_self, zero_mul]
    rw [← Equiv.sum_comp (finEquivZMod' p)]
    have hc : (∑ i : Fin p, zetaMod p (cycloZeta p) (finEquivZMod' p i)) =
        ∑ i : Fin p, (cycloZeta p) ^ i.val := by
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold zetaMod
      change (cycloZeta p) ^ ((i.val : ZMod p)).val = _
      rw [finEquivZMod_apply_val]
    rw [hc, Fin.sum_univ_eq_sum_range, hrng]
  have hunit_sum : ∀ i : Fin pb.dim,
      (∑ c : (ZMod p)ˣ, zetaMod p (cycloZeta p) ((c : ZMod p) * (i.val : ZMod p))) =
        if i = ⟨0, hdim_pos⟩ then ((p : CycloField p) - 1) else -1 := by
    intro i
    by_cases hi0 : i = ⟨0, hdim_pos⟩
    · subst hi0
      simp only [↓reduceIte, Nat.cast_zero, mul_zero, zetaMod_zero, Finset.sum_const,
        Finset.card_univ, hcard_units, nsmul_eq_mul, mul_one,
        Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    · simp only [hi0, ↓reduceIte]
      have hiv_pos : 0 < i.val :=
        Nat.pos_of_ne_zero fun h => hi0 (Fin.ext h)
      have hiv_lt : i.val < p := by omega
      have hi_zmod_ne : (i.val : ZMod p) ≠ 0 := by
        intro h0
        have hdvd := (ZMod.natCast_eq_zero_iff i.val p).mp h0
        have := Nat.le_of_dvd hiv_pos hdvd
        omega
      let iu : (ZMod p)ˣ := Units.mk0 (i.val : ZMod p) hi_zmod_ne
      have hbij : (∑ c : (ZMod p)ˣ, zetaMod p (cycloZeta p) ((c : ZMod p) * (i.val : ZMod p))) =
          ∑ a ∈ Finset.univ.erase (0 : ZMod p), zetaMod p (cycloZeta p) a := by
        refine Finset.sum_bij (fun c _ => (c : ZMod p) * (i.val : ZMod p)) ?_ ?_ ?_
          (fun _ _ => rfl)
        · intro c _
          exact Finset.mem_erase.mpr ⟨mul_ne_zero (Units.ne_zero c) hi_zmod_ne, Finset.mem_univ _⟩
        · intro c₁ _ c₂ _ h
          exact Units.ext (mul_right_cancel₀ hi_zmod_ne h)
        · intro a ha
          let au : (ZMod p)ˣ := Units.mk0 a (Finset.ne_of_mem_erase ha)
          refine ⟨au * iu⁻¹, Finset.mem_univ _, ?_⟩
          change ((au : ZMod p) * ((iu⁻¹ : (ZMod p)ˣ) : ZMod p)) * (iu : ZMod p) = a
          rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]; rfl
      rw [hbij]
      have h0 : (Finset.univ : Finset (ZMod p)) = insert 0 (Finset.univ.erase 0) := by
        rw [Finset.insert_erase (Finset.mem_univ 0)]
      rw [h0, Finset.sum_insert (Finset.notMem_erase 0 _), zetaMod_zero] at hsum_zeta_zero
      linear_combination hsum_zeta_zero
  simp_rw [hunit_sum] at htrace
  have hpm1_ne : ((p : CycloField p) - 1) ≠ 0 := by
    have hq_ne : ((p : ℚ) - 1) ≠ 0 := by
      have : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_ge2
      linarith
    exact_mod_cast hq_ne
  apply mul_left_cancel₀ hpm1_ne
  rw [htrace]
  unfold ratOfGaloisInv
  push_cast
  rw [mul_div_cancel₀ _ hpm1_ne]
  have hsplit : (∑ i : Fin pb.dim, (pb.basis.repr x i : CycloField p) *
      (if i = ⟨0, hdim_pos⟩ then (p : CycloField p) - 1 else -1)) =
      ∑ i : Fin pb.dim,
        ((if i = ⟨0, hdim_pos⟩ then (p : CycloField p) * (pb.basis.repr x i : CycloField p) else 0) -
          (pb.basis.repr x i : CycloField p)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  rw [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq']
  dsimp [pb]
  simp

/-- Any rational number whose cast to `CyclotomicField p ℚ` lies in `Subring.closure {cycloZeta p}`
is an integer (`∃ m : ℤ, q = m`). -/
theorem int_of_ratCast_mem_subring_closure (p : ℕ) [Fact p.Prime] {q : ℚ}
    (hq : (q : CycloField p) ∈ Subring.closure ({cycloZeta p} : Set (CycloField p))) :
    ∃ m : ℤ, q = (m : ℚ) := by
  have : CharZero (CycloField p) := inferInstance
  have hζ := cycloZeta_isPrimitiveRoot p
  let pb := cycloPowerBasis p
  have hdim : pb.dim = p - 1 := cycloPowerBasis_dim p
  have hp_ge2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  have hdim_pos : 0 < pb.dim := by omega
  let IsIntComb : CycloField p → Prop := fun x =>
    ∃ c : Fin pb.dim → ℤ, x = ∑ i : Fin pb.dim, (c i : CycloField p) * pb.basis i
  have hbasis_pow : ∀ i : Fin pb.dim, pb.basis i = (cycloZeta p) ^ i.val := fun i => by
    rw [pb.basis_eq_pow, cycloPowerBasis_gen]
  have hsum_zeta_zero : (cycloZeta p) ^ (p - 1) =
      - ∑ i : Fin pb.dim, (cycloZeta p) ^ i.val := by
    have hne1 : cycloZeta p - 1 ≠ 0 := sub_ne_zero.mpr (hζ.ne_one (by omega : 1 < p))
    have hrng : (∑ k ∈ Finset.range p, (cycloZeta p) ^ k) = 0 := by
      apply mul_right_cancel₀ hne1
      rw [geom_sum_sub_one (cycloZeta p) p, hζ.pow_eq_one, sub_self, zero_mul]
    have hp_succ : p = pb.dim + 1 := by omega
    have hrng_dim : (∑ i : Fin pb.dim, (cycloZeta p) ^ i.val) + (cycloZeta p) ^ pb.dim = 0 := by
      rw [Fin.sum_univ_eq_sum_range, ← Finset.sum_range_succ, ← hp_succ]
      exact hrng
    have hrng' : (∑ i : Fin pb.dim, (cycloZeta p) ^ i.val) + (cycloZeta p) ^ (p - 1) = 0 := by
      rw [← hdim]
      exact hrng_dim
    linear_combination hrng'
  have hmul_zeta : ∀ {x : CycloField p}, IsIntComb x → IsIntComb (cycloZeta p * x) := by
    rintro x ⟨c, rfl⟩
    rw [Finset.mul_sum]
    have hstep : ∀ j : Fin pb.dim, IsIntComb (cycloZeta p * pb.basis j) := by
      intro j
      rw [hbasis_pow j]
      by_cases hlast : j.val + 1 < pb.dim
      · refine ⟨fun i => if i = ⟨j.val + 1, hlast⟩ then 1 else 0, ?_⟩
        rw [Finset.sum_eq_single ⟨j.val + 1, hlast⟩]
        · simp [hbasis_pow, pow_succ']
        · intro i _ hne; simp [hne]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · have hj_eq : j.val + 1 = p - 1 := by omega
        refine ⟨fun _ => -1, ?_⟩
        rw [← pow_succ', hj_eq, hsum_zeta_zero]
        simp [hbasis_pow, Finset.sum_neg_distrib]
    choose d hd using hstep
    refine ⟨fun i => ∑ j : Fin pb.dim, c j * d j i, ?_⟩
    calc
      ∑ j : Fin pb.dim, cycloZeta p * ((c j : CycloField p) * pb.basis j)
          = ∑ j : Fin pb.dim, (c j : CycloField p) * (cycloZeta p * pb.basis j) :=
            Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j : Fin pb.dim, (c j : CycloField p) *
            (∑ i : Fin pb.dim, (d j i : CycloField p) * pb.basis i) :=
            Finset.sum_congr rfl fun j _ => by rw [hd j]
      _ = ∑ i : Fin pb.dim, ((∑ j : Fin pb.dim, c j * d j i : ℤ) : CycloField p) * pb.basis i := by
            simp_rw [Finset.mul_sum, ← mul_assoc]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_mul]
            push_cast; rfl
  have hpow_int : ∀ k : ℕ, IsIntComb ((cycloZeta p) ^ k) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun i => if i = ⟨0, hdim_pos⟩ then 1 else 0, ?_⟩
      rw [Finset.sum_eq_single ⟨0, hdim_pos⟩]
      · simp [hbasis_pow]
      · intro i _ hne; simp [hne]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    | succ k ih =>
      rw [pow_succ']
      exact hmul_zeta ih
  have hclosed : IsIntComb (q : CycloField p) := by
    refine Subring.closure_induction
      (fun y hy => by rw [Set.mem_singleton_iff.mp hy, ← pow_one (cycloZeta p)]; exact hpow_int 1)
      ⟨fun _ => 0, by simp⟩
      (by simpa using hpow_int 0)
      (fun x y _ _ ⟨cx, hcx⟩ ⟨cy, hcy⟩ => ⟨fun i => cx i + cy i, by
        rw [hcx, hcy, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by push_cast; ring⟩)
      (fun x _ ⟨cx, hcx⟩ => ⟨fun i => -cx i, by
        rw [hcx, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => by push_cast; ring⟩)
      (fun x y _ _ hx hy => ?_) hq
    -- Multiplication closure: reduce to `hmul_zeta` by expanding `x` in `pb.basis`
    rcases hx with ⟨cx, rfl⟩
    rw [Finset.sum_mul]
    have hpow_mul : ∀ k : ℕ, IsIntComb ((cycloZeta p) ^ k * y) := by
      intro k
      induction k with
      | zero => simpa using hy
      | succ k ih => rw [pow_succ', mul_assoc]; exact hmul_zeta ih
    choose dy hdy using fun j : Fin pb.dim => hpow_mul j.val
    refine ⟨fun i => ∑ j : Fin pb.dim, cx j * dy j i, ?_⟩
    calc
      ∑ j : Fin pb.dim, (cx j : CycloField p) * pb.basis j * y
          = ∑ j : Fin pb.dim, (cx j : CycloField p) *
              (∑ i : Fin pb.dim, (dy j i : CycloField p) * pb.basis i) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hbasis_pow j, mul_assoc, hdy j]
      _ = ∑ i : Fin pb.dim,
            ((∑ j : Fin pb.dim, cx j * dy j i : ℤ) : CycloField p) * pb.basis i := by
            simp_rw [Finset.mul_sum, ← mul_assoc]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_mul]
            push_cast; rfl
  rcases hclosed with ⟨c, hc⟩
  refine ⟨c ⟨0, hdim_pos⟩, ?_⟩
  have hden_pos : 0 < q.den := q.den_pos
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hden_pos.ne'
  have hq_div : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
  have hzsmul_eq :
      q.num • pb.basis ⟨0, hdim_pos⟩ =
        ∑ i : Fin pb.dim, ((q.den : ℤ) * c i) • pb.basis i := by
    have hmul_den : ((q.den : ℤ) : CycloField p) * (q : CycloField p) = (q.num : CycloField p) := by
      have hrat : ((q.den : ℚ) * q) = (q.num : ℚ) := by
        conv_lhs => arg 2; rw [hq_div]
        exact mul_div_cancel₀ _ hden_ne
      exact_mod_cast hrat
    rw [zsmul_eq_mul, hbasis_pow ⟨0, hdim_pos⟩, pow_zero, mul_one, ← hmul_den, hc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [zsmul_eq_mul]
    push_cast; ring
  let coord0 : CycloField p →+ ℚ :=
    { toFun := fun x => pb.basis.repr x ⟨0, hdim_pos⟩
      map_zero' := by simp
      map_add' := fun x y => by simp }
  have hcoord_basis : ∀ i : Fin pb.dim,
      coord0 (pb.basis i) = if i = ⟨0, hdim_pos⟩ then 1 else 0 := by
    intro i
    dsimp [coord0]
    rw [pb.basis.repr_self]
    by_cases hi : i = ⟨0, hdim_pos⟩
    · subst hi; simp
    · simp [hi, Ne.symm hi]
  have heval0 := congrArg coord0 hzsmul_eq
  rw [map_zsmul, map_sum] at heval0
  simp_rw [map_zsmul, hcoord_basis] at heval0
  rw [Finset.sum_eq_single ⟨0, hdim_pos⟩] at heval0
  · simp only [↓reduceIte, zsmul_eq_mul, mul_one, Int.cast_mul, Int.cast_natCast] at heval0
    rw [hq_div, heval0, mul_div_cancel_left₀ _ hden_ne]
  · intro i _ hne; simp [hne]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- Cyclotomic Pell unit `ε_cyc = P_N(1) / τ_p ∈ ℚ(ζ_p)` for `p = 2n + 1 ≡ 1 (mod 4)`. -/
noncomputable def epsCyclo (p : ℕ) [Fact p.Prime] : CycloField p :=
  (PN_poly p (cycloZeta p)).eval 1 / gaussTau p (cycloZeta p)

lemma epsCyclo_inv {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hp1 : p % 4 = 1) :
    (epsCyclo p)⁻¹ =
      (derivative (F_poly p n (cycloZeta p))).eval 1 / gaussTau p (cycloZeta p) := by
  have : CharZero (CycloField p) := inferInstance
  have hζ := cycloZeta_isPrimitiveRoot p
  have hτ0 := gaussTau_ne_zero hpn hζ
  have hn_even : (-1 : CycloField p) ^ n = 1 := by
    have : ∃ m : ℕ, n = 2 * m := ⟨n / 2, by omega⟩
    rcases this with ⟨m, rfl⟩
    rw [pow_mul, neg_one_sq, one_pow]
  have hτ2 : (gaussTau p (cycloZeta p)) ^ 2 = (p : CycloField p) := by
    have h := gaussTau_sq hpn hζ; rw [hn_even, one_mul] at h; exact h
  have hprod := F_poly_deriv_mul_PN_eval hpn hζ 0
  rw [xr_zero, inv_one, mul_one] at hprod
  apply inv_eq_of_mul_eq_one_right
  unfold epsCyclo
  rw [div_mul_div_comm, mul_comm ((PN_poly p (cycloZeta p)).eval 1), hprod, ← sq, hτ2]
  exact div_self (Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero)

lemma galoisAut_epsCyclo {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hp1 : p % 4 = 1)
    (c : (ZMod p)ˣ) :
    galoisAut p c (epsCyclo p) =
      if chiMod ℤ p (c : ZMod p) = 1 then epsCyclo p else -(epsCyclo p)⁻¹ := by
  conv_lhs => unfold epsCyclo
  rw [map_div₀, galoisAut_PN_eval_one hpn c, galoisAut_gaussTau p c]
  rcases chiMod_eq_one_or_neg_one p (Units.ne_zero c) with hc1 | hcm1
  · have hcE : chiMod (CycloField p) p (c : ZMod p) = 1 := by
      have := congrArg (Int.cast : ℤ → CycloField p) hc1
      simpa [chiMod, chiK] using this
    rw [ite_eq_left_iff.mpr fun h => absurd hc1 h,
      ite_eq_left_iff.mpr fun h => absurd hc1 h, hcE, one_mul]
    rfl
  · have hne1 : chiMod ℤ p (c : ZMod p) ≠ 1 := by omega
    have hcE : chiMod (CycloField p) p (c : ZMod p) = -1 := by
      have := congrArg (Int.cast : ℤ → CycloField p) hcm1
      simpa [chiMod, chiK] using this
    rw [ite_eq_right_iff.mpr fun h => absurd h hne1,
      ite_eq_right_iff.mpr fun h => absurd h hne1, hcE, neg_one_mul, div_neg,
      ← epsCyclo_inv hpn hp1]

/-- Unconditional rational first coordinate `a_p ∈ (1/2) ℤ` of `ε_cyc = a_p + b_p τ_p`. -/
noncomputable def apCyclo (p : ℕ) [Fact p.Prime] : ℚ :=
  ratOfGaloisInv p (epsCyclo p - (epsCyclo p)⁻¹) / 2

/-- Unconditional rational second coordinate `b_p ∈ (1/2) ℤ` of `ε_cyc = a_p + b_p τ_p`. -/
noncomputable def bpCyclo (p : ℕ) [Fact p.Prime] : ℚ :=
  ratOfGaloisInv p ((epsCyclo p + (epsCyclo p)⁻¹) / gaussTau p (cycloZeta p)) / 2

theorem epsCyclo_decomp_and_pell {p n : ℕ} [Fact p.Prime]
    (hpn : p = 2 * n + 1) (hp1 : p % 4 = 1) :
    epsCyclo p = (apCyclo p : CycloField p) + (bpCyclo p : CycloField p) * gaussTau p (cycloZeta p) ∧
    -(epsCyclo p)⁻¹ =
      (apCyclo p : CycloField p) - (bpCyclo p : CycloField p) * gaussTau p (cycloZeta p) ∧
    (apCyclo p) ^ 2 - (p : ℚ) * (bpCyclo p) ^ 2 = -1 ∧
    (derivative (F_poly p n (cycloZeta p))).eval 1 =
      gaussTau p (cycloZeta p) *
        ((bpCyclo p : CycloField p) * gaussTau p (cycloZeta p) - (apCyclo p : CycloField p)) := by
  have : CharZero (CycloField p) := inferInstance
  have hζ := cycloZeta_isPrimitiveRoot p
  have hτ0 := gaussTau_ne_zero hpn hζ
  have hn_even : (-1 : CycloField p) ^ n = 1 := by
    have : ∃ m : ℕ, n = 2 * m := ⟨n / 2, by omega⟩
    rcases this with ⟨m, rfl⟩
    rw [pow_mul, neg_one_sq, one_pow]
  have hτ2 : (gaussTau p (cycloZeta p)) ^ 2 = (p : CycloField p) := by
    have h := gaussTau_sq hpn hζ; rw [hn_even, one_mul] at h; exact h
  have hinv_diff : ∀ c : (ZMod p)ˣ,
      galoisAut p c (epsCyclo p - (epsCyclo p)⁻¹) = epsCyclo p - (epsCyclo p)⁻¹ := by
    intro c
    rw [map_sub, map_inv₀, galoisAut_epsCyclo hpn hp1 c]
    split_ifs <;> simp [sub_eq_add_neg, add_comm]
  have hinv_sum : ∀ c : (ZMod p)ˣ,
      galoisAut p c ((epsCyclo p + (epsCyclo p)⁻¹) / gaussTau p (cycloZeta p)) =
        (epsCyclo p + (epsCyclo p)⁻¹) / gaussTau p (cycloZeta p) := by
    intro c
    rw [map_div₀, map_add, map_inv₀, galoisAut_epsCyclo hpn hp1 c, galoisAut_gaussTau p c]
    rcases chiMod_eq_one_or_neg_one p (Units.ne_zero c) with hc1 | hcm1
    · have hcE : chiMod (CycloField p) p (c : ZMod p) = 1 := by
        have := congrArg (Int.cast : ℤ → CycloField p) hc1
        simpa [chiMod, chiK] using this
      simp [hc1, hcE]
    · have hne1 : chiMod ℤ p (c : ZMod p) ≠ 1 := by omega
      have hcE : chiMod (CycloField p) p (c : ZMod p) = -1 := by
        have := congrArg (Int.cast : ℤ → CycloField p) hcm1
        simpa [chiMod, chiK] using this
      rw [ite_eq_right_iff.mpr fun h => absurd h hne1, hcE, neg_one_mul, inv_neg, inv_inv]
      field_simp [hτ0]; ring
  have hdiff_eq : (2 : CycloField p) * (apCyclo p : CycloField p) =
      epsCyclo p - (epsCyclo p)⁻¹ := by
    unfold apCyclo
    push_cast
    rw [ratOfGaloisInv_spec p hinv_diff]
    ring
  have hsum_eq : (2 : CycloField p) * (bpCyclo p : CycloField p) * gaussTau p (cycloZeta p) =
      epsCyclo p + (epsCyclo p)⁻¹ := by
    unfold bpCyclo
    push_cast
    rw [ratOfGaloisInv_spec p hinv_sum]
    field_simp [hτ0]
  have heps : epsCyclo p =
      (apCyclo p : CycloField p) + (bpCyclo p : CycloField p) * gaussTau p (cycloZeta p) := by
    linear_combination -(1 / 2 : CycloField p) * hdiff_eq - (1 / 2 : CycloField p) * hsum_eq
  have heps_inv : -(epsCyclo p)⁻¹ =
      (apCyclo p : CycloField p) - (bpCyclo p : CycloField p) * gaussTau p (cycloZeta p) := by
    linear_combination -(1 / 2 : CycloField p) * hdiff_eq + (1 / 2 : CycloField p) * hsum_eq
  have heps_ne : epsCyclo p ≠ 0 := by
    unfold epsCyclo
    have hprod := F_poly_deriv_mul_PN_eval hpn hζ 0
    rw [xr_zero, inv_one, mul_one] at hprod
    have hPN0 : (PN_poly p (cycloZeta p)).eval 1 ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hprod
      exact Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero hprod.symm
    exact div_ne_zero hPN0 hτ0
  have hpell : (apCyclo p) ^ 2 - (p : ℚ) * (bpCyclo p) ^ 2 = -1 := by
    apply Rat.cast_injective (α := CycloField p)
    push_cast
    calc
      (apCyclo p : CycloField p) ^ 2 - (p : CycloField p) * (bpCyclo p : CycloField p) ^ 2
          = ((apCyclo p : CycloField p) + (bpCyclo p : CycloField p) * gaussTau p (cycloZeta p)) *
              ((apCyclo p : CycloField p) - (bpCyclo p : CycloField p) * gaussTau p (cycloZeta p)) := by
            rw [← hτ2]; ring
      _ = epsCyclo p * (-(epsCyclo p)⁻¹) := by rw [← heps, ← heps_inv]
      _ = -1 := by rw [mul_neg, mul_inv_cancel₀ heps_ne]
  have hFp1 : (derivative (F_poly p n (cycloZeta p))).eval 1 =
      gaussTau p (cycloZeta p) *
        ((bpCyclo p : CycloField p) * gaussTau p (cycloZeta p) - (apCyclo p : CycloField p)) := by
    have h1 := epsCyclo_inv hpn hp1
    rw [eq_div_iff hτ0] at h1
    rw [← h1]
    linear_combination -gaussTau p (cycloZeta p) * heps_inv
  exact ⟨heps, heps_inv, hpell, hFp1⟩

private lemma rat_int_of_prime_mul_sq_int {p : ℕ} [Fact p.Prime] {q : ℚ} {M : ℤ}
    (heq : (p : ℚ) * q ^ 2 = (M : ℚ)) : ∃ B : ℤ, q = (B : ℚ) := by
  have hp_prime : Nat.Prime p := Fact.out
  have hd_pos : 0 < q.den := q.den_pos
  have hd_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
  have hclear : (p : ℤ) * q.num ^ 2 = M * (q.den : ℤ) ^ 2 := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [hq, div_pow] at heq
    have hd2_ne : (q.den : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 hd_ne
    field_simp [hd2_ne] at heq
    linear_combination heq
  have hclear_nat : p * q.num.natAbs ^ 2 = M.natAbs * q.den ^ 2 := by
    have habs := congrArg Int.natAbs hclear
    simpa [Int.natAbs_mul, Int.natAbs_pow] using habs
  have hd_eq1 : q.den = 1 := by
    by_contra hne1
    rcases Nat.exists_prime_and_dvd hne1 with ⟨r, hr_prime, hr_dvd⟩
    have hr2_dvd_den2 : r ^ 2 ∣ q.den ^ 2 := pow_dvd_pow_of_dvd hr_dvd 2
    have hr2_dvd_lhs : r ^ 2 ∣ p * q.num.natAbs ^ 2 := by
      rw [hclear_nat]
      exact dvd_mul_of_dvd_right hr2_dvd_den2 M.natAbs
    have hcop_nat : Nat.Coprime (r ^ 2) (q.num.natAbs ^ 2) := by
      refine ((hr_prime.coprime_iff_not_dvd.mpr fun hd => ?_).pow_left 2).pow_right 2
      have hg : r ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd hd hr_dvd
      rw [q.reduced] at hg
      exact hr_prime.not_dvd_one hg
    have hr2_dvd_p : r ^ 2 ∣ p := hcop_nat.dvd_of_dvd_mul_right hr2_dvd_lhs
    have hr_dvd_p : r ∣ p := dvd_trans ⟨r, sq r⟩ hr2_dvd_p
    rcases hp_prime.eq_one_or_self_of_dvd r hr_dvd_p with hr1 | hrp
    · exact hr_prime.ne_one hr1
    · subst hrp
      have hle : r ^ 2 ≤ r := Nat.le_of_dvd hr_prime.pos hr2_dvd_p
      have hr2 := hr_prime.two_le
      rw [sq] at hle
      nlinarith
  have hres : q = (q.num : ℚ) := by
    calc
      q = (q.num : ℚ) / (q.den : ℚ) := hq
      _ = (q.num : ℚ) := by rw [hd_eq1, Nat.cast_one, div_one]
  exact ⟨q.num, hres⟩

/-- Half-integrality `(2 a_p, 2 b_p) ∈ ℤ²`, `a_p ≠ 0`, and strict positivity `0 < b_p`
for `(apCyclo p, bpCyclo p)`. -/
theorem apCyclo_bpCyclo_props {p n : ℕ} [Fact p.Prime]
    (hpn : p = 2 * n + 1) (hn : 2 ≤ n) (hp1 : p % 4 = 1) :
    (∃ A B : ℤ, apCyclo p = (A : ℚ) / 2 ∧ bpCyclo p = (B : ℚ) / 2 ∧
      A ^ 2 - (p : ℤ) * B ^ 2 = -4 ∧ 0 < B) ∧
    apCyclo p ≠ 0 ∧
    0 < bpCyclo p := by
  have : CharZero (CycloField p) := inferInstance
  let ζ := cycloZeta p
  have hζ : IsPrimitiveRoot ζ p := cycloZeta_isPrimitiveRoot p
  let S_ring := Subring.closure ({ζ} : Set (CycloField p))
  have hζ_mem : ζ ∈ S_ring := Subring.subset_closure (Set.mem_singleton ζ)
  -- Cyclotomic units `(1 - ζ^m) / (1 - ζ)` and `(1 - ζ) / (1 - ζ^m)` lie in `ℤ[ζ]`
  have h1_sub_ζ_ne : 1 - ζ ≠ 0 := sub_ne_zero.mpr (Ne.symm (hζ.ne_one (by omega : 1 < p)))
  have hunit_div : ∀ {m : ℕ}, 1 ≤ m → m < p →
      (1 - ζ ^ m) / (1 - ζ) ∈ S_ring ∧ (1 - ζ) / (1 - ζ ^ m) ∈ S_ring := by
    intro m hm1 hmp
    have hm_ne0 : (m : ZMod p) ≠ 0 := by
      intro h0
      have hdvd := (ZMod.natCast_eq_zero_iff m p).mp h0
      have := Nat.le_of_dvd (by omega : 0 < m) hdvd
      omega
    have h1_sub_m_ne : 1 - ζ ^ m ≠ 0 := by
      intro h0
      have hm1_eq : ζ ^ m = 1 := (sub_eq_zero.mp h0).symm
      have hdvd := hζ.pow_eq_one_iff_dvd m |>.mp hm1_eq
      have := Nat.le_of_dvd (by omega : 0 < m) hdvd
      omega
    have hdiv1 : (1 - ζ ^ m) / (1 - ζ) = ∑ j ∈ Finset.range m, ζ ^ j := by
      rw [div_eq_iff h1_sub_ζ_ne, mul_comm]; exact (one_sub_mul_geom_sum ζ m).symm
    have hmem1 : (1 - ζ ^ m) / (1 - ζ) ∈ S_ring := by
      rw [hdiv1]
      exact Subring.sum_mem S_ring fun j _ => Subring.pow_mem S_ring hζ_mem j
    let m' : ℕ := ((m : ZMod p)⁻¹).val
    have hmm'_mod : (m * m') % p = 1 := by
      have h1 : ((m * m' : ℕ) : ZMod p) = 1 := by
        dsimp [m']
        rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.mul_inv_of_unit _ (isUnit_iff_ne_zero.mpr hm_ne0)]
      have hv := congrArg ZMod.val h1
      rwa [ZMod.val_natCast, ZMod.val_one p] at hv
    have hpow_mm' : (ζ ^ m) ^ m' = ζ := by
      rw [← pow_mul]
      conv_lhs => rw [← Nat.mod_add_div (m * m') p]
      rw [pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one, hmm'_mod, pow_one]
    have hdiv2 : (1 - ζ) / (1 - ζ ^ m) = ∑ j ∈ Finset.range m', (ζ ^ m) ^ j := by
      rw [div_eq_iff h1_sub_m_ne, mul_comm]
      have hg := one_sub_mul_geom_sum (ζ ^ m) m'
      rw [hpow_mm'] at hg
      exact hg.symm
    have hmem2 : (1 - ζ) / (1 - ζ ^ m) ∈ S_ring := by
      rw [hdiv2]
      exact Subring.sum_mem S_ring fun j _ =>
        Subring.pow_mem S_ring (Subring.pow_mem S_ring hζ_mem m) j
    exact ⟨hmem1, hmem2⟩
  -- Deduce `epsCyclo p ∈ S_ring` and `(epsCyclo p)⁻¹ ∈ S_ring`
  have hPN_div_mem : (PN_poly p ζ).eval 1 / (1 - ζ) ^ n ∈ S_ring := by
    have heq : (PN_poly p ζ).eval 1 / (1 - ζ) ^ n =
        ∏ b ∈ nonresFinset p, ((1 - ζ ^ b.val) / (1 - ζ)) := by
      rw [PN_poly_eval_one_eq_nonresFinset, Finset.prod_div_distrib, Finset.prod_const,
        card_nonresFinset hpn]
      rfl
    rw [heq]
    refine Subring.prod_mem S_ring fun b hb => ?_
    have hb0 : b ≠ 0 := ((mem_nonresFinset_iff p b).mp hb).1
    have hb_pos : 1 ≤ b.val := Nat.pos_of_ne_zero fun h => hb0 ((ZMod.val_eq_zero _).mp h)
    exact (hunit_div hb_pos b.val_lt).1
  have hF_div_mem : (derivative (F_poly p n ζ)).eval 1 / (1 - ζ) ^ n ∈ S_ring := by
    have heq : (derivative (F_poly p n ζ)).eval 1 / (1 - ζ) ^ n =
        ∏ a ∈ resFinset p, ((1 - ζ ^ a.val) / (1 - ζ)) := by
      rw [F_poly_deriv_eval_one_eq_resFinset hpn, Finset.prod_div_distrib, Finset.prod_const,
        card_resFinset hpn]
      rfl
    rw [heq]
    refine Subring.prod_mem S_ring fun a ha => ?_
    have ha0 : a ≠ 0 := ((mem_resFinset_iff p a).mp ha).1
    have ha_pos : 1 ≤ a.val := Nat.pos_of_ne_zero fun h => ha0 ((ZMod.val_eq_zero _).mp h)
    exact (hunit_div ha_pos a.val_lt).1
  have htau_div_mem : (1 - ζ) ^ n / gaussTau p ζ ∈ S_ring := by
    have hkron := kronecker_product_gaussTau hpn (by omega : 1 ≤ n)
    change kroneckerProd p n ζ = (-1 : CycloField p) ^ n * chiK (CycloField p) p 2 * gaussTau p ζ at hkron
    have hn_even : (-1 : CycloField p) ^ n = 1 := by
      have : ∃ m : ℕ, n = 2 * m := ⟨n / 2, by omega⟩
      rcases this with ⟨m, rfl⟩
      rw [pow_mul, neg_one_sq, one_pow]
    have hc2_sq : chiK (CycloField p) p 2 * chiK (CycloField p) p 2 = 1 :=
      chiK_two_sq (CycloField p) p (by omega : 2 < p)
    rw [hn_even, one_mul] at hkron
    have htau_eq : gaussTau p ζ =
        chiK (CycloField p) p 2 *
          ∏ k ∈ Finset.Icc 1 n, (-(ζ ^ ((p - 1) * k)) * (1 - ζ ^ (2 * k))) := by
      have h1 : chiK (CycloField p) p 2 * kroneckerProd p n ζ = gaussTau p ζ := by
        rw [hkron, ← mul_assoc, hc2_sq, one_mul]
      rw [← h1]
      congr 1
      unfold kroneckerProd
      refine Finset.prod_congr rfl fun k _ => ?_
      have hpow1 : ζ ^ ((p - 1) * k) * ζ ^ (2 * k) = ζ ^ k := by
        rw [← pow_add, pred_mul_add_two_mul (by omega : 1 ≤ p),
          pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
      linear_combination -hpow1
    have hrew : (1 - ζ) ^ n / gaussTau p ζ =
        chiK (CycloField p) p 2 *
          ∏ k ∈ Finset.Icc 1 n, (-(ζ ^ (k : ℕ)) * ((1 - ζ) / (1 - ζ ^ (2 * k)))) := by
      rw [div_eq_iff (gaussTau_ne_zero hpn hζ), htau_eq]
      have hcard : n = (Finset.Icc 1 n).card := by rw [Nat.card_Icc]; omega
      conv_lhs => rw [hcard]
      rw [← Finset.prod_const]
      calc
        ∏ k ∈ Finset.Icc 1 n, (1 - ζ)
            = (chiK (CycloField p) p 2 * chiK (CycloField p) p 2) *
                ∏ k ∈ Finset.Icc 1 n,
                  ((-(ζ ^ (k : ℕ)) * ((1 - ζ) / (1 - ζ ^ (2 * k)))) *
                    (-(ζ ^ ((p - 1) * k)) * (1 - ζ ^ (2 * k)))) := by
              rw [hc2_sq, one_mul]
              refine Finset.prod_congr rfl fun k hk => ?_
              simp only [Finset.mem_Icc] at hk
              have h1k : ζ ^ k * ζ ^ ((p - 1) * k) = 1 := by
                rw [← pow_add, add_pred_mul (by omega : 1 ≤ p), pow_mul, hζ.pow_eq_one, one_pow]
              have h1_sub_ne : 1 - ζ ^ (2 * k) ≠ 0 := by
                intro h0
                have hdvd := hζ.pow_eq_one_iff_dvd (2 * k) |>.mp (sub_eq_zero.mp h0).symm
                have := Nat.le_of_dvd (by omega : 0 < 2 * k) hdvd
                omega
              calc
                (1 - ζ) = (ζ ^ k * ζ ^ ((p - 1) * k)) *
                    (((1 - ζ) / (1 - ζ ^ (2 * k))) * (1 - ζ ^ (2 * k))) := by
                      rw [h1k, one_mul, div_mul_cancel₀ _ h1_sub_ne]
                _ = (-(ζ ^ k) * ((1 - ζ) / (1 - ζ ^ (2 * k)))) *
                      (-(ζ ^ ((p - 1) * k)) * (1 - ζ ^ (2 * k))) := by ring
        _ = chiK (CycloField p) p 2 *
              (∏ k ∈ Finset.Icc 1 n, (-(ζ ^ (k : ℕ)) * ((1 - ζ) / (1 - ζ ^ (2 * k))))) *
              (chiK (CycloField p) p 2 *
                ∏ k ∈ Finset.Icc 1 n, (-(ζ ^ ((p - 1) * k)) * (1 - ζ ^ (2 * k)))) := by
              rw [Finset.prod_mul_distrib]; ring
    rw [hrew]
    refine Subring.mul_mem S_ring ?_ (Subring.prod_mem S_ring fun k hk => ?_)
    · exact intCast_mem S_ring _
    · simp only [Finset.mem_Icc] at hk
      refine Subring.mul_mem S_ring
        (Subring.neg_mem S_ring (Subring.pow_mem S_ring hζ_mem k)) ?_
      exact (hunit_div (by omega : 1 ≤ 2 * k) (by omega : 2 * k < p)).2
  have heps_mem : epsCyclo p ∈ S_ring := by
    have heq : epsCyclo p = ((PN_poly p ζ).eval 1 / (1 - ζ) ^ n) * ((1 - ζ) ^ n / gaussTau p ζ) := by
      unfold epsCyclo
      exact (div_mul_div_cancel₀ (pow_ne_zero n h1_sub_ζ_ne)).symm
    rw [heq]
    exact Subring.mul_mem S_ring hPN_div_mem htau_div_mem
  have heps_inv_mem : (epsCyclo p)⁻¹ ∈ S_ring := by
    have heq : (epsCyclo p)⁻¹ =
        ((derivative (F_poly p n ζ)).eval 1 / (1 - ζ) ^ n) * ((1 - ζ) ^ n / gaussTau p ζ) := by
      rw [epsCyclo_inv hpn hp1]
      exact (div_mul_div_cancel₀ (pow_ne_zero n h1_sub_ζ_ne)).symm
    rw [heq]
    exact Subring.mul_mem S_ring hF_div_mem htau_div_mem
  rcases epsCyclo_decomp_and_pell hpn hp1 with ⟨heps, heps_inv, hpell, _⟩
  have h2a_mem : ((2 * apCyclo p : ℚ) : CycloField p) ∈ S_ring := by
    have h2a_eq : ((2 * apCyclo p : ℚ) : CycloField p) = epsCyclo p - (epsCyclo p)⁻¹ := by
      push_cast; linear_combination -heps - heps_inv
    rw [h2a_eq]
    exact Subring.sub_mem S_ring heps_mem heps_inv_mem
  rcases int_of_ratCast_mem_subring_closure p h2a_mem with ⟨A, hA⟩
  have hap_A : apCyclo p = (A : ℚ) / 2 := by linarith
  have h2b_sq : (p : ℚ) * (2 * bpCyclo p) ^ 2 = ((A ^ 2 + 4 : ℤ) : ℚ) := by
    push_cast
    have hA_sq : (2 * apCyclo p) ^ 2 = (A : ℚ) ^ 2 := by rw [hA]
    linear_combination -4 * hpell + hA_sq
  rcases rat_int_of_prime_mul_sq_int h2b_sq with ⟨B, hB⟩
  have hbp_B : bpCyclo p = (B : ℚ) / 2 := by linarith
  have hpell4 : A ^ 2 - (p : ℤ) * B ^ 2 = -4 := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [← hA, ← hB]
    linear_combination 4 * hpell
  have hap_ne0 : apCyclo p ≠ 0 := by
    intro h0
    have hA0 : A = 0 := by rw [hap_A, div_eq_zero_iff] at h0; exact_mod_cast h0.resolve_right two_ne_zero
    rw [hA0] at hpell4
    have hpB : (p : ℤ) * B ^ 2 = 4 := by linarith
    have hp5 : (5 : ℤ) ≤ (p : ℤ) := by exact_mod_cast (by omega : 5 ≤ p)
    by_cases hB0 : B = 0
    · rw [hB0] at hpB; norm_num at hpB
    · have hB2 : 1 ≤ B ^ 2 := by
        have : 1 ≤ |B| := Int.one_le_abs hB0
        have hsq : |B| ^ 2 = B ^ 2 := sq_abs B
        nlinarith
      nlinarith
  -- Positivity `0 < bpCyclo p` via `cycloToComplex p`
  have hbp_pos : 0 < bpCyclo p := by
    have hPN_pos : ∃ rPN : ℝ, 0 < rPN ∧
        cycloToComplex p ((PN_poly p ζ).eval 1) = (rPN : ℂ) := by
      have hfactor : ∀ b ∈ nonresFinset p,
          1 - (complexZeta p) ^ b.val =
            (-Complex.I) * ((2 * Real.sin (Real.pi * (b.val : ℝ) / (p : ℝ)) : ℝ) : ℂ) *
              Complex.exp (((Real.pi * (b.val : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I) := by
        intro b _
        rw [complexZeta_pow,
          show (((2 * Real.pi * (b.val : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I) =
            2 * (((Real.pi * (b.val : ℝ) / (p : ℝ) : ℝ) : ℂ)) * Complex.I by push_cast; ring,
          one_sub_complex_exp_two_I]
        push_cast; ring
      let rPN : ℝ := ∏ b ∈ nonresFinset p, (2 * Real.sin (Real.pi * (b.val : ℝ) / (p : ℝ)))
      have hrPN_pos : 0 < rPN := by
        dsimp [rPN]
        refine Finset.prod_pos fun b hb => ?_
        have hb0 : b ≠ 0 := ((mem_nonresFinset_iff p b).mp hb).1
        have hb_pos : 0 < b.val := Nat.pos_of_ne_zero fun h => hb0 ((ZMod.val_eq_zero _).mp h)
        have hb_lt : b.val < p := b.val_lt
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : Nat.Prime p).pos
        have h1 : 0 < Real.pi * (b.val : ℝ) / (p : ℝ) := by
          have : (0 : ℝ) < (b.val : ℝ) := by exact_mod_cast hb_pos
          positivity
        have h2 : Real.pi * (b.val : ℝ) / (p : ℝ) < Real.pi := by
          rw [div_lt_iff₀ hp_pos]
          have : (b.val : ℝ) < (p : ℝ) := by exact_mod_cast hb_lt
          nlinarith [Real.pi_pos]
        exact mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi h1 h2)
      refine ⟨rPN, hrPN_pos, ?_⟩
      rw [PN_poly_eval_one_eq_nonresFinset, map_prod]
      have hmap_fac : (∏ b ∈ nonresFinset p, cycloToComplex p (1 - zetaMod p ζ b)) =
          ∏ b ∈ nonresFinset p, (1 - (complexZeta p) ^ b.val) :=
        Finset.prod_congr rfl fun b _ => by
          dsimp [zetaMod, ζ]
          rw [map_sub, map_one, map_pow, cycloToComplex_zeta]
      rw [hmap_fac, Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Finset.prod_const, card_nonresFinset hpn, ← Complex.exp_sum]
      have hsum_N : 2 * (∑ b ∈ nonresFinset p, b.val) = n * p := by
        have hrefl : (∑ b ∈ nonresFinset p, b.val) = ∑ b ∈ nonresFinset p, (-b).val := by
          refine Finset.sum_bij (fun b _ => -b) ?_ ?_ ?_ (fun b _ => by rw [neg_neg])
          · intro b hb
            rcases (mem_nonresFinset_iff p b).mp hb with ⟨hb0, hcb⟩
            refine (mem_nonresFinset_iff p (-b)).mpr ⟨neg_ne_zero.mpr hb0, ?_⟩
            have hm1 : chiMod ℤ p (-1) = 1 := by
              rw [chiMod_int_neg_one hpn]
              have : ∃ m : ℕ, n = 2 * m := ⟨n / 2, by omega⟩
              rcases this with ⟨m, rfl⟩
              rw [pow_mul, neg_one_sq, one_pow]
            rw [show (-b : ZMod p) = (-1 : ZMod p) * b by ring, chiMod_int_mul, hm1, hcb, one_mul]
          · intro b₁ _ b₂ _ h; exact neg_inj.mp h
          · intro b hb
            rcases (mem_nonresFinset_iff p b).mp hb with ⟨hb0, hcb⟩
            refine ⟨-b, (mem_nonresFinset_iff p (-b)).mpr ⟨neg_ne_zero.mpr hb0, ?_⟩, neg_neg b⟩
            have hm1 : chiMod ℤ p (-1) = 1 := by
              rw [chiMod_int_neg_one hpn]
              have : ∃ m : ℕ, n = 2 * m := ⟨n / 2, by omega⟩
              rcases this with ⟨m, rfl⟩
              rw [pow_mul, neg_one_sq, one_pow]
            rw [show (-b : ZMod p) = (-1 : ZMod p) * b by ring, chiMod_int_mul, hm1, hcb, one_mul]
        have hpair : ∀ b ∈ nonresFinset p, b.val + (-b).val = p := by
          intro b hb
          have hb0 : b ≠ 0 := ((mem_nonresFinset_iff p b).mp hb).1
          simp only [ZMod.neg_val, hb0, ite_false]
          have := b.val_lt
          omega
        calc
          2 * (∑ b ∈ nonresFinset p, b.val)
              = (∑ b ∈ nonresFinset p, b.val) + (∑ b ∈ nonresFinset p, (-b).val) := by
                rw [← hrefl, two_mul]
          _ = ∑ b ∈ nonresFinset p, (b.val + (-b).val) := (Finset.sum_add_distrib).symm
          _ = n * p := by
                rw [Finset.sum_congr rfl hpair, Finset.sum_const, card_nonresFinset hpn,
                  smul_eq_mul]
      have hn_even : ∃ m : ℕ, n = 2 * m := ⟨n / 2, by omega⟩
      rcases hn_even with ⟨m, hm⟩
      have hsum_mp : (∑ b ∈ nonresFinset p, b.val) = m * p := by
        have h2 : 2 * (∑ b ∈ nonresFinset p, b.val) = 2 * (m * p) := by
          rw [hsum_N, hm, mul_assoc]
        omega
      have hexp_N : Complex.exp
          (∑ b ∈ nonresFinset p, (((Real.pi * (b.val : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I)) =
          (-1 : ℂ) ^ m := by
        have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero
        have hcast_sum : (∑ b ∈ nonresFinset p, (b.val : ℂ)) = (m : ℂ) * (p : ℂ) := by
          exact_mod_cast hsum_mp
        have hsum_eq : (∑ b ∈ nonresFinset p,
            (((Real.pi * (b.val : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I)) =
            (m : ℂ) * ((Real.pi : ℂ) * Complex.I) := by
          calc
            (∑ b ∈ nonresFinset p, (((Real.pi * (b.val : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I))
                = ((Real.pi : ℂ) * Complex.I / (p : ℂ)) * (∑ b ∈ nonresFinset p, (b.val : ℂ)) := by
                  rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun b _ => by push_cast; ring
            _ = ((Real.pi : ℂ) * Complex.I / (p : ℂ)) * ((m : ℂ) * (p : ℂ)) := by rw [hcast_sum]
            _ = (m : ℂ) * ((Real.pi : ℂ) * Complex.I) := by field_simp [hp_ne]
        rw [hsum_eq, Complex.exp_natCast_mul, Complex.exp_pi_mul_I]
      have hnegI : (-Complex.I) ^ n = (-1 : ℂ) ^ m := by
        rw [hm, pow_mul, show (-Complex.I) ^ 2 = (-1 : ℂ) by simp [sq]]
      have hrPN_cast : (∏ b ∈ nonresFinset p,
          ((2 * Real.sin (Real.pi * (b.val : ℝ) / (p : ℝ)) : ℝ) : ℂ)) = (rPN : ℂ) := by
        dsimp [rPN]; push_cast; rfl
      rw [hrPN_cast, hexp_N, hnegI]
      have hε : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      calc
        (-1 : ℂ) ^ m * (rPN : ℂ) * (-1 : ℂ) ^ m
            = ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) * (rPN : ℂ) := by ring
        _ = (rPN : ℂ) := by rw [hε, one_mul]
    rcases hPN_pos with ⟨rPN, hrPN_pos, hrPN_eq⟩
    have hsqrt_pos : 0 < Real.sqrt (p : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast (Fact.out : Nat.Prime p).pos)
    let rEps : ℝ := rPN / Real.sqrt (p : ℝ)
    have hrEps_pos : 0 < rEps := div_pos hrPN_pos hsqrt_pos
    have heps_C : cycloToComplex p (epsCyclo p) = (rEps : ℂ) := by
      unfold epsCyclo
      rw [map_div₀, hrPN_eq, cycloToComplex_gaussTau_mod1 hpn (by omega) hp1]
      dsimp [rEps]; push_cast; rfl
    have h2b_C : cycloToComplex p (epsCyclo p + (epsCyclo p)⁻¹) =
        cycloToComplex p (2 * (bpCyclo p : CycloField p) * gaussTau p ζ) := by
      congr 1; linear_combination heps - heps_inv
    rw [map_add, map_inv₀, heps_C, map_mul, map_mul, map_ofNat, cycloToComplex_ratCast,
      cycloToComplex_gaussTau_mod1 hpn (by omega) hp1] at h2b_C
    have hreal_eq : rEps + rEps⁻¹ = 2 * (bpCyclo p : ℝ) * Real.sqrt (p : ℝ) := by
      apply Complex.ofReal_injective
      push_cast
      exact h2b_C
    have hsum_pos : 0 < rEps + rEps⁻¹ := add_pos hrEps_pos (inv_pos.mpr hrEps_pos)
    rw [hreal_eq] at hsum_pos
    have hbp_real : 0 < (bpCyclo p : ℝ) := by nlinarith
    exact_mod_cast hbp_real
  have hB_pos : 0 < B := by
    have : (0 : ℚ) < (B : ℚ) := by linarith
    exact_mod_cast this
  exact ⟨⟨A, B, hap_A, hbp_B, hpell4, hB_pos⟩, hap_ne0, hbp_pos⟩

private lemma prod_half_pair_filter_chi {p n : ℕ} [Fact p.Prime]
    (hpn : p = 2 * n + 1) (hp1 : p % 4 = 1) {c : ZMod p} (hc : c ≠ 0) :
    let ζ := cycloZeta p
    let f : ZMod p → CycloField p := fun a => 1 - zetaMod p ζ a
    (∏ i ∈ (Finset.Icc 1 n).filter (fun i : ℕ => chiMod ℤ p (c * (i : ZMod p)) = 1),
        (f (c * (i : ZMod p)) * f (-(c * (i : ZMod p))))) =
      (derivative (F_poly p n ζ)).eval 1 ∧
    (∏ i ∈ (Finset.Icc 1 n).filter (fun i : ℕ => chiMod ℤ p (c * (i : ZMod p)) = -1),
        (f (c * (i : ZMod p)) * f (-(c * (i : ZMod p))))) =
      (PN_poly p ζ).eval 1 := by
  intro ζ f
  have hm1_chi : chiMod ℤ p (-1) = 1 := by
    rw [chiMod_int_neg_one hpn]
    have : ∃ m : ℕ, n = 2 * m := ⟨n / 2, by omega⟩
    rcases this with ⟨m, rfl⟩
    rw [pow_mul, neg_one_sq, one_pow]
  have hinj_pos : Set.InjOn (fun i : ℕ => c * (i : ZMod p)) ↑(Finset.Icc 1 n) := by
    intro i₁ hi₁ i₂ hi₂ h
    rw [Finset.mem_coe, Finset.mem_Icc] at hi₁ hi₂
    have hi := mul_left_cancel₀ hc h
    have hv := congrArg ZMod.val hi
    rw [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
    exact hv
  have hinj_neg : Set.InjOn (fun i : ℕ => -(c * (i : ZMod p))) ↑(Finset.Icc 1 n) := by
    intro i₁ hi₁ i₂ hi₂ h
    exact hinj_pos hi₁ hi₂ (neg_inj.mp h)
  have hdisj_all : Disjoint
      ((Finset.Icc 1 n).image (fun i : ℕ => c * (i : ZMod p)))
      ((Finset.Icc 1 n).image (fun i : ℕ => -(c * (i : ZMod p)))) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨j, hj, heq⟩
    rw [Finset.mem_Icc] at hi hj
    have hsum0 : c * ((i + j : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_add, mul_add, ← heq, neg_add_cancel]
    have hij0 := (mul_eq_zero.mp hsum0).resolve_left hc
    have hdvd := (ZMod.natCast_eq_zero_iff (i + j) p).mp hij0
    have := Nat.le_of_dvd (by omega : 0 < i + j) hdvd
    omega
  -- Helper for target sign `s ∈ {1, -1}`
  have hfor_sign : ∀ (s : ℤ) (T : Finset (ZMod p)),
      (∀ a : ZMod p, a ∈ T ↔ a ≠ 0 ∧ chiMod ℤ p a = s) →
      (∏ i ∈ (Finset.Icc 1 n).filter (fun i : ℕ => chiMod ℤ p (c * (i : ZMod p)) = s),
          (f (c * (i : ZMod p)) * f (-(c * (i : ZMod p))))) =
        ∏ a ∈ T, f a := by
    intro s T hT
    let S := (Finset.Icc 1 n).filter (fun i : ℕ => chiMod ℤ p (c * (i : ZMod p)) = s)
    have hsub1 : S.image (fun i : ℕ => c * (i : ZMod p)) ⊆ T := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      rw [Finset.mem_filter, Finset.mem_Icc] at hi
      refine (hT _).mpr ⟨mul_ne_zero hc ?_, hi.2⟩
      intro h0
      have hdvd := (ZMod.natCast_eq_zero_iff i p).mp h0
      have := Nat.le_of_dvd (by omega : 0 < i) hdvd
      omega
    have hsub2 : S.image (fun i : ℕ => -(c * (i : ZMod p))) ⊆ T := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      have hmem1 : c * (i : ZMod p) ∈ T := hsub1 (Finset.mem_image_of_mem _ hi)
      rcases (hT _).mp hmem1 with ⟨hne0, hcs⟩
      refine (hT _).mpr ⟨neg_ne_zero.mpr hne0, ?_⟩
      rw [show -(c * (i : ZMod p)) = (-1 : ZMod p) * (c * (i : ZMod p)) by ring,
        chiMod_int_mul, hm1_chi, hcs, one_mul]
    have hdisj_S : Disjoint
        (S.image (fun i : ℕ => c * (i : ZMod p)))
        (S.image (fun i : ℕ => -(c * (i : ZMod p)))) :=
      Disjoint.mono (Finset.image_subset_image (Finset.filter_subset _ _))
        (Finset.image_subset_image (Finset.filter_subset _ _)) hdisj_all
    have hcov : S.image (fun i : ℕ => c * (i : ZMod p)) ∪
        S.image (fun i : ℕ => -(c * (i : ZMod p))) = T := by
      refine Finset.Subset.antisymm (Finset.union_subset hsub1 hsub2) ?_
      -- Every `a ∈ T` has `(c⁻¹ * a).val ∈ [1..n]` or `(-(c⁻¹ * a)).val ∈ [1..n]`
      intro a ha
      rcases (hT a).mp ha with ⟨ha0, hca⟩
      let cu : (ZMod p)ˣ := Units.mk0 c hc
      let b : ZMod p := ((cu⁻¹ : (ZMod p)ˣ) : ZMod p) * a
      have hb0 : b ≠ 0 := mul_ne_zero (Units.ne_zero _) ha0
      have hcb : c * b = a := by
        dsimp [b]
        have hcu : c * ((cu⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := by
          change (cu : ZMod p) * ((cu⁻¹ : (ZMod p)ˣ) : ZMod p) = 1
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
        rw [← mul_assoc, hcu, one_mul]
      by_cases hle : b.val ≤ n
      · have hb_pos : 1 ≤ b.val := zmod_val_pos_of_ne_zero hb0
        apply Finset.mem_union_left
        refine Finset.mem_image.mpr ⟨b.val, Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hb_pos, hle⟩, ?_⟩, ?_⟩
        · rwa [ZMod.natCast_zmod_val, hcb]
        · rwa [ZMod.natCast_zmod_val]
      · have hneg_le : (-b).val ≤ n := by
          simp only [ZMod.neg_val, hb0, ite_false]; omega
        have hneg_pos : 1 ≤ (-b).val := zmod_val_pos_of_ne_zero (neg_ne_zero.mpr hb0)
        apply Finset.mem_union_right
        refine Finset.mem_image.mpr ⟨(-b).val, Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hneg_pos, hneg_le⟩, ?_⟩, ?_⟩
        · rw [ZMod.natCast_zmod_val, mul_neg, hcb,
            show (-a : ZMod p) = (-1 : ZMod p) * a by ring, chiMod_int_mul, hm1_chi, hca, one_mul]
        · rw [ZMod.natCast_zmod_val, mul_neg, neg_neg, hcb]
    rw [← hcov, Finset.prod_union hdisj_S,
      Finset.prod_image (hinj_pos.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))),
      Finset.prod_image (hinj_neg.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))),
      ← Finset.prod_mul_distrib]
  refine ⟨?_, ?_⟩
  · rw [F_poly_deriv_eval_one_eq_resFinset hpn]
    exact hfor_sign 1 (resFinset p) (mem_resFinset_iff p)
  · rw [PN_poly_eval_one_eq_nonresFinset]
    exact hfor_sign (-1) (nonresFinset p) (mem_nonresFinset_iff p)

/-- Exact identity `(D_1(1) / D_1(-1)) = ε_cyc^(if p % 8 = 1 then 1 else 3)` in `CyclotomicField p ℚ`
for every prime `p = 2n + 1 ≡ 1 (mod 4)` (`n ≥ 2`). -/
theorem D1Poly_ratio_eq_epsCyclo_pow {p n : ℕ} [Fact p.Prime]
    (hpn : p = 2 * n + 1) (hn : 2 ≤ n) (hp1 : p % 4 = 1) :
    (D1Poly p n (cycloZeta p)).eval 1 / (D1Poly p n (cycloZeta p)).eval (-1) =
      (epsCyclo p) ^ (if p % 8 = 1 then 1 else 3) := by
  have : CharZero (CycloField p) := inferInstance
  let ζ := cycloZeta p
  have hζ : IsPrimitiveRoot ζ p := cycloZeta_isPrimitiveRoot p
  let ρ : CycloField p := (D1Poly p n ζ).eval 1 / (D1Poly p n ζ).eval (-1)
  let e : ℕ := if p % 8 = 1 then 1 else 3
  change ρ = (epsCyclo p) ^ e
  have hD1_prod : ∀ c : CycloField p,
      (D1Poly p n ζ).eval c =
        ∏ i ∈ Finset.Icc 1 n, (1 + (chiK (CycloField p) p (i : ℤ) * ζ ^ i) * c) := by
    intro c
    unfold D1Poly
    rw [Polynomial.eval_prod]
    have hcongr : (∏ s ∈ Finset.univ.erase (0 : Fin (n + 1)),
        Polynomial.eval c (1 + C (aiNode p n ζ s) * X)) =
        ∏ s ∈ Finset.univ.erase (0 : Fin (n + 1)),
          (1 + (chiK (CycloField p) p (s.val : ℤ) * ζ ^ s.val) * c) := by
      refine Finset.prod_congr rfl fun s hs => ?_
      rw [aiNode_of_ne_zero hpn ζ (Finset.ne_of_mem_erase hs)]
      simp
    rw [hcongr]
    exact prod_univ_erase_zero_eq_Icc
      (fun i => 1 + (chiK (CycloField p) p (i : ℤ) * ζ ^ i) * c)
  have hρ_prod : ρ = ∏ i ∈ Finset.Icc 1 n,
      ((1 + chiK (CycloField p) p (i : ℤ) * ζ ^ i) /
        (1 - chiK (CycloField p) p (i : ℤ) * ζ ^ i)) := by
    dsimp [ρ]
    rw [hD1_prod 1, hD1_prod (-1), ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    ring_nf
  -- Step 1: Algebraic squaring identity `ρ^2 = ((epsCyclo p)^e)^2` in `CycloField p`
  have hρ_sq : ρ ^ 2 = ((epsCyclo p) ^ e) ^ 2 := by
    let f : ZMod p → CycloField p := fun a => 1 - zetaMod p ζ a
    have hf_ne0 : ∀ {a : ZMod p}, a ≠ 0 → f a ≠ 0 := by
      intro a ha0 h0
      have h1 : ζ ^ a.val = 1 := (sub_eq_zero.mp h0).symm
      have hdvd := (hζ.pow_eq_one_iff_dvd a.val).mp h1
      have ha_pos : 0 < a.val := Nat.pos_of_ne_zero fun h => ha0 ((ZMod.val_eq_zero _).mp h)
      have := Nat.le_of_dvd ha_pos hdvd
      have := a.val_lt
      omega
    have hf_sq : ∀ a : ZMod p, (f a) ^ 2 = -(zetaMod p ζ a) * (f a * f (-a)) := by
      intro a
      dsimp [f]
      have hinv : zetaMod p ζ a * zetaMod p ζ (-a) = 1 := by
        rw [← zetaMod_add hζ, add_neg_cancel, zetaMod_zero]
      linear_combination -(1 - zetaMod p ζ a) * hinv
    let R1 := (Finset.Icc 1 n).filter (fun i : ℕ => chiMod ℤ p (i : ZMod p) = 1)
    let N1 := (Finset.Icc 1 n).filter (fun i : ℕ => chiMod ℤ p (i : ZMod p) = -1)
    have hdisj : Disjoint R1 N1 := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      rw [Finset.mem_filter] at h1 h2
      omega
    have hunion : R1 ∪ N1 = Finset.Icc 1 n := by
      ext i
      simp only [R1, N1, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hi
        have hi0 : (i : ZMod p) ≠ 0 := by
          rw [Finset.mem_Icc] at hi
          intro h0
          have hdvd := (ZMod.natCast_eq_zero_iff i p).mp h0
          have := Nat.le_of_dvd (by omega : 0 < i) hdvd
          omega
        rcases chiMod_eq_one_or_neg_one p hi0 with h1 | hm1
        · exact Or.inl ⟨hi, h1⟩
        · exact Or.inr ⟨hi, hm1⟩
    have hcard_RN : R1.card + N1.card = n := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Nat.card_Icc]; omega
    have hchi_eq_chiMod : ∀ i ∈ Finset.Icc 1 n,
        legendreSym p (i : ℤ) = chiMod ℤ p (i : ZMod p) := by
      intro i hi
      rw [Finset.mem_Icc] at hi
      unfold chiMod chiK
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : i < p)]
      simp
    have hzeta_i : ∀ i ∈ Finset.Icc 1 n, ζ ^ i = zetaMod p ζ (i : ZMod p) := by
      intro i hi
      rw [Finset.mem_Icc] at hi
      unfold zetaMod
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : i < p)]
    have hzeta_2i : ∀ i ∈ Finset.Icc 1 n, ζ ^ (2 * i) = zetaMod p ζ ((2 : ZMod p) * (i : ZMod p)) := by
      intro i hi
      rw [Finset.mem_Icc] at hi
      have hlt : 2 * i < p := by omega
      unfold zetaMod
      rw [show (2 : ZMod p) * (i : ZMod p) = ((2 * i : ℕ) : ZMod p) by push_cast; rfl,
        ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    have hterm_R1 : ∀ i ∈ R1,
        ((1 + chiK (CycloField p) p (i : ℤ) * ζ ^ i) /
          (1 - chiK (CycloField p) p (i : ℤ) * ζ ^ i)) ^ 2 =
        (-1 : CycloField p) *
          (f ((2 : ZMod p) * (i : ZMod p)) * f (-((2 : ZMod p) * (i : ZMod p)))) /
          (f (i : ZMod p) * f (-(i : ZMod p))) ^ 2 := by
      intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hi_Icc, hci⟩
      have hleg : legendreSym p (i : ℤ) = 1 := (hchi_eq_chiMod i hi_Icc).trans hci
      have hchiE : chiK (CycloField p) p (i : ℤ) = 1 := by unfold chiK; rw [hleg]; simp
      have hi_ne0 : (i : ZMod p) ≠ 0 := by
        rw [Finset.mem_Icc] at hi_Icc
        intro h0
        have := Nat.le_of_dvd (by omega : 0 < i) ((ZMod.natCast_eq_zero_iff i p).mp h0)
        omega
      have hf_i0 := hf_ne0 hi_ne0
      have hf_mi0 := hf_ne0 (neg_ne_zero.mpr hi_ne0)
      have hz_ne0 := zetaMod_ne_zero hζ (i : ZMod p)
      have hnum_den : (1 + ζ ^ i) / (1 - ζ ^ i) = f ((2 : ZMod p) * (i : ZMod p)) / (f (i : ZMod p)) ^ 2 := by
        dsimp [f]
        rw [← hzeta_i i hi_Icc, ← hzeta_2i i hi_Icc]
        have h1sub0 : 1 - ζ ^ i ≠ 0 := by rw [hzeta_i i hi_Icc]; exact hf_i0
        rw [div_eq_div_iff h1sub0 (pow_ne_zero 2 h1sub0)]
        rw [show 2 * i = i + i by omega, pow_add]
        ring
      rw [hchiE, one_mul, hnum_den, div_pow, hf_sq ((2 : ZMod p) * (i : ZMod p)),
        show (f (i : ZMod p) ^ 2) ^ 2 = (f (i : ZMod p) ^ 2) * (f (i : ZMod p) ^ 2) by ring,
        hf_sq (i : ZMod p)]
      have hz2 : zetaMod p ζ ((2 : ZMod p) * (i : ZMod p)) =
          zetaMod p ζ (i : ZMod p) * zetaMod p ζ (i : ZMod p) := by
        rw [show (2 : ZMod p) * (i : ZMod p) = (i : ZMod p) + (i : ZMod p) by ring,
          zetaMod_add hζ]
      rw [hz2]
      field_simp [hf_i0, hf_mi0, hz_ne0]
    have hterm_N1 : ∀ i ∈ N1,
        ((1 + chiK (CycloField p) p (i : ℤ) * ζ ^ i) /
          (1 - chiK (CycloField p) p (i : ℤ) * ζ ^ i)) ^ 2 =
        (-1 : CycloField p) *
          (f (i : ZMod p) * f (-(i : ZMod p))) ^ 2 /
          (f ((2 : ZMod p) * (i : ZMod p)) * f (-((2 : ZMod p) * (i : ZMod p)))) := by
      intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hi_Icc, hci⟩
      have hleg : legendreSym p (i : ℤ) = -1 := (hchi_eq_chiMod i hi_Icc).trans hci
      have hchiE : chiK (CycloField p) p (i : ℤ) = -1 := by unfold chiK; rw [hleg]; simp
      have hi_ne0 : (i : ZMod p) ≠ 0 := by
        rw [Finset.mem_Icc] at hi_Icc
        intro h0
        have := Nat.le_of_dvd (by omega : 0 < i) ((ZMod.natCast_eq_zero_iff i p).mp h0)
        omega
      have h2_ne0 : (2 : ZMod p) ≠ 0 := by
        intro h0
        have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 p).mp h0)
        omega
      have h2i_ne0 : (2 : ZMod p) * (i : ZMod p) ≠ 0 := mul_ne_zero h2_ne0 hi_ne0
      have hf_i0 := hf_ne0 hi_ne0
      have hf_2i0 := hf_ne0 h2i_ne0
      have hf_m2i0 := hf_ne0 (neg_ne_zero.mpr h2i_ne0)
      have hz_ne0 := zetaMod_ne_zero hζ (i : ZMod p)
      have h1add0 : 1 + ζ ^ i ≠ 0 := by
        intro h0
        have hsq1 : (1 - ζ ^ (2 * i)) = 0 := by
          rw [show 2 * i = i + i by omega, pow_add]
          linear_combination (1 - ζ ^ i) * h0
        rw [hzeta_2i i hi_Icc] at hsq1
        exact hf_2i0 hsq1
      have hnum_den : (1 + (-1 : CycloField p) * ζ ^ i) / (1 - (-1 : CycloField p) * ζ ^ i) =
          (f (i : ZMod p)) ^ 2 / f ((2 : ZMod p) * (i : ZMod p)) := by
        dsimp [f]
        rw [← hzeta_i i hi_Icc, ← hzeta_2i i hi_Icc]
        rw [show 1 - (-1 : CycloField p) * ζ ^ i = 1 + ζ ^ i by ring,
          show 1 + (-1 : CycloField p) * ζ ^ i = 1 - ζ ^ i by ring]
        have h2sub0 : 1 - ζ ^ (2 * i) ≠ 0 := by rw [hzeta_2i i hi_Icc]; exact hf_2i0
        rw [div_eq_div_iff h1add0 h2sub0, show 2 * i = i + i by omega, pow_add]
        ring
      rw [hchiE, hnum_den, div_pow, hf_sq ((2 : ZMod p) * (i : ZMod p)),
        show (f (i : ZMod p) ^ 2) ^ 2 = (f (i : ZMod p) ^ 2) * (f (i : ZMod p) ^ 2) by ring,
        hf_sq (i : ZMod p)]
      have hz2 : zetaMod p ζ ((2 : ZMod p) * (i : ZMod p)) =
          zetaMod p ζ (i : ZMod p) * zetaMod p ζ (i : ZMod p) := by
        rw [show (2 : ZMod p) * (i : ZMod p) = (i : ZMod p) + (i : ZMod p) by ring,
          zetaMod_add hζ]
      rw [hz2]
      field_simp [hf_2i0, hf_m2i0, hz_ne0]
    have hR1_prod :
        (∏ i ∈ R1,
          (-1 : CycloField p) *
            (f ((2 : ZMod p) * (i : ZMod p)) * f (-((2 : ZMod p) * (i : ZMod p)))) /
            (f (i : ZMod p) * f (-(i : ZMod p))) ^ 2) =
          (-1 : CycloField p) ^ R1.card *
            (∏ i ∈ R1, (f ((2 : ZMod p) * (i : ZMod p)) * f (-((2 : ZMod p) * (i : ZMod p))))) /
            (∏ i ∈ R1, (f (i : ZMod p) * f (-(i : ZMod p)))) ^ 2 := by
      rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow]
    have hN1_prod :
        (∏ i ∈ N1,
          (-1 : CycloField p) *
            (f (i : ZMod p) * f (-(i : ZMod p))) ^ 2 /
            (f ((2 : ZMod p) * (i : ZMod p)) * f (-((2 : ZMod p) * (i : ZMod p))))) =
          (-1 : CycloField p) ^ N1.card *
            (∏ i ∈ N1, (f (i : ZMod p) * f (-(i : ZMod p)))) ^ 2 /
            (∏ i ∈ N1, (f ((2 : ZMod p) * (i : ZMod p)) * f (-((2 : ZMod p) * (i : ZMod p))))) := by
      rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow]
    rw [hρ_prod, ← Finset.prod_pow, ← hunion, Finset.prod_union hdisj,
      Finset.prod_congr rfl hterm_R1, Finset.prod_congr rfl hterm_N1,
      hR1_prod, hN1_prod]
    rcases prod_half_pair_filter_chi hpn hp1 (one_ne_zero : (1 : ZMod p) ≠ 0) with ⟨hc1_R, hc1_N⟩
    simp only [one_mul] at hc1_R hc1_N
    change ∏ i ∈ R1, (f (i : ZMod p) * f (-(i : ZMod p))) = _ at hc1_R
    change ∏ i ∈ N1, (f (i : ZMod p) * f (-(i : ZMod p))) = _ at hc1_N
    have h2_ne0 : (2 : ZMod p) ≠ 0 := by
      intro h0
      have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 p).mp h0)
      omega
    rcases prod_half_pair_filter_chi hpn hp1 h2_ne0 with ⟨hc2_R, hc2_N⟩
    have hn_even : (-1 : CycloField p) ^ n = 1 := by
      have : ∃ m : ℕ, n = 2 * m := ⟨n / 2, by omega⟩
      rcases this with ⟨m, rfl⟩
      rw [pow_mul, neg_one_sq, one_pow]
    have hsign_RN : (-1 : CycloField p) ^ R1.card * (-1 : CycloField p) ^ N1.card = 1 := by
      rw [← pow_add, hcard_RN, hn_even]
    have hτ0 := gaussTau_ne_zero hpn hζ
    have hτ2 : (gaussTau p ζ) ^ 2 = (p : CycloField p) := by
      have h := gaussTau_sq hpn hζ; rw [hn_even, one_mul] at h; exact h
    have hF_PN : (derivative (F_poly p n ζ)).eval 1 * (PN_poly p ζ).eval 1 = (p : CycloField p) := by
      have h := F_poly_deriv_mul_PN_eval hpn hζ 0
      rwa [xr_zero, inv_one, mul_one] at h
    have hF0 : (derivative (F_poly p n ζ)).eval 1 ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hF_PN
      exact Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero hF_PN.symm
    have hPN0 : (PN_poly p ζ).eval 1 ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hF_PN
      exact Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero hF_PN.symm
    have hp8 : p % 8 = 1 ∨ p % 8 = 5 := by omega
    rcases hp8 with hp8_1 | hp8_5
    · have hc2_1 : chiMod ℤ p (2 : ZMod p) = 1 := by
        unfold chiMod chiK
        rw [ZMod.val_ofNat, Nat.mod_eq_of_lt (by omega : 2 < p), Nat.cast_ofNat,
          legendreSym_two_mod1 hpn hp1]
        have : n / 2 = 2 * (p / 8) := by omega
        rw [this, pow_mul, neg_one_sq, one_pow]; rfl
      have hR_eq : (Finset.Icc 1 n).filter (fun i : ℕ => chiMod ℤ p ((2 : ZMod p) * (i : ZMod p)) = 1) = R1 := by
        ext i; simp [R1, chiMod_int_mul, hc2_1]
      have hN_eq : (Finset.Icc 1 n).filter (fun i : ℕ => chiMod ℤ p ((2 : ZMod p) * (i : ZMod p)) = -1) = N1 := by
        ext i; simp [N1, chiMod_int_mul, hc2_1]
      rw [hR_eq] at hc2_R
      rw [hN_eq] at hc2_N
      dsimp [f] at hc1_R hc1_N hc2_R hc2_N ⊢
      rw [hc1_R, hc1_N, hc2_R, hc2_N]
      dsimp [e]; simp only [hp8_1, ↓reduceIte, pow_one]
      unfold epsCyclo
      change (-1 : CycloField p) ^ R1.card * (derivative (F_poly p n ζ)).eval 1 /
          ((derivative (F_poly p n ζ)).eval 1) ^ 2 *
          ((-1 : CycloField p) ^ N1.card * ((PN_poly p ζ).eval 1) ^ 2 / (PN_poly p ζ).eval 1) =
        ((PN_poly p ζ).eval 1 / gaussTau p ζ) ^ 2
      rw [div_mul_div_comm,
        show (-1 : CycloField p) ^ R1.card * (derivative (F_poly p n ζ)).eval 1 *
          ((-1 : CycloField p) ^ N1.card * ((PN_poly p ζ).eval 1) ^ 2) =
          ((-1 : CycloField p) ^ R1.card * (-1 : CycloField p) ^ N1.card) *
            ((derivative (F_poly p n ζ)).eval 1 * ((PN_poly p ζ).eval 1) ^ 2) by ring,
        hsign_RN, one_mul, div_pow, hτ2, ← hF_PN]
      field_simp [hF0, hPN0]
    · have hp8_ne1 : p % 8 ≠ 1 := by omega
      have hc2_m1 : chiMod ℤ p (2 : ZMod p) = -1 := by
        unfold chiMod chiK
        rw [ZMod.val_ofNat, Nat.mod_eq_of_lt (by omega : 2 < p), Nat.cast_ofNat,
          legendreSym_two_mod1 hpn hp1]
        have : n / 2 = 2 * (p / 8) + 1 := by omega
        rw [this, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]; rfl
      have hR_eq : (Finset.Icc 1 n).filter (fun i : ℕ => chiMod ℤ p ((2 : ZMod p) * (i : ZMod p)) = -1) = R1 := by
        ext i
        simp only [R1, Finset.mem_filter, chiMod_int_mul, hc2_m1]
        exact and_congr_right fun _ => by omega
      have hN_eq : (Finset.Icc 1 n).filter (fun i : ℕ => chiMod ℤ p ((2 : ZMod p) * (i : ZMod p)) = 1) = N1 := by
        ext i
        simp only [N1, Finset.mem_filter, chiMod_int_mul, hc2_m1]
        exact and_congr_right fun _ => by omega
      rw [hN_eq] at hc2_R
      rw [hR_eq] at hc2_N
      dsimp [f] at hc1_R hc1_N hc2_R hc2_N ⊢
      rw [hc1_R, hc1_N, hc2_R, hc2_N]
      dsimp [e]; simp only [hp8_ne1, ↓reduceIte]
      unfold epsCyclo
      change (-1 : CycloField p) ^ R1.card * (PN_poly p ζ).eval 1 /
          ((derivative (F_poly p n ζ)).eval 1) ^ 2 *
          ((-1 : CycloField p) ^ N1.card * ((PN_poly p ζ).eval 1) ^ 2 /
            (derivative (F_poly p n ζ)).eval 1) =
        (((PN_poly p ζ).eval 1 / gaussTau p ζ) ^ 3) ^ 2
      rw [div_mul_div_comm,
        show (-1 : CycloField p) ^ R1.card * (PN_poly p ζ).eval 1 *
          ((-1 : CycloField p) ^ N1.card * ((PN_poly p ζ).eval 1) ^ 2) =
          ((-1 : CycloField p) ^ R1.card * (-1 : CycloField p) ^ N1.card) *
            ((PN_poly p ζ).eval 1) ^ 3 by ring,
        hsign_RN, one_mul, ← pow_mul, div_pow,
        show (gaussTau p ζ) ^ (3 * 2) = ((gaussTau p ζ) ^ 2) ^ 3 by ring,
        hτ2, ← hF_PN]
      field_simp [hF0, hPN0]
  -- Step 2: Positivity of both `cycloToComplex p ρ` and `cycloToComplex p ((epsCyclo p)^e)` in `ℝ`
  have hρ_pos : ∃ r₁ : ℝ, 0 < r₁ ∧ cycloToComplex p ρ = (r₁ : ℂ) := by
    let posFac : ℕ → ℝ := fun i =>
      if legendreSym p (i : ℤ) = 1 then
        Real.cos (Real.pi * (i : ℝ) / (p : ℝ)) / Real.sin (Real.pi * (i : ℝ) / (p : ℝ))
      else
        Real.sin (Real.pi * (i : ℝ) / (p : ℝ)) / Real.cos (Real.pi * (i : ℝ) / (p : ℝ))
    have hpos_i : ∀ i ∈ Finset.Icc 1 n,
        0 < Real.sin (Real.pi * (i : ℝ) / (p : ℝ)) ∧
        0 < Real.cos (Real.pi * (i : ℝ) / (p : ℝ)) := by
      intro i hi
      rw [Finset.mem_Icc] at hi
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : Nat.Prime p).pos
      have h0 : 0 < Real.pi * (i : ℝ) / (p : ℝ) := by
        have : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (by omega : 0 < i)
        positivity
      have hpi2 : Real.pi * (i : ℝ) / (p : ℝ) < Real.pi / 2 := by
        rw [div_lt_div_iff₀ hp_pos two_pos]
        have : 2 * (i : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 2 * i < p)
        nlinarith [Real.pi_pos]
      exact ⟨Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos]),
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hpi2⟩⟩
    have hr₁_pos : 0 < ∏ i ∈ Finset.Icc 1 n, posFac i := by
      refine Finset.prod_pos fun i hi => ?_
      rcases hpos_i i hi with ⟨hsin, hcos⟩
      dsimp [posFac]
      split_ifs
      · exact div_pos hcos hsin
      · exact div_pos hsin hcos
    refine ⟨∏ i ∈ Finset.Icc 1 n, posFac i, hr₁_pos, ?_⟩
    rw [hρ_prod, map_prod]
    have hfac_C : ∀ i ∈ Finset.Icc 1 n,
        cycloToComplex p ((1 + chiK (CycloField p) p (i : ℤ) * ζ ^ i) /
          (1 - chiK (CycloField p) p (i : ℤ) * ζ ^ i)) =
        (chiK ℂ p (i : ℤ) * Complex.I) * (posFac i : ℂ) := by
      intro i hi
      rcases hpos_i i hi with ⟨hsin, hcos⟩
      have hsin_ne : (Real.sin (Real.pi * (i : ℝ) / (p : ℝ)) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt hsin)
      have hcos_ne : (Real.cos (Real.pi * (i : ℝ) / (p : ℝ)) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt hcos)
      let θ : ℝ := Real.pi * (i : ℝ) / (p : ℝ)
      have hexp_ne : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
      have hz_i : (complexZeta p) ^ i = Complex.exp (2 * (θ : ℂ) * Complex.I) := by
        rw [complexZeta_pow]
        congr 1; dsimp [θ]; push_cast; ring
      rw [map_div₀, map_add, map_sub, map_one, map_mul, cycloToComplex_chiK, map_pow,
        cycloToComplex_zeta, hz_i]
      have hi_ne0 : ((i : ℤ) : ZMod p) ≠ 0 := by
        rw [Finset.mem_Icc] at hi
        intro h0
        rw [Int.cast_natCast] at h0
        have := Nat.le_of_dvd (by omega : 0 < i) ((ZMod.natCast_eq_zero_iff i p).mp h0)
        omega
      rcases legendreSym.eq_one_or_neg_one p hi_ne0 with h1 | hm1
      · have hcC : chiK ℂ p (i : ℤ) = 1 := by unfold chiK; rw [h1]; simp
        dsimp [posFac]
        rw [ite_eq_left_iff.mpr fun h => absurd h1 h, hcC, one_mul, one_mul,
          one_add_complex_exp_two_I, one_sub_complex_exp_two_I]
        dsimp only [θ]
        push_cast
        field_simp [hsin_ne, hexp_ne, Complex.I_ne_zero]
        rw [Complex.I_sq]; ring
      · have hne1 : legendreSym p (i : ℤ) ≠ 1 := by omega
        have hcC : chiK ℂ p (i : ℤ) = -1 := by unfold chiK; rw [hm1]; simp
        dsimp [posFac]
        rw [ite_eq_right_iff.mpr fun h => absurd h hne1, hcC,
          show 1 + (-1 : ℂ) * Complex.exp (2 * (θ : ℂ) * Complex.I) =
            1 - Complex.exp (2 * (θ : ℂ) * Complex.I) by ring,
          show 1 - (-1 : ℂ) * Complex.exp (2 * (θ : ℂ) * Complex.I) =
            1 + Complex.exp (2 * (θ : ℂ) * Complex.I) by ring,
          one_sub_complex_exp_two_I, one_add_complex_exp_two_I]
        dsimp only [θ]
        push_cast
        field_simp [hcos_ne, hexp_ne]
    rw [Finset.prod_congr rfl hfac_C, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_const, Nat.card_Icc, show n + 1 - 1 = n by omega]
    have hchi_prod : (∏ i ∈ Finset.Icc 1 n, chiK ℂ p (i : ℤ)) = (-1 : ℂ) ^ (n / 2) := by
      have hint := (prod_half_legendreSym_mod1 hpn hp1).2.1
      have hc := congrArg (Int.cast : ℤ → ℂ) hint
      rw [Int.cast_prod] at hc
      simpa [chiK] using hc
    have hIn : Complex.I ^ n = (-1 : ℂ) ^ (n / 2) := by
      have hn2 : n = 2 * (n / 2) := by omega
      conv_lhs => rw [hn2]
      rw [pow_mul, Complex.I_sq]
    rw [hchi_prod, hIn, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    push_cast; rfl
  have heps_pos : ∃ r₂ : ℝ, 0 < r₂ ∧ cycloToComplex p ((epsCyclo p) ^ e) = (r₂ : ℂ) := by
    rcases epsCyclo_decomp_and_pell hpn hp1 with ⟨heps, heps_inv, _, _⟩
    rcases apCyclo_bpCyclo_props hpn hn hp1 with ⟨_, _, hbp_pos⟩
    -- Notice `epsCyclo > 0` because `epsCyclo * (-epsCyclo⁻¹) = -1` and `epsCyclo + epsCyclo⁻¹ = 2 * bpCyclo * √p > 0`
    let r_e : ℝ := (apCyclo p : ℝ) + (bpCyclo p : ℝ) * Real.sqrt (p : ℝ)
    have hr_e_C : cycloToComplex p (epsCyclo p) = (r_e : ℂ) := by
      rw [heps, map_add, map_mul, cycloToComplex_ratCast, cycloToComplex_ratCast,
        cycloToComplex_gaussTau_mod1 hpn (by omega) hp1]
      dsimp [r_e]; push_cast; rfl
    have hr_e_ne : r_e ≠ 0 := by
      intro h0
      have he0 : cycloToComplex p (epsCyclo p) = 0 := by rw [hr_e_C, h0]; simp
      have hprod := F_poly_deriv_mul_PN_eval hpn hζ 0
      rw [xr_zero, inv_one, mul_one] at hprod
      have hPN0 : (PN_poly p ζ).eval 1 ≠ 0 := by
        intro h; rw [h, mul_zero] at hprod
        exact Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero hprod.symm
      exact div_ne_zero hPN0 (gaussTau_ne_zero hpn hζ)
        (cycloToComplex_injective p (he0.trans (map_zero _).symm))
    have hr_sum : r_e + r_e⁻¹ = 2 * (bpCyclo p : ℝ) * Real.sqrt (p : ℝ) := by
      apply Complex.ofReal_injective
      have hsum_C : cycloToComplex p (epsCyclo p + (epsCyclo p)⁻¹) =
          cycloToComplex p (2 * (bpCyclo p : CycloField p) * gaussTau p ζ) := by
        congr 1; linear_combination heps - heps_inv
      rw [map_add, map_inv₀, hr_e_C, map_mul, map_mul, map_ofNat, cycloToComplex_ratCast,
        cycloToComplex_gaussTau_mod1 hpn (by omega) hp1] at hsum_C
      push_cast; exact hsum_C
    have hr_e_pos : 0 < r_e := by
      have hbp_R : (0 : ℝ) < (bpCyclo p : ℝ) := by exact_mod_cast hbp_pos
      have hsqrt_R : 0 < Real.sqrt (p : ℝ) :=
        Real.sqrt_pos.mpr (by exact_mod_cast (Fact.out : Nat.Prime p).pos)
      have hsum_pos : 0 < r_e + r_e⁻¹ := by rw [hr_sum]; positivity
      rcases lt_or_gt_of_ne hr_e_ne with hneg | hpos
      · exfalso
        have hinv_neg : r_e⁻¹ < 0 := inv_lt_zero.mpr hneg
        linarith
      · exact hpos
    exact ⟨r_e ^ e, pow_pos hr_e_pos e, by rw [map_pow, hr_e_C]; push_cast; rfl⟩
  -- Combine `ρ^2 = ((epsCyclo p)^e)^2` with positivity under `cycloToComplex p`
  rcases hρ_pos with ⟨r₁, hr₁_pos, hr₁_eq⟩
  rcases heps_pos with ⟨r₂, hr₂_pos, hr₂_eq⟩
  apply cycloToComplex_injective p
  rw [hr₁_eq, hr₂_eq]
  have hsq_C := congrArg (cycloToComplex p) hρ_sq
  rw [map_pow, map_pow, hr₁_eq, hr₂_eq] at hsq_C
  have hsq_R : r₁ ^ 2 = r₂ ^ 2 := Complex.ofReal_injective (by simpa using hsq_C)
  have heq_R : r₁ = r₂ := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_R with h | h
    · exact h
    · linarith
  rw [heq_R]

/-- Unconditional rational first coordinate `a_p' ∈ ℤ` of `D_1(1) / D_1(-1) = a_p' + b_p' τ_p`. -/
noncomputable def apPrimeCyclo (p : ℕ) [Fact p.Prime] : ℚ :=
  if p % 8 = 1 then apCyclo p
  else apCyclo p * ((apCyclo p) ^ 2 + 3 * (p : ℚ) * (bpCyclo p) ^ 2)

/-- Unconditional rational second coordinate `b_p' ∈ ℤ_{>0}` of `D_1(1) / D_1(-1) = a_p' + b_p' τ_p`. -/
noncomputable def bpPrimeCyclo (p : ℕ) [Fact p.Prime] : ℚ :=
  if p % 8 = 1 then bpCyclo p
  else bpCyclo p * (3 * (apCyclo p) ^ 2 + (p : ℚ) * (bpCyclo p) ^ 2)

/-- Complete arithmetic package for `(apPrimeCyclo p, bpPrimeCyclo p)` when `p = 2n + 1 ≡ 1 (mod 4)`:
Pell norm `-1`, `apPrimeCyclo ≠ 0`, `0 < bpPrimeCyclo`, integrality of `a_p', b_p', d_p`,
and `ToeplitzD1RatioMod1`. -/
theorem apPrimeCyclo_bpPrimeCyclo_props {p n : ℕ} [Fact p.Prime]
    (hpn : p = 2 * n + 1) (hn : 2 ≤ n) (hp1 : p % 4 = 1) :
    (apPrimeCyclo p) ^ 2 - (p : ℚ) * (bpPrimeCyclo p) ^ 2 = -1 ∧
    apPrimeCyclo p ≠ 0 ∧
    0 < bpPrimeCyclo p ∧
    ((∃ a' : ℤ, apPrimeCyclo p = (a' : ℚ)) ∧
     (∃ b' : ℤ, bpPrimeCyclo p = (b' : ℚ)) ∧
     (∃ d : ℤ, (((p : ℚ) + 1) / 2) * apPrimeCyclo p - (p : ℚ) * bpPrimeCyclo p = (d : ℚ))) ∧
    ToeplitzD1RatioMod1 p n (cycloZeta p) (apPrimeCyclo p) (bpPrimeCyclo p) := by
  have : CharZero (CycloField p) := inferInstance
  rcases epsCyclo_decomp_and_pell hpn hp1 with ⟨heps, _, hpell, _⟩
  rcases apCyclo_bpCyclo_props hpn hn hp1 with ⟨⟨A, B, hap_A, hbp_B, hpell4, _⟩, hap_ne0, hbp_pos⟩
  have hp_pos_Q : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : Nat.Prime p).pos
  have hpell' : (apPrimeCyclo p) ^ 2 - (p : ℚ) * (bpPrimeCyclo p) ^ 2 = -1 := by
    unfold apPrimeCyclo bpPrimeCyclo
    split_ifs
    · exact hpell
    · calc
        (apCyclo p * ((apCyclo p) ^ 2 + 3 * (p : ℚ) * (bpCyclo p) ^ 2)) ^ 2 -
            (p : ℚ) * (bpCyclo p * (3 * (apCyclo p) ^ 2 + (p : ℚ) * (bpCyclo p) ^ 2)) ^ 2
            = ((apCyclo p) ^ 2 - (p : ℚ) * (bpCyclo p) ^ 2) ^ 3 := by ring
        _ = (-1) ^ 3 := by rw [hpell]
        _ = -1 := by norm_num
  have hap'_ne0 : apPrimeCyclo p ≠ 0 := by
    unfold apPrimeCyclo
    split_ifs
    · exact hap_ne0
    · apply mul_ne_zero hap_ne0
      have : 0 < (apCyclo p) ^ 2 + 3 * (p : ℚ) * (bpCyclo p) ^ 2 := by positivity
      exact ne_of_gt this
  have hbp'_pos : 0 < bpPrimeCyclo p := by
    unfold bpPrimeCyclo
    split_ifs
    · exact hbp_pos
    · have : 0 < 3 * (apCyclo p) ^ 2 + (p : ℚ) * (bpCyclo p) ^ 2 := by positivity
      exact mul_pos hbp_pos this
  have hint : (∃ a' : ℤ, apPrimeCyclo p = (a' : ℚ)) ∧
      (∃ b' : ℤ, bpPrimeCyclo p = (b' : ℚ)) ∧
      (∃ d : ℤ, (((p : ℚ) + 1) / 2) * apPrimeCyclo p - (p : ℚ) * bpPrimeCyclo p = (d : ℚ)) := by
    have hp_mod_int : ((p : ℤ) % 4) = 1 := by omega
    have hdp := dp_integrality (p := (p : ℤ)) (A := A) (B := B) hp_mod_int hpell4
    dsimp only at hdp
    have hp8_iff : ((p : ℤ) % 8 = 1) ↔ (p % 8 = 1) := by omega
    unfold apPrimeCyclo bpPrimeCyclo
    rw [hap_A, hbp_B]
    simpa [hp8_iff] using hdp
  have hD1 : ToeplitzD1RatioMod1 p n (cycloZeta p) (apPrimeCyclo p) (bpPrimeCyclo p) := by
    unfold ToeplitzD1RatioMod1
    have hζ := cycloZeta_isPrimitiveRoot p
    have hm1_ne := D1Poly_eval_neg_one_ne_zero hpn (by omega : 1 ≤ n) hζ
    rw [← div_eq_iff hm1_ne, D1Poly_ratio_eq_epsCyclo_pow hpn hn hp1, heps]
    have hn_even : (-1 : CycloField p) ^ n = 1 := by
      have : ∃ m : ℕ, n = 2 * m := ⟨n / 2, by omega⟩
      rcases this with ⟨m, rfl⟩
      rw [pow_mul, neg_one_sq, one_pow]
    have hτ2 : (gaussTau p (cycloZeta p)) ^ 2 = (p : CycloField p) := by
      have h := gaussTau_sq hpn hζ; rw [hn_even, one_mul] at h; exact h
    unfold apPrimeCyclo bpPrimeCyclo
    split_ifs with hp8
    · simp
    · push_cast
      calc
        ((apCyclo p : CycloField p) + (bpCyclo p : CycloField p) * gaussTau p (cycloZeta p)) ^ 3
            = (apCyclo p : CycloField p) * ((apCyclo p : CycloField p) ^ 2 +
                3 * (gaussTau p (cycloZeta p)) ^ 2 * (bpCyclo p : CycloField p) ^ 2) +
              (bpCyclo p : CycloField p) * (3 * (apCyclo p : CycloField p) ^ 2 +
                (gaussTau p (cycloZeta p)) ^ 2 * (bpCyclo p : CycloField p) ^ 2) *
                gaussTau p (cycloZeta p) := by ring
        _ = _ := by rw [hτ2]
  exact ⟨hpell', hap'_ne0, hbp'_pos, hint, hD1⟩

end CyclotomicPellUnitsMod1

end

end LegendreDeterminants
