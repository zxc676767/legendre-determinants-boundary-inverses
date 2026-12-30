module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Vandermonde
public import LegendreDeterminants.UnconditionalGaussUnits

@[expose] public section

/-!
# Unconditional Proofs of Chapman's `det H_p`, Vsemirnov's `det E_p`, and All Four Bridges

This module completes the unconditional elimination of all `Bridge` hypotheses for general odd
primes `p = 2n + 1 ≥ 5` (`n ≥ 2`):

1. **Section 1 (`ChapmanDetHp`)**: Unconditional proof of **Robin Chapman's 2004 Theorem**
   * `(Hp ℚ p n).det = 2 ^ n` for `p ≡ 3 (mod 4)`, and
   * `(Hp ℚ p n).det = -χ(2) * 2 ^ n * apCyclo p` for `p ≡ 1 (mod 4)`,
   via the rank-`1` Sherman–Morrison decomposition `τ_p H_p = V_0 Λ_0 V_0ᵀ - p e_0 e_0ᵀ`,
   `Matrix.det_vandermonde`, and the `(ZMod p)` Jacobsthal character sum
   `∑_{x ∈ 𝔽_p} χ(x² - 1) = -1`.

2. **Section 2 (`CauchyAndSkewCauchyDeterminants`)**: First-principles proofs over any field of
   * Cauchy's determinant `det [(1 - u_i v_j)⁻¹]` (by `1 × 1` block Schur complement induction),
   * the rank-`1` augmented symmetric Cauchy determinant `det [(t_i + t_j) / (1 + t_i t_j)]`
     when `t_0 = 1`, and
   * Vsemirnov's skew-symmetric Cauchy determinant `det [(t_j - t_i) / (1 - t_i t_j)]` in even
     dimension `2m` (by `2 × 2` skew-block Schur complement induction).

3. **Section 3 (`VsemirnovDetEp`)**: Unconditional proof of **Maxim Vsemirnov's 2012 & 2013
   Theorems**
   * `(Ep ℚ p n).det = 1` for `p ≡ 3 (mod 4)`, and
   * `(Ep ℚ p n).det = -apPrimeCyclo p` for `p ≡ 1 (mod 4)`,
   by combining the Vsemirnov matrix factorizations `GDVInv * E_p * GDVInvᵀ = λ 𝒦` with the
   half-interval cyclotomic product evaluations derived from `kronecker_product_gaussTau`.

4. **Section 4 (`UnconditionalBridgeInstances`)**: Canonical unconditional inhabitants
   `hankelBridgeMod3_unconditional`, `toeplitzBridgeMod3_unconditional`,
   `hankelBridgeMod1_unconditional`, and `toeplitzBridgeMod1_unconditional` for every prime
   `p = 2n + 1 ≥ 5`.
-/

namespace LegendreDeterminants

noncomputable section

open Matrix Polynomial BigOperators

local instance instNeZeroPrimeUB {p : ℕ} [Fact p.Prime] : NeZero p :=
  ⟨(Fact.out : p.Prime).ne_zero⟩

/-! ## Shared Algebraic & Vandermonde Helpers -/

section VandermondeAndZModHelpers

lemma prod_erase_zero_fin_succ {M : Type*} [CommMonoid M] {n : ℕ} (f : Fin (n + 1) → M) :
    ∏ s ∈ (Finset.univ : Finset (Fin (n + 1))).erase 0, f s = ∏ i : Fin n, f i.succ := by
  let g : Fin (n + 1) → M := fun s => if s = 0 then 1 else f s
  have h1 : ∏ s : Fin (n + 1), g s = ∏ s ∈ (Finset.univ : Finset (Fin (n + 1))).erase 0, f s := by
    rw [← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ 0)]
    simp only [g, ↓reduceIte, one_mul]
    exact Finset.prod_congr rfl fun s hs => by simp [Finset.ne_of_mem_erase hs]
  have h2 : ∏ s : Fin (n + 1), g s = ∏ i : Fin n, f i.succ := by
    rw [Fin.prod_univ_succ]
    simp [g, Fin.succ_ne_zero]
  exact h1.symm.trans h2

lemma diagonal_mul_mul_diagonal_apply {R : Type*} [NonAssocSemiring R] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (r : ι → R) (M : Matrix ι ι R) (s : ι → R) (k l : ι) :
    (Matrix.diagonal r * M * Matrix.diagonal s) k l = r k * M k l * s l := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single l (fun j hjl => by simp [hjl])]
  rw [Matrix.diagonal_apply_eq, Matrix.mul_apply,
    Fintype.sum_eq_single k (fun i hik => by simp [Ne.symm hik])]
  rw [Matrix.diagonal_apply_eq]

/-- Ordered-pair expansion of the squared Vandermonde product:
`(∏_{k < l} (v_l - v_k))² = (-1)^{m(m-1)/2} ∏_k ∏_{l ≠ k} (v_k - v_l)`. -/
lemma vandermonde_sq_eq_ordered_pairs {E : Type*} [CommRing E] :
    ∀ (m : ℕ) (v : Fin m → E),
      (∏ k : Fin m, ∏ l ∈ Finset.Ioi k, (v l - v k)) ^ 2 =
        (-1 : E) ^ (m * (m - 1) / 2) *
          ∏ k : Fin m, ∏ l ∈ Finset.univ.erase k, (v k - v l)
  | 0, _ => by simp
  | m + 1, v => by
    have ih := vandermonde_sq_eq_ordered_pairs m (v ∘ Fin.succ)
    have hL_split :
        (∏ k : Fin (m + 1), ∏ l ∈ Finset.Ioi k, (v l - v k)) =
          (∏ l : Fin m, (v l.succ - v 0)) *
            (∏ k : Fin m, ∏ l ∈ Finset.Ioi k, (v l.succ - v k.succ)) := by
      rw [Fin.prod_univ_succ]
      congr 1
      · rw [Fin.Ioi_zero_eq_map, Finset.prod_map]; rfl
      · refine Finset.prod_congr rfl fun k _ => ?_
        rw [Fin.prod_Ioi_succ]
    have hhead_sq :
        (∏ l : Fin m, (v l.succ - v 0)) ^ 2 =
          (-1 : E) ^ m * (∏ l : Fin m, (v 0 - v l.succ)) *
            (∏ l : Fin m, (v l.succ - v 0)) := by
      rw [sq]
      have hneg : (∏ l : Fin m, (v l.succ - v 0)) =
          (-1 : E) ^ m * ∏ l : Fin m, (v 0 - v l.succ) := by
        conv_lhs => arg 2; ext l; rw [show v l.succ - v 0 = (-1 : E) * (v 0 - v l.succ) by ring]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      conv_lhs => arg 1; rw [hneg]
    have hR_split :
        (∏ k : Fin (m + 1), ∏ l ∈ Finset.univ.erase k, (v k - v l)) =
          (∏ l : Fin m, (v 0 - v l.succ)) *
            ((∏ k : Fin m, (v k.succ - v 0)) *
              ∏ k : Fin m, ∏ l ∈ Finset.univ.erase k, (v k.succ - v l.succ)) := by
      rw [Fin.prod_univ_succ]
      congr 1
      · refine Finset.prod_bij (fun l (_ : l ∈ (Finset.univ : Finset (Fin (m + 1))).erase 0) =>
            l.pred (Finset.ne_of_mem_erase ‹_›))
          (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro a ha b hb h
          exact Fin.pred_inj.mp h
        · intro b _
          refine ⟨b.succ, Finset.mem_erase.mpr ⟨Fin.succ_ne_zero b, Finset.mem_univ _⟩, ?_⟩
          exact Fin.pred_succ b
        · intro a ha
          rw [Fin.succ_pred a (Finset.ne_of_mem_erase ha)]
      · rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k _ => ?_
        have h0_mem : (0 : Fin (m + 1)) ∈ (Finset.univ : Finset (Fin (m + 1))).erase k.succ :=
          Finset.mem_erase.mpr ⟨(Fin.succ_ne_zero k).symm, Finset.mem_univ 0⟩
        rw [← Finset.mul_prod_erase _ _ h0_mem]
        congr 1
        refine Finset.prod_bij
          (fun l (hl : l ∈ ((Finset.univ : Finset (Fin (m + 1))).erase k.succ).erase 0) =>
            l.pred (Finset.ne_of_mem_erase hl))
          ?_ ?_ ?_ ?_
        · intro l hl
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
          intro heq
          have hk : l = k.succ := by
            rw [← Fin.succ_pred l (Finset.ne_of_mem_erase hl), heq]
          exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hl)).1 hk
        · intro a ha b hb h
          exact Fin.pred_inj.mp h
        · intro b hb
          have hbk : b ≠ k := Finset.ne_of_mem_erase hb
          refine ⟨b.succ, Finset.mem_erase.mpr ⟨Fin.succ_ne_zero b,
            Finset.mem_erase.mpr ⟨fun h => hbk (Fin.succ_injective _ h), Finset.mem_univ _⟩⟩, ?_⟩
          exact Fin.pred_succ b
        · intro l hl
          rw [Fin.succ_pred l (Finset.ne_of_mem_erase hl)]
    have hexp : m + m * (m - 1) / 2 = (m + 1) * m / 2 := by
      cases m with
      | zero => simp
      | succ m' =>
        have h2 : 2 ∣ (m' + 1) * m' := by
          rcases Nat.even_or_odd m' with ⟨t, rfl⟩ | ⟨t, rfl⟩
          · exact ⟨t * (2 * t + 1), by ring⟩
          · exact ⟨(t + 1) * (2 * t + 1), by ring⟩
        rcases h2 with ⟨q, hq⟩
        have hq' : (m' + 2) * (m' + 1) = 2 * (m' + 1 + q) := by linarith
        simp only [Nat.add_sub_cancel]
        rw [hq, hq', Nat.mul_div_right _ (by decide : 0 < 2),
          Nat.mul_div_right _ (by decide : 0 < 2)]
    dsimp only [Function.comp_apply] at ih
    rw [hL_split, mul_pow, hhead_sq, ih]
    simp only [Nat.add_sub_cancel]
    rw [hR_split, ← hexp, pow_add]
    ring

lemma two_zmod_ne_zero_of_odd_prime {p n : ℕ} (hpn : p = 2 * n + 1) (hn : 1 ≤ n) :
    (2 : ZMod p) ≠ 0 := by
  have : NeZero p := ⟨by omega⟩
  intro h0
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
  have := Nat.le_of_dvd (by decide : 0 < 2) hdvd
  omega

/-- For any odd prime `p = 2n + 1`, the number of solutions `t ∈ ZMod p` to `t² = y`
equals `1 + χ(y)`. -/
lemma card_sq_eq_one_add_chiMod {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    (y : ZMod p) :
    ((Finset.univ.filter (fun t : ZMod p => t ^ 2 = y)).card : ℤ) = 1 + chiMod ℤ p y := by
  by_cases hy0 : y = 0
  · subst hy0
    have hset : Finset.univ.filter (fun t : ZMod p => t ^ 2 = 0) = {0} := by
      ext t; simp
    rw [hset, Finset.card_singleton]
    unfold chiMod chiK; simp
  · rcases chiMod_eq_one_or_neg_one p hy0 with hy1 | hym1
    · have hy_res : y ∈ resFinset p := (mem_resFinset_iff p y).mpr ⟨hy0, hy1⟩
      rw [resFinset_eq_image_sqMap hpn] at hy_res
      rcases Finset.mem_image.mp hy_res with ⟨i, _, hi⟩
      let t₀ : ZMod p := ((i.val + 1 : ℕ) : ZMod p)
      have ht₀_sq : t₀ ^ 2 = y := hi
      have ht₀_ne0 : t₀ ≠ 0 := by
        intro h0; rw [h0, zero_pow two_ne_zero] at ht₀_sq; exact hy0 ht₀_sq.symm
      have h2_ne : (2 : ZMod p) ≠ 0 := two_zmod_ne_zero_of_odd_prime hpn hn
      have hne_neg : t₀ ≠ -t₀ := by
        intro heq
        have : (2 : ZMod p) * t₀ = 0 := by linear_combination heq
        exact mul_ne_zero h2_ne ht₀_ne0 this
      have hset : Finset.univ.filter (fun t : ZMod p => t ^ 2 = y) = {t₀, -t₀} := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, ← ht₀_sq, sq_eq_sq_iff_eq_or_eq_neg]
      rw [hset, Finset.card_pair hne_neg, hy1]
      norm_num
    · have hset : Finset.univ.filter (fun t : ZMod p => t ^ 2 = y) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro t _ hsq
        have ht0 : t ≠ 0 := by
          intro h0; rw [h0, zero_pow two_ne_zero] at hsq; exact hy0 hsq.symm
        have hchi_sq : chiMod ℤ p (t ^ 2) = 1 := by
          rw [sq, chiMod_int_mul]
          rcases chiMod_eq_one_or_neg_one p ht0 with h1 | hm1
          · rw [h1]; norm_num
          · rw [hm1]; norm_num
        rw [hsq, hym1] at hchi_sq
        omega
      rw [hset, Finset.card_empty, hym1]
      norm_num

/-- **Jacobsthal's quadratic character sum** in `ZMod p` (`p = 2n + 1 ≥ 3`):
`∑_{x ∈ 𝔽_p} χ(x² - 1) = -1`. -/
theorem sum_chiMod_sq_sub_one {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n) :
    (∑ x : ZMod p, chiMod ℤ p (x ^ 2 - 1)) = -1 := by
  have h2_ne : (2 : ZMod p) ≠ 0 := two_zmod_ne_zero_of_odd_prime hpn hn
  have h2_inv : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := ZMod.mul_inv_of_unit 2 (isUnit_iff_ne_zero.mpr h2_ne)
  have hsum_card :
      (p : ℤ) + ∑ x : ZMod p, chiMod ℤ p (x ^ 2 - 1) =
        ∑ x : ZMod p, ((Finset.univ.filter (fun t : ZMod p => t ^ 2 = x ^ 2 - 1)).card : ℤ) := by
    calc
      (p : ℤ) + ∑ x : ZMod p, chiMod ℤ p (x ^ 2 - 1)
          = (∑ _x : ZMod p, (1 : ℤ)) + ∑ x : ZMod p, chiMod ℤ p (x ^ 2 - 1) := by
            rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
      _ = ∑ x : ZMod p, (1 + chiMod ℤ p (x ^ 2 - 1)) := Finset.sum_add_distrib.symm
      _ = _ := Finset.sum_congr rfl fun x _ => (card_sq_eq_one_add_chiMod hpn hn (x ^ 2 - 1)).symm
  let Sol : Finset (ZMod p × ZMod p) :=
    Finset.univ.filter (fun xt : ZMod p × ZMod p => xt.2 ^ 2 = xt.1 ^ 2 - 1)
  have hfiber :
      (∑ x : ZMod p, (Finset.univ.filter (fun t : ZMod p => t ^ 2 = x ^ 2 - 1)).card) =
        Sol.card := by
    have h1 : Sol = Finset.univ.biUnion (fun x : ZMod p =>
        (Finset.univ.filter (fun t : ZMod p => t ^ 2 = x ^ 2 - 1)).map
          ⟨fun t => (x, t), fun _ _ h => (Prod.mk.inj h).2⟩) := by
      ext ⟨x, t⟩
      simp only [Sol, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_map]
      constructor
      · intro h; exact ⟨x, t, h, rfl⟩
      · rintro ⟨x', t', h, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact h
    have hdisj_f : ∀ x₁ ∈ (Finset.univ : Finset (ZMod p)),
        ∀ x₂ ∈ (Finset.univ : Finset (ZMod p)), x₁ ≠ x₂ →
          Disjoint
            ((Finset.univ.filter (fun t : ZMod p => t ^ 2 = x₁ ^ 2 - 1)).map
              ⟨fun t => (x₁, t), fun _ _ h => (Prod.mk.inj h).2⟩)
            ((Finset.univ.filter (fun t : ZMod p => t ^ 2 = x₂ ^ 2 - 1)).map
              ⟨fun t => (x₂, t), fun _ _ h => (Prod.mk.inj h).2⟩) := by
      intro x₁ _ x₂ _ hne
      rw [Finset.disjoint_left]
      intro xt hxt₁ hxt₂
      rcases Finset.mem_map.mp hxt₁ with ⟨t₁, _, heq₁⟩
      rcases Finset.mem_map.mp hxt₂ with ⟨t₂, _, heq₂⟩
      exact hne ((congrArg Prod.fst heq₁).trans (congrArg Prod.fst heq₂).symm)
    rw [h1, Finset.card_biUnion hdisj_f]
    exact Finset.sum_congr rfl fun x _ => (Finset.card_map _).symm
  have hSol_card : Sol.card = p - 1 := by
    have hcard_u : (Finset.univ : Finset (ZMod p)ˣ).card = p - 1 := by
      rw [Finset.card_univ, ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out : Nat.Prime p)]
    rw [← hcard_u]
    symm
    refine Finset.card_bij
      (fun (u : (ZMod p)ˣ) _ =>
        (((u : ZMod p) + ((u⁻¹ : (ZMod p)ˣ) : ZMod p)) * (2 : ZMod p)⁻¹,
         ((u : ZMod p) - ((u⁻¹ : (ZMod p)ˣ) : ZMod p)) * (2 : ZMod p)⁻¹))
      ?_ ?_ ?_
    · intro u _
      have hu_inv : (u : ZMod p) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only
      apply mul_left_cancel₀ (pow_ne_zero 2 h2_ne)
      calc
        (2 : ZMod p) ^ 2 * (((u : ZMod p) - ((u⁻¹ : (ZMod p)ˣ) : ZMod p)) * (2 : ZMod p)⁻¹) ^ 2
            = ((2 : ZMod p) * (2 : ZMod p)⁻¹) ^ 2 *
                ((u : ZMod p) - ((u⁻¹ : (ZMod p)ˣ) : ZMod p)) ^ 2 := by ring
        _ = ((u : ZMod p) + ((u⁻¹ : (ZMod p)ˣ) : ZMod p)) ^ 2 - 4 * ((u : ZMod p) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p)) := by
              rw [h2_inv]; ring
        _ = ((2 : ZMod p) * (2 : ZMod p)⁻¹) ^ 2 *
              ((u : ZMod p) + ((u⁻¹ : (ZMod p)ˣ) : ZMod p)) ^ 2 - (2 : ZMod p) ^ 2 := by
              rw [hu_inv, h2_inv]; ring
        _ = (2 : ZMod p) ^ 2 *
              ((((u : ZMod p) + ((u⁻¹ : (ZMod p)ˣ) : ZMod p)) * (2 : ZMod p)⁻¹) ^ 2 - 1) := by ring
    · intro u₁ _ u₂ _ h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      dsimp only at h1 h2
      have hsum : ((u₁ : ZMod p) + ((u₁⁻¹ : (ZMod p)ˣ) : ZMod p)) * ((2 : ZMod p)⁻¹ * 2) +
          ((u₁ : ZMod p) - ((u₁⁻¹ : (ZMod p)ˣ) : ZMod p)) * ((2 : ZMod p)⁻¹ * 2) =
          ((u₂ : ZMod p) + ((u₂⁻¹ : (ZMod p)ˣ) : ZMod p)) * ((2 : ZMod p)⁻¹ * 2) +
          ((u₂ : ZMod p) - ((u₂⁻¹ : (ZMod p)ˣ) : ZMod p)) * ((2 : ZMod p)⁻¹ * 2) := by
        linear_combination 2 * h1 + 2 * h2
      rw [mul_comm (2 : ZMod p)⁻¹, h2_inv] at hsum
      have hval : (2 : ZMod p) * (u₁ : ZMod p) = (2 : ZMod p) * (u₂ : ZMod p) := by
        linear_combination hsum
      exact Units.ext (mul_left_cancel₀ h2_ne hval)
    · rintro ⟨x, t⟩ hxt
      have hrel : (x + t) * (x - t) = 1 := by
        have h := (Finset.mem_filter.mp hxt).2
        dsimp only at h
        linear_combination -h
      have hxt_ne0 : x + t ≠ 0 := fun h0 => by rw [h0, zero_mul] at hrel; exact zero_ne_one hrel
      let u : (ZMod p)ˣ := Units.mk0 (x + t) hxt_ne0
      have hu_inv_val : ((u⁻¹ : (ZMod p)ˣ) : ZMod p) = x - t := by
        apply mul_left_cancel₀ hxt_ne0
        have h1 : (u : ZMod p) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
        exact h1.trans hrel.symm
      refine ⟨u, Finset.mem_univ _, ?_⟩
      have hu_val : (u : ZMod p) = x + t := rfl
      rw [hu_val, hu_inv_val]
      ext
      · dsimp only
        calc
          (x + t + (x - t)) * (2 : ZMod p)⁻¹ = x * ((2 : ZMod p) * (2 : ZMod p)⁻¹) := by ring
          _ = x := by rw [h2_inv, mul_one]
      · dsimp only
        calc
          (x + t - (x - t)) * (2 : ZMod p)⁻¹ = t * ((2 : ZMod p) * (2 : ZMod p)⁻¹) := by ring
          _ = t := by rw [h2_inv, mul_one]
  have hcast :
      (∑ x : ZMod p, ((Finset.univ.filter (fun t : ZMod p => t ^ 2 = x ^ 2 - 1)).card : ℤ)) =
        (p : ℤ) - 1 := by
    rw [← Nat.cast_sum, hfiber, hSol_card, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  linarith

/-- Exact residue/nonresidue transition counts among `{c - 1 : c ∈ R \ {1}}`:
`(RR.card, RN.card) = ((n - 1)/2, (n - 1)/2)` if `p ≡ 3 (mod 4)`, and
`(n / 2 - 1, n / 2)` if `p ≡ 1 (mod 4)`. -/
lemma res_sub_one_transition_counts {p n : ℕ} [Fact p.Prime]
    (hpn : p = 2 * n + 1) (hn : 1 ≤ n) :
    let R_er := (resFinset p).erase 1
    let RR := R_er.filter (fun c => chiMod ℤ p (c - 1) = 1)
    let RN := R_er.filter (fun c => chiMod ℤ p (c - 1) = -1)
    RR ∪ RN = R_er ∧
    Disjoint RR RN ∧
    RR.card + RN.card = n - 1 ∧
    (p % 4 = 3 → RR.card = (n - 1) / 2 ∧ RN.card = (n - 1) / 2) ∧
    (p % 4 = 1 → RR.card = n / 2 - 1 ∧ RN.card = n / 2) := by
  intro R_er RR RN
  have h1_mem_R : (1 : ZMod p) ∈ resFinset p := by
    refine (mem_resFinset_iff p 1).mpr ⟨one_ne_zero, ?_⟩
    unfold chiMod chiK; rw [ZMod.val_one p]; simp
  have hdisj : Disjoint RR RN := by
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    have h1 := (Finset.mem_filter.mp hc1).2
    have h2 := (Finset.mem_filter.mp hc2).2
    omega
  have hunion : RR ∪ RN = R_er := by
    ext c
    simp only [RR, RN, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hc
      have hc1 : c ≠ 1 := Finset.ne_of_mem_erase hc
      rcases chiMod_eq_one_or_neg_one p (sub_ne_zero.mpr hc1) with h1 | hm1
      · exact Or.inl ⟨hc, h1⟩
      · exact Or.inr ⟨hc, hm1⟩
  have hcard_sum : RR.card + RN.card = n - 1 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion,
      Finset.card_erase_of_mem h1_mem_R, card_resFinset hpn]
  -- Relate `RR.card - RN.card` to `sum_chiMod_sq_sub_one`
  have hjac :
      chiMod ℤ p ((0 : ZMod p) ^ 2 - 1) +
        ∑ k ∈ Finset.Icc 1 n,
          (chiMod ℤ p ((k : ZMod p) ^ 2 - 1) + chiMod ℤ p ((-(k : ZMod p)) ^ 2 - 1)) = -1 := by
    rw [← sum_chiMod_sq_sub_one hpn hn]
    apply Int.cast_injective (α := ℚ)
    push_cast
    exact (sum_zmod_half_split (E := ℚ) hpn
      (fun a : ZMod p => (chiMod ℤ p (a ^ 2 - 1) : ℚ))).symm
  have hhalf_eq :
      (∑ k ∈ Finset.Icc 1 n,
        (chiMod ℤ p ((k : ZMod p) ^ 2 - 1) + chiMod ℤ p ((-(k : ZMod p)) ^ 2 - 1))) =
        2 * ∑ c ∈ resFinset p, chiMod ℤ p (c - 1) := by
    have hpair : ∀ k ∈ Finset.Icc 1 n,
        chiMod ℤ p ((k : ZMod p) ^ 2 - 1) + chiMod ℤ p ((-(k : ZMod p)) ^ 2 - 1) =
          2 * chiMod ℤ p ((k : ZMod p) ^ 2 - 1) := fun k _ => by rw [neg_sq]; ring
    rw [Finset.sum_congr rfl hpair, ← Finset.mul_sum]
    congr 1
    rw [resFinset_eq_image_sqMap hpn, Finset.sum_image fun i _ j _ h => sqMap_injective hpn h]
    refine Finset.sum_bij (fun k hk => (⟨k - 1, by simp only [Finset.mem_Icc] at hk; omega⟩ : Fin n))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro k₁ hk₁ k₂ hk₂ h
      have hv := congrArg Fin.val h; dsimp at hv
      simp only [Finset.mem_Icc] at hk₁ hk₂; omega
    · intro i _
      exact ⟨i.val + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Fin.ext (by simp)⟩
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      simp [sqMap, Nat.sub_add_cancel hk.1]
  rw [hhalf_eq, zero_pow two_ne_zero, zero_sub] at hjac
  have hsum_R :
      (∑ c ∈ resFinset p, chiMod ℤ p (c - 1)) = (RR.card : ℤ) - (RN.card : ℤ) := by
    rw [← Finset.add_sum_erase _ _ h1_mem_R]
    have h0 : chiMod ℤ p ((1 : ZMod p) - 1) = 0 := by
      rw [sub_self]; unfold chiMod chiK; simp
    rw [h0, zero_add]
    change (∑ c ∈ R_er, chiMod ℤ p (c - 1)) = _
    rw [← hunion, Finset.sum_union hdisj]
    have hs1 : (∑ c ∈ RR, chiMod ℤ p (c - 1)) = (RR.card : ℤ) := by
      rw [Finset.sum_congr rfl fun c hc => (Finset.mem_filter.mp hc).2,
        Finset.sum_const, nsmul_eq_mul, mul_one]
    have hs2 : (∑ c ∈ RN, chiMod ℤ p (c - 1)) = -(RN.card : ℤ) := by
      rw [Finset.sum_congr rfl fun c hc => (Finset.mem_filter.mp hc).2,
        Finset.sum_const, nsmul_eq_mul]; ring
    rw [hs1, hs2]; ring
  rw [hsum_R] at hjac
  refine ⟨hunion, hdisj, hcard_sum, ?_, ?_⟩
  · intro hp3
    have hm1 : chiMod ℤ p (-1) = -1 := by
      rw [chiMod_int_neg_one hpn]
      have : ∃ m : ℕ, n = 2 * m + 1 := ⟨n / 2, by omega⟩
      rcases this with ⟨m, rfl⟩
      rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
    rw [hm1] at hjac
    omega
  · intro hp1
    have hm1 : chiMod ℤ p (-1) = 1 := by
      rw [chiMod_int_neg_one hpn]
      have : ∃ m : ℕ, n = 2 * m := ⟨n / 2, by omega⟩
      rcases this with ⟨m, rfl⟩
      rw [pow_mul, neg_one_sq, one_pow]
    rw [hm1] at hjac
    omega

end VandermondeAndZModHelpers

/-! ## Section 1: Unconditional Proof of Robin Chapman's 2004 `det H_p` Theorem -/

section ChapmanDetHp

/-- Exact evaluation of `((V0Mat p n (cycloZeta p)).det) ^ 2` for `p = 2n + 1 ≥ 5`:
equals `(-1)^{n(n-1)/2} F'(1)^{2 + RR.card} P_N(1)^{RN.card}`. -/
lemma V0Mat_det_sq_formula {p n : ℕ} [Fact p.Prime]
    (hpn : p = 2 * n + 1) (hn : 2 ≤ n) :
    let ζ := cycloZeta p
    let R_er := (resFinset p).erase 1
    let RR := R_er.filter (fun c => chiMod ℤ p (c - 1) = 1)
    let RN := R_er.filter (fun c => chiMod ℤ p (c - 1) = -1)
    ((V0Mat p n ζ).det) ^ 2 =
      (-1 : CycloField p) ^ (n * (n - 1) / 2) *
        ((derivative (F_poly p n ζ)).eval 1) ^ (2 + RR.card) *
        ((PN_poly p ζ).eval 1) ^ RN.card := by
  have : CharZero (CycloField p) := inferInstance
  intro ζ R_er RR RN
  have hζ : IsPrimitiveRoot ζ p := cycloZeta_isPrimitiveRoot p
  have hV_tr : V0Mat p n ζ = (Matrix.vandermonde (xr p n ζ))ᵀ := by
    ext j r; rfl
  rw [hV_tr, Matrix.det_transpose, Matrix.det_vandermonde]
  have hsplit0 :
      (∏ i : Fin (n + 1), ∏ j ∈ Finset.Ioi i, (xr p n ζ j - xr p n ζ i)) =
        (∏ k : Fin n, (xr p n ζ k.succ - 1)) *
          (∏ k : Fin n, ∏ l ∈ Finset.Ioi k, (xr p n ζ l.succ - xr p n ζ k.succ)) := by
    rw [Fin.prod_univ_succ, xr_zero]
    congr 1
    · rw [Fin.Ioi_zero_eq_map, Finset.prod_map]; rfl
    · refine Finset.prod_congr rfl fun k _ => ?_
      rw [Fin.prod_Ioi_succ]
  have hhead_sq :
      (∏ k : Fin n, (xr p n ζ k.succ - 1)) ^ 2 =
        ((derivative (F_poly p n ζ)).eval 1) ^ 2 := by
    have hF1 : (derivative (F_poly p n ζ)).eval 1 = ∏ k : Fin n, (1 - xr p n ζ k.succ) := by
      rw [F_poly_deriv_eval_one_eq_resFinset hpn, resFinset_eq_image_sqMap hpn,
        Finset.prod_image fun i _ j _ h => sqMap_injective hpn h]
      exact Finset.prod_congr rfl fun k _ => by rw [xr_succ]
    rw [hF1]
    have hneg : (∏ k : Fin n, (xr p n ζ k.succ - 1)) =
        (-1 : CycloField p) ^ n * ∏ k : Fin n, (1 - xr p n ζ k.succ) := by
      conv_lhs => arg 2; ext k; rw [show xr p n ζ k.succ - 1 = (-1 : CycloField p) * (1 - xr p n ζ k.succ) by ring]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hneg, mul_pow, ← pow_mul, mul_comm n 2, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [hsplit0, mul_pow, hhead_sq,
    vandermonde_sq_eq_ordered_pairs n (fun k : Fin n => xr p n ζ k.succ)]
  -- Map `Fin n` to `resFinset p` via `sqMap`
  have hto_res :
      (∏ k : Fin n, ∏ l ∈ Finset.univ.erase k, (xr p n ζ k.succ - xr p n ζ l.succ)) =
        ∏ a ∈ resFinset p, ∏ b ∈ (resFinset p).erase a, (zetaMod p ζ a - zetaMod p ζ b) := by
    conv_rhs =>
      rw [resFinset_eq_image_sqMap hpn,
        Finset.prod_image (fun i _ j _ h => sqMap_injective hpn h)]
    refine Finset.prod_congr rfl fun k _ => ?_
    have her : ((Finset.univ.image (sqMap p n)).erase (sqMap p n k)) =
        (Finset.univ.erase k).image (sqMap p n) := by
      ext b
      simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and, and_true]
      constructor
      · rintro ⟨hne, l, rfl⟩
        exact ⟨l, fun h => hne (congrArg _ h), rfl⟩
      · rintro ⟨l, hne, rfl⟩
        exact ⟨fun h => hne (sqMap_injective hpn h), l, rfl⟩
    rw [her, Finset.prod_image fun i _ j _ h => sqMap_injective hpn h]
    exact Finset.prod_congr rfl fun l _ => by rw [xr_succ, xr_succ]
  -- Reindex `b = a * c` (`c ∈ R_er`) and factor `∏_{a ∈ R} ζ^a = 1`
  have hprod_res_one : ∏ a ∈ resFinset p, zetaMod p ζ a = 1 := by
    have hxr := prod_xr_eq_one hpn hn hζ
    rw [Fin.prod_univ_succ, xr_zero, one_mul] at hxr
    rw [resFinset_eq_image_sqMap hpn, Finset.prod_image fun i _ j _ h => sqMap_injective hpn h]
    simpa [xr_succ] using hxr
  have h1_mem_R : (1 : ZMod p) ∈ resFinset p := by
    refine (mem_resFinset_iff p 1).mpr ⟨one_ne_zero, ?_⟩
    unfold chiMod chiK; rw [ZMod.val_one p]; simp
  have hcard_Rer : R_er.card = n - 1 := by
    dsimp [R_er]; rw [Finset.card_erase_of_mem h1_mem_R, card_resFinset hpn]
  have hreindex_b :
      (∏ a ∈ resFinset p, ∏ b ∈ (resFinset p).erase a, (zetaMod p ζ a - zetaMod p ζ b)) =
        ∏ c ∈ R_er, ∏ a ∈ resFinset p, (1 - zetaMod p ζ ((c - 1) * a)) := by
    have hinner : ∀ a ∈ resFinset p,
        (∏ b ∈ (resFinset p).erase a, (zetaMod p ζ a - zetaMod p ζ b)) =
          (zetaMod p ζ a) ^ (n - 1) *
            ∏ c ∈ R_er, (1 - zetaMod p ζ ((c - 1) * a)) := by
      intro a ha
      rcases (mem_resFinset_iff p a).mp ha with ⟨ha0, hca⟩
      let au : (ZMod p)ˣ := Units.mk0 a ha0
      have hau_inv : (a * ((au⁻¹ : (ZMod p)ˣ) : ZMod p)) = 1 := by
        change (au : ZMod p) * ((au⁻¹ : (ZMod p)ˣ) : ZMod p) = 1
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      have hau_inv_chi : chiMod ℤ p ((au⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := by
        have h1 : chiMod ℤ p (a * ((au⁻¹ : (ZMod p)ˣ) : ZMod p)) = 1 := by
          rw [hau_inv]; unfold chiMod chiK; rw [ZMod.val_one p]; simp
        rw [chiMod_int_mul, hca, one_mul] at h1; exact h1
      have hbij :
          (∏ b ∈ (resFinset p).erase a, (zetaMod p ζ a - zetaMod p ζ b)) =
            ∏ c ∈ R_er, (zetaMod p ζ a * (1 - zetaMod p ζ ((c - 1) * a))) := by
        symm
        refine Finset.prod_bij (fun c _ => a * c) ?_ ?_ ?_ ?_
        · intro c hc
          have hc1 : c ≠ 1 := Finset.ne_of_mem_erase hc
          rcases (mem_resFinset_iff p c).mp (Finset.mem_of_mem_erase hc) with ⟨hc0, hcc⟩
          refine Finset.mem_erase.mpr ⟨?_, (mem_resFinset_iff p (a * c)).mpr
            ⟨mul_ne_zero ha0 hc0, by rw [chiMod_int_mul, hca, hcc, mul_one]⟩⟩
          intro heq
          exact hc1 (mul_left_cancel₀ ha0 (heq.trans (mul_one a).symm))
        · intro c₁ _ c₂ _ h; exact mul_left_cancel₀ ha0 h
        · intro b hb
          have hba : b ≠ a := Finset.ne_of_mem_erase hb
          rcases (mem_resFinset_iff p b).mp (Finset.mem_of_mem_erase hb) with ⟨hb0, hcb⟩
          refine ⟨((au⁻¹ : (ZMod p)ˣ) : ZMod p) * b, ?_, ?_⟩
          · refine Finset.mem_erase.mpr ⟨?_, (mem_resFinset_iff p _).mpr
              ⟨mul_ne_zero (Units.ne_zero _) hb0,
                by rw [chiMod_int_mul, hau_inv_chi, hcb, mul_one]⟩⟩
            intro heq
            have hb_eq : b = a := by
              calc
                b = (a * ((au⁻¹ : (ZMod p)ˣ) : ZMod p)) * b := by rw [hau_inv, one_mul]
                _ = a * (((au⁻¹ : (ZMod p)ˣ) : ZMod p) * b) := mul_assoc _ _ _
                _ = a := by rw [heq, mul_one]
            exact hba hb_eq
          · rw [← mul_assoc, hau_inv, one_mul]
        · intro c _
          rw [mul_sub, mul_one, ← zetaMod_add hζ,
            show a + (c - 1) * a = a * c by ring]
      rw [hbij, Finset.prod_mul_distrib, Finset.prod_const, hcard_Rer]
    rw [Finset.prod_congr rfl hinner, Finset.prod_mul_distrib, Finset.prod_pow,
      hprod_res_one, one_pow, one_mul, Finset.prod_comm]
  -- Evaluate `∏_{a ∈ R} (1 - ζ^{(c-1)a})` on `RR` (`= F'(1)`) and on `RN` (`= P_N(1)`)
  rcases res_sub_one_transition_counts hpn (by omega : 1 ≤ n) with
    ⟨hunion, hdisj, _, _, _⟩
  have heval_RR : ∀ c ∈ RR,
      (∏ a ∈ resFinset p, (1 - zetaMod p ζ ((c - 1) * a))) =
        (derivative (F_poly p n ζ)).eval 1 := by
    intro c hc
    have hc_er := (Finset.mem_filter.mp hc).1
    have hcd1 := (Finset.mem_filter.mp hc).2
    have hd0 : c - 1 ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hc_er)
    let du : (ZMod p)ˣ := Units.mk0 (c - 1) hd0
    have hdu_inv : (c - 1) * ((du⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := by
      change (du : ZMod p) * ((du⁻¹ : (ZMod p)ˣ) : ZMod p) = 1
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hdu_inv_chi : chiMod ℤ p ((du⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := by
      have h1 : chiMod ℤ p ((c - 1) * ((du⁻¹ : (ZMod p)ˣ) : ZMod p)) = 1 := by
        rw [hdu_inv]; unfold chiMod chiK; rw [ZMod.val_one p]; simp
      rw [chiMod_int_mul, hcd1, one_mul] at h1; exact h1
    rw [F_poly_deriv_eval_one_eq_resFinset hpn]
    refine Finset.prod_bij (fun a _ => (c - 1) * a) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro a ha
      rcases (mem_resFinset_iff p a).mp ha with ⟨ha0, hca⟩
      exact (mem_resFinset_iff p _).mpr
        ⟨mul_ne_zero hd0 ha0, by rw [chiMod_int_mul, hcd1, hca, mul_one]⟩
    · intro a₁ _ a₂ _ h; exact mul_left_cancel₀ hd0 h
    · intro b hb
      rcases (mem_resFinset_iff p b).mp hb with ⟨hb0, hcb⟩
      refine ⟨((du⁻¹ : (ZMod p)ˣ) : ZMod p) * b, ?_, ?_⟩
      · exact (mem_resFinset_iff p _).mpr
          ⟨mul_ne_zero (Units.ne_zero _) hb0,
            by rw [chiMod_int_mul, hdu_inv_chi, hcb, mul_one]⟩
      · rw [← mul_assoc, hdu_inv, one_mul]
  have heval_RN : ∀ c ∈ RN,
      (∏ a ∈ resFinset p, (1 - zetaMod p ζ ((c - 1) * a))) =
        (PN_poly p ζ).eval 1 := by
    intro c hc
    have hc_er := (Finset.mem_filter.mp hc).1
    have hcdm1 := (Finset.mem_filter.mp hc).2
    have hd0 : c - 1 ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hc_er)
    let du : (ZMod p)ˣ := Units.mk0 (c - 1) hd0
    have hdu_inv : (c - 1) * ((du⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := by
      change (du : ZMod p) * ((du⁻¹ : (ZMod p)ˣ) : ZMod p) = 1
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hdu_inv_chi : chiMod ℤ p ((du⁻¹ : (ZMod p)ˣ) : ZMod p) = -1 := by
      have h1 : chiMod ℤ p ((c - 1) * ((du⁻¹ : (ZMod p)ˣ) : ZMod p)) = 1 := by
        rw [hdu_inv]; unfold chiMod chiK; rw [ZMod.val_one p]; simp
      rw [chiMod_int_mul, hcdm1] at h1; linarith
    rw [PN_poly_eval_one_eq_nonresFinset]
    refine Finset.prod_bij (fun a _ => (c - 1) * a) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro a ha
      rcases (mem_resFinset_iff p a).mp ha with ⟨ha0, hca⟩
      exact (mem_nonresFinset_iff p _).mpr
        ⟨mul_ne_zero hd0 ha0, by rw [chiMod_int_mul, hcdm1, hca, mul_one]⟩
    · intro a₁ _ a₂ _ h; exact mul_left_cancel₀ hd0 h
    · intro b hb
      rcases (mem_nonresFinset_iff p b).mp hb with ⟨hb0, hcb⟩
      refine ⟨((du⁻¹ : (ZMod p)ˣ) : ZMod p) * b, ?_, ?_⟩
      · exact (mem_resFinset_iff p _).mpr
          ⟨mul_ne_zero (Units.ne_zero _) hb0,
            by rw [chiMod_int_mul, hdu_inv_chi, hcb]; ring⟩
      · rw [← mul_assoc, hdu_inv, one_mul]
  rw [hto_res, hreindex_b]
  have hprod_Rer :
      (∏ c ∈ R_er, ∏ a ∈ resFinset p, (1 - zetaMod p ζ ((c - 1) * a))) =
        ((derivative (F_poly p n ζ)).eval 1) ^ RR.card *
          ((PN_poly p ζ).eval 1) ^ RN.card := by
    conv_lhs =>
      dsimp only [R_er]
      rw [← hunion]
    dsimp only [R_er, RR, RN] at heval_RR heval_RN ⊢
    rw [Finset.prod_union hdisj,
      Finset.prod_congr rfl heval_RR, Finset.prod_congr rfl heval_RN,
      Finset.prod_const, Finset.prod_const]
  change ((derivative (F_poly p n ζ)).eval 1) ^ 2 *
      ((-1 : CycloField p) ^ (n * (n - 1) / 2) *
        ∏ c ∈ R_er, ∏ a ∈ resFinset p, (1 - zetaMod p ζ ((c - 1) * a))) = _
  rw [hprod_Rer, pow_add]
  ring

lemma WcMat_zero_det {E : Type*} [Field E] (p n : ℕ) (ζ : E) :
    (WcMat p n ζ 0).det = (2 : E) ^ n * ((V0Mat p n ζ).det) ^ 2 := by
  unfold WcMat
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  have hL : (LambdaMat p n ζ 0).det = (2 : E) ^ n := by
    unfold LambdaMat
    rw [Matrix.det_diagonal, Fin.prod_univ_succ]
    simp [Finset.prod_const, Fintype.card_fin]
  rw [hL]
  ring

/-- **Robin Chapman's 2004 Theorem (`p ≡ 3 mod 4`) — Unconditional**:
`(Hp ℚ p n).det = 2 ^ n` for every prime `p = 2n + 1 ≡ 3 (mod 4)` (`n ≥ 2`). -/
theorem chapman_det_Hp_mod3 {p n : ℕ} [Fact p.Prime]
    (hpn : p = 2 * n + 1) (hn : 2 ≤ n) (hp3 : p % 4 = 3) :
    (Hp ℚ p n).det = (2 : ℚ) ^ n := by
  have : CharZero (CycloField p) := inferInstance
  let ζ := cycloZeta p
  have hζ : IsPrimitiveRoot ζ p := cycloZeta_isPrimitiveRoot p
  have hτ0 : gaussTau p ζ ≠ 0 := gaussTau_ne_zero hpn hζ
  have hn_odd : ∃ m : ℕ, n = 2 * m + 1 := ⟨n / 2, by omega⟩
  rcases hn_odd with ⟨m, hm_eq⟩
  have hεm1 : (-1 : CycloField p) ^ n = -1 := by
    rw [hm_eq, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
  have hτ2 : (gaussTau p ζ) ^ 2 = -(p : CycloField p) := by
    have h := gaussTau_sq hpn hζ; rw [hεm1, neg_one_mul] at h; exact h
  have hFp1 := F_poly_deriv_eval_one_mod3_unconditional hpn hn hp3
  have heta2 : (etaP p n : CycloField p) ^ 2 = 1 := by exact_mod_cast etaP_sq hpn
  have hFp1_sq : ((derivative (F_poly p n ζ)).eval 1) ^ 2 = -(p : CycloField p) := by
    change ((derivative (F_poly p n (cycloZeta p))).eval 1) ^ 2 = _
    rw [hFp1]
    calc
      (-(etaP p n : CycloField p) * gaussTau p (cycloZeta p)) ^ 2
          = (etaP p n : CycloField p) ^ 2 * (gaussTau p ζ) ^ 2 := by ring
      _ = -(p : CycloField p) := by rw [heta2, hτ2, one_mul]
  have hF0 : (derivative (F_poly p n ζ)).eval 1 ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hFp1_sq
    exact Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero (neg_eq_zero.mp hFp1_sq.symm)
  have hf0_sq : (p : CycloField p) * (f0Val p n ζ) ^ 2 = -1 := by
    unfold f0Val
    rw [inv_pow, ← div_eq_mul_inv, div_eq_iff (pow_ne_zero 2 hF0), hFp1_sq]
    ring
  have hW00 : (WcInvMat p n ζ 0) 0 0 =
      (1 + (p : CycloField p) * (f0Val p n ζ) ^ 2) / (2 * (p : CycloField p)) := by
    have h := (W0Inv_bilinear_entries hpn hn hζ).2.2.2.2.1
    rwa [single_dotProduct_mulVec_single] at h
  have hδ0 : 1 - (p : CycloField p) * (WcInvMat p n ζ 0) 0 0 = 1 := by
    have hp0 : (p : CycloField p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero
    rw [hW00, hf0_sq]
    field_simp [hp0]; ring
  have hSM := (sherman_morrison_e0 (WcMat p n ζ 0) (WcInvMat p n ζ 0) (Hp (CycloField p) p n)
    (gaussTau p ζ) (p : CycloField p) hτ0 (WcInvMat_mul_WcMat hpn hζ 0)
    (WcInvMat_transpose p n ζ 0) (Hp_vandermonde_decomp hpn hζ)
    (by rw [hδ0]; exact one_ne_zero)).2.1
  rw [hδ0, mul_one, WcMat_zero_det, Matrix.det_smul, Fintype.card_fin,
    ← map_Hp_rat, map_rat_det] at hSM
  -- Evaluate `((V0Mat p n ζ).det)^2 = (gaussTau p ζ)^(n + 1)`
  have hV0_sq := V0Mat_det_sq_formula hpn hn
  rcases (res_sub_one_transition_counts hpn (by omega : 1 ≤ n)).2.2.2.1 hp3 with ⟨hRR, hRN⟩
  dsimp only at hV0_sq hRR hRN
  have hm_val : (n - 1) / 2 = m := by omega
  rw [hRR, hRN, hm_val] at hV0_sq
  have hF_PN : (derivative (F_poly p n ζ)).eval 1 * (PN_poly p ζ).eval 1 = (p : CycloField p) := by
    have h := F_poly_deriv_mul_PN_eval hpn hζ 0
    rwa [xr_zero, inv_one, mul_one] at h
  have hsign_m : (-1 : CycloField p) ^ (n * (n - 1) / 2) = (-1 : CycloField p) ^ m := by
    have hdiv : n * (n - 1) / 2 = 2 * (m * m) + m := by
      have : n * (n - 1) = 2 * (2 * (m * m) + m) := by
        rw [hm_eq]; simp only [Nat.add_sub_cancel]; ring
      rw [this, Nat.mul_div_right _ (by decide : 0 < 2)]
    rw [hdiv, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  have hV0_eval : ((V0Mat p n ζ).det) ^ 2 = (gaussTau p ζ) ^ (n + 1) := by
    change ((V0Mat p n (cycloZeta p)).det) ^ 2 = _ at hV0_sq
    rw [hV0_sq]
    calc
      (-1 : CycloField p) ^ (n * (n - 1) / 2) *
          ((derivative (F_poly p n (cycloZeta p))).eval 1) ^ (2 + m) *
          ((PN_poly p (cycloZeta p)).eval 1) ^ m
          = (-1 : CycloField p) ^ m * ((derivative (F_poly p n ζ)).eval 1) ^ 2 *
              ((derivative (F_poly p n ζ)).eval 1 * (PN_poly p ζ).eval 1) ^ m := by
            rw [hsign_m, pow_add, mul_pow]; dsimp only [ζ]; ring
      _ = (-(p : CycloField p)) ^ (m + 1) := by
            rw [hFp1_sq, hF_PN, pow_succ]; ring
      _ = (gaussTau p ζ) ^ (n + 1) := by
            rw [← hτ2, ← pow_mul, show 2 * (m + 1) = n + 1 by omega]
  rw [hV0_eval] at hSM
  have hcancel := mul_left_cancel₀ (pow_ne_zero (n + 1) hτ0)
    (hSM.trans (mul_comm ((2 : CycloField p) ^ n) _))
  exact Rat.cast_injective (α := CycloField p) (by simpa using hcancel)

/-- **Robin Chapman's 2004 Theorem (`p ≡ 1 mod 4`) — Unconditional**:
`(Hp ℚ p n).det = -χ(2) * 2 ^ n * apCyclo p` for every prime `p = 2n + 1 ≡ 1 (mod 4)` (`n ≥ 2`). -/
theorem chapman_det_Hp_mod1 {p n : ℕ} [Fact p.Prime]
    (hpn : p = 2 * n + 1) (hn : 2 ≤ n) (hp1 : p % 4 = 1) :
    (Hp ℚ p n).det = -chiK ℚ p 2 * (2 : ℚ) ^ n * apCyclo p := by
  have : CharZero (CycloField p) := inferInstance
  let ζ := cycloZeta p
  have hζ : IsPrimitiveRoot ζ p := cycloZeta_isPrimitiveRoot p
  have hτ0 : gaussTau p ζ ≠ 0 := gaussTau_ne_zero hpn hζ
  have hp0 : (p : CycloField p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero
  rcases ( ⟨n / 2, by omega⟩ : ∃ m : ℕ, n = 2 * m ) with ⟨m, hm_eq⟩
  have hε1 : (-1 : CycloField p) ^ n = 1 := by
    rw [hm_eq, pow_mul, neg_one_sq, one_pow]
  have hτ2 : (gaussTau p ζ) ^ 2 = (p : CycloField p) := by
    have h := gaussTau_sq hpn hζ; rw [hε1, one_mul] at h; exact h
  rcases epsCyclo_decomp_and_pell hpn hp1 with ⟨heps, _, hpell, _⟩
  rcases apCyclo_bpCyclo_props hpn hn hp1 with ⟨_, hap_ne0, _⟩
  have hF_PN : (derivative (F_poly p n ζ)).eval 1 * (PN_poly p ζ).eval 1 = (p : CycloField p) := by
    have h := F_poly_deriv_mul_PN_eval hpn hζ 0
    rwa [xr_zero, inv_one, mul_one] at h
  have hF0 : (derivative (F_poly p n ζ)).eval 1 ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hF_PN; exact hp0 hF_PN.symm
  have hPN0 : (PN_poly p ζ).eval 1 ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hF_PN; exact hp0 hF_PN.symm
  have heps_ne0 : epsCyclo p ≠ 0 := div_ne_zero hPN0 hτ0
  have hf0_sq : (p : CycloField p) * (f0Val p n ζ) ^ 2 = (epsCyclo p) ^ 2 := by
    have hinv := epsCyclo_inv hpn hp1
    change (epsCyclo p)⁻¹ = (derivative (F_poly p n ζ)).eval 1 / gaussTau p ζ at hinv
    have h1 : epsCyclo p = gaussTau p ζ * f0Val p n ζ := by
      unfold f0Val
      rw [← inv_inv (epsCyclo p), hinv, inv_div, div_eq_mul_inv]
    rw [h1, mul_pow, hτ2]
  have hW00 : (WcInvMat p n ζ 0) 0 0 =
      (1 + (p : CycloField p) * (f0Val p n ζ) ^ 2) / (2 * (p : CycloField p)) := by
    have h := (W0Inv_bilinear_entries hpn hn hζ).2.2.2.2.1
    rwa [single_dotProduct_mulVec_single] at h
  have hpellE : (apCyclo p : CycloField p) ^ 2 - (p : CycloField p) * (bpCyclo p : CycloField p) ^ 2 = -1 := by
    exact_mod_cast hpell
  have hbp2_p : (bpCyclo p : CycloField p) ^ 2 * (p : CycloField p) =
      (apCyclo p : CycloField p) ^ 2 + 1 := by
    linear_combination -hpellE
  have hδ0 : 1 - (p : CycloField p) * (WcInvMat p n ζ 0) 0 0 =
      -(apCyclo p : CycloField p) * epsCyclo p := by
    rw [hW00, hf0_sq]
    have heps2 : (epsCyclo p) ^ 2 =
        1 + 2 * (apCyclo p : CycloField p) * epsCyclo p := by
      rw [heps]
      calc
        ((apCyclo p : CycloField p) + (bpCyclo p : CycloField p) * gaussTau p ζ) ^ 2
            = (apCyclo p : CycloField p) ^ 2 +
                (bpCyclo p : CycloField p) ^ 2 * (gaussTau p ζ) ^ 2 +
                2 * (apCyclo p : CycloField p) * (bpCyclo p : CycloField p) * gaussTau p ζ := by ring
        _ = 1 + 2 * (apCyclo p : CycloField p) *
              ((apCyclo p : CycloField p) + (bpCyclo p : CycloField p) * gaussTau p ζ) := by
            rw [hτ2, hbp2_p]; ring
    rw [heps2]
    field_simp [hp0]; ring
  have hδ0_ne : 1 - (p : CycloField p) * (WcInvMat p n ζ 0) 0 0 ≠ 0 := by
    rw [hδ0]
    exact mul_ne_zero (neg_ne_zero.mpr (Rat.cast_ne_zero.mpr hap_ne0)) heps_ne0
  have hSM := (sherman_morrison_e0 (WcMat p n ζ 0) (WcInvMat p n ζ 0) (Hp (CycloField p) p n)
    (gaussTau p ζ) (p : CycloField p) hτ0 (WcInvMat_mul_WcMat hpn hζ 0)
    (WcInvMat_transpose p n ζ 0) (Hp_vandermonde_decomp hpn hζ) hδ0_ne).2.1
  rw [hδ0, WcMat_zero_det, Matrix.det_smul, Fintype.card_fin,
    ← map_Hp_rat, map_rat_det] at hSM
  -- Evaluate `((V0Mat p n ζ).det)^2 = chiK _ p 2 * F'(1) * p^m`
  have hV0_sq := V0Mat_det_sq_formula hpn hn
  rcases (res_sub_one_transition_counts hpn (by omega : 1 ≤ n)).2.2.2.2 hp1 with ⟨hRR, hRN⟩
  dsimp only at hV0_sq hRR hRN
  have hm_pos : 1 ≤ m := by omega
  have hm_half : n / 2 = m := by omega
  rw [hRR, hRN, hm_half] at hV0_sq
  have hsign_m : (-1 : CycloField p) ^ (n * (n - 1) / 2) = chiK (CycloField p) p 2 := by
    have hdiv : n * (n - 1) / 2 = 2 * (m * (m - 1)) + m := by
      have : n * (n - 1) = 2 * (2 * (m * (m - 1)) + m) := by
        cases m with
        | zero => omega
        | succ m' =>
          have hsub : 2 * (m' + 1) - 1 = 2 * m' + 1 := by omega
          rw [hm_eq, hsub]; simp only [Nat.add_sub_cancel]; ring
      rw [this, Nat.mul_div_right _ (by decide : 0 < 2)]
    rw [hdiv, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
    unfold chiK
    rw [legendreSym_two_mod1 hpn hp1, hm_half]
    push_cast; rfl
  have h2_add : 2 + (m - 1) = m + 1 := by omega
  have hV0_eval : ((V0Mat p n ζ).det) ^ 2 =
      chiK (CycloField p) p 2 * (derivative (F_poly p n ζ)).eval 1 * (p : CycloField p) ^ m := by
    change ((V0Mat p n (cycloZeta p)).det) ^ 2 = _ at hV0_sq
    rw [hV0_sq]
    change (-1 : CycloField p) ^ (n * (n - 1) / 2) *
        ((derivative (F_poly p n ζ)).eval 1) ^ (2 + (m - 1)) * ((PN_poly p ζ).eval 1) ^ m = _
    rw [hsign_m, h2_add, pow_succ', mul_assoc (chiK (CycloField p) p 2),
      mul_assoc ((derivative (F_poly p n ζ)).eval 1), ← mul_pow, hF_PN, ← mul_assoc]
  have hF_eps : (derivative (F_poly p n ζ)).eval 1 * epsCyclo p = gaussTau p ζ := by
    unfold epsCyclo
    change (derivative (F_poly p n ζ)).eval 1 * ((PN_poly p ζ).eval 1 / gaussTau p ζ) = _
    rw [← mul_div_assoc, hF_PN, ← hτ2, sq, mul_div_cancel_right₀ _ hτ0]
  have hrhs :
      (2 : CycloField p) ^ n * ((V0Mat p n ζ).det) ^ 2 * (-(apCyclo p : CycloField p) * epsCyclo p) =
        (gaussTau p ζ) ^ (n + 1) *
          ((-chiK ℚ p 2 * (2 : ℚ) ^ n * apCyclo p : ℚ) : CycloField p) := by
    rw [hV0_eval]
    have hpow_tau : (p : CycloField p) ^ m * gaussTau p ζ = (gaussTau p ζ) ^ (n + 1) := by
      rw [← hτ2, ← pow_mul, ← pow_succ, show 2 * m + 1 = n + 1 by omega]
    push_cast
    calc
      (2 : CycloField p) ^ n *
          (chiK (CycloField p) p 2 * (derivative (F_poly p n ζ)).eval 1 * (p : CycloField p) ^ m) *
          (-(apCyclo p : CycloField p) * epsCyclo p)
          = ((p : CycloField p) ^ m * ((derivative (F_poly p n ζ)).eval 1 * epsCyclo p)) *
              (-(chiK (CycloField p) p 2) * (2 : CycloField p) ^ n * (apCyclo p : CycloField p)) := by
            ring
      _ = (gaussTau p ζ) ^ (n + 1) *
            (-(chiK ℚ p 2 : CycloField p) * (2 : CycloField p) ^ n * (apCyclo p : CycloField p)) := by
            rw [hF_eps, hpow_tau]; simp [chiK]
  rw [hrhs] at hSM
  have hcancel := mul_left_cancel₀ (pow_ne_zero (n + 1) hτ0) hSM
  exact Rat.cast_injective (α := CycloField p) hcancel

end ChapmanDetHp

/-! ## Section 2: General Cauchy, Augmented Cauchy, and Skew-Cauchy Determinants -/

section CauchyAndSkewCauchyDeterminants

/-- Explicit index equivalence `Fin 1 ⊕ Fin m ≃ Fin (m + 1)` sending `inl 0 ↦ 0` and
`inr k ↦ k.succ`. -/
private def finOneAddEquiv (m : ℕ) : Fin 1 ⊕ Fin m ≃ Fin (m + 1) :=
  finSumFinEquiv.trans (finCongr (Nat.one_add m))

@[simp]
private lemma finOneAddEquiv_inl (m : ℕ) (i : Fin 1) :
    finOneAddEquiv m (Sum.inl i) = 0 := by
  ext
  simp [finOneAddEquiv]

@[simp]
private lemma finOneAddEquiv_inr (m : ℕ) (k : Fin m) :
    finOneAddEquiv m (Sum.inr k) = k.succ := by
  ext
  simp [finOneAddEquiv]

/-- Explicit index equivalence `Fin 2 ⊕ Fin (2 * m) ≃ Fin (2 * (m + 1))` sending `inl 0 ↦ 0`,
`inl 1 ↦ 1`, and `inr k ↦ k + 2`. -/
private def finTwoAddEquiv (m : ℕ) : Fin 2 ⊕ Fin (2 * m) ≃ Fin (2 * (m + 1)) :=
  finSumFinEquiv.trans (finCongr (by omega))

@[simp]
private lemma finTwoAddEquiv_inl_zero (m : ℕ) :
    finTwoAddEquiv m (Sum.inl 0) = ⟨0, by omega⟩ := by
  ext; simp [finTwoAddEquiv]

@[simp]
private lemma finTwoAddEquiv_inl_one (m : ℕ) :
    finTwoAddEquiv m (Sum.inl 1) = ⟨1, by omega⟩ := by
  ext; simp [finTwoAddEquiv]

@[simp]
private lemma finTwoAddEquiv_inr (m : ℕ) (k : Fin (2 * m)) :
    finTwoAddEquiv m (Sum.inr k) = ⟨k.val + 2, by omega⟩ := by
  ext; simp [finTwoAddEquiv]

/-- **Cauchy's Determinant Identity** over any field `F`:
`det [(1 - u_i v_j)⁻¹] = (∏_{i < j} (u_j - u_i)(v_j - v_i)) / ∏_{i, j} (1 - u_i v_j)`. -/
theorem cauchy_det {F : Type*} [Field F] :
    ∀ (m : ℕ) (u v : Fin m → F), (∀ i j : Fin m, 1 - u i * v j ≠ 0) →
      (Matrix.of fun i j : Fin m => (1 - u i * v j)⁻¹).det =
        (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, ((u j - u i) * (v j - v i))) /
          (∏ i : Fin m, ∏ j : Fin m, (1 - u i * v j))
  | 0, _, _, _ => by simp
  | m + 1, u, v, hne => by
    let M : Matrix (Fin (m + 1)) (Fin (m + 1)) F :=
      Matrix.of fun i j => (1 - u i * v j)⁻¹
    change M.det = _
    let e := finOneAddEquiv m
    have hdet_eq : M.det = (M.submatrix e e).det :=
      (Matrix.det_submatrix_equiv_self e M).symm
    let a00 : F := (1 - u 0 * v 0)⁻¹
    let A : Matrix (Fin 1) (Fin 1) F := Matrix.of fun _ _ => a00
    let A_inv : Matrix (Fin 1) (Fin 1) F := Matrix.of fun _ _ => 1 - u 0 * v 0
    have hinv_A : A_inv * A = 1 := by
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_one]
      fin_cases i; fin_cases j
      dsimp [A, A_inv, a00]
      exact mul_inv_cancel₀ (hne 0 0)
    have hA_inv : A * A_inv = 1 := by
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_one]
      fin_cases i; fin_cases j
      dsimp [A, A_inv, a00]
      exact inv_mul_cancel₀ (hne 0 0)
    have : Invertible A := ⟨A_inv, hinv_A, hA_inv⟩
    let B : Matrix (Fin 1) (Fin m) F := Matrix.of fun _ l => (1 - u 0 * v l.succ)⁻¹
    let C : Matrix (Fin m) (Fin 1) F := Matrix.of fun k _ => (1 - u k.succ * v 0)⁻¹
    let D : Matrix (Fin m) (Fin m) F := Matrix.of fun k l => (1 - u k.succ * v l.succ)⁻¹
    have hblock : M.submatrix e e = Matrix.fromBlocks A B C D := by
      ext (i | k) (j | l)
      · fin_cases i; fin_cases j; simp [M, A, a00, e]
      · fin_cases i; simp [M, B, e]
      · fin_cases j; simp [M, C, e]
      · simp [M, D, e]
    let r : Fin m → F := fun k => (u k.succ - u 0) / (1 - u k.succ * v 0)
    let s : Fin m → F := fun l => (v l.succ - v 0) / (1 - u 0 * v l.succ)
    have hschur : D - C * ⅟A * B = Matrix.diagonal r * D * Matrix.diagonal s := by
      have hinv_eq : ⅟A = A_inv := invOf_eq_right_inv hA_inv
      rw [hinv_eq]
      ext k l
      rw [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one, Matrix.mul_apply,
        Fin.sum_univ_one, diagonal_mul_mul_diagonal_apply]
      dsimp [D, C, B, A_inv, r, s]
      have h1 := hne k.succ l.succ
      have h2 := hne k.succ 0
      have h3 := hne 0 l.succ
      simp only [inv_eq_one_div]
      rw [div_mul_eq_mul_div (1 : F) (1 - u k.succ * v 0) (1 - u 0 * v 0)]
      simp only [div_mul_div_comm]
      rw [div_sub_div _ _ h1 (mul_ne_zero h2 h3),
        div_eq_div_iff (mul_ne_zero h1 (mul_ne_zero h2 h3)) (mul_ne_zero (mul_ne_zero h2 h1) h3)]
      ring
    rw [hdet_eq, hblock, Matrix.det_fromBlocks₁₁, hschur,
      Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
    have hAdet : A.det = (1 - u 0 * v 0)⁻¹ := by simp [A, a00]
    have hDdet : D.det =
        (∏ k : Fin m, ∏ l ∈ Finset.Ioi k,
          ((u l.succ - u k.succ) * (v l.succ - v k.succ))) /
        (∏ k : Fin m, ∏ l : Fin m, (1 - u k.succ * v l.succ)) :=
      cauchy_det m (u ∘ Fin.succ) (v ∘ Fin.succ) (fun k l => hne k.succ l.succ)
    rw [hAdet, hDdet]
    have hr_prod : (∏ k : Fin m, r k) =
        (∏ k : Fin m, (u k.succ - u 0)) / (∏ k : Fin m, (1 - u k.succ * v 0)) := by
      dsimp [r]; rw [Finset.prod_div_distrib]
    have hs_prod : (∏ l : Fin m, s l) =
        (∏ l : Fin m, (v l.succ - v 0)) / (∏ l : Fin m, (1 - u 0 * v l.succ)) := by
      dsimp [s]; rw [Finset.prod_div_distrib]
    rw [hr_prod, hs_prod]
    have hnum_split :
        (∏ i : Fin (m + 1), ∏ j ∈ Finset.Ioi i, ((u j - u i) * (v j - v i))) =
          (∏ k : Fin m, (u k.succ - u 0)) * (∏ l : Fin m, (v l.succ - v 0)) *
            (∏ k : Fin m, ∏ l ∈ Finset.Ioi k, ((u l.succ - u k.succ) * (v l.succ - v k.succ))) := by
      rw [Fin.prod_univ_succ]
      have h0 : (∏ j ∈ Finset.Ioi (0 : Fin (m + 1)), ((u j - u 0) * (v j - v 0))) =
          (∏ k : Fin m, (u k.succ - u 0)) * (∏ l : Fin m, (v l.succ - v 0)) := by
        rw [Fin.Ioi_zero_eq_map, Finset.prod_map, Finset.prod_mul_distrib]; rfl
      rw [h0]
      congr 1
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [Fin.prod_Ioi_succ]
    have hden_split :
        (∏ i : Fin (m + 1), ∏ j : Fin (m + 1), (1 - u i * v j)) =
          (1 - u 0 * v 0) * (∏ l : Fin m, (1 - u 0 * v l.succ)) *
            (∏ k : Fin m, (1 - u k.succ * v 0)) *
            (∏ k : Fin m, ∏ l : Fin m, (1 - u k.succ * v l.succ)) := by
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      have hrest : (∏ k : Fin m, ∏ j : Fin (m + 1), (1 - u k.succ * v j)) =
          (∏ k : Fin m, (1 - u k.succ * v 0)) *
            (∏ k : Fin m, ∏ l : Fin m, (1 - u k.succ * v l.succ)) := by
        conv_lhs => arg 2; ext k; rw [Fin.prod_univ_succ]
        rw [Finset.prod_mul_distrib]
      rw [hrest]; ring
    have hd00 := hne 0 0
    have hd_r : (∏ k : Fin m, (1 - u k.succ * v 0)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ => hne k.succ 0
    have hd_s : (∏ l : Fin m, (1 - u 0 * v l.succ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun l _ => hne 0 l.succ
    have hd_D : (∏ k : Fin m, ∏ l : Fin m, (1 - u k.succ * v l.succ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ => Finset.prod_ne_zero_iff.mpr fun l _ => hne k.succ l.succ
    rw [hnum_split, hden_split]
    field_simp [hd00, hd_r, hd_s, hd_D]

/-- **Augmented Symmetric Cauchy Determinant** (`t_0 = 1`):
`det [(t_i + t_j) / (1 + t_i t_j)] = (-1)^{m(m+1)/2} (∏_{0 ≤ i < j ≤ m} (t_j - t_i)²) / ∏_{1 ≤ i, j ≤ m} (1 + t_i t_j)`. -/
theorem augmented_symm_cauchy_det {F : Type*} [Field F] {m : ℕ}
    (t : Fin (m + 1) → F) (ht0 : t 0 = 1) (hne : ∀ i j : Fin (m + 1), 1 + t i * t j ≠ 0) :
    (Matrix.of fun i j : Fin (m + 1) => (t i + t j) / (1 + t i * t j)).det =
      (-1 : F) ^ (m * (m + 1) / 2) *
        (∏ i : Fin (m + 1), ∏ j ∈ Finset.Ioi i, (t j - t i) ^ 2) /
        (∏ k : Fin m, ∏ l : Fin m, (1 + t k.succ * t l.succ)) := by
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) F :=
    Matrix.of fun i j => (t i + t j) / (1 + t i * t j)
  change M.det = _
  let e := finOneAddEquiv m
  have hdet_eq : M.det = (M.submatrix e e).det :=
    (Matrix.det_submatrix_equiv_self e M).symm
  let B : Matrix (Fin 1) (Fin m) F := Matrix.of fun _ _ => 1
  let C : Matrix (Fin m) (Fin 1) F := Matrix.of fun _ _ => 1
  let D : Matrix (Fin m) (Fin m) F :=
    Matrix.of fun k l => (t k.succ + t l.succ) / (1 + t k.succ * t l.succ)
  have hblock : M.submatrix e e = Matrix.fromBlocks 1 B C D := by
    ext (i | k) (j | l)
    · fin_cases i; fin_cases j
      simp only [M, e, Matrix.submatrix_apply, finOneAddEquiv_inl, Matrix.fromBlocks_apply₁₁,
        Matrix.of_apply, Matrix.one_apply_eq]
      have h00 : 1 + t 0 * t 0 ≠ 0 := hne 0 0
      rw [ht0, mul_one] at h00 ⊢
      exact div_self h00
    · fin_cases i
      simp only [M, B, e, Matrix.submatrix_apply, finOneAddEquiv_inl, finOneAddEquiv_inr,
        Matrix.fromBlocks_apply₁₂, Matrix.of_apply]
      have h1 : 1 + t 0 * t l.succ ≠ 0 := hne 0 l.succ
      rw [ht0, one_mul] at h1 ⊢
      exact div_self h1
    · fin_cases j
      simp only [M, C, e, Matrix.submatrix_apply, finOneAddEquiv_inl, finOneAddEquiv_inr,
        Matrix.fromBlocks_apply₂₁, Matrix.of_apply]
      have h1 : 1 + t k.succ * t 0 ≠ 0 := hne k.succ 0
      rw [ht0, mul_one] at h1 ⊢
      rw [add_comm (t k.succ) 1]
      exact div_self h1
    · simp [M, D, e]
  let r : Fin m → F := fun k => -(t k.succ - 1)
  let s : Fin m → F := fun l => t l.succ - 1
  let C_mat : Matrix (Fin m) (Fin m) F :=
    Matrix.of fun k l => (1 - t k.succ * (-t l.succ))⁻¹
  have hschur : D - C * B = Matrix.diagonal r * C_mat * Matrix.diagonal s := by
    ext k l
    have hRHS : (Matrix.diagonal r * C_mat * Matrix.diagonal s) k l =
        r k * C_mat k l * s l :=
      diagonal_mul_mul_diagonal_apply r C_mat s k l
    rw [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one, hRHS]
    dsimp [D, C, B, r, s, C_mat]
    simp only [mul_neg, sub_neg_eq_add]
    have hkl := hne k.succ l.succ
    field_simp [hkl]
    ring
  rw [hdet_eq, hblock, Matrix.det_fromBlocks_one₁₁, hschur,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  have hC_det := cauchy_det m (fun k => t k.succ) (fun l => -t l.succ)
    (fun k l => by simpa [mul_neg, sub_neg_eq_add] using hne k.succ l.succ)
  dsimp only [C_mat]
  rw [hC_det]
  have hr_prod : (∏ k : Fin m, r k) = (-1 : F) ^ m * ∏ k : Fin m, (t k.succ - 1) := by
    dsimp [r]
    conv_lhs => arg 2; ext k; rw [show -(t k.succ - 1) = (-1 : F) * (t k.succ - 1) by ring]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hc_num :
      (∏ k : Fin m, ∏ l ∈ Finset.Ioi k, ((t l.succ - t k.succ) * (-t l.succ - -t k.succ))) =
        (-1 : F) ^ (m * (m - 1) / 2) *
          ∏ k : Fin m, ∏ l ∈ Finset.Ioi k, (t l.succ - t k.succ) ^ 2 := by
    have hcard_pairs : (∑ k : Fin m, (Finset.Ioi k).card) = m * (m - 1) / 2 := by
      clear * -
      induction m with
      | zero => simp
      | succ m' ih =>
        rw [Fin.sum_univ_succ]
        have h0 : (Finset.Ioi (0 : Fin (m' + 1))).card = m' := by
          rw [Fin.Ioi_zero_eq_map, Finset.card_map, Finset.card_univ, Fintype.card_fin]
        have hrest : (∑ k : Fin m', (Finset.Ioi k.succ).card) =
            ∑ k : Fin m', (Finset.Ioi k).card := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have : (Finset.Ioi k.succ).card = ((Finset.Ioi k).map ⟨Fin.succ, Fin.succ_injective _⟩).card := by
            congr 1; ext x
            simp only [Finset.mem_Ioi, Finset.mem_map]
            constructor
            · intro hx
              have hx0 : x ≠ 0 := fun h => by subst h; exact Nat.not_lt_zero _ hx
              exact ⟨x.pred hx0, Fin.succ_lt_succ_iff.mp (by rwa [Fin.succ_pred]), Fin.succ_pred x hx0⟩
            · rintro ⟨y, hy, rfl⟩; exact Fin.succ_lt_succ_iff.mpr hy
          rw [this, Finset.card_map]
        rw [h0, hrest, ih]
        cases m' with
        | zero => simp
        | succ m'' =>
          have h2 : 2 ∣ (m'' + 1) * m'' := by
            rcases Nat.even_or_odd m'' with ⟨q, rfl⟩ | ⟨q, rfl⟩
            · exact ⟨q * (2 * q + 1), by ring⟩
            · exact ⟨(q + 1) * (2 * q + 1), by ring⟩
          rcases h2 with ⟨q, hq⟩
          have hq' : (m'' + 2) * (m'' + 1) = 2 * (m'' + 1 + q) := by linarith
          simp only [Nat.add_sub_cancel]
          rw [hq, hq', Nat.mul_div_right _ (by decide : 0 < 2),
            Nat.mul_div_right _ (by decide : 0 < 2)]
    rw [← hcard_pairs, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    conv_lhs => arg 2; ext l; rw [show (t l.succ - t k.succ) * (-t l.succ - -t k.succ) =
      (-1 : F) * (t l.succ - t k.succ) ^ 2 by ring]
    rw [Finset.prod_mul_distrib, Finset.prod_const]
  have hc_den :
      (∏ k : Fin m, ∏ l : Fin m, (1 - t k.succ * -t l.succ)) =
        ∏ k : Fin m, ∏ l : Fin m, (1 + t k.succ * t l.succ) := by
    refine Finset.prod_congr rfl fun k _ => Finset.prod_congr rfl fun l _ => by ring
  have hnum_full :
      (∏ i : Fin (m + 1), ∏ j ∈ Finset.Ioi i, (t j - t i) ^ 2) =
        (∏ k : Fin m, (t k.succ - 1)) ^ 2 *
          (∏ k : Fin m, ∏ l ∈ Finset.Ioi k, (t l.succ - t k.succ) ^ 2) := by
    rw [Fin.prod_univ_succ, ht0]
    congr 1
    · rw [Fin.Ioi_zero_eq_map, Finset.prod_map, Finset.prod_pow]; rfl
    · refine Finset.prod_congr rfl fun k _ => ?_
      rw [Fin.prod_Ioi_succ]
  have hexp : m + m * (m - 1) / 2 = m * (m + 1) / 2 := by
    cases m with
    | zero => simp
    | succ m' =>
      have h2 : 2 ∣ (m' + 1) * m' := by
        rcases Nat.even_or_odd m' with ⟨q, rfl⟩ | ⟨q, rfl⟩
        · exact ⟨q * (2 * q + 1), by ring⟩
        · exact ⟨(q + 1) * (2 * q + 1), by ring⟩
      rcases h2 with ⟨q, hq⟩
      have hq' : (m' + 1) * (m' + 2) = 2 * (m' + 1 + q) := by linarith
      simp only [Nat.add_sub_cancel]
      rw [hq, hq', Nat.mul_div_right _ (by decide : 0 < 2),
        Nat.mul_div_right _ (by decide : 0 < 2)]
  rw [hr_prod, hc_num, hc_den, hnum_full, ← hexp, pow_add]
  dsimp [s]
  ring

/-- **Vsemirnov's Two-Point Skew-Symmetric Cauchy Determinant** in even dimension `2m`:
`det [(t_j - t_i) / (1 - t_i t_j)] = ∏_{0 ≤ i < j < 2m} ((t_j - t_i) / (1 - t_i t_j))²`. -/
theorem skew_cauchy_det {F : Type*} [Field F] :
    ∀ (m : ℕ) (t : Fin (2 * m) → F),
      Function.Injective t →
      (∀ i j : Fin (2 * m), i ≠ j → 1 - t i * t j ≠ 0) →
      (Matrix.of fun i j : Fin (2 * m) =>
        if i = j then 0 else (t j - t i) / (1 - t i * t j)).det =
      ∏ i : Fin (2 * m), ∏ j ∈ Finset.Ioi i, ((t j - t i) / (1 - t i * t j)) ^ 2
  | 0, _, _, _ => by simp
  | m + 1, t, ht_inj, hne => by
    let M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) F :=
      Matrix.of fun i j => if i = j then 0 else (t j - t i) / (1 - t i * t j)
    change M.det = _
    let e := finTwoAddEquiv m
    have hdet_eq : M.det = (M.submatrix e e).det :=
      (Matrix.det_submatrix_equiv_self e M).symm
    let i0 : Fin (2 * (m + 1)) := ⟨0, by omega⟩
    let i1 : Fin (2 * (m + 1)) := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := by simp [i0, i1]
    let t' : Fin (2 * m) → F := fun k => t ⟨k.val + 2, by omega⟩
    have ht'_inj : Function.Injective t' := fun k l h => by
      have hk := ht_inj h
      exact Fin.ext (by have := congrArg Fin.val hk; simp at this; omega)
    have hne' : ∀ k l : Fin (2 * m), k ≠ l → 1 - t' k * t' l ≠ 0 := fun k l hkl =>
      hne ⟨k.val + 2, by omega⟩ ⟨l.val + 2, by omega⟩ fun h =>
        hkl (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
    have hne0_k : ∀ k : Fin (2 * m), 1 - t i0 * t' k ≠ 0 := fun k =>
      hne i0 ⟨k.val + 2, by omega⟩ fun h => by
        have := congrArg Fin.val h; simp [i0] at this
    have hne1_k : ∀ k : Fin (2 * m), 1 - t i1 * t' k ≠ 0 := fun k =>
      hne i1 ⟨k.val + 2, by omega⟩ fun h => by
        have := congrArg Fin.val h; simp [i1] at this
    let α : F := (t i1 - t i0) / (1 - t i0 * t i1)
    have hα_ne : α ≠ 0 :=
      div_ne_zero (sub_ne_zero.mpr fun h => hi01 (ht_inj h.symm)) (hne i0 i1 hi01)
    let A : Matrix (Fin 2) (Fin 2) F :=
      Matrix.of fun u v => M (e (Sum.inl u)) (e (Sum.inl v))
    let B : Matrix (Fin 2) (Fin (2 * m)) F :=
      Matrix.of fun u l => M (e (Sum.inl u)) (e (Sum.inr l))
    let C : Matrix (Fin (2 * m)) (Fin 2) F :=
      Matrix.of fun k v => M (e (Sum.inr k)) (e (Sum.inl v))
    let D : Matrix (Fin (2 * m)) (Fin (2 * m)) F :=
      Matrix.of fun k l => if k = l then 0 else (t' l - t' k) / (1 - t' k * t' l)
    have hblock : M.submatrix e e = Matrix.fromBlocks A B C D := by
      ext (u | k) (v | l)
      · rfl
      · rfl
      · rfl
      · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, M, D, e,
          finTwoAddEquiv_inr, Matrix.of_apply, t']
        by_cases hkl : k = l
        · subst hkl; simp
        · have hne_kl : (⟨k.val + 2, by omega⟩ : Fin (2 * (m + 1))) ≠ ⟨l.val + 2, by omega⟩ :=
            fun h => hkl (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          simp [hkl, hne_kl]
    have hA00 : A 0 0 = 0 := by simp [A, M, e]
    have hA01 : A 0 1 = α := by simp [A, M, e, i0, i1, α]
    have hA10 : A 1 0 = -α := by
      have h10_ne : i1 ≠ i0 := hi01.symm
      change M (e (Sum.inl 1)) (e (Sum.inl 0)) = -α
      rw [finTwoAddEquiv_inl_one, finTwoAddEquiv_inl_zero]
      change M i1 i0 = -α
      simp only [M, Matrix.of_apply, h10_ne, ↓reduceIte]
      dsimp only [α]
      rw [mul_comm (t i1) (t i0), ← neg_div, neg_sub]
    have hA11 : A 1 1 = 0 := by simp [A, M, e]
    let A_inv : Matrix (Fin 2) (Fin 2) F :=
      Matrix.of fun u v =>
        if u = 0 ∧ v = 1 then -α⁻¹ else if u = 1 ∧ v = 0 then α⁻¹ else 0
    have hinv_A : A_inv * A = 1 := by
      ext u v
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases u <;> fin_cases v <;>
        simp [A_inv, hA00, hA01, hA10, hA11, inv_mul_cancel₀ hα_ne]
    have hA_inv : A * A_inv = 1 := by
      ext u v
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases u <;> fin_cases v <;>
        simp [A_inv, hA00, hA01, hA10, hA11, mul_inv_cancel₀ hα_ne]
    have : Invertible A := ⟨A_inv, hinv_A, hA_inv⟩
    have hAdet : A.det = α ^ 2 := by
      rw [Matrix.det_fin_two, hA00, hA01, hA10, hA11]; ring
    let γ : Fin (2 * m) → F := fun k =>
      ((t' k - t i0) / (1 - t i0 * t' k)) * ((t' k - t i1) / (1 - t i1 * t' k))
    have hschur : D - C * ⅟A * B = Matrix.diagonal γ * D * Matrix.diagonal γ := by
      have hinv_eq : ⅟A = A_inv := invOf_eq_right_inv hA_inv
      rw [hinv_eq]
      ext k l
      have hCAB : (C * A_inv * B) k l =
          C k 0 * (-α⁻¹) * B 1 l + C k 1 * α⁻¹ * B 0 l := by
        simp only [Matrix.mul_apply, Fin.sum_univ_two, A_inv, Matrix.of_apply]
        norm_num
        ring
      have hDiag : (Matrix.diagonal γ * D * Matrix.diagonal γ) k l =
          γ k * D k l * γ l :=
        diagonal_mul_mul_diagonal_apply γ D γ k l
      rw [Matrix.sub_apply, hCAB, hDiag]
      have hCk0 : C k 0 = (t i0 - t' k) / (1 - t' k * t i0) := by
        have hne_k0 : (⟨k.val + 2, by omega⟩ : Fin (2 * (m + 1))) ≠ i0 := fun h => by
          have := congrArg Fin.val h; simp [i0] at this
        change M (e (Sum.inr k)) (e (Sum.inl 0)) = _
        rw [finTwoAddEquiv_inr, finTwoAddEquiv_inl_zero]
        change M ⟨k.val + 2, by omega⟩ i0 = _
        simp only [M, Matrix.of_apply, hne_k0, ↓reduceIte]; rfl
      have hCk1 : C k 1 = (t i1 - t' k) / (1 - t' k * t i1) := by
        have hne_k1 : (⟨k.val + 2, by omega⟩ : Fin (2 * (m + 1))) ≠ i1 := fun h => by
          have := congrArg Fin.val h; simp [i1] at this
        change M (e (Sum.inr k)) (e (Sum.inl 1)) = _
        rw [finTwoAddEquiv_inr, finTwoAddEquiv_inl_one]
        change M ⟨k.val + 2, by omega⟩ i1 = _
        simp only [M, Matrix.of_apply, hne_k1, ↓reduceIte]; rfl
      have hB0l : B 0 l = (t' l - t i0) / (1 - t i0 * t' l) := by
        have hne_0l : i0 ≠ (⟨l.val + 2, by omega⟩ : Fin (2 * (m + 1))) := fun h => by
          have := congrArg Fin.val h; simp [i0] at this
        change M (e (Sum.inl 0)) (e (Sum.inr l)) = _
        rw [finTwoAddEquiv_inl_zero, finTwoAddEquiv_inr]
        change M i0 ⟨l.val + 2, by omega⟩ = _
        simp only [M, Matrix.of_apply, hne_0l, ↓reduceIte]; rfl
      have hB1l : B 1 l = (t' l - t i1) / (1 - t i1 * t' l) := by
        have hne_1l : i1 ≠ (⟨l.val + 2, by omega⟩ : Fin (2 * (m + 1))) := fun h => by
          have := congrArg Fin.val h; simp [i1] at this
        change M (e (Sum.inl 1)) (e (Sum.inr l)) = _
        rw [finTwoAddEquiv_inl_one, finTwoAddEquiv_inr]
        change M i1 ⟨l.val + 2, by omega⟩ = _
        simp only [M, Matrix.of_apply, hne_1l, ↓reduceIte]; rfl
      rw [hCk0, hCk1, hB0l, hB1l]
      by_cases hkl : k = l
      · subst hkl
        simp only [D, Matrix.of_apply, ↓reduceIte, mul_zero, zero_mul,
          div_eq_mul_inv, mul_comm (t' k) (t i0), mul_comm (t' k) (t i1)]
        ring
      · simp only [D, Matrix.of_apply, hkl, ↓reduceIte]
        have hd0k := hne0_k k
        have hd1k := hne1_k k
        have hd0l := hne0_k l
        have hd1l := hne1_k l
        have hd01 := hne i0 i1 hi01
        have ht10 : t i1 - t i0 ≠ 0 := sub_ne_zero.mpr fun h => hi01 (ht_inj h.symm)
        have hdkl := hne' k l hkl
        dsimp [α, γ]
        simp only [inv_div, mul_comm (t' k) (t i0), mul_comm (t' k) (t i1), ← neg_div]
        simp only [div_mul_div_comm]
        have hden1 : ((1 - t i0 * t' k) * (t i1 - t i0) * (1 - t i1 * t' l)) ≠ 0 :=
          mul_ne_zero (mul_ne_zero hd0k ht10) hd1l
        have hden2 : ((1 - t i1 * t' k) * (t i1 - t i0) * (1 - t i0 * t' l)) ≠ 0 :=
          mul_ne_zero (mul_ne_zero hd1k ht10) hd0l
        have hdenR : (((1 - t i0 * t' k) * (1 - t i1 * t' k)) * (1 - t' k * t' l) *
            ((1 - t i0 * t' l) * (1 - t i1 * t' l))) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero hd0k hd1k) hdkl) (mul_ne_zero hd0l hd1l)
        rw [div_add_div _ _ hden1 hden2,
          div_sub_div _ _ hdkl (mul_ne_zero hden1 hden2),
          div_eq_div_iff (mul_ne_zero hdkl (mul_ne_zero hden1 hden2)) hdenR]
        ring
    rw [hdet_eq, hblock, Matrix.det_fromBlocks₁₁,
      hAdet, hschur, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
      skew_cauchy_det m t' ht'_inj hne']
    -- Reassemble the product over `0 ≤ i < j < 2 * (m + 1)` by peeling off `i = 0` and `i = 1`
    let ec : Fin (2 * m + 2) ≃ Fin (2 * (m + 1)) := finCongr (by omega)
    let f : F → F → F := fun a b => ((b - a) / (1 - a * b)) ^ 2
    change α ^ 2 *
        ((∏ k : Fin (2 * m), γ k) *
          (∏ k : Fin (2 * m), ∏ l ∈ Finset.Ioi k, f (t' k) (t' l)) *
          (∏ k : Fin (2 * m), γ k)) =
      ∏ i : Fin (2 * (m + 1)), ∏ j ∈ Finset.Ioi i, f (t i) (t j)
    have hreidx :
        (∏ i : Fin (2 * (m + 1)), ∏ j ∈ Finset.Ioi i, f (t i) (t j)) =
          ∏ i : Fin (2 * m + 2), ∏ j ∈ Finset.Ioi i, f (t (ec i)) (t (ec j)) := by
      rw [← Equiv.prod_comp ec]
      refine Finset.prod_congr rfl fun i _ => ?_
      refine Finset.prod_bij (fun j (_ : j ∈ Finset.Ioi (ec i)) => ec.symm j)
        ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_Ioi, Fin.lt_def] at hj ⊢
        simp only [ec, finCongr_apply, finCongr_symm, Fin.val_cast] at hj ⊢
        exact hj
      · intro j₁ _ j₂ _ h; exact ec.symm.injective h
      · intro j' hj'
        rw [Finset.mem_Ioi, Fin.lt_def] at hj'
        refine ⟨ec j', Finset.mem_Ioi.mpr (Fin.lt_def.mpr ?_), ec.symm_apply_apply j'⟩
        simp only [ec, finCongr_apply, Fin.val_cast]
        exact hj'
      · intro j _; rw [ec.apply_symm_apply]
    rw [hreidx, Fin.prod_univ_succ]
    have hrow0 :
        (∏ j ∈ Finset.Ioi (0 : Fin (2 * m + 2)), f (t (ec 0)) (t (ec j))) =
          α ^ 2 * ∏ k : Fin (2 * m), ((t' k - t i0) / (1 - t i0 * t' k)) ^ 2 := by
      rw [Fin.Ioi_zero_eq_map, Finset.prod_map, Fin.prod_univ_succ]
      congr 1
    have hrest_rows :
        (∏ x : Fin (2 * m + 1), ∏ j ∈ Finset.Ioi x.succ, f (t (ec x.succ)) (t (ec j))) =
          (∏ k : Fin (2 * m), ((t' k - t i1) / (1 - t i1 * t' k)) ^ 2) *
            (∏ k : Fin (2 * m), ∏ l ∈ Finset.Ioi k, f (t' k) (t' l)) := by
      have h1 : ∀ x : Fin (2 * m + 1),
          (∏ j ∈ Finset.Ioi x.succ, f (t (ec x.succ)) (t (ec j))) =
            ∏ y ∈ Finset.Ioi x, f (t (ec x.succ)) (t (ec y.succ)) := fun x => by
        rw [Fin.prod_Ioi_succ]
      simp_rw [h1]
      rw [Fin.prod_univ_succ]
      congr 1
      · rw [Fin.Ioi_zero_eq_map, Finset.prod_map]; rfl
      · refine Finset.prod_congr rfl fun k _ => ?_
        rw [Fin.prod_Ioi_succ]; rfl
    rw [hrow0, hrest_rows]
    have hγ_sq :
        (∏ k : Fin (2 * m), γ k) * (∏ k : Fin (2 * m), γ k) =
          (∏ k : Fin (2 * m), ((t' k - t i0) / (1 - t i0 * t' k)) ^ 2) *
            (∏ k : Fin (2 * m), ((t' k - t i1) / (1 - t i1 * t' k)) ^ 2) := by
      rw [← sq, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => by dsimp [γ]; ring
    calc
      α ^ 2 *
          ((∏ k : Fin (2 * m), γ k) *
            (∏ k : Fin (2 * m), ∏ l ∈ Finset.Ioi k, f (t' k) (t' l)) *
            (∏ k : Fin (2 * m), γ k))
          = α ^ 2 * ((∏ k : Fin (2 * m), γ k) * (∏ k : Fin (2 * m), γ k)) *
              (∏ k : Fin (2 * m), ∏ l ∈ Finset.Ioi k, f (t' k) (t' l)) := by ring
      _ = _ := by rw [hγ_sq]; ring

end CauchyAndSkewCauchyDeterminants

/-! ## Section 3: Unconditional Proof of Maxim Vsemirnov's 2012 & 2013 `det E_p` Theorems -/

section VsemirnovDetEp

/-- For any symmetric `m × m` array `f i j = f j i`, the full `m × m` product equals the diagonal
product times the square of the strict upper-triangular product. -/
private lemma diag_mul_upper_sq_eq_full_prod {E : Type*} [CommRing E] :
    ∀ (m : ℕ) (f : Fin m → Fin m → E), (∀ i j, f i j = f j i) →
      (∏ i : Fin m, f i i) * (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (f i j) ^ 2) =
        ∏ i : Fin m, ∏ j : Fin m, f i j
  | 0, _, _ => by simp
  | m + 1, f, hsymm => by
    have ih := diag_mul_upper_sq_eq_full_prod m (fun k l => f k.succ l.succ)
      (fun k l => hsymm k.succ l.succ)
    have hdiag : (∏ i : Fin (m + 1), f i i) = f 0 0 * ∏ k : Fin m, f k.succ k.succ :=
      Fin.prod_univ_succ _
    have hupper :
        (∏ i : Fin (m + 1), ∏ j ∈ Finset.Ioi i, (f i j) ^ 2) =
          (∏ k : Fin m, (f 0 k.succ) ^ 2) *
            (∏ k : Fin m, ∏ l ∈ Finset.Ioi k, (f k.succ l.succ) ^ 2) := by
      rw [Fin.prod_univ_succ]
      congr 1
      · rw [Fin.Ioi_zero_eq_map, Finset.prod_map]; rfl
      · refine Finset.prod_congr rfl fun k _ => ?_
        rw [Fin.prod_Ioi_succ]
    have hfull :
        (∏ i : Fin (m + 1), ∏ j : Fin (m + 1), f i j) =
          f 0 0 * (∏ k : Fin m, (f 0 k.succ) ^ 2) *
            (∏ k : Fin m, ∏ l : Fin m, f k.succ l.succ) := by
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      have hrest :
          (∏ k : Fin m, ∏ j : Fin (m + 1), f k.succ j) =
            (∏ k : Fin m, f 0 k.succ) * (∏ k : Fin m, ∏ l : Fin m, f k.succ l.succ) := by
        conv_lhs => arg 2; ext k; rw [Fin.prod_univ_succ, hsymm k.succ 0]
        rw [Finset.prod_mul_distrib]
      rw [hrest]
      have hsq : (∏ k : Fin m, f 0 k.succ) * (∏ k : Fin m, f 0 k.succ) =
          ∏ k : Fin m, (f 0 k.succ) ^ 2 := by
        rw [← sq, ← Finset.prod_pow]
      calc
        f 0 0 * (∏ l : Fin m, f 0 l.succ) *
            ((∏ k : Fin m, f 0 k.succ) * (∏ k : Fin m, ∏ l : Fin m, f k.succ l.succ))
            = f 0 0 * ((∏ k : Fin m, f 0 k.succ) * (∏ k : Fin m, f 0 k.succ)) *
                (∏ k : Fin m, ∏ l : Fin m, f k.succ l.succ) := by ring
        _ = _ := by rw [hsq]
    rw [hdiag, hupper, hfull, ← ih]
    ring

/-- Universal evaluation of `((GDVInvMat p n ζ).det) ^ 2`:
equals `Δ² * ((VMat p n ζ).det)² = Δ² * ∏_{0 ≤ i < j ≤ n} (a_j - a_i)² (a_j + a_i)²`. -/
lemma GDVInvMat_det_sq {E : Type*} [Field E] [CharZero E]
    {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (hn : 1 ≤ n)
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    ((GDVInvMat p n ζ).det) ^ 2 =
      (DeltaVal p n ζ) ^ 2 *
        ((∏ i : Fin (n + 1), ∏ j ∈ Finset.Ioi i, (aiNode p n ζ j - aiNode p n ζ i) ^ 2) *
          (∏ i : Fin (n + 1), ∏ j ∈ Finset.Ioi i, (aiNode p n ζ j + aiNode p n ζ i) ^ 2)) := by
  have hGDV := GDVInvMat_eq hpn hn hζ
  have hG_det : (GMat p n ζ).det = DeltaVal p n ζ := by
    unfold GMat DeltaVal; rw [Matrix.det_diagonal]
  have hV_mul : (VInvMat p n ζ).det * (VMat p n ζ).det = 1 := by
    rw [← Matrix.det_mul, VInvMat_mul_VMat hpn hn hζ, Matrix.det_one]
  have hV_ne0 : (VMat p n ζ).det ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hV_mul; exact zero_ne_one hV_mul
  have hV_eq_vand : VMat p n ζ = Matrix.vandermonde (yiNode p n ζ) := by ext i j; rfl
  have hV_sq_DInv : ((VMat p n ζ).det) ^ 2 =
      (-1 : E) ^ ((n + 1) * n / 2) * (DInvMat p n ζ).det := by
    rw [hV_eq_vand, Matrix.det_vandermonde,
      vandermonde_sq_eq_ordered_pairs (n + 1) (yiNode p n ζ)]
    simp only [Nat.add_sub_cancel]
    congr 1
    unfold DInvMat
    rw [Matrix.det_diagonal]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hgL := gLagrange_eval_yi p n ζ i i
    simp only [↓reduceIte] at hgL
    rw [← hgL]
    unfold gLagrange
    rw [Polynomial.eval_prod]
    exact Finset.prod_congr rfl fun j _ => by simp
  have hDInv_sq : ((DInvMat p n ζ).det) ^ 2 = ((VMat p n ζ).det) ^ 4 := by
    rw [show ((VMat p n ζ).det) ^ 4 = (((VMat p n ζ).det) ^ 2) ^ 2 by ring,
      hV_sq_DInv, mul_pow, ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow, one_mul]
  have hGDV_sq : ((GDVInvMat p n ζ).det) ^ 2 = (DeltaVal p n ζ) ^ 2 * ((VMat p n ζ).det) ^ 2 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hV_ne0)
    rw [hGDV, Matrix.det_mul, Matrix.det_mul, hG_det]
    calc
      (DeltaVal p n ζ * (DInvMat p n ζ).det * (VInvMat p n ζ).det) ^ 2 * (VMat p n ζ).det ^ 2
          = (DeltaVal p n ζ) ^ 2 * ((DInvMat p n ζ).det) ^ 2 *
              ((VInvMat p n ζ).det * (VMat p n ζ).det) ^ 2 := by ring
      _ = (DeltaVal p n ζ) ^ 2 * ((VMat p n ζ).det) ^ 2 * (VMat p n ζ).det ^ 2 := by
            rw [hV_mul, one_pow, mul_one, hDInv_sq]; ring
  rw [hGDV_sq, hV_eq_vand, Matrix.det_vandermonde, ← Finset.prod_pow]
  congr 1
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← aiNode_sq hpn ζ j, ← aiNode_sq hpn ζ i]
  ring

/-- Half-interval cyclotomic difference product `∏_{i=1}^n (1 - ζ^{i m})` for `m ≠ 0` in `ZMod p`,
derived from `kronecker_product_gaussTau` via `galoisAut`. -/
lemma prod_half_one_sub_zeta {p n : ℕ} [Fact p.Prime]
    (hpn : p = 2 * n + 1) (hn : 1 ≤ n) {m : ZMod p} (hm : m ≠ 0) :
    let ζ := cycloZeta p
    let S_half : ZMod p := ∑ k ∈ Finset.Icc 1 n, (k : ZMod p)
    ∏ i ∈ Finset.Icc 1 n, (1 - zetaMod p ζ ((i : ZMod p) * m)) =
      chiMod (CycloField p) p m * gaussTau p ζ *
        zetaMod p ζ ((2 : ZMod p)⁻¹ * m * S_half) := by
  have : CharZero (CycloField p) := inferInstance
  intro ζ S_half
  have hζ : IsPrimitiveRoot ζ p := cycloZeta_isPrimitiveRoot p
  have h2_ne : (2 : ZMod p) ≠ 0 := two_zmod_ne_zero_of_odd_prime hpn hn
  have h2_inv : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 :=
    ZMod.mul_inv_of_unit 2 (isUnit_iff_ne_zero.mpr h2_ne)
  let m' : ZMod p := (2 : ZMod p)⁻¹ * m
  have hm'_ne : m' ≠ 0 := mul_ne_zero (inv_ne_zero h2_ne) hm
  let u : (ZMod p)ˣ := Units.mk0 m' hm'_ne
  have hkron := congrArg (galoisAut p u) (kronecker_product_gaussTau hpn hn)
  have hkron_lhs :
      galoisAut p u (kroneckerProd p n ζ) =
        ∏ i ∈ Finset.Icc 1 n,
          (zetaMod p ζ (m' * (i : ZMod p)) - zetaMod p ζ (-(m' * (i : ZMod p)))) := by
    unfold kroneckerProd
    rw [map_prod]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Finset.mem_Icc] at hi
    have h1 : ζ ^ i = zetaMod p ζ (i : ZMod p) :=
      (zetaMod_nat_of_lt ζ (by omega : i < p)).symm
    have h2 : ζ ^ ((p - 1) * i) = zetaMod p ζ (-(i : ZMod p)) := by
      apply mul_right_cancel₀ (zetaMod_ne_zero hζ (i : ZMod p))
      rw [← h1, ← pow_add,
        show (p - 1) * i + i = p * i by
          have : (p - 1 + 1) * i = p * i := by rw [Nat.sub_add_cancel (by omega : 1 ≤ p)]
          linarith,
        pow_mul, hζ.pow_eq_one, one_pow, h1, ← zetaMod_add hζ, neg_add_cancel, zetaMod_zero]
    rw [h1, h2, map_sub, galoisAut_zetaMod, galoisAut_zetaMod]
    change zetaMod p ζ (m' * (i : ZMod p)) - zetaMod p ζ (m' * -(i : ZMod p)) = _
    rw [mul_neg]
  have hkron_rhs :
      galoisAut p u ((-1 : CycloField p) ^ n * chiK (CycloField p) p 2 * gaussTau p ζ) =
        (-1 : CycloField p) ^ n * chiMod (CycloField p) p m * gaussTau p ζ := by
    rw [map_mul, map_mul, map_pow, map_neg, map_one, galoisAut_gaussTau]
    have hmap_c2 : galoisAut p u (chiK (CycloField p) p 2) = chiMod (CycloField p) p (2 : ZMod p) := by
      unfold chiMod chiK
      rw [ZMod.val_ofNat, Nat.mod_eq_of_lt (by omega : 2 < p)]
      simp
    rw [hmap_c2]
    change (-1 : CycloField p) ^ n * chiMod (CycloField p) p 2 *
        (chiMod (CycloField p) p m' * gaussTau p ζ) = _
    have h2m' : (2 : ZMod p) * m' = m := by
      dsimp [m']; rw [← mul_assoc, h2_inv, one_mul]
    rw [mul_assoc ((-1 : CycloField p) ^ n), ← mul_assoc (chiMod (CycloField p) p 2),
      ← chiMod_mul, h2m', ← mul_assoc]
  rw [hkron_lhs, hkron_rhs] at hkron
  have hfac : ∀ i ∈ Finset.Icc 1 n,
      1 - zetaMod p ζ ((i : ZMod p) * m) =
        (-1 : CycloField p) * zetaMod p ζ (m' * (i : ZMod p)) *
          (zetaMod p ζ (m' * (i : ZMod p)) - zetaMod p ζ (-(m' * (i : ZMod p)))) := by
    intro i _
    have hpos : zetaMod p ζ (m' * (i : ZMod p)) * zetaMod p ζ (m' * (i : ZMod p)) =
        zetaMod p ζ ((i : ZMod p) * m) := by
      rw [← zetaMod_add hζ]
      congr 1; dsimp [m']
      calc
        (2 : ZMod p)⁻¹ * m * (i : ZMod p) + (2 : ZMod p)⁻¹ * m * (i : ZMod p)
            = ((2 : ZMod p) * (2 : ZMod p)⁻¹) * ((i : ZMod p) * m) := by ring
        _ = (i : ZMod p) * m := by rw [h2_inv, one_mul]
    have hneg : zetaMod p ζ (m' * (i : ZMod p)) * zetaMod p ζ (-(m' * (i : ZMod p))) = 1 := by
      rw [← zetaMod_add hζ, add_neg_cancel, zetaMod_zero]
    calc
      1 - zetaMod p ζ ((i : ZMod p) * m)
          = zetaMod p ζ (m' * (i : ZMod p)) * zetaMod p ζ (-(m' * (i : ZMod p))) -
              zetaMod p ζ (m' * (i : ZMod p)) * zetaMod p ζ (m' * (i : ZMod p)) := by
            rw [hneg, hpos]
      _ = _ := by ring
  rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_const, Nat.card_Icc, show n + 1 - 1 = n by omega, hkron, ← zetaMod_sum hζ,
    ← Finset.mul_sum]
  have hε : (-1 : CycloField p) ^ n * (-1 : CycloField p) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  change (-1 : CycloField p) ^ n * zetaMod p ζ (m' * S_half) *
      ((-1 : CycloField p) ^ n * chiMod (CycloField p) p m * gaussTau p ζ) = _
  calc
    (-1 : CycloField p) ^ n * zetaMod p ζ (m' * S_half) *
        ((-1 : CycloField p) ^ n * chiMod (CycloField p) p m * gaussTau p ζ)
        = ((-1 : CycloField p) ^ n * (-1 : CycloField p) ^ n) *
            chiMod (CycloField p) p m * gaussTau p ζ * zetaMod p ζ (m' * S_half) := by ring
    _ = _ := by rw [hε, one_mul]

/-- Half-interval cyclotomic sum product `∏_{i=1}^n (1 + ζ^{i m})` for `m ≠ 0` in `ZMod p`. -/
lemma prod_half_one_add_zeta {p n : ℕ} [Fact p.Prime]
    (hpn : p = 2 * n + 1) (hn : 1 ≤ n) {m : ZMod p} (hm : m ≠ 0) :
    let ζ := cycloZeta p
    let S_half : ZMod p := ∑ k ∈ Finset.Icc 1 n, (k : ZMod p)
    ∏ i ∈ Finset.Icc 1 n, (1 + zetaMod p ζ ((i : ZMod p) * m)) =
      chiK (CycloField p) p 2 * zetaMod p ζ ((2 : ZMod p)⁻¹ * m * S_half) := by
  have : CharZero (CycloField p) := inferInstance
  intro ζ S_half
  have hζ : IsPrimitiveRoot ζ p := cycloZeta_isPrimitiveRoot p
  have h2_ne : (2 : ZMod p) ≠ 0 := two_zmod_ne_zero_of_odd_prime hpn hn
  have h2m_ne : (2 : ZMod p) * m ≠ 0 := mul_ne_zero h2_ne hm
  have hsub_m := prod_half_one_sub_zeta hpn hn hm
  have hsub_2m := prod_half_one_sub_zeta hpn hn h2m_ne
  dsimp only at hsub_m hsub_2m
  have hsub_ne : (∏ i ∈ Finset.Icc 1 n, (1 - zetaMod p ζ ((i : ZMod p) * m))) ≠ 0 := by
    dsimp only [ζ]
    rw [hsub_m]
    have hcm_ne : chiMod (CycloField p) p m ≠ 0 := by
      intro h0
      have hsq := chiMod_sq_one (E := CycloField p) hm
      rw [h0, mul_zero] at hsq; exact zero_ne_one hsq
    exact mul_ne_zero (mul_ne_zero hcm_ne (gaussTau_ne_zero hpn hζ)) (zetaMod_ne_zero hζ _)
  apply mul_right_cancel₀ hsub_ne
  rw [← Finset.prod_mul_distrib]
  have hmul : ∀ i ∈ Finset.Icc 1 n,
      (1 + zetaMod p ζ ((i : ZMod p) * m)) * (1 - zetaMod p ζ ((i : ZMod p) * m)) =
        1 - zetaMod p ζ ((i : ZMod p) * ((2 : ZMod p) * m)) := by
    intro i _
    have hsq : zetaMod p ζ ((i : ZMod p) * m) * zetaMod p ζ ((i : ZMod p) * m) =
        zetaMod p ζ ((i : ZMod p) * ((2 : ZMod p) * m)) := by
      rw [← zetaMod_add hζ]; congr 1; ring
    linear_combination -hsq
  rw [Finset.prod_congr rfl hmul]
  dsimp only [ζ, S_half]
  rw [hsub_2m, hsub_m]
  have hc2 : chiMod (CycloField p) p ((2 : ZMod p) * m) =
      chiK (CycloField p) p 2 * chiMod (CycloField p) p m := by
    rw [chiMod_mul]
    congr 1
    exact chiMod_natCast (E := CycloField p) (p := p) 2
  have hz : zetaMod p (cycloZeta p) ((2 : ZMod p)⁻¹ * m * ∑ k ∈ Finset.Icc 1 n, (k : ZMod p)) *
      zetaMod p (cycloZeta p) ((2 : ZMod p)⁻¹ * m * ∑ k ∈ Finset.Icc 1 n, (k : ZMod p)) =
      zetaMod p (cycloZeta p)
        ((2 : ZMod p)⁻¹ * ((2 : ZMod p) * m) * ∑ k ∈ Finset.Icc 1 n, (k : ZMod p)) := by
    rw [← zetaMod_add hζ]
    congr 1
    ring
  rw [hc2, ← hz]
  ring

private lemma prod_zeta_phase_over_units_erase_neg_one {p n : ℕ} [Fact p.Prime]
    (hpn : p = 2 * n + 1) (hn : 1 ≤ n) :
    let ζ := cycloZeta p
    let S_half : ZMod p := ∑ k ∈ Finset.Icc 1 n, (k : ZMod p)
    ∏ c ∈ (Finset.univ.erase (0 : ZMod p)).erase (-1),
      zetaMod p ζ ((2 : ZMod p)⁻¹ * (1 + c) * S_half) =
    (∏ k ∈ Finset.Icc 1 n, ζ ^ k) ^ n := by
  intro ζ S_half
  have hζ : IsPrimitiveRoot ζ p := cycloZeta_isPrimitiveRoot p
  have h2_ne : (2 : ZMod p) ≠ 0 := two_zmod_ne_zero_of_odd_prime hpn hn
  have h2_inv : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 :=
    ZMod.mul_inv_of_unit 2 (isUnit_iff_ne_zero.mpr h2_ne)
  rw [← zetaMod_sum hζ]
  have hsum_all_zmod : (∑ c : ZMod p, c) = 0 := by
    apply mul_left_cancel₀ h2_ne
    rw [mul_zero, two_mul]
    conv_lhs => arg 2; rw [← Equiv.sum_comp (Equiv.neg (ZMod p)) (fun c => c)]
    rw [← Finset.sum_add_distrib]
    simp
  have hm1_ne0 : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hsum_1c : (∑ c ∈ (Finset.univ.erase (0 : ZMod p)).erase (-1), (1 + c)) = -1 := by
    have htot : (∑ c : ZMod p, (1 + c)) = 0 := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
        nsmul_eq_mul, mul_one, CharP.cast_eq_zero (ZMod p) p, zero_add, hsum_all_zmod]
    have h0_mem : (0 : ZMod p) ∈ (Finset.univ : Finset (ZMod p)) := Finset.mem_univ 0
    have hm1_mem : (-1 : ZMod p) ∈ (Finset.univ : Finset (ZMod p)).erase 0 :=
      Finset.mem_erase.mpr ⟨hm1_ne0, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ h0_mem, ← Finset.add_sum_erase _ _ hm1_mem] at htot
    linear_combination htot
  have h2inv_neg : -(2 : ZMod p)⁻¹ = (n : ZMod p) := by
    apply mul_left_cancel₀ h2_ne
    have h2n : (2 : ZMod p) * (n : ZMod p) = -1 := by
      have hpz : ((2 * n + 1 : ℕ) : ZMod p) = 0 := by
        rw [← hpn]; exact CharP.cast_eq_zero (ZMod p) p
      push_cast at hpz
      linear_combination hpz
    rw [mul_neg, h2_inv, h2n]
  have hexp_eq :
      (∑ c ∈ (Finset.univ.erase (0 : ZMod p)).erase (-1),
        (2 : ZMod p)⁻¹ * (1 + c) * S_half) = (n : ZMod p) * S_half := by
    have hpull :
        (∑ c ∈ (Finset.univ.erase (0 : ZMod p)).erase (-1),
          (2 : ZMod p)⁻¹ * (1 + c) * S_half) =
          (2 : ZMod p)⁻¹ * (∑ c ∈ (Finset.univ.erase (0 : ZMod p)).erase (-1), (1 + c)) * S_half := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [hpull, hsum_1c, mul_neg_one, h2inv_neg]
  rw [hexp_eq]
  have hbase : ∏ k ∈ Finset.Icc 1 n, ζ ^ k = zetaMod p ζ S_half := by
    have h1 : ∀ k ∈ Finset.Icc 1 n, ζ ^ k = zetaMod p ζ (k : ZMod p) := fun k hk => by
      rw [Finset.mem_Icc] at hk
      exact (zetaMod_nat_of_lt ζ (by omega : k < p)).symm
    rw [Finset.prod_congr rfl h1, ← zetaMod_sum hζ]
  rw [hbase]
  symm
  rw [← zpow_natCast, zetaMod_zpow hζ]
  simp

private lemma legendreSym_two_mod3 {p n : ℕ} [Fact p.Prime]
    (hpn : p = 2 * n + 1) (hn : 1 ≤ n) (hp3 : p % 4 = 3) :
    legendreSym p 2 = (-1 : ℤ) ^ ((n + 1) / 2) := by
  have hp_ne2 : p ≠ 2 := by omega
  have h2_ne0 : ((2 : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_ofNat]; exact two_zmod_ne_zero_of_odd_prime hpn hn
  have hp8 : p % 8 = 3 ∨ p % 8 = 7 := by omega
  rcases hp8 with hp8_3 | hp8_7
  · have hnsq : ¬ IsSquare (2 : ZMod p) := by
      rw [ZMod.exists_sq_eq_two_iff hp_ne2]; omega
    have hleg : legendreSym p 2 = -1 := (legendreSym.eq_neg_one_iff p).mpr (by simpa using hnsq)
    have hexp : (n + 1) / 2 = 2 * (p / 8) + 1 := by omega
    rw [hleg, hexp, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
  · have hsq : IsSquare (2 : ZMod p) :=
      (ZMod.exists_sq_eq_two_iff hp_ne2).mpr (Or.inr hp8_7)
    have hleg : legendreSym p 2 = 1 := (legendreSym.eq_one_iff p h2_ne0).mpr (by simpa using hsq)
    have hexp : (n + 1) / 2 = 2 * ((p + 1) / 8) := by omega
    rw [hleg, hexp, pow_mul, neg_one_sq, one_pow]

/-- Character product `∏_{c ∈ R} χ(1 + c) = χ(2)` for `p = 2n + 1 ≡ 3 (mod 4)`. -/
private lemma prod_chiMod_one_add_res_mod3 {p n : ℕ} [Fact p.Prime]
    (hpn : p = 2 * n + 1) (hn : 1 ≤ n) (hp3 : p % 4 = 3) :
    ∏ c ∈ resFinset p, chiMod (CycloField p) p (1 + c) = chiK (CycloField p) p 2 := by
  have hm1_chi : chiMod ℤ p (-1) = -1 := by
    rw [chiMod_int_neg_one hpn]
    rcases (⟨n / 2, by omega⟩ : ∃ m : ℕ, n = 2 * m + 1) with ⟨m, rfl⟩
    rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
  let A := (resFinset p).filter (fun c => chiMod ℤ p (1 + c) = 1)
  let B := (resFinset p).filter (fun c => chiMod ℤ p (1 + c) = -1)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro c h1 h2
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h2).2
    omega
  have hunion : A ∪ B = resFinset p := by
    ext c
    simp only [A, B, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hc
      have h1c_ne0 : 1 + c ≠ 0 := by
        intro h0
        have hcm1 : c = -1 := by linear_combination h0
        have hcc := ((mem_resFinset_iff p c).mp hc).2
        rw [hcm1, hm1_chi] at hcc; omega
      rcases chiMod_eq_one_or_neg_one p h1c_ne0 with h1 | hm1
      · exact Or.inl ⟨hc, h1⟩
      · exact Or.inr ⟨hc, hm1⟩
  have hcard_AB : A.card + B.card = n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, card_resFinset hpn]
  rcases res_sub_one_transition_counts hpn hn with ⟨_, _, _, hmod3, _⟩
  rcases hmod3 hp3 with ⟨hRR_card, _⟩
  let RR := ((resFinset p).erase 1).filter (fun b => chiMod ℤ p (b - 1) = 1)
  have hA_eq_RR : A.card = RR.card := by
    refine Finset.card_bij (fun c _ => 1 + c) ?_ ?_ ?_
    · intro c hc
      rcases Finset.mem_filter.mp hc with ⟨hc_res, h1c_chi⟩
      rcases (mem_resFinset_iff p c).mp hc_res with ⟨hc0, hcc⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨?_, ?_⟩, ?_⟩
      · intro h1; exact hc0 (by linear_combination h1)
      · exact (mem_resFinset_iff p (1 + c)).mpr
          ⟨fun h0 => by rw [h0] at h1c_chi; unfold chiMod chiK at h1c_chi; simp at h1c_chi,
           h1c_chi⟩
      · rw [show (1 + c) - 1 = c by ring]; exact hcc
    · intro c₁ _ c₂ _ h; linear_combination h
    · intro b hb
      rcases Finset.mem_filter.mp hb with ⟨hb_er, hbm1_chi⟩
      have hb1 : b ≠ 1 := Finset.ne_of_mem_erase hb_er
      rcases (mem_resFinset_iff p b).mp (Finset.mem_of_mem_erase hb_er) with ⟨_, hcb⟩
      refine ⟨b - 1, Finset.mem_filter.mpr
        ⟨(mem_resFinset_iff p (b - 1)).mpr ⟨sub_ne_zero.mpr hb1, hbm1_chi⟩,
         by rw [show 1 + (b - 1) = b by ring]; exact hcb⟩,
        by ring⟩
  have hB_card : B.card = (n + 1) / 2 := by
    change RR.card = (n - 1) / 2 at hRR_card
    omega
  rw [← hunion, Finset.prod_union hdisj]
  have hprodA : (∏ c ∈ A, chiMod (CycloField p) p (1 + c)) = 1 := by
    refine Finset.prod_eq_one fun c hc => ?_
    have h1 := congrArg (Int.cast : ℤ → CycloField p) (Finset.mem_filter.mp hc).2
    simpa [chiMod, chiK] using h1
  have hprodB : (∏ c ∈ B, chiMod (CycloField p) p (1 + c)) = (-1 : CycloField p) ^ B.card := by
    have hcongr : ∀ c ∈ B, chiMod (CycloField p) p (1 + c) = -1 := fun c hc => by
      have hm1 := congrArg (Int.cast : ℤ → CycloField p) (Finset.mem_filter.mp hc).2
      simpa [chiMod, chiK] using hm1
    rw [Finset.prod_congr rfl hcongr, Finset.prod_const]
  rw [hprodA, one_mul, hprodB, hB_card]
  unfold chiK
  rw [legendreSym_two_mod3 hpn hn hp3]
  push_cast; rfl

/-- Character product `∏_{c ∈ N} χ(1 + c) = χ(2)` for `p = 2n + 1 ≡ 1 (mod 4)`. -/
private lemma prod_chiMod_one_add_nonres_mod1 {p n : ℕ} [Fact p.Prime]
    (hpn : p = 2 * n + 1) (hn : 1 ≤ n) (hp1 : p % 4 = 1) :
    ∏ c ∈ nonresFinset p, chiMod (CycloField p) p (1 + c) = chiK (CycloField p) p 2 := by
  have hm1_chi : chiMod ℤ p (-1) = 1 := by
    rw [chiMod_int_neg_one hpn]
    rcases (⟨n / 2, by omega⟩ : ∃ m : ℕ, n = 2 * m) with ⟨m, rfl⟩
    rw [pow_mul, neg_one_sq, one_pow]
  let A := (nonresFinset p).filter (fun c => chiMod ℤ p (1 + c) = 1)
  let B := (nonresFinset p).filter (fun c => chiMod ℤ p (1 + c) = -1)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro c h1 h2
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h2).2
    omega
  have hunion : A ∪ B = nonresFinset p := by
    ext c
    simp only [A, B, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hc
      have h1c_ne0 : 1 + c ≠ 0 := by
        intro h0
        have hcm1 : c = -1 := by linear_combination h0
        have hcc := ((mem_nonresFinset_iff p c).mp hc).2
        rw [hcm1, hm1_chi] at hcc; omega
      rcases chiMod_eq_one_or_neg_one p h1c_ne0 with h1 | hm1
      · exact Or.inl ⟨hc, h1⟩
      · exact Or.inr ⟨hc, hm1⟩
  -- Partition `d ∈ nonresFinset p` according to `d - 1 ∈ R` vs `d - 1 ∈ N`
  let NR := (nonresFinset p).filter (fun d => chiMod ℤ p (d - 1) = 1)
  let NN := (nonresFinset p).filter (fun d => chiMod ℤ p (d - 1) = -1)
  have hdisj_N : Disjoint NR NN := by
    rw [Finset.disjoint_left]
    intro d h1 h2
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h2).2
    omega
  have hunion_N : NR ∪ NN = nonresFinset p := by
    ext d
    simp only [NR, NN, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hd
      have hd1 : d ≠ 1 := by
        intro h1
        have hcd := ((mem_nonresFinset_iff p d).mp hd).2
        rw [h1] at hcd; unfold chiMod chiK at hcd; rw [ZMod.val_one p] at hcd; simp at hcd
      rcases chiMod_eq_one_or_neg_one p (sub_ne_zero.mpr hd1) with h1 | hm1
      · exact Or.inl ⟨hd, h1⟩
      · exact Or.inr ⟨hd, hm1⟩
  have hcard_N : NR.card + NN.card = n := by
    rw [← Finset.card_union_of_disjoint hdisj_N, hunion_N, card_nonresFinset hpn]
  rcases res_sub_one_transition_counts hpn hn with ⟨_, _, _, _, hmod1⟩
  rcases hmod1 hp1 with ⟨_, hRN_card⟩
  let RN := ((resFinset p).erase 1).filter (fun b => chiMod ℤ p (b - 1) = -1)
  have hNR_eq_RN : NR.card = RN.card := by
    refine Finset.card_bij (fun d _ => 1 - d) ?_ ?_ ?_
    · intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hd_nonres, hdm1_chi⟩
      rcases (mem_nonresFinset_iff p d).mp hd_nonres with ⟨hd0, hcd⟩
      have h1d_ne0 : 1 - d ≠ 0 := fun h0 => by
        rw [show d - 1 = -(1 - d) by ring, h0, neg_zero] at hdm1_chi
        unfold chiMod chiK at hdm1_chi; simp at hdm1_chi
      have h1d_chi : chiMod ℤ p (1 - d) = 1 := by
        rw [show (1 - d : ZMod p) = (-1 : ZMod p) * (d - 1) by ring,
          chiMod_int_mul, hm1_chi, hdm1_chi, mul_one]
      have hbm1_chi : chiMod ℤ p ((1 - d) - 1) = -1 := by
        rw [show (1 - d) - 1 = (-1 : ZMod p) * d by ring,
          chiMod_int_mul, hm1_chi, hcd, one_mul]
      refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨?_, ?_⟩, hbm1_chi⟩
      · intro h1; exact hd0 (by linear_combination -h1)
      · exact (mem_resFinset_iff p (1 - d)).mpr ⟨h1d_ne0, h1d_chi⟩
    · intro d₁ _ d₂ _ h; linear_combination -h
    · intro b hb
      rcases Finset.mem_filter.mp hb with ⟨hb_er, hbm1_chi⟩
      have hb1 : b ≠ 1 := Finset.ne_of_mem_erase hb_er
      rcases (mem_resFinset_iff p b).mp (Finset.mem_of_mem_erase hb_er) with ⟨hb0, hcb⟩
      have h1b_chi : chiMod ℤ p (1 - b) = -1 := by
        rw [show (1 - b : ZMod p) = (-1 : ZMod p) * (b - 1) by ring,
          chiMod_int_mul, hm1_chi, hbm1_chi, one_mul]
      have h1bm1_chi : chiMod ℤ p ((1 - b) - 1) = 1 := by
        rw [show (1 - b) - 1 = (-1 : ZMod p) * b by ring,
          chiMod_int_mul, hm1_chi, hcb, mul_one]
      refine ⟨1 - b, Finset.mem_filter.mpr
        ⟨(mem_nonresFinset_iff p (1 - b)).mpr ⟨sub_ne_zero.mpr hb1.symm, h1b_chi⟩, h1bm1_chi⟩,
        by ring⟩
  have hB_eq_NN : B.card = NN.card := by
    refine Finset.card_bij (fun c _ => 1 + c) ?_ ?_ ?_
    · intro c hc
      rcases Finset.mem_filter.mp hc with ⟨hc_nonres, h1c_chi⟩
      rcases (mem_nonresFinset_iff p c).mp hc_nonres with ⟨_, hcc⟩
      have h1c_ne0 : 1 + c ≠ 0 := fun h0 => by
        rw [h0] at h1c_chi; unfold chiMod chiK at h1c_chi; simp at h1c_chi
      exact Finset.mem_filter.mpr
        ⟨(mem_nonresFinset_iff p (1 + c)).mpr ⟨h1c_ne0, h1c_chi⟩,
         by rw [show (1 + c) - 1 = c by ring]; exact hcc⟩
    · intro c₁ _ c₂ _ h; linear_combination h
    · intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hd_nonres, hdm1_chi⟩
      rcases (mem_nonresFinset_iff p d).mp hd_nonres with ⟨_, hcd⟩
      have hdm1_ne0 : d - 1 ≠ 0 := fun h0 => by
        rw [h0] at hdm1_chi; unfold chiMod chiK at hdm1_chi; simp at hdm1_chi
      exact ⟨d - 1, Finset.mem_filter.mpr
        ⟨(mem_nonresFinset_iff p (d - 1)).mpr ⟨hdm1_ne0, hdm1_chi⟩,
         by rw [show 1 + (d - 1) = d by ring]; exact hcd⟩,
        by ring⟩
  have hB_card : B.card = n / 2 := by
    change RN.card = n / 2 at hRN_card
    have hn_even : 2 * (n / 2) = n := by omega
    omega
  rw [← hunion, Finset.prod_union hdisj]
  have hprodA : (∏ c ∈ A, chiMod (CycloField p) p (1 + c)) = 1 := by
    refine Finset.prod_eq_one fun c hc => ?_
    have h1 := congrArg (Int.cast : ℤ → CycloField p) (Finset.mem_filter.mp hc).2
    simpa [chiMod, chiK] using h1
  have hprodB : (∏ c ∈ B, chiMod (CycloField p) p (1 + c)) = (-1 : CycloField p) ^ B.card := by
    have hcongr : ∀ c ∈ B, chiMod (CycloField p) p (1 + c) = -1 := fun c hc => by
      have hm1 := congrArg (Int.cast : ℤ → CycloField p) (Finset.mem_filter.mp hc).2
      simpa [chiMod, chiK] using hm1
    rw [Finset.prod_congr rfl hcongr, Finset.prod_const]
  rw [hprodA, one_mul, hprodB, hB_card]
  unfold chiK
  rw [legendreSym_two_mod1 hpn hp1]
  push_cast; rfl

/-- Full cyclotomic node `α(t) = χ(t) ζ^t` on `ZMod p`, extending `aiNode` (`α(i) = a_i` for
`1 ≤ i ≤ n` and `α(-i) = (-1)^n a_i⁻¹`). -/
private def alphaMod (p : ℕ) [Fact p.Prime] : ZMod p → CycloField p :=
  fun t => chiMod (CycloField p) p t * zetaMod p (cycloZeta p) t

private lemma alphaMod_fin_succ {p n : ℕ} [Fact p.Prime] (_hpn : p = 2 * n + 1) (k : Fin n) :
    alphaMod p ((k.val + 1 : ℕ) : ZMod p) = aiNode p n (cycloZeta p) k.succ := by
  unfold alphaMod aiNode
  simp only [Fin.succ_ne_zero, ↓reduceIte, Fin.val_succ, chiMod_natCast]

private lemma alphaMod_neg_fin_succ {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (k : Fin n) :
    alphaMod p (-((k.val + 1 : ℕ) : ZMod p)) =
      (-1 : CycloField p) ^ n * (aiNode p n (cycloZeta p) k.succ)⁻¹ := by
  have : CharZero (CycloField p) := inferInstance
  have hζ := cycloZeta_isPrimitiveRoot p
  have hn1 : 1 ≤ n := by have := k.isLt; omega
  apply mul_right_cancel₀ (aiNode_ne_zero hpn hn1 hζ k.succ)
  rw [mul_assoc, inv_mul_cancel₀ (aiNode_ne_zero hpn hn1 hζ k.succ), mul_one,
    ← alphaMod_fin_succ hpn k]
  unfold alphaMod
  have hneg : (-((k.val + 1 : ℕ) : ZMod p)) = (-1 : ZMod p) * ((k.val + 1 : ℕ) : ZMod p) := by ring
  have hk_ne0 : ((k.val + 1 : ℕ) : ZMod p) ≠ 0 := by
    intro h0
    have := k.isLt
    have hdvd := (ZMod.natCast_eq_zero_iff (k.val + 1) p).mp h0
    have := Nat.le_of_dvd (by omega : 0 < k.val + 1) hdvd
    omega
  calc
    (chiMod (CycloField p) p (-((k.val + 1 : ℕ) : ZMod p)) *
        zetaMod p (cycloZeta p) (-((k.val + 1 : ℕ) : ZMod p))) *
      (chiMod (CycloField p) p ((k.val + 1 : ℕ) : ZMod p) *
        zetaMod p (cycloZeta p) ((k.val + 1 : ℕ) : ZMod p))
        = (chiMod (CycloField p) p (-1) *
            (chiMod (CycloField p) p ((k.val + 1 : ℕ) : ZMod p) *
              chiMod (CycloField p) p ((k.val + 1 : ℕ) : ZMod p))) *
          (zetaMod p (cycloZeta p) (-((k.val + 1 : ℕ) : ZMod p)) *
            zetaMod p (cycloZeta p) ((k.val + 1 : ℕ) : ZMod p)) := by
          rw [hneg, chiMod_mul (-1 : ZMod p)]; ring
    _ = (-1 : CycloField p) ^ n := by
          rw [chiMod_sq_one hk_ne0, ← zetaMod_add hζ, neg_add_cancel, zetaMod_zero,
            chiMod_neg_one hpn, mul_one, mul_one]

private lemma prod_zmod_erase_zero_eq_fin_split {E : Type*} [CommMonoid E]
    {p n : ℕ} [Fact p.Prime] (hpn : p = 2 * n + 1) (F : ZMod p → E) :
    ∏ t ∈ Finset.univ.erase (0 : ZMod p), F t =
      (∏ l : Fin n, F ((l.val + 1 : ℕ) : ZMod p)) *
        (∏ l : Fin n, F (-((l.val + 1 : ℕ) : ZMod p))) := by
  let posSet : Finset (ZMod p) := Finset.univ.image (fun l : Fin n => ((l.val + 1 : ℕ) : ZMod p))
  let negSet : Finset (ZMod p) := Finset.univ.image (fun l : Fin n => -((l.val + 1 : ℕ) : ZMod p))
  have hinj_pos : Set.InjOn (fun l : Fin n => ((l.val + 1 : ℕ) : ZMod p)) ↑(Finset.univ : Finset (Fin n)) := by
    intro l₁ _ l₂ _ h
    have := l₁.isLt; have := l₂.isLt
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
    exact Fin.ext (by omega)
  have hinj_neg : Set.InjOn (fun l : Fin n => -((l.val + 1 : ℕ) : ZMod p)) ↑(Finset.univ : Finset (Fin n)) := by
    intro l₁ hl₁ l₂ hl₂ h
    exact hinj_pos hl₁ hl₂ (neg_inj.mp h)
  have hdisj : Disjoint posSet negSet := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨l₁, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨l₂, _, heq⟩
    have := l₁.isLt; have := l₂.isLt
    have hsum0 : (((l₁.val + 1) + (l₂.val + 1) : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_add, ← heq, neg_add_cancel]
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ p).mp hsum0)
    omega
  have hunion : posSet ∪ negSet = Finset.univ.erase (0 : ZMod p) := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      rcases Finset.mem_union.mp hx with hx1 | hx2
      · rcases Finset.mem_image.mp hx1 with ⟨l, _, rfl⟩
        intro h0
        have := l.isLt
        have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ p).mp h0)
        omega
      · rcases Finset.mem_image.mp hx2 with ⟨l, _, rfl⟩
        intro h0
        have := l.isLt
        have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ p).mp (neg_eq_zero.mp h0))
        omega
    · rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injOn hinj_pos, Finset.card_image_of_injOn hinj_neg,
        Finset.card_erase_of_mem (Finset.mem_univ 0)]
      simp only [Finset.card_univ, ZMod.card, Fintype.card_fin]
      omega
  rw [← hunion, Finset.prod_union hdisj,
    Finset.prod_image hinj_pos, Finset.prod_image hinj_neg]

/-- **Maxim Vsemirnov's 2012 Theorem (`p ≡ 3 mod 4`) — Unconditional**:
`(Ep ℚ p n).det = 1` for every prime `p = 2n + 1 ≡ 3 (mod 4)` (`n ≥ 2`). -/
theorem vsemirnov_det_Ep_mod3 {p n : ℕ} [Fact p.Prime]
    (hpn : p = 2 * n + 1) (hn : 2 ≤ n) (hp3 : p % 4 = 3) :
    (Ep ℚ p n).det = 1 := by
  have : CharZero (CycloField p) := inferInstance
  let ζ := cycloZeta p
  have hζ : IsPrimitiveRoot ζ p := cycloZeta_isPrimitiveRoot p
  have hn1 : 1 ≤ n := by omega
  have hn_odd : ∃ m : ℕ, n = 2 * m + 1 := ⟨n / 2, by omega⟩
  have hεm1 : (-1 : CycloField p) ^ n = -1 := by
    rcases hn_odd with ⟨m, rfl⟩
    rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
  -- Step 1: Compute `(KMat p n ζ).det` via `skew_cauchy_det`
  let m_half : ℕ := (n + 1) / 2
  have h2m : 2 * m_half = n + 1 := by omega
  let ec : Fin (2 * m_half) ≃ Fin (n + 1) := finCongr h2m
  have hK_det :
      (KMat p n ζ).det =
        (∏ i : Fin (n + 1), ∏ j ∈ Finset.Ioi i, (aiNode p n ζ j - aiNode p n ζ i) ^ 2) /
          (∏ i : Fin (n + 1), ∏ j ∈ Finset.Ioi i,
            (1 - aiNode p n ζ i * aiNode p n ζ j) ^ 2) := by
    have hsub : (KMat p n ζ).det = ((KMat p n ζ).submatrix ec ec).det :=
      (Matrix.det_submatrix_equiv_self ec (KMat p n ζ)).symm
    have hmat : (KMat p n ζ).submatrix ec ec =
        Matrix.of fun u v : Fin (2 * m_half) =>
          if u = v then 0
          else (aiNode p n ζ (ec v) - aiNode p n ζ (ec u)) /
            (1 - aiNode p n ζ (ec u) * aiNode p n ζ (ec v)) := by
      ext u v
      simp only [KMat, Matrix.submatrix_apply, Matrix.of_apply, ec.injective.eq_iff]
    have hdet2 := skew_cauchy_det m_half (fun u => aiNode p n ζ (ec u))
      (fun u v h => ec.injective (aiNode_injective hpn hn1 hζ h))
      (fun u v huv => one_sub_aiNode_mul_ne_zero hpn hn1 hζ fun ⟨h1, h2⟩ =>
        huv (ec.injective (h1.trans h2.symm)))
    rw [hsub, hmat, hdet2]
    have hreidx :
        (∏ u : Fin (2 * m_half), ∏ v ∈ Finset.Ioi u,
          ((aiNode p n ζ (ec v) - aiNode p n ζ (ec u)) /
            (1 - aiNode p n ζ (ec u) * aiNode p n ζ (ec v))) ^ 2) =
        ∏ i : Fin (n + 1), ∏ j ∈ Finset.Ioi i,
          ((aiNode p n ζ j - aiNode p n ζ i) /
            (1 - aiNode p n ζ i * aiNode p n ζ j)) ^ 2 := by
      rw [← Equiv.prod_comp ec]
      refine Finset.prod_congr rfl fun u _ => ?_
      refine Finset.prod_bij (fun v (_ : v ∈ Finset.Ioi u) => ec v) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro v hv
        rw [Finset.mem_Ioi] at hv ⊢
        exact Fin.lt_def.mpr (by simpa [ec] using Fin.lt_def.mp hv)
      · intro v₁ _ v₂ _ h; exact ec.injective h
      · intro j hj
        rw [Finset.mem_Ioi] at hj
        exact ⟨ec.symm j,
          Finset.mem_Ioi.mpr (Fin.lt_def.mpr (by simpa [ec] using Fin.lt_def.mp hj)),
          ec.apply_symm_apply j⟩
    rw [hreidx]
    simp_rw [div_pow, Finset.prod_div_distrib]
  -- Step 2: Evaluate `Pi3 = ∏_{k : Fin n} ∏_{t ≠ 0} (1 - α(k+1) α(t))` in two ways
  let Pi3 : CycloField p :=
    ∏ k : Fin n, ∏ t ∈ Finset.univ.erase (0 : ZMod p),
      (1 - alphaMod p ((k.val + 1 : ℕ) : ZMod p) * alphaMod p t)
  have hDelta_no0 : ∏ l : Fin n, aiNode p n ζ l.succ = DeltaVal p n ζ := by
    unfold DeltaVal; rw [Fin.prod_univ_succ, aiNode_zero, one_mul]
  have hgp1_prod : ∏ l : Fin n, (1 - yiNode p n ζ l.succ) =
      (derivative (gPoly p n ζ)).eval 1 := by
    have hg0 := gLagrange_eval_yi p n ζ 0 0
    simp only [↓reduceIte, yiNode_zero] at hg0
    rw [← hg0]
    unfold gLagrange
    rw [Polynomial.eval_prod, prod_erase_zero_fin_succ]
    exact Finset.prod_congr rfl fun _ _ => by simp
  -- Way A: Quadrant split of `Pi3`
  have hPi3_quad :
      (DeltaVal p n ζ) ^ n * Pi3 =
        (2 : CycloField p) ^ n * DeltaVal p n ζ * (derivative (gPoly p n ζ)).eval 1 *
          (∏ k : Fin n, ∏ l ∈ Finset.Ioi k,
            (aiNode p n ζ l.succ + aiNode p n ζ k.succ) ^ 2) *
          (∏ k : Fin n, ∏ l ∈ Finset.Ioi k,
            (1 - aiNode p n ζ k.succ * aiNode p n ζ l.succ) ^ 2) := by
    dsimp [Pi3]
    have hrow : ∀ k : Fin n,
        DeltaVal p n ζ *
          (∏ t ∈ Finset.univ.erase (0 : ZMod p),
            (1 - alphaMod p ((k.val + 1 : ℕ) : ZMod p) * alphaMod p t)) =
          (∏ l : Fin n, (1 - aiNode p n ζ k.succ * aiNode p n ζ l.succ)) *
            (∏ l : Fin n, (aiNode p n ζ k.succ + aiNode p n ζ l.succ)) := by
      intro k
      rw [prod_zmod_erase_zero_eq_fin_split hpn, ← hDelta_no0, alphaMod_fin_succ hpn k]
      have hneg_q :
          (∏ l : Fin n, aiNode p n ζ l.succ) *
            (∏ l : Fin n, (1 - aiNode p n ζ k.succ * alphaMod p (-((l.val + 1 : ℕ) : ZMod p)))) =
            ∏ l : Fin n, (aiNode p n ζ k.succ + aiNode p n ζ l.succ) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun l _ => ?_
        rw [alphaMod_neg_fin_succ hpn l, hεm1]
        have hal0 := aiNode_ne_zero hpn hn1 hζ l.succ
        dsimp only [ζ] at hal0 ⊢
        field_simp [hal0]; ring
      have hpos_q :
          (∏ l : Fin n, (1 - aiNode p n ζ k.succ * alphaMod p ((l.val + 1 : ℕ) : ZMod p))) =
            ∏ l : Fin n, (1 - aiNode p n ζ k.succ * aiNode p n ζ l.succ) :=
        Finset.prod_congr rfl fun l _ => by rw [alphaMod_fin_succ hpn l]
      rw [hpos_q, ← mul_assoc, mul_comm (∏ l : Fin n, aiNode p n ζ l.succ), mul_assoc, hneg_q]
    have hcard_n : (DeltaVal p n ζ) ^ n = ∏ _k : Fin n, DeltaVal p n ζ := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hcard_n, ← Finset.prod_mul_distrib, Finset.prod_congr rfl (fun k _ => hrow k),
      Finset.prod_mul_distrib]
    have hfull_add := (diag_mul_upper_sq_eq_full_prod n
      (fun k l => aiNode p n ζ k.succ + aiNode p n ζ l.succ)
      (fun k l => add_comm _ _)).symm
    have hdiag_add : (∏ k : Fin n, (aiNode p n ζ k.succ + aiNode p n ζ k.succ)) =
        (2 : CycloField p) ^ n * DeltaVal p n ζ := by
      conv_lhs => arg 2; ext k; rw [← two_mul]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        hDelta_no0]
    have hupper_add_comm :
        (∏ k : Fin n, ∏ l ∈ Finset.Ioi k, (aiNode p n ζ k.succ + aiNode p n ζ l.succ) ^ 2) =
          ∏ k : Fin n, ∏ l ∈ Finset.Ioi k, (aiNode p n ζ l.succ + aiNode p n ζ k.succ) ^ 2 :=
      Finset.prod_congr rfl fun k _ => Finset.prod_congr rfl fun l _ => by ring
    rw [hdiag_add, hupper_add_comm] at hfull_add
    have hfull_sub := (diag_mul_upper_sq_eq_full_prod n
      (fun k l => 1 - aiNode p n ζ k.succ * aiNode p n ζ l.succ)
      (fun k l => by rw [mul_comm])).symm
    have hdiag_sub : (∏ k : Fin n, (1 - aiNode p n ζ k.succ * aiNode p n ζ k.succ)) =
        (derivative (gPoly p n ζ)).eval 1 := by
      conv_lhs => arg 2; ext k; rw [← sq, aiNode_sq hpn ζ k.succ]
      exact hgp1_prod
    rw [hdiag_sub] at hfull_sub
    rw [hfull_sub, hfull_add]
    ring
  -- Way B: Reindex `t = (k+1) * c` and apply `prod_half_one_sub_zeta` / `prod_half_one_add_zeta`
  have hPi3_eval :
      Pi3 = -(2 : CycloField p) ^ n * (etaP p n : CycloField p) *
        chiK (CycloField p) p 2 * (gaussTau p ζ) ^ n * (DeltaVal p n ζ) ^ n := by
    dsimp [Pi3]
    have hreidx_c : ∀ k : Fin n,
        (∏ t ∈ Finset.univ.erase (0 : ZMod p),
          (1 - alphaMod p ((k.val + 1 : ℕ) : ZMod p) * alphaMod p t)) =
        ∏ c ∈ Finset.univ.erase (0 : ZMod p),
          (1 - chiMod (CycloField p) p c *
            zetaMod p ζ (((k.val + 1 : ℕ) : ZMod p) * (1 + c))) := by
      intro k
      have hk0 : ((k.val + 1 : ℕ) : ZMod p) ≠ 0 := by
        intro h0
        have := k.isLt
        have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ p).mp h0)
        omega
      let ku : (ZMod p)ˣ := Units.mk0 _ hk0
      have hku_inv : ((k.val + 1 : ℕ) : ZMod p) * ((ku⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := by
        change (ku : ZMod p) * ((ku⁻¹ : (ZMod p)ˣ) : ZMod p) = 1
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      symm
      refine Finset.prod_bij (fun c _ => ((k.val + 1 : ℕ) : ZMod p) * c) ?_ ?_ ?_ ?_
      · intro c hc
        exact Finset.mem_erase.mpr ⟨mul_ne_zero hk0 (Finset.ne_of_mem_erase hc), Finset.mem_univ _⟩
      · intro c₁ _ c₂ _ h; exact mul_left_cancel₀ hk0 h
      · intro t ht
        refine ⟨((ku⁻¹ : (ZMod p)ˣ) : ZMod p) * t,
          Finset.mem_erase.mpr ⟨mul_ne_zero (Units.ne_zero _) (Finset.ne_of_mem_erase ht),
            Finset.mem_univ _⟩,
          by rw [← mul_assoc, hku_inv, one_mul]⟩
      · intro c _
        unfold alphaMod
        have hchi : chiMod (CycloField p) p ((k.val + 1 : ℕ) : ZMod p) *
            chiMod (CycloField p) p (((k.val + 1 : ℕ) : ZMod p) * c) =
            chiMod (CycloField p) p c := by
          rw [chiMod_mul, ← mul_assoc, chiMod_sq_one hk0, one_mul]
        have hz : zetaMod p ζ ((k.val + 1 : ℕ) : ZMod p) *
            zetaMod p ζ (((k.val + 1 : ℕ) : ZMod p) * c) =
            zetaMod p ζ (((k.val + 1 : ℕ) : ZMod p) * (1 + c)) := by
          rw [← zetaMod_add hζ]; congr 1; ring
        dsimp only [ζ] at hz ⊢
        rw [← hchi, ← hz]
        ring
    simp_rw [hreidx_c]
    rw [Finset.prod_comm]
    have hfin_to_Icc : ∀ c : ZMod p,
        (∏ k : Fin n,
          (1 - chiMod (CycloField p) p c *
            zetaMod p ζ (((k.val + 1 : ℕ) : ZMod p) * (1 + c)))) =
        ∏ i ∈ Finset.Icc 1 n,
          (1 - chiMod (CycloField p) p c * zetaMod p ζ ((i : ZMod p) * (1 + c))) := by
      intro c
      refine Finset.prod_bij (fun k _ => k.val + 1) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro k _; have := k.isLt; simp only [Finset.mem_Icc]; omega
      · intro k₁ _ k₂ _ h; ext; omega
      · intro i hi; rw [Finset.mem_Icc] at hi
        exact ⟨⟨i - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
    simp_rw [hfin_to_Icc]
    -- Separate `c = -1` (`= 2^n`), `c ∈ resFinset p`, and `c ∈ (nonresFinset p).erase (-1)`
    have hm1_mem_N : (-1 : ZMod p) ∈ nonresFinset p := by
      refine (mem_nonresFinset_iff p (-1)).mpr ⟨neg_ne_zero.mpr one_ne_zero, ?_⟩
      rw [chiMod_int_neg_one hpn]
      rcases hn_odd with ⟨m, rfl⟩
      rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
    have hm1_mem_er0 : (-1 : ZMod p) ∈ (Finset.univ : Finset (ZMod p)).erase 0 :=
      Finset.mem_erase.mpr ⟨neg_ne_zero.mpr one_ne_zero, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase _ _ hm1_mem_er0]
    have h_at_m1 :
        (∏ i ∈ Finset.Icc 1 n,
          (1 - chiMod (CycloField p) p (-1 : ZMod p) *
            zetaMod p ζ ((i : ZMod p) * (1 + (-1 : ZMod p))))) =
        (2 : CycloField p) ^ n := by
      rw [chiMod_neg_one hpn, hεm1, add_neg_cancel]
      simp [zetaMod_zero, sub_neg_eq_add, one_add_one_eq_two, Finset.prod_const,
        Nat.card_Icc, show n + 1 - 1 = n by omega]
    rw [h_at_m1]
    let S_half : ZMod p := ∑ k ∈ Finset.Icc 1 n, (k : ZMod p)
    let U' : Finset (ZMod p) := (Finset.univ.erase (0 : ZMod p)).erase (-1)
    have hU'_part : U' = resFinset p ∪ ((nonresFinset p).erase (-1)) := by
      ext c
      simp only [U', Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union]
      constructor
      · rintro ⟨hcm1, hc0⟩
        rcases chiMod_eq_one_or_neg_one p hc0 with h1 | hm1
        · exact Or.inl ((mem_resFinset_iff p c).mpr ⟨hc0, h1⟩)
        · exact Or.inr ⟨hcm1, (mem_nonresFinset_iff p c).mpr ⟨hc0, hm1⟩⟩
      · rintro (hr | ⟨hcm1, hn'⟩)
        · rcases (mem_resFinset_iff p c).mp hr with ⟨hc0, h1⟩
          refine ⟨fun heq => ?_, hc0⟩
          rw [heq] at h1
          have := ((mem_nonresFinset_iff p (-1)).mp hm1_mem_N).2
          omega
        · exact ⟨hcm1, ((mem_nonresFinset_iff p c).mp hn').1⟩
    have hU'_disj : Disjoint (resFinset p) ((nonresFinset p).erase (-1)) := by
      rw [Finset.disjoint_left]
      intro c hr hn'
      have h1 := ((mem_resFinset_iff p c).mp hr).2
      have hm1 := ((mem_nonresFinset_iff p c).mp (Finset.mem_of_mem_erase hn')).2
      omega
    have heval_R : ∀ c ∈ resFinset p,
        (∏ i ∈ Finset.Icc 1 n,
          (1 - chiMod (CycloField p) p c * zetaMod p ζ ((i : ZMod p) * (1 + c)))) =
        (chiMod (CycloField p) p (1 + c) * gaussTau p ζ) *
          zetaMod p ζ ((2 : ZMod p)⁻¹ * (1 + c) * S_half) := by
      intro c hc
      have hcE : chiMod (CycloField p) p c = 1 := chiMod_eq_one_of_mem_res hc
      have h1c_ne0 : 1 + c ≠ 0 := by
        intro h0
        have hcm1 : c = -1 := by linear_combination h0
        have h1 := ((mem_resFinset_iff p c).mp hc).2
        have hm1 := ((mem_nonresFinset_iff p (-1)).mp hm1_mem_N).2
        rw [hcm1] at h1; omega
      simp_rw [hcE, one_mul]
      exact prod_half_one_sub_zeta hpn hn1 h1c_ne0
    have heval_N : ∀ c ∈ (nonresFinset p).erase (-1),
        (∏ i ∈ Finset.Icc 1 n,
          (1 - chiMod (CycloField p) p c * zetaMod p ζ ((i : ZMod p) * (1 + c)))) =
        chiK (CycloField p) p 2 *
          zetaMod p ζ ((2 : ZMod p)⁻¹ * (1 + c) * S_half) := by
      intro c hc
      have hcE : chiMod (CycloField p) p c = -1 :=
        chiMod_eq_neg_one_of_mem_nonres (Finset.mem_of_mem_erase hc)
      have h1c_ne0 : 1 + c ≠ 0 := fun h0 =>
        (Finset.ne_of_mem_erase hc) (by linear_combination h0)
      simp_rw [hcE, neg_one_mul, sub_neg_eq_add]
      exact prod_half_one_add_zeta hpn hn1 h1c_ne0
    change (2 : CycloField p) ^ n *
        (∏ c ∈ U', ∏ i ∈ Finset.Icc 1 n,
          (1 - chiMod (CycloField p) p c * zetaMod p ζ ((i : ZMod p) * (1 + c)))) = _
    have hphase_split :
        (∏ c ∈ U', ∏ i ∈ Finset.Icc 1 n,
          (1 - chiMod (CycloField p) p c * zetaMod p ζ ((i : ZMod p) * (1 + c)))) =
        ((∏ c ∈ resFinset p, (chiMod (CycloField p) p (1 + c) * gaussTau p ζ)) *
          (∏ _c ∈ (nonresFinset p).erase (-1), chiK (CycloField p) p 2)) *
          (∏ c ∈ U', zetaMod p ζ ((2 : ZMod p)⁻¹ * (1 + c) * S_half)) := by
      have hsplit_R :
          (∏ c ∈ resFinset p,
            ((chiMod (CycloField p) p (1 + c) * gaussTau p ζ) *
              zetaMod p ζ ((2 : ZMod p)⁻¹ * (1 + c) * S_half))) =
          (∏ c ∈ resFinset p, (chiMod (CycloField p) p (1 + c) * gaussTau p ζ)) *
            (∏ c ∈ resFinset p, zetaMod p ζ ((2 : ZMod p)⁻¹ * (1 + c) * S_half)) :=
        Finset.prod_mul_distrib
      have hsplit_N :
          (∏ c ∈ (nonresFinset p).erase (-1),
            (chiK (CycloField p) p 2 *
              zetaMod p ζ ((2 : ZMod p)⁻¹ * (1 + c) * S_half))) =
          (∏ _c ∈ (nonresFinset p).erase (-1), chiK (CycloField p) p 2) *
            (∏ c ∈ (nonresFinset p).erase (-1), zetaMod p ζ ((2 : ZMod p)⁻¹ * (1 + c) * S_half)) :=
        Finset.prod_mul_distrib
      rw [hU'_part, Finset.prod_union hU'_disj, Finset.prod_union hU'_disj,
        Finset.prod_congr rfl heval_R, Finset.prod_congr rfl heval_N,
        hsplit_R, hsplit_N]
      ring
    rw [hphase_split]
    have hphase_val :
        (∏ c ∈ U', zetaMod p ζ ((2 : ZMod p)⁻¹ * (1 + c) * S_half)) =
          -(etaP p n : CycloField p) * (DeltaVal p n ζ) ^ n := by
      dsimp [U', S_half]
      rw [prod_zeta_phase_over_units_erase_neg_one hpn hn1]
      have hDelta : DeltaVal p n ζ =
          -(etaP p n : CycloField p) * ∏ k ∈ Finset.Icc 1 n, ζ ^ k := by
        rw [DeltaVal_eq_prod_chi_mul_prod_pow hpn]
        congr 1; unfold etaP; push_cast; simp [chiK]
      have heta_pow_n : (-(etaP p n : CycloField p)) ^ n = -(etaP p n : CycloField p) := by
        have heta2 : (etaP p n : CycloField p) ^ 2 = 1 := by exact_mod_cast etaP_sq hpn
        rcases hn_odd with ⟨m, rfl⟩
        rw [pow_add, pow_mul, neg_sq, heta2, one_pow, one_mul, pow_one]
      have heta2 : (etaP p n : CycloField p) ^ 2 = 1 := by exact_mod_cast etaP_sq hpn
      rw [hDelta, mul_pow, heta_pow_n]
      dsimp only [ζ] at *
      linear_combination -((∏ k ∈ Finset.Icc 1 n, (cycloZeta p) ^ k) ^ n) * heta2
    have hc2_even : (∏ _c ∈ (nonresFinset p).erase (-1), chiK (CycloField p) p 2) = 1 := by
      rw [Finset.prod_const, Finset.card_erase_of_mem hm1_mem_N, card_nonresFinset hpn]
      have hc2_sq : (chiK (CycloField p) p 2) ^ 2 = 1 := by
        rw [sq]; exact chiK_two_sq (CycloField p) p (by omega : 2 < p)
      rcases hn_odd with ⟨m, rfl⟩
      simp only [Nat.add_sub_cancel]
      rw [pow_mul, hc2_sq, one_pow]
    rw [hphase_val, hc2_even, mul_one, Finset.prod_mul_distrib, Finset.prod_const,
      card_resFinset hpn, prod_chiMod_one_add_res_mod3 hpn hn1 hp3]
    ring
  -- Step 3: Combine `hΠ3_quad`, `hΠ3_eval`, `GDVInvMat_det_sq`, `hK_det`, and `GDVInv_Ep_GDVInvT_mod3`
  have hg1 := toeplitzG1Mod3_unconditional hpn hn1
  unfold ToeplitzG1Mod3 at hg1
  have heta2 : (etaP p n : CycloField p) ^ 2 = 1 := by exact_mod_cast etaP_sq hpn
  have hc2_sq : (chiK (CycloField p) p 2) ^ 2 = 1 := by
    rw [sq]; exact chiK_two_sq (CycloField p) p (by omega : 2 < p)
  have hrow0_add_sub :
      (∏ j ∈ Finset.Ioi (0 : Fin (n + 1)), (aiNode p n ζ j + aiNode p n ζ 0) ^ 2) *
        (∏ j ∈ Finset.Ioi (0 : Fin (n + 1)), (1 - aiNode p n ζ 0 * aiNode p n ζ j) ^ 2) =
        ((derivative (gPoly p n ζ)).eval 1) ^ 2 := by
    rw [Fin.Ioi_zero_eq_map, Finset.prod_map, Finset.prod_map, ← Finset.prod_mul_distrib,
      ← hgp1_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun l _ => ?_
    dsimp
    rw [aiNode_zero, one_mul, ← aiNode_sq hpn ζ l.succ]
    ring
  have hQ3 :
      (∏ i : Fin (n + 1), ∏ j ∈ Finset.Ioi i, (aiNode p n ζ j + aiNode p n ζ i) ^ 2) *
        (∏ i : Fin (n + 1), ∏ j ∈ Finset.Ioi i,
          (1 - aiNode p n ζ i * aiNode p n ζ j) ^ 2) =
      (gaussTau p ζ) ^ (n + 1) * (DeltaVal p n ζ) ^ (2 * n) := by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have h1 :
        (∏ k : Fin n, ∏ j ∈ Finset.Ioi k.succ, (aiNode p n ζ j + aiNode p n ζ k.succ) ^ 2) =
          ∏ k : Fin n, ∏ l ∈ Finset.Ioi k, (aiNode p n ζ l.succ + aiNode p n ζ k.succ) ^ 2 := by
      refine Finset.prod_congr rfl fun k _ => by rw [Fin.prod_Ioi_succ]
    have h2 :
        (∏ k : Fin n, ∏ j ∈ Finset.Ioi k.succ,
          (1 - aiNode p n ζ k.succ * aiNode p n ζ j) ^ 2) =
        ∏ k : Fin n, ∏ l ∈ Finset.Ioi k,
          (1 - aiNode p n ζ k.succ * aiNode p n ζ l.succ) ^ 2 := by
      refine Finset.prod_congr rfl fun k _ => by rw [Fin.prod_Ioi_succ]
    rw [h1, h2]
    have h2pow_ne : (2 : CycloField p) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
    have hΔ_ne : DeltaVal p n ζ ≠ 0 := DeltaVal_ne_zero hpn hn1 hζ
    have hgp1_ne : (derivative (gPoly p n ζ)).eval 1 ≠ 0 := by
      simpa using gPoly_deriv_eval_ne_zero hpn hn1 hζ 0
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero h2pow_ne hΔ_ne) hgp1_ne)
    calc
      (2 : CycloField p) ^ n * DeltaVal p n ζ * (derivative (gPoly p n ζ)).eval 1 *
          ((∏ j ∈ Finset.Ioi (0 : Fin (n + 1)), (aiNode p n ζ j + aiNode p n ζ 0) ^ 2) *
            (∏ k : Fin n, ∏ l ∈ Finset.Ioi k, (aiNode p n ζ l.succ + aiNode p n ζ k.succ) ^ 2) *
            ((∏ j ∈ Finset.Ioi (0 : Fin (n + 1)), (1 - aiNode p n ζ 0 * aiNode p n ζ j) ^ 2) *
              (∏ k : Fin n, ∏ l ∈ Finset.Ioi k,
                (1 - aiNode p n ζ k.succ * aiNode p n ζ l.succ) ^ 2)))
          = ((∏ j ∈ Finset.Ioi (0 : Fin (n + 1)), (aiNode p n ζ j + aiNode p n ζ 0) ^ 2) *
              (∏ j ∈ Finset.Ioi (0 : Fin (n + 1)), (1 - aiNode p n ζ 0 * aiNode p n ζ j) ^ 2)) *
            ((2 : CycloField p) ^ n * DeltaVal p n ζ * (derivative (gPoly p n ζ)).eval 1 *
              (∏ k : Fin n, ∏ l ∈ Finset.Ioi k, (aiNode p n ζ l.succ + aiNode p n ζ k.succ) ^ 2) *
              (∏ k : Fin n, ∏ l ∈ Finset.Ioi k,
                (1 - aiNode p n ζ k.succ * aiNode p n ζ l.succ) ^ 2)) := by ring
      _ = ((derivative (gPoly p n ζ)).eval 1) ^ 2 * ((DeltaVal p n ζ) ^ n * Pi3) := by
            rw [hrow0_add_sub, ← hPi3_quad]
      _ = (2 : CycloField p) ^ n * DeltaVal p n ζ * (derivative (gPoly p n ζ)).eval 1 *
            ((gaussTau p ζ) ^ (n + 1) * (DeltaVal p n ζ) ^ (2 * n)) := by
            rw [hPi3_eval]
            change ((derivative (gPoly p n (cycloZeta p))).eval 1) ^ 2 * _ =
              (2 : CycloField p) ^ n * DeltaVal p n (cycloZeta p) *
                (derivative (gPoly p n (cycloZeta p))).eval 1 * _
            rw [hg1]
            change (-(etaP p n : CycloField p) * chiK (CycloField p) p 2 *
                gaussTau p ζ * DeltaVal p n ζ) ^ 2 *
              ((DeltaVal p n ζ) ^ n *
                (-(2 : CycloField p) ^ n * (etaP p n : CycloField p) *
                  chiK (CycloField p) p 2 * (gaussTau p ζ) ^ n * (DeltaVal p n ζ) ^ n)) =
              (2 : CycloField p) ^ n * DeltaVal p n ζ *
                (-(etaP p n : CycloField p) * chiK (CycloField p) p 2 *
                  gaussTau p ζ * DeltaVal p n ζ) *
                ((gaussTau p ζ) ^ (n + 1) * (DeltaVal p n ζ) ^ (2 * n))
            calc
              (-(etaP p n : CycloField p) * chiK (CycloField p) p 2 *
                  gaussTau p ζ * DeltaVal p n ζ) ^ 2 *
                ((DeltaVal p n ζ) ^ n *
                  (-(2 : CycloField p) ^ n * (etaP p n : CycloField p) *
                    chiK (CycloField p) p 2 * (gaussTau p ζ) ^ n * (DeltaVal p n ζ) ^ n))
                  = (etaP p n : CycloField p) ^ 2 * (chiK (CycloField p) p 2) ^ 2 *
                      ((2 : CycloField p) ^ n * DeltaVal p n ζ *
                        (-(etaP p n : CycloField p) * chiK (CycloField p) p 2 *
                          gaussTau p ζ * DeltaVal p n ζ) *
                        ((gaussTau p ζ) ^ (n + 1) *
                          ((DeltaVal p n ζ) ^ n * (DeltaVal p n ζ) ^ n))) := by
                    rw [pow_succ (gaussTau p ζ) n]; ring
              _ = _ := by rw [heta2, hc2_sq, one_mul, one_mul, ← pow_add, ← two_mul]
  have hden_ne0 :
      (∏ i : Fin (n + 1), ∏ j ∈ Finset.Ioi i,
        (1 - aiNode p n ζ i * aiNode p n ζ j) ^ 2) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    have hij : i ≠ j := ne_of_lt (Finset.mem_Ioi.mp hj)
    exact pow_ne_zero 2 (one_sub_aiNode_mul_ne_zero hpn hn1 hζ fun ⟨h1, h2⟩ => hij (h1.trans h2.symm))
  have hnum_ne0 :
      (∏ i : Fin (n + 1), ∏ j ∈ Finset.Ioi i,
        (aiNode p n ζ j - aiNode p n ζ i) ^ 2) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    have hij : i ≠ j := ne_of_lt (Finset.mem_Ioi.mp hj)
    exact pow_ne_zero 2 (sub_ne_zero.mpr fun h => hij (aiNode_injective hpn hn1 hζ h.symm))
  have hlam_pow :
      (lambdaVal p n ζ) ^ (n + 1) =
        (gaussTau p ζ) ^ (n + 1) * (DeltaVal p n ζ) ^ (2 * n + 2) := by
    unfold lambdaVal
    rw [mul_pow, mul_pow, ← pow_mul (DeltaVal p n ζ) 2 (n + 1)]
    have hc2_np1 : (chiK (CycloField p) p 2) ^ (n + 1) = 1 := by
      rw [← h2m, pow_mul, hc2_sq, one_pow]
    rw [hc2_np1, one_mul, show 2 * (n + 1) = 2 * n + 2 by ring]
  have hGDV_eq_lamK :
      ((GDVInvMat p n ζ).det) ^ 2 = (lambdaVal p n ζ) ^ (n + 1) * (KMat p n ζ).det := by
    rw [GDVInvMat_det_sq hpn hn1 hζ, hK_det, hlam_pow]
    rw [← mul_div_assoc, eq_div_iff hden_ne0]
    calc
      (DeltaVal p n ζ) ^ 2 *
          ((∏ i : Fin (n + 1), ∏ j ∈ Finset.Ioi i, (aiNode p n ζ j - aiNode p n ζ i) ^ 2) *
            (∏ i : Fin (n + 1), ∏ j ∈ Finset.Ioi i, (aiNode p n ζ j + aiNode p n ζ i) ^ 2)) *
          (∏ i : Fin (n + 1), ∏ j ∈ Finset.Ioi i, (1 - aiNode p n ζ i * aiNode p n ζ j) ^ 2)
          = (DeltaVal p n ζ) ^ 2 *
              ((∏ i : Fin (n + 1), ∏ j ∈ Finset.Ioi i, (aiNode p n ζ j + aiNode p n ζ i) ^ 2) *
                (∏ i : Fin (n + 1), ∏ j ∈ Finset.Ioi i, (1 - aiNode p n ζ i * aiNode p n ζ j) ^ 2)) *
              (∏ i : Fin (n + 1), ∏ j ∈ Finset.Ioi i, (aiNode p n ζ j - aiNode p n ζ i) ^ 2) := by
            ring
      _ = (gaussTau p ζ) ^ (n + 1) * (DeltaVal p n ζ) ^ (2 * n + 2) *
            (∏ i : Fin (n + 1), ∏ j ∈ Finset.Ioi i, (aiNode p n ζ j - aiNode p n ζ i) ^ 2) := by
            rw [hQ3]
            congr 1
            rw [pow_add (DeltaVal p n ζ) (2 * n) 2]; ring
  have hfac_det := congrArg Matrix.det (GDVInv_Ep_GDVInvT_mod3 hpn hn1 hp3 hζ)
  have hmap_Ep : (Ep ℚ p n).map (Rat.castHom (CycloField p)) = Ep (CycloField p) p n := by
    ext i j; simp [Ep, chiK]
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Fintype.card_fin,
    ← hmap_Ep, map_rat_det] at hfac_det
  have hfac_det' :
      ((GDVInvMat p n ζ).det) ^ 2 * ((Ep ℚ p n).det : CycloField p) =
        ((GDVInvMat p n ζ).det) ^ 2 * 1 := by
    calc
      ((GDVInvMat p n ζ).det) ^ 2 * ((Ep ℚ p n).det : CycloField p)
          = (GDVInvMat p n ζ).det * ((Ep ℚ p n).det : CycloField p) * (GDVInvMat p n ζ).det := by ring
      _ = (lambdaVal p n ζ) ^ (n + 1) * (KMat p n ζ).det := hfac_det
      _ = ((GDVInvMat p n ζ).det) ^ 2 * 1 := by rw [hGDV_eq_lamK, mul_one]
  have hK_ne0 : (KMat p n ζ).det ≠ 0 := by
    rw [hK_det]; exact div_ne_zero hnum_ne0 hden_ne0
  have hGDV_sq_ne0 : ((GDVInvMat p n ζ).det) ^ 2 ≠ 0 := by
    rw [hGDV_eq_lamK]
    exact mul_ne_zero (pow_ne_zero (n + 1) (lambdaVal_ne_zero hpn hn1 hζ)) hK_ne0
  have hEp1 := mul_left_cancel₀ hGDV_sq_ne0 hfac_det'
  exact Rat.cast_injective (α := CycloField p) (by simpa using hEp1)

/-- **Maxim Vsemirnov's 2013 Theorem (`p ≡ 1 mod 4`) — Unconditional**:
`(Ep ℚ p n).det = -apPrimeCyclo p` for every prime `p = 2n + 1 ≡ 1 (mod 4)` (`n ≥ 2`). -/
theorem vsemirnov_det_Ep_mod1 {p n : ℕ} [Fact p.Prime]
    (hpn : p = 2 * n + 1) (hn : 2 ≤ n) (hp1 : p % 4 = 1) :
    (Ep ℚ p n).det = -apPrimeCyclo p := by
  have : CharZero (CycloField p) := inferInstance
  let ζ := cycloZeta p
  have hζ : IsPrimitiveRoot ζ p := cycloZeta_isPrimitiveRoot p
  have hn1 : 1 ≤ n := by omega
  rcases (⟨n / 2, by omega⟩ : ∃ m : ℕ, n = 2 * m) with ⟨m, hm_eq⟩
  have hε1 : (-1 : CycloField p) ^ n = 1 := by
    rw [hm_eq, pow_mul, neg_one_sq, one_pow]
  have hτ0 : gaussTau p ζ ≠ 0 := gaussTau_ne_zero hpn hζ
  have hτ2 : (gaussTau p ζ) ^ 2 = (p : CycloField p) := by
    have h := gaussTau_sq hpn hζ; rw [hε1, one_mul] at h; exact h
  -- Step 1: Compute `(KtildeMat p n ζ).det` via `augmented_symm_cauchy_det`
  have hKt_det :
      (KtildeMat p n ζ).det =
        (-1 : CycloField p) ^ (n * (n + 1) / 2) *
          (∏ i : Fin (n + 1), ∏ j ∈ Finset.Ioi i, (aiNode p n ζ j - aiNode p n ζ i) ^ 2) /
          (∏ k : Fin n, ∏ l : Fin n, (1 + aiNode p n ζ k.succ * aiNode p n ζ l.succ)) :=
    augmented_symm_cauchy_det (aiNode p n ζ) (aiNode_zero p n ζ)
      (one_add_aiNode_mul_ne_zero hpn hn1 hζ)
  -- Step 2: Compute `(KPlusMat p n ζ).det = (KtildeMat p n ζ).det * (-apPrimeCyclo p * η')`
  rcases apPrimeCyclo_bpPrimeCyclo_props hpn hn hp1 with
    ⟨hpell', hap'_ne0, _, _, hD1_ratio⟩
  unfold ToeplitzD1RatioMod1 at hD1_ratio
  let η' : CycloField p :=
    (apPrimeCyclo p : CycloField p) + (bpPrimeCyclo p : CycloField p) * gaussTau p ζ
  have hpellE :
      (apPrimeCyclo p : CycloField p) ^ 2 -
        (p : CycloField p) * (bpPrimeCyclo p : CycloField p) ^ 2 = -1 := by
    exact_mod_cast hpell'
  have hbp2_p : (bpPrimeCyclo p : CycloField p) ^ 2 * (p : CycloField p) =
      (apPrimeCyclo p : CycloField p) ^ 2 + 1 := by
    linear_combination -hpellE
  have hnorm_η' :
      ((bpPrimeCyclo p : CycloField p) * gaussTau p ζ - (apPrimeCyclo p : CycloField p)) * η' = 1 := by
    dsimp [η']
    calc
      ((bpPrimeCyclo p : CycloField p) * gaussTau p ζ - (apPrimeCyclo p : CycloField p)) *
          ((apPrimeCyclo p : CycloField p) + (bpPrimeCyclo p : CycloField p) * gaussTau p ζ)
          = (bpPrimeCyclo p : CycloField p) ^ 2 * (gaussTau p ζ) ^ 2 -
              (apPrimeCyclo p : CycloField p) ^ 2 := by ring
      _ = 1 := by rw [hτ2, hbp2_p]; ring
  have hη'_ne0 : η' ≠ 0 := fun h0 => by rw [h0, mul_zero] at hnorm_η'; exact zero_ne_one hnorm_η'
  have hm1_D1_ne : (D1Poly p n ζ).eval (-1) ≠ 0 := D1Poly_eval_neg_one_ne_zero hpn hn1 hζ
  have hratio_η' : (D1Poly p n ζ).eval 1 / (D1Poly p n ζ).eval (-1) = η' := by
    change (D1Poly p n (cycloZeta p)).eval 1 / (D1Poly p n (cycloZeta p)).eval (-1) = η'
    rw [hD1_ratio]
    exact mul_div_cancel_right₀ η' hm1_D1_ne
  have hδ_Kt : 1 - (1 : CycloField p) * KtildeInvMat hpn hn1 hp1 ζ 0 0 =
      -(apPrimeCyclo p : CycloField p) * η' := by
    rw [one_mul, KtildeInvMat_zero_zero hpn hn1 hp1 hζ, hratio_η']
    have hη'2 : η' ^ 2 = 1 + 2 * (apPrimeCyclo p : CycloField p) * η' := by
      dsimp [η']
      calc
        ((apPrimeCyclo p : CycloField p) + (bpPrimeCyclo p : CycloField p) * gaussTau p ζ) ^ 2
            = (apPrimeCyclo p : CycloField p) ^ 2 +
                (bpPrimeCyclo p : CycloField p) ^ 2 * (gaussTau p ζ) ^ 2 +
                2 * (apPrimeCyclo p : CycloField p) * (bpPrimeCyclo p : CycloField p) * gaussTau p ζ := by
              ring
        _ = 1 + 2 * (apPrimeCyclo p : CycloField p) *
              ((apPrimeCyclo p : CycloField p) + (bpPrimeCyclo p : CycloField p) * gaussTau p ζ) := by
            rw [hτ2, hbp2_p]; ring
    rw [hη'2]; ring
  have hδ_Kt_ne : 1 - (1 : CycloField p) * KtildeInvMat hpn hn1 hp1 ζ 0 0 ≠ 0 := by
    rw [hδ_Kt]
    exact mul_ne_zero (neg_ne_zero.mpr (Rat.cast_ne_zero.mpr hap'_ne0)) hη'_ne0
  have hKPlus_decomp :
      (1 : CycloField p) • KPlusMat p n ζ =
        KtildeMat p n ζ -
          (1 : CycloField p) • outerMat (Pi.single 0 (1 : CycloField p)) (Pi.single 0 1) := by
    rw [one_smul, one_smul, KPlusMat_eq_KtildeMat_sub_e0]
  have hKPlus_det :
      (KPlusMat p n ζ).det =
        (KtildeMat p n ζ).det * (-(apPrimeCyclo p : CycloField p) * η') := by
    have hsm := (sherman_morrison_e0 (KtildeMat p n ζ) (KtildeInvMat hpn hn1 hp1 ζ)
      (KPlusMat p n ζ) 1 1 one_ne_zero (KtildeInvMat_mul_KtildeMat hpn hn1 hp1 hζ)
      (KtildeInvMat_transpose hpn hn1 hp1 hζ) hKPlus_decomp hδ_Kt_ne).2.1
    rwa [one_smul, hδ_Kt] at hsm
  -- Step 3: Evaluate `Pi1 = ∏_{k : Fin n} ∏_{t ≠ 0} (1 + α(k+1) α(t))` in two ways
  let Pi1 : CycloField p :=
    ∏ k : Fin n, ∏ t ∈ Finset.univ.erase (0 : ZMod p),
      (1 + alphaMod p ((k.val + 1 : ℕ) : ZMod p) * alphaMod p t)
  have hDelta_no0 : ∏ l : Fin n, aiNode p n ζ l.succ = DeltaVal p n ζ := by
    unfold DeltaVal; rw [Fin.prod_univ_succ, aiNode_zero, one_mul]
  -- Way A: Quadrant split of `Pi1`
  have hPi1_quad :
      (DeltaVal p n ζ) ^ n * Pi1 =
        (2 : CycloField p) ^ n * DeltaVal p n ζ *
          (∏ k : Fin n, ∏ l ∈ Finset.Ioi k,
            (aiNode p n ζ l.succ + aiNode p n ζ k.succ) ^ 2) *
          (∏ k : Fin n, ∏ l : Fin n,
            (1 + aiNode p n ζ k.succ * aiNode p n ζ l.succ)) := by
    dsimp [Pi1]
    have hrow : ∀ k : Fin n,
        DeltaVal p n ζ *
          (∏ t ∈ Finset.univ.erase (0 : ZMod p),
            (1 + alphaMod p ((k.val + 1 : ℕ) : ZMod p) * alphaMod p t)) =
          (∏ l : Fin n, (1 + aiNode p n ζ k.succ * aiNode p n ζ l.succ)) *
            (∏ l : Fin n, (aiNode p n ζ k.succ + aiNode p n ζ l.succ)) := by
      intro k
      rw [prod_zmod_erase_zero_eq_fin_split hpn, ← hDelta_no0, alphaMod_fin_succ hpn k]
      have hneg_q :
          (∏ l : Fin n, aiNode p n ζ l.succ) *
            (∏ l : Fin n, (1 + aiNode p n ζ k.succ * alphaMod p (-((l.val + 1 : ℕ) : ZMod p)))) =
            ∏ l : Fin n, (aiNode p n ζ k.succ + aiNode p n ζ l.succ) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun l _ => ?_
        rw [alphaMod_neg_fin_succ hpn l, hε1, one_mul]
        have hal0 := aiNode_ne_zero hpn hn1 hζ l.succ
        dsimp only [ζ] at hal0 ⊢
        field_simp [hal0]; ring
      have hpos_q :
          (∏ l : Fin n, (1 + aiNode p n ζ k.succ * alphaMod p ((l.val + 1 : ℕ) : ZMod p))) =
            ∏ l : Fin n, (1 + aiNode p n ζ k.succ * aiNode p n ζ l.succ) :=
        Finset.prod_congr rfl fun l _ => by rw [alphaMod_fin_succ hpn l]
      rw [hpos_q, ← mul_assoc, mul_comm (∏ l : Fin n, aiNode p n ζ l.succ), mul_assoc, hneg_q]
    have hcard_n : (DeltaVal p n ζ) ^ n = ∏ _k : Fin n, DeltaVal p n ζ := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hcard_n, ← Finset.prod_mul_distrib, Finset.prod_congr rfl (fun k _ => hrow k),
      Finset.prod_mul_distrib]
    have hfull_add := (diag_mul_upper_sq_eq_full_prod n
      (fun k l => aiNode p n ζ k.succ + aiNode p n ζ l.succ)
      (fun k l => add_comm _ _)).symm
    have hdiag_add : (∏ k : Fin n, (aiNode p n ζ k.succ + aiNode p n ζ k.succ)) =
        (2 : CycloField p) ^ n * DeltaVal p n ζ := by
      conv_lhs => arg 2; ext k; rw [← two_mul]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        hDelta_no0]
    have hupper_add_comm :
        (∏ k : Fin n, ∏ l ∈ Finset.Ioi k, (aiNode p n ζ k.succ + aiNode p n ζ l.succ) ^ 2) =
          ∏ k : Fin n, ∏ l ∈ Finset.Ioi k, (aiNode p n ζ l.succ + aiNode p n ζ k.succ) ^ 2 :=
      Finset.prod_congr rfl fun k _ => Finset.prod_congr rfl fun l _ => by ring
    rw [hdiag_add, hupper_add_comm] at hfull_add
    rw [hfull_add]
    ring
  -- Way B: Reindex `t = (k+1) * c` and apply `prod_half_one_add_zeta` / `prod_half_one_sub_zeta`
  have hPi1_eval :
      Pi1 = (2 : CycloField p) ^ n * (gaussTau p ζ) ^ n * (DeltaVal p n ζ) ^ n := by
    dsimp [Pi1]
    have hreidx_c : ∀ k : Fin n,
        (∏ t ∈ Finset.univ.erase (0 : ZMod p),
          (1 + alphaMod p ((k.val + 1 : ℕ) : ZMod p) * alphaMod p t)) =
        ∏ c ∈ Finset.univ.erase (0 : ZMod p),
          (1 + chiMod (CycloField p) p c *
            zetaMod p ζ (((k.val + 1 : ℕ) : ZMod p) * (1 + c))) := by
      intro k
      have hk0 : ((k.val + 1 : ℕ) : ZMod p) ≠ 0 := by
        intro h0
        have := k.isLt
        have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ p).mp h0)
        omega
      let ku : (ZMod p)ˣ := Units.mk0 _ hk0
      have hku_inv : ((k.val + 1 : ℕ) : ZMod p) * ((ku⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := by
        change (ku : ZMod p) * ((ku⁻¹ : (ZMod p)ˣ) : ZMod p) = 1
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      symm
      refine Finset.prod_bij (fun c _ => ((k.val + 1 : ℕ) : ZMod p) * c) ?_ ?_ ?_ ?_
      · intro c hc
        exact Finset.mem_erase.mpr ⟨mul_ne_zero hk0 (Finset.ne_of_mem_erase hc), Finset.mem_univ _⟩
      · intro c₁ _ c₂ _ h; exact mul_left_cancel₀ hk0 h
      · intro t ht
        refine ⟨((ku⁻¹ : (ZMod p)ˣ) : ZMod p) * t,
          Finset.mem_erase.mpr ⟨mul_ne_zero (Units.ne_zero _) (Finset.ne_of_mem_erase ht),
            Finset.mem_univ _⟩,
          by rw [← mul_assoc, hku_inv, one_mul]⟩
      · intro c _
        unfold alphaMod
        have hchi : chiMod (CycloField p) p ((k.val + 1 : ℕ) : ZMod p) *
            chiMod (CycloField p) p (((k.val + 1 : ℕ) : ZMod p) * c) =
            chiMod (CycloField p) p c := by
          rw [chiMod_mul, ← mul_assoc, chiMod_sq_one hk0, one_mul]
        have hz : zetaMod p ζ ((k.val + 1 : ℕ) : ZMod p) *
            zetaMod p ζ (((k.val + 1 : ℕ) : ZMod p) * c) =
            zetaMod p ζ (((k.val + 1 : ℕ) : ZMod p) * (1 + c)) := by
          rw [← zetaMod_add hζ]; congr 1; ring
        dsimp only [ζ] at hz ⊢
        rw [← hchi, ← hz]
        ring
    simp_rw [hreidx_c]
    rw [Finset.prod_comm]
    have hfin_to_Icc : ∀ c : ZMod p,
        (∏ k : Fin n,
          (1 + chiMod (CycloField p) p c *
            zetaMod p ζ (((k.val + 1 : ℕ) : ZMod p) * (1 + c)))) =
        ∏ i ∈ Finset.Icc 1 n,
          (1 + chiMod (CycloField p) p c * zetaMod p ζ ((i : ZMod p) * (1 + c))) := by
      intro c
      refine Finset.prod_bij (fun k _ => k.val + 1) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro k _; have := k.isLt; simp only [Finset.mem_Icc]; omega
      · intro k₁ _ k₂ _ h; ext; omega
      · intro i hi; rw [Finset.mem_Icc] at hi
        exact ⟨⟨i - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
    simp_rw [hfin_to_Icc]
    have hm1_mem_R : (-1 : ZMod p) ∈ resFinset p := by
      refine (mem_resFinset_iff p (-1)).mpr ⟨neg_ne_zero.mpr one_ne_zero, ?_⟩
      rw [chiMod_int_neg_one hpn, hm_eq, pow_mul, neg_one_sq, one_pow]
    have hm1_mem_er0 : (-1 : ZMod p) ∈ (Finset.univ : Finset (ZMod p)).erase 0 :=
      Finset.mem_erase.mpr ⟨neg_ne_zero.mpr one_ne_zero, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase _ _ hm1_mem_er0]
    have h_at_m1 :
        (∏ i ∈ Finset.Icc 1 n,
          (1 + chiMod (CycloField p) p (-1 : ZMod p) *
            zetaMod p ζ ((i : ZMod p) * (1 + (-1 : ZMod p))))) =
        (2 : CycloField p) ^ n := by
      rw [chiMod_neg_one hpn, hε1, add_neg_cancel]
      simp [zetaMod_zero, one_add_one_eq_two, Finset.prod_const,
        Nat.card_Icc, show n + 1 - 1 = n by omega]
    rw [h_at_m1]
    let S_half : ZMod p := ∑ k ∈ Finset.Icc 1 n, (k : ZMod p)
    let U' : Finset (ZMod p) := (Finset.univ.erase (0 : ZMod p)).erase (-1)
    have hU'_part : U' = ((resFinset p).erase (-1)) ∪ nonresFinset p := by
      ext c
      simp only [U', Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union]
      constructor
      · rintro ⟨hcm1, hc0⟩
        rcases chiMod_eq_one_or_neg_one p hc0 with h1 | hm1
        · exact Or.inl ⟨hcm1, (mem_resFinset_iff p c).mpr ⟨hc0, h1⟩⟩
        · exact Or.inr ((mem_nonresFinset_iff p c).mpr ⟨hc0, hm1⟩)
      · rintro (⟨hcm1, hr⟩ | hn')
        · exact ⟨hcm1, ((mem_resFinset_iff p c).mp hr).1⟩
        · rcases (mem_nonresFinset_iff p c).mp hn' with ⟨hc0, hm1⟩
          refine ⟨fun heq => ?_, hc0⟩
          rw [heq] at hm1
          have := ((mem_resFinset_iff p (-1)).mp hm1_mem_R).2
          omega
    have hU'_disj : Disjoint ((resFinset p).erase (-1)) (nonresFinset p) := by
      rw [Finset.disjoint_left]
      intro c hr hn'
      have h1 := ((mem_resFinset_iff p c).mp (Finset.mem_of_mem_erase hr)).2
      have hm1 := ((mem_nonresFinset_iff p c).mp hn').2
      omega
    have heval_R : ∀ c ∈ (resFinset p).erase (-1),
        (∏ i ∈ Finset.Icc 1 n,
          (1 + chiMod (CycloField p) p c * zetaMod p ζ ((i : ZMod p) * (1 + c)))) =
        chiK (CycloField p) p 2 *
          zetaMod p ζ ((2 : ZMod p)⁻¹ * (1 + c) * S_half) := by
      intro c hc
      have hcE : chiMod (CycloField p) p c = 1 :=
        chiMod_eq_one_of_mem_res (Finset.mem_of_mem_erase hc)
      have h1c_ne0 : 1 + c ≠ 0 := fun h0 =>
        (Finset.ne_of_mem_erase hc) (by linear_combination h0)
      simp_rw [hcE, one_mul]
      exact prod_half_one_add_zeta hpn hn1 h1c_ne0
    have heval_N : ∀ c ∈ nonresFinset p,
        (∏ i ∈ Finset.Icc 1 n,
          (1 + chiMod (CycloField p) p c * zetaMod p ζ ((i : ZMod p) * (1 + c)))) =
        (chiMod (CycloField p) p (1 + c) * gaussTau p ζ) *
          zetaMod p ζ ((2 : ZMod p)⁻¹ * (1 + c) * S_half) := by
      intro c hc
      have hcE : chiMod (CycloField p) p c = -1 := chiMod_eq_neg_one_of_mem_nonres hc
      have h1c_ne0 : 1 + c ≠ 0 := by
        intro h0
        have hcm1 : c = -1 := by linear_combination h0
        have hm1 := ((mem_nonresFinset_iff p c).mp hc).2
        have h1 := ((mem_resFinset_iff p (-1)).mp hm1_mem_R).2
        rw [hcm1] at hm1; omega
      simp_rw [hcE, neg_one_mul, ← sub_eq_add_neg]
      exact prod_half_one_sub_zeta hpn hn1 h1c_ne0
    change (2 : CycloField p) ^ n *
        (∏ c ∈ U', ∏ i ∈ Finset.Icc 1 n,
          (1 + chiMod (CycloField p) p c * zetaMod p ζ ((i : ZMod p) * (1 + c)))) = _
    have hphase_split :
        (∏ c ∈ U', ∏ i ∈ Finset.Icc 1 n,
          (1 + chiMod (CycloField p) p c * zetaMod p ζ ((i : ZMod p) * (1 + c)))) =
        ((∏ _c ∈ (resFinset p).erase (-1), chiK (CycloField p) p 2) *
          (∏ c ∈ nonresFinset p, (chiMod (CycloField p) p (1 + c) * gaussTau p ζ))) *
          (∏ c ∈ U', zetaMod p ζ ((2 : ZMod p)⁻¹ * (1 + c) * S_half)) := by
      rw [hU'_part, Finset.prod_union hU'_disj, Finset.prod_union hU'_disj,
        Finset.prod_congr rfl heval_R, Finset.prod_congr rfl heval_N,
        Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      ring
    rw [hphase_split]
    have hc2_sq : (chiK (CycloField p) p 2) ^ 2 = 1 := by
      rw [sq]; exact chiK_two_sq (CycloField p) p (by omega : 2 < p)
    have hphase_val :
        (∏ c ∈ U', zetaMod p ζ ((2 : ZMod p)⁻¹ * (1 + c) * S_half)) =
          (DeltaVal p n ζ) ^ n := by
      dsimp [U', S_half]
      rw [prod_zeta_phase_over_units_erase_neg_one hpn hn1]
      have hDelta : DeltaVal p n ζ =
          chiK (CycloField p) p 2 * ∏ k ∈ Finset.Icc 1 n, ζ ^ k := by
        rw [DeltaVal_eq_prod_chi_mul_prod_pow hpn]
        congr 1
        have hint := (prod_half_legendreSym_mod1 hpn hp1).2.2
        have hcast := congrArg (Int.cast : ℤ → CycloField p) hint
        rw [Int.cast_prod] at hcast
        simpa [chiK] using hcast
      have hc2_n : (chiK (CycloField p) p 2) ^ n = 1 := by
        rw [hm_eq, pow_mul, hc2_sq, one_pow]
      rw [hDelta, mul_pow, hc2_n, one_mul]
    have hc2_odd :
        (∏ _c ∈ (resFinset p).erase (-1), chiK (CycloField p) p 2) =
          chiK (CycloField p) p 2 := by
      rw [Finset.prod_const, Finset.card_erase_of_mem hm1_mem_R, card_resFinset hpn]
      have hm1_pos : 1 ≤ m := by omega
      have h2m_sub : n - 1 = 2 * (m - 1) + 1 := by omega
      rw [h2m_sub, pow_add, pow_mul, hc2_sq, one_pow, one_mul, pow_one]
    rw [hphase_val, hc2_odd, Finset.prod_mul_distrib, Finset.prod_const,
      card_nonresFinset hpn, prod_chiMod_one_add_nonres_mod1 hpn hn1 hp1]
    calc
      (2 : CycloField p) ^ n *
          (chiK (CycloField p) p 2 * (chiK (CycloField p) p 2 * (gaussTau p ζ) ^ n) *
            (DeltaVal p n ζ) ^ n)
          = (chiK (CycloField p) p 2) ^ 2 *
              ((2 : CycloField p) ^ n * (gaussTau p ζ) ^ n * (DeltaVal p n ζ) ^ n) := by ring
      _ = _ := by rw [hc2_sq, one_mul]
  -- Step 4: Combine `hΠ1_quad`, `hΠ1_eval`, `GDVInvMat_det_sq`, `hKt_det`, `hKPlus_det`, and `GDVInv_Ep_GDVInvT_mod1`
  have hg1 := toeplitzG1Mod1_unconditional hpn hn1 hp1
  unfold ToeplitzG1Mod1 at hg1
  have hgp1_prod : ∏ l : Fin n, (1 - yiNode p n ζ l.succ) =
      (derivative (gPoly p n ζ)).eval 1 := by
    have hg0 := gLagrange_eval_yi p n ζ 0 0
    simp only [↓reduceIte, yiNode_zero] at hg0
    rw [← hg0]
    unfold gLagrange
    rw [Polynomial.eval_prod, prod_erase_zero_fin_succ]
    exact Finset.prod_congr rfl fun _ _ => by simp
  have hrow0_D1 :
      (∏ j ∈ Finset.Ioi (0 : Fin (n + 1)), (aiNode p n ζ j + aiNode p n ζ 0) ^ 2) =
        gaussTau p ζ * DeltaVal p n ζ * η' := by
    have hD1_one : (D1Poly p n ζ).eval 1 = ∏ l : Fin n, (1 + aiNode p n ζ l.succ) := by
      unfold D1Poly
      rw [Polynomial.eval_prod, prod_erase_zero_fin_succ]
      exact Finset.prod_congr rfl fun _ _ => by simp
    have hD1_m1 : (D1Poly p n ζ).eval (-1) = ∏ l : Fin n, (1 - aiNode p n ζ l.succ) := by
      unfold D1Poly
      rw [Polynomial.eval_prod, prod_erase_zero_fin_succ]
      exact Finset.prod_congr rfl fun _ _ => by simp [sub_eq_add_neg]
    have hD1_prod : (D1Poly p n ζ).eval 1 * (D1Poly p n ζ).eval (-1) =
        (derivative (gPoly p n ζ)).eval 1 := by
      rw [hD1_one, hD1_m1, ← Finset.prod_mul_distrib, ← hgp1_prod]
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [← aiNode_sq hpn ζ l.succ]; ring
    have hlhs_D1 :
        (∏ j ∈ Finset.Ioi (0 : Fin (n + 1)), (aiNode p n ζ j + aiNode p n ζ 0) ^ 2) =
          ((D1Poly p n ζ).eval 1) ^ 2 := by
      rw [Fin.Ioi_zero_eq_map, Finset.prod_map, hD1_one, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun l _ => by dsimp; rw [aiNode_zero]; ring
    rw [hlhs_D1]
    have hsq_eq : ((D1Poly p n ζ).eval 1) ^ 2 =
        ((D1Poly p n ζ).eval 1 * (D1Poly p n ζ).eval (-1)) *
          ((D1Poly p n ζ).eval 1 / (D1Poly p n ζ).eval (-1)) := by
      field_simp [hm1_D1_ne]
    rw [hsq_eq, hD1_prod, hratio_η']
    change (derivative (gPoly p n (cycloZeta p))).eval 1 * η' = _
    rw [hg1]
  have hsign_np1 : (-1 : CycloField p) ^ (n * (n + 1) / 2) = chiK (CycloField p) p 2 := by
    have hdiv : n * (n + 1) / 2 = 2 * (m * m) + m := by
      have : n * (n + 1) = 2 * (2 * (m * m) + m) := by rw [hm_eq]; ring
      rw [this, Nat.mul_div_right _ (by decide : 0 < 2)]
    rw [hdiv, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
    unfold chiK
    rw [legendreSym_two_mod1 hpn hp1, show n / 2 = m by omega]
    push_cast; rfl
  have hc2_sq : (chiK (CycloField p) p 2) ^ 2 = 1 := by
    rw [sq]; exact chiK_two_sq (CycloField p) p (by omega : 2 < p)
  have hQ1 :
      (∏ k : Fin n, ∏ l ∈ Finset.Ioi k, (aiNode p n ζ l.succ + aiNode p n ζ k.succ) ^ 2) *
        (∏ k : Fin n, ∏ l : Fin n, (1 + aiNode p n ζ k.succ * aiNode p n ζ l.succ)) =
      (gaussTau p ζ) ^ n * (DeltaVal p n ζ) ^ (2 * n - 1) := by
    have h2Δ_ne : (2 : CycloField p) ^ n * DeltaVal p n ζ ≠ 0 :=
      mul_ne_zero (pow_ne_zero n two_ne_zero) (DeltaVal_ne_zero hpn hn1 hζ)
    apply mul_left_cancel₀ h2Δ_ne
    have hpow_Δ : DeltaVal p n ζ * (DeltaVal p n ζ) ^ (2 * n - 1) =
        (DeltaVal p n ζ) ^ n * (DeltaVal p n ζ) ^ n := by
      rw [← pow_succ', ← pow_add, show 2 * n - 1 + 1 = n + n by omega]
    calc
      (2 : CycloField p) ^ n * DeltaVal p n ζ *
          ((∏ k : Fin n, ∏ l ∈ Finset.Ioi k, (aiNode p n ζ l.succ + aiNode p n ζ k.succ) ^ 2) *
            (∏ k : Fin n, ∏ l : Fin n, (1 + aiNode p n ζ k.succ * aiNode p n ζ l.succ)))
          = (DeltaVal p n ζ) ^ n * Pi1 := by linear_combination -hPi1_quad
      _ = (2 : CycloField p) ^ n * (gaussTau p ζ) ^ n *
            ((DeltaVal p n ζ) ^ n * (DeltaVal p n ζ) ^ n) := by
          rw [hPi1_eval]; ring
      _ = (2 : CycloField p) ^ n * DeltaVal p n ζ *
            ((gaussTau p ζ) ^ n * (DeltaVal p n ζ) ^ (2 * n - 1)) := by
          rw [← hpow_Δ]; ring
  have hden_ne0 :
      (∏ k : Fin n, ∏ l : Fin n, (1 + aiNode p n ζ k.succ * aiNode p n ζ l.succ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => Finset.prod_ne_zero_iff.mpr fun l _ =>
      one_add_aiNode_mul_ne_zero hpn hn1 hζ k.succ l.succ
  have hlam_pow :
      (lambdaVal p n ζ) ^ (n + 1) =
        chiK (CycloField p) p 2 * (gaussTau p ζ) ^ (n + 1) * (DeltaVal p n ζ) ^ (2 * n + 2) := by
    unfold lambdaVal
    rw [mul_pow, mul_pow, ← pow_mul (DeltaVal p n ζ) 2 (n + 1),
      show 2 * (n + 1) = 2 * n + 2 by ring]
    have hc2_np1 : (chiK (CycloField p) p 2) ^ (n + 1) = chiK (CycloField p) p 2 := by
      rw [hm_eq, pow_add, pow_mul, hc2_sq, one_pow, one_mul, pow_one]
    rw [hc2_np1]
  have hGDV_eq_lamKt :
      ((GDVInvMat p n ζ).det) ^ 2 =
        (lambdaVal p n ζ) ^ (n + 1) * η' * (KtildeMat p n ζ).det := by
    rw [GDVInvMat_det_sq hpn hn1 hζ, hKt_det, hsign_np1, hlam_pow]
    rw [← mul_div_assoc, eq_div_iff hden_ne0]
    have hsplit_add :
        (∏ i : Fin (n + 1), ∏ j ∈ Finset.Ioi i, (aiNode p n ζ j + aiNode p n ζ i) ^ 2) =
          (gaussTau p ζ * DeltaVal p n ζ * η') *
            (∏ k : Fin n, ∏ l ∈ Finset.Ioi k, (aiNode p n ζ l.succ + aiNode p n ζ k.succ) ^ 2) := by
      rw [Fin.prod_univ_succ, hrow0_D1]
      congr 1
      refine Finset.prod_congr rfl fun k _ => by rw [Fin.prod_Ioi_succ]
    rw [hsplit_add]
    have hΔ_exp :
        (DeltaVal p n ζ) ^ 2 * DeltaVal p n ζ * (DeltaVal p n ζ) ^ (2 * n - 1) =
          (DeltaVal p n ζ) ^ (2 * n + 2) := by
      rw [← pow_succ, ← pow_add, show 2 + 1 + (2 * n - 1) = 2 * n + 2 by omega]
    calc
      (DeltaVal p n ζ) ^ 2 *
          ((∏ i : Fin (n + 1), ∏ j ∈ Finset.Ioi i, (aiNode p n ζ j - aiNode p n ζ i) ^ 2) *
            (gaussTau p ζ * DeltaVal p n ζ * η' *
              ∏ k : Fin n, ∏ l ∈ Finset.Ioi k, (aiNode p n ζ l.succ + aiNode p n ζ k.succ) ^ 2)) *
          (∏ k : Fin n, ∏ l : Fin n, (1 + aiNode p n ζ k.succ * aiNode p n ζ l.succ))
          = ((DeltaVal p n ζ) ^ 2 * DeltaVal p n ζ * gaussTau p ζ * η') *
              ((∏ k : Fin n, ∏ l ∈ Finset.Ioi k, (aiNode p n ζ l.succ + aiNode p n ζ k.succ) ^ 2) *
                (∏ k : Fin n, ∏ l : Fin n, (1 + aiNode p n ζ k.succ * aiNode p n ζ l.succ))) *
              (∏ i : Fin (n + 1), ∏ j ∈ Finset.Ioi i, (aiNode p n ζ j - aiNode p n ζ i) ^ 2) := by
            ring
      _ = (chiK (CycloField p) p 2) ^ 2 *
            (gaussTau p ζ * (gaussTau p ζ) ^ n) *
            ((DeltaVal p n ζ) ^ 2 * DeltaVal p n ζ * (DeltaVal p n ζ) ^ (2 * n - 1)) * η' *
            (∏ i : Fin (n + 1), ∏ j ∈ Finset.Ioi i, (aiNode p n ζ j - aiNode p n ζ i) ^ 2) := by
            rw [hQ1, hc2_sq, one_mul]; ring
      _ = _ := by rw [← pow_succ', hΔ_exp]; ring
  have hfac_det := congrArg Matrix.det (GDVInv_Ep_GDVInvT_mod1 hpn hn1 hp1 hζ)
  have hmap_Ep : (Ep ℚ p n).map (Rat.castHom (CycloField p)) = Ep (CycloField p) p n := by
    ext i j; simp [Ep, chiK]
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Fintype.card_fin,
    ← hmap_Ep, map_rat_det] at hfac_det
  have hKt_ne0 : (KtildeMat p n ζ).det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det (KtildeMat_mul_KtildeInvMat hpn hn1 hp1 hζ)
    rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at h1
    exact zero_ne_one h1
  have hGDV_sq_ne0 : ((GDVInvMat p n ζ).det) ^ 2 ≠ 0 := by
    rw [hGDV_eq_lamKt]
    exact mul_ne_zero
      (mul_ne_zero (pow_ne_zero (n + 1) (lambdaVal_ne_zero hpn hn1 hζ)) hη'_ne0)
      hKt_ne0
  have hfac_det' :
      ((GDVInvMat p n ζ).det) ^ 2 * ((Ep ℚ p n).det : CycloField p) =
        ((GDVInvMat p n ζ).det) ^ 2 * (-(apPrimeCyclo p : CycloField p)) := by
    have hrhs : (lambdaVal p n ζ) ^ (n + 1) * (KPlusMat p n ζ).det =
        ((GDVInvMat p n ζ).det) ^ 2 * (-(apPrimeCyclo p : CycloField p)) := by
      rw [hKPlus_det, hGDV_eq_lamKt]; ring
    rw [← hrhs, ← hfac_det]; ring
  have hEp1 := mul_left_cancel₀ hGDV_sq_ne0 hfac_det'
  exact Rat.cast_injective (α := CycloField p) (by simpa using hEp1)

end VsemirnovDetEp

/-! ## Section 4: Canonical Unconditional Inhabitants of All Four Bridges -/

section UnconditionalBridgeInstances

/-- Unconditional inhabitant of `HankelBridgeMod3 p n` for every prime `p = 2n + 1 ≡ 3 (mod 4)` (`n ≥ 2`). -/
noncomputable def hankelBridgeMod3_unconditional {p n : ℕ} [Fact p.Prime]
    (hpn : p = 2 * n + 1) (hn : 2 ≤ n) (hp3 : p % 4 = 3) : HankelBridgeMod3 p n where
  hpn := hpn
  hn := hn
  hp_mod := hp3
  etap := etaP p n
  hetap_sq := etaP_sq hpn
  hFp1 := F_poly_deriv_eval_one_mod3_unconditional hpn hn hp3
  hdetHp := chapman_det_Hp_mod3 hpn hn hp3

/-- Unconditional inhabitant of `ToeplitzBridgeMod3 p n` for every prime `p = 2n + 1 ≡ 3 (mod 4)` (`n ≥ 2`). -/
noncomputable def toeplitzBridgeMod3_unconditional {p n : ℕ} [Fact p.Prime]
    (hpn : p = 2 * n + 1) (hn : 2 ≤ n) (hp3 : p % 4 = 3) : ToeplitzBridgeMod3 p n where
  hpn := hpn
  hn := hn
  hp_mod := hp3
  etap := etaP p n
  hetap_sq := etaP_sq hpn
  hg1 := toeplitzG1Mod3_unconditional hpn (by omega : 1 ≤ n)
  hdetEp := vsemirnov_det_Ep_mod3 hpn hn hp3

/-- Unconditional inhabitant of `HankelBridgeMod1 p n` for every prime `p = 2n + 1 ≡ 1 (mod 4)` (`n ≥ 2`). -/
noncomputable def hankelBridgeMod1_unconditional {p n : ℕ} [Fact p.Prime]
    (hpn : p = 2 * n + 1) (hn : 2 ≤ n) (hp1 : p % 4 = 1) : HankelBridgeMod1 p n where
  hpn := hpn
  hn := hn
  hp_mod := hp1
  ap := apCyclo p
  bp := bpCyclo p
  hap := (apCyclo_bpCyclo_props hpn hn hp1).2.1
  hbp := (apCyclo_bpCyclo_props hpn hn hp1).2.2
  hpell := (epsCyclo_decomp_and_pell hpn hp1).2.2.1
  hFp1 := (epsCyclo_decomp_and_pell hpn hp1).2.2.2
  hdetHp := chapman_det_Hp_mod1 hpn hn hp1

/-- Unconditional inhabitant of `ToeplitzBridgeMod1 p n` for every prime `p = 2n + 1 ≡ 1 (mod 4)` (`n ≥ 2`). -/
noncomputable def toeplitzBridgeMod1_unconditional {p n : ℕ} [Fact p.Prime]
    (hpn : p = 2 * n + 1) (hn : 2 ≤ n) (hp1 : p % 4 = 1) : ToeplitzBridgeMod1 p n where
  hpn := hpn
  hn := hn
  hp_mod := hp1
  ap' := apPrimeCyclo p
  bp' := bpPrimeCyclo p
  hap' := (apPrimeCyclo_bpPrimeCyclo_props hpn hn hp1).2.1
  hbp' := (apPrimeCyclo_bpPrimeCyclo_props hpn hn hp1).2.2.1
  hpell' := (apPrimeCyclo_bpPrimeCyclo_props hpn hn hp1).1
  hg1 := toeplitzG1Mod1_unconditional hpn (by omega : 1 ≤ n) hp1
  heta' := (apPrimeCyclo_bpPrimeCyclo_props hpn hn hp1).2.2.2.2
  hdetEp := vsemirnov_det_Ep_mod1 hpn hn hp1

end UnconditionalBridgeInstances

end

end LegendreDeterminants
