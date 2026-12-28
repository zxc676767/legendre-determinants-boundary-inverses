module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Legendre-Symbol Master Matrices and Arithmetic Invariants

This module defines the genuine Legendre-symbol matrices over `ℚ` (and general commutative rings `K`)
studied in the paper:
* Master `(n + 1) × (n + 1)` matrices `Hp`, `HpM1`, and `Ep` (`p = 2n + 1 > 3` prime);
* Four-variable multilinear perturbed Hankel and Toeplitz matrices `PhiPlus` (`Φ_c⁺`) and `PhiMinus` (`Φ_c⁻`);
* Row-modified Toeplitz matrix `RenSunMatrix` (`C_p(x)`) of Ren and Sun (`arXiv:2507.18589`);

and formally proves:
1. Character multiplicativity, periodicity modulo `p`, parity `χ(-a) = (-1)^n χ(a)`, symmetry/skew-symmetry
   of `Hp`, `HpM1`, `Ep`, and the exact column identities `Hp *ᵥ e_0 = u`, `HpM1 *ᵥ e_1 = u`, `Ep *ᵥ e_0 = u`;
2. Strict positivity `D_p = p b_p - 2 a_p > 0` (`Theorem 1.2(B)`);
3. Integrality and strict positivity `n_p ∈ ℤ` and `n_p ≥ 1` of Sun's constant
   `n_p = (p(p-1)b_p - 2(p-3)a_p - 4) / 4` (`Theorem 1.7`, eq. `(1.20)`);
4. Integrality `a_p', b_p', d_p ∈ ℤ` of `(a_p', b_p')` and Ren–Sun's constant
   `d_p = ((p+1)/2) a_p' - p b_p'` (`Theorem 1.9`, eq. `(1.22)`);
5. Dirichlet's half-interval character sum identity
   `(2 - χ(2)) ∑_{k=1}^{p-1} k χ(k) = -p ∑_{i=1}^n χ(i)` for `p ≡ 3 (mod 4)`.
-/

namespace LegendreDeterminants

open Matrix BigOperators

section LegendreCharacters

/-- Integer-valued Legendre symbol `(a / p)`. -/
def chi (p : ℕ) [Fact p.Prime] (a : ℤ) : ℤ :=
  legendreSym p a

/-- Ring-valued Legendre symbol `(a / p)` cast into `K`. -/
def chiK (K : Type*) [CommRing K] (p : ℕ) [Fact p.Prime] (a : ℤ) : K :=
  (legendreSym p a : K)

@[simp]
lemma chiK_zero (K : Type*) [CommRing K] (p : ℕ) [Fact p.Prime] :
    chiK K p 0 = 0 := by
  simp [chiK]

@[simp]
lemma chiK_one (K : Type*) [CommRing K] (p : ℕ) [Fact p.Prime] :
    chiK K p 1 = 1 := by
  simp [chiK]

lemma chiK_mul (K : Type*) [CommRing K] (p : ℕ) [Fact p.Prime] (a b : ℤ) :
    chiK K p (a * b) = chiK K p a * chiK K p b := by
  unfold chiK
  rw [legendreSym.mul]
  push_cast
  rfl

lemma chiK_mod (K : Type*) [CommRing K] (p : ℕ) [Fact p.Prime] (a b : ℤ)
    (h : (a : ZMod p) = (b : ZMod p)) :
    chiK K p a = chiK K p b := by
  unfold chiK legendreSym
  rw [h]

lemma chiK_add_p (K : Type*) [CommRing K] (p : ℕ) [Fact p.Prime] (a : ℤ) :
    chiK K p (a + p) = chiK K p a := by
  apply chiK_mod
  simp

lemma chiK_sub_p (K : Type*) [CommRing K] (p : ℕ) [Fact p.Prime] (a : ℤ) :
    chiK K p (a - p) = chiK K p a := by
  apply chiK_mod
  simp

lemma chiK_eq_zero_of_dvd (K : Type*) [CommRing K] (p : ℕ) [Fact p.Prime] {a : ℤ}
    (h : (p : ℤ) ∣ a) :
    chiK K p a = 0 := by
  have hz : (a : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mpr h
  rw [chiK_mod K p a 0 (by simpa using hz), chiK_zero]

lemma chiK_sq_one (K : Type*) [CommRing K] (p : ℕ) [Fact p.Prime] {a : ℤ}
    (ha : ¬ ((p : ℤ) ∣ a)) :
    chiK K p a * chiK K p a = 1 := by
  have ha_zmod : (a : ZMod p) ≠ 0 := fun h => ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h)
  have hsq : legendreSym p a ^ 2 = 1 := legendreSym.sq_one p ha_zmod
  unfold chiK
  calc
    (legendreSym p a : K) * (legendreSym p a : K)
        = ((legendreSym p a ^ 2 : ℤ) : K) := by push_cast; ring
    _ = 1 := by rw [hsq]; simp

lemma chiK_two_sq (K : Type*) [CommRing K] (p : ℕ) [Fact p.Prime] (hp : 2 < p) :
    chiK K p 2 * chiK K p 2 = 1 := by
  refine chiK_sq_one K p ?_
  intro hdvd
  have hle : (p : ℤ) ≤ 2 := Int.le_of_dvd (by decide : (0 : ℤ) < 2) hdvd
  omega

lemma legendreSym_neg_one_mod1 (p : ℕ) [Fact p.Prime] (hp1 : p % 4 = 1) :
    legendreSym p (-1) = 1 := by
  have hne0 : ((-1 : ℤ) : ZMod p) ≠ 0 := by
    intro h
    have hdvd : (p : ℤ) ∣ -1 := (ZMod.intCast_zmod_eq_zero_iff_dvd (-1) p).mp h
    have hle : (p : ℤ) ≤ 1 := Int.le_of_dvd (by decide : (0 : ℤ) < 1) (dvd_neg.mp hdvd)
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    omega
  rw [legendreSym.eq_one_iff p hne0]
  have hsq := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by omega : p % 4 ≠ 3)
  simpa using hsq

lemma legendreSym_neg_one_mod3 (p : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3) :
    legendreSym p (-1) = -1 := by
  rw [legendreSym.eq_neg_one_iff p]
  have hnsq : ¬ IsSquare (-1 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]
    omega
  simpa using hnsq

lemma chiK_neg_mod1 (K : Type*) [CommRing K] (p : ℕ) [Fact p.Prime] (hp1 : p % 4 = 1) (a : ℤ) :
    chiK K p (-a) = chiK K p a := by
  rw [show -a = (-1) * a by ring, chiK_mul]
  unfold chiK
  rw [legendreSym_neg_one_mod1 p hp1]
  simp

lemma chiK_neg_mod3 (K : Type*) [CommRing K] (p : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3) (a : ℤ) :
    chiK K p (-a) = -chiK K p a := by
  rw [show -a = (-1) * a by ring, chiK_mul]
  unfold chiK
  rw [legendreSym_neg_one_mod3 p hp3]
  simp

lemma chiK_neg_pow (K : Type*) [CommRing K] (p n : ℕ) [Fact p.Prime]
    (hpn : p = 2 * n + 1) (a : ℤ) :
    chiK K p (-a) = (-1 : K) ^ n * chiK K p a := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hp1 : p % 4 = 1 := by omega
    rw [chiK_neg_mod1 K p hp1 a]
    have hpow : (-1 : K) ^ (k + k) = 1 := by
      rw [← two_mul, pow_mul, neg_one_sq, one_pow]
    rw [hpow, one_mul]
  · have hp3 : p % 4 = 3 := by omega
    rw [chiK_neg_mod3 K p hp3 a]
    have hpow : (-1 : K) ^ (2 * k + 1) = -1 := by
      rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
    rw [hpow, neg_one_mul]

end LegendreCharacters

section MasterMatrices

/-- All-ones vector `1 ∈ K^{n + 1}`. -/
def oneVec (K : Type*) [CommRing K] (n : ℕ) : Fin (n + 1) → K :=
  fun _ => 1

/-- Legendre vector `u = (χ(0), χ(1), ..., χ(n))ᵀ ∈ K^{n + 1}`. -/
def uVec (K : Type*) [CommRing K] (p n : ℕ) [Fact p.Prime] : Fin (n + 1) → K :=
  fun j => chiK K p (j : ℤ)

/-- Shifted Legendre vector `u_+ = (χ(1), χ(2), ..., χ(n + 1))ᵀ ∈ K^{n + 1}`. -/
def uPlusVec (K : Type*) [CommRing K] (p n : ℕ) [Fact p.Prime] : Fin (n + 1) → K :=
  fun j => chiK K p ((j : ℤ) + 1)

/-- Reversed Legendre vector `ℛ u = (χ(n), χ(n - 1), ..., χ(0))ᵀ ∈ K^{n + 1}`. -/
def revUVec (K : Type*) [CommRing K] (p n : ℕ) [Fact p.Prime] : Fin (n + 1) → K :=
  fun j => chiK K p ((n : ℤ) - (j : ℤ))

/-- Master `(n + 1) × (n + 1)` Hankel–Legendre matrix `H_p = [χ(j + k)]_{0 ≤ j, k ≤ n}`. -/
def Hp (K : Type*) [CommRing K] (p n : ℕ) [Fact p.Prime] :
    Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of fun j k => chiK K p ((j : ℤ) + (k : ℤ))

/-- Shifted `(n + 1) × (n + 1)` Hankel–Legendre matrix `H_p^{(-1)} = [χ(j + k - 1)]_{0 ≤ j, k ≤ n}`. -/
def HpM1 (K : Type*) [CommRing K] (p n : ℕ) [Fact p.Prime] :
    Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of fun j k => chiK K p ((j : ℤ) + (k : ℤ) - 1)

/-- Master `(n + 1) × (n + 1)` Toeplitz–Legendre matrix `E_p = [χ(j - k)]_{0 ≤ j, k ≤ n}`. -/
def Ep (K : Type*) [CommRing K] (p n : ℕ) [Fact p.Prime] :
    Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of fun j k => chiK K p ((j : ℤ) - (k : ℤ))

/-- Four-variable multilinear Hankel perturbation matrix
`[x + χ(j + k + c) + χ(j) y + χ(k) z + χ(j k) w]_{a ≤ j, k < a + m}` over `ℚ`. -/
def PhiPlus (p : ℕ) [Fact p.Prime] (c a : ℤ) (m : ℕ) (x y z w : ℚ) :
    Matrix (Fin m) (Fin m) ℚ :=
  Matrix.of fun j k =>
    let jz : ℤ := a + (j : ℤ)
    let kz : ℤ := a + (k : ℤ)
    x + chiK ℚ p (jz + kz + c) + chiK ℚ p jz * y + chiK ℚ p kz * z + chiK ℚ p (jz * kz) * w

/-- Four-variable multilinear Toeplitz perturbation matrix
`[x + χ(j - k + c) + χ(j) y + χ(k) z + χ(j k) w]_{a ≤ j, k < a + m}` over `ℚ`. -/
def PhiMinus (p : ℕ) [Fact p.Prime] (c a : ℤ) (m : ℕ) (x y z w : ℚ) :
    Matrix (Fin m) (Fin m) ℚ :=
  Matrix.of fun j k =>
    let jz : ℤ := a + (j : ℤ)
    let kz : ℤ := a + (k : ℤ)
    x + chiK ℚ p (jz - kz + c) + chiK ℚ p jz * y + chiK ℚ p kz * z + chiK ℚ p (jz * kz) * w

/-- Row-modified `n × n` Toeplitz–Legendre matrix `C_p(x) = [x + c_{ij}]_{1 ≤ i, j ≤ n}`
of Ren and Sun (`arXiv:2507.18589`, Conjecture 1.1), indexed `0 ≤ i, j < n` via `(i+1, j+1)`. -/
def RenSunMatrix (p n : ℕ) [Fact p.Prime] (x : ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j =>
    x + if (i : ℕ) = 0 then chiK ℚ p ((j : ℤ) + 1) else chiK ℚ p ((i : ℤ) - (j : ℤ))

lemma Hp_transpose (K : Type*) [CommRing K] (p n : ℕ) [Fact p.Prime] :
    (Hp K p n)ᵀ = Hp K p n := by
  ext j k
  simp [Hp, add_comm]

lemma HpM1_transpose (K : Type*) [CommRing K] (p n : ℕ) [Fact p.Prime] :
    (HpM1 K p n)ᵀ = HpM1 K p n := by
  ext j k
  simp [HpM1, add_comm]

lemma Ep_transpose_mod1 (K : Type*) [CommRing K] (p n : ℕ) [Fact p.Prime] (hp1 : p % 4 = 1) :
    (Ep K p n)ᵀ = Ep K p n := by
  ext j k
  simp only [Ep, transpose_apply, of_apply]
  rw [show ((k : ℤ) - (j : ℤ)) = -((j : ℤ) - (k : ℤ)) by ring]
  exact chiK_neg_mod1 K p hp1 _

lemma Ep_transpose_mod3 (K : Type*) [CommRing K] (p n : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3) :
    (Ep K p n)ᵀ = -Ep K p n := by
  ext j k
  change (Ep K p n) k j = -(Ep K p n) j k
  simp only [Ep, of_apply]
  rw [show ((k : ℤ) - (j : ℤ)) = -((j : ℤ) - (k : ℤ)) by ring]
  exact chiK_neg_mod3 K p hp3 _

lemma Hp_mulVec_e0 (K : Type*) [CommRing K] (p n : ℕ) [Fact p.Prime] :
    Hp K p n *ᵥ Pi.single 0 1 = uVec K p n := by
  ext j
  simp [Hp, uVec, mulVec, dotProduct_single]

lemma Hp_inv_mulVec_u {K : Type*} [Field K] (p n : ℕ) [Fact p.Prime]
    (hdet : IsUnit (Hp K p n).det) :
    (Hp K p n)⁻¹ *ᵥ uVec K p n = Pi.single 0 1 := by
  rw [← Hp_mulVec_e0 K p n, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

lemma HpM1_mulVec_e1 (K : Type*) [CommRing K] (p n : ℕ) [Fact p.Prime] (hn : 1 ≤ n) :
    HpM1 K p n *ᵥ Pi.single ⟨1, Nat.lt_succ_of_le hn⟩ 1 = uVec K p n := by
  ext j
  simp [HpM1, uVec, mulVec, dotProduct_single]

lemma HpM1_inv_mulVec_u {K : Type*} [Field K] (p n : ℕ) [Fact p.Prime] (hn : 1 ≤ n)
    (hdet : IsUnit (HpM1 K p n).det) :
    (HpM1 K p n)⁻¹ *ᵥ uVec K p n = Pi.single ⟨1, Nat.lt_succ_of_le hn⟩ 1 := by
  rw [← HpM1_mulVec_e1 K p n hn, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
    Matrix.one_mulVec]

lemma Ep_mulVec_e0 (K : Type*) [CommRing K] (p n : ℕ) [Fact p.Prime] :
    Ep K p n *ᵥ Pi.single 0 1 = uVec K p n := by
  ext j
  simp [Ep, uVec, mulVec, dotProduct_single]

lemma Ep_inv_mulVec_u {K : Type*} [Field K] (p n : ℕ) [Fact p.Prime]
    (hdet : IsUnit (Ep K p n).det) :
    (Ep K p n)⁻¹ *ᵥ uVec K p n = Pi.single 0 1 := by
  rw [← Ep_mulVec_e0 K p n, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

end MasterMatrices

section IntegralityAndPositivity

/-- Strict positivity `D_p = p b_p - 2 a_p > 0` (**Theorem 1.2(B)**) for every `p ≥ 5`
and `(a_p, b_p) ∈ ℚ_{>0}²` satisfying the Pell norm equation `a_p² - p b_p² = -1`. -/
theorem Dp_pos {p : ℚ} {ap bp : ℚ}
    (hp : 5 ≤ p) (hap : 0 < ap) (hbp : 0 < bp) (hpell : ap ^ 2 - p * bp ^ 2 = -1) :
    0 < p * bp - 2 * ap := by
  have hdiff : (p * bp) ^ 2 - (2 * ap) ^ 2 = p * (p - 4) * bp ^ 2 + 4 := by
    have ha2 : ap ^ 2 = p * bp ^ 2 - 1 := by linarith
    calc
      (p * bp) ^ 2 - (2 * ap) ^ 2 = p ^ 2 * bp ^ 2 - 4 * ap ^ 2 := by ring
      _ = p ^ 2 * bp ^ 2 - 4 * (p * bp ^ 2 - 1) := by rw [ha2]
      _ = p * (p - 4) * bp ^ 2 + 4 := by ring
  have hsq_pos : 0 < (p * bp) ^ 2 - (2 * ap) ^ 2 := by
    rw [hdiff]
    have hbp2 : 0 ≤ bp ^ 2 := sq_nonneg bp
    nlinarith
  have hsum_pos : 0 < p * bp + 2 * ap := by nlinarith
  nlinarith

/-- Helper lemma: `a² + a` is always even over `ℤ`. -/
private lemma even_sq_add_self (a : ℤ) : ∃ t : ℤ, a ^ 2 + a = 2 * t := by
  rcases Int.even_or_odd a with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact ⟨2 * m ^ 2 + m, by ring⟩
  · exact ⟨2 * m ^ 2 + 3 * m + 1, by ring⟩

/-- Helper lemma: when `p = 8k + 1` and `A² - p B² = -4`, both `A` and `B` are even. -/
private lemma even_AB_of_pell_mod8_eq_1 {p k A B : ℤ}
    (hp_eq : p = 8 * k + 1) (hpell4 : A ^ 2 - p * B ^ 2 = -4) :
    (∃ a : ℤ, A = 2 * a) ∧ (∃ b : ℤ, B = 2 * b) := by
  rcases Int.even_or_odd A with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases Int.even_or_odd B with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · exact ⟨⟨a, by ring⟩, ⟨b, by ring⟩⟩
  · exfalso
    have h : 2 * (2 * a ^ 2 - 4 * k * (2 * b + 1) ^ 2 - 2 * b ^ 2 - 2 * b + 2) = 1 := by
      rw [hp_eq] at hpell4; linarith
    omega
  · exfalso
    have h : 2 * (2 * a ^ 2 + 2 * a - (8 * k + 1) * 2 * b ^ 2 + 2) = -1 := by
      rw [hp_eq] at hpell4; linarith
    omega
  · exfalso
    rcases even_sq_add_self a with ⟨ta, hta⟩
    rcases even_sq_add_self b with ⟨tb, htb⟩
    have h1 : 4 * ((a ^ 2 + a) - (b ^ 2 + b) + 1) - 8 * k * (2 * b + 1) ^ 2 = 0 := by
      rw [hp_eq] at hpell4; linarith
    rw [hta, htb] at h1
    have h2 : 8 * (ta - tb - k * (2 * b + 1) ^ 2) = -4 := by linarith
    omega

/-- Helper lemma: when `p = 8k + 5` and `A² - p B² = -4`, `A` and `B` have the same parity. -/
private lemma same_parity_AB_of_pell_mod8_eq_5 {p k A B : ℤ}
    (hp_eq : p = 8 * k + 5) (hpell4 : A ^ 2 - p * B ^ 2 = -4) :
    ∃ t : ℤ, B = A + 2 * t := by
  rcases Int.even_or_odd A with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases Int.even_or_odd B with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · exact ⟨b - a, by ring⟩
  · exfalso
    have h : 2 * (2 * a ^ 2 - (4 * k + 2) * (2 * b + 1) ^ 2 - 2 * b ^ 2 - 2 * b + 2) = 1 := by
      rw [hp_eq] at hpell4; linarith
    omega
  · exfalso
    have h : 2 * (2 * a ^ 2 + 2 * a - (8 * k + 5) * 2 * b ^ 2 + 2) = -1 := by
      rw [hp_eq] at hpell4; linarith
    omega
  · exact ⟨b - a, by ring⟩

/-- Exact integrality and strict positivity of Sun's constant
`n_p = (p(p-1) b_p - 2(p-3) a_p - 4) / 4 ∈ ℤ_{>0}` (**Theorem 1.7**, eq. `(1.20)`). -/
theorem np_integrality_and_positivity {p A B : ℤ}
    (hp : 5 ≤ p) (hp_mod : p % 4 = 1)
    (hA : 0 < A) (hB : 0 < B) (hpell4 : A ^ 2 - p * B ^ 2 = -4) :
    ∃ N : ℤ, 1 ≤ N ∧
      (((p : ℚ) * ((p : ℚ) - 1) * ((B : ℚ) / 2) - 2 * ((p : ℚ) - 3) * ((A : ℚ) / 2) - 4) / 4) =
        (N : ℚ) := by
  have hdvd8 : (8 : ℤ) ∣ (p * (p - 1) * B - 2 * (p - 3) * A - 8) := by
    have hp8 : p % 8 = 1 ∨ p % 8 = 5 := by omega
    rcases hp8 with hp8_1 | hp8_5
    · let k : ℤ := p / 8
      have hp_eq : p = 8 * k + 1 := by omega
      rcases even_AB_of_pell_mod8_eq_1 hp_eq hpell4 with ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
      refine ⟨(16 * k ^ 2 + 2 * k) * b - (4 * k - 1) * a - 1, ?_⟩
      rw [hp_eq]; ring
    · let k : ℤ := p / 8
      have hp_eq : p = 8 * k + 5 := by omega
      rcases same_parity_AB_of_pell_mod8_eq_5 hp_eq hpell4 with ⟨t, hB_eq⟩
      refine ⟨(8 * k ^ 2 + 7 * k + 2) * A + (16 * k ^ 2 + 18 * k + 5) * t - 1, ?_⟩
      rw [hp_eq, hB_eq]; ring
  rcases hdvd8 with ⟨N, hN⟩
  refine ⟨N, ?_, ?_⟩
  · let q : ℤ := p - 5
    let b : ℤ := B - 1
    have hq : 0 ≤ q := by omega
    have hb : 0 ≤ b := by omega
    have hp_q : p = q + 5 := by omega
    have hB_b : B = b + 1 := by omega
    have hA2 : A ^ 2 = p * B ^ 2 - 4 := by linarith
    have hdiff_sq : (p * (p - 1) * B - 8) ^ 2 - (2 * (p - 3) * A) ^ 2 > 0 := by
      have hexp : (p * (p - 1) * B - 8) ^ 2 - (2 * (p - 3) * A) ^ 2 =
          (p * (p - 1) * B - 8) ^ 2 - 4 * (p - 3) ^ 2 * (p * B ^ 2 - 4) := by
        rw [← hA2]; ring
      rw [hexp, hp_q, hB_b]
      have hpoly : ((q + 5) * (q + 5 - 1) * (b + 1) - 8) ^ 2 -
            4 * (q + 5 - 3) ^ 2 * ((q + 5) * (b + 1) ^ 2 - 4) =
          128 + 320 * b + 320 * b ^ 2 +
            (184 + 384 * b + 264 * b ^ 2) * q +
            (85 + 154 * b + 85 * b ^ 2) * q ^ 2 +
            (14 + 28 * b + 14 * b ^ 2) * q ^ 3 +
            (1 + 2 * b + b ^ 2) * q ^ 4 := by
        ring
      rw [hpoly]
      positivity
    have hlhs_pos : 0 < p * (p - 1) * B - 8 := by
      rw [hp_q, hB_b]; nlinarith
    have hrhs_pos : 0 < 2 * (p - 3) * A := by
      rw [hp_q]; nlinarith
    have hlt : 2 * (p - 3) * A < p * (p - 1) * B - 8 := by
      nlinarith
    omega
  · have hN_rat : (p : ℚ) * ((p : ℚ) - 1) * (B : ℚ) - 2 * ((p : ℚ) - 3) * (A : ℚ) - 8 =
        8 * (N : ℚ) := by
      exact_mod_cast hN
    linarith

/-- Exact integrality of `(a_p', b_p')` and Ren–Sun's constant
`d_p = ((p + 1)/2) a_p' - p b_p' ∈ ℤ` (**Theorem 1.9**, eq. `(1.22)`). -/
theorem dp_integrality {p A B : ℤ}
    (hp_mod : p % 4 = 1) (hpell4 : A ^ 2 - p * B ^ 2 = -4) :
    let ap : ℚ := (A : ℚ) / 2
    let bp : ℚ := (B : ℚ) / 2
    let ap' : ℚ := if p % 8 = 1 then ap else ap * (ap ^ 2 + 3 * (p : ℚ) * bp ^ 2)
    let bp' : ℚ := if p % 8 = 1 then bp else bp * (3 * ap ^ 2 + (p : ℚ) * bp ^ 2)
    let dp : ℚ := (((p : ℚ) + 1) / 2) * ap' - (p : ℚ) * bp'
    (∃ a' : ℤ, ap' = (a' : ℚ)) ∧ (∃ b' : ℤ, bp' = (b' : ℚ)) ∧ (∃ d : ℤ, dp = (d : ℚ)) := by
  dsimp only
  have hp2 : 2 ∣ (p + 1) := by omega
  rcases hp2 with ⟨m, hm⟩
  have hm_rat : ((p : ℚ) + 1) / 2 = (m : ℚ) := by
    have : (p : ℚ) + 1 = 2 * (m : ℚ) := by exact_mod_cast hm
    linarith
  have hp8 : p % 8 = 1 ∨ p % 8 = 5 := by omega
  rcases hp8 with hp8_1 | hp8_5
  · simp only [hp8_1, ↓reduceIte]
    let k : ℤ := p / 8
    have hp_eq : p = 8 * k + 1 := by omega
    rcases even_AB_of_pell_mod8_eq_1 hp_eq hpell4 with ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
    have ha_rat : ((2 * a : ℤ) : ℚ) / 2 = (a : ℚ) := by push_cast; ring
    have hb_rat : ((2 * b : ℤ) : ℚ) / 2 = (b : ℚ) := by push_cast; ring
    refine ⟨⟨a, ha_rat⟩, ⟨b, hb_rat⟩, ⟨m * a - p * b, ?_⟩⟩
    rw [ha_rat, hb_rat, hm_rat]; push_cast; ring
  · have hne1 : p % 8 ≠ 1 := by omega
    simp only [hne1, ↓reduceIte]
    let k : ℤ := p / 8
    have hp_eq : p = 8 * k + 5 := by omega
    have hA2 : A ^ 2 = p * B ^ 2 - 4 := by linarith
    have h8_AB : (∃ a' : ℤ, A * (A ^ 2 + 3 * p * B ^ 2) = 8 * a') ∧
                 (∃ b' : ℤ, B * (3 * A ^ 2 + p * B ^ 2) = 8 * b') := by
      rcases Int.even_or_odd B with ⟨b, rfl⟩ | ⟨b, rfl⟩
      · have hA_even : Even A := by
          have hA2_even : Even (A ^ 2) := ⟨2 * p * b ^ 2 - 2, by rw [hA2]; ring⟩
          simpa [Int.even_pow' (by decide : 2 ≠ 0)] using hA2_even
        rcases hA_even with ⟨a, rfl⟩
        exact ⟨⟨a * (a ^ 2 + 3 * p * b ^ 2), by ring⟩,
               ⟨b * (3 * a ^ 2 + p * b ^ 2), by ring⟩⟩
      · refine ⟨⟨A * (2 * (8 * k + 5) * (b ^ 2 + b) + 4 * k + 2), ?_⟩,
                ⟨(2 * b + 1) * (2 * (8 * k + 5) * (b ^ 2 + b) + 4 * k + 1), ?_⟩⟩
        · rw [hA2, hp_eq]; ring
        · rw [hA2, hp_eq]; ring
    rcases h8_AB with ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩
    have ha'_rat : ((A : ℚ) / 2) * (((A : ℚ) / 2) ^ 2 + 3 * (p : ℚ) * ((B : ℚ) / 2) ^ 2) =
        (a' : ℚ) := by
      have hcast : (A : ℚ) * ((A : ℚ) ^ 2 + 3 * (p : ℚ) * (B : ℚ) ^ 2) = 8 * (a' : ℚ) := by
        exact_mod_cast ha'
      linarith
    have hb'_rat : ((B : ℚ) / 2) * (3 * ((A : ℚ) / 2) ^ 2 + (p : ℚ) * ((B : ℚ) / 2) ^ 2) =
        (b' : ℚ) := by
      have hcast : (B : ℚ) * (3 * (A : ℚ) ^ 2 + (p : ℚ) * (B : ℚ) ^ 2) = 8 * (b' : ℚ) := by
        exact_mod_cast hb'
      linarith
    refine ⟨⟨a', ha'_rat⟩, ⟨b', hb'_rat⟩, ⟨m * a' - p * b', ?_⟩⟩
    rw [ha'_rat, hb'_rat, hm_rat]; push_cast; ring

end IntegralityAndPositivity

section DirichletImaginarySum

/-- Elementary finite-sum proof of Dirichlet's half-interval relation for `p = 2n + 1 > 3`
with `p ≡ 3 (mod 4)`:
`(2 - χ(2)) ∑_{k=1}^{p-1} k χ(k) = -p ∑_{i=1}^n χ(i)`. -/
theorem dirichlet_half_interval_sum (p n : ℕ) [Fact p.Prime]
    (hpn : p = 2 * n + 1) (hp3 : p % 4 = 3) :
    (2 - chi p 2) * (∑ k ∈ Finset.Icc 1 (2 * n), (k : ℤ) * chi p (k : ℤ)) =
      -(p : ℤ) * (∑ i ∈ Finset.Icc 1 n, chi p (i : ℤ)) := by
  let S1 : ℤ := ∑ k ∈ Finset.Icc 1 (2 * n), (k : ℤ) * chi p (k : ℤ)
  let Shalf : ℤ := ∑ i ∈ Finset.Icc 1 n, chi p (i : ℤ)
  let Slin : ℤ := ∑ i ∈ Finset.Icc 1 n, (i : ℤ) * chi p (i : ℤ)
  have hchi_compl : ∀ i : ℕ, chi p ((p : ℤ) - (i : ℤ)) = -chi p (i : ℤ) := by
    intro i
    unfold chi
    have hmod : (((p : ℤ) - (i : ℤ) : ℤ) : ZMod p) = ((-(i : ℤ) : ℤ) : ZMod p) := by simp
    have h1 : chiK ℤ p ((p : ℤ) - (i : ℤ)) = chiK ℤ p (-(i : ℤ)) := chiK_mod ℤ p _ _ hmod
    rw [chiK_neg_mod3 ℤ p hp3] at h1
    simpa [chiK] using h1
  have hSplit1 : S1 = 2 * Slin - (p : ℤ) * Shalf := by
    have hpart : Finset.Icc 1 (2 * n) = Finset.Icc 1 n ∪ Finset.Icc (n + 1) (2 * n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 n) (Finset.Icc (n + 1) (2 * n)) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_Icc] at hk1 hk2
      omega
    dsimp [S1]
    rw [hpart, Finset.sum_union hdisj]
    have hrefl : ∑ k ∈ Finset.Icc (n + 1) (2 * n), (k : ℤ) * chi p (k : ℤ) =
        ∑ i ∈ Finset.Icc 1 n, ((p : ℤ) - (i : ℤ)) * (-chi p (i : ℤ)) := by
      refine Finset.sum_bij (fun k _ => p - k) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
      · intro k₁ hk₁ k₂ hk₂ h; simp only [Finset.mem_Icc] at hk₁ hk₂; omega
      · intro i hi; simp only [Finset.mem_Icc] at hi
        refine ⟨p - i, by simp only [Finset.mem_Icc]; omega, by omega⟩
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        have hpk : ((p - k : ℕ) : ℤ) = (p : ℤ) - (k : ℤ) := by omega
        have hk_eq : (p : ℤ) - ((p - k : ℕ) : ℤ) = (k : ℤ) := by omega
        have hchi_k : -chi p ((p - k : ℕ) : ℤ) = chi p (k : ℤ) := by
          rw [hpk, hchi_compl k, neg_neg]
        rw [hk_eq, hchi_k]
    rw [hrefl, ← Finset.sum_add_distrib]
    calc
      ∑ x ∈ Finset.Icc 1 n, ((x : ℤ) * chi p (x : ℤ) + ((p : ℤ) - (x : ℤ)) * -chi p (x : ℤ))
          = ∑ x ∈ Finset.Icc 1 n, (2 * ((x : ℤ) * chi p (x : ℤ)) - (p : ℤ) * chi p (x : ℤ)) := by
            refine Finset.sum_congr rfl fun x _ => by ring
      _ = 2 * Slin - (p : ℤ) * Shalf := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hSplit2 : S1 = chi p 2 * (4 * Slin - (p : ℤ) * Shalf) := by
    let evens := (Finset.Icc 1 (2 * n)).filter Even
    let odds := (Finset.Icc 1 (2 * n)).filter (fun k => ¬ Even k)
    have hunion : Finset.Icc 1 (2 * n) = evens ∪ odds :=
      (Finset.filter_union_filter_not_eq _ _).symm
    have hdisj : Disjoint evens odds := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [evens, odds, Finset.mem_filter] at hk1 hk2
      exact hk2.2 hk1.2
    dsimp [S1]
    rw [hunion, Finset.sum_union hdisj]
    have heven_sum : ∑ k ∈ evens, (k : ℤ) * chi p (k : ℤ) =
        ∑ i ∈ Finset.Icc 1 n, (2 * (i : ℤ)) * (chi p 2 * chi p (i : ℤ)) := by
      refine (Finset.sum_bij (fun i _ => 2 * i) ?_ ?_ ?_ ?_).symm
      · intro i hi
        simp only [evens, Finset.mem_filter, Finset.mem_Icc] at hi ⊢
        exact ⟨⟨by omega, by omega⟩, even_two_mul i⟩
      · intro i₁ _ i₂ _ h; omega
      · intro k hk
        simp only [evens, Finset.mem_filter, Finset.mem_Icc] at hk
        rcases hk.2 with ⟨i, rfl⟩
        exact ⟨i, by simp only [Finset.mem_Icc]; omega, by omega⟩
      · intro i _
        push_cast
        have hmul : chi p (2 * (i : ℤ)) = chi p 2 * chi p (i : ℤ) := by
          simpa [chi, chiK] using chiK_mul ℤ p 2 (i : ℤ)
        rw [hmul]
    have hodd_sum : ∑ k ∈ odds, (k : ℤ) * chi p (k : ℤ) =
        ∑ i ∈ Finset.Icc 1 n, ((p : ℤ) - 2 * (i : ℤ)) * (-chi p 2 * chi p (i : ℤ)) := by
      refine (Finset.sum_bij (fun i _ => p - 2 * i) ?_ ?_ ?_ ?_).symm
      · intro i hi
        simp only [odds, Finset.mem_filter, Finset.mem_Icc] at hi ⊢
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        rintro ⟨m, hm⟩
        omega
      · intro i₁ hi₁ i₂ hi₂ h
        simp only [Finset.mem_Icc] at hi₁ hi₂
        omega
      · intro k hk
        simp only [odds, Finset.mem_filter, Finset.mem_Icc] at hk
        have hk_odd : k % 2 = 1 := by
          rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
          · exfalso; exact hk.2 (even_two_mul m)
          · omega
        refine ⟨(p - k) / 2, by simp only [Finset.mem_Icc]; omega, by omega⟩
      · intro i hi
        simp only [Finset.mem_Icc] at hi
        have hpi : ((p - 2 * i : ℕ) : ℤ) = (p : ℤ) - 2 * (i : ℤ) := by omega
        rw [hpi, show ((p : ℤ) - 2 * (i : ℤ)) = (p : ℤ) - ((2 * i : ℕ) : ℤ) by push_cast; ring,
          hchi_compl (2 * i)]
        push_cast
        have hmul : chi p (2 * (i : ℤ)) = chi p 2 * chi p (i : ℤ) := by
          simpa [chi, chiK] using chiK_mul ℤ p 2 (i : ℤ)
        rw [hmul]
        ring
    rw [heven_sum, hodd_sum, ← Finset.sum_add_distrib]
    calc
      ∑ x ∈ Finset.Icc 1 n,
          (2 * (x : ℤ) * (chi p 2 * chi p (x : ℤ)) +
            ((p : ℤ) - 2 * (x : ℤ)) * (-chi p 2 * chi p (x : ℤ)))
          = ∑ x ∈ Finset.Icc 1 n,
              chi p 2 * (4 * ((x : ℤ) * chi p (x : ℤ)) - (p : ℤ) * chi p (x : ℤ)) := by
            refine Finset.sum_congr rfl fun x _ => by ring
      _ = chi p 2 * (4 * Slin - (p : ℤ) * Shalf) := by
            rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hc2_sq : chi p 2 * chi p 2 = 1 := by
    have hp2 : 2 < p := by omega
    simpa [chi, chiK] using chiK_two_sq ℤ p hp2
  have hc2_S1 : chi p 2 * S1 = 4 * Slin - (p : ℤ) * Shalf := by
    calc
      chi p 2 * S1 = (chi p 2 * chi p 2) * (4 * Slin - (p : ℤ) * Shalf) := by
        rw [hSplit2]; ring
      _ = 4 * Slin - (p : ℤ) * Shalf := by rw [hc2_sq, one_mul]
  calc
    (2 - chi p 2) * S1 = 2 * S1 - chi p 2 * S1 := by ring
    _ = 2 * (2 * Slin - (p : ℤ) * Shalf) - (4 * Slin - (p : ℤ) * Shalf) := by
      rw [hc2_S1, hSplit1]
    _ = -(p : ℤ) * Shalf := by ring

end DirichletImaginarySum

end LegendreDeterminants
