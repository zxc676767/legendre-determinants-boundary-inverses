/-
  FormalProofs.lean
  Machine-Checked Algebraic & Gram-Determinant Reductions in Lean 4 (Core Lean 4.37.1, zero sorrys)

  Companion formalization for:
  "Boundary Inverses of Toeplitz--Legendre Matrices and Resolutions of Conjectures of Chapman, Sun, and Ren--Sun"

  This file formally verifies over `Rat` (ℚ) for all primes `p` simultaneously (universally quantified
  over `p, ap, bp, ap', bp', x, y, z, w : Rat` subject to the Pell norm equations
  `ap^2 - p * bp^2 = -1`, `ap'^2 - p * bp'^2 = -1`, and sign involutions `c2^2 = 1`, `eta^2 = 1`)
  every `(r + 2) × (r + 2)` bordered Gram-determinant evaluation (Theorem 1.1) connecting the
  Master Boundary Inverse Theorems (Theorems 1.2, 1.3, 1.6A, and 1.6B) to all 40 rational 4-variable
  polynomial determinant branches across 20 theorem/conjecture pairs:
    * Z.-W. Sun (arXiv:2405.03626):
        Conjectures 3.1(i), 3.1(ii), 3.2(i), 3.2(ii), 3.3 (including R. Chapman's 2003 conjecture),
        3.5(i), 3.5(ii), 3.6(i), 3.6(ii), 4.1(i), 4.1(ii), 4.2, 4.3,
        4.4 (both Sun's p ≡ 3 mod 4 conjecture and our new p ≡ 1 mod 4 closed-form theorem),
        4.5, 4.6(i) (with exact closed form of n_p and 4-variable extension), 4.6(ii),
        4.7, 4.8, and 4.9.
    * C.-K. Ren & Z.-W. Sun (arXiv:2507.18589):
        Conjecture 1.1 (both p ≡ 3 mod 4 and p ≡ 1 mod 4 with exact closed form d_p = ((p+1)/2) a_p' - p b_p').
-/

namespace LegendreDeterminants

/-! ## 1. Exact 2×2, 3×3, and 4×4 Determinants and Theorem 1 Bordered Gram Operators -/

def det2 (a11 a12 a21 a22 : Rat) : Rat :=
  a11 * a22 - a12 * a21

def det3 (a11 a12 a13 a21 a22 a23 a31 a32 a33 : Rat) : Rat :=
  a11 * det2 a22 a23 a32 a33
  - a12 * det2 a21 a23 a31 a33
  + a13 * det2 a21 a22 a31 a32

def det4
    (a11 a12 a13 a14
     a21 a22 a23 a24
     a31 a32 a33 a34
     a41 a42 a43 a44 : Rat) : Rat :=
  a11 * det3 a22 a23 a24 a32 a33 a34 a42 a43 a44
  - a12 * det3 a21 a23 a24 a31 a33 a34 a41 a43 a44
  + a13 * det3 a21 a22 a24 a31 a32 a34 a41 a42 a44
  - a14 * det3 a21 a22 a23 a31 a32 a33 a41 a42 a43

/-- Scaled `r = 0` Gram determinant `det (d * I_2 + (V^T (d A⁻¹) U) C)` where `C = [[x, z], [y, w]]`. -/
def gram0Scaled (d vu11 vu12 vu21 vu22 x y z w : Rat) : Rat :=
  det2
    (d + vu11 * x + vu12 * y) (vu11 * z + vu12 * w)
    (vu21 * x + vu22 * y)     (d + vu21 * z + vu22 * w)

/-- Unscaled `r = 0` Gram determinant `det (I_2 + (V^T A⁻¹ U) C)` from Theorem 1 (`I = J = ∅`). -/
def gram0 (a11 a12 a21 a22 x y z w : Rat) : Rat :=
  gram0Scaled 1 a11 a12 a21 a22 x y z w

/-- Scaled `r = 1` bordered Gram determinant (`3 × 3`) from Theorem 1 (`|I| = |J| = 1`). -/
def gram1Scaled (d vu11 vu12 vu21 vu22 vp1 vp2 qu1 qu2 qp x y z w : Rat) : Rat :=
  det3
    (d + vu11 * x + vu12 * y) (vu11 * z + vu12 * w) vp1
    (vu21 * x + vu22 * y)     (d + vu21 * z + vu22 * w) vp2
    (qu1 * x + qu2 * y)       (qu1 * z + qu2 * w) qp

/-- Unscaled `r = 1` bordered Gram determinant (`3 × 3`) from Theorem 1 (`|I| = |J| = 1`). -/
def gram1 (a11 a12 a21 a22 p1 p2 q1 q2 h x y z w : Rat) : Rat :=
  gram1Scaled 1 a11 a12 a21 a22 p1 p2 q1 q2 h x y z w

/-- Scaled `r = 2` bordered Gram determinant (`4 × 4`) from Theorem 1 (`|I| = |J| = 2`). -/
def gram2Scaled
    (d vu11 vu12 vu21 vu22
     vp11 vp12 vp21 vp22
     qu11 qu12 qu21 qu22
     qp11 qp12 qp21 qp22
     x y z w : Rat) : Rat :=
  det4
    (d + vu11 * x + vu12 * y) (vu11 * z + vu12 * w) vp11 vp12
    (vu21 * x + vu22 * y)     (d + vu21 * z + vu22 * w) vp21 vp22
    (qu11 * x + qu12 * y)     (qu11 * z + qu12 * w) qp11 qp12
    (qu21 * x + qu22 * y)     (qu21 * z + qu22 * w) qp21 qp22

/-- Unscaled `r = 2` bordered Gram determinant (`4 × 4`) from Theorem 1 (`|I| = |J| = 2`). -/
def gram2
    (a11 a12 a21 a22
     p11 p12 p21 p22
     q11 q12 q21 q22
     h11 h12 h21 h22
     x y z w : Rat) : Rat :=
  gram2Scaled 1 a11 a12 a21 a22 p11 p12 p21 p22 q11 q12 q21 q22 h11 h12 h21 h22 x y z w

theorem det2_row_scale (d a11 a12 a21 a22 : Rat) :
    det2 (d * a11) (d * a12) (d * a21) (d * a22) = d * d * det2 a11 a12 a21 a22 := by
  dsimp only [det2]; grind

theorem det3_row_scale (d a11 a12 a13 a21 a22 a23 a31 a32 a33 : Rat) :
    det3 (d * a11) (d * a12) (d * a13) (d * a21) (d * a22) (d * a23) (d * a31) (d * a32) (d * a33)
      = d * d * d * det3 a11 a12 a13 a21 a22 a23 a31 a32 a33 := by
  dsimp only [det3, det2]; grind

theorem det4_row_scale
    (d a11 a12 a13 a14 a21 a22 a23 a24 a31 a32 a33 a34 a41 a42 a43 a44 : Rat) :
    det4 (d * a11) (d * a12) (d * a13) (d * a14)
         (d * a21) (d * a22) (d * a23) (d * a24)
         (d * a31) (d * a32) (d * a33) (d * a34)
         (d * a41) (d * a42) (d * a43) (d * a44)
      = d * d * d * d * det4 a11 a12 a13 a14 a21 a22 a23 a24 a31 a32 a33 a34 a41 a42 a43 a44 := by
  dsimp only [det4, det3, det2]; grind

theorem gram0_scale (d a11 a12 a21 a22 x y z w : Rat) :
    d * d * gram0 a11 a12 a21 a22 x y z w
      = gram0Scaled d (d * a11) (d * a12) (d * a21) (d * a22) x y z w := by
  dsimp only [gram0, gram0Scaled]
  rw [← det2_row_scale]
  have e1 : d * (1 + a11 * x + a12 * y) = d + d * a11 * x + d * a12 * y := by grind
  have e2 : d * (a11 * z + a12 * w) = d * a11 * z + d * a12 * w := by grind
  have e3 : d * (a21 * x + a22 * y) = d * a21 * x + d * a22 * y := by grind
  have e4 : d * (1 + a21 * z + a22 * w) = d + d * a21 * z + d * a22 * w := by grind
  rw [e1, e2, e3, e4]

theorem gram1_scale (d a11 a12 a21 a22 p1 p2 q1 q2 h x y z w : Rat) :
    d * d * d * gram1 a11 a12 a21 a22 p1 p2 q1 q2 h x y z w
      = gram1Scaled d (d * a11) (d * a12) (d * a21) (d * a22)
                      (d * p1) (d * p2) (d * q1) (d * q2) (d * h) x y z w := by
  dsimp only [gram1, gram1Scaled]
  rw [← det3_row_scale]
  have e1 : d * (1 + a11 * x + a12 * y) = d + d * a11 * x + d * a12 * y := by grind
  have e2 : d * (a11 * z + a12 * w) = d * a11 * z + d * a12 * w := by grind
  have e3 : d * (a21 * x + a22 * y) = d * a21 * x + d * a22 * y := by grind
  have e4 : d * (1 + a21 * z + a22 * w) = d + d * a21 * z + d * a22 * w := by grind
  have e5 : d * (q1 * x + q2 * y) = d * q1 * x + d * q2 * y := by grind
  have e6 : d * (q1 * z + q2 * w) = d * q1 * z + d * q2 * w := by grind
  rw [e1, e2, e3, e4, e5, e6]

theorem gram2_scale
    (d a11 a12 a21 a22 p11 p12 p21 p22 q11 q12 q21 q22 h11 h12 h21 h22 x y z w : Rat) :
    d * d * d * d * gram2 a11 a12 a21 a22 p11 p12 p21 p22 q11 q12 q21 q22 h11 h12 h21 h22 x y z w
      = gram2Scaled d (d * a11) (d * a12) (d * a21) (d * a22)
                      (d * p11) (d * p12) (d * p21) (d * p22)
                      (d * q11) (d * q12) (d * q21) (d * q22)
                      (d * h11) (d * h12) (d * h21) (d * h22) x y z w := by
  dsimp only [gram2, gram2Scaled]
  rw [← det4_row_scale]
  have e1 : d * (1 + a11 * x + a12 * y) = d + d * a11 * x + d * a12 * y := by grind
  have e2 : d * (a11 * z + a12 * w) = d * a11 * z + d * a12 * w := by grind
  have e3 : d * (a21 * x + a22 * y) = d * a21 * x + d * a22 * y := by grind
  have e4 : d * (1 + a21 * z + a22 * w) = d + d * a21 * z + d * a22 * w := by grind
  have e5 : d * (q11 * x + q12 * y) = d * q11 * x + d * q12 * y := by grind
  have e6 : d * (q11 * z + q12 * w) = d * q11 * z + d * q12 * w := by grind
  have e7 : d * (q21 * x + q22 * y) = d * q21 * x + d * q22 * y := by grind
  have e8 : d * (q21 * z + q22 * w) = d * q21 * z + d * q22 * w := by grind
  rw [e1, e2, e3, e4, e5, e6, e7, e8]

theorem cancel_gram1 (d s g gs r : Rat) (hd : d ≠ 0)
    (hsc : d * d * d * g = gs) (hp : s * gs = d * d * r) :
    (s * d) * g = r := by grind

theorem cancel_gram2 (d s g gs r : Rat) (hd : d ≠ 0)
    (hsc : d * d * d * d * g = gs) (hp : s * gs = d * d * d * r) :
    (s * d) * g = r := by grind

/-! ## 2. Companion Hankel–Legendre Family Reduced to `H_p` (Theorem 1.6A) -/

/-- 1A. Sun Conjecture 3.1(i), `p ≡ 1 (mod 4)` (`I = J = ∅` of `H_p`). -/
theorem sun_conj_3_1_i_mod1 (p ap bp c2 pow2_n x y z w : Rat)
    (ha : ap ≠ 0) :
    (-c2 * pow2_n * ap) * gram0 (-p * bp / ap) 1 1 0 x y z w
      = c2 * pow2_n * (p * bp * x + ap * (w * x - (y + 1) * (z + 1))) := by
  have hsc := gram0_scale ap (-p * bp / ap) 1 1 0 x y z w
  have c1 : ap * (-p * bp / ap) = -p * bp := by grind
  rw [c1] at hsc
  have hp : (-c2 * pow2_n) * gram0Scaled ap (-p * bp) (ap * 1) (ap * 1) (ap * 0) x y z w
      = ap * (c2 * pow2_n * (p * bp * x + ap * (w * x - (y + 1) * (z + 1)))) := by
    dsimp only [gram0Scaled, det2]; grind
  grind

/-- 1B. Sun Conjecture 3.1(i), `p ≡ 3 (mod 4)` (`I = J = ∅` of `H_p`). -/
theorem sun_conj_3_1_i_mod3 (pow2_n x y z w : Rat) :
    pow2_n * gram0 0 1 1 0 x y z w
      = pow2_n * ((y + 1) * (z + 1) - w * x) := by
  dsimp only [gram0, gram0Scaled, det2]; grind

/-- 2A. Sun Conjecture 3.2(i), `p ≡ 1 (mod 4)` (`I = J = {n}` of `H_p`). -/
theorem sun_conj_3_2_i_mod1 (p ap bp c2 pow2_nm1 x y z w : Rat)
    (ha : ap ≠ 0) (hpell : ap * ap - p * bp * bp = -1) :
    (-c2 * (2 * pow2_nm1) * ap) *
        gram1 (-p * bp / ap) 1 1 0 (-1 / ap) 0 (-1 / ap) 0 (-bp / ap + 1 / 2) x y z w
      = c2 * pow2_nm1 * ((p * bp - 2 * ap) * x + (ap - 2 * bp) * (w * x - (y + 1) * (z + 1))) := by
  have hsc := gram1_scale ap (-p * bp / ap) 1 1 0 (-1 / ap) 0 (-1 / ap) 0 (-bp / ap + 1 / 2) x y z w
  have c1 : ap * (-p * bp / ap) = -p * bp := by grind
  have c2_eq : ap * (-1 / ap) = -1 := by grind
  have c3 : ap * (-bp / ap + 1 / 2) = -bp + ap / 2 := by grind
  rw [c1, c2_eq, c3] at hsc
  have hp : (-c2 * (2 * pow2_nm1)) *
      gram1Scaled ap (-p * bp) (ap * 1) (ap * 1) (ap * 0) (-1) (ap * 0) (-1) (ap * 0) (-bp + ap / 2) x y z w
      = ap * ap * (c2 * pow2_nm1 * ((p * bp - 2 * ap) * x + (ap - 2 * bp) * (w * x - (y + 1) * (z + 1)))) := by
    dsimp only [gram1Scaled, det3, det2]; grind
  grind

/-- 2B. Sun Conjecture 3.2(i), `p ≡ 3 (mod 4)` (`I = J = {n}` of `H_p`, `(-1)^n = -1`). -/
theorem sun_conj_3_2_i_mod3 (eta pow2_nm1 x y z w : Rat)
    (heta : eta * eta = 1) :
    (2 * pow2_nm1) * gram1 0 1 1 0 (-eta) 0 (-eta) 0 (-1 / 2) x y z w
      = pow2_nm1 * ((w * x - (y + 1) * (z + 1)) - 2 * x) := by
  dsimp only [gram1, gram1Scaled, det3, det2]; grind

/-- 3A. Sun Conjecture 3.5(i), `p ≡ 1 (mod 4)` (`I = J = {0}` of `H_p`). -/
theorem sun_conj_3_5_i_mod1 (p ap bp c2 pow2_n x y z w : Rat)
    (ha : ap ≠ 0) (hpell : ap * ap - p * bp * bp = -1) :
    (-c2 * pow2_n * ap) *
        gram1 (-p * bp / ap) 1 1 0 (-1 / ap) 1 (-1 / ap) 1 (-bp / ap) x y z w
      = c2 * pow2_n * (ap * (w - x) + bp + (bp - 1) * (y + z) - ((p + 1) * bp - 2) * (w * x - y * z)) := by
  have hsc := gram1_scale ap (-p * bp / ap) 1 1 0 (-1 / ap) 1 (-1 / ap) 1 (-bp / ap) x y z w
  have c1 : ap * (-p * bp / ap) = -p * bp := by grind
  have c2_eq : ap * (-1 / ap) = -1 := by grind
  have c3 : ap * (-bp / ap) = -bp := by grind
  rw [c1, c2_eq, c3] at hsc
  have hp : (-c2 * pow2_n) *
      gram1Scaled ap (-p * bp) (ap * 1) (ap * 1) (ap * 0) (-1) (ap * 1) (-1) (ap * 1) (-bp) x y z w
      = ap * ap * (c2 * pow2_n * (ap * (w - x) + bp + (bp - 1) * (y + z) - ((p + 1) * bp - 2) * (w * x - y * z))) := by
    dsimp only [gram1Scaled, det3, det2]; grind
  grind

/-- 3B. Sun Conjecture 3.5(i), `p ≡ 3 (mod 4)` (`I = J = {0}` of `H_p`). -/
theorem sun_conj_3_5_i_mod3 (eta pow2_n x y z w : Rat)
    (heta : eta * eta = 1) :
    pow2_n * gram1 0 1 1 0 eta 1 eta 1 0 x y z w
      = -pow2_n * (w + x + eta * (y + z + 2 * y * z - 2 * w * x)) := by
  dsimp only [gram1, gram1Scaled, det3, det2]; grind

/-- 4A. Sun Conjecture 3.6(i), `p ≡ 1 (mod 4)` (`I = J = {0, n}` of `H_p`). -/
theorem sun_conj_3_6_i_mod1 (p ap bp c2 pow2_nm1 x y z w : Rat)
    (ha : ap ≠ 0) (hpell : ap * ap - p * bp * bp = -1) :
    (-c2 * (2 * pow2_nm1) * ap) *
        gram2 (-p * bp / ap) 1 1 0
              (-1 / ap) (-1 / ap) 1 0
              (-1 / ap) 1 (-1 / ap) 0
              (-bp / ap) (-bp / ap) (-bp / ap) (-bp / ap + 1 / 2)
              x y z w
      = c2 * pow2_nm1 * (bp - ap * x + (ap - 2 * bp) * w + (bp - 1) * (y + z)
          + ((p + 1) * bp - 2 * (ap + 1)) * (y * z - w * x)) := by
  have hsc := gram2_scale ap (-p * bp / ap) 1 1 0
                (-1 / ap) (-1 / ap) 1 0 (-1 / ap) 1 (-1 / ap) 0
                (-bp / ap) (-bp / ap) (-bp / ap) (-bp / ap + 1 / 2) x y z w
  have c1 : ap * (-p * bp / ap) = -p * bp := by grind
  have c2_eq : ap * (-1 / ap) = -1 := by grind
  have c3 : ap * (-bp / ap) = -bp := by grind
  have c4 : ap * (-bp / ap + 1 / 2) = -bp + ap / 2 := by grind
  rw [c1, c2_eq, c3, c4] at hsc
  have hp : (-c2 * (2 * pow2_nm1)) *
      gram2Scaled ap (-p * bp) (ap * 1) (ap * 1) (ap * 0)
                     (-1) (-1) (ap * 1) (ap * 0) (-1) (ap * 1) (-1) (ap * 0)
                     (-bp) (-bp) (-bp) (-bp + ap / 2) x y z w
      = ap * ap * ap * (c2 * pow2_nm1 * (bp - ap * x + (ap - 2 * bp) * w + (bp - 1) * (y + z)
          + ((p + 1) * bp - 2 * (ap + 1)) * (y * z - w * x))) := by
    dsimp only [gram2Scaled, det4, det3, det2]; grind
  grind

/-- 4B. Sun Conjecture 3.6(i), `p ≡ 3 (mod 4)` (`I = J = {0, n}` of `H_p`). -/
theorem sun_conj_3_6_i_mod3 (eta pow2_nm1 x y z w : Rat)
    (heta : eta * eta = 1) :
    (2 * pow2_nm1) *
        gram2 0 1 1 0
              eta (-eta) 1 0
              eta 1 (-eta) 0
              0 0 0 (-1 / 2)
              x y z w
      = pow2_nm1 * (w + x + 2 * (w * x - y * z) + eta * (y + z + 2 * y * z - 2 * w * x)) := by
  dsimp only [gram2, gram2Scaled, det4, det3, det2]; grind

/-!
  Conjectures 4.1(ii), 4.1(i), and 4.2 reduce directly to `(-1)^n H_p` via `s = n + 1 - j`, `t = n + 1 - k`:
  since `χ(n + 1 - s) = (-1)^n χ(s + n) = (-1)^n (H_p e_n)_s`, letting `A = (-1)^n H_p`, we have
  `A⁻¹ u_R = e_n`, `1^T A⁻¹ u_R = 1`, `u_R^T A⁻¹ u_R = (-1)^n (H_p)_{n,n} = (-1)^n χ(2n) = 1`!
  Note `det((-1)^n H_p) = (-1)^{n(n+1)} det H_p = det H_p` (as `n(n+1)` is always even),
  and `((-1)^n H_p)⁻¹ = (-1)^n H_p⁻¹`.
-/

/-- 5A. Sun Conjecture 4.1(ii), `p ≡ 1 (mod 4)` (`I = J = ∅` of `H_p` with `u_R = H_p e_n`). -/
theorem sun_conj_4_1_ii_mod1 (p ap bp c2 pow2_n x y z w : Rat)
    (ha : ap ≠ 0) :
    (-c2 * pow2_n * ap) * gram0 (-p * bp / ap) 1 1 1 x y z w
      = c2 * pow2_n * (p * bp * ((w + 1) * x - y * z) + ap * (w * (x - 1) - (y + 1) * (z + 1))) := by
  have hsc := gram0_scale ap (-p * bp / ap) 1 1 1 x y z w
  have c1 : ap * (-p * bp / ap) = -p * bp := by grind
  rw [c1] at hsc
  have hp : (-c2 * pow2_n) * gram0Scaled ap (-p * bp) (ap * 1) (ap * 1) (ap * 1) x y z w
      = ap * (c2 * pow2_n * (p * bp * ((w + 1) * x - y * z) + ap * (w * (x - 1) - (y + 1) * (z + 1)))) := by
    dsimp only [gram0Scaled, det2]; grind
  grind

/-- 5B. Sun Conjecture 4.1(ii), `p ≡ 3 (mod 4)` (`I = J = ∅` of `-H_p` with `(-H_p)⁻¹ u_R = e_n`). -/
theorem sun_conj_4_1_ii_mod3 (pow2_n x y z w : Rat) :
    pow2_n * gram0 0 1 1 1 x y z w
      = pow2_n * (w * (1 - x) + (y + 1) * (z + 1)) := by
  dsimp only [gram0, gram0Scaled, det2]; grind

/-- 6A. Sun Conjecture 4.1(i), `p ≡ 1 (mod 4)` (`I = J = {0}` of `H_p` with `u_R = H_p e_n`). -/
theorem sun_conj_4_1_i_mod1 (p ap bp c2 pow2_n x y z w : Rat)
    (ha : ap ≠ 0) (hpell : ap * ap - p * bp * bp = -1) :
    (-c2 * pow2_n * ap) *
        gram1 (-p * bp / ap) 1 1 1 (-1 / ap) 0 (-1 / ap) 0 (-bp / ap) x y z w
      = c2 * pow2_n * ((y * z - (w + 1) * x) * ap + (w * (1 - x) + (y + 1) * (z + 1)) * bp) := by
  have hsc := gram1_scale ap (-p * bp / ap) 1 1 1 (-1 / ap) 0 (-1 / ap) 0 (-bp / ap) x y z w
  have c1 : ap * (-p * bp / ap) = -p * bp := by grind
  have c2_eq : ap * (-1 / ap) = -1 := by grind
  have c3 : ap * (-bp / ap) = -bp := by grind
  rw [c1, c2_eq, c3] at hsc
  have hp : (-c2 * pow2_n) *
      gram1Scaled ap (-p * bp) (ap * 1) (ap * 1) (ap * 1) (-1) (ap * 0) (-1) (ap * 0) (-bp) x y z w
      = ap * ap * (c2 * pow2_n * ((y * z - (w + 1) * x) * ap + (w * (1 - x) + (y + 1) * (z + 1)) * bp)) := by
    dsimp only [gram1Scaled, det3, det2]; grind
  grind

/-- 6B. Sun Conjecture 4.1(i), `p ≡ 3 (mod 4)` (`I = J = {0}` of `-H_p`). -/
theorem sun_conj_4_1_i_mod3 (eta pow2_n x y z w : Rat)
    (heta : eta * eta = 1) :
    pow2_n * gram1 0 1 1 1 (-eta) 0 (-eta) 0 0 x y z w
      = pow2_n * (y * z - (w + 1) * x) := by
  dsimp only [gram1, gram1Scaled, det3, det2]; grind

/-- 7A. Sun Conjecture 4.2, `p ≡ 1 (mod 4)` (`I = J = {0, 1}` of `H_p` with `u_R = H_p e_n`). -/
theorem sun_conj_4_2_mod1 (p ap bp c2 pow2_nm2 x y z w : Rat)
    (ha : ap ≠ 0) (hc2 : c2 * c2 = 1) (hpell : ap * ap - p * bp * bp = -1) :
    (-c2 * (4 * pow2_nm2) * ap) *
        gram2 (-p * bp / ap) 1 1 1
              (-1 / ap) (-1 / (2 * ap)) 0 0
              (-1 / ap) 0 (-1 / (2 * ap)) 0
              (-bp / ap) (-bp / (2 * ap) + 1 / 2) (-bp / (2 * ap) + 1 / 2) (-bp / (4 * ap) + c2 / 4)
              x y z w
      = c2 * pow2_nm2 *
          (((2 - c2) * ap - p * bp) * x
           + (ap + (c2 - 2) * bp) * (w + y + z + 1)
           + ((p - 1) * bp + (c2 - 1) * (ap + bp)) * (y * z - w * x)) := by
  have hsc := gram2_scale ap (-p * bp / ap) 1 1 1
                (-1 / ap) (-1 / (2 * ap)) 0 0
                (-1 / ap) 0 (-1 / (2 * ap)) 0
                (-bp / ap) (-bp / (2 * ap) + 1 / 2) (-bp / (2 * ap) + 1 / 2) (-bp / (4 * ap) + c2 / 4)
                x y z w
  have c1 : ap * (-p * bp / ap) = -p * bp := by grind
  have c2_eq : ap * (-1 / ap) = -1 := by grind
  have c3 : ap * (-1 / (2 * ap)) = -1 / 2 := by grind
  have c4 : ap * (-bp / ap) = -bp := by grind
  have c5 : ap * (-bp / (2 * ap) + 1 / 2) = -bp / 2 + ap / 2 := by grind
  have c6 : ap * (-bp / (4 * ap) + c2 / 4) = -bp / 4 + ap * c2 / 4 := by grind
  rw [c1, c2_eq, c3, c4, c5, c6] at hsc
  have hp : (-c2 * (4 * pow2_nm2)) *
      gram2Scaled ap (-p * bp) (ap * 1) (ap * 1) (ap * 1)
                     (-1) (-1 / 2) (ap * 0) (ap * 0)
                     (-1) (ap * 0) (-1 / 2) (ap * 0)
                     (-bp) (-bp / 2 + ap / 2) (-bp / 2 + ap / 2) (-bp / 4 + ap * c2 / 4)
                     x y z w
      = ap * ap * ap * (c2 * pow2_nm2 *
          (((2 - c2) * ap - p * bp) * x
           + (ap + (c2 - 2) * bp) * (w + y + z + 1)
           + ((p - 1) * bp + (c2 - 1) * (ap + bp)) * (y * z - w * x))) := by
    dsimp only [gram2Scaled, det4, det3, det2]; grind
  have hhead : -c2 * (4 * pow2_nm2) * ap = (-c2 * (4 * pow2_nm2)) * ap := by grind
  rw [hhead]
  exact cancel_gram2 ap (-c2 * (4 * pow2_nm2)) _ _ _ ha hsc hp

/-- 7B. Sun Conjecture 4.2, `p ≡ 3 (mod 4)` (`I = J = {0, 1}` of `-H_p`). -/
theorem sun_conj_4_2_mod3 (eta c2 pow2_nm2 x y z w : Rat)
    (heta : eta * eta = 1) :
    (4 * pow2_nm2) *
        gram2 0 1 1 1
              (-eta) (-eta / 2) 0 0
              (-eta) 0 (-eta / 2) 0
              0 (-1 / 2) (-1 / 2) (-c2 / 4)
              x y z w
      = pow2_nm2 * ((c2 - 2) * x - (w + y + z + 1) + (1 - c2) * (y * z - w * x)) := by
  dsimp only [gram2, gram2Scaled, det4, det3, det2]; grind

/-!
  Conjectures 4.5 and 4.6 reduce to `(-1)^n H_p` via `s = n - j`, `t = n - k` with `u_R = u_C = R u`:
  for `A = (-1)^n H_p`, `1^T A⁻¹ 1 = (-1)^n p θ_p`, `1^T A⁻¹ (R u) = (-1)^n (-1)^n = 1`,
  `(R u)^T A⁻¹ (R u) = -(-1)^n (p - 2)/2`, `e_n^T A⁻¹ 1 = s_0`, `e_n^T A⁻¹ (R u) = 1/2`,
  `e_n^T A⁻¹ e_n = (-1)^n θ_p + 1/2`.
-/

/-- 8A. Sun Conjecture 4.5, `p ≡ 1 (mod 4)` (`I = J = ∅` of `H_p` with `u_R = R u`). -/
theorem sun_conj_4_5_mod1 (p ap bp c2 pow2_n x y z w : Rat)
    (ha : ap ≠ 0) :
    (-c2 * pow2_n * ap) * gram0 (-p * bp / ap) 1 1 (-(p - 2) / 2) x y z w
      = c2 * pow2_n * (p * bp * (x + ((p - 2) / 2) * (y * z - w * x))
                       + ap * (w * (x + (p - 2) / 2) - (y + 1) * (z + 1))) := by
  have hsc := gram0_scale ap (-p * bp / ap) 1 1 (-(p - 2) / 2) x y z w
  have c1 : ap * (-p * bp / ap) = -p * bp := by grind
  rw [c1] at hsc
  have hp : (-c2 * pow2_n) * gram0Scaled ap (-p * bp) (ap * 1) (ap * 1) (ap * (-(p - 2) / 2)) x y z w
      = ap * (c2 * pow2_n * (p * bp * (x + ((p - 2) / 2) * (y * z - w * x))
                             + ap * (w * (x + (p - 2) / 2) - (y + 1) * (z + 1)))) := by
    dsimp only [gram0Scaled, det2]; grind
  grind

/-- 8B. Sun Conjecture 4.5, `p ≡ 3 (mod 4)` (`I = J = ∅` of `-H_p` with `u_R = R u`). -/
theorem sun_conj_4_5_mod3 (p pow2_n x y z w : Rat) :
    pow2_n * gram0 0 1 1 ((p - 2) / 2) x y z w
      = pow2_n * (w * ((p - 2) / 2 - x) + (y + 1) * (z + 1)) := by
  dsimp only [gram0, gram0Scaled, det2]; grind

/-- 9A. Sun Conjecture 4.6(i) + NEW CLOSED FORM FOR `n_p` AND 4-VARIABLE EXTENSION (`p ≡ 1 mod 4`). -/
theorem sun_conj_4_6_i_new_np_mod1 (p ap bp c2 pow2_nm1 x y z w : Rat)
    (ha : ap ≠ 0) (hpell : ap * ap - p * bp * bp = -1) :
    let np := (p * (p - 1) * bp - 2 * (p - 3) * ap - 4) / 4
    let cw := ((p - 1) * ap - 2 * (p - 2) * bp) / 2;
    (-c2 * (2 * pow2_nm1) * ap) *
        gram1 (-p * bp / ap) 1 1 (-(p - 2) / 2)
              (-1 / ap) (1 / 2) (-1 / ap) (1 / 2) (-bp / ap + 1 / 2)
              x y z w
      = c2 * pow2_nm1 * ((p * bp - 2 * ap) * x + cw * w + 2 * (np + bp - ap) * (y * z - w * x)
                         + (2 * bp - ap - 1) * (y + z + 1) + 1) := by
  dsimp only
  have hsc := gram1_scale ap (-p * bp / ap) 1 1 (-(p - 2) / 2)
                (-1 / ap) (1 / 2) (-1 / ap) (1 / 2) (-bp / ap + 1 / 2) x y z w
  have c1 : ap * (-p * bp / ap) = -p * bp := by grind
  have c2_eq : ap * (-1 / ap) = -1 := by grind
  have c3 : ap * (-bp / ap + 1 / 2) = -bp + ap / 2 := by grind
  rw [c1, c2_eq, c3] at hsc
  have hp : (-c2 * (2 * pow2_nm1)) *
      gram1Scaled ap (-p * bp) (ap * 1) (ap * 1) (ap * (-(p - 2) / 2))
                     (-1) (ap * (1 / 2)) (-1) (ap * (1 / 2)) (-bp + ap / 2) x y z w
      = ap * ap * (c2 * pow2_nm1 * ((p * bp - 2 * ap) * x
          + ((p - 1) * ap - 2 * (p - 2) * bp) / 2 * w
          + 2 * ((p * (p - 1) * bp - 2 * (p - 3) * ap - 4) / 4 + bp - ap) * (y * z - w * x)
          + (2 * bp - ap - 1) * (y + z + 1) + 1)) := by
    dsimp only [gram1Scaled, det3, det2]; grind
  grind

/-- 9B. Sun Conjecture 4.6(ii), `p ≡ 3 (mod 4)` (`I = J = {n}` of `-H_p` with `u_R = R u`). -/
theorem sun_conj_4_6_ii_mod3 (p eta pow2_nm1 x y z w : Rat)
    (heta : eta * eta = 1) :
    (2 * pow2_nm1) *
        gram1 0 1 1 ((p - 2) / 2) eta (1 / 2) eta (1 / 2) (1 / 2) x y z w
      = pow2_nm1 * ((1 - eta) * (y + z + 2 * (y * z - w * x))
                    + (p - 3) * (y * z - w * x + w / 2) - 2 * x + 1) := by
  dsimp only [gram1, gram1Scaled, det3, det2]; grind

/-! ## 3. Companion Shifted Hankel Family Reduced to `H_p^{(-1)}` (Theorem 1.6B: Conjectures 4.3 & 4.4) -/

/-- 10A. Sun Conjecture 4.3, `p ≡ 1 (mod 4)` (`I = J = ∅` of `H_p^{(-1)}`, `(H_p^{(-1)})⁻¹ u = e_1`). -/
theorem sun_conj_4_3_mod1 (p ap bp c2 pow2_nm1 x y z w : Rat)
    (hd : p * bp - 2 * ap ≠ 0) :
    let dp := p * bp - 2 * ap;
    (c2 * pow2_nm1 * dp) * gram0 (p * (2 * bp - ap) / dp) 1 1 1 x y z w
      = c2 * pow2_nm1 * (dp * (w + y + z + 1) + (2 * bp - ap) * p * x
                         + ((p - 2) * ap - p * bp) * (y * z - w * x)) := by
  dsimp only
  have hsc := gram0_scale (p * bp - 2 * ap) (p * (2 * bp - ap) / (p * bp - 2 * ap)) 1 1 1 x y z w
  have c1 : (p * bp - 2 * ap) * (p * (2 * bp - ap) / (p * bp - 2 * ap)) = p * (2 * bp - ap) := by grind
  rw [c1] at hsc
  have hp : (c2 * pow2_nm1) *
      gram0Scaled (p * bp - 2 * ap) (p * (2 * bp - ap))
                  ((p * bp - 2 * ap) * 1) ((p * bp - 2 * ap) * 1) ((p * bp - 2 * ap) * 1) x y z w
      = (p * bp - 2 * ap) * (c2 * pow2_nm1 *
          ((p * bp - 2 * ap) * (w + y + z + 1) + (2 * bp - ap) * p * x
           + ((p - 2) * ap - p * bp) * (y * z - w * x))) := by
    dsimp only [gram0Scaled, det2]; grind
  grind

/-- 10B. Sun Conjecture 4.3, `p ≡ 3 (mod 4)` (`I = J = ∅` of `H_p^{(-1)}`). -/
theorem sun_conj_4_3_mod3 (p pow2_nm1 x y z w : Rat) :
    (2 * pow2_nm1) * gram0 (p / 2) 1 1 1 x y z w
      = pow2_nm1 * (2 * w * (1 - x) + 2 * (y + 1) * (z + 1) + p * ((w + 1) * x - y * z)) := by
  dsimp only [gram0, gram0Scaled, det2]; grind

theorem mul_div_cancel_self (d a : Rat) (hd : d ≠ 0) : d * (a / d) = a := by grind

theorem mul_div_mul_cancel (d k a : Rat) (hd : d ≠ 0) : d * (a / (k * d)) = a / k := by grind

/-- 11A. NEW THEOREM (Conjecture 4.4 extended to `p ≡ 1 (mod 4)`): `I = J = {n}` of `H_p^{(-1)}`. -/
theorem sun_conj_4_4_new_mod1 (p ap bp dp c2 pow2_nm2 x y z w : Rat)
    (hdp_def : dp = p * bp - 2 * ap) (hd : dp ≠ 0)
    (hpell : ap * ap - p * bp * bp = -1) :
    let hnn_num := (p - 4 - 2 * c2) * ap - ((2 - c2) * p - 8) * bp
    let cx := ((2 - c2) * p - 8) * ap - p * (p - 4 - 2 * c2) * bp
    let c1 := hnn_num
    let cyz := c1 - cx;
    (c2 * (2 * pow2_nm2) * dp) *
        gram1 (p * (2 * bp - ap) / dp) 1 1 1
              (-(p - 4) / (2 * dp)) 0 (-(p - 4) / (2 * dp)) 0 (hnn_num / (4 * dp))
              x y z w
      = (c2 * pow2_nm2 / 2) * (cx * x + c1 * (w + y + z + 1) + cyz * (y * z - w * x)) := by
  dsimp only
  let hnn_num := (p - 4 - 2 * c2) * ap - ((2 - c2) * p - 8) * bp
  have hp : (c2 * (2 * pow2_nm2)) *
      gram1Scaled dp (p * (2 * bp - ap)) (dp * 1) (dp * 1) (dp * 1)
                     (-(p - 4) / 2) (dp * 0) (-(p - 4) / 2) (dp * 0) (hnn_num / 4) x y z w
      = dp * dp * ((c2 * pow2_nm2 / 2) *
          ((((2 - c2) * p - 8) * ap - p * (p - 4 - 2 * c2) * bp) * x
           + hnn_num * (w + y + z + 1)
           + (hnn_num - (((2 - c2) * p - 8) * ap - p * (p - 4 - 2 * c2) * bp)) * (y * z - w * x))) := by
    clear hd
    subst hdp_def
    dsimp only [hnn_num, gram1Scaled, det3, det2]
    grind
  have hsc := gram1_scale dp (p * (2 * bp - ap) / dp) 1 1 1
                (-(p - 4) / (2 * dp)) 0 (-(p - 4) / (2 * dp)) 0 (hnn_num / (4 * dp)) x y z w
  rw [mul_div_cancel_self dp _ hd,
      mul_div_mul_cancel dp 2 _ hd,
      mul_div_mul_cancel dp 4 _ hd] at hsc
  have hhead : c2 * (2 * pow2_nm2) * dp = (c2 * (2 * pow2_nm2)) * dp := by
    clear hd hdp_def hp hsc hpell; grind
  rw [hhead]
  exact cancel_gram1 dp (c2 * (2 * pow2_nm2)) _ _ _ hd hsc hp

/-- 11B. Sun Conjecture 4.4, `p ≡ 3 (mod 4)` (`I = J = {n}` of `H_p^{(-1)}`). -/
theorem sun_conj_4_4_mod3 (p eta c2 pow2_nm2 x y z w : Rat)
    (heta : eta * eta = 1) :
    (4 * pow2_nm2) *
        gram1 (p / 2) 1 1 1 (eta * (p - 4) / 4) 0 (eta * (p - 4) / 4) 0 ((p - 4 - 2 * c2) / 8)
              x y z w
      = pow2_nm2 * (((p / 2) * (2 - c2) - 4) * x
                    + (p / 2 - 2 - c2) * (w + y + z + 1)
                    + ((p / 2) * (c2 - 1) + 2 - c2) * (y * z - w * x)) := by
  dsimp only [gram1, gram1Scaled, det3, det2]; grind

/-! ## 4. Primary Toeplitz–Legendre Family Reduced to `E_p` (Theorems 1.2 & 1.3) -/
/-!
  Note on `E_p = [χ(j - k)]_{0..n}`:
  * When `p ≡ 1 (mod 4)`, `E_p` is SYMMETRIC (`E_p^T = E_p`), `E_p e_0 = u` so `E_p⁻¹ u = e_0`
    and `u^T E_p⁻¹ = e_0^T`; also `(E_p e_1)_j = χ(j - 1)`, so `E_p⁻¹ (χ(j - 1)) = e_1`.
  * When `p ≡ 3 (mod 4)`, `E_p` is SKEW-SYMMETRIC (`E_p^T = -E_p`), `E_p e_0 = u` so `E_p⁻¹ u = e_0`,
    while `u^T E_p⁻¹ = (E_p⁻ᵀ u)^T = (-E_p⁻¹ u)^T = -e_0^T` and `1^T E_p⁻¹ = -(E_p⁻¹ 1)^T`!
-/

/-- 12A. Sun Conjecture 3.1(ii), `p ≡ 1 (mod 4)` (`I = J = ∅` of `E_p`). -/
theorem sun_conj_3_1_ii_mod1 (p ap2 bp2 c2 x y z w : Rat)
    (ha : ap2 ≠ 0) :
    (-ap2) * gram0 (-c2 * p * bp2 / ap2) 1 1 0 x y z w
      = ap2 * (w * x - (y + 1) * (z + 1)) + c2 * p * bp2 * x := by
  have hsc := gram0_scale ap2 (-c2 * p * bp2 / ap2) 1 1 0 x y z w
  have c1 : ap2 * (-c2 * p * bp2 / ap2) = -c2 * p * bp2 := by grind
  rw [c1] at hsc
  have hp : (-1 : Rat) * gram0Scaled ap2 (-c2 * p * bp2) (ap2 * 1) (ap2 * 1) (ap2 * 0) x y z w
      = ap2 * (ap2 * (w * x - (y + 1) * (z + 1)) + c2 * p * bp2 * x) := by
    dsimp only [gram0Scaled, det2]; grind
  grind

/-- 12B. Sun Conjecture 3.1(ii), `p ≡ 3 (mod 4)` (`I = J = ∅` of `E_p`, `1^T E_p⁻¹ u = 1`, `u^T E_p⁻¹ 1 = -1`). -/
theorem sun_conj_3_1_ii_mod3 (x y z w : Rat) :
    (1 : Rat) * gram0 0 1 (-1) 0 x y z w
      = w * x + (1 + y) * (1 - z) := by
  dsimp only [gram0, gram0Scaled, det2]; grind

/-- 13A. Sun Conjecture 3.2(ii), `p ≡ 1 (mod 4)` (`I = J = {n}` of `E_p`). -/
theorem sun_conj_3_2_ii_mod1 (p ap2 bp2 c2 x y z w : Rat)
    (ha : ap2 ≠ 0) (hc2 : c2 * c2 = 1) (hpell : ap2 * ap2 - p * bp2 * bp2 = -1) :
    (-ap2) *
        gram1 (-c2 * p * bp2 / ap2) 1 1 0 (-c2 / ap2) 0 (-c2 / ap2) 0 (-c2 * bp2 / ap2) x y z w
      = -ap2 * x - c2 * bp2 * (w * x - (y + 1) * (z + 1)) := by
  have hsc := gram1_scale ap2 (-c2 * p * bp2 / ap2) 1 1 0 (-c2 / ap2) 0 (-c2 / ap2) 0 (-c2 * bp2 / ap2) x y z w
  have c1 : ap2 * (-c2 * p * bp2 / ap2) = -c2 * p * bp2 := by grind
  have c2_eq : ap2 * (-c2 / ap2) = -c2 := by grind
  have c3 : ap2 * (-c2 * bp2 / ap2) = -c2 * bp2 := by grind
  rw [c1, c2_eq, c3] at hsc
  have hp : (-1 : Rat) *
      gram1Scaled ap2 (-c2 * p * bp2) (ap2 * 1) (ap2 * 1) (ap2 * 0) (-c2) (ap2 * 0) (-c2) (ap2 * 0) (-c2 * bp2) x y z w
      = ap2 * ap2 * (-ap2 * x - c2 * bp2 * (w * x - (y + 1) * (z + 1))) := by
    dsimp only [gram1Scaled, det3, det2]; grind
  grind

/-- 13B. Sun Conjecture 3.2(ii), `p ≡ 3 (mod 4)` (`I = J = {n}` of `E_p`). -/
theorem sun_conj_3_2_ii_mod3 (eta x y z w : Rat)
    (heta : eta * eta = 1) :
    (1 : Rat) * gram1 0 1 (-1) 0 (-eta) 0 eta 0 0 x y z w
      = x := by
  dsimp only [gram1, gram1Scaled, det3, det2]; grind

/-- 14A. Sun Conjecture 3.3, `p ≡ 1 (mod 4)` (`I = J = {0, n}` of `E_p` via `j' = j+1, k' = k+1`, `E_p⁻¹ u_R = e_1`). -/
theorem sun_conj_3_3_mod1 (p ap2 bp2 c2 x y z w : Rat)
    (ha : ap2 ≠ 0) (hc2 : c2 * c2 = 1) (hpell : ap2 * ap2 - p * bp2 * bp2 = -1) :
    (-ap2) *
        gram2 (-c2 * p * bp2 / ap2) 1 1 0
              (-c2 / ap2) (-c2 / ap2) 0 0
              (-c2 / ap2) 0 (-c2 / ap2) 0
              (-c2 * bp2 / ap2) (c2 * (ap2 - bp2) / ap2) (c2 * (ap2 - bp2) / ap2) (-c2 * bp2 / ap2)
              x y z w
      = c2 * (2 * ap2 - p * bp2) * x + (ap2 - 2 * bp2) * ((1 + y) * (1 + z) - w * x) := by
  have hsc := gram2_scale ap2 (-c2 * p * bp2 / ap2) 1 1 0
                (-c2 / ap2) (-c2 / ap2) 0 0 (-c2 / ap2) 0 (-c2 / ap2) 0
                (-c2 * bp2 / ap2) (c2 * (ap2 - bp2) / ap2) (c2 * (ap2 - bp2) / ap2) (-c2 * bp2 / ap2)
                x y z w
  have c1 : ap2 * (-c2 * p * bp2 / ap2) = -c2 * p * bp2 := by grind
  have c2_eq : ap2 * (-c2 / ap2) = -c2 := by grind
  have c3 : ap2 * (-c2 * bp2 / ap2) = -c2 * bp2 := by grind
  have c4 : ap2 * (c2 * (ap2 - bp2) / ap2) = c2 * (ap2 - bp2) := by grind
  rw [c1, c2_eq, c3, c4] at hsc
  have hp : (-1 : Rat) *
      gram2Scaled ap2 (-c2 * p * bp2) (ap2 * 1) (ap2 * 1) (ap2 * 0)
                      (-c2) (-c2) (ap2 * 0) (ap2 * 0) (-c2) (ap2 * 0) (-c2) (ap2 * 0)
                      (-c2 * bp2) (c2 * (ap2 - bp2)) (c2 * (ap2 - bp2)) (-c2 * bp2) x y z w
      = ap2 * ap2 * ap2 * (c2 * (2 * ap2 - p * bp2) * x + (ap2 - 2 * bp2) * ((1 + y) * (1 + z) - w * x)) := by
    dsimp only [gram2Scaled, det4, det3, det2]; grind
  grind

/-- 14B. Sun Conjecture 3.3 + ROBIN CHAPMAN'S 2003 CONJECTURE, `p ≡ 3 (mod 4)` (`I = J = {0, n}` of `E_p`). -/
theorem sun_conj_3_3_chapman_mod3 (eta c2 x y z w : Rat)
    (hc2 : c2 * c2 = 1) :
    (1 : Rat) *
        gram2 0 1 (-1) 0
              eta (-eta) 0 0
              (-eta) 0 eta 0
              0 (-c2) c2 0
              x y z w
      = w * x + (1 + y) * (1 - z) := by
  dsimp only [gram2, gram2Scaled, det4, det3, det2]; grind

/-- 15A. Sun Conjecture 3.5(ii), `p ≡ 1 (mod 4)` (`I = J = {0}` of `E_p`). -/
theorem sun_conj_3_5_ii_mod1 (p ap2 bp2 c2 x y z w : Rat)
    (ha : ap2 ≠ 0) (hc2 : c2 * c2 = 1) (hpell : ap2 * ap2 - p * bp2 * bp2 = -1) :
    (-ap2) *
        gram1 (-c2 * p * bp2 / ap2) 1 1 0 (-c2 / ap2) 1 (-c2 / ap2) 1 (-c2 * bp2 / ap2) x y z w
      = ap2 * (w - x) + c2 * (bp2 + (bp2 - 1) * (y + z) + ((p + 1) * bp2 - 2) * (y * z - w * x)) := by
  have hsc := gram1_scale ap2 (-c2 * p * bp2 / ap2) 1 1 0 (-c2 / ap2) 1 (-c2 / ap2) 1 (-c2 * bp2 / ap2) x y z w
  have c1 : ap2 * (-c2 * p * bp2 / ap2) = -c2 * p * bp2 := by grind
  have c2_eq : ap2 * (-c2 / ap2) = -c2 := by grind
  have c3 : ap2 * (-c2 * bp2 / ap2) = -c2 * bp2 := by grind
  rw [c1, c2_eq, c3] at hsc
  have hp : (-1 : Rat) *
      gram1Scaled ap2 (-c2 * p * bp2) (ap2 * 1) (ap2 * 1) (ap2 * 0) (-c2) (ap2 * 1) (-c2) (ap2 * 1) (-c2 * bp2) x y z w
      = ap2 * ap2 * (ap2 * (w - x) + c2 * (bp2 + (bp2 - 1) * (y + z) + ((p + 1) * bp2 - 2) * (y * z - w * x))) := by
    dsimp only [gram1Scaled, det3, det2]; grind
  grind

/-- 15B. Sun Conjecture 3.5(ii), `p ≡ 3 (mod 4)` (`I = J = {0}` of `E_p`). -/
theorem sun_conj_3_5_ii_mod3 (eta x y z w : Rat)
    (heta : eta * eta = 1) :
    (1 : Rat) * gram1 0 1 (-1) 0 eta (-1) (-eta) 1 0 x y z w
      = w + x - eta * (y + z) := by
  dsimp only [gram1, gram1Scaled, det3, det2]; grind

/-- 16A. Sun Conjecture 3.6(ii), `p ≡ 1 (mod 4)` (`I = J = {0, n}` of `E_p` with `E_p⁻¹ u = e_0`). -/
theorem sun_conj_3_6_ii_mod1 (p ap2 bp2 c2 x y z w : Rat)
    (ha : ap2 ≠ 0) (hc2 : c2 * c2 = 1) (hpell : ap2 * ap2 - p * bp2 * bp2 = -1) :
    let ep2 := ap2 - 2 * bp2;
    (-ap2) *
        gram2 (-c2 * p * bp2 / ap2) 1 1 0
              (-c2 / ap2) (-c2 / ap2) 1 0
              (-c2 / ap2) 1 (-c2 / ap2) 0
              (-c2 * bp2 / ap2) (c2 * (ap2 - bp2) / ap2) (c2 * (ap2 - bp2) / ap2) (-c2 * bp2 / ap2)
              x y z w
      = ep2 + c2 * ((2 * ap2 - p * bp2) * x - bp2 * w) + (ep2 + 1) * (y + z) + 2 * (bp2 - 1) * (w * x - y * z) := by
  dsimp only
  have hsc := gram2_scale ap2 (-c2 * p * bp2 / ap2) 1 1 0
                (-c2 / ap2) (-c2 / ap2) 1 0 (-c2 / ap2) 1 (-c2 / ap2) 0
                (-c2 * bp2 / ap2) (c2 * (ap2 - bp2) / ap2) (c2 * (ap2 - bp2) / ap2) (-c2 * bp2 / ap2)
                x y z w
  have c1 : ap2 * (-c2 * p * bp2 / ap2) = -c2 * p * bp2 := by grind
  have c2_eq : ap2 * (-c2 / ap2) = -c2 := by grind
  have c3 : ap2 * (-c2 * bp2 / ap2) = -c2 * bp2 := by grind
  have c4 : ap2 * (c2 * (ap2 - bp2) / ap2) = c2 * (ap2 - bp2) := by grind
  rw [c1, c2_eq, c3, c4] at hsc
  have hp : (-1 : Rat) *
      gram2Scaled ap2 (-c2 * p * bp2) (ap2 * 1) (ap2 * 1) (ap2 * 0)
                      (-c2) (-c2) (ap2 * 1) (ap2 * 0) (-c2) (ap2 * 1) (-c2) (ap2 * 0)
                      (-c2 * bp2) (c2 * (ap2 - bp2)) (c2 * (ap2 - bp2)) (-c2 * bp2) x y z w
      = ap2 * ap2 * ap2 * ((ap2 - 2 * bp2) + c2 * ((2 * ap2 - p * bp2) * x - bp2 * w)
          + ((ap2 - 2 * bp2) + 1) * (y + z) + 2 * (bp2 - 1) * (w * x - y * z)) := by
    dsimp only [gram2Scaled, det4, det3, det2]; grind
  grind

/-- 16B. Sun Conjecture 3.6(ii), `p ≡ 3 (mod 4)` (`I = J = {0, n}` of `E_p`). -/
theorem sun_conj_3_6_ii_mod3 (eta c2 x y z w : Rat)
    (heta : eta * eta = 1) (hc2 : c2 * c2 = 1) :
    (1 : Rat) *
        gram2 0 1 (-1) 0
              eta (-eta) (-1) 0
              (-eta) 1 eta 0
              0 (-c2) c2 0
              x y z w
      = 1 + (1 - eta * c2) * (2 * (w * x - y * z) + y - z) := by
  dsimp only [gram2, gram2Scaled, det4, det3, det2]; grind

/-!
  Conjecture 4.8 (`0 ≤ j, k ≤ n - 1` of `χ(j - k + 1)`):
  Shift `j' = j + 1 ∈ {1..n}` (delete row `I = {0}`, `i_1 = 0`) and keep `k' = k ∈ {0..n-1}`
  (delete column `J = {n}`, `j_1 = n`). Sign factor in Theorem 1 is `(-1)^{0 + n} = (-1)^n`!
  Row vector `u_R` has `(u_R)_{j'} = χ(j' - 1) = (E_p e_1)_{j'}`, so `E_p⁻¹ u_R = e_1`.
  Column vector `u_C` has `(u_C)_{k'} = χ(k') = (E_p e_0)_{k'}`, so `u_C^T E_p⁻¹ = ± e_0^T`
  (`+e_0^T` when `p ≡ 1 mod 4`, `-e_0^T` when `p ≡ 3 mod 4`), and `u_C^T E_p⁻¹ u_R = u_C^T e_1 = χ(1) = 1`.
  Thus `V^T E_p⁻¹ e_0 = ( (1^T E_p⁻¹)_0, (u_C^T E_p⁻¹)_0 )^T = ( (1^T E_p⁻¹)_0, ± 1 )^T`,
  while `e_n^T E_p⁻¹ U = ( (E_p⁻¹ 1)_n, e_n^T e_1 ) = ( (E_p⁻¹ 1)_n, 0 )` and `e_n^T E_p⁻¹ e_0 = (E_p⁻¹)_{n, 0}`.
-/

/-- 17A. Sun Conjecture 4.8, `p ≡ 1 (mod 4)` (`I = {0}, J = {n}` of `E_p`, `(-1)^n = +1`). -/
theorem sun_conj_4_8_mod1 (p ap2 bp2 c2 x y z w : Rat)
    (ha : ap2 ≠ 0) (hc2 : c2 * c2 = 1) (hpell : ap2 * ap2 - p * bp2 * bp2 = -1) :
    (-ap2) *
        gram1 (-c2 * p * bp2 / ap2) 1 1 1
              (-c2 / ap2) 1 (-c2 / ap2) 0 (c2 * (ap2 - bp2) / ap2)
              x y z w
      = (p * bp2 - ap2) * ((w + 1) * x - y * z) + c2 * (w * x - (y + 1) * z)
        + c2 * (bp2 - ap2) * (w * (1 - x) + (y + 1) * (z + 1)) := by
  have hsc := gram1_scale ap2 (-c2 * p * bp2 / ap2) 1 1 1
                (-c2 / ap2) 1 (-c2 / ap2) 0 (c2 * (ap2 - bp2) / ap2) x y z w
  have c1 : ap2 * (-c2 * p * bp2 / ap2) = -c2 * p * bp2 := by grind
  have c2_eq : ap2 * (-c2 / ap2) = -c2 := by grind
  have c3 : ap2 * (c2 * (ap2 - bp2) / ap2) = c2 * (ap2 - bp2) := by grind
  rw [c1, c2_eq, c3] at hsc
  have hp : (-1 : Rat) *
      gram1Scaled ap2 (-c2 * p * bp2) (ap2 * 1) (ap2 * 1) (ap2 * 1)
                      (-c2) (ap2 * 1) (-c2) (ap2 * 0) (c2 * (ap2 - bp2)) x y z w
      = ap2 * ap2 * ((p * bp2 - ap2) * ((w + 1) * x - y * z) + c2 * (w * x - (y + 1) * z)
                     + c2 * (bp2 - ap2) * (w * (1 - x) + (y + 1) * (z + 1))) := by
    dsimp only [gram1Scaled, det3, det2]; grind
  grind

/-- 17B. Sun Conjecture 4.8, `p ≡ 3 (mod 4)` (`I = {0}, J = {n}` of `E_p`, `(-1)^n = -1`). -/
theorem sun_conj_4_8_mod3 (eta c2 x y z w : Rat)
    (heta : eta * eta = 1) :
    (-1 : Rat) *
        gram1 0 1 (-1) 1 eta (-1) eta 0 c2 x y z w
      = x - c2 * (w + y - z + 1) - eta * z + (1 + eta - c2) * (w * x - y * z) := by
  dsimp only [gram1, gram1Scaled, det3, det2]; grind

/-!
  Conjectures 4.7 and 4.9 (`0 ≤ j, k ≤ n` and `1 ≤ j, k ≤ n` of `χ(j - k + 1)`):
  Using the shifted Legendre vector `u_+ = (χ(1), ..., χ(n+1))^T`:
  * Conjecture 4.7 reduces via moving column `0` to column `n` (sign `(-1)^n`) and rank-3
    Sylvester determinant reduction (after adding `χ(n+1) * Row 3` to `Row 2`) to `(-1)^n det(E_p)`
    times `gram1 (1^T E_p⁻¹ 1) 1 (u_+^T E_p⁻¹ 1) 1 ((1^T E_p⁻¹ u_+) - 1) (u_+^T E_p⁻¹ u_+) (E_p⁻¹ 1)_n 0 (E_p⁻¹ u_+)_n`.
  * Conjecture 4.9 reduces via `i = j ∈ {1..n}` (`I = {0}`) and `l = k - 1 ∈ {0..n-1}` (`J = {n}`,
    sign `(-1)^n`) directly by Theorem 1 to `(-1)^n det(E_p)` times
    `gram1 (1^T E_p⁻¹ 1) 1 (u_+^T E_p⁻¹ 1) 1 (1^T E_p⁻¹)_0 (u_+^T E_p⁻¹)_0 (E_p⁻¹ 1)_n 0 (E_p⁻¹)_{n, 0}`.
-/

/-- 18A. Sun Conjecture 4.7, `p ≡ 1 (mod 4)` (`(-1)^n = +1`). -/
theorem sun_conj_4_7_mod1 (p ap2 bp2 c2 x y z w : Rat)
    (ha : ap2 ≠ 0) (hc2 : c2 * c2 = 1) (hpell : ap2 * ap2 - p * bp2 * bp2 = -1) :
    ((-1 : Rat) * ap2) *
        gram1 (-c2 * p * bp2 / ap2) 1 ((ap2 - p) / ap2) 1
              (-p / ap2) (-c2 * p * (p * bp2 - 2 * ap2) / ap2)
              (-c2 / ap2) 0 ((ap2 - p * bp2) / ap2)
              x y z w
      = (p * bp2 - ap2) * (w * (1 - x) + (y + 1) * (z + 1))
        + p * (w * x - (y + 1) * z + c2 * (bp2 - ap2) * ((1 + w) * x - y * z)) := by
  have hp : (-1 : Rat) *
      gram1Scaled ap2 (-c2 * p * bp2) (ap2 * 1) (ap2 - p) (ap2 * 1)
                      (-p) (-c2 * p * (p * bp2 - 2 * ap2))
                      (-c2) (ap2 * 0) (ap2 - p * bp2) x y z w
      = ap2 * ap2 * ((p * bp2 - ap2) * (w * (1 - x) + (y + 1) * (z + 1))
          + p * (w * x - (y + 1) * z + c2 * (bp2 - ap2) * ((1 + w) * x - y * z))) := by
    clear ha
    dsimp only [gram1Scaled, det3, det2]; grind
  have hsc := gram1_scale ap2 (-c2 * p * bp2 / ap2) 1 ((ap2 - p) / ap2) 1
                (-p / ap2) (-c2 * p * (p * bp2 - 2 * ap2) / ap2)
                (-c2 / ap2) 0 ((ap2 - p * bp2) / ap2) x y z w
  rw [mul_div_cancel_self ap2 _ ha,
      mul_div_cancel_self ap2 _ ha,
      mul_div_cancel_self ap2 _ ha,
      mul_div_cancel_self ap2 _ ha,
      mul_div_cancel_self ap2 _ ha,
      mul_div_cancel_self ap2 _ ha] at hsc
  exact cancel_gram1 ap2 (-1) _ _ _ ha hsc hp

/-- 18B. Sun Conjecture 4.7, `p ≡ 3 (mod 4)` (`(-1)^n = -1`). -/
theorem sun_conj_4_7_mod3 (p eta c2 x y z w : Rat)
    (heta : eta * eta = 1) :
    (-1 : Rat) *
        gram1 0 1 (p * c2 * eta - 1) 1 (-p * c2 * eta) 0 eta 0 (-1) x y z w
      = 1 - c2 * p * x + w + y + (p * c2 * eta - 1) * z
        + (p * c2 * (1 + eta) - 1) * (y * z - w * x) := by
  dsimp only [gram1, gram1Scaled, det3, det2]; grind

/-- 19A. Sun Conjecture 4.9, `p ≡ 1 (mod 4)` (`I = {0}, J = {n}` of `E_p` with `V = [1, u_+]`). -/
theorem sun_conj_4_9_mod1 (p ap2 bp2 c2 x y z w : Rat)
    (ha : ap2 ≠ 0) (hc2 : c2 * c2 = 1) (hpell : ap2 * ap2 - p * bp2 * bp2 = -1) :
    ((-1 : Rat) * ap2) *
        gram1 (-c2 * p * bp2 / ap2) 1 ((ap2 - p) / ap2) 1
              (-c2 / ap2) ((((p + 1) / 2) * ap2 - p * bp2) / ap2)
              (-c2 / ap2) 0 (c2 * (ap2 - bp2) / ap2)
              x y z w
      = c2 * ((p - 1) / 2) * ((y + 1) * z - w * x)
        + (p * bp2 - ap2) * ((w + 1) * x - y * z)
        + c2 * (bp2 - ap2) * (w * (1 - x) + (y + 1) * (z + 1)) := by
  have hp : (-1 : Rat) *
      gram1Scaled ap2 (-c2 * p * bp2) (ap2 * 1) (ap2 - p) (ap2 * 1)
                      (-c2) (((p + 1) / 2) * ap2 - p * bp2)
                      (-c2) (ap2 * 0) (c2 * (ap2 - bp2)) x y z w
      = ap2 * ap2 * (c2 * ((p - 1) / 2) * ((y + 1) * z - w * x)
          + (p * bp2 - ap2) * ((w + 1) * x - y * z)
          + c2 * (bp2 - ap2) * (w * (1 - x) + (y + 1) * (z + 1))) := by
    clear ha
    dsimp only [gram1Scaled, det3, det2]; grind
  have hsc := gram1_scale ap2 (-c2 * p * bp2 / ap2) 1 ((ap2 - p) / ap2) 1
                (-c2 / ap2) ((((p + 1) / 2) * ap2 - p * bp2) / ap2)
                (-c2 / ap2) 0 (c2 * (ap2 - bp2) / ap2) x y z w
  rw [mul_div_cancel_self ap2 _ ha,
      mul_div_cancel_self ap2 _ ha,
      mul_div_cancel_self ap2 _ ha,
      mul_div_cancel_self ap2 _ ha,
      mul_div_cancel_self ap2 _ ha] at hsc
  exact cancel_gram1 ap2 (-1) _ _ _ ha hsc hp

/-- 19B. Sun Conjecture 4.9, `p ≡ 3 (mod 4)` (`I = {0}, J = {n}` of `E_p` with `V = [1, u_+]`). -/
theorem sun_conj_4_9_mod3 (p eta c2 x y z w : Rat)
    (heta : eta * eta = 1) (hc2 : c2 * c2 = 1) :
    (-1 : Rat) *
        gram1 0 1 (p * c2 * eta - 1) 1 eta ((p - 1) / 2) eta 0 c2 x y z w
      = (w + 1) * x - y * z + c2 * ((y + 1) * (z - 1) - w * (x + 1))
        + eta * ((p + 1) / 2) * (w * x - (y + 1) * z) := by
  dsimp only [gram1, gram1Scaled, det3, det2]; grind

/-! ## 5. Ren & Sun Conjecture 1.1 (arXiv:2507.18589) + Exact Closed Form of `d_p` -/
/-!
  Recall `C_p(x)` is obtained from `E_p` by deleting row `I = {1}` and column `J = {0}` (`(-1)^{1+0} = -1`):
  * For `p ≡ 1 (mod 4)` (`(-1)^n = +1`): `C_p(x) = (E_p + x 1 1^T)[{1}^c, {0}^c]`, so by Theorem 1 (`y=z=w=0`):
      `det C_p(x) = (-1) * det(E_p) * det [[1 + x (1^T E_p⁻¹ 1), (1^T E_p⁻¹)_1], [x (E_p⁻¹ 1)_0, (E_p⁻¹)_{0, 1}]]`.
  * For `p ≡ 3 (mod 4)` (`(-1)^n = -1`): multiplying row 0 by `-1` gives `tilde_1 = 1 - 2 e_0`, so
      `det C_p(x) = - (-1) * det(E_p) * det [[1 + x (1^T E_p⁻¹ tilde_1), (1^T E_p⁻¹)_1], [x (E_p⁻¹ tilde_1)_0, (E_p⁻¹)_{0, 1}]]`
    where `1^T E_p⁻¹ tilde_1 = 0 - 2 (1^T E_p⁻¹)_0 = -2 (-(E_p⁻¹ 1)_0) = -2 η_p`,
    `(E_p⁻¹ tilde_1)_0 = (E_p⁻¹ 1)_0 - 2 (E_p⁻¹)_{0,0} = -η_p`, `(1^T E_p⁻¹)_1 = -(E_p⁻¹ 1)_1 = -((p-1)/2) η_p`,
    and `(E_p⁻¹)_{0,1} = -χ(2) = (-1)^{(p-3)/4}` for every prime `p ≡ 3 (mod 4)`.
-/

/-- 20A. Ren–Sun Conjecture 1.1 (`p ≡ 1 mod 4`) + NEW EXACT CLOSED FORM `d_p = ((p+1)/2) a_p' - p b_p'`. -/
theorem ren_sun_conj_1_1_new_dp_mod1 (p ap2 bp2 c2 x : Rat)
    (ha : ap2 ≠ 0) (hc2 : c2 * c2 = 1) (hpell : ap2 * ap2 - p * bp2 * bp2 = -1) :
    let dp := ((p + 1) / 2) * ap2 - p * bp2;
    (-1 : Rat) * (-ap2) *
        det2 (1 + x * (-c2 * p * bp2 / ap2)) (-c2 * ((p + 1) / 2) / ap2)
             (x * (-c2 / ap2))               (c2 * (ap2 - ((p + 1) / 2) * bp2) / ap2)
      = c2 * (ap2 - ((p + 1) / 2) * bp2) + dp * x := by
  dsimp only
  have hsc := det2_row_scale ap2
                (1 + x * (-c2 * p * bp2 / ap2)) (-c2 * ((p + 1) / 2) / ap2)
                (x * (-c2 / ap2))               (c2 * (ap2 - ((p + 1) / 2) * bp2) / ap2)
  have e1 : ap2 * (1 + x * (-c2 * p * bp2 / ap2)) = ap2 - c2 * p * bp2 * x := by grind
  have e2 : ap2 * (-c2 * ((p + 1) / 2) / ap2) = -c2 * ((p + 1) / 2) := by grind
  have e3 : ap2 * (x * (-c2 / ap2)) = -c2 * x := by grind
  have e4 : ap2 * (c2 * (ap2 - ((p + 1) / 2) * bp2) / ap2) = c2 * (ap2 - ((p + 1) / 2) * bp2) := by grind
  rw [e1, e2, e3, e4] at hsc
  have hp : det2 (ap2 - c2 * p * bp2 * x) (-c2 * ((p + 1) / 2))
                 (-c2 * x)               (c2 * (ap2 - ((p + 1) / 2) * bp2))
      = ap2 * (c2 * (ap2 - ((p + 1) / 2) * bp2) + (((p + 1) / 2) * ap2 - p * bp2) * x) := by
    dsimp only [det2]; grind
  grind

/-- 20B. Ren–Sun Conjecture 1.1 (`p ≡ 3 mod 4`), using `(E_p⁻¹)_{0,1} = -χ(2) = (-1)^{(p-3)/4}`. -/
theorem ren_sun_conj_1_1_mod3 (p eta c2 x : Rat)
    (heta : eta * eta = 1) :
    (1 : Rat) *
        det2 (1 + x * (-2 * eta)) (-((p - 1) / 2) * eta)
             (x * (-eta))         (-c2)
      = -c2 + (2 * c2 * eta - (p - 1) / 2) * x := by
  dsimp only [det2]; grind

end LegendreDeterminants
