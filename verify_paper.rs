//! Exact Rational Verification Suite for:
//! "Boundary Inverses of Toeplitz--Legendre Matrices and Resolutions of Conjectures of Chapman, Sun, and Ren--Sun"
//!
//! Uses exact 128-bit rational arithmetic (`Frac`) to verify across all primes 5 <= p <= 37:
//!   1. Theorem 1.1: Universal Bordered-Minor Reduction Identity
//!   2. Theorems 1.2 & 1.3: Master Boundary Inverses of Toeplitz-Legendre Matrices E_p (p = 3 mod 4 and p = 1 mod 4)
//!   3. Theorem 1.6(A)-(B): Companion Master Boundary Inverses of Hankel-Legendre Matrices H_p and H_p^{(-1)}
//!   4. Exact 4-variable polynomial identities in Q[x, y, z, w] (tested on all 16 vertices of {0,1}^4
//!      plus generic rational tuple (3/2, -5/3, 7/5, -11/7)) for:
//!      - Z.-W. Sun (arXiv:2405.03626): Conjectures 3.1(i), 3.1(ii), 3.2(i), 3.2(ii),
//!        3.3 (including R. Chapman's 2003 conjecture), 3.5(i), 3.5(ii), 3.6(i), 3.6(ii),
//!        4.1(i), 4.1(ii), 4.2, 4.3, 4.4 (+ new p = 1 mod 4 closed-form theorem),
//!        4.5, 4.6(i) (+ exact closed form of n_p and 4-variable theorem), 4.6(ii),
//!        4.7, 4.8, and 4.9;
//!      - C.-K. Ren & Z.-W. Sun (arXiv:2507.18589): Conjecture 1.1 (+ exact closed form of d_p).

use std::f64::consts::PI;

fn gcd(mut a: i128, mut b: i128) -> i128 {
    a = a.abs();
    b = b.abs();
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    if a == 0 { 1 } else { a }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Frac(i128, i128);

impl Frac {
    fn new(n: i128, d: i128) -> Self {
        assert!(d != 0, "division by zero");
        if n == 0 {
            return Frac(0, 1);
        }
        let s = if d < 0 { -1 } else { 1 };
        let g = gcd(n, d);
        Frac(s * (n / g), s * (d / g))
    }
    fn int(n: i128) -> Self {
        Frac(n, 1)
    }
    fn neg(self) -> Self {
        Frac(-self.0, self.1)
    }
    fn add(self, o: Self) -> Self {
        let g = gcd(self.1, o.1);
        let num = self.0 * (o.1 / g) + o.0 * (self.1 / g);
        let den = (self.1 / g) * o.1;
        Frac::new(num, den)
    }
    fn sub(self, o: Self) -> Self {
        self.add(o.neg())
    }
    fn mul(self, o: Self) -> Self {
        let g1 = gcd(self.0, o.1);
        let g2 = gcd(o.0, self.1);
        Frac::new((self.0 / g1) * (o.0 / g2), (self.1 / g2) * (o.1 / g1))
    }
    fn div(self, o: Self) -> Self {
        assert!(o.0 != 0, "Frac::div by zero");
        self.mul(Frac::new(o.1, o.0))
    }
}

fn legendre(mut a: i128, p: i128) -> i128 {
    a = ((a % p) + p) % p;
    if a == 0 {
        return 0;
    }
    let mut base = a;
    let mut exp = (p - 1) / 2;
    let mut res = 1i128;
    while exp > 0 {
        if exp & 1 == 1 {
            res = (res * base) % p;
        }
        base = (base * base) % p;
        exp >>= 1;
    }
    if res == p - 1 { -1 } else { res }
}

fn det_frac(mut a: Vec<Vec<Frac>>) -> Frac {
    let m = a.len();
    if m == 0 {
        return Frac::int(1);
    }
    let mut det = Frac::int(1);
    for col in 0..m {
        let mut piv = col;
        while piv < m && a[piv][col].0 == 0 {
            piv += 1;
        }
        if piv == m {
            return Frac::int(0);
        }
        if piv != col {
            a.swap(piv, col);
            det = det.neg();
        }
        let pval = a[col][col];
        det = det.mul(pval);
        for i in (col + 1)..m {
            if a[i][col].0 != 0 {
                let f = a[i][col].div(pval);
                for j in col..m {
                    let s = f.mul(a[col][j]);
                    a[i][j] = a[i][j].sub(s);
                }
            }
        }
    }
    det
}

fn invert_frac(mat: &Vec<Vec<Frac>>) -> (Frac, Vec<Vec<Frac>>) {
    let m = mat.len();
    let mut a = vec![vec![Frac::int(0); 2 * m]; m];
    for i in 0..m {
        for j in 0..m {
            a[i][j] = mat[i][j];
        }
        a[i][m + i] = Frac::int(1);
    }
    let mut det = Frac::int(1);
    for col in 0..m {
        let mut piv = col;
        while piv < m && a[piv][col].0 == 0 {
            piv += 1;
        }
        assert!(piv < m, "singular matrix in invert_frac");
        if piv != col {
            a.swap(piv, col);
            det = det.neg();
        }
        let pval = a[col][col];
        det = det.mul(pval);
        for j in col..(2 * m) {
            a[col][j] = a[col][j].div(pval);
        }
        for i in 0..m {
            if i != col && a[i][col].0 != 0 {
                let f = a[i][col];
                for j in col..(2 * m) {
                    let s = f.mul(a[col][j]);
                    a[i][j] = a[i][j].sub(s);
                }
            }
        }
    }
    let inv = (0..m).map(|i| a[i][m..(2 * m)].to_vec()).collect();
    (det, inv)
}

fn dot(u: &[Frac], v: &[Frac]) -> Frac {
    u.iter()
        .zip(v.iter())
        .fold(Frac::int(0), |acc, (&x, &y)| acc.add(x.mul(y)))
}

/// Computes h(-p) for prime p > 3 with p = 3 (mod 4) via Dirichlet's exact class number formula.
fn class_number_imag(p: i128) -> i128 {
    let s: i128 = (1..p).map(|a| a * legendre(a, p)).sum();
    assert!(-s % p == 0);
    -s / p
}

/// Computes (a_p, b_p) and (a_p', b_p') for prime p = 1 (mod 4) from Dirichlet's cyclotomic unit
/// formula prod_{k=1}^{(p-1)/2} sin(pi k / p)^(-chi(k)) = eps_p^{h(p)}, certified by exact
/// integer norm check (2 a_p)^2 - p (2 b_p)^2 == -4.
fn real_quadratic_units(p: i128) -> ((Frac, Frac), (Frac, Frac)) {
    let pf = p as f64;
    let mut log_eps = 0.0f64;
    for k in 1..=((p - 1) / 2) {
        let ch = legendre(k, p) as f64;
        log_eps -= ch * (PI * (k as f64) / pf).sin().ln();
    }
    let xi = log_eps.exp();
    let two_a = (xi - 1.0 / xi).round() as i128;
    let two_b = ((xi + 1.0 / xi) / pf.sqrt()).round() as i128;
    assert_eq!(
        two_a * two_a - p * two_b * two_b,
        -4,
        "Exact Pell norm check failed for p={}",
        p
    );
    let ap = Frac::new(two_a, 2);
    let bp = Frac::new(two_b, 2);

    let (ap2, bp2) = if legendre(2, p) == 1 {
        (ap, bp)
    } else {
        // (a + b sqrt(p))^3 = a(a^2 + 3 p b^2) + b(3 a^2 + p b^2) sqrt(p)
        let pf_f = Frac::int(p);
        let a2 = ap.mul(ap);
        let pb2 = pf_f.mul(bp).mul(bp);
        (
            ap.mul(a2.add(Frac::int(3).mul(pb2))),
            bp.mul(Frac::int(3).mul(a2).add(pb2)),
        )
    };
    assert_eq!(
        ap2.mul(ap2).sub(Frac::int(p).mul(bp2).mul(bp2)),
        Frac::int(-1),
        "Exact Pell norm check for (a_p', b_p') failed at p={}",
        p
    );
    ((ap, bp), (ap2, bp2))
}

fn verify_boundary_theorems(p: i128) {
    let n = ((p - 1) / 2) as usize;
    let m = n + 1;
    let c2 = Frac::int(legendre(2, p));
    let sgn_n = if n % 2 == 0 { Frac::int(1) } else { Frac::int(-1) };
    let ones = vec![Frac::int(1); m];
    let u_vec: Vec<Frac> = (0..=n).map(|j| Frac::int(legendre(j as i128, p))).collect();
    let ru_vec: Vec<Frac> = (0..=n)
        .map(|j| Frac::int(legendre((n - j) as i128, p)))
        .collect();

    // --- 1. Verify Theorem 2A: Master Boundary Inverse of H_p = [chi(j+k)]_{0..n} ---
    let hp: Vec<Vec<Frac>> = (0..=n)
        .map(|j| {
            (0..=n)
                .map(|k| Frac::int(legendre((j + k) as i128, p)))
                .collect()
        })
        .collect();
    let (det_h, inv_h) = invert_frac(&hp);
    let h_inv_1: Vec<Frac> = inv_h.iter().map(|r| dot(r, &ones)).collect();
    let h_inv_u: Vec<Frac> = inv_h.iter().map(|r| dot(r, &u_vec)).collect();
    let q_h: Vec<Frac> = inv_h.iter().map(|r| dot(r, &ru_vec)).collect();

    let (theta_p, s0_h, expected_det_h) = if p % 4 == 1 {
        let ((ap, bp), _) = real_quadratic_units(p);
        (
            bp.neg().div(ap),
            Frac::int(-1).div(ap),
            c2.neg().mul(Frac::int(1i128 << n)).mul(ap),
        )
    } else {
        let h = class_number_imag(p);
        let eta = if ((h - 1) / 2) % 2 == 0 {
            Frac::int(1)
        } else {
            Frac::int(-1)
        };
        (Frac::int(0), eta, Frac::int(1i128 << n))
    };

    assert_eq!(det_h, expected_det_h, "det(H_p) mismatch at p={}", p);
    for i in 0..m {
        let expected = if i == 0 { Frac::int(1) } else { Frac::int(0) };
        assert_eq!(h_inv_u[i], expected, "H_p^-1 u mismatch at p={}", p);
    }
    assert_eq!(
        dot(&ones, &h_inv_1),
        Frac::int(p).mul(theta_p),
        "1^T H_p^-1 1 mismatch at p={}",
        p
    );
    assert_eq!(h_inv_1[0], s0_h);
    assert_eq!(h_inv_1[1], s0_h.div(Frac::int(2)));
    assert_eq!(h_inv_1[n], s0_h.mul(sgn_n));

    // 3x3 boundary corner {0, 1, n} of H_p^-1
    let idxs = [0usize, 1, n];
    let v_corner = [Frac::int(1), Frac::new(1, 2), Frac::int(1)];
    let base_corner = [
        [Frac::int(0), Frac::new(1, 2), Frac::int(0)],
        [Frac::new(1, 2), c2.div(Frac::int(4)), Frac::int(0)],
        [Frac::int(0), Frac::int(0), sgn_n.div(Frac::int(2))],
    ];
    for a in 0..3 {
        for b in 0..3 {
            let pred = theta_p
                .mul(v_corner[a])
                .mul(v_corner[b])
                .add(base_corner[a][b]);
            assert_eq!(
                inv_h[idxs[a]][idxs[b]],
                pred,
                "H_p^-1 corner ({},{}) mismatch at p={}",
                idxs[a],
                idxs[b],
                p
            );
        }
    }
    // q_H = H_p^-1 (R u) identities
    assert_eq!(dot(&ones, &q_h), sgn_n);
    assert_eq!(dot(&u_vec, &q_h), Frac::int(legendre(n as i128, p)));
    assert_eq!(dot(&ru_vec, &q_h), Frac::new(-(p - 2), 2));
    assert_eq!(q_h[0], Frac::int(1));
    assert_eq!(q_h[1], Frac::new(-1, 2));
    assert_eq!(q_h[n], sgn_n.div(Frac::int(2)));

    // --- 2. Verify Theorem 2B: Shifted Hankel H_p^{(-1)} = [chi(j+k-1)]_{0..n} ---
    let hm1: Vec<Vec<Frac>> = (0..=n)
        .map(|j| {
            (0..=n)
                .map(|k| Frac::int(legendre(j as i128 + k as i128 - 1, p)))
                .collect()
        })
        .collect();
    let (det_hm1, inv_hm1) = invert_frac(&hm1);
    let hm1_inv_1: Vec<Frac> = inv_hm1.iter().map(|r| dot(r, &ones)).collect();
    if p % 4 == 1 {
        let ((ap, bp), _) = real_quadratic_units(p);
        let dp = Frac::int(p).mul(bp).sub(Frac::int(2).mul(ap));
        assert_eq!(
            det_hm1,
            c2.mul(Frac::int(1i128 << (n - 1))).mul(dp),
            "det(H^{{(-1)}}) mismatch at p={}",
            p
        );
        assert_eq!(
            dot(&ones, &hm1_inv_1),
            Frac::int(p).mul(Frac::int(2).mul(bp).sub(ap)).div(dp)
        );
        assert_eq!(
            hm1_inv_1[n],
            Frac::int(-(p - 4)).div(Frac::int(2).mul(dp))
        );
        let num_nn = Frac::int(p - 4 - 2 * c2.0)
            .mul(ap)
            .sub(Frac::int((2 - c2.0) * p - 8).mul(bp));
        assert_eq!(inv_hm1[n][n], num_nn.div(Frac::int(4).mul(dp)));
    } else {
        let h = class_number_imag(p);
        let eta = if ((h - 1) / 2) % 2 == 0 {
            Frac::int(1)
        } else {
            Frac::int(-1)
        };
        assert_eq!(det_hm1, Frac::int(1i128 << n));
        assert_eq!(dot(&ones, &hm1_inv_1), Frac::new(p, 2));
        assert_eq!(hm1_inv_1[n], eta.mul(Frac::new(p - 4, 4)));
        assert_eq!(inv_hm1[n][n], Frac::new(p - 4 - 2 * c2.0, 8));
    }

    // --- 3. Verify Theorems 3 & 4: Master Boundary Inverse of E_p = [chi(j-k)]_{0..n} and E_p^-1 u_+ ---
    let ep: Vec<Vec<Frac>> = (0..=n)
        .map(|j| {
            (0..=n)
                .map(|k| Frac::int(legendre(j as i128 - k as i128, p)))
                .collect()
        })
        .collect();
    let (det_e, inv_e) = invert_frac(&ep);
    let e_inv_1: Vec<Frac> = inv_e.iter().map(|r| dot(r, &ones)).collect();
    let up_vec: Vec<Frac> = (0..=n)
        .map(|j| Frac::int(legendre((j + 1) as i128, p)))
        .collect();
    let e_inv_up: Vec<Frac> = inv_e.iter().map(|r| dot(r, &up_vec)).collect();
    if p % 4 == 3 {
        let h = class_number_imag(p);
        let eta = if ((h - 1) / 2) % 2 == 0 {
            Frac::int(1)
        } else {
            Frac::int(-1)
        };
        assert_eq!(det_e, Frac::int(1));
        assert_eq!(dot(&ones, &e_inv_1), Frac::int(0));
        assert_eq!(e_inv_1[0], eta.neg());
        assert_eq!(e_inv_1[1], Frac::int(n as i128).mul(eta));
        assert_eq!(e_inv_1[n - 1], Frac::int(-(n as i128)).mul(eta));
        assert_eq!(e_inv_1[n], eta);
        assert_eq!(inv_e[0][0], Frac::int(0));
        assert_eq!(inv_e[n][n], Frac::int(0));
        assert_eq!(inv_e[0][1], c2.neg());
        assert_eq!(inv_e[0][n], c2.neg());
        assert_eq!(inv_e[n - 1][n], c2.neg());
        // Shifted vector u_+ = (chi(1), ..., chi(n+1))^T identities:
        assert_eq!(e_inv_up[0], Frac::int(-(n as i128)));
        assert_eq!(e_inv_up[n], Frac::int(-1));
        assert_eq!(
            dot(&ones, &e_inv_up),
            Frac::int(1).sub(Frac::int(p).mul(c2).mul(eta))
        );
        assert_eq!(dot(&up_vec, &e_inv_up), Frac::int(0));
    } else {
        let (_, (ap2, bp2)) = real_quadratic_units(p);
        assert_eq!(det_e, ap2.neg());
        assert_eq!(
            dot(&ones, &e_inv_1),
            c2.neg().mul(Frac::int(p)).mul(bp2).div(ap2)
        );
        let s0 = c2.neg().div(ap2);
        assert_eq!(e_inv_1[0], s0);
        assert_eq!(e_inv_1[n], s0);
        assert_eq!(e_inv_1[1], s0.mul(Frac::new(p + 1, 2)));
        assert_eq!(e_inv_1[n - 1], s0.mul(Frac::new(p + 1, 2)));
        assert_eq!(inv_e[0][0], c2.neg().mul(bp2).div(ap2));
        assert_eq!(inv_e[n][n], c2.neg().mul(bp2).div(ap2));
        assert_eq!(inv_e[0][n], c2.mul(ap2.sub(bp2)).div(ap2));
        assert_eq!(inv_e[n][0], c2.mul(ap2.sub(bp2)).div(ap2));
        assert_eq!(
            inv_e[0][1],
            c2.mul(ap2.sub(Frac::new(p + 1, 2).mul(bp2))).div(ap2)
        );
        // Shifted vector u_+ = (chi(1), ..., chi(n+1))^T identities:
        assert_eq!(
            e_inv_up[0],
            Frac::new(p + 1, 2)
                .mul(ap2)
                .sub(Frac::int(p).mul(bp2))
                .div(ap2)
        );
        assert_eq!(e_inv_up[n], ap2.sub(Frac::int(p).mul(bp2)).div(ap2));
        assert_eq!(dot(&ones, &e_inv_up), Frac::int(1).sub(Frac::int(p).div(ap2)));
        assert_eq!(
            dot(&up_vec, &e_inv_up),
            c2.neg()
                .mul(Frac::int(p))
                .mul(Frac::int(p).mul(bp2).sub(Frac::int(2).mul(ap2)))
                .div(ap2)
        );
    }
}

/// Checks an exact 4-variable determinant identity det M(x,y,z,w) == formula(x,y,z,w)
/// over all 16 points of {0,1}^4 plus generic rational point (3/2, -5/3, 7/5, -11/7).
/// Because M(x,y,z,w) - A has rank <= 2, det M(x,y,z,w) is multilinear of total degree <= 2
/// (linear in (x,y) and linear in (z,w)), so agreement on {0,1}^4 proves polynomial equality in Q[x,y,z,w]!
fn check_poly_identity<FM, FF>(name: &str, p: i128, lo: i128, hi: i128, entry_fn: FM, formula_fn: FF)
where
    FM: Fn(i128, i128, Frac, Frac, Frac, Frac) -> Frac,
    FF: Fn(Frac, Frac, Frac, Frac) -> Frac,
{
    let mut test_pts: Vec<(Frac, Frac, Frac, Frac)> = Vec::with_capacity(17);
    for mask in 0..16 {
        test_pts.push((
            Frac::int((mask & 1) as i128),
            Frac::int(((mask >> 1) & 1) as i128),
            Frac::int(((mask >> 2) & 1) as i128),
            Frac::int(((mask >> 3) & 1) as i128),
        ));
    }
    test_pts.push((
        Frac::new(3, 2),
        Frac::new(-5, 3),
        Frac::new(7, 5),
        Frac::new(-11, 7),
    ));

    for &(x, y, z, w) in &test_pts {
        let mat: Vec<Vec<Frac>> = (lo..=hi)
            .map(|j| (lo..=hi).map(|k| entry_fn(j, k, x, y, z, w)).collect())
            .collect();
        let lhs = det_frac(mat);
        let rhs = formula_fn(x, y, z, w);
        assert_eq!(
            lhs, rhs,
            "FAILED {} at p={}, (x,y,z,w)=({:?},{:?},{:?},{:?}): lhs={:?} != rhs={:?}",
            name, p, x, y, z, w, lhs, rhs
        );
    }
}

fn verify_all_19_identities(p: i128) {
    let n = (p - 1) / 2;
    let c2 = Frac::int(legendre(2, p));
    let pf = Frac::int(p);
    let pow2_n = Frac::int(1i128 << n);
    let pow2_nm1 = Frac::int(1i128 << (n - 1));
    let pow2_nm2 = if n >= 2 {
        Frac::int(1i128 << (n - 2))
    } else {
        Frac::new(1, 2)
    };
    let ch = |a: i128| Frac::int(legendre(a, p));
    let one = Frac::int(1);
    let two = Frac::int(2);

    let std_entry = |shift: i128, sign_k: i128| {
        move |j: i128, k: i128, x: Frac, y: Frac, z: Frac, w: Frac| -> Frac {
            x.add(ch(j + sign_k * k + shift))
                .add(ch(j).mul(y))
                .add(ch(k).mul(z))
                .add(ch(j * k).mul(w))
        }
    };

    if p % 4 == 1 {
        let ((ap, bp), (ap2, bp2)) = real_quadratic_units(p);

        // 1. Conj 3.1(i): [0..n], j+k
        check_poly_identity("Conj 3.1(i)", p, 0, n, std_entry(0, 1), |x, y, z, w| {
            let v = w.mul(x).sub(y.add(one).mul(z.add(one)));
            c2.mul(pow2_n).mul(pf.mul(bp).mul(x).add(ap.mul(v)))
        });
        // 2. Conj 3.1(ii): [0..n], j-k
        check_poly_identity("Conj 3.1(ii)", p, 0, n, std_entry(0, -1), |x, y, z, w| {
            let v = w.mul(x).sub(y.add(one).mul(z.add(one)));
            ap2.mul(v).add(c2.mul(pf).mul(bp2).mul(x))
        });
        // 3. Conj 3.2(i): [0..n-1], j+k
        check_poly_identity("Conj 3.2(i)", p, 0, n - 1, std_entry(0, 1), |x, y, z, w| {
            let v = w.mul(x).sub(y.add(one).mul(z.add(one)));
            c2.mul(pow2_nm1).mul(
                pf.mul(bp)
                    .sub(two.mul(ap))
                    .mul(x)
                    .add(ap.sub(two.mul(bp)).mul(v)),
            )
        });
        // 4. Conj 3.2(ii): [0..n-1], j-k
        check_poly_identity("Conj 3.2(ii)", p, 0, n - 1, std_entry(0, -1), |x, y, z, w| {
            let v = w.mul(x).sub(y.add(one).mul(z.add(one)));
            ap2.neg().mul(x).sub(c2.mul(bp2).mul(v))
        });
        // 5. Conj 3.3: [0..n-2], j-k (p >= 5)
        check_poly_identity("Conj 3.3", p, 0, n - 2, std_entry(0, -1), |x, y, z, w| {
            let neg_v = one.add(y).mul(one.add(z)).sub(w.mul(x));
            c2.mul(two.mul(ap2).sub(pf.mul(bp2)))
                .mul(x)
                .add(ap2.sub(two.mul(bp2)).mul(neg_v))
        });
        // 6. Conj 3.5(i): [1..n], j+k
        check_poly_identity("Conj 3.5(i)", p, 1, n, std_entry(0, 1), |x, y, z, w| {
            let cp = pf.add(one).mul(bp).sub(two);
            c2.mul(pow2_n).mul(
                ap.mul(w.sub(x))
                    .add(bp)
                    .add(bp.sub(one).mul(y.add(z)))
                    .sub(cp.mul(w.mul(x).sub(y.mul(z)))),
            )
        });
        // 7. Conj 3.5(ii): [1..n], j-k
        check_poly_identity("Conj 3.5(ii)", p, 1, n, std_entry(0, -1), |x, y, z, w| {
            let cp2 = pf.add(one).mul(bp2).sub(two);
            ap2.mul(w.sub(x)).add(
                c2.mul(
                    bp2.add(bp2.sub(one).mul(y.add(z)))
                        .add(cp2.mul(y.mul(z).sub(w.mul(x)))),
                ),
            )
        });
        // 8. Conj 3.6(i): [1..n-1], j+k
        check_poly_identity("Conj 3.6(i)", p, 1, n - 1, std_entry(0, 1), |x, y, z, w| {
            let dp = pf.add(one).mul(bp).sub(two.mul(ap.add(one)));
            c2.mul(pow2_nm1).mul(
                bp.sub(ap.mul(x))
                    .add(ap.sub(two.mul(bp)).mul(w))
                    .add(bp.sub(one).mul(y.add(z)))
                    .add(dp.mul(y.mul(z).sub(w.mul(x)))),
            )
        });
        // 9. Conj 3.6(ii): [1..n-1], j-k
        check_poly_identity("Conj 3.6(ii)", p, 1, n - 1, std_entry(0, -1), |x, y, z, w| {
            let ep2 = ap2.sub(two.mul(bp2));
            ep2.add(c2.mul(two.mul(ap2).sub(pf.mul(bp2)).mul(x).sub(bp2.mul(w))))
                .add(ep2.add(one).mul(y.add(z)))
                .add(two.mul(bp2.sub(one)).mul(w.mul(x).sub(y.mul(z))))
        });
        // 10. Conj 4.1(i): [1..n], j+k-1
        check_poly_identity("Conj 4.1(i)", p, 1, n, std_entry(-1, 1), |x, y, z, w| {
            c2.mul(pow2_n).mul(
                y.mul(z)
                    .sub(w.add(one).mul(x))
                    .mul(ap)
                    .add(w.mul(one.sub(x)).add(y.add(one).mul(z.add(one))).mul(bp)),
            )
        });
        // 11. Conj 4.1(ii): [1..n+1], j+k-1
        check_poly_identity("Conj 4.1(ii)", p, 1, n + 1, std_entry(-1, 1), |x, y, z, w| {
            c2.mul(pow2_n).mul(
                pf.mul(bp)
                    .mul(w.add(one).mul(x).sub(y.mul(z)))
                    .add(ap.mul(w.mul(x.sub(one)).sub(y.add(one).mul(z.add(one))))),
            )
        });
        // 12. Conj 4.2: [1..n-1], j+k-1
        check_poly_identity("Conj 4.2", p, 1, n - 1, std_entry(-1, 1), |x, y, z, w| {
            let t1 = two.sub(c2).mul(ap).sub(pf.mul(bp)).mul(x);
            let t2 = ap.add(c2.sub(two).mul(bp)).mul(w.add(y).add(z).add(one));
            let t3 = pf
                .sub(one)
                .mul(bp)
                .add(c2.sub(one).mul(ap.add(bp)))
                .mul(y.mul(z).sub(w.mul(x)));
            c2.mul(pow2_nm2).mul(t1.add(t2).add(t3))
        });
        // 13. Conj 4.3: [0..n], j+k-1
        check_poly_identity("Conj 4.3", p, 0, n, std_entry(-1, 1), |x, y, z, w| {
            let t1 = pf.mul(bp).sub(two.mul(ap)).mul(w.add(y).add(z).add(one));
            let t2 = two.mul(bp).sub(ap).mul(pf).mul(x);
            let t3 = pf.sub(two).mul(ap).sub(pf.mul(bp)).mul(y.mul(z).sub(w.mul(x)));
            c2.mul(pow2_nm1).mul(t1.add(t2).add(t3))
        });
        // 14. NEW THEOREM (Conj 4.4 extended to p = 1 mod 4): [0..n-1], j+k-1
        check_poly_identity(
            "New Theorem (Conj 4.4, p=1 mod 4)",
            p,
            0,
            n - 1,
            std_entry(-1, 1),
            |x, y, z, w| {
                let cx = Frac::int((2 - c2.0) * p - 8)
                    .mul(ap)
                    .sub(Frac::int(p * (p - 4 - 2 * c2.0)).mul(bp));
                let c1 = Frac::int(p - 4 - 2 * c2.0)
                    .mul(ap)
                    .sub(Frac::int((2 - c2.0) * p - 8).mul(bp));
                let cyz = c1.sub(cx);
                c2.mul(pow2_nm2).div(two).mul(
                    cx.mul(x)
                        .add(c1.mul(w.add(y).add(z).add(one)))
                        .add(cyz.mul(y.mul(z).sub(w.mul(x)))),
                )
            },
        );
        // 15. Conj 4.5: [0..n], j+k+1
        check_poly_identity("Conj 4.5", p, 0, n, std_entry(1, 1), |x, y, z, w| {
            let pm2_2 = Frac::new(p - 2, 2);
            let t1 = pf.mul(bp).mul(x.add(pm2_2.mul(y.mul(z).sub(w.mul(x)))));
            let t2 = ap.mul(w.mul(x.add(pm2_2)).sub(y.add(one).mul(z.add(one))));
            c2.mul(pow2_n).mul(t1.add(t2))
        });
        // 16. Conj 4.6(i) + NEW CLOSED FORM FOR n_p AND 4-VARIABLE (x,y,z,w) EXTENSION: [1..n], j+k+1
        check_poly_identity(
            "Conj 4.6(i) + New n_p & 4-var Theorem",
            p,
            1,
            n,
            std_entry(1, 1),
            |x, y, z, w| {
                let np = pf
                    .mul(Frac::int(p - 1))
                    .mul(bp)
                    .sub(Frac::int(2 * (p - 3)).mul(ap))
                    .sub(Frac::int(4))
                    .div(Frac::int(4));
                assert_eq!(np.1, 1, "n_p must be an integer! Got {:?} at p={}", np, p);
                assert!(np.0 > 0, "n_p must be positive! Got {:?} at p={}", np, p);
                let cw = Frac::int(p - 1)
                    .mul(ap)
                    .sub(Frac::int(2 * (p - 2)).mul(bp))
                    .div(two);
                c2.mul(pow2_nm1).mul(
                    pf.mul(bp)
                        .sub(two.mul(ap))
                        .mul(x)
                        .add(cw.mul(w))
                        .add(two.mul(np.add(bp).sub(ap)).mul(y.mul(z).sub(w.mul(x))))
                        .add(two.mul(bp).sub(ap).sub(one).mul(y.add(z).add(one)))
                        .add(one),
                )
            },
        );
        // 17. Conj 4.7: [0..n], j-k+1
        check_poly_identity("Conj 4.7", p, 0, n, std_entry(1, -1), |x, y, z, w| {
            let t1 = pf
                .mul(bp2)
                .sub(ap2)
                .mul(w.mul(one.sub(x)).add(y.add(one).mul(z.add(one))));
            let t2 = pf.mul(
                w.mul(x)
                    .sub(y.add(one).mul(z))
                    .add(c2.mul(bp2.sub(ap2)).mul(one.add(w).mul(x).sub(y.mul(z)))),
            );
            t1.add(t2)
        });
        // 18. Conj 4.8: [0..n-1], j-k+1
        check_poly_identity("Conj 4.8", p, 0, n - 1, std_entry(1, -1), |x, y, z, w| {
            pf.mul(bp2)
                .sub(ap2)
                .mul(w.add(one).mul(x).sub(y.mul(z)))
                .add(c2.mul(w.mul(x).sub(y.add(one).mul(z))))
                .add(
                    c2.mul(bp2.sub(ap2))
                        .mul(w.mul(one.sub(x)).add(y.add(one).mul(z.add(one)))),
                )
        });
        // 19. Conj 4.9: [1..n], j-k+1
        check_poly_identity("Conj 4.9", p, 1, n, std_entry(1, -1), |x, y, z, w| {
            c2.mul(Frac::new(p - 1, 2))
                .mul(y.add(one).mul(z).sub(w.mul(x)))
                .add(pf.mul(bp2).sub(ap2).mul(w.add(one).mul(x).sub(y.mul(z))))
                .add(
                    c2.mul(bp2.sub(ap2))
                        .mul(w.mul(one.sub(x)).add(y.add(one).mul(z.add(one)))),
                )
        });
        // 20. Ren & Sun Conjecture 1.1 (arXiv:2507.18589) + NEW CLOSED FORM d_p = ((p+1)/2) a_p' - p b_p'
        let dp_rensun = Frac::new(p + 1, 2).mul(ap2).sub(pf.mul(bp2));
        assert_eq!(dp_rensun.1, 1, "d_p must be an integer!");
        for &xv in &[Frac::int(0), Frac::int(1), Frac::new(-7, 3)] {
            let mat: Vec<Vec<Frac>> = (1..=n)
                .map(|i| {
                    (1..=n)
                        .map(|j| {
                            let cij = if i == 1 { ch(j) } else { ch(i - j) };
                            xv.add(cij)
                        })
                        .collect()
                })
                .collect();
            let lhs = det_frac(mat);
            let rhs = c2
                .mul(ap2.sub(Frac::new(p + 1, 2).mul(bp2)))
                .add(dp_rensun.mul(xv));
            assert_eq!(lhs, rhs, "Ren-Sun Conj 1.1 failed at p={}", p);
        }
    } else {
        let h = class_number_imag(p);
        let eta = if ((h - 1) / 2) % 2 == 0 {
            Frac::int(1)
        } else {
            Frac::int(-1)
        };

        // 1. Conj 3.1(i)
        check_poly_identity("Conj 3.1(i)", p, 0, n, std_entry(0, 1), |x, y, z, w| {
            pow2_n.mul(y.add(one).mul(z.add(one)).sub(w.mul(x)))
        });
        // 2. Conj 3.1(ii)
        check_poly_identity("Conj 3.1(ii)", p, 0, n, std_entry(0, -1), |x, y, z, w| {
            w.mul(x).add(one.add(y).mul(one.sub(z)))
        });
        // 3. Conj 3.2(i)
        check_poly_identity("Conj 3.2(i)", p, 0, n - 1, std_entry(0, 1), |x, y, z, w| {
            let v = w.mul(x).sub(y.add(one).mul(z.add(one)));
            pow2_nm1.mul(v.sub(two.mul(x)))
        });
        // 4. Conj 3.2(ii)
        check_poly_identity("Conj 3.2(ii)", p, 0, n - 1, std_entry(0, -1), |x, _y, _z, _w| x);
        // 5. Conj 3.3 (including R. Chapman's 2003 Conjecture!)
        check_poly_identity("Conj 3.3", p, 0, n - 2, std_entry(0, -1), |x, y, z, w| {
            w.mul(x).add(one.add(y).mul(one.sub(z)))
        });
        // 6. Conj 3.5(i)
        check_poly_identity("Conj 3.5(i)", p, 1, n, std_entry(0, 1), |x, y, z, w| {
            pow2_n.neg().mul(
                w.add(x)
                    .add(eta.mul(y.add(z).add(two.mul(y.mul(z).sub(w.mul(x)))))),
            )
        });
        // 7. Conj 3.5(ii)
        check_poly_identity("Conj 3.5(ii)", p, 1, n, std_entry(0, -1), |x, y, z, w| {
            w.add(x).sub(eta.mul(y.add(z)))
        });
        // 8. Conj 3.6(i)
        check_poly_identity("Conj 3.6(i)", p, 1, n - 1, std_entry(0, 1), |x, y, z, w| {
            pow2_nm1.mul(
                w.add(x)
                    .add(two.mul(w.mul(x).sub(y.mul(z))))
                    .add(eta.mul(y.add(z).add(two.mul(y.mul(z).sub(w.mul(x)))))),
            )
        });
        // 9. Conj 3.6(ii)
        check_poly_identity("Conj 3.6(ii)", p, 1, n - 1, std_entry(0, -1), |x, y, z, w| {
            one.add(
                one.sub(eta.mul(c2))
                    .mul(two.mul(w.mul(x).sub(y.mul(z))).add(y).sub(z)),
            )
        });
        // 10. Conj 4.1(i)
        check_poly_identity("Conj 4.1(i)", p, 1, n, std_entry(-1, 1), |x, y, z, w| {
            pow2_n.mul(y.mul(z).sub(w.add(one).mul(x)))
        });
        // 11. Conj 4.1(ii)
        check_poly_identity("Conj 4.1(ii)", p, 1, n + 1, std_entry(-1, 1), |x, y, z, w| {
            pow2_n.mul(w.mul(one.sub(x)).add(y.add(one).mul(z.add(one))))
        });
        // 12. Conj 4.2
        check_poly_identity("Conj 4.2", p, 1, n - 1, std_entry(-1, 1), |x, y, z, w| {
            pow2_nm2.mul(
                c2.sub(two)
                    .mul(x)
                    .sub(w.add(y).add(z).add(one))
                    .add(one.sub(c2).mul(y.mul(z).sub(w.mul(x)))),
            )
        });
        // 13. Conj 4.3
        check_poly_identity("Conj 4.3", p, 0, n, std_entry(-1, 1), |x, y, z, w| {
            pow2_nm1.mul(
                two.mul(w.mul(one.sub(x)))
                    .add(two.mul(y.add(one).mul(z.add(one))))
                    .add(pf.mul(w.add(one).mul(x).sub(y.mul(z)))),
            )
        });
        // 14. Conj 4.4
        check_poly_identity("Conj 4.4", p, 0, n - 1, std_entry(-1, 1), |x, y, z, w| {
            let p2 = Frac::new(p, 2);
            pow2_nm2.mul(
                p2.mul(two.sub(c2))
                    .sub(Frac::int(4))
                    .mul(x)
                    .add(p2.sub(two).sub(c2).mul(w.add(y).add(z).add(one)))
                    .add(p2.mul(c2.sub(one)).add(two).sub(c2).mul(y.mul(z).sub(w.mul(x)))),
            )
        });
        // 15. Conj 4.5
        check_poly_identity("Conj 4.5", p, 0, n, std_entry(1, 1), |x, y, z, w| {
            pow2_n.mul(w.mul(Frac::new(p - 2, 2).sub(x)).add(y.add(one).mul(z.add(one))))
        });
        // 16. Conj 4.6(ii)
        check_poly_identity("Conj 4.6(ii)", p, 1, n, std_entry(1, 1), |x, y, z, w| {
            let t1 = one
                .sub(eta)
                .mul(y.add(z).add(two.mul(y.mul(z).sub(w.mul(x)))));
            let t2 = Frac::int(p - 3)
                .mul(y.mul(z).sub(w.mul(x)).add(w.div(two)))
                .sub(two.mul(x))
                .add(one);
            pow2_nm1.mul(t1.add(t2))
        });
        // 17. Conj 4.7: [0..n], j-k+1
        check_poly_identity("Conj 4.7", p, 0, n, std_entry(1, -1), |x, y, z, w| {
            one.sub(c2.mul(pf).mul(x))
                .add(w)
                .add(y)
                .add(pf.mul(c2).mul(eta).sub(one).mul(z))
                .add(pf.mul(c2).mul(one.add(eta)).sub(one).mul(y.mul(z).sub(w.mul(x))))
        });
        // 18. Conj 4.8: [0..n-1], j-k+1
        check_poly_identity("Conj 4.8", p, 0, n - 1, std_entry(1, -1), |x, y, z, w| {
            x.sub(c2.mul(w.add(y).sub(z).add(one)))
                .sub(eta.mul(z))
                .add(one.add(eta).sub(c2).mul(w.mul(x).sub(y.mul(z))))
        });
        // 19. Conj 4.9: [1..n], j-k+1
        check_poly_identity("Conj 4.9", p, 1, n, std_entry(1, -1), |x, y, z, w| {
            w.add(one)
                .mul(x)
                .sub(y.mul(z))
                .add(c2.mul(y.add(one).mul(z.sub(one)).sub(w.mul(x.add(one)))))
                .add(eta.mul(Frac::new(p + 1, 2)).mul(w.mul(x).sub(y.add(one).mul(z))))
        });
        // 20. Ren & Sun Conjecture 1.1 (arXiv:2507.18589)
        let sgn_p3_4 = if ((p - 3) / 4) % 2 == 0 {
            Frac::int(1)
        } else {
            Frac::int(-1)
        };
        for &xv in &[Frac::int(0), Frac::int(1), Frac::new(-7, 3)] {
            let mat: Vec<Vec<Frac>> = (1..=n)
                .map(|i| {
                    (1..=n)
                        .map(|j| {
                            let cij = if i == 1 { ch(j) } else { ch(i - j) };
                            xv.add(cij)
                        })
                        .collect()
                })
                .collect();
            let lhs = det_frac(mat);
            let rhs = sgn_p3_4.add(two.mul(c2).mul(eta).sub(Frac::new(p - 1, 2)).mul(xv));
            assert_eq!(lhs, rhs, "Ren-Sun Conj 1.1 failed at p={}", p);
        }
    }
}

fn main() {
    let primes = [5i128, 7, 11, 13, 17, 19, 23, 29, 31, 37];
    println!("=========================================================================");
    println!("Exact Rational Verification of Master Boundary Inverses & 19 Conjectures");
    println!("=========================================================================");
    for &p in &primes {
        verify_boundary_theorems(p);
        verify_all_19_identities(p);
        if p % 4 == 1 {
            let ((ap, bp), (ap2, bp2)) = real_quadratic_units(p);
            let np = Frac::int(p * (p - 1))
                .mul(bp)
                .sub(Frac::int(2 * (p - 3)).mul(ap))
                .sub(Frac::int(4))
                .div(Frac::int(4));
            let dp = Frac::new(p + 1, 2).mul(ap2).sub(Frac::int(p).mul(bp2));
            println!(
                "  [PASS] p = {:2} (1 mod 4): Theorems 1.3, 1.6A, 1.6B + all 20 polynomial identities EXACT | n_p = {:6}, d_p = {:7}",
                p, np.0, dp.0
            );
        } else {
            let h = class_number_imag(p);
            println!(
                "  [PASS] p = {:2} (3 mod 4): Theorems 1.2, 1.6A, 1.6B + all 20 polynomial identities EXACT | h(-p) = {:2}",
                p, h
            );
        }
    }
    println!("=========================================================================");
    println!("ALL EXACT RATIONAL POLYNOMIAL IDENTITIES VERIFIED WITH ZERO ERRORS!");
}
