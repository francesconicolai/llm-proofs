/-
  Lean 4 machine-checked verification of the core algebraic inequalities
  in the global uniqueness proof for Yang and Zhu (2020, RFS).

  Run: lean Verify.lean
  Zero sorry, zero external dependencies (Lean 4 core only).
-/

namespace YangZhu2020

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have : x * x = (-x) * (-x) := by grind
    rw [this]; exact Int.mul_nonneg (by omega) (by omega)

/-- Bound (1 - r)(1 + 2r) <= 9/8 for all rational r = r_num / d (d != 0). -/
theorem r_product_bound (r d : Int) :
    9 * d ^ 2 - 8 * (d - r) * (d + 2 * r) = (4 * r - d) ^ 2 := by
  grind

theorem r_product_bound_nonneg (r d : Int) :
    8 * (d - r) * (d + 2 * r) ≤ 9 * d ^ 2 := by
  have h : 0 ≤ (4 * r - d) ^ 2 := by
    have : (4 * r - d) ^ 2 = (4 * r - d) * (4 * r - d) := by grind
    rw [this]
    exact sq_nonneg (4 * r - d)
  grind

/-- Bound (3 + k)/(2 + k + k^2) <= 3/2 for all k = p / d with p > 0, d > 0. -/
theorem B_ratio_bound (p d : Int) (hp : 0 < p) (hd : 0 < d) :
    2 * (3 * d ^ 2 + p * d) < 3 * (2 * d ^ 2 + p * d + p ^ 2) := by
  have h1 : 0 < p * d := Int.mul_pos hp hd
  have h2 : 0 < p * p := Int.mul_pos hp hp
  have h3 : 3 * (2 * d ^ 2 + p * d + p ^ 2) - 2 * (3 * d ^ 2 + p * d) = p * d + 3 * (p * p) := by
    grind
  omega

/-- Lower-endpoint helper: (2 - 3s)/(2 - s)^2 <= 1/2 for s = p / d >= 0, d > 0. -/
theorem lower_endpoint_frac (p d : Int) (hp : 0 ≤ p) (hd : 0 < d) :
    2 * d * (2 * d - 3 * p) ≤ (2 * d - p) ^ 2 := by
  have h1 : 0 ≤ p * d := Int.mul_nonneg hp (Int.le_of_lt hd)
  have h2 : 0 ≤ p * p := sq_nonneg p
  have h3 : (2 * d - p) ^ 2 - 2 * d * (2 * d - 3 * p) = 2 * (p * d) + p * p := by grind
  omega

/-- Lower-endpoint sign: 11*k^2/16 - (1+k)*k + k/2 < 0 for k = p / d > 0, d > 0. -/
theorem lower_endpoint_neg (p d : Int) (hp : 0 < p) (hd : 0 < d) :
    11 * p ^ 2 + 8 * p * d < 16 * (d + p) * p := by
  have h1 : 0 < p * p := Int.mul_pos hp hp
  have h2 : 0 < p * d := Int.mul_pos hp hd
  have h3 : 16 * (d + p) * p - (11 * p ^ 2 + 8 * p * d) = 5 * (p * p) + 8 * (p * d) := by grind
  omega

/-- Convexity of H(w): leading coefficient 6 - 4s + k*s*(1 - s) > 4 for 0 <= 2s < 1, 0 < k < 1. -/
theorem H_convex_coeff (p s d : Int) (hp : 0 < p) (hs0 : 0 ≤ s) (hs1 : 2 * s < d) (hd : 0 < d) :
    4 * d ^ 3 < 6 * d ^ 3 - 4 * s * d ^ 2 + p * s * (d - s) := by
  have hd2 : 0 < d * d := Int.mul_pos hd hd
  have h1 : 0 < (d - 2 * s) * (d * d) := Int.mul_pos (by omega) hd2
  have h2 : 0 ≤ p * s := Int.mul_nonneg (Int.le_of_lt hp) hs0
  have h3 : 0 ≤ (p * s) * (d - s) := Int.mul_nonneg h2 (by omega)
  have h4 : (6 * d ^ 3 - 4 * s * d ^ 2 + p * s * (d - s)) - 4 * d ^ 3
      = 2 * ((d - 2 * s) * (d * d)) + (p * s) * (d - s) := by grind
  omega

/-- Key polynomial P(k) = 99*k^4 + 179*k^3 + 45*k^2 - 83*k + 16, homogenized by d. -/
def P_hom (p d : Int) : Int :=
  99 * p ^ 4 + 179 * p ^ 3 * d + 45 * p ^ 2 * d ^ 2 - 83 * p * d ^ 3 + 16 * d ^ 4

/-- Exact sum-of-squares decomposition of 11 * P_hom(p, d). -/
theorem P_hom_sos (p d : Int) :
    11 * P_hom p d =
      (10 * p - 3 * d) ^ 2 * (9 * p ^ 2 + 25 * p * d + 19 * d ^ 2)
      + 189 * p ^ 4 + 9 * p ^ 3 * d + 14 * p ^ 2 * d ^ 2 + 2 * p * d ^ 3 + 5 * d ^ 4 := by
  unfold P_hom
  grind

/-- Strict positivity P_hom(p, d) > 0 for all p >= 0, d > 0 (so P(k) > 0 for all k >= 0). -/
theorem P_hom_pos (p d : Int) (hp : 0 ≤ p) (hd : 0 < d) :
    0 < P_hom p d := by
  have h_sq : 0 ≤ (10 * p - 3 * d) ^ 2 := by
    have : (10 * p - 3 * d) ^ 2 = (10 * p - 3 * d) * (10 * p - 3 * d) := by grind
    rw [this]
    exact sq_nonneg (10 * p - 3 * d)
  have hp2 : 0 ≤ p * p := sq_nonneg p
  have hd2 : 0 < d * d := Int.mul_pos hd hd
  have hpd : 0 ≤ p * d := Int.mul_nonneg hp (Int.le_of_lt hd)
  have hq : 0 ≤ 9 * p ^ 2 + 25 * p * d + 19 * d ^ 2 := by
    have : 9 * p ^ 2 + 25 * p * d + 19 * d ^ 2 = 9 * (p * p) + 25 * (p * d) + 19 * (d * d) := by grind
    omega
  have h_prod : 0 ≤ (10 * p - 3 * d) ^ 2 * (9 * p ^ 2 + 25 * p * d + 19 * d ^ 2) :=
    Int.mul_nonneg h_sq hq
  have hp4 : 0 ≤ p ^ 4 := by
    have : p ^ 4 = (p * p) * (p * p) := by grind
    rw [this]; exact Int.mul_nonneg hp2 hp2
  have hp3d : 0 ≤ p ^ 3 * d := by
    have : p ^ 3 * d = (p * p) * (p * d) := by grind
    rw [this]; exact Int.mul_nonneg hp2 hpd
  have hp2d2 : 0 ≤ p ^ 2 * d ^ 2 := by
    have : p ^ 2 * d ^ 2 = (p * p) * (d * d) := by grind
    rw [this]; exact Int.mul_nonneg hp2 (Int.le_of_lt hd2)
  have hpd3 : 0 ≤ p * d ^ 3 := by
    have : p * d ^ 3 = (p * d) * (d * d) := by grind
    rw [this]; exact Int.mul_nonneg hpd (Int.le_of_lt hd2)
  have hd4 : 0 < d ^ 4 := by
    have : d ^ 4 = (d * d) * (d * d) := by grind
    rw [this]; exact Int.mul_pos hd2 hd2
  have hsos : 11 * P_hom p d =
      (10 * p - 3 * d) ^ 2 * (9 * p ^ 2 + 25 * p * d + 19 * d ^ 2)
      + 189 * (p ^ 4) + 9 * (p ^ 3 * d) + 14 * (p ^ 2 * d ^ 2) + 2 * (p * d ^ 3) + 5 * (d ^ 4) := by
    have h0 := P_hom_sos p d
    grind
  omega

/-- Exact upper-endpoint identity: at w = k, s = k/(1+k), 8*(1-k)*(1+k)^2 * H(k) = -k * P(k) (homogenized). -/
theorem upper_endpoint_identity (p d : Int) :
    let L := d + p
    ( -16 * p * (d + 3 * p) + 27 * p * (d - p) ) * (2 * p * d) * L ^ 2
      + 16 * (d - p) * (p * p * d * (d - p) ^ 2 - 2 * p * (d - p) * L * (d - p) * d + 4 * p ^ 2 * L ^ 2 * d)
    = -2 * p * d * P_hom p d := by
  unfold P_hom
  grind

end YangZhu2020
