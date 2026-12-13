/-
  Lean 4 machine-checked verification of the core algebraic inequalities
  in the stochastic vesting proof for Marinovic and Varas (2019, JF).

  Run: lean Verify.lean
  Zero sorry, zero external dependencies (Lean 4 core only).
-/

namespace MarinovicVaras2019

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have : x * x = (-x) * (-x) := by grind
    rw [this]; exact Int.mul_nonneg (by omega) (by omega)

/-- Theorem 2 off-path drift lower bound (eq. drift):
    For v <= 0 and sigma > 0, (v^2 / 2 - v / sigma) >= 0.
    Homogenized with v = vn / d, sigma = sn / d (d > 0, sn > 0, vn <= 0):
    vn^2 * sn - 2 * vn * d^2 >= 0. -/
theorem drift_excess_nonneg (vn sn d : Int) (hvn : vn ≤ 0) (hsn : 0 < sn) (hd : 0 < d) :
    0 ≤ vn ^ 2 * sn - 2 * vn * d ^ 2 := by
  have h1 : 0 ≤ vn * vn := sq_nonneg vn
  have h2 : 0 ≤ (vn * vn) * sn := Int.mul_nonneg h1 (Int.le_of_lt hsn)
  have h3 : 0 < d * d := Int.mul_pos hd hd
  have h4 : 0 ≤ (-vn) * (d * d) := Int.mul_nonneg (by omega) (Int.le_of_lt h3)
  have h5 : vn ^ 2 * sn - 2 * vn * d ^ 2 = (vn * vn) * sn + 2 * ((-vn) * (d * d)) := by grind
  omega

/-- Full off-path drift bound: multiplying by theta^2 * M^2 >= 0 preserves nonnegativity. -/
theorem drift_bound_full (theta M vn sn d : Int) (hvn : vn ≤ 0) (hsn : 0 < sn) (hd : 0 < d) :
    0 ≤ theta ^ 2 * M ^ 2 * (vn ^ 2 * sn - 2 * vn * d ^ 2) := by
  have ht : 0 ≤ theta ^ 2 := by
    have : theta ^ 2 = theta * theta := by grind
    rw [this]; exact sq_nonneg theta
  have hm : 0 ≤ M ^ 2 := by
    have : M ^ 2 = M * M := by grind
    rw [this]; exact sq_nonneg M
  exact Int.mul_nonneg (Int.mul_nonneg ht hm) (drift_excess_nonneg vn sn d hvn hsn hd)

/-- Mixture feasibility (Theorem 3 & Section 7 upper bound):
    For w = (z - x) / (bH - x), (1 - w) * x + w * bH = z (cleared of denominator bH - x). -/
theorem mixture_delivers_promise (x z bH : Int) :
    (bH - z) * x + (z - x) * bH = z * (bH - x) := by
  grind

/-- Mixture weight lies in [0, 1) whenever x <= z < bH. -/
theorem mixture_weight_bounds (x z bH : Int) (hxz : x ≤ z) (hzb : z < bH) :
    0 ≤ z - x ∧ z - x < bH - x := by
  omega

/-- Theorem 1 strong convexity: for 0 < a < 1 (a = an/d), a*(1 - a)*(z1 - z2)^2 >= 0. -/
theorem midpoint_gap_nonneg (an d z1 z2 : Int) (ha0 : 0 < an) (ha1 : an < d) :
    0 ≤ an * (d - an) * (z1 - z2) ^ 2 := by
  have h1 : 0 < an * (d - an) := Int.mul_pos ha0 (by omega)
  have h2 : 0 ≤ (z1 - z2) ^ 2 := by
    have : (z1 - z2) ^ 2 = (z1 - z2) * (z1 - z2) := by grind
    rw [this]; exact sq_nonneg (z1 - z2)
  exact Int.mul_nonneg (Int.le_of_lt h1) h2

/-- Cauchy-Schwarz in 2D (finite-state prototype for Theorem 1 strong convexity step):
    (y1*g1 + y2*g2)^2 <= (y1^2 + y2^2)*(g1^2 + g2^2). -/
theorem cauchy_schwarz_2d (y1 y2 g1 g2 : Int) :
    (y1 * g1 + y2 * g2) ^ 2 ≤ (y1 ^ 2 + y2 ^ 2) * (g1 ^ 2 + g2 ^ 2) := by
  have h : 0 ≤ (y1 * g2 - y2 * g1) ^ 2 := by
    have : (y1 * g2 - y2 * g1) ^ 2 = (y1 * g2 - y2 * g1) * (y1 * g2 - y2 * g1) := by grind
    rw [this]; exact sq_nonneg (y1 * g2 - y2 * g1)
  have hid : (y1 ^ 2 + y2 ^ 2) * (g1 ^ 2 + g2 ^ 2) - (y1 * g1 + y2 * g2) ^ 2 = (y1 * g2 - y2 * g1) ^ 2 := by
    grind
  omega

/-- Upper-bound optimality FOC (vesting_bounds.py):
    Differentiating sigma^2 * x^2 / (2*D) - log((bH - z)/(bH - x)) w.r.t. x gives
    sigma^2 * x / D - 1 / (bH - x) = 0  <=>  sigma^2 * x * (bH - x) = D.
    The quadratic sigma^2 * x^2 - sigma^2 * bH * x + D = 0 has discriminant
    sigma^2 * (sigma^2 * bH^2 - 4 * D). -/
theorem upper_bound_quad_discriminant (s2 bH D x : Int) :
    4 * s2 * (s2 * x ^ 2 - s2 * bH * x + D) = (2 * s2 * x - s2 * bH) ^ 2 - s2 * (s2 * bH ^ 2 - 4 * D) := by
  grind

end MarinovicVaras2019
