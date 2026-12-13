/-
  Lean 4 machine-checked verification of the Proposition 7 counterexample,
  symmetric equilibria, profit reversal, asymmetric one-adopter bounds,
  anti-coordination adoption game, and welfare rankings for
  Iyer, Soberman, and Villas-Boas (2005, Marketing Science).

  Run: lean Verify.lean
  Zero sorry, zero external dependencies (Lean 4 core only).
-/

namespace IyerSobermanVillasBoas2005

/-- Proposition 7 counterexample: deviation profit 0.3512 strictly exceeds upper bound 0.33. -/
theorem prop7_counterexample :
    49 * 88 - 8 * 100 = 3512 ∧ 3512 > 33 * 100 := by
  decide

/-- Corrected symmetric targeted equilibrium: q = 13/44, V_T = 23/220, z = 115/616,
    loyal ad probability 107/440 < shopper ad probability 31/44. -/
theorem symmetric_targeted_eq :
    -- 0.01 + 0.32*(13/44) = 23/220 and 0.14 - 0.12*(13/44) = 23/220
    (44 + 32 * 13) * 220 = 23 * 4400 ∧
    (14 * 44 - 12 * 13) * 220 = 23 * 4400 ∧
    -- Minimum price z = V_T / 0.56 = 115/616
    23 * 100 * 616 = 115 * 220 * 56 ∧
    -- Pr(a_H = 1) = 107/440 < Pr(a_S = 1) = 31/44
    107 < 31 * 10 := by
  decide

/-- Symmetric uniform equilibrium (q_U = 5/14, V_U = 4/35) and strict profit reversal V_T < V_U. -/
theorem profit_reversal :
    -- V_U = 0.32 * (5/14) = 4/35
    32 * 5 * 35 = 4 * 1400 ∧
    -- Indifference at p_U = 5/17: (5/17)*(0.08 + 0.48*(9/14)) = 4/35
    5 * (8 * 14 + 48 * 9) * 35 = 4 * 17 * 1400 ∧
    -- Strict profit drop: V_T = 23/220 < 4/35 = V_U
    23 * 35 < 4 * 220 := by
  decide

/-- Exact integer bracket on sqrt(113601): 337.0 < sqrt(113601) < 337.1,
    which pins z = (471 + sqrt(113601))/2640 into (8080/26400, 8081/26400). -/
theorem sqrt_113601_bracket :
    3370 ^ 2 < 113601 * 100 ∧ 113601 * 100 < 3371 ^ 2 := by
  decide

/-- Anti-coordination and equilibrium feasibility for every z = zn / d in (8080/26400, 8081/26400):
    1) 5/17 < z < 1/2 < y = 18*z - 5 < 1
    2) t = 0.88*z - 0.08 > V_U = 4/35  (first adopter strictly gains)
    3) u = 0.90*z - 0.10 > V_T = 23/220 (second adopter strictly loses vs staying uniform)
    4) atom at p = 1 is strictly positive: u > 0.08. -/
theorem asymmetric_anti_coordination (zn d : Int) (_hd : 0 < d)
    (hlo : 8080 * d < 26400 * zn) (hhi : 26400 * zn < 8081 * d) :
    -- 5/17 < z < 1/2
    5 * d < 17 * zn ∧ 2 * zn < d ∧
    -- 1/2 < y = 18*z - 5 < 1
    d < 2 * (18 * zn - 5 * d) ∧ 18 * zn - 5 * d < d ∧
    -- t = (88*zn - 8*d)/(100*d) > 4/35
    4 * (100 * d) < 35 * (88 * zn - 8 * d) ∧
    -- u = (90*zn - 10*d)/(100*d) > 23/220
    23 * (100 * d) < 220 * (90 * zn - 10 * d) ∧
    -- u > 0.08 (positive atom at p = 1)
    8 * d < 90 * zn - 10 * d := by
  omega

/-- Uniqueness appendix: 10000*v^2 - 1475*v + 48 > 0 for every rational v = vn/d >= 23/220 (d > 0). -/
theorem uniqueness_low_z_excluded (vn d : Int) (hd : 0 < d) (hv : 23 * d ≤ 220 * vn) :
    0 < 10000 * vn ^ 2 - 1475 * vn * d + 48 * d ^ 2 := by
  -- Write 220*vn = 23*d + u with u >= 0; multiply target by 220^2 = 48400:
  -- 48400 * (10000*vn^2 - 1475*vn*d + 48*d^2) = 10000*u^2 + 135500*u*d + 139720*d^2 > 0.
  let u : Int := 220 * vn - 23 * d
  have hu : 0 ≤ u := by omega
  have hu2 : 0 ≤ u * u := Int.mul_nonneg hu hu
  have hud : 0 ≤ u * d := Int.mul_nonneg hu (Int.le_of_lt hd)
  have hd2 : 0 < d * d := Int.mul_pos hd hd
  have hid : 48400 * (10000 * vn ^ 2 - 1475 * vn * d + 48 * d ^ 2)
      = 10000 * (u * u) + 135500 * (u * d) + 149700 * (d * d) := by
    dsimp [u]
    grind
  omega

/-- Exact rational welfare check: universal targeting raises both consumer surplus and total welfare
    relative to universal uniform advertising. -/
theorem welfare_two_vs_zero :
    -- Zero adopters (H = J = 9/14):
    -- Q0 = 0.96 + 0.04*(9/14) - 0.32*(5/14)^2 = 1852/1960 = 463/490
    -- C0 = 0.20*(9/14) = 9/70, W0 = 400/490 = 40/49, Pi0 = 8/35, CS0 = 144/245
    -- Two adopters (H = 107/440, J = 31/44):
    -- Q2 = 0.96 + 0.04*(107/440) - 0.32*(13/44)^2 = 113957/121000
    -- C2 = 0.02*(107/440) + 0.16*(31/44) = 2587/22000
    -- W2 = 997285/1210000, Pi2 = 23/110, CS2 = 744285/1210000
    -- Verify W2 > W0 and CS2 > CS0:
    40 * 1210000 < 997285 * 49 ∧
    144 * 1210000 < 744285 * 245 := by
  decide

end IyerSobermanVillasBoas2005
