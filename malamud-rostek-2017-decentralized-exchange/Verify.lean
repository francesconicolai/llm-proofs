/-
  Verify.lean — Standalone Lean 4 (core only) verification of the algebraic
  identities and counterexample for Malamud and Rostek (2017),
  "Decentralized Exchange" (AER 107(11), 3320-3362).

  Covers:
  1. Exact 2-venue, 2-dealer impossibility theorem (counterexample to MR
     Theorem 1(iii)) for every positive-definite S1, S2 and diagonal D > 0.
  2. Exact 3-venue triangle equilibrium (T * P = I, local impact, dealer
     residual depth inverse, dealer FOC, and persistent price gap -5/42).
  3. Limiting 4-trader scalar slope x = 2/3 and pseudoinverse residual 3/2.
  4. Combinatorial network test h_k(B) < 2(|B| - 1) on the five benchmark
     dealer networks.

  Run: lean Verify.lean   (expected exit code 0, zero warnings)
-/

namespace MalamudRostek2017

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hneg hneg
    have heq : (-x) * (-x) = x * x := by grind
    omega

private theorem pos_of_mul_pos {a b : Int} (ha : 0 < a) (hab : 0 < a * b) : 0 < b := by
  rcases Int.lt_trichotomy b 0 with hb | hb | hb
  · have h1 : 0 ≤ a * (-b) := Int.mul_nonneg (by omega) (by omega)
    have h2 : a * (-b) = -(a * b) := by grind
    omega
  · subst hb; simp at hab
  · exact hb

/-! ## 1. Exact 2-venue, 2-dealer impossibility (Counterexample to MR Theorem 1(iii)) -/

/-- For any symmetric positive-definite 2x2 matrix S = [[a, c], [c, b]]
    (a > 0, b > 0, ab - c^2 > 0), the spread quadratic form u^T adj(S) u = a + b + 2c > 0. -/
theorem spread_num_pos (a b c : Int) (ha : 0 < a) (hdet : 0 < a * b - c * c) :
    0 < a + b + 2 * c := by
  have hsq : 0 ≤ (a + c) * (a + c) := sq_nonneg (a + c)
  have hid : a * (a + b + 2 * c) = (a + c) * (a + c) + (a * b - c * c) := by
    clear ha hdet hsq; grind
  have hprod : 0 < a * (a + b + 2 * c) := by omega
  exact pos_of_mul_pos ha hprod

/-- Adding positive diagonal depth D = diag(d1, d2) strictly preserves positivity of det. -/
theorem det_add_diag_pos (a b c d1 d2 : Int)
    (ha : 0 < a) (hb : 0 < b) (hdet : 0 < a * b - c * c)
    (hd1 : 0 < d1) (hd2 : 0 < d2) :
    0 < (a + d1) * (b + d2) - c * c := by
  have h1 : 0 < a * d2 := Int.mul_pos ha hd2
  have h2 : 0 < b * d1 := Int.mul_pos hb hd1
  have h3 : 0 < d1 * d2 := Int.mul_pos hd1 hd2
  have hid : (a + d1) * (b + d2) - c * c =
      (a * b - c * c) + a * d2 + b * d1 + d1 * d2 := by
    clear ha hb hdet hd1 hd2 h1 h2 h3; grind
  omega

/-- Strict drop of spread inverse depth: u^T (S + D)^{-1} u < u^T S^{-1} u,
    cleared of the positive denominators det(S) and det(S + D). -/
theorem strict_spread_drop (a b c d1 d2 : Int)
    (ha : 0 < a) (_hb : 0 < b) (hdet : 0 < a * b - c * c)
    (hd1 : 0 < d1) (hd2 : 0 < d2) :
    ((a + d1) + (b + d2) + 2 * c) * (a * b - c * c) <
    (a + b + 2 * c) * ((a + d1) * (b + d2) - c * c) := by
  have hnum : 0 < a + b + 2 * c := spread_num_pos a b c ha hdet
  have hsq1 : 0 ≤ (b + c) * (b + c) := sq_nonneg (b + c)
  have hsq2 : 0 ≤ (a + c) * (a + c) := sq_nonneg (a + c)
  have ht1 : 0 ≤ d1 * ((b + c) * (b + c)) := Int.mul_nonneg (by omega) hsq1
  have ht2 : 0 ≤ d2 * ((a + c) * (a + c)) := Int.mul_nonneg (by omega) hsq2
  have ht3 : 0 < (d1 * d2) * (a + b + 2 * c) := Int.mul_pos (Int.mul_pos hd1 hd2) hnum
  have hid :
      (a + b + 2 * c) * ((a + d1) * (b + d2) - c * c) -
      ((a + d1) + (b + d2) + 2 * c) * (a * b - c * c) =
      d1 * ((b + c) * (b + c)) + d2 * ((a + c) * (a + c)) +
      (d1 * d2) * (a + b + 2 * c) := by
    clear ha _hb hdet hd1 hd2 hnum hsq1 hsq2 ht1 ht2 ht3; grind
  omega

/-- Two-dealer impossibility: no pair of SPD 2x2 matrices S1, S2 can satisfy both
    u^T S1^{-1} u = u^T (S2 + D)^{-1} u and u^T S2^{-1} u = u^T (S1 + D)^{-1} u
    for any positive diagonal D = diag(d1, d2). -/
theorem two_dealer_impossibility
    (a1 b1 c1 a2 b2 c2 d1 d2 : Int)
    (ha1 : 0 < a1) (hb1 : 0 < b1) (hdet1 : 0 < a1 * b1 - c1 * c1)
    (ha2 : 0 < a2) (hb2 : 0 < b2) (hdet2 : 0 < a2 * b2 - c2 * c2)
    (hd1 : 0 < d1) (hd2 : 0 < d2)
    (heq1 : (a1 + b1 + 2 * c1) * ((a2 + d1) * (b2 + d2) - c2 * c2) =
            ((a2 + d1) + (b2 + d2) + 2 * c2) * (a1 * b1 - c1 * c1))
    (heq2 : (a2 + b2 + 2 * c2) * ((a1 + d1) * (b1 + d2) - c1 * c1) =
            ((a1 + d1) + (b1 + d2) + 2 * c1) * (a2 * b2 - c2 * c2)) :
    False := by
  have hdrop2 := strict_spread_drop a2 b2 c2 d1 d2 ha2 hb2 hdet2 hd1 hd2
  have hdrop1 := strict_spread_drop a1 b1 c1 d1 d2 ha1 hb1 hdet1 hd1 hd2
  have hd2D := det_add_diag_pos a2 b2 c2 d1 d2 ha2 hb2 hdet2 hd1 hd2
  have hd1D := det_add_diag_pos a1 b1 c1 d1 d2 ha1 hb1 hdet1 hd1 hd2
  -- From hdrop2 and heq1: num1 * det2 < num2 * det1
  have hmul1 :
      (((a2 + d1) + (b2 + d2) + 2 * c2) * (a2 * b2 - c2 * c2)) * (a1 * b1 - c1 * c1) <
      ((a2 + b2 + 2 * c2) * ((a2 + d1) * (b2 + d2) - c2 * c2)) * (a1 * b1 - c1 * c1) :=
    Int.mul_lt_mul_of_pos_right hdrop2 hdet1
  have hstep1 :
      0 < ((a2 + d1) * (b2 + d2) - c2 * c2) *
          ((a2 + b2 + 2 * c2) * (a1 * b1 - c1 * c1) -
           (a1 + b1 + 2 * c1) * (a2 * b2 - c2 * c2)) := by
    have hrew :
        ((a2 + d1) * (b2 + d2) - c2 * c2) *
          ((a2 + b2 + 2 * c2) * (a1 * b1 - c1 * c1) -
           (a1 + b1 + 2 * c1) * (a2 * b2 - c2 * c2)) =
        ((a2 + b2 + 2 * c2) * ((a2 + d1) * (b2 + d2) - c2 * c2)) * (a1 * b1 - c1 * c1) -
        (((a2 + d1) + (b2 + d2) + 2 * c2) * (a2 * b2 - c2 * c2)) * (a1 * b1 - c1 * c1) := by
      clear ha1 hb1 hdet1 ha2 hb2 hdet2 hd1 hd2 heq2 hdrop2 hdrop1 hd2D hd1D hmul1
      grind
    omega
  have hlt1 : (a1 + b1 + 2 * c1) * (a2 * b2 - c2 * c2) <
              (a2 + b2 + 2 * c2) * (a1 * b1 - c1 * c1) := by
    have hpos := pos_of_mul_pos hd2D hstep1
    omega
  -- Symmetric step from hdrop1 and heq2: num2 * det1 < num1 * det2
  have hmul2 :
      (((a1 + d1) + (b1 + d2) + 2 * c1) * (a1 * b1 - c1 * c1)) * (a2 * b2 - c2 * c2) <
      ((a1 + b1 + 2 * c1) * ((a1 + d1) * (b1 + d2) - c1 * c1)) * (a2 * b2 - c2 * c2) :=
    Int.mul_lt_mul_of_pos_right hdrop1 hdet2
  have hstep2 :
      0 < ((a1 + d1) * (b1 + d2) - c1 * c1) *
          ((a1 + b1 + 2 * c1) * (a2 * b2 - c2 * c2) -
           (a2 + b2 + 2 * c2) * (a1 * b1 - c1 * c1)) := by
    have hrew :
        ((a1 + d1) * (b1 + d2) - c1 * c1) *
          ((a1 + b1 + 2 * c1) * (a2 * b2 - c2 * c2) -
           (a2 + b2 + 2 * c2) * (a1 * b1 - c1 * c1)) =
        ((a1 + b1 + 2 * c1) * ((a1 + d1) * (b1 + d2) - c1 * c1)) * (a2 * b2 - c2 * c2) -
        (((a1 + d1) + (b1 + d2) + 2 * c1) * (a1 * b1 - c1 * c1)) * (a2 * b2 - c2 * c2) := by
      clear ha1 hb1 hdet1 ha2 hb2 hdet2 hd1 hd2 heq1 hdrop2 hdrop1 hd2D hd1D hmul1 hstep1 hlt1 hmul2
      grind
    omega
  have hlt2 : (a2 + b2 + 2 * c2) * (a1 * b1 - c1 * c1) <
              (a1 + b1 + 2 * c1) * (a2 * b2 - c2 * c2) := by
    have hpos := pos_of_mul_pos hd1D hstep2
    omega
  omega

/-! ## 2. Exact 3-venue triangle equilibrium and persistent price gap -5/42 -/

private def matMul3 (A B : Fin 3 → Fin 3 → Int) : Fin 3 → Fin 3 → Int :=
  fun i j => A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j

private def T_tri : Fin 3 → Fin 3 → Int
  | 0, 0 => 5 | 0, 1 => -1 | 0, 2 => -1
  | 1, 0 => -1 | 1, 1 => 5 | 1, 2 => -1
  | 2, 0 => -1 | 2, 1 => -1 | 2, 2 => 5

private def P18_tri : Fin 3 → Fin 3 → Int
  | 0, 0 => 4 | 0, 1 => 1 | 0, 2 => 1
  | 1, 0 => 1 | 1, 1 => 4 | 1, 2 => 1
  | 2, 0 => 1 | 2, 1 => 1 | 2, 2 => 4

private def I18 : Fin 3 → Fin 3 → Int :=
  fun i j => if i = j then 18 else 0

theorem triangle_T_inv : ∀ i j : Fin 3, matMul3 T_tri P18_tri i j = I18 i j := by
  decide

private def R_AB : Fin 3 → Fin 3 → Int
  | 0, 0 => 3 | 0, 1 => 0 | 0, 2 => -1
  | 1, 0 => 0 | 1, 1 => 3 | 1, 2 => -1
  | 2, 0 => -1 | 2, 1 => -1 | 2, 2 => 5

private def R_AB_inv39 : Fin 3 → Fin 3 → Int
  | 0, 0 => 14 | 0, 1 => 1 | 0, 2 => 3
  | 1, 0 => 1 | 1, 1 => 14 | 1, 2 => 3
  | 2, 0 => 3 | 2, 1 => 3 | 2, 2 => 9

private def I39 : Fin 3 → Fin 3 → Int :=
  fun i j => if i = j then 39 else 0

theorem triangle_R_AB_inv : ∀ i j : Fin 3, matMul3 R_AB R_AB_inv39 i j = I39 i j := by
  decide

/-- Local FOC: (2/9)/(1 - 2/9) + 5/7 = 1, dealer FOC: 14/39 + 4/13 = 2/3, 1/39 + 4/13 = 1/3,
    and persistent price gap -(5/7)*(4/18 - 1/18) = -5/42. -/
theorem triangle_foc_and_price_gap :
    (2 * 7 + 5 * 7 = 7 * 7) ∧
    (14 + 4 * 3 = 2 * 13) ∧
    (1 + 4 * 3 = 1 * 13) ∧
    (2 * 2 + (-1) * 1 = 3) ∧
    (2 * 1 + (-1) * 2 = 0) ∧
    ((-5) * (4 - 1) * 42 = (-5) * (7 * 18)) := by
  decide

/-! ## 3. Limiting 4-trader scalar slope and pseudoinverse residual -/

/-- The limiting 4-trader scalar slope satisfies 1/x = 1 + 1/(3x) iff 3x = 2 (x = 2/3),
    giving residual depth 2/3 and updated impact 3/2. -/
theorem limiting_slope_and_residual (num den : Int) :
    (3 * den = 3 * num + den) ↔ (3 * num = 2 * den) := by
  omega

/-! ## 4. Combinatorial network test h_k(B) < 2(|B| - 1) -/

private def hCount (traders : List (List Nat)) (B : List Nat) : Nat :=
  traders.foldl (fun acc t =>
    let inter := (t.filter (fun v => B.contains v)).length
    acc + (if inter > 1 then inter - 1 else 0)) 0

private def allSubsetsGe2 : List Nat → List (List Nat)
  | [] => []
  | x :: xs =>
    let rest := allSubsetsGe2 xs
    let withX := (xs.map (fun y => [x, y])) ++ (rest.map (fun s => x :: s))
    withX ++ rest

private def passesNetworkTest (venues : List Nat) (traders : List (List Nat)) : Bool :=
  (allSubsetsGe2 venues).all (fun B => hCount traders B < 2 * (B.length - 1))

theorem benchmark_network_tests :
    -- 2 venues, 1 dealer: passes
    passesNetworkTest [0, 1] [[0], [0], [1], [1], [0, 1]] = true ∧
    -- 2 venues, 2 dealers: fails
    passesNetworkTest [0, 1] [[0], [1], [0, 1], [0, 1]] = false ∧
    -- 3-venue triangle, 1 dealer per pair: passes
    passesNetworkTest [0, 1, 2] [[0], [1], [2], [0, 1], [0, 2], [1, 2]] = true ∧
    -- 4-venue complete graph K4, 1 dealer per pair: fails
    passesNetworkTest [0, 1, 2, 3] [[0, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3]] = false ∧
    -- 4 venues, 1 global dealer + 2 locals per venue: passes
    passesNetworkTest [0, 1, 2, 3] [[0], [0], [1], [1], [2], [2], [3], [3], [0, 1, 2, 3]] = true := by
  decide

end MalamudRostek2017
