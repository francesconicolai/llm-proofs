/-
  Lean 4 machine-checked verification of the core algebraic, combinatorial,
  and impossibility results for Cousin, Deleplace, and Misko (2022) / Joint Rates.

  Run: lean Verify.lean
  Zero sorry, zero external dependencies (Lean 4 core only).
-/

namespace CousinDeleplaceMisko2022

/-- Positive part on Int. -/
def posPart (x : Int) : Int := if x ≥ 0 then x else 0

/-- Same-expiry two-payer dominance: for k >= 0 and q > 0 (cleared of common denominator d > 0),
    [d^2 - (d + k)*p - (2*d + k)*q]^+ <= [d^2 - (d + k)*p]^+. -/
theorem same_expiry_dominance (k p q d : Int) (hk : 0 ≤ k) (hq : 0 < q) (hd : 0 < d) :
    posPart (d * d - (d + k) * p - (2 * d + k) * q) ≤ posPart (d * d - (d + k) * p) := by
  have h1 : 0 < (2 * d + k) * q := Int.mul_pos (by omega) hq
  unfold posPart
  split <;> split <;> omega

/-- Same-expiry counterexample to Proposition 1 of Cousin, Deleplace, and Misko (2022):
    X(4%) = (1/2)*(0.005)/1.04^2 = 5 / (2000 * 1.04^2)
    Z(104%) = (1/30)*(0.16)/1.04^3 = 16 / (3000 * 1.04^3)
    Verify Z(104%) > X(4%) in exact integer arithmetic (cleared of denominators). -/
theorem prop1_same_expiry_counterexample :
    5 * 3000 * 104 < 16 * 2000 * 100 := by
  decide

/-- Product of two consecutive integers is always nonnegative: (n * (n - 1)) >= 0. -/
theorem consec_mul_nonneg (n : Int) : 0 ≤ n * (n - 1) := by
  rcases Int.le_total 1 n with h | h
  · exact Int.mul_nonneg (by omega) (by omega)
  · rcases Int.le_total n 0 with h0 | h0
    · have : n * (n - 1) = (-n) * (1 - n) := by grind
      rw [this]; exact Int.mul_nonneg (by omega) (by omega)
    · have hn : n = 0 ∨ n = 1 := by omega
      rcases hn with rfl | rfl <;> decide

/-- General (m + 1, m) hypermetric cut inequality (Section 6 & Theorem 4):
    For any partition of an (m+1)-set (a elements above threshold) and an m-set (b elements above),
    across - within = a*(m - b) + b*(m + 1 - a) - [a*(m + 1 - a) + b*(m - b)]
                    = (a - b) * (a - b - 1) >= 0. -/
theorem hypermetric_cut_identity (m a b : Int) :
    (a * (m - b) + b * (m + 1 - a)) - (a * (m + 1 - a) + b * (m - b))
      = (a - b) * (a - b - 1) := by
  grind

theorem hypermetric_cut_nonneg (m a b : Int) :
    a * (m + 1 - a) + b * (m - b) ≤ a * (m - b) + b * (m + 1 - a) := by
  have h1 := hypermetric_cut_identity m a b
  have h2 := consec_mul_nonneg (a - b)
  omega

/-- 12-quote minimal ATM obstruction: LHS = 88 > 76 = RHS, and any uniform repair eps >= 1 bp. -/
theorem twelve_quote_contradiction :
    4 * 22 = 88 ∧ 2 * 2 + 6 * 12 = 76 ∧ 88 > 76 := by
  decide

theorem uniform_repair_lower_bound (eps : Int) (h : 88 - 4 * eps ≤ 76 + 8 * eps) :
    1 ≤ eps := by
  omega

/-- Theorem 4 (Impossibility of local arbitrage certification):
    For every integer m >= 1 and 0 < eps < 1/(m*(m+1)) (written eps = en / d with d > 0),
    the across-group sum m*(m+1)*(1 - 1/m + eps) is strictly less than the within-group sum m^2.
    Cleared of denominator d: m*(m+1)*(d*(m-1) + en*m) < d*m^3, i.e., (m+1)*((m-1)*d + m*en) < d*m^2. -/
theorem impossibility_contradiction (m en d : Int) (hm : 1 ≤ m) (_hd : 0 < d)
    (heps : en * (m * (m + 1)) < d) :
    m * (m + 1) * ((m - 1) * d + m * en) < d * m ^ 3 := by
  have hm0 : 0 < m := by omega
  have h1 : m * (en * (m * (m + 1))) < m * d := Int.mul_lt_mul_of_pos_left heps hm0
  have hid : d * m ^ 3 - m * (m + 1) * ((m - 1) * d + m * en)
      = m * d - m * (en * (m * (m + 1))) := by
    clear hm _hd heps hm0 h1
    grind
  omega

/-- Exact cut-certificate verifier for the 12 ATM edges (weights scaled by 2 to integers). -/
def edges : List (Nat × Nat) :=
  [(3,4),(3,5),(1,5),(2,7),(1,4),(2,6),(3,6),(3,7),(4,6),(4,7),(5,6),(5,7)]

def mid2 : List Nat := [44,44,44,44,4,4,24,24,24,24,24,24]
def repair2 : List Nat := [42,42,42,42,6,6,26,26,26,26,26,26]

def cutDist (cuts : List (List Nat × Nat)) (i j : Nat) : Nat :=
  cuts.foldl (fun acc (s, w) => if (s.contains i) != (s.contains j) then acc + w else acc) 0

def checkCert (cuts : List (List Nat × Nat)) (targets : List Nat) (omitIdx : Option Nat) : Bool :=
  let totalW := cuts.foldl (fun acc (_, w) => acc + w) 0
  totalW ≤ 120 &&
  (edges.zip targets).zipIdx.all fun (((i, j), tgt), idx) =>
    if omitIdx == some idx then true else cutDist cuts i j == tgt

theorem cert_repair :
    checkCert [([3],2),([5],8),([2,3],6),([3,7],8),([5,7],5),([2,3,6],8),([2,5,6],5),
               ([3,5,7],5),([2,3,5,6],5),([2,3,5,6,7],8),([2,3,4,5,6,7],6)] repair2 none = true := by
  decide

theorem cert_omit_34 :
    checkCert [([3,7],2),([5,7],18),([2,5,6],20),([2,5,7],2),([4,5,7],2),([2,4,6,7],2),([3,5,6,7],2)]
      mid2 (some 0) = true := by
  decide

theorem cert_omit_35 :
    checkCert [([3],2),([3,5,7],20),([2,3,5,6],20),([2,3,6,7],2),([2,5,6,7],2),([3,4,6,7],2),([3,4,5,6,7],2)]
      mid2 (some 1) = true := by
  decide

theorem cert_omit_15 :
    checkCert [([5],2),([2,3],2),([3,7],18),([5,7],2),([2,3,6],18),([2,5,6],2),([3,5,6],2),
               ([3,5,7],2),([2,3,5,6,7],2),([2,3,4,5,6,7],4)] mid2 (some 2) = true := by
  decide

theorem cert_omit_27 :
    checkCert [([2],2),([3],20),([5],20),([7],2),([2,4],2),([2,5,6],2),([3,5,7],2),([4,5,7],2),([2,3,5,6,7],18)]
      mid2 (some 3) = true := by
  decide

theorem cert_omit_14 :
    checkCert [([5],4),([3,7],18),([4,7],2),([5,7],2),([4,5,7],16),([3,4,5,7],2),([3,5,6,7],4),
               ([2,4,5,6,7],4),([2,3,4,5,6,7],12)] mid2 (some 4) = true := by
  decide

theorem cert_omit_26 :
    checkCert [([3],18),([2,5],18),([3,6],2),([5,7],2),([2,3,7],4),([2,3,5,6],2),([3,4,5,7],2),
               ([3,5,6,7],18),([3,4,5,6,7],2)] mid2 (some 5) = true := by
  decide

theorem cert_omit_36 :
    checkCert [([3],8),([5],4),([2,3],4),([3,7],4),([2,3,6],4),([2,5,6],14),([3,5,7],16),
               ([2,3,5,6],2),([2,5,6,7],2),([2,3,5,6,7],2),([2,4,5,6,7],4)] mid2 (some 6) = true := by
  decide

theorem cert_omit_37 :
    checkCert [([3],22),([5],4),([7],4),([2,6],2),([5,7],16),([2,3,6],2),([2,3,5,6],16),
               ([3,5,6,7],4),([2,3,4,5,6,7],4)] mid2 (some 7) = true := by
  decide

theorem cert_omit_46 :
    checkCert [([3],4),([2,5],4),([2,6],2),([3,7],4),([5,7],2),([2,3,6],12),([2,5,6],14),
               ([4,5,7],4),([2,3,5,6],2),([2,3,5,6,7],18)] mid2 (some 8) = true := by
  decide

theorem cert_omit_47 :
    checkCert [([2,6],2),([3,7],22),([5,7],16),([2,5,7],4),([2,3,4,6],2),([2,3,4,5,6],2),([2,3,5,6,7],22)]
      mid2 (some 9) = true := by
  decide

theorem cert_omit_56 :
    checkCert [([5],18),([7],2),([5,6],2),([2,3,6],18),([2,3,7],2),([3,5,7],20),([4,5,7],4)]
      mid2 (some 10) = true := by
  decide

theorem cert_omit_57 :
    checkCert [([5],22),([2,3],2),([3,7],20),([4,7],2),([2,6,7],2),([2,3,5,6],18),([3,5,6,7],2),([2,3,4,5,6,7],2)]
      mid2 (some 11) = true := by
  decide

end CousinDeleplaceMisko2022
