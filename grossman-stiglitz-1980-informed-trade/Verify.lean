/-
  Lean 4 machine-checked verification of the core algebraic identities and
  rational bounds in the Grossman and Stiglitz (1980, AER) note.

  Run: lean Verify.lean
  Zero sorry, zero external dependencies (Lean 4 core only).
-/

namespace GrossmanStiglitz1980

/-- Market-clearing price and net-trade identities (cleared of denominators):
    Given lam * I + (1 - lam) * U = X, a_sig2 * I = b * Theta - P,
    b * lam * delta = a_sig2, and Y = Theta - delta * X:
    1) b * Theta - P = b * delta * (X - (1 - lam) * U)
    2) P = b * (Y + (1 - lam) * delta * U)
    3) lam * (I - X) = (1 - lam) * (X - U).
    Here lam = ln / d (d != 0), so 1 - lam = (d - ln) / d. -/
theorem clearing_identities
    (ln d I U X b Theta P a_sig2 delta Y : Int)
    (hclear : ln * I + (d - ln) * U = d * X)
    (hI : a_sig2 * I = b * Theta - P)
    (hdelta : b * ln * delta = d * a_sig2)
    (hY : Y = Theta - delta * X) :
    d * (b * Theta - P) = b * delta * (d * X - (d - ln) * U) ∧
    d * P = b * (d * Y + (d - ln) * delta * U) ∧
    ln * (I - X) = (d - ln) * (X - U) := by
  have h1 : d * (b * Theta - P) = b * delta * (d * X - (d - ln) * U) := by
    have hsub : ln * I = d * X - (d - ln) * U := by omega
    calc d * (b * Theta - P) = d * (a_sig2 * I) := by rw [hI]
      _ = (d * a_sig2) * I := by rw [Int.mul_assoc]
      _ = (b * ln * delta) * I := by rw [← hdelta]
      _ = b * delta * (ln * I) := by
          rw [Int.mul_assoc b ln delta, Int.mul_comm ln delta, ← Int.mul_assoc b delta ln, Int.mul_assoc]
      _ = b * delta * (d * X - (d - ln) * U) := by rw [hsub]
  have h2 : d * P = b * (d * Y + (d - ln) * delta * U) := by
    have h1' : d * b * Theta - d * P = b * delta * d * X - b * delta * (d - ln) * U := by
      have : d * (b * Theta - P) = d * b * Theta - d * P := by
        rw [Int.mul_sub, Int.mul_assoc]
      have : b * delta * (d * X - (d - ln) * U) = b * delta * d * X - b * delta * (d - ln) * U := by
        rw [Int.mul_sub, ← Int.mul_assoc, ← Int.mul_assoc]
      omega
    have hY' : b * (d * Y + (d - ln) * delta * U) = d * b * Theta - b * delta * d * X + b * delta * (d - ln) * U := by
      rw [hY]
      clear hclear hI hdelta hY h1 h1'
      grind
    omega
  have h3 : ln * (I - X) = (d - ln) * (X - U) := by
    clear hI hdelta hY h1 h2
    grind
  exact ⟨h1, h2, h3⟩

/-- Conjecture 1 forecast-dominance cutoff shift (Section 7):
    For 0 < h < k, strike t, old cutoff y0, and new cutoff y1 = t + (h/k)*(y0 - t):
    (Theta - y1)/h - (Theta - y0)/k = (k - h)*(Theta - t)/(h * k).
    Cleared of h * k: k*(Theta - y1) - h*(Theta - y0) = (k - h)*(Theta - t). -/
theorem cutoff_shift_identity (h k t y0 Theta : Int) :
    k * (k * Theta - (k * t + h * (y0 - t))) - h * k * (Theta - y0)
      = k * (k - h) * (Theta - t) := by
  grind

theorem cutoff_shift_pos (h k t y0 Theta : Int) (hh : 0 < h) (hhk : h < k) (hT : t < Theta) :
    h * k * (Theta - y0) < k * (k * Theta - (k * t + h * (y0 - t))) := by
  have hk : 0 < k := by omega
  have h1 : 0 < k * (k - h) := Int.mul_pos hk (by omega)
  have h2 : 0 < k * (k - h) * (Theta - t) := Int.mul_pos h1 (by omega)
  have hid := cutoff_shift_identity h k t y0 Theta
  omega

theorem cutoff_shift_neg (h k t y0 Theta : Int) (hh : 0 < h) (hhk : h < k) (hT : Theta < t) :
    k * (k * Theta - (k * t + h * (y0 - t))) < h * k * (Theta - y0) := by
  have hk : 0 < k := by omega
  have h1 : 0 < k * (k - h) := Int.mul_pos hk (by omega)
  have h2 : 0 < k * (k - h) * (t - Theta) := Int.mul_pos h1 (by omega)
  have hid := cutoff_shift_identity h k t y0 Theta
  have hflip : k * (k - h) * (Theta - t) = -(k * (k - h) * (t - Theta)) := by grind
  omega

/-- Theorem B (Counterexample to Conjecture 1) exact rational separation:
    Using 314/100 < pi < 315/100 and exp(-u) >= 1 - u:
    - Low-entry value >= (1 - (15*315/10000)^2 / 2) / (3 * 315/100) > 9/100.
    - High-entry value^2 <= 2 / (256 * 314/100) < (5/100)^2 = 1/400.
    Hence low-entry value > 0.09 > 0.05 > high-entry value. -/
theorem blackwell_low_entry_gt_9pct :
    (2 * 10000 ^ 2 - (15 * 315) ^ 2) * 100 * 100 > 9 * (2 * 10000 ^ 2 * 3 * 315) := by
  decide

theorem blackwell_high_entry_lt_5pct :
    2 * 100 * 400 < 256 * 314 := by
  decide

/-- Conjecture 5 Gaussian welfare counterexample:
    At a = b = sigma = 1, lam = 1/2, the factor 1 + 4*s^4*(1 + 8*s^2)/(1 + 6*s^2)^2
    equals 85/49 at s = 1 and 2737/625 at s = 2, and 85/49 < 2737/625,
    so -L_U strictly increases as supply noise s rises from 1 to 2. -/
theorem conjecture5_s1 : 49 + 4 * 1 ^ 4 * (1 + 8 * 1 ^ 2) = 85 ∧ (1 + 6 * 1 ^ 2) ^ 2 = 49 := by
  decide

theorem conjecture5_s2 : 625 + 4 * 2 ^ 4 * (1 + 8 * 2 ^ 2) = 2737 ∧ (1 + 6 * 2 ^ 2) ^ 2 = 625 := by
  decide

theorem conjecture5_welfare_increases : 85 * 625 < 2737 * 49 := by
  decide

/-- Critical-threshold rate balance (Section 9, w = rho):
    From p / k = w * C * h with C = p / (w * tau), k = b * delta / sigma, and h = k * delta,
    clearing denominators gives b^2 * delta^3 = tau * sigma^2. -/
theorem boundary_balance_law (p w tau b delta sigma k h C : Int)
    (hp : p ≠ 0)
    (hC : w * tau * C = p)
    (hk : sigma * k = b * delta)
    (hh : h = k * delta)
    (hbal : p = w * C * h * k) :
    b ^ 2 * delta ^ 3 = tau * sigma ^ 2 := by
  have h1 : p * tau = p * (h * k) := by
    calc p * tau = (w * C * h * k) * tau := by rw [← hbal]
      _ = (w * tau * C) * (h * k) := by clear hp hC hk hh hbal; grind
      _ = p * (h * k) := by rw [hC]
  have h2 : tau = h * k := by
    have : p * (tau - h * k) = 0 := by rw [Int.mul_sub]; omega
    rcases Int.mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 hp
    · omega
  have h3 : sigma ^ 2 * tau = b ^ 2 * delta ^ 3 := by
    calc sigma ^ 2 * tau = sigma ^ 2 * (h * k) := by rw [h2]
      _ = (sigma * k) * (sigma * k) * delta := by rw [hh]; clear hp hC hk hh hbal h1 h2; grind
      _ = (b * delta) * (b * delta) * delta := by rw [hk]
      _ = b ^ 2 * delta ^ 3 := by clear hp hC hk hh hbal h1 h2; grind
  rw [Int.mul_comm] at h3
  exact h3.symm

end GrossmanStiglitz1980
