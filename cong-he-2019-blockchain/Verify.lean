/-
Cong and He (2019), Blockchain Disruption and Smart Contracts.
Mathematical checks for Blockchain.tex. See claims.csv for the exact scope.
Lean 4 and mathlib v4.32.2. Run python verify.py --lean in this directory.
The first 21 sections collect the audit calculations. The final sections
prove additional results on monitoring, optimization and implementation.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! ## Consensus -/

namespace Cong
noncomputable section
open Real

-- r is the other validators' combined error weight. An individual lie adds w.
def truthful (b r : ℝ) := b*r
def lying (b r w h : ℝ) := b*(r+w)-h

theorem truth_best (b r w h : ℝ) :
    lying b r w h ≤ truthful b r ↔ b*w ≤ h := by
  unfold lying truthful
  constructor <;> intro <;> linarith

theorem invert_best (b r w h : ℝ) :
    truthful b r < lying b r w h ↔ h < b*w := by
  rw [← not_le,truth_best,not_le]

theorem indifferent (b r w h : ℝ) (e : b*w=h) :
    lying b r w h=truthful b r := by unfold lying truthful; linarith

theorem tie_mass : (if (1:ℝ)*1 ≤ 1 then (1:ℝ) else 0)=1 ∧
    (if (1:ℝ)*1 < 1 then (1:ℝ) else 0)=0 := by norm_num

theorem weighted_consensus {I : Type} [Fintype I] [DecidableEq I] (w : I → ℝ) (S : Finset I)
    (one : ∑ i, w i=1) (ω : ℝ) :
    (∑ i, w i*(if i ∈ S then ω else 1-ω))=
      (∑ i ∈ S, w i)*ω+(1-∑ i ∈ S, w i)*(1-ω) := by
  have e : 1-∑ i ∈ S, w i=∑ i ∈ Sᶜ, w i := by
    have h := Finset.sum_add_sum_compl S w
    linarith
  rw [e,← Finset.sum_add_sum_compl S (fun i => w i*(if i ∈ S then ω else 1-ω)),
    Finset.sum_mul,Finset.sum_mul]
  congr 1
  · exact Finset.sum_congr rfl fun i h => by rw [if_pos h]
  · exact Finset.sum_congr rfl fun i h => by rw [if_neg (Finset.mem_compl.mp h)]

theorem binary_correct (u : ℝ) :
    u*1+(1-u)*(1-1)=u ∧ 1-(u*0+(1-u)*(1-0))=u := by constructor <;> ring

def errorVariance (p r : ℝ) := r-((2*p-1)*r)^2
def printedVariance (p r : ℝ) := 4*p*(1-p)*r^2

theorem moments (p r : ℝ) :
    p*r*1+(1-p)*r*(-1)=(2*p-1)*r ∧
    p*r*1^2+(1-p)*r*(-1)^2+(1-r)*0^2=r := by constructor <;> ring

theorem central_moment (p r : ℝ) :
    let m := (2*p-1)*r
    p*r*(1-m)^2+(1-p)*r*(-1-m)^2+(1-r)*(0-m)^2=errorVariance p r := by
  dsimp [errorVariance]
  ring

theorem missing_variance (p r : ℝ) :
    errorVariance p r=printedVariance p r+r*(1-r) := by
  unfold errorVariance printedVariance
  ring

theorem conditional_variance (p r : ℝ) :
    p*(r-(2*p-1)*r)^2+(1-p)*(-r-(2*p-1)*r)^2=printedVariance p r := by
  unfold printedVariance
  ring

theorem variance_agrees (p r : ℝ) :
    errorVariance p r=printedVariance p r ↔ r=0 ∨ r=1 := by
  rw [missing_variance,add_eq_left,mul_eq_zero,sub_eq_zero,eq_comm (a := (1:ℝ))]

theorem mixed_example :
    (2:ℝ)*(1/2)<3/2 ∧ (1/2:ℝ)<2*(1/2) ∧
    errorVariance (1/2) (1/2)=1/2 ∧ printedVariance (1/2) (1/2)=1/4 := by
  norm_num [errorVariance,printedVariance]

theorem quality_order (p x y : ℝ) (l : x < y) :
    errorVariance p x < errorVariance p y ↔ (2*p-1)^2*(x+y)<1 := by
  have e : errorVariance p y-errorVariance p x=(y-x)*(1-(2*p-1)^2*(x+y)) := by
    unfold errorVariance
    ring
  rw [← sub_pos,e,mul_pos_iff_of_pos_left (sub_pos.mpr l),sub_pos]

theorem accuracy_reversal :
    errorVariance (19/20) 1 < errorVariance (19/20) (1/2) ∧
    printedVariance (19/20) (1/2)<printedVariance (19/20) 1 := by
  norm_num [errorVariance,printedVariance]

theorem homogeneous (b h K : ℝ) (p : 0 < h) (k : 0 < K) :
    b*(1/K) ≤ h ↔ b/h ≤ K := by
  rw [← mul_div_assoc,mul_one,div_le_iff₀ k,div_le_iff₀ p,mul_comm K h]

theorem diffuse (b h w B L : ℝ) (u : b ≤ B) (l : L ≤ h)
    (p : 0 < B) (k : 0 ≤ w) (s : w < L/B) : b*w < h := by
  rw [lt_div_iff₀ p] at s
  linarith [mul_le_mul_of_nonneg_right u k]

theorem eventually_truthful {I : ℕ → Type} (w b h : (n : ℕ) → I n → ℝ) (B L : ℝ)
    (p : 0 < B) (q : 0 < L) (lo : ∀ n i, L ≤ h n i) (hi : ∀ n i, b n i ≤ B)
    (pos : ∀ n i, 0 ≤ w n i)
    (small : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ i, w n i < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ i, b n i*w n i < h n i := by
  obtain ⟨N,e⟩ := small (L/B) (div_pos q p)
  exact ⟨N,fun n k i => diffuse _ _ _ _ _ (hi n i) (lo n i) p (pos n i) (e n k i)⟩

theorem nonlinear_gain (b h w r : ℝ) :
    b*((r+w)^2-r^2)-h=b*w*(2*r+w)-h := by ring

theorem nonlinear_boundary :
    (1:ℝ)*(1/2)>1/3 ∧ (1:ℝ)*((1/2)^2-0^2)<1/3 := by norm_num

end
end Cong

/-! ## LinearConsensus -/

namespace Cong
noncomputable section
open Real

open scoped InnerProductSpace
variable {I : Type} [Fintype I]

def validator (h b x w z y : ℝ) := b*(z+w*y-x)-(y-x)^2/(2*h)

theorem best_report (h b x w z y : ℝ) (p : 0 < h) :
    validator h b x w z (x+h*w*b)-validator h b x w z y=
    (y-(x+h*w*b))^2/(2*h) := by
  unfold validator
  field_simp
  ring

theorem unique_report (h b x w z y : ℝ) (p : 0 < h) (s : y ≠ x+h*w*b) :
    validator h b x w z y < validator h b x w z (x+h*w*b) := by
  rw [← sub_pos,best_report _ _ _ _ _ _ p]
  exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr s)) (by positivity)

theorem aggregate_reports (w n e : I → ℝ) (ω h B : ℝ) (a : ∑ i,w i=1) :
    (∑ i, w i*((ω+n i)+h*w i*(B+e i)))=
    ω+(∑ i,w i*n i)+h*((∑ i,(w i)^2)*B+∑ i,(w i)^2*e i) := by
  have t : (∑ i,w i*ω)=ω := by rw [← Finset.sum_mul,a,one_mul]
  calc
    _ = ∑ i, (w i*ω+w i*n i+h*((w i)^2*B+(w i)^2*e i)) := by
      apply Finset.sum_congr rfl
      intros
      ring
    _ = _ := by simp only [Finset.sum_add_distrib,t,← Finset.mul_sum,Finset.sum_mul]

theorem equal_reports (n e : I → ℝ) (ω h B K : ℝ) (p : 0 < K)
    (a : (Fintype.card I:ℝ)=K) :
    (∑ i, ((ω+n i)+h/K*(B+e i)))/K =
    ω+(∑ i,n i)/K+h/K*(B+(∑ i,e i)/K) := by
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,a]
  field_simp

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem variance_sum (n : I → V) (s : ℝ) (v : ∀ i, ⟪n i,n i⟫_ℝ=s)
    (orth : ∀ i j, i ≠ j → ⟪n i,n j⟫_ℝ=0) :
    ⟪∑ i, n i,∑ i, n i⟫_ℝ=(Fintype.card I:ℝ)*s := by
  classical
  rw [sum_inner]
  have d : ∀ i, ⟪n i,∑ j,n j⟫_ℝ=s := by
    intro i
    rw [inner_sum,Finset.sum_eq_single i]
    · exact v i
    · exact fun j _ k => orth i j (Ne.symm k)
    · simp
  simp [d]

theorem variance_orthogonal (x y : V) (c : ℝ) (h : ⟪x,y⟫_ℝ=0) :
    ⟪x+c • y,x+c • y⟫_ℝ=⟪x,x⟫_ℝ+c^2*⟪y,y⟫_ℝ := by
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm x y,h]
  ring

theorem variance_mean (x : V) (K s : ℝ) (p : 0 < K) (h : ⟪x,x⟫_ℝ=K*s) :
    ⟪K⁻¹ • x,K⁻¹ • x⟫_ℝ=s/K := by
  rw [real_inner_smul_left,real_inner_smul_right,h]
  field_simp

theorem appendix_variance (noise bias eps : V) (K h a b c : ℝ)
    (n : ⟪noise,noise⟫_ℝ=a/K) (t : ⟪bias,bias⟫_ℝ=b) (r : ⟪eps,eps⟫_ℝ=c/K)
    (j : ⟪bias,eps⟫_ℝ=0) (k : ⟪noise,bias+eps⟫_ℝ=0) :
    let err := noise+(h/K) • (bias+eps)
    ⟪err,err⟫_ℝ=a/K+h^2/K^2*(b+c/K) := by
  have l := variance_orthogonal bias eps 1 j
  simp only [one_smul,one_pow,one_mul] at l
  dsimp
  rw [variance_orthogonal _ _ _ k,l,n,t,r,div_pow]

theorem covariance_caveat :
    ((1:ℝ)+1)^2 ≠ 1^2+1^2 := by norm_num

theorem risk_order (K J a A b c h : ℝ) (p : 0 < K) (q : K < J)
    (s : 0 ≤ A) (t : A ≤ a) (u : 0 ≤ b) (v : 0 ≤ c) :
    A/J+h^2/J^2*(b+c/J) ≤ a/K+h^2/K^2*(b+c/K) := by
  have l := p.trans q
  apply add_le_add
  · exact (div_le_div_of_nonneg_left s p q.le).trans (div_le_div_of_nonneg_right t p.le)
  · exact mul_le_mul (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (by nlinarith)) (add_le_add_right (div_le_div_of_nonneg_left v p q.le) b)
      (by positivity) (by positivity)

theorem noise_shift :
    (1:ℝ)/2 < 4/3 := by norm_num

end
end Cong

/-! ## Entry -/

namespace Cong
noncomputable section
open Real

open Filter Topology

theorem cost_floor (q prior p μ r L : ℝ) (l : μ-L ≤ p) (k : prior*q-p ≥ r-μ) :
    r ≤ prior*q+L := by linarith

theorem reputation_block (q prior p μ r L a b : ℝ)
    (s : 0 ≤ prior) (u : q ≤ b) (v : a ≤ r) (h : prior*b+L < a)
    (k : μ-L ≤ p) : prior*q-p < r-μ := by nlinarith

theorem weak_loss_tie : (1/4:ℝ)-(1/4-1/8)=3/8-1/4 := by norm_num

theorem first_opportunity (sale eligible : ℕ → Prop) (τ : ℕ) (h : ∀ t, sale t → eligible t)
    (f : ∀ t, t < τ → ¬eligible t) : ∀ t, sale t → τ ≤ t :=
  fun t k => le_of_not_gt fun s => f t s (h t k)

theorem first_win (sale eligible : ℕ → Prop) (τ : ℕ) (h : ∀ t, eligible t → sale t)
    (k : eligible τ) : ∃ t ≤ τ, sale t := ⟨τ,le_rfl,h τ k⟩

theorem service_probability (l : ℝ) (p : 0 < l) (q : l ≤ 1) :
    Tendsto (fun t : ℕ => (1-l/3)^t) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)

theorem positive_entry (P e : ℝ) (k : e < P) : 0 < P-e := by linarith

theorem entrant_pricing (q r μ : ℝ) (k : r < q) :
    q-(μ+q-r)=r-μ ∧ 0 < μ+q-r-μ ∧
    (∀ e : ℝ, 0 < e → e < q-r → r-μ < q-(μ+q-r-e) ∧ μ < μ+q-r-e) := by
  refine ⟨by ring,by linarith,?_⟩
  intro e a b
  constructor <;> linarith

theorem price_denominator (q r μ : ℝ) (l : 0 < q) (h : q < 1) (p : 0 < μ+q-r) :
    q-(μ+(q-r))/q < r-μ := by
  have s : μ+q-r < (μ+(q-r))/q := (lt_div_iff₀ l).mpr (by nlinarith)
  linarith

theorem incorrect_offer :
    let q : ℝ := 3/4
    let m : ℝ := 1/4
    let r : ℝ := 1/2
    (m+(q-r))/q=2/3 ∧ q-(m+(q-r))/q < r-m ∧ m+q-r=1/2 := by norm_num

theorem failure_zero (e : ℝ) (h : 0 < e) : 0-e < 0 := by linarith

theorem active_entrant (q r μ p : ℝ) (l : r ≤ q) (s : μ ≤ p) :
    r-p ≤ q-(μ+q-r) ∧ μ ≤ μ+q-r := by constructor <;> linarith

theorem collusion_entry_caveat :
    let a : ℝ := 1/2
    let high : ℝ := 1
    let prior : ℝ := 2/5
    let μ : ℝ := 1/4
    let p : ℝ := 3/10
    prior*high < a ∧ 0 < prior*high-p ∧ μ < p ∧ 0 < p := by norm_num

theorem bertrand_stage (high next μ price : ℝ) (o : next ≤ high)
    (h : next-μ ≤ high-price) :
    price-μ ≤ high-next ∧ 0 ≤ high-next ∧ high-(μ+high-next)=next-μ := by
  exact ⟨by linarith,by linarith,by ring⟩

theorem no_challenger (top next cost v p : ℝ) (h : v ≤ next) (k : top ≤ v-p)
    (z : next-cost ≤ top) : p ≤ cost := by linarith

theorem surplus_account (top second μ : ℝ) :
    second-μ+(top-second)=top-μ := by ring

theorem three_order (a b c : ℝ) :
    max a b ≤ max (max a b) c ∧ min a b ≤ max (min a b) (min (max a b) c) :=
  ⟨le_max_left _ _,le_max_left _ _⟩

theorem strict_improvements (a b c : ℝ) (h : a < b) (p : b < c) :
    b < max b c ∧ a < max a (min b c) := by
  rw [max_eq_right p.le,min_eq_left p.le,max_eq_right h.le]
  exact ⟨p,h⟩

theorem buyer_collusion (q : ℝ) : q-q=0 := sub_self _

theorem PV_future (d l X : ℝ) (p : 0 < d) (u : d < 1) :
    HasSum (fun t : ℕ => d^(t+1)*(l*X)) (d*l/(1-d)*X) := by
  have h := (hasSum_geometric_of_lt_one p.le u).mul_right (d*(l*X))
  have e : (fun t : ℕ => d^(t+1)*(l*X))=(fun t : ℕ => d^t*(d*(l*X))) := by
    funext t
    rw [pow_succ,mul_assoc]
  rw [e,show d*l/(1-d)*X=(1-d)⁻¹*(d*(l*X)) by ring]
  exact h

theorem PV_order (d l x y : ℝ) (h : 0 < d) (k : d < 1) (s : 0 < l) (p : x < y) :
    d*l/(1-d)*x < d*l/(1-d)*y :=
  mul_lt_mul_of_pos_left p (div_pos (mul_pos h s) (sub_pos.mpr k))

theorem on_path_false_alarm (d l X : ℝ) (p : 0 < d) (a : 0 < l) (u : l < 1)
    (h : 0 < X) : 0 < d*(1-l)*l*X :=
  mul_pos (mul_pos (mul_pos p (sub_pos.mpr u)) a) h

end
end Cong

/-! ## Imperfect -/

namespace Cong
noncomputable section
open Real

def truePay (p s f : ℝ) := p*s+(1-p)*f
def fakePay (p s f : ℝ) := (1-p)*s+p*f
def feasible (p μ L s f : ℝ) :=
  μ ≤ truePay p s f ∧ -L ≤ f ∧ fakePay p s f < 0

theorem difference_pay (p s f : ℝ) :
    truePay p s f-fakePay p s f=(2*p-1)*(s-f) := by
  unfold truePay fakePay
  ring

theorem transfer_relation (p s f : ℝ) :
    (1-p)*truePay p s f=p*fakePay p s f-(2*p-1)*f := by
  unfold truePay fakePay
  ring

theorem strict_upper (p μ L s f : ℝ) (a : 1/2 < p) (k : feasible p μ L s f) :
    (1-p)*truePay p s f < (2*p-1)*L := by
  rw [transfer_relation]
  obtain ⟨_,q,r⟩ := k
  linarith [mul_neg_of_pos_of_neg (show 0 < p by linarith) r,
    mul_le_mul_of_nonneg_left q (show 0 ≤ 2*p-1 by linarith)]

theorem necessary_precision (p μ L s f : ℝ) (a : 1/2 < p) (b : p ≤ 1)
    (h : 0 < μ+2*L) (k : feasible p μ L s f) : (μ+L)/(μ+2*L) < p := by
  rw [div_lt_iff₀ h]
  linarith [strict_upper p μ L s f a k,mul_le_mul_of_nonneg_left k.1 (sub_nonneg.mpr b)]

theorem implement_target (p L y : ℝ) (a : 0 < p) (t : (1-p)*y < (2*p-1)*L) :
    let s := (y+(1-p)*L)/p
    truePay p s (-L)=y ∧ fakePay p s (-L)<0 := by
  dsimp only
  have e : truePay p ((y+(1-p)*L)/p) (-L)=y := by unfold truePay; field_simp; ring
  refine ⟨e,?_⟩
  have f := transfer_relation p ((y+(1-p)*L)/p) (-L)
  rw [e] at f
  apply (mul_lt_mul_iff_right₀ a).mp
  linarith

theorem precision_iff (p μ L : ℝ) (a : 1/2 < p) (b : p ≤ 1) (h : 0 < μ+2*L) :
    (∃ s f, feasible p μ L s f ∧ μ < truePay p s f) ↔ (μ+L)/(μ+2*L) < p := by
  constructor
  · rintro ⟨s,f,k,_⟩
    exact necessary_precision p μ L s f a b h k
  · intro k
    rw [div_lt_iff₀ h] at k
    let r := (2*p-1)*L-(1-p)*μ
    have z : 0 < r := by unfold r; linarith
    have g : (1-p)*(μ+r) < (2*p-1)*L := by
      have h1 : r=(2*p-1)*L-(1-p)*μ := rfl
      linarith [mul_pos (show 0 < p by linarith) z]
    obtain ⟨e,f⟩ := implement_target p L (μ+r) (by linarith) g
    exact ⟨_,_,⟨by rw [e]; linarith,le_rfl,f⟩,by rw [e]; linarith⟩

theorem no_optimizer (p μ L s f : ℝ) (a : 0 < p) (k : feasible p μ L s f) :
    ∃ t, feasible p μ L t f ∧ truePay p s f < truePay p t f := by
  obtain ⟨h,l,z⟩ := k
  let t := s-fakePay p s f
  have e : truePay p t f=truePay p s f-p*fakePay p s f := by
    unfold truePay t
    ring
  have r : truePay p s f < truePay p t f := by nlinarith
  have g : fakePay p t f=p*fakePay p s f := by unfold t fakePay; ring
  exact ⟨t,⟨h.trans r.le,l,by rw [g]; exact mul_neg_of_pos_of_neg a z⟩,r⟩

theorem cap_restores_max (p μ L y : ℝ) (a : 0 < p) (b : μ ≤ y)
    (g : (1-p)*y < (2*p-1)*L) :
    ∃ s f, feasible p μ L s f ∧ truePay p s f=y ∧
      ∀ u v, truePay p u v ≤ y → truePay p u v ≤ truePay p s f := by
  obtain ⟨e,r⟩ := implement_target p L y a g
  exact ⟨_,_,⟨by rw [e]; exact b,le_rfl,r⟩,e,fun _ _ h => h.trans e.ge⟩

theorem precision_boundaries (L μ : ℝ) (p : 0 < L) (h : 0 < μ) :
    (0+L)/(0+2*L)=1/2 ∧ (μ+0)/(μ+2*0)=1 := by
  constructor <;> field_simp <;> ring

theorem inverted_signal :
    feasible (1/4) (1/4) 0 (-1) 1 ∧ truePay (1/4) (-1) 1>1/4 := by
  norm_num [feasible,truePay,fakePay]

theorem uninformative (μ L s f : ℝ) (h : 0 ≤ μ) :
    ¬feasible (1/2) μ L s f := by
  rintro ⟨a,_,b⟩
  unfold truePay at a
  unfold fakePay at b
  linarith

theorem unanimity_example :
    ((3/4:ℝ)^2=9/16) ∧ (1-(1-3/4:ℝ)^2=15/16) ∧
    ((3/4:ℝ)^2+2*(3/4)*(1/4)=15/16) := by norm_num

theorem majority_three (p : ℝ) (h : 1/2 < p) (k : p < 1) :
    p < p^3+3*p^2*(1-p) := by
  linarith [mul_pos (mul_pos (show 0 < p by linarith)
    (show 0 < 2*p-1 by linarith)) (sub_pos.mpr k)]

theorem independent_miss (z : ℝ) (n : ℕ) :
    (1-z)^(n+1)=(1-z)^n*(1-z) := pow_succ _ _

end
end Cong

/-! ## Bellman -/

namespace Cong
noncomputable section
open Real

-- d discount, l arrival probability, r=d^T (zero for grim), a false punishment
-- probability on the equilibrium path. M,N are conditional-on-demand profits.
def denom (d r a : ℝ) := 1-d+a*d*(1-r)
def coll (d l a M V W : ℝ) := l*M+d*((1-a)*V+a*W)
def punish (d l r N V : ℝ) := l*N*((1-r)/(1-d))+r*V

theorem denom_positive (d r a : ℝ) (h : 0 < d) (u : d < 1) (p : r < 1) (q : 0 ≤ a) :
    0 < denom d r a := by
  unfold denom
  exact add_pos_of_pos_of_nonneg (sub_pos.mpr u)
    (mul_nonneg (by positivity) (sub_pos.mpr p).le)

theorem public_recursion (d l M V W : ℝ) :
    coll d l 0 M V W=l*(M+d*V)+(1-l)*d*V := by unfold coll; ring

theorem private_recursion (d l M V W : ℝ) :
    coll d l (1-l) M V W=l*(M+d*V)+(1-l)*d*W := by unfold coll; ring

theorem average_state (d l a M P V W z : ℝ) :
    z*coll d l a M V W+(1-z)*coll d l a P V W=coll d l a (z*M+(1-z)*P) V W := by
  unfold coll
  ring

theorem punishment_zero (d l N V : ℝ) : punish d l 1 N V=V := by simp [punish]

theorem punishment_succ (d l N V : ℝ) (T : ℕ) (h : d < 1) :
    punish d l (d^(T+1)) N V=l*N+d*punish d l (d^T) N V := by
  rw [pow_succ]
  unfold punish
  have p := sub_pos.mpr h
  field_simp
  ring

theorem difference_identity (d l r a M N V W : ℝ) (u : d < 1)
    (h : V=coll d l a M V W) (k : W=punish d l r N V) :
    denom d r a*(V-W)=l*(1-r)*(M-N) := by
  have e : (1-d)*W=l*N*(1-r)+(1-d)*r*V := by
    rw [k,punish]
    have p := sub_pos.mpr u
    field_simp
  unfold coll at h
  unfold denom
  linear_combination (1-r)*h - e

theorem solution_exists (d l r a M N : ℝ) (u : d < 1) (p : 0 < denom d r a) :
    ∃ V W, V=coll d l a M V W ∧ W=punish d l r N V := by
  let g := l*(1-r)*(M-N)/denom d r a
  let V := (l*M-d*a*g)/(1-d)
  have z := sub_pos.mpr u
  have e : (1-d)*V=l*M-d*a*g := by unfold V; field_simp
  have k : denom d r a*g=l*(1-r)*(M-N) := by unfold g; field_simp
  refine ⟨V,V-g,?_,?_⟩
  · unfold coll
    linarith
  · unfold punish
    apply (mul_right_injective₀ z.ne')
    change (1-d)*(V-g)=(1-d)*(l*N*((1-r)/(1-d))+r*V)
    rw [mul_add,← mul_assoc, mul_comm (1-d) (l*N),mul_assoc,mul_div_cancel₀ _ z.ne']
    unfold denom at k
    linear_combination (1-r)*e - k

theorem one_shot (d l x m V W Z : ℝ) (h : 0 < l) :
    l*(x*m+d*V)+(1-l)*d*Z ≥ l*(m+d*W)+(1-l)*d*Z ↔ (1-x)*m ≤ d*(V-W) := by
  rw [ge_iff_le,add_le_add_iff_right,mul_le_mul_iff_right₀ h]
  constructor <;> intro <;> linarith

theorem strict_deviation (d x m V W : ℝ) :
    (∃ e : ℝ, 0 < e ∧ x*m+d*V < m-e+d*W) ↔ d*(V-W)<(1-x)*m := by
  constructor
  · rintro ⟨e,p,h⟩
    linarith
  · intro h
    exact ⟨((1-x)*m-d*(V-W))/2,by linarith,by linarith⟩

theorem incentive (d l r a M N V W G : ℝ) (u : d < 1) (p : 0 < denom d r a)
    (h : V=coll d l a M V W) (k : W=punish d l r N V) :
    G ≤ d*(V-W) ↔ G*denom d r a ≤ d*l*(1-r)*(M-N) := by
  have e := difference_identity d l r a M N V W u h k
  have a1 : G ≤ d*(V-W) ↔ G*denom d r a ≤ d*(V-W)*denom d r a := (mul_le_mul_iff_left₀ p).symm
  rw [a1]
  constructor <;> intro H <;> linarith [congrArg (fun t => d*t) e]

theorem traditional_denominator (d r l : ℝ) :
    denom d r (1-l)=1-l*d-(1-l)*d*r := by unfold denom; ring

theorem onchain_denominator (d r : ℝ) : denom d r 0=1-d := by simp [denom]

theorem punishment_credibility (alt n d Z : ℝ) (h : alt ≤ n) :
    alt+d*Z ≤ n+d*Z := by linarith

theorem transfer_deterrence (profit forfeit : ℝ) (h : profit ≤ forfeit) :
    profit-forfeit ≤ 0 := by linarith

theorem loss_under_partial_monitoring (d V W z : ℝ) :
    d*V-d*((1-z)*V+z*W)=z*d*(V-W) := by ring

end
end Cong

/-! ## Dynamic -/

namespace Cong
noncomputable section
open Real

open Finset Filter Topology

-- X_t is expected current profit under an arbitrary, possibly history-dependent
-- deviation. V_t is the expected prescribed continuation value at reached nodes.
theorem finite_path (X V : ℕ → ℝ) (d : ℝ) (p : 0 < d)
    (step : ∀ n, X n+d*V (n+1) ≤ V n) (T : ℕ) :
    (∑ n ∈ range T, d^n*X n)+d^T*V T ≤ V 0 := by
  induction T with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,pow_succ]
    linarith [mul_le_mul_of_nonneg_left (step n) (pow_pos p n).le]

theorem path_optimal (X V : ℕ → ℝ) (d payoff bound : ℝ) (p : 0 < d) (u : d < 1)
    (step : ∀ n, X n+d*V (n+1) ≤ V n) (k : ∀ n, -bound ≤ V n)
    (h : HasSum (fun n : ℕ => d^n*X n) payoff) : payoff ≤ V 0 := by
  have tail := (tendsto_pow_atTop_nhds_zero_of_lt_one p.le u).mul_const (-bound)
  have H := h.tendsto_sum_nat.add tail
  have r : ∀ T : ℕ, (∑ n ∈ range T,d^n*X n)+d^T*(-bound) ≤ V 0 := by
    intro T
    exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (k T) (pow_pos p T).le))
      (finite_path X V d p step T)
  have z := le_of_tendsto_of_tendsto' H tendsto_const_nhds r
  simpa using z

-- Shares are positive and undercutting wins all buyers. Equal offers
-- use prescribed shares. A higher quote gets zero.
theorem cartel_stage (x r V W d payment : ℝ) (k : (1-x)*r ≤ d*(V-W))
    (p : 0 < r) (u : payment ≤ r) :
    payment+d*W ≤ x*r+d*V ∧ 0+d*W ≤ x*r+d*V := by
  constructor <;> linarith

theorem integrated_incentives {I : Type} [Fintype I] (p x y : I → ℝ)
    (h : ∀ i, 0 ≤ p i) (a : ∀ i, x i ≤ y i) :
    (∑ i, p i*x i) ≤ ∑ i, p i*y i :=
  sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (a i) (h i))

theorem false_alarm_consumer (d l r B : ℝ) (p : 0 < d) (q : d < 1)
    (s : 0 < l) (t : l < 1) (k : r < 1) (h : 0 < B) :
    0 < d*(1-l)*(1-r)*l*B/((1-d)*(1-d+(1-l)*d*(1-r))) := by
  have z := sub_pos.mpr q
  have f := sub_pos.mpr t
  have e := sub_pos.mpr k
  positivity

theorem false_alarm_system (d l r B V W : ℝ) (q : d < 1)
    (v : V=d*(l*V+(1-l)*W))
    (w : W=l*B*((1-r)/(1-d))+r*V) :
    V*((1-d)*(1-d+(1-l)*d*(1-r)))=d*(1-l)*(1-r)*l*B := by
  have e : (1-d)*W=l*B*(1-r)+(1-d)*r*V := by
    rw [w]
    have s := sub_pos.mpr q
    field_simp
  linear_combination (1-d)*v+d*(1-l)*e

theorem endogenous_welfare (d l r M N V W : ℝ) (q : d < 1)
    (v : V=l*M+d*(l*V+(1-l)*W))
    (w : W=l*N*((1-r)/(1-d))+r*V) :
    (1-d)*V*(1-d+(1-l)*d*(1-r))=
    l*(M*(1-d)+d*(1-l)*N*(1-r)) := by
  have e : (1-d)*W=l*N*(1-r)+(1-d)*r*V := by
    rw [w]
    have s := sub_pos.mpr q
    field_simp
  linear_combination (1-d)*v+d*(1-l)*e

theorem welfare_depends_on_T (d l r s M N : ℝ) :
    (M*(1-d)+d*(1-l)*N*(1-r))*(1-d+(1-l)*d*(1-s))-
    (M*(1-d)+d*(1-l)*N*(1-s))*(1-d+(1-l)*d*(1-r))=
    (M-N)*(1-d)*d*(1-l)*(r-s) := by ring

theorem restored_surplus (q r μ c : ℝ) :
    q-(q-c)=c ∧ q-c-μ+c=q-μ ∧
    (q-c-μ)-(r-c-μ)=q-r := by exact ⟨by ring,by ring,by ring⟩

end
end Cong

/-! ## ObservedTypes -/

namespace Cong
noncomputable section
open Real

-- u is own percentile and q=(1+u)/2. Give half the market to the best,
-- spreading the other half equally. All shares are strictly interior.
def margin (u : ℝ) := (1+u)/2-1/4
def avgTwo (u : ℝ) := (1/4+1/2)*u+(1/4)*(1-u)
def avgThree (u : ℝ) := (1/6+1/2)*u^2+(1/6)*(1-u^2)
def loss (d l r a G : ℝ) := d*l*(1-r)*G/(1-d+a*d*(1-r))

theorem budget_rules :
    (3/4:ℝ)+1/4=1 ∧ (2/3:ℝ)+1/6+1/6=1 ∧
    (1/2:ℝ)+1/2=1 ∧ (1/3:ℝ)+1/3+1/3=1 := by norm_num

theorem average_rules (u : ℝ) :
    avgTwo u=1/4+u/2 ∧ avgThree u=1/6+u^2/2 := by
  unfold avgTwo avgThree
  constructor <;> ring

theorem profit_gaps :
    ((5/6:ℝ)-2/3)/2=1/12 ∧ 13/48-(1/12:ℝ)=3/16 ∧
    ((7/8:ℝ)-3/4)/3=1/24 ∧ 3/16-(1/24:ℝ)=7/48 := by norm_num

theorem maximum_two (u : ℝ) :
    (1-avgTwo u)*margin u ≤ 1/4 ∧ (1-avgTwo (1/2))*margin (1/2)=1/4 := by
  unfold avgTwo margin
  exact ⟨by nlinarith [sq_nonneg (u-1/2)],by norm_num⟩

theorem bound_three (u : ℝ) (p : 0 ≤ u) : (1-avgThree u)*margin u ≤ 5/12 := by
  unfold avgThree margin
  by_cases h : u ≤ 1/2
  · nlinarith [sq_nonneg u,show 0 ≤ u^3 by positivity]
  · nlinarith [mul_nonneg (sq_nonneg u) (show 0 ≤ u-1/2 by linarith),sq_nonneg (u-5/6)]

def T2 := loss (3/4) (4/5) ((3/4)^8) (1/5) (3/16)
def B2 := loss (3/4) (4/5) ((3/4)^8) 0 (3/16)
def B3 := loss (4/5) (4/5) ((4/5)^12) 0 (7/48)

theorem interim_passes :
    1/4 < T2 ∧ T2 < B2 ∧ B2 < 41/100 ∧ 5/12 < B3 ∧ B3 < 44/100 := by
  norm_num [T2,B2,B3,loss]

theorem printed_two_pass (u : ℝ) :
    (1-avgTwo u)*margin u < T2 ∧ (1-avgTwo u)*margin u < B2 := by
  have k := maximum_two u
  have h := interim_passes
  constructor <;> linarith [h.1,h.2.1,k.1]

theorem printed_three_pass (u : ℝ) (p : 0 ≤ u) :
    (1-avgThree u)*margin u < B3 := (bound_three u p).trans_lt interim_passes.2.2.2.1

-- When a rival has a higher rank, undercut own full-extraction price by .01.
theorem public_profile_failure (u : ℝ) (p : 3/4 ≤ u) :
    T2 < (1-1/4)*margin u-1/100 ∧ B2 < (1-1/4)*margin u-1/100 ∧
    B3 < (1-1/6)*margin u-1/100 := by
  obtain ⟨_,a,b,_,c⟩ := interim_passes
  unfold margin
  exact ⟨by linarith,by linarith,by linarith⟩

theorem positive_region :
    ((7/8:ℝ)-3/4)*(1-7/8)=1/64 ∧ (0:ℝ)<1/64 := by norm_num

theorem actual_bounds (u : ℝ) (q : u ≤ 1) :
    (1-1/4)*margin u ≤ 9/16 ∧ (1-1/6)*margin u ≤ 5/8 := by
  unfold margin
  constructor <;> linarith

theorem repaired_two_thresholds :
    let H : ℝ := 9/16
    let G : ℝ := 3/16
    H/((4/5)*(G+H))=15/16 ∧ H/(H+4/5*G)=15/19 := by norm_num

theorem repaired_three_threshold :
    let H : ℝ := 5/8
    let G : ℝ := 7/48
    H/(H+4/5*G)=75/89 := by norm_num

end
end Cong

/-! ## RankMoments -/

namespace Cong
noncomputable section
open Real

-- Order-statistic probabilities and marginal densities for independent uniform ranks.
theorem rank_cdfs (u : ℝ) :
    3*u^2*(1-u)+u^3=3*u^2-2*u^3 ∧ 1-(1-u)^3=3*u-3*u^2+u^3 := by
  constructor <;> ring

theorem rank_derivatives (u : ℝ) :
    HasDerivAt (fun x : ℝ => x^3) (3*u^2) u ∧
    HasDerivAt (fun x : ℝ => 3*x^2-2*x^3) (6*u*(1-u)) u ∧
    HasDerivAt (fun x : ℝ => 1-(1-x)^3) (3*(1-u)^2) u := by
  refine ⟨?_,?_,?_⟩
  · convert (hasDerivAt_id' u).pow 3 using 1 <;> first | rfl | norm_num
  · convert ((((hasDerivAt_id' u).pow 2).const_mul 3).sub
      (((hasDerivAt_id' u).pow 3).const_mul 2)) using 1 <;> first | rfl | (norm_num; ring)
  · convert ((((hasDerivAt_id' u).const_sub 1).pow 3).const_sub 1) using 1 <;> first | rfl | norm_num

def linearQ (x : ℝ) := (1+x)/2
def convexQ (x : ℝ) := (1+x+x^2)/4

theorem convex_bounds (x y : ℝ) (p : 0 ≤ x) (h : x < y) (q : y ≤ 1) :
    9/40 < convexQ x ∧ convexQ x < convexQ y ∧ convexQ y ≤ 3/4 := by
  unfold convexQ
  exact ⟨by nlinarith,by nlinarith,by nlinarith⟩

theorem support_checks :
    convexQ 0=1/4 ∧ convexQ 1=3/4 ∧ (1/4:ℝ)*convexQ 1 < convexQ 0 ∧
    linearQ 0=1/2 ∧ linearQ 1=1 ∧ (1/4:ℝ)*linearQ 1 < linearQ 0 := by
  norm_num [convexQ,linearQ]

theorem mean_linear : (∫ x : ℝ in (0:ℝ)..1, linearQ x)=3/4 := by
  unfold linearQ
  ring_nf
  simp (disch :=
    exact Continuous.intervalIntegrable (by fun_prop) _ _) only [intervalIntegral.integral_add,
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_mul_const, integral_id]
  norm_num

theorem two_best : (∫ x : ℝ in (0:ℝ)..1, linearQ x*(2*x))=5/6 := by
  unfold linearQ
  ring_nf
  simp (disch :=
    exact Continuous.intervalIntegrable (by fun_prop) _ _) only [intervalIntegral.integral_add, integral_id,
    integral_pow]
  norm_num

theorem two_worst : (∫ x : ℝ in (0:ℝ)..1, linearQ x*(2*(1-x)))=2/3 := by
  unfold linearQ
  ring_nf
  simp (disch :=
    exact Continuous.intervalIntegrable (by fun_prop) _ _) only [intervalIntegral.integral_sub,
    intervalIntegral.integral_const, smul_eq_mul, integral_pow]
  norm_num

theorem three_best : (∫ x : ℝ in (0:ℝ)..1, linearQ x*(3*x^2))=7/8 := by
  unfold linearQ
  ring_nf
  simp (disch :=
    exact Continuous.intervalIntegrable (by fun_prop) _ _) only [intervalIntegral.integral_add,
    intervalIntegral.integral_mul_const, integral_pow]
  norm_num

theorem three_middle : (∫ x : ℝ in (0:ℝ)..1, linearQ x*(6*x*(1-x)))=3/4 := by
  unfold linearQ
  ring_nf
  simp (disch :=
    exact Continuous.intervalIntegrable (by fun_prop) _ _) only [intervalIntegral.integral_sub,
    intervalIntegral.integral_mul_const, integral_id, integral_pow]
  norm_num

theorem three_worst : (∫ x : ℝ in (0:ℝ)..1, linearQ x*(3*(1-x)^2))=5/8 := by
  unfold linearQ
  ring_nf
  simp (disch :=
    exact Continuous.intervalIntegrable (by fun_prop) _ _) only [intervalIntegral.integral_add,
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_mul_const, integral_id, integral_pow]
  norm_num

theorem mean_convex : (∫ x : ℝ in (0:ℝ)..1, convexQ x)=11/24 := by
  unfold convexQ
  ring_nf
  simp (disch :=
    exact Continuous.intervalIntegrable (by fun_prop) _ _) only [intervalIntegral.integral_add,
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_mul_const, integral_id, integral_pow]
  norm_num

theorem convex_best : (∫ x : ℝ in (0:ℝ)..1, convexQ x*(3*x^2))=47/80 := by
  unfold convexQ
  ring_nf
  simp (disch :=
    exact Continuous.intervalIntegrable (by fun_prop) _ _) only [intervalIntegral.integral_add,
    intervalIntegral.integral_mul_const, integral_pow]
  norm_num

theorem convex_middle : (∫ x : ℝ in (0:ℝ)..1, convexQ x*(6*x*(1-x)))=9/20 := by
  unfold convexQ
  ring_nf
  simp (disch :=
    exact Continuous.intervalIntegrable (by fun_prop) _ _) only [intervalIntegral.integral_add,
    intervalIntegral.integral_mul_const, integral_id, integral_pow]
  norm_num

theorem convex_worst : (∫ x : ℝ in (0:ℝ)..1, convexQ x*(3*(1-x)^2))=27/80 := by
  unfold convexQ
  ring_nf
  simp (disch :=
    exact Continuous.intervalIntegrable (by fun_prop) _ _) only [intervalIntegral.integral_add,
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_mul_const, integral_id, integral_pow]
  norm_num

theorem rent_two : (∫ x : ℝ in (0:ℝ)..1, (1/4+x/2)*(linearQ x-1/4))=13/48 := by
  unfold linearQ
  ring_nf
  simp (disch :=
    exact Continuous.intervalIntegrable (by fun_prop) _ _) only [intervalIntegral.integral_add,
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_mul_const, integral_id, integral_pow]
  norm_num

theorem rent_three : (∫ x : ℝ in (0:ℝ)..1, (1/6+x^2/2)*(linearQ x-1/4))=3/16 := by
  unfold linearQ
  ring_nf
  simp (disch :=
    exact Continuous.intervalIntegrable (by fun_prop) _ _) only [intervalIntegral.integral_add,
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_mul_const, integral_id, integral_pow]
  norm_num

theorem rent_skew : (∫ x : ℝ in (0:ℝ)..1, (1/20+(1-3/20)*(1-x)^2)*(convexQ x-9/40))=(9/80+29/1600)/3 := by
  unfold convexQ
  ring_nf
  simp (disch :=
    exact Continuous.intervalIntegrable (by fun_prop) _ _) only [intervalIntegral.integral_add,
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_mul_const, integral_id, integral_pow]
  norm_num

end
end Cong

/-! ## Cutoffs -/

namespace Cong
noncomputable section
open Real

-- G = M1-M2, H = largest feasible deviation gain, l = arrival probability.
def privateCut (l G H : ℝ) := H/(l*(G+H))
def publicCut (l G H : ℝ) := H/(H+l*G)
def privateSlack (d l G H r : ℝ) := d*l*(1-r)*G-H*(1-l*d-(1-l)*d*r)
def publicSlack (d l G H r : ℝ) := d*l*(1-r)*G-H*(1-d)

theorem private_grim (d l G H : ℝ) (p : 0 < l) (g : 0 < G) (h : 0 < H) :
    0 ≤ privateSlack d l G H 0 ↔ privateCut l G H ≤ d := by
  rw [privateCut,div_le_iff₀ (by positivity)]
  unfold privateSlack
  constructor <;> intro <;> linarith

theorem public_grim (d l G H : ℝ) (p : 0 < l) (g : 0 < G) (h : 0 < H) :
    0 ≤ publicSlack d l G H 0 ↔ publicCut l G H ≤ d := by
  rw [publicCut,div_le_iff₀ (by positivity)]
  unfold publicSlack
  constructor <;> intro <;> linarith

theorem grim_strict (l G H : ℝ) (p : 0 < l) (k : l < 1) (g : 0 < G) (h : 0 < H) :
    0 < publicCut l G H ∧ publicCut l G H < privateCut l G H ∧ publicCut l G H < 1 := by
  unfold publicCut privateCut
  refine ⟨by positivity,div_lt_div_of_pos_left h (by positivity) ?_,?_⟩
  · nlinarith
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith

theorem finite_comparison (d l G H r : ℝ) :
    publicSlack d l G H r-privateSlack d l G H r=H*d*(1-r)*(1-l) := by
  unfold publicSlack privateSlack
  ring

theorem perfect_improves (d l G H r : ℝ) (u : 0 < d) (q : l < 1) (h : 0 < H)
    (s : r < 1) (p : 0 ≤ privateSlack d l G H r) :
    0 < publicSlack d l G H r := by
  have k : 0 < H*d*(1-r)*(1-l) :=
    mul_pos (mul_pos (mul_pos h u) (sub_pos.mpr s)) (sub_pos.mpr q)
  linarith [finite_comparison d l G H r]

theorem length_identity (d l G H r : ℝ) :
    privateSlack d l G H r=(1-r)*privateSlack d l G H 0-r*H*(1-d) ∧
    publicSlack d l G H r=(1-r)*publicSlack d l G H 0-r*H*(1-d) := by
  unfold privateSlack publicSlack
  constructor <;> ring

theorem finite_requires_strict (d H r x : ℝ) (u : d < 1) (p : 0 < r) (q : r < 1)
    (h : 0 < H) (a : 0 ≤ (1-r)*x-r*H*(1-d)) : 0 < x := by
  exact (mul_pos_iff_of_pos_left (sub_pos.mpr q)).mp
    (by linarith [mul_pos (mul_pos p h) (sub_pos.mpr u)])

theorem finite_suffices (d H x : ℝ) (p : 0 < d) (u : d < 1)
    (h : 0 < H) (k : 0 < x) :
    ∃ T : ℕ, 0 < d^T ∧ 0 < (1-d^T)*x-d^T*H*(1-d) := by
  have e : 0 < x+H*(1-d) := add_pos k (mul_pos h (sub_pos.mpr u))
  obtain ⟨T,t⟩ := exists_pow_lt_of_lt_one (div_pos k e) u
  rw [lt_div_iff₀ e] at t
  exact ⟨T,pow_pos p _,by linarith⟩

theorem finite_lower_discount (T : ℕ) (d l G H : ℝ) (p : 0 < d)
    (h : 0 < publicSlack d l G H (d^T)) :
    ∃ b : ℝ, 0 < b ∧ b < d ∧ 0 < publicSlack b l G H (b^T) := by
  have c : Continuous (fun x : ℝ => publicSlack x l G H (x^T)) := by
    unfold publicSlack
    fun_prop
  have o : IsOpen {x : ℝ | 0 < publicSlack x l G H (x^T)} := isOpen_lt continuous_const c
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp o d h
  let r := min (d/2) (ε/2)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have a : r ≤ d/2 := min_le_left _ _
  have b : r ≤ ε/2 := min_le_right _ _
  refine ⟨d-r,by linarith,by linarith,hball ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,abs_lt]
  constructor <;> linarith

theorem finite_counterexample (d : ℝ) (u : d < 1) :
    publicSlack d (1/2) 1 1 d < 0 ∧ privateSlack d (1/2) 1 1 d < 0 := by
  unfold publicSlack privateSlack
  constructor <;> nlinarith [sq_nonneg (d-1)]

theorem no_rent (d l G H r : ℝ) (k : G ≤ 0) (p : 0 < d) (u : d < 1)
    (q : 0 < l) (h : 0 < H) (s : r < 1) : publicSlack d l G H r < 0 := by
  exact sub_neg.mpr ((mul_nonpos_of_nonneg_of_nonpos
    (mul_pos (mul_pos p q) (sub_pos.mpr s)).le k).trans_lt (mul_pos h (sub_pos.mpr u)))

theorem strict_infimum (S : Set ℝ) (d : ℝ) (h : S.Nonempty) (k : sInf S < d) :
    ∃ x ∈ S, x < d := by
  by_contra! n
  exact (not_le_of_gt k) (le_csInf h n)

theorem below_infimum (S : Set ℝ) (d : ℝ) (p : BddBelow S) (h : d < sInf S) :
    ∀ x ∈ S, d < x := fun _ k => h.trans_le (csInf_le p k)

theorem boundary_not_attained (a : ℝ) :
    sInf (Set.Ioi a)=a ∧ a ∉ Set.Ioi a := by simp

theorem lambda_one (d G H r : ℝ) :
    privateSlack d 1 G H r=publicSlack d 1 G H r := by
  simp [privateSlack,publicSlack]

end
end Cong

/-! ## ManySellers -/

namespace Cong
noncomputable section
open Real

open Finset

-- At a high profile, sum all profile constraints. Supremum handles an open support.
theorem deviation_sum {I : Type} [Fintype I] (f : I → ℝ) (m H : ℝ)
    (a : ∑ i, f i=1) (p : ∀ i, (1-f i)*m ≤ H) :
    ((Fintype.card I:ℝ)-1)*m ≤ Fintype.card I*H := by
  have w := sum_le_sum (s := (univ : Finset I)) (fun i _ => p i)
  rw [← sum_mul,sum_sub_distrib,a] at w
  simpa using w

theorem allocation_bound {I : Type} [Fintype I] (f r : I → ℝ) (U : ℝ)
    (z : ∀ i, 0 ≤ f i) (a : ∑ i, f i=1) (p : ∀ i, r i ≤ U) :
    ∑ i, f i*r i ≤ U := by
  calc
    _ ≤ ∑ i, f i*U := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (p i) (z i)
    _ = U := by rw [← sum_mul,a,one_mul]

theorem upper_limit (n U H : ℝ) (p : 1 < n)
    (h : ∀ m < U, (n-1)*m ≤ n*H) : (n-1)*U ≤ n*H := by
  by_contra! k
  have r := sub_pos.mpr p
  let m := (U+n*H/(n-1))/2
  have a : n*H/(n-1) < U := (div_lt_iff₀ r).mpr (by linarith)
  have b := h m (by unfold m; linarith)
  have c : n*H/(n-1) < m := by unfold m; linarith
  rw [div_lt_iff₀ r] at c
  linarith

theorem welfare_rent_bound (n U M N : ℝ) (p : 1 < n) (h : n*M ≤ U)
    (k : 0 ≤ N) : n*(M-N) ≤ U := by nlinarith

theorem profile_bound (n U G H : ℝ) (p : 1 < n) (g : n*G ≤ U)
    (h : (n-1)*U ≤ n*H) : (n-1)*G ≤ H := by
  apply (mul_le_mul_iff_right₀ (show 0 < n by linarith)).mp
  linarith [mul_le_mul_of_nonneg_left g (sub_nonneg.mpr p.le)]

theorem no_traditional (n l G H d : ℝ) (p : 1 < n)
    (q : l ≤ (n-1)/n) (k : 0 < G) (h : (n-1)*G ≤ H) (a : 0 < l) (b : d < 1) :
    d*l*(H+G) < H := by
  have t : 0 < n := by linarith
  have y : 0 < H := lt_of_lt_of_le (mul_pos (sub_pos.mpr p) k) h
  have u := mul_le_mul_of_nonneg_right q (show 0 ≤ H+G by positivity)
  have v : (n-1)/n*(H+G) ≤ H := by rw [div_mul_eq_mul_div,div_le_iff₀ t]; linarith
  linarith [mul_lt_mul_of_pos_right b (show 0 < l*(H+G) by positivity)]

theorem proof_bound_failure :
    let M := (13:ℝ)/48
    let A := (3:ℝ)/4-1/4
    A/2 < M ∧ 1/4+M ≥ A := by norm_num

-- Give mass 1-e to the top quality, and distribute mass e uniformly.
theorem near_best (top second avg cost e : ℝ)
    (k : e*(top-avg) < second-cost) :
    top-second < (1-e)*top+e*avg-cost := by linarith

theorem small_mix (U L : ℝ) (p : 0 < U) (q : 0 < L) :
    ∃ e : ℝ, 0 < e ∧ e < 1 ∧ e*U < L := by
  refine ⟨min (1/2) (L/(2*U)),lt_min (by norm_num) (by positivity),?_,?_⟩
  · exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  · have h := min_le_right (1/2:ℝ) (L/(2*U))
    rw [le_div_iff₀ (by positivity)] at h
    linarith

theorem profitable_public (l G H : ℝ) (p : 0 < l) (q : 0 < G) (k : 0 < H) :
    ∃ d : ℝ, 0 < d ∧ d < 1 ∧ (1-d)*H < d*l*G := by
  have u : 0 < H+l*G := by positivity
  have a : H/(H+l*G) < 1 := by rw [div_lt_iff₀ u]; nlinarith
  obtain ⟨d,t,v⟩ := exists_between a
  rw [div_lt_iff₀ u] at t
  exact ⟨d,pos_of_mul_pos_left (lt_trans k t) u.le,v,by linarith⟩

theorem contact_miss_spectrum (p : ℝ) (h : 0 < p) (q : p ≤ 1) (ε : ℝ) (l : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, 1-ε < 1-(1-p)^n := by
  obtain ⟨N,t⟩ := exists_pow_lt_of_lt_one l (show 1-p < 1 by linarith)
  refine ⟨N,fun n a => ?_⟩
  have s := pow_le_pow_of_le_one (sub_nonneg.mpr q) (show 1-p ≤ 1 by linarith) a
  linarith

theorem zero_contact (n : ℕ) : 1-(1-(0:ℝ))^n=0 := by simp

end
end Cong

/-! ## Exclusion -/

namespace Cong
noncomputable section
open Real

-- Two iid U[.5,1] sellers, cost .25, arrival .4. Any feasible rule yields
-- total production surplus no greater than expected maximum less cost.
theorem efficiency_bound (M : ℝ) (h : 2*M ≤ 5/6-1/4) :
    M ≤ 7/24 ∧ M-1/12 ≤ 5/24 := by constructor <;> linarith

theorem interim_lower_bound (M H : ℝ) (h : 2*M ≤ 5/6-1/4) (p : 1/2 ≤ M+H) :
    5/24 ≤ H ∧ 5/4 ≤ H/((2/5)*(M-1/12+H)) := by
  have t : 0 < 2/5*(M-1/12+H) := by linarith
  rw [le_div_iff₀ t]
  constructor <;> linarith

theorem feasible_interim_value :
    (1/4:ℝ)/(1/4+2/5*(13/48-1/12))=10/13 ∧
    (10/13:ℝ)<4/5 ∧ (4/5:ℝ)<9/11 ∧ (4/5:ℝ)<5/4 ∧ (2/5:ℝ)<(2-1)/2 := by norm_num

theorem public_exclusion (M H r : ℝ) (h : 2*M ≤ 5/6-1/4)
    (p : 3/8 ≤ H) (s : 0 ≤ r) (u : r ≤ 1) :
    (4/5)*(2/5)*(1-r)*(M-1/12) < (1-4/5)*H := by
  have t := mul_le_mul_of_nonneg_left (efficiency_bound M h).2 (sub_nonneg.mpr u)
  linarith

theorem actual_minimum_bound (M H : ℝ) (h : 2*M ≤ 5/6-1/4)
    (p : 3/8 ≤ H) (g : 1/12 < M) :
    9/11 ≤ H/(H+2/5*(M-1/12)) := by
  rw [le_div_iff₀ (by linarith)]
  linarith

theorem printed_window (trad chain : Set ℝ)
    (trad_some : trad.Nonempty) (trad_bound : ∀ x ∈ trad, (5/4:ℝ) ≤ x)
    (chain_floor : BddBelow chain) (attain : (10/13:ℝ) ∈ chain) :
    sInf chain < 4/5 ∧ 4/5 < sInf trad := by
  exact ⟨lt_of_le_of_lt (csInf_le chain_floor attain) (by norm_num),
    lt_of_lt_of_le (by norm_num : (4/5:ℝ)<5/4) (le_csInf trad_some trad_bound)⟩

theorem still_possible :
    let d : ℝ := 9/10
    let l : ℝ := 2/5
    let G : ℝ := 3/16
    let H : ℝ := 9/16
    (1-d)*H < d*l*G ∧ d*l*(G+H) < H := by norm_num

theorem interim_gain_identity (m s : ℝ) :
    (1-s)*m+s*m=m := by ring

theorem all_profile_bound (M H A : ℝ) (h : A ≤ M+H) (l : M ≤ A/2) :
    A/2 ≤ H := by linarith

theorem anonymous_failure (x y s : ℝ) (p : y < x) (h : 1/2 < s) :
    (x+y)/2 < s*x+(1-s)*y := by nlinarith

theorem max_second_identity (x y z : ℝ) (h : x ≤ y) (k : y ≤ z) :
    max (x-max y z) 0 + max (y-max x z) 0 + max (z-max x y) 0=z-y := by
  rw [max_eq_right k,max_eq_right (h.trans k),max_eq_right h,
    max_eq_right (sub_nonpos.mpr (h.trans k)),max_eq_right (sub_nonpos.mpr k),
    max_eq_left (sub_nonneg.mpr k)]
  ring

end
end Cong

/-! ## Endpoint -/

namespace Cong
noncomputable section
open Real

open MeasureTheory

-- The n=2 endpoint problem for the corrected IC and strictly interior allocations.
-- x and y are ordered margins, s is the share of the lower quality.
def ruleShift (x y s : ℝ) := if x < y ∧ y < 3/8 then s/2 else s
def produced (x y s : ℝ) := s*x+(1-s)*y

theorem two_high_bound (s H : ℝ) (h : (1-s)*(3/4) ≤ H) (k : s*(3/4) ≤ H) :
    3/8 ≤ H := by linarith

theorem strict_interior (x y s : ℝ) (l : 0 < s) (u : s < 1) :
    0 < ruleShift x y s ∧ ruleShift x y s < 1 := by
  unfold ruleShift
  split <;> constructor <;> linarith

theorem preserved (x y s H : ℝ)
    (hz : 0 < x) (h : 3/8 ≤ H)
    (v : (1-s)*x ≤ H) (w : s*y ≤ H) :
    (1-ruleShift x y s)*x ≤ H ∧ ruleShift x y s*y ≤ H := by
  unfold ruleShift
  split
  · rename_i a
    obtain ⟨b,c⟩ := a
    constructor <;> nlinarith
  · exact ⟨v,w⟩

theorem improve (x y s : ℝ) (p : 0 < s) :
    produced x y s ≤ produced x y (ruleShift x y s) ∧
    (x < y → y < 3/8 → produced x y s < produced x y (ruleShift x y s)) := by
  unfold produced ruleShift
  split
  · rename_i a
    have h := mul_pos p (sub_pos.mpr a.1)
    exact ⟨by linarith,by intros; linarith⟩
  · rename_i a
    exact ⟨le_rfl,fun l r => False.elim (a ⟨l,r⟩)⟩

theorem positive_lower_square :
    (1/8:ℝ)^2=1/64 ∧ (0:ℝ)<1/64 ∧ ((3/8:ℝ)-1/4)/(3/4-1/4)=1/4 := by norm_num

theorem expected_improvement {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X Y : Ω → ℝ) (x : Integrable X P) (y : Integrable Y P)
    (h : ∀ z, X z ≤ Y z) (S : Set Ω) (s : 0 < P S)
    (l : ∀ z ∈ S, X z < Y z) : (∫ z, X z ∂P) < ∫ z, Y z ∂P := by
  have m : S ⊆ Function.support (fun z => Y z-X z) := by
    intro z k
    exact (sub_pos.mpr (l z k)).ne'
  have p := (integral_pos_iff_support_of_nonneg
    (f := fun z => Y z-X z) (fun z => sub_nonneg.mpr (h z)) (y.sub x)).mpr
      (s.trans_le (measure_mono m))
  rw [integral_sub y x,sub_pos] at p
  exact p

theorem cut_improvement (l H K G D : ℝ) (p : 0 < l) (h : 0 < K) (k : K ≤ H)
    (g : 0 < G) (d : G < D) : K/(K+l*D) < H/(H+l*G) := by
  have u := h.trans_le k
  have f := g.trans d
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_lt_mul_of_pos_left ((mul_le_mul_of_nonneg_right k g.le).trans_lt (mul_lt_mul_of_pos_left d u)) p]

theorem impossible_boundary (S : Set ℝ) (b : BddBelow S)
    (e : ∀ x ∈ S, ∃ y ∈ S, y < x) : ¬∃ x ∈ S, x ≤ sInf S := by
  rintro ⟨x,k,u⟩
  obtain ⟨y,p,r⟩ := e x k
  exact (not_lt_of_ge (u.trans (csInf_le b p))) r

theorem uniform_positive_floor (l G H : ℝ) (p : 0 < l) (g : 0 < G)
    (k : G ≤ 3/8) (h : 3/8 ≤ H) : 1/(1+l) ≤ H/(H+l*G) := by
  have z : 0 < H := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

end
end Cong

/-! ## Universal -/

namespace Cong
noncomputable section
open Real

-- Quantile Q(u)=(1+u+u²)/4, μ=9/40. The bottom seller gets 1-2e.
def welfareLow (e : ℝ) := (1-2*e)*(27/80)+e*(9/20+47/80)-9/40
def excessRent (e : ℝ) := (welfareLow e-(47/80-9/20))/3
def intermLoss (e x : ℝ) :=
    (1-(e+(1-3*e)*(1-x)^2))*((1+x+x^2)/4-9/40)

theorem feasible_low (e : ℝ) (l : 0 < e) (h : e < 1/3) :
    0 < 1-2*e ∧ 1-2*e < 1 ∧ 1-2*e+e+e=1 ∧ e < 1-2*e := by
  exact ⟨by linarith,by linarith,by ring,by linarith⟩

theorem rent_low (e : ℝ) :
    welfareLow e=9/80+29/80*e ∧ excessRent e=(29*e-2)/240 := by
  unfold excessRent welfareLow
  constructor <;> ring

theorem bad_allocation :
    welfareLow (1/20)=209/1600 ∧ (47/80:ℝ)-9/20=11/80 ∧
    excessRent (1/20)= -11/4800 ∧ intermLoss (1/20) 1=399/800 := by
  norm_num [excessRent,welfareLow,intermLoss]

theorem interim_maximum (x e : ℝ) (l : 0 ≤ x) (u : x ≤ 1) (h : e < 1/3) :
    intermLoss e x ≤ intermLoss e 1 := by
  have z : 0 ≤ (1+x+x^2)/4-9/40 := by nlinarith
  have m : (1+x+x^2)/4-9/40 ≤ 21/40 := by nlinarith
  have a := mul_le_mul_of_nonneg_left m (show 0 ≤ 1-e by linarith)
  have b := mul_nonneg (mul_nonneg (show 0 ≤ 1-3*e by linarith) (sq_nonneg (1-x))) z
  unfold intermLoss
  linarith

theorem no_support (d l r : ℝ) (p : 0 < d) (u : d < 1) (k : 0 < l) (s : r < 1) :
    d*l*(1-r)*excessRent (1/20) < (1-d)*intermLoss (1/20) 1 := by
  obtain ⟨_,_,a,b⟩ := bad_allocation
  rw [a,b]
  exact lt_trans (mul_neg_of_pos_of_neg (mul_pos (mul_pos p k) (sub_pos.mpr s)) (by norm_num))
    (mul_pos (sub_pos.mpr u) (by norm_num))

theorem bad_threshold (l : ℝ) (p : 0 < l) (u : l ≤ 1) :
    let H := intermLoss (1/20) 1
    1 < H/(H+l*excessRent (1/20)) := by
  obtain ⟨_,_,a,b⟩ := bad_allocation
  dsimp only
  rw [a,b,lt_div_iff₀ (by linarith)]
  linarith

-- Even restricting to positive excess rents leaves no common cutoff.
theorem approach_one (d l : ℝ) (p : 0 < d) (u : d < 1) (k : 0 < l) (s : l ≤ 1) :
    ∃ e : ℝ, 0 < e ∧ e < 1/3 ∧ 0 < excessRent e ∧
      d < intermLoss e 1/(intermLoss e 1+l*excessRent e) ∧
      intermLoss e 1/(intermLoss e 1+l*excessRent e) < 1 := by
  let e := (2+(1-d))/29
  have lo : 0 < e := by unfold e; linarith
  have hi : e < 1/3 := by unfold e; linarith
  have rent : excessRent e=(1-d)/240 := by rw [(rent_low e).2]; unfold e; ring
  have h : 1/3 < intermLoss e 1 := by unfold intermLoss; linarith
  have r : 0 < excessRent e := by rw [rent]; linarith
  have m : 0 < intermLoss e 1+l*excessRent e := by linarith [mul_pos k r]
  refine ⟨e,lo,hi,r,(lt_div_iff₀ m).mpr ?_,(div_lt_iff₀ m).mpr (by linarith [mul_pos k r])⟩
  have small := mul_le_mul_of_nonneg_right
    (show d*l ≤ 1 by nlinarith) r.le
  linarith [mul_lt_mul_of_pos_left h (sub_pos.mpr u)]

theorem bounded_threshold (l H G U g : ℝ) (k : 0 < l) (p : 0 < H)
    (h : H ≤ U) (r : 0 < g) (b : g ≤ G) :
    H/(H+l*G) ≤ U/(U+l*g) ∧ U/(U+l*g) < 1 := by
  have v := p.trans_le h
  have z := r.trans_le b
  rw [div_le_div_iff₀ (by positivity) (by positivity),div_lt_iff₀ (by positivity)]
  constructor
  · linarith [mul_le_mul_of_nonneg_left (mul_le_mul h b r.le v.le) k.le]
  · linarith [mul_pos k r]

theorem strict_sup (S : Set ℝ) (h : S.Nonempty) (U : ℝ) (l : U < 1)
    (p : ∀ x ∈ S, x ≤ U) : sSup S < 1 := (csSup_le h p).trans_lt l

theorem lower_welfare_interior :
    0 < excessRent (1/10) ∧ welfareLow (1/10) < 11/24-9/40 := by
  norm_num [excessRent,welfareLow]

theorem interior_loss (m h S e : ℝ) (l : m < h) (p : 0 < e) (q : m ≤ S) :
    m < (1-2*e)*m+e*(S+h) := by
  linarith [mul_pos p (show 0 < S+h-2*m by linarith)]

end
end Cong

/-! ## Joint -/

namespace Cong
noncomputable section
open Real

-- A second economy separates uniform enforceability from joint replication.
-- Q(x) = (1+x^5)/2. Seller profits are the top spacing.
theorem power_quantile (x y : ℝ) (p : 0 ≤ x) (k : x < y) (h : y ≤ 1) :
    1/2 ≤ (1+x^5)/2 ∧ (1+x^5)/2 < (1+y^5)/2 ∧ (1+y^5)/2 ≤ 1 := by
  have a := pow_lt_pow_left₀ k p (by norm_num : (5:ℕ) ≠ 0)
  have b := pow_le_one₀ (p.trans k.le) h (n := 5)
  exact ⟨by linarith [pow_nonneg p 5],by linarith,by linarith⟩

theorem power_best_two :
    (∫ x : ℝ in (0:ℝ)..1, (1+x^5)/2*(2*x))=9/14 := by
  ring_nf
  simp (disch := exact Continuous.intervalIntegrable (by fun_prop) _ _) only
    [intervalIntegral.integral_add,integral_id,integral_pow]
  norm_num

theorem power_min_two :
    (∫ x : ℝ in (0:ℝ)..1, (1+x^5)/2*(2*(1-x)))=11/21 := by
  ring_nf
  simp (disch := exact Continuous.intervalIntegrable (by fun_prop) _ _) only
    [intervalIntegral.integral_add,intervalIntegral.integral_sub,integral_pow]
  have e : (∫ x : ℝ in (0:ℝ)..1,1-x)=(1:ℝ)/2 := by
    rw [intervalIntegral.integral_sub (f := fun _ : ℝ => (1:ℝ)) (g := fun x => x)
      (continuous_const.intervalIntegrable _ _) (continuous_id.intervalIntegrable _ _),
      intervalIntegral.integral_const,integral_id,smul_eq_mul]
    norm_num
  rw [e]
  norm_num

theorem power_best_three :
    (∫ x : ℝ in (0:ℝ)..1, (1+x^5)/2*(3*x^2))=11/16 := by
  ring_nf
  simp (disch := exact Continuous.intervalIntegrable (by fun_prop) _ _) only
    [intervalIntegral.integral_add,intervalIntegral.integral_mul_const,integral_pow]
  norm_num

theorem power_middle_three :
    (∫ x : ℝ in (0:ℝ)..1, (1+x^5)/2*(6*x*(1-x)))=31/56 := by
  ring_nf
  simp (disch := exact Continuous.intervalIntegrable (by fun_prop) _ _) only
    [intervalIntegral.integral_add,intervalIntegral.integral_sub,intervalIntegral.integral_mul_const,integral_pow]
  norm_num

theorem spacings :
    (9/14-11/21:ℝ)=5/42 ∧ (11/16-31/56:ℝ)=15/112 ∧
    (5/42:ℝ)<15/112 ∧ (1/4-15/112:ℝ)/3=13/336 := by norm_num

theorem power_uniform (W H : ℝ) (l : 1/4 ≤ W) (p : 0 ≤ H) (k : H ≤ 3/4) :
    H/(H+4/5*((W-15/112)/3)) ≤ (3/4)/(3/4+4/5*(13/336)) ∧
    (3/4:ℝ)/(3/4+4/5*(13/336)) < 99/100 := by
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  constructor <;> linarith

theorem joint_target_blocked (W C d l H : ℝ)
    (w : W=9/14-1/4) (c : C=11/21-1/4)
    (p : 0 < d) (u : d < 1) (k : 0 < l) (s : 0 ≤ H) :
    d*l*((W-C-15/112)/3) < (1-d)*H := by
  have neg : (W-C-15/112)/3 < 0 := by linarith
  exact lt_of_lt_of_le (mul_neg_of_pos_of_neg (mul_pos p k) neg)
    (mul_nonneg (sub_nonneg.mpr u.le) s)

theorem joint_competitive_difference :
    (9/14:ℝ)-1/4 < 11/16-1/4 ∧ (11/21:ℝ)-1/4 < 31/56-1/4 := by norm_num

theorem both_lower (W C : ℝ) (h : W=33/80) (k : C=0) :
    W < 5/6-1/4 ∧ C < 2/3-1/4 := by constructor <;> linarith

end
end Cong

/-! ## Recovery -/

namespace Cong
noncomputable section
open Real

-- Costs and qualities in the linear example. The lowest gets 4/5, others 1/10.
theorem low_welfare :
    let W : ℝ := 4/5*(5/8)+1/10*(3/4+7/8)-1/4
    W=33/80 ∧ W < 2/3-1/4 ∧ W/3-1/24=23/240 := by norm_num

theorem implement_low :
    let H : ℝ := (1-1/10)*(1-1/4)
    let G : ℝ := 23/240
    let d : ℝ := 19/20
    let l : ℝ := 4/5
    (1-d)*H < d*l*G ∧ 0 < 2/3-(1/4:ℝ) := by norm_num

theorem welfare_band :
    (33/80:ℝ) < 2/3-1/4 ∧ (2/3:ℝ)-1/4 < 5/6-1/4 ∧
    (5/6:ℝ)-1/4 < 7/8-1/4 ∧ (2/3:ℝ)-1/4 < 3/4-1/4 := by norm_num

-- A payment concession c shared by all sellers produces buyer surplus c
-- on any quality profile. A seller with margin r (pre-concession) cannot
-- increase its profit by more than its remaining share times r-c.
theorem common_concession (x r c v : ℝ) (h : c ≤ r) (p : x ≤ 1)
    (k : v ≤ r-c) :
    v-x*(r-c) ≤ (1-x)*(r-c) ∧ 0 ≤ (1-x)*(r-c) :=
  ⟨by linarith,mul_nonneg (sub_nonneg.mpr p) (sub_nonneg.mpr h)⟩

theorem conditional_replication (d l U W C gap : ℝ) (p : 0 < l)
    (q : 0 < U) (h : 0 < W-C-gap)
    (k : U/(U+l*((W-C-gap)/3)) < d) :
    (1-d)*U < d*l*((W-C)/3-gap/3) ∧
    C+3*((W-C)/3)=W := by
  rw [div_lt_iff₀ (by positivity)] at k
  exact ⟨by linarith,by ring⟩

theorem range_interpolation (lo hi target : ℝ) (a : lo < target) (b : target < hi) :
    ∃ u : ℝ, 0 < u ∧ u < 1 ∧ (1-u)*lo+u*hi=target := by
  have p := sub_pos.mpr (a.trans b)
  refine ⟨(target-lo)/(hi-lo),div_pos (sub_pos.mpr a) p,?_,?_⟩
  · rw [div_lt_iff₀ p]; linarith
  · field_simp
    ring

theorem price_compensation (μ c q : ℝ) (h : c ≤ q-μ) :
    μ ≤ q-c ∧ q-(q-c)=c := ⟨by linarith,by ring⟩

theorem gap_denominator (A N M H : ℝ) (h : N < A) (p : A ≤ M+H) :
    0 < M-N+H ∧ 0 < A-N := by constructor <;> linarith

theorem comparison_of_infima (d l G H : ℝ) (p : 0 < l) (u : l < 1)
    (k : 0 < G) (z : 0 < H)
    (a : H/(l*(G+H)) ≤ d) :
    H/(H+l*G) < d := by
  apply lt_of_lt_of_le _ a
  exact div_lt_div_of_pos_left z (by positivity) (by nlinarith)

end
end Cong

/-! ## Pooling -/

namespace Cong
noncomputable section
open Real

-- Under pure non-contingent price offers, the type cancels.
theorem perceived_utility (belief payment outside : ℝ) :
    outside ≤ belief-payment ↔ payment ≤ belief-outside := by constructor <;> intro <;> linarith

theorem traditional_IC (p win : ℝ → ℝ) (μ q r : ℝ)
    (h : ∀ x y, win y*(p y-μ) ≤ win x*(p x-μ)) :
    win q*(p q-μ)=win r*(p r-μ) := le_antisymm (h r q) (h q r)

theorem tie_warning : (1/2:ℝ)*(3/4-1/4)=1*(1/2-1/4) ∧ (3/4:ℝ) ≠ 1/2 := by norm_num

theorem pool_cost (p mean μ : ℝ) (h : μ < mean) :
    (mean-μ < mean-p → p-μ ≤ 0) ∧ 0 < mean-μ := by
  exact ⟨by intro; linarith,by linarith⟩

theorem undercut_equal (p μ : ℝ) (h : μ < p) :
    ∃ v, μ < v ∧ v < p ∧ (p-μ)/2 < v-μ :=
  ⟨(3*p+μ)/4,by linarith,by linarith,by linarith⟩

-- Taking the lower endpoint as an off-path belief is admissible under weak
-- Bayesian discipline. The two incumbents split buyers at the pooled price.
def poolReturn (v : ℝ) := (v-1/4)/2
def goodDeviation (price win : ℝ) :=
  0 ≤ win ∧ (0 < win → (1/2:ℝ)-price ≥ 3/4-3/8)

theorem above_cost_pool (price win : ℝ) (k : goodDeviation price win) :
    win*(price-1/4) ≤ poolReturn (3/8) := by
  obtain ⟨a,b⟩ := k
  unfold poolReturn
  rcases a.eq_or_lt with e|p
  · rw [← e]; norm_num
  · have l := b p
    nlinarith

theorem onpath_pool :
    (1/4:ℝ)<3/8 ∧ poolReturn (3/8)=1/16 ∧
    (3/4:ℝ)-3/8=3/8 ∧ (3/8:ℝ)+2*poolReturn (3/8)=3/4-1/4 ∧
    (1/4:ℝ)*1 < 1/2 := by norm_num [poolReturn]

theorem entrant_pool_deterrence (prior q p : ℝ) (s : 0 ≤ prior) (k : prior ≤ 1/4)
    (h : q ≤ 1) (u : 0 ≤ p) : prior*q-p < 3/4-3/8 := by nlinarith

theorem pooling_protection (mean a μ P p : ℝ)
    (h : P ≤ μ+mean-a) (v : mean-P ≤ a-p) : p ≤ μ := by linarith

theorem random_surplus (m μ : ℝ) :
    1/2*(m-μ)+1/2*(m-μ)=m-μ := by ring

theorem welfare_pooling (m μ p : ℝ) :
    (m-p)+2*((p-μ)/2)=m-μ := by ring

theorem buyer_opt_out (m μ : ℝ) (h : m < μ) : m-μ < 0 := by linarith

theorem binding_equilibrium (top next μ : ℝ) (p : next < top) :
    next-μ=top-(μ+top-next) ∧ 0 < top-next := ⟨by ring,sub_pos.mpr p⟩

theorem regulatory_limit (top next μ : ℝ) (h : μ < next) :
    (top-μ)-(top-next)=next-μ ∧ 0 < (top-μ)-(top-next) := ⟨by ring,by linarith⟩

theorem zero_contingency (payment z : ℝ) :
    payment*0+z=z := by ring

end
end Cong

/-! ## Auction -/

namespace Cong
noncomputable section
open Real

open Set
open intervalIntegral

-- W(q) = F(q)^(N-1). Bid is buyer utility, p = 1-bid.
def rent (W : ℝ → ℝ) (a q : ℝ) := ∫ x in a..q, W x
def cashBid (W : ℝ → ℝ) (a μ q : ℝ) := q-μ-rent W a q/W q

theorem rank_power (F : ℝ → ℝ) (a b : ℝ) (s : StrictMonoOn F (Icc a b))
    (z : F a=0) (h : a ≤ b) (n : ℕ) (p : n ≠ 0) :
    StrictMonoOn (fun x => F x^n) (Icc a b) := by
  intro x hx y hy k
  have u := s.monotoneOn (left_mem_Icc.mpr h) hx hx.1
  exact pow_lt_pow_left₀ (s hx hy k) (by linarith) p

theorem bracket_rent (W : ℝ → ℝ) (a b x y : ℝ)
    (c : Continuous W) (s : StrictMonoOn W (Icc a b))
    (l : a ≤ x) (h : x < y) (u : y ≤ b) :
    (y-x)*W x < rent W a y-rent W a x ∧
    rent W a y-rent W a x < (y-x)*W y := by
  have hx : x ∈ Icc a b := ⟨l,by linarith⟩
  have hy : y ∈ Icc a b := ⟨by linarith,u⟩
  have e : rent W a x+(∫ t in x..y,W t)=rent W a y :=
    integral_add_adjacent_intervals (c.intervalIntegrable _ _) (c.intervalIntegrable _ _)
  have g := integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f := fun _ => W x) (g := W) h continuousOn_const c.continuousOn
    (fun t ht => (s hx ⟨l.trans ht.1.le,ht.2.trans u⟩ ht.1).le)
    ⟨y,⟨h.le,le_rfl⟩,s hx hy h⟩
  have j := integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f := W) (g := fun _ => W y) h c.continuousOn continuousOn_const
    (fun t ht => s.monotoneOn ⟨l.trans ht.1.le,ht.2.trans u⟩ hy ht.2)
    ⟨x,⟨le_rfl,h.le⟩,s hx hy h⟩
  rw [integral_const,smul_eq_mul] at g j
  constructor <;> linarith

theorem positive_rent (W : ℝ → ℝ) (a b q : ℝ) (z : W a=0)
    (c : Continuous W) (s : StrictMonoOn W (Icc a b)) (l : a < q) (h : q ≤ b) :
    0 < rent W a q ∧ rent W a q < (q-a)*W q := by
  have k := bracket_rent W a b a q c s le_rfl l h
  have e : rent W a a=0 := by simp [rent]
  rw [e,z,mul_zero,sub_zero] at k
  exact k

theorem bottom_extension (W : ℝ → ℝ) (a μ : ℝ) : cashBid W a μ a=a-μ := by
  simp [cashBid,rent]

theorem own_value (W : ℝ → ℝ) (a b q μ : ℝ) (z : W a=0)
    (s : StrictMonoOn W (Icc a b)) (l : a ≤ q) (h : q ≤ b) :
    (q-μ-cashBid W a μ q)*W q=rent W a q := by
  rcases l.eq_or_lt with rfl|k
  · simp [cashBid,rent]
  have t := s (left_mem_Icc.mpr (k.le.trans h)) ⟨k.le,h⟩ k
  rw [z] at t
  rw [cashBid,sub_sub_cancel,div_mul_cancel₀ _ t.ne']

theorem cash_incentive (W : ℝ → ℝ) (a b q t μ : ℝ) (z : W a=0)
    (c : Continuous W) (s : StrictMonoOn W (Icc a b))
    (hq : q ∈ Icc a b) (ht : t ∈ Icc a b) (n : q ≠ t) :
    (q-μ-cashBid W a μ t)*W t < rent W a q := by
  have e := own_value W a b t μ z s ht.1 ht.2
  rcases lt_or_gt_of_ne n with k|k
  · linarith [(bracket_rent W a b q t c s hq.1 k ht.2).2]
  · linarith [(bracket_rent W a b t q c s ht.1 k hq.2).1]

theorem increasing_bid (W : ℝ → ℝ) (a b μ : ℝ) (z : W a=0)
    (c : Continuous W) (s : StrictMonoOn W (Icc a b)) :
    StrictMonoOn (cashBid W a μ) (Icc a b) := by
  intro x hx y hy k
  have u := s.monotoneOn (left_mem_Icc.mpr (hx.1.trans hx.2)) hx hx.1
  have v := s hx hy k
  have w : 0 < W y := by linarith
  have j : 0 ≤ x-μ-cashBid W a μ x := by
    rcases hx.1.eq_or_lt with t | t
    · rw [← t,bottom_extension]; linarith
    · have l := s (left_mem_Icc.mpr (t.le.trans hx.2)) hx t
      rw [z] at l
      rw [cashBid,sub_sub_cancel]
      exact (div_pos (positive_rent W a b x z c s t hx.2).1 l).le
  have e := cash_incentive W a b x y μ z c s hx hy k.ne
  rw [← own_value W a b x μ z s hx.1 hx.2] at e
  apply (mul_lt_mul_iff_left₀ w).mp
  linarith [mul_le_mul_of_nonneg_left v.le j]

theorem eq_eleven (F : ℝ → ℝ) (a μ q : ℝ) :
    1-cashBid (fun x => F x^2) a μ q=
      1-q+μ+(∫ x in a..q, (F x/F q)^2) := by
  simp only [div_pow,intervalIntegral.integral_div,cashBid,rent]
  ring

theorem below_support (q μ bid : ℝ) : (q-μ-bid)*0=0 := mul_zero _

theorem above_support (W : ℝ → ℝ) (a b q μ bid : ℝ) (h : W b=1)
    (l : cashBid W a μ b ≤ bid)
    (k : (q-μ-cashBid W a μ b)*W b ≤ rent W a q) :
    q-μ-bid ≤ rent W a q := by rw [h] at k; linarith

theorem rent_continuous (W : ℝ → ℝ) (a : ℝ) (c : Continuous W) :
    Continuous (rent W a) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (integral_hasDerivAt_right (c.intervalIntegrable a x)
    c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt).continuousAt

-- Any cash offer strictly between the endpoint bids can be submitted by a type.
theorem bid_coverage (W : ℝ → ℝ) (a b μ v : ℝ) (z : W a=0)
    (c : Continuous W) (s : StrictMonoOn W (Icc a b)) (h : a < b)
    (l : a-μ < v) (u : v ≤ cashBid W a μ b) :
    ∃ t ∈ Icc a b, cashBid W a μ t=v := by
  obtain ⟨x,p,q⟩ := exists_between (lt_min h (show a < v+μ by linarith))
  obtain ⟨xb,xv⟩ := lt_min_iff.mp q
  have nz : ∀ t ∈ Icc x b, W t ≠ 0 := by
    intro t r
    have y := s (left_mem_Icc.mpr h.le) ⟨p.le.trans r.1,r.2⟩ (p.trans_le r.1)
    rw [z] at y
    exact y.ne'
  have k : ContinuousOn (cashBid W a μ) (Icc x b) :=
    (continuousOn_id.sub continuousOn_const).sub
      ((rent_continuous W a c).continuousOn.div c.continuousOn nz)
  have e : cashBid W a μ x ≤ v := by
    have w := s (left_mem_Icc.mpr h.le) ⟨p.le,xb.le⟩ p
    rw [z] at w
    unfold cashBid
    linarith [div_pos (positive_rent W a b x z c s p xb.le).1 w]
  obtain ⟨t,ht,r⟩ := intermediate_value_Icc xb.le k (show v ∈ Icc _ _ from ⟨e,u⟩)
  exact ⟨t,⟨p.le.trans ht.1,ht.2⟩,r⟩

-- A is the probability of winning when promising cash utility v. Atomless
-- rivals imply the three pieces of this allocation map.
theorem all_cash_offers (W A : ℝ → ℝ) (a b μ q v : ℝ) (z : W a=0) (top : W b=1)
    (c : Continuous W) (s : StrictMonoOn W (Icc a b)) (h : a < b)
    (k : q ∈ Icc a b) (lo : ∀ r ≤ a-μ, A r=0)
    (hi : ∀ r > cashBid W a μ b, A r=1)
    (on : ∀ t ∈ Icc a b, A (cashBid W a μ t)=W t) :
    (q-μ-v)*A v ≤ rent W a q := by
  have maxpay : ∀ t ∈ Icc a b, (q-μ-cashBid W a μ t)*W t ≤ rent W a q := by
    intro t ht
    by_cases e : q=t
    · subst t
      exact (own_value W a b q μ z s k.1 k.2).le
    · exact (cash_incentive W a b q t μ z c s k ht e).le
  rcases le_or_gt v (a-μ) with l|l
  · have e := maxpay a (left_mem_Icc.mpr h.le)
    rw [lo v l,mul_zero]
    simpa [z] using e
  rcases le_or_gt v (cashBid W a μ b) with u|u
  · obtain ⟨t,ht,r⟩ := bid_coverage W a b μ v z c s h l u
    rw [← r,on t ht]
    exact maxpay t ht
  · rw [hi v u,mul_one]
    exact above_support W a b q μ v top u.le (maxpay b (right_mem_Icc.mpr h.le))

theorem revenue_envelope (W : ℝ → ℝ) (a b μ : ℝ) (z : W a=0)
    (c : Continuous W) (s : StrictMonoOn W (Icc a b)) :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, rent W a x+(y-x)*W x ≤ rent W a y := by
  intro x hx y hy
  by_cases e : y=x
  · rw [e]; simp
  · linarith [own_value W a b x μ z s hx.1 hx.2,cash_incentive W a b y x μ z c s hy hx e]

end
end Cong

/-! ## Beliefs -/

namespace Cong
noncomputable section
open Real

open MeasureTheory Filter
variable {Ω : Type*} [MeasurableSpace Ω]

-- U is realized buyer value conditional on the true type. B is the value
-- assigned after observing the bid. W is the bidder's probability of trade.
theorem posterior_exact (P : Measure Ω) (U B W : Ω → ℝ)
    (h : Integrable (fun i => (B i-U i)*W i) P)
    (cal : (∫ i, (B i-U i)*W i ∂P)=0)
    (flat : ∀ᵐ i ∂P, 0 ≤ (B i-U i)*W i) :
    ∀ᵐ i ∂P, W i ≠ 0 → U i=B i := by
  have k := (integral_eq_zero_iff_of_nonneg_ae flat h).mp cal
  filter_upwards [k] with i p
  intro s
  change (B i-U i)*W i=0 at p
  exact (sub_eq_zero.mp ((mul_eq_zero.mp p).resolve_right s)).symm

theorem posterior_slack (q cost U B W : ℝ)
    (p : (q-cost-B)*W ≤ (q-cost-U)*W) : 0 ≤ (B-U)*W := by linarith

theorem cash_order (q t μ b c w v : ℝ) (l : q < t) (p : 0 < w)
    (k : c < b → v ≤ w)
    (s : (q-μ-c)*v ≤ (q-μ-b)*w)
    (r : (t-μ-b)*w ≤ (t-μ-c)*v) : b ≤ c := by
  by_contra! u
  have a : w ≤ v := by
    apply (mul_le_mul_iff_right₀ (sub_pos.mpr l)).mp
    linarith
  have e := le_antisymm a (k u)
  rw [← e] at s
  nlinarith

theorem no_positive_tie (v B w w' : ℝ) (a : B < v) (r : w < w') (s : 0 < w')
    (ic : ∀ e : ℝ, 0 < e → (v-B-e)*w' ≤ (v-B)*w) : False := by
  have k := mul_pos (sub_pos.mpr a) (sub_pos.mpr r)
  have h := ic _ (div_pos k (show 0 < 2*w' by positivity))
  field_simp at h
  nlinarith

theorem equal_rank (P : Measure Ω) (q B : Ω → ℝ) (i : Ω)
    (lo : ∀ᵐ j ∂P, q j < q i → B j ≤ B i)
    (hi : ∀ᵐ j ∂P, q i < q j → B i ≤ B j)
    (hq : ∀ᵐ j ∂P, q j ≠ q i) (hb : ∀ᵐ j ∂P, B j ≠ B i) :
    P.real {j | B j ≤ B i}=P.real {j | q j ≤ q i} := by
  apply measureReal_congr
  filter_upwards [lo,hi,hq,hb] with j a b c d
  apply propext
  change B j ≤ B i ↔ q j ≤ q i
  constructor
  · intro t
    by_contra! h
    exact d (le_antisymm t (b h))
  · exact fun e => a (lt_of_le_of_ne e c)

theorem two_rival_win (F : ℝ) : F*F=F^2 := by ring

theorem tie_lottery (x z : ℝ) (p : 0 ≤ x) (a : 0 < z) :
    0 < x^2+2*x*z/2+z^2/3 ∧
    x^2+2*x*z/2+z^2/3 < (x+z)^2 := by
  constructor <;> nlinarith [mul_nonneg p a.le]

theorem zero_rent_type (q μ b w : ℝ) (p : 0 < w)
    (k : (q-μ-b)*w=0) : q=μ+b := by
  have f := (mul_eq_zero.mp k).resolve_right p.ne'
  linarith

theorem negative_bid (q μ b : ℝ) (p : μ < q) (w : ℝ) (s : 0 < w) :
    (q-μ-b)*0 < (q-μ-(q-μ)/2)*w := by
  rw [mul_zero]
  exact mul_pos (by linarith) s

end
end Cong

/-! ## Envelope -/

namespace Cong
noncomputable section
open Real

open Set
open scoped Topology

def CashIC (W U : ℝ → ℝ) (a b : ℝ) :=
  ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, U x+(y-x)*W x ≤ U y

theorem revenue_bounds (W U : ℝ → ℝ) (a b x y : ℝ) (p : CashIC W U a b)
    (h : x ∈ Icc a b) (k : y ∈ Icc a b) :
    (y-x)*W x ≤ U y-U x ∧ U y-U x ≤ (y-x)*W y :=
  ⟨by linarith [p x h y k],by linarith [p y k x h]⟩

-- Bisecting the interval n times forces two normalized incentive-compatible
-- rent schedules to coincide. No differentiability is required here.
theorem mesh_estimate (W U V : ℝ → ℝ) (a b : ℝ) (p : CashIC W U a b)
    (q : CashIC W V a b) (n : ℕ) :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
    (U y-U x)-(V y-V x) ≤ (1/2:ℝ)^n*(y-x)*(W y-W x) := by
  induction n with
  | zero =>
    intro x l y h _
    rw [pow_zero]
    linarith [(revenue_bounds W U a b x y p l h).2,(revenue_bounds W V a b x y q l h).1]
  | succ n ih =>
    intro x l y h r
    let z := (x+y)/2
    have f : x ≤ z := by unfold z; linarith
    have g : z ≤ y := by unfold z; linarith
    have k : z ∈ Icc a b := ⟨l.1.trans f,g.trans h.2⟩
    have s := ih x l z k f
    have t := ih z k y h g
    rw [pow_succ]
    dsimp [z] at s t
    linarith

theorem rent_comparison (W U V : ℝ → ℝ) (a b : ℝ) (p : CashIC W U a b)
    (q : CashIC W V a b) (z : U a=V a) (x : ℝ) (h : x ∈ Icc a b) : U x ≤ V x := by
  let C := (x-a)*(W x-W a)
  have e : ∀ n : ℕ, U x-V x ≤ (1/2:ℝ)^n*C := by
    intro n
    have g := mesh_estimate W U V a b p q n a (left_mem_Icc.mpr (h.1.trans h.2)) x h h.1
    unfold C
    linarith
  have c := (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
    (by norm_num)).mul_const C
  have v := le_of_tendsto_of_tendsto' tendsto_const_nhds c e
  linarith

theorem rent_unique (W U V : ℝ → ℝ) (a b : ℝ) (p : CashIC W U a b)
    (q : CashIC W V a b) (z : U a=V a) :
    EqOn U V (Icc a b) := fun x k => le_antisymm
      (rent_comparison W U V a b p q z x k) (rent_comparison W V U a b q p z.symm x k)

theorem price_unique (q μ bid other w : ℝ) (p : 0 < w)
    (e : (q-μ-bid)*w=(q-μ-other)*w) : bid=other := by
  have t := mul_right_cancel₀ p.ne' e
  linarith

theorem constraints_to_IC (W U B : ℝ → ℝ) (a b μ : ℝ)
    (e : ∀ t ∈ Icc a b, U t=(t-μ-B t)*W t)
    (k : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, (y-μ-B x)*W x ≤ U y) :
    CashIC W U a b := by
  intro x l y h
  rw [e x l]
  linarith [k x l y h]

theorem warranty_slope (U : ℝ → ℝ) (x a b w D : ℝ) (p : a < x) (q : x < b)
    (r : 0 < w) (u : HasDerivAt U w x)
    (k : ∀ t ∈ Icc a b, U x+(t-x)*D*w ≤ U t) : D=1 := by
  let L := fun t : ℝ => U x+(t-x)*D*w
  have v : HasDerivAt L (1*D*w) x :=
    ((((hasDerivAt_id' x).sub_const x).mul_const D).mul_const w).const_add _
  have h : IsLocalMin (fun t => U t-L t) x := by
    filter_upwards [Icc_mem_nhds p q] with t ht
    change U x-L x ≤ U t-L t
    dsimp [L]
    linarith [k t ht]
  have d := h.hasDerivAt_eq_zero (u.sub v)
  apply mul_right_cancel₀ r.ne'
  linarith

theorem endpoint_contract_issue (a μ D t : ℝ) :
    ((a-μ)+(t-a)*D)*0=0 := by ring

end
end Cong

/-! ## Revenue -/

namespace Cong
noncomputable section
open Real

open Set MeasureTheory intervalIntegral
open scoped Topology

def accumulated (W : ℝ → ℝ) (a t : ℝ) := ∫ x in a..t,W x

theorem accumulated_derivative (W : ℝ → ℝ) (a t : ℝ) (c : Continuous W) :
    HasDerivAt (accumulated W a) (W t) t :=
  integral_hasDerivAt_right (c.intervalIntegrable _ _)
    c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt

theorem conditional_mean (a t μ : ℝ) (W w : ℝ → ℝ)
    (c : Continuous W) (k : Continuous w) (z : W a=0)
    (h : ∀ x ∈ Ioo (min a t) (max a t), HasDerivAt W (w x) x) :
    (∫ x in a..t,(x-μ)*w x)=(t-μ)*W t-accumulated W a t := by
  have e := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := fun x : ℝ => x-μ) (u' := fun _ => 1) (v := W) (v' := w)
    (by fun_prop) c.continuousOn (fun x _ => (hasDerivAt_id' x).sub_const μ)
    h (continuous_const.intervalIntegrable _ _) (k.intervalIntegrable _ _)
  simpa [z,accumulated] using e

theorem auction_interpretation (a t μ : ℝ) (W w : ℝ → ℝ)
    (c : Continuous W) (k : Continuous w) (z : W a=0)
    (h : ∀ x ∈ Ioo (min a t) (max a t), HasDerivAt W (w x) x) (p : 0 < W t) :
    (∫ x in a..t,(x-μ)*w x)/W t=t-μ-accumulated W a t/W t := by
  rw [conditional_mean _ _ _ _ _ c k z h,sub_div,mul_div_cancel_right₀ _ p.ne']

theorem seller_integral (F f : ℝ → ℝ) (a b : ℝ)
    (c : Continuous F) (k : Continuous f) (u : F b=1)
    (h : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt F (f x) x) :
    (∫ x in a..b,accumulated (fun y => F y^2) a x*f x)=
      ∫ x in a..b,F x^2*(1-F x) := by
  let W := fun x => F x^2
  have m : Continuous W := c.pow 2
  have r := accumulated_derivative W a
  have cc : Continuous (accumulated W a) :=
    continuous_iff_continuousAt.mpr fun t => (r t m).continuousAt
  have e := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := accumulated W a) (u' := W) (v := F) (v' := f)
    cc.continuousOn c.continuousOn (fun x _ => r x m) h
    (m.intervalIntegrable _ _) (k.intervalIntegrable _ _)
  have z : accumulated W a a=0 := by simp [accumulated]
  rw [u,z,mul_one,zero_mul,sub_zero] at e
  rw [e,show accumulated W a b=(∫ x in a..b,W x) from rfl,
    ← intervalIntegral.integral_sub (g := fun x => W x * F x) (m.intervalIntegrable a b) ((m.mul c).intervalIntegrable a b)]
  congr 1
  funext x
  unfold W
  ring

-- The difference between expected highest and second highest values is
-- the integral of the probability of exactly one exceedance.
theorem revenue_equivalence (F f : ℝ → ℝ) (a b μ : ℝ)
    (c : Continuous F) (k : Continuous f) (u : F b=1)
    (h : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt F (f x) x) :
    (b-μ-(∫ x in a..b,F x^3))-3*(∫ x in a..b,accumulated (fun y => F y^2) a x*f x)=
      b-μ-(∫ x in a..b,3*F x^2-2*F x^3) := by
  rw [seller_integral F f a b c k u h,sub_sub,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (f := fun x => F x^3) (g := fun x => 3*(F x^2*(1-F x))) ((c.pow 3).intervalIntegrable a b)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  congr 2
  funext x
  ring

theorem cdf_gain_two_three (z : ℝ) (p : 0 < z) (q : z < 1) :
    z^3 < z^2 ∧ 3*z^2-2*z^3 < 1-(1-z)^2 := by
  exact ⟨by nlinarith [mul_pos (sq_pos_of_pos p) (sub_pos.mpr q)],
    by linarith [mul_pos p (sq_pos_of_pos (sub_pos.mpr q))]⟩

theorem cdf_welfare_order (F G : ℝ → ℝ) (a b μ : ℝ)
    (c : Continuous F) (k : Continuous G) (l : a < b)
    (h : ∀ x ∈ Ioc a b, F x ≤ G x) (q : ∃ x ∈ Icc a b, F x < G x) :
    b-μ-(∫ x in a..b,G x) < b-μ-(∫ x in a..b,F x) := by
  exact sub_lt_sub_left (integral_lt_integral_of_continuousOn_of_le_of_exists_lt l
    c.continuousOn k.continuousOn h q) _

theorem cdf_rent_sum (z : ℝ) : z^3+3*(z^2*(1-z))=3*z^2-2*z^3 := by ring

end
end Cong

/-! ## Contracts -/

namespace Cong
noncomputable section
open Real

def sell (q μ s f : ℝ) := q*s+(1-q)*f-μ
def buy (q s f : ℝ) := q*(1-s)-(1-q)*f

theorem surplus_split (q μ s f : ℝ) : sell q μ s f+buy q s f=q-μ := by
  unfold sell buy
  ring

theorem insured (q μ p : ℝ) : buy q p (p-1)=1-p ∧ sell q μ p (p-1)=q-μ-(1-p) := by
  unfold buy sell
  constructor <;> ring

theorem flat_iff (x y s f : ℝ) (h : x ≠ y) :
    buy x s f=buy y s f ↔ f=s-1 := by
  have e : buy x s f-buy y s f=(x-y)*(1-s+f) := by unfold buy; ring
  rw [← sub_eq_zero,e,mul_eq_zero,or_iff_right (sub_ne_zero.mpr h)]
  constructor <;> intro <;> linarith

theorem quality_slope (x y s f : ℝ) :
    buy y s f-buy x s f=(y-x)*(1-(s-f)) := by unfold buy; ring

theorem wrong_slope :
    let s : ℝ := 3/2
    let f : ℝ := -1/2
    s ≥ f ∧ buy (1/4) s f > buy (3/4) s f := by norm_num [buy]

theorem distortion_direction (x y s f : ℝ) (p : x < y) :
    buy x s f < buy y s f ↔ s-f < 1 := by
  rw [← sub_pos,quality_slope,mul_pos_iff_of_pos_left (sub_pos.mpr p),sub_pos]

theorem no_pool (x y s f B w μ : ℝ) (p : x ≠ y) (h : 0 < w)
    (a : sell x μ (1-B) ((1-B)-1)*w ≤ sell x μ s f*w)
    (b : sell y μ (1-B) ((1-B)-1)*w ≤ sell y μ s f*w)
    (strict : buy x s f ≠ buy y s f → B < buy x s f ∨ B < buy y s f) :
    f=s-1 := by
  rw [mul_le_mul_iff_left₀ h,(insured _ _ _).2] at a b
  have i := surplus_split x μ s f
  have j := surplus_split y μ s f
  apply (flat_iff x y s f p).mp
  by_contra n
  rcases strict n with k|k <;> linarith

theorem interior_posterior (x y u : ℝ) (p : 0 < u) (k : u < 1)
    (n : x ≠ y) : u*x+(1-u)*y < x ∨ u*x+(1-u)*y < y := by
  rcases lt_or_gt_of_ne n with h|h
  · right; nlinarith
  · left; nlinarith

-- Beliefs assigning the lowest buyer value on the support to each off-path
-- message deter arbitrary quality-sensitive deviations.
theorem endpoint_belief (a b q s f : ℝ) (p : a ≤ q) (k : q ≤ b) :
    min (buy a s f) (buy b s f) ≤ buy q s f := by
  rcases le_total 0 (1-(s-f)) with h|h
  · have k1 := mul_nonneg (sub_nonneg.mpr p) h
    exact min_le_of_left_le (by linarith [quality_slope a q s f])
  · have k2 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr k) h
    exact min_le_of_right_le (by linarith [quality_slope q b s f])

theorem off_path_safe (q μ s f B w V : ℝ) (k : B ≤ buy q s f)
    (h : 0 ≤ w) (a : (q-μ-B)*w ≤ V) : sell q μ s f*w ≤ V := by
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith [surplus_split q μ s f]) h) a

theorem mimic_loss_identity (q t μ s f : ℝ) :
    sell q μ s f=sell t μ s f+(q-t)*(s-f) := by unfold sell; ring

theorem equal_offers (q μ s f B : ℝ) (h : B=buy q s f) :
    sell q μ s f=sell q μ (1-B) ((1-B)-1) := by
  rw [(insured _ _ _).2]
  linarith [surplus_split q μ s f]

theorem cash_payoff_mono (x y w v B D μ : ℝ) (k : x < y)
    (l : (x-μ-D)*v ≤ (x-μ-B)*w)
    (h : (y-μ-B)*w ≤ (y-μ-D)*v) : w ≤ v := by
  apply (mul_le_mul_iff_right₀ (sub_pos.mpr k)).mp
  linarith

theorem effort_edge (v B w W : ℝ) (h : B < v) (p : w < W) (k : 0 < W) :
    ∃ e : ℝ, 0 < e ∧ (v-B)*w < (v-(B+e))*W := by
  have g := mul_pos (sub_pos.mpr h) (sub_pos.mpr p)
  refine ⟨(v-B)*(W-w)/(2*W),div_pos g (by positivity),?_⟩
  field_simp
  linarith

theorem winner_identity :
    let top : ℝ := 7/8
    let second : ℝ := 3/4
    let cost : ℝ := 1/4
    top-second ≠ second-cost := by norm_num

theorem lower_price_higher_margin (q t p r μ : ℝ)
    (a : 0 < r-p) (b : r-p < q-t) :
    p < r ∧ sell t μ r (r-1) < sell q μ p (p-1) := by
  rw [(insured _ _ _).2,(insured _ _ _).2]
  constructor <;> linarith

end
end Cong
/-! ## Monitoring -/

namespace Cong
noncomputable section
open Finset Real

-- Under proportional tie-breaking every winning subset of mass below one
-- changes each winner's own share. Losing sellers see zero.
theorem quota_signal (f mass : ℝ) (p : 0 < f) (a : 0 < mass) (b : mass < 1) :
    (0 : ℝ) ≠ f ∧ f < f / mass := by
  exact ⟨p.ne, (lt_div_iff₀ a).mpr (by nlinarith)⟩

theorem activation_ic (l gain cost : ℝ) (p : 0 < l) :
    l * (gain - cost) ≤ 0 ↔ gain ≤ cost := by
  rw [← mul_zero l, mul_le_mul_iff_right₀ p, sub_nonpos]

-- Divide the two finite-T inequalities by 1-d. The net coefficient
-- multiplying d + ... + d^T is different with false alarms.
theorem finite_test (d l G H r S : ℝ) (h : (1-d)*S = d*(1-r)) :
    d*l*(1-r)*G-H*(1-d+(1-l)*d*(1-r)) =
      (1-d)*((l*G-(1-l)*H)*S-H) ∧
    d*l*(1-r)*G-H*(1-d) = (1-d)*(l*G*S-H) := by
  constructor
  · linear_combination -(l*G-(1-l)*H)*h
  · linear_combination -(l*G)*h

/-! ## OptimalQuotas -/

def quota (x h : ℝ) := max 0 (1-h/x)

theorem quota_iff (x h f : ℝ) (p : 0 < x) :
    quota x h ≤ f ↔ 0 ≤ f ∧ (1-f)*x ≤ h := by
  rw [quota, max_le_iff, sub_le_comm, le_div_iff₀ p]

theorem quota_small (x U h k : ℝ) (p : 0 < x) (b : x ≤ U)
    (a : 0 < k) (c : k*U ≤ (k+1)*h) : quota x h ≤ 1/(k+1) := by
  apply (quota_iff x h _ p).mpr
  refine ⟨by positivity, ?_⟩
  field_simp
  nlinarith

-- The indices are the k losers. The top seller takes the residual.
theorem residual_feasible {I : Type} [Fintype I] (x : I → ℝ) (t U h k : ℝ)
    (a : 0 < k) (e : (Fintype.card I : ℝ) = k) (b : t ≤ U) (p : 0 < t)
    (low : ∀ i, 0 < x i) (high : ∀ i, x i ≤ U) (c : k*U ≤ (k+1)*h) :
    1/(k+1) ≤ 1 - ∑ i, quota (x i) h ∧
    (∑ i, quota (x i) h)*t ≤ h := by
  have u : ∑ i, quota (x i) h ≤ k*(1/(k+1)) := by
    refine (sum_le_sum (s := univ) (fun i _ => quota_small _ _ _ _ (low i) (high i) a c)).trans ?_
    simp [e]
  have z : k*(1/(k+1))+1/(k+1) = 1 := by field_simp
  have y : 1/(k+1) ≤ 1 - ∑ i, quota (x i) h := by linarith
  have w := (quota_iff t h _ p).mp ((quota_small t U h k p b a c).trans y)
  exact ⟨y, by simpa using w.2⟩

theorem optimal_loss {I : Type} [Fintype I] (x f : I → ℝ) (t h : ℝ)
    (pos : ∀ i, 0 < x i) (top : ∀ i, x i ≤ t) (z : ∀ i, 0 ≤ f i)
    (ic : ∀ i, (1-f i)*x i ≤ h) :
    ∑ i, quota (x i) h * (t-x i) ≤ ∑ i, f i * (t-x i) :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    ((quota_iff _ _ _ (pos i)).mpr ⟨z i, ic i⟩) (sub_nonneg.mpr (top i))

-- s is the second margin. Compare the loss at caps a and b, one loser at a time.
theorem quota_increment (x s t U a b k : ℝ) (hx : 0 < x) (hs : x ≤ s)
    (ht : s ≤ t) (hu : t ≤ U) (hk : 0 < k) (ha : 0 < a)
    (cap : k*U ≤ (k+1)*a) (lt : a < b) :
    k*(b*(quota x a*(t-x))-a*(quota x b*(t-x))) < (b-a)*s := by
  by_cases small : x ≤ a
  · have zero : quota x a = 0 := max_eq_left (by rw [sub_nonpos, le_div_iff₀ hx]; linarith)
    rw [zero]
    have v := mul_nonneg (show 0 ≤ quota x b from le_max_left _ _)
      (sub_nonneg.mpr (hs.trans ht))
    linarith [mul_pos (sub_pos.mpr lt) (hx.trans_le hs),
      mul_nonneg hk.le (mul_nonneg ha.le v)]
  · have big : a < x := lt_of_not_ge small
    have f : quota x a = 1-a/x := max_eq_right (by rw [sub_nonneg, div_le_iff₀ hx]; linarith)
    have g : 1-b/x ≤ quota x b := le_max_right _ _
    have aux : b*quota x a-a*quota x b ≤ b-a := by
      rw [f]
      have eq : b*(1-a/x)-a*(1-b/x) = b-a := by field_simp; ring
      linarith [mul_le_mul_of_nonneg_left g ha.le]
    have bound : k*(t-x) < s := by nlinarith
    have m := mul_le_mul_of_nonneg_right aux (mul_nonneg hk.le (sub_nonneg.mpr (hs.trans ht)))
    linarith [mul_lt_mul_of_pos_left bound (sub_pos.mpr lt)]

theorem optimal_ratio {I : Type} [Fintype I] (x : I → ℝ) (s t U a b k : ℝ)
    (card : (Fintype.card I : ℝ) = k) (hk : 0 < k)
    (pos : ∀ i, 0 < x i) (order : ∀ i, x i ≤ s) (ht : s ≤ t) (hu : t ≤ U)
    (ha : 0 < a) (cap : k*U ≤ (k+1)*a) (lt : a < b) :
    a*(s - ∑ i, quota (x i) b*(t-x i)) < b*(s - ∑ i, quota (x i) a*(t-x i)) := by
  have ne : Nonempty I := Fintype.card_pos_iff.mp (by exact_mod_cast (card.symm ▸ hk : 0 < (Fintype.card I : ℝ)))
  have agg := sum_lt_sum_of_nonempty (s := (univ : Finset I)) univ_nonempty
    (fun i _ => quota_increment _ _ _ _ _ _ _ (pos i) (order i) ht hu hk ha cap lt)
  simp only [← mul_sum, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, card] at agg
  apply (mul_lt_mul_iff_right₀ hk).mp
  linarith

theorem mix_equal (f m h e z : ℝ) (p : 0 ≤ f) (r : 0 < e) (u : e < 1)
    (v : 0 < z) (i : (1-f)*m ≤ h) (j : (1-z)*m ≤ h) :
    0 < (1-e)*f+e*z ∧ (1-((1-e)*f+e*z))*m ≤ h := by
  constructor
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) p) (mul_pos r v)
  · linarith [mul_le_mul_of_nonneg_left i (sub_nonneg.mpr u.le), mul_le_mul_of_nonneg_left j r.le]

open intervalIntegral in
theorem exact_loss :
    (∫ x : ℝ in (3/8 : ℝ)..(3/4), 4*(1-(3/8)/x)*(3/4-x)^2) =
      153/256 - (27/32)*log 2 := by
  have ip : IntervalIntegrable (fun x : ℝ => x⁻¹) MeasureTheory.volume (3/8) (3/4) := by
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_id.inv₀
    rw [Set.uIcc_of_le (by norm_num : (3/8:ℝ) ≤ 3/4)]
    intro x hx
    exact ne_of_gt (lt_of_lt_of_le (by norm_num) hx.1)
  have p : IntervalIntegrable (fun x : ℝ => 4*x^2-15/2*x+9/2)
      MeasureTheory.volume (3/8) (3/4) := Continuous.intervalIntegrable (by fun_prop) _ _
  have e : (∫ x : ℝ in (3/8 : ℝ)..(3/4), 4*(1-(3/8)/x)*(3/4-x)^2) =
      ∫ x : ℝ in (3/8 : ℝ)..(3/4), 4*x^2-15/2*x+9/2-27/32*x⁻¹ := by
    apply integral_congr
    rw [Set.uIcc_of_le (by norm_num : (3/8:ℝ) ≤ 3/4)]
    intro x hx
    have h : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
    dsimp
    field_simp
    ring
  rw [e, integral_sub p (ip.const_mul _), integral_const_mul,
    integral_inv_of_pos (by norm_num) (by norm_num)]
  simp (disch := exact Continuous.intervalIntegrable (by fun_prop) _ _) only
    [integral_add, integral_sub, integral_const_mul, integral_const, integral_pow]
  rw [intervalIntegral.integral_const_mul (15/2 : ℝ) (fun x : ℝ => x), integral_id]
  norm_num
end
end Cong

/-! ## UniformBound -/

namespace Cong
noncomputable section
open Real

-- A is the expected minimum margin. Read P as aggregate punishment profit.
-- For the worst-first rule with equal weight e on each higher rank,
-- H approaches U as e tends to zero. B is the slope of aggregate profit.
theorem worst_limit (A P B U d l : ℝ)
    (ic : ∀ e : ℝ, 0 < e → e < 1/3 →
        3*(1-d)*((1-e)*U) ≤ d*l*(A+e*B-P)) :
    3*(1-d)*U ≤ d*l*(A-P) := by
  by_contra! hh
  let gap := 3*(1-d)*U-d*l*(A-P)
  let slope := 3*(1-d)*U+d*l*B
  have g : 0 < gap := sub_pos.mpr hh
  let e := min (1/6 : ℝ) (gap/(|slope|+1))
  have p : 0 < e := lt_min (by norm_num) (by positivity)
  have q : e < 1/3 := (min_le_left _ _).trans_lt (by norm_num)
  have k : e*(|slope|+1) ≤ gap :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have w : e*slope < gap := (mul_lt_mul_of_pos_left
    (show slope < |slope|+1 by linarith [le_abs_self slope]) p).trans_le k
  unfold slope gap at w
  linarith [ic e p q]

theorem uniform_iff (A P U d l : ℝ) (u : 0 < U) (a : 0 < d) (b : d < 1)
    (p : 0 < l) :
    3*(1-d)*U ≤ d*l*(A-P) ↔
      P < A ∧ 3*U/(3*U+l*(A-P)) ≤ d := by
  constructor
  · intro k
    have g : 0 < A-P := pos_of_mul_pos_right
      (lt_of_lt_of_le (by have := sub_pos.mpr b; positivity) k) (by positivity)
    exact ⟨by linarith, (div_le_iff₀ (by positivity)).mpr (by linarith)⟩
  · rintro ⟨h,k⟩
    rw [div_le_iff₀ (by have := sub_pos.mpr h; positivity)] at k
    linarith

theorem uniform_sufficient (A P U d l M H : ℝ) (a : 0 < d) (b : d < 1)
    (p : 0 < l) (y : A ≤ M) (z : H ≤ U) (k : 3*(1-d)*U ≤ d*l*(A-P)) :
    (1-d)*H ≤ d*l*((M-P)/3) := by
  linarith [mul_le_mul_of_nonneg_left y (mul_pos a p).le,
    mul_le_mul_of_nonneg_left z (sub_nonneg.mpr b.le)]

/-! ## Replication -/

-- Fraction w of discounted active dates spent in the traditional cartel.
theorem phase_pair (w A W C J : ℝ) (h : 0 ≤ w) (g : J ≤ A) (e : W-C=J) :
    J ≤ (w*A+(1-w)*W) - (1-w)*C := by
  linarith [mul_le_mul_of_nonneg_left g h, congrArg (fun x => w*x) e]

theorem rotation_profit (x y : ℝ) : (2/3)*((x+y)/2) = (x+y)/3 := by ring

theorem pair_bound (W C J P U d l : ℝ) (h : J ≤ W-C) (p : P < J)
    (u : 0 < U) (a : 0 < d) (b : d < 1) (k : 0 < l)
    (s : 3*U/(3*U+l*(J-P)) ≤ d) :
    (1-d)*U ≤ d*l*((W-C-P)/3) :=
  uniform_sufficient J P U d l (W-C) U a b k h le_rfl
    ((uniform_iff J P U d l u a b k).mpr ⟨p,s⟩)

theorem uniform_comparison :
    (3*(3/4) / (3*(3/4)+(4/5)*(1/6-1/8)) : ℝ) = 135/137 ∧
    (3*(3/4) / (3*(3/4)+(4/5)*(3/8-1/8)) : ℝ) = 45/49 := by norm_num

-- Under a price floor c, the best seller can beat all rivals by epsilon
-- and guarantee the positive part of the top gap minus cost plus c.
theorem guaranteed_sale (q r c μ ε : ℝ) (p : 0 < ε) (b : ε < q-r-μ+c) :
    let price := q-r+c-ε
    r-c < q-price ∧ μ < price ∧ price-μ = (q-r-μ+c)-ε := by
  dsimp
  exact ⟨by linarith, by linarith, by ring⟩

theorem limited_punishment (q r μ c : ℝ) (b : c ≤ μ) :
    let price := max μ (q-r+c)
    price-μ = max 0 (q-r-μ+c) ∧ c ≤ price ∧
    q-price ≤ r-c ∧ q-price ≤ q-μ := by
  dsimp
  rcases le_total μ (q-r+c) with h | h
  · rw [max_eq_right h, max_eq_right (by linarith : 0 ≤ q-r-μ+c)]
    exact ⟨by ring, by linarith, by linarith, by linarith⟩
  · rw [max_eq_left h, max_eq_left (by linarith : q-r-μ+c ≤ 0)]
    exact ⟨by ring, b, by linarith, by linarith⟩

theorem dynamic_obstruction (P W C : ℝ) (price_floor : 15/112-1/200 ≤ P)
    (w : W = 9/14-1/200) (c : C = 11/21-1/200) :
    W-C < P := by linarith

theorem price_floor_loss (g μ c : ℝ) : g-μ+c ≤ max 0 (g-μ+c) := le_max_right _ _

theorem zero_punishment (q t μ : ℝ) (o : q ≤ t) :
    q-(q-(t-μ)) = t-μ ∧ q-(t-μ) ≤ μ ∧
    (∀ p, t-μ < q-p → p < μ) := by
  exact ⟨by ring, by linarith, fun p h => by linarith⟩

/-! ## AuctionSelection -/

-- Exclusion by negative bids contradicts the opportunity to bid half of value.
theorem no_abstention (q μ mass w : ℝ) (v : μ < q)
    (z : 0 < mass) (a : mass^2 ≤ w) :
    0 < (q-μ-(q-μ)/2)*w := by
  exact mul_pos (by linarith) ((pow_pos z 2).trans_le a)

theorem insurance_guarantee (q μ b : ℝ) :
    q*(1-(1-b)) - (1-q)*(-b) = b ∧
    q*(1-b)+(1-q)*(-b)-μ = q-μ-b ∧ -(-b) = b := by
  constructor <;> [ring; constructor <;> ring]

theorem cash_squeeze (q x y μ bx cy wx wy U : ℝ)
    (a : (q-μ-bx)*wx ≤ U) (b : U+(y-q)*wy ≤ (y-μ-cy)*wy) :
    (x-μ-bx)*wx+(q-x)*wx ≤ U ∧ U ≤ (y-μ-cy)*wy-(y-q)*wy :=
  ⟨by linarith, by linarith⟩

theorem zero_bid_pool (a μ b : ℝ) (p : μ < a) (l : b ≤ 0) :
    b < a-μ := by linarith

end
end Cong
/-! ## Thresholds -/

namespace Cong
noncomputable section
open Real

theorem exact_rent : ((5/12 - (153/256 - (27/32)*log 2))/2 : ℝ) =
    (27/64)*log 2 - 139/1536 := by ring

theorem ratio_cutoffs (a b A B l : ℝ) (pa : 0 < a) (pb : 0 < b)
    (pA : 0 < A) (pB : 0 < B) (p : 0 < l) (h : a*B < b*A) :
    a/(a+l*A) < b/(b+l*B) ∧ a/(l*(a+A)) < b/(l*(b+B)) := by
  rw [div_lt_div_iff₀ (by positivity) (by positivity),
      div_lt_div_iff₀ (by positivity) (by positivity)]
  constructor <;> linarith [mul_lt_mul_of_pos_left h p]

-- Approximation of a zero-share optimum by equal-share mixing.
theorem strict_mixture (A B K : ℝ) (lt : K < A) :
    ∃ e : ℝ, 0 < e ∧ e < 1 ∧ K < (1-e)*A+e*B := by
  let e := min (1/2 : ℝ) ((A-K)/(|A-B|+1))
  have p : 0 < e := lt_min (by norm_num) (div_pos (sub_pos.mpr lt) (by positivity))
  have k : e*(|A-B|+1) ≤ A-K := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨e,p,(min_le_left _ _).trans_lt (by norm_num),?_⟩
  linarith [mul_le_mul_of_nonneg_left (le_abs_self (A-B)) p.le]

theorem quota_positive (x h : ℝ) (a : 0 < x) :
    0 < max 0 (1-h/x) ↔ h < x := by
  rw [lt_max_iff, lt_self_iff_false, false_or, sub_pos, div_lt_iff₀ a, one_mul]

-- The common critical value is approached along worst-first allocations.
theorem worst_states (t U e : ℝ) (h : t ≤ U) (k : e ≤ 1/3) :
    (1-(1-2*e))*t ≤ (1-e)*U ∨ t < 0 := by
  rcases lt_or_ge t 0 with a | a
  · exact Or.inr a
  · left
    exact (mul_le_mul_of_nonneg_right (show 1-(1-2*e) ≤ 1-e by linarith) a).trans
      (mul_le_mul_of_nonneg_left h (by linarith))

end
end Cong
/-! ## InteriorTargets -/

namespace Cong

-- Interpolate between the three ranks with strictly positive weights.
-- x,y,z are their expected margins. Keep the middle weight small.
theorem rank_mixture (x y z W : ℝ) (p : x < W) (q : W < z) :
    ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a+b+c = 1 ∧ a*x+b*y+c*z=W := by
  obtain ⟨u,hu,_,lo⟩ := strict_mixture (-x) (-y) (-W) (by linarith)
  obtain ⟨v,hv,_,hi⟩ := strict_mixture z y W q
  let b := min (min u v) (1/2 : ℝ)
  have hb : 0 < b := lt_min (lt_min hu hv) (by norm_num)
  have bh : b < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have bu : b ≤ u := (min_le_left _ _).trans (min_le_left _ _)
  have bv : b ≤ v := (min_le_left _ _).trans (min_le_right _ _)
  have l : (1-b)*x+b*y < W := by
    rcases le_total x y with h | h
    · linarith [mul_le_mul_of_nonneg_right bu (sub_nonneg.mpr h)]
    · linarith [mul_le_mul_of_nonneg_left h hb.le]
  have r : W < (1-b)*z+b*y := by
    rcases le_total y z with h | h
    · linarith [mul_le_mul_of_nonneg_right bv (sub_nonneg.mpr h)]
    · linarith [mul_le_mul_of_nonneg_left h hb.le]
  obtain ⟨t,ht,ht',eq⟩ := range_interpolation _ _ _ l r
  have k := sub_pos.mpr bh
  have j := sub_pos.mpr ht'
  exact ⟨(1-t)*(1-b), b, t*(1-b), by positivity, hb, by positivity, by ring, by linarith⟩

-- Even a seller paid below cost cannot improve by more than U.
theorem signed_gain (m C f U v : ℝ) (p : 0 ≤ m) (u : m ≤ U) (a : 0 ≤ C)
    (b : C ≤ U) (l : 0 ≤ f) (r : f ≤ 1) (h : v ≤ max 0 (m-C)) :
    v-f*(m-C) ≤ U := by
  rcases le_total 0 (m-C) with g | g
  · rw [max_eq_right g] at h
    linarith [mul_nonneg l g]
  · rw [max_eq_left g] at h
    linarith [mul_le_mul_of_nonpos_right r g]

theorem joint_targets (A B W C J P U d l : ℝ) (lo : A < W) (hi : W < B)
    (h : J ≤ W-C) (p : P < J) (u : 0 < U) (a : 0 < d) (b : d < 1)
    (k : 0 < l) (s : 3*U/(3*U+l*(J-P)) ≤ d) (middle : ℝ) :
    (∃ x y z : ℝ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x+y+z=1 ∧ x*A+y*middle+z*B=W) ∧
    (1-d)*U ≤ d*l*((W-C-P)/3) :=
  ⟨rank_mixture _ _ _ _ lo hi, pair_bound W C J P U d l h p u a b k s⟩

end Cong

#print axioms Cong.truth_best
#print axioms Cong.invert_best
#print axioms Cong.indifferent
#print axioms Cong.tie_mass
#print axioms Cong.weighted_consensus
#print axioms Cong.binary_correct
#print axioms Cong.moments
#print axioms Cong.central_moment
#print axioms Cong.missing_variance
#print axioms Cong.conditional_variance
#print axioms Cong.variance_agrees
#print axioms Cong.mixed_example
#print axioms Cong.quality_order
#print axioms Cong.accuracy_reversal
#print axioms Cong.homogeneous
#print axioms Cong.diffuse
#print axioms Cong.eventually_truthful
#print axioms Cong.nonlinear_gain
#print axioms Cong.nonlinear_boundary
#print axioms Cong.best_report
#print axioms Cong.unique_report
#print axioms Cong.aggregate_reports
#print axioms Cong.equal_reports
#print axioms Cong.variance_sum
#print axioms Cong.variance_orthogonal
#print axioms Cong.variance_mean
#print axioms Cong.appendix_variance
#print axioms Cong.covariance_caveat
#print axioms Cong.risk_order
#print axioms Cong.noise_shift
#print axioms Cong.cost_floor
#print axioms Cong.reputation_block
#print axioms Cong.weak_loss_tie
#print axioms Cong.first_opportunity
#print axioms Cong.first_win
#print axioms Cong.service_probability
#print axioms Cong.positive_entry
#print axioms Cong.entrant_pricing
#print axioms Cong.price_denominator
#print axioms Cong.incorrect_offer
#print axioms Cong.failure_zero
#print axioms Cong.active_entrant
#print axioms Cong.collusion_entry_caveat
#print axioms Cong.bertrand_stage
#print axioms Cong.no_challenger
#print axioms Cong.surplus_account
#print axioms Cong.three_order
#print axioms Cong.strict_improvements
#print axioms Cong.buyer_collusion
#print axioms Cong.PV_future
#print axioms Cong.PV_order
#print axioms Cong.on_path_false_alarm
#print axioms Cong.difference_pay
#print axioms Cong.transfer_relation
#print axioms Cong.strict_upper
#print axioms Cong.necessary_precision
#print axioms Cong.implement_target
#print axioms Cong.precision_iff
#print axioms Cong.no_optimizer
#print axioms Cong.cap_restores_max
#print axioms Cong.precision_boundaries
#print axioms Cong.inverted_signal
#print axioms Cong.uninformative
#print axioms Cong.unanimity_example
#print axioms Cong.majority_three
#print axioms Cong.independent_miss
#print axioms Cong.denom_positive
#print axioms Cong.public_recursion
#print axioms Cong.private_recursion
#print axioms Cong.average_state
#print axioms Cong.punishment_zero
#print axioms Cong.punishment_succ
#print axioms Cong.difference_identity
#print axioms Cong.solution_exists
#print axioms Cong.one_shot
#print axioms Cong.strict_deviation
#print axioms Cong.incentive
#print axioms Cong.traditional_denominator
#print axioms Cong.onchain_denominator
#print axioms Cong.punishment_credibility
#print axioms Cong.transfer_deterrence
#print axioms Cong.loss_under_partial_monitoring
#print axioms Cong.finite_path
#print axioms Cong.path_optimal
#print axioms Cong.cartel_stage
#print axioms Cong.integrated_incentives
#print axioms Cong.false_alarm_consumer
#print axioms Cong.false_alarm_system
#print axioms Cong.endogenous_welfare
#print axioms Cong.welfare_depends_on_T
#print axioms Cong.restored_surplus
#print axioms Cong.budget_rules
#print axioms Cong.average_rules
#print axioms Cong.profit_gaps
#print axioms Cong.maximum_two
#print axioms Cong.bound_three
#print axioms Cong.interim_passes
#print axioms Cong.printed_two_pass
#print axioms Cong.printed_three_pass
#print axioms Cong.public_profile_failure
#print axioms Cong.positive_region
#print axioms Cong.actual_bounds
#print axioms Cong.repaired_two_thresholds
#print axioms Cong.repaired_three_threshold
#print axioms Cong.rank_cdfs
#print axioms Cong.rank_derivatives
#print axioms Cong.convex_bounds
#print axioms Cong.support_checks
#print axioms Cong.mean_linear
#print axioms Cong.two_best
#print axioms Cong.two_worst
#print axioms Cong.three_best
#print axioms Cong.three_middle
#print axioms Cong.three_worst
#print axioms Cong.mean_convex
#print axioms Cong.convex_best
#print axioms Cong.convex_middle
#print axioms Cong.convex_worst
#print axioms Cong.rent_two
#print axioms Cong.rent_three
#print axioms Cong.rent_skew
#print axioms Cong.private_grim
#print axioms Cong.public_grim
#print axioms Cong.grim_strict
#print axioms Cong.finite_comparison
#print axioms Cong.perfect_improves
#print axioms Cong.length_identity
#print axioms Cong.finite_requires_strict
#print axioms Cong.finite_suffices
#print axioms Cong.finite_lower_discount
#print axioms Cong.finite_counterexample
#print axioms Cong.no_rent
#print axioms Cong.strict_infimum
#print axioms Cong.below_infimum
#print axioms Cong.boundary_not_attained
#print axioms Cong.lambda_one
#print axioms Cong.deviation_sum
#print axioms Cong.allocation_bound
#print axioms Cong.upper_limit
#print axioms Cong.welfare_rent_bound
#print axioms Cong.profile_bound
#print axioms Cong.no_traditional
#print axioms Cong.proof_bound_failure
#print axioms Cong.near_best
#print axioms Cong.small_mix
#print axioms Cong.profitable_public
#print axioms Cong.contact_miss_spectrum
#print axioms Cong.zero_contact
#print axioms Cong.efficiency_bound
#print axioms Cong.interim_lower_bound
#print axioms Cong.feasible_interim_value
#print axioms Cong.public_exclusion
#print axioms Cong.actual_minimum_bound
#print axioms Cong.printed_window
#print axioms Cong.still_possible
#print axioms Cong.interim_gain_identity
#print axioms Cong.all_profile_bound
#print axioms Cong.anonymous_failure
#print axioms Cong.max_second_identity
#print axioms Cong.two_high_bound
#print axioms Cong.strict_interior
#print axioms Cong.preserved
#print axioms Cong.improve
#print axioms Cong.positive_lower_square
#print axioms Cong.expected_improvement
#print axioms Cong.cut_improvement
#print axioms Cong.impossible_boundary
#print axioms Cong.uniform_positive_floor
#print axioms Cong.feasible_low
#print axioms Cong.rent_low
#print axioms Cong.bad_allocation
#print axioms Cong.interim_maximum
#print axioms Cong.no_support
#print axioms Cong.bad_threshold
#print axioms Cong.approach_one
#print axioms Cong.bounded_threshold
#print axioms Cong.strict_sup
#print axioms Cong.lower_welfare_interior
#print axioms Cong.interior_loss
#print axioms Cong.power_quantile
#print axioms Cong.power_best_two
#print axioms Cong.power_min_two
#print axioms Cong.power_best_three
#print axioms Cong.power_middle_three
#print axioms Cong.spacings
#print axioms Cong.power_uniform
#print axioms Cong.joint_target_blocked
#print axioms Cong.joint_competitive_difference
#print axioms Cong.both_lower
#print axioms Cong.low_welfare
#print axioms Cong.implement_low
#print axioms Cong.welfare_band
#print axioms Cong.common_concession
#print axioms Cong.conditional_replication
#print axioms Cong.range_interpolation
#print axioms Cong.price_compensation
#print axioms Cong.gap_denominator
#print axioms Cong.comparison_of_infima
#print axioms Cong.perceived_utility
#print axioms Cong.traditional_IC
#print axioms Cong.tie_warning
#print axioms Cong.pool_cost
#print axioms Cong.undercut_equal
#print axioms Cong.above_cost_pool
#print axioms Cong.onpath_pool
#print axioms Cong.entrant_pool_deterrence
#print axioms Cong.pooling_protection
#print axioms Cong.random_surplus
#print axioms Cong.welfare_pooling
#print axioms Cong.buyer_opt_out
#print axioms Cong.binding_equilibrium
#print axioms Cong.regulatory_limit
#print axioms Cong.zero_contingency
#print axioms Cong.rank_power
#print axioms Cong.bracket_rent
#print axioms Cong.positive_rent
#print axioms Cong.bottom_extension
#print axioms Cong.own_value
#print axioms Cong.cash_incentive
#print axioms Cong.increasing_bid
#print axioms Cong.eq_eleven
#print axioms Cong.below_support
#print axioms Cong.above_support
#print axioms Cong.rent_continuous
#print axioms Cong.bid_coverage
#print axioms Cong.all_cash_offers
#print axioms Cong.revenue_envelope
#print axioms Cong.posterior_exact
#print axioms Cong.posterior_slack
#print axioms Cong.cash_order
#print axioms Cong.no_positive_tie
#print axioms Cong.equal_rank
#print axioms Cong.two_rival_win
#print axioms Cong.tie_lottery
#print axioms Cong.zero_rent_type
#print axioms Cong.negative_bid
#print axioms Cong.revenue_bounds
#print axioms Cong.mesh_estimate
#print axioms Cong.rent_comparison
#print axioms Cong.rent_unique
#print axioms Cong.price_unique
#print axioms Cong.constraints_to_IC
#print axioms Cong.warranty_slope
#print axioms Cong.endpoint_contract_issue
#print axioms Cong.accumulated_derivative
#print axioms Cong.conditional_mean
#print axioms Cong.auction_interpretation
#print axioms Cong.seller_integral
#print axioms Cong.revenue_equivalence
#print axioms Cong.cdf_gain_two_three
#print axioms Cong.cdf_welfare_order
#print axioms Cong.cdf_rent_sum
#print axioms Cong.surplus_split
#print axioms Cong.insured
#print axioms Cong.flat_iff
#print axioms Cong.quality_slope
#print axioms Cong.wrong_slope
#print axioms Cong.distortion_direction
#print axioms Cong.no_pool
#print axioms Cong.interior_posterior
#print axioms Cong.endpoint_belief
#print axioms Cong.off_path_safe
#print axioms Cong.mimic_loss_identity
#print axioms Cong.equal_offers
#print axioms Cong.cash_payoff_mono
#print axioms Cong.effort_edge
#print axioms Cong.winner_identity
#print axioms Cong.lower_price_higher_margin
#print axioms Cong.quota_signal
#print axioms Cong.activation_ic
#print axioms Cong.finite_test
#print axioms Cong.quota_iff
#print axioms Cong.quota_small
#print axioms Cong.residual_feasible
#print axioms Cong.optimal_loss
#print axioms Cong.quota_increment
#print axioms Cong.optimal_ratio
#print axioms Cong.mix_equal
#print axioms Cong.exact_loss
#print axioms Cong.worst_limit
#print axioms Cong.uniform_iff
#print axioms Cong.uniform_sufficient
#print axioms Cong.phase_pair
#print axioms Cong.rotation_profit
#print axioms Cong.pair_bound
#print axioms Cong.uniform_comparison
#print axioms Cong.guaranteed_sale
#print axioms Cong.limited_punishment
#print axioms Cong.dynamic_obstruction
#print axioms Cong.price_floor_loss
#print axioms Cong.zero_punishment
#print axioms Cong.no_abstention
#print axioms Cong.insurance_guarantee
#print axioms Cong.cash_squeeze
#print axioms Cong.zero_bid_pool
#print axioms Cong.exact_rent
#print axioms Cong.ratio_cutoffs
#print axioms Cong.strict_mixture
#print axioms Cong.quota_positive
#print axioms Cong.worst_states
#print axioms Cong.rank_mixture
#print axioms Cong.signed_gain
#print axioms Cong.joint_targets
