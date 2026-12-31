import ProbabilityGrid
import BettingWitness
import Mathlib.Tactic.FinCases

open MeasureTheory ProbabilityTheory
open scoped BigOperators
open ContinuousGrid P6ProbabilityGrid BettingWitness
namespace Q3Counterexample
universe u
noncomputable section

def pts (i : Fin 8) : ℝ × ℝ :=
  ![(0,0),(0,2),(1/2,1/2),(1/2,3/2),(3/2,1/2),(3/2,2),(2,0),(2,3/2)] i

def wt (i : Fin 8) : ℝ := ![1,1,4,4,4,2,1,2] i

theorem qexpect_sum (M : ℝ → ℝ → ℝ) :
    qexpect M = ∑ i : Fin 8, wt i * M (pts i).1 (pts i).2 := by
  simp [qexpect, pts, wt, Fin.sum_univ_succ]
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The pointwise terminal payoff of a randomized two-step adaptive strategy. -/
def choiceTerminal (capital first : Ω → ℝ) (second : Ω → ℝ → ℝ)
    (reverse : Ω → Bool) (ω : Ω) (x y : ℝ) : ℝ :=
  if reverse ω then terminal (capital ω) (first ω) (second ω) y x
  else terminal (capital ω) (first ω) (second ω) x y

theorem terminal_bound (c s t : ℝ) (bet : ℝ → ℝ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 2) (hy0 : 0 ≤ bet t) (hy1 : bet t ≤ 1)
    (y : ℝ) (hy : 0 ≤ y) (hy2 : y ≤ 2) :
    0 ≤ terminal c s bet t y ∧ terminal c s bet t y ≤ 4 := by
  have hf1 : 0 ≤ 1+s*(t-1) := by
    calc
      0 ≤ (1-s)+s*t := add_nonneg (by linarith) (mul_nonneg hs0 ht0)
      _ = 1+s*(t-1) := by ring
  have ff1 : 1+s*(t-1) ≤ 2 := by
    have h : s*t ≤ s*2 := mul_le_mul_of_nonneg_left ht1 hs0
    linarith
  have hf2 : 0 ≤ 1+bet t*(y-1) := by
    calc
      0 ≤ (1-bet t)+bet t*y := add_nonneg (by linarith) (mul_nonneg hy0 hy)
      _ = 1+bet t*(y-1) := by ring
  have ff2 : 1+bet t*(y-1) ≤ 2 := by
    have h : bet t*y ≤ bet t*2 := mul_le_mul_of_nonneg_left hy2 hy0
    linarith
  unfold terminal
  constructor
  · exact mul_nonneg (mul_nonneg hc0 hf1) hf2
  · calc
      c*(1+s*(t-1))*(1+bet t*(y-1)) ≤ 1*2*2 :=
        mul_le_mul (mul_le_mul hc1 ff1 hf1 (by norm_num)) ff2 hf2 (by norm_num)
      _ = 4 := by norm_num

theorem choice_bound (capital first : Ω → ℝ) (second : Ω → ℝ → ℝ)
    (reverse : Ω → Bool) (ω : Ω) (x y : ℝ)
    (hc : 0 ≤ capital ω ∧ capital ω ≤ 1) (hs : 0 ≤ first ω ∧ first ω ≤ 1)
    (hb : ∀ t, 0 ≤ t → 0 ≤ second ω t ∧ second ω t ≤ 1)
    (hx : 0 ≤ x ∧ x ≤ 2) (hy : 0 ≤ y ∧ y ≤ 2) :
    0 ≤ choiceTerminal capital first second reverse ω x y ∧
      choiceTerminal capital first second reverse ω x y ≤ 4 := by
  unfold choiceTerminal
  split
  · exact terminal_bound _ _ _ _ hc.1 hc.2 hs.1 hs.2 hy.1 hy.2 (hb y hy.1).1 (hb y hy.1).2 x hx.1 hx.2
  · exact terminal_bound _ _ _ _ hc.1 hc.2 hs.1 hs.2 hx.1 hx.2 (hb x hx.1).1 (hb x hx.1).2 y hy.1 hy.2

theorem pts_bounds (i : Fin 8) :
    (0 ≤ (pts i).1 ∧ (pts i).1 ≤ 2) ∧ (0 ≤ (pts i).2 ∧ (pts i).2 ≤ 2) := by
  fin_cases i <;> norm_num [pts]

theorem mixture_fair (capital first : Ω → ℝ) (second : Ω → ℝ → ℝ)
    (reverse : Ω → Bool)
    (hc : ∀ ω, 0 ≤ capital ω ∧ capital ω ≤ 1)
    (hs : ∀ ω, 0 ≤ first ω ∧ first ω ≤ 1)
    (hb : ∀ ω t, 0 ≤ t → 0 ≤ second ω t ∧ second ω t ≤ 1)
    (hm : ∀ x y, 0 ≤ x → 0 ≤ y → Measurable (fun ω => choiceTerminal capital first second reverse ω x y)) :
    qexpect (fun x y => ∫ ω, choiceTerminal capital first second reverse ω x y ∂μ) ≤ 19 := by
  let T := choiceTerminal capital first second reverse
  have hI (i : Fin 8) : Integrable (fun ω => T ω (pts i).1 (pts i).2) μ := by
    apply (integrable_const (4 : ℝ)).mono
    · exact (hm _ _ (pts_bounds i).1.1 (pts_bounds i).2.1).aestronglyMeasurable
    · apply ae_of_all
      intro ω
      obtain ⟨hn,hu⟩ := choice_bound capital first second reverse ω _ _ (hc ω) (hs ω) (hb ω)
        (pts_bounds i).1 (pts_bounds i).2
      change ‖choiceTerminal capital first second reverse ω (pts i).1 (pts i).2‖ ≤ ‖(4 : ℝ)‖
      simpa [Real.norm_eq_abs, abs_of_nonneg hn] using hu
  have hTerm (i : Fin 8) : Integrable (fun ω => wt i * T ω (pts i).1 (pts i).2) μ :=
    (hI i).const_mul (wt i)
  have hSum : Integrable (fun ω => ∑ i : Fin 8, wt i * T ω (pts i).1 (pts i).2) μ := by
    apply integrable_finset_sum
    intro i _
    exact hTerm i
  have hFair (ω : Ω) : qexpect (T ω) ≤ 19 := by
    by_cases hr : reverse ω = true
    · have Heq : T ω = fun x y => terminal (capital ω) (first ω) (second ω) y x := by
        funext x y
        simp [T, choiceTerminal, hr]
      rw [Heq, fair_reverse]
      linarith [(hc ω).2]
    · have Heq : T ω = terminal (capital ω) (first ω) (second ω) := by
        funext x y
        simp [T, choiceTerminal, hr]
      rw [Heq, fair_forward]
      linarith [(hc ω).2]
  calc
    qexpect (fun x y => ∫ ω, T ω x y ∂μ) =
        ∑ i : Fin 8, wt i * (∫ ω, T ω (pts i).1 (pts i).2 ∂μ) := qexpect_sum _
    _ = ∫ ω, ∑ i : Fin 8, wt i * T ω (pts i).1 (pts i).2 ∂μ := by
      rw [integral_finset_sum _ (fun i _ => hTerm i)]
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_const_mul]
    _ ≤ ∫ _ : Ω, (19 : ℝ) ∂μ := by
      apply integral_mono hSum (integrable_const 19)
      intro ω
      change (∑ i : Fin 8, wt i * T ω (pts i).1 (pts i).2) ≤ 19
      rw [← qexpect_sum]
      exact hFair ω
    _ = 19 := by simp

/-- Any probability mixture of arbitrary measurable adaptive two-step reading
and betting strategies fails to dominate the continuous increasing ie-merger. -/
theorem F0_not_dominated_by_mixture (capital first : Ω → ℝ) (second : Ω → ℝ → ℝ)
    (reverse : Ω → Bool)
    (hc : ∀ ω, 0 ≤ capital ω ∧ capital ω ≤ 1)
    (hs : ∀ ω, 0 ≤ first ω ∧ first ω ≤ 1)
    (hb : ∀ ω t, 0 ≤ t → 0 ≤ second ω t ∧ second ω t ≤ 1)
    (hm : ∀ x y, 0 ≤ x → 0 ≤ y → Measurable (fun ω => choiceTerminal capital first second reverse ω x y)) :
    ¬ ∀ x y, 0 ≤ x → 0 ≤ y →
      F0 x y ≤ ∫ ω, choiceTerminal capital first second reverse ω x y ∂μ := by
  have h := mixture_fair (μ := μ) capital first second reverse hc hs hb hm
  apply F0_no_domination
  exact h

/-- Equation (22) in Vovk--Wang, for K=2. The real-valued extension
is immaterial outside the nonnegative orthant. -/
def merger22 (β a₁ a₂ : ℝ) (g₁ g₂ : ℝ → ℝ) (x y : ℝ) : ℝ :=
  β * terminal 1 a₁ g₁ x y + (1-β)*terminal 1 a₂ g₂ y x

theorem merger22_fair (β a₁ a₂ : ℝ) (g₁ g₂ : ℝ → ℝ) :
    qexpect (merger22 β a₁ a₂ g₁ g₂) = 19 := by
  norm_num [qexpect, merger22, terminal]
  ring

/-- Non-domination for the exact family in Equation (22), even for arbitrary
real parameters and functions. Therefore all admissible betting parameters
and Borel stakes in the original question are covered. -/
theorem F0_not_dominated_by_merger22 (β a₁ a₂ : ℝ) (g₁ g₂ : ℝ → ℝ) :
    ¬ ∀ x y, 0 ≤ x → 0 ≤ y → F0 x y ≤ merger22 β a₁ a₂ g₁ g₂ x y := by
  apply F0_no_domination
  exact (merger22_fair β a₁ a₂ g₁ g₂).le

theorem F0_borel : Measurable (fun z : ℝ × ℝ => F0 z.1 z.2) := by
  unfold F0 payoff interp h0 h1 h2 h3 A B C
  fun_prop

theorem F0_nonnegative (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ F0 x y := by
  unfold F0
  exact div_nonneg (payoff_bounds hx hy).1 (by norm_num)

theorem F0_increasing_x (x x' y : ℝ) (hy : 0 ≤ y) (h : x ≤ x') :
    F0 x y ≤ F0 x' y := by
  unfold F0
  exact div_le_div_of_nonneg_right (payoff_monotone_left hy h) (by norm_num)

theorem F0_increasing_y (x y y' : ℝ) (hx : 0 ≤ x) (h : y ≤ y') :
    F0 x y ≤ F0 x y' := by
  unfold F0
  exact div_le_div_of_nonneg_right (payoff_monotone_right hx h) (by norm_num)

/-- A direct K=2, nonstrictly increasing counterexample to original Question 3.
The function is Borel on the real extension (thus also on the orthant);
validity handles arbitrary independent nonnegative integrable inputs;
domination fails for every Equation (22) parameter and stake function.
No claim of the stronger entire all-K theorem is made here. -/
theorem Q3_negative_K2 :
    ∃ F : ℝ → ℝ → ℝ,
      Measurable (fun z : ℝ × ℝ => F z.1 z.2) ∧
      (∀ x y, 0 ≤ x → 0 ≤ y → 0 ≤ F x y) ∧
      (∀ x x' y, 0 ≤ y → x ≤ x' → F x y ≤ F x' y) ∧
      (∀ x y y', 0 ≤ x → y ≤ y' → F x y ≤ F x y') ∧
      (∀ (X Y : Ω → ℝ), Measurable X → Measurable Y →
        Integrable X μ → Integrable Y μ → IndepFun X Y μ →
        (∀ᵐ ω ∂μ, 0 ≤ X ω) → (∀ᵐ ω ∂μ, 0 ≤ Y ω) →
        (∫ ω, X ω ∂μ) ≤ 1 → (∫ ω, Y ω ∂μ) ≤ 1 →
        Integrable (fun ω => F (X ω) (Y ω)) μ ∧
        (∫ ω, F (X ω) (Y ω) ∂μ) ≤ 1) ∧
      (∀ (β a₁ a₂ : ℝ) (g₁ g₂ : ℝ → ℝ),
        ¬ ∀ x y, 0 ≤ x → 0 ≤ y → F x y ≤ merger22 β a₁ a₂ g₁ g₂ x y) := by
  refine ⟨F0, F0_borel, F0_nonnegative, F0_increasing_x, F0_increasing_y, ?_, F0_not_dominated_by_merger22⟩
  intro X Y hX hY hXi hYi hi hx hy hm hn
  exact F0_valid X Y hX hY hXi hYi hi hx hy hm hn

set_option maxHeartbeats 1000000 in
/-- The explicit, fixed witness F0 produces an e-variable, for every
probability space independently of the space used to define strategies. -/
theorem F0_evariable (X Y : Ω → ℝ) (hX : Measurable X) (hY : Measurable Y)
    (hXi : Integrable X μ) (hYi : Integrable Y μ)
    (hi : IndepFun X Y μ) (hx : ∀ᵐ ω ∂μ, 0 ≤ X ω)
    (hy : ∀ᵐ ω ∂μ, 0 ≤ Y ω)
    (hm : ∫ ω, X ω ∂μ ≤ 1) (hn : ∫ ω, Y ω ∂μ ≤ 1) :
    Measurable (fun ω => F0 (X ω) (Y ω)) ∧
      (∀ᵐ ω ∂μ, 0 ≤ F0 (X ω) (Y ω)) ∧
      Integrable (fun ω => F0 (X ω) (Y ω)) μ ∧
      (∫ ω, F0 (X ω) (Y ω) ∂μ) ≤ 1 := by
  have hv := F0_valid X Y hX hY hXi hYi hi hx hy hm hn
  constructor
  · have hmXY : Measurable (fun ω : Ω => (X ω, Y ω)) := hX.prodMk hY
    exact Measurable.comp (g := fun z : ℝ × ℝ => F0 z.1 z.2) (f := fun ω : Ω => (X ω, Y ω)) F0_borel hmXY
  constructor
  · exact (hx.and hy).mono (fun ω h => F0_nonnegative (X ω) (Y ω) h.1 h.2)
  · exact hv

/-- Universal validity requirement, for a single fixed function. -/
def IEValidTwo (F : ℝ → ℝ → ℝ) : Prop :=
  ∀ (Ω' : Type u) [MeasurableSpace Ω'] (ν : Measure Ω') [IsProbabilityMeasure ν]
    (X Y : Ω' → ℝ), Measurable X → Measurable Y →
    Integrable X ν → Integrable Y ν → IndepFun X Y ν →
    (∀ᵐ ω ∂ν, 0 ≤ X ω) → (∀ᵐ ω ∂ν, 0 ≤ Y ω) →
    (∫ ω, X ω ∂ν) ≤ 1 → (∫ ω, Y ω ∂ν) ≤ 1 →
    Measurable (fun ω => F (X ω) (Y ω)) ∧
    (∀ᵐ ω ∂ν, 0 ≤ F (X ω) (Y ω)) ∧
    Integrable (fun ω => F (X ω) (Y ω)) ν ∧
    (∫ ω, F (X ω) (Y ω) ∂ν) ≤ 1

theorem F0_valid_universal : IEValidTwo.{u} F0 := @F0_evariable

/-- One explicit function for all spaces; no dependence on the probability
space; no generalized martingale merger (22) dominates it. -/
theorem Q3_negative_K2_universal_final :
    ∃ F : ℝ → ℝ → ℝ,
      Measurable (fun z : ℝ × ℝ => F z.1 z.2) ∧
      (∀ x y, 0 ≤ x → 0 ≤ y → 0 ≤ F x y) ∧
      (∀ x x' y, 0 ≤ y → x ≤ x' → F x y ≤ F x' y) ∧
      (∀ x y y', 0 ≤ x → y ≤ y' → F x y ≤ F x y') ∧
      IEValidTwo.{u} F ∧
      (∀ (β a₁ a₂ : ℝ) (g₁ g₂ : ℝ → ℝ),
        ¬ ∀ x y, 0 ≤ x → 0 ≤ y → F x y ≤ merger22 β a₁ a₂ g₁ g₂ x y) := by
  exact ⟨F0, F0_borel, F0_nonnegative, F0_increasing_x, F0_increasing_y,
    F0_valid_universal, F0_not_dominated_by_merger22⟩

#print axioms F0_evariable
#print axioms F0_valid_universal
#print axioms Q3_negative_K2_universal_final

#print axioms merger22_fair
#print axioms F0_not_dominated_by_merger22
#print axioms F0_borel
#print axioms F0_nonnegative
#print axioms F0_increasing_x
#print axioms F0_increasing_y
#print axioms Q3_negative_K2

#print axioms qexpect_sum
#print axioms terminal_bound
#print axioms choice_bound
#print axioms pts_bounds
#print axioms mixture_fair
#print axioms F0_not_dominated_by_mixture
end
end Q3Counterexample
