import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace ContinuousGrid
noncomputable section

def A (x : ℝ) : ℝ := min (2*x) 1
def B (x : ℝ) : ℝ := max 0 (min (x-1/2) 1)
def C (x : ℝ) : ℝ := max 0 (min (2*x-3) 1)

def h0 (x : ℝ) : ℝ := 1-A x
def h1 (x : ℝ) : ℝ := A x-B x
def h2 (x : ℝ) : ℝ := B x-C x
def h3 (x : ℝ) : ℝ := C x

/-- Cumulative hat weights are monotone in the argument. -/
theorem cum_monotone {x y : ℝ} (h : x≤y) :
    A x≤A y ∧ B x≤B y ∧ C x≤C y := by
  unfold A B C
  exact ⟨min_le_min (by linarith) le_rfl,
    max_le_max le_rfl (min_le_min (by linarith) le_rfl),
    max_le_max le_rfl (min_le_min (by linarith) le_rfl)⟩

/-- Coordinates are equivalent to the capped neighbor-rounding kernel. -/
theorem hats_by_interval (x : ℝ) (hx : 0≤x) :
    (0≤h0 x ∧ 0≤h1 x ∧ 0≤h2 x ∧ 0≤h3 x) ∧
    h0 x+h1 x+h2 x+h3 x=1 ∧
    h1 x/2+3*h2 x/2+2*h3 x=min x 2 := by
  by_cases h₁ : x≤1/2
  · have ha : A x=2*x := min_eq_left (by linarith)
    have hb : B x=0 := by unfold B; rw [min_eq_left (by linarith), max_eq_left (by linarith)]
    have hc : C x=0 := by unfold C; rw [min_eq_left (by linarith), max_eq_left (by linarith)]
    unfold h0 h1 h2 h3
    rw [ha,hb,hc,min_eq_left (by linarith : x≤2)]
    constructor
    · exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    constructor <;> ring
  by_cases h₂ : x≤3/2
  · have ha : A x=1 := min_eq_right (by linarith)
    have hb : B x=x-1/2 := by unfold B; rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    have hc : C x=0 := by unfold C; rw [min_eq_left (by linarith), max_eq_left (by linarith)]
    unfold h0 h1 h2 h3
    rw [ha,hb,hc,min_eq_left (by linarith : x≤2)]
    constructor
    · exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    constructor <;> ring
  by_cases h₃ : x≤2
  · have ha : A x=1 := min_eq_right (by linarith)
    have hb : B x=1 := by unfold B; rw [min_eq_right (by linarith), max_eq_right (by norm_num)]
    have hc : C x=2*x-3 := by unfold C; rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    unfold h0 h1 h2 h3
    rw [ha,hb,hc,min_eq_left h₃]
    constructor
    · exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    constructor <;> ring
  · have ha : A x=1 := min_eq_right (by linarith)
    have hb : B x=1 := by unfold B; rw [min_eq_right (by linarith), max_eq_right (by norm_num)]
    have hc : C x=1 := by unfold C; rw [min_eq_right (by linarith), max_eq_right (by norm_num)]
    unfold h0 h1 h2 h3
    rw [ha,hb,hc,min_eq_right (by linarith : 2≤x)]
    norm_num

def interp (u v w z x : ℝ) : ℝ :=
    u*h0 x+v*h1 x+w*h2 x+z*h3 x

theorem interp_monotone {u v w z x y : ℝ}
    (hu : u≤v) (hv : v≤w) (hw : w≤z) (hxy : x≤y) :
    interp u v w z x≤interp u v w z y := by
  obtain ⟨ha,hb,hc⟩ := cum_monotone hxy
  have hform (t : ℝ) :
      interp u v w z t = u+(v-u)*A t+(w-v)*B t+(z-w)*C t := by
    unfold interp h0 h1 h2 h3
    ring
  rw [hform x, hform y]
  exact add_le_add (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hu)))
    (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hv)))
    (mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hw))

/-- Continuous bounded grid payoff with numerator 124 F₀. -/
def payoff (x y : ℝ) : ℝ :=
    interp (interp 18 27 81 126 y) (interp 27 72 126 135 y)
      (interp 81 126 162 207 y) (interp 126 135 207 216 y) x

theorem interp_order (u v w z U V W Z x : ℝ) (hx : 0≤x)
    (hu : u≤U) (hv : v≤V) (hw : w≤W) (hz : z≤Z) :
    interp u v w z x≤interp U V W Z x := by
  obtain ⟨⟨h0',h1',h2',h3'⟩,_,_⟩ := hats_by_interval x hx
  unfold interp
  exact add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right hu h0') (mul_le_mul_of_nonneg_right hv h1'))
    (mul_le_mul_of_nonneg_right hw h2')) (mul_le_mul_of_nonneg_right hz h3')

theorem payoff_monotone_left {x x' y : ℝ} (hy : 0≤y) (h : x≤x') :
    payoff x y≤payoff x' y := by
  unfold payoff
  apply interp_monotone (hxy := h)
  all_goals apply interp_order <;> first | exact hy | norm_num

theorem payoff_monotone_right {x y y' : ℝ} (hx : 0≤x) (h : y≤y') :
    payoff x y≤payoff x y' := by
  unfold payoff
  apply interp_order (hx := hx)
  all_goals apply interp_monotone <;> first | exact h | norm_num

theorem interp_const (u x : ℝ) : interp u u u u x=u := by
  unfold interp h0 h1 h2 h3
  ring

theorem payoff_bounds {x y : ℝ} (hx : 0≤x) (hy : 0≤y) :
    0≤payoff x y ∧ payoff x y≤216 := by
  have lo (u v w z : ℝ) (hu : 0≤u) (hv : 0≤v) (hw : 0≤w) (hz : 0≤z) :
      0≤interp u v w z y := by
    rw [← interp_const 0 y]
    exact interp_order 0 0 0 0 u v w z y hy hu hv hw hz
  have hi (u v w z : ℝ) (hu : u≤216) (hv : v≤216)
      (hw : w≤216) (hz : z≤216) : interp u v w z y≤216 := by
    rw [← interp_const 216 y]
    exact interp_order u v w z 216 216 216 216 y hy hu hv hw hz
  constructor
  · unfold payoff
    rw [← interp_const 0 x]
    apply interp_order _ _ _ _ _ _ _ _ x hx
    all_goals apply lo <;> norm_num
  · calc
      payoff x y ≤ interp 216 216 216 216 x := by
        unfold payoff
        apply interp_order _ _ _ _ _ _ _ _ x hx
        all_goals apply hi <;> norm_num
      _ = 216 := interp_const 216 x

/-- Candidate merger on the nonnegative orthant, before analytic smoothing. -/
def F0 (x y : ℝ) : ℝ := payoff x y /124

def witnessSum (M : ℝ → ℝ → ℝ) : ℝ :=
  M 0 0 + M 0 2 + 4*M (1/2) (1/2) + 4*M (1/2) (3/2) +
  4*M (3/2) (1/2) + 2*M (3/2) 2 + M 2 0 + 2*M 2 (3/2)

theorem F0_witness : witnessSum F0 = 19*(63/62) := by
  norm_num [witnessSum,F0,payoff,interp,h0,h1,h2,h3,A,B,C,min_def,max_def]

/-- No function with Q expectation ≤1 dominates the constructed continuous F₀
on the nonnegative orthant. This includes each strategy and its mixtures once
their fair expectation has been established. -/
theorem F0_no_domination (M : ℝ → ℝ → ℝ) (hM : witnessSum M≤19) :
    ¬ (∀ x y : ℝ, 0≤x → 0≤y → F0 x y≤M x y) := by
  intro h
  have h00 := h 0 0 (by norm_num) (by norm_num)
  have h02 := h 0 2 (by norm_num) (by norm_num)
  have h11 := h (1/2) (1/2) (by norm_num) (by norm_num)
  have h12 := h (1/2) (3/2) (by norm_num) (by norm_num)
  have h21 := h (3/2) (1/2) (by norm_num) (by norm_num)
  have h23 := h (3/2) 2 (by norm_num) (by norm_num)
  have h30 := h 2 0 (by norm_num) (by norm_num)
  have h32 := h 2 (3/2) (by norm_num) (by norm_num)
  have hF := F0_witness
  unfold witnessSum at hF hM
  linarith

end
#print axioms cum_monotone
#print axioms hats_by_interval
#print axioms interp_monotone
#print axioms interp_order
#print axioms payoff_monotone_left
#print axioms payoff_monotone_right
#print axioms interp_const
#print axioms payoff_bounds
#print axioms F0_witness
#print axioms F0_no_domination
end ContinuousGrid
