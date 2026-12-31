import Mathlib.Probability.Integration
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import ContinuousGrid
import GridValidity

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace P6ProbabilityGrid
noncomputable section
open ContinuousGrid

def hat (i : Fin 4) : ℝ → ℝ := ![h0,h1,h2,h3] i

theorem measurable_h0 : Measurable h0 := by
  unfold h0 A
  exact measurable_const.sub ((measurable_const.mul measurable_id).min measurable_const)

theorem measurable_h1 : Measurable h1 := by
  unfold h1 A B
  exact ((measurable_const.mul measurable_id).min measurable_const).sub
    (measurable_const.max ((measurable_id.sub measurable_const).min measurable_const))

theorem measurable_h2 : Measurable h2 := by
  unfold h2 B C
  exact (measurable_const.max ((measurable_id.sub measurable_const).min measurable_const)).sub
    (measurable_const.max (((measurable_const.mul measurable_id).sub measurable_const).min measurable_const))

theorem measurable_h3 : Measurable h3 := by
  unfold h3 C
  exact measurable_const.max (((measurable_const.mul measurable_id).sub measurable_const).min measurable_const)

theorem measurable_hat (i : Fin 4) : Measurable (hat i) := by
  fin_cases i
  · exact measurable_h0
  · exact measurable_h1
  · exact measurable_h2
  · exact measurable_h3

theorem hat_bounds (i : Fin 4) (x : ℝ) (hx : 0 ≤ x) : 0 ≤ hat i x ∧ hat i x ≤ 1 := by
  obtain ⟨⟨h₀,h₁,h₂,h₃⟩,hmass,_⟩ := hats_by_interval x hx
  fin_cases i
  · change 0 ≤ h0 x ∧ h0 x ≤ 1
    constructor <;> linarith
  · change 0 ≤ h1 x ∧ h1 x ≤ 1
    constructor <;> linarith
  · change 0 ≤ h2 x ∧ h2 x ≤ 1
    constructor <;> linarith
  · change 0 ≤ h3 x ∧ h3 x ≤ 1
    constructor <;> linarith

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def marginal (X : Ω → ℝ) (i : Fin 4) : ℝ := ∫ ω, hat i (X ω) ∂μ

theorem hat_integrable (X : Ω → ℝ) (hX : Measurable X)
    (hx : ∀ᵐ ω ∂μ, 0 ≤ X ω) (i : Fin 4) :
    Integrable (fun ω => hat i (X ω)) μ := by
  apply (integrable_const (1 : ℝ)).mono
  · exact ((measurable_hat i).comp hX).aestronglyMeasurable
  · filter_upwards [hx] with ω hω
    obtain ⟨hn,hu⟩ := hat_bounds i (X ω) hω
    simpa [Real.norm_eq_abs, abs_of_nonneg hn] using hu

theorem marginal_nonneg (X : Ω → ℝ) (hx : ∀ᵐ ω ∂μ, 0 ≤ X ω) (i : Fin 4) :
    0 ≤ marginal (μ := μ) X i := by
  unfold marginal
  apply integral_nonneg_of_ae
  filter_upwards [hx] with ω hω
  exact (hat_bounds i _ hω).1

theorem marginal_mass (X : Ω → ℝ) (hX : Measurable X)
    (hx : ∀ᵐ ω ∂μ, 0 ≤ X ω) :
    marginal (μ := μ) X 0 + marginal (μ := μ) X 1 + marginal (μ := μ) X 2 + marginal (μ := μ) X 3 = 1 := by
  unfold marginal
  rw [← integral_add (hat_integrable X hX hx 0) (hat_integrable X hX hx 1)]
  have h01 : Integrable (fun ω => hat 0 (X ω) + hat 1 (X ω)) μ :=
    (hat_integrable X hX hx 0).add (hat_integrable X hX hx 1)
  have h012 : Integrable (fun ω => hat 0 (X ω) + hat 1 (X ω) + hat 2 (X ω)) μ :=
    h01.add (hat_integrable X hX hx 2)
  rw [← integral_add h01 (hat_integrable X hX hx 2)]
  rw [← integral_add h012 (hat_integrable X hX hx 3)]
  calc
    _ = ∫ ω, (1 : ℝ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hx] with ω hω
      change h0 (X ω) + h1 (X ω) + h2 (X ω) + h3 (X ω) = 1
      exact (hats_by_interval (X ω) hω).2.1
    _ = 1 := by simp

theorem marginal_submean (X : Ω → ℝ) (hX : Measurable X)
    (hXi : Integrable X μ) (hx : ∀ᵐ ω ∂μ, 0 ≤ X ω)
    (hmean : ∫ ω, X ω ∂μ ≤ 1) :
    marginal (μ := μ) X 1 / 2 + 3 * marginal (μ := μ) X 2 / 2 + 2 * marginal (μ := μ) X 3 ≤ 1 := by
  have hb := hat_integrable X hX hx 1
  have hc := hat_integrable X hX hx 2
  have hd := hat_integrable X hX hx 3
  unfold marginal
  have hbb := hb.const_mul (1/2 : ℝ)
  have hcc := hc.const_mul (3/2 : ℝ)
  have hdd := hd.const_mul (2 : ℝ)
  have hm : (∫ ω, (1/2 : ℝ) * hat 1 (X ω) + (3/2 : ℝ) * hat 2 (X ω) +
          2 * hat 3 (X ω) ∂μ) ≤ ∫ ω, X ω ∂μ := by
    apply integral_mono_ae ((hbb.add hcc).add hdd) hXi
    filter_upwards [hx] with ω hω
    have H := (hats_by_interval (X ω) hω).2.2
    change (1/2 : ℝ) * h1 (X ω) + (3/2 : ℝ) * h2 (X ω) + 2 * h3 (X ω) ≤ X ω
    have := min_le_left (X ω) (2 : ℝ)
    linarith
  have hbc : Integrable (fun ω => (1/2 : ℝ) * hat 1 (X ω) + (3/2 : ℝ) * hat 2 (X ω)) μ :=
    hbb.add hcc
  rw [integral_add hbc hdd, integral_add hbb hcc,
    integral_const_mul, integral_const_mul, integral_const_mul] at hm
  linarith

theorem hat_product_integrable (X Y : Ω → ℝ) (hX : Measurable X) (hY : Measurable Y)
    (hx : ∀ᵐ ω ∂μ, 0 ≤ X ω) (hy : ∀ᵐ ω ∂μ, 0 ≤ Y ω) (i j : Fin 4) :
    Integrable (fun ω => hat i (X ω) * hat j (Y ω)) μ := by
  apply (integrable_const (1 : ℝ)).mono
  · exact (((measurable_hat i).comp hX).mul ((measurable_hat j).comp hY)).aestronglyMeasurable
  · filter_upwards [hx,hy] with ω hω kω
    obtain ⟨hn,hu⟩ := hat_bounds i (X ω) hω
    obtain ⟨kn,ku⟩ := hat_bounds j (Y ω) kω
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hn kn)]
    simpa using mul_le_one₀ hu kn ku

theorem integral_hat_product (X Y : Ω → ℝ) (hX : Measurable X) (hY : Measurable Y)
    (hXY : IndepFun X Y μ) (hx : ∀ᵐ ω ∂μ, 0 ≤ X ω)
    (hy : ∀ᵐ ω ∂μ, 0 ≤ Y ω) (i j : Fin 4) :
    (∫ ω, hat i (X ω) * hat j (Y ω) ∂μ) =
      marginal (μ := μ) X i * marginal (μ := μ) Y j := by
  exact (hXY.comp (measurable_hat i) (measurable_hat j)).integral_mul_of_integrable
    (hat_integrable X hX hx i) (hat_integrable Y hY hy j)

/-- Grid payoff entries, indexed by the four points 0, 1/2, 3/2, 2. -/
def grid (i j : Fin 4) : ℝ :=
  ![![18,27,81,126], ![27,72,126,135], ![81,126,162,207], ![126,135,207,216]] i j

theorem payoff_sum (x y : ℝ) :
    payoff x y = ∑ i : Fin 4, ∑ j : Fin 4, grid i j * (hat i x * hat j y) := by
  simp [payoff, interp, grid, hat, Fin.sum_univ_succ]
  ring

theorem payoff_integrable (X Y : Ω → ℝ) (hX : Measurable X) (hY : Measurable Y)
    (hx : ∀ᵐ ω ∂μ, 0 ≤ X ω) (hy : ∀ᵐ ω ∂μ, 0 ≤ Y ω) :
    Integrable (fun ω => payoff (X ω) (Y ω)) μ := by
  have H : ∀ i j : Fin 4, Integrable (fun ω => grid i j * (hat i (X ω) * hat j (Y ω))) μ :=
    fun i j => (hat_product_integrable X Y hX hY hx hy i j).const_mul (grid i j)
  have S : Integrable (fun ω => ∑ i : Fin 4, ∑ j : Fin 4,
    grid i j * (hat i (X ω) * hat j (Y ω))) μ := by
    apply integrable_finset_sum
    intro i _
    apply integrable_finset_sum
    intro j _
    exact H i j
  apply S.congr
  exact ae_of_all _ (fun ω => (payoff_sum (X ω) (Y ω)).symm)

theorem integral_payoff (X Y : Ω → ℝ) (hX : Measurable X) (hY : Measurable Y)
    (hXY : IndepFun X Y μ) (hx : ∀ᵐ ω ∂μ, 0 ≤ X ω)
    (hy : ∀ᵐ ω ∂μ, 0 ≤ Y ω) :
    (∫ ω, payoff (X ω) (Y ω) ∂μ) =
      ∑ i : Fin 4, ∑ j : Fin 4,
        grid i j * (marginal (μ := μ) X i * marginal (μ := μ) Y j) := by
  have H : ∀ i j : Fin 4, Integrable (fun ω => grid i j * (hat i (X ω) * hat j (Y ω))) μ :=
    fun i j => (hat_product_integrable X Y hX hY hx hy i j).const_mul (grid i j)
  have H' : ∀ i : Fin 4, Integrable (fun ω => ∑ j : Fin 4,
    grid i j * (hat i (X ω) * hat j (Y ω))) μ := by
    intro i
    apply integrable_finset_sum
    intro j _
    exact H i j
  simp_rw [payoff_sum]
  rw [integral_finset_sum _ (fun i _ => H' i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finset_sum _ (fun j _ => H i j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul, integral_hat_product X Y hX hY hXY hx hy i j]

/-- The continuous capped-interpolation candidate is valid on every probability
space for arbitrary measurable independent nonnegative integrable e-values. -/
theorem F0_valid (X Y : Ω → ℝ) (hX : Measurable X) (hY : Measurable Y)
    (hXi : Integrable X μ) (hYi : Integrable Y μ)
    (hXY : IndepFun X Y μ) (hx : ∀ᵐ ω ∂μ, 0 ≤ X ω)
    (hy : ∀ᵐ ω ∂μ, 0 ≤ Y ω)
    (hXm : ∫ ω, X ω ∂μ ≤ 1) (hYm : ∫ ω, Y ω ∂μ ≤ 1) :
    Integrable (fun ω => F0 (X ω) (Y ω)) μ ∧
      (∫ ω, F0 (X ω) (Y ω) ∂μ) ≤ 1 := by
  constructor
  · unfold F0
    exact (payoff_integrable X Y hX hY hx hy).div_const 124
  · have H := GridValidity.two_grid_payoff_submean
      (marginal (μ := μ) X 0) (marginal (μ := μ) X 1)
      (marginal (μ := μ) X 2) (marginal (μ := μ) X 3)
      (marginal (μ := μ) Y 0) (marginal (μ := μ) Y 1)
      (marginal (μ := μ) Y 2) (marginal (μ := μ) Y 3)
      (marginal_nonneg X hx 0) (marginal_nonneg X hx 1)
      (marginal_nonneg X hx 2) (marginal_nonneg X hx 3)
      (marginal_nonneg Y hy 0) (marginal_nonneg Y hy 1)
      (marginal_nonneg Y hy 2) (marginal_nonneg Y hy 3)
      (marginal_mass X hX hx) (marginal_submean X hX hXi hx hXm)
      (marginal_mass Y hY hy) (marginal_submean Y hY hYi hy hYm)
    unfold F0
    simp_rw [div_eq_mul_inv]
    rw [integral_mul_const, integral_payoff X Y hX hY hXY hx hy]
    simp [grid, Fin.sum_univ_succ] at *
    norm_num at *
    nlinarith only [H]

#print axioms measurable_hat
#print axioms hat_bounds
#print axioms hat_integrable
#print axioms marginal_nonneg
#print axioms marginal_mass
#print axioms marginal_submean
#print axioms hat_product_integrable
#print axioms integral_hat_product
#print axioms payoff_sum
#print axioms payoff_integrable
#print axioms integral_payoff
#print axioms F0_valid

end
end P6ProbabilityGrid
