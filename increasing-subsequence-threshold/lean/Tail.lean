import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Filter
open scoped Topology
namespace R73.Analysis

noncomputable def bandScale (ρ k : ℝ) : ℝ := min (Real.sqrt ρ) (Real.sqrt (Real.sqrt k))

theorem bandLimits {ρ k : ℕ → ℝ} (hr : Tendsto ρ atTop atTop)
    (hk : Tendsto k atTop atTop) :
    let a := fun n => bandScale (ρ n) (k n)
    Tendsto a atTop atTop ∧
    Tendsto (fun n => a n / ρ n) atTop (𝓝 0) ∧
    Tendsto (fun n => a n / Real.sqrt (k n)) atTop (𝓝 0) ∧
    Tendsto (fun n => 1 / a n) atTop (𝓝 0) := by
  let a := fun n => bandScale (ρ n) (k n)
  have ha : Tendsto a atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [hr.eventually_ge_atTop (b^2), hk.eventually_ge_atTop (b^4)]
      with n hn hm
    exact le_min (Real.le_sqrt_of_sq_le hn)
      (Real.le_sqrt_of_sq_le (Real.le_sqrt_of_sq_le (by nlinarith : (b^2)^2 ≤ k n)))
  have hi : Tendsto (fun n => 1 / a n) atTop (𝓝 0) := by
    simpa [one_div] using ha.inv_tendsto_atTop
  have squeeze (f : ℕ → ℝ) (hf : ∀ᶠ n in atTop, a n ^ 2 ≤ f n) :
      Tendsto (fun n => a n / f n) atTop (𝓝 0) := by
    have hp := ha.eventually_gt_atTop 0
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi
    · filter_upwards [hp,hf] with n h h'
      exact div_nonneg h.le ((sq_nonneg _).trans h')
    · filter_upwards [hp,hf] with n h h'
      have hpos := (sq_pos_of_pos h).trans_le h'
      apply (div_le_div_iff₀ hpos h).2
      nlinarith
  refine ⟨ha, squeeze ρ ?_, squeeze (fun n => Real.sqrt (k n)) ?_, hi⟩
  · filter_upwards [hr.eventually_ge_atTop 0, ha.eventually_gt_atTop 0] with n h h'
    have hle : a n ≤ Real.sqrt (ρ n) := min_le_left _ _
    exact (pow_le_pow_left₀ h'.le hle 2).trans_eq (Real.sq_sqrt h)
  · filter_upwards [ha.eventually_gt_atTop 0] with n h
    have hle : a n ≤ Real.sqrt (Real.sqrt (k n)) := min_le_right _ _
    exact (pow_le_pow_left₀ h.le hle 2).trans_eq (Real.sq_sqrt (Real.sqrt_nonneg _))

theorem tailErrorLimits {ρ k N : ℕ → ℝ} (hr : Tendsto ρ atTop atTop)
    (hk : Tendsto k atTop atTop) (hN : Tendsto N atTop atTop) :
    let a := fun n => bandScale (ρ n) (k n)
    let v := fun n => 4*(a n/ρ n) + 6/(k n)^2
    Tendsto v atTop (𝓝 0) ∧ Tendsto (fun n =>
      16*v n + 4*(2*(a n/Real.sqrt (k n)) + 3/N n +
        1/(Real.sqrt 3 * a n))) atTop (𝓝 0) := by
  obtain ⟨_, h₁, h₂, h₃⟩ := bandLimits hr hk
  have hv := (h₁.const_mul 4).add ((hk.inv_tendsto_atTop.pow 2).const_mul 6)
  simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at hv
  constructor
  · simpa [div_eq_mul_inv] using hv
  · have ht := (hv.const_mul 16).add
      ((((h₂.const_mul 2).add (hN.inv_tendsto_atTop.const_mul 3)).add
        (h₃.const_mul (Real.sqrt 3)⁻¹)).const_mul 4)
    simpa [div_eq_mul_inv, mul_comm] using ht

end R73.Analysis
#print axioms R73.Analysis.bandLimits
#print axioms R73.Analysis.tailErrorLimits
