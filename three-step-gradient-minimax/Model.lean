import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module

set_option maxHeartbeats 500000
namespace R082
noncomputable section
open scoped RealInnerProductSpace
open Asymptotics Filter
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Standard first-order model for a convex differentiable objective with
one-Lipschitz gradient. We prove equivalence to the analytic conditions below. -/
def Model (f : E → ℝ) (g : E → E) : Prop :=
  ∀ x y, 0 ≤ f y - f x - ⟪g x, y-x⟫ ∧
          f y - f x - ⟪g x, y-x⟫ ≤ ‖y-x‖^2/2

def Analytic (f : E → ℝ) (g : E → E) : Prop :=
  ConvexOn ℝ Set.univ f ∧ (∀ x, HasFDerivAt f (innerSL ℝ (g x)) x) ∧ LipschitzWith 1 g

theorem interpolation {f : E → ℝ} {g : E → E} (h : Model f g) (x y : E) :
    0 ≤ f y - f x - ⟪g x,y-x⟫ - ‖g y-g x‖^2/2 := by
  let z := y-(g y-g x)
  have hz : z-y = -(g y-g x) := by dsimp [z]; abel
  have hz' : z-x = (y-x)-(g y-g x) := by dsimp [z]; abel
  have h1 := (h x z).1
  have h2 := (h y z).2
  rw [hz'] at h1
  rw [hz, norm_neg] at h2
  simp only [inner_sub_right, inner_neg_right, ←real_inner_self_eq_norm_sq, inner_sub_left] at h1 h2 ⊢
  rw [real_inner_comm (g x) (g y)] at h2 ⊢
  linarith only [h1,h2]

theorem model_differentiable {f : E → ℝ} {g : E → E} (h : Model f g) (x : E) :
    HasFDerivAt f (innerSL ℝ (g x)) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  apply IsBigO.trans_isLittleO _ (isLittleO_norm_pow_id (by norm_num : 1 < 2))
  apply isBigO_of_le
  intro z
  have hm := h x (x+z)
  have hz : x+z-x=z := by abel
  rw [hz] at hm
  rw [innerSL_apply, Real.norm_eq_abs, abs_of_nonneg hm.1, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  nlinarith only [hm.2, sq_nonneg ‖z‖]

theorem model_convex {f : E → ℝ} {g : E → E} (h : Model f g) :
    ConvexOn ℝ Set.univ f := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  let z := a • x+b • y
  have h1 := (h z x).1
  have h2 := (h z y).1
  have h3 := mul_nonneg ha h1
  have h4 := mul_nonneg hb h2
  have haux : a*⟪g z,x-z⟫ + b*⟪g z,y-z⟫ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right]
    have he : a • (x-z)+b • (y-z)=0 := by
      calc
        _ = (a • x+b • y) - (a+b) • z := by rw [add_smul]; module
        _ = 0 := by change z - (a+b) • z = 0; rw [hab,one_smul,sub_self]
    simp [he]
  have hval : a*f z+b*f z=f z := by rw [← add_mul,hab,one_mul]
  change f z ≤ a*f x+b*f y
  nlinarith only [h3,h4,haux,hval]

theorem model_lipschitz {f : E → ℝ} {g : E → E} (h : Model f g) :
    LipschitzWith 1 g := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one,one_mul,dist_eq_norm]
  have hxy := interpolation h x y
  have hyx := interpolation h y x
  have hyxv : y-x = -(x-y) := by abel
  have hg : g y-g x = -(g x-g y) := by abel
  rw [hyxv,hg,norm_neg,inner_neg_right] at hxy
  have hi := real_inner_le_norm (g x-g y) (x-y)
  rw [inner_sub_left] at hi
  have hs : ‖g x-g y‖^2 ≤ ‖g x-g y‖*‖x-y‖ := by linarith only [hxy,hyx,hi]
  by_contra! hn
  have hp := mul_pos (lt_of_le_of_lt (norm_nonneg _) hn) (sub_pos.mpr hn)
  nlinarith only [hp,hs]

theorem model_to_analytic {f : E → ℝ} {g : E → E} (h : Model f g) :
    Analytic f g :=
  ⟨model_convex h, model_differentiable h, model_lipschitz h⟩

theorem analytic_to_model {f : E → ℝ} {g : E → E} (h : Analytic f g) : Model f g := by
  obtain ⟨hconv,hder,hlip⟩ := h
  intro x y
  let v := y-x
  let p : ℝ → E := fun s => x+s • v
  let F : ℝ → ℝ := f ∘ p
  have hAt (s : ℝ) : HasDerivAt F ⟪g (p s),v⟫ s := by
    have hp : HasDerivAt p v s := by
      have hh := ((hasDerivAt_id s).smul_const v).const_add x
      simpa [p,id] using hh
    simpa [F,innerSL_apply] using (hder (p s)).comp_hasDerivAt s hp
  have hp0 : p 0=x := by simp [p]
  have hp1 : p 1=y := by dsimp [p,v]; module
  have hF0 : F 0=f x := by simp [F,hp0]
  have hF1 : F 1=f y := by simp [F,hp1]
  have hcF : ConvexOn ℝ Set.univ F := by
    refine ⟨convex_univ, ?_⟩
    intro s _ u _ a b ha hb hab
    have hc := hconv.2 (Set.mem_univ (p s)) (Set.mem_univ (p u)) ha hb hab
    have he : p (a • s+b • u) = a • p s+b • p u := by
      dsimp [p]
      simp only [smul_eq_mul, add_smul, smul_add, smul_smul]
      calc
        _ = (a+b) • x + (a*s) • v + (b*u) • v := by rw [hab,one_smul]; abel
        _ = _ := by rw [add_smul]; abel
    change f (p (a • s+b • u)) ≤ a • f (p s)+b • f (p u)
    rwa [he]
  constructor
  · have hlower := hcF.le_slope_of_hasDerivAt (Set.mem_univ (0:ℝ)) (Set.mem_univ (1:ℝ)) zero_lt_one (hAt 0)
    rw [hp0] at hlower
    simp [slope,hF0,hF1] at hlower
    dsimp [v] at hlower
    linarith
  · let q : ℝ → ℝ := fun s => F s - s*⟪g x,v⟫ - (s*s)/2*‖v‖^2
    have hq (s : ℝ) : HasDerivAt q (⟪g (p s),v⟫ - ⟪g x,v⟫ - s*‖v‖^2) s := by
      have h1 := (hasDerivAt_id s).mul_const ⟪g x,v⟫
      have h2 := (((hasDerivAt_id s).mul (hasDerivAt_id s)).mul_const (1/2:ℝ)).mul_const (‖v‖^2)
      convert (hAt s).sub h1 |>.sub h2 using 1
      · funext z; simp [q,id]; ring <;> simp
      · simp [id]; ring <;> simp
    have hanti : AntitoneOn q (Set.Icc 0 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      · exact (continuous_iff_continuousAt.mpr (fun s => (hq s).continuousAt)).continuousOn
      · exact (fun s _ => (hq s).differentiableAt.differentiableWithinAt)
      · intro s hs
        have hs0 : 0≤s := (interior_subset hs).1
        rw [(hq s).deriv, ← inner_sub_left]
        have H := real_inner_le_norm (g (p s)-g x) v
        have hL := (lipschitzWith_iff_dist_le_mul.mp hlip) (p s) x
        simp only [NNReal.coe_one,one_mul,dist_eq_norm] at hL
        have hpx : p s-x=s • v := by dsimp[p]; abel
        rw [hpx,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs0] at hL
        have hh := mul_le_mul_of_nonneg_right hL (norm_nonneg v)
        nlinarith only [H,hh]
    have hq10 := hanti (by simp : (0:ℝ) ∈ Set.Icc 0 1) (by simp : (1:ℝ) ∈ Set.Icc 0 1) zero_le_one
    dsimp [q] at hq10
    simp only [zero_mul,mul_zero,zero_div,sub_zero,one_mul,hF0,hF1] at hq10
    dsimp [v] at hq10
    linarith only [hq10]

theorem model_iff_analytic {f : E → ℝ} {g : E → E} : Model f g ↔ Analytic f g :=
  ⟨model_to_analytic, analytic_to_model⟩

theorem grad_at_min {f : E → ℝ} {g : E → E} (h : Model f g) {xm : E} (hm : ∀ x, f xm ≤ f x) :
    g xm = 0 := by
  let z := xm-g xm
  have hz : z-xm = -g xm := by dsimp[z]; abel
  have hh := (h xm z).2
  rw [hz,norm_neg,inner_neg_right,real_inner_self_eq_norm_sq] at hh
  have h0 := hm z
  have hnorm : ‖g xm‖ = 0 := by
    nlinarith only [hh,h0,sq_nonneg ‖g xm‖]
  exact norm_eq_zero.mp hnorm
end
end R082