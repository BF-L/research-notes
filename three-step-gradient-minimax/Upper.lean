import R082
import Witness

set_option maxHeartbeats 1200000
namespace R082
noncomputable section
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Q (f : E → ℝ) (g : E → E) (x y : E) := f x-f y-⟪g y,x-y⟫-‖g x-g y‖^2/2

theorem Q_nonneg {f : E → ℝ} {g : E → E} (h : Model f g) (x y : E) : 0≤Q f g x y :=
  interpolation h y x

/-- The seven interpolation inequalities with their weights. -/
theorem certificate (r : ℝ) (hr : r^2=2) (f0 f1 f2 f3 : ℝ) (g0 g1 g2 g3 : E) :
    2*(f0-f1-⟪g1,(3/2:ℝ) • g0⟫-‖g0-g1‖^2/2) +
      (f1-f0-⟪g0,-((3/2:ℝ) • g0)⟫-‖g1-g0‖^2/2) +
      r*(f1-f2-⟪g2,(1+r) • g1⟫-‖g1-g2‖^2/2) +
      (f1-f3-⟪g3,(1+r) • g1+r • g2⟫-‖g1-g3‖^2/2) +
      r*(f3-f1-⟪g1,-((1+r) • g1+r • g2)⟫-‖g3-g1‖^2/2) +
      (2+2*r)*(f2-f3-⟪g3,r • g2⟫-‖g2-g3‖^2/2) +
      (2+r)*(f3-f2-⟪g2,-(r • g2)⟫-‖g3-g2‖^2/2) =
      f0-f3-((5+4*r)/2)*‖g3‖^2 := by
  simp only [← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,inner_add_right,
    inner_neg_right,real_inner_smul_right,real_inner_comm g0 g1,real_inner_comm g0 g2,
    real_inner_comm g0 g3,real_inner_comm g1 g2,real_inner_comm g1 g3,real_inner_comm g2 g3]
  ring_nf
  simp only [hr]
  ring

theorem candidate_upper {r : ℝ} (hr : 0<r) (hrs : r^2=2) :
    Bound E (3/2) (1+r) r (eta r) := by
  intro f g xm x0 han hmin hpos
  have hm := analytic_to_model han
  let x1 := step g (3/2) x0
  let x2 := step g (1+r) x1
  let x3 := step g r x2
  have h01 : x0-x1=(3/2:ℝ) • g x0 := by dsimp [x1,step]; abel
  have h10 : x1-x0=-((3/2:ℝ) • g x0) := by dsimp [x1,step]; abel
  have h12 : x1-x2=(1+r) • g x1 := by dsimp [x2,step]; abel
  have h23 : x2-x3=r • g x2 := by dsimp [x3,step]; abel
  have h32 : x3-x2=-(r • g x2) := by dsimp [x3,step]; abel
  have h13 : x1-x3=(1+r) • g x1+r • g x2 := by
    calc
      x1-x3=(x1-x2)+(x2-x3) := by abel
      _ = _ := by rw [h12,h23]
  have h31 : x3-x1=-((1+r) • g x1+r • g x2) := by rw [← h13]; abel
  have hsum : 2*Q f g x0 x1 + Q f g x1 x0 + r*Q f g x1 x2 +
      Q f g x1 x3 + r*Q f g x3 x1 + (2+2*r)*Q f g x2 x3 + (2+r)*Q f g x3 x2 =
      f x0-f x3-((5+4*r)/2)*‖g x3‖^2 := by
    unfold Q
    rw [h01,h10,h12,h13,h31,h23,h32]
    exact certificate r hrs _ _ _ _ _ _ _ _
  have hq01 := Q_nonneg hm x0 x1
  have hq10 := Q_nonneg hm x1 x0
  have hq12 := Q_nonneg hm x1 x2
  have hq13 := Q_nonneg hm x1 x3
  have hq31 := Q_nonneg hm x3 x1
  have hq23 := Q_nonneg hm x2 x3
  have hq32 := Q_nonneg hm x3 x2
  have hweighted : 0≤2*Q f g x0 x1 + Q f g x1 x0 + r*Q f g x1 x2 +
      Q f g x1 x3 + r*Q f g x3 x1 + (2+2*r)*Q f g x2 x3 + (2+r)*Q f g x3 x2 := by
    have z1 := mul_nonneg (by norm_num : (0:ℝ)≤2) hq01
    have z2 := mul_nonneg hr.le hq12
    have z3 := mul_nonneg hr.le hq31
    have z4 := mul_nonneg (show 0≤2+2*r by linarith) hq23
    have z5 := mul_nonneg (show 0≤2+r by linarith) hq32
    linarith only [z1,hq10,z2,hq13,z3,z4,z5]
  rw [hsum] at hweighted
  have hx := grad_at_min hm hmin
  have hinter := interpolation hm xm x3
  rw [hx,inner_zero_left,sub_zero,sub_zero] at hinter
  have hfin : (6+4*r)*‖g x3‖^2 ≤ 2*(f x0-f xm) := by linarith only [hweighted,hinter]
  have hη : 0≤eta r := by unfold eta; exact sq_nonneg _
  have hok := mul_le_mul_of_nonneg_left hfin hη
  rw [← mul_assoc,eta_identity hr hrs,one_mul] at hok
  change ‖g x3‖^2 ≤ eta r*(2*(f x0-f xm))
  exact hok

theorem candidate_attainment [Nontrivial E] {r : ℝ} (hr : 0<r) (hs : r^2=2) :
    ∃ (f : E → ℝ) (g : E → E) (xm x0 : E), Analytic f g ∧
      (∀ x, f xm≤f x) ∧ f xm < f x0 ∧
      ‖g (run3 g (3/2) (1+r) r x0)‖^2 = eta r*(2*(f x0-f xm)) := by
  obtain ⟨e,he⟩ := exists_norm_eq E (by norm_num : (0:ℝ)≤1)
  refine ⟨liftF e qF, liftG e qG, 0, (1:ℝ) • e,
    model_to_analytic (liftModel qModel he), ?_, ?_, ?_⟩
  · intro x
    simpa [liftF] using q_min ⟪e,x⟫
  · simp [liftF,axis_inner he,qF,real_inner_self_eq_norm_sq,he]
  · rw [axis_run he]
    simp [liftF,liftG,axis_inner he,norm_smul,Real.norm_eq_abs,he,sq_abs,qF,real_inner_self_eq_norm_sq]
    unfold srun3 sstep qG eta t
    ring_nf
    have hs3 := congrArg (fun x : ℝ => r*x) hs
    have hs4 := congrArg (fun x : ℝ => r^2*x) hs
    nlinarith only [hs,hs3,hs4]

theorem lower_unique [Nontrivial E] {r a b c : ℝ}
    (hr : 0<r) (hs : r^2=2) (ha : 0≤a) (hb : r≤b) (hc : r≤c)
    (h : Bound E a b c (eta r)) : a=3/2 ∧ b=1+r ∧ c=r := by
  have hR := root_bounds hr hs
  apply witness_forces hr hs ha hb hc
  · exact huber_ratio h ha (by linarith) (by linarith)
  · exact quadratic_ratio h
  · exact one_ratio h ha (by linarith)
  · intro ha2
    exact reverse_ratio h ha2 (by linarith) (by linarith)
  · intro h1 h2 h3
    rw [h1,h2,h3] at h
    exact swap_ratio h hr

/-- Complete restricted-domain minimax statement: a universal bound of eta
holds iff the prescribed three steps coincide with the unique optimizer.
An admissible quadratic attains eta, so no smaller uniform bound exists. -/
theorem exact_minimax [Nontrivial E] {r : ℝ} (hr : 0<r) (hs : r^2=2) :
    (∀ a b c : ℝ, 0≤a → r≤b → r≤c →
      (Bound E a b c (eta r) ↔ a=3/2 ∧ b=1+r ∧ c=r)) ∧
    (∃ (f : E → ℝ) (g : E → E) (xm x0 : E), Analytic f g ∧
      (∀ x, f xm≤f x) ∧ f xm<f x0 ∧
      ‖g (run3 g (3/2) (1+r) r x0)‖^2 = eta r*(2*(f x0-f xm))) := by
  refine ⟨?_,candidate_attainment hr hs⟩
  intro a b c ha hb hc
  constructor
  · exact lower_unique hr hs ha hb hc
  · rintro ⟨rfl,rfl,rfl⟩
    exact candidate_upper hr hs

theorem eta_eq {r : ℝ} (hr : 0<r) (hs : r^2=2) : eta r = 1/(6+4*r) :=
  (eq_div_iff (by linarith : 6+4*r≠0)).mpr (eta_identity hr hs)

theorem exact_sqrt2 [Nontrivial E] :
    (∀ a b c : ℝ, 0≤a → Real.sqrt 2≤b → Real.sqrt 2≤c →
      (Bound E a b c (1/(6+4*Real.sqrt 2)) ↔
        a=3/2 ∧ b=1+Real.sqrt 2 ∧ c=Real.sqrt 2)) ∧
    (∃ (f : E → ℝ) (g : E → E) (xm x0 : E), Analytic f g ∧
      (∀ x, f xm≤f x) ∧ f xm<f x0 ∧
      ‖g (run3 g (3/2) (1+Real.sqrt 2) (Real.sqrt 2) x0)‖^2 =
        (1/(6+4*Real.sqrt 2))*(2*(f x0-f xm))) := by
  have hr : 0<Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hs : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  simpa only [eta_eq hr hs] using (exact_minimax (E:=E) hr hs)

/-- Actual normalized terminal-gradient score set; the positive gap makes
the denominator nonzero. -/
def Scores (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a b c : ℝ) : Set ℝ :=
  {s | ∃ (f : E → ℝ) (g : E → E) (xm x0 : E), Analytic f g ∧
    (∀ x, f xm≤f x) ∧ f xm<f x0 ∧
    s=‖g (run3 g a b c x0)‖^2/(2*(f x0-f xm))}

theorem bound_iff_scores {a b c v : ℝ} :
    Bound E a b c v ↔ ∀ s ∈ Scores E a b c, s≤v := by
  constructor
  · intro H s hs
    rcases hs with ⟨f,g,xm,x0,ha,hm,hgap,rfl⟩
    exact (div_le_iff₀ (by linarith : 0<2*(f x0-f xm))).mpr (H f g xm x0 ha hm hgap)
  · intro H f g xm x0 ha hm hgap
    have h := H (‖g (run3 g a b c x0)‖^2/(2*(f x0-f xm))) ⟨f,g,xm,x0,ha,hm,hgap,rfl⟩
    exact (div_le_iff₀ (by linarith : 0<2*(f x0-f xm))).mp h

theorem candidate_isGreatest [Nontrivial E] {r : ℝ} (hr : 0<r) (hs : r^2=2) :
    IsGreatest (Scores E (3/2) (1+r) r) (eta r) := by
  obtain ⟨f,g,xm,x0,ha,hm,hgap,hEq⟩ := candidate_attainment (E:=E) hr hs
  refine ⟨⟨f,g,xm,x0,ha,hm,hgap,?_⟩,?_⟩
  · exact (eq_div_iff (by linarith : 2*(f x0-f xm)≠0)).mpr hEq.symm
  · intro s hmem
    exact bound_iff_scores.mp (candidate_upper (E:=E) hr hs) s hmem

theorem other_steps_strict [Nontrivial E] {r a b c : ℝ} (hr : 0<r) (hs : r^2=2)
    (ha : 0≤a) (hb : r≤b) (hc : r≤c) (hne : ¬(a=3/2 ∧ b=1+r ∧ c=r)) :
    ∃ s ∈ Scores E a b c, eta r<s := by
  by_contra! h
  exact hne (lower_unique hr hs ha hb hc (bound_iff_scores.mpr h))

#print axioms R082.candidate_isGreatest
#print axioms R082.other_steps_strict

#print axioms R082.witness_forces
#print axioms R082.model_iff_analytic
#print axioms R082.certificate
#print axioms R082.candidate_attainment
#print axioms R082.exact_sqrt2
end
end R082