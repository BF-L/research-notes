import Model

set_option maxHeartbeats 500000
namespace R082
noncomputable section
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
def step (g : E → E) (h : ℝ) (x : E) := x-h • g x
def run3 (g : E → E) (a b c : ℝ) (x : E) := step g c (step g b (step g a x))
def Bound (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a b c v : ℝ) : Prop :=
  ∀ (f : E → ℝ) (g : E → E) (xm x0 : E), Analytic f g → (∀ x, f xm ≤ f x) →
    f xm < f x0 → ‖g (run3 g a b c x0)‖^2 ≤ v * (2*(f x0-f xm))

def ScalarModel (f g : ℝ → ℝ) : Prop :=
  ∀ x y, 0 ≤ f y - f x - g x *(y-x) ∧ f y - f x - g x *(y-x) ≤ (y-x)^2/2

def liftF (e : E) (f : ℝ → ℝ) (x : E) := f ⟪e,x⟫
def liftG (e : E) (g : ℝ → ℝ) (x : E) := g ⟪e,x⟫ • e

theorem liftModel {f g : ℝ → ℝ} (h : ScalarModel f g) {e : E} (he : ‖e‖=1) :
    Model (liftF e f) (liftG e g) := by
  intro x y
  have hxy := h ⟪e,x⟫ ⟪e,y⟫
  unfold liftF liftG
  rw [real_inner_smul_left,inner_sub_right]
  refine ⟨hxy.1, le_trans hxy.2 ?_⟩
  rw [← inner_sub_right]
  have hh := abs_real_inner_le_norm e (y-x)
  rw [he,one_mul] at hh
  have hm := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr hh
  rw [sq_abs] at hm
  linarith only [hm]

@[simp] theorem axis_inner {e : E} (he : ‖e‖=1) (s : ℝ) : ⟪e,s • e⟫ = s := by
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq,he]; norm_num

theorem axis_step {e : E} (he : ‖e‖=1) (g : ℝ → ℝ) (h x : ℝ) :
    step (liftG e g) h (x • e) = (x-h*g x) • e := by
  unfold step liftG
  rw [axis_inner he,smul_smul,sub_smul]

def sstep (g : ℝ → ℝ) (h x : ℝ) := x-h*g x
def srun3 (g : ℝ → ℝ) (a b c x : ℝ) := sstep g c (sstep g b (sstep g a x))

theorem axis_run {e : E} (he : ‖e‖=1) (g : ℝ → ℝ) (a b c x : ℝ) :
    run3 (liftG e g) a b c (x • e) = srun3 g a b c x • e := by
  unfold run3 srun3 sstep
  rw [axis_step he,axis_step he,axis_step he]

theorem scalar_bound [Nontrivial E] {a b c v : ℝ} (H : Bound E a b c v)
    {f g : ℝ → ℝ} (hf : ScalarModel f g) (hmin : ∀ x, f 0 ≤ f x)
    {x0 : ℝ} (hgap : f 0 < f x0) :
    (g (srun3 g a b c x0))^2 ≤ v *(2*(f x0-f 0)) := by
  obtain ⟨e,he⟩ := exists_norm_eq E (by norm_num : (0:ℝ)≤1)
  have hG := H (liftF e f) (liftG e g) (0 : E) (x0 • e)
    (model_to_analytic (liftModel hf he))
    (fun x => by simpa [liftF] using hmin ⟪e,x⟫)
    (by simpa [liftF,axis_inner he] using hgap)
  rw [axis_run he] at hG
  simpa [liftG,liftF,axis_inner he,norm_smul,Real.norm_eq_abs,he,sq_abs] using hG

def capF (u x : ℝ) := if x ≤ u then x^2/2 else u*x-u^2/2
def capG (u x : ℝ) := min x u

theorem capModel (u : ℝ) : ScalarModel (capF u) (capG u) := by
  intro x y
  by_cases hx : x≤u <;> by_cases hy : y≤u
  · simp only [capF,capG,if_pos hx,if_pos hy,min_eq_left hx]
    constructor <;> nlinarith only [sq_nonneg (y-x)]
  · have hy' : u<y := lt_of_not_ge hy
    simp only [capF,capG,if_pos hx,if_neg hy,min_eq_left hx]
    constructor
    · nlinarith only [sq_nonneg (u-x),mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy'.le)]
    · nlinarith only [sq_nonneg (y-u)]
  · have hx' : u<x := lt_of_not_ge hx
    simp only [capF,capG,if_neg hx,if_pos hy,min_eq_right hx'.le]
    constructor
    · nlinarith only [sq_nonneg (y-u)]
    · nlinarith only [sq_nonneg (x-u),mul_nonneg (sub_nonneg.mpr hx'.le) (sub_nonneg.mpr hy)]
  · have hx' : u<x := lt_of_not_ge hx
    simp only [capF,capG,if_neg hx,if_neg hy,min_eq_right hx'.le]
    constructor <;> nlinarith only [sq_nonneg (y-x)]

theorem cap_min {u : ℝ} (hu : 0≤u) (x : ℝ) : capF u 0≤capF u x := by
  unfold capF
  rw [if_pos hu]
  by_cases hxu : x≤u
  · rw [if_pos hxu]; nlinarith only [sq_nonneg x]
  · rw [if_neg hxu]
    have hp := mul_nonneg hu (sub_nonneg.mpr (le_of_not_ge hxu))
    nlinarith only [sq_nonneg u,hp]

def revF (u x : ℝ) := capF u (-x)
def revG (u x : ℝ) := -(capG u (-x))
theorem revModel (u : ℝ) : ScalarModel (revF u) (revG u) := by
  intro x y
  have hh := capModel u (-x) (-y)
  unfold revF revG
  constructor <;> nlinarith only [hh.1,hh.2]

theorem rev_min {u : ℝ} (hu : 0≤u) (x : ℝ) : revF u 0≤revF u x := by
  simpa [revF] using cap_min hu (-x)

def qF (x : ℝ) := x^2/2
def qG (x : ℝ) := x
theorem qModel : ScalarModel qF qG := by
  intro x y
  unfold qF qG
  constructor <;> nlinarith only [sq_nonneg (y-x)]
theorem q_min (x : ℝ) : qF 0≤qF x := by unfold qF; nlinarith only [sq_nonneg x]

theorem quadratic_ratio [Nontrivial E] {a b c v : ℝ} (H : Bound E a b c v) :
    ((a-1)*(b-1)*(c-1))^2 ≤ v := by
  have h := scalar_bound H qModel q_min (by norm_num [qF] : qF 0 < qF 1)
  unfold srun3 sstep qG qF at h
  norm_num at h
  nlinarith only [h]

lemma capF_at_ge {u x : ℝ} (h : u≤x) : capF u x = u*x-u^2/2 := by
  unfold capF
  by_cases hh : x≤u
  · rw [if_pos hh]
    have he : x=u := le_antisymm hh h
    rw [he]; ring
  · rw [if_neg hh]
lemma capF_at_le {u x : ℝ} (h : x≤u) : capF u x=x^2/2 := by simp [capF,h]
lemma capG_at_ge {u x : ℝ} (h : u≤x) : capG u x=u := min_eq_right h
lemma capG_at_le {u x : ℝ} (h : x≤u) : capG u x=x := min_eq_left h

lemma cap_step_ge {h x u : ℝ} (hx : u≤x) : sstep (capG u) h x=x-h*u := by
  rw [sstep,capG_at_ge hx]
lemma cap_step_le {h x u : ℝ} (hx : x≤u) : sstep (capG u) h x=x-h*x := by
  rw [sstep,capG_at_le hx]

theorem huber_ratio [Nontrivial E] {a b c v : ℝ} (H : Bound E a b c v)
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    1 ≤ v*(1+2*(a+b+c)) := by
  have hz : capF 1 0=0 := by norm_num [capF]
  have hfx : capF 1 (1+(a+b+c))=1/2+(a+b+c) := by
    rw [capF_at_ge (by linarith)]; ring
  have hh := scalar_bound H (capModel 1) (cap_min (by norm_num)) (show capF 1 0<capF 1 (1+(a+b+c)) by rw [hz,hfx]; linarith)
  have h1 : sstep (capG 1) a (1+(a+b+c))=1+b+c := by rw [cap_step_ge (by linarith)]; ring
  have h2 : sstep (capG 1) b (1+b+c)=1+c := by rw [cap_step_ge (by linarith)]; ring
  have h3 : sstep (capG 1) c (1+c)=1 := by rw [cap_step_ge (by linarith)]; ring
  rw [srun3,h1,h2,h3,capG_at_le (le_refl 1),hfx,hz] at hh
  nlinarith only [hh]

theorem one_ratio [Nontrivial E] {a b c v : ℝ} (H : Bound E a b c v)
    (ha : 0≤a) (hb : 1≤b) :
    (min ((b-1)*(c-1)) 1)^2 ≤ v*(1+2*a) := by
  have hz : capF 1 0=0 := by norm_num [capF]
  have hfx : capF 1 (1+a)=1/2+a := by rw [capF_at_ge (by linarith)]; ring
  have hh := scalar_bound H (capModel 1) (cap_min (by norm_num)) (show capF 1 0<capF 1 (1+a) by rw [hz,hfx]; linarith)
  have h1 : sstep (capG 1) a (1+a)=1 := by rw [cap_step_ge (by linarith)]; ring
  have h2 : sstep (capG 1) b 1=-(b-1) := by rw [cap_step_ge (le_refl 1)]; ring
  have h3 : sstep (capG 1) c (-(b-1))=(b-1)*(c-1) := by rw [cap_step_le (by linarith)]; ring
  rw [srun3,h1,h2,h3,hfx,hz] at hh
  unfold capG at hh
  nlinarith only [hh]

theorem swap_ratio [Nontrivial E] {r v : ℝ} (H : Bound E (3/2) r (1+r) v)
    (hr : 0<r) :
    r^2 ≤ v*(4+2*r) := by
  have hz : capF 1 0=0 := by norm_num [capF]
  have hfx : capF 1 (1+3/2+r)=2+r := by rw [capF_at_ge (by linarith)]; ring
  have hh := scalar_bound H (capModel 1) (cap_min (by norm_num)) (show capF 1 0<capF 1 (1+3/2+r) by rw [hz,hfx]; linarith)
  have h1 : sstep (capG 1) (3/2) (1+3/2+r)=1+r := by rw [cap_step_ge (by linarith)]; ring
  have h2 : sstep (capG 1) r (1+r)=1 := by rw [cap_step_ge (by linarith)]; ring
  have h3 : sstep (capG 1) (1+r) 1=-r := by rw [cap_step_ge (le_refl 1)]; ring
  rw [srun3,h1,h2,h3,capG_at_le (by linarith),hfx,hz] at hh
  nlinarith only [hh]

theorem reverse_ratio [Nontrivial E] {a b c v : ℝ} (H : Bound E a b c v)
    (ha : 2<a) (hb : 0≤b) (hc : 0≤c) :
    ((a-1)/(1+b+c))^2 ≤ v := by
  let u := (a-1)/(1+b+c)
  have hu : 0<u := div_pos (by linarith) (by linarith)
  have hden : 0<1+b+c := by linarith
  have huEq : u*(1+b+c)=a-1 := by dsimp[u]; exact div_mul_cancel₀ _ (ne_of_gt hden)
  have hz : revF u 0=0 := by unfold revF; rw [neg_zero,capF_at_le hu.le]; norm_num
  have hfx : revF u 1=1/2 := by unfold revF; rw [capF_at_le (by linarith)]; norm_num
  have hh := scalar_bound H (revModel u) (rev_min hu.le) (show revF u 0<revF u 1 by rw [hz,hfx]; norm_num)
  have h1 : sstep (revG u) a 1=-(1+b+c)*u := by
    unfold sstep revG
    rw [capG_at_le (by linarith)]; nlinarith only [huEq]
  have h2 : sstep (revG u) b (-(1+b+c)*u)=-(1+c)*u := by
    unfold sstep revG
    rw [capG_at_ge (by nlinarith only [mul_nonneg hb hu.le,mul_nonneg hc hu.le])]
    ring
  have h3 : sstep (revG u) c (-(1+c)*u)=-u := by
    unfold sstep revG
    rw [capG_at_ge (by nlinarith only [mul_nonneg hc hu.le])]
    ring
  rw [srun3,h1,h2,h3,hfx,hz] at hh
  unfold revG at hh
  rw [neg_neg,capG_at_le (le_refl u)] at hh
  change u^2 ≤ v
  nlinarith only [hh]

end
end R082