import PoissonCap
namespace P6AllK
noncomputable section

def rate (m : Nat) (x : ℝ) : ℝ := m*max 0 x
def atCount (m j : Nat) : Law := lawAt ((j:ℝ)/m)

theorem rate_nonneg (m : Nat) (x : ℝ) : 0≤rate m x := by
  unfold rate; positivity

def smoothLaw (m : Nat) (x : ℝ) : Law := by
  let r := rate m x
  let w := fun z j => lawWeight (atCount m j) z
  have hn (z : Cell) : 0≤capExpect (2*m) (w z) r :=
    (cap_bounds (2*m) r (rate_nonneg m x) (w z) 0 1
      (fun j _ => lawWeight_bounds (atCount m j) z)).1
  refine ⟨capExpect (2*m) (w (false,false)) r,capExpect (2*m) (w (false,true)) r,
    capExpect (2*m) (w (true,true)) r,capExpect (2*m) (w (true,false)) r,
    hn _,hn _,hn _,hn _,?_⟩
  rw [← cap_add,← cap_add,← cap_add]
  have he : (fun j => w (false,false) j+w (false,true) j+w (true,true) j+w (true,false) j) =
      (fun _ : Nat => (1:ℝ)) := by
    funext j; simp only [w,lawWeight,if_true,if_false,Bool.false_eq_true]
    exact (atCount m j).mass
  rw [he,cap_const]

theorem smoothLaw_weight (m : Nat) (x : ℝ) (z : Cell) :
    lawWeight (smoothLaw m x) z =
      capExpect (2*m) (fun j=>lawWeight (atCount m j) z) (rate m x) := by
  rcases z with ⟨s,a⟩; cases s <;> cases a <;> rfl

theorem linearSmooth (m : Nat) (x : ℝ) (f : Cell→ℝ) :
    linearExpect (smoothLaw m x) f =
      capExpect (2*m) (fun j=>linearExpect (atCount m j) f) (rate m x) := by
  rw [linear_four]
  simp only [fourSum,smoothLaw_weight]
  simp_rw [mul_comm (capExpect _ _ _) (f _),← cap_mul,← cap_add]
  apply congrArg (fun g => capExpect (2*m) g (rate m x))
  funext j
  rw [linear_four]
  unfold fourSum
  ring

theorem atCount_mean_le (m j : Nat) (hm : 0<m) :
    lawMean (atCount m j)≤(j:ℝ)/m := by
  unfold atCount
  rw [lawAt_mean,max_eq_right (by positivity)]
  exact min_le_left _ _

theorem smoothLaw_mean_le (m : Nat) (hm : 0<m) (x : ℝ) :
    lawMean (smoothLaw m x)≤max 0 x := by
  rw [← linearExpect_value,linearSmooth]
  simp only [linearExpect_value]
  have H := cap_mono_fn (2*m) (rate m x) (rate_nonneg m x)
    (fun j=>lawMean (atCount m j)) (fun j=>(j:ℝ)/m) (fun j _=>atCount_mean_le m j hm)
  apply H.trans
  have Hm := cap_mean_le (2*m) (rate m x) (rate_nonneg m x)
  have e : (fun j : Nat => (j:ℝ)/m)=(fun j : Nat=>((m:ℝ)⁻¹)*(j:ℝ)) := by funext; ring
  rw [e,cap_mul]
  have hc : 0<(m:ℝ) := by exact_mod_cast hm
  calc
    _ ≤ ((m:ℝ)⁻¹)*rate m x := mul_le_mul_of_nonneg_left Hm (inv_nonneg.mpr hc.le)
    _ = max 0 x := by unfold rate; field_simp [ne_of_gt hc]

theorem smoothWeight_measurable (m : Nat) (z : Cell) :
    Measurable (fun x=>lawWeight (smoothLaw m x) z) := by
  simp only [smoothLaw_weight,capExpect]
  unfold rate tailN
  simp only [expPoly_sum]
  unfold pm
  fun_prop

theorem linearSmooth_mono (m : Nat) (hm : 0<m) {x y : ℝ} (hxy : x≤y) (f : Cell→ℝ)
    (hf : ∀ a b, value a≤value b→f a≤f b) :
    linearExpect (smoothLaw m x) f≤linearExpect (smoothLaw m y) f := by
  rw [linearSmooth,linearSmooth]
  have hmn : 0≤(m:ℝ) := by positivity
  have hrate : rate m x≤rate m y := mul_le_mul_of_nonneg_left (max_le_max le_rfl hxy) hmn
  apply cap_rate_mono (2*m) (rate m x) (rate m y) (rate_nonneg m x) hrate
  intro j _
  unfold atCount
  apply linearAt_monotone _ f hf
  apply div_le_div_of_nonneg_right _ hmn
  exact_mod_cast Nat.le_succ j

def StrongGridMonotone (f : List Cell→ℝ) : Prop :=
  ∀ pre post a b, value a≤value b → value b-value a≤f (pre++b::post)-f (pre++a::post)

theorem numerator_grid_strong : StrongGridMonotone numerator := by
  intro pre post a b hab
  have h1 := indicator_le_one (inSupport (pre++a::post))
  have h2 := indicator_nonneg (inSupport (pre++b::post))
  unfold numerator totalValue bonus
  simp only [map_value_sum_append,List.map_cons,List.sum_cons]
  rcases a with ⟨s,t⟩; rcases b with ⟨u,v⟩
  cases s <;> cases t <;> cases u <;> cases v
  all_goals norm_num [value] at hab ⊢
  all_goals linarith

theorem linearSmooth_strict (m : Nat) (hm : 0<m) {x y : ℝ} (hx : 0≤x) (hxy : x<y)
    (f : Cell→ℝ)
    (hf : ∀ a b, value a≤value b→value b-value a≤f b-f a) :
    linearExpect (smoothLaw m x) f<linearExpect (smoothLaw m y) f := by
  have hfmono (a b : Cell) (h : value a≤value b) : f a≤f b := by linarith [hf a b h]
  rw [linearSmooth,linearSmooth]
  have hmp : 0<(m:ℝ) := by exact_mod_cast hm
  have hr : rate m x<rate m y := by
    unfold rate
    rw [max_eq_right hx,max_eq_right (hx.trans hxy.le)]
    exact mul_lt_mul_of_pos_left hxy hmp
  apply cap_rate_strict (2*m) (by omega) (rate m x) (rate m y) (rate_nonneg _ _) hr
  · intro j _
    unfold atCount
    apply linearAt_monotone _ f hfmono
    apply div_le_div_of_nonneg_right _ hmp.le
    exact_mod_cast Nat.le_succ j
  · have hg (a b : Cell) (h : value a≤value b) : f a-value a≤f b-value b := by linarith [hf a b h]
    have HH := linearAt_monotone (x:=0) (y:=1/(m:ℝ)) (by positivity) (fun z=>f z-value z) hg
    have he : (fun z : Cell=>f z-value z)=(fun z=>f z+(-1)*value z) := by funext; ring
    rw [he] at HH
    simp only [linearExpect_add,linearExpect_mul,linearExpect_value,lawAt_mean] at HH
    norm_num at HH
    have hd : 0<(1:ℝ)/m := by positivity
    have hmin : 0<min ((m:ℝ)⁻¹) 2 := lt_min (inv_pos.mpr hmp) (by norm_num)
    unfold atCount
    norm_num
    linarith

def smoothNumerator (m : Nat) (xs : List ℝ) : ℝ :=
  gridExpect (xs.map (smoothLaw m)) numerator

def smoothF (m : Nat) (xs : List ℝ) : ℝ :=
  smoothNumerator m xs/divisor xs.length

theorem gridExpect_prefix_strict (m : Nat) (hm : 0<m) (pre post : List Law)
    (f : List Cell→ℝ) (hf : StrongGridMonotone f) {x y : ℝ} (hx : 0≤x) (hxy : x<y) :
    gridExpect (pre++smoothLaw m x::post) f <
    gridExpect (pre++smoothLaw m y::post) f := by
  induction pre generalizing f with
  | nil =>
    simp only [List.nil_append,gridExpect]
    apply linearSmooth_strict m hm hx hxy
    intro a b hab
    rw [← gridExpect_sub]
    have H := gridExpect_mono post (fun _ => value b-value a) (fun xs => f (b::xs)-f (a::xs))
      (fun xs=>hf [] xs a b hab)
    rw [gridExpect_const] at H
    exact H
  | cons p pre ih =>
    have H (z : Cell) := ih (fun xs=>f (z::xs)) (fun u v a b hab=>hf (z::u) v a b hab)
    simp only [List.cons_append,gridExpect,linearExpect]
    have ha := mul_le_mul_of_nonneg_left (H (false,false)).le p.ha
    have hb := mul_le_mul_of_nonneg_left (H (false,true)).le p.hb
    have hc := mul_le_mul_of_nonneg_left (H (true,true)).le p.hc
    have hd := mul_le_mul_of_nonneg_left (H (true,false)).le p.hd
    by_cases a : 0<p.a
    · linarith [mul_lt_mul_of_pos_left (H (false,false)) a]
    by_cases b : 0<p.b
    · linarith [mul_lt_mul_of_pos_left (H (false,true)) b]
    by_cases c : 0<p.c
    · linarith [mul_lt_mul_of_pos_left (H (true,true)) c]
    have d : 0<p.d := by linarith [p.mass]
    linarith [mul_lt_mul_of_pos_left (H (true,false)) d]

theorem smoothF_strict (m : Nat) (hm : 0<m) (pre post : List ℝ) {x y : ℝ}
    (hx : 0≤x) (hxy : x<y) :
    smoothF m (pre++x::post)<smoothF m (pre++y::post) := by
  unfold smoothF smoothNumerator
  simp only [List.length_append,List.length_cons,List.map_append,List.map_cons]
  exact div_lt_div_of_pos_right (gridExpect_prefix_strict m hm _ _ _ numerator_grid_strong hx hxy)
    (divisor_pos _)

theorem smoothF_symmetric (m : Nat) {xs ys : List ℝ} (h : xs.Perm ys) :
    smoothF m xs=smoothF m ys := by
  unfold smoothF smoothNumerator
  rw [gridExpect_perm (h.map (smoothLaw m)) numerator (fun a b h=>numerator_perm h),h.length_eq]

theorem smoothF_bounds (m : Nat) (xs : List ℝ) :
    0≤smoothF m xs ∧ smoothF m xs≤(6*xs.length+1)/divisor xs.length := by
  have h := gridExpect_bounds_length (xs.map (smoothLaw m)) numerator 0 (6*(xs.length:ℝ)+1) (fun zs hz=>by
    have h := numerator_bounds zs
    rw [List.length_map] at hz
    simpa [hz] using h)
  unfold smoothF smoothNumerator
  exact ⟨div_nonneg h.1 (divisor_pos _).le,div_le_div_of_nonneg_right h.2 (divisor_pos _).le⟩

#print axioms smoothLaw_weight
#print axioms linearSmooth
#print axioms atCount_mean_le
#print axioms smoothLaw_mean_le
#print axioms smoothWeight_measurable
#print axioms linearSmooth_mono
#print axioms numerator_grid_strong
#print axioms linearSmooth_strict
#print axioms gridExpect_prefix_strict
#print axioms smoothF_strict
#print axioms smoothF_symmetric
#print axioms smoothF_bounds
end
end P6AllK
