import RealStrategies

namespace P6AllK
noncomputable section

def GridLip (f : List Cell→ℝ) : Prop :=
  ∀ pre post a b, value a≤value b →
    f (pre++b::post)-f (pre++a::post)≤5*(value b-value a)

theorem numerator_grid_lip : GridLip numerator := by
  intro pre post a b hab
  have h1 := indicator_nonneg (inSupport (pre++a::post))
  have h2 := indicator_le_one (inSupport (pre++b::post))
  unfold numerator totalValue bonus
  simp only [map_value_sum_append,List.map_cons,List.sum_cons]
  rcases a with ⟨s,t⟩
  rcases b with ⟨u,v⟩
  cases s <;> cases t <;> cases u <;> cases v
  all_goals norm_num [value] at hab ⊢
  all_goals linarith

theorem linearExpect_value (p : Law) : linearExpect p value=lawMean p := by
  unfold linearExpect lawMean
  norm_num [value]
  ring

theorem clip_lip {x y : ℝ} (h : x≤y) :
    min (max 0 y) 2-min (max 0 x) 2≤y-x := by
  have Hmax : max 0 y-max 0 x≤y-x := by
    by_cases hx : 0≤x
    · rw [max_eq_right hx,max_eq_right (hx.trans h)]
    · rw [max_eq_left (by linarith : x≤0)]
      by_cases hy : 0≤y
      · rw [max_eq_right hy]; linarith
      · rw [max_eq_left (by linarith : y≤0)]; linarith
  have hm : max 0 x≤max 0 y := max_le_max le_rfl h
  by_cases hx : max 0 x≤2
  · rw [min_eq_left hx]
    have hmin : min (max 0 y) 2≤max 0 y := min_le_left _ _
    linarith
  · rw [min_eq_right (by linarith : (2:ℝ)≤max 0 x),min_eq_right (by linarith : (2:ℝ)≤max 0 y)]
    linarith

theorem linearAt_lip {x y : ℝ} (hxy : x≤y) (f : Cell→ℝ)
    (hf : ∀ a b, value a≤value b → f b-f a≤5*(value b-value a)) :
    linearExpect (lawAt y) f-linearExpect (lawAt x) f≤5*(y-x) := by
  have hg : ∀ a b, value a≤value b → 5*value a-f a≤5*value b-f b := by
    intro a b h
    linarith [hf a b h]
  have H := linearAt_monotone hxy (fun z => 5*value z-f z) hg
  have eq : (fun z : Cell => 5*value z-f z) = (fun z => 5*value z+(-1)*f z) := by funext z; ring
  rw [eq] at H
  simp only [linearExpect_add,linearExpect_mul,linearExpect_value,lawAt_mean] at H
  linarith [clip_lip hxy]

theorem gridExpect_sub (ps : List Law) (f g : List Cell→ℝ) :
    gridExpect ps (fun xs => f xs-g xs)=gridExpect ps f-gridExpect ps g := by
  have e : (fun xs => f xs-g xs) = (fun xs => f xs+(-1)*g xs) := by funext; ring
  rw [e,gridExpect_add,gridExpect_mul]
  ring

theorem gridExpect_prefix_lip (pre post : List Law) (f : List Cell→ℝ)
    (hf : GridLip f) {x y : ℝ} (hxy : x≤y) :
    gridExpect (pre++lawAt y::post) f-gridExpect (pre++lawAt x::post) f≤5*(y-x) := by
  induction pre generalizing f with
  | nil =>
    simp only [List.nil_append,gridExpect]
    apply linearAt_lip hxy
    intro a b hab
    rw [← gridExpect_sub]
    exact gridExpect_bound post _ _ (fun xs => hf [] xs a b hab)
  | cons p pre ih =>
    simp only [List.cons_append,gridExpect,linearExpect]
    have H (z : Cell) := ih (fun xs => f (z::xs)) (fun u v a b hab => hf (z::u) v a b hab)
    have h0 := mul_le_mul_of_nonneg_left (H (false,false)) p.ha
    have h1 := mul_le_mul_of_nonneg_left (H (false,true)) p.hb
    have h2 := mul_le_mul_of_nonneg_left (H (true,true)) p.hc
    have h3 := mul_le_mul_of_nonneg_left (H (true,false)) p.hd
    have hmass := congrArg (fun t : ℝ => t*(5*(y-x))) p.mass
    dsimp only at hmass
    linarith

theorem interpolated_coord_lip (pre post : List ℝ) (x y : ℝ) :
    |interpolatedNumerator (pre++y::post)-interpolatedNumerator (pre++x::post)|≤5*|y-x| := by
  by_cases hxy : x≤y
  · have h := gridExpect_prefix_lip (pre.map lawAt) (post.map lawAt) numerator numerator_grid_lip hxy
    have hm := gridExpect_prefix_mono (pre.map lawAt) (post.map lawAt) numerator numerator_monotone hxy
    unfold interpolatedNumerator
    simp only [List.map_append,List.map_cons]
    rw [abs_of_nonneg (sub_nonneg.mpr hm),abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact h
  · have hyx : y≤x := by linarith
    have h := gridExpect_prefix_lip (pre.map lawAt) (post.map lawAt) numerator numerator_grid_lip hyx
    have hm := gridExpect_prefix_mono (pre.map lawAt) (post.map lawAt) numerator numerator_monotone hyx
    unfold interpolatedNumerator
    simp only [List.map_append,List.map_cons]
    rw [abs_of_nonpos (sub_nonpos.mpr hm),abs_of_nonpos (sub_nonpos.mpr hyx)]
    linarith

def l1dist (xs ys : List ℝ) : ℝ := (List.zipWith (fun x y => |x-y|) xs ys).sum

theorem interpolated_l1_aux (pre xs ys : List ℝ) (h : xs.length=ys.length) :
    |interpolatedNumerator (pre++xs)-interpolatedNumerator (pre++ys)|≤5*l1dist xs ys := by
  induction xs generalizing pre ys with
  | nil =>
    cases ys with
    | nil => simp [l1dist]
    | cons y ys => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      have hl : xs.length=ys.length := by simpa using h
      have H1 := interpolated_coord_lip pre xs y x
      have H2 := ih (pre++[y]) ys hl
      simp only [List.append_assoc,List.singleton_append] at H2
      have htri := abs_add_le (interpolatedNumerator (pre++x::xs)-interpolatedNumerator (pre++y::xs))
        (interpolatedNumerator (pre++y::xs)-interpolatedNumerator (pre++y::ys))
      have e : interpolatedNumerator (pre++x::xs)-interpolatedNumerator (pre++y::xs)+
        (interpolatedNumerator (pre++y::xs)-interpolatedNumerator (pre++y::ys)) =
        interpolatedNumerator (pre++x::xs)-interpolatedNumerator (pre++y::ys) := by ring
      rw [e] at htri
      simp only [l1dist,List.zipWith_cons_cons,List.sum_cons]
      change _ ≤ 5*(|x-y|+l1dist xs ys)
      linarith

theorem continuousF0_l1 (xs ys : List ℝ) (h : xs.length=ys.length) :
    |continuousF0 xs-continuousF0 ys|≤(5/divisor xs.length)*l1dist xs ys := by
  have H := interpolated_l1_aux [] xs ys h
  simp only [List.nil_append] at H
  unfold continuousF0
  rw [← h,← sub_div,abs_div,abs_of_pos (divisor_pos _)]
  calc
    _ ≤ (5*l1dist xs ys)/divisor xs.length := div_le_div_of_nonneg_right H (divisor_pos _).le
    _ = _ := by ring

#print axioms numerator_grid_lip
#print axioms linearExpect_value
#print axioms clip_lip
#print axioms linearAt_lip
#print axioms gridExpect_sub
#print axioms gridExpect_prefix_lip
#print axioms interpolated_coord_lip
#print axioms interpolated_l1_aux
#print axioms continuousF0_l1
end
end P6AllK
