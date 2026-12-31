import SmoothLaw
namespace P6AllK
noncomputable section

theorem linearAt_abs_lip (f : Cell→ℝ) (x y : ℝ)
    (hm : ∀ a b, value a≤value b→f a≤f b)
    (hl : ∀ a b, value a≤value b→f b-f a≤5*(value b-value a)) :
    |linearExpect (lawAt y) f-linearExpect (lawAt x) f|≤5*|y-x| := by
  by_cases hxy : x≤y
  · rw [abs_of_nonneg (sub_nonneg.mpr (linearAt_monotone hxy f hm)),abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact linearAt_lip hxy f hl
  · have hyx : y≤x := by linarith
    rw [abs_of_nonpos (sub_nonpos.mpr (linearAt_monotone hyx f hm)),abs_of_nonpos (sub_nonpos.mpr hyx)]
    linarith [linearAt_lip hyx f hl]

def headError (m : Nat) : ℝ := 5/(m:ℝ)*Real.sqrt (2*m)

theorem linearSmooth_error (m : Nat) (hm : 0<m) (x : ℝ) (hx : 0≤x) (hx2 : x≤2)
    (f : Cell→ℝ) (hf : ∀ a b, value a≤value b→f a≤f b)
    (hl : ∀ a b, value a≤value b→f b-f a≤5*(value b-value a)) :
    |linearExpect (smoothLaw m x) f-linearExpect (lawAt x) f|≤headError m := by
  rw [linearSmooth]
  let r := rate m x
  let g := fun j : Nat=>linearExpect (atCount m j) f
  let base := linearExpect (lawAt x) f
  have hmp : 0<(m:ℝ) := by exact_mod_cast hm
  have hr : 0≤r := rate_nonneg _ _
  have hL : r≤((2*m:Nat):ℝ) := by
    dsimp [r,rate]
    rw [max_eq_right hx]
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left hx2 hmp.le]
  have hp (j : Nat) : |g j-base|≤(5/(m:ℝ))*|(j:ℝ)-r| := by
    have H := linearAt_abs_lip f x ((j:ℝ)/m) hf hl
    change |linearExpect (atCount m j) f-base|≤_
    have e : (j:ℝ)/m-x=((j:ℝ)-r)/m := by
      dsimp [r,rate]; rw [max_eq_right hx]; field_simp [ne_of_gt hmp]
    rw [e,abs_div,abs_of_pos hmp] at H
    calc
      _≤5*(|(j:ℝ)-r|/(m:ℝ)) := H
      _=_ := by ring
  have hupper := cap_mono_fn (2*m) r hr (fun j=>g j+(-1)*base)
      (fun j=>(5/(m:ℝ))*|(j:ℝ)-r|) (fun j hj=>by
        have H := (abs_le.mp (hp j)).2; linarith)
  have hlower := cap_mono_fn (2*m) r hr (fun j=> -((5/(m:ℝ))*|(j:ℝ)-r|))
      (fun j=>g j+(-1)*base) (fun j hj=>by
        have H := (abs_le.mp (hp j)).1; linarith)
  simp only [cap_add,cap_const,cap_mul] at hupper hlower
  have hlower' : -(5/(m:ℝ))*capExpect (2*m) (fun j=>|(j:ℝ)-r|) r ≤ capExpect (2*m) g r-base := by
    have e : (fun j : Nat=> -(5/(m:ℝ)*|(j:ℝ)-r|)) =
        (fun j : Nat => (-(5/(m:ℝ)))*|(j:ℝ)-r|) := by funext; ring
    rw [e,cap_mul] at hlower
    linarith
  have Habs := cap_abs_le (2*m) r hr hL
  have hsqrt : Real.sqrt r≤Real.sqrt (2*m) := Real.sqrt_le_sqrt (by exact_mod_cast hL)
  have H := mul_le_mul_of_nonneg_left (Habs.trans hsqrt) (by positivity : 0≤(5:ℝ)/m)
  change |capExpect (2*m) g r-base|≤headError m
  unfold headError
  apply abs_le.mpr
  constructor <;> linarith

theorem linear_abs_compare (p : Law) (f g : Cell→ℝ) (B : ℝ)
    (h : ∀ z, |f z-g z|≤B) :
    |linearExpect p f-linearExpect p g|≤B := by
  have hpoint (z : Cell) := abs_le.mp (h z)
  have hlo : linearExpect p (fun z=>-B)≤linearExpect p (fun z=>f z-g z) := by
    unfold linearExpect
    apply add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (hpoint _).1 p.ha)
      (mul_le_mul_of_nonneg_left (hpoint _).1 p.hb))
      (mul_le_mul_of_nonneg_left (hpoint _).1 p.hc))
      (mul_le_mul_of_nonneg_left (hpoint _).1 p.hd)
  have hhi : linearExpect p (fun z=>f z-g z)≤linearExpect p (fun z=>B) := by
    unfold linearExpect
    apply add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (hpoint _).2 p.ha)
      (mul_le_mul_of_nonneg_left (hpoint _).2 p.hb))
      (mul_le_mul_of_nonneg_left (hpoint _).2 p.hc))
      (mul_le_mul_of_nonneg_left (hpoint _).2 p.hd)
  have he : (fun z : Cell=>f z-g z)=(fun z=>f z+(-1)*g z) := by funext; ring
  rw [he,linearExpect_const,linearExpect_add,linearExpect_mul] at hlo
  rw [he,linearExpect_const,linearExpect_add,linearExpect_mul] at hhi
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem full_smoothing_error (m : Nat) (hm : 0<m) (xs : List ℝ)
    (hx : ∀ x∈xs,0≤x ∧ x≤2) (f : List Cell→ℝ) (hf : GridMonotone f) (hl : GridLip f) :
    |gridExpect (xs.map (smoothLaw m)) f-gridExpect (xs.map lawAt) f|≤
      (xs.length:ℝ)*headError m := by
  induction xs generalizing f with
  | nil => simp [gridExpect]
  | cons x xs ih =>
    have hxx := hx x (by simp)
    have hxs (y : ℝ) (hy : y∈xs) := hx y (by simp [hy])
    simp only [List.map_cons,gridExpect,List.length_cons,Nat.cast_succ]
    let g : Cell→ℝ := fun z=>gridExpect (xs.map (smoothLaw m)) (fun zs=>f (z::zs))
    let q : Cell→ℝ := fun z=>gridExpect (xs.map lawAt) (fun zs=>f (z::zs))
    change |linearExpect (smoothLaw m x) g-linearExpect (lawAt x) q|≤_
    have hgmono (a b : Cell) (h : value a≤value b) : g a≤g b :=
      gridExpect_mono _ _ _ (fun zs=>hf [] zs a b h)
    have hglip (a b : Cell) (h : value a≤value b) : g b-g a≤5*(value b-value a) := by
      unfold g; rw [← gridExpect_sub]
      exact gridExpect_bound _ _ _ (fun zs=>hl [] zs a b h)
    have H1 := linearSmooth_error m hm x hxx.1 hxx.2 g hgmono hglip
    have H2 := linear_abs_compare (lawAt x) g q ((xs.length:ℝ)*headError m) (fun z=>
      ih hxs (fun zs=>f (z::zs)) (fun pre post a b h=>hf (z::pre) post a b h)
        (fun pre post a b h=>hl (z::pre) post a b h))
    have HT := abs_add_le (linearExpect (smoothLaw m x) g-linearExpect (lawAt x) g)
      (linearExpect (lawAt x) g-linearExpect (lawAt x) q)
    have eq : linearExpect (smoothLaw m x) g-linearExpect (lawAt x) g+
      (linearExpect (lawAt x) g-linearExpect (lawAt x) q)=
      linearExpect (smoothLaw m x) g-linearExpect (lawAt x) q := by ring
    rw [eq] at HT
    linarith

theorem smoothF_error (m : Nat) (hm : 0<m) (xs : List ℝ) (hx : ∀ x∈xs,0≤x ∧ x≤2) :
    |smoothF m xs-continuousF0 xs|≤((xs.length:ℝ)*headError m)/divisor xs.length := by
  unfold smoothF continuousF0 smoothNumerator interpolatedNumerator
  rw [← sub_div,abs_div,abs_of_pos (divisor_pos _)]
  exact div_le_div_of_nonneg_right (full_smoothing_error m hm xs hx numerator numerator_monotone numerator_grid_lip)
    (divisor_pos _).le

def smoothingScale (n : Nat) : Nat := 2*(90*n)^2

theorem smoothingScale_pos (n : Nat) (hn : 0<n) : 0<smoothingScale n := by
  unfold smoothingScale
  positivity

theorem scale_error (n : Nat) (hn : 0<n) :
    (n:ℝ)*headError (smoothingScale n)=1/18 := by
  unfold headError smoothingScale
  push_cast
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have he : (2:ℝ)*(2*(90*n)^2) = (2*(90*n))^2 := by ring
  rw [he,Real.sqrt_sq_eq_abs,abs_of_nonneg (by positivity : (0:ℝ)≤2*(90*n))]
  field_simp [ne_of_gt hn']
  ring

theorem chosen_smoothing_error (xs : List ℝ) (hn : 0<xs.length)
    (hx : ∀ x∈xs,0≤x ∧ x≤2) :
    |smoothF (smoothingScale xs.length) xs-continuousF0 xs|≤1/(18*divisor xs.length) := by
  have h := smoothF_error (smoothingScale xs.length) (smoothingScale_pos _ hn) xs hx
  rw [scale_error _ hn] at h
  convert h using 1 <;> ring

#print axioms linearAt_abs_lip
#print axioms linearSmooth_error
#print axioms linear_abs_compare
#print axioms full_smoothing_error
#print axioms smoothF_error
#print axioms smoothingScale_pos
#print axioms scale_error
#print axioms chosen_smoothing_error
end
end P6AllK
