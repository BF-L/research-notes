import Mixture
import ContinuousGrid
open ContinuousGrid

namespace P6AllK
noncomputable section

/-- The existing four continuous hats applied after clipping below zero.
Only nonnegative inputs are used in the original question. -/
def lawAt (x : ℝ) : Law := by
  let t := max 0 x
  have h := hats_by_interval t (le_max_left _ _)
  exact ⟨h0 t,h1 t,h2 t,h3 t,h.1.1,h.1.2.1,h.1.2.2.1,h.1.2.2.2,h.2.1⟩

theorem lawAt_mean (x : ℝ) :
    lawMean (lawAt x)=min (max 0 x) 2 := (hats_by_interval (max 0 x) (le_max_left _ _)).2.2

theorem linearAt_eq_interp (x : ℝ) (f : Cell → ℝ) :
    linearExpect (lawAt x) f =
      interp (f (false,false)) (f (false,true)) (f (true,true)) (f (true,false)) (max 0 x) := by
  unfold lawAt linearExpect interp
  dsimp
  ring

theorem linearAt_monotone {x y : ℝ} (hxy : x≤y) (f : Cell → ℝ)
    (hf : ∀ a b, value a≤value b → f a≤f b) :
    linearExpect (lawAt x) f≤linearExpect (lawAt y) f := by
  rw [linearAt_eq_interp,linearAt_eq_interp]
  apply interp_monotone
  · apply hf; norm_num [value]
  · apply hf; norm_num [value]
  · apply hf; norm_num [value]
  · exact max_le_max le_rfl hxy

theorem linearAt_grid (z : Cell) (f : Cell → ℝ) :
    linearExpect (lawAt (value z)) f=f z := by
  rw [linearAt_eq_interp]
  rcases z with ⟨s,a⟩
  cases s <;> cases a <;> norm_num [value,interp,h0,h1,h2,h3,A,B,C,min_def,max_def]

def GridMonotone (f : List Cell → ℝ) : Prop :=
  ∀ pre post a b, value a≤value b → f (pre++a::post)≤f (pre++b::post)

theorem numerator_monotone : GridMonotone numerator := by
  intro pre post a b hab
  have h1 := indicator_le_one (inSupport (pre++a::post))
  have h2 := indicator_nonneg (inSupport (pre++b::post))
  unfold numerator totalValue bonus
  simp only [map_value_sum_append,List.map_cons,List.sum_cons]
  rcases a with ⟨s,t⟩
  rcases b with ⟨u,v⟩
  cases s <;> cases t <;> cases u <;> cases v
  all_goals try rfl
  all_goals norm_num [value] at hab ⊢
  all_goals linarith

theorem gridExpect_prefix_mono (pre post : List Law) (f : List Cell → ℝ)
    (hf : GridMonotone f) {x y : ℝ} (hxy : x≤y) :
    gridExpect (pre++lawAt x::post) f≤gridExpect (pre++lawAt y::post) f := by
  induction pre generalizing f with
  | nil =>
    simp only [List.nil_append,gridExpect]
    apply linearAt_monotone hxy
    intro a b hab
    exact gridExpect_mono _ _ _ (fun xs => hf [] xs a b hab)
  | cons p pre ih =>
    simp only [List.cons_append,gridExpect,linearExpect]
    have H (z : Cell) := ih (fun xs => f (z::xs)) (fun u v a b hab => hf (z::u) v a b hab)
    exact add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (H _) p.ha)
      (mul_le_mul_of_nonneg_left (H _) p.hb))
      (mul_le_mul_of_nonneg_left (H _) p.hc))
      (mul_le_mul_of_nonneg_left (H _) p.hd)

def interpolatedNumerator (xs : List ℝ) : ℝ :=
  gridExpect (xs.map lawAt) numerator

def continuousF0 (xs : List ℝ) : ℝ :=
  interpolatedNumerator xs / divisor xs.length

theorem continuousF0_monotone (pre post : List ℝ) {x y : ℝ} (h : x≤y) :
    continuousF0 (pre++x::post)≤continuousF0 (pre++y::post) := by
  unfold continuousF0 interpolatedNumerator
  simp only [List.map_append,List.map_cons,List.length_append,List.length_cons]
  apply div_le_div_of_nonneg_right _ (divisor_pos _).le
  exact gridExpect_prefix_mono _ _ numerator numerator_monotone h

theorem gridExpect_grid (zs : List Cell) (f : List Cell → ℝ) :
    gridExpect ((zs.map value).map lawAt) f=f zs := by
  induction zs generalizing f with
  | nil => rfl
  | cons z zs ih =>
    simp only [List.map_cons,gridExpect,linearAt_grid]
    exact ih (fun xs => f (z::xs))

theorem continuousF0_on_grid (zs : List Cell) :
    continuousF0 (zs.map value)=gridF0 zs.length zs := by
  unfold continuousF0 interpolatedNumerator gridF0
  rw [gridExpect_grid,List.length_map]

theorem values_bounds (x : Cell) : 0≤value x ∧ value x≤2 := by
  rcases x with ⟨s,a⟩
  cases s <;> cases a <;> norm_num [value]

theorem totalValue_bounds (xs : List Cell) : 0≤totalValue xs ∧ totalValue xs≤2*xs.length := by
  induction xs with
  | nil => norm_num [totalValue]
  | cons x xs ih =>
    change 0≤value x+totalValue xs ∧ value x+totalValue xs≤2*((xs.length+1:Nat):ℝ)
    constructor
    · exact add_nonneg (values_bounds x).1 ih.1
    · push_cast; linarith [(values_bounds x).2,ih.2]

theorem numerator_bounds (xs : List Cell) : 0≤numerator xs ∧ numerator xs≤6*xs.length+1 := by
  unfold numerator bonus
  have h := totalValue_bounds xs
  constructor
  · linarith [h.1,indicator_nonneg (inSupport xs)]
  · linarith [h.2,indicator_le_one (inSupport xs)]

/-- A bounded payoff lemma using the actual length of grid words; no
quantification over incorrectly sized outputs. -/
theorem gridExpect_bounds_length (ps : List Law) (f : List Cell → ℝ) (lo hi : ℝ)
    (h : ∀ xs, xs.length=ps.length → lo≤f xs ∧ f xs≤hi) :
    lo≤gridExpect ps f ∧ gridExpect ps f≤hi := by
  induction ps generalizing f with
  | nil => exact h [] rfl
  | cons p ps ih =>
    have hl (z : Cell) := ih (fun xs => f (z::xs)) (fun xs hx => h _ (by simp [hx]))
    simp only [gridExpect,linearExpect]
    constructor
    · have H := add_le_add (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left (hl (false,false)).1 p.ha)
        (mul_le_mul_of_nonneg_left (hl (false,true)).1 p.hb))
        (mul_le_mul_of_nonneg_left (hl (true,true)).1 p.hc))
        (mul_le_mul_of_nonneg_left (hl (true,false)).1 p.hd)
      calc
        lo = p.a*lo+p.b*lo+p.c*lo+p.d*lo := by
          have hp := congrArg (fun x : ℝ => x*lo) p.mass
          dsimp only at hp
          nlinarith only [hp]
        _ ≤ _ := H
    · have H := add_le_add (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left (hl (false,false)).2 p.ha)
        (mul_le_mul_of_nonneg_left (hl (false,true)).2 p.hb))
        (mul_le_mul_of_nonneg_left (hl (true,true)).2 p.hc))
        (mul_le_mul_of_nonneg_left (hl (true,false)).2 p.hd)
      calc
        _ ≤ p.a*hi+p.b*hi+p.c*hi+p.d*hi := H
        _ = hi := by
          have hp := congrArg (fun x : ℝ => x*hi) p.mass
          dsimp only at hp
          nlinarith only [hp]

theorem continuousF0_bounds (xs : List ℝ) :
    0≤continuousF0 xs ∧ continuousF0 xs≤(6*xs.length+1)/divisor xs.length := by
  have h := gridExpect_bounds_length (xs.map lawAt) numerator 0 (6*(xs.length:ℝ)+1) (fun zs hz => by
    have h := numerator_bounds zs
    rw [List.length_map] at hz
    simpa [hz] using h)
  unfold continuousF0 interpolatedNumerator
  exact ⟨div_nonneg h.1 (divisor_pos _).le,div_le_div_of_nonneg_right h.2 (divisor_pos _).le⟩


theorem totalValue_perm {xs ys : List Cell} (hp : xs.Perm ys) :
    totalValue xs=totalValue ys := by
  induction hp with
  | nil => rfl
  | cons x h ih =>
    change value x+totalValue _=value x+totalValue _
    rw [ih]
  | swap x y zs =>
    change value y+(value x+totalValue zs)=value x+(value y+totalValue zs)
    ring
  | trans h1 h2 ih1 ih2 => exact ih1.trans ih2

theorem numerator_perm {xs ys : List Cell} (h : xs.Perm ys) :
    numerator xs=numerator ys := by
  unfold numerator bonus
  rw [totalValue_perm h,support_perm h]

theorem gridExpect_congr_all (ps : List Law) (f g : List Cell → ℝ)
    (h : ∀ xs, f xs=g xs) : gridExpect ps f=gridExpect ps g := by
  exact le_antisymm (gridExpect_mono _ _ _ (fun xs => (h xs).le))
    (gridExpect_mono _ _ _ (fun xs => (h xs).ge))

theorem linearExpect_exchange (p q : Law) (f : Cell → Cell → ℝ) :
    linearExpect p (fun x => linearExpect q (f x)) =
    linearExpect q (fun y => linearExpect p (fun x => f x y)) := by
  unfold linearExpect
  ring

theorem gridExpect_swap (p q : Law) (ps : List Law) (f : List Cell → ℝ)
    (hf : ∀ x y xs, f (x::y::xs)=f (y::x::xs)) :
    gridExpect (p::q::ps) f=gridExpect (q::p::ps) f := by
  simp only [gridExpect]
  rw [linearExpect_exchange]
  congr 1
  funext y
  congr 1
  funext x
  exact gridExpect_congr_all ps _ _ (fun xs => hf x y xs)

theorem gridExpect_perm {ps qs : List Law} (h : ps.Perm qs)
    (f : List Cell → ℝ) (hf : ∀ xs ys, xs.Perm ys → f xs=f ys) :
    gridExpect ps f=gridExpect qs f := by
  induction h generalizing f with
  | nil => rfl
  | cons p h ih =>
    simp only [gridExpect]
    congr 1
    funext z
    exact ih (fun xs => f (z::xs)) (fun xs ys h => hf _ _ (h.cons z))
  | swap p q ps =>
    exact gridExpect_swap _ _ _ f (fun x y xs => hf _ _ (List.Perm.swap _ _ _))
  | trans h1 h2 ih1 ih2 => exact (ih1 f hf).trans (ih2 f hf)

theorem continuousF0_symmetric {xs ys : List ℝ} (h : xs.Perm ys) :
    continuousF0 xs=continuousF0 ys := by
  unfold continuousF0 interpolatedNumerator
  rw [gridExpect_perm (h.map lawAt) numerator (fun a b h => numerator_perm h),h.length_eq]

#print axioms totalValue_perm
#print axioms numerator_perm
#print axioms gridExpect_congr_all
#print axioms linearExpect_exchange
#print axioms gridExpect_swap
#print axioms gridExpect_perm
#print axioms continuousF0_symmetric
#print axioms lawAt_mean
#print axioms linearAt_eq_interp
#print axioms linearAt_monotone
#print axioms linearAt_grid
#print axioms numerator_monotone
#print axioms gridExpect_prefix_mono
#print axioms continuousF0_monotone
#print axioms gridExpect_grid
#print axioms continuousF0_on_grid
#print axioms values_bounds
#print axioms totalValue_bounds
#print axioms numerator_bounds
#print axioms gridExpect_bounds_length
#print axioms continuousF0_bounds
end
end P6AllK
