import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

namespace GridValidity

/-- Unnormalized mixture coefficients for the four two-point mean-one laws.
The grid is 0, 1/2, 3/2, 2. Distances from 1 are scaled by 2. -/
theorem convex_reconstruction (a b c d : ℝ)
    (hb : 2*a+b=c+2*d) (hm : a+b+c+d=1) :
    let t := 2*a+b
    let u := 3*a*c
    let v := 4*a*d
    let w := 2*b*c
    let z := 3*b*d
    u+v+w+z=t ∧
    u/3+v/2=t*a ∧ w/2+2*z/3=t*b ∧
    2*u/3+w/2=t*c ∧ v/2+z/3=t*d := by
  dsimp
  constructor
  · calc
      3*a*c+4*a*d+2*b*c+3*b*d =
        (2*a+b)*(c+d)+(c+2*d)*(a+b) := by ring
      _ = (2*a+b)*(a+b+c+d) := by rw [← hb]; ring
      _ = 2*a+b := by rw [hm]; ring
  constructor
  · calc
      3*a*c/3+4*a*d/2 = a*(c+2*d) := by ring
      _ = (2*a+b)*a := by rw [← hb]; ring
  constructor
  · calc
      2*b*c/2+2*(3*b*d)/3 = b*(c+2*d) := by ring
      _ = (2*a+b)*b := by rw [← hb]; ring
  constructor <;> ring

theorem positive_balance (a b c d : ℝ)
    (ha : 0≤a) (hd : 0≤d)
    (hb : 2*a+b=c+2*d) (hm : a+b+c+d=1) :
    0 < 2*a+b := by linarith

/-- Any linear payoff bounded on the four extreme laws is bounded
on every probability law on the grid with mean one. -/
theorem linear_validity (a b c d x y z w B : ℝ)
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d)
    (hbal : 2*a+b=c+2*d) (hm : a+b+c+d=1)
    (h0 : x/3+2*z/3≤B) (h1 : x/2+w/2≤B)
    (h2 : y/2+z/2≤B) (h3 : 2*y/3+w/3≤B) :
    a*x+b*y+c*z+d*w≤B := by
  let t := 2*a+b
  let u := 3*a*c
  let v := 4*a*d
  let s := 2*b*c
  let r := 3*b*d
  have ht : 0<t := positive_balance a b c d ha hd hbal hm
  have hu : 0≤u := mul_nonneg (mul_nonneg (by norm_num) ha) hc
  have hv : 0≤v := mul_nonneg (mul_nonneg (by norm_num) ha) hd
  have hs : 0≤s := mul_nonneg (mul_nonneg (by norm_num) hb) hc
  have hr : 0≤r := mul_nonneg (mul_nonneg (by norm_num) hb) hd
  have hmix : u+v+s+r=t ∧
      u/3+v/2=t*a ∧ s/2+2*r/3=t*b ∧
      2*u/3+s/2=t*c ∧ v/2+r/3=t*d :=
    convex_reconstruction a b c d hbal hm
  apply (mul_le_mul_left ht).mp
  calc
    t*(a*x+b*y+c*z+d*w) = (t*a)*x+(t*b)*y+(t*c)*z+(t*d)*w := by ring
    _ = (u/3+v/2)*x+(s/2+2*r/3)*y+(2*u/3+s/2)*z+(v/2+r/3)*w := by
      rw [hmix.2.1, hmix.2.2.1, hmix.2.2.2.1, hmix.2.2.2.2]
    _ = u*(x/3+2*z/3)+v*(x/2+w/2)+s*(y/2+z/2)+r*(2*y/3+w/3) := by ring
    _ ≤ u*B+v*B+s*B+r*B := by
      exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h0 hu)
        (mul_le_mul_of_nonneg_left h1 hv)) (mul_le_mul_of_nonneg_left h2 hs))
        (mul_le_mul_of_nonneg_left h3 hr)
    _ = t*B := by rw [← hmix.1]; ring

/-- Exact bonus matrix expectation for two independent grid coordinates,
bounded by 5/6 (the sharper two-coordinate certificate). -/
theorem two_grid_bonus_bound (a b c d e f g h : ℝ)
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d)
    (he : 0≤e) (hf : 0≤f) (hg : 0≤g) (hh : 0≤h)
    (hp : 2*a+b=c+2*d) (hpm : a+b+c+d=1)
    (hq : 2*e+f=g+2*h) (hqm : e+f+g+h=1) :
    a*(e+h)+b*(f+g)+c*(f+h)+d*(e+g)≤5/6 := by
  apply linear_validity a b c d (e+h) (f+g) (f+h) (e+g) (5/6)
    ha hb hc hd hp hpm
  · have H := linear_validity e f g h (1/3) (2/3) 0 1 (5/6)
        he hf hg hh hq hqm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith
  · have H := linear_validity e f g h 1 0 (1/2) (1/2) (5/6)
        he hf hg hh hq hqm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith
  · have H := linear_validity e f g h 0 1 (1/2) (1/2) (5/6)
        he hf hg hh hq hqm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith
  · have H := linear_validity e f g h (1/3) (2/3) 1 0 (5/6)
        he hf hg hh hq hqm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith

/-- Remove the exact-mean assumption by moving extra mass to the top grid point.
Only monotonicity relative to that point is needed. -/
theorem linear_submean (a b c d x y z w B : ℝ)
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d)
    (hmass : a+b+c+d=1) (hmean : b/2+3*c/2+2*d≤1)
    (hx : x≤w) (hy : y≤w) (hz : z≤w)
    (h0 : x/3+2*z/3≤B) (h1 : x/2+w/2≤B)
    (h2 : y/2+z/2≤B) (h3 : 2*y/3+w/3≤B) :
    a*x+b*y+c*z+d*w≤B := by
  let m := b/2+3*c/2+2*d
  let t := 2-m
  have hm : m≤1 := hmean
  have ht : 0<t := by dsimp [t]; linarith
  have htd : t≠0 := ne_of_gt ht
  have hnew : 0≤d+1-m := by linarith
  have hbal : 2*(a/t)+b/t=c/t+2*((d+1-m)/t) := by
    field_simp [htd]
    dsimp [m]
    linarith
  have hsum : a/t+b/t+c/t+(d+1-m)/t=1 := by
    field_simp [htd]
    dsimp [t]
    linarith
  have H := linear_validity (a/t) (b/t) (c/t) ((d+1-m)/t) x y z w B
    (div_nonneg ha ht.le) (div_nonneg hb ht.le) (div_nonneg hc ht.le)
    (div_nonneg hnew ht.le) hbal hsum h0 h1 h2 h3
  have hupper : a*x+b*y+c*z+d*w≤w := calc
    _ ≤ a*w+b*w+c*w+d*w :=
      add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_left hy hb)) (mul_le_mul_of_nonneg_left hz hc)) le_rfl
    _ = w := by calc
      _ = (a+b+c+d)*w := by ring
      _ = w := by rw [hmass]; ring
  have hu : a*x+b*y+c*z+(d+1-m)*w ≤ t*B := by
    have H' := mul_le_mul_of_nonneg_left H ht.le
    calc
      a*x+b*y+c*z+(d+1-m)*w = t*(a/t*x+b/t*y+c/t*z+(d+1-m)/t*w) := by
        field_simp [htd]
      _ ≤ t*B := H'
  apply (mul_le_mul_left ht).mp
  calc
    t*(a*x+b*y+c*z+d*w) =
        (a*x+b*y+c*z+d*w)+(1-m)*(a*x+b*y+c*z+d*w) := by dsimp [t]; ring
    _ ≤ (a*x+b*y+c*z+d*w)+(1-m)*w :=
      add_le_add_left (mul_le_mul_of_nonneg_left hupper (by linarith)) _
    _ = a*x+b*y+c*z+(d+1-m)*w := by ring
    _ ≤ t*B := hu

/-- Exact grid payoff for two independent arbitrary real probability vectors
with means at most one. The numerator is 124 F₀. -/
theorem two_grid_payoff_submean (a b c d e f g h : ℝ)
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d)
    (he : 0≤e) (hf : 0≤f) (hg : 0≤g) (hh : 0≤h)
    (hp : a+b+c+d=1) (hpm : b/2+3*c/2+2*d≤1)
    (hq : e+f+g+h=1) (hqm : f/2+3*g/2+2*h≤1) :
    a*(18*e+27*f+81*g+126*h)+b*(27*e+72*f+126*g+135*h)+
    c*(81*e+126*f+162*g+207*h)+d*(126*e+135*f+207*g+216*h)≤124 := by
  apply linear_submean a b c d
    (18*e+27*f+81*g+126*h) (27*e+72*f+126*g+135*h)
    (81*e+126*f+162*g+207*h) (126*e+135*f+207*g+216*h) 124
    ha hb hc hd hp hpm
  · linarith
  · linarith
  · linarith
  · have H := linear_submean e f g h 60 93 135 180 124
        he hf hg hh hq hqm (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith
  · have H := linear_submean e f g h 72 81 144 171 124
        he hf hg hh hq hqm (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith
  · have H := linear_submean e f g h 54 99 144 171 124
        he hf hg hh hq hqm (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith
  · have H := linear_submean e f g h 60 93 153 162 124
        he hf hg hh hq hqm (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith

#print axioms two_grid_payoff_submean
#print axioms linear_submean

#print axioms convex_reconstruction
#print axioms positive_balance
#print axioms linear_validity
#print axioms two_grid_bonus_bound
end GridValidity
