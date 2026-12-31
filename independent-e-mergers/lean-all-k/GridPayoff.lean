import GridProduct
import Mathlib.Tactic.FieldSimp

namespace P6AllK
noncomputable section

def value (x : Cell) : ℝ := if x.1 then (if x.2 then 3/2 else 2) else (if x.2 then 1/2 else 0)

def totalValue (xs : List Cell) : ℝ := (xs.map value).sum

def numerator (xs : List Cell) : ℝ := 3*totalValue xs+bonus xs

def lawMean (p : Law) : ℝ := p.b/2+3*p.c/2+2*p.d

def TopMonotone (f : List Cell → ℝ) : Prop :=
  ∀ pre post c, f (pre++c::post) ≤ f (pre++(true,false)::post)

theorem map_value_sum_append (xs ys : List Cell) :
    (List.map value (xs++ys)).sum = (List.map value xs).sum + (List.map value ys).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append,List.map_cons,List.sum_cons,ih]
    ring

theorem numerator_top : TopMonotone numerator := by
  intro pre post c
  have h1 := indicator_le_one (inSupport (pre++c::post))
  have h2 := indicator_nonneg (inSupport (pre++(true,false)::post))
  unfold numerator totalValue bonus
  simp only [map_value_sum_append, List.map_cons, List.sum_cons]
  rcases c with ⟨s,a⟩
  cases s <;> cases a
  · simp only [value, Bool.false_eq_true, if_false, if_true] at *
    linarith
  · simp only [value, Bool.false_eq_true, if_false, if_true] at *
    linarith
  · rfl
  · simp only [value, if_true, Bool.false_eq_true, if_false] at *
    linarith

theorem linearExpect_const (p : Law) (c : ℝ) : linearExpect p (fun _ => c) = c := by
  unfold linearExpect
  calc
    _ = (p.a+p.b+p.c+p.d)*c := by ring
    _ = c := by rw [p.mass]; ring

theorem gridExpect_const (ps : List Law) (c : ℝ) : gridExpect ps (fun _ => c) = c := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [gridExpect,ih,linearExpect_const]

theorem gridExpect_mono (ps : List Law) (f g : List Cell → ℝ)
    (h : ∀ xs, f xs ≤ g xs) : gridExpect ps f ≤ gridExpect ps g := by
  induction ps generalizing f g with
  | nil => exact h []
  | cons p ps ih =>
    unfold gridExpect linearExpect
    exact add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (ih _ _ (fun xs => h _)) p.ha)
      (mul_le_mul_of_nonneg_left (ih _ _ (fun xs => h _)) p.hb))
      (mul_le_mul_of_nonneg_left (ih _ _ (fun xs => h _)) p.hc))
      (mul_le_mul_of_nonneg_left (ih _ _ (fun xs => h _)) p.hd)

theorem law_mean_one (p : Law) (hp : LawMeanOne p) : lawMean p = 1 := by
  unfold lawMean
  unfold LawMeanOne at hp
  linarith [p.mass, hp]

theorem gridExpect_totalValue (ps : List Law) :
    gridExpect ps totalValue = (ps.map lawMean).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have h (z : Cell) : gridExpect ps (fun xs => totalValue (z::xs)) =
        value z+gridExpect ps totalValue := by
      have eq : (fun xs => totalValue (z::xs)) = (fun xs => value z+totalValue xs) := rfl
      rw [eq,gridExpect_add,gridExpect_const]
    simp only [gridExpect,h,ih,List.map_cons,List.sum_cons,linearExpect]
    set t := (ps.map lawMean).sum
    unfold lawMean value
    norm_num
    nlinarith only [p.mass,congrArg (fun x : ℝ => x*t) p.mass]

theorem mean_one_sum (ps : List Law) (h : ∀ p ∈ ps, LawMeanOne p) :
    (ps.map lawMean).sum = (ps.length : ℝ) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ]
    rw [law_mean_one p (h p (by simp)), ih (fun d hd => h d (by simp [hd]))]
    ring

theorem gridExpect_numerator (ps : List Law) :
    gridExpect ps numerator = 3*(ps.map lawMean).sum+gridExpect ps bonus := by
  unfold numerator
  rw [gridExpect_add,gridExpect_mul,gridExpect_totalValue]

theorem allK_grid_numerator_mean_one (p q : Law) (ps : List Law)
    (h : ∀ d ∈ p::q::ps, LawMeanOne d) :
    gridExpect (p::q::ps) numerator ≤ 3*((p::q::ps).length : ℝ)+8/9 := by
  rw [gridExpect_numerator,mean_one_sum _ h]
  have hb := allK_grid_bonus_bound p q ps (h p (by simp)) (h q (by simp))
  linarith

/-- Correct a submean law by mixing it with its top point, using the
same explicit transformation as the original two-coordinate proof. -/
def raiseLaw (p : Law) (h : lawMean p ≤ 1) : Law := by
  let t := 2-lawMean p
  have ht : 0<t := by dsimp [t]; linarith
  refine ⟨p.a/t,p.b/t,p.c/t,(p.d+1-lawMean p)/t,
    div_nonneg p.ha ht.le,div_nonneg p.hb ht.le,div_nonneg p.hc ht.le,
    div_nonneg (by linarith [p.hd]) ht.le,?_⟩
  field_simp [ne_of_gt ht]
  dsimp [t]
  linarith [p.mass]

theorem raise_mean_one (p : Law) (h : lawMean p ≤ 1) : LawMeanOne (raiseLaw p h) := by
  unfold LawMeanOne raiseLaw
  dsimp
  have ht : 2-lawMean p ≠ 0 := by linarith
  field_simp [ht]
  unfold lawMean
  linarith [p.mass]

theorem raise_dominates (p : Law) (h : lawMean p ≤ 1) (f : Cell → ℝ)
    (hf : ∀ z, f z ≤ f (true,false)) :
    linearExpect p f ≤ linearExpect (raiseLaw p h) f := by
  have ht : 0 < 2-lawMean p := by linarith
  have hupper : linearExpect p f ≤ f (true,false) := by
    unfold linearExpect
    calc
      _ ≤ p.a*f (true,false)+p.b*f (true,false)+p.c*f (true,false)+p.d*f (true,false) :=
        add_le_add (add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left (hf _) p.ha)
          (mul_le_mul_of_nonneg_left (hf _) p.hb))
          (mul_le_mul_of_nonneg_left (hf _) p.hc)) le_rfl
      _ = f (true,false) := by
        calc
          _ = (p.a+p.b+p.c+p.d)*f (true,false) := by ring
          _ = _ := by rw [p.mass]; ring
  apply (mul_le_mul_left ht).mp
  calc
    _ = linearExpect p f + (1-lawMean p)*linearExpect p f := by ring
    _ ≤ linearExpect p f + (1-lawMean p)*f (true,false) :=
      add_le_add_left (mul_le_mul_of_nonneg_left hupper (by linarith)) _
    _ = (2-lawMean p)*linearExpect (raiseLaw p h) f := by
      unfold raiseLaw linearExpect
      field_simp [ne_of_gt ht]
      ring

structure SubLaw extends Law where
  submean : lawMean toLaw ≤ 1

def raised (p : SubLaw) : Law := raiseLaw p.toLaw p.submean

theorem prefix_top (f : List Cell → ℝ) (h : TopMonotone f) (z : Cell) :
    TopMonotone (fun xs => f (z::xs)) := by
  intro pre post c
  exact h (z::pre) post c

theorem gridExpect_raise (ps : List SubLaw) (f : List Cell → ℝ) (h : TopMonotone f) :
    gridExpect (ps.map SubLaw.toLaw) f ≤ gridExpect (ps.map raised) f := by
  induction ps generalizing f with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons,gridExpect]
    have hpoint (z : Cell) := ih (fun xs => f (z::xs)) (prefix_top f h z)
    have hfirst : linearExpect p.toLaw (fun z => gridExpect (ps.map SubLaw.toLaw) (fun xs => f (z::xs))) ≤
        linearExpect p.toLaw (fun z => gridExpect (ps.map raised) (fun xs => f (z::xs))) := by
      unfold linearExpect
      exact add_le_add (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left (hpoint _) p.ha)
        (mul_le_mul_of_nonneg_left (hpoint _) p.hb))
        (mul_le_mul_of_nonneg_left (hpoint _) p.hc))
        (mul_le_mul_of_nonneg_left (hpoint _) p.hd)
    apply hfirst.trans
    apply raise_dominates p.toLaw p.submean
    intro z
    exact gridExpect_mono _ _ _ (fun xs => h [] xs z)

theorem allK_grid_payoff_submean (p q : SubLaw) (ps : List SubLaw) :
    gridExpect ((p::q::ps).map SubLaw.toLaw) numerator ≤ 3*((p::q::ps).length : ℝ)+8/9 := by
  apply (gridExpect_raise (p::q::ps) numerator numerator_top).trans
  have H : ∀ d ∈ (p::q::ps).map raised, LawMeanOne d := by
    intro d hd
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hd
    exact raise_mean_one u.toLaw u.submean
  have hh := allK_grid_numerator_mean_one (raised p) (raised q) (ps.map raised) H
  simpa using hh

#print axioms map_value_sum_append
#print axioms numerator_top
#print axioms linearExpect_const
#print axioms gridExpect_const
#print axioms gridExpect_mono
#print axioms law_mean_one
#print axioms gridExpect_totalValue
#print axioms mean_one_sum
#print axioms gridExpect_numerator
#print axioms allK_grid_numerator_mean_one
#print axioms raise_mean_one
#print axioms raise_dominates
#print axioms prefix_top
#print axioms gridExpect_raise
#print axioms allK_grid_payoff_submean
end
end P6AllK
