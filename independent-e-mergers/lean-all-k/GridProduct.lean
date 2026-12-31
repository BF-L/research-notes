import ProductBound
import GridValidity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace P6AllK
noncomputable section

structure Law where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  ha : 0 ≤ a
  hb : 0 ≤ b
  hc : 0 ≤ c
  hd : 0 ≤ d
  mass : a+b+c+d = 1

def LawMeanOne (p : Law) : Prop := 2*p.a+p.b = p.c+2*p.d

def linearExpect (p : Law) (f : Cell → ℝ) : ℝ :=
  p.a*f (false,false)+p.b*f (false,true)+p.c*f (true,true)+p.d*f (true,false)

def twoExpect (d : TwoPoint) (f : Cell → ℝ) : ℝ :=
  d.p*f (false,d.near false)+(1-d.p)*f (true,d.near true)

theorem linear_extreme_bound (p : Law) (hp : LawMeanOne p) (f : Cell → ℝ) (B : ℝ)
    (he : ∀ d : TwoPoint, twoExpect d f ≤ B) : linearExpect p f ≤ B := by
  unfold linearExpect
  apply GridValidity.linear_validity p.a p.b p.c p.d _ _ _ _ B p.ha p.hb p.hc p.hd hp p.mass
  · have h := he ⟨id, 1/3, by norm_num, by norm_num⟩
    simp [twoExpect] at h
    linarith
  · have h := he ⟨fun _ => false, 1/2, by norm_num, by norm_num⟩
    simp [twoExpect] at h
    linarith
  · have h := he ⟨fun _ => true, 1/2, by norm_num, by norm_num⟩
    simp [twoExpect] at h
    linarith
  · have h := he ⟨not, 2/3, by norm_num, by norm_num⟩
    simp [twoExpect] at h
    linarith

theorem linearExpect_add (p : Law) (f g : Cell → ℝ) :
    linearExpect p (fun z => f z + g z) = linearExpect p f + linearExpect p g := by
  unfold linearExpect; ring
theorem linearExpect_mul (p : Law) (c : ℝ) (f : Cell → ℝ) :
    linearExpect p (fun z => c*f z) = c*linearExpect p f := by
  unfold linearExpect; ring

theorem two_general_bound (p q : Law) (hp : LawMeanOne p) (hq : LawMeanOne q)
    (xs : List Cell) :
    linearExpect p (fun x => linearExpect q (fun y => bonus (x::y::xs))) ≤ 8/9 := by
  apply linear_extreme_bound p hp
  intro d
  have H := linear_extreme_bound q hq (fun y =>
    d.p*bonus ((false,d.near false)::y::xs) +
    (1-d.p)*bonus ((true,d.near true)::y::xs)) (8/9) (fun e => by
      unfold twoExpect
      have h := pair_bound xs d.near e.near d.p e.p ⟨d.lower,d.upper⟩ ⟨e.lower,e.upper⟩
      unfold pairExpectation at h
      nlinarith only [h])
  simpa only [linearExpect_add,linearExpect_mul,twoExpect] using H

def gridExpect : List Law → (List Cell → ℝ) → ℝ
  | [],f => f []
  | p::ps,f => linearExpect p (fun x => gridExpect ps (fun xs => f (x::xs)))

theorem gridExpect_bound (ps : List Law) (f : List Cell → ℝ) (c : ℝ)
    (hf : ∀ xs, f xs ≤ c) : gridExpect ps f ≤ c := by
  induction ps generalizing f with
  | nil => exact hf []
  | cons p ps ih =>
    unfold gridExpect linearExpect
    have h0 := ih (fun xs => f ((false,false)::xs)) (fun xs => hf _)
    have h1 := ih (fun xs => f ((false,true)::xs)) (fun xs => hf _)
    have h2 := ih (fun xs => f ((true,true)::xs)) (fun xs => hf _)
    have h3 := ih (fun xs => f ((true,false)::xs)) (fun xs => hf _)
    calc
      _ ≤ p.a*c+p.b*c+p.c*c+p.d*c :=
        add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h0 p.ha)
          (mul_le_mul_of_nonneg_left h1 p.hb)) (mul_le_mul_of_nonneg_left h2 p.hc))
          (mul_le_mul_of_nonneg_left h3 p.hd)
      _ = c := by calc
        _ = (p.a+p.b+p.c+p.d)*c := by ring
        _ = c := by rw [p.mass]; ring

theorem gridExpect_add (ps : List Law) (f g : List Cell → ℝ) :
    gridExpect ps (fun xs => f xs+g xs) = gridExpect ps f + gridExpect ps g := by
  induction ps generalizing f g with
  | nil => rfl
  | cons p ps ih => simp only [gridExpect,ih,linearExpect_add]

theorem gridExpect_mul (ps : List Law) (b : ℝ) (f : List Cell → ℝ) :
    gridExpect ps (fun xs => b*f xs) = b*gridExpect ps f := by
  induction ps generalizing f with
  | nil => rfl
  | cons p ps ih => simp only [gridExpect,ih,linearExpect_mul]

theorem gridExpect_linear_exchange (ps : List Law) (p : Law) (f : Cell → List Cell → ℝ) :
    gridExpect ps (fun xs => linearExpect p (fun z => f z xs)) =
    linearExpect p (fun z => gridExpect ps (f z)) := by
  unfold linearExpect
  simp only [gridExpect_add,gridExpect_mul]

/-- Full mean-one product bound: the first two independent marginals have
mean one; the arbitrary tail merely needs probability masses. Thus it holds
for every K≥2 with every marginal of mean one. -/
theorem allK_grid_bonus_bound (p q : Law) (ps : List Law)
    (hp : LawMeanOne p) (hq : LawMeanOne q) :
    gridExpect (p::q::ps) bonus ≤ 8/9 := by
  have H := gridExpect_bound ps (fun xs =>
    linearExpect p (fun x => linearExpect q (fun y => bonus (x::y::xs)))) (8/9)
    (fun xs => two_general_bound p q hp hq xs)
  rw [gridExpect_linear_exchange] at H
  simp only [gridExpect_linear_exchange] at H
  exact H

#print axioms linear_extreme_bound
#print axioms linearExpect_add
#print axioms linearExpect_mul
#print axioms two_general_bound
#print axioms gridExpect_bound
#print axioms gridExpect_add
#print axioms gridExpect_mul
#print axioms gridExpect_linear_exchange
#print axioms allK_grid_bonus_bound
end
end P6AllK
