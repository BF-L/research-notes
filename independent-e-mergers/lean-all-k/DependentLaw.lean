import GridPayoff
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace P6AllK
noncomputable section

def fourSum (f : Cell → ℝ) : ℝ :=
  f (false,false)+f (false,true)+f (true,true)+f (true,false)

def sumWords : Nat → (List Cell → ℝ) → ℝ
  | 0,f => f []
  | n+1,f => fourSum (fun z => sumWords n (fun xs => f (z::xs)))

theorem sumWords_add (n : Nat) (f g : List Cell → ℝ) :
    sumWords n (fun xs => f xs+g xs) = sumWords n f + sumWords n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [sumWords,fourSum,ih]; ring

theorem sumWords_mul (n : Nat) (c : ℝ) (f : List Cell → ℝ) :
    sumWords n (fun xs => c*f xs) = c*sumWords n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [sumWords,fourSum,ih]; ring

theorem sumWords_zero (n : Nat) : sumWords n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumWords,fourSum,ih]

theorem sumWords_nonneg (n : Nat) (f : List Cell → ℝ)
    (h : ∀ xs, xs.length = n → 0 ≤ f xs) : 0 ≤ sumWords n f := by
  induction n generalizing f with
  | zero => exact h [] rfl
  | succ n ih =>
    simp only [sumWords,fourSum]
    have h' (z : Cell) : 0 ≤ sumWords n (fun xs => f (z::xs)) :=
      ih _ (fun xs hx => h _ (by simp [hx]))
    exact add_nonneg (add_nonneg (add_nonneg (h' _) (h' _)) (h' _)) (h' _)

theorem sumWords_congr (n : Nat) (f g : List Cell → ℝ)
    (h : ∀ xs, xs.length=n → f xs=g xs) : sumWords n f = sumWords n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    have h' (z : Cell) : sumWords n (fun xs => f (z::xs)) =
        sumWords n (fun xs => g (z::xs)) :=
      ih _ _ (fun xs hx => h _ (by simp [hx]))
    simp only [sumWords,fourSum,h']

theorem sumWords_split (n m : Nat) (f : List Cell → ℝ) :
    sumWords (n+m) f = sumWords n (fun pre => sumWords m (fun post => f (pre++post))) := by
  induction n generalizing f with
  | zero => simp [sumWords]
  | succ n ih => simp only [Nat.succ_add,sumWords,fourSum,ih,List.cons_append]

theorem sumWords_four_exchange (n : Nat) (f : Cell → List Cell → ℝ) :
    fourSum (fun z => sumWords n (f z)) = sumWords n (fun xs => fourSum (fun z => f z xs)) := by
  simp [fourSum,sumWords_add]

theorem sumWords_replicate_lower (n : Nat) (f : List Cell → ℝ)
    (h : ∀ xs, xs.length = n → 0 ≤ f xs) :
    f (List.replicate n (false,false)) ≤ sumWords n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    have h' (z : Cell) : ∀ xs, xs.length=n → 0 ≤ f (z::xs) :=
      fun xs hx => h _ (by simp [hx])
    have h0 := ih (fun xs => f ((false,false)::xs)) (h' _)
    have h1 := sumWords_nonneg n (fun xs => f ((false,true)::xs)) (h' _)
    have h2 := sumWords_nonneg n (fun xs => f ((true,true)::xs)) (h' _)
    have h3 := sumWords_nonneg n (fun xs => f ((true,false)::xs)) (h' _)
    simp only [List.replicate_succ,sumWords,fourSum]
    linarith

def Z (n : Nat) : ℝ := sumWords n (fun xs => (rawWeight xs : ℝ))

theorem Z_positive (n : Nat) : 0 < Z n := by
  have h := sumWords_replicate_lower n (fun xs => (rawWeight xs : ℝ)) (fun _ _ => Nat.cast_nonneg _)
  dsimp only at h
  rw [raw_weight_all_zero] at h
  norm_num at h
  unfold Z
  linarith

/-- Weighted fiber moment at an arbitrary coordinate, over real payoffs. -/
theorem real_fiber_moment (pre post : List Cell) :
    fourSum (fun z => (rawWeight (pre++z::post) : ℝ)*(centered z : ℝ)) = 0 := by
  have h := full_fiber_moment_at_position pre post
  unfold fourSum
  dsimp only
  exact_mod_cast (show (rawWeight (pre++(false,false)::post) : Int)*centered (false,false) +
    (rawWeight (pre++(false,true)::post) : Int)*centered (false,true) +
    (rawWeight (pre++(true,true)::post) : Int)*centered (true,true) +
    (rawWeight (pre++(true,false)::post) : Int)*centered (true,false) = 0 by omega)

theorem scaled_fiber_moment (pre post : List Cell) (c : ℝ) :
    fourSum (fun z => (rawWeight (pre++z::post) : ℝ)*c*(centered z : ℝ)) = 0 := by
  calc
    _ = c*fourSum (fun z => (rawWeight (pre++z::post) : ℝ)*(centered z : ℝ)) := by unfold fourSum; ring
    _ = 0 := by rw [real_fiber_moment]; ring

/-- All other-coordinate coefficients, with no sign or boundedness restriction,
have vanishing unnormalised expected centered increment. -/
theorem arbitrary_coefficient_fair (i j : Nat) (coef : List Cell → List Cell → ℝ) :
    sumWords i (fun pre => fourSum (fun z =>
      sumWords j (fun post =>
        (rawWeight (pre++z::post) : ℝ)*coef pre post*(centered z : ℝ)))) = 0 := by
  apply Eq.trans _ (sumWords_zero i)
  apply sumWords_congr
  intro pre hp
  rw [sumWords_four_exchange]
  apply Eq.trans _ (sumWords_zero j)
  apply sumWords_congr
  intro post hpost
  exact scaled_fiber_moment pre post (coef pre post)


theorem sumWords_split_at (i j : Nat) (f : List Cell → ℝ) :
    sumWords (i+1+j) f = sumWords i (fun pre =>
      fourSum (fun z => sumWords j (fun post => f (pre++z::post)))) := by
  rw [show i+1+j = i+(j+1) by omega, sumWords_split]
  rfl

theorem list_position (pre post : List Cell) (z : Cell) :
    (pre++z::post).take pre.length = pre ∧
    (pre++z::post).drop (pre.length+1) = post ∧
    (pre++z::post)[pre.length]? = some z := by
  induction pre with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append,List.length_cons,List.take_succ_cons,
      List.drop_succ_cons,List.getElem?_cons_succ]
    simp [ih]

def coord (xs : List Cell) (i : Nat) : Cell :=
  xs[i]?.getD (false,false)

theorem global_increment_fair (i j : Nat) (coef : List Cell → List Cell → ℝ) :
    sumWords (i+1+j) (fun xs =>
      (rawWeight xs : ℝ)*coef (xs.take i) (xs.drop (i+1))*(centered (coord xs i) : ℝ)) = 0 := by
  rw [sumWords_split_at]
  have H := arbitrary_coefficient_fair i j coef
  rw [← H]
  apply sumWords_congr
  intro pre hp
  unfold fourSum
  have h (z : Cell) :
      sumWords j (fun post =>
        (rawWeight (pre++z::post) : ℝ)*
        coef ((pre++z::post).take i) ((pre++z::post).drop (i+1))*
        (centered (coord (pre++z::post) i) : ℝ)) =
      sumWords j (fun post => (rawWeight (pre++z::post) : ℝ)*coef pre post*(centered z : ℝ)) := by
    apply sumWords_congr
    intro post hpost
    have hpos := list_position pre post z
    rw [← hp,hpos.1,hpos.2.1,coord,hpos.2.2]
    rfl
  simp only [h]

def qExpect (n : Nat) (f : List Cell → ℝ) : ℝ :=
  sumWords n (fun xs => (rawWeight xs : ℝ)*f xs)/Z n

theorem qExpect_const (n : Nat) (c : ℝ) : qExpect n (fun _ => c) = c := by
  unfold qExpect
  have h : (fun xs : List Cell => (rawWeight xs : ℝ)*c) =
      (fun xs : List Cell => c*(rawWeight xs : ℝ)) := by funext xs; ring
  rw [h,sumWords_mul]
  change c*Z n/Z n = c
  field_simp [ne_of_gt (Z_positive n)]

theorem qExpect_add (n : Nat) (f g : List Cell → ℝ) :
    qExpect n (fun xs => f xs+g xs) = qExpect n f + qExpect n g := by
  unfold qExpect
  simp only [mul_add,sumWords_add,add_div]

theorem qExpect_mul (n : Nat) (c : ℝ) (f : List Cell → ℝ) :
    qExpect n (fun xs => c*f xs) = c*qExpect n f := by
  unfold qExpect
  have h : (fun xs : List Cell => (rawWeight xs : ℝ)*(c*f xs)) =
      (fun xs : List Cell => c*((rawWeight xs : ℝ)*f xs)) := by funext xs; ring
  rw [h,sumWords_mul]
  ring

theorem qExpect_bonus (n : Nat) : qExpect n bonus = 1 := by
  unfold qExpect
  have h (xs : List Cell) : (rawWeight xs : ℝ)*bonus xs = (rawWeight xs : ℝ) := by
    unfold rawWeight bonus indicator
    cases inSupport xs <;> simp
  have HH := sumWords_congr n (fun xs => (rawWeight xs : ℝ)*bonus xs) (fun xs => (rawWeight xs : ℝ)) (fun xs _ => h xs)
  rw [HH]
  change Z n/Z n = 1
  exact div_self (ne_of_gt (Z_positive n))

theorem qExpect_increment_fair (i j : Nat) (coef : List Cell → List Cell → ℝ) :
    qExpect (i+1+j) (fun xs => coef (xs.take i) (xs.drop (i+1))*(centered (coord xs i) : ℝ)) = 0 := by
  unfold qExpect
  simp_rw [← mul_assoc]
  rw [global_increment_fair,zero_div]

#print axioms sumWords_split_at
#print axioms list_position
#print axioms global_increment_fair
#print axioms qExpect_const
#print axioms qExpect_add
#print axioms qExpect_mul
#print axioms qExpect_bonus
#print axioms qExpect_increment_fair

#print axioms sumWords_add
#print axioms sumWords_mul
#print axioms sumWords_zero
#print axioms sumWords_nonneg
#print axioms sumWords_congr
#print axioms sumWords_split
#print axioms sumWords_four_exchange
#print axioms sumWords_replicate_lower
#print axioms Z_positive
#print axioms real_fiber_moment
#print axioms scaled_fiber_moment
#print axioms arbitrary_coefficient_fair
end
end P6AllK
