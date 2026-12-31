import DependentLaw
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp

open scoped BigOperators
namespace P6AllK
noncomputable section

theorem centered_value (z : Cell) : (centered z : ℝ) = 2*(value z-1) := by
  rcases z with ⟨s,a⟩
  cases s <;> cases a <;> norm_num [centered,value]

theorem qExpect_congr (n : Nat) (f g : List Cell → ℝ)
    (h : ∀ xs, xs.length=n → f xs=g xs) : qExpect n f=qExpect n g := by
  unfold qExpect
  rw [sumWords_congr n _ _ (fun xs hx => by rw [h xs hx])]

theorem qExpect_nonneg (n : Nat) (f : List Cell → ℝ)
    (h : ∀ xs, xs.length=n → 0≤f xs) : 0≤qExpect n f := by
  unfold qExpect
  exact div_nonneg (sumWords_nonneg n _ (fun xs hx => mul_nonneg (Nat.cast_nonneg _) (h xs hx)))
    (Z_positive n).le

theorem qExpect_mono (n : Nat) (f g : List Cell → ℝ)
    (h : ∀ xs, xs.length=n → f xs≤g xs) : qExpect n f≤qExpect n g := by
  have H := qExpect_nonneg n (fun xs => g xs + (-1)*f xs) (fun xs hx => by dsimp only; linarith [h xs hx])
  rw [qExpect_add,qExpect_mul] at H
  linarith

theorem qExpect_sum (n : Nat) (s : Finset Nat) (f : Nat → List Cell → ℝ) :
    qExpect n (fun xs => ∑ i ∈ s, f i xs) = ∑ i ∈ s, qExpect n (f i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact qExpect_const n 0
  | insert a s ha ih => simp only [Finset.sum_insert ha,qExpect_add,ih]

theorem qExpect_value_one (n i : Nat) (hi : i<n) :
    qExpect n (fun xs => value (coord xs i)) = 1 := by
  let j := n-i-1
  have eqn : i+1+j=n := by dsimp [j]; omega
  have H := qExpect_increment_fair i j (fun _ _ => 1)
  rw [eqn] at H
  simp only [one_mul,centered_value] at H
  have HE : (fun xs => 2*(value (coord xs i)-1)) =
      (fun xs => 2*(value (coord xs i)+(-1:ℝ))) := by funext xs; ring
  rw [HE,qExpect_mul,qExpect_add,qExpect_const] at H
  linarith

theorem totalValue_range (xs : List Cell) :
    totalValue xs = ∑ i ∈ Finset.range xs.length, value (coord xs i) := by
  induction xs with
  | nil => simp [totalValue]
  | cons z xs ih =>
    simp only [List.length_cons,Finset.sum_range_succ']
    simp only [coord,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some]
    change value z+totalValue xs = _ 
    rw [ih]
    unfold coord
    ring

theorem qExpect_totalValue (n : Nat) : qExpect n totalValue = (n:ℝ) := by
  have H := qExpect_congr n totalValue (fun xs => ∑ i ∈ Finset.range n, value (coord xs i))
    (fun xs hx => by rw [totalValue_range,hx])
  rw [H,qExpect_sum]
  calc
    _ = ∑ _i ∈ Finset.range n, (1:ℝ) := Finset.sum_congr rfl
      (fun i hi => qExpect_value_one n i (Finset.mem_range.mp hi))
    _ = (n:ℝ) := by simp

theorem qExpect_numerator (n : Nat) : qExpect n numerator = 3*(n:ℝ)+1 := by
  unfold numerator
  rw [qExpect_add,qExpect_mul,qExpect_totalValue,qExpect_bonus]

def divisor (n : Nat) : ℝ := 3*n+8/9
def gridF0 (n : Nat) (xs : List Cell) : ℝ := numerator xs / divisor n

theorem divisor_pos (n : Nat) : 0 < divisor n := by
  unfold divisor
  positivity

theorem qExpect_gridF0 (n : Nat) :
    qExpect n (gridF0 n) = (3*(n:ℝ)+1)/divisor n := by
  have H : gridF0 n = fun xs => (divisor n)⁻¹*numerator xs := by
    funext xs
    unfold gridF0
    ring
  rw [H,qExpect_mul,qExpect_numerator]
  ring

/-- Normalized dependent witness strictly separates the grid payoff from
every Q-subfair function, at every dimension. Strategy fairness is a separate theorem. -/
theorem grid_no_domination (n : Nat) (M : List Cell → ℝ) (hM : qExpect n M≤1) :
    ¬ ∀ xs, xs.length = n → gridF0 n xs≤M xs := by
  intro h
  have hmono := qExpect_mono n (gridF0 n) M h
  have h' := hmono.trans hM
  rw [qExpect_gridF0] at h'
  have h'' := (div_le_iff₀ (divisor_pos n)).mp h'
  unfold divisor at h''
  linarith

/-- Quantitative gap in expected payoff, before smoothing. -/
theorem grid_expected_gap (n : Nat) (M : List Cell → ℝ) (hM : qExpect n M≤1) :
    1/(9*divisor n) ≤ qExpect n (gridF0 n)-qExpect n M := by
  rw [qExpect_gridF0]
  have h : (3*(n:ℝ)+1)/divisor n = 1+1/(9*divisor n) := by
    unfold divisor
    have hd : (3*(n:ℝ)+8/9) ≠ 0 := ne_of_gt (divisor_pos n)
    field_simp [hd]
    ring
  rw [h]
  linarith

#print axioms centered_value
#print axioms qExpect_congr
#print axioms qExpect_nonneg
#print axioms qExpect_mono
#print axioms qExpect_sum
#print axioms qExpect_value_one
#print axioms totalValue_range
#print axioms qExpect_totalValue
#print axioms qExpect_numerator
#print axioms divisor_pos
#print axioms qExpect_gridF0
#print axioms grid_no_domination
#print axioms grid_expected_gap
end
end P6AllK
