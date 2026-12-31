import ParityFiber
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace P6AllK

noncomputable section

def indicator (b : Bool) : ℝ := if b then 1 else 0

theorem indicator_nonneg (b : Bool) : 0 ≤ indicator b := by cases b <;> norm_num [indicator]
theorem indicator_le_one (b : Bool) : indicator b ≤ 1 := by cases b <;> norm_num [indicator]

def bonus (xs : List Cell) : ℝ := indicator (inSupport xs)

-- First two independent signs, with probabilities p and q of their false values.
def pairExpectation (xs : List Cell) (a b : Bool → Bool) (p q : ℝ) : ℝ :=
    p*q*bonus ((false,a false)::(false,b false)::xs) +
    p*(1-q)*bonus ((false,a false)::(true,b true)::xs) +
    (1-p)*q*bonus ((true,a true)::(false,b false)::xs) +
    (1-p)*(1-q)*bonus ((true,a true)::(true,b true)::xs)

theorem product_lower (x y : ℝ) (hx : 1/3 ≤ x) (hy : 1/3 ≤ y) :
    (1:ℝ)/9 ≤ x*y := by
  calc
    (1:ℝ)/9 = (1/3)*(1/3) := by norm_num
    _ ≤ x*y := mul_le_mul hx hy (by norm_num) (by linarith)

theorem weighted_bonus_upper (c w : ℝ) (hc : c ≤ 1) (hw : 0 ≤ w) :
    w*c ≤ w := by nlinarith only [mul_le_mul_of_nonneg_left hc hw]

theorem pair_bound (xs : List Cell) (a b : Bool → Bool) (p q : ℝ)
    (hp : 1/3 ≤ p ∧ p ≤ 2/3) (hq : 1/3 ≤ q ∧ q ≤ 2/3) :
    pairExpectation xs a b p q ≤ 8/9 := by
  have hp' : 1/3 ≤ 1-p := by linarith [hp.2]
  have hq' : 1/3 ≤ 1-q := by linarith [hq.2]
  have h00 := product_lower p q hp.1 hq.1
  have h01 := product_lower p (1-q) hp.1 hq'
  have h10 := product_lower (1-p) q hp' hq.1
  have h11 := product_lower (1-p) (1-q) hp' hq'
  have total : p*q + p*(1-q) + (1-p)*q + (1-p)*(1-q) = 1 := by ring
  have obstruction := four_cell xs a b
  by_cases e00 : inSupport ((false,a false)::(false,b false)::xs) = true
  all_goals by_cases e01 : inSupport ((false,a false)::(true,b true)::xs) = true
  all_goals by_cases e10 : inSupport ((true,a true)::(false,b false)::xs) = true
  all_goals by_cases e11 : inSupport ((true,a true)::(true,b true)::xs) = true
  · exact False.elim (obstruction ⟨e00,e01,e10,e11⟩)
  all_goals simp [pairExpectation,bonus,indicator,e00,e01,e10,e11]
  all_goals nlinarith only [h00,h01,h10,h11,total]

/-- Expectation over a list of independent two-point sign distributions. -/
structure TwoPoint where
  near : Bool → Bool
  p : ℝ
  lower : 1/3 ≤ p
  upper : p ≤ 2/3

def tailExpect : List TwoPoint → (List Cell → ℝ) → ℝ
  | [], f => f []
  | d::ds,f =>
    d.p*tailExpect ds (fun xs => f ((false,d.near false)::xs)) +
    (1-d.p)*tailExpect ds (fun xs => f ((true,d.near true)::xs))

theorem tailExpect_bound (ds : List TwoPoint) (f : List Cell → ℝ) (c : ℝ)
    (hf : ∀ xs, f xs ≤ c) : tailExpect ds f ≤ c := by
  induction ds generalizing f with
  | nil => exact hf []
  | cons d ds ih =>
    simp only [tailExpect]
    have hp : 0 ≤ d.p := by linarith [d.lower]
    have hp' : 0 ≤ 1-d.p := by linarith [d.upper]
    have h0 := ih (fun xs => f ((false,d.near false)::xs)) (fun xs => hf _)
    have h1 := ih (fun xs => f ((true,d.near true)::xs)) (fun xs => hf _)
    calc
      _ ≤ d.p*c + (1-d.p)*c := add_le_add (mul_le_mul_of_nonneg_left h0 hp)
        (mul_le_mul_of_nonneg_left h1 hp')
      _ = c := by ring

theorem tailExpect_add (ds : List TwoPoint) (f g : List Cell → ℝ) :
    tailExpect ds (fun xs => f xs + g xs) = tailExpect ds f + tailExpect ds g := by
  induction ds generalizing f g with
  | nil => rfl
  | cons d ds ih =>
    simp only [tailExpect, ih]
    ring

theorem tailExpect_mul (ds : List TwoPoint) (c : ℝ) (f : List Cell → ℝ) :
    tailExpect ds (fun xs => c*f xs) = c*tailExpect ds f := by
  induction ds generalizing f with
  | nil => rfl
  | cons d ds ih =>
    simp only [tailExpect, ih]
    ring

/-- The 8/9 upper bound for every product of K≥2 two-point extreme laws,
represented as a list beginning with two laws and an arbitrary tail. -/
theorem extreme_product_bound (d e : TwoPoint) (ds : List TwoPoint) :
    tailExpect (d::e::ds) bonus ≤ 8/9 := by
  have h := tailExpect_bound ds (fun xs => pairExpectation xs d.near e.near d.p e.p)
    (8/9) (fun xs => pair_bound xs _ _ _ _ ⟨d.lower,d.upper⟩ ⟨e.lower,e.upper⟩)
  unfold pairExpectation at h
  simp only [tailExpect_add,tailExpect_mul] at h
  simp only [tailExpect]
  nlinarith only [h]

#print axioms indicator_nonneg
#print axioms indicator_le_one
#print axioms product_lower
#print axioms weighted_bonus_upper
#print axioms pair_bound
#print axioms tailExpect_bound
#print axioms tailExpect_add
#print axioms tailExpect_mul
#print axioms extreme_product_bound

end
end P6AllK
