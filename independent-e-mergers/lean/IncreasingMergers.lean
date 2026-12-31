import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace IncreasingMergers

def q19 : List (List ℤ) :=
  [[1,0,0,1],[0,4,4,0],[0,4,0,2],[1,0,2,0]]

def f0124 : List (List ℤ) :=
  [[18,27,81,126],[27,72,126,135],[81,126,162,207],[126,135,207,216]]

def dot (a b : List ℤ) : ℤ := (List.zipWith (· * ·) a b).sum

def qcols : List (List ℤ) :=
  (List.range 4).map (fun j => q19.map (fun row => row[j]?.getD 0))

theorem nonnegativeGridMass : q19.flatten.all (fun z => decide (0 ≤ z)) = true := by decide

theorem gridMass : q19.flatten.sum = 19 := by decide

theorem conditionalMeanRows :
    q19.map (fun row => dot row [-2,-1,1,2]) = [0,0,0,0] := by decide

theorem conditionalMeanCols :
    qcols.map (fun col => dot col [-2,-1,1,2]) = [0,0,0,0] := by decide

theorem gridPayoff : dot q19.flatten f0124.flatten = 2394 := by decide

theorem positivePayoffGap : (2394 : ℤ) * 62 = 63 * 19 * 124 := by decide

/-- CHSH contradiction with two independent sign bits and fixed affine terms
    arising from the remaining coordinates of the parity equation. -/
theorem noFourParityEquations (a0 a1 b0 b1 c u v : Bool) :
    ¬ (Bool.xor a0 b0 = c ∧
       Bool.xor a0 b1 = Bool.xor c v ∧
       Bool.xor a1 b0 = Bool.xor c u ∧
       Bool.xor a1 b1 = Bool.xor (Bool.xor (Bool.xor c u) v) true) := by
  cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;>
    cases c <;> cases u <;> cases v <;> decide

/-- A single failed sign pair of mass at least 1/9 bounds successful mass. -/
theorem productBoundFromFailure (good bad : ℝ)
    (hsum : good + bad = 1) (hbad : 1/9 ≤ bad) : good ≤ 8/9 := by
  linarith

#print axioms nonnegativeGridMass
#print axioms gridMass
#print axioms conditionalMeanRows
#print axioms conditionalMeanCols
#print axioms gridPayoff
#print axioms positivePayoffGap
#print axioms noFourParityEquations
#print axioms productBoundFromFailure

end IncreasingMergers
