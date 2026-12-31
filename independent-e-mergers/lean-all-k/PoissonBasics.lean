import LipschitzAllK
import Mathlib.Probability.Distributions.Poisson
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

open scoped BigOperators
open Set ProbabilityTheory
namespace P6AllK
noncomputable section

def pm (r : ℝ) (j : Nat) : ℝ := Real.exp (-r)*r^j/j.factorial

theorem pm_sum (r : ℝ) (hr : 0≤r) : HasSum (pm r) 1 :=
  poissonPMFRealSum ⟨r,hr⟩

theorem pm_nonneg (r : ℝ) (hr : 0≤r) (j : Nat) : 0≤pm r j := by
  unfold pm; positivity

theorem pm_shift (r : ℝ) (j : Nat) :
    ((j:ℝ)+1)*pm r (j+1)=r*pm r j := by
  unfold pm
  rw [Nat.factorial_succ,pow_succ,Nat.cast_mul,Nat.cast_succ]
  have hn : (j:ℝ)+1≠0 := by positivity
  have hf : (j.factorial:ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero j
  field_simp [hn,hf]
  ring

theorem pm_mean (r : ℝ) (hr : 0≤r) : HasSum (fun j : Nat => (j:ℝ)*pm r j) r := by
  have H := (pm_sum r hr).mul_left r
  have H' : HasSum (fun j : Nat => ((j+1:Nat):ℝ)*pm r (j+1)) r := by
    convert H using 1
    · funext j
      rw [Nat.cast_succ,pm_shift]
    · ring
  have H'' := (hasSum_nat_add_iff (f:=fun j : Nat => (j:ℝ)*pm r j) 1).mp H'
  simpa using H''

theorem pm_factorial_second (r : ℝ) (hr : 0≤r) :
    HasSum (fun j : Nat => (j:ℝ)*((j:ℝ)-1)*pm r j) (r^2) := by
  have H := (pm_sum r hr).mul_left (r^2)
  have H' : HasSum (fun j : Nat => (((j+2:Nat):ℝ)*(((j+2:Nat):ℝ)-1)*pm r (j+2))) (r^2) := by
    convert H using 1
    · funext j
      have h1 := pm_shift r (j+1)
      have h2 := pm_shift r j
      push_cast at *
      nlinarith only [congrArg (fun x : ℝ => ((j:ℝ)+1)*x) h1, congrArg (fun x : ℝ => r*x) h2]
    · ring
  have H'' := (hasSum_nat_add_iff (f:=fun j : Nat => (j:ℝ)*((j:ℝ)-1)*pm r j) 2).mp H'
  simpa [Finset.sum_range_succ] using H''

theorem pm_variance (r : ℝ) (hr : 0≤r) :
    HasSum (fun j : Nat => ((j:ℝ)-r)^2*pm r j) r := by
  have H := ((pm_factorial_second r hr).add ((pm_mean r hr).mul_left (1-2*r))).add
    ((pm_sum r hr).mul_left (r^2))
  convert H using 1
  · funext j; ring
  · ring

def expPoly : Nat→ℝ→ℝ
  | 0,_ => 0
  | n+1,r => expPoly n r + r^n/n.factorial

theorem expPoly_sum (n : Nat) (r : ℝ) :
    expPoly n r=∑ j∈Finset.range n,r^j/j.factorial := by
  induction n with
  | zero => simp [expPoly]
  | succ n ih => rw [expPoly,Finset.sum_range_succ,ih]

theorem expPoly_deriv (n : Nat) (r : ℝ) :
    HasDerivAt (expPoly (n+1)) (expPoly n r) r := by
  induction n with
  | zero =>
    have e : expPoly 1 = (fun _ : ℝ => (1:ℝ)) := by funext x; norm_num [expPoly]
    rw [e]
    exact hasDerivAt_const r 1
  | succ n ih =>
    have hp := (hasDerivAt_pow (n+1) r).div_const ((n+1).factorial:ℝ)
    have Hd := ih.add hp
    have hder : ((n+1:Nat):ℝ)*r^n/((n+1).factorial:ℝ)=r^n/n.factorial := by
      rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
      have hn : (n:ℝ)+1≠0 := by positivity
      have hf : (n.factorial:ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero n
      field_simp [hn,hf]
      ring
    simp only [Nat.add_sub_cancel] at Hd
    rw [hder] at Hd
    exact Hd

def tailN (n : Nat) (r : ℝ) : ℝ := 1-Real.exp (-r)*expPoly n r

theorem tailN_zero (r : ℝ) : tailN 0 r=1 := by simp [tailN,expPoly]

theorem tailN_diff (n : Nat) (r : ℝ) : tailN n r-tailN (n+1) r=pm r n := by
  unfold tailN pm
  rw [expPoly]
  ring

theorem tailN_bounds (n : Nat) (r : ℝ) (hr : 0≤r) :
    0≤tailN n r ∧ tailN n r≤1 := by
  have hs := pm_sum r hr
  have hle := hs.summable.sum_le_tsum (Finset.range n) (fun j _ => pm_nonneg r hr j)
  rw [hs.tsum_eq] at hle
  have he : (∑ j∈Finset.range n,pm r j)=Real.exp (-r)*expPoly n r := by
    rw [expPoly_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj; unfold pm; ring
  have hnon : 0≤∑ j∈Finset.range n, pm r j := Finset.sum_nonneg (fun i _=>pm_nonneg r hr i)
  rw [he] at hle hnon
  unfold tailN
  constructor <;> linarith

theorem tailN_deriv (n : Nat) (r : ℝ) :
    HasDerivAt (tailN (n+1)) (pm r n) r := by
  have he := ((hasDerivAt_id r).neg.exp)
  have hd := (he.mul (expPoly_deriv n r)).const_sub 1
  have hform : -(Real.exp (-r)*(-1)*expPoly (n+1) r+
        Real.exp (-r)*expPoly n r)=pm r n := by
    unfold pm
    rw [expPoly]
    ring
  convert hd using 1
  · symm; simpa only [id_eq] using hform

theorem tailN_strict (n : Nat) :
    StrictMonoOn (tailN (n+1)) (Ici (0:ℝ)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · exact (fun r _ => (tailN_deriv n r).continuousAt.continuousWithinAt)
  · intro r hr
    rw [(tailN_deriv n r).deriv]
    have hpos : 0<r := by simpa using hr
    unfold pm
    positivity

#print axioms pm_sum
#print axioms pm_nonneg
#print axioms pm_shift
#print axioms pm_mean
#print axioms pm_factorial_second
#print axioms pm_variance
#print axioms expPoly_sum
#print axioms expPoly_deriv
#print axioms tailN_zero
#print axioms tailN_diff
#print axioms tailN_bounds
#print axioms tailN_deriv
#print axioms tailN_strict
end
end P6AllK
