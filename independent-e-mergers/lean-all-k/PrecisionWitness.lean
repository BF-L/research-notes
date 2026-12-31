import Precision
open scoped BigOperators
namespace P6AllK
noncomputable section

abbrev cReal : Cell→ℝ := fun z=>(centered z:ℝ)

theorem fourSum_eq_sum (f : Cell→ℝ) : fourSum f=∑ z,f z := by
  have he : (Finset.univ : Finset Cell) = {(false,false),(false,true),(true,true),(true,false)} := by decide
  rw [he]
  simp [fourSum,Finset.sum_insert]
  ring

theorem vecSum_eq_sumWords (n : Nat) (f : List Cell→ℝ) :
    Precision.vecSum n f=sumWords n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [Precision.vecSum,sumWords,ih,← fourSum_eq_sum]

theorem uniform_strict_law : Precision.StrictLaw cReal (fun _ : Cell=>(1:ℝ)/4) := by
  refine ⟨fun _=>by norm_num,?_,?_⟩
  · unfold Precision.mass
    rw [← fourSum_eq_sum]
    norm_num [fourSum]
  · unfold Precision.balance
    rw [← fourSum_eq_sum]
    norm_num [fourSum,cReal,centered]

theorem uniform_refs (n : Nat) :
    List.Forall₂ Precision.StrictLaw (List.replicate n cReal) (List.replicate n (fun _ : Cell=>(1:ℝ)/4)) := by
  induction n with
  | zero => exact List.Forall₂.nil
  | succ n ih => simpa [List.replicate_succ] using List.Forall₂.cons uniform_strict_law ih

theorem raw_conditional (n : Nat) (pre : List Cell) :
    Precision.Conditional (List.replicate n cReal) (fun xs=>(rawWeight (pre++xs):ℝ)) := by
  induction n generalizing pre with
  | zero => trivial
  | succ n ih =>
    simp only [List.replicate_succ,Precision.Conditional]
    constructor
    · intro xs hx
      rw [← fourSum_eq_sum]
      exact real_fiber_moment pre xs
    · intro a
      have H := ih (pre++[a])
      simpa [List.append_assoc] using H

theorem normalized_conditional (k n : Nat) (pre : List Cell) :
    Precision.Conditional (List.replicate k cReal) (fun xs=>(rawWeight (pre++xs):ℝ)/Z n) := by
  induction k generalizing pre with
  | zero => trivial
  | succ k ih =>
    simp only [List.replicate_succ,Precision.Conditional]
    constructor
    · intro xs hx
      have e : (∑ a,(rawWeight (pre++a::xs):ℝ)/Z n*cReal a) =
        (∑ a,(rawWeight (pre++a::xs):ℝ)*cReal a)/Z n := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro a _; ring
      rw [e,← fourSum_eq_sum]
      exact (by rw [real_fiber_moment,zero_div])
    · intro a
      have H := ih (pre++[a])
      simpa [List.append_assoc] using H

theorem qExpect_vecSum (n : Nat) (f : List Cell→ℝ) :
    Precision.vecSum n (fun xs=>(rawWeight xs:ℝ)/Z n*f xs)=qExpect n f := by
  have e : (fun xs : List Cell=>(rawWeight xs:ℝ)/Z n*f xs) =
      (fun xs=>(Z n)⁻¹*((rawWeight xs:ℝ)*f xs)) := by funext; ring
  rw [e,Precision.vec_mul,vecSum_eq_sumWords]
  unfold qExpect
  ring

/-- Even restricted to independent mean-one grid inputs, the new smoothed
merger cannot be precise. This is the manuscript Section 5 consequence. -/
theorem chosenF_not_precise (n : Nat) (hn : 0<n) :
    ¬ ∀ ps : List (Cell→ℝ),
      List.Forall₂ Precision.ProbLaw (List.replicate n cReal) ps →
      Precision.prodExpect ps (smoothGrid n)=1 := by
  intro h
  let Q : List Cell→ℝ := fun xs=>(rawWeight xs:ℝ)/Z n
  have hcond : Precision.Conditional (List.replicate n cReal) Q := by
    simpa [Q] using normalized_conditional n n []
  have hm : Precision.vecSum n Q=1 := by
    have he := qExpect_vecSum n (fun _=>1)
    simp only [mul_one,qExpect_const] at he
    exact he
  have H := Precision.precise_mixture_expectation_one (List.replicate n cReal)
    (List.replicate n (fun _ : Cell=>(1:ℝ)/4)) Q (smoothGrid n)
    (uniform_refs n) hcond (by simpa using hm) h
  simp only [List.length_replicate,Q,qExpect_vecSum] at H
  have H2 := smoothed_expected_gap n hn (fun _=>1) (by rw [qExpect_const])
  rw [qExpect_const,H] at H2
  have hh : 0<1/(18*divisor n) := div_pos (by norm_num) (mul_pos (by norm_num) (divisor_pos _))
  linarith

#print axioms fourSum_eq_sum
#print axioms vecSum_eq_sumWords
#print axioms uniform_strict_law
#print axioms uniform_refs
#print axioms raw_conditional
#print axioms normalized_conditional
#print axioms qExpect_vecSum
#print axioms chosenF_not_precise
end
end P6AllK
