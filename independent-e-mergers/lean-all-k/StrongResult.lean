import Entire
open MeasureTheory ProbabilityTheory
namespace P6AllK
universe u v
noncomputable section

def chosenF (n : Nat) : List ℝ→ℝ := smoothF (smoothingScale n)
def smoothGrid (n : Nat) (zs : List Cell) : ℝ := chosenF n (zs.map value)

theorem qExpect_pos (n : Nat) (f : List Cell→ℝ)
    (h : ∀ xs,xs.length=n→0<f xs) : 0<qExpect n f := by
  have H := sumWords_replicate_lower n (fun xs=>(rawWeight xs:ℝ)*f xs)
    (fun xs hx=>mul_nonneg (Nat.cast_nonneg _) (h xs hx).le)
  dsimp only at H
  rw [raw_weight_all_zero] at H
  norm_num at H
  have hp := h (List.replicate n (false,false)) (by simp)
  unfold qExpect
  exact div_pos (hp.trans_le H) (Z_positive _)

theorem qExpect_strict_mono (n : Nat) (f g : List Cell→ℝ)
    (h : ∀ xs,xs.length=n→f xs<g xs) : qExpect n f<qExpect n g := by
  have H := qExpect_pos n (fun xs=>g xs+(-1)*f xs) (fun xs hx=>by dsimp only; linarith [h xs hx])
  rw [qExpect_add,qExpect_mul] at H
  linarith

theorem smoothGrid_error (n : Nat) (hn : 0<n) (zs : List Cell) (hz : zs.length=n) :
    |smoothGrid n zs-gridF0 n zs|≤1/(18*divisor n) := by
  have H := chosen_smoothing_error (zs.map value) (by simpa [hz] using hn) (fun x hx=>by
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
    exact values_bounds z)
  rw [continuousF0_on_grid,List.length_map,hz] at H
  exact H

theorem qExpect_smoothed_lower (n : Nat) (hn : 0<n) :
    qExpect n (gridF0 n)-1/(18*divisor n)≤qExpect n (smoothGrid n) := by
  have H := qExpect_mono n (fun zs=>gridF0 n zs+(-(1/(18*divisor n)))) (smoothGrid n) (fun zs hz=>by
    have H := (abs_le.mp (smoothGrid_error n hn zs hz)).1
    dsimp only
    linarith)
  rw [qExpect_add,qExpect_const] at H
  linarith

theorem smoothed_expected_gap (n : Nat) (hn : 0<n) (M : List Cell→ℝ)
    (hM : qExpect n M≤1) :
    1/(18*divisor n)≤qExpect n (smoothGrid n)-qExpect n M := by
  have H := qExpect_smoothed_lower n hn
  have H2 := grid_expected_gap n M hM
  have eq : 1/(9*divisor n)=2*(1/(18*divisor n)) := by ring
  rw [eq] at H2
  linarith

theorem quantitative_grid_gap (n : Nat) (hn : 0<n) (M : List Cell→ℝ)
    (hM : qExpect n M≤1) :
    ∃ zs : List Cell, zs.length=n ∧ 1/(18*divisor n)≤smoothGrid n zs-M zs := by
  by_contra H
  have h : ∀ zs : List Cell, zs.length=n → smoothGrid n zs-M zs<1/(18*divisor n) := by
    intro zs hz
    exact lt_of_not_ge (fun hh=>H ⟨zs,hz,hh⟩)
  have HH := qExpect_strict_mono n (fun zs=>smoothGrid n zs+(-1)*M zs) (fun _=>1/(18*divisor n))
    (fun zs hz=>by dsimp only; linarith [h zs hz])
  rw [qExpect_const,qExpect_add,qExpect_mul] at HH
  linarith [smoothed_expected_gap n hn M hM]

theorem gap_denominator (n : Nat) : 18*divisor n=54*(n:ℝ)+16 := by
  unfold divisor; ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem strong_real_mixture_gap (n : Nat) (hn : 2≤n) (T : Ω→RealTree) (C : Ω→ℝ)
    (hT : ∀ ω, (T ω).legal n ∅) (hC : ∀ ω, 0≤C ω ∧ C ω≤1) (hCm : Measurable C)
    (hM : ∀ xs, xs.length=n → (∀ x∈xs,0≤x) → Measurable (fun ω=>C ω*(T ω).eval xs)) :
    ∃ zs : List Cell, zs.length=n ∧
      1/(54*(n:ℝ)+16)≤chosenF n (zs.map value) -(∫ ω,C ω*(T ω).eval (zs.map value) ∂μ) := by
  let t : Ω→Tree := fun ω=>(T ω).restrict
  let M : List Cell→ℝ := fun zs=>∫ ω,C ω*(t ω).eval zs ∂μ
  have ht : ∀ ω, (t ω).legal n ∅ := fun ω=>(T ω).restrict_legal n ∅ (hT ω)
  have he (zs : List Cell) : (fun ω=>C ω*(T ω).eval (zs.map value)) =
    (fun ω=>C ω*(t ω).eval zs) := by funext ω; rw [RealTree.grid_eval]
  have hm (zs : List Cell) (hz : zs.length=n) : Measurable (fun ω=>C ω*(t ω).eval zs) := by
    rw [← he]
    apply hM _ (by simpa using hz)
    intro x hx
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
    exact (values_bounds z).1
  have hfair : qExpect n M≤1 := mixture_fair_allK n t C ht hC hCm hm
  obtain ⟨zs,hz,hgap⟩ := quantitative_grid_gap n (by omega) M hfair
  refine ⟨zs,hz,?_⟩
  rw [← gap_denominator]
  unfold smoothGrid M at hgap
  rw [he]
  exact hgap

def StrongGap (n : Nat) (F : List ℝ→ℝ) : Prop :=
  ∀ (A : Type u) [MeasurableSpace A] (ν : Measure A) [IsProbabilityMeasure ν]
    (T : A→RealTree) (C : A→ℝ),
    (∀ ω,(T ω).legal n ∅) → (∀ ω,0≤C ω ∧ C ω≤1) → Measurable C →
    (∀ xs : List ℝ,xs.length=n → (∀ x∈xs,0≤x) → Measurable (fun ω=>C ω*(T ω).eval xs)) →
    ∃ zs : List Cell,zs.length=n ∧
      1/(54*(n:ℝ)+16)≤F (zs.map value)-(∫ ω,C ω*(T ω).eval (zs.map value) ∂ν)

theorem chosen_valid (n : Nat) (hn : 2≤n) : AllKValid.{u} n (chosenF n) := by
  intro A _ ν _ X hX hind hI hN hM
  exact allK_smooth_valid (μ:=ν) (smoothingScale n) n (smoothingScale_pos _ (by omega)) hn X hX hind hI hN hM

theorem chosen_gap (n : Nat) (hn : 2≤n) : StrongGap.{u} n (chosenF n) := by
  intro A _ ν _ T C hT hC hCm hM
  exact strong_real_mixture_gap (μ:=ν) n hn T C hT hC hCm hM

theorem bound_lt_two (n : Nat) : (6*(n:ℝ)+1)/divisor n<2 := by
  apply (div_lt_iff₀ (divisor_pos _)).mpr
  unfold divisor
  linarith

/-- Strong all-K theorem in the manuscript including strict increase,
entire complex extension, independent-input validity and quantitative
separation from all admissible mixtures of real adaptive betting trees. -/
theorem allK_strong_Q3 (n : Nat) (hn : 2≤n) :
    ∃ F : List ℝ→ℝ, ∃ E : (Fin n→ℂ)→ℂ,
      Measurable (fun x : Fin n→ℝ=>F (List.ofFn x)) ∧
      Differentiable ℂ E ∧
      (∀ x : Fin n→ℝ,(∀ i,0≤x i) → E (fun i=>(x i:ℂ))=(F (List.ofFn x):ℂ)) ∧
      (∀ xs,xs.length=n → 0≤F xs ∧ F xs≤(6*(n:ℝ)+1)/divisor n ∧
          (6*(n:ℝ)+1)/divisor n<2) ∧
      (∀ pre post x y,0≤x → x<y → F (pre++x::post)<F (pre++y::post)) ∧
      (∀ xs ys,xs.Perm ys→F xs=F ys) ∧ AllKValid.{u} n F ∧ StrongGap.{v} n F := by
  refine ⟨chosenF n,entireF (smoothingScale n) n,smooth_borel _ _,entireF_entire _ _,?_,?_,?_,?_,
    chosen_valid n hn,chosen_gap n hn⟩
  · intro x hx
    exact entireF_restrict _ _ x hx
  · intro xs hz
    have h := smoothF_bounds (smoothingScale n) xs
    rw [hz] at h
    exact ⟨h.1,h.2,bound_lt_two n⟩
  · intro pre post x y hx hxy
    exact smoothF_strict (smoothingScale n) (smoothingScale_pos _ (by omega)) pre post hx hxy
  · intro xs ys h
    exact smoothF_symmetric _ h

#print axioms qExpect_pos
#print axioms qExpect_strict_mono
#print axioms smoothGrid_error
#print axioms qExpect_smoothed_lower
#print axioms smoothed_expected_gap
#print axioms quantitative_grid_gap
#print axioms gap_denominator
#print axioms strong_real_mixture_gap
#print axioms chosen_valid
#print axioms chosen_gap
#print axioms bound_lt_two
#print axioms allK_strong_Q3
end
end P6AllK
