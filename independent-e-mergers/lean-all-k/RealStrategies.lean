import ProbabilityAllK
namespace P6AllK
universe u v
noncomputable section
open MeasureTheory ProbabilityTheory

/-- Finite adaptive decision trees on real observations. Every rule in the
paper is a fixed-depth tree: select an unread index and stake, then continue
as a function of the observed value. We permit stopping early. -/
inductive RealTree where
  | stop
  | bet (i : Nat) (s : ℝ) (next : ℝ → RealTree)

def RealTree.legal (n : Nat) (seen : Finset Nat) : RealTree → Prop
  | .stop => True
  | .bet i s next => i<n ∧ i∉seen ∧ 0≤s ∧ s≤1 ∧
      ∀ x, 0≤x → (next x).legal n (insert i seen)

def realCoord (xs : List ℝ) (i : Nat) : ℝ := xs[i]?.getD 0

def RealTree.eval : RealTree→List ℝ→ℝ
  | .stop,_ => 1
  | .bet i s next,xs =>
    (1+s*(realCoord xs i-1))*(next (realCoord xs i)).eval xs

def RealTree.restrict : RealTree→Tree
  | .stop => .stop
  | .bet i s next => .bet i s (fun z => (next (value z)).restrict)

theorem realCoord_grid (zs : List Cell) (i : Nat) :
    realCoord (zs.map value) i=value (coord zs i) := by
  unfold realCoord coord
  rw [List.getElem?_map]
  cases zs[i]? <;> simp [value]

theorem RealTree.restrict_legal (t : RealTree) (n : Nat) (seen : Finset Nat)
    (h : t.legal n seen) : t.restrict.legal n seen := by
  induction t generalizing seen with
  | stop => trivial
  | bet i s next ih =>
    obtain ⟨hi,hfresh,hs0,hs1,hn⟩ := h
    exact ⟨hi,hfresh,hs0,hs1,fun z => ih (value z) _ (hn (value z) (values_bounds z).1)⟩

theorem RealTree.grid_eval (t : RealTree) (zs : List Cell) :
    t.eval (zs.map value)=t.restrict.eval zs := by
  induction t with
  | stop => rfl
  | bet i s next ih =>
    change (1+s*(realCoord (zs.map value) i-1))*
      (next (realCoord (zs.map value) i)).eval (zs.map value) =
      factor s (coord zs i)*(next (value (coord zs i))).restrict.eval zs
    rw [realCoord_grid,ih]
    rfl

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Non-domination for every probability mixture of admissible real-reading
adaptive betting rules from the original strategy model. -/
theorem continuous_no_real_mixture_domination (n : Nat) (T : Ω→RealTree) (C : Ω→ℝ)
    (hT : ∀ ω, (T ω).legal n ∅) (hC : ∀ ω, 0≤C ω ∧ C ω≤1)
    (hCm : Measurable C)
    (hM : ∀ xs, xs.length=n → (∀ x∈xs,0≤x) →
      Measurable (fun ω => C ω*(T ω).eval xs)) :
    ¬ ∀ xs, xs.length=n → (∀ x∈xs,0≤x) →
      continuousF0 xs≤∫ ω, C ω*(T ω).eval xs ∂μ := by
  let t : Ω→Tree := fun ω => (T ω).restrict
  have ht : ∀ ω, (t ω).legal n ∅ := fun ω => (T ω).restrict_legal n ∅ (hT ω)
  have hfun (zs : List Cell) :
      (fun ω => C ω*(T ω).eval (zs.map value)) =
      (fun ω => C ω*(t ω).eval zs) := by
    funext ω; rw [RealTree.grid_eval]
  have hm (zs : List Cell) (hz : zs.length=n) :
      Measurable (fun ω => C ω*(t ω).eval zs) := by
    rw [← hfun]
    apply hM (zs.map value) (by simpa using hz)
    intro x hx
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
    exact (values_bounds z).1
  apply allK_continuous_no_domination (μ:=μ) n t C ht hC hCm hm (fun xs => ∫ ω,C ω*(T ω).eval xs ∂μ)
  intro zs hz
  rw [hfun]

/-- The exact arbitrary-dimensional original nonsmooth result, expressed as
one fixed function with no dependence on the probability spaces of inputs
or randomized strategies. -/
def AllKValid (n : Nat) (F : List ℝ→ℝ) : Prop :=
    ∀ (A : Type u) [MeasurableSpace A] (ν : Measure A) [IsProbabilityMeasure ν]
      (X : Fin n→A→ℝ), (∀ i, Measurable (X i)) → iIndepFun X ν →
      (∀ i, Integrable (X i) ν) → (∀ i, ∀ᵐ ω ∂ν, 0≤X i ω) →
      (∀ i, (∫ ω,X i ω ∂ν) ≤ (1:ℝ)) →
      Integrable (fun ω => F (List.ofFn (fun i => X i ω))) ν ∧
      (∫ ω,F (List.ofFn (fun i => X i ω)) ∂ν)≤1

def NoRealMixture (n : Nat) (F : List ℝ→ℝ) : Prop :=
  ∀ (A : Type u) [MeasurableSpace A] (ν : Measure A) [IsProbabilityMeasure ν]
    (T : A→RealTree) (C : A→ℝ),
    (∀ ω, (T ω).legal n ∅) → (∀ ω, 0≤C ω ∧ C ω≤1) → Measurable C →
    (∀ xs : List ℝ, xs.length=n → (∀ x∈xs,0≤x) → Measurable (fun ω => C ω*(T ω).eval xs)) →
    ¬ ∀ xs : List ℝ, xs.length=n → (∀ x∈xs,0≤x) → F xs≤(∫ ω,C ω*(T ω).eval xs ∂ν)

theorem allK_valid_universal (n : Nat) (hn : 2≤n) : AllKValid n continuousF0 := by
  intro A _ ν _ X hX hi hI hN hM
  exact allK_real_valid (μ:=ν) n hn X hX hi hI hN hM

theorem allK_no_real_mixture_universal (n : Nat) : NoRealMixture n continuousF0 := by
  intro A _ ν _ T C hT hC hCm hM
  exact continuous_no_real_mixture_domination (μ:=ν) n T C hT hC hCm hM

theorem allK_continuous_Q3 (n : Nat) (hn : 2≤n) :
    ∃ F : List ℝ→ℝ,
      Measurable (fun x : Fin n→ℝ => F (List.ofFn x)) ∧
      (∀ xs, xs.length=n → (0≤F xs ∧ F xs≤(6*(n:ℝ)+1)/divisor n)) ∧
      (∀ pre post x y, x≤y → F (pre++x::post)≤F (pre++y::post)) ∧
      (∀ xs ys, xs.Perm ys → F xs=F ys) ∧
      AllKValid.{u} n F ∧ NoRealMixture.{v} n F := by
  refine ⟨continuousF0,continuous_borel n,?_,?_,?_,allK_valid_universal n hn,allK_no_real_mixture_universal n⟩
  · intro xs h; simpa [h] using continuousF0_bounds xs
  · intro pre post x y h; exact continuousF0_monotone pre post h
  · intro xs ys h; exact continuousF0_symmetric h

#print axioms realCoord_grid
#print axioms RealTree.restrict_legal
#print axioms RealTree.grid_eval
#print axioms continuous_no_real_mixture_domination
#print axioms allK_valid_universal
#print axioms allK_no_real_mixture_universal
#print axioms allK_continuous_Q3
end
end P6AllK
