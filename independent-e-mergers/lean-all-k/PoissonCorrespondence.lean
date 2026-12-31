import StrongResult

namespace P6AllK
noncomputable section

/-- Independent capped Poisson expectation, as iterated finite sums. The
scalar cap_hasSum theorem identifies each cap with the full Poisson series
of a payoff constant after the cutoff. -/
def capProduct (m : Nat) : List ℝ→(List ℝ→ℝ)→ℝ
  | [],f => f []
  | x::xs,f => capExpect (2*m) (fun j =>
      capProduct m xs (fun ys=>f (((j:ℝ)/m)::ys))) (rate m x)

theorem capProduct_add (m : Nat) (xs : List ℝ) (f g : List ℝ→ℝ) :
    capProduct m xs (fun ys=>f ys+g ys)=capProduct m xs f+capProduct m xs g := by
  induction xs generalizing f g with
  | nil => rfl
  | cons x xs ih =>
    simp only [capProduct,ih,cap_add]

theorem capProduct_mul (m : Nat) (xs : List ℝ) (c : ℝ) (f : List ℝ→ℝ) :
    capProduct m xs (fun ys=>c*f ys)=c*capProduct m xs f := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => simp only [capProduct,ih,cap_mul]

theorem capProduct_linear_exchange (m : Nat) (xs : List ℝ) (p : Law) (f : Cell→List ℝ→ℝ) :
    capProduct m xs (fun ys=>linearExpect p (fun z=>f z ys))=
    linearExpect p (fun z=>capProduct m xs (f z)) := by
  unfold linearExpect
  simp only [capProduct_add,capProduct_mul]

theorem smooth_gridExpect_capProduct (m : Nat) (xs : List ℝ) (f : List Cell→ℝ) :
    gridExpect (xs.map (smoothLaw m)) f =
    capProduct m xs (fun ys=>gridExpect (ys.map lawAt) f) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,gridExpect,capProduct]
    rw [linearSmooth]
    congr 1
    funext j
    unfold atCount
    rw [capProduct_linear_exchange]
    congr 1
    funext z
    exact ih (fun zs=>f (z::zs))

theorem capProduct_congr_length (m : Nat) (xs : List ℝ) (f g : List ℝ→ℝ)
    (h : ∀ ys,ys.length=xs.length→f ys=g ys) :
    capProduct m xs f=capProduct m xs g := by
  induction xs generalizing f g with
  | nil => exact h [] rfl
  | cons x xs ih =>
    simp only [capProduct]
    congr 1
    funext j
    exact ih _ _ (fun ys hy=>h _ (by simp [hy]))

/-- The smoothed payoff used in the strong theorem is precisely the iterated
capped Poisson average of the original continuous payoff, with the original
dimension-dependent divisor. -/
theorem smoothF_is_capProduct (m : Nat) (xs : List ℝ) :
    smoothF m xs = capProduct m xs continuousF0 := by
  unfold smoothF smoothNumerator
  rw [smooth_gridExpect_capProduct]
  rw [div_eq_mul_inv,mul_comm,← capProduct_mul]
  apply capProduct_congr_length
  intro ys hy
  unfold continuousF0 interpolatedNumerator
  rw [hy,div_eq_mul_inv,mul_comm]

#print axioms capProduct_add
#print axioms capProduct_mul
#print axioms capProduct_linear_exchange
#print axioms smooth_gridExpect_capProduct
#print axioms capProduct_congr_length
#print axioms smoothF_is_capProduct
end
end P6AllK
