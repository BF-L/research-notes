import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

namespace AttnProbes

/-- All exponents are doubled to avoid fractions.
    The branch at equality agrees because every difference vanishes. -/
def exponent2 (H U X Y Z : ℤ) : ℤ :=
  let pole := fun p : ℤ => max X p - max U p
  U-X + (if X ≥ U then 2*pole (-2) + 2*pole H
         else 2*pole H + 2*pole 2)
      + (max U Y - max X Y) + (max U Z - max X Z)

def upperTriple (H U : ℤ) : Prop :=
  let d := 2 + 2*H
  exponent2 H U (-2) 0 d ≤ 2 ∧
  exponent2 H U 0 (-2) d ≤ 2 ∧
  exponent2 H U d (-2) 0 ≤ 2

/-- The vertices of the piecewise affine partition; not the continuous-domain proof. -/
theorem exponentVertices :
    upperTriple (-2) (-2) ∧ upperTriple (-2) 0 ∧ upperTriple (-2) 2 ∧
    upperTriple (-1) (-2) ∧ upperTriple (-1) (-1) ∧ upperTriple (-1) 0 ∧ upperTriple (-1) 2 ∧
    upperTriple 0 (-2) ∧ upperTriple 0 0 ∧ upperTriple 0 2 := by
  norm_num [upperTriple, exponent2, max_def]

#print axioms exponentVertices
end AttnProbes
