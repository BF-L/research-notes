import ChildrenAB
import ResidualCover
import Force325
import Step325
import Count325
namespace P007
variable {n d : ℕ} {u : Node n} {x : Word n} {E H : Labels n}
theorem witnessToList325 (w : Witness u d x E H) :
    R059.fits (Bridge.enc d u) x E.toList H.toList ∧
      H.card = dist (leftWord u x E) (rightWord u E) :=
  ⟨Bridge.toFits w.outside w.size w.active w.budget w.align w.window, w.eqDist⟩
#check optimal
#check activeWitness
#check parentResidual
#check Bridge.memberFits
#check Bridge.toMember
#check forcedNode
#print Bridge.Force
#check Bridge.common_step
#check Bridge.actual_frontier
#print Expand
#check conditionalCount
#print axioms witnessToList325
#print axioms forcedNode
#print axioms Bridge.common_step
#print axioms Bridge.actual_frontier
#print axioms conditionalCount
end P007
