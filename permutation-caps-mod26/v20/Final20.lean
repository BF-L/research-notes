import Reduction20
import Finite20

namespace Cap26
open Cap26Finite22

theorem core20 {X Y R : List Arc13.Pt} {k : Nat} (s : JointShape X Y R k) : Core X Y R :=
  ⟨fun p hx hy => ((s.2 p).mpr ⟨hx,hy⟩).1, fun p hr hxy => (s.2 p).mp ⟨hr,hxy⟩⟩

theorem r7done : Reject7 := by
  intro X Y R hx hy hr s
  exact reject_13_12_12 hx hy hr s.1 (core20 s)

theorem r6done : Reject6 := by
  intro X Y R hx hy hr s i j hi hi' hj hj' bc bd
  apply reject_12_12_11_marked hx hy hr s.1 (core20 s) hi hi' hj hj'
  · exact fun a b c ha hb hc => bc a ha b hb c hc
  · exact fun a b c ha hb hc => bd a (Or.symm ha) b (Or.symm hb) c (Or.symm hc)

theorem permutation_cap_le20 {l : List Pt} (h : Cap l) : l.length ≤ 20 :=
  conditional20 r6done r7done h

#check permutation_cap_le20
#print axioms permutation_cap_le20
end Cap26
