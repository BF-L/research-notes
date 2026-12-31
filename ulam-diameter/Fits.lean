import Input
namespace P007
variable {n d : ℕ} {u : Node n} {x : Word n}

/-- Explicit extra and optimal residual deletions (R059 §§3–4). -/
structure Witness (u : Node n) (d : ℕ) (x : Word n) (E H : Labels n) : Prop where
  outside : E ⊆ Finset.univ \ u.C
  size : E.card = u.e
  active : H ⊆ Finset.univ \ (u.C ∪ E)
  eqDist : H.card = dist (leftWord u x E) (rightWord u E)
  align : cut H (leftWord u x E) = cut H (rightWord u E)
  budget : H.card ≤ u.h
  window : ∀ a ∈ rightWord u E,
    absGap (pos a (leftWord u x E)) (pos a (rightWord u E)) ≤ u.L d

def fits (u : Node n) (d : ℕ) (x : Word n) : Prop := ∃ E H, Witness u d x E H

theorem fits_member (h : fits u d x) : Member u d x := by
  obtain ⟨E,H,w⟩ := h
  exact ⟨E,w.outside,w.size,w.eqDist ▸ w.budget,w.window⟩

theorem fits_iff_member (hx : OrderOn ∅ x) : fits u d x ↔ Member u d x := by
  refine ⟨fits_member, ?_⟩
  rintro ⟨E,out,sz,bd,win⟩
  have a : OrderOn (u.C ∪ E) (leftWord u x E) := by
    simpa only [Finset.empty_union] using cut_order hx (u.C ∪ E)
  obtain ⟨H,act,eq,al⟩ := activeWitness a (cut_order u.valid E)
  exact ⟨E,H,out,sz,act,eq,al,eq.le.trans bd,win⟩

theorem rootFits (I : Input n d) : ∃ v : Node n, v.depth = 0 ∧ v.h = 0 ∧
    v.inv I ∧ Worst I v.toCenter v.e ∧ ∀ y ∈ I.F, fits v d y := by
  obtain ⟨v,a,b,c,e,f⟩ := existsRoot I
  exact ⟨v,a,b,c,e,fun y hy => (fits_iff_member (I.perm y hy)).mpr (f y hy)⟩
end P007
#print axioms P007.fits_iff_member
#print axioms P007.rootFits
