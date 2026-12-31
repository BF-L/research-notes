import Audit325
namespace P007
theorem forceToExpand325 {n d s : ℕ} (I : Input n d)
    (hs : M I = d+s) (force : Bridge.Force I s) : Expand I s := by
  intro u inv depth hit
  obtain ⟨x,hx,hf⟩ := hit
  obtain ⟨vs,_,bound,step,cover⟩ := Bridge.plan_exists I hs force
    (u := u) ⟨inv,depth,x,hx,fits_member hf⟩
  refine ⟨vs,fun v hv => (step v hv).1,?_,bound⟩
  intro y hy fy
  obtain ⟨v,hv,hm⟩ := cover y hy (fits_member fy)
  exact ⟨v,hv,(fits_iff_member (I.perm y hy)).mpr hm⟩
#print axioms forceToExpand325
end P007

namespace P007
variable {n d : ℕ} {C H E : Labels n} {x y : Word n} {u : Node n}

-- forcedNode does not explicitly export H subset, but optimality entails it.
theorem optimalSubset325 (hx : OrderOn C x) (hy : OrderOn C y)
    (hc : H.card = dist x y) (ha : cut H x = cut H y) :
    H ⊆ Finset.univ \ C := by
  have trim : ∀ w : Word n, OrderOn C w → cut (H \ C) w = cut H w := by
    intro w hw
    apply List.filter_congr
    intro a aw
    simp [(hw.2 a).mp aw]
  have eq : cut (H \ C) x = cut (H \ C) y := by rw [trim x hx,trim y hy,ha]
  have he : H \ C = H :=
    Finset.eq_of_subset_of_card_le Finset.sdiff_subset (hc.le.trans (dle _ eq))
  intro a ah
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(Finset.mem_sdiff.mp (show a ∈ H \ C by rw [he]; exact ah)).2⟩

theorem fromForcedFields325 (I : Input n d) (hx : x ∈ I.F)
    (sub : E ⊆ Finset.univ \ u.C) (sz : E.card = u.e)
    (hc : H.card = dist (leftWord u x E) (rightWord u E)) (bd : H.card ≤ u.h)
    (ha : cut H (leftWord u x E) = cut H (rightWord u E))
    (win : ∀ a ∈ rightWord u E, absGap (pos a (leftWord u x E)) (pos a (rightWord u E)) ≤ u.L d) :
    Witness u d x E H := by
  obtain ⟨l,r⟩ := residualOrder I u hx E
  exact ⟨sub,sz,optimalSubset325 l r hc ha,hc,ha,bd,win⟩
#print axioms fromForcedFields325
end P007
