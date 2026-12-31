import Fits
namespace P007
variable {n d : ℕ} {u : Node n} {x : Word n} {E H : Labels n}

def childA (u : Node n) : Node n := {u with h := u.h - 1, depth := u.depth + 1}
def childB (u : Node n) (a : Fin n) : Node n :=
  ⟨⟨u.C ∪ {a}, cut {a} u.pi, cut_order u.valid {a}⟩,u.e-1,u.h,u.depth+1⟩

theorem coverA (I : Input n d) (hi : u.inv I) (w : Witness u d x E H)
    (hs : H.card < u.h) :
    0 < u.h ∧ ParamStep u (childA u) ∧ (childA u).inv I ∧
    Witness (childA u) d x E H := by
  have st : ParamStep u (childA u) :=
    ⟨rfl,Or.inl ⟨rfl,rfl,show u.h-1+1 = u.h by omega⟩⟩
  obtain ⟨inv,le⟩ := propagate I hi st
  refine ⟨by omega,st,inv,w.outside,w.size,w.active,w.eqDist,w.align,
    show H.card ≤ u.h-1 by omega,?_⟩
  intro a ha
  rw [le]
  exact Nat.le_succ_of_le (w.window a ha)

theorem coverB (I : Input n d) (hi : u.inv I) (w : Witness u d x E H)
    {K : Labels n} {a : Fin n} (ha : a ∈ E ∩ K) :
    0 < u.e ∧ a ∈ K ∧ ParamStep u (childB u a) ∧ (childB u a).inv I ∧
    Witness (childB u a) d x (E.erase a) H := by
  obtain ⟨he,hk⟩ := Finset.mem_inter.mp ha
  have nc := (Finset.mem_sdiff.mp (w.outside he)).2
  have posE : 0 < u.e := w.size ▸ Finset.card_pos.mpr ⟨a,he⟩
  have cc : (childB u a).C.card = u.C.card+1 := by
    change (u.C ∪ {a}).card = _
    rw [Finset.union_comm,Finset.singleton_union,Finset.card_insert_of_notMem nc]
  have st : ParamStep u (childB u a) :=
    ⟨rfl,Or.inr (Or.inl ⟨cc,show u.e-1+1 = u.e by omega,rfl⟩)⟩
  obtain ⟨inv,le⟩ := propagate I hi st
  have eq : ({a} : Labels n) ∪ E.erase a = E := by
    rw [Finset.singleton_union,Finset.insert_erase he]
  have cs : (childB u a).C ∪ E.erase a = u.C ∪ E := by
    change (u.C ∪ {a}) ∪ E.erase a = _
    rw [Finset.union_assoc,eq]
  have l : leftWord (childB u a) x (E.erase a) = leftWord u x E := by
    unfold leftWord
    rw [cs]
  have r : rightWord (childB u a) (E.erase a) = rightWord u E := by
    change cut (E.erase a) (cut {a} u.pi) = cut E u.pi
    rw [twice,eq]
  refine ⟨posE,hk,st,inv,?_,?_,?_,?_,?_,w.budget,?_⟩
  · intro b hb
    obtain ⟨hne,hb'⟩ := Finset.mem_erase.mp hb
    have hbc := (Finset.mem_sdiff.mp (w.outside hb')).2
    simp [childB,hbc,hne]
  · exact (Finset.card_erase_of_mem he).trans (congrArg (fun j => j-1) w.size)
  · rw [cs]; exact w.active
  · rw [l,r]; exact w.eqDist
  · rw [l,r]; exact w.align
  · rw [l,r,le]
    exact fun b hb => Nat.le_succ_of_le (w.window b hb)
end P007
#print axioms P007.coverA
#print axioms P007.coverB
