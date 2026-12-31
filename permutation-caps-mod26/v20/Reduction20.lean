import Final
namespace Cap26
open Mod26Frame Mod26Bridge Finset
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

theorem extract21 {l : List Pt} (h : Cap l) (n : 21 ≤ l.length) :
    ∃ t : List Pt, t.Sublist l ∧ Cap t ∧ t.length = 21 := by
  have sub := List.take_sublist 21 l
  refine ⟨l.take 21,sub,⟨h.1.sublist sub,?_,?_⟩,by simp [List.length_take,n]⟩
  · exact fun p hp q hq => h.2.1 p (sub.subset hp) q (sub.subset hq)
  · exact fun p hp q hq r hr => h.2.2 p (sub.subset hp) q (sub.subset hq) r (sub.subset hr)


theorem pairs21 (l : List Pt) (hc : Cap l) (_ : l.length = 21) :
    profile l (fun a b c d => Pairs a b c d 14) :=
  ⟨two hc 0 0 0 1 (by decide),two hc 0 0 1 0 (by decide),two hc 0 0 1 1 (by decide),
   two hc 0 1 1 0 (by decide),two hc 0 1 1 1 (by decide),two hc 1 0 1 1 (by decide)⟩


theorem actual21 (l : List Pt) (hc : Cap l) (n : l.length = 21) : profile l Four := by
  have p := pairs21 l hc n
  unfold profile Pairs at p
  have sum := (total l).trans n
  obtain ⟨c01,_,d01,a01⟩ := combine hc 0 0 0 1 (by decide) (by omega)
  obtain ⟨c02,_,d02,a02⟩ := combine hc 0 0 1 0 (by decide) (by omega)
  obtain ⟨c03,_,d03,a03⟩ := combine hc 0 0 1 1 (by decide) (by omega)
  obtain ⟨c10,_,d10,a10⟩ := combine hc 0 1 0 0 (by decide) (by omega)
  obtain ⟨c12,_,d12,a12⟩ := combine hc 0 1 1 0 (by decide) (by omega)
  obtain ⟨c13,_,d13,a13⟩ := combine hc 0 1 1 1 (by decide) (by omega)
  obtain ⟨c20,_,d20,a20⟩ := combine hc 1 0 0 0 (by decide) (by omega)
  obtain ⟨c21,_,d21,a21⟩ := combine hc 1 0 0 1 (by decide) (by omega)
  obtain ⟨c23,_,d23,a23⟩ := combine hc 1 0 1 1 (by decide) (by omega)
  obtain ⟨c30,_,d30,a30⟩ := combine hc 1 1 0 0 (by decide) (by omega)
  obtain ⟨c31,_,d31,a31⟩ := combine hc 1 1 0 1 (by decide) (by omega)
  obtain ⟨c32,_,d32,a32⟩ := combine hc 1 1 1 0 (by decide) (by omega)
  refine ⟨?_,?_,?_,?_⟩
  · exact ⟨piece l 0 0,piece l 0 1,piece l 1 0,piece l 1 1,c01,c10,c20,c30,
      fa _ _ _,fa _ _ _,fa _ _ _,fa _ _ _,d01,d02,d03,d12,d13,d23,a01,a02,a03,
      axisPair hc 0 0 0 1 (by decide),axisPair hc 0 0 1 0 (by decide)⟩
  · exact ⟨piece l 0 1,piece l 0 0,piece l 1 1,piece l 1 0,c10,c01,c31,c21,
      fa _ _ _,fa _ _ _,fa _ _ _,fa _ _ _,d10,d13,d12,d03,d02,d32,a10,a13,a12,
      axisPair hc 0 1 0 0 (by decide),axisPair hc 0 1 1 1 (by decide)⟩
  · exact ⟨piece l 1 0,piece l 0 0,piece l 1 1,piece l 0 1,c20,c02,c32,c12,
      fa _ _ _,fa _ _ _,fa _ _ _,fa _ _ _,d20,d23,d21,d03,d01,d31,a20,a23,a21,
      axisPair hc 1 0 0 0 (by decide),axisPair hc 1 0 1 1 (by decide)⟩
  · exact ⟨piece l 1 1,piece l 0 1,piece l 1 0,piece l 0 0,c31,c13,c23,c03,
      fa _ _ _,fa _ _ _,fa _ _ _,fa _ _ _,d31,d32,d30,d12,d10,d20,a31,a32,a30,
      axisPair hc 1 1 0 1 (by decide),axisPair hc 1 1 1 0 (by decide)⟩


def Types21 (a b c d : Nat) :=
  (a=6 ∧ b=5 ∧ c=4 ∧ d=6) ∨
  (a=6 ∧ b=6 ∧ c=5 ∧ d=4) ∨
  (a=7 ∧ b=4 ∧ c=3 ∧ d=7) ∨
  (a=7 ∧ b=6 ∧ c=3 ∧ d=5) ∨
  (a=7 ∧ b=6 ∧ c=4 ∧ d=4) ∨
  (a=6 ∧ b=5 ∧ c=5 ∧ d=5) ∨
  (a=7 ∧ b=5 ∧ c=4 ∧ d=5) ∨
  (a=7 ∧ b=4 ∧ c=4 ∧ d=6)

def SortedAny21 (a b c d : Nat) := Types21 a b c d ∨
    Types21 a c b d ∨
    Types21 b a d c ∨
    Types21 b d a c ∨
    Types21 c d a b ∨
    Types21 c a d b ∨
    Types21 d c b a ∨
    Types21 d b c a
def test21 (a b c d : Nat) : Prop :=
  a+b+c+d=21 → Pairs a b c d 14 → a+b≤13 → a+c≤13 → b+d≤13 → c+d≤13 →
  ¬forks a b c d → SortedAny21 a b c d

set_option synthInstance.maxSize 3000 in
local instance testDec21 (a b c d : Nat) : Decidable (test21 a b c d) := by
  unfold test21 Pairs forks fork SortedAny21 Types21
  infer_instance

theorem countCheck21 : ∀ a b c d : Fin 15, test21 a.val b.val c.val d.val := by native_decide

theorem cover21 {a b c d : Nat} (n : a+b+c+d=21) (p : Pairs a b c d 14)
    (f : Four a b c d) (bad : ¬forks a b c d) : SortedAny21 a b c d := by
  obtain ⟨x,y⟩ := side f.1
  have z := (side f.2.1).2
  have w := (side f.2.2.1).2
  exact countCheck21 ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ ⟨d,by omega⟩ n p x y z w bad

set_option maxHeartbeats 3000000 in
theorem allMarks21 (l : List Pt) (hc : Cap l) (n : l.length = 21) : profile l AllMarks := by
  have p := pairs21 l hc n
  unfold profile Pairs at p
  have sum := (total l).trans n
  obtain ⟨c01,_,d01,a01⟩ := combine hc 0 0 0 1 (by decide) (by omega)
  obtain ⟨c02,_,d02,a02⟩ := combine hc 0 0 1 0 (by decide) (by omega)
  obtain ⟨c03,_,d03,a03⟩ := combine hc 0 0 1 1 (by decide) (by omega)
  obtain ⟨c10,_,d10,a10⟩ := combine hc 0 1 0 0 (by decide) (by omega)
  obtain ⟨c12,_,d12,a12⟩ := combine hc 0 1 1 0 (by decide) (by omega)
  obtain ⟨c13,_,d13,a13⟩ := combine hc 0 1 1 1 (by decide) (by omega)
  obtain ⟨c20,_,d20,a20⟩ := combine hc 1 0 0 0 (by decide) (by omega)
  obtain ⟨c21,_,d21,a21⟩ := combine hc 1 0 0 1 (by decide) (by omega)
  obtain ⟨c23,_,d23,a23⟩ := combine hc 1 0 1 1 (by decide) (by omega)
  obtain ⟨c30,_,d30,a30⟩ := combine hc 1 1 0 0 (by decide) (by omega)
  obtain ⟨c31,_,d31,a31⟩ := combine hc 1 1 0 1 (by decide) (by omega)
  obtain ⟨c32,_,d32,a32⟩ := combine hc 1 1 1 0 (by decide) (by omega)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact ⟨piece l 0 0,piece l 0 1,piece l 1 0,piece l 1 1,e2,e1,c01,c10,c20,c30,
      fa _ _ _,fa _ _ _,fa _ _ _,fa _ _ _,d01,d02,d03,d12,d13,d23,
      Or.inl ⟨rfl,rfl⟩,(add_vertical a01 (faUnion (fa _ _ _) (fa _ _ _)) (axis0 hc 0 0 0 1 rfl)),(add_horizontal a02 (faUnion (fa _ _ _) (fa _ _ _)) (axis1 hc 0 0 1 0 rfl)),
      a03,a12,(add_horizontal a13 (faUnion (fa _ _ _) (fa _ _ _)) (axis1 hc 0 1 1 1 rfl)),(add_vertical a23 (faUnion (fa _ _ _) (fa _ _ _)) (axis0 hc 1 0 1 1 rfl))⟩
  · exact ⟨piece l 0 0,piece l 1 0,piece l 0 1,piece l 1 1,e1,e2,c02,c20,c10,c30,
      fa _ _ _,fa _ _ _,fa _ _ _,fa _ _ _,d02,d01,d03,d21,d23,d13,
      Or.inr ⟨rfl,rfl⟩,(add_horizontal a02 (faUnion (fa _ _ _) (fa _ _ _)) (axis1 hc 0 0 1 0 rfl)),(add_vertical a01 (faUnion (fa _ _ _) (fa _ _ _)) (axis0 hc 0 0 0 1 rfl)),
      a03,a21,(add_vertical a23 (faUnion (fa _ _ _) (fa _ _ _)) (axis0 hc 1 0 1 1 rfl)),(add_horizontal a13 (faUnion (fa _ _ _) (fa _ _ _)) (axis1 hc 0 1 1 1 rfl))⟩
  · exact ⟨piece l 0 1,piece l 0 0,piece l 1 1,piece l 1 0,e2,e1,c10,c01,c31,c21,
      fa _ _ _,fa _ _ _,fa _ _ _,fa _ _ _,d10,d13,d12,d03,d02,d32,
      Or.inl ⟨rfl,rfl⟩,(add_vertical a10 (faUnion (fa _ _ _) (fa _ _ _)) (axis0 hc 0 1 0 0 rfl)),(add_horizontal a13 (faUnion (fa _ _ _) (fa _ _ _)) (axis1 hc 0 1 1 1 rfl)),
      a12,a03,(add_horizontal a02 (faUnion (fa _ _ _) (fa _ _ _)) (axis1 hc 0 0 1 0 rfl)),(add_vertical a32 (faUnion (fa _ _ _) (fa _ _ _)) (axis0 hc 1 1 1 0 rfl))⟩
  · exact ⟨piece l 0 1,piece l 1 1,piece l 0 0,piece l 1 0,e1,e2,c13,c31,c01,c21,
      fa _ _ _,fa _ _ _,fa _ _ _,fa _ _ _,d13,d10,d12,d30,d32,d02,
      Or.inr ⟨rfl,rfl⟩,(add_horizontal a13 (faUnion (fa _ _ _) (fa _ _ _)) (axis1 hc 0 1 1 1 rfl)),(add_vertical a10 (faUnion (fa _ _ _) (fa _ _ _)) (axis0 hc 0 1 0 0 rfl)),
      a12,a30,(add_vertical a32 (faUnion (fa _ _ _) (fa _ _ _)) (axis0 hc 1 1 1 0 rfl)),(add_horizontal a02 (faUnion (fa _ _ _) (fa _ _ _)) (axis1 hc 0 0 1 0 rfl))⟩
  · exact ⟨piece l 1 0,piece l 1 1,piece l 0 0,piece l 0 1,e2,e1,c23,c32,c02,c12,
      fa _ _ _,fa _ _ _,fa _ _ _,fa _ _ _,d23,d20,d21,d30,d31,d01,
      Or.inl ⟨rfl,rfl⟩,(add_vertical a23 (faUnion (fa _ _ _) (fa _ _ _)) (axis0 hc 1 0 1 1 rfl)),(add_horizontal a20 (faUnion (fa _ _ _) (fa _ _ _)) (axis1 hc 1 0 0 0 rfl)),
      a21,a30,(add_horizontal a31 (faUnion (fa _ _ _) (fa _ _ _)) (axis1 hc 1 1 0 1 rfl)),(add_vertical a01 (faUnion (fa _ _ _) (fa _ _ _)) (axis0 hc 0 0 0 1 rfl))⟩
  · exact ⟨piece l 1 0,piece l 0 0,piece l 1 1,piece l 0 1,e1,e2,c20,c02,c32,c12,
      fa _ _ _,fa _ _ _,fa _ _ _,fa _ _ _,d20,d23,d21,d03,d01,d31,
      Or.inr ⟨rfl,rfl⟩,(add_horizontal a20 (faUnion (fa _ _ _) (fa _ _ _)) (axis1 hc 1 0 0 0 rfl)),(add_vertical a23 (faUnion (fa _ _ _) (fa _ _ _)) (axis0 hc 1 0 1 1 rfl)),
      a21,a03,(add_vertical a01 (faUnion (fa _ _ _) (fa _ _ _)) (axis0 hc 0 0 0 1 rfl)),(add_horizontal a31 (faUnion (fa _ _ _) (fa _ _ _)) (axis1 hc 1 1 0 1 rfl))⟩
  · exact ⟨piece l 1 1,piece l 1 0,piece l 0 1,piece l 0 0,e2,e1,c32,c23,c13,c03,
      fa _ _ _,fa _ _ _,fa _ _ _,fa _ _ _,d32,d31,d30,d21,d20,d10,
      Or.inl ⟨rfl,rfl⟩,(add_vertical a32 (faUnion (fa _ _ _) (fa _ _ _)) (axis0 hc 1 1 1 0 rfl)),(add_horizontal a31 (faUnion (fa _ _ _) (fa _ _ _)) (axis1 hc 1 1 0 1 rfl)),
      a30,a21,(add_horizontal a20 (faUnion (fa _ _ _) (fa _ _ _)) (axis1 hc 1 0 0 0 rfl)),(add_vertical a10 (faUnion (fa _ _ _) (fa _ _ _)) (axis0 hc 0 1 0 0 rfl))⟩
  · exact ⟨piece l 1 1,piece l 0 1,piece l 1 0,piece l 0 0,e1,e2,c31,c13,c23,c03,
      fa _ _ _,fa _ _ _,fa _ _ _,fa _ _ _,d31,d32,d30,d12,d10,d20,
      Or.inr ⟨rfl,rfl⟩,(add_horizontal a31 (faUnion (fa _ _ _) (fa _ _ _)) (axis1 hc 1 1 0 1 rfl)),(add_vertical a32 (faUnion (fa _ _ _) (fa _ _ _)) (axis0 hc 1 1 1 0 rfl)),
      a30,a12,(add_vertical a10 (faUnion (fa _ _ _) (fa _ _ _)) (axis0 hc 0 1 0 0 rfl)),(add_horizontal a20 (faUnion (fa _ _ _) (fa _ _ _)) (axis1 hc 1 0 0 0 rfl))⟩

theorem residual21 {l : List Pt} (hc : Cap l) (n : 21 ≤ l.length) :
    ∃ a b c d, Types21 a b c d ∧ Marked a b c d := by
  obtain ⟨t,_,h,nt⟩ := extract21 hc n
  have f := actual21 t h nt
  have bad : ¬profile t forks := fun w => Arc13.noJoint (transport22 (fromFour w f))
  have types := cover21 ((total t).trans nt) (pairs21 t h nt) f bad
  obtain ⟨m0,m1,m2,m3,m4,m5,m6,m7⟩ := allMarks21 t h nt
  rcases types with x|x|x|x|x|x|x|x
  · exact ⟨_,_,_,_,x,m0⟩
  · exact ⟨_,_,_,_,x,m1⟩
  · exact ⟨_,_,_,_,x,m2⟩
  · exact ⟨_,_,_,_,x,m3⟩
  · exact ⟨_,_,_,_,x,m4⟩
  · exact ⟨_,_,_,_,x,m5⟩
  · exact ⟨_,_,_,_,x,m6⟩
  · exact ⟨_,_,_,_,x,m7⟩


open Mod26Joint
theorem impossible7644 : ¬ Marked 7 6 4 4 := by
  rintro ⟨A,B,C,D,i,j,na,nb,nc,_,fa,fb,fc,_,ab,ac,_,bc,_,_,ij,s,t,_⟩
  have ci : i=e1 ∨ i=e2 := by rcases ij with h|h; exact Or.inr h.1; exact Or.inl h.1
  have cj : j=e1 ∨ j=e2 := by rcases ij with h|h; exact Or.inl h.2; exact Or.inr h.2
  have ne : i ≠ j := by rcases ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have off {p : P} (e : p=e1 ∨ p=e2) {X : Finset P} (fx : Affine X) : p ∉ X := by
    intro h
    obtain ⟨a,rfl⟩ := fx p h
    have bad : (1:F) ≠ 0 := by decide
    rcases e with e|e <;> exact bad (congrArg P.z e)
  have ni := off ci (faUnion fa fb)
  have nj := off cj (faUnion fa fc)
  have niC := off ci fc
  have njB := off cj fb
  apply rejectCard s t
  · rw [card_insert_of_notMem ni,card_union_of_disjoint ab,na,nb]
  · rw [card_insert_of_notMem nj,card_union_of_disjoint ac,na,nc]
  · have eq : insert i (A ∪ B) ∩ insert j (A ∪ C) = A := by
      ext p
      simp only [mem_inter,mem_insert,mem_union]
      constructor
      · rintro ⟨rfl|ha|hb, h|ha'|hc⟩ <;> first | assumption | exact (ne h).elim | exact (niC hc).elim | exact (disjoint_left.mp bc hb hc).elim | exact (njB (h ▸ hb)).elim
      · intro h
        exact ⟨.inr (.inl h),.inr (.inl h)⟩
    rw [eq,na]
  · have ca {X : Finset P} (fx : Affine X) (p : P) (h : p ∈ X) : Canon p := by
      obtain ⟨a,rfl⟩ := fx p h
      exact .inl rfl
    intro p hp
    simp only [mem_union,mem_insert] at hp
    rcases hp with (rfl|ha|hb)|(rfl|ha|hc)
    · exact .inr ci
    · exact ca fa _ ha
    · exact ca fb _ hb
    · exact .inr cj
    · exact ca fa _ ha
    · exact ca fc _ hc


theorem reduce20 (h6 : ¬Marked 6 5 5 5) (h7 : ¬Marked 7 5 4 5)
    (h8 : ¬Marked 7 4 4 6) {l : List Pt} (h : Cap l) : l.length ≤ 20 := by
  by_contra hn
  obtain ⟨a,b,c,d,t,m⟩ := residual21 h (by omega)
  rcases t with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · obtain ⟨A,B,C,D,i,j,na,nb,nc,nd,fa,fb,fc,fd,ab,ac,ad,bc,bd,cd,ij,s,t,u,v,w,_⟩ := m
    have ci : i=e1 ∨ i=e2 := by rcases ij with h|h; exact Or.inr h.1; exact Or.inl h.1
    have cj : j=e1 ∨ j=e2 := by rcases ij with h|h; exact Or.inl h.2; exact Or.inr h.2
    have r : Arc (D ∪ B) := by rw [Finset.union_comm]; exact plainArc w
    exact cutPair fa fd fb ad ab bd.symm ci u s (.inr ⟨na,nd,nb,viaC05,r⟩)
  · obtain ⟨A,B,C,D,i,j,na,nb,nc,nd,fa,fb,fc,fd,ab,ac,ad,bc,bd,cd,ij,s,t,u,v,w,_⟩ := m
    have ci : i=e1 ∨ i=e2 := by rcases ij with h|h; exact Or.inr h.1; exact Or.inl h.1
    have cj : j=e1 ∨ j=e2 := by rcases ij with h|h; exact Or.inl h.2; exact Or.inr h.2
    exact cutPair fa fb fc ab ac bc cj (plainArc s) t (.inr ⟨na,nb,nc,viaC05,v⟩)
  · obtain ⟨A,B,C,D,i,j,na,nb,nc,nd,fa,fb,fc,fd,ab,ac,ad,bc,bd,cd,ij,s,t,u,v,w,_⟩ := m
    have ci : i=e1 ∨ i=e2 := by rcases ij with h|h; exact Or.inr h.1; exact Or.inl h.1
    have cj : j=e1 ∨ j=e2 := by rcases ij with h|h; exact Or.inl h.2; exact Or.inr h.2
    exact cutPair fa fd fb ad ab bd.symm ci u s (.inl ⟨na,nd,nb⟩)
  · obtain ⟨A,B,C,D,i,j,na,nb,nc,nd,fa,fb,fc,fd,ab,ac,ad,bc,bd,cd,ij,s,t,u,v,w,_⟩ := m
    have ci : i=e1 ∨ i=e2 := by rcases ij with h|h; exact Or.inr h.1; exact Or.inl h.1
    have cj : j=e1 ∨ j=e2 := by rcases ij with h|h; exact Or.inl h.2; exact Or.inr h.2
    have off {X : Finset P} (fx : Affine X) : i ∉ X := by
      intro h
      obtain ⟨a,he⟩ := fx i h
      have bad : (1:F) ≠ 0 := by decide
      rcases ci with e|e <;> exact bad (congrArg P.z (he.symm.trans e))
    apply rejectCard s u
    · rw [card_insert_of_notMem (off (faUnion fa fb)),card_union_of_disjoint ab,na,nb]
    · rw [card_union_of_disjoint ad,na,nd]
    · have eq : insert i (A ∪ B) ∩ (A ∪ D) = A := by
        ext p
        constructor
        · intro hp
          obtain ⟨l,r⟩ := mem_inter.mp hp
          rcases mem_insert.mp l with rfl|l
          · exact (off (faUnion fa fd) r).elim
          rcases mem_union.mp l with a|b
          · exact a
          exact (mem_union.mp r).resolve_right (disjoint_left.mp bd b)
        · intro a
          exact mem_inter.mpr ⟨mem_insert_of_mem (mem_union_left _ a),mem_union_left _ a⟩
      rw [eq,na]
    · intro p hp
      rcases mem_union.mp hp with a|a
      · rcases mem_insert.mp a with rfl|a
        · exact .inr ci
        obtain ⟨x,rfl⟩ := faUnion fa fb p a
        exact .inl rfl
      obtain ⟨x,rfl⟩ := faUnion fa fd p a
      exact .inl rfl
  · exact impossible7644 m
  · exact h6 m
  · exact h7 m
  · exact h8 m
#check reduce20
#print axioms reduce20
end Cap26

namespace Cap26
open Mod26Frame Mod26Bridge Mod26Joint Cap26Finite22 Finset
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
def CA (S : Finset P) := ∀ x ∈ S, Canon x
noncomputable def img (g : P → P) (S : Finset P) := (S.image g).toList.map enc
def GoodSet (W : Set Arc13.Pt) := ∀ x ∈ W, ∀ y ∈ W, ∀ z ∈ W,
  x ≠ y → x ≠ z → y ≠ z → Arc13.good x y z = true

theorem normalise {S : Finset P} (hs : ArcS S) (_cs : CA S) (size : 5 ≤ S.card) :
    ∃ f : P → P,
    (∀ u v, Canon u → Canon v → enc (f u) = enc (f v) → u=v) ∧
    (∀ X : Finset P, CA X → ArcS X → GoodSet {x | x ∈ img f X}) ∧
    (∀ (X : Finset P) (n : Nat), CA X → ArcS X → S ⊆ X → X.card = n+4 → Framed (img f X) n) := by
  obtain ⟨W,hW,nW⟩ := Finset.exists_subset_card_eq size
  have len : W.toList.length = 5 := by simpa using nW
  have five (l : List P) (h : l.length = 5) :
      ∃ a b c d p : P, l = [a,b,c,d,p] := by
    rcases l with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨p,t⟩⟩⟩⟩⟩ <;> simp_all
  obtain ⟨a,b,c,d,p,e⟩ := five _ len
  have hd₅ := Finset.nodup_toList W
  rw [e] at hd₅
  have hs₅ : [a,b,c,d,p] ⊆ S.toList := fun {q} hq => Finset.mem_toList.mpr
      (hW (Finset.mem_toList.mp (e.symm ▸ hq)))
  have ha : a ∈ S := Finset.mem_toList.mp (hs₅ (by simp))
  have hb : b ∈ S := Finset.mem_toList.mp (hs₅ (by simp))
  have hc : c ∈ S := Finset.mem_toList.mp (hs₅ (by simp))
  have hd : d ∈ S := Finset.mem_toList.mp (hs₅ (by simp))
  have hp : p ∈ S := Finset.mem_toList.mp (hs₅ (by simp))
  have nd := hd₅
  simp at nd
  have h₀ := hs a ha b hb c hc (by tauto) (by tauto) (by tauto)
  have h₁ := hs d hd b hb c hc (by intro e; exact nd.2.1.2.1 e.symm)
    (by intro e; exact nd.2.2.1.1 e.symm) (by tauto)
  have h₂ := hs a ha d hd c hc (by tauto) (by tauto)
    (by intro e; exact nd.2.2.1.1 e.symm)
  have h₃ := hs a ha b hb d hd (by tauto) (by tauto) (by tauto)
  let f := tr a b c d
  have hinj := tr_injOn h₀ h₁ h₂ h₃
  have fi := frame_images h₀ h₁ h₂ h₃
  have mem (X : Finset P) {q : P} (hq : q ∈ X) : f q ∈ X.image f := Finset.mem_image_of_mem _ hq
  have tf (X : Finset P) (h : ArcS X) (co : ∀ q ∈ X, Canon q) : ArcS (X.image f) := by
    intro x hx y hy z hz hxy hxz hyz
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
    exact (det_tr h₀ h₁ h₂ h₃ (canon_nonzero (co u hu)) (canon_nonzero (co v hv))
      (canon_nonzero (co w hw))).mpr (h _ hu _ hv _ hw
        (mt (congrArg f) hxy) (mt (congrArg f) hxz) (mt (congrArg f) hyz))
  have has (X : Finset P) (h : [a,b,c,d,p] ⊆ X.toList) : HasFrame (X.image f) := by
    exact ⟨fi.1 ▸ mem X (Finset.mem_toList.mp (h (by simp))),
      fi.2.1 ▸ mem X (Finset.mem_toList.mp (h (by simp))),
      fi.2.2.1 ▸ mem X (Finset.mem_toList.mp (h (by simp))),
      fi.2.2.2 ▸ mem X (Finset.mem_toList.mp (h (by simp)))⟩
  have cover (X : Finset P) (h : ArcS X) (co : ∀ q ∈ X, Canon q)
      (hh : [a,b,c,d,p] ⊆ X.toList) :
      ∀ q ∈ X.image f, q = e1 ∨ q = e2 ∨ q = e3 ∨ q = one ∨
      ∃ x y, q = chart x y ∧ admissible x y := by
    intro q hq
    by_cases ha : q = e1
    · exact Or.inl ha
    by_cases hb : q = e2
    · exact Or.inr (Or.inl hb)
    by_cases hc : q = e3
    · exact Or.inr (Or.inr (Or.inl hc))
    by_cases hd : q = one
    · exact Or.inr (Or.inr (Or.inr (Or.inl hd)))
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hq
    have hz := norm_extra_chart (tf X h co) (has X hh) hq ha hb
    have hh' := chart_of_extra (tf X h co) (has X hh) hq ha hb hc hd hz
    have eqChart (w : P) (h : w.z = 1) : w = chart w.x w.y := by
      cases w
      simp_all [chart]
    have e := eqChart (f v) hz
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_,_,e,hh'⟩)))

  have card (X : Finset P) (co : ∀ q ∈ X, Canon q) :
      (X.image f).card = X.card := Finset.card_image_of_injOn
        (fun _ hu _ hv e => hinj (co _ hu) (co _ hv) e)

  refine ⟨f,fun _ _ hu hv e => hinj hu hv (enc_inj e),?_,?_⟩
  · intro X ca ar x hx y hy z hz xy xz yz
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
    apply goodCast
    rw [invEnc,invEnc,invEnc]
    exact tf X ar ca _ (mem_toList.mp hu) _ (mem_toList.mp hv) _ (mem_toList.mp hw)
      (mt (congrArg enc) xy) (mt (congrArg enc) xz) (mt (congrArg enc) yz)
  · intro X n ca ar ss sz
    have hh : [a,b,c,d,p] ⊆ X.toList := fun {_} h => mem_toList.mpr (ss (mem_toList.mp (hs₅ h)))
    exact make_framed (tf X ar ca) ((card X ca).trans sz) (has X hh) (cover X ar ca hh)

def JointShape (X Y R : List Arc13.Pt) (n : Nat) :=
  (meet X Y).length = n ∧ ∀ x, (x ∈ R ∧ (x ∈ X ∨ x ∈ Y)) ↔ x ∈ X ∧ x ∈ Y

def Reject7 := ∀ X Y R, Framed X 8 → Framed Y 8 → Framed R 9 → JointShape X Y R 7 → False
def Reject6 := ∀ X Y R, Framed X 8 → Framed Y 8 → Framed R 7 → JointShape X Y R 6 →
  ∀ i j, i ∈ X → i ∉ Y → j ∈ Y → j ∉ X →
    GoodSet {x | Delta X Y x ∧ x ≠ i ∧ x ≠ j} →
    GoodSet {x | (Delta X R x ∧ x ≠ i) ∨ x = j} → False

theorem imgMem {f : P → P} {S : Finset P} {x : Arc13.Pt} :
    x ∈ img f S ↔ ∃ p ∈ S, enc (f p) = x := by
  simp [img]

theorem shape {f : P → P} (inj : ∀ u v, Canon u → Canon v → enc (f u) = enc (f v) → u=v)
    {A X Y R : Finset P} (cx : CA X) (cy : CA Y) (cr : CA R)
    (xy : X ∩ Y = A) (xr : X ∩ R = A) (yr : Y ∩ R = A) (nd : (img f X).Nodup) :
    JointShape (img f X) (img f Y) (img f R) A.card := by
  have meetEq {U V : Finset P} (cu : CA U) (cv : CA V) (uv : U ∩ V = A) (x : Arc13.Pt) :
      (x ∈ img f U ∧ x ∈ img f V) ↔ x ∈ img f A := by
    simp only [imgMem,← uv,mem_inter]
    constructor
    · rintro ⟨⟨u,hu,rfl⟩,v,hv,e⟩
      have ev := inj v u (cv v hv) (cu u hu) e
      subst v
      exact ⟨u,⟨hu,hv⟩,rfl⟩
    · rintro ⟨u,⟨hu,hv⟩,rfl⟩
      exact ⟨⟨u,hu,rfl⟩,u,hv,rfl⟩
  constructor
  · have eq : (meet (img f X) (img f Y)).toFinset = A.image (fun u => enc (f u)) := by
      ext x
      simp only [meet,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,meetEq cx cy xy x]
      rw [imgMem,Finset.mem_image]
    have ca : CA A := fun u hu => cx _ (mem_inter.mp (xy.symm ▸ hu)).1
    exact (List.toFinset_card_of_nodup (nd.filter _)).symm.trans
      ((congrArg Finset.card eq).trans (card_image_of_injOn (fun u hu v hv => inj u v (ca _ hu) (ca _ hv))))
  · intro x
    have e := meetEq cx cy xy x
    have h := meetEq cx cr xr x
    have k := meetEq cy cr yr x
    tauto

theorem fromMarked (r6 : Reject6) (r7 : Reject7) {a b c d : Nat}
    (sizes : (a=6 ∧ b=5 ∧ c=5 ∧ d=5) ∨ (a=7 ∧ b=5 ∧ c=4 ∧ d=5) ∨
      (a=7 ∧ b=4 ∧ c=4 ∧ d=6)) : ¬Marked a b c d := by
  rintro ⟨A,B,C,D,i,j,na,nb,nc,nd,fa,fb,fc,fd,ab,ac,ad,bc,bd,cd,ij,s,t,u,v,w,_⟩
  have ci : i=e1 ∨ i=e2 := by rcases ij with h|h; exact Or.inr h.1; exact Or.inl h.1
  have cj : j=e1 ∨ j=e2 := by rcases ij with h|h; exact Or.inl h.2; exact Or.inr h.2
  have ne : i ≠ j := by rcases ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have off {p : P} (e : p=e1 ∨ p=e2) {Z : Finset P} (fz : Affine Z) : p ∉ Z := by
    intro h
    obtain ⟨x,rfl⟩ := fz p h
    have bad : (1:F) ≠ 0 := by decide
    rcases e with e|e <;> exact bad (congrArg P.z e)
  have can {Z : Finset P} (fz : Affine Z) : CA Z := by
    intro p hp
    obtain ⟨x,rfl⟩ := fz p hp
    exact .inl rfl
  have ins {Z : Finset P} {p : P} (fz : Affine Z) (e : p=e1 ∨ p=e2) : CA (insert p Z) := by
    intro z hz
    rcases mem_insert.mp hz with rfl|h
    · exact .inr e
    · exact can fz z h
  let X := insert i (A ∪ B)
  let Y := insert j (A ∪ C)
  let R := A ∪ D
  have cx : CA X := ins (faUnion fa fb) ci
  have cy : CA Y := ins (faUnion fa fc) cj
  have cr : CA R := can (faUnion fa fd)
  have ix : i ∈ X := mem_insert_self _ _
  have jy : j ∈ Y := mem_insert_self _ _
  have iy : i ∉ Y := fun h => (mem_insert.mp h).elim ne (off ci (faUnion fa fc))
  have jx : j ∉ X := fun h => (mem_insert.mp h).elim ne.symm (off cj (faUnion fa fb))
  have ax : A ⊆ X := fun _ h => mem_insert_of_mem (mem_union_left _ h)
  have ay : A ⊆ Y := fun _ h => mem_insert_of_mem (mem_union_left _ h)
  have ar : A ⊆ R := subset_union_left
  have xy : X ∩ Y = A := by
    ext p
    constructor
    · intro h
      obtain ⟨l,r⟩ := mem_inter.mp h
      have l' := (mem_insert.mp l).resolve_left (fun e => iy (e ▸ r))
      have r' := (mem_insert.mp r).resolve_left (fun e => jx (e ▸ l))
      rcases mem_union.mp l' with a|b
      · exact a
      exact (mem_union.mp r').resolve_right (disjoint_left.mp bc b)
    · exact fun h => mem_inter.mpr ⟨ax h,ay h⟩
  have aux {Z : Finset P} {p : P} (e : p=e1 ∨ p=e2) (dis : Disjoint Z D) :
      insert p (A ∪ Z) ∩ R = A := by
    ext z
    constructor
    · intro h
      obtain ⟨l,r⟩ := mem_inter.mp h
      rcases mem_insert.mp l with rfl|l
      · exact (off e (faUnion fa fd) r).elim
      rcases mem_union.mp l with a|b
      · exact a
      exact (mem_union.mp r).resolve_right (disjoint_left.mp dis b)
    · exact fun h => mem_inter.mpr ⟨mem_insert_of_mem (mem_union_left _ h),ar h⟩
  have xr : X ∩ R = A := aux ci bd
  have yr : Y ∩ R = A := aux cj cd
  have nx : X.card = a+b+1 := by
    unfold X
    rw [card_insert_of_notMem (off ci (faUnion fa fb)),card_union_of_disjoint ab,na,nb]
  have ny : Y.card = a+c+1 := by
    unfold Y
    rw [card_insert_of_notMem (off cj (faUnion fa fc)),card_union_of_disjoint ac,na,nc]
  have nr : R.card = a+d := by unfold R; rw [card_union_of_disjoint ad,na,nd]
  have aa : ArcS A := fun p hp q hq z hz => s p (ax hp) q (ax hq) z (ax hz)
  obtain ⟨f,inj,good,fr⟩ := normalise aa (can fa) (by omega)
  have fy := fr Y 8 cy t ay (by omega)
  rcases sizes with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · have fx := fr X 8 cx s ax (by omega)
    have fr' := fr R 7 cr u ar (by omega)
    have sh := shape inj cx cy cr xy xr yr fx.nd
    rw [na] at sh
    have nom {z : P} {Z : Finset P} (cz : Canon z) (cz' : CA Z) (h : z ∉ Z) :
        enc (f z) ∉ img f Z := by
      intro hz
      obtain ⟨p,hp,e⟩ := imgMem.mp hz
      exact h (inj p z (cz' p hp) cz e ▸ hp)
    apply r6 _ _ _ fx fy fr' sh (enc (f i)) (enc (f j))
      (imgMem.mpr ⟨i,ix,rfl⟩) (nom (cx i ix) cy iy)
      (imgMem.mpr ⟨j,jy,rfl⟩) (nom (cy j jy) cx jx)
    · have sub {z : Arc13.Pt} (h : Delta (img f X) (img f Y) z ∧ z ≠ enc (f i) ∧ z ≠ enc (f j)) :
          z ∈ img f (B ∪ C) := by
        rcases h with ⟨⟨l,r⟩|⟨l,r⟩,ni,nj⟩
        · obtain ⟨p,hp,rfl⟩ := imgMem.mp l
          rcases mem_insert.mp hp with rfl|hp
          · exact (ni rfl).elim
          rcases mem_union.mp hp with a|b
          · exact (r (imgMem.mpr ⟨p,ay a,rfl⟩)).elim
          exact imgMem.mpr ⟨p,mem_union_left _ b,rfl⟩
        · obtain ⟨p,hp,rfl⟩ := imgMem.mp l
          rcases mem_insert.mp hp with rfl|hp
          · exact (nj rfl).elim
          rcases mem_union.mp hp with a|c
          · exact (r (imgMem.mpr ⟨p,ax a,rfl⟩)).elim
          exact imgMem.mpr ⟨p,mem_union_right _ c,rfl⟩
      exact fun _ hx _ hy _ hz => good _ (can (faUnion fb fc)) v _ (sub hx) _ (sub hy) _ (sub hz)
    · have sub {z : Arc13.Pt} (h : (Delta (img f X) (img f R) z ∧ z ≠ enc (f i)) ∨ z=enc (f j)) :
          z ∈ img f (insert j (B ∪ D)) := by
        rcases h with ⟨⟨l,r⟩|⟨l,r⟩,ni⟩|rfl
        · obtain ⟨p,hp,rfl⟩ := imgMem.mp l
          rcases mem_insert.mp hp with rfl|hp
          · exact (ni rfl).elim
          rcases mem_union.mp hp with a|b
          · exact (r (imgMem.mpr ⟨p,ar a,rfl⟩)).elim
          exact imgMem.mpr ⟨p,mem_insert_of_mem (mem_union_left _ b),rfl⟩
        · obtain ⟨p,hp,rfl⟩ := imgMem.mp l
          rcases mem_union.mp hp with a|d
          · exact (r (imgMem.mpr ⟨p,ax a,rfl⟩)).elim
          exact imgMem.mpr ⟨p,mem_insert_of_mem (mem_union_right _ d),rfl⟩
        · exact imgMem.mpr ⟨j,mem_insert_self _ _,rfl⟩
      exact fun _ hx _ hy _ hz => good _ (ins (faUnion fb fd) cj) w _ (sub hx) _ (sub hy) _ (sub hz)
  · have fr' := fr R 8 cr u ar (by omega)
    have fx := fr X 9 cx s ax (by omega)
    have sh := shape inj cy cr cx yr ((inter_comm Y X).trans xy) ((inter_comm R X).trans xr) fy.nd
    rw [na] at sh
    exact r7 _ _ _ fy fr' fx sh
  · have fx := fr X 8 cx s ax (by omega)
    have fr' := fr R 9 cr u ar (by omega)
    have sh := shape inj cx cy cr xy xr yr fx.nd
    rw [na] at sh
    exact r7 _ _ _ fx fy fr' sh

theorem conditional20 (r6 : Reject6) (r7 : Reject7) {l : List Pt} (h : Cap l) : l.length ≤ 20 :=
  reduce20 (fromMarked r6 r7 (by decide)) (fromMarked r6 r7 (by decide))
    (fromMarked r6 r7 (by decide)) h
#check conditional20
#print axioms conditional20
end Cap26
