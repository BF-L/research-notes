import Cap26
namespace Cap26
open Mod26Frame Mod26Bridge Finset
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

theorem extract22 {l : List Pt} (h : Cap l) (n : 22 ≤ l.length) :
    ∃ t : List Pt, t.Sublist l ∧ Cap t ∧ t.length = 22 := by
  have sub := List.take_sublist 22 l
  refine ⟨l.take 22,sub,⟨h.1.sublist sub,?_,?_⟩,by simp [List.length_take,n]⟩
  · exact fun p hp q hq => h.2.1 p (sub.subset hp) q (sub.subset hq)
  · exact fun p hp q hq r hr => h.2.2 p (sub.subset hp) q (sub.subset hq) r (sub.subset hr)


theorem pairs22 (l : List Pt) (hc : Cap l) (_ : l.length = 22) :
    profile l (fun a b c d => Pairs a b c d 14) :=
  ⟨two hc 0 0 0 1 (by decide),two hc 0 0 1 0 (by decide),two hc 0 0 1 1 (by decide),
   two hc 0 1 1 0 (by decide),two hc 0 1 1 1 (by decide),two hc 1 0 1 1 (by decide)⟩


theorem actual22 (l : List Pt) (hc : Cap l) (n : l.length = 22) : profile l Four := by
  have p := pairs22 l hc n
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


theorem axis0 {l : List Pt} (hc : Cap l) (x y u v : Nat) (e : x=u) :
    ∀ p ∈ piece l x y ∪ piece l u v, ∀ q ∈ piece l x y ∪ piece l u v, p ≠ q → p.x ≠ q.x := by
  have rep (p : P) (hp : p ∈ piece l x y ∪ piece l u v) :
      ∃ a ∈ l, aff (π13 a) = p ∧ (proj2 a = ((x:F₂),(y:F₂)) ∨ proj2 a = ((u:F₂),(v:F₂))) := by
    rcases mem_union.mp hp with h|h
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      have m := List.mem_toFinset.mp ha
      exact ⟨a,(colmem m).1,rfl,.inl (color m)⟩
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      have m := List.mem_toFinset.mp ha
      exact ⟨a,(colmem m).1,rfl,.inr (color m)⟩
  subst u
  intro p hp q hq pq
  obtain ⟨a,ha,rfl,ea⟩ := rep p hp
  obtain ⟨b,hb,rfl,eb⟩ := rep q hq
  have ne : a ≠ b := fun h => pq (congrArg (fun c => aff (π13 c)) h)
  exact axis_x_separate (p:=a) (q:=b) (by rcases ea with e|e <;> rcases eb with f|f <;> rw [e,f])
    (hc.2.1 a ha b hb ne).1

theorem axis1 {l : List Pt} (hc : Cap l) (x y u v : Nat) (e : y=v) :
    ∀ p ∈ piece l x y ∪ piece l u v, ∀ q ∈ piece l x y ∪ piece l u v, p ≠ q → p.y ≠ q.y := by
  have rep (p : P) (hp : p ∈ piece l x y ∪ piece l u v) :
      ∃ a ∈ l, aff (π13 a) = p ∧ (proj2 a = ((x:F₂),(y:F₂)) ∨ proj2 a = ((u:F₂),(v:F₂))) := by
    rcases mem_union.mp hp with h|h
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      have m := List.mem_toFinset.mp ha
      exact ⟨a,(colmem m).1,rfl,.inl (color m)⟩
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      have m := List.mem_toFinset.mp ha
      exact ⟨a,(colmem m).1,rfl,.inr (color m)⟩
  subst v
  intro p hp q hq pq
  obtain ⟨a,ha,rfl,ea⟩ := rep p hp
  obtain ⟨b,hb,rfl,eb⟩ := rep q hq
  have ne : a ≠ b := fun h => pq (congrArg (fun c => aff (π13 c)) h)
  exact axis_y_separate (p:=a) (q:=b) (by rcases ea with e|e <;> rcases eb with f|f <;> rw [e,f])
    (hc.2.1 a ha b hb ne).2

def Marked (a b c d : Nat) := ∃ (A B C D : Finset P) (i j : P),
  A.card = a ∧ B.card = b ∧ C.card = c ∧ D.card = d ∧
  Affine A ∧ Affine B ∧ Affine C ∧ Affine D ∧
  Disjoint A B ∧ Disjoint A C ∧ Disjoint A D ∧
  Disjoint B C ∧ Disjoint B D ∧ Disjoint C D ∧
  ((i = e2 ∧ j = e1) ∨ (i = e1 ∧ j = e2)) ∧
  Arc (insert i (A ∪ B)) ∧ Arc (insert j (A ∪ C)) ∧ Arc (A ∪ D) ∧
  Arc (B ∪ C) ∧ Arc (insert j (B ∪ D)) ∧ Arc (insert i (C ∪ D))

def Types (a b c d : Nat) :=
  (a=6 ∧ b=5 ∧ c=5 ∧ d=6) ∨ (a=6 ∧ b=6 ∧ c=5 ∧ d=5) ∨
  (a=7 ∧ b=4 ∧ c=4 ∧ d=7) ∨ (a=7 ∧ b=6 ∧ c=4 ∧ d=5)

theorem adjBound {A B : Finset P} (h : Disjoint A B) (ax : Axis (A ∪ B)) :
    A.card+B.card ≤ 13 := by
  rw [← card_union_of_disjoint h]
  rcases ax with h|h
  · have inj : Set.InjOn P.x ↑(A ∪ B) := fun p hp q hq e => by
      by_contra ne
      exact h p hp q hq ne e
    rw [← card_image_of_injOn inj]
    exact le_trans (card_le_univ _) (by simp [F, ZMod.card])
  · have inj : Set.InjOn P.y ↑(A ∪ B) := fun p hp q hq e => by
      by_contra ne
      exact h p hp q hq ne e
    rw [← card_image_of_injOn inj]
    exact le_trans (card_le_univ _) (by simp [F, ZMod.card])

theorem side {a b c d : Nat} (p : Paper a b c d) : a+b≤13 ∧ a+c≤13 := by
  obtain ⟨A,B,C,D,rfl,rfl,rfl,rfl,_,_,_,_,ab,ac,_,_,_,_,_,_,_,x,y⟩ := p
  exact ⟨adjBound ab x,adjBound ac y⟩

def SortedAny (a b c d : Nat) := Types a b c d ∨
    Types a c b d ∨
    Types b a d c ∨
    Types b d a c ∨
    Types c d a b ∨
    Types c a d b ∨
    Types d c b a ∨
    Types d b c a
def test22 (a b c d : Nat) : Prop :=
  a+b+c+d=22 → Pairs a b c d 14 → a+b≤13 → a+c≤13 → b+d≤13 → c+d≤13 →
  ¬forks a b c d → SortedAny a b c d

set_option synthInstance.maxSize 3000 in
local instance testDec (a b c d : Nat) : Decidable (test22 a b c d) := by
  unfold test22 Pairs forks fork SortedAny Types
  infer_instance

theorem countCheck : ∀ a b c d : Fin 15, test22 a.val b.val c.val d.val := by native_decide

theorem cover22 {a b c d : Nat} (n : a+b+c+d=22) (p : Pairs a b c d 14)
    (f : Four a b c d) (bad : ¬forks a b c d) : SortedAny a b c d := by
  obtain ⟨x,y⟩ := side f.1
  have z := (side f.2.1).2
  have w := (side f.2.2.1).2
  exact countCheck ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ ⟨d,by omega⟩ n p x y z w bad

theorem faUnion {A B : Finset P} (a : Affine A) (b : Affine B) : Affine (A ∪ B) :=
  fun p hp => (mem_union.mp hp).elim (a p) (b p)

def AllMarks (a b c d : Nat) := Marked a b c d ∧
    Marked a c b d ∧
    Marked b a d c ∧
    Marked b d a c ∧
    Marked c d a b ∧
    Marked c a d b ∧
    Marked d c b a ∧
    Marked d b c a

set_option maxHeartbeats 3000000 in
theorem allMarks22 (l : List Pt) (hc : Cap l) (n : l.length = 22) : profile l AllMarks := by
  have p := pairs22 l hc n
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

theorem residual22 {l : List Pt} (hc : Cap l) (n : 22 ≤ l.length) :
    ∃ a b c d, Types a b c d ∧ Marked a b c d := by
  obtain ⟨t,_,h,nt⟩ := extract22 hc n
  have f := actual22 t h nt
  have bad : ¬profile t forks := fun w => Arc13.noJoint (transport22 (fromFour w f))
  have types := cover22 ((total t).trans nt) (pairs22 t h nt) f bad
  obtain ⟨m0,m1,m2,m3,m4,m5,m6,m7⟩ := allMarks22 t h nt
  rcases types with x|x|x|x|x|x|x|x
  · exact ⟨_,_,_,_,x,m0⟩
  · exact ⟨_,_,_,_,x,m1⟩
  · exact ⟨_,_,_,_,x,m2⟩
  · exact ⟨_,_,_,_,x,m3⟩
  · exact ⟨_,_,_,_,x,m4⟩
  · exact ⟨_,_,_,_,x,m5⟩
  · exact ⟨_,_,_,_,x,m6⟩
  · exact ⟨_,_,_,_,x,m7⟩

theorem conditional21 (h1 : ¬Marked 6 5 5 6) (h2 : ¬Marked 6 6 5 5)
    (h3 : ¬Marked 7 4 4 7) (h4 : ¬Marked 7 6 4 5)
    {l : List Pt} (h : Cap l) : l.length ≤ 21 := by
  by_contra hn
  obtain ⟨a,b,c,d,t,m⟩ := residual22 h (by omega)
  rcases t with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · exact h1 m
  · exact h2 m
  · exact h3 m
  · exact h4 m
#check conditional21
#print axioms residual22
#print axioms conditional21
end Cap26

namespace Cap26Finite22
open Arc13

def scanList (r : Nat) (f : Pt → List Pt → List (List Pt)) : List Pt → List (List Pt)
  | [] => []
  | x::xs => if xs.length < r then [] else f x xs ++ scanList r f xs

def collect : Nat → List Pt → List Pt → List (List Pt)
  | 0,S,_ => [S]
  | r+1,S,P => scanList r (fun x xs =>
      collect r (x::S) (xs.filter fun y => S.all (good y x))) P

theorem scan_mem {r : Nat} {f : Pt → List Pt → List (List Pt)}
    {P R : List Pt} {x : Pt} {T : List Pt}
    (sub : (x::R).Sublist P) (len : R.length = r)
    (h : ∀ xs, R.Sublist xs → T ∈ f x xs) : T ∈ scanList r f P := by
  induction P with
  | nil => simp at sub
  | cons a P ih =>
    have hlen := sub.length_le
    simp only [List.length_cons] at hlen
    rw [scanList,if_neg (by omega),List.mem_append]
    rcases List.sublist_cons_iff.mp sub with h'|⟨t,e,h'⟩
    · exact Or.inr (ih h')
    · cases e
      exact Or.inl (h P h')

theorem collect_complete {r : Nat} {S P R : List Pt}
    (sub : R.Sublist P) (len : R.length = r)
    (arc : Arc (R.reverse ++ S)) : R.reverse ++ S ∈ collect r S P := by
  induction r generalizing S P R with
  | zero =>
    have h : R = [] := by simpa using len
    subst R
    simp [collect]
  | succ r ih =>
    cases R with
    | nil => simp at len
    | cons x R =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      rw [collect]
      apply scan_mem sub len
      intro xs hr
      simp only [List.reverse_cons,List.append_assoc,List.singleton_append] at arc ⊢
      apply ih _ len arc
      have h : R.filter (fun y => S.all (good y x)) = R := by
        apply List.filter_eq_self.mpr
        intro y hy
        apply List.all_eq_true.mpr
        intro z hz
        exact arc y x z ((List.singleton_sublist.mpr (List.mem_reverse.mpr hy)).append
          ((List.singleton_sublist.mpr hz).cons₂ x))
      exact h ▸ hr.filter (fun y => S.all (good y x))

def candidates (extra : Nat) : List (List Pt) := collect extra frame pool

structure Framed (S : List Pt) (extra : Nat) : Prop where
  nd : S.Nodup
  len : S.length = extra + 4
  inc : frame ⊆ S
  sub : S ⊆ pool ++ frame
  ok : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z → good x y z = true

theorem search_complete {S : List Pt} {extra : Nat} (h : Framed S extra) :
    ∃ T ∈ candidates extra, ∀ x : Pt, x ∈ T ↔ x ∈ S := by
  let R := pool.filter (fun p => decide (p ∈ S))
  have rs : R.Sublist pool := List.filter_sublist
  have nd := (rs.reverse.append (List.Sublist.refl frame)).nodup
    (by decide : (pool.reverse ++ frame).Nodup)
  have eq (x : Pt) : x ∈ R.reverse ++ frame ↔ x ∈ S := by
    simp only [R,List.mem_append,List.mem_reverse,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h' => h'.elim (fun t => t.2) (fun t => h.inc t),
      fun h' => (List.mem_append.mp (h.sub h')).elim (fun t => Or.inl ⟨t,h'⟩) Or.inr⟩
  have ll := Nat.le_antisymm (lenLe nd (fun {x} t => (eq x).mp t))
    (lenLe h.nd (fun {x} t => (eq x).mpr t))
  rw [h.len] at ll
  simp [frame] at ll
  have arc : Arc (R.reverse ++ frame) := by
    intro x y z t
    have hn := t.nodup nd
    simp at hn
    exact h.ok x ((eq x).mp (t.subset (by simp))) y ((eq y).mp (t.subset (by simp)))
      z ((eq z).mp (t.subset (by simp))) hn.1.1 hn.1.2 hn.2
  exact ⟨_,collect_complete rs ll arc,eq⟩

def meet (S T : List Pt) : List Pt := S.filter (fun p => decide (p ∈ T))

theorem meet_len_congr {S T U V : List Pt}
    (hs : S.Nodup) (hu : U.Nodup)
    (hSU : ∀ p : Pt, p ∈ S ↔ p ∈ U)
    (hTV : ∀ p : Pt, p ∈ T ↔ p ∈ V) :
    (meet S T).length = (meet U V).length := by
  have h (p : Pt) : p ∈ meet S T ↔ p ∈ meet U V := by
    simp only [meet,List.mem_filter,decide_eq_true_eq,hSU p,hTV p]
  exact Nat.le_antisymm (lenLe (hs.filter _) (fun {p} hp => (h p).mp hp))
    (lenLe (hu.filter _) (fun {p} hp => (h p).mpr hp))

def zeroPair (left right shared : Nat) : Bool :=
  let Y := candidates right
  (candidates left).all fun S => Y.all fun T => (meet S T).length != shared

set_option maxRecDepth 8192 in
theorem verify_7645 : zeroPair 10 8 7 = true := by native_decide

theorem nodup_candidates {r : Nat} {S : List Pt} (h : S ∈ candidates r) : S.Nodup := by
  have nd : (pool.reverse ++ frame).Nodup := by decide
  have collect_sub {n : Nat} {X P U : List Pt} (h' : U ∈ collect n X P) :
      U.Sublist (P.reverse ++ X) := by
    induction n generalizing X P U with
    | zero =>
      rw [collect] at h'
      have e := List.mem_singleton.mp h'
      subst U
      exact List.sublist_append_right _ _
    | succ n ih =>
      rw [collect] at h'
      have skip {A : List Pt} (h'' : U ∈ scanList n (fun x xs =>
          collect n (x::X) (xs.filter fun y => X.all (good y x))) A) :
          U.Sublist (A.reverse ++ X) := by
        induction A with
        | nil => simp [scanList] at h''
        | cons x xs jh =>
          simp only [scanList] at h''
          split at h''
          · simp at h''
          · rcases List.mem_append.mp h'' with h'' | h''
            · have g := ih h''
              simpa using g.trans
                (((List.filter_sublist : List.Sublist (xs.filter (fun y => X.all (good y x))) xs).reverse).append
                  (List.Sublist.refl (x::X)))
            · have g := jh h''
              simpa using g.trans ((List.Sublist.refl xs.reverse).append
                (List.sublist_cons_self x X))
      exact skip h'
  exact (collect_sub h).nodup nd

theorem zeroPair_sound {i j k : Nat} (h : zeroPair i j k = true)
    {S T : List Pt} (s : Framed S i) (t : Framed T j) : (meet S T).length ≠ k := by
  obtain ⟨U,hu,hSU⟩ := search_complete s
  obtain ⟨V,hv,hTV⟩ := search_complete t
  have hc := meet_len_congr (nodup_candidates hu) s.nd hSU hTV
  have h' := List.all_eq_true.mp (List.all_eq_true.mp h U hu) V hv
  rw [← hc]
  exact bne_iff_ne.mp h'

structure Marked (S : List Pt) (extra : Nat) (direction : Pt) : Prop where
  arc : Framed S extra
  mark : direction ∈ S
  outsideFrame : direction ∉ frame

theorem reject_7645 {X Y : List Pt} {i j : Pt}
    (hx : Marked X 10 i) (hy : Marked Y 8 j) : (meet X Y).length ≠ 7 :=
  zeroPair_sound verify_7645 hx.arc hy.arc

#print axioms collect_complete
#print axioms search_complete
#print axioms verify_7645
#print axioms reject_7645
end Cap26Finite22
namespace Mod26Joint
open Mod26Frame Mod26Bridge Cap26Finite22
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
theorem make_framed {S : Finset P} {n : Nat} (hs : ArcS S) (hl : S.card = n+4)
    (hf : HasFrame S)
    (hc : ∀ q ∈ S, q = e1 ∨ q = e2 ∨ q = e3 ∨ q = one ∨
      ∃ x y, q = chart x y ∧ admissible x y) :
    Framed (S.toList.map enc) n := by
  refine ⟨(Finset.nodup_toList _).map enc_inj,by simpa using hl,?_,?_,?_⟩
  · rw [← encAxes]
    apply List.map_subset
    simpa [HasFrame] using hf
  · intro t ht
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
    rcases hc _ (Finset.mem_toList.mp hq) with rfl|rfl|rfl|rfl|⟨x,y,rfl,hxy⟩
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_left _ (poolChart hxy)
  · intro x hx y hy z hz hxy hxz hyz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hz
    apply goodCast
    rw [invEnc,invEnc,invEnc]
    exact hs _ (Finset.mem_toList.mp ha) _ (Finset.mem_toList.mp hb) _ (Finset.mem_toList.mp hc)
      (mt (congrArg enc) hxy) (mt (congrArg enc) hxz) (mt (congrArg enc) hyz)

theorem rejectFive {S T : Finset P} (hs : ArcS S) (ht : ArcS T)
    (hsn : S.card = 14) (htn : T.card = 12) (hU : (S ∩ T).card = 7)
    (canon : ∀ p ∈ S ∪ T, Canon p)
    {a b c d p : P} (hs₅ : [a,b,c,d,p] ⊆ S.toList) (ht₅ : [a,b,c,d,p] ⊆ T.toList)
    (hd₅ : [a,b,c,d,p].Nodup) : False := by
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
  have fs (q) (hq : q ∈ S) : Canon q := canon q (Finset.mem_union_left _ hq)
  have ft (q) (hq : q ∈ T) : Canon q := canon q (Finset.mem_union_right _ hq)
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
  have excl : f p ≠ e1 ∧ f p ≠ e2 ∧ f p ≠ e3 ∧ f p ≠ one := by
    refine ⟨?_,?_,?_,?_⟩
    · intro e; exact nd.1.2.2.2 (hinj (fs p hp) (fs a ha) (e.trans fi.1.symm)).symm
    · intro e; exact nd.2.1.2.2 (hinj (fs p hp) (fs b hb) (e.trans fi.2.1.symm)).symm
    · intro e; exact nd.2.2.1.2 (hinj (fs p hp) (fs c hc) (e.trans fi.2.2.1.symm)).symm
    · intro e; exact nd.2.2.2 (hinj (fs p hp) (fs d hd) (e.trans fi.2.2.2.symm)).symm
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
  have hX := make_framed (n:=10) (tf S hs fs) (by rw [card S fs,hsn]) (has S hs₅) (cover S hs fs hs₅)
  have hY := make_framed (n:=8) (tf T ht ft) (by rw [card T ft,htn]) (has T ht₅) (cover T ht ft ht₅)
  apply zeroPair_sound verify_7645 hX hY
  have ndm := hX.nd.filter (fun p => decide (p ∈ (T.image f).toList.map enc))
  refine (List.toFinset_card_of_nodup ndm).symm.trans ?_
  have eq : (meet ((S.image f).toList.map enc) ((T.image f).toList.map enc)).toFinset =
      ((S ∩ T).image f).image enc := by
    ext q
    simp only [meet,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,List.mem_map,
      Finset.mem_toList,Finset.mem_image,Finset.mem_inter]
    constructor
    · rintro ⟨⟨_,⟨u,hu,rfl⟩,rfl⟩,_,⟨v,hv,rfl⟩,e⟩
      have ev := hinj (ft v hv) (fs u hu) (enc_inj e)
      subst v
      exact ⟨_,⟨u,⟨hu,hv⟩,rfl⟩,rfl⟩
    · rintro ⟨_,⟨u,⟨hu,hv⟩,rfl⟩,rfl⟩
      exact ⟨⟨_,⟨u,hu,rfl⟩,rfl⟩,_,⟨u,hv,rfl⟩,rfl⟩
  exact (congrArg Finset.card eq).trans ((Finset.card_image_of_injective _ enc_inj).trans
    ((card _ (fun x hx => fs x (Finset.mem_inter.mp hx).1)).trans hU))
theorem rejectCard {S T : Finset P} (hs : ArcS S) (ht : ArcS T)
    (hsn : S.card = 14) (htn : T.card = 12) (hU : (S ∩ T).card = 7)
     (canon : ∀ p ∈ S ∪ T, Canon p) : False := by
  have hI : 5 ≤ (S ∩ T).card := by omega
  obtain ⟨W,hW,nW⟩ := Finset.exists_subset_card_eq hI
  have len : W.toList.length = 5 := by simpa using nW
  have five (l : List P) (h : l.length = 5) :
      ∃ a b c d p : P, l = [a,b,c,d,p] := by
    rcases l with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨p,t⟩⟩⟩⟩⟩ <;> simp_all
  obtain ⟨a,b,c,d,p,e⟩ := five _ len
  have hnd := Finset.nodup_toList W
  rw [e] at hnd
  exact rejectFive hs ht hsn htn hU canon
    (fun {q} hq => Finset.mem_toList.mpr
      (Finset.mem_inter.mp (hW (Finset.mem_toList.mp (e.symm ▸ hq)))).1)
    (fun {q} hq => Finset.mem_toList.mpr
      (Finset.mem_inter.mp (hW (Finset.mem_toList.mp (e.symm ▸ hq)))).2) hnd


end Mod26Joint

namespace Cap26
open Mod26Frame Mod26Bridge Mod26Joint Finset
theorem impossible7645 : ¬ Marked 7 6 4 5 := by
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

theorem boundThree (h1 : ¬Marked 6 5 5 6) (h2 : ¬Marked 6 6 5 5)
    (h3 : ¬Marked 7 4 4 7) {l : List Pt} (h : Cap l) : l.length ≤ 21 :=
  conditional21 h1 h2 h3 impossible7645 h
#check boundThree
#print axioms impossible7645
#print axioms boundThree
end Cap26
