import Residual
namespace Mod26Joint
open Mod26Frame Mod26Bridge Cap26Finite22
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
def Delta (S T : List Arc13.Pt) (x : Arc13.Pt) := (x ∈ S ∧ x ∉ T) ∨ (x ∈ T ∧ x ∉ S)
def FiniteStop := ∀ X Y, Framed X 8 → Framed Y 8 → (meet X Y).length = 6 → ∀ i : Arc13.Pt,
  (∀ x, Delta X Y x → x ≠ i → ∀ y, Delta X Y y → y ≠ i → ∀ z, Delta X Y z → z ≠ i →
    x ≠ y → x ≠ z → y ≠ z → Arc13.good x y z = true) → False
def Diff (S T : Finset P) (x : P) := (x ∈ S ∧ x ∉ T) ∨ (x ∈ T ∧ x ∉ S)
theorem sameFive (stop : FiniteStop) {S T : Finset P} {i : P}
    (rest : ∀ x, Diff S T x → x ≠ i → ∀ y, Diff S T y → y ≠ i → ∀ z, Diff S T z → z ≠ i →
      x ≠ y → x ≠ z → y ≠ z → det x y z ≠ 0) (hs : ArcS S) (ht : ArcS T)
    (hsn : S.card = 12) (htn : T.card = 12) (hU : (S ∩ T).card = 6)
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
  have hX := make_framed (n:=8) (tf S hs fs) (by rw [card S fs,hsn]) (has S hs₅) (cover S hs fs hs₅)
  have hY := make_framed (n:=8) (tf T ht ft) (by rw [card T ft,htn]) (has T ht₅) (cover T ht ft ht₅)
  have hm : (meet ((S.image f).toList.map enc) ((T.image f).toList.map enc)).length = 6 := by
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
  apply stop _ _ hX hY hm (enc (f i))
  have back {q : Arc13.Pt}
      (h : Delta ((S.image f).toList.map enc) ((T.image f).toList.map enc) q)
      (ne : q ≠ enc (f i)) : ∃ u, Diff S T u ∧ u ≠ i ∧ Canon u ∧ enc (f u) = q := by
    rcases h with ⟨h,h'⟩|⟨h,h'⟩
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp hr)
      exact ⟨u,.inl ⟨hu,fun ht => h' (List.mem_map_of_mem (Finset.mem_toList.mpr (mem T ht)))⟩,
        fun e => ne (congrArg (fun x => enc (f x)) e),fs u hu,rfl⟩
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp hr)
      exact ⟨u,.inr ⟨hu,fun hs => h' (List.mem_map_of_mem (Finset.mem_toList.mpr (mem S hs)))⟩,
        fun e => ne (congrArg (fun x => enc (f x)) e),ft u hu,rfl⟩
  intro x hx nx y hy ny z hz nz xy xz yz
  obtain ⟨u,hu,nu,cu,rfl⟩ := back hx nx
  obtain ⟨v,hv,nv,cv,rfl⟩ := back hy ny
  obtain ⟨w,hw,nw,cw,rfl⟩ := back hz nz
  apply goodCast
  rw [invEnc,invEnc,invEnc]
  apply (det_tr h₀ h₁ h₂ h₃ (canon_nonzero cu) (canon_nonzero cv) (canon_nonzero cw)).mpr
  exact rest u hu nu v hv nv w hw nw (mt (congrArg (fun x => enc (f x))) xy)
    (mt (congrArg (fun x => enc (f x))) xz) (mt (congrArg (fun x => enc (f x))) yz)
theorem sameCard (stop : FiniteStop) {S T : Finset P} {i : P}
    (rest : ∀ x, Diff S T x → x ≠ i → ∀ y, Diff S T y → y ≠ i → ∀ z, Diff S T z → z ≠ i →
      x ≠ y → x ≠ z → y ≠ z → det x y z ≠ 0) (hs : ArcS S) (ht : ArcS T)
    (hsn : S.card = 12) (htn : T.card = 12) (hU : (S ∩ T).card = 6)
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
  exact sameFive stop rest hs ht hsn htn hU canon
    (fun {q} hq => Finset.mem_toList.mpr
      (Finset.mem_inter.mp (hW (Finset.mem_toList.mp (e.symm ▸ hq)))).1)
    (fun {q} hq => Finset.mem_toList.mpr
      (Finset.mem_inter.mp (hW (Finset.mem_toList.mp (e.symm ▸ hq)))).2) hnd



end Mod26Joint

namespace Cap26
open Mod26Frame Mod26Bridge Mod26Joint Finset
theorem plainArc {S : Finset P} {i : P} (h : Arc (insert i S)) : Arc S :=
  fun x hx y hy z hz => h x (mem_insert_of_mem hx) y (mem_insert_of_mem hy) z (mem_insert_of_mem hz)

theorem cutPair {A B C : Finset P} {i : P}
    (fa : Affine A) (fb : Affine B) (fc : Affine C)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C)
    (ci : i=e1 ∨ i=e2)
    (s : Arc (A ∪ B)) (t : Arc (insert i (A ∪ C)))
    (size : (A.card = 7 ∧ B.card = 7 ∧ C.card = 4) ∨
      (A.card = 6 ∧ B.card = 6 ∧ C.card = 5 ∧ FiniteStop ∧ Arc (B ∪ C))) : False := by
  have off {X : Finset P} (fx : Affine X) : i ∉ X := by
    intro h
    obtain ⟨a,he⟩ := fx i h
    have bad : (1:F) ≠ 0 := by decide
    rcases ci with e|e <;> exact bad (congrArg P.z (he.symm.trans e))
  have ni := off (faUnion fa fc)
  have n := off (faUnion fa fb)
  have eq : (A ∪ B) ∩ insert i (A ∪ C) = A := by
    ext p
    constructor
    · intro hp
      obtain ⟨u,v⟩ := mem_inter.mp hp
      rcases mem_insert.mp v with rfl|v
      · exact (n u).elim
      rcases mem_union.mp u with a|b
      · exact a
      exact (mem_union.mp v).resolve_right (disjoint_left.mp bc b)
    · intro h
      exact mem_inter.mpr ⟨mem_union_left _ h,mem_insert_of_mem (mem_union_left _ h)⟩
  have canon : ∀ p ∈ (A ∪ B) ∪ insert i (A ∪ C), Canon p := by
    intro p hp
    rcases mem_union.mp hp with u|u
    · obtain ⟨x,rfl⟩ := faUnion fa fb p u
      exact .inl rfl
    rcases mem_insert.mp u with rfl|v
    · exact .inr ci
    obtain ⟨x,rfl⟩ := faUnion fa fc p v
    exact .inl rfl
  rcases size with ⟨na,nb,nc⟩|⟨na,nb,nc,stop,arc⟩
  · exact rejectCard s t (by rw [card_union_of_disjoint ab,na,nb])
      (by rw [card_insert_of_notMem ni,card_union_of_disjoint ac,na,nc]) (by rw [eq,na]) canon
  have sub (x : P) (h : Diff (A ∪ B) (insert i (A ∪ C)) x) (ne : x ≠ i) : x ∈ B ∪ C := by
    rcases h with ⟨u,v⟩|⟨u,v⟩
    · exact mem_union_left _ ((mem_union.mp u).resolve_left
        (fun a => v (mem_insert_of_mem (mem_union_left _ a))))
    · exact mem_union_right _ ((mem_union.mp ((mem_insert.mp u).resolve_left ne)).resolve_left
        (fun a => v (mem_union_left _ a)))
  exact sameCard (i:=i) stop (fun x hx nx y hy ny z hz nz =>
    arc x (sub x hx nx) y (sub y hy ny) z (sub z hz nz)) s t
    (by rw [card_union_of_disjoint ab,na,nb])
    (by rw [card_insert_of_notMem ni,card_union_of_disjoint ac,na,nc]) (by rw [eq,na]) canon

theorem impossible7447 : ¬Marked 7 4 4 7 := by
  rintro ⟨A,B,C,D,i,j,na,nb,nc,nd,fa,fb,fc,fd,ab,ac,ad,bc,bd,cd,ij,s,t,u,_⟩
  have ci : i=e1 ∨ i=e2 := by rcases ij with h|h; exact Or.inr h.1; exact Or.inl h.1
  exact cutPair fa fd fb ad ab bd.symm ci u s (.inl ⟨na,nd,nb⟩)

theorem last21 (stop : FiniteStop) {l : List Pt} (h : Cap l) : l.length ≤ 21 := by
  apply boundThree _ _ impossible7447 h
  · rintro ⟨A,B,C,D,i,j,na,nb,nc,nd,fa,fb,fc,fd,ab,ac,ad,bc,bd,cd,ij,s,t,u,v,w,_⟩
    have ci : i=e1 ∨ i=e2 := by rcases ij with h|h; exact Or.inr h.1; exact Or.inl h.1
    have r : Arc (D ∪ B) := by rw [Finset.union_comm]; exact plainArc w
    exact cutPair fa fd fb ad ab bd.symm ci u s (.inr ⟨na,nd,nb,stop,r⟩)
  · rintro ⟨A,B,C,D,i,j,na,nb,nc,nd,fa,fb,fc,fd,ab,ac,ad,bc,bd,cd,ij,s,t,u,v,_⟩
    have cj : j=e1 ∨ j=e2 := by rcases ij with h|h; exact Or.inl h.2; exact Or.inr h.2
    exact cutPair fa fb fc ab ac bc cj (plainArc s) t (.inr ⟨na,nb,nc,stop,v⟩)
#check last21
#print axioms impossible7447
#print axioms last21
end Cap26

namespace Cap26Finite22
open Arc13

theorem reject_14_12_share7 {X Y : List Pt} (hx : Framed X 10) (hy : Framed Y 8) :
    (meet X Y).length ≠ 7 := zeroPair_sound verify_7645 hx hy

def symdiff (S T : List Pt) : List Pt :=
  S.filter (fun p => decide (p ∉ T)) ++ T.filter (fun p => decide (p ∉ S))

def triples (L : List Pt) : List (List Pt) :=
  L.flatMap fun a => L.flatMap fun b =>
    (L.filter fun c => (a != b) && (a != c) && (b != c) && !good a b c).map
      fun c => [a,b,c]

def disjointB (A B : List Pt) : Bool := A.all fun p => decide (p ∉ B)

def hasTwo (L : List Pt) : Bool :=
  let B := triples L
  B.any fun t => B.any fun u => disjointB t u

def ColTriple (t L : List Pt) : Prop :=
  ∃ a b c : Pt, t = [a,b,c] ∧ a ∈ L ∧ b ∈ L ∧ c ∈ L ∧
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ good a b c = false

theorem triples_sound {L t : List Pt} (h : t ∈ triples L) : ColTriple t L := by
  obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp h
  obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp h
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h
  have e := List.mem_filter.mp hc
  simp only [Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true'] at e
  exact ⟨a,b,c,rfl,ha,hb,e.1,e.2.1.1.1,e.2.1.1.2,e.2.1.2,e.2.2⟩

theorem two_sound {L : List Pt} (h : hasTwo L = true) :
    ∃ t u, ColTriple t L ∧ ColTriple u L ∧ ∀ p ∈ t, p ∉ u := by
  obtain ⟨t,ht,h⟩ := List.any_eq_true.mp h
  obtain ⟨u,hu,h⟩ := List.any_eq_true.mp h
  exact ⟨t,u,triples_sound ht,triples_sound hu,
    fun p hp => of_decide_eq_true (List.all_eq_true.mp h p hp)⟩

def verifyTwo : Bool :=
  let C := candidates 8
  C.all fun S => C.all fun T => ((meet S T).length != 6) || hasTwo (symdiff S T)

set_option maxRecDepth 8192 in
theorem verify_12_12 : verifyTwo = true := by native_decide

theorem share6_two {S T : List Pt} (hs : Framed S 8) (ht : Framed T 8)
    (hh : (meet S T).length = 6) :
    ∃ t u, ColTriple t (symdiff S T) ∧ ColTriple u (symdiff S T) ∧ ∀ p ∈ t, p ∉ u := by
  obtain ⟨U,hu,eu⟩ := search_complete hs
  obtain ⟨V,hv,ev⟩ := search_complete ht
  have hlen := meet_len_congr (nodup_candidates hu) hs.nd eu ev
  have hc := List.all_eq_true.mp (List.all_eq_true.mp verify_12_12 U hu) V hv
  rw [hlen,hh] at hc
  have ht' : hasTwo (symdiff U V) = true := by simpa using hc
  obtain ⟨a,b,ha,hb,hab⟩ := two_sound ht'
  have hm (p : Pt) : p ∈ symdiff U V ↔ p ∈ symdiff S T := by
    simp [symdiff,eu p,ev p]
  have lift {w : List Pt} (h : ColTriple w (symdiff U V)) : ColTriple w (symdiff S T) := by
    obtain ⟨x,y,z,e,hx,hy,hz,hxy,hxz,hyz,g⟩ := h
    exact ⟨x,y,z,e,(hm x).mp hx,(hm y).mp hy,(hm z).mp hz,hxy,hxz,hyz,g⟩
  exact ⟨a,b,lift ha,lift hb,hab⟩

#print axioms reject_14_12_share7
#print axioms share6_two
end Cap26Finite22
namespace Mod26Joint
open Arc13 Cap26Finite22
theorem viaC05 : FiniteStop := by
  intro X Y hx hy hm i arc
  obtain ⟨t,u,ht,hu,dis⟩ := share6_two hx hy hm
  have sub {x : Pt} (h : x ∈ symdiff X Y) : Delta X Y x := by
    simpa only [Delta,symdiff,List.mem_append,List.mem_filter,decide_eq_true_eq] using h
  have hits {L : List Pt} (hh : ColTriple L (symdiff X Y)) : i ∈ L := by
    obtain ⟨x,y,z,rfl,hx',hy',hz',xy,xz,yz,bad⟩ := hh
    by_contra hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    have g := arc x (sub hx') (fun e => hi (.inl e.symm))
      y (sub hy') (fun e => hi (.inr (.inl e.symm)))
      z (sub hz') (fun e => hi (.inr (.inr e.symm))) xy xz yz
    exact Bool.false_ne_true (bad.symm.trans g)
  exact dis i (hits ht) (hits hu)
end Mod26Joint

namespace Cap26
theorem permutation_cap_le21 {l : List Pt} (h : Cap l) : l.length ≤ 21 :=
  last21 Mod26Joint.viaC05 h
#print Cap
#check permutation_cap_le21
#print axioms Mod26Joint.viaC05
#print axioms permutation_cap_le21
end Cap26
