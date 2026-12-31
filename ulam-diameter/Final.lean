import Mathlib.Tactic.Ring
import Check326
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
namespace P007
theorem falling_half_aux (n k : ℕ) (hk : k ≤ n) :
    n*n^k ≤ n*n.descFactorial k + k^2*n^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := Nat.mul_le_mul_right n (ih (by omega))
    have sub : n-k+k=n := Nat.sub_add_cancel (by omega)
    have loss := Nat.mul_le_mul_left (n*k) (Nat.descFactorial_le_pow n k)
    have id := congrArg (fun a => n*n.descFactorial k*a) sub
    rw [Nat.descFactorial_succ,pow_succ n]
    nlinarith only [h,loss,id,Nat.zero_le (k*n^k*n),Nat.zero_le (n^k*n)]

theorem large_strict326 {n d s : ℕ} (I : Input n d) (hm : M I = d+s)
    (hs : 0<s) (threshold : 500000*d^4<n) :
    I.F.card < n.descFactorial d := by
  have pos := I.range.1
  have dn := I.range.2
  have ss : s ≤ d := by have := M_le I; omega
  let b := (500*d^2)^2
  have bn : 2*b<n := by dsimp [b]; nlinarith only [threshold]
  have a := count326 I hm
  rw [pow_mul] at a
  have pw : 2*b^s < n^s := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s≠0)
    rw [pow_succ,pow_succ]
    have m := Nat.pow_le_pow_left (show b≤n by omega) j
    have h := Nat.mul_lt_mul_of_pos_left bn (Nat.pow_pos (by omega : 0<n) (n:=j))
    nlinarith only [h,Nat.mul_le_mul_right (2*b) m]
  have mul := Nat.mul_lt_mul_of_pos_right pw (Nat.pow_pos (by omega : 0<n) (n:=d-s))
  rw [← pow_add, Nat.add_sub_of_le ss] at mul
  have small : 2*I.F.card < n^d := by change I.F.card ≤ b^s*_ at a; nlinarith only [a,mul]
  have sq : 2*d^2<n := by
    have h := Nat.pow_le_pow_right (by omega : 0<d) (by decide : 2≤4)
    omega
  have aux := falling_half_aux n d dn.le
  by_contra! bad
  have le := Nat.mul_le_mul_left n bad
  have h := Nat.mul_lt_mul_of_pos_left small (by omega : 0<n)
  have h' := Nat.mul_lt_mul_of_pos_right sq (Nat.pow_pos (by omega : 0<n) (n:=d))
  nlinarith only [le,h,h',aux]
#print axioms large_strict326
end P007
namespace P007
theorem zero_value {n : ℕ} {v : Center n} {x : Word n} (hx : value v x = 0) :
    cut v.C x = v.pi := by
  obtain ⟨E,hE,align⟩ := optimal (cut v.C x) v.pi
  change dist (cut v.C x) v.pi = 0 at hx
  have : E = ∅ := Finset.card_eq_zero.mp (hE.trans hx)
  simpa [this,cut] using align

theorem small_class {n d : ℕ} (I : Input n d) (hm : M I ≤ d)
    (positive : ∀ v r, Worst I v r → v.C.card+2*r=M I → 0<r →
      I.F.card < n.descFactorial d)
    (cylinder : ∀ v : Center n, ∃ S : Finset (Word n),
      (∀ x, x ∈ S ↔ OrderOn ∅ x ∧ cut v.C x = v.pi) ∧
      S.card = n.descFactorial v.C.card) :
    I.F.card ≤ n.descFactorial d ∧
    (I.F.card = n.descFactorial d → ∃ v : Center n, v.C.card = d ∧
      ∀ x, x ∈ I.F ↔ OrderOn ∅ x ∧ cut v.C x = v.pi) := by
  classical
  obtain ⟨v,r,hw,cost⟩ : Cost I (M I) := Nat.find_spec (someCost I)
  by_cases hr : 0<r
  · have lt := positive v r hw cost hr
    exact ⟨lt.le,fun eq => False.elim (lt.ne eq)⟩
  have rz : r=0 := by omega
  subst r
  obtain ⟨_,_,_,mx⟩ := hw
  obtain ⟨S,mem,sz⟩ := cylinder v
  have sub : I.F ⊆ S := fun x hx => (mem x).mpr ⟨I.perm x hx,zero_value (by have := mx x hx; omega)⟩
  have cd : v.C.card ≤ d := by omega
  have dn := I.range.2
  have mono : ∀ i, i ≤ d → n.descFactorial v.C.card ≤ n.descFactorial i ∨ i < v.C.card := by
    intro i hi
    by_cases h : i < v.C.card
    · exact Or.inr h
    · left
      have hle : v.C.card ≤ i := by omega
      induction i, hle using Nat.le_induction with
      | base => exact Nat.le_refl _
      | succ j hj ih =>
        have ih' := ih (by omega) (by omega)
        rw [Nat.descFactorial_succ]
        exact ih'.trans (Nat.le_mul_of_pos_left _ (by omega))
  have cap := Finset.card_le_card sub
  have bound := (mono d (by omega)).resolve_right (by omega)
  refine ⟨by omega,?_⟩
  intro eq
  have ceq : v.C.card = d := by
    by_contra! ne
    have dp : 0<d := by omega
    have pred := (mono (d-1) (by omega)).resolve_right (by omega)
    have nz : 0 < n.descFactorial (d-1) := Nat.descFactorial_pos.mpr (by omega)
    have id := Nat.descFactorial_succ n (d-1)
    rw [show d-1+1=d by omega] at id
    have more : 1 < n-(d-1) := by omega
    have lt := Nat.mul_lt_mul_of_pos_right more nz
    simp only [Nat.one_mul] at lt
    omega
  have same := Finset.eq_of_subset_of_card_le sub (by omega)
  exact ⟨v,ceq,by simpa only [same] using mem⟩
#print axioms small_class
end P007


namespace P007
namespace Cyl
variable {n : ℕ}

theorem olen {B : Labels n} {x : Word n} (h : OrderOn B x) :
    x.length = n - B.card := by
  have e : x.toFinset = Finset.univ \ B := by ext a; simp [h.2]
  rw [← List.toFinset_card_of_nodup h.1,e,Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  simp

def put (a : Fin n) (p : Word n × ℕ) := p.1.take p.2 ++ a :: p.1.drop p.2

theorem pair_cut {a : Fin n} (u v : Word n) (hu : a ∉ u) (hv : a ∉ v) :
    cut {a} (u ++ a :: v) = u ++ v := by
  have clean (l : Word n) (hl : a ∉ l) : cut {a} l = l := by
    apply List.filter_eq_self.mpr
    intro y hy
    have ne : y ≠ a := by intro e; exact hl (e ▸ hy)
    simp [ne]
  have h : cut {a} (u ++ a :: v) = cut {a} u ++ cut {a} v := by simp [cut]
  rw [h,clean u hu,clean v hv]

theorem put_ok {a : Fin n} {B : Labels n} (ha : a ∉ B)
    {x : Word n} (hx : OrderOn (insert a B) x) {i : ℕ} (hi : i ≤ x.length) :
    OrderOn B (put a (x,i)) ∧ cut {a} (put a (x,i)) = x ∧ (put a (x,i)).idxOf a = i := by
  have ax : a ∉ x := by simp [hx.2]
  have hn : a ∉ x.take i ∧ a ∉ x.drop i := by
    have h : a ∉ x.take i ++ x.drop i := by simpa using ax
    exact ⟨fun i => h (List.mem_append_left _ i),fun i => h (List.mem_append_right _ i)⟩
  have p : (put a (x,i)).Perm (a::x) := by
    apply List.Perm.trans List.perm_middle
    simp
  refine ⟨⟨p.symm.nodup (List.nodup_cons.mpr ⟨ax,hx.1⟩),?_⟩,?_,?_⟩
  · intro y
    rw [p.mem_iff,List.mem_cons,hx.2]
    by_cases h : y = a <;> simp [h,ha]
  · dsimp [put]; rw [pair_cut _ _ hn.1 hn.2,List.take_append_drop]
  · simp [put,List.idxOf_append,hn.1,Nat.min_eq_left hi]

theorem restore {a : Fin n} {x : Word n} (hx : x.Nodup) (ha : a ∈ x) :
    put a (cut {a} x,x.idxOf a) = x ∧ x.idxOf a ≤ (cut {a} x).length := by
  obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp ha
  have hu : a ∉ u := fun he => (List.pairwise_append.mp hx).2.2 a he a (by simp) rfl
  have hv := (List.nodup_cons.mp (List.pairwise_append.mp hx).2.1).1
  rw [pair_cut _ _ hu hv,show (u++a::v).idxOf a = u.length by simp [List.idxOf_append,hu]]
  simp [put]

theorem count (C B : Labels n) (π : Word n)
    (dis : ∀ a ∈ C, a ∉ B) (hp : OrderOn (B ∪ C) π) :
    ∃ S : Finset (Word n), (∀ x, x ∈ S ↔ OrderOn B x ∧ cut C x = π) ∧
      S.card = (n-B.card).descFactorial C.card := by
  induction C using Finset.induction_on generalizing B with
  | empty =>
    rw [Finset.union_empty] at hp
    refine ⟨{π},?_,by simp⟩
    intro x
    simp [cut]
    exact fun h => h.symm ▸ hp
  | @insert a C ac ih =>
    have ab := dis a (by simp)
    have dis' : ∀ y ∈ C, y ∉ insert a B := by
      intro y hy
      have neq : y ≠ a := by intro h; exact ac (h ▸ hy)
      simp [neq,dis y (by simp [hy])]
    have eq : insert a B ∪ C = B ∪ insert a C := by ext y; simp
    obtain ⟨S,mem,sz⟩ := ih (insert a B) dis' (eq.symm ▸ hp)
    let J := Finset.range (n-B.card)
    have small : B.card+1 ≤ n := by
      have h := Finset.card_le_univ (insert a B)
      simpa [ab] using h
    have ok (p : Word n × ℕ) (h : p ∈ S ×ˢ J) :
        OrderOn B (put a p) ∧ cut {a} (put a p) = p.1 ∧ (put a p).idxOf a = p.2 := by
      obtain ⟨hx,hi⟩ := Finset.mem_product.mp h
      have hx' := ((mem _).mp hx).1
      apply put_ok ab hx'
      rw [olen hx',Finset.card_insert_of_notMem ab]
      have := Finset.mem_range.mp hi
      omega
    have inj : Set.InjOn (put a) ↑(S ×ˢ J) := by
      intro p h q g e
      have b := ok p h
      rw [e] at b
      exact Prod.ext (b.2.1.symm.trans (ok q g).2.1) (b.2.2.symm.trans (ok q g).2.2)
    have cc (x : Word n) : cut C (cut {a} x) = cut (insert a C) x := by
      rw [twice,Finset.singleton_union]
    refine ⟨(S ×ˢ J).image (put a),?_,?_⟩
    · intro x
      rw [Finset.mem_image]
      constructor
      · rintro ⟨p,h,rfl⟩
        have b := ok p h
        refine ⟨b.1,?_⟩
        rw [← cc,b.2.1]
        exact ((mem _).mp (Finset.mem_product.mp h).1).2
      · rintro ⟨hx,he⟩
        have ha := (hx.2 a).mpr ab
        obtain ⟨r,i⟩ := restore hx.1 ha
        have hy : OrderOn (insert a B) (cut {a} x) := by
          simpa [Finset.union_comm] using cut_order hx {a}
        refine ⟨(cut {a} x,x.idxOf a),Finset.mem_product.mpr
          ⟨(mem _).mpr ⟨hy,(cc x).trans he⟩,Finset.mem_range.mpr ?_⟩,r⟩
        rw [olen hy,Finset.card_insert_of_notMem ab] at i
        dsimp
        omega
    · rw [Finset.card_image_of_injOn inj,Finset.card_product,sz,Finset.card_insert_of_notMem ac,
        Finset.card_insert_of_notMem ab,Finset.card_range]
      rw [show n-B.card = (n-(B.card+1))+1 by omega,Nat.succ_descFactorial_succ,Nat.mul_comm]
end Cyl

theorem cylinder_card {n : ℕ} (v : Center n) :
    ∃ S : Finset (Word n), (∀ x, x ∈ S ↔ OrderOn ∅ x ∧ cut v.C x = v.pi) ∧
      S.card = n.descFactorial v.C.card := by
  simpa using Cyl.count v.C ∅ v.pi (by simp) (by simpa using v.valid)

theorem cylinder_diameter {n : ℕ} (v : Center n) {x y : Word n}
    (hx : cut v.C x = v.pi) (hy : cut v.C y = v.pi) :
    dist x y ≤ v.C.card := dle v.C (hx.trans hy.symm)

theorem cylinder_reverse {n d : ℕ} (I : Input n d) (v : Center n)
    (cd : v.C.card = d)
    (full : ∀ x, x ∈ I.F ↔ OrderOn ∅ x ∧ cut v.C x = v.pi) :
    I.F.card = n.descFactorial d ∧ M I ≤ d := by
  obtain ⟨S,mem,sz⟩ := cylinder_card v
  have eq : I.F = S := Finset.ext (fun x => (full x).trans (mem x).symm)
  have zero (x : Word n) (hx : x ∈ I.F) : value v x = 0 := by
    unfold value
    rw [((full x).mp hx).2]
    exact Nat.eq_zero_of_le_zero (dle (∅ : Labels n) rfl)
  obtain ⟨x,hx⟩ := I.ne
  have hw : Worst I v 0 := ⟨x,hx,zero x hx,fun y hy => (zero y hy).le⟩
  exact ⟨by rw [eq,sz,cd],by simpa [cd] using minimal I hw⟩

theorem cylinder_realized {n d : ℕ} (v : Center n)
    (cd : v.C.card = d) (hd : 1 ≤ d) (dn : d < n) :
    ∃ I : Input n d, (∀ x, x ∈ I.F ↔ OrderOn ∅ x ∧ cut v.C x = v.pi) ∧
      I.F.card = n.descFactorial d ∧ M I ≤ d := by
  obtain ⟨S,mem,sz⟩ := cylinder_card v
  have pos : 0 < S.card := by rw [sz,cd]; exact Nat.descFactorial_pos.mpr dn.le
  let I : Input n d :=
    ⟨S,Finset.card_pos.mp pos,⟨hd,dn⟩,fun x hx => ((mem x).mp hx).1,
      fun x hx y hy => (cylinder_diameter v ((mem x).mp hx).2 ((mem y).mp hy).2).trans cd.le⟩
  exact ⟨I,mem,cylinder_reverse I v cd mem⟩

theorem small_class_iff {n d : ℕ} (I : Input n d) (hm : M I ≤ d)
    (positive : ∀ v r, Worst I v r → v.C.card+2*r=M I → 0<r →
      I.F.card < n.descFactorial d) :
    I.F.card ≤ n.descFactorial d ∧
    (I.F.card = n.descFactorial d ↔ ∃ v : Center n, v.C.card = d ∧
      ∀ x, x ∈ I.F ↔ OrderOn ∅ x ∧ cut v.C x = v.pi) := by
  obtain ⟨cap,fwd⟩ := small_class I hm positive cylinder_card
  exact ⟨cap,fwd,fun ⟨v,hv,mem⟩ => (cylinder_reverse I v hv mem).1⟩
end P007

#print axioms P007.Cyl.count
#print axioms P007.cylinder_card
#print axioms P007.cylinder_diameter
#print axioms P007.cylinder_reverse
#print axioms P007.cylinder_realized
#print axioms P007.small_class_iff

namespace P007
open Classical
variable {n d : ℕ}
theorem coarseCyl (I : Input n d) (A : Labels n) (pi : Word n)
    (F : Finset (Word n)) (sub : F ⊆ I.F) (fix : ∀ x ∈ F, cut A x = pi)
    (pos : 0 < A.card) : F.card ≤ n^A.card := by
  have nd : (F.toList.map raw).Nodup :=
    F.nodup_toList.map (List.map_injective_iff.mpr Fin.val_injective)
  have b := Leaf59.leaf n A.card 0 A.card 0 0 0 (F.toList.map raw)
    (Leaf59.restore (fun _ => 0) (raw pi) (ids A)) nd pos (by omega) (by omega) (by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
      have f := Finset.mem_toList.mp hx
      have perm := I.perm x (sub f)
      have allx : ∀ a : Fin n, a ∈ x := fun a => (perm.2 a).mpr (by simp)
      have xu : x.toFinset = Finset.univ := by ext a; simp [allx]
      have len : (raw x).length ≤ n := by
        rw [raw,List.length_map,← List.toFinset_card_of_nodup perm.1,xu,Finset.card_univ,Fintype.card_fin]
      have t := Leaf59.front (raw x) (ids A) n len (iND A) (by
        intro i hi
        obtain ⟨a,_,rfl⟩ := List.mem_map.mp hi
        exact (rawmem a x).mpr (allx a))
      rw [rawcut A x perm.1,fix x f] at t
      obtain ⟨a,l,g,r⟩ := Leaf59.pack t
      exact ⟨a,[],by simp [l],rfl,g,by simp,by simpa using r⟩)
  simpa using b

theorem radTwo (I : Input n d) (v : Center n) (r : ℕ) (hw : Worst I v r)
    (cost : v.C.card+2*r ≤ d) (hr : 2 ≤ r) (sq : 2*d^2<n) :
    I.F.card < n.descFactorial d := by
  obtain ⟨y,hy,he,mx⟩ := hw
  let U : Labels n := Finset.univ \ v.C
  have valid : ∀ z ∈ I.F, OrderOn v.C (cut v.C z) := by
    intro z hz
    simpa using cut_order (I.perm z hz) v.C
  obtain ⟨T,hT,ht,_⟩ := activeWitness (valid y hy) v.valid
  have cap : r ≤ U.card := by
    rw [← he,value,← ht]
    exact Finset.card_le_card hT
  let P := U.powersetCard r
  let hit (E : Labels n) (x : Word n) := cut (v.C ∪ E) x = cut E v.pi
  have cov : ∀ x ∈ I.F, ∃ E ∈ P, hit E x := by
    intro x hx
    obtain ⟨S,hS,hs,ha⟩ := activeWitness (valid x hx) v.valid
    obtain ⟨E,hSE,hE,hcard⟩ := Finset.exists_subsuperset_card_eq hS (hs.le.trans (mx x hx)) cap
    exact ⟨E,Finset.mem_powersetCard.mpr ⟨hE,hcard⟩,by simpa only [hit,twice] using enlarge hSE ha⟩
  have unionB (l : List (Labels n)) (ok : ∀ E ∈ l, E ∈ P)
      (F : Finset (Word n)) (sub : F ⊆ I.F) (c : ∀ x ∈ F, ∃ E ∈ l, hit E x) :
      F.card ≤ l.length * n^(v.C.card+r) := by
    induction l generalizing F with
    | nil =>
      have emp : F = ∅ := by
        ext x
        simp only [Finset.notMem_empty,iff_false]
        intro hx
        obtain ⟨E,h,_⟩ := c x hx
        simp at h
      simp [emp]
    | cons E l ih =>
      obtain ⟨es,ec⟩ := Finset.mem_powersetCard.mp (ok E (by simp))
      have card : (v.C ∪ E).card = v.C.card+r := by
        rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr (fun _ h g =>
          (Finset.mem_sdiff.mp (es g)).2 h)),ec]
      have a := coarseCyl I (v.C ∪ E) (cut E v.pi) (F.filter (hit E))
        (fun _ h => sub (Finset.mem_filter.mp h).1)
        (fun _ h => (Finset.mem_filter.mp h).2) (by omega)
      rw [card] at a
      have b := ih (fun _ h => ok _ (by simp [h])) (F.filter (fun x => ¬hit E x))
        (fun _ h => sub (Finset.mem_filter.mp h).1) (by
          intro x hx
          obtain ⟨h,neg⟩ := Finset.mem_filter.mp hx
          obtain ⟨D,hd,g⟩ := c x h
          rcases List.mem_cons.mp hd with rfl|hh
          · exact False.elim (neg g)
          · exact ⟨D,hh,g⟩)
      have t := Nat.add_le_add a b
      rw [Finset.filter_card_add_filter_neg_card_eq_card] at t
      rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact t
  have b := unionB P.toList (fun _ h => Finset.mem_toList.mp h) I.F (fun _ h => h)
    (by intro x hx; simpa using cov x hx)
  unfold P at b
  rw [Finset.length_toList, Finset.card_powersetCard] at b
  have un : U.card ≤ n := by simpa using Finset.card_le_univ U
  have fac : 2 ≤ r.factorial := Nat.factorial_le hr
  have ch : 2 * U.card.choose r ≤ n^r := by
    apply Nat.le_trans (Nat.mul_le_mul_right _ fac)
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left un r)
  have dn := I.range.2
  have small : 2*I.F.card ≤ n^d := by
    apply Nat.le_trans (Nat.mul_le_mul_left 2 b)
    rw [← Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_right _ ch)
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have aux := falling_half_aux n d dn.le
  by_contra! bad
  have le := Nat.mul_le_mul_left n bad
  have h := Nat.mul_le_mul_left n small
  have h' := Nat.mul_lt_mul_of_pos_right sq (Nat.pow_pos (by omega : 0<n) (n:=d))
  nlinarith only [le,h,h',aux]
#print axioms radTwo
end P007
namespace P007
theorem smallReduced {n d : ℕ} (I : Input n d) (hm : M I ≤ d)
    (sq : 2*d^2<n)
    (one : ∀ v : Center n, Worst I v 1 → v.C.card+2=M I →
      I.F.card ≤ n.descFactorial v.C.card * (1+(n-v.C.card-1)^2))
    (cylinder : ∀ v : Center n, ∃ S : Finset (Word n),
      (∀ x, x ∈ S ↔ OrderOn ∅ x ∧ cut v.C x = v.pi) ∧
      S.card = n.descFactorial v.C.card) :
    I.F.card ≤ n.descFactorial d ∧
    (I.F.card = n.descFactorial d → ∃ v : Center n, v.C.card = d ∧
      ∀ x, x ∈ I.F ↔ OrderOn ∅ x ∧ cut v.C x = v.pi) := by
  apply small_class I hm _ cylinder
  intro v r hw hc hr
  by_cases big : 2 ≤ r
  · exact radTwo I v r hw (hc.le.trans hm) big sq
  have rz : r = 1 := by omega
  subst r
  have dn := I.range.2
  have lt : 1+(n-v.C.card-1)^2 < (n-(v.C.card+1))*(n-v.C.card) := by
    rw [show n-(v.C.card+1)=n-v.C.card-1 by omega]
    have eq : n-v.C.card = n-v.C.card-1+1 := by omega
    nlinarith [show 2 ≤ n-v.C.card-1 by omega]
  have p := Nat.descFactorial_pos.mpr (show v.C.card ≤ n by omega)
  have t := Nat.mul_lt_mul_of_pos_right lt p
  have mono : n.descFactorial (v.C.card+2) ≤ n.descFactorial d := by
    have h : v.C.card+2 ≤ d := by omega
    suffices ∀ i, v.C.card+2 ≤ i → i ≤ n → n.descFactorial (v.C.card+2) ≤ n.descFactorial i from this d h dn.le
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j _ ih =>
      intro hj
      rw [Nat.descFactorial_succ]
      exact (ih (by omega)).trans (Nat.le_mul_of_pos_left _ (by omega))
  apply lt_of_le_of_lt (one v hw (by omega))
  apply lt_of_lt_of_le _ mono
  rw [Nat.descFactorial_succ,Nat.descFactorial_succ,Nat.mul_comm (n.descFactorial v.C.card),← Nat.mul_assoc]
  exact t
#print axioms smallReduced
end P007


namespace P007
theorem threshold327 {n d : ℕ} (I : Input n d) (ht : 500000*d^4 < n)
    (one : ∀ v : Center n, Worst I v 1 → v.C.card+2=M I → M I ≤ d →
      I.F.card ≤ n.descFactorial v.C.card * (1+(n-v.C.card-1)^2)) :
    I.F.card ≤ n.descFactorial d ∧
    (I.F.card = n.descFactorial d ↔ ∃ v : Center n, v.C.card = d ∧
      ∀ x, x ∈ I.F ↔ OrderOn ∅ x ∧ cut v.C x = v.pi) := by
  by_cases h : M I ≤ d
  · have pos := I.range.1
    have := Nat.pow_le_pow_right (show 0<d by omega) (by decide : 2≤4)
    have sq : 2*d^2<n := by omega
    obtain ⟨le,fwd⟩ := smallReduced I h sq (fun v hw hc => one v hw hc h) cylinder_card
    exact ⟨le, fwd, fun ⟨v,cd,full⟩ => (cylinder_reverse I v cd full).1⟩
  · have lt := large_strict326 (s:=M I-d) I (by omega) (by omega) ht
    exact ⟨lt.le, fun eq => (lt.ne eq).elim, fun ⟨v,cd,full⟩ => (cylinder_reverse I v cd full).1⟩
#print axioms threshold327
end P007

namespace P007
variable {n : ℕ}
def holes (a : Fin n) : Word n → List (Word n)
| [] => [[a]]
| b::s => (a::b::s)::(holes a s).map (b :: ·)

theorem holesLen (a : Fin n) (s : Word n) : (holes a s).length = s.length+1 := by
  induction s <;> simp_all [holes]

theorem holesMem (a : Fin n) (x : Word n) (h : a ∈ x) :
    x ∈ holes a (x.erase a) := by
  induction x with
  | nil => simp at h
  | cons b s ih =>
    by_cases e : b = a
    · subst b
      rw [List.erase_cons_head]
      cases s <;> simp [holes]
    rw [List.erase_cons_tail (by simpa using e)]
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨s,ih (by simpa [Ne.symm e] using h),rfl⟩)

def near : Word n → List (Word n)
| [] => [[]]
| a::s => (near s).map (a :: ·) ++ (holes a s).tail ++
    s.tail.map (fun b => b::a::s.erase b)

theorem nearLen (s : Word n) : (near s).length = 1+(s.length-1)^2 := by
  induction s with
  | nil => simp [near]
  | cons a s ih =>
    simp only [near,List.length_append,List.length_map,List.length_tail,holesLen,ih,List.length_cons]
    cases s with
    | nil => simp
    | cons b r => simp only [List.length_cons,Nat.add_sub_cancel]; ring

theorem nearMem (x y : Word n) (t : Fin n) (hx : t ∈ x) (hy : t ∈ y)
    (h : x.erase t = y.erase t) : x ∈ near y := by
  induction y generalizing x with
  | nil => simp at hy
  | cons a s ih =>
    cases x with
    | nil => simp at hx
    | cons b r =>
      rw [near,List.mem_append,List.mem_append]
      by_cases e : a = t
      · subst t
        rw [List.erase_cons_head] at h
        have g := holesMem a (b::r) hx
        rw [h] at g
        by_cases f : b = a
        · subst b
          rw [List.erase_cons_head] at h
          subst r
          left; left
          exact List.mem_map.mpr ⟨s,by
            clear * - s
            induction s with
            | nil => simp [near]
            | cons c l hi => exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨l,hi,rfl⟩)),rfl⟩
        left; right
        cases s <;> simp [holes,f] at g ⊢; assumption
      rw [List.erase_cons_tail (by simpa using e : ¬(a == t) = true)] at h
      by_cases f : b = t
      · subst b
        rw [List.erase_cons_head] at h
        subst r
        cases s with
        | nil => simp [Ne.symm e] at hy
        | cons c l =>
          by_cases g : c = t
          · subst c
            left; right
            simp [holes]
            cases l <;> simp [holes]
          right
          exact List.mem_map.mpr ⟨t,by simpa [Ne.symm e,Ne.symm g] using hy,rfl⟩
      rw [List.erase_cons_tail (by simpa using f : ¬(b == t) = true)] at h
      obtain ⟨rfl,hr⟩ := List.cons.inj h
      left; left
      exact List.mem_map.mpr ⟨r,ih r (by simpa [Ne.symm f] using hx) (by simpa [Ne.symm f] using hy) hr,rfl⟩

theorem cut1 {x : Word n} (hx : x.Nodup) (t : Fin n) :
    cut {t} x = x.erase t := by
  rw [hx.erase_eq_filter]
  apply List.filter_congr
  intro a _
  by_cases e : a = t <;> simp [e, bne]

theorem radOne {d : ℕ} (I : Input n d) (v : Center n) (hw : Worst I v 1)
    (cylinder : ∀ v : Center n, ∃ S : Finset (Word n),
      (∀ x, x ∈ S ↔ OrderOn ∅ x ∧ cut v.C x = v.pi) ∧
      S.card = n.descFactorial v.C.card) :
    I.F.card ≤ n.descFactorial v.C.card * (1+(n-v.C.card-1)^2) := by
  classical
  have val (x : Word n) (hx : x ∈ I.F) : OrderOn v.C (cut v.C x) := by
    simpa using cut_order (I.perm x hx) v.C
  obtain ⟨y,hy,he,mx⟩ := hw
  have cov (x : Word n) (hx : x ∈ I.F) : cut v.C x ∈ near v.pi := by
    obtain ⟨E,hE,ec,eq⟩ := activeWitness (val x hx) v.valid
    obtain ⟨T,hT,tc,_⟩ := activeWitness (val y hy) v.valid
    change dist (cut v.C y) v.pi = 1 at he
    rw [he] at tc
    obtain ⟨B,hB,b,hb⟩ := Finset.exists_subsuperset_card_eq hE (ec.le.trans (mx x hx))
      (tc.symm.le.trans (Finset.card_le_card hT))
    obtain ⟨t,rfl⟩ := Finset.card_eq_one.mp hb
    have ht := (Finset.mem_sdiff.mp (b (Finset.mem_singleton_self t))).2
    have g := enlarge hB eq
    rw [cut1 (val x hx).1,cut1 v.valid.1] at g
    exact nearMem _ _ t (((val x hx).2 t).mpr ht) ((v.valid.2 t).mpr ht) g
  have len : v.pi.length = n-v.C.card := by
    have f : v.pi.toFinset = Finset.univ \ v.C := by
      ext i
      simp [v.valid.2]
    rw [← List.toFinset_card_of_nodup v.valid.1,f,Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp
  have bd (l : List (Word n)) (F : Finset (Word n)) (sub : F ⊆ I.F)
      (c : ∀ x ∈ F, cut v.C x ∈ l) : F.card ≤ l.length * n.descFactorial v.C.card := by
    induction l generalizing F with
    | nil =>
      have emp : F = ∅ := Finset.eq_empty_of_forall_notMem (fun x hx => List.not_mem_nil (c x hx))
      simp [emp]
    | cons p l ih =>
      let G := F.filter (fun x => cut v.C x = p)
      have a : G.card ≤ n.descFactorial v.C.card := by
        by_cases w : G.Nonempty
        · obtain ⟨x,hx⟩ := w
          obtain ⟨xf,xp⟩ := Finset.mem_filter.mp hx
          have valid : OrderOn v.C p := xp ▸ val x (sub xf)
          obtain ⟨S,hs,sc⟩ := cylinder ⟨v.C,p,valid⟩
          refine (Finset.card_le_card (show G ⊆ S from ?_)).trans sc.le
          intro z hz
          obtain ⟨zf,zp⟩ := Finset.mem_filter.mp hz
          exact (hs z).mpr ⟨I.perm z (sub zf),zp⟩
        · simp [Finset.not_nonempty_iff_eq_empty.mp w]
      have b := ih (F.filter (fun x => ¬cut v.C x = p))
        (fun _ h => sub (Finset.mem_filter.mp h).1) (by
          intro x hx
          obtain ⟨h,neg⟩ := Finset.mem_filter.mp hx
          exact (List.mem_cons.mp (c x h)).resolve_left neg)
      have t := Nat.add_le_add a b
      unfold G at t
      rw [Finset.filter_card_add_filter_neg_card_eq_card] at t
      rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact t
  simpa only [nearLen,len,Nat.mul_comm] using bd (near v.pi) I.F (fun _ h => h) cov
#print axioms radOne
end P007

namespace P007
theorem threshold {n d : ℕ} (F : Finset (Word n)) (hd : 1 ≤ d) (dn : d < n)
    (ht : 500000*d^4 < n) (valid : ∀ x ∈ F, OrderOn ∅ x)
    (diam : ∀ x ∈ F, ∀ y ∈ F, dist x y ≤ d) :
    F.card ≤ n.descFactorial d ∧
    (F.card = n.descFactorial d ↔ ∃ v : Center n, v.C.card = d ∧
      ∀ x, x ∈ F ↔ OrderOn ∅ x ∧ cut v.C x = v.pi) := by
  classical
  by_cases h : F.Nonempty
  · let I : Input n d := ⟨F,h,⟨hd,dn⟩,valid,diam⟩
    exact threshold327 I ht (fun v hw _ _ => radOne I v hw cylinder_card)
  · have empty := Finset.not_nonempty_iff_eq_empty.mp h
    have pos := Nat.descFactorial_pos.mpr dn.le
    refine ⟨by simp [empty], fun eq => by simp [empty] at eq; omega, ?_⟩
    rintro ⟨v,cd,full⟩
    obtain ⟨S,mem,sz⟩ := cylinder_card v
    have same : F = S := Finset.ext (fun x => (full x).trans (mem x).symm)
    rw [same,sz,cd]

theorem maximum_attained {n d : ℕ} (hd : 1 ≤ d) (dn : d < n) :
    ∃ I : Input n d, I.F.card = n.descFactorial d := by
  classical
  obtain ⟨C,_,cd⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Labels n)) (show d ≤ Finset.univ.card by simpa using dn.le)
  let S : Labels n := Finset.univ \ C
  have hv : OrderOn C S.toList := ⟨S.nodup_toList, by intro a; simp [S]⟩
  obtain ⟨I,_,eq,_⟩ := cylinder_realized (⟨C,S.toList,hv⟩ : Center n) cd hd dn
  exact ⟨I,eq⟩
#print threshold
#print axioms threshold
#print axioms maximum_attained
end P007

