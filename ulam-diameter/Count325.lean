import Mathlib.Data.Fintype.Card
import Fits
import Base325
namespace Leaf59
abbrev Word := List Nat
-- Enumerate n-valued digits followed by window digits.
def codes (n : Nat) : Nat → List Word → List Word
  | 0, tail => tail
  | k+1, tail => (List.range n).flatMap fun x =>
      (codes n k tail).map (List.cons x)

theorem flatSize (xs : Word) (ts : List Word) :
    (xs.flatMap fun x => ts.map (List.cons x)).length = xs.length * ts.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons,
        Nat.succ_mul, Nat.add_comm]

theorem size (n k : Nat) (ts : List Word) :
    (codes n k ts).length = n^k * ts.length := by
  induction k with
  | zero => simp [codes]
  | succ k ih =>
    rw [codes, flatSize, List.length_range, ih, ← Nat.mul_assoc, Nat.mul_comm n, ← Nat.pow_succ]

theorem encode (n : Nat) (xs ys : Word) (ts : List Word)
    (hx : ∀ x ∈ xs, x < n) (hy : ys ∈ ts) :
    xs ++ ys ∈ codes n xs.length ts := by
  induction xs with
  | nil => exact hy
  | cons x xs ih =>
    rw [List.length_cons, codes, List.cons_append]
    exact List.mem_flatMap.mpr ⟨x,List.mem_range.mpr (hx x (by simp)),
      List.mem_map.mpr ⟨_,ih (fun z hz => hx z (by simp [hz])),rfl⟩⟩

theorem count (xs ys : List Word) (hd : xs.Nodup) (hs : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp hd
    have hy : x ∈ ys := hs (by simp)
    have he : xs ⊆ ys.erase x := by
      intro z hz
      have ne : z ≠ x := by intro eq; subst z; exact hx hz
      exact (List.mem_erase_of_ne ne).mpr (hs (by simp [hz]))
    have h := ih _ ht he
    rw [List.length_erase_of_mem hy] at h
    have := List.length_pos_of_mem hy
    rw [List.length_cons]
    omega

-- a = E labels, padded H labels and final positions of C union E.
-- b = padded offsets measured from the left of the window.
theorem leaf (n d s c e h L : Nat) (xs : List Word) (decode : Word → Word)
    (hd : xs.Nodup) (pos : 0 < d) (window : L ≤ 8*d)
    (level : c+2*e+h+2*s = d+s)
    (witness : ∀ x ∈ xs, ∃ a b : Word,
      a.length = e+h+(c+e) ∧ b.length = h ∧
      (∀ i ∈ a, i < n) ∧ (∀ i ∈ b, i < 2*L+1) ∧ decode (a++b) = x) :
    xs.length ≤ (17*d)^h * n^(d-s) := by
  let cs := codes n (d-s) (codes (2*L+1) h [[]])
  have sub : xs ⊆ cs.map decode := by
    intro x hx
    obtain ⟨a,b,ha,hb,pa,pb,eq⟩ := witness x hx
    refine List.mem_map.mpr ⟨a++b,?_,eq⟩
    have inner := encode (2*L+1) b [] [[]] pb (by simp)
    rw [List.append_nil,hb] at inner
    have outer := encode n a b _ pa inner
    rw [show a.length = d-s by omega] at outer
    exact outer
  have le := count _ _ hd sub
  unfold cs at le
  rw [List.length_map,size,size,List.length_cons,List.length_nil,Nat.mul_one,Nat.mul_comm] at le
  exact Nat.le_trans le (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) h))
#print axioms leaf
structure Node where
  c : Nat
  e : Nat
  h : Nat
  L : Nat
  words : List Word
  decode : Word → Word

def Valid (n d s : Nat) (v : Node) : Prop :=
  v.words.Nodup ∧ v.L ≤ 8*d ∧ v.c+2*v.e+v.h+2*s = d+s ∧
  ∀ x ∈ v.words, ∃ a b : Word,
    a.length = v.e+v.h+(v.c+v.e) ∧ b.length = v.h ∧
    (∀ i ∈ a, i < n) ∧ (∀ i ∈ b, i < 2*v.L+1) ∧ v.decode (a++b) = x

def weight (d : Nat) : List Node → Nat
  | [] => 0
  | v::vs => (17*d)^v.h + weight d vs

theorem cover (n d s : Nat) (xs : List Word) (vs : List Node)
    (pos : 0 < d) (hd : xs.Nodup) (hs : xs ⊆ vs.flatMap Node.words)
    (valid : ∀ v ∈ vs, Valid n d s v)
    (budget : weight d vs ≤ (500*d^2)^(2*s)) :
    xs.length ≤ (500*d^2)^(2*s) * n^(d-s) := by
  apply Nat.le_trans (count _ _ hd hs)
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ budget)
  clear hs budget
  induction vs with
  | nil => simp [weight]
  | cons v vs ih =>
    obtain ⟨nd,win,lev,hw⟩ := valid v (by simp)
    rw [List.flatMap_cons,List.length_append,weight,Nat.add_mul]
    exact Nat.add_le_add (leaf n d s v.c v.e v.h v.L v.words v.decode nd pos win lev hw)
      (ih (fun u hu => valid u (by simp [hu])))
#print axioms cover
end Leaf59
namespace Leaf59
def cut (xs : Word) (ids : Word) := ids.foldl List.erase xs
def start (k : Word) (L x : Nat) := k.idxOf x - L

-- Each step removes a named symbol from an actual prefix/suffix split.
inductive Trace (lo : Nat → Nat) (width : Nat) : Word → Word → Word → Prop
| done (ys : Word) : Trace lo width [] ys ys
| step (x : Nat) (ids pre post ys : Word)
    (left : lo x ≤ pre.length) (right : pre.length < lo x + width)
    (tail : Trace lo width ids (pre ++ post) ys) :
    Trace lo width (x::ids) (pre ++ x::post) ys

def restore (lo : Nat → Nat) (ys : Word) : Word → Word → Word
| x::ids, u::ds =>
  let t := restore lo ys ids ds
  t.take (lo x+u) ++ x :: t.drop (lo x+u)
| _, _ => ys

theorem pack {lo : Nat → Nat} {width : Nat} {ids xs ys : Word}
    (ht : Trace lo width ids xs ys) :
    ∃ ds : Word, ds.length = ids.length ∧ (∀ i ∈ ds, i < width) ∧
      restore lo ys ids ds = xs := by
  induction ht with
  | done ys => exact ⟨[],rfl,by simp,rfl⟩
  | step x ids pre post ys hl hr _ ih =>
    obtain ⟨ds,hs,hd,eq⟩ := ih
    refine ⟨(pre.length-lo x)::ds, by simp [hs], ?_, ?_⟩
    · intro i hi
      rcases List.mem_cons.mp hi with rfl|h
      · omega
      · exact hd i h
    · simp only [restore, eq, Nat.add_sub_of_le hl, List.take_left, List.drop_left]

def pad (h : Nat) (xs : Word) := xs ++ List.replicate (h-xs.length) 0
theorem padok {h n : Nat} {xs : Word} (len : xs.length ≤ h)
    (hn : 0 < n) (bounds : ∀ i ∈ xs, i < n) :
    (pad h xs).length = h ∧ (∀ i ∈ pad h xs, i < n) ∧
    (pad h xs).take xs.length = xs := by
  refine ⟨by simp [pad]; omega, ?_, List.take_left⟩
  intro i hi
  rcases List.mem_append.mp hi with a|a
  · exact bounds i a
  · exact (List.mem_replicate.mp a).2 ▸ hn

def decodeLeaf (C pi : Word) (e h L : Nat) (data : Word) : Word :=
  let E := data.take e
  let k := cut pi E
  let r := min h k.length
  let H := ((data.drop e).take h).take r
  let rest := (data.drop e).drop h
  let P := rest.take (C.length+e)
  let W := (rest.drop (C.length+e)).take r
  let lam := restore (start k L) (cut k H) H W
  restore (fun _ => 0) lam (C++E) P

def Admits (n : Nat) (C pi : Word) (e h L : Nat) (x : Word) : Prop :=
  ∃ E H lam : Word, E.length = e ∧ H.length = min h (cut pi E).length ∧
    (∀ i ∈ E, i < n) ∧ (∀ i ∈ H, i < n) ∧
    Trace (fun _ => 0) n (C++E) x lam ∧
    Trace (start (cut pi E) L) (2*L+1) H lam (cut (cut pi E) H)

theorem concreteLeaf (n d s e h L : Nat) (C pi : Word) (xs : List Word)
    (hn : 0 < n) (hd : xs.Nodup) (pos : 0 < d) (window : L ≤ 8*d)
    (level : C.length+2*e+h+2*s = d+s)
    (adm : ∀ x ∈ xs, Admits n C pi e h L x) :
    xs.length ≤ (17*d)^h * n^(d-s) := by
  apply leaf n d s C.length e h L xs (decodeLeaf C pi e h L) hd pos window level
  intro x hx
  obtain ⟨E,H,lam,he,hh,be,bh,tx,tl⟩ := adm x hx
  obtain ⟨P,hp,bp,ep⟩ := pack tx
  obtain ⟨W,hw,bw,ew⟩ := pack tl
  rw [List.length_append,he] at hp
  obtain ⟨ha,ba,ea⟩ := padok (h:=h) (by omega) hn bh
  obtain ⟨hb,bb,eb⟩ := padok (h:=h) (by omega) (by omega : 0 < 2*L+1) bw
  rw [hw] at eb
  refine ⟨E ++ (pad h H ++ P),pad h W,by simp only [List.length_append,he,ha,hp]; omega,hb,?_,bb,?_⟩
  · intro i hi
    rcases List.mem_append.mp hi with u|u
    · exact be i u
    rcases List.mem_append.mp u with v|v
    · exact ba i v
    · exact bp i v
  · simp only [List.append_assoc, decodeLeaf,List.take_left' he,List.drop_left' he,
      List.take_left' ha,List.drop_left' ha,List.take_left' hp,List.drop_left' hp,
      ← hh,ea,eb,ew,ep]
-- k=[0,1,2], lam=[1,0,2], H=[1], L=2, C=[4], E=[3].
example : decodeLeaf [4] [0,3,1,2] 1 1 2 [3,1,1,2,0] = [1,4,0,3,2] := by decide
-- h exceeds the residual length. H=[0], both padding digits ignored.
example : decodeLeaf [] [0] 0 2 0 [0,0,0,0] = [0] := by decide
example : decodeLeaf [1] [0] 1 2 0 [0,0,0,1,0,0,0] = [0,1] := by decide
#print axioms concreteLeaf
end Leaf59
namespace Leaf59
theorem cutLen (ys xs : Word) (nd : ys.Nodup) (sub : ys ⊆ xs) :
    (cut xs ys).length + ys.length = xs.length := by
  induction ys generalizing xs with
  | nil => simp [cut]
  | cons y ys ih =>
    obtain ⟨na,ns⟩ := List.nodup_cons.mp nd
    have hy : y ∈ xs := sub (by simp)
    have st : ys ⊆ xs.erase y := by
      intro z hz
      exact (List.mem_erase_of_ne (by intro h; subst z; exact na hz)).mpr (sub (by simp [hz]))
    have t := ih _ ns st
    rw [List.length_erase_of_mem hy] at t
    have := List.length_pos_of_mem hy
    change (cut (xs.erase y) ys).length + (ys.length+1) = _
    omega

theorem cutFilt (xs ys : Word) (nd : xs.Nodup) :
    cut xs ys = xs.filter (fun x => decide (x ∉ ys)) := by
  induction ys generalizing xs with
  | nil => exact (List.filter_eq_self.mpr (by simp)).symm
  | cons y ys ih =>
    change cut (xs.erase y) ys = _
    rw [ih _ (nd.erase y),nd.erase_eq_filter,List.filter_filter]
    apply List.filter_congr
    intro z _
    by_cases h : z = y <;> simp [h]

theorem front (xs ids : Word) (n : Nat) (bound : xs.length ≤ n)
    (nd : ids.Nodup) (sub : ids ⊆ xs) :
    Trace (fun _ => 0) n ids xs (cut xs ids) := by
  induction ids generalizing xs with
  | nil => exact .done _
  | cons y ys ih =>
    obtain ⟨na,ns⟩ := List.nodup_cons.mp nd
    have hy : y ∈ xs := sub (by simp)
    have st : ys ⊆ xs.erase y := by
      intro z hz
      exact (List.mem_erase_of_ne (by intro h; subst z; exact na hz)).mpr (sub (by simp [hz]))
    have t := ih _ (by rw [List.length_erase_of_mem hy]; omega) ns st
    -- choose the first occurrence using the standard erase decomposition
    obtain ⟨a,b,ha,hb,hc⟩ := List.exists_erase_eq hy
    change Trace _ _ _ _ (cut (xs.erase y) ys)
    rw [hc] at t ⊢
    rw [hb] at bound ⊢
    simp only [List.length_append,List.length_cons] at bound
    exact .step y ys a b _ (by simp) (by simp; omega) t

theorem joinT {lo : Nat → Nat} {w : Nat} {a b x y z : Word}
    (p : Trace lo w a x y) (q : Trace lo w b y z) : Trace lo w (a++b) x z := by
  induction p with
  | done => exact q
  | step i ids pre post _ l r _ ih => exact .step i _ pre post _ l r (ih q)

theorem ordered (xs pre H k : Word) (L : Nat) (nd : xs.Nodup)
    (win : ∀ i ∈ xs, start k L i ≤ pre.length + xs.idxOf i ∧
                       pre.length + xs.idxOf i < start k L i + (2*L+1)) :
    ∃ ids : Word, (∀ i, i ∈ ids ↔ i ∈ xs ∧ i ∈ H) ∧
       Trace (start k L) (2*L+1) ids (pre++xs)
         (pre ++ xs.filter (fun x => decide (x ∉ H))) := by
  induction xs generalizing pre with
  | nil => exact ⟨[],by simp, .done _⟩
  | cons y ys ih =>
    obtain ⟨na,ns⟩ := List.nodup_cons.mp nd
    have h0 := win y (by simp)
    simp at h0
    obtain ⟨ids,mem,t⟩ := ih (pre++[y]) ns (by
      intro i hi
      have ne : y ≠ i := by intro eq; subst i; exact na hi
      have v := win i (by simp [hi])
      simp [List.idxOf_cons,show (y == i) = false by simp [ne]] at v
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega)
    simp only [List.append_assoc,List.cons_append,List.nil_append] at t
    by_cases hh : y ∈ H
    · refine ⟨ids++[y],?_,?_⟩
      · intro i
        by_cases e : i = y <;> simp [mem,e,hh]
      · simp only [List.filter_cons,show decide (y ∉ H) = false by simp [hh], Bool.false_eq_true, if_false]
        exact joinT t (.step y [] pre _ _ h0.1 h0.2 (.done _))
    · refine ⟨ids,?_,?_⟩
      · intro i
        by_cases e : i = y <;> simp [mem,e,hh]
      · simpa [List.filter_cons,hh] using t

theorem extend (k lam H : Word) (nk : k.Nodup) (nd : H.Nodup) (sub : H ⊆ k) (eq : cut lam H = cut k H)
    (r : Nat) (low : H.length ≤ r) (high : r ≤ k.length) :
    ∃ J : Word, J.Nodup ∧ J ⊆ k ∧ J.length = r ∧ cut lam J = cut k J := by
  induction r with
  | zero => exact ⟨H,nd,sub,by omega,eq⟩
  | succ r ih =>
    by_cases hh : H.length = r+1
    · exact ⟨H,nd,sub,hh,eq⟩
    obtain ⟨J,nj,sj,hj,ej⟩ := ih (by omega) (by omega)
    have len := cutLen J k nj sj
    have pos : (cut k J).length > 0 := by omega
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos pos)
    rw [cutFilt k J nk] at hx
    obtain ⟨xk,xj⟩ := List.mem_filter.mp hx
    have nx : x ∉ J := of_decide_eq_true xj
    refine ⟨J++[x],?_,?_,by simp [hj],?_⟩
    · apply List.pairwise_append.mpr
      exact ⟨nj, by simp, by
        intro a ha b hb
        simp at hb
        subst b
        intro e
        exact nx (e ▸ ha)⟩
    · intro z hz
      rcases List.mem_append.mp hz with u|u
      · exact sj u
      · simpa [List.mem_singleton.mp u] using xk
    · unfold cut at *
      simp only [List.foldl_append,ej]

theorem tlen {lo : Nat → Nat} {w : Nat} {a x y : Word}
    (t : Trace lo w a x y) : y.length + a.length = x.length := by
  induction t with
  | done => simp
  | step _ _ _ _ _ _ _ _ ih =>
    simp only [List.length_append,List.length_cons] at *
    omega

def DistanceLE (lam k : Word) (h : Nat) : Prop :=
  ∃ H : Word, H.Nodup ∧ H ⊆ k ∧ H.length ≤ h ∧ cut lam H = cut k H

def State (n : Nat) (C pi : Word) (e h L : Nat) (x : Word) : Prop :=
  x.length = n ∧ (∀ i ∈ x, i < n) ∧
  ∃ E : Word, E.length = e ∧ (C++E).Nodup ∧ (C++E) ⊆ x ∧
    let lam := cut x (C++E)
    let k := cut pi E
    lam.Nodup ∧ k.Nodup ∧ k ⊆ lam ∧ lam ⊆ k ∧
    DistanceLE lam k h ∧
    ∀ i ∈ k, k.idxOf i ≤ lam.idxOf i + L ∧ lam.idxOf i ≤ k.idxOf i + L

theorem cutSub (xs ys : Word) : cut xs ys ⊆ xs := by
  induction ys generalizing xs with
  | nil => exact fun _ h => h
  | cons y ys ih =>
    intro i hi
    exact List.mem_of_mem_erase (ih (xs.erase y) hi)

theorem bridge {n e h L : Nat} {C pi x : Word} (st : State n C pi e h L x) :
    Admits n C pi e h L x := by
  obtain ⟨xn,bx,E,he,nd,sub,more⟩ := st
  let lam := cut x (C++E)
  let k := cut pi E
  obtain ⟨nl,nk,kl,lk,⟨H,nh,sh,lh,eq⟩,win⟩ := more
  have len := cutLen H k nh sh
  obtain ⟨J,nj,sj,hj,ej⟩ := extend k lam H nk nh sh eq (min h k.length)
    (by omega) (Nat.min_le_right _ _)
  obtain ⟨ids,mem,t⟩ := ordered lam [] J k L nl (by
    intro i hi
    have v : k.idxOf i ≤ lam.idxOf i + L ∧ lam.idxOf i ≤ k.idxOf i + L := win i (lk hi)
    simp only [start,List.length_nil]
    omega)
  simp only [List.nil_append] at t
  rw [← cutFilt lam J nl] at t
  have sl : J ⊆ lam := fun _ hi => kl (sj hi)
  have idlen := tlen t
  have jl := cutLen J lam nj sl
  have ki : cut k ids = cut k J := by
    rw [cutFilt k ids nk,cutFilt k J nk]
    apply List.filter_congr
    intro i hi
    simp [mem,show i ∈ lam from kl hi]
  rw [ej,← ki] at t
  refine ⟨E,ids,lam,he,?_,?_,?_,front x _ n (by omega) nd sub,t⟩
  · change ids.length = min h k.length
    omega
  · intro i hi
    exact bx i (sub (List.mem_append.mpr (.inr hi)))
  · intro i hi
    have v : i ∈ cut x (C++E) := ((mem i).mp hi).1
    exact bx i (cutSub x (C++E) v)

theorem stateLeaf (n d s e h L : Nat) (C pi : Word) (xs : List Word)
    (hn : 0 < n) (hd : xs.Nodup) (pos : 0 < d) (window : L ≤ 8*d)
    (level : C.length+2*e+h+2*s = d+s)
    (states : ∀ x ∈ xs, State n C pi e h L x) :
    xs.length ≤ (17*d)^h * n^(d-s) :=
  concreteLeaf n d s e h L C pi xs hn hd pos window level
    (fun x hx => bridge (states x hx))
#print axioms stateLeaf

end Leaf59
#print axioms Leaf59.bridge

namespace P007
noncomputable section
open Classical
variable {n d : ℕ}
def raw (x : Word n) : Leaf59.Word := x.map Fin.val
def ids (A : Labels n) := raw A.toList
@[simp] theorem rawmem (a : Fin n) (x : Word n) : a.val ∈ raw x ↔ a ∈ x := by
  simp [raw,Fin.val_inj]
@[simp] theorem imem (a : Fin n) (A : Labels n) : a.val ∈ ids A ↔ a ∈ A := by
  simp [ids]
@[simp] theorem ilen (A : Labels n) : (ids A).length = A.card := by simp [ids,raw]
theorem iND (A : Labels n) : (ids A).Nodup :=
  A.nodup_toList.map Fin.val_injective
theorem rawcut (A : Labels n) (x : Word n) (nd : x.Nodup) :
    Leaf59.cut (raw x) (ids A) = raw (cut A x) := by
  rw [Leaf59.cutFilt (raw x) (ids A) (nd.map Fin.val_injective)]
  unfold raw cut
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro a _
  simp
theorem rawidx (a : Fin n) (x : Word n) : (raw x).idxOf a.val = x.idxOf a := by
  unfold raw
  induction x with
  | nil => rfl
  | cons b xs ih =>
    rw [List.map_cons,List.idxOf_cons,List.idxOf_cons,ih]
    by_cases e : b = a
    · subst b; simp
    · simp [show (b == a) = false by simp [e], show (b.val == a.val) = false by simp [Fin.val_inj,e]]
theorem transfer (I : Input n d) (u : Node n) (x : Word n) (hx : x ∈ I.F)
    (h : Member u d x) :
    Leaf59.State n (ids u.C) (raw u.pi) u.e u.h (u.L d) (raw x) := by
  obtain ⟨E,es,ec,hd,hw⟩ := h
  obtain ⟨hl,hk⟩ := residualOrder I u hx E
  obtain ⟨A,asub,ac,agree⟩ := activeWitness hl hk
  have perm := I.perm x hx
  have allx : ∀ a : Fin n, a ∈ x := fun a => (perm.2 a).mpr (by simp)
  have xu : x.toFinset = Finset.univ := by ext a; simp [allx]
  refine ⟨?_,?_,ids E,by simp [ec],(iND _).append (iND _) ?_,?_,?_⟩
  · rw [raw,List.length_map,← List.toFinset_card_of_nodup perm.1,xu,Finset.card_univ,Fintype.card_fin]
  · intro i hi
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hi
    exact a.isLt
  · intro i hi hi'
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hi
    exact (Finset.mem_sdiff.mp (es ((imem a E).mp hi'))).2 (by simpa using hi)
  · intro i hi
    rcases List.mem_append.mp hi with hi|hi <;>
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hi <;> exact (rawmem a x).mpr (allx a)
  · have eq : Leaf59.cut (raw x) (ids u.C ++ ids E) = raw (leftWord u x E) := by
      unfold Leaf59.cut
      rw [List.foldl_append]
      change Leaf59.cut (Leaf59.cut (raw x) (ids u.C)) (ids E) = _
      rw [rawcut _ _ perm.1,rawcut _ _ (cut_order perm u.C).1,twice]
      rfl
    simp only [eq,rawcut E u.pi u.valid.1]
    change (raw (leftWord u x E)).Nodup ∧ (raw (rightWord u E)).Nodup ∧ _
    refine ⟨hl.1.map Fin.val_injective,hk.1.map Fin.val_injective,?_,?_,?_,?_⟩
    · intro i hi
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
      exact (rawmem a _).mpr ((hl.2 a).mpr ((hk.2 a).mp ha))
    · intro i hi
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
      exact (rawmem a _).mpr ((hk.2 a).mpr ((hl.2 a).mp ha))
    · refine ⟨ids A,iND _,?_,by rw [ilen,ac]; exact hd,?_⟩
      · intro i hi
        obtain ⟨a,_,rfl⟩ := List.mem_map.mp hi
        exact (rawmem a _).mpr ((hk.2 a).mpr (Finset.mem_sdiff.mp (asub (by simpa using hi))).2)
      · change Leaf59.cut _ _ = Leaf59.cut (raw (rightWord u E)) _
        rw [rawcut _ _ hl.1,rawcut _ _ hk.1,agree]
    · intro i hi
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
      have w := hw a ha
      unfold absGap pos rightWord at w
      simp only [rawidx]
      omega
theorem memberLeaf (I : Input n d) (u : Node n) (s : ℕ) (hs : M I = d+s)
    (inv : u.inv I) (depth : u.depth = 2*s)
    (F : Finset (Word n)) (sub : F ⊆ I.F) (mem : ∀ x ∈ F, Member u d x) :
    F.card ≤ (17*d)^u.h * n^(d-s) := by
  obtain ⟨m,w⟩ := terminal I hs u inv depth
  have md := M_le I
  have rg := I.range
  have level : (ids u.C).length+2*u.e+u.h+2*s = d+s := by
    rw [ilen]
    unfold Node.m at m
    omega
  have nd : (F.toList.map raw).Nodup :=
    F.nodup_toList.map (List.map_injective_iff.mpr Fin.val_injective)
  have bound := Leaf59.stateLeaf n d s u.e u.h (u.L d) (ids u.C) (raw u.pi)
    (F.toList.map raw) (by omega) nd (by omega) w level (by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
      have f := Finset.mem_toList.mp hx
      exact transfer I u x (sub f) (mem x f))
  simpa using bound
#print axioms transfer
#print axioms memberLeaf
end
end P007

namespace P007
open R059
open Classical
noncomputable section
variable {n d : ℕ} (I : Input n d) (s : ℕ)
def mass (d : ℕ) (u : Node n) := (17*d)^u.h
def Expand : Prop :=
  ∀ u : Node n, u.inv I → u.depth < 2*s → (∃ x ∈ I.F, fits u d x) →
    ∃ vs : List (Node n), (∀ v ∈ vs, ParamStep u v) ∧
      (∀ x ∈ I.F, fits u d x → ∃ v ∈ vs, fits v d x) ∧
      total (mass d) vs ≤ (500*d^2)*mass d u

theorem cat (us vs : List (Node n)) :
    total (mass d) (us++vs) = total (mass d) us + total (mass d) vs := by
  induction us with
  | nil => simp [total]
  | cons u us ih => simp [total,ih, Nat.add_assoc]

theorem advance (ex : Expand I s) (j : ℕ) (hj : j < 2*s)
    (us : List (Node n)) (ok : ∀ u ∈ us, u.inv I ∧ u.depth = j) :
    ∃ vs : List (Node n), (∀ v ∈ vs, v.inv I ∧ v.depth = j+1) ∧
      (∀ x ∈ I.F, (∃ u ∈ us, fits u d x) → ∃ v ∈ vs, fits v d x) ∧
      total (mass d) vs ≤ (500*d^2)*total (mass d) us := by
  induction us with
  | nil => exact ⟨[],by simp,by simp,by simp [total]⟩
  | cons u us ih =>
    obtain ⟨tail,ot,ct,bt⟩ := ih (fun v hv => ok v (by simp [hv]))
    obtain ⟨inv,dep⟩ := ok u (by simp)
    have head : ∃ vs : List (Node n), (∀ v ∈ vs, ParamStep u v) ∧
        (∀ x ∈ I.F, fits u d x → ∃ v ∈ vs, fits v d x) ∧
        total (mass d) vs ≤ (500*d^2)*mass d u := by
      by_cases hit : ∃ x ∈ I.F, fits u d x
      · exact ex u inv (by omega) hit
      · exact ⟨[],by simp,fun x hx f => False.elim (hit ⟨x,hx,f⟩),Nat.zero_le _⟩
    obtain ⟨kids,okid,ck,bk⟩ := head
    refine ⟨kids++tail,?_,?_,?_⟩
    · intro v hv
      rcases List.mem_append.mp hv with a|a
      · have t := okid v a
        exact ⟨(propagate I inv t).1,by rw [t.1,dep]⟩
      · exact ot v a
    · rintro x hx ⟨v,hv,f⟩
      rcases List.mem_cons.mp hv with rfl|a
      · obtain ⟨w,hw,g⟩ := ck x hx f
        exact ⟨w,List.mem_append.mpr (.inl hw),g⟩
      · obtain ⟨w,hw,g⟩ := ct x hx ⟨v,a,f⟩
        exact ⟨w,List.mem_append.mpr (.inr hw),g⟩
    · rw [cat,total,Nat.mul_add]
      exact Nat.add_le_add bk bt

theorem realFrontier (ex : Expand I s) (j : ℕ) (hj : j ≤ 2*s) :
    ∃ vs : List (Node n), (∀ v ∈ vs, v.inv I ∧ v.depth = j) ∧
      (∀ x ∈ I.F, ∃ v ∈ vs, fits v d x) ∧ total (mass d) vs ≤ (500*d^2)^j := by
  induction j with
  | zero =>
    obtain ⟨r,dep,h,inv,_,cov⟩ := rootFits I
    exact ⟨[r],by simp [dep,inv],fun x hx => ⟨r,by simp,cov x hx⟩,by simp [total,mass,h]⟩
  | succ j ih =>
    obtain ⟨us,ok,cov,b⟩ := ih (by omega)
    obtain ⟨vs,o,c,t⟩ := advance I s ex j hj us ok
    refine ⟨vs,o,fun x hx => c x hx (cov x hx),?_⟩
    rw [pow_succ']
    exact t.trans (Nat.mul_le_mul_left _ b)

theorem sumLeaves (hs : M I = d+s) (vs : List (Node n))
    (ok : ∀ v ∈ vs, v.inv I ∧ v.depth = 2*s)
    (F : Finset (Word n)) (sub : F ⊆ I.F)
    (cov : ∀ x ∈ F, ∃ v ∈ vs, fits v d x) :
    F.card ≤ total (mass d) vs * n^(d-s) := by
  induction vs generalizing F with
  | nil =>
    have e : F = ∅ := by
      ext x
      simp only [Finset.notMem_empty,iff_false]
      intro hx
      obtain ⟨v,hv,_⟩ := cov x hx
      simp at hv
    simp [e]
  | cons u vs ih =>
    obtain ⟨inv,dep⟩ := ok u (by simp)
    have a := memberLeaf I u s hs inv dep (F.filter (fits u d))
      (fun _ hx => sub (Finset.mem_filter.mp hx).1)
      (fun _ hx => fits_member (Finset.mem_filter.mp hx).2)
    have b := ih (fun v hv => ok v (by simp [hv])) (F.filter (fun x => ¬fits u d x))
      (fun _ hx => sub (Finset.mem_filter.mp hx).1) (by
        intro x hx
        obtain ⟨h,neg⟩ := Finset.mem_filter.mp hx
        obtain ⟨v,hv,g⟩ := cov x h
        rcases List.mem_cons.mp hv with rfl|h'
        · exact False.elim (neg g)
        · exact ⟨v,h',g⟩)
    rw [total,Nat.add_mul]
    have t := Nat.add_le_add a b
    rw [Finset.filter_card_add_filter_neg_card_eq_card] at t
    exact t

theorem conditionalCount (hs : M I = d+s) (ex : Expand I s) :
    I.F.card ≤ (500*d^2)^(2*s) * n^(d-s) := by
  obtain ⟨vs,o,c,b⟩ := realFrontier I s ex (2*s) (by omega)
  exact (sumLeaves I s hs vs o I.F (by exact fun _ h => h) c).trans
    (Nat.mul_le_mul_right _ b)
#print axioms conditionalCount
end
end P007

