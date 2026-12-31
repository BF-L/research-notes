import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Find
import Mathlib.Data.Fintype.Basic

namespace P007
noncomputable section
open Classical
variable {n : ℕ}
abbrev Word (n : ℕ) := List (Fin n)
abbrev Labels (n : ℕ) := Finset (Fin n)
def cut (C : Labels n) (x : Word n) := x.filter (fun a => decide (a ∉ C))
def OrderOn (C : Labels n) (x : Word n) : Prop :=
  x.Nodup ∧ ∀ a, a ∈ x ↔ a ∉ C

theorem cut_order {C : Labels n} {x : Word n} (hx : OrderOn C x) (E : Labels n) :
    OrderOn (C ∪ E) (cut E x) := by
  refine ⟨hx.1.filter _, fun a => ?_⟩
  simp [cut, hx.2, not_or]

theorem twice (C E : Labels n) (x : Word n) :
    cut E (cut C x) = cut (C ∪ E) x := by
  unfold cut
  rw [List.filter_filter]
  congr 1
  funext a
  simp [not_or, Bool.and_comm]

theorem enlarge {S T : Labels n} (h : S ⊆ T) {x y : Word n}
    (e : cut S x = cut S y) : cut T x = cut T y := by
  have a := congrArg (cut T) e
  rw [twice, twice, Finset.union_eq_right.mpr h] at a
  exact a

-- Distance on arbitrary words. For orders on the same alphabet, below
-- we recover an optimal deletion set entirely inside that alphabet.
def Align (x y : Word n) (k : ℕ) := ∃ E : Labels n, E.card = k ∧ cut E x = cut E y
theorem hasAlign (x y : Word n) : ∃ k, Align x y k := by
  refine ⟨_, Finset.univ, rfl, ?_⟩
  simp [cut]
def dist (x y : Word n) := Nat.find (hasAlign x y)
theorem dle {x y : Word n} (E : Labels n) (h : cut E x = cut E y) : dist x y ≤ E.card :=
  Nat.find_min' (hasAlign x y) ⟨E,rfl,h⟩
theorem optimal (x y : Word n) : Align x y (dist x y) := Nat.find_spec (hasAlign x y)

theorem activeWitness {C : Labels n} {x y : Word n}
    (hx : OrderOn C x) (hy : OrderOn C y) :
    ∃ E : Labels n, E ⊆ Finset.univ \ C ∧ E.card = dist x y ∧ cut E x = cut E y := by
  obtain ⟨S,hs,he⟩ := optimal x y
  have trim : ∀ w : Word n, OrderOn C w → cut (S \ C) w = cut S w := by
    intro w hw
    apply List.filter_congr
    intro a ha
    simp [(hw.2 a).mp ha]
  have e : cut (S \ C) x = cut (S \ C) y := by rw [trim x hx, trim y hy, he]
  refine ⟨S \ C, Finset.sdiff_subset_sdiff (Finset.subset_univ _) (by exact Finset.Subset.refl _), ?_, e⟩
  exact le_antisymm ((Finset.card_le_card Finset.sdiff_subset).trans hs.le) (dle _ e)

structure Input (n d : ℕ) where
  F : Finset (Word n)
  ne : F.Nonempty
  range : 1 ≤ d ∧ d < n
  perm : ∀ x ∈ F, OrderOn ∅ x
  diam : ∀ x ∈ F, ∀ y ∈ F, dist x y ≤ d

structure Center (n : ℕ) where
  C : Labels n
  pi : Word n
  valid : OrderOn C pi

variable {d : ℕ} (I : Input n d)
def value (u : Center n) (x : Word n) := dist (cut u.C x) u.pi
def Worst (u : Center n) (r : ℕ) :=
  ∃ x ∈ I.F, value u x = r ∧ ∀ y ∈ I.F, value u y ≤ r
theorem maxExists (u : Center n) : ∃ r, Worst I u r := by
  obtain ⟨x,hx,h⟩ := Finset.exists_max_image I.F (value u) I.ne
  exact ⟨_,x,hx,rfl,h⟩
def Cost (m : ℕ) := ∃ u : Center n, ∃ r, Worst I u r ∧ u.C.card + 2*r = m
theorem someCost : ∃ m, Cost I m := by
  obtain ⟨x,hx⟩ := I.ne
  let u : Center n := ⟨∅,x,I.perm x hx⟩
  obtain ⟨r,hr⟩ := maxExists I u
  exact ⟨_,u,r,hr,rfl⟩
def M := Nat.find (someCost I)
theorem minimal {u : Center n} {r : ℕ} (h : Worst I u r) :
    M I ≤ u.C.card + 2*r := Nat.find_min' (someCost I) ⟨u,r,h,rfl⟩
theorem M_le : M I ≤ 2*d := by
  obtain ⟨x,hx⟩ := I.ne
  let u : Center n := ⟨∅,x,I.perm x hx⟩
  obtain ⟨r,hr⟩ := maxExists I u
  have h := minimal I hr
  obtain ⟨y,hy,he,_⟩ := hr
  simp [value,u,cut] at he h
  have := I.diam y hy x hx
  omega

structure Node (n : ℕ) extends Center n where
  e : ℕ
  h : ℕ
  depth : ℕ

def Node.m (u : Node n) := u.C.card + 2*u.e + u.h
def Node.L (u : Node n) (d : ℕ) := 6*d + u.depth
def Node.inv (u : Node n) (I : Input n d) := u.m + u.depth = M I
def pos (a : Fin n) (w : Word n) := w.idxOf a + 1
def leftWord (u : Node n) (x : Word n) (E : Labels n) := cut (u.C ∪ E) x
def rightWord (u : Node n) (E : Labels n) := cut E u.pi
def absGap (i j : ℕ) := (i-j)+(j-i)
def Member (u : Node n) (d : ℕ) (x : Word n) :=
  ∃ E : Labels n, E ⊆ Finset.univ \ u.C ∧ E.card = u.e ∧
    dist (leftWord u x E) (rightWord u E) ≤ u.h ∧
    ∀ a ∈ rightWord u E, absGap (pos a (leftWord u x E)) (pos a (rightWord u E)) ≤ u.L d

theorem residualOrder (u : Node n) {x : Word n} (hx : x ∈ I.F) (E : Labels n) :
    OrderOn (u.C ∪ E) (leftWord u x E) ∧ OrderOn (u.C ∪ E) (rightWord u E) := by
  exact ⟨by simpa only [Finset.empty_union] using cut_order (I.perm x hx) (u.C ∪ E),
    cut_order u.valid E⟩

theorem existsRoot : ∃ u : Node n, u.depth = 0 ∧ u.h = 0 ∧ u.inv I ∧
    Worst I u.toCenter u.e ∧ ∀ x ∈ I.F, Member u d x := by
  obtain ⟨v,r,hw,hcost⟩ : Cost I (M I) := Nat.find_spec (someCost I)
  let u : Node n := ⟨v,r,0,0⟩
  refine ⟨u,rfl,rfl,by simpa [Node.inv,Node.m,u] using hcost,hw,?_⟩
  obtain ⟨y,hy,he,hmax⟩ := hw
  have valid : ∀ z ∈ I.F, OrderOn v.C (cut v.C z) := by
    intro z hz
    simpa using cut_order (I.perm z hz) v.C
  obtain ⟨T,hT,ht,_⟩ := activeWitness (valid y hy) v.valid
  have cap : r ≤ (Finset.univ \ v.C).card := by
    rw [← he, value, ← ht]
    exact Finset.card_le_card hT
  intro x hx
  obtain ⟨S,hS,hs,ha⟩ := activeWitness (valid x hx) v.valid
  obtain ⟨E,hSE,hE,hcard⟩ := Finset.exists_subsuperset_card_eq hS (hs.le.trans (hmax x hx)) cap
  have eq : leftWord u x E = rightWord u E := by
    simpa only [leftWord,rightWord,u,twice] using enlarge hSE ha
  refine ⟨E,hE,hcard,?_,?_⟩
  · rw [eq]
    exact dle (∅ : Labels n) rfl
  · intro a _
    rw [eq]
    simp [absGap]

theorem stepInv (u v : Node n) (hu : u.inv I) (hm : v.m + 1 = u.m)
    (hl : v.depth = u.depth + 1) : v.inv I := by
  unfold Node.inv at *
  omega

theorem comparison (u : Node n) (hu : u.inv I) (s : ℕ) (hs : M I = d+s)
    (hl : u.depth < 2*s) {x : Word n} (hx : x ∈ I.F) (hm : Member u d x) :
    ∃ ρ ∈ I.F, ∀ t : ℕ, t = value u.toCenter ρ →
      (∀ y ∈ I.F, value u.toCenter y ≤ t) ∧
      M I ≤ u.C.card + 2*t ∧ t ≤ d + u.e + u.h ∧ t ≤ 3*d ∧
      u.L d ≤ 8*d ∧ u.e ≤ d ∧
      2*d < M I + u.m + u.h ∧ M I + u.m + u.h ≤ 2*(u.C.card + u.e + u.h + t) ∧
      d < u.C.card + u.e + u.h + t := by
  obtain ⟨t,hw⟩ := maxExists I u.toCenter
  have low := minimal I hw
  obtain ⟨ρ,hρ,he,hmx⟩ := hw
  refine ⟨ρ,hρ,?_⟩
  intro j hj
  have : j = t := hj.trans he
  rw [this]
  obtain ⟨E,_,ec,eh,_⟩ := hm
  obtain ⟨V,vc,va⟩ := optimal ρ x
  obtain ⟨H,hc,ha⟩ := optimal (leftWord u x E) (rightWord u E)
  let T := V ∪ E ∪ H
  have top : t ≤ d + u.e + u.h := by
    have h1 := enlarge (show V ⊆ u.C ∪ T by unfold T; intro a ha; simp [ha]) va
    have h2 := enlarge (show H ⊆ T by unfold T; exact Finset.subset_union_right) ha
    unfold leftWord rightWord at h2
    rw [twice,twice,Finset.union_assoc,Finset.union_eq_right.mpr
      (show E ⊆ T by unfold T; intro a ha; simp [ha])] at h2
    have h3 : cut T (cut u.C ρ) = cut T u.pi := by
      rw [twice,h1,h2]
    have ht : t ≤ T.card := he ▸ (show value u.toCenter ρ ≤ T.card from dle T h3)
    have h4 := Finset.card_union_le (V ∪ E) H
    have h5 := Finset.card_union_le V E
    have h6 := I.diam ρ hρ x hx
    unfold T at ht
    omega
  have := M_le I
  unfold Node.inv Node.m at hu
  unfold Node.L Node.m
  exact ⟨hmx,low,top,by omega,by omega,by omega,by omega,by omega,by omega⟩
end
end P007
#print axioms P007.existsRoot
#print axioms P007.residualOrder
#print axioms P007.stepInv
#print axioms P007.comparison

namespace P007
variable {n d : ℕ} (I : Input n d)

-- Parameter effect only, not the coverage lemma or a list of legal moves.
def ParamStep (u v : Node n) : Prop :=
  v.depth = u.depth+1 ∧
  ((v.C.card = u.C.card ∧ v.e = u.e ∧ v.h+1 = u.h) ∨
   (v.C.card = u.C.card+1 ∧ v.e+1 = u.e ∧ v.h = u.h) ∨
   (v.C.card+1 = u.C.card ∧ v.e = u.e ∧ v.h = u.h) ∨
   (v.C.card = u.C.card ∧ v.e+1 = u.e ∧ v.h = u.h+1))

theorem propagate {u v : Node n} (hu : u.inv I) (h : ParamStep u v) :
    v.inv I ∧ v.L d = u.L d + 1 := by
  obtain ⟨a,b⟩ := h
  exact ⟨stepInv I u v hu (by unfold Node.m; omega) a,by unfold Node.L; omega⟩

theorem actualDiameter {x y : Word n} (hx : x ∈ I.F) (hy : y ∈ I.F) :
    dist x y ≤ M I := by
  classical
  obtain ⟨u,r,⟨_,_,_,h⟩,he⟩ : Cost I (M I) := Nat.find_spec (someCost I)
  obtain ⟨S,hs,asx⟩ := optimal (cut u.C x) u.pi
  obtain ⟨T,ht,aty⟩ := optimal (cut u.C y) u.pi
  have a := enlarge (show S ⊆ S ∪ T from Finset.subset_union_left) asx
  have b := enlarge (show T ⊆ S ∪ T from Finset.subset_union_right) aty
  have eq := a.trans b.symm
  rw [twice, twice] at eq
  have h₀ := dle _ eq
  have h₁ := Finset.card_union_le u.C (S ∪ T)
  have h₂ := Finset.card_union_le S T
  have h₃ := h x hx
  have h₄ := h y hy
  unfold value at h₃ h₄
  omega

theorem terminal {s : ℕ} (hs : M I = d+s) (u : Node n) (hu : u.inv I)
    (hl : u.depth = 2*s) : u.m = d-s ∧ u.L d ≤ 8*d := by
  have := M_le I
  unfold Node.inv at hu
  unfold Node.L
  omega
end P007
#print axioms P007.propagate
#print axioms P007.actualDiameter
#print axioms P007.terminal
