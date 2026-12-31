import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

-- Field instance from Mathlib.Algebra.Field.ZMod (Chris Hughes, Apache-2.0).
namespace ZMod
variable (p : ℕ) [hp : Fact p.Prime]
private theorem frameMulInv (a : ZMod p) (h : a ≠ 0) : a * a⁻¹ = 1 := by
  obtain ⟨k, rfl⟩ := natCast_zmod_surjective a
  apply coe_mul_inv_eq_one
  apply Nat.Coprime.symm
  rwa [Nat.Prime.coprime_iff_not_dvd Fact.out, ← CharP.cast_eq_zero_iff (ZMod p)]
instance frameField : Field (ZMod p) where
  mul_inv_cancel := frameMulInv p
  inv_zero := inv_zero p
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl
end ZMod

namespace Mod26Frame
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
abbrev F := ZMod 13
structure P where
  x : F
  y : F
  z : F

def e1 : P := ⟨1,0,0⟩
def e2 : P := ⟨0,1,0⟩
def e3 : P := ⟨0,0,1⟩
def one : P := ⟨1,1,1⟩
def det (p q r : P) : F :=
  p.x*(q.y*r.z-q.z*r.y)+p.y*(q.z*r.x-q.x*r.z)+p.z*(q.x*r.y-q.y*r.x)

def coords (a b c p : P) : P := ⟨det p b c, det a p c, det a b p⟩

theorem coords_det (a b c p q r : P) :
    det (coords a b c p) (coords a b c q) (coords a b c r) =
      det a b c ^ 2 * det p q r := by
  simp only [coords, det]
  ring

theorem frame_axes (a b c : P) :
    coords a b c a = ⟨det a b c,0,0⟩ ∧
    coords a b c b = ⟨0,det a b c,0⟩ ∧
    coords a b c c = ⟨0,0,det a b c⟩ := by
  have h (p q : P) : det p p q = 0 ∧ det p q p = 0 ∧ det q p p = 0 := by
    constructor
    · unfold det; ring
    constructor <;> unfold det <;> ring
  simp [coords,(h a b).2.1,(h a c).1,(h b c).1,(h b a).2.2,(h c b).2.1,(h c a).2.2]

def diag (s p : P) : P := ⟨s.x*p.x,s.y*p.y,s.z*p.z⟩

def frameMap (a b c d p : P) : P :=
  let t := coords a b c d
  diag ⟨t.y*t.z,t.x*t.z,t.x*t.y⟩ (coords a b c p)

theorem frameMap_fourth (a b c d : P) :
    let t := coords a b c d
    frameMap a b c d d = ⟨t.x*t.y*t.z,t.x*t.y*t.z,t.x*t.y*t.z⟩ := by
  dsimp [frameMap, diag]
  congr 1 <;> ring

theorem diag_det (s p q r : P) :
    det (diag s p) (diag s q) (diag s r) = s.x*s.y*s.z*det p q r := by
  simp only [diag,det]
  ring

theorem frameMap_det (a b c d p q r : P) :
    let t := coords a b c d
    det (frameMap a b c d p) (frameMap a b c d q) (frameMap a b c d r) =
       ((t.y*t.z)*(t.x*t.z)*(t.x*t.y)) * (det a b c ^ 2 * det p q r) := by
  simp only [frameMap,diag_det,coords_det]

def chart (x y : F) : P := ⟨x,y,1⟩
def admissible (x y : F) : Prop :=
  x ≠ 0 ∧ y ≠ 0 ∧ x ≠ 1 ∧ y ≠ 1 ∧ x ≠ y

theorem chart_iff (x y : F) :
    (det e1 e2 (chart x y) ≠ 0 ∧ det e1 e3 (chart x y) ≠ 0 ∧
     det e2 e3 (chart x y) ≠ 0 ∧ det e1 one (chart x y) ≠ 0 ∧
     det e2 one (chart x y) ≠ 0 ∧ det e3 one (chart x y) ≠ 0) ↔
    admissible x y := by
  have ha : (0:F) ≠ x-1 ↔ x ≠ 1 := by rw [ne_comm,sub_ne_zero]
  have hb : (0:F) ≠ 1-y ↔ y ≠ 1 := by rw [ne_comm,sub_ne_zero,ne_comm]
  simp [det,e1,e2,e3,one,chart,admissible,sub_ne_zero,ne_comm,and_left_comm] <;>
    simp [← ne_eq, ha, hb, and_comm, and_left_comm]

def quad (u v w : F) (p : P) : F :=
  u*p.y*p.z + v*p.x*p.z + w*p.x*p.y
def conic (x y : F) : P → F :=
  quad (x*(y-1)) (y*(1-x)) (x-y)

theorem conic_five (x y : F) :
    conic x y e1 = 0 ∧ conic x y e2 = 0 ∧ conic x y e3 = 0 ∧
    conic x y one = 0 ∧ conic x y (chart x y) = 0 := by
  simp [conic,quad,e1,e2,e3,one,chart] <;> constructor <;> ring

def polarDet (u v w : F) : F :=
  det ⟨0,w,v⟩ ⟨w,0,u⟩ ⟨v,u,0⟩

theorem conic_nondeg {x y : F} (h : admissible x y) :
    polarDet (x*(y-1)) (y*(1-x)) (x-y) ≠ 0 := by
  obtain ⟨hx,hy,hx1,hy1,hxy⟩ := h
  have hd (u v w : F) : polarDet u v w = 2*u*v*w := by
    unfold polarDet det; ring
  rw [hd]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide)
    (mul_ne_zero hx (sub_ne_zero.mpr hy1))) (mul_ne_zero hy (sub_ne_zero.mpr hx1.symm)))
    (sub_ne_zero.mpr hxy)

theorem conic_unique {x y u v w : F} (h : admissible x y)
    (h1 : quad u v w one = 0) (h2 : quad u v w (chart x y) = 0) :
    ∃ t : F, u = t*(x*(y-1)) ∧ v = t*(y*(1-x)) ∧ w = t*(x-y) := by
  obtain ⟨hx,hy,hx1,hy1,hxy⟩ := h
  simp [quad,one] at h1
  simp [quad,chart] at h2
  let t := w/(x-y)
  have ht : t*(x-y) = w := div_mul_cancel₀ _ (sub_ne_zero.mpr hxy)
  have hu : (x-y)*(u-t*(x*(y-1))) = 0 := by
    linear_combination x*h1 - h2 - x*(y-1)*ht
  have hv : (x-y)*(v-t*(y*(1-x))) = 0 := by
    linear_combination h2 - y*h1 - y*(1-x)*ht
  exact ⟨t,sub_eq_zero.mp ((mul_eq_zero.mp hu).resolve_left (sub_ne_zero.mpr hxy)),
    sub_eq_zero.mp ((mul_eq_zero.mp hv).resolve_left (sub_ne_zero.mpr hxy)),ht.symm⟩

#print axioms coords_det
#print axioms frame_axes
#print axioms frameMap_fourth
#print axioms frameMap_det
#print axioms chart_iff
#print axioms conic_five
#print axioms conic_nondeg
#print axioms conic_unique
end Mod26Frame

namespace Mod26Bridge
open Mod26Frame
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
abbrev F₂ := ZMod 2
abbrev APoint (K : Type) := K × K
def crt : ZMod 26 ≃+* F₂ × F := ZMod.chineseRemainder (by decide : Nat.Coprime 2 13)
def proj2 (p : APoint (ZMod 26)) : APoint F₂ := ((crt p.1).1,(crt p.2).1)
def proj13 (p : APoint (ZMod 26)) : APoint F := ((crt p.1).2,(crt p.2).2)
def aff (p : APoint F) : P := chart p.1 p.2
def onLine {K : Type} [Ring K] (o d p : APoint K) : Prop :=
  ∃ t : K, p.1 = o.1 + t*d.1 ∧ p.2 = o.2 + t*d.2
def primitive (d : APoint (ZMod 26)) : Prop :=
  proj2 d ≠ (0,0) ∧ proj13 d ≠ (0,0)

theorem coordinate_inj {p q : ZMod 26} (h₂ : (crt p).1 = (crt q).1)
    (h₁₃ : (crt p).2 = (crt q).2) : p = q :=
  crt.injective (Prod.ext h₂ h₁₃)

theorem axis_x_separate {p q : APoint (ZMod 26)}
    (h₂ : (proj2 p).1 = (proj2 q).1) (hne : p.1 ≠ q.1) :
    (proj13 p).1 ≠ (proj13 q).1 := fun h => hne (coordinate_inj h₂ h)

theorem axis_y_separate {p q : APoint (ZMod 26)}
    (h₂ : (proj2 p).2 = (proj2 q).2) (hne : p.2 ≠ q.2) :
    (proj13 p).2 ≠ (proj13 q).2 := fun h => hne (coordinate_inj h₂ h)

theorem line_iff (o d p : APoint (ZMod 26)) :
    onLine o d p ↔ onLine (proj2 o) (proj2 d) (proj2 p) ∧
      onLine (proj13 o) (proj13 d) (proj13 p) := by
  constructor
  · rintro ⟨t,hx,hy⟩
    exact ⟨⟨(crt t).1,by simp [proj2,hx],by simp [proj2,hy]⟩,
      ⟨(crt t).2,by simp [proj13,hx],by simp [proj13,hy]⟩⟩
  · rintro ⟨⟨t,tx,ty⟩,⟨s,sx,sy⟩⟩
    refine ⟨crt.symm (t,s),coordinate_inj ?_ ?_,coordinate_inj ?_ ?_⟩
    · simpa [proj2] using tx
    · simpa [proj13] using sx
    · simpa [proj2] using ty
    · simpa [proj13] using sy

theorem lift_primitive_lines (o₂ d₂ : APoint F₂) (o₁₃ d₁₃ : APoint F)
    (h₂ : d₂ ≠ (0,0)) (h₁₃ : d₁₃ ≠ (0,0)) :
    ∃ o d : APoint (ZMod 26), primitive d ∧ ∀ p,
      onLine o d p ↔ onLine o₂ d₂ (proj2 p) ∧ onLine o₁₃ d₁₃ (proj13 p) := by
  refine ⟨(crt.symm (o₂.1,o₁₃.1), crt.symm (o₂.2,o₁₃.2)),
          (crt.symm (d₂.1,d₁₃.1), crt.symm (d₂.2,d₁₃.2)), ?_, ?_⟩
  · simpa [primitive,proj2,proj13] using And.intro h₂ h₁₃
  · intro p
    simp only [line_iff,proj2,proj13,RingEquiv.apply_symm_apply]

private theorem fieldBezout {K : Type} [Field K] (d : APoint K) (h : d ≠ (0,0)) :
    ∃ u v : K, d.1*u + d.2*v = 1 := by
  by_cases hy : d.2 = 0
  · have hx : d.1 ≠ 0 := fun hx => h (Prod.ext hx hy)
    exact ⟨d.1⁻¹,0,by simp [mul_inv_cancel₀ hx]⟩
  · exact ⟨0,d.2⁻¹,by simp [mul_inv_cancel₀ hy]⟩

theorem primitive_iff_bezout (d : APoint (ZMod 26)) :
    primitive d ↔ ∃ u v : ZMod 26, d.1*u + d.2*v = 1 := by
  constructor
  · intro ⟨h₂,h₁₃⟩
    obtain ⟨u,v,h⟩ := fieldBezout _ h₂
    obtain ⟨s,t,h'⟩ := fieldBezout _ h₁₃
    refine ⟨crt.symm (u,s),crt.symm (v,t),coordinate_inj ?_ ?_⟩
    · simpa [proj2] using h
    · simpa [proj13] using h'
  · rintro ⟨u,v,h⟩
    constructor
    · intro hd
      have h' := congrArg (fun z => (crt z).1) h
      have hx : (crt d.1).1 = 0 := congrArg Prod.fst hd
      have hy : (crt d.2).1 = 0 := congrArg Prod.snd hd
      simpa [hx,hy] using h'
    · intro hd
      have h' := congrArg (fun z => (crt z).2) h
      have hx : (crt d.1).2 = 0 := congrArg Prod.fst hd
      have hy : (crt d.2).2 = 0 := congrArg Prod.snd hd
      simpa [hx,hy] using h'

theorem commonFieldLine {p q r : APoint F} (h : det (aff p) (aff q) (aff r) = 0) :
    ∃ o d : APoint F, d ≠ (0,0) ∧ onLine o d p ∧ onLine o d q ∧ onLine o d r := by
  by_cases hx : p.1 = q.1
  · by_cases hy : p.2 = q.2
    · by_cases hrx : p.1 = r.1
      · refine ⟨p,(0,1),by simp,⟨0,by simp,by simp⟩,
          ⟨q.2-p.2,by simpa using hx.symm,by simp⟩,
          ⟨r.2-p.2,by simpa using hrx.symm,by simp⟩⟩
      · let d : APoint F := (r.1-p.1,r.2-p.2)
        have hne : d ≠ (0,0) := fun he => hrx ((sub_eq_zero.mp (congrArg Prod.fst he)).symm)
        refine ⟨p,d,hne,⟨0,by simp,by simp⟩,
          ⟨0,by simpa using hx.symm,by simpa using hy.symm⟩,
          ⟨1,by simp [d],by simp [d]⟩⟩
    · have hrx : p.1 = r.1 := by
        have ez : (q.2-p.2)*(p.1-r.1) = 0 := by
          unfold aff chart det at h
          linear_combination h + (r.2-p.2)*hx
        exact sub_eq_zero.mp ((mul_eq_zero.mp ez).resolve_left (sub_ne_zero.mpr (Ne.symm hy)))
      refine ⟨p,(0,1),by simp,⟨0,by simp,by simp⟩,
          ⟨q.2-p.2,by simpa using hx.symm,by simp⟩,
          ⟨r.2-p.2,by simpa using hrx.symm,by simp⟩⟩
  · let d : APoint F := (q.1-p.1,q.2-p.2)
    have nz : q.1-p.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
    have hne : d ≠ (0,0) := fun he => nz (congrArg Prod.fst he)
    let t := (r.1-p.1)/(q.1-p.1)
    have ht : t*(q.1-p.1) = r.1-p.1 := div_mul_cancel₀ _ nz
    have ey : (q.1-p.1)*(r.2-(p.2+t*(q.2-p.2))) = 0 := by
      unfold aff chart det at h
      linear_combination h - (q.2-p.2)*ht
    refine ⟨p,d,hne,⟨0,by simp,by simp⟩,⟨1,by simp [d],by simp [d]⟩,
        ⟨t,?_,?_⟩⟩
    · change r.1 = p.1+t*(q.1-p.1)
      rw [ht]
      ring
    · exact sub_eq_zero.mp ((mul_eq_zero.mp ey).resolve_left nz)

theorem determinant_lift (p q r : APoint (ZMod 26))
    (o d : APoint F₂) (hd : d ≠ (0,0))
    (hp : onLine o d (proj2 p)) (hq : onLine o d (proj2 q))
    (hr : onLine o d (proj2 r))
    (h : det (aff (proj13 p)) (aff (proj13 q)) (aff (proj13 r)) = 0) :
    ∃ a v : APoint (ZMod 26), primitive v ∧
      onLine a v p ∧ onLine a v q ∧ onLine a v r := by
  obtain ⟨b,w,hw,hp',hq',hr'⟩ := commonFieldLine h
  obtain ⟨a,v,hv,hh⟩ := lift_primitive_lines o d b w hd hw
  exact ⟨a,v,hv,(hh p).mpr ⟨hp,hp'⟩,(hh q).mpr ⟨hq,hq'⟩,(hh r).mpr ⟨hr,hr'⟩⟩

def Arc (S : Finset P) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → p ≠ r → q ≠ r → det p q r ≠ 0

theorem det_vertical (p q : APoint F) : det (aff p) (aff q) e2 = q.1-p.1 := by
  simp [aff,chart,e2,det]
  ring
theorem det_horizontal (p q : APoint F) : det (aff p) (aff q) e1 = p.2-q.2 := by
  simp [aff,chart,e1,det,sub_eq_add_neg]

theorem det_cycle (p q r : P) : det p q r = det q r p := by unfold det; ring
theorem det_swap (p q r : P) : det p q r = -det q p r := by unfold det; ring

theorem arc_insert [DecidableEq P] {S : Finset P} {d : P}
    (h : Arc S) (hd : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → det p q d ≠ 0) :
    Arc (insert d S) := by
  intro p hp q hq r hr hpq hpr hqr
  rcases Finset.mem_insert.mp hp with rfl|hpS
  · have hq' := (Finset.mem_insert.mp hq).resolve_left hpq.symm
    have hr' := (Finset.mem_insert.mp hr).resolve_left hpr.symm
    rw [det_cycle]
    exact hd q hq' r hr' hqr
  · rcases Finset.mem_insert.mp hq with rfl|hqS
    · have hr' := (Finset.mem_insert.mp hr).resolve_left hqr.symm
      rw [det_swap,det_cycle _ p r]
      exact neg_ne_zero.mpr (hd p hpS r hr' hpr)
    · rcases Finset.mem_insert.mp hr with rfl|hrS
      · exact hd p hpS q hqS hpq
      · exact h p hpS q hqS r hrS hpq hpr hqr

theorem add_vertical [DecidableEq P] {S : Finset P} (h : Arc S)
    (hAff : ∀ p ∈ S, ∃ a : APoint F, p = aff a)
    (hx : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.x ≠ q.x) : Arc (insert e2 S) := by
  apply arc_insert h
  intro p hp q hq hne
  have h' := hx p hp q hq hne
  obtain ⟨a,rfl⟩ := hAff p hp
  obtain ⟨b,rfl⟩ := hAff q hq
  rw [det_vertical]
  exact sub_ne_zero.mpr h'.symm

theorem add_horizontal [DecidableEq P] {S : Finset P} (h : Arc S)
    (hAff : ∀ p ∈ S, ∃ a : APoint F, p = aff a)
    (hy : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.y ≠ q.y) : Arc (insert e1 S) := by
  apply arc_insert h
  intro p hp q hq hne
  have h' := hy p hp q hq hne
  obtain ⟨a,rfl⟩ := hAff p hp
  obtain ⟨b,rfl⟩ := hAff q hq
  rw [det_horizontal]
  exact sub_ne_zero.mpr h'

theorem normalized_same_conic {x y u v w u' v' w' : F} (h : admissible x y)
    (h₁ : quad u v w one = 0) (h₂ : quad u v w (chart x y) = 0) (hn : w ≠ 0)
    (h₁' : quad u' v' w' one = 0) (h₂' : quad u' v' w' (chart x y) = 0) (hn' : w' ≠ 0)
    (p : P) : quad u v w p = 0 ↔ quad u' v' w' p = 0 := by
  obtain ⟨t,rfl,rfl,rfl⟩ := conic_unique h h₁ h₂
  obtain ⟨s,rfl,rfl,rfl⟩ := conic_unique h h₁' h₂'
  have ht : t ≠ 0 := fun hz => hn (by simp [hz])
  have hs : s ≠ 0 := fun hz => hn' (by simp [hz])
  have pull (a : F) :
      quad (a*(x*(y-1))) (a*(y*(1-x))) (a*(x-y)) p = a*conic x y p := by
    unfold conic quad
    ring
  simp only [pull,mul_eq_zero,ht,hs,false_or]

section Uniform
variable [DecidableEq P]
def conicThrough (Q : P → Prop) (S : Finset P) := ∀ p ∈ S, Q p

theorem uniform_branch (Conic : (P → Prop) → Prop) (A B C : Finset P)
    (hArcV : Arc (A ∪ B)) (hArcH : Arc (A ∪ C))
    (hAff : ∀ p ∈ A ∪ B ∪ C, ∃ a : APoint F, p = aff a)
    (hx : ∀ p ∈ A ∪ B, ∀ q ∈ A ∪ B, p ≠ q → p.x ≠ q.x)
    (hy : ∀ p ∈ A ∪ C, ∀ q ∈ A ∪ C, p ≠ q → p.y ≠ q.y)
    (nV : (insert e2 (A ∪ B)).card = 13) (nH : (insert e1 (A ∪ C)).card = 13)
    (nA : 5 ≤ A.card) (nU : 14 < (A ∪ B ∪ C).card)
    (class13 : ∀ S : Finset P, Arc S → S.card = 13 →
      ∃ Q, Conic Q ∧ conicThrough Q S)
    (unique5 : ∀ S : Finset P, Arc S → 5 ≤ S.card → ∀ Q R,
      Conic Q → Conic R → conicThrough Q S → conicThrough R S → ∀ p, Q p ↔ R p)
    (bound14 : ∀ Q, Conic Q → ∀ S : Finset P,
      (∀ p ∈ S, ∃ a : APoint F, p = aff a) → conicThrough Q S → S.card ≤ 14) :
    False := by
  have hv := add_vertical hArcV (fun p hp => hAff p (Finset.mem_union_left _ hp)) hx
  have hh := add_horizontal hArcH (fun p hp => hAff p
    (by rcases Finset.mem_union.mp hp with h|h
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
        · exact Finset.mem_union_right _ h)) hy
  obtain ⟨Q,hQ,hQV⟩ := class13 _ hv nV
  obtain ⟨R,hR,hRH⟩ := class13 _ hh nH
  have hA : Arc A := fun p hp q hq r hr =>
    hArcV p (Finset.mem_union_left _ hp) q (Finset.mem_union_left _ hq)
      r (Finset.mem_union_left _ hr)
  have eq := unique5 A hA nA Q R hQ hR
    (fun p hp => hQV p (Finset.mem_insert_of_mem (Finset.mem_union_left _ hp)))
    (fun p hp => hRH p (Finset.mem_insert_of_mem (Finset.mem_union_left _ hp)))
  apply (Nat.not_lt_of_ge (bound14 Q hQ _ hAff ?_)) nU
  intro p hp
  rcases Finset.mem_union.mp hp with h|h
  · exact hQV p (Finset.mem_insert_of_mem h)
  · exact (eq p).mpr (hRH p (Finset.mem_insert_of_mem (Finset.mem_union_right _ h)))
end Uniform

#print axioms coordinate_inj
#print axioms axis_x_separate
#print axioms axis_y_separate
#print axioms lift_primitive_lines
#print axioms primitive_iff_bezout
#print axioms determinant_lift
#print axioms add_vertical
#print axioms add_horizontal
#print axioms normalized_same_conic
#print axioms uniform_branch
end Mod26Bridge

namespace Cap26
abbrev Pt := Fin 26 × Fin 26

def aligned (p q r : Pt) : Prop :=
  ∃ x y a b : Nat, Nat.gcd (Nat.gcd a b) 26 = 1 ∧
    ∀ u : Pt, u = p ∨ u = q ∨ u = r →
      ∃ t : Nat, (x+t*a)%26 = u.1.val ∧ (y+t*b)%26 = u.2.val

def Cap (l : List Pt) : Prop :=
  l.Nodup ∧
  (∀ p ∈ l, ∀ q ∈ l, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2) ∧
  (∀ p ∈ l, ∀ q ∈ l, ∀ r ∈ l, p ≠ q → p ≠ r → q ≠ r → ¬aligned p q r)

theorem extract {l : List Pt} (h : Cap l) (n : 23 ≤ l.length) :
    ∃ t : List Pt, t.Sublist l ∧ Cap t ∧ t.length = 23 := by
  have sub := List.take_sublist 23 l
  refine ⟨l.take 23,sub,⟨h.1.sublist sub,?_,?_⟩,by simp [List.length_take,n]⟩
  · exact fun p hp q hq => h.2.1 p (sub.subset hp) q (sub.subset hq)
  · exact fun p hp q hq r hr => h.2.2 p (sub.subset hp) q (sub.subset hq) r (sub.subset hr)

def count (x y : Nat) (l : List Pt) : Nat :=
  (l.filter fun p => p.1.val%2 == x && p.2.val%2 == y).length

theorem total (l : List Pt) :
    count 0 0 l + count 0 1 l + count 1 0 l + count 1 1 l = l.length := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    unfold count at *
    have e : p.1.val%2 = 0 ∨ p.1.val%2 = 1 := by omega
    have f : p.2.val%2 = 0 ∨ p.2.val%2 = 1 := by omega
    rcases e with e|e <;> rcases f with f|f <;>
      simp [e,f] <;> omega

def Pairs (a b c d n : Nat) :=
  a+b ≤ n ∧ a+c ≤ n ∧ a+d ≤ n ∧ b+c ≤ n ∧ b+d ≤ n ∧ c+d ≤ n

def profile (l : List Pt) (P : Nat → Nat → Nat → Nat → Prop) :=
  P (count 0 0 l) (count 0 1 l) (count 1 0 l) (count 1 1 l)

end Cap26



namespace Cap26
def fork (a b c d : Nat) : Prop :=
  6 ≤ a ∧ a ≤ 9 ∧ ((12 ≤ a+b ∧ 12 ≤ a+c) ∨
    (12 ≤ a+b ∧ 13 ≤ a+d) ∨ (12 ≤ a+c ∧ 13 ≤ a+d))
def forks (a b c d : Nat) := fork a b c d ∨ fork b a d c ∨ fork c a d b ∨ fork d b c a

set_option maxHeartbeats 3000000 in
theorem select {a b c d : Nat} (n : a+b+c+d=23) (p : Pairs a b c d 14) :
    forks a b c d := by
  unfold Pairs at p
  have h : a ≤ 9 ∧ b ≤ 9 ∧ c ≤ 9 ∧ d ≤ 9 := by omega
  unfold forks fork
  omega

end Cap26

namespace Cap26
open Mod26Frame Mod26Bridge
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
def π13 (p : Pt) := proj13 p
def X (p : Pt) := (π13 p).1
def Y (p : Pt) := (π13 p).2
def strongArc (S : Finset Pt) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → p ≠ r → q ≠ r →
    det (aff (π13 p)) (aff (π13 q)) (aff (π13 r)) ≠ 0
theorem single (S : Finset Pt) (odd : S.card % 2 = 1) (h : strongArc S) :
    ∃ p ∈ S, ∀ q ∈ S, q ≠ p → X q ≠ X p := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    by_cases hs : ∃ q ∈ S, q ≠ p ∧ X q = X p
    · obtain ⟨q,hq,qp,eq⟩ := hs
      have hq' := Finset.mem_erase.mpr ⟨qp,hq⟩
      let T := (S.erase p).erase q
      have sub : T ⊆ S := fun _ ht => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ht)
      have lt : T ⊂ S := ⟨sub,fun e => (Finset.mem_erase.mp (Finset.mem_of_mem_erase (e hp))).1 rfl⟩
      have ho : T.card % 2 = 1 := by
        have m := Finset.card_pos.mpr ⟨q,hq'⟩
        unfold T
        rw [Finset.card_erase_of_mem hq', Finset.card_erase_of_mem hp]
        rw [Finset.card_erase_of_mem hp] at m
        omega
      obtain ⟨r,hr,uniq⟩ := ih T lt ho (fun a ha b hb c hc => h a (sub ha) b (sub hb) c (sub hc))
      obtain ⟨rq,hr'⟩ := Finset.mem_erase.mp hr
      have rp := (Finset.mem_erase.mp hr').1
      have ne : X r ≠ X p := by
        intro e
        apply h r (sub hr) q hq p hp rq rp qp
        unfold X at e eq
        unfold aff chart det
        simp only [e,eq]
        ring
      refine ⟨r,sub hr,?_⟩
      intro a ha ar
      by_cases ap : a = p
      · exact ap.symm ▸ ne.symm
      by_cases aq : a = q
      · rw [aq,eq]; exact ne.symm
      exact uniq a (Finset.mem_erase.mpr ⟨aq,Finset.mem_erase.mpr ⟨ap,ha⟩⟩) ar
    · exact ⟨p,hp,fun q hq qp eq => hs ⟨q,hq,qp,eq⟩⟩

theorem oddBound (S : Finset Pt) (odd : S.card % 2 = 1) (h : strongArc S) : S.card ≤ 14 := by
  obtain ⟨p,hp,uniq⟩ := single S odd h
  let f (q : Pt) := (Y q-Y p)/(X q-X p)
  have inj : Set.InjOn f ↑(S.erase p) := by
    intro q hq r hr e
    obtain ⟨qp,hqs⟩ := Finset.mem_erase.mp hq
    obtain ⟨rp,hrs⟩ := Finset.mem_erase.mp hr
    by_contra qr
    apply h p hp q hqs r hrs qp.symm rp.symm qr
    have eq := (div_eq_div_iff (sub_ne_zero.mpr (uniq q hqs qp)) (sub_ne_zero.mpr (uniq r hrs rp))).mp e
    unfold X Y at eq
    unfold aff chart det
    linear_combination -eq
  have c := Finset.card_le_card_of_injOn (t := Finset.univ) f (fun _ _ => Finset.mem_univ _) inj
  rw [Finset.card_erase_of_mem hp,Finset.card_univ,ZMod.card] at c
  omega

theorem alignedOf {p q r : Pt} {o d : APoint (ZMod 26)} (hd : primitive d)
    (hp : onLine o d p) (hq : onLine o d q) (hr : onLine o d r) : aligned p q r := by
  obtain ⟨u,v,hu⟩ := (primitive_iff_bezout d).mp hd
  have hh := congrArg ZMod.val hu
  rw [ZMod.val_add,ZMod.val_mul,ZMod.val_mul] at hh
  let g := Nat.gcd (Nat.gcd d.1.val d.2.val) 26
  have dg : g ∣ 26 := Nat.gcd_dvd_right _ _
  have dx : g ∣ d.1.val := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
  have dy : g ∣ d.2.val := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have one : g ∣ 1 := by
    change g ∣ (1 : ZMod 26).val
    rw [← hh]
    exact (Nat.dvd_mod_iff dg).mpr (dvd_add ((Nat.dvd_mod_iff dg).mpr (dvd_mul_of_dvd_left dx _))
      ((Nat.dvd_mod_iff dg).mpr (dvd_mul_of_dvd_left dy _)))
  refine ⟨o.1.val,o.2.val,d.1.val,d.2.val,Nat.eq_one_of_dvd_one one,?_⟩
  intro a ha
  have hh' : onLine o d a := by rcases ha with rfl|rfl|rfl <;> assumption
  obtain ⟨t,tx,ty⟩ := hh'
  refine ⟨t.val,?_,?_⟩
  · change _ = ZMod.val (n:=26) a.1
    rw [tx,ZMod.val_add,ZMod.val_mul,Nat.add_mod_mod]
  · change _ = ZMod.val (n:=26) a.2
    rw [ty,ZMod.val_add,ZMod.val_mul,Nat.add_mod_mod]

def col (l : List Pt) (x y : Nat) :=
  l.filter fun p => p.1.val%2 == x && p.2.val%2 == y

theorem colmem {l : List Pt} {x y : Nat} {p : Pt} (h : p ∈ col l x y) :
    p ∈ l ∧ p.1.val%2 = x ∧ p.2.val%2 = y := by simpa [col] using h

theorem cval (p : Fin 26) : (crt p).1.val = p.val % 2 := by decide +revert
theorem color {l : List Pt} {x y : Nat} {p : Pt} (h : p ∈ col l x y) :
    proj2 p = ((x:F₂),(y:F₂)) := by
  obtain ⟨_,hx,hy⟩ := colmem h
  rw [← hx,← hy,← cval,← cval,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
  rfl

theorem projected {l : List Pt} (hc : Cap l) (x y u v : Nat)
    (ne : ((x:F₂),(y:F₂)) ≠ ((u:F₂),(v:F₂))) :
    let L := col l x y ++ col l u v
    L.Nodup ∧ strongArc L.toFinset := by
  let a : APoint F₂ := (x,y)
  let b : APoint F₂ := (u,v)
  let d : APoint F₂ := (b.1-a.1,b.2-a.2)
  have hd : d ≠ (0,0) := fun e => ne (Prod.ext (sub_eq_zero.mp (congrArg Prod.fst e)).symm
    (sub_eq_zero.mp (congrArg Prod.snd e)).symm)
  let L := col l x y ++ col l u v
  have mem (p : Pt) (h : p ∈ L.toFinset) : p ∈ l ∧ onLine a d (proj2 p) := by
    rcases List.mem_append.mp (List.mem_toFinset.mp h) with t|t
    · exact ⟨(colmem t).1,by rw [color t]; exact ⟨0,by simp [a],by simp [a]⟩⟩
    · exact ⟨(colmem t).1,by rw [color t]; exact ⟨1,by simp [d,b],by simp [d,b]⟩⟩
  constructor
  · exact List.nodup_append'.mpr ⟨hc.1.filter _,hc.1.filter _,
      fun _ h k => ne ((color h).symm.trans (color k))⟩
  · intro p hp q hq r hr pq pr qr e
    obtain ⟨A,V,hV,hp',hq',hr'⟩ := determinant_lift p q r a d hd (mem p hp).2
      (mem q hq).2 (mem r hr).2 e
    exact hc.2.2 p (mem p hp).1 q (mem q hq).1 r (mem r hr).1 pq pr qr
      (alignedOf hV hp' hq' hr')

theorem two {l : List Pt} (hc : Cap l) (x y u v : Nat)
    (ne : ((x:F₂),(y:F₂)) ≠ ((u:F₂),(v:F₂))) :
    count x y l + count u v l ≤ 14 := by
  let L := col l x y ++ col l u v
  obtain ⟨nd,h⟩ := projected hc x y u v ne
  suffices L.length ≤ 14 by simpa only [L,List.length_append,col,count] using this
  by_contra hn
  let S := (L.take 15).toFinset
  have n : S.card = 15 := by
    rw [show S = _ from rfl,List.toFinset_card_of_nodup (nd.sublist (List.take_sublist 15 L)),
      List.length_take, Nat.min_eq_left (by omega)]
  have sub : S ⊆ L.toFinset := by
    intro p hp
    exact List.mem_toFinset.mpr ((List.take_sublist 15 L).subset (List.mem_toFinset.mp hp))
  have e := oddBound S (by rw [n]) (fun p hp q hq r hr => h p (sub hp) q (sub hq) r (sub hr))
  omega

theorem pair14 (l : List Pt) (hc : Cap l) (_ : l.length = 23) :
    profile l (fun a b c d => Pairs a b c d 14) :=
  ⟨two hc 0 0 0 1 (by decide),two hc 0 0 1 0 (by decide),two hc 0 0 1 1 (by decide),
   two hc 0 1 1 0 (by decide),two hc 0 1 1 1 (by decide),two hc 1 0 1 1 (by decide)⟩

theorem imageArc [DecidableEq P] (S : Finset Pt) (h : strongArc S) :
    Arc (S.image (fun p => aff (π13 p))) ∧
    (3 ≤ S.card → (S.image (fun p => aff (π13 p))).card = S.card) := by
  let f := fun p => aff (π13 p)
  constructor
  · intro x hx y hy z hz xy xz yz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hz
    exact h p hp q hq r hr (mt (congrArg f) xy) (mt (congrArg f) xz) (mt (congrArg f) yz)
  · intro n
    apply Finset.card_image_of_injOn
    intro p hp q hq e
    by_contra ne
    have m : 0 < ((S.erase p).erase q).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm ne,hq⟩),
        Finset.card_erase_of_mem hp]
      omega
    obtain ⟨r,hr⟩ := Finset.card_pos.mp m
    obtain ⟨rq,hr'⟩ := Finset.mem_erase.mp hr
    obtain ⟨rp,hrs⟩ := Finset.mem_erase.mp hr'
    apply h p hp q hq r hrs ne rp.symm rq.symm
    change aff (π13 p) = aff (π13 q) at e
    rw [e]
    unfold det
    ring
#print axioms imageArc
#print axioms projected
#print axioms pair14
end Cap26


namespace Cap26
open Mod26Frame Mod26Bridge Finset
variable [DecidableEq P]
def Affine (A : Finset P) := ∀ p ∈ A, ∃ a : APoint F, p = aff a
def Nice (A : Finset P) := ∀ p ∈ A, (∃ a : APoint F, p = aff a) ∨ p=e1 ∨ p=e2
def Axis (S : Finset P) :=
  (∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.x ≠ q.x) ∨
  (∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.y ≠ q.y)

def Paper (a b c d : Nat) := ∃ A B C D : Finset P,
  A.card = a ∧ B.card = b ∧ C.card = c ∧ D.card = d ∧
  Affine A ∧ Affine B ∧ Affine C ∧ Affine D ∧
  Disjoint A B ∧ Disjoint A C ∧ Disjoint A D ∧
  Disjoint B C ∧ Disjoint B D ∧ Disjoint C D ∧
  Arc (A ∪ B) ∧ Arc (A ∪ C) ∧ Arc (A ∪ D) ∧ Axis (A ∪ B) ∧ Axis (A ∪ C)

def Extended (A B S : Finset P) :=
  A ⊆ S ∧ S.card = 13 ∧ Arc S ∧ Nice S ∧
    ∀ p ∈ S, p ∈ A ∪ B ∨ p = e1 ∨ p = e2

theorem extendPair {A B : Finset P} (ha : A.card ≤ 9)
    (fa : Affine A) (fb : Affine B) (dis : Disjoint A B)
    (ar : Arc (A ∪ B)) (budget : 13 ≤ A.card+B.card ∨
      (12 ≤ A.card+B.card ∧ Axis (A ∪ B))) : ∃ S, Extended A B S := by
  have f : Affine (A ∪ B) := fun p hp => (mem_union.mp hp).elim (fa p) (fb p)
  have ext : ∃ T : Finset P, A ⊆ T ∧ 13 ≤ T.card ∧ Arc T ∧
      ∀ p ∈ T, p ∈ A ∪ B ∨ p = e1 ∨ p = e2 := by
    rcases budget with h|⟨h,hx|hy⟩
    · exact ⟨A ∪ B,subset_union_left,by rwa [card_union_of_disjoint dis],ar,fun _ hp => Or.inl hp⟩
    · have ne : e2 ∉ A ∪ B := by
        intro he
        obtain ⟨v,hv⟩ := f _ he
        have hn := congrArg P.z hv
        exact (by decide : (0:F) ≠ 1) hn
      refine ⟨insert e2 (A ∪ B),fun _ hp => mem_insert_of_mem (mem_union_left _ hp),
        by rw [card_insert_of_notMem ne,card_union_of_disjoint dis]; omega,
        add_vertical ar f hx,?_⟩
      intro p hp
      exact (mem_insert.mp hp).elim (fun g => Or.inr (Or.inr g)) Or.inl
    · have ne : e1 ∉ A ∪ B := by
        intro he
        obtain ⟨v,hv⟩ := f _ he
        have hn := congrArg P.z hv
        exact (by decide : (0:F) ≠ 1) hn
      refine ⟨insert e1 (A ∪ B),fun _ hp => mem_insert_of_mem (mem_union_left _ hp),
        by rw [card_insert_of_notMem ne,card_union_of_disjoint dis]; omega,
        add_horizontal ar f hy,?_⟩
      intro p hp
      exact (mem_insert.mp hp).elim (fun g => Or.inr (Or.inl g)) Or.inl
  obtain ⟨T,at',nt,ht,et⟩ := ext
  obtain ⟨S,as',st,ns⟩ := exists_subsuperset_card_eq at' (by omega : A.card ≤ 13) nt
  exact ⟨S,as',ns,fun p hp q hq r hr => ht p (st hp) q (st hq) r (st hr),
    fun p hp => (et p (st hp)).imp_left (f p),fun p hp => et p (st hp)⟩

def Double := ∃ A S T : Finset P, A ⊆ S ∧ A ⊆ T ∧ Affine A ∧ 6 ≤ A.card ∧
  S.card = 13 ∧ T.card = 13 ∧ Arc S ∧ Arc T ∧ Nice S ∧ Nice T ∧ 15 ≤ (S ∪ T).card

theorem overlap {A B C : Finset P} (fa : Affine A) (lo : 6 ≤ A.card)
    (hi : A.card ≤ 9) (dis : Disjoint B C)
    (u : ∃ S, Extended A B S) (v : ∃ T, Extended A C T) : Double := by
  obtain ⟨S,hs,ns,us,fs,es⟩ := u
  obtain ⟨T,ht,nt,ut,ft,et⟩ := v
  refine ⟨A,S,T,hs,ht,fa,lo,ns,nt,us,ut,fs,ft,?_⟩
  have h : S ∩ T ⊆ insert e1 (insert e2 A) := by
    intro p hp
    simp only [mem_insert]
    rcases es p (mem_inter.mp hp).1 with h|h|h
    · rcases mem_union.mp h with h|h
      · exact Or.inr (Or.inr h)
      rcases et p (mem_inter.mp hp).2 with g|g|g
      · exact Or.inr (Or.inr ((mem_union.mp g).resolve_right (disjoint_left.mp dis h)))
      · exact Or.inl g
      · exact Or.inr (Or.inl g)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  have h1 := card_le_card h
  have h2 := card_insert_le e1 (insert e2 A)
  have h3 := card_insert_le e2 A
  have h4 := card_inter_add_card_union S T
  omega

theorem makeDouble {a b c d : Nat} (f : fork a b c d) (p : Paper a b c d) : Double := by
  obtain ⟨A,B,C,D,rfl,rfl,rfl,rfl,fa,fb,fc,fd,ab,ac,ad,bc,bd,cd,x,y,z,i,j⟩ := p
  obtain ⟨lo,hi,h⟩ := f
  have u := extendPair hi fa fb ab x
  have v := extendPair hi fa fc ac y
  have w := extendPair hi fa fd ad z
  rcases h with h|h|h
  · exact overlap fa lo hi bc (u (.inr ⟨h.1,i⟩)) (v (.inr ⟨h.2,j⟩))
  · exact overlap fa lo hi bd (u (.inr ⟨h.1,i⟩)) (w (.inl h.2))
  · exact overlap fa lo hi cd (v (.inr ⟨h.1,j⟩)) (w (.inl h.2))
end Cap26

namespace Cap26
open Mod26Frame
variable [DecidableEq P]
def Four (a b c d : Nat) :=
  Paper a b c d ∧ Paper b a d c ∧ Paper c a d b ∧ Paper d b c a
theorem fromFour {a b c d : Nat} (h : forks a b c d) (p : Four a b c d) : Double := by
  rcases h with h|h|h|h
  · exact makeDouble h p.1
  · exact makeDouble h p.2.1
  · exact makeDouble h p.2.2.1
  · exact makeDouble h p.2.2.2

open Mod26Bridge Finset

def piece (l : List Pt) (x y : Nat) := (col l x y).toFinset.image (fun p => aff (π13 p))
theorem fa (l : List Pt) (x y : Nat) : Affine (piece l x y) := by
  intro p hp
  obtain ⟨a,_,rfl⟩ := mem_image.mp hp
  exact ⟨π13 a,rfl⟩

theorem combine {l : List Pt} (hc : Cap l) (x y u v : Nat)
    (ne : ((x:F₂),(y:F₂)) ≠ ((u:F₂),(v:F₂))) (n : 3 ≤ count x y l + count u v l) :
    (piece l x y).card = count x y l ∧ (piece l u v).card = count u v l ∧
      Disjoint (piece l x y) (piece l u v) ∧ Arc (piece l x y ∪ piece l u v) := by
  obtain ⟨nd,h⟩ := projected hc x y u v ne
  obtain ⟨ar,eq⟩ := imageArc _ h
  rw [List.toFinset_card_of_nodup nd,List.length_append] at eq
  specialize eq n
  rw [List.toFinset_append,image_union] at ar eq
  have cx : (piece l x y).card ≤ count x y l :=
    card_image_le.trans (List.toFinset_card_le _)
  have cy : (piece l u v).card ≤ count u v l :=
    card_image_le.trans (List.toFinset_card_le _)
  change (piece l x y ∪ piece l u v).card = count x y l + count u v l at eq
  have ci := card_inter_add_card_union (piece l x y) (piece l u v)
  refine ⟨by omega,by omega,?_,ar⟩
  exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))

theorem axisPair {l : List Pt} (hc : Cap l) (x y u v : Nat) (e : x=u ∨ y=v) :
    Axis (piece l x y ∪ piece l u v) := by
  have rep (p : P) (hp : p ∈ piece l x y ∪ piece l u v) :
      ∃ a ∈ l, aff (π13 a) = p ∧ (proj2 a = ((x:F₂),(y:F₂)) ∨ proj2 a = ((u:F₂),(v:F₂))) := by
    rcases mem_union.mp hp with h|h
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      have m := List.mem_toFinset.mp ha
      exact ⟨a,(colmem m).1,rfl,.inl (color m)⟩
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      have m := List.mem_toFinset.mp ha
      exact ⟨a,(colmem m).1,rfl,.inr (color m)⟩
  rcases e with rfl|rfl
  · left
    intro p hp q hq pq
    obtain ⟨a,ha,rfl,ea⟩ := rep p hp
    obtain ⟨b,hb,rfl,eb⟩ := rep q hq
    have ne : a ≠ b := fun h => pq (congrArg (fun c => aff (π13 c)) h)
    exact axis_x_separate (p:=a) (q:=b) (by rcases ea with e|e <;> rcases eb with f|f <;> rw [e,f])
      (hc.2.1 a ha b hb ne).1
  · right
    intro p hp q hq pq
    obtain ⟨a,ha,rfl,ea⟩ := rep p hp
    obtain ⟨b,hb,rfl,eb⟩ := rep q hq
    have ne : a ≠ b := fun h => pq (congrArg (fun c => aff (π13 c)) h)
    exact axis_y_separate (p:=a) (q:=b) (by rcases ea with e|e <;> rcases eb with f|f <;> rw [e,f])
      (hc.2.1 a ha b hb ne).2
theorem actual (l : List Pt) (hc : Cap l) (n : l.length = 23) : profile l Four := by
  have p := pair14 l hc n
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

#print axioms actual
end Cap26
namespace Arc13
abbrev Pt := Nat × Nat × Nat
def frame : List Pt := [(1,0,0),(0,1,0),(0,0,1),(1,1,1)]
def pool : List Pt := (List.range 13).flatMap fun i =>
  ((List.range 13).filter fun j => 2 ≤ i && 2 ≤ j && i != j).map fun j => (i,j,1)
def good (a b c : Pt) : Bool :=
  let (x,y,z) := a
  let (u,v,w) := b
  let (r,s,t) := c
  (x*v*t+y*w*r+z*u*s)%13 != (x*w*s+y*u*t+z*v*r)%13
def onQ (a b c : Nat) (p : Pt) : Bool :=
  let (x,y,z) := p
  (a*x*y+b*x*z+c*y*z)%13 == 0
def cert (S : List Pt) : Bool :=
  match S with
  | [] => false
  | (x,y,_) :: _ =>
    let a := (x+13-y)%13
    let b := (y+169-x*y)%13
    let c := (x*y+13-x)%13
    (2*a*b*c)%13 != 0 && S.all (onQ a b c)
def scan (r : Nat) (f : Pt → List Pt → Bool) : List Pt → Bool
  | [] => true
  | x::xs => if xs.length < r then true else f x xs && scan r f xs
def walk : Nat → List Pt → List Pt → Bool
  | 0,S,_ => cert S
  | r+1,S,P => scan r (fun x xs =>
      walk r (x::S) (xs.filter fun y => S.all (good y x))) P

def Arc (S : List Pt) := ∀ a b c, [a,b,c].Sublist S → good a b c = true
theorem step {r : Nat} {f : Pt → List Pt → Bool} {P R : List Pt} {x : Pt}
    (ok : scan r f P = true) (sub : (x::R).Sublist P) (len : R.length = r) :
    ∃ xs, R.Sublist xs ∧ f x xs = true := by
  induction P with
  | nil => simp at sub
  | cons a P ih =>
    have h := sub.length_le
    simp only [List.length_cons] at h
    rw [scan,if_neg (by omega),Bool.and_eq_true] at ok
    rcases List.sublist_cons_iff.mp sub with h'|⟨t,e,h'⟩
    · exact ih ok.2 h'
    · cases e
      exact ⟨P,h',ok.1⟩
theorem sound {r : Nat} {S P R : List Pt}
    (ok : walk r S P = true) (sub : R.Sublist P) (len : R.length = r)
    (arc : Arc (R.reverse ++ S)) : cert (R.reverse ++ S) = true := by
  induction r generalizing S P R with
  | zero =>
    have h : R = [] := by simpa using len
    subst R
    simpa [walk] using ok
  | succ r ih =>
    cases R with
    | nil => simp at len
    | cons x R =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      rw [walk] at ok
      obtain ⟨xs,hr,hf⟩ := step ok sub len
      simp only [List.reverse_cons,List.append_assoc,List.singleton_append] at arc ⊢
      apply ih hf _ len arc
      have h : R.filter (fun y => S.all (good y x)) = R := by
        apply List.filter_eq_self.mpr
        intro y hy
        apply List.all_eq_true.mpr
        intro z hz
        exact arc y x z ((List.singleton_sublist.mpr (List.mem_reverse.mpr hy)).append
          ((List.singleton_sublist.mpr hz).cons₂ x))
      exact h ▸ hr.filter (fun y => S.all (good y x))

theorem verify : walk 9 frame pool = true := by native_decide
theorem frame13 (R : List Pt) (sub : R.Sublist pool) (len : R.length = 9)
    (arc : Arc (R.reverse ++ frame)) :
    ∃ a b c : Nat, a < 13 ∧ b < 13 ∧ c < 13 ∧ (2*a*b*c)%13 ≠ 0 ∧ ∀ p ∈ R.reverse ++ frame, onQ a b c p = true := by
  have h := sound verify sub len arc
  generalize R.reverse ++ frame = S at h ⊢
  cases S with
  | nil => simp [cert] at h
  | cons p S =>
    rcases p with ⟨x,y,z⟩
    simp only [cert,Bool.and_eq_true,bne_iff_ne,List.all_eq_true] at h
    exact ⟨(x+13-y)%13,(y+169-x*y)%13,(x*y+13-x)%13,by omega,by omega,by omega,h⟩
#print axioms sound
#print axioms frame13
theorem lenLe {A B : List Pt} (nd : A.Nodup) (sub : A ⊆ B) : A.length ≤ B.length := by
  induction A generalizing B with
  | nil => simp
  | cons x A ih =>
    obtain ⟨hn,nt⟩ := List.nodup_cons.mp nd
    have h : x ∈ B := sub (by simp)
    have ss : A ⊆ B.erase x := by
      intro y hy
      apply (List.mem_erase_of_ne (show y ≠ x from fun e => hn (e ▸ hy))).mpr
      exact sub (by simp [hy])
    have t := ih nt ss
    rw [List.length_erase_of_mem h] at t
    have p : 1 ≤ B.length := (List.singleton_sublist.mpr h).length_le
    simp only [List.length_cons]
    omega
theorem unordered (S : List Pt) (sn : S.Nodup) (sl : S.length = 13)
    (inc : frame ⊆ S) (sub : S ⊆ pool ++ frame)
    (hg : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z → good x y z = true) :
    ∃ a b c : Nat, a < 13 ∧ b < 13 ∧ c < 13 ∧ (2*a*b*c)%13 ≠ 0 ∧ ∀ p ∈ S, onQ a b c p = true := by
  let R := pool.filter (fun p => decide (p ∈ S))
  have rs : R.Sublist pool := List.filter_sublist
  have nd := (rs.reverse.append (List.Sublist.refl frame)).nodup
    (by native_decide : (pool.reverse ++ frame).Nodup)
  have eq (x : Pt) : x ∈ R.reverse ++ frame ↔ x ∈ S := by
    simp only [R,List.mem_append,List.mem_reverse,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h=>h.elim (fun t=>t.2) (fun t=>inc t),
      fun h=>(List.mem_append.mp (sub h)).elim (fun t=>Or.inl ⟨t,h⟩) Or.inr⟩
  have len := Nat.le_antisymm (lenLe nd (fun {x} h => (eq x).mp h))
    (lenLe sn (fun {x} h => (eq x).mpr h))
  rw [sl] at len
  simp [frame] at len
  have arc : Arc (R.reverse ++ frame) := by
    intro x y z t
    have h := t.nodup nd
    simp at h
    exact hg x ((eq x).mp (t.subset (by simp))) y ((eq y).mp (t.subset (by simp)))
      z ((eq z).mp (t.subset (by simp))) h.1.1 h.1.2 h.2
  obtain ⟨a,b,c,ha,hb,hc,h,on⟩ := frame13 R rs (by omega) arc
  exact ⟨a,b,c,ha,hb,hc,h,fun p hp => on p ((eq p).mpr hp)⟩
#print axioms unordered
end Arc13

namespace Arc13
def canon (p : Pt) : List Pt :=
  let x := p.1
  let y := p.2.1
  (pool ++ frame).filter (onQ ((x+13-y)%13) ((y+169-x*y)%13) ((x*y+13-x)%13))

def checked (a b c : Nat) : Bool :=
  if (2*a*b*c)%13 != 0 && onQ a b c (1,1,1) then
    pool.all fun p => !onQ a b c p ||
      ((canon p).length ≤ 14 && (pool ++ frame).all (fun x => !onQ a b c x || decide (x ∈ canon p)))
  else true

theorem table : (List.range 13).all (fun a => (List.range 13).all (fun b =>
    (List.range 13).all (fun c => checked a b c))) = true := by native_decide

structure Normal (S : List Pt) (p : Pt) : Prop where
  nd : S.Nodup
  len : S.length = 13
  inc : frame ⊆ S
  sub : S ⊆ pool ++ frame
  ok : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z → good x y z = true
  fifth : p ∈ S

theorem contained {S : List Pt} {p : Pt} (hp : p ∈ pool) (u : Normal S p) :
    (canon p).length ≤ 14 ∧ S ⊆ canon p := by
  obtain ⟨a,b,c,ha,hb,hc,hn,h⟩ := unordered S u.nd u.len u.inc u.sub u.ok
  have t := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp table a
    (List.mem_range.mpr ha)) b (List.mem_range.mpr hb)) c (List.mem_range.mpr hc)
  have f := h _ (u.inc (show (1,1,1) ∈ frame by simp [frame]))
  have ht : ((2*a*b*c)%13 != 0 && onQ a b c (1,1,1)) = true := by simp [hn,f]
  simp only [checked,ht,if_true] at t
  have pick := List.all_eq_true.mp t p hp
  simp only [h p u.fifth,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at pick
  refine ⟨pick.1,?_⟩
  intro x hx
  have v := List.all_eq_true.mp pick.2 x (u.sub hx)
  simpa [h x hx] using v

def Joint : Prop := ∃ (S T L : List Pt) (p : Pt), p ∈ pool ∧ Normal S p ∧ Normal T p ∧
  L.Nodup ∧ 15 ≤ L.length ∧ L ⊆ S ++ T

theorem noJoint : ¬Joint := by
  rintro ⟨S,T,L,p,hp,hs,ht,nd,hl,sub⟩
  obtain ⟨h,us⟩ := contained hp hs
  have ut := (contained hp ht).2
  have upper := lenLe nd (B:=canon p) (fun {x} hx => (List.mem_append.mp (sub hx)).elim
    (fun y => us y) (fun y => ut y))
  omega
#print axioms noJoint
end Arc13

namespace Cap26
open Mod26Frame
variable [DecidableEq P]

theorem raw {l : List Pt} (h : Cap l) (n : 23 ≤ l.length) : Double := by
  obtain ⟨t,_,ht,nt⟩ := extract h n
  exact fromFour (select ((total t).trans nt) (pair14 t ht nt)) (actual t ht nt)

theorem terminal (transport : Double → Arc13.Joint) {l : List Pt} (h : Cap l) :
    l.length ≤ 22 := by
  apply Nat.le_of_not_lt
  intro n
  exact Arc13.noJoint (transport (raw h n))
#check raw
#print axioms raw
#check terminal
#print axioms terminal
end Cap26
namespace Mod26Frame
open Arc13
def enc (p : P) : Pt := (p.x.val,p.y.val,p.z.val)
def dec (p : Pt) : P := ⟨p.1,p.2.1,p.2.2⟩
theorem invEnc (p : P) : dec (enc p) = p := by
  simp [dec,enc]
theorem goodCast (p q r : Pt) (h : det (dec p) (dec q) (dec r) ≠ 0) :
    good p q r = true := by
  rcases p with ⟨x,y,z⟩
  rcases q with ⟨u,v,w⟩
  rcases r with ⟨i,j,k⟩
  simp only [good,bne_iff_ne]
  intro e
  have a := (ZMod.natCast_eq_natCast_iff' _ _ 13).mpr e
  push_cast at a
  apply h
  simp only [det,dec]
  linear_combination a
theorem poolChart {x y : F} (h : admissible x y) : enc (chart x y) ∈ pool := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := h
  have two (z : F) (a : z ≠ 0) (b : z ≠ 1) : 2 ≤ z.val := by
    have u := ZMod.natCast_zmod_val z
    by_contra e
    rcases (show z.val = 0 ∨ z.val = 1 by omega) with f|f
    · rw [f,Nat.cast_zero] at u; exact a u.symm
    · rw [f,Nat.cast_one] at u; exact b u.symm
  have ne : x.val ≠ y.val := by
    intro e
    apply h4
    exact (ZMod.natCast_zmod_val x).symm.trans ((congrArg (fun n : Nat => (n : F)) e).trans (ZMod.natCast_zmod_val y))
  apply List.mem_flatMap.mpr
  refine ⟨x.val,List.mem_range.mpr (ZMod.val_lt x),List.mem_map.mpr ⟨y.val,?_,?_⟩⟩
  · simp [ZMod.val_lt,two x h0 h2,two y h1 h3,ne]
  · rfl

end Mod26Frame
namespace Mod26Joint
open Mod26Frame
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
deriving instance DecidableEq for P
def scale (k : F) (p : P) : P := ⟨k*p.x,k*p.y,k*p.z⟩
def pivot (p : P) : F := if p.z ≠ 0 then p.z else if p.y ≠ 0 then p.y else p.x
noncomputable def norm (p : P) : P := scale (pivot p)⁻¹ p

theorem det_scale (i j k : F) (p q r : P) :
    det (scale i p) (scale j q) (scale k r) = i*j*k*det p q r := by
  simp only [scale,det]
  ring

theorem map_scale (a b c d p : P) (k : F) :
    frameMap a b c d (scale k p) = scale k (frameMap a b c d p) := by
  simp only [frameMap,diag,coords,scale,det]
  congr 1 <;> ring

theorem map_det_ne {a b c d : P} (h₀ : det a b c ≠ 0)
    (h₁ : det d b c ≠ 0) (h₂ : det a d c ≠ 0) (h₃ : det a b d ≠ 0) (p q r : P) :
    det (frameMap a b c d p) (frameMap a b c d q) (frameMap a b c d r) ≠ 0
      ↔ det p q r ≠ 0 := by
  rw [frameMap_det]
  dsimp [coords]
  simp [mul_ne_zero_iff,h₀,h₁,h₂,h₃,pow_ne_zero]

theorem map_inj {a b c d : P} (h₀ : det a b c ≠ 0)
    (h₁ : det d b c ≠ 0) (h₂ : det a d c ≠ 0) (h₃ : det a b d ≠ 0) :
    Function.Injective (frameMap a b c d) := by
  intro p q he
  have h (u v : P) : det p u v = det q u v := by
    have eq := congrArg (fun x => det x (frameMap a b c d u) (frameMap a b c d v)) he
    simp only [frameMap_det,coords] at eq
    exact mul_left_cancel₀ (pow_ne_zero 2 h₀)
      (mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero h₂ h₃) (mul_ne_zero h₁ h₃))
        (mul_ne_zero h₁ h₂)) eq)
  have hx : p.x = q.x := by simpa [det,e2,e3] using h e2 e3
  have hy : p.y = q.y := by simpa [det,e3,e1] using h e3 e1
  have hz : p.z = q.z := by simpa [det,e1,e2] using h e1 e2
  cases p; cases q; simp_all

theorem norm_axis {k : F} (hk : k ≠ 0) :
    norm (scale k e1) = e1 ∧ norm (scale k e2) = e2 ∧
      norm (scale k e3) = e3 ∧ norm (scale k one) = one := by
  simp [norm,pivot,scale,e1,e2,e3,one,hk,inv_mul_cancel₀]

noncomputable def tr (a b c d p : P) : P := norm (frameMap a b c d p)
theorem frame_images {a b c d : P} (h₀ : det a b c ≠ 0)
    (h₁ : det d b c ≠ 0) (h₂ : det a d c ≠ 0) (h₃ : det a b d ≠ 0) :
    tr a b c d a = e1 ∧ tr a b c d b = e2 ∧ tr a b c d c = e3 ∧ tr a b c d d = one := by
  obtain ⟨ha,hb,hc⟩ := frame_axes a b c
  have hd := frameMap_fourth a b c d
  dsimp [tr,frameMap] at *
  rw [ha,hb,hc]
  have hd' : frameMap a b c d d = scale (det d b c*det a d c*det a b d) one := by
    simpa [coords,scale,one] using hd
  change norm (diag _ ⟨det a b c,0,0⟩) = e1 ∧ norm (diag _ ⟨0,det a b c,0⟩) = e2 ∧
    norm (diag _ ⟨0,0,det a b c⟩) = e3 ∧ norm (frameMap a b c d d) = one
  rw [hd']
  exact ⟨by simpa [diag,coords,scale,e1] using (norm_axis (mul_ne_zero (mul_ne_zero h₂ h₃) h₀)).1,
    by simpa [diag,coords,scale,e2] using (norm_axis (mul_ne_zero (mul_ne_zero h₁ h₃) h₀)).2.1,
    by simpa [diag,coords,scale,e3] using (norm_axis (mul_ne_zero (mul_ne_zero h₁ h₂) h₀)).2.2.1,
    (norm_axis (mul_ne_zero (mul_ne_zero h₁ h₂) h₃)).2.2.2⟩

theorem pivot_ne {p : P} (h : p ≠ ⟨0,0,0⟩) : pivot p ≠ 0 := by
  unfold pivot
  split <;> rename_i hz
  · exact hz
  · split <;> rename_i hy
    · exact hy
    · intro hx
      apply h
      cases p
      simp_all

theorem norm_z {p : P} (h : p.z ≠ 0) :
    norm p = chart (p.z⁻¹*p.x) (p.z⁻¹*p.y) := by
  simp [norm,pivot,h,scale,chart,inv_mul_cancel₀]

theorem det_tr {a b c d p q r : P} (h₀ : det a b c ≠ 0)
    (h₁ : det d b c ≠ 0) (h₂ : det a d c ≠ 0) (h₃ : det a b d ≠ 0)
    (hp : p ≠ ⟨0,0,0⟩) (hq : q ≠ ⟨0,0,0⟩) (hr : r ≠ ⟨0,0,0⟩) :
    det (tr a b c d p) (tr a b c d q) (tr a b c d r) ≠ 0 ↔ det p q r ≠ 0 := by
  have nn (t : P) (ht : t ≠ ⟨0,0,0⟩) : frameMap a b c d t ≠ ⟨0,0,0⟩ := by
    intro hz
    apply ht
    apply map_inj h₀ h₁ h₂ h₃
    simpa [frameMap,coords,diag,det] using hz
  unfold tr norm
  rw [det_scale]
  simp [mul_ne_zero_iff,inv_ne_zero,pivot_ne (nn p hp),pivot_ne (nn q hq),pivot_ne (nn r hr),
    map_det_ne h₀ h₁ h₂ h₃]

def Canon (p : P) : Prop := p.z = 1 ∨ p = e1 ∨ p = e2

theorem canon_nonzero {p : P} (h : Canon p) : p ≠ ⟨0,0,0⟩ := by
  rcases h with h|rfl|rfl
  · intro he
    change p.z = 1 at h
    rw [he] at h
    exact zero_ne_one h
  · simp [e1]
  · simp [e2]

theorem canon_scale_eq {p q : P} {i j : F} (hp : Canon p) (hq : Canon q)
    (hi : i ≠ 0) (hj : j ≠ 0) (he : scale i p = scale j q) : p = q := by
  have hz := congrArg P.z he
  rcases hp with hp|rfl|rfl <;> rcases hq with hq|rfl|rfl
  · have e : i = j := by simpa [scale,hp,hq] using hz
    subst j
    have hx : p.x = q.x := mul_left_cancel₀ hi (congrArg P.x he)
    have hy : p.y = q.y := mul_left_cancel₀ hi (congrArg P.y he)
    cases p; cases q; simp_all
  · simp [scale,hp,e1,hi] at hz
  · simp [scale,hp,e2,hi] at hz
  · exact (hj (by simpa [scale,hq,e1] using hz.symm)).elim
  · rfl
  · have hx := congrArg P.x he
    simp [scale,e1,e2,hi] at hx
  · exact (hj (by simpa [scale,hq,e2] using hz.symm)).elim
  · have hx := congrArg P.x he
    exact (hj (by simpa [scale,e1,e2] using hx.symm)).elim
  · rfl

theorem tr_injOn {a b c d : P} (h₀ : det a b c ≠ 0)
    (h₁ : det d b c ≠ 0) (h₂ : det a d c ≠ 0) (h₃ : det a b d ≠ 0) :
    Set.InjOn (tr a b c d) (setOf Canon) := by
  intro p hp q hq eq
  have nn (t : P) (ht : Canon t) : frameMap a b c d t ≠ ⟨0,0,0⟩ := by
    intro hz
    apply canon_nonzero ht
    apply map_inj h₀ h₁ h₂ h₃
    simpa [frameMap,coords,diag,det] using hz
  have e :=
    map_inj h₀ h₁ h₂ h₃ (a₁:=scale (pivot (frameMap a b c d p))⁻¹ p)
      (a₂:=scale (pivot (frameMap a b c d q))⁻¹ q) (by
        rw [map_scale,map_scale]; exact eq)
  exact canon_scale_eq hp hq (inv_ne_zero (pivot_ne (nn p hp))) (inv_ne_zero (pivot_ne (nn q hq))) e

def ArcS (S : Finset P) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → p ≠ r → q ≠ r → det p q r ≠ 0

def HasFrame (S : Finset P) := e1 ∈ S ∧ e2 ∈ S ∧ e3 ∈ S ∧ one ∈ S

theorem chart_of_extra {S : Finset P} (h : ArcS S) (hf : HasFrame S)
    {p : P} (hp : p ∈ S) (h₁ : p ≠ e1) (h₂ : p ≠ e2) (h₃ : p ≠ e3) (h₄ : p ≠ one)
    (hz : p.z = 1) : admissible p.x p.y := by
  have eq : p = chart p.x p.y := by cases p; simp_all [chart]
  apply (chart_iff p.x p.y).mp
  rw [← eq]
  exact ⟨h _ hf.1 _ hf.2.1 _ hp (by decide) h₁.symm h₂.symm,
    h _ hf.1 _ hf.2.2.1 _ hp (by decide) h₁.symm h₃.symm,
    h _ hf.2.1 _ hf.2.2.1 _ hp (by decide) h₂.symm h₃.symm,
    h _ hf.1 _ hf.2.2.2 _ hp (by decide) h₁.symm h₄.symm,
    h _ hf.2.1 _ hf.2.2.2 _ hp (by decide) h₂.symm h₄.symm,
    h _ hf.2.2.1 _ hf.2.2.2 _ hp (by decide) h₃.symm h₄.symm⟩

theorem norm_extra_chart {p : P} {S : Finset P} (h : ArcS S) (hf : HasFrame S)
    (hp : norm p ∈ S) (h₁ : norm p ≠ e1) (h₂ : norm p ≠ e2) :
    (norm p).z = 1 := by
  have hn := h _ hf.1 _ hf.2.1 _ hp (by decide) h₁.symm h₂.symm
  have hz : p.z ≠ 0 := by
    intro he
    exact hn (by simp [norm,scale,e1,e2,det,he])
  rw [norm_z hz]
  rfl

theorem encAxes : [e1,e2,e3,one].map enc = Arc13.frame := by rfl
theorem enc_inj : Function.Injective enc := Function.LeftInverse.injective invEnc

theorem make_normal {S : Finset P} {p : P} (hs : ArcS S) (hl : S.card = 13)
    (hf : HasFrame S) (hp : p ∈ S)
    (hc : ∀ q ∈ S, q = e1 ∨ q = e2 ∨ q = e3 ∨ q = one ∨
      ∃ x y, q = chart x y ∧ admissible x y) :
    Arc13.Normal (S.toList.map enc) (enc p) := by
  refine ⟨(Finset.nodup_toList _).map enc_inj,by simpa using hl,?_,?_,?_,?_⟩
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
  · exact List.mem_map_of_mem (Finset.mem_toList.mpr hp)

theorem joint_of_five {S T : Finset P} (hs : ArcS S) (ht : ArcS T)
    (hsn : S.card = 13) (htn : T.card = 13) (hU : 15 ≤ (S ∪ T).card)
    (canon : ∀ p ∈ S ∪ T, Canon p)
    {a b c d p : P} (hs₅ : [a,b,c,d,p] ⊆ S.toList) (ht₅ : [a,b,c,d,p] ⊆ T.toList)
    (hd₅ : [a,b,c,d,p].Nodup) : Arc13.Joint := by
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
  have pool : enc (f p) ∈ Arc13.pool := by
    rcases cover S hs fs hs₅ _ (mem S hp) with e|e|e|e|⟨x,y,e,hh⟩
    · exact (excl.1 e).elim
    · exact (excl.2.1 e).elim
    · exact (excl.2.2.1 e).elim
    · exact (excl.2.2.2 e).elim
    · rw [e]; exact poolChart hh
  have card (X : Finset P) (co : ∀ q ∈ X, Canon q) :
      (X.image f).card = X.card := Finset.card_image_of_injOn
        (fun _ hu _ hv e => hinj (co _ hu) (co _ hv) e)
  let L := ((S ∪ T).image f).toList.map enc
  refine ⟨(S.image f).toList.map enc,(T.image f).toList.map enc,L,enc (f p),pool,
    make_normal (tf S hs fs) ((card S fs).trans hsn) (has S hs₅) (mem S hp) (cover S hs fs hs₅),
    make_normal (tf T ht ft) ((card T ft).trans htn) (has T ht₅)
      (mem T (Finset.mem_toList.mp (ht₅ (by simp)))) (cover T ht ft ht₅),
    (Finset.nodup_toList _).map enc_inj,?_,?_⟩
  · simpa [L,card _ canon] using hU
  · intro q hq
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hq
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp hv)
    rcases Finset.mem_union.mp hu with h|h
    · exact List.mem_append_left _ (List.mem_map_of_mem (Finset.mem_toList.mpr (mem S h)))
    · exact List.mem_append_right _ (List.mem_map_of_mem (Finset.mem_toList.mpr (mem T h)))

theorem joint_of_card {S T : Finset P} (hs : ArcS S) (ht : ArcS T)
    (hsn : S.card = 13) (htn : T.card = 13) (hU : 15 ≤ (S ∪ T).card)
    (hI : 5 ≤ (S ∩ T).card) (canon : ∀ p ∈ S ∪ T, Canon p) : Arc13.Joint := by
  obtain ⟨W,hW,nW⟩ := Finset.exists_subset_card_eq hI
  have len : W.toList.length = 5 := by simpa using nW
  have five (l : List P) (h : l.length = 5) :
      ∃ a b c d p : P, l = [a,b,c,d,p] := by
    rcases l with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨p,t⟩⟩⟩⟩⟩ <;> simp_all
  obtain ⟨a,b,c,d,p,e⟩ := five _ len
  have hnd := Finset.nodup_toList W
  rw [e] at hnd
  exact joint_of_five hs ht hsn htn hU canon
    (fun {q} hq => Finset.mem_toList.mpr
      (Finset.mem_inter.mp (hW (Finset.mem_toList.mp (e.symm ▸ hq)))).1)
    (fun {q} hq => Finset.mem_toList.mpr
      (Finset.mem_inter.mp (hW (Finset.mem_toList.mp (e.symm ▸ hq)))).2) hnd

#print axioms frame_images
#print axioms det_tr
#print axioms tr_injOn
#print axioms joint_of_five
#print axioms joint_of_card
end Mod26Joint
namespace Mod26Joint
open Mod26Frame
theorem exclude {S T : Finset P} (hs : ArcS S) (ht : ArcS T)
    (hsn : S.card = 13) (htn : T.card = 13) (hU : 15 ≤ (S ∪ T).card)
    (hI : 5 ≤ (S ∩ T).card) (canon : ∀ p ∈ S ∪ T, Canon p) : False :=
  Arc13.noJoint (joint_of_card hs ht hsn htn hU hI canon)
#print axioms exclude
end Mod26Joint
namespace Cap26
open Mod26Frame Mod26Joint
theorem transport22 : Double → Arc13.Joint := by
  rintro ⟨A,S,T,hS,hT,_,ha,ns,nt,us,ut,fs,ft,hu⟩
  have sub : A ⊆ S ∩ T := fun _ hp => Finset.mem_inter.mpr ⟨hS hp,hT hp⟩
  apply joint_of_card (S:=S) (T:=T) us ut ns nt hu
    (le_trans (show 5 ≤ A.card by omega) (Finset.card_le_card sub))
  intro p hp
  rcases (Finset.mem_union.mp hp).elim (fs p) (ft p) with ⟨a,rfl⟩|h|h
  · exact Or.inl rfl
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

theorem permutation_cap_le22 {l : List Pt} (h : Cap l) : l.length ≤ 22 :=
  terminal transport22 h
#print Cap
#print Pt
#check permutation_cap_le22
#print axioms transport22
#print axioms permutation_cap_le22
end Cap26

