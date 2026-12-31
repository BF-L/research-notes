import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
namespace R083
noncomputable section

abbrev Item := Fin 3 × Fin 4
abbrev State := Item → Bool
abbrev Law := List (ℝ × State)

def E (D : Law) (f : State → ℝ) : ℝ :=
  (D.map fun p => p.1 * f p.2).sum

def bit (a : Item) (s : State) : ℕ := (s a).toNat
def X (a : Item) (s : State) : ℝ := bit a s
def count (i : Fin 3) (s : State) : ℕ :=
  bit (i,0) s + bit (i,1) s + bit (i,2) s + bit (i,3) s
def C (i : Fin 3) (s : State) : ℝ := count i s
def f (s : State) := 1 - (4-C 0 s)*(4-C 1 s)*(4-C 2 s)/64

structure Legal (D : Law) : Prop where
  pos : ∀ p ∈ D, 0 ≤ p.1
  mass : E D (fun _ => 1) = 1
  single : ∀ a, E D (X a) = 1/3

structure PairLaw (D : Law) : Prop extends Legal D where
  pair : ∀ a b, a ≠ b → E D (fun s => X a s * X b s) = 1/9

variable {D : Law}
lemma addE (g h : State → ℝ) :
    E D (fun s => g s + h s) = E D g + E D h := by
  induction D with
  | nil => simp [E]
  | cons p l ih => simp only [E,List.map_cons,List.sum_cons] at *; rw [ih]; ring

lemma mulE (r : ℝ) (g : State → ℝ) :
    E D (fun s => r * g s) = r * E D g := by
  induction D with
  | nil => simp [E]
  | cons p l ih => simp only [E,List.map_cons,List.sum_cons] at *; rw [ih]; ring

lemma monoE (g h : State → ℝ) (pos : ∀ p ∈ D, 0 ≤ p.1)
    (le : ∀ s, g s ≤ h s) : E D g ≤ E D h := by
  induction D with
  | nil => exact le_rfl
  | cons p l ih =>
    simp only [E,List.map_cons,List.sum_cons]
    exact add_le_add (mul_le_mul_of_nonneg_left (le _) (pos p (by simp)))
      (ih fun q hq => pos q (by simp [hq]))

lemma bound (i : Fin 3) (s : State) : count i s ≤ 4 := by
  unfold count bit
  have H (a : Item) : (s a).toNat ≤ 1 := by cases s a <;> decide
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (H _) (H _)) (H _)) (H _)

lemma plusUpper (h : Legal D) : E D f ≤ 1 := by
  rw [← h.mass]
  apply monoE _ _ h.pos
  intro s
  have H (i : Fin 3) : 0 ≤ 4 - C i s := by
    apply sub_nonneg.mpr
    unfold C
    exact_mod_cast bound i s
  exact sub_le_self _ (div_nonneg (mul_nonneg (mul_nonneg (H _) (H _)) (H _)) (by norm_num))

lemma grid : ∀ i j k : Fin 5, 24*i.val*j.val*k.val + 97*(i.val+j.val+k.val) ≤
    156 + 15*(i.val*i.val+j.val*j.val+k.val*k.val) +
      38*(i.val*j.val+j.val*k.val+k.val*i.val) := by decide +kernel

lemma splitC (i : Fin 3) (s : State) :
    C i s = X (i,0) s + X (i,1) s + X (i,2) s + X (i,3) s := by
  simp [X,C,count]

lemma first (h : Legal D) (i : Fin 3) : E D (C i) = 4/3 := by
  rw [show C i = _ from funext (splitC i)]
  simp only [addE,h.single]
  norm_num

lemma diagX (h : Legal D) (a : Item) :
    E D (fun s => X a s * X a s) = 1/3 := by
  have he : (fun s => X a s * X a s) = X a := by
    funext s
    unfold X bit
    cases s a <;> norm_num
  rw [he,h.single]

lemma second (h : PairLaw D) (i : Fin 3) :
    E D (fun s => C i s * C i s) = 8/3 := by
  have hp (j k : Fin 4) (hne : j ≠ k) :
      E D (fun s => X (i,j) s * X (i,k) s) = 1/9 :=
    h.pair _ _ (by simp [hne])
  simp only [splitC,add_mul,mul_add,addE,diagX h.toLegal]
  simp [hp]
  norm_num

lemma cross (h : PairLaw D) (i j : Fin 3) (hne : i ≠ j) :
    E D (fun s => C i s * C j s) = 16/9 := by
  have hp (a b : Fin 4) :
      E D (fun s => X (i,a) s * X (j,b) s) = 1/9 :=
    h.pair _ _ (by simp [hne])
  simp only [splitC,add_mul,mul_add,addE,hp]
  norm_num

def dual (s : State) :=
  (156:ℝ)*1 + 287*(C 0 s+C 1 s+C 2 s) +
  15*(C 0 s*C 0 s+C 1 s*C 1 s+C 2 s*C 2 s) +
  (-58)*(C 0 s*C 1 s+C 1 s*C 2 s+C 2 s*C 0 s)

lemma point (s : State) : 1536 * f s ≤ dual s := by
  let a (i : Fin 3) : Fin 5 := ⟨count i s,Nat.lt_succ_of_le (bound i s)⟩
  have h := grid (a 0) (a 1) (a 2)
  have h' : 24*C 0 s*C 1 s*C 2 s + 97*(C 0 s+C 1 s+C 2 s) ≤
      156 + 15*(C 0 s*C 0 s+C 1 s*C 1 s+C 2 s*C 2 s) +
      38*(C 0 s*C 1 s+C 1 s*C 2 s+C 2 s*C 0 s) := by
    unfold C
    exact_mod_cast h
  unfold f dual
  linarith only [h']

lemma pairUpper (h : PairLaw D) : E D f ≤ 209/288 := by
  have he := monoE _ _ h.pos point
  unfold dual at he
  simp only [addE,mulE,h.mass,first h.toLegal,second h,
    cross h 0 1 (by decide),cross h 1 2 (by decide),cross h 2 0 (by decide)] at he
  linarith only [he]

/-- The four low bits form block zero. -/
def decode (n : ℕ) : State := fun a => n.testBit (4 * a.1.val + a.2.val)

def blocks : List ℕ := [15,240,3840]

def design : List ℕ :=
  [3584,1792,224,208,2632,1352,408,568,3204,292,564,2188,898,2146,
   2066,1066,326,1046,2337,1185,2321,1105,581,13,643,11,4095]

def total (l : List ℕ) (v : State → ℕ) := (l.map fun n => v (decode n)).sum

def sample (l : List ℕ) (d : ℕ) : Law :=
  l.map fun n => ((1:ℝ)/d,decode n)

def miss (s : State) := (4-count 0 s)*(4-count 1 s)*(4-count 2 s)

lemma sampleE (l : List ℕ) (d : ℕ) (v : State → ℕ) :
    E (sample l d) (fun s => (v s : ℝ)) = (total l v : ℝ)/d := by
  induction l with
  | nil => simp [sample,E,total]
  | cons n l ih =>
    simp only [sample,E,total,List.map_cons,List.sum_cons,Nat.cast_add] at *
    rw [ih]; ring

lemma sampleLegal (l : List ℕ) (d a : ℕ)
    (hd : (total l (fun _ => 1) : ℝ)/d = 1)
    (ha : (a:ℝ)/d = 1/3)
    (hs : ∀ i, total l (bit i) = a) : Legal (sample l d) where
  pos := by
    intro p hp
    obtain ⟨n,_,rfl⟩ := List.mem_map.mp hp
    exact div_nonneg (by norm_num) (Nat.cast_nonneg d)
  mass := by
    simpa only [Nat.cast_one] using (sampleE l d (fun _ => 1)).trans hd
  single := by
    intro i
    unfold X
    rw [sampleE l d (bit i),hs,ha]

lemma sampleValue (l : List ℕ) (d : ℕ) (h : Legal (sample l d)) :
    E (sample l d) f = 1 + (-1/64:ℝ)*((total l miss : ℝ)/d) := by
  have eq : f = fun s => 1 + (-1/64:ℝ)*(miss s : ℝ) := by
    funext s
    simp only [f,miss,C,Nat.cast_mul,Nat.cast_sub (bound _ _)]
    push_cast
    ring
  rw [eq, addE, h.mass, mulE, sampleE l d miss]

lemma legalBlocks : Legal (sample blocks 3) := by
  apply sampleLegal blocks 3 1
  · rw [show total blocks (fun _ => 1) = 3 by decide +kernel]; norm_num
  · norm_num
  · simp only [Prod.forall]; decide +kernel

lemma legalDesign : PairLaw (sample design 27) := by
  constructor
  · apply sampleLegal design 27 9
    · rw [show total design (fun _ => 1) = 27 by decide +kernel]; norm_num
    · norm_num
    · simp only [Prod.forall]; decide +kernel
  · have hp : ∀ i j : Item, i ≠ j →
        total design (fun s => bit i s * bit j s) = 3 := by simp only [Prod.forall]; decide +kernel
    intro i j hij
    have e := sampleE design 27 (fun s => bit i s * bit j s)
    rw [hp i j hij] at e
    norm_num [X] at e ⊢
    exact e

theorem blocksValue : E (sample blocks 3) f = 1 := by
  rw [sampleValue _ _ legalBlocks, show total blocks miss = 0 by decide +kernel]
  norm_num

theorem designValue : E (sample design 27) f = 209/288 := by
  rw [sampleValue _ _ legalDesign.toLegal, show total design miss = 474 by decide +kernel]
  norm_num

/-- Attainment and upper bound over all finite real-weight laws. -/
def Maximum (P : Law → Prop) (v : ℝ) : Prop :=
  (∃ D, P D ∧ E D f = v) ∧ (∀ D, P D → E D f ≤ v)

theorem exactGap :
    Maximum Legal 1 ∧ Maximum PairLaw (209/288) ∧
    ∀ a b : ℝ, Maximum Legal a → Maximum PairLaw b → a / b = 288/209 := by
  refine ⟨⟨⟨_,legalBlocks,blocksValue⟩,fun _ h => plusUpper h⟩,
    ⟨⟨_,legalDesign,designValue⟩,fun _ h => pairUpper h⟩,?_⟩
  rintro a b ⟨⟨D,hD,rfl⟩,ha⟩ ⟨⟨L,hL,rfl⟩,hb⟩
  rw [le_antisymm (plusUpper hD) (blocksValue ▸ ha _ legalBlocks),
      le_antisymm (pairUpper hL) (designValue ▸ hb _ legalDesign)]
  norm_num

#print axioms plusUpper
#print axioms pairUpper
#print axioms legalDesign
#print axioms exactGap
end
end R083

namespace R083
noncomputable section

/-- Both encodings have exactly the same nonnegative expectation functionals.
This preserves normalization, every one- and two-item constraint and the objective. -/
theorem table_iff (F : (State → ℝ) → ℝ) :
    (∃ D : Law, (∀ p ∈ D, 0 ≤ p.1) ∧ ∀ g, E D g = F g) ↔
    (∃ μ : State → ℝ, (∀ s, 0 ≤ μ s) ∧ ∀ g, ∑ s, μ s * g s = F g) := by
  classical
  constructor
  · rintro ⟨D,h,e⟩
    rw [← funext e]
    clear e
    induction D with
    | nil => exact ⟨fun _ => 0,fun _ => le_rfl,by simp [E]⟩
    | cons p D ih =>
      obtain ⟨μ,hμ,r⟩ := ih (fun q hq => h q (by simp [hq]))
      refine ⟨fun s => (if s = p.2 then p.1 else 0) + μ s, ?_, ?_⟩
      · intro s
        apply add_nonneg _ (hμ s)
        split
        · exact h p (by simp)
        · exact le_rfl
      · intro g
        simp only [add_mul, Finset.sum_add_distrib, r, ite_mul, zero_mul]
        simp [E]
  · rintro ⟨μ,h,e⟩
    refine ⟨(Finset.univ : Finset State).toList.map (fun s => (μ s,s)), ?_, ?_⟩
    · intro p hp
      obtain ⟨s,_,rfl⟩ := List.mem_map.mp hp
      exact h s
    · intro g
      rw [← e g]
      simp [E,List.map_map,Function.comp_def]

#print axioms table_iff
end
end R083
