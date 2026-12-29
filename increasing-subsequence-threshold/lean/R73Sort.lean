import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Ring.Finset
open Finset Equiv
noncomputable section
open scoped Classical
namespace R73Sort
variable {n k : ℕ}
abbrev Ω (n : ℕ) := Equiv.Perm (Fin n)

def Inc (s : Finset (Fin n)) (p : Ω n) := StrictMonoOn p (s : Set (Fin n))

theorem sort_exists (s : Finset (Fin n)) (p : Ω n) :
    ∃ q : Ω n, Inc s q ∧ ∀ i ∉ s, q i = p i := by
  let t := s.image p
  have ht : t.card = s.card := card_image_of_injective s p.injective
  let e : s ≃o t := (s.orderIsoOfFin rfl).symm.trans (t.orderIsoOfFin ht)
  let f : s ≃ t := p.subtypeEquiv (fun i => by
    change i ∈ s ↔ p i ∈ s.image p
    simp [p.injective.eq_iff])
  let g : Perm s := e.toEquiv.trans f.symm
  let q : Ω n := (Perm.ofSubtype g).trans p
  have hq (i) (hi : i ∈ s) : q i = (e ⟨i,hi⟩).val := by
    change p (Perm.ofSubtype g i) = _
    rw [Perm.ofSubtype_apply_of_mem g hi]
    exact congrArg Subtype.val (f.apply_symm_apply (e ⟨i,hi⟩))
  refine ⟨q, ?_, ?_⟩
  · intro i hi j hj hij
    rw [hq i hi, hq j hj]
    exact e.strictMono (show (⟨i,hi⟩ : s) < ⟨j,hj⟩ from hij)
  · intro i hi
    change p (Perm.ofSubtype g i) = _
    rw [Perm.ofSubtype_apply_of_not_mem g hi]

def sortAt (s : Finset (Fin n)) (p : Ω n) := (sort_exists s p).choose

theorem sort_iff (s : Finset (Fin n)) (p q : Ω n) :
    sortAt s p = q ↔ Inc s q ∧ ∀ i ∉ s, q i = p i := by
  have H : Inc s (sortAt s p) ∧ ∀ i ∉ s, sortAt s p i = p i :=
    (sort_exists s p).choose_spec
  have uniq (r : Ω n) (hr : Inc s r ∧ ∀ i ∉ s, r i = p i) :
      (fun j => r (s.orderEmbOfFin rfl j)) =
      (s.image p).orderEmbOfFin (card_image_of_injective s p.injective) := by
    apply orderEmbOfFin_unique
    · intro j
      let x := s.orderEmbOfFin rfl j
      have hx : x ∈ s := (s.orderIsoOfFin rfl j).property
      refine mem_image.mpr ⟨p.symm (r x), ?_, p.apply_symm_apply _⟩
      by_contra ho
      have he := hr.2 _ ho
      rw [p.apply_symm_apply] at he
      exact ho ((r.injective he).symm ▸ hx)
    · intro i j hij
      exact hr.1 (s.orderIsoOfFin rfl i).property (s.orderIsoOfFin rfl j).property
        ((s.orderEmbOfFin rfl).strictMono hij)
  constructor
  · rintro rfl
    exact H
  · intro h
    apply Equiv.ext
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨j,hj⟩ := (s.orderIsoOfFin rfl).surjective ⟨i,hi⟩
      have ej : s.orderEmbOfFin rfl j = i := congrArg Subtype.val hj
      rw [← ej]
      exact congrFun ((uniq _ H).trans (uniq _ h).symm) j
    · exact (H.2 i hi).trans (h.2 i hi).symm

theorem fiber (s : Finset (Fin n)) (q : Ω n) :
    (∑ p : Ω n, if sortAt s p = q then (1 : ℝ) else 0) =
    if Inc s q then (s.card.factorial : ℝ) else 0 := by
  rw [sum_boole]
  split_ifs with h
  · have he : (univ.filter fun p : Ω n => sortAt s p = q) =
        (permsOfFinset s).image (fun r => q * r) := by
      ext p
      simp only [mem_filter, mem_univ, true_and, sort_iff, h, mem_image,
        mem_perms_of_finset_iff]
      constructor
      · intro hp
        refine ⟨q⁻¹ * p, ?_, by simp⟩
        intro x hx
        by_contra hn
        apply hx
        rw [Perm.mul_apply, ← hp x hn, Perm.inv_apply_self]
      · rintro ⟨r,hr,rfl⟩ i hi
        rw [Perm.mul_apply, show r i = i from by_contra fun ne => hi (hr ne)]
    rw [he, card_image_of_injective _ (fun _ _ e => mul_left_cancel e),
      card_perms_of_finset]
  · simp [sort_iff, h]

def choices (n k : ℕ) := (univ : Finset (Fin n)).powersetCard k
def Z (k : ℕ) (q : Ω n) : ℕ := ((choices n k).filter fun s => Inc s q).card
def hits (k : ℕ) (q : Ω n) : ℝ :=
  ∑ s ∈ choices n k, ∑ p : Ω n, if sortAt s p = q then (1 : ℝ) else 0

theorem count (k : ℕ) (q : Ω n) :
    hits k q = k.factorial * (Z k q : ℝ) := by
  unfold hits Z
  rw [← sum_boole, mul_sum]
  refine sum_congr rfl fun s hs => ?_
  rw [fiber, (mem_powersetCard.mp hs).2]
  split <;> simp

theorem total (n k : ℕ) : (∑ q : Ω n, hits k q) =
    (n.choose k : ℝ) * n.factorial := by
  unfold hits
  rw [sum_comm]
  simp_rw [show ∀ s : Finset (Fin n), (∑ q : Ω n, ∑ p : Ω n,
      if sortAt s p = q then (1 : ℝ) else 0) = n.factorial from by
    intro s
    rw [sum_comm]
    simp [Ω, Fintype.card_perm]]
  simp [choices, card_powersetCard]

def P (_ : Ω n) : ℝ := 1 / n.factorial
def Q (k : ℕ) (q : Ω n) : ℝ := hits k q / ((n.choose k : ℝ) * n.factorial)
def L (k : ℕ) (q : Ω n) : ℝ := k.factorial * (Z k q : ℝ) / n.choose k
def TV (n k : ℕ) : ℝ := (∑ q : Ω n, |P q - Q k q|) / 2

theorem P_pos (q : Ω n) : 0 < P q :=
  one_div_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n))

theorem P_total (n : ℕ) : (∑ q : Ω n, P q) = 1 := by
  have h : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne'
  simp [P, Ω, Fintype.card_perm, h]

theorem Q_total (hk : k ≤ n) : (∑ q : Ω n, Q k q) = 1 := by
  simp only [Q, div_eq_mul_inv, ← sum_mul, total]
  exact mul_inv_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne')
    (Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne'))

theorem planted (k : ℕ) (q : Ω n) : Q k q = P q * L k q := by
  simp only [Q, P, L, count, div_eq_mul_inv, mul_inv_rev]
  ring

theorem ratio (k : ℕ) (q : Ω n) : Q k q / P q = L k q := by
  rw [planted, mul_div_cancel_left₀ _ (P_pos q).ne']

theorem meanZ (hk : k ≤ n) :
    (∑ q : Ω n, P q * Z k q) = (n.choose k : ℝ) / k.factorial := by
  have h := Q_total hk
  have he (q : Ω n) : Q k q =
      (P q * Z k q) * ((k.factorial : ℝ) / n.choose k) := by
    rw [planted, L]
    ring
  simp_rw [he] at h
  rw [← sum_mul] at h
  have hc : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  have hf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos k).ne'
  field_simp at h ⊢
  exact h

theorem normalized (hk : k ≤ n) (q : Ω n) :
    L k q = Z k q / (∑ p : Ω n, P p * Z k p) := by
  rw [meanZ hk, div_div_eq_mul_div, L, mul_comm]

theorem tv_loss (hk : k ≤ n) :
    TV n k = ∑ q : Ω n, P q * max (1 - L k q) 0 := by
  have e (q : Ω n) : |P q - Q k q| =
      2 * (P q * max (1 - L k q) 0) - (P q - Q k q) := by
    rw [planted, ← mul_one_sub, abs_mul, abs_of_pos (P_pos q)]
    rcases le_total (1 - L k q) 0 with h|h
    · rw [max_eq_right h, abs_of_nonpos h]; ring
    · rw [max_eq_left h, abs_of_nonneg h]; ring
  unfold TV
  simp_rw [e]
  rw [sum_sub_distrib, sum_sub_distrib, P_total, Q_total hk, ← mul_sum]
  ring

theorem tv_overlap (hk : k ≤ n) :
    1 - TV n k = ∑ q : Ω n, P q * min 1 (L k q) := by
  have e (q : Ω n) : P q * min 1 (L k q) =
      P q - P q * max (1 - L k q) 0 := by
    rcases le_total 1 (L k q) with h|h
    · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]; ring
  simp_rw [e]
  rw [sum_sub_distrib, P_total, tv_loss hk]

def bit (m : ℕ) (x : Fin n) : ℝ := if m < x.val then 1 else 0

theorem bit_mono (m : ℕ) {x y : Fin n} (h : x ≤ y) : bit m x ≤ bit m y := by
  unfold bit
  split_ifs <;> first | exact le_rfl | exact zero_le_one | omega

theorem sum_bit (x : Fin n) : (∑ m ∈ range n, bit m x) = x.val := by
  unfold bit
  rw [sum_boole, show (range n).filter (fun m => m < x.val) = range x.val by
    ext m
    simp only [mem_filter, mem_range]
    omega, card_range]

theorem nonnegSum {ι : Type} (s : Finset ι) (f : ι → ℝ) (h : ∀ i, 0 ≤ f i) :
    0 ≤ ∑ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih => rw [sum_insert hi]; exact add_nonneg (h i) ih

theorem aligned {ι : Type} (s : Finset ι) (f g : ι → ℝ)
    (h : (∀ i, f i ≤ g i) ∨ (∀ i, g i ≤ f i)) :
    (∑ i ∈ s, |f i - g i|) = |(∑ i ∈ s, f i) - ∑ i ∈ s, g i| := by
  rw [← sum_sub_distrib]
  rcases h with h|h
  · have hh (i) := sub_nonpos.mpr (h i)
    have hs := nonnegSum s _ (fun i => neg_nonneg.mpr (hh i))
    rw [sum_neg_distrib] at hs
    rw [abs_of_nonpos (neg_nonneg.mp hs), ← sum_neg_distrib]
    exact sum_congr rfl fun i _ => abs_of_nonpos (hh i)
  · have hh (i) := sub_nonneg.mpr (h i)
    rw [abs_of_nonneg (nonnegSum s _ hh)]
    exact sum_congr rfl fun i _ => abs_of_nonneg (hh i)

def leftCount (A : Fin k → Fin n) (m : ℕ) : ℝ :=
  ((univ.filter fun i => (A i).val ≤ m).card : ℝ)

theorem cut_crossing {A B : Fin k → Fin n} (ha : Monotone A) (hb : Monotone B) :
    (∑ i, |((A i).val : ℝ) - (B i).val|) =
    ∑ m ∈ range n, |leftCount A m - leftCount B m| := by
  have row (x y : Fin n) : |(x.val : ℝ) - y.val| =
      ∑ m ∈ range n, |bit m x - bit m y| := by
    have h : (∀ m, bit m x ≤ bit m y) ∨ (∀ m, bit m y ≤ bit m x) :=
      (le_total x y).imp (fun e m => bit_mono m e) (fun e m => bit_mono m e)
    rw [aligned _ (fun m => bit m x) (fun m => bit m y) h, sum_bit, sum_bit]
  simp_rw [row]
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  have h : (∀ i, bit m (A i) ≤ bit m (B i)) ∨ (∀ i, bit m (B i) ≤ bit m (A i)) := by
    by_cases h : ∀ i, bit m (A i) ≤ bit m (B i)
    · exact Or.inl h
    right
    obtain ⟨i,hi⟩ := not_forall.mp h
    intro j
    rcases le_total j i with e|e
    · have hbj := hb e
      unfold bit at *
      split_ifs at * <;> first | exact le_rfl | exact zero_le_one | omega | exact (hi le_rfl).elim | exact (hi zero_le_one).elim
    · have haj := ha e
      unfold bit at *
      split_ifs at * <;> first | exact le_rfl | exact zero_le_one | omega | exact (hi le_rfl).elim | exact (hi zero_le_one).elim
  have cnt (X : Fin k → Fin n) : leftCount X m = ∑ i, (1 - bit m (X i)) := by
    unfold leftCount
    rw [← sum_boole]
    refine sum_congr rfl fun i _ => ?_
    unfold bit
    split_ifs <;> first | omega | simp
  rw [aligned _ (fun i => bit m (A i)) (fun i => bit m (B i)) h, cnt, cnt,
    sum_sub_distrib, sum_sub_distrib, sub_sub_sub_cancel_left, abs_sub_comm]

theorem transport (k : ℕ) (f : Ω n → ℝ) :
    (∑ q : Ω n, Q k q * f q) =
    (∑ s ∈ choices n k, ∑ p : Ω n, f (sortAt s p)) /
      ((n.choose k : ℝ) * n.factorial) := by
  have e (q : Ω n) : Q k q * f q =
      ((∑ s ∈ choices n k, ∑ p : Ω n,
        (if sortAt s p = q then (1 : ℝ) else 0) * f q) /
        ((n.choose k : ℝ) * n.factorial)) := by
    simp only [Q, hits, div_mul_eq_mul_div, sum_mul]
  simp_rw [e, div_eq_mul_inv]
  rw [← sum_mul, sum_comm]
  congr 1
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  simp [ite_mul]

theorem change_on_sort (s : Finset (Fin n)) (p : Ω n) (a : Fin n → Fin n → ℝ) :
    (∑ i, a i (sortAt s p i)) - (∑ i, a i (p i)) =
    (s.card : ℝ) - (∑ i ∈ s, a i (p i)) - ∑ i ∈ s, (1 - a i (sortAt s p i)) := by
  have ho := ((sort_iff s p (sortAt s p)).mp rfl).2
  rw [← sum_sub_distrib, ← sum_subset (subset_univ s) (by
    intro i _ hi
    rw [ho i hi, sub_self]), sum_sub_distrib, sum_sub_distrib]
  simp only [sum_const, nsmul_eq_mul, mul_one]
  ring

theorem sorted_cut (s : Finset (Fin n)) (p : Ω n) :
    let A := s.orderEmbOfFin rfl
    let B := fun i => sortAt s p (A i)
    (∑ i, |((A i).val : ℝ) - (B i).val|) =
    ∑ m ∈ range n, |leftCount A m - leftCount B m| := by
  intro A B
  have hi := ((sort_iff s p (sortAt s p)).mp rfl).1
  apply cut_crossing A.monotone
  intro i j hij
  rcases hij.eq_or_lt with he|he
  · rw [he]
  · exact (hi (s.orderIsoOfFin rfl i).property (s.orderIsoOfFin rfl j).property
      (A.strictMono he)).le

theorem L_nonneg (k : ℕ) (q : Ω n) : 0 ≤ L k q :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

theorem Q_nonneg (k : ℕ) (q : Ω n) : 0 ≤ Q k q := by
  rw [planted]
  exact mul_nonneg (P_pos q).le (L_nonneg k q)

theorem meanL (hk : k ≤ n) : (∑ q : Ω n, P q * L k q) = 1 := by
  simp_rw [← planted]
  exact Q_total hk

theorem tv_abs (n k : ℕ) :
    (∑ q : Ω n, P q * |L k q - 1|) = 2 * TV n k := by
  have e (q : Ω n) : |P q - Q k q| = P q * |L k q - 1| := by
    rw [planted, ← mul_one_sub, abs_mul, abs_of_pos (P_pos q), abs_sub_comm]
  unfold TV
  simp_rw [e]
  ring

#print axioms L_nonneg
#print axioms Q_nonneg
#print axioms meanL
#print axioms tv_abs
#print axioms sort_exists
#print axioms sort_iff
#print axioms fiber
#print axioms count
#print axioms total
#print axioms P_pos
#print axioms P_total
#print axioms Q_total
#print axioms planted
#print axioms ratio
#print axioms meanZ
#print axioms normalized
#print axioms tv_loss
#print axioms tv_overlap
#print axioms cut_crossing
#print axioms transport
#print axioms change_on_sort
#print axioms sorted_cut
end R73Sort
