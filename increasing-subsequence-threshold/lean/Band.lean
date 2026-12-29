import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset
noncomputable section
namespace R73.Bands
variable {n : ℕ}

abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)
abbrev Mat (n : ℕ) := Fin n → Fin n → ℝ

def avg (f : Perm n → ℝ) : ℝ :=
  (Fintype.card (Perm n) : ℝ)⁻¹ * ∑ p, f p

lemma avg_const (x : ℝ) : avg (n := n) (fun _ => x) = x := by
  have h : (0 : ℝ) < Fintype.card (Perm n) := Nat.cast_pos.mpr Fintype.card_pos
  simp only [avg, sum_const, card_univ, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ h.ne', one_mul]

lemma avg_sum (s : Finset (Fin n)) (f : Perm n → Fin n → ℝ) :
    avg (fun p => ∑ i ∈ s, f p i) = ∑ i ∈ s, avg (fun p => f p i) := by
  unfold avg
  rw [sum_comm, mul_sum]

lemma swap_avg (f : Perm n → ℝ) (i j : Fin n) :
    avg (fun p => f (p * Equiv.swap i j)) = avg f := by
  unfold avg
  exact congrArg (fun z : ℝ => (Fintype.card (Perm n) : ℝ)⁻¹ * z)
    (Equiv.sum_comp (Equiv.mulRight (Equiv.swap i j)) f)

lemma marginal (i : Fin n) (f : Fin n → ℝ) :
    (n : ℝ) * avg (fun p => f (p i)) = ∑ j, f j := by
  have e (j : Fin n) : avg (fun p => f (p j)) = avg (fun p => f (p i)) := by
    simpa only [Equiv.Perm.mul_apply, Equiv.swap_apply_left] using
      swap_avg (fun p => f (p i)) i j
  have g := avg_sum (univ : Finset (Fin n)) (fun p j => f (p j))
  simp only [Equiv.sum_comp, avg_const, e, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul] at g
  exact g.symm

lemma pair (hn : 2 ≤ n) (i r : Fin n) (f g : Fin n → ℝ)
    (hg : ∑ j, g j = 0) :
    ((n : ℝ)-1) * avg (fun p => f (p i) * g (p r)) =
      (if r = i then ∑ j, f j * g j else 0) -
        avg (fun p => f (p i) * g (p i)) := by
  by_cases h : r = i
  · subst r
    rw [if_pos rfl, ← marginal i (fun j => f j * g j)]
    ring
  rw [if_neg h, zero_sub]
  have e (s : Fin n) (hs : s ∈ univ.erase i) :
      avg (fun p => f (p i) * g (p s)) = avg (fun p => f (p i) * g (p r)) := by
    have hi : i ≠ s := (mem_erase.mp hs).1.symm
    simpa only [Equiv.Perm.mul_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne (Ne.symm h) hi] using
      swap_avg (fun p => f (p i) * g (p r)) r s
  have z (p : Perm n) :
      ∑ s ∈ univ.erase i, f (p i) * g (p s) = -(f (p i) * g (p i)) := by
    have u := sum_erase_add univ (fun s => g (p s)) (mem_univ i)
    rw [Equiv.sum_comp p g, hg] at u
    rw [← mul_sum, eq_neg_of_add_eq_zero_left u, mul_neg]
  have v := avg_sum (univ.erase i) (fun p s => f (p i) * g (p s))
  rw [sum_congr rfl e, sum_const, card_erase_of_mem (mem_univ i), card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at v
  rw [← v]
  simp only [z, avg, sum_neg_distrib, mul_neg]

def stat (a : Mat n) (p : Perm n) : ℝ := ∑ i, a i (p i)
def total (a : Mat n) : ℝ := ∑ i, ∑ j, a i j
def energy (a : Mat n) : ℝ := ∑ i, ∑ j, (a i j)^2

lemma centered_second (hn : 2 ≤ n) (b : Mat n)
    (hr : ∀ i, ∑ j, b i j = 0) (hc : ∀ j, ∑ i, b i j = 0) :
    ((n : ℝ)-1) * avg (fun p => stat b p ^ 2) = energy b := by
  have row (i : Fin n) :
      ((n : ℝ)-1) * avg (fun p => b i (p i) * stat b p) =
        ∑ j, b i j ^ 2 := by
    simp only [stat, mul_sum, avg_sum, pair hn i _ (b i) _ (hr _)]
    rw [sum_sub_distrib, ← avg_sum univ (fun p r => b i (p i) * b r (p i))]
    simp [← mul_sum, hc, avg_const, sq]
  have ex (p : Perm n) : stat b p ^ 2 = ∑ i, b i (p i) * stat b p := by
    rw [sq, ← sum_mul]
    rfl
  simp only [ex, avg_sum, mul_sum, row, energy]

lemma mean_mul (a : Mat n) : (n : ℝ) * avg (stat a) = total a := by
  unfold stat total
  rw [avg_sum, mul_sum]
  exact sum_congr rfl fun i _ => marginal i (a i)

def center (a : Mat n) (i j : Fin n) : ℝ :=
  a i j - (∑ s, a i s) / n - (∑ r, a r j) / n + avg (stat a) / n

lemma center_row (hn : 2 ≤ n) (a : Mat n) (i : Fin n) :
    ∑ j, center a i j = 0 := by
  have h : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < n) : (0:ℝ) < n).ne'
  simp only [center, div_eq_mul_inv, sum_add_distrib, sum_sub_distrib,
    sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, ← sum_mul]
  rw [sum_comm (f := fun j r => a r j)]
  change _ - total a * (n : ℝ)⁻¹ + _ = 0
  rw [← mean_mul]
  field_simp

lemma center_col (hn : 2 ≤ n) (a : Mat n) (j : Fin n) :
    ∑ i, center a i j = 0 := by
  have h : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < n) : (0:ℝ) < n).ne'
  simp only [center, div_eq_mul_inv, sum_add_distrib, sum_sub_distrib,
    sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, ← sum_mul]
  change _ - total a * (n : ℝ)⁻¹ - _ + _ = 0
  rw [← mean_mul]
  field_simp

lemma center_stat (hn : 2 ≤ n) (a : Mat n) (p : Perm n) :
    stat (center a) p = stat a p - avg (stat a) := by
  have h : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < n) : (0:ℝ) < n).ne'
  unfold stat at *
  simp only [center, div_eq_mul_inv, sum_add_distrib, sum_sub_distrib,
    sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, ← sum_mul]
  rw [Equiv.sum_comp p (fun j => ∑ r, a r j), sum_comm (f := fun j r => a r j)]
  change stat a p - total a * (n : ℝ)⁻¹ - total a * (n : ℝ)⁻¹ + _ = _
  rw [← mean_mul]
  field_simp
  ring_nf
  rfl

lemma orthogonal (hn : 2 ≤ n) (a : Mat n) :
    ∑ i, ∑ j, center a i j * (a i j - center a i j) = 0 := by
  let b := center a
  let r := fun i => (∑ j, a i j) / (n : ℝ) - avg (stat a) / n
  let c := fun j => (∑ i, a i j) / (n : ℝ)
  have e (i j : Fin n) : center a i j * (a i j - center a i j) =
      b i j * r i + b i j * c j := by
    unfold b r c center
    ring
  have z (i : Fin n) : ∑ j, b i j * r i = 0 := by
    rw [← sum_mul, show ∑ j, b i j = 0 from center_row hn a i, zero_mul]
  simp only [e, sum_add_distrib, z, sum_const_zero, zero_add]
  rw [sum_comm]
  exact sum_eq_zero fun j _ => by
    rw [← sum_mul, show ∑ i, b i j = 0 from center_col hn a j, zero_mul]

lemma energy_le (hn : 2 ≤ n) (a : Mat n) : energy (center a) ≤ energy a := by
  have h : energy (center a) + 2 * (∑ i, ∑ j, center a i j * (a i j - center a i j))
      ≤ energy a := by
    simp only [energy, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    nlinarith [sq_nonneg (a i j - center a i j)]
  rwa [orthogonal hn a, mul_zero, add_zero] at h

def variance (f : Perm n → ℝ) : ℝ := avg (fun p => (f p - avg f)^2)

theorem variance_identity (hn : 2 ≤ n) (a : Mat n) :
    variance (stat a) = energy (center a) / ((n : ℝ) - 1) := by
  have h : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  apply (eq_div_iff (sub_pos.mpr h).ne').mpr
  rw [mul_comm]
  simpa only [center_stat hn, variance] using
    centered_second hn (center a) (center_row hn a) (center_col hn a)

theorem variance_bound (hn : 2 ≤ n) (a : Mat n)
    (ha : ∀ i j, a i j = 0 ∨ a i j = 1) :
    variance (stat a) ≤ (n : ℝ) * avg (stat a) / ((n : ℝ) - 1) := by
  have h : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have e : energy a = total a := by
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rcases ha i j with z | z <;> simp [z]
  rw [variance_identity hn, mean_mul, ← e]
  exact div_le_div_of_nonneg_right (energy_le hn a) (sub_pos.mpr h).le

def band (n w : ℕ) : Mat n := fun i j =>
  if i.val ≤ j.val + w ∧ j.val ≤ i.val + w then 1 else 0

theorem band_variance (hn : 2 ≤ n) (w : ℕ) :
    variance (stat (band n w)) ≤
      (n : ℝ) * avg (stat (band n w)) / ((n : ℝ) - 1) := by
  apply variance_bound hn
  intro i j
  unfold band
  split <;> simp

#print axioms band_variance
#print axioms mean_mul
#print axioms pair
#print axioms variance_identity
#print axioms variance_bound
end R73.Bands

open Finset
noncomputable section
namespace R73.Bands
variable {n k : ℕ}

def hits (n w : ℕ) (i : Fin n) : Finset (Fin n) :=
  univ.filter (fun j => i.val ≤ j.val + w ∧ j.val ≤ i.val + w)

lemma hits_card (w : ℕ) (i : Fin n) :
    (hits n w i).card = min n (i.val+w+1) - (i.val-w) := by
  rw [← card_range (min n (i.val+w+1) - (i.val-w))]
  refine card_bij (fun j _ => j.val - (i.val-w)) ?_ ?_ ?_
  · intro j hj
    simp only [hits, mem_filter, mem_univ, true_and] at hj
    rw [mem_range]
    dsimp only
    omega
  · intro j hj l hl e
    simp only [hits, mem_filter, mem_univ, true_and] at hj hl
    dsimp only at e
    apply Fin.ext
    omega
  · intro t ht
    rw [mem_range] at ht
    have h : t+(i.val-w)<n := by omega
    refine ⟨⟨t+(i.val-w),h⟩,?_,?_⟩
    · simp only [hits, mem_filter, mem_univ, true_and]
      omega
    · simp

theorem band_row (w : ℕ) (i : Fin n) :
    ∑ j, band n w i j = ((min n (i.val+w+1) - (i.val-w) : ℕ) : ℝ) := by
  rw [← hits_card w i]
  unfold band
  rw [← sum_filter]
  simp [hits]

theorem band_mean_le (hn : 2 ≤ n) (w : ℕ) :
    avg (stat (band n w)) ≤ 2 * (w : ℝ) + 1 := by
  have h : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  apply le_of_mul_le_mul_left _ h
  rw [mean_mul]
  calc
    total (band n w) ≤ ∑ _i : Fin n, (2 * (w:ℝ) + 1) := by
      apply sum_le_sum
      intro i _
      rw [band_row]
      exact_mod_cast (show min n (i.val+w+1) - (i.val-w) ≤ 2*w+1 by omega)
    _ = _ := by simp [mul_add]

theorem band_var_le (hn : 2 ≤ n) (w : ℕ) :
    variance (stat (band n w)) ≤ 4 * (w : ℝ) + 2 := by
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  refine (band_variance hn w).trans ?_
  apply (div_le_iff₀ (show (0:ℝ) < n-1 by linarith)).mpr
  have m := mul_le_mul_of_nonneg_left (band_mean_le hn w) (Nat.cast_nonneg (α := ℝ) n)
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (Nat.cast_nonneg (α := ℝ) w)]

theorem band_ceil (hn : 2 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    avg (stat (band n ⌈x⌉₊)) ≤ 2*x+3 ∧
    variance (stat (band n ⌈x⌉₊)) ≤ 4*x+6 := by
  have h := Nat.ceil_lt_add_one hx
  constructor
  · linarith [band_mean_le hn ⌈x⌉₊]
  · linarith [band_var_le hn ⌈x⌉₊]

theorem band_floor (hn : 2 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    avg (stat (band n ⌊x⌋₊)) ≤ 2*x+1 ∧
    variance (stat (band n ⌊x⌋₊)) ≤ 4*x+2 := by
  have h := Nat.floor_le hx
  constructor
  · linarith [band_mean_le hn ⌊x⌋₊]
  · linarith [band_var_le hn ⌊x⌋₊]

theorem scaled_band (hn : 2 ≤ n) (k : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    avg (stat (band n ⌈a*n/Real.sqrt k⌉₊)) ≤ 2*a*n/Real.sqrt k+3 ∧
    variance (stat (band n ⌈a*n/Real.sqrt k⌉₊)) ≤ 4*a*n/Real.sqrt k+6 := by
  have h := band_ceil hn (x := a*n/Real.sqrt k)
    (div_nonneg (mul_nonneg ha (Nat.cast_nonneg _)) (Real.sqrt_nonneg _))
  constructor
  · exact h.1.trans_eq (by ring)
  · exact h.2.trans_eq (by ring)

theorem eq_two (hk : 400 ≤ k) (hkn : k ≤ n) :
    avg (stat (band n ⌈2*(n:ℝ)/Real.sqrt k⌉₊)) ≤ 4*(n:ℝ)/Real.sqrt k+3 ∧
    variance (stat (band n ⌈2*(n:ℝ)/Real.sqrt k⌉₊)) ≤ 10*(n:ℝ)/Real.sqrt k := by
  have h := scaled_band (n:=n) (by omega) k (a:=2) (by norm_num)
  have h1 : (400:ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (k:ℝ) ≤ n := by exact_mod_cast hkn
  have hs := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) k)
  have hp : (0:ℝ) < Real.sqrt k := Real.sqrt_pos_of_pos (by linarith)
  have ht : (20:ℝ) ≤ Real.sqrt k := by nlinarith
  have hd : (20:ℝ) ≤ (n:ℝ)/Real.sqrt k := by
    apply (le_div_iff₀ hp).mpr
    nlinarith
  constructor
  · exact h.1.trans_eq (by ring)
  · refine h.2.trans ?_
    simp only [div_eq_mul_inv] at hd ⊢
    linarith

#print axioms hits_card
#print axioms band_row
#print axioms band_mean_le
#print axioms band_var_le
#print axioms band_ceil
#print axioms band_floor
#print axioms scaled_band
#print axioms eq_two
end R73.Bands
