import Distance
import R73Sort
import Band
import Tail
import AnalysisBounds
open Finset
namespace R73
noncomputable section
variable {n k : ℕ}

def sorted (w : Draw n k) := R73Sort.sortAt w.1.val w.2

theorem paired (w : Draw n k) :
    (fun j => sorted w (w.1.val.orderEmbOfFin w.1.property j)) =
    (images w).val.orderEmbOfFin (images w).property := by
  have h := (R73Sort.sort_iff w.1.val w.2 (sorted w)).mp rfl
  apply orderEmbOfFin_unique
  · intro j
    let x := w.1.val.orderEmbOfFin w.1.property j
    have hx : x ∈ w.1.val := w.1.val.orderEmbOfFin_mem w.1.property j
    change sorted w x ∈ w.1.val.map w.2.toEmbedding
    rw [mem_map_equiv]
    by_contra ho
    have he := h.2 _ ho
    rw [w.2.apply_symm_apply] at he
    exact ho (((sorted w).injective he).symm ▸ hx)
  · intro i j hij
    exact h.1 (w.1.val.orderEmbOfFin_mem _ i)
      (w.1.val.orderEmbOfFin_mem _ j) ((w.1.val.orderEmbOfFin _).strictMono hij)

def missed (b : ℕ) (w : Draw n k) :=
  ∑ i ∈ w.1.val, (1 - Bands.band n b i (sorted w i))

lemma price (b : ℕ) (i j : Fin n) :
    (b:ℝ)*(1 - Bands.band n b i j) ≤ |(i.val:ℝ)-j.val| := by
  unfold Bands.band
  split
  · simp
  next h =>
    rw [sub_zero, mul_one]
    rcases le_total i.val j.val with hle|hle
    · apply le_trans _ (neg_le_abs _)
      have h' : (i.val:ℝ)+b ≤ j.val := by exact_mod_cast (show i.val + b ≤ j.val by omega)
      linarith
    · apply le_trans _ (le_abs_self _)
      have h' : (j.val:ℝ)+b ≤ i.val := by exact_mod_cast (show j.val + b ≤ i.val by omega)
      linarith

theorem missed_cost (b : ℕ) (w : Draw n k) : (b:ℝ) * missed b w ≤ disp w := by
  let f (i : Fin n) := 1 - Bands.band n b i (sorted w i)
  have sm := sum_map (s:=univ) (w.1.val.orderEmbOfFin w.1.property).toEmbedding f
  rw [w.1.val.map_orderEmbOfFin_univ w.1.property] at sm
  change (b:ℝ)*(∑ i ∈ w.1.val, f i) ≤ _
  rw [sm, mul_sum]
  unfold disp
  apply sum_le_sum
  intro j _
  rw [← congrFun (paired w) j]
  exact price b _ _

theorem mean_missed (hn : 2 ≤ n) (hk : k ≤ n) (b : ℕ) :
    (b:ℝ) * avg (uniform n k) (missed b) ≤ (n:ℝ)*Real.sqrt (k/3) := by
  apply le_trans _ (sorting_distance hn hk)
  unfold avg
  rw [mul_sum]
  apply sum_le_sum
  intro w _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (missed_cost b w) (by unfold uniform; positivity)

#print axioms mean_missed

open R73Sort (P Q TV)
lemma set_count (n k : ℕ) : Fintype.card (Sets n k) = n.choose k := by
  unfold Sets
  rw [Fintype.card_subtype]
  have e : (univ.filter (fun s : Finset (Fin n) => s.card = k)) =
      (univ : Finset (Fin n)).powersetCard k := by ext; simp
  rw [e, card_powersetCard, card_univ, Fintype.card_fin]

lemma avg_sorted (f : Equiv.Perm (Fin n) → ℝ) (k : ℕ) :
    avg (uniform n k) (fun w => f (sorted w)) = avg (Q k) f := by
  unfold avg uniform
  rw [R73Sort.transport, ← mul_sum, Fintype.sum_prod_type,
    Fintype.card_prod, set_count, Fintype.card_perm, Fintype.card_fin, Nat.cast_mul,
    div_eq_inv_mul]
  have e : ∀ s : Finset (Fin n), s ∈ R73Sort.choices n k ↔ s.card = k :=
    fun s => by simp [R73Sort.choices]
  rw [sum_subtype (R73Sort.choices n k) e]
  rfl

lemma avg_orig (hk : k ≤ n) (f : Equiv.Perm (Fin n) → ℝ) :
    avg (uniform n k) (fun w => f w.2) = Bands.avg f := by
  have h : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
  unfold avg uniform Bands.avg
  rw [← mul_sum, Fintype.sum_prod_type, Fintype.card_prod, set_count, Nat.cast_mul]
  simp only [sum_const, card_univ, nsmul_eq_mul, set_count]
  rw [mul_inv, mul_left_comm, ← mul_assoc _ _ (∑ p, f p), ← mul_assoc, mul_inv_cancel₀ h, one_mul]

lemma avg_P (f : Equiv.Perm (Fin n) → ℝ) : avg P f = Bands.avg f := by
  unfold avg P Bands.avg Bands.Perm
  rw [← mul_sum, Fintype.card_perm, Fintype.card_fin, one_div]

lemma factor (hk : k ≤ n) (g : Sets n k → ℝ) (f : Equiv.Perm (Fin n) → ℝ) :
    avg (uniform n k) (fun w => g w.1 * f w.2) =
    avg (uniform n k) (fun w => g w.1) * Bands.avg f := by
  have hc : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0 := by positivity
  have hd : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
  unfold avg uniform Bands.avg Bands.Perm
  rw [← mul_sum, ← mul_sum, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [← mul_sum, ← sum_mul, sum_const, card_univ, nsmul_eq_mul]
  field_simp; ring

def before (b : ℕ) (w : Draw n k) := ∑ i ∈ w.1.val, Bands.band n b i (w.2 i)

theorem mean_before (hk : k ≤ n) (b : ℕ) :
    avg (uniform n k) (before b) = (k:ℝ)/n * Bands.avg (Bands.stat (Bands.band n b)) := by
  have e (w : Draw n k) : before b w = ∑ i, mark w.1 i * Bands.band n b i (w.2 i) := by
    unfold before mark
    simp only [ite_mul, one_mul, zero_mul]
    rw [sum_ite_mem, univ_inter]
  rw [funext e]
  rw [← avg_fin (uniform n k) (fun i w => mark w.1 i * Bands.band n b i (w.2 i))]
  unfold Bands.stat
  rw [Bands.avg_sum, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [factor hk (fun s => mark s i) (fun p => Bands.band n b i (p i)),
      mark_mean hk (fun w => w.1) (fun u => first_mark u u)]

lemma tv_upper (k : ℕ) (f : Equiv.Perm (Fin n) → ℝ) (D : ℝ) (hf : ∀ i, |f i| ≤ D) :
    avg (Q k) f - avg P f ≤ 2*D*TV n k := by
  unfold avg TV
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ i, |P i - Q k i| * D := by
      apply sum_le_sum
      intro i _
      rw [← sub_mul, abs_sub_comm]
      exact (le_abs_self _).trans ((abs_mul _ _).le.trans
        (mul_le_mul_of_nonneg_left (hf i) (abs_nonneg _)))
    _ = _ := by rw [← sum_mul]; ring

def test (K r y : ℝ) := max (-r) (min (K+r) y) - K/2

lemma test_bdd {K r : ℝ} (hk : 0 ≤ K) (hr : 0 ≤ r) (y : ℝ) :
    |test K r y| ≤ K/2+r := by
  unfold test
  have h : max (-r) (min (K+r) y) ≤ K+r :=
    max_le (by linarith) (min_le_left _ _)
  have g := le_max_left (-r) (min (K+r) y)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma test_diff {K r u v x y : ℝ} (hr : 0 < r)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (e : y-x = K-u-v) :
    K-u-v-x^2/(4*r) ≤ test K r y - test K r x := by
  have l : -x-r ≤ x^2/(4*r) := (le_div_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg (x+2*r)])
  have g : x-r ≤ x^2/(4*r) := (le_div_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg (x-2*r)])
  have p : 0 ≤ x^2/(4*r) := by positivity
  unfold test
  have u₁ := le_max_right (-r) (min (K+r) y)
  have u₂ := min_le_right (K+r) x
  rcases le_total y (K+r) with a|a
  · rw [min_eq_right a] at u₁ ⊢
    rcases max_choice (-r) (min (K+r) x) with c|c <;> rw [c] <;> linarith
  · rw [min_eq_left a] at u₁ ⊢
    rcases max_choice (-r) (min (K+r) x) with c|c <;> rw [c] <;> linarith

def X (n b : ℕ) := Bands.stat (Bands.band n b)

lemma shift (b : ℕ) (w : Draw n k) :
    X n b (sorted w) - X n b w.2 = (k:ℝ) - before b w - missed b w := by
  have e := R73Sort.change_on_sort w.1.val w.2 (Bands.band n b)
  rw [w.1.property] at e
  exact e

lemma budget (hk : k ≤ n) (b : ℕ) {r : ℝ} (hr : 0 < r) :
    (k:ℝ) - (k:ℝ)/n * Bands.avg (X n b) - avg (uniform n k) (missed b) -
    Bands.variance (X n b)/(4*r) ≤ (k+2*r)*TV n k := by
  let μ := Bands.avg (X n b)
  let f := fun p => test k r (X n b p - μ)
  have tv := tv_upper k f ((k:ℝ)/2+r) (fun _ => test_bdd (by positivity) hr.le _)
  rw [← avg_sorted, avg_P, ← avg_orig hk] at tv
  rw [show (k:ℝ)+2*r = 2*((k:ℝ)/2+r) by ring]
  apply le_trans _ tv
  have a : avg (uniform n k) (fun w =>
      (k:ℝ) - before b w - missed b w - (X n b w.2 - μ)^2/(4*r)) ≤
      avg (uniform n k) (fun w => f (sorted w)) - avg (uniform n k) (fun w => f w.2) := by
    unfold avg
    rw [← sum_sub_distrib]
    apply sum_le_sum
    intro w _
    rw [← mul_sub]
    apply mul_le_mul_of_nonneg_left _ (by unfold uniform; positivity)
    apply test_diff hr _ _ (by rw [sub_sub_sub_cancel_right]; exact shift b w)
    · apply sum_nonneg
      intro i _
      unfold Bands.band
      split <;> simp
    · apply sum_nonneg
      intro i _
      unfold Bands.band
      split <;> simp
  have g := avg_orig hk (fun p => (X n b p - μ)^2)
  have d := mean_before hk b
  unfold avg at a g d ⊢
  simp only [mul_sub, ← mul_div_assoc, sum_sub_distrib, ← sum_div] at a
  rw [← sum_mul, unit_mass hk, one_mul, d, g] at a
  exact a

#print axioms budget

theorem missed_scale (hn : 2 ≤ n) (hk : 0 < k) (hkn : k ≤ n)
    {a : ℝ} (ha : 0 < a) :
    avg (uniform n k) (missed ⌈a*n/Real.sqrt k⌉₊) ≤
      (k:ℝ) * (1 / (Real.sqrt 3 * a)) := by
  have h := mean_missed hn hkn ⌈a*n/Real.sqrt k⌉₊
  have nk : 0 < (n:ℝ) := by positivity
  have sk := Real.sqrt_pos.mpr (show (0:ℝ) < k by positivity)
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<(⌈a*n/Real.sqrt k⌉₊:ℝ) from
    lt_of_lt_of_le (by positivity) (Nat.le_ceil _))
  apply h.trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
  rw [Real.sqrt_div (by positivity)]
  apply le_of_eq
  have h3 : (0:ℝ) < Real.sqrt 3 := by positivity
  field_simp
  linear_combination (n:ℝ) * Real.sqrt 3 * a * Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) k)

theorem master (hn : 2 ≤ n) (hk : 0 < k) (hkn : k ≤ n)
    {a t v : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hv : Bands.variance (X n ⌈a*n/Real.sqrt k⌉₊) ≤ v*k^2) :
    1 - (2*(a/Real.sqrt k)+3/n+1/(Real.sqrt 3*a)) - v/(4*t)
    ≤ (1+2*t)*TV n k := by
  have kn : (0:ℝ) < k := by positivity
  have nn : (0:ℝ) < n := by positivity
  let b := ⌈a*n/Real.sqrt k⌉₊
  have h := budget hkn b (show (0:ℝ)< k*t by positivity)
  have u : (k:ℝ)/n * Bands.avg (X n b) ≤ k*(2*(a/Real.sqrt k)+3/n) := by
    apply le_trans (mul_le_mul_of_nonneg_left (Bands.scaled_band hn k ha.le).1 (by positivity))
    field_simp
    exact le_of_eq (by ring)
  have w := missed_scale hn hk hkn ha
  have z : Bands.variance (X n b)/(4*(k*t)) ≤ k*(v/(4*t)) := by
    apply le_trans (div_le_div_of_nonneg_right hv (by positivity))
    apply le_of_eq
    field_simp
    ring
  apply le_of_mul_le_mul_left _ kn
  unfold b at *
  linarith only [h,u,w,z]

theorem finite_TV (hk : 400 ≤ k) (hkn : k ≤ n) :
    1 / (16 + 240*((n:ℝ)/Real.sqrt k)/k^2) ≤ TV n k := by
  have hkp : 0 < k := by omega
  have hnp : 0 < n := by omega
  have hkr : (400:ℝ) ≤ k := by exact_mod_cast hk
  have hnr : (k:ℝ) ≤ n := by exact_mod_cast hkn
  let v := 10*(n:ℝ)/Real.sqrt k / k^2
  let t := (3:ℝ)/2 + 3*v
  have hv : 0 < v := by unfold v; positivity
  have ht : 0 < t := by unfold t; positivity
  have h := master (by omega) hkp hkn (show (0:ℝ)<2 by norm_num) ht (v:=v)
    ((Bands.eq_two hk hkn).2.trans_eq (by unfold v; field_simp; ring))
  have e := Analysis.bandLoss hkr hnr
  have h' : v/(4*t) ≤ 1/4 := by
    apply (div_le_iff₀ (by positivity)).mpr
    unfold t
    linarith
  rw [mul_comm (Real.sqrt 3) 2] at h
  simp only [div_eq_mul_inv] at h e h'
  have step : 1/4 ≤ (1+2*t)*TV n k := by linarith
  apply (div_le_iff₀ (by positivity)).mpr
  unfold t v at step
  simp only [div_eq_mul_inv] at step ⊢
  linarith only [step]

#print axioms finite_TV

#print axioms mean_before
#print axioms avg_sorted
#print axioms master
end
end R73
