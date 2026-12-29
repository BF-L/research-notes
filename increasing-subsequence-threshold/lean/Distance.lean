import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open Finset
namespace R73
noncomputable section

def bit (x m : ℕ) : ℝ := if x ≤ m then 1 else 0

lemma ordered_abs {ι : Type} (s : Finset ι) (f : ι → ℝ)
    (h : (∀ i, 0 ≤ f i) ∨ (∀ i, f i ≤ 0)) :
    |∑ i ∈ s, f i| = ∑ i ∈ s, |f i| := by
  rcases h with h | h
  · rw [abs_of_nonneg (sum_nonneg fun i _ => h i)]
    exact sum_congr rfl fun i _ => (abs_of_nonneg (h i)).symm
  · rw [abs_of_nonpos (sum_nonpos fun i _ => h i), ← sum_neg_distrib]
    exact sum_congr rfl fun i _ => (abs_of_nonpos (h i)).symm

lemma weight {x n : ℕ} (hx : x ≤ n) :
    ∑ m ∈ range n, bit x m = (n : ℝ) - x := by
  have e : (range n).filter (fun m => m < x) = range x := by
    ext m
    simp only [mem_filter,mem_range]
    omega
  have b : ∀ m, bit x m = 1 - (if m < x then (1:ℝ) else 0) := by
    intro m
    unfold bit
    split_ifs <;> first | norm_num1; done | omega
  simp_rw [b]
  rw [sum_sub_distrib, sum_boole, e]
  simp

lemma bit_anti {x y : ℕ} (h : x ≤ y) (m : ℕ) : bit y m ≤ bit x m := by
  unfold bit
  split_ifs <;> first | norm_num1; done | omega

theorem cut_crossing {k n : ℕ} (I J : Fin k → Fin n)
    (hi : Monotone I) (hj : Monotone J) :
    ∑ j, |((I j).val : ℝ) - (J j).val| =
    ∑ m ∈ range n, |(∑ j, bit (I j).val m) - ∑ j, bit (J j).val m| := by
  have row (m : ℕ) :
      |(∑ j, bit (I j).val m) - ∑ j, bit (J j).val m| =
      ∑ j, |bit (I j).val m - bit (J j).val m| := by
    rw [← sum_sub_distrib]
    apply ordered_abs
    by_cases h : ∀ j, (J j).val ≤ m → (I j).val ≤ m
    · left
      intro j
      simp only [bit]
      specialize h j
      split_ifs <;> first | norm_num1; done | omega
    · push_neg at h
      obtain ⟨j,hj',hi'⟩ := h
      right
      intro i
      have u : (I i).val ≤ m → (J i).val ≤ m := by
        intro h'
        rcases le_total i j with hle | hle
        · exact le_trans (hj hle : (J i).val ≤ (J j).val) hj'
        · exact False.elim (not_le.mpr hi' (le_trans (hi hle : (I j).val ≤ (I i).val) h'))
      simp only [bit]
      split_ifs <;> first | norm_num1; done | omega
  simp_rw [row]
  rw [sum_comm (s := range n)]
  apply sum_congr rfl
  intro j _
  rw [← ordered_abs, sum_sub_distrib, weight (I j).isLt.le, weight (J j).isLt.le]
  · rw [sub_sub_sub_cancel_left, abs_sub_comm]
  · rcases le_total (I j).val (J j).val with h | h
    · exact Or.inl fun m => sub_nonneg.mpr (bit_anti h m)
    · exact Or.inr fun m => sub_nonpos.mpr (bit_anti h m)

#print axioms cut_crossing

variable {Ω : Type} [Fintype Ω]
def avg (p f : Ω → ℝ) : ℝ := ∑ w, p w * f w

lemma avg_zero (p : Ω → ℝ) : avg p (fun _ => 0) = 0 := by simp [avg]

lemma avg_sum (p : Ω → ℝ) (f : ℕ → Ω → ℝ) (m : ℕ) :
    avg p (fun w => ∑ i ∈ range m, f i w) = ∑ i ∈ range m, avg p (f i) := by
  unfold avg
  simp_rw [mul_sum]
  rw [sum_comm]

lemma const_cov (p : Ω → ℝ) (z : ℕ → Ω → ℝ) (a b : ℝ) (n m : ℕ)
    (hm : m ≤ n)
    (hc : ∀ i < n, ∀ j < n, avg p (fun w => z i w * z j w) =
      if i = j then a else b) :
    avg p (fun w => (∑ i ∈ range m, z i w)^2) = m * (a + (m-1 : ℝ)*b) := by
  simp_rw [sq, sum_mul, mul_sum]
  rw [avg_sum p (fun i w => ∑ j ∈ range m, z i w * z j w)]
  calc
    _ = ∑ _i ∈ range m, (a + (m-1 : ℝ)*b) := by
      apply sum_congr rfl
      intro i hi
      rw [avg_sum p (fun j w => z i w * z j w)]
      calc
        _ = ∑ j ∈ range m, ((if i = j then a-b else 0) + b) := by
          apply sum_congr rfl
          intro j hj
          rw [hc i (lt_of_lt_of_le (mem_range.mp hi) hm) j
            (lt_of_lt_of_le (mem_range.mp hj) hm)]
          split <;> ring
        _ = _ := by rw [sum_add_distrib, sum_ite_eq, if_pos hi]; simp; ring
    _ = _ := by simp; ring

lemma hypergeom (p : Ω → ℝ) (z : ℕ → Ω → ℝ) (b : ℝ) (n k m : ℕ)
    (hn : 2 ≤ n) (hm : m ≤ n)
    (hz : ∀ w, ∑ i ∈ range n, z i w = 0)
    (hc : ∀ i < n, ∀ j < n, avg p (fun w => z i w * z j w) =
      if i = j then 2*k*((n:ℝ)-k)/n^2 else b) :
    avg p (fun w => (∑ i ∈ range m, z i w)^2) =
    2*k*((n:ℝ)-k)/(n^2*(n-1 : ℝ)) * (m*(n-m : ℝ)) := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (n:ℝ) ≠ 0 := by linarith
  have n1 : (n:ℝ)-1 ≠ 0 := by linarith
  have ht := const_cov p z _ b n n le_rfl hc
  simp_rw [hz, zero_pow (by decide : (2:ℕ) ≠ 0), avg_zero] at ht
  have he := (mul_eq_zero.mp ht.symm).resolve_left n0
  rw [const_cov p z _ b n m hm hc]
  have hb : b = -(2*k*((n:ℝ)-k)/n^2) / (n-1:ℝ) := by
    apply (eq_div_iff n1).mpr
    linarith
  rw [hb]
  field_simp
  ring

lemma avg_sq (p f : Ω → ℝ) (hp : ∀ w, 0 ≤ p w) (ht : ∑ w, p w = 1) :
    avg p f ^ 2 ≤ avg p (fun w => f w ^ 2) := by
  have h := sum_nonneg (s:=univ) (fun w _ => mul_nonneg (hp w) (sq_nonneg (f w - avg p f)))
  have e (w : Ω) : p w * (f w - avg p f)^2 =
      p w * f w ^ 2 - 2 * avg p f * (p w * f w) + p w * (avg p f)^2 := by ring
  simp_rw [e] at h
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, ht] at h
  unfold avg at *
  linarith

lemma cut_sum (l : ℕ) :
    ∑ i ∈ range l, ((i:ℝ)+1)*((l:ℝ)+1-((i:ℝ)+1)) =
      (l:ℝ)*(l+1)*(l+2)/6 := by
  let f : ℕ → ℝ := fun i => (i:ℝ)*(i+1)*(3*(l:ℝ)+2-2*i)/6
  have e (i : ℕ) : ((i:ℝ)+1)*((l:ℝ)+1-((i:ℝ)+1)) = f (i+1) - f i := by
    unfold f; push_cast; ring
  simp_rw [e]
  rw [sum_range_sub]
  unfold f; push_cast; ring

theorem expected_distance {n k : ℕ} (hn : 2 ≤ n) (hk : k ≤ n)
    (p : Ω → ℝ) (hp : ∀ w, 0 ≤ p w) (ht : ∑ w, p w = 1)
    (I J : Ω → Fin k → Fin n)
    (hi : ∀ w, Monotone (I w)) (hj : ∀ w, Monotone (J w))
    (z : ℕ → Ω → ℝ)
    (hz : ∀ w, ∀ m < n, (∑ i ∈ range (m+1), z i w) =
      (∑ j, bit (I w j).val m) - ∑ j, bit (J w j).val m)
    (b : ℝ)
    (hc : ∀ i < n, ∀ j < n, avg p (fun w => z i w * z j w) =
      if i = j then 2*k*((n:ℝ)-k)/n^2 else b) :
    avg p (fun w => ∑ j, |((I w j).val:ℝ) - (J w j).val|) ≤
      (n:ℝ) * Real.sqrt (k / 3) := by
  let l := n-1
  have en : n = l+1 := by unfold l; omega
  have last (w : Ω) : ∑ i ∈ range n, z i w = 0 := by
    have H := hz w l (by omega)
    have e (x : Fin n) : bit x.val l = 1 := if_pos (by omega)
    simp_rw [e] at H
    rw [← en] at H
    simpa using H
  let f : ℕ → Ω → ℝ := fun m w => |∑ i ∈ range (m+1), z i w|
  have row (w : Ω) :
      (∑ j, |((I w j).val:ℝ) - (J w j).val|) = ∑ m ∈ range l, f m w := by
    rw [cut_crossing _ _ (hi w) (hj w)]
    have e : (∑ m ∈ range n, f m w) = ∑ m ∈ range l, f m w := by
      have u : f l w = 0 := by unfold f; rw [← en, last, abs_zero]
      conv => lhs; arg 1; rw [en]
      rw [sum_range_succ, u, add_zero]
    rw [← e]
    apply sum_congr rfl
    intro m hm
    unfold f
    rw [hz w m (mem_range.mp hm)]
  simp_rw [row]
  rw [avg_sum]
  have cs := sum_mul_sq_le_sq_mul_sq (range l) (fun _ => (1:ℝ)) (fun m => avg p (f m))
  simp only [one_mul, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at cs
  let c : ℝ := 2*k*((n:ℝ)-k)/(n^2*(n-1:ℝ))
  have bd : (∑ m ∈ range l, avg p (f m)^2) ≤
      c * ((l:ℝ)*(l+1)*(l+2)/6) := by
    rw [← cut_sum, mul_sum]
    apply sum_le_sum
    intro m hm
    apply le_trans (avg_sq p (f m) hp ht)
    simp only [f, sq_abs]
    rw [hypergeom p z b n k (m+1) hn (by have := mem_range.mp hm; omega) last hc]
    have er : (n:ℝ) = l+1 := by exact_mod_cast en
    unfold c
    push_cast
    rw [er]
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hk' : (k:ℝ) ≤ n := by exact_mod_cast hk
  have n0 : (n:ℝ) ≠ 0 := by linarith
  have n1 : (n:ℝ)-1 ≠ 0 := by linarith
  have el : (l:ℝ) = n-1 := by
    have er : (n:ℝ) = l+1 := by exact_mod_cast en
    linarith
  have exactBound : (l:ℝ)*(c * ((l:ℝ)*(l+1)*(l+2)/6)) =
      k*((n:ℝ)-k)*((n:ℝ)^2-1)/(3*n) := by
    unfold c
    rw [el]
    field_simp
    ring
  have up : k*((n:ℝ)-k)*((n:ℝ)^2-1)/(3*n) ≤ ((n:ℝ)*Real.sqrt (k/3))^2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    apply (div_le_iff₀ (by positivity : (0:ℝ)<3*n)).mpr
    calc
      _ ≤ (k:ℝ)*n*((n:ℝ)^2) := by
        apply mul_le_mul _ (by linarith) (by nlinarith) (by positivity)
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  have fin := cs.trans (mul_le_mul_of_nonneg_left bd (Nat.cast_nonneg l))
  rw [exactBound] at fin
  exact le_of_sq_le_sq (fin.trans up) (by positivity)

#print axioms expected_distance

abbrev Sets (n k : ℕ) := {s : Finset (Fin n) // s.card = k}
abbrev Draw (n k : ℕ) := Sets n k × Equiv.Perm (Fin n)
variable {n k : ℕ}

def images (w : Draw n k) : Sets n k :=
  ⟨w.1.val.map w.2.toEmbedding, by simp [w.1.property]⟩

def mark (s : Sets n k) (i : Fin n) : ℝ := if i ∈ s.val then 1 else 0

def uniform (n k : ℕ) (_w : Draw n k) : ℝ := (Fintype.card (Draw n k) : ℝ)⁻¹

lemma unit_mass (hk : k ≤ n) : ∑ w, uniform n k w = 1 := by
  letI : Nonempty (Draw n k) :=
    ⟨(⟨univ.map (Fin.castLEEmb hk), by simp⟩,1)⟩
  have h : (Fintype.card (Draw n k) : ℝ) ≠ 0 := by positivity
  unfold uniform
  rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ h]

lemma marks (s : Sets n k) : ∑ i, mark s i = k := by
  unfold mark
  rw [sum_boole, filter_mem_eq_inter, univ_inter, s.property]

def change (u v : Equiv.Perm (Fin n)) : Equiv.Perm (Draw n k) :=
  Equiv.prodCongr
    (Equiv.subtypeEquiv u.finsetCongr (fun _ => by simp))
    ((Equiv.mulRight u⁻¹).trans (Equiv.mulLeft v))

lemma first_mark (u v : Equiv.Perm (Fin n)) (w : Draw n k) (i : Fin n) :
    mark (change u v w).1 (u i) = mark w.1 i := by
  change (if u i ∈ w.1.val.map u.toEmbedding then (1:ℝ) else 0) = _
  simp [mark, mem_map_equiv]

lemma second_mark (u v : Equiv.Perm (Fin n)) (w : Draw n k) (i : Fin n) :
    mark (images (change u v w)) (v i) = mark (images w) i := by
  change (if v i ∈ (w.1.val.map u.toEmbedding).map
    (v * (w.2 * u⁻¹)).toEmbedding then (1:ℝ) else 0) = _
  simp [mark, images, mem_map_equiv, ← Equiv.Perm.inv_def]

lemma invariant (u v : Equiv.Perm (Fin n)) (f : Draw n k → ℝ) :
    avg (uniform n k) (fun w => f (change u v w)) = avg (uniform n k) f :=
  Equiv.sum_comp (change u v) (fun w => uniform n k w * f w)

lemma avg_fin (p : Ω → ℝ) (f : Fin n → Ω → ℝ) :
    (∑ i, avg p (f i)) = avg p (fun w => ∑ i, f i w) := by
  unfold avg
  simp_rw [mul_sum]
  rw [sum_comm]

lemma const_mean (i : Fin n) (f : Fin n → Draw n k → ℝ)
    (r : ℝ) (ht : avg (uniform n k) (fun w => ∑ j, f j w) = r)
    (he : ∀ j, avg (uniform n k) (f j) = avg (uniform n k) (f i)) :
    avg (uniform n k) (f i) = r / n := by
  rw [← avg_fin] at ht
  have e : (∑ j, avg (uniform n k) (f j)) = ∑ _ : Fin n, avg (uniform n k) (f i) :=
    sum_congr rfl fun j _ => he j
  rw [e, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at ht
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))
  rw [eq_div_iff hn, mul_comm, ht]

lemma mark_mean (hk : k ≤ n) (a : Draw n k → Sets n k)
    (hs : ∀ (u : Equiv.Perm (Fin n)) (w : Draw n k) (i : Fin n),
       mark (a (change u u w)) (u i) = mark (a w) i) (i : Fin n) :
    avg (uniform n k) (fun w => mark (a w) i) = k / (n:ℝ) := by
  apply const_mean i (fun j w => mark (a w) j)
  · simp_rw [marks]
    unfold avg
    rw [← sum_mul, unit_mass hk, one_mul]
  · intro j
    rw [← invariant (Equiv.swap i j) (Equiv.swap i j) (fun w => mark (a w) j)]
    have e (w : Draw n k) := hs (Equiv.swap i j) w i
    simp only [Equiv.swap_apply_left] at e
    simp_rw [e]

lemma mark_joint (hk : k ≤ n) (i : Fin n) :
    avg (uniform n k) (fun w => mark w.1 i * mark (images w) i) =
    ((k:ℝ) * (k / (n:ℝ))) / n := by
  apply const_mean i (fun j w => mark w.1 i * mark (images w) j)
  · simp_rw [← mul_sum, marks]
    have h := mark_mean hk (fun w => w.1) (fun u => first_mark u u) i
    unfold avg at *
    simp_rw [← mul_assoc]
    rw [← sum_mul, h, mul_comm]
  · intro j
    rw [← invariant 1 (Equiv.swap i j) (fun w => mark w.1 i * mark (images w) j)]
    have e (w : Draw n k) := second_mark 1 (Equiv.swap i j) w i
    have d (w : Draw n k) := first_mark 1 (Equiv.swap i j) w i
    simp only [Equiv.swap_apply_left] at e
    simp only [Equiv.Perm.one_apply] at d
    simp_rw [e,d]

def dif (w : Draw n k) (i : Fin n) : ℝ := mark w.1 i - mark (images w) i

lemma diagonal (hk : k ≤ n) (i : Fin n) :
    avg (uniform n k) (fun w => dif w i * dif w i) =
    2*k*((n:ℝ)-k)/n^2 := by
  have h₁ := mark_mean hk (fun w => w.1) (fun u => first_mark u u) i
  have h₂ := mark_mean hk images (fun u => second_mark u u) i
  have h₃ := mark_joint hk i
  have e (w : Draw n k) : uniform n k w * (dif w i * dif w i) =
      uniform n k w * mark w.1 i + uniform n k w * mark (images w) i -
      2 * (uniform n k w * (mark w.1 i * mark (images w) i)) := by
    unfold dif mark
    split_ifs <;> ring
  unfold avg at *
  simp_rw [e]
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, h₁, h₂, h₃]
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))
  field_simp
  ring

lemma twoPerm (i j a b : Fin n) (h : i ≠ j) (g : a ≠ b) :
    ∃ u : Equiv.Perm (Fin n), u i = a ∧ u j = b := by
  let v := Equiv.swap i a
  have e : v i = a := Equiv.swap_apply_left _ _
  have d : a ≠ v j := by rw [← e]; exact v.injective.ne h
  refine ⟨v.trans (Equiv.swap (v j) b), ?_, ?_⟩
  · rw [Equiv.trans_apply, e, Equiv.swap_apply_of_ne_of_ne d g]
  · exact Equiv.swap_apply_left _ _

lemma off_diag (i j a b : Fin n) (h : i ≠ j) (g : a ≠ b) :
    avg (uniform n k) (fun w => dif w i * dif w j) =
    avg (uniform n k) (fun w => dif w a * dif w b) := by
  obtain ⟨u, rfl, rfl⟩ := twoPerm i j a b h g
  rw [← invariant u u (fun w => dif w (u i) * dif w (u j))]
  simp only [dif, first_mark, second_mark]

def coord (i : ℕ) (w : Draw n k) : ℝ :=
  if h : i < n then dif w ⟨i,h⟩ else 0

lemma mark_count (s : Sets n k) (m : ℕ) :
    (∑ i ∈ range (m+1), if h : i < n then mark s ⟨i,h⟩ else 0) =
    ∑ j, bit (s.val.orderEmbOfFin s.property j).val m := by
  have e (i : ℕ) : (if h : i < n then mark s ⟨i,h⟩ else 0) =
      ∑ j ∈ s.val, if j.val = i then (1:ℝ) else 0 := by
    split
    next h =>
      have q (j : Fin n) : j.val = i ↔ j = ⟨i,h⟩ := by simp [Fin.ext_iff]
      simp_rw [q]
      rw [sum_ite_eq']
      rfl
    next h =>
      symm
      exact sum_eq_zero fun j _ => if_neg (by omega)
  simp_rw [e]
  rw [sum_comm]
  have eq := sum_map (s:=univ) (s.val.orderEmbOfFin s.property).toEmbedding
    (fun j : Fin n => bit j.val m)
  rw [s.val.map_orderEmbOfFin_univ s.property] at eq
  refine Eq.trans ?_ eq
  apply sum_congr rfl
  intro j _
  rw [sum_ite_eq]
  simp [mem_range,bit,Nat.lt_succ_iff]

lemma coord_cuts (w : Draw n k) (m : ℕ) :
    (∑ i ∈ range (m+1), coord i w) =
      (∑ j, bit (w.1.val.orderEmbOfFin w.1.property j).val m) -
      ∑ j, bit ((images w).val.orderEmbOfFin (images w).property j).val m := by
  rw [← mark_count, ← mark_count, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp only [coord,dif]
  split <;> simp

def disp (w : Draw n k) : ℝ :=
  ∑ j, |((w.1.val.orderEmbOfFin w.1.property j).val : ℝ) -
        ((images w).val.orderEmbOfFin (images w).property j).val|

theorem sorting_distance (hn : 2 ≤ n) (hk : k ≤ n) :
    avg (uniform n k) disp ≤ (n:ℝ) * Real.sqrt (k/3) := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hab : a ≠ b := by simp [a,b]
  apply expected_distance hn hk (uniform n k) (fun w => by unfold uniform; positivity)
    (unit_mass hk) (fun w => w.1.val.orderEmbOfFin w.1.property)
    (fun w => (images w).val.orderEmbOfFin (images w).property)
    (fun w => (w.1.val.orderEmbOfFin w.1.property).monotone)
    (fun w => ((images w).val.orderEmbOfFin (images w).property).monotone)
    coord (fun w m _ => coord_cuts w m) (avg (uniform n k) (fun w => dif w a * dif w b))
  intro i hi j hj
  simp only [coord, dif_pos hi, dif_pos hj]
  by_cases h : i = j
  · subst j
    rw [if_pos rfl, diagonal hk]
  · rw [if_neg h]
    exact off_diag _ _ _ _ (by simp [h]) hab

#print axioms sorting_distance

end
end R73
