import InterlaceWeightProgress
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Bounds

open Finset
noncomputable section
namespace R73

/-- Elementary coefficient convolution. -/
def coefConv (a b : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ Finset.antidiagonal n, a p.1 * b p.2

/-- The binomial-type recurrence is closed under finite convolution. -/
theorem coefConv_recurrence (a b : ℕ → ℝ) (α β : ℝ)
    (ha : ∀ n : ℕ, ((n : ℝ)+1) * a (n+1) = ((n : ℝ)+α)*a n)
    (hb : ∀ n : ℕ, ((n : ℝ)+1) * b (n+1) = ((n : ℝ)+β)*b n)
    (n : ℕ) :
    ((n : ℝ)+1)*coefConv a b (n+1) =
      ((n : ℝ)+α+β)*coefConv a b n := by
  have h1 :
      (∑ p ∈ Finset.antidiagonal (n+1),
        (p.1 : ℝ)*a p.1*b p.2) =
      ∑ p ∈ Finset.antidiagonal n, ((p.1 : ℝ)+α)*a p.1*b p.2 := by
    rw [Finset.Nat.sum_antidiagonal_succ]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    apply sum_congr rfl
    intro p hp
    push_cast
    rw [ha]
  have h2 :
      (∑ p ∈ Finset.antidiagonal (n+1),
        (p.2 : ℝ)*b p.2*a p.1) =
      ∑ p ∈ Finset.antidiagonal n, ((p.2 : ℝ)+β)*b p.2*a p.1 := by
    rw [Finset.Nat.sum_antidiagonal_succ']
    simp only [Nat.cast_zero, zero_mul, zero_add]
    apply sum_congr rfl
    intro p hp
    push_cast
    rw [hb]
  unfold coefConv
  rw [mul_sum, mul_sum]
  calc
    _ = (∑ p ∈ Finset.antidiagonal (n+1), (p.1 : ℝ)*a p.1*b p.2) +
        (∑ p ∈ Finset.antidiagonal (n+1), (p.2 : ℝ)*b p.2*a p.1) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro p hp
      have h : (p.1 : ℝ)+(p.2 : ℝ) = (n : ℝ)+1 := by
        exact_mod_cast Finset.mem_antidiagonal.mp hp
      rw [← h]
      ring
    _ = _ := by
      rw [h1, h2, ← sum_add_distrib]
      apply sum_congr rfl
      intro p hp
      have h : (p.1 : ℝ)+(p.2 : ℝ) = (n : ℝ) := by
        exact_mod_cast Finset.mem_antidiagonal.mp hp
      rw [← h]
      ring

#print axioms coefConv_recurrence

/-- A coefficient sequence is fixed by its starting coefficient and recurrence. -/
theorem coef_recurrence_unique {a b : ℕ → ℝ} {α : ℝ}
    (h0 : a 0 = b 0)
    (ha : ∀ n : ℕ, ((n : ℝ)+1)*a (n+1) = ((n : ℝ)+α)*a n)
    (hb : ∀ n : ℕ, ((n : ℝ)+1)*b (n+1) = ((n : ℝ)+α)*b n) :
    ∀ n, a n = b n := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    apply mul_left_cancel₀ (show (n : ℝ)+1 ≠ 0 by positivity)
    rw [ha, hb, ih]

lemma centralRatio_recurrence (n : ℕ) :
    ((n : ℝ)+1)*centralRatio (n+1) = ((n : ℝ)+1/2)*centralRatio n := by
  rw [centralRatio_succ]
  have hd : 2*(n:ℝ)+2 ≠ 0 := by positivity
  field_simp
  ring

/-- Central-binomial coefficients convolved r times (without 4^n factor).
The zeroth convolution power is the delta mass at zero. -/
def centralCoeffs : ℕ → ℕ → ℝ
  | 0,n => if n=0 then 1 else 0
  | r+1,n => coefConv centralRatio (centralCoeffs r) n

theorem centralCoeffs_zero (r : ℕ) : centralCoeffs r 0 = 1 := by
  induction r with
  | zero => simp [centralCoeffs]
  | succ r ih => simp [centralCoeffs, coefConv, centralRatio, Nat.centralBinom, ih]

theorem centralCoeffs_recurrence (r n : ℕ) :
    ((n : ℝ)+1)*centralCoeffs r (n+1) = ((n : ℝ)+(r:ℝ)/2)*centralCoeffs r n := by
  induction r generalizing n with
  | zero =>
    cases n <;> simp [centralCoeffs]
  | succ r ih =>
    change ((n:ℝ)+1)*coefConv centralRatio (centralCoeffs r) (n+1) =
      ((n:ℝ)+((r+1:ℕ):ℝ)/2)*coefConv centralRatio (centralCoeffs r) n
    rw [coefConv_recurrence centralRatio (centralCoeffs r) (1/2) ((r:ℝ)/2)
          centralRatio_recurrence ih n]
    push_cast
    ring

lemma choose_coef_recurrence (d n : ℕ) :
    ((n : ℝ)+1)*(Nat.choose (n+1+d) d:ℝ) =
      ((n:ℝ)+(d:ℝ)+1)*(Nat.choose (n+d) d:ℝ) := by
  have h := Nat.choose_mul_succ_eq (n+d) d
  rw [show n+d+1-d=n+1 by omega] at h
  have h' : (n+1)*(n+1+d).choose d=(n+d+1)*(n+d).choose d := by
    simpa [Nat.mul_comm, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h.symm
  exact_mod_cast h'

lemma centralRatio_pos' (n : ℕ) : 0 < centralRatio n := by
  unfold centralRatio
  exact div_pos (by exact_mod_cast Nat.centralBinom_pos n) (by positivity)

/-- 2d+2-fold convolution: integer binomial coefficients. -/
theorem centralCoeffs_integer (d n : ℕ) :
    centralCoeffs (2*d+2) n = (Nat.choose (n+d) d:ℝ) := by
  apply coef_recurrence_unique (α := (d:ℝ)+1)
  · simp [centralCoeffs_zero]
  · intro n
    rw [centralCoeffs_recurrence]
    push_cast
    ring
  · intro n
    rw [choose_coef_recurrence]
    ring

/-- 2d+1-fold convolution: binomial coefficient times a central ratio. -/
theorem centralCoeffs_halfInteger (d n : ℕ) :
    centralCoeffs (2*d+1) n =
      (Nat.choose (n+d) d:ℝ)*centralRatio (n+d)/centralRatio d := by
  apply coef_recurrence_unique (α := (d:ℝ)+1/2)
  · simp [centralCoeffs_zero, (centralRatio_pos' d).ne']
  · intro n
    rw [centralCoeffs_recurrence]
    push_cast
    ring
  · intro n
    have h1 := choose_coef_recurrence d n
    have h2 := centralRatio_recurrence (n+d)
    rw [show n+1+d=n+d+1 by omega]
    push_cast at h2
    calc
      _ = (((n:ℝ)+1)*(Nat.choose (n+1+d) d:ℝ)) *
        centralRatio (n+d+1)/centralRatio d := by
          rw [show n+1+d=n+d+1 by omega]
          ring
      _ = (Nat.choose (n+d) d:ℝ) *
            (((n:ℝ)+(d:ℝ)+1)*centralRatio (n+d+1))/centralRatio d := by
              rw [h1]
              ring
      _ = _ := by
          rw [h2]
          ring

#print axioms coef_recurrence_unique
#print axioms centralRatio_recurrence
#print axioms centralCoeffs_zero
#print axioms centralCoeffs_recurrence
#print axioms choose_coef_recurrence
#print axioms centralRatio_pos'
#print axioms centralCoeffs_integer
#print axioms centralCoeffs_halfInteger


lemma centralRatio_sq_step (n : ℕ) :
    ((n:ℝ)+2)*(centralRatio (n+1))^2 ≤ ((n:ℝ)+1)*(centralRatio n)^2 := by
  let r : ℝ := (2*(n:ℝ)+1)/(2*(n:ℝ)+2)
  have hden : 0 < 2*(n:ℝ)+2 := by positivity
  have hr : ((n:ℝ)+2)*r^2 ≤ (n:ℝ)+1 := by
    dsimp [r]
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos hden)]
    nlinarith [show (0:ℝ) ≤ n by positivity]
  rw [centralRatio_succ]
  calc
    _ = (((n:ℝ)+2)*r^2)*(centralRatio n)^2 := by dsimp [r]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hr (sq_nonneg _)

theorem centralRatio_sq_telescope (d m : ℕ) :
    ((m:ℝ)+(d:ℝ)+1)*(centralRatio (m+d))^2 ≤
      ((d:ℝ)+1)*(centralRatio d)^2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := centralRatio_sq_step (m+d)
    push_cast at h ⊢
    rw [show m+1+d=m+d+1 by omega]
    calc
      _ = ((m:ℝ)+(d:ℝ)+2)*(centralRatio (m+d+1))^2 := by ring
      _ ≤ _ := h.trans ih

lemma choose_mul_factorial_le_pow_of_le (d n : ℕ) (M : ℝ) (hM : (n:ℝ) ≤ M) :
    (n.choose d:ℝ)*(d.factorial:ℝ) ≤ M^d := by
  have h0 : 0 < (d.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos d
  have h : (n.choose d:ℝ) ≤ (n:ℝ)^d/(d.factorial:ℝ) := by
    exact Nat.choose_le_pow_div d n
  exact ((le_div_iff₀ h0).mp h).trans (pow_le_pow_left₀ (by positivity) hM _)

theorem centralCoeffs_integer_sq_bound (d m : ℕ) :
    (centralCoeffs (2*d+2) m)^2*(d.factorial:ℝ)^2 ≤
      ((m:ℝ)+(d:ℝ)+1)^(2*d) := by
  rw [centralCoeffs_integer]
  have h := choose_mul_factorial_le_pow_of_le d (m+d)
      ((m:ℝ)+(d:ℝ)+1) (by push_cast; linarith)
  have hh := pow_le_pow_left₀ (show 0 ≤ ((m+d).choose d:ℝ)*(d.factorial:ℝ) by positivity) h 2
  rw [mul_pow, ← pow_mul] at hh
  simpa [Nat.mul_comm] using hh

theorem centralCoeffs_halfInteger_sq_bound (d m : ℕ) :
    (centralCoeffs (2*d+1) m)^2 * ((m:ℝ)+(d:ℝ)+1) * (d.factorial:ℝ)^2 ≤
      ((d:ℝ)+1)*((m:ℝ)+(d:ℝ)+1)^(2*d) := by
  rw [centralCoeffs_halfInteger]
  let M : ℝ := (m:ℝ)+(d:ℝ)+1
  have h := choose_mul_factorial_le_pow_of_le d (m+d) M (by dsimp [M]; push_cast; linarith)
  have hc := pow_le_pow_left₀
      (show 0 ≤ ((m+d).choose d:ℝ)*(d.factorial:ℝ) by positivity) h 2
  have ht := centralRatio_sq_telescope d m
  have hd : 0 < (centralRatio d)^2 := sq_pos_of_pos (centralRatio_pos' d)
  have hr : M*(centralRatio (m+d))^2/(centralRatio d)^2 ≤ (d:ℝ)+1 := by
    apply (div_le_iff₀ hd).mpr
    exact ht
  calc
    _ = (((m+d).choose d:ℝ)*(d.factorial:ℝ))^2 *
        (M*(centralRatio (m+d))^2/(centralRatio d)^2) := by dsimp [M]; ring
    _ ≤ (M^d)^2*((d:ℝ)+1) := by
      apply mul_le_mul hc hr
      · positivity
      · positivity
    _ = _ := by dsimp [M]; rw [← pow_mul]; rw [Nat.mul_comm]; ring

theorem centralCoeffs_halfInteger_sq_bound_reduced (d m : ℕ) (hd : 1 ≤ d) :
    (centralCoeffs (2*d+1) m)^2 * (d.factorial:ℝ)^2 ≤
      ((d:ℝ)+1)*((m:ℝ)+(d:ℝ)+1)^(2*d-1) := by
  let M : ℝ := (m:ℝ)+(d:ℝ)+1
  have hM : 0 < M := by dsimp [M]; positivity
  have h := centralCoeffs_halfInteger_sq_bound d m
  change (centralCoeffs (2*d+1) m)^2*M*(d.factorial:ℝ)^2 ≤ ((d:ℝ)+1)*M^(2*d) at h
  apply le_of_mul_le_mul_left _ hM
  calc
    M*((centralCoeffs (2*d+1) m)^2*(d.factorial:ℝ)^2) =
      (centralCoeffs (2*d+1) m)^2*M*(d.factorial:ℝ)^2 := by ring
    _ ≤ ((d:ℝ)+1)*M^(2*d) := h
    _ = M*(((d:ℝ)+1)*M^(2*d-1)) := by
      have he : M^(2*d)=M^(2*d-1)*M := by
        rw [← pow_succ]
        congr 1
        omega
      rw [he]
      ring
#print axioms centralRatio_sq_step
#print axioms centralRatio_sq_telescope
#print axioms choose_mul_factorial_le_pow_of_le
#print axioms centralCoeffs_integer_sq_bound
#print axioms centralCoeffs_halfInteger_sq_bound
#print axioms centralCoeffs_halfInteger_sq_bound_reduced


/-- Central coefficient sum with tuple entries padded to cap M. -/
def centralProfilesPadded (r M n : ℕ) : ℝ :=
  ∑ t : Fin r → Fin (M+1), if (∑ i,(t i:ℕ))=n then
    ∏ i, centralRatio (t i:ℕ) else 0

/-- Separate one entry in the padded profile. -/
theorem centralProfilesPadded_succ (r M n : ℕ) :
    centralProfilesPadded (r+1) M n =
      ∑ x : Fin (M+1), if (x:ℕ) ≤ n then
        centralRatio (x:ℕ) * centralProfilesPadded r M (n-(x:ℕ)) else 0 := by
  let i : Fin (r+1) := 0
  let e := Fin.insertNthEquiv (fun _ : Fin (r+1) => Fin (M+1)) i
  let g (t : Fin (r+1) → Fin (M+1)) : ℝ :=
    if (∑ a,(t a:ℕ))=n then ∏ a, centralRatio (t a:ℕ) else 0
  have hg (x : Fin (M+1)) (f : Fin r → Fin (M+1)) :
      g (e (x,f)) =
        if (x:ℕ)+(∑ a,(f a:ℕ))=n then centralRatio (x:ℕ) *
          (∏ a, centralRatio (f a:ℕ)) else 0 := by
    unfold g e
    rw [Fin.sum_univ_succAbove _ i, Fin.prod_univ_succAbove _ i]
    simp only [Fin.insertNthEquiv_apply,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
  change (∑ f, g f) = _
  calc
    _ = ∑ p : Fin (M+1) × (Fin r → Fin (M+1)), g (e p) :=
      (Fintype.sum_equiv e _ _ fun _ => rfl).symm
    _ = ∑ x : Fin (M+1), ∑ f : Fin r → Fin (M+1), g (e (x,f)) := by rw [Fintype.sum_prod_type]
    _ = _ := by
      apply sum_congr rfl
      intro x _
      simp_rw [hg]
      by_cases hx : (x:ℕ) ≤ n
      · rw [if_pos hx]
        unfold centralProfilesPadded
        rw [mul_sum]
        apply sum_congr rfl
        intro f _
        by_cases h : (∑ a,(f a:ℕ))=n-(x:ℕ)
        · have h' : (x:ℕ)+(∑ a,(f a:ℕ))=n := by omega
          rw [if_pos h', if_pos h]
        · have h' : ¬ (x:ℕ)+(∑ a,(f a:ℕ))=n := by omega
          simp [h,h']
      · rw [if_neg hx]
        apply sum_eq_zero
        intro f _
        have h' : ¬ (x:ℕ)+(∑ a,(f a:ℕ))=n := by omega
        simp [h']

theorem centralProfilesPadded_eq_coeffs (r M n : ℕ) (hn : n ≤ M) :
    centralProfilesPadded r M n = centralCoeffs r n := by
  induction r generalizing n with
  | zero =>
    simp [centralProfilesPadded, centralCoeffs, Fintype.sum_unique,eq_comm]
  | succ r ih =>
    rw [centralProfilesPadded_succ, centralCoeffs, coefConv]
    calc
      _ = ∑ x : Fin (M+1), if (x:ℕ)≤n then centralRatio (x:ℕ)*centralCoeffs r (n-(x:ℕ)) else 0 := by
        apply sum_congr rfl
        intro x _
        by_cases hx : (x:ℕ)≤n
        · simp [hx, ih (n-(x:ℕ)) (by omega)]
        · simp [hx]
      _ = ∑ x ∈ range (M+1), if x≤n then centralRatio x*centralCoeffs r (n-x) else 0 := by
        exact Fin.sum_univ_eq_sum_range (fun x : ℕ => if x≤n then centralRatio x*centralCoeffs r (n-x) else 0) (M+1)
      _ = ∑ x ∈ range (n+1), if x≤n then centralRatio x*centralCoeffs r (n-x) else 0 := by
        symm
        apply sum_subset (range_mono (by omega))
        intro x _ hx
        have h : ¬ x≤n := by simpa [mem_range, Nat.lt_succ_iff] using hx
        simp [h]
      _ = ∑ x ∈ range (n+1), centralRatio x*centralCoeffs r (n-x) := by
        apply sum_congr rfl
        intro x hx
        simp [Nat.lt_succ_iff.mp (mem_range.mp hx)]
      _ = _ := (Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => centralRatio x * centralCoeffs r y) n).symm

theorem centralProfiles_eq_coeffs (j M : ℕ) :
    centralProfiles j M = centralCoeffs (j+1) M :=
  centralProfilesPadded_eq_coeffs (j+1) M M le_rfl

#print axioms centralProfilesPadded_succ
#print axioms centralProfilesPadded_eq_coeffs
#print axioms centralProfiles_eq_coeffs


/-- A uniform squared coefficient bound covering both parities of the number
of overlapping indices. No real powers or Gamma functions are used. -/
theorem centralProfiles_sq_bound (j k : ℕ) (hj0 : 1 ≤ j) (hj : j ≤ k) :
    (centralProfiles j (2*(k-j)))^2*((j/2).factorial:ℝ)^2 ≤
      ((j:ℝ)+1)*(2*(k:ℝ)+1)^(j-1) := by
  let d := j/2
  let m := 2*(k-j)
  have hm : (m:ℝ)+(d:ℝ)+1 ≤ 2*(k:ℝ)+1 := by
    have hnat : m+d+1 ≤ 2*k+1 := by dsimp [d,m]; omega
    exact_mod_cast hnat
  have hdj : d ≤ j := by dsimp [d]; omega
  have hdjR : (d:ℝ)+1 ≤ (j:ℝ)+1 := by exact_mod_cast (show d+1≤j+1 by omega)
  rw [centralProfiles_eq_coeffs]
  change (centralCoeffs (j+1) m)^2*(d.factorial:ℝ)^2 ≤ ((j:ℝ)+1)*(2*(k:ℝ)+1)^(j-1)
  by_cases he : j%2=0
  · have hjd : j=2*d := by dsimp [d]; omega
    have hd : 1≤d := by omega
    rw [show j+1=2*d+1 by omega]
    calc
      _ ≤ ((d:ℝ)+1)*((m:ℝ)+(d:ℝ)+1)^(2*d-1) := centralCoeffs_halfInteger_sq_bound_reduced d m hd
      _ ≤ _ := by
        rw [show 2*d-1=j-1 by omega]
        exact mul_le_mul hdjR (pow_le_pow_left₀ (by positivity) hm _) (by positivity) (by positivity)
  · have hjd : j=2*d+1 := by dsimp [d]; omega
    rw [show j+1=2*d+2 by omega]
    calc
      _ ≤ ((m:ℝ)+(d:ℝ)+1)^(2*d) := centralCoeffs_integer_sq_bound d m
      _ ≤ (2*(k:ℝ)+1)^(j-1) := by rw [show 2*d=j-1 by omega]; exact pow_le_pow_left₀ (by positivity) hm _
      _ ≤ _ := by nlinarith only [mul_nonneg (show 0≤(j:ℝ) by positivity) (show 0≤(2*(k:ℝ)+1)^(j-1) by positivity)]

lemma interlaceWeight_nonneg (j N : ℕ) : 0 ≤ interlaceWeight j N := by
  unfold interlaceWeight
  apply sum_nonneg
  intro _ _
  split_ifs <;> positivity

/-- Unified squared upper bound for Pinsky's overlap weight. -/
theorem interlaceWeight_sq_bound (j k : ℕ) (hj0 : 1 ≤ j) (hj : j ≤ k) :
    (interlaceWeight j (k-j))^2 * ((k:ℝ)+1) * ((j/2).factorial:ℝ)^2 ≤
      16*((j:ℝ)+1)^2*(16:ℝ)^(2*(k-j))*(2*(k:ℝ)+1)^(j-1) := by
  let C := centralProfiles j (2*(k-j))
  let D : ℝ := ((j/2).factorial:ℝ)
  let X : ℝ := (4:ℝ)^(2*(k-j))
  have hC := centralProfiles_sq_bound j k hj0 hj
  change C^2*D^2 ≤ ((j:ℝ)+1)*(2*(k:ℝ)+1)^(j-1) at hC
  have h := (interlaceWeight_le_profile j (k-j)).trans (profileWeight_le_centralProfiles j k hj)
  change interlaceWeight j (k-j) ≤ (4*Real.sqrt ((j:ℝ)+1)/Real.sqrt ((k:ℝ)+1))*X*C at h
  have hsq := pow_le_pow_left₀ (interlaceWeight_nonneg j (k-j)) h 2
  have hkpos : 0 < (k:ℝ)+1 := by positivity
  have hX : X^2 = (16:ℝ)^(2*(k-j)) := by
    dsimp [X]
    rw [←pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  change (interlaceWeight j (k-j))^2*((k:ℝ)+1)*D^2 ≤ _
  calc
    _ ≤ ((4*Real.sqrt ((j:ℝ)+1)/Real.sqrt ((k:ℝ)+1))*X*C)^2*((k:ℝ)+1)*D^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq hkpos.le) (sq_nonneg _)
    _ = 16*((j:ℝ)+1)*X^2*(C^2*D^2) := by
      simp only [mul_pow, div_pow, Real.sq_sqrt (show 0≤(j:ℝ)+1 by positivity),
        Real.sq_sqrt hkpos.le]
      field_simp
      ring
    _ ≤ 16*((j:ℝ)+1)*X^2*(((j:ℝ)+1)*(2*(k:ℝ)+1)^(j-1)) :=
      mul_le_mul_of_nonneg_left hC (by positivity)
    _ = _ := by rw [hX]; ring

#print axioms centralProfiles_sq_bound
#print axioms interlaceWeight_nonneg
#print axioms interlaceWeight_sq_bound

end R73
end

