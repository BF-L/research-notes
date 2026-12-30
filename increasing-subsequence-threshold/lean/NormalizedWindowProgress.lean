import NormalizationProgress
import CentralProgress
import Mathlib.Data.Real.Sqrt

noncomputable section
namespace R73

/-- A convenient central-binomial reciprocal square bound. -/
lemma central_inv_sq_le (k : ℕ) (hk : 1 ≤ k) :
    1/(Nat.centralBinom k:ℝ)^2 ≤ 5*(k:ℝ)/(16:ℝ)^k := by
  have h := (centralRatio_sq_bounds k).1
  have hcb : (0:ℝ) < Nat.centralBinom k := by exact_mod_cast Nat.centralBinom_pos k
  have hpow : (0:ℝ) < (4:ℝ)^k := by positivity
  unfold centralRatio at h
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos hpow)] at h
  have h16 : ((4:ℝ)^k)^2 = (16:ℝ)^k := by rw [← pow_mul, mul_comm k, pow_mul]; norm_num
  rw [h16] at h
  apply (div_le_div_iff₀ (sq_pos_of_pos hcb) (by positivity)).2
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  calc
    _ ≤ (4*(k:ℝ)+1)*(Nat.centralBinom k:ℝ)^2 := by simpa using h
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

/-- The normalized coefficient with a denominator depending only on n. -/
lemma normalized_overlap_le_scaled (n k j : ℕ) (hj : j ≤ k) (hk : k ≤ n)
    (hk1 : 1 ≤ k) (hw : 2*k ≤ n+2) (W : ℝ) (hW : 0 ≤ W) :
    ((k.factorial:ℝ)/(n.choose k:ℝ))^2 *
      ((n.choose (2*k-j):ℝ) * W / ((2*k-j).factorial:ℝ)) ≤
    ((k:ℝ)^2/(2*(n:ℝ)))^j * (5*(k:ℝ)) * (W/(16:ℝ)^(k-j)) := by
  have hn : 0 < n := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hcb : (0:ℝ) < Nat.centralBinom k := by exact_mod_cast Nat.centralBinom_pos k
  rw [normalized_overlap_term_eq n k j hj hk]
  have hfac : ((((2*k).descFactorial j:ℝ)/(Nat.centralBinom k:ℝ))^2) ≤
      (((2*(k:ℝ))^j)^2)* (5*(k:ℝ)/(16:ℝ)^k) := by
    rw [div_pow, div_eq_mul_inv, ← one_div]
    apply mul_le_mul _ (central_inv_sq_le k hk1) (by positivity) (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast (Nat.descFactorial_le_pow (2*k) j)
  calc
    _ ≤ (2/(n:ℝ))^j * (((2*(k:ℝ))^j)^2*(5*(k:ℝ)/(16:ℝ)^k)) * W := by
      apply mul_le_mul_of_nonneg_right _ hW
      exact mul_le_mul (desc_overlap_ratio_le_two_div n k j hj hk hn hw) hfac (sq_nonneg _) (by positivity)
    _ = _ := by
      have hp : (16:ℝ)^k = (16:ℝ)^j * (16:ℝ)^(k-j) := by
        rw [← pow_add]; congr 1; omega
      rw [hp, ← pow_mul, mul_comm j 2, pow_mul]
      have hbase : (2/(n:ℝ)) * (2*(k:ℝ))^2 / 16 = (k:ℝ)^2/(2*(n:ℝ)) := by
        field_simp
        ring
      rw [← hbase]
      simp only [div_pow, mul_pow]
      field_simp
      ring

/-- Square-weight estimate of Zhongli's coefficient route, used here as an explicit
    hypothesis, implies the desired normalized overlap summand bound. -/
lemma normalized_overlap_from_sq_bound (n k j : ℕ)
    (hj : j ≤ k) (hj1 : 1 ≤ j) (hk : k ≤ n) (hw : 2*k ≤ n+2)
    (W : ℝ) (hW : 0 ≤ W)
    (hA : W^2 * ((k:ℝ)+1) * ((j/2).factorial:ℝ)^2 ≤
        16*((j:ℝ)+1)^2*(16:ℝ)^(2*(k-j))*(2*(k:ℝ)+1)^(j-1)) :
    ((k.factorial:ℝ)/(n.choose k:ℝ))^2 *
      ((n.choose (2*k-j):ℝ)*W/((2*k-j).factorial:ℝ)) ≤
      10*((j:ℝ)+1) * (((k:ℝ)^2 * Real.sqrt k)/(n:ℝ))^j /
        ((j/2).factorial:ℝ) := by
  have hk1 : 1 ≤ k := hj1.trans hj
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk1
  have hkp : (0:ℝ) < k := by linarith
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  let F : ℝ := ((j/2).factorial:ℝ)
  let V : ℝ := W/(16:ℝ)^(k-j)
  have hVp : 0 ≤ V := by dsimp [V]; positivity
  have hFp : 0 < F := by dsimp [F]; positivity
  have hOp : (0:ℝ) < (16:ℝ)^(2*(k-j)) := by positivity
  have hB : (V*F)^2*((k:ℝ)+1) ≤ 16*((j:ℝ)+1)^2*(2*(k:ℝ)+1)^(j-1) := by
    unfold V
    rw [mul_pow, div_pow, ← pow_mul, mul_comm (k-j) 2]
    apply (le_of_mul_le_mul_right ?_ hOp)
    have hE : ((W^2/(16:ℝ)^(2*(k-j))) * F^2 * ((k:ℝ)+1)) *
        (16:ℝ)^(2*(k-j)) = W^2*((k:ℝ)+1)*F^2 := by field_simp; ring
    rw [hE]
    unfold F
    nlinarith only [hA]
  have hc : (5*(k:ℝ)*V*F)^2 ≤ 100*((j:ℝ)+1)^2*(4*(k:ℝ))^j := by
    have hC : (V*F)^2*((k:ℝ)+1) ≤ 16*((j:ℝ)+1)^2*(4*(k:ℝ))^(j-1) := by
      apply le_trans hB
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    have hMul := mul_le_mul_of_nonneg_right hC (show 0 ≤ 25*(k:ℝ) by positivity)
    have h1 : (5*(k:ℝ)*V*F)^2 ≤ ((V*F)^2*((k:ℝ)+1))*(25*(k:ℝ)) := by
      nlinarith [mul_nonneg (sq_nonneg (V*F)) (show 0 ≤ 25*(k:ℝ) by positivity)]
    have he : (j-1)+1=j := by omega
    have he' : (4*(k:ℝ))^j = (4*(k:ℝ))^(j-1)*(4*(k:ℝ)) := by
      conv_lhs => rw [← he]
      rw [pow_succ]
    calc
      _ ≤ _ := h1.trans hMul
      _ = _ := by rw [he']; ring
  have hS : (5*(k:ℝ)*V*F) ≤ 10*((j:ℝ)+1)*(2*Real.sqrt k)^j := by
    apply le_of_sq_le_sq _ (by positivity)
    have he : (2*Real.sqrt (k:ℝ))^2 = 4*(k:ℝ) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      norm_num
    have hh : ((2*Real.sqrt (k:ℝ))^j)^2 = (4*(k:ℝ))^j := by
      rw [← pow_mul, mul_comm j 2, pow_mul, he]
    have hR : (10*((j:ℝ)+1)*(2*Real.sqrt k)^j)^2 = 100*((j:ℝ)+1)^2*(4*(k:ℝ))^j := by
      rw [mul_pow, hh]
      ring
    rw [hR]
    exact hc
  have hscale : 0 ≤ ((k:ℝ)^2/(2*(n:ℝ)))^j := by positivity
  calc
    _ ≤ ((k:ℝ)^2/(2*(n:ℝ)))^j*(5*(k:ℝ))*V :=
      normalized_overlap_le_scaled n k j hj hk hk1 hw W hW
    _ ≤ _ := by
      apply (le_div_iff₀ hFp).2
      have hT := mul_le_mul_of_nonneg_left hS hscale
      have hprod : (k:ℝ)^2/(2*(n:ℝ))*(2*Real.sqrt k) =
          (k:ℝ)^2*Real.sqrt k/(n:ℝ) := by field_simp; ring
      rw [← mul_assoc, ← mul_assoc] at hT
      -- use matching product powers
      calc
        _ = ((k:ℝ)^2/(2*(n:ℝ)))^j*(5*(k:ℝ)*V*F) := by ring
        _ ≤ ((k:ℝ)^2/(2*(n:ℝ)))^j*(10*((j:ℝ)+1)*(2*Real.sqrt k)^j) :=
          mul_le_mul_of_nonneg_left hS hscale
        _ = 10*((j:ℝ)+1) * (((k:ℝ)^2/(2*(n:ℝ)))^j*(2*Real.sqrt k)^j) := by ring
        _ = _ := by rw [← mul_pow,hprod]

#print axioms central_inv_sq_le
#print axioms normalized_overlap_le_scaled
#print axioms normalized_overlap_from_sq_bound
end R73
end
