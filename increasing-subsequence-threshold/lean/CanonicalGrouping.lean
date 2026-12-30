import CoreUnique
import SupportGroupingProgress
import InterlaceWeightProgress
open Finset R73Sort
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
namespace R73Nibelungen
variable {n : ℕ}

theorem sum_gap_card (S T : Finset (Fin n)) (j : ℕ) (hj : (S∩T).card=j) :
    ∑ i : Fin (j+1), (gapMembers S T i.val).card = (S\T).card := by
  let g (x : Fin n) : Fin (j+1) := ⟨((S∩T).filter fun y => y<x).card,
    Nat.lt_succ_of_le (hj ▸ card_filter_le (S∩T) (fun y => y<x))⟩
  have h (i : Fin (j+1)) : (gapMembers S T i.val) = (S\T).filter (fun x => g x=i) := by
    ext x
    simp [gapMembers,g,Fin.ext_iff]
  simp only [h,card_eq_sum_ones]
  exact sum_fiberwise (S\T) g (fun _ => (1:ℕ))

def profile {d : ℕ} (j N : ℕ) (p : Finset (Fin d) × Finset (Fin d)) :
    (Fin (j+1) → Fin (N+1)) × (Fin (j+1) → Fin (N+1)) :=
  (fun i => ⟨min N (gapMembers p.1 p.2 i.val).card, Nat.lt_succ_of_le (min_le_left ..)⟩,
   fun i => ⟨min N (gapMembers p.2 p.1 i.val).card, Nat.lt_succ_of_le (min_le_left ..)⟩)

theorem profile_correct {k j : ℕ} (hj : j≤k) {p : Finset (Fin (2*k-j)) × Finset (Fin (2*k-j))}
    (hp : p ∈ R73.canonicalPairs (2*k-j) k) :
    (p.1∩p.2).card=j ∧
    (∀ i : Fin (j+1), (gapMembers p.1 p.2 i.val).card=(profile j (k-j) p).1 i ∧
      (gapMembers p.2 p.1 i.val).card=(profile j (k-j) p).2 i) := by
  obtain ⟨hs,ht,hu⟩ := R73.mem_supportPairs.mp hp
  have hsu := card_union_add_card_inter p.1 p.2
  rw [hu,card_univ,Fintype.card_fin,hs,ht] at hsu
  have hi : (p.1∩p.2).card=j := by omega
  have hl : (p.1\p.2).card=k-j := by
    have h : p.1\p.2 = p.1\(p.1∩p.2) := by ext x; simp
    rw [h,card_sdiff inter_subset_left,hi,hs]
  have hr : (p.2\p.1).card=k-j := by
    have h : p.2\p.1 = p.2\(p.1∩p.2) := by ext x; simp
    rw [h,card_sdiff inter_subset_right,hi,ht]
  refine ⟨hi,fun i => ⟨?_,?_⟩⟩
  · change _ = min (k-j) _
    rw [min_eq_right (hl ▸ card_filter_le (p.1\p.2) _)]
  · change _ = min (k-j) _
    rw [min_eq_right (hr ▸ card_filter_le (p.2\p.1) _)]

theorem standardPairCount_le_signature {d j : ℕ} {S T : Finset (Fin d)}
    (hu : S∪T=univ) (hi : (S∩T).card=j)
    (l m : Fin (j+1) → ℕ)
    (hp : ∀ i : Fin (j+1), (gapMembers S T i.val).card=l i ∧ (gapMembers T S i.val).card=m i) :
    R73.standardPairCount S T ≤ ∏ i, Nat.choose (l i+m i) (l i) := by
  let A := (univ : Finset (Ω d)).filter fun r => Inc S r ∧ Inc T r
  let f (r : A) : SignatureFiber (univ : Finset (Fin d)) j l m := by
    have hr := (mem_filter.mp r.property).2
    refine ⟨(S.image r.val,T.image r.val),?_,?_,?_⟩
    · rw [← image_union,hu]
      ext x; simp only [mem_image,mem_univ,true_and,true_iff]
      exact ⟨fun _ => trivial,fun _ => ⟨r.val.symm x,r.val.apply_symm_apply x⟩⟩
    · rw [chain_image_inter,card_image_of_injective _ r.val.injective,hi]
    · intro i
      exact ⟨(gap_sizes_preserved hr.1 hr.2 i.val).1.trans (hp i).1,
        (gap_sizes_preserved hr.1 hr.2 i.val).2.trans (hp i).2⟩
  have hf : Function.Injective f := by
    intro r q h
    apply Subtype.ext
    apply two_chain_images_injective (S := S) (T := T)
    · rw [hu,mem_perms_of_finset_iff]; simp
    · rw [hu,mem_perms_of_finset_iff]; simp
    · exact (mem_filter.mp r.property).2.1
    · exact (mem_filter.mp r.property).2.2
    · exact (mem_filter.mp q.property).2.1
    · exact (mem_filter.mp q.property).2.2
    · exact congrArg (fun x : SignatureFiber (univ : Finset (Fin d)) j l m => x.val.1) h
    · exact congrArg (fun x : SignatureFiber (univ : Finset (Fin d)) j l m => x.val.2) h
  have h := (Fintype.card_le_of_injective f hf).trans (signature_fiber_card_le (univ : Finset (Fin d)) j l m)
  rw [Fintype.card_coe] at h
  exact h

theorem canonicalChainSum_le_interlaceWeight (k j : ℕ) (_hj1 : 1≤j) (hj : j≤k) :
    R73.canonicalChainSum (2*k-j) k ≤ R73.interlaceWeight j (k-j) := by
  let d := 2*k-j
  let N := k-j
  let P := R73.canonicalPairs d k
  let Prof := (Fin (j+1) → Fin (N+1)) × (Fin (j+1) → Fin (N+1))
  let g (p : Finset (Fin d) × Finset (Fin d)) : Prof := profile j N p
  let b (q : Prof) : ℕ := ∏ i, Nat.choose ((q.1 i:ℕ)+(q.2 i:ℕ)) (q.1 i:ℕ)
  let a (p : Finset (Fin d) × Finset (Fin d)) : ℝ := R73.standardPairCount p.1 p.2
  have hc (q : Prof) (p : Finset (Fin d) × Finset (Fin d)) (hp : p ∈ P.filter (fun x => g x=q)) :
      p.1∪p.2=univ ∧ (p.1∩p.2).card=j ∧
      ∀ i : Fin (j+1), (gapMembers p.1 p.2 i.val).card=(q.1 i:ℕ) ∧
        (gapMembers p.2 p.1 i.val).card=(q.2 i:ℕ) := by
    obtain ⟨hP,hq⟩ := mem_filter.mp hp
    have h := profile_correct hj hP
    exact ⟨(R73.mem_supportPairs.mp hP).2.2,h.1,by simpa only [← hq] using h.2⟩
  have hcard (q : Prof) : (P.filter fun x => g x=q).card ≤ b q := by
    let f (p : ↥(P.filter fun x => g x=q)) : SignatureFiber (univ : Finset (Fin d)) j
        (fun i => (q.1 i:ℕ)) (fun i => (q.2 i:ℕ)) :=
      ⟨p.val,hc q p.val p.property⟩
    have hf : Function.Injective f := by
      intro p p' h
      exact Subtype.ext (congrArg (fun x : SignatureFiber (univ : Finset (Fin d)) j (fun i => (q.1 i:ℕ)) (fun i => (q.2 i:ℕ)) => x.val) h)
    have h := (Fintype.card_le_of_injective f hf).trans
      (signature_fiber_card_le (univ : Finset (Fin d)) j (fun i => (q.1 i:ℕ)) (fun i => (q.2 i:ℕ)))
    rwa [Fintype.card_coe] at h
  have hvalid (q : Prof) (p : Finset (Fin d) × Finset (Fin d)) (hp : p ∈ P.filter fun x => g x=q) :
      (∑ i,(q.1 i:ℕ))=N ∧ (∑ i,(q.2 i:ℕ))=N := by
    obtain ⟨hP,_⟩ := mem_filter.mp hp
    obtain ⟨hs,ht,hu⟩ := R73.mem_supportPairs.mp hP
    have h := hc q p hp
    constructor
    · calc
        _ = ∑ i : Fin (j+1), (gapMembers p.1 p.2 i.val).card := sum_congr rfl fun i _ => (h.2.2 i).1.symm
        _ = (p.1\p.2).card := sum_gap_card p.1 p.2 j h.2.1
        _ = N := by
          have he : p.1\p.2 = p.1\(p.1∩p.2) := by ext x; simp
          rw [he,card_sdiff inter_subset_left,h.2.1,hs]
    · calc
        _ = ∑ i : Fin (j+1), (gapMembers p.2 p.1 i.val).card := sum_congr rfl fun i _ => (h.2.2 i).2.symm
        _ = (p.2\p.1).card := sum_gap_card p.2 p.1 j (by rw [inter_comm,h.2.1])
        _ = N := by
          have he : p.2\p.1 = p.2\(p.1∩p.2) := by ext x; simp
          rw [he,card_sdiff inter_subset_right,h.2.1,ht]
  change (∑ p ∈ P, a p) ≤ _
  rw [← sum_fiberwise P g a]
  unfold R73.interlaceWeight
  apply sum_le_sum
  intro q _
  by_cases hq : (∑ i,(q.1 i:ℕ))=N ∧ (∑ i,(q.2 i:ℕ))=N
  · rw [if_pos hq]
    calc
      _ ≤ ∑ _p ∈ P.filter (fun x => g x=q), (b q:ℝ) := by
        apply sum_le_sum
        intro p hp
        have h := hc q p hp
        change (R73.standardPairCount p.1 p.2:ℝ) ≤ (b q:ℝ)
        exact_mod_cast standardPairCount_le_signature h.1 h.2.1
          (fun i => (q.1 i:ℕ)) (fun i => (q.2 i:ℕ)) h.2.2
      _ = ((P.filter fun x => g x=q).card:ℝ)*(b q:ℝ) := by simp
      _ ≤ (b q:ℝ)*(b q:ℝ) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard q) (by positivity)
      _ = _ := by simp only [b,Nat.cast_prod,pow_two,prod_mul_distrib]
  · rw [if_neg hq]
    have he : P.filter (fun x => g x=q) = ∅ := by
      ext p
      simp only [Finset.not_mem_empty,iff_false]
      intro hp
      exact hq (hvalid q p hp)
    simp [he]

#print axioms canonicalChainSum_le_interlaceWeight
#print axioms standardPairCount_le_signature
#print axioms sum_gap_card
#print axioms profile_correct
end R73Nibelungen
