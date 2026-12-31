import Fits

namespace P007
variable {n d : ℕ} {C H E : Labels n} {x y : Word n} {u : Node n}

theorem cut_lt_iff (H : Labels n) {a b : Fin n} (ha : a ∉ H) (hb : b ∉ H)
    (x : Word n) : pos a (cut H x) < pos b (cut H x) ↔ pos a x < pos b x := by
  unfold pos cut
  induction x with
  | nil => simp
  | cons c xs ih =>
    by_cases hc : c ∈ H
    · have ca : c ≠ a := fun e => ha (e ▸ hc)
      have cb : c ≠ b := fun e => hb (e ▸ hc)
      simpa [hc,List.idxOf_cons,ca,cb] using ih
    · simp [hc] at ih ⊢
      simp only [List.idxOf_cons,cond_eq_if,beq_iff_eq]
      split <;> split <;> omega

theorem eq_of_same_positions_order (hx : x.Nodup) (hy : y.Nodup)
    (mem : ∀ a, a ∈ x ↔ a ∈ y)
    (ord : ∀ a ∈ x, ∀ b ∈ x, pos a x < pos b x ↔ pos a y < pos b y) : x = y := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => rfl
    | cons b ys => simp at mem; exact False.elim ((mem b).1 rfl)
  | cons a xs ih =>
    cases y with
    | nil => have t := mem a; simp at t
    | cons b ys =>
      have ab : a = b := by
        by_contra h
        have t := ord a (by simp) b ((mem b).mpr (by simp))
        simp [pos,h,Ne.symm h] at t
      subst b
      obtain ⟨ax,nx⟩ := List.nodup_cons.mp hx
      obtain ⟨ay,ny⟩ := List.nodup_cons.mp hy
      congr 1
      apply ih nx ny
      · intro c
        by_cases h : c = a
        · subst c; simp [ax,ay]
        · simpa [h] using mem c
      · intro c hc e he
        have ac : a ≠ c := fun h => ax (h.symm ▸ hc)
        have ae : a ≠ e := fun h => ax (h.symm ▸ he)
        simpa [pos,List.idxOf_cons,ac,ae] using
          ord c (List.mem_cons_of_mem _ hc) e (List.mem_cons_of_mem _ he)

def InversionCover (S H : Labels n) (x y : Word n) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ¬ (pos a x < pos b x ↔ pos a y < pos b y) → a ∈ H ∨ b ∈ H

theorem cut_eq_iff_cover (hx : OrderOn C x) (hy : OrderOn C y) (H : Labels n) :
    cut H x = cut H y ↔ InversionCover (Finset.univ \ C) H x y := by
  constructor
  · intro e a _ b _ bad
    by_cases ha : a ∈ H
    · exact Or.inl ha
    by_cases hb : b ∈ H
    · exact Or.inr hb
    apply False.elim
    apply bad
    rw [← cut_lt_iff H ha hb x,← cut_lt_iff H ha hb y,e]
  · intro cv
    have ax := cut_order hx H
    have ay := cut_order hy H
    apply eq_of_same_positions_order ax.1 ay.1 (fun a => (ax.2 a).trans (ay.2 a).symm)
    intro a ha b hb
    rw [ax.2,Finset.mem_union,not_or] at ha hb
    rw [cut_lt_iff H ha.2 hb.2 x,cut_lt_iff H ha.2 hb.2 y]
    by_contra bad
    exact (cv a (by simp [ha.1]) b (by simp [hb.1]) bad).elim ha.2 hb.2

/-- Cardinal minimum, not merely inclusion-minimal. -/
def MinInvCover (S H : Labels n) (x y : Word n) : Prop :=
  H ⊆ S ∧ InversionCover S H x y ∧
  ∀ T : Labels n, T ⊆ S → InversionCover S T x y → H.card ≤ T.card

theorem minInvCover_iff (hx : OrderOn C x) (hy : OrderOn C y) (H : Labels n) :
    MinInvCover (Finset.univ \ C) H x y ↔
      H ⊆ Finset.univ \ C ∧ H.card = dist x y ∧ cut H x = cut H y := by
  constructor
  · rintro ⟨sub,cv,mn⟩
    have al := (cut_eq_iff_cover hx hy H).mpr cv
    obtain ⟨T,st,et,at'⟩ := activeWitness hx hy
    exact ⟨sub,le_antisymm ((mn T st ((cut_eq_iff_cover hx hy T).mp at')).trans et.le)
      (dle H al),al⟩
  · rintro ⟨sub,eq,al⟩
    exact ⟨sub,(cut_eq_iff_cover hx hy H).mp al,
      fun T _ cv => eq.le.trans (dle T ((cut_eq_iff_cover hx hy T).mpr cv))⟩

theorem witness_iff_minCover (I : Input n d) (hx : x ∈ I.F) :
    Witness u d x E H ↔
      E ⊆ Finset.univ \ u.C ∧ E.card = u.e ∧
      MinInvCover (Finset.univ \ (u.C ∪ E)) H (leftWord u x E) (rightWord u E) ∧
      H.card ≤ u.h ∧ ∀ a ∈ rightWord u E,
        absGap (pos a (leftWord u x E)) (pos a (rightWord u E)) ≤ u.L d := by
  obtain ⟨l,r⟩ := residualOrder I u hx E
  rw [minInvCover_iff l r H]
  constructor
  · intro w
    exact ⟨w.outside,w.size,⟨w.active,w.eqDist,w.align⟩,w.budget,w.window⟩
  · rintro ⟨out,sz,⟨act,eq,al⟩,bd,win⟩
    exact ⟨out,sz,act,eq,al,bd,win⟩

theorem parentResidual (I : Input n d) (hx : x ∈ I.F) (hm : Member u d x) :
    ∃ E H, Witness u d x E H ∧
      MinInvCover (Finset.univ \ (u.C ∪ E)) H (leftWord u x E) (rightWord u E) := by
  obtain ⟨E,H,w⟩ := (fits_iff_member (I.perm x hx)).mpr hm
  exact ⟨E,H,w,((witness_iff_minCover I hx).mp w).2.2.1⟩

end P007
#print axioms P007.cut_eq_iff_cover
#print axioms P007.minInvCover_iff
#print axioms P007.witness_iff_minCover
#print axioms P007.parentResidual

namespace P007
variable {n : ℕ} {C : Labels n} {x y : Word n}

/-- Section 4. Removing symbols incident to no reversed pair preserves distance. -/
theorem dist_cut_isolated (hx : OrderOn C x) (hy : OrderOn C y) (K : Labels n)
    (iso : ∀ a ∈ Finset.univ \ C, ∀ b ∈ Finset.univ \ C,
      ¬ (pos a x < pos b x ↔ pos a y < pos b y) → a ∉ K ∧ b ∉ K) :
    dist (cut K x) (cut K y) = dist x y := by
  apply le_antisymm
  · obtain ⟨T,eq,al⟩ := optimal x y
    have al' := congrArg (cut K) al
    rw [twice,twice,Finset.union_comm] at al'
    rw [← eq]
    apply dle
    rw [twice,twice]
    exact al'
  · obtain ⟨T,eq,al⟩ := optimal (cut K x) (cut K y)
    rw [twice,twice] at al
    have cv := (cut_eq_iff_cover hx hy _).mp al
    rw [← eq]
    apply dle
    apply (cut_eq_iff_cover hx hy T).mpr
    intro a ha b hb bad
    obtain ⟨na,nb⟩ := iso a ha b hb bad
    simpa only [Finset.mem_union,na,nb,false_or] using cv a ha b hb bad
end P007
#print axioms P007.dist_cut_isolated
