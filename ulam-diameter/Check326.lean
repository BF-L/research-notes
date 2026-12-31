import Join325

namespace P007.Bridge
noncomputable section
variable {n d s : ℕ}

theorem force_all (I : Input n d) (hs : M I = d+s) : Force I s := by
  intro u live ρ hr W ws wc wa mx gt
  obtain ⟨hu,hl,x,hx,hm⟩ := live
  obtain ⟨r,_,cmp⟩ := comparison I u hu s hs hl hx hm
  obtain ⟨maxr,_,_,t3,_⟩ := cmp _ rfl
  have lim := (maxr ρ hr).trans t3
  have oρ : OrderOn u.C (cut u.C ρ) := by
    simpa only [Finset.empty_union] using cut_order (I.perm ρ hr) u.C
  let K := coreK u ρ W
  have wk : W ⊆ K := by
    intro a h
    apply List.mem_toFinset.mpr
    exact List.mem_append.mpr (.inl (Finset.mem_toList.mpr h))
  have sw : W.toList ⊆ cut u.C ρ := by
    intro y hy
    exact (oρ.2 y).mpr (Finset.mem_sdiff.mp (ws (Finset.mem_toList.mp hy))).2
  have alw : R059.eraseSet (cut u.C ρ) W.toList = R059.eraseSet u.pi W.toList := by
    rw [cutList,cutList,wa]
  refine ⟨K,wk,?_,?_,?_⟩
  · have size := R059.boundK oρ.1 alw
    apply le_trans (List.toFinset_card_le _)
    rw [Finset.length_toList,wc] at size
    omega
  · intro y hy
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ _, (oρ.2 y).mp ?_⟩
    rcases (R059.memK oρ.1 sw alw y).mp (List.mem_toFinset.mp hy) with m | m
    · exact sw m
    · exact m.1
  intro γ hg _ E H fit hc
  simp only [R059.fits,enc,Finset.length_toList,Finset.mem_toList,erase_cut,
    List.toFinset_append,Finset.toList_toFinset] at fit
  obtain ⟨_,ec,es,_,hle,_,ha,move⟩ := fit
  obtain ⟨ol,orr⟩ := residualOrder I u hg E
  unfold Four
  by_cases short : H.card < u.h
  · exact .inl short
  by_cases ds : Disjoint E K
  case neg => exact .inr (.inl (Finset.not_disjoint_iff.mp ds))
  by_cases near : ∃ a ∈ u.C ∪ E, absGap (pos a γ) (pos a ρ) ≤ d
  · exact .inr (.inr (.inl near))
  right; right; right
  by_contra bad
  have far : ∀ a ∈ H, ∀ b ∈ K, 17*d < absGap (pos a u.pi) (pos b u.pi) :=
    fun a ah b bk => Nat.lt_of_not_ge (fun le => bad ⟨a,ah,b,bk,le⟩)
  have sep : R059.separated (leftWord u γ E) (rightWord u E) K.toList := by
    unfold rightWord
    rw [← cutList]
    apply R059.fourthIsolation (H := H.toList) (L := u.L d) (d := d) ol.1 u.valid.1
    · rw [cutList,cutList,cutList]; exact ha
    · rw [cutList]
      intro a h
      exact move a ((orr.2 a).mpr ((ol.2 a).mp h))
    · have b := M_le I
      unfold Node.inv Node.m at hu
      unfold Node.L
      rw [Finset.length_toList]
      omega
    · intro a ha b hb
      have f := far a (Finset.mem_toList.mp ha) b (Finset.mem_toList.mp hb)
      unfold absGap pos at f
      omega
  have kc : Disjoint u.C K := by
    apply Finset.disjoint_left.mpr
    intro y cy ky
    rcases (R059.memK oρ.1 sw alw y).mp (List.mem_toFinset.mp ky) with m | m
    · exact (oρ.2 y).mp (sw m) cy
    · exact (oρ.2 y).mp m.1 cy
  obtain ⟨D,dc,al⟩ := optimal γ ρ
  have dl := dc.le.trans (I.diam γ hg ρ hr)
  have sub : u.C ∪ E ⊆ D := forcedLabels (I.perm γ hg) (I.perm ρ hr) al dl
    (fun a h => Nat.lt_of_not_ge (fun le => near ⟨a,h,le⟩))
  have ag : keepK K γ = keepK K u.pi := by
    have eq : keepK K (leftWord u γ E) = keepK K (rightWord u E) :=
      R059.isolated ol.1 orr.1 (fun x => (ol.2 x).trans (orr.2 x).symm) sep (fun _ h => h)
    unfold leftWord rightWord at eq
    rw [← twice,keepAway ds,keepAway kc,keepAway ds] at eq
    exact eq
  have inside : cut D (keepK K (cut u.C ρ)) = cut D (keepK K u.pi) := by
    rw [keepAway kc,← ag,← keepCut,← keepCut,al]
  have lower : W.toList.length ≤ (D.toList.filter K.toList.contains).length := by
    apply R059.forcedT (ρ := cut u.C ρ) (π := u.pi) oρ.1 u.valid.1
      (fun x => (oρ.2 x).trans (u.valid.2 x).symm)
    · intro B eq
      rw [Finset.length_toList,wc]
      exact (dle B.toFinset (by rw [cutBack,cutBack,eq])).trans B.toFinset_card_le
    · intro x hx y hy ne eq
      apply Finset.mem_toList.mpr
      apply List.mem_toFinset.mpr
      have sw : W.toList ⊆ cut u.C ρ := by
        intro z hz
        exact (oρ.2 z).mpr (Finset.mem_sdiff.mp (ws (Finset.mem_toList.mp hz))).2
      exact (R059.memK oρ.1 sw (by rw [cutList,cutList,wa]) x).mpr
        (.inr ⟨hx,y,hy,ne,eq⟩)
    · rw [cutList,cutList]; exact inside
  have ct : (D.toList.filter K.toList.contains).toFinset = D ∩ K := by
    ext x
    simp
  rw [← List.toFinset_card_of_nodup (List.filter_sublist.nodup D.nodup_toList),ct,
      Finset.length_toList,wc] at lower
  have ho := outsideCost (D := D) (K := K) ol orr sep (enlarge wk wa) al
  have ce : Disjoint u.C E := Finset.disjoint_left.mpr
    (fun _ c e => (es _ e).1 c)
  have eq : (D \ (u.C ∪ E)) ∩ K = D ∩ K := by
    ext a
    simp only [Finset.mem_inter,Finset.mem_sdiff,Finset.mem_union]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fun p => p.elim
      (fun c => Finset.disjoint_left.mp kc c h.2)
      (fun e => Finset.disjoint_left.mp ds e h.2)⟩,h.2⟩⟩
  have c1 := Finset.card_sdiff_add_card_eq_card sub
  rw [Finset.card_union_of_disjoint ce] at c1
  have c2 := Finset.card_sdiff_add_card_inter (D \ (u.C ∪ E)) K
  rw [eq] at c2
  omega

theorem frontierClosed (I : Input n d) (hs : M I = d+s) :
    ∃ r : Node n, r.depth = 0 ∧ r.h = 0 ∧ r.inv I ∧
      let vs := leaves (branch I hs (force_all I hs)) (2*s) r
      (∀ u ∈ vs, u.inv I ∧ u.depth = 2*s ∧ u.m = d-s ∧ u.L d ≤ 8*d) ∧
      (∀ x ∈ I.F, ∃ u ∈ vs, Member u d x) ∧
      R059.total (weight d) vs ≤ (500*d^2)^(2*s) :=
  actual_frontier I hs (force_all I hs)
end
end P007.Bridge
#print axioms P007.Bridge.force_all
#print axioms P007.Bridge.frontierClosed

namespace P007.Bridge
variable {n d s : ℕ} (I : Input n d) (hs : M I = d+s) (force : Force I s)

theorem branch_certificate (u : Node n) (inv : u.inv I) (dep : u.depth < 2*s)
    (hit : ∃ x ∈ I.F, P007.fits u d x) :
    (∃ ρ ∈ I.F, ∃ K : Labels n, K.card ≤ 9*d ∧ branch I hs force u = kids d u ρ K) ∧
    (∀ v ∈ branch I hs force u, ParamStep u v) ∧
    (∀ x ∈ I.F, P007.fits u d x → ∃ v ∈ branch I hs force u, P007.fits v d x) ∧
    R059.total (P007.mass d) (branch I hs force u) ≤ 500*d^2 * P007.mass d u := by
  obtain ⟨x₀,h₀,f₀⟩ := hit
  have live : Live I s u := ⟨inv,dep,x₀,h₀,fits_member f₀⟩
  have h := chosen I hs force live
  refine ⟨h.1,fun _ hv => (branch_param I hs force hv).1,?_,branch_budget I hs force u⟩
  intro x hx fx
  obtain ⟨v,hv,m⟩ := h.2.2.2 x hx (fits_member fx)
  exact ⟨v,hv,(fits_iff_member (I.perm x hx)).mpr m⟩

include hs force in
theorem force_to_expand : Expand I s := by
  intro u inv dep hit
  exact ⟨branch I hs force u,(branch_certificate I hs force u inv dep hit).2⟩

include hs force in
theorem count_via_expand :
    I.F.card ≤ (500*d^2)^(2*s) * n^(d-s) :=
  conditionalCount I s hs (force_to_expand I hs force)

include hs force in
theorem count_via_actual_frontier :
    I.F.card ≤ (500*d^2)^(2*s) * n^(d-s) := by
  obtain ⟨r,_,_,_,ok,cov,b⟩ := actual_frontier I hs force
  let vs := leaves (branch I hs force) (2*s) r
  have h : ∀ x ∈ I.F, ∃ v ∈ vs, P007.fits v d x := by
    intro x hx
    obtain ⟨v,hv,m⟩ := cov x hx
    exact ⟨v,hv,(fits_iff_member (I.perm x hx)).mpr m⟩
  exact (sumLeaves I s hs vs (fun v hv => ⟨(ok v hv).1,(ok v hv).2.1⟩)
    I.F (fun _ hx => hx) h).trans (Nat.mul_le_mul_right _ b)
end P007.Bridge
#print axioms P007.Bridge.branch_certificate
#print axioms P007.Bridge.force_to_expand
#print axioms P007.Bridge.count_via_expand
#print axioms P007.Bridge.count_via_actual_frontier


namespace P007
open Classical
variable {n d s : ℕ} (I : Input n d) (hs : M I = d+s) (force : Bridge.Force I s)
include hs force

theorem forceExpand : Expand I s := by
  intro u inv dep live
  obtain ⟨x,hx,fit⟩ := live
  obtain ⟨l,_,b,param,cov⟩ := Bridge.plan_exists I hs force
    (u := u) ⟨inv,dep,x,hx,fits_member fit⟩
  refine ⟨l,fun v hv => (param v hv).1,?_,b⟩
  intro y hy fy
  obtain ⟨v,hv,m⟩ := cov y hy (fits_member fy)
  exact ⟨v,hv,(fits_iff_member (I.perm y hy)).mpr m⟩

theorem forceCount :
    I.F.card ≤ (500*d^2)^(2*s) * n^(d-s) :=
  conditionalCount I s hs (forceExpand I hs force)

theorem actualCount :
    I.F.card ≤ (500*d^2)^(2*s) * n^(d-s) := by
  obtain ⟨r,_,_,_,ok,cov,b⟩ := Bridge.actual_frontier I hs force
  let vs := Bridge.leaves (Bridge.branch I hs force) (2*s) r
  apply Nat.le_trans (sumLeaves I s hs vs
    (fun u hu => ⟨(ok u hu).1,(ok u hu).2.1⟩) I.F (fun _ h => h) ?_)
  · exact Nat.mul_le_mul_right _ b
  · intro x hx
    obtain ⟨u,hu,m⟩ := cov x hx
    exact ⟨u,hu,(fits_iff_member (I.perm x hx)).mpr m⟩
end P007
#check P007.forceCount
#check P007.actualCount
#print axioms P007.forceExpand
#print axioms P007.forceCount
#print axioms P007.actualCount


namespace P007
variable {n d s : ℕ} (I : Input n d) (hs : M I = d+s)
include hs
theorem count326 : I.F.card ≤ (500*d^2)^(2*s) * n^(d-s) :=
  Bridge.count_via_expand I hs (Bridge.force_all I hs)
example : I.F.card ≤ (500*d^2)^(2*s) * n^(d-s) :=
  Bridge.count_via_actual_frontier I hs (Bridge.force_all I hs)
example : I.F.card ≤ (500*d^2)^(2*s) * n^(d-s) :=
  forceCount I hs (Bridge.force_all I hs)
example : I.F.card ≤ (500*d^2)^(2*s) * n^(d-s) :=
  actualCount I hs (Bridge.force_all I hs)
#check count326
#print axioms count326
end P007

