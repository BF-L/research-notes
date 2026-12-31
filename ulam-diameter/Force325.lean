import Base325
namespace R059
variable {α : Type} [DecidableEq α]

-- Dynamic programming in reverse order: all earlier common predecessors.
noncomputable def best (π : List α) (x : α) (f : α → Nat) : List α → Nat
  | [] => 0
  | y :: ys => by
    classical
    exact max (if [y,x].Sublist π then f y else 0) (best π x f ys)

theorem best_le {π : List α} {x y : α} (f : α → Nat) {l : List α}
    (hy : y ∈ l) (h : [y,x].Sublist π) : f y ≤ best π x f l := by
  classical
  induction l with
  | nil => simp at hy
  | cons a l ih =>
    rw [best]
    rcases List.mem_cons.mp hy with rfl | hm
    · simp [h]
    · exact Nat.le_trans (ih hm) (Nat.le_max_right _ _)

noncomputable def levels (π : List α) : List α → α → Nat
  | [] => fun _ => 0
  | x :: xs => fun y =>
    if y = x then best π x (levels π xs) xs + 1 else levels π xs y

theorem ordered (π l : List α) (nd : l.Nodup) :
    l.Pairwise (fun x y => [y,x].Sublist π → levels π l y < levels π l x) := by
  induction l with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨nx,ns⟩ := List.nodup_cons.mp nd
    have ne (y : α) (hy : y ∈ xs) : y ≠ x := by intro h; subst y; contradiction
    apply List.pairwise_cons.mpr
    constructor
    · intro y hy h
      simp only [levels,if_pos rfl,if_neg (ne y hy)]
      exact Nat.lt_succ_of_le (best_le _ hy h)
    · apply List.Pairwise.imp_of_mem _ (ih ns)
      intro y z hy hz h
      simpa only [levels,if_neg (ne y hy),if_neg (ne z hz)] using h

noncomputable def lev (ρ π : List α) := levels π ρ.reverse

theorem aligned {ρ π W : List α} (nd : ρ.Nodup)
    (al : eraseSet ρ W = eraseSet π W) :
    (eraseSet ρ W).Pairwise (fun a b => lev ρ π a < lev ρ π b) := by
  have nr : ρ.reverse.Nodup :=
    List.pairwise_reverse.mpr (List.Pairwise.imp (fun h => Ne.symm h) nd)
  have h := List.pairwise_reverse.mp (ordered π ρ.reverse nr)
  have sub : (eraseSet ρ W).Sublist ρ := List.filter_sublist
  have sp : (eraseSet ρ W).Sublist π := by rw [al]; exact List.filter_sublist
  apply List.pairwise_iff_forall_sublist.mpr
  intro a b hab
  exact List.pairwise_iff_forall_sublist.mp h (hab.trans sub) (hab.trans sp)

theorem injectLength {xs ys : List α} (nd : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x l ih =>
    obtain ⟨nx,nl⟩ := List.nodup_cons.mp nd
    have hx : x ∈ ys := sub List.mem_cons_self
    have h : l ⊆ ys.erase x := by
      intro y hy
      have ne : y ≠ x := by intro e; subst y; contradiction
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem x hy))
    have t := ih nl h
    rw [List.length_erase_of_mem hx] at t
    have := List.length_pos_of_mem hx
    simp only [List.length_cons]
    omega

noncomputable def extraK (ρ π W : List α) :=
  (eraseSet ρ W).filter (fun x => (W.map (lev ρ π)).contains (lev ρ π x))

noncomputable def makeK (ρ π W : List α) := W ++ extraK ρ π W

theorem sameLevel {ρ π W : List α} (nd : ρ.Nodup)
    (al : eraseSet ρ W = eraseSet π W) {x y : α}
    (hx : x ∈ eraseSet ρ W) (hy : y ∈ eraseSet ρ W)
    (e : lev ρ π x = lev ρ π y) : x = y := by
  have h := aligned nd al
  generalize eraseSet ρ W = l at hx hy h
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    obtain ⟨f,g⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp hx with rfl|u <;> rcases List.mem_cons.mp hy with rfl|v
    · rfl
    · have := f y v; omega
    · have := f x u; omega
    · exact ih u v g

theorem memK {ρ π W : List α} (nd : ρ.Nodup) (sw : W ⊆ ρ)
    (al : eraseSet ρ W = eraseSet π W) (x : α) :
    x ∈ makeK ρ π W ↔ x ∈ W ∨
      (x ∈ ρ ∧ ∃ y ∈ ρ, y ≠ x ∧ lev ρ π y = lev ρ π x) := by
  simp only [makeK,extraK,eraseSet,List.mem_append,List.mem_filter,
    List.contains_iff,List.mem_map,Bool.not_eq_true',Bool.eq_false_iff,List.contains_iff]
  constructor
  · rintro (h | ⟨⟨hx,nx⟩,y,hy,e⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hx,y,sw hy,by intro he; subst y; exact nx (List.contains_iff.mpr hy),e⟩
  · rintro (h | ⟨hx,y,hy,ne,e⟩)
    · exact Or.inl h
    by_cases nx : x ∈ W
    · exact Or.inl nx
    right
    refine ⟨⟨hx,fun t => nx (List.contains_iff.mp t)⟩,y,?_,e⟩
    by_cases ny : y ∈ W
    · exact ny
    · exact False.elim (ne (sameLevel nd al (by simp [eraseSet,hy,ny])
        (by simp [eraseSet,hx,nx]) e))

theorem boundK {ρ π W : List α} (nd : ρ.Nodup)
    (al : eraseSet ρ W = eraseSet π W) :
    (makeK ρ π W).length ≤ 2*W.length := by
  have h : ((extraK ρ π W).map (lev ρ π)).Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun h => Nat.ne_of_lt h)
      ((aligned nd al).filter _)
  have sub : (extraK ρ π W).map (lev ρ π) ⊆ W.map (lev ρ π) := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact List.contains_iff.mp (List.mem_filter.mp ha).2
  have t := injectLength h sub
  simp only [List.length_map] at t
  rw [makeK,List.length_append]
  omega

theorem nodupK {ρ π W : List α} (nd : ρ.Nodup) (nw : W.Nodup) :
    (makeK ρ π W).Nodup := by
  have aux (a b : List α) (ha : a.Nodup) (hb : b.Nodup)
      (dis : ∀ x ∈ b, x ∉ a) : (a ++ b).Nodup := by
    induction a with
    | nil => exact hb
    | cons x l ih =>
      obtain ⟨nx,nl⟩ := List.nodup_cons.mp ha
      rw [List.cons_append,List.nodup_cons]
      exact ⟨fun hm => (List.mem_append.mp hm).elim nx
        (fun h => dis x h List.mem_cons_self),
        ih nl (fun y hy h => dis y hy (List.mem_cons_of_mem x h))⟩
  apply aux _ _ nw (List.filter_sublist.nodup (List.filter_sublist.nodup nd))
  intro x hx
  exact (show x ∈ ρ ∧ x ∉ W from by
    simpa [eraseSet] using (List.mem_filter.mp hx).1).2

theorem twice (l a b : List α) :
    eraseSet (eraseSet l a) b = eraseSet l (a ++ b) := by
  unfold eraseSet
  rw [List.filter_filter]
  apply List.filter_congr
  intro x _
  apply Bool.eq_iff_iff.mpr
  simp [and_comm]

theorem commute (l a b : List α) :
    eraseSet (eraseSet l a) b = eraseSet (eraseSet l b) a := by
  simp [eraseSet,List.filter_filter,Bool.and_comm]

-- ρ and γ below have already lost C.
theorem sizeFromWitness {ρ γ π W E H D : List α} {d : Nat}
    (nd : ρ.Nodup) (al : eraseSet ρ W = eraseSet π W)
    (minW : ∀ L, eraseSet ρ L = eraseSet π L → W.length ≤ L.length)
    (diam : eraseSet ρ D = eraseSet γ D) (hd : D.length ≤ d)
    (fit : eraseSet (eraseSet γ E) H = eraseSet (eraseSet π E) H)
    (par : 2*E.length+H.length ≤ 2*d) :
    (makeK ρ π W).length ≤ 6*d := by
  have a : eraseSet ρ (D ++ (E ++ H)) = eraseSet π (D ++ (E ++ H)) := by
    rw [← twice ρ D,← twice π D,diam,commute γ,commute π,← twice γ E,← twice π E,fit]
  have b := minW _ a
  simp only [List.length_append] at b
  have := boundK nd al
  omega

theorem chooseW (ρ π : List α) (nd : ρ.Nodup) (same : π ⊆ ρ) :
    ∃ W : List α, W.Nodup ∧ W ⊆ ρ ∧ eraseSet ρ W = eraseSet π W ∧
    ∀ L, eraseSet ρ L = eraseSet π L → W.length ≤ L.length := by
  have clean (l : List α) (sub : l ⊆ ρ) (D : List α) :
      eraseSet l (ρ.filter D.contains) = eraseSet l D := by
    unfold eraseSet
    apply List.filter_congr
    intro x hx
    apply Bool.eq_iff_iff.mpr
    simp [sub hx]
  have ex (n : Nat) (D : List α) (al : eraseSet ρ D = eraseSet π D)
      (le : D.length ≤ n) :
      ∃ W : List α, eraseSet ρ W = eraseSet π W ∧
      ∀ L, eraseSet ρ L = eraseSet π L → W.length ≤ L.length := by
    induction n generalizing D with
    | zero => exact ⟨D,al,fun L _ => by omega⟩
    | succ n ih =>
      by_cases h : ∃ L : List α, eraseSet ρ L = eraseSet π L ∧ L.length ≤ n
      · obtain ⟨L,hL,hl⟩ := h
        exact ih L hL hl
      · exact ⟨D,al,fun L hL => by
          have t : ¬ L.length ≤ n := fun u => h ⟨L,hL,u⟩
          omega⟩
  have empty (l : List α) (sub : l ⊆ ρ) : eraseSet l ρ = [] := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      have h : x ∈ ρ := sub List.mem_cons_self
      have u := ih (fun y hy => sub (List.mem_cons_of_mem x hy))
      simpa [eraseSet,h] using u
  obtain ⟨D,al,mn⟩ := ex ρ.length ρ ((empty ρ (fun _ h => h)).trans
    (empty π same).symm) (Nat.le_refl _)
  have nw : (ρ.filter D.contains).Nodup := List.filter_sublist.nodup nd
  refine ⟨_,nw,List.filter_sublist.subset,?_,?_⟩
  · rw [clean ρ (fun _ h => h),clean π same,al]
  · intro L hL
    exact Nat.le_trans (injectLength nw (fun _ h => List.contains_iff.mp
      (List.mem_filter.mp h).2)) (mn L hL)

theorem actualB {v : ANode α} {ρ γ E H D : List α} {d : Nat}
    (nd : ρ.Nodup) (same : v.center ⊆ eraseSet ρ v.free)
    (diam : eraseSet ρ D = eraseSet γ D) (hd : D.length ≤ d)
    (fit : fits v γ E H) (par : 2*v.extra + v.height ≤ 2*d) :
    ∃ W : List α, W.Nodup ∧ W ⊆ eraseSet ρ v.free ∧
    eraseSet (eraseSet ρ v.free) W = eraseSet v.center W ∧
    (∀ L, eraseSet (eraseSet ρ v.free) L = eraseSet v.center L → W.length ≤ L.length) ∧
    let K := makeK (eraseSet ρ v.free) v.center W
    K.Nodup ∧ K.length ≤ 6*d ∧ K.length ≤ 9*d ∧
    ∀ family : List α → Prop,
    (∀ x ∈ E, x ∈ K → family γ → bChild v x ∈ retainedB family v K ∧
      fits (bChild v x) γ (E.erase x) H) ∧
    total (fun y : ANode α => (17*d)^y.height) (retainedB family v K)
      ≤ 9*d * (17*d)^v.height := by
  have nr : (eraseSet ρ v.free).Nodup := List.filter_sublist.nodup nd
  obtain ⟨W,nw,sw,al,mn⟩ := chooseW _ _ nr same
  refine ⟨W,nw,sw,al,mn,?_⟩
  have keep := fit
  rcases fit with ⟨_,len,_,_,lh,_,eq,_⟩
  have da : eraseSet (eraseSet ρ v.free) D = eraseSet (eraseSet γ v.free) D := by
    rw [commute ρ,commute γ,diam]
  rw [← twice γ v.free E] at eq
  have k := sizeFromWitness nr al mn da hd eq (by omega)
  have k9 : (makeK (eraseSet ρ v.free) v.center W).length ≤ 9*d := by omega
  exact ⟨nodupK nr nw,k,k9,fun fam => ⟨fun _ hx hk hf => retained_cover hf keep hx hk,
    retained_budget fam d v _ k9⟩⟩

#print axioms memK
#print axioms chooseW
#print axioms boundK
#print axioms actualB
end R059
namespace R059
variable {α : Type} [DecidableEq α]

def separated (l r K : List α) : Prop :=
  ∀ x y, [x,y].Sublist l → [y,x].Sublist r → x ∉ K ∧ y ∉ K

omit [DecidableEq α] in
theorem noLoop {l : List α} (nd : l.Nodup) {x y : α}
    (u : [x,y].Sublist l) (v : [y,x].Sublist l) : False := by
  induction l with
  | nil => simp at u
  | cons a l ih =>
    obtain ⟨na,nl⟩ := List.nodup_cons.mp nd
    simp only [List.sublist_cons_iff,List.cons.injEq] at u v
    rcases u with hu | ⟨s,⟨rfl,rfl⟩,hs⟩
    · rcases v with hv | ⟨s,⟨rfl,rfl⟩,hs⟩
      · exact ih nl hu hv
      · exact na (hu.subset (by simp))
    · rcases v with hv | ⟨s,⟨e,rfl⟩,ht⟩
      · exact na (hv.subset (by simp))
      · exact na (List.singleton_sublist.mp ht)

theorem agree {l r : List α} (nl : l.Nodup) (nr : r.Nodup)
    (same : ∀ x, x ∈ l ↔ x ∈ r)
    (ok : ∀ x y, [x,y].Sublist l → [y,x].Sublist r → False) : l = r := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => rfl
    | cons b r => have := same b; simp at this
  | cons a l ih =>
    cases r with
    | nil => have := same a; simp at this
    | cons b r =>
      have e : a = b := by
        by_cases h : a = b
        · exact h
        have hb : b ∈ l := (List.mem_cons.mp ((same b).mpr List.mem_cons_self)).resolve_left (Ne.symm h)
        have ha : a ∈ r := (List.mem_cons.mp ((same a).mp List.mem_cons_self)).resolve_left h
        exact False.elim (ok a b ((List.singleton_sublist.mpr hb).cons₂ a)
          ((List.singleton_sublist.mpr ha).cons₂ b))
      subst b
      obtain ⟨na,nl⟩ := List.nodup_cons.mp nl
      obtain ⟨nb,nr⟩ := List.nodup_cons.mp nr
      apply congrArg (List.cons a)
      apply ih nl nr
      · intro x
        by_cases h : x = a
        · subst x; simp [na,nb]
        · simpa [h] using same x
      · exact fun x y u v => ok x y (u.cons a) (v.cons a)

theorem liftOff {l r K : List α} (nl : l.Nodup) (nr : r.Nodup)
    (same : ∀ x, x ∈ l ↔ x ∈ r) (sep : separated l r K) (D : List α)
    (al : eraseSet (eraseSet l K) D = eraseSet (eraseSet r K) D) :
    eraseSet l (eraseSet D K) = eraseSet r (eraseSet D K) := by
  apply agree (List.filter_sublist.nodup nl) (List.filter_sublist.nodup nr)
  · intro x; simp [eraseSet,same x]
  intro x y u v
  obtain ⟨hx,hy⟩ := sep x y (u.trans List.filter_sublist) (v.trans List.filter_sublist)
  have move (a : List α) :
      eraseSet (eraseSet a (eraseSet D K)) K = eraseSet (eraseSet a K) D := by
    simp only [eraseSet,List.filter_filter]
    apply List.filter_congr
    intro z _
    apply Bool.eq_iff_iff.mpr
    by_cases h : z ∈ K <;> simp [h]
  have eq := (move l).trans (al.trans (move r).symm)
  have u' := u.filter (fun x => !K.contains x)
  have v' := v.filter (fun x => !K.contains x)
  have h1 : [x,y].Sublist (eraseSet (eraseSet l (eraseSet D K)) K) := by
    simpa [eraseSet,hx,hy] using u'
  have h2 : [y,x].Sublist (eraseSet (eraseSet r (eraseSet D K)) K) := by
    simpa [eraseSet,hx,hy] using v'
  rw [eq] at h1
  exact noLoop (List.filter_sublist.nodup (List.filter_sublist.nodup nr)) h1 h2


theorem offK {ρ π W : List α} (al : eraseSet ρ W = eraseSet π W) :
    eraseSet ρ (makeK ρ π W) = eraseSet π (makeK ρ π W) := by
  unfold makeK
  rw [← twice ρ W, ← twice π W, al]

theorem isolated {l r V K : List α} (nl : l.Nodup) (nr : r.Nodup)
    (same : ∀ x, x ∈ l ↔ x ∈ r) (sep : separated l r K) (sub : V ⊆ K) :
    l.filter V.contains = r.filter V.contains := by
  apply agree (List.filter_sublist.nodup nl) (List.filter_sublist.nodup nr)
  · intro x; simp [same x]
  intro x y u v
  have hx := (List.mem_filter.mp (u.subset List.mem_cons_self)).2
  exact (sep x y (u.trans List.filter_sublist) (v.trans List.filter_sublist)).1
    (sub (List.contains_iff.mp hx))

theorem distanceOff {l r K H : List α} (nl : l.Nodup) (nr : r.Nodup)
    (same : ∀ x, x ∈ l ↔ x ∈ r) (sep : separated l r K)
    (al : eraseSet l H = eraseSet r H)
    (mn : ∀ D, eraseSet l D = eraseSet r D → H.length ≤ D.length) :
    eraseSet (eraseSet l K) H = eraseSet (eraseSet r K) H ∧
    ∀ D, eraseSet (eraseSet l K) D = eraseSet (eraseSet r K) D →
      H.length + (D.filter K.contains).length ≤ D.length := by
  constructor
  · rw [commute l, commute r, al]
  intro D eq
  have h := mn _ (liftOff nl nr same sep D eq)
  have part : (eraseSet D K).length + (D.filter K.contains).length = D.length := by
    clear h eq
    induction D with
    | nil => rfl
    | cons x xs ih =>
      cases e : K.contains x <;> simp only [eraseSet,List.filter_cons,e,Bool.not_true,Bool.not_false,if_true,Bool.false_eq_true,if_false,List.length_cons] at ih ⊢ <;> omega
  omega


theorem repeatOrder {ρ π W V l r : List α} (nd : ρ.Nodup) (sw : W ⊆ ρ)
    (al : eraseSet ρ W = eraseSet π W)
    (rep : ∀ x ∈ V, x ∈ ρ ∧ ∃ y ∈ ρ, y ≠ x ∧ lev ρ π y = lev ρ π x)
    (nl : l.Nodup) (nr : r.Nodup) (same : ∀ x, x ∈ l ↔ x ∈ r)
    (sep : separated l r (makeK ρ π W)) : l.filter V.contains = r.filter V.contains := by
  apply isolated nl nr same sep
  exact fun {x} hx => (memK nd sw al x).mpr (.inr (rep x hx))

theorem keptLevels {ρ π V D : List α} (nd : ρ.Nodup)
    (al : eraseSet (ρ.filter V.contains) D = eraseSet (π.filter V.contains) D)
    (cover : List Nat) (hc : ∀ x ∈ V, lev ρ π x ∈ cover) :
    (eraseSet (ρ.filter V.contains) D).length ≤ cover.length := by
  let xs := eraseSet (ρ.filter V.contains) D
  have nr : ρ.reverse.Nodup :=
    List.pairwise_reverse.mpr (List.Pairwise.imp (fun h => Ne.symm h) nd)
  have h := List.pairwise_reverse.mp (ordered π ρ.reverse nr)
  have sub : xs.Sublist ρ := List.filter_sublist.trans List.filter_sublist
  have sp : xs.Sublist π := by
    unfold xs
    rw [al]
    exact List.filter_sublist.trans List.filter_sublist
  have nod : (xs.map (lev ρ π)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.pairwise_iff_forall_sublist.mpr
    intro a b hab
    exact Nat.ne_of_lt (List.pairwise_iff_forall_sublist.mp h (hab.trans sub) (hab.trans sp))
  have subc : xs.map (lev ρ π) ⊆ cover := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    exact hc x (List.contains_iff.mp (List.mem_filter.mp (List.mem_filter.mp hx).1).2)
  simpa only [List.length_map] using injectLength nod subc

#print axioms R059.repeatOrder
#print axioms R059.keptLevels
#print axioms R059.offK
#print axioms R059.isolated
#print axioms R059.liftOff
#print axioms R059.distanceOff
end R059
namespace R059
variable {α : Type} [DecidableEq α]

theorem idxPair {l : List α} (nd : l.Nodup) {x y : α}
    (p : [x,y].Sublist l) : l.idxOf x < l.idxOf y := by
  induction l with
  | nil => simp at p
  | cons a l ih =>
    obtain ⟨na,nl⟩ := List.nodup_cons.mp nd
    simp only [List.sublist_cons_iff,List.cons.injEq] at p
    rcases p with h | ⟨s,⟨rfl,rfl⟩,hs⟩
    · have ax : a ≠ x := by intro e; subst a; exact na (h.subset (by simp))
      have ay : a ≠ y := by intro e; subst a; exact na (h.subset (by simp))
      simpa [List.idxOf_cons,beq_eq_false_iff_ne.mpr ax,beq_eq_false_iff_ne.mpr ay] using ih nl h
    · have ne : x ≠ y := by intro e; subst x; exact na (List.singleton_sublist.mp hs)
      simp [List.idxOf_cons,beq_eq_false_iff_ne.mpr ne]

theorem idxRemoval {l E : List α} {x : α} (hx : x ∈ eraseSet l E) :
    (eraseSet l E).idxOf x ≤ l.idxOf x ∧
    l.idxOf x ≤ (eraseSet l E).idxOf x + (l.filter E.contains).length := by
  induction l with
  | nil => simp [eraseSet] at hx
  | cons a l ih =>
    by_cases e : a ∈ E
    · have ne : a ≠ x := by intro h; subst a; simp [eraseSet,e] at hx
      have hh := ih (by simpa [eraseSet,e] using hx)
      simp [eraseSet,List.filter_cons,e,List.idxOf_cons,beq_eq_false_iff_ne.mpr ne] at hh ⊢
      omega
    · by_cases ne : a = x
      · subst a; simp [eraseSet,e,List.filter_cons]
      have hh := ih (by simpa [eraseSet,e,Ne.symm ne] using hx)
      simp [eraseSet,List.filter_cons,e,List.idxOf_cons,beq_eq_false_iff_ne.mpr ne] at hh ⊢
      omega

theorem fourthIsolation {l π E H K : List α} {L d : Nat}
    (nl : l.Nodup) (np : π.Nodup)
    (al : eraseSet l H = eraseSet (eraseSet π E) H)
    (move : ∀ x ∈ l, l.idxOf x ≤ (eraseSet π E).idxOf x + L ∧
      (eraseSet π E).idxOf x ≤ l.idxOf x + L)
    (budget : 2*L + E.length ≤ 17*d)
    (far : ∀ x ∈ H, ∀ y ∈ K, π.idxOf x + 17*d < π.idxOf y ∨
      π.idxOf y + 17*d < π.idxOf x) :
    separated l (eraseSet π E) K := by
  intro x y u v
  have hit : x ∈ H ∨ y ∈ H := by
    by_cases hx : x ∈ H
    · exact .inl hx
    by_cases hy : y ∈ H
    · exact .inr hy
    have p : [x,y].Sublist (eraseSet l H) := by
      simpa [eraseSet,hx,hy] using u.filter (fun z => !H.contains z)
    have q : [y,x].Sublist (eraseSet (eraseSet π E) H) := by
      simpa [eraseSet,hx,hy] using v.filter (fun z => !H.contains z)
    rw [← al] at q
    exact False.elim (noLoop (List.filter_sublist.nodup nl) p q)
  have i := idxPair nl u
  have j : (eraseSet π E).idxOf y < (eraseSet π E).idxOf x := idxPair (List.filter_sublist.nodup np) v
  have mx := move x (u.subset (by simp))
  have my := move y (u.subset (by simp))
  have ax := idxRemoval (x := x) (v.subset (by simp) : x ∈ eraseSet π E)
  have ay := idxRemoval (x := y) (v.subset (by simp) : y ∈ eraseSet π E)
  have le := injectLength (List.filter_sublist.nodup np)
    (show π.filter E.contains ⊆ E from fun _ h => List.contains_iff.mp (List.mem_filter.mp h).2)
  rcases hit with hx | hy
  · constructor <;> intro h <;> have := far x hx _ h <;> omega
  · constructor <;> intro h <;> have := far y hy _ h <;> omega


theorem pickBest (π : List α) (x : α) (f : α → Nat) (l : List α) :
    best π x f l = 0 ∨ ∃ y ∈ l, [y,x].Sublist π ∧ best π x f l = f y := by
  classical
  induction l with
  | nil => exact .inl rfl
  | cons a l ih =>
    rw [best]
    have step : best π x f l = 0 ∨ ∃ y ∈ a::l, [y,x].Sublist π ∧ best π x f l = f y := by
      rcases ih with z | ⟨y,hy,py,ey⟩
      · exact .inl z
      · exact .inr ⟨y,List.mem_cons_of_mem _ hy,py,ey⟩
    by_cases h : [a,x].Sublist π
    · rw [if_pos h]
      by_cases le : best π x f l ≤ f a
      · exact .inr ⟨a,List.mem_cons_self,h,Nat.max_eq_left le⟩
      rw [Nat.max_eq_right (by omega)]
      exact step
    · rw [if_neg h,Nat.zero_max]; exact step

theorem chainAt {π : List α} (np : π.Nodup) (l : List α) (nd : l.Nodup)
    (x : α) (hx : x ∈ l) :
    ∃ c : List α, (x::c).Sublist l ∧ (x::c).length = levels π l x ∧
      (x::c).Pairwise (fun a b => π.idxOf b < π.idxOf a) := by
  induction l generalizing x with
  | nil => simp at hx
  | cons a l ih =>
    obtain ⟨na,nl⟩ := List.nodup_cons.mp nd
    by_cases e : x = a
    · subst a
      simp only [levels,if_true]
      rcases pickBest π x (levels π l) l with z | ⟨y,hy,py,ey⟩
      · exact ⟨[],List.singleton_sublist.mpr List.mem_cons_self,by simp [z],by simp⟩
      obtain ⟨c,sc,lc,pc⟩ := ih nl y hy
      refine ⟨y::c,sc.cons₂ x,by rw [List.length_cons,lc,ey],List.pairwise_cons.mpr ⟨?_,pc⟩⟩
      intro b hb
      have lt := idxPair np py
      rcases List.mem_cons.mp hb with rfl | hm
      · exact lt
      · exact Nat.lt_trans ((List.pairwise_cons.mp pc).1 b hm) lt
    obtain ⟨c,sc,lc,pc⟩ := ih nl x ((List.mem_cons.mp hx).resolve_left e)
    exact ⟨c,sc.cons a,by simp only [levels,if_neg e,lc],pc⟩

omit [DecidableEq α] in
theorem splitCount (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases e : p x <;> simp [List.filter_cons,e] <;> omega

theorem levelCap {ρ π W : List α} (nd : ρ.Nodup) (np : π.Nodup)
    (same : ∀ x, x ∈ ρ ↔ x ∈ π)
    (mn : ∀ D, eraseSet ρ D = eraseSet π D → W.length ≤ D.length)
    (x : α) (hx : x ∈ ρ) : 0 < lev ρ π x ∧ lev ρ π x + W.length ≤ ρ.length := by
  have nr : ρ.reverse.Nodup :=
    List.pairwise_reverse.mpr (List.Pairwise.imp (fun h => Ne.symm h) nd)
  obtain ⟨c,sc,lc,pc⟩ := chainAt np ρ.reverse nr x (List.mem_reverse.mpr hx)
  let a := (x::c).reverse
  have sa : a.Sublist ρ := by simpa [a] using sc.reverse
  have pa : a.Pairwise (fun b d => π.idxOf b < π.idxOf d) := List.pairwise_reverse.mpr pc
  let D := eraseSet ρ a
  have eq : eraseSet ρ D = eraseSet π D := by
    apply agree (List.filter_sublist.nodup nd) (List.filter_sublist.nodup np)
    · intro b; simp [eraseSet,same b]
    intro b d u v
    have ua : [b,d].Sublist a := by
      have sub : (eraseSet ρ D).Sublist ρ := List.filter_sublist
      have g (z : α) (hz : z ∈ [b,d]) : z ∈ a := by
        have h := u.subset hz
        simp [eraseSet,D] at h
        exact h.2.resolve_left (fun hn => hn h.1)
      have filt (s : List α) (ns : s.Nodup) {w : List α} (sw : w.Sublist s) :
          s.filter w.contains = w := by
        apply agree (List.filter_sublist.nodup ns) (sw.nodup ns)
        · intro z; simp; exact fun h => sw.subset h
        · exact fun i j ij ji => noLoop ns (ij.trans List.filter_sublist) (ji.trans sw)
      have p := (u.trans sub).filter a.contains
      rw [List.filter_eq_self.mpr (fun z hz => List.contains_iff.mpr (g z hz)),filt ρ nd sa] at p
      exact p
    exact Nat.lt_asymm (List.pairwise_iff_forall_sublist.mp pa ua)
      (idxPair np (v.trans List.filter_sublist))
  have b := mn D eq
  have f := splitCount ρ a.contains
  have le := injectLength (List.filter_sublist.nodup nd)
    (show ρ.filter a.contains ⊆ a from fun _ h => List.contains_iff.mp (List.mem_filter.mp h).2)
  have le' := injectLength (sa.nodup nd)
    (show a ⊆ ρ.filter a.contains from fun _ h => List.mem_filter.mpr ⟨sa.subset h,List.contains_iff.mpr h⟩)
  change W.length ≤ (ρ.filter (fun z => !a.contains z)).length at b
  have len : a.length = lev ρ π x := by simpa [a,lev] using lc
  have pos : 0 < a.length := by simp [a]
  omega

theorem forcedT {ρ π W V D : List α} (nd : ρ.Nodup) (np : π.Nodup)
    (same : ∀ x, x ∈ ρ ↔ x ∈ π)
    (mn : ∀ B, eraseSet ρ B = eraseSet π B → W.length ≤ B.length)
    (allRep : ∀ x ∈ ρ, ∀ y ∈ ρ, y ≠ x → lev ρ π y = lev ρ π x → x ∈ V)
    (al : eraseSet (ρ.filter V.contains) D = eraseSet (π.filter V.contains) D) :
    W.length ≤ (D.filter V.contains).length := by
  let B := D.filter V.contains
  let a := eraseSet ρ B
  have sub : a.Sublist ρ := List.filter_sublist
  have unique : (a.map (lev ρ π)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.pairwise_iff_forall_sublist.mpr
    intro x y u eq
    have ne : y ≠ x := Ne.symm (List.pairwise_iff_forall_sublist.mp nd (u.trans sub))
    have hx : x ∈ ρ := sub.subset (u.subset (by simp))
    have hy : y ∈ ρ := sub.subset (u.subset (by simp))
    have vx := allRep x hx y hy ne (Eq.symm eq)
    have vy := allRep y hy x hx (Ne.symm ne) eq
    have e : a.filter V.contains = eraseSet (ρ.filter V.contains) D := by
      simp only [a,B,eraseSet,List.filter_filter]
      apply List.filter_congr
      intro z _
      apply Bool.eq_iff_iff.mpr
      by_cases hz : z ∈ V <;> simp [hz]
    have p := u.filter V.contains
    rw [e,al] at p
    have z : [x,y].Sublist (eraseSet (π.filter V.contains) D) := by simpa [vx,vy] using p
    have sp : [x,y].Sublist π := z.trans (List.filter_sublist.trans List.filter_sublist)
    have nr : ρ.reverse.Nodup :=
      List.pairwise_reverse.mpr (List.Pairwise.imp (fun h => Ne.symm h) nd)
    have h := List.pairwise_reverse.mp (ordered π ρ.reverse nr)
    exact Nat.ne_of_lt (List.pairwise_iff_forall_sublist.mp h (u.trans sub) sp) eq
  have lo : W.length ≤ ρ.length := by
    apply mn
    have empty (l : List α) (ss : l ⊆ ρ) : eraseSet l ρ = [] := by
      induction l with
      | nil => rfl
      | cons x l ih =>
        have h : x ∈ ρ := ss List.mem_cons_self
        simpa [eraseSet,h] using ih (fun y hy => ss (List.mem_cons_of_mem x hy))
    rw [empty ρ (fun _ h => h),empty π (fun x h => (same x).mpr h)]
  have ss : a.map (lev ρ π) ⊆ (List.range (ρ.length-W.length)).map Nat.succ := by
    intro n hn
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hn
    have hp := levelCap nd np same mn x (sub.subset hx)
    exact List.mem_map.mpr ⟨lev ρ π x - 1,List.mem_range.mpr (by omega),by omega⟩
  have le := injectLength unique ss
  simp only [List.length_map,List.length_range] at le
  have b := injectLength (List.filter_sublist.nodup nd)
    (show ρ.filter B.contains ⊆ B from fun _ h => List.contains_iff.mp (List.mem_filter.mp h).2)
  have c : (ρ.filter B.contains).length + a.length = ρ.length := splitCount ρ B.contains
  change W.length ≤ B.length
  omega

#print axioms R059.fourthIsolation
#print axioms R059.chainAt
#print axioms R059.levelCap
#print axioms R059.forcedT
end R059
namespace P007
noncomputable section
variable {n d : ℕ}

theorem cutList (x : Word n) (S : Labels n) :
    R059.eraseSet x S.toList = cut S x := by
  apply List.filter_congr
  intro a _
  apply Bool.eq_iff_iff.mpr
  simp

theorem cutBack (x D : Word n) : cut D.toFinset x = R059.eraseSet x D := by
  apply List.filter_congr
  intro a _
  apply Bool.eq_iff_iff.mpr
  simp

def keepK (K : Labels n) (x : Word n) := x.filter K.toList.contains

theorem keepCut (K S : Labels n) (x : Word n) :
    keepK K (cut S x) = cut S (keepK K x) := by
  simp only [keepK,cut,List.filter_filter,Bool.and_comm]

theorem keepAway {K S : Labels n} (ds : Disjoint S K) (x : Word n) :
    keepK K (cut S x) = keepK K x := by
  unfold keepK cut
  rw [List.filter_filter]
  apply List.filter_congr
  intro a _
  apply Bool.eq_iff_iff.mpr
  by_cases h : a ∈ K
  · have m : a ∉ S := fun b => Finset.disjoint_left.mp ds b h
    simp [h,m]
  · simp [h]

def coreK (u : Node n) (ρ : Word n) (W : Labels n) : Labels n :=
  (R059.makeK (cut u.C ρ) u.pi W.toList).toFinset

theorem nodeInside (I : Input n d) (u : Node n) (hu : u.inv I)
    {γ ρ : Word n} (hg : γ ∈ I.F) (hr : ρ ∈ I.F) (hm : Member u d γ) :
    ∃ E H W : Labels n,
      E ⊆ Finset.univ \ u.C ∧ E.card = u.e ∧
      H.card = dist (leftWord u γ E) (rightWord u E) ∧ H.card ≤ u.h ∧
      cut H (leftWord u γ E) = cut H (rightWord u E) ∧
      W.card = value u.toCenter ρ ∧ cut W (cut u.C ρ) = cut W u.pi ∧
      let K := coreK u ρ W
      (∀ x ∈ H, ∀ y ∈ K, 17*d < absGap (pos x u.pi) (pos y u.pi)) →
      R059.separated (leftWord u γ E) (rightWord u E) K.toList ∧
      (Disjoint E K → ∀ D : Labels n, cut D γ = cut D ρ →
        value u.toCenter ρ ≤ (D ∩ K).card) := by
  obtain ⟨E,es,ec,dh,move⟩ := hm
  obtain ⟨ol,or'⟩ := residualOrder I u hg E
  obtain ⟨H,_,hc,ha⟩ := activeWitness ol or'
  have oρ : OrderOn u.C (cut u.C ρ) := by
    simpa only [Finset.empty_union] using cut_order (I.perm ρ hr) u.C
  obtain ⟨W,ws,wc,wa⟩ := activeWitness oρ u.valid
  refine ⟨E,H,W,es,ec,hc,hc.le.trans dh,ha,wc,wa,?_⟩
  intro K far
  have sep : R059.separated (leftWord u γ E) (rightWord u E) K.toList := by
    unfold rightWord
    rw [← cutList]
    apply R059.fourthIsolation (H := H.toList) (L := u.L d) (d := d) ol.1 u.valid.1
    · rw [cutList,cutList,cutList]; exact ha
    · rw [cutList]
      intro a h
      have m := move a ((or'.2 a).mpr ((ol.2 a).mp h))
      unfold absGap pos rightWord at m
      omega
    · have b := M_le I
      unfold Node.inv Node.m at hu
      unfold Node.L
      rw [Finset.length_toList]
      omega
    · intro x hx y hy
      have f := far x (Finset.mem_toList.mp hx) y (Finset.mem_toList.mp hy)
      unfold absGap pos at f
      omega
  refine ⟨sep,?_⟩
  intro ds D al
  have kc : Disjoint u.C K := by
    apply Finset.disjoint_left.mpr
    intro x cx kx
    have k : x ∈ R059.makeK (cut u.C ρ) u.pi W.toList := List.mem_toFinset.mp kx
    have sw : W.toList ⊆ cut u.C ρ := by
      intro y hy
      apply (oρ.2 y).mpr
      exact (Finset.mem_sdiff.mp (ws (Finset.mem_toList.mp hy))).2
    have alw : R059.eraseSet (cut u.C ρ) W.toList = R059.eraseSet u.pi W.toList := by
      rw [cutList,cutList,wa]
    rcases (R059.memK oρ.1 sw alw x).mp k with h | h
    · exact (oρ.2 x).mp (sw h) cx
    · exact (oρ.2 x).mp h.1 cx
  have ag : keepK K γ = keepK K u.pi := by
    have eq : keepK K (leftWord u γ E) = keepK K (rightWord u E) :=
      R059.isolated ol.1 or'.1 (fun x => (ol.2 x).trans (or'.2 x).symm) sep (fun _ h => h)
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
  exact lower
end
end P007
#print axioms P007.nodeInside
namespace P007
noncomputable section
variable {n d : ℕ}
theorem fixedInside (I : Input n d) (u : Node n) (hu : u.inv I)
    {γ ρ : Word n} (hg : γ ∈ I.F) (hr : ρ ∈ I.F) (hm : Member u d γ)
    (W : Labels n) (ws : W ⊆ Finset.univ \ u.C)
    (wc : W.card = dist (cut u.C ρ) u.pi) (wa : cut W (cut u.C ρ) = cut W u.pi) :
    ∃ E H : Labels n,
      E ⊆ Finset.univ \ u.C ∧ E.card = u.e ∧
      H.card = dist (leftWord u γ E) (rightWord u E) ∧ H.card ≤ u.h ∧
      cut H (leftWord u γ E) = cut H (rightWord u E) ∧
      (∀ a ∈ rightWord u E, absGap (pos a (leftWord u γ E)) (pos a (rightWord u E)) ≤ u.L d) ∧
      W.card = value u.toCenter ρ ∧ cut W (cut u.C ρ) = cut W u.pi ∧
      let K := coreK u ρ W
      (∀ x ∈ H, ∀ y ∈ K, 17*d < absGap (pos x u.pi) (pos y u.pi)) →
      R059.separated (leftWord u γ E) (rightWord u E) K.toList ∧
      Disjoint u.C K ∧ (Disjoint E K → ∀ D : Labels n, cut D γ = cut D ρ →
        value u.toCenter ρ ≤ (D ∩ K).card) := by
  obtain ⟨E,es,ec,dh,move⟩ := hm
  obtain ⟨ol,or'⟩ := residualOrder I u hg E
  obtain ⟨H,_,hc,ha⟩ := activeWitness ol or'
  have oρ : OrderOn u.C (cut u.C ρ) := by
    simpa only [Finset.empty_union] using cut_order (I.perm ρ hr) u.C
  refine ⟨E,H,es,ec,hc,hc.le.trans dh,ha,move,wc,wa,?_⟩
  intro K far
  have sep : R059.separated (leftWord u γ E) (rightWord u E) K.toList := by
    unfold rightWord
    rw [← cutList]
    apply R059.fourthIsolation (H := H.toList) (L := u.L d) (d := d) ol.1 u.valid.1
    · rw [cutList,cutList,cutList]; exact ha
    · rw [cutList]
      intro a h
      have m := move a ((or'.2 a).mpr ((ol.2 a).mp h))
      unfold absGap pos rightWord at m
      omega
    · have b := M_le I
      unfold Node.inv Node.m at hu
      unfold Node.L
      rw [Finset.length_toList]
      omega
    · intro x hx y hy
      have f := far x (Finset.mem_toList.mp hx) y (Finset.mem_toList.mp hy)
      unfold absGap pos at f
      omega
  have kc : Disjoint u.C K := by
    apply Finset.disjoint_left.mpr
    intro x cx kx
    have k : x ∈ R059.makeK (cut u.C ρ) u.pi W.toList := List.mem_toFinset.mp kx
    have sw : W.toList ⊆ cut u.C ρ := by
      intro y hy
      apply (oρ.2 y).mpr
      exact (Finset.mem_sdiff.mp (ws (Finset.mem_toList.mp hy))).2
    have alw : R059.eraseSet (cut u.C ρ) W.toList = R059.eraseSet u.pi W.toList := by
      rw [cutList,cutList,wa]
    rcases (R059.memK oρ.1 sw alw x).mp k with h | h
    · exact (oρ.2 x).mp (sw h) cx
    · exact (oρ.2 x).mp h.1 cx
  refine ⟨sep,kc,?_⟩
  intro ds D al
  have ag : keepK K γ = keepK K u.pi := by
    have eq : keepK K (leftWord u γ E) = keepK K (rightWord u E) :=
      R059.isolated ol.1 or'.1 (fun x => (ol.2 x).trans (or'.2 x).symm) sep (fun _ h => h)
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
  exact lower


theorem forcedLabels {x y : Word n} (nx : OrderOn ∅ x) (ny : OrderOn ∅ y)
    {D S : Labels n} (al : cut D x = cut D y) (dl : D.card ≤ d)
    (far : ∀ z ∈ S, d < absGap (pos z x) (pos z y)) : S ⊆ D := by
  intro z hz
  by_contra no
  have bound (w : Word n) (nw : OrderOn ∅ w) :
      (cut D w).idxOf z ≤ w.idxOf z ∧ w.idxOf z ≤ (cut D w).idxOf z + d := by
    have mem : z ∈ R059.eraseSet w D.toList := by
      rw [cutList]; simp [cut,nw.2,no]
    have b := R059.idxRemoval mem
    rw [cutList] at b
    have le := R059.injectLength (List.filter_sublist.nodup nw.1)
      (show w.filter D.toList.contains ⊆ D.toList from fun _ h =>
        List.contains_iff.mp (List.mem_filter.mp h).2)
    rw [Finset.length_toList] at le
    omega
  have bx := bound x nx
  rw [al] at bx
  have by' := bound y ny
  have bad := far z hz
  unfold absGap pos at bad
  omega

theorem outsideCost {u : Node n} {γ ρ : Word n} {E K D : Labels n}
    (ol : OrderOn (u.C ∪ E) (leftWord u γ E))
    (orr : OrderOn (u.C ∪ E) (rightWord u E))
    (sep : R059.separated (leftWord u γ E) (rightWord u E) K.toList)
    (off : cut K (cut u.C ρ) = cut K u.pi)
    (al : cut D γ = cut D ρ) :
    dist (leftWord u γ E) (rightWord u E) ≤ ((D \ (u.C ∪ E)) \ K).card := by
  let B := (D \ (u.C ∪ E)) \ K
  have off' : cut K (cut (u.C ∪ E) ρ) = cut K (rightWord u E) := by
    unfold rightWord
    rw [← twice,twice E K,Finset.union_comm E K,← twice,off,twice,Finset.union_comm K E,← twice]
  have eq : cut B (cut K (leftWord u γ E)) = cut B (cut K (rightWord u E)) := by
    rw [← off']
    unfold leftWord
    rw [twice,twice,twice,twice]
    apply enlarge _ al
    intro z hz
    by_cases a : z ∈ u.C ∪ E
    · exact Finset.mem_union_left _ a
    by_cases b : z ∈ K
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ b)
    exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hz,a⟩,b⟩))
  have lift := R059.liftOff ol.1 orr.1 (fun z => (ol.2 z).trans (orr.2 z).symm)
    sep B.toList (by simp only [cutList]; exact eq)
  apply le_trans (dle _ (show cut (R059.eraseSet B.toList K.toList).toFinset (leftWord u γ E) =
      cut (R059.eraseSet B.toList K.toList).toFinset (rightWord u E) by rw [cutBack,cutBack,lift]))
  apply le_trans (List.toFinset_card_le _)
  exact (List.length_filter_le _ B.toList).trans (Finset.length_toList B).le



theorem forcedNode (I : Input n d) (u : Node n) (hu : u.inv I)
    (s : ℕ) (hs : M I = d+s) (hl : u.depth < 2*s)
    {x : Word n} (hx : x ∈ I.F) (hm : Member u d x) :
    ∃ ρ ∈ I.F, ∃ W : Labels n,
      (∀ y ∈ I.F, value u.toCenter y ≤ value u.toCenter ρ) ∧
      W.card = value u.toCenter ρ ∧ cut W (cut u.C ρ) = cut W u.pi ∧
      let K := coreK u ρ W
      K.card ≤ 6*d ∧
      ∀ γ ∈ I.F, Member u d γ →
        ∃ E H : Labels n, E ⊆ Finset.univ \ u.C ∧ E.card = u.e ∧
        H.card = dist (leftWord u γ E) (rightWord u E) ∧ H.card ≤ u.h ∧
        cut H (leftWord u γ E) = cut H (rightWord u E) ∧
        (∀ a ∈ rightWord u E,
          absGap (pos a (leftWord u γ E)) (pos a (rightWord u E)) ≤ u.L d) ∧
        (H.card < u.h ∨ (∃ a ∈ E, a ∈ K) ∨
         (∃ a ∈ u.C ∪ E, absGap (pos a γ) (pos a ρ) ≤ d) ∨
         (∃ a ∈ H, ∃ b ∈ K, absGap (pos a u.pi) (pos b u.pi) ≤ 17*d)) := by
  obtain ⟨ρ,hr,cmp⟩ := comparison I u hu s hs hl hx hm
  obtain ⟨mx,_,_,t3,_,_,_,_,gap⟩ := cmp _ rfl
  have oρ : OrderOn u.C (cut u.C ρ) := by
    simpa only [Finset.empty_union] using cut_order (I.perm ρ hr) u.C
  obtain ⟨W,ws,wc,wa⟩ := activeWitness oρ u.valid
  refine ⟨ρ,hr,W,mx,wc,wa,?_⟩
  intro K
  constructor
  · have size := R059.boundK (π := u.pi) (W := W.toList) oρ.1 (by rw [cutList,cutList,wa])
    apply le_trans (List.toFinset_card_le _)
    rw [Finset.length_toList] at size
    unfold value at t3
    omega
  intro γ hg mem
  obtain ⟨E,H,es,ec,hc,hle,ha,mv,_,_,iso⟩ := fixedInside I u hu hg hr mem W ws wc wa
  refine ⟨E,H,es,ec,hc,hle,ha,mv,?_⟩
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
  obtain ⟨sep,kc,inside⟩ := iso far
  obtain ⟨D,dc,al⟩ := optimal γ ρ
  have dl := dc.le.trans (I.diam γ hg ρ hr)
  have sub : u.C ∪ E ⊆ D := forcedLabels (I.perm γ hg) (I.perm ρ hr) al dl
    (fun a h => Nat.lt_of_not_ge (fun le => near ⟨a,h,le⟩))
  have ti : value u.toCenter ρ ≤ (D ∩ K).card := inside ds D al
  have wk : W ⊆ K := by
    intro a h
    apply List.mem_toFinset.mpr
    exact List.mem_append.mpr (.inl (Finset.mem_toList.mpr h))
  obtain ⟨ol,orr⟩ := residualOrder I u hg E
  have ho := outsideCost (D := D) (K := K) ol orr sep (enlarge wk wa) al
  have ce : Disjoint u.C E := Finset.disjoint_left.mpr
    (fun _ c e => (Finset.mem_sdiff.mp (es e)).2 c)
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
end
end P007
#print axioms P007.fixedInside
#print axioms P007.forcedLabels
#print axioms P007.outsideCost
#print axioms P007.forcedNode
