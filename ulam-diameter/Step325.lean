import Base325
namespace R059
variable {α : Type} [DecidableEq α]
@[simp] theorem emem (a : α) (l s : List α) :
    a ∈ eraseSet l s ↔ a ∈ l ∧ a ∉ s := by simp [eraseSet]
@[simp] theorem eapp (a b s : List α) :
    eraseSet (a ++ b) s = eraseSet a s ++ eraseSet b s := by simp [eraseSet]
theorem esmall (l s : List α) : (eraseSet l s).length ≤ l.length :=
  List.length_filter_le _ _
theorem endup {l : List α} (nd : l.Nodup) (s : List α) :
    (eraseSet l s).Nodup := nd.sublist List.filter_sublist
theorem eloss {l : List α} (nd : l.Nodup) (s : List α) :
    l.length ≤ (eraseSet l s).length + s.length := by
  induction l generalizing s with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp nd
    by_cases h : a ∈ s
    · have eq : eraseSet l (s.erase a) = eraseSet l s := by
        apply List.filter_congr
        intro b hb
        have ne : b ≠ a := by intro e; exact ha (e ▸ hb)
        simp [List.contains_eq_mem, List.mem_erase_of_ne ne]
      have hi := ih hl (s.erase a)
      rw [eq, List.length_erase_of_mem h] at hi
      have hp := List.length_pos_of_mem h
      simp [eraseSet,h] at hi ⊢
      omega
    · have hi := ih hl s
      simp [eraseSet,h] at hi ⊢
      omega

theorem gap (l s a b : List α) (h : eraseSet l s = a ++ b) :
    ∃ u v, l = u ++ v ∧ eraseSet u s = a ∧ eraseSet v s = b := by
  induction l generalizing a with
  | nil => simp [eraseSet] at h; exact ⟨[],[],by simp [eraseSet,h.1,h.2]⟩
  | cons x l ih =>
    by_cases hx : x ∈ s
    · have h' : eraseSet l s = a ++ b := by simpa [eraseSet,hx] using h
      obtain ⟨u,v,rfl,hu,hv⟩ := ih a h'
      exact ⟨x::u,v,rfl,by simpa [eraseSet,hx] using hu,hv⟩
    · cases a with
      | nil => exact ⟨[],x::l,rfl,rfl,h⟩
      | cons y a =>
        simp [eraseSet,hx] at h
        obtain ⟨u,v,rfl,hu,hv⟩ := ih a (by simpa [eraseSet] using h.2)
        exact ⟨x::u,v,rfl,by rw [← h.1,← hu]; simp [eraseSet,hx],hv⟩

theorem freshCons {x : α} (l s : List α) (h : x ∉ s) :
    eraseSet (x::l) s = x :: eraseSet l s := by simp [eraseSet,h]
theorem two (l s t : List α) :
    eraseSet (eraseSet l s) t = eraseSet l (s++t) := by
  simp [eraseSet,List.filter_filter]; apply List.filter_congr
  intro a _
  by_cases h : a ∈ s <;> simp [h]
omit [DecidableEq α] in
theorem splitND {u v : List α} (h : (u++v).Nodup) : u.Nodup :=
  (List.pairwise_append.mp h).1
omit [DecidableEq α] in
theorem freshLeft {u v : List α} {x : α} (h : (u++x::v).Nodup) : x ∉ u := by
  intro i
  exact (List.pairwise_append.mp h).2.2 x i x (by simp) rfl
theorem pos {u : List α} (v : List α) {x : α} (h : x ∉ u) :
    (u++x::v).idxOf x = u.length := by simp [List.idxOf_append,h]
theorem bump (u v : List α) {x y : α} (ne : y ≠ x) :
    (u++v).idxOf y ≤ (u++x::v).idxOf y ∧
    (u++x::v).idxOf y ≤ (u++v).idxOf y + 1 := by
  by_cases h : y ∈ u
  · simp [List.idxOf_append,h]
  · have n : (x == y) = false := by simp [Ne.symm ne]
    simp [List.idxOf_append,h,List.idxOf_cons,n]; omega

end R059
namespace Ulam59
variable {α : Type}
-- A prefix lists the letters strictly preceding the tracked symbol.
def close (x y r : Nat) : Prop := x ≤ y+r ∧ y ≤ x+r
def kept (f : α → Bool) (xs : List α) := (xs.filter f).length
def lost (f : α → Bool) (xs : List α) := (xs.filter (fun i => !(f i))).length
theorem split (f : α → Bool) (xs : List α) :
    kept f xs + lost f xs = xs.length := by
  unfold kept lost
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases h : f a <;> simp [h] <;> omega

theorem deletion (f : α → Bool) (xs ys : List α) (r n : Nat)
    (h : close xs.length ys.length r) (hx : lost f xs ≤ n) (hy : lost f ys ≤ n) :
    close (kept f xs) (kept f ys) (r+n) := by
  have := split f xs
  have hh := split f ys
  unfold close at *
  omega

theorem D (f g : α → Bool) (gamma rho pi : List α) (d c e t h : Nat)
    (he : 0 < e) (hc : c+e ≤ 2*d) (ht : t ≤ 3*d)
    (near : close gamma.length rho.length d)
    (cg : lost f gamma ≤ c) (cr : lost f rho ≤ c)
    (outW : close (kept f rho) pi.length t)
    (eg : lost g (gamma.filter f) ≤ e-1) (ep : lost g pi ≤ e-1) :
    close (kept g (gamma.filter f)) (kept g pi) (6*d) ∧
    c+2*(e-1)+(h+1)+1 = c+2*e+h := by
  have a := deletion f gamma rho d c near cg cr
  have b : close (gamma.filter f).length pi.length (d+c+t) := by
    unfold close at *
    unfold kept at a outW
    omega
  have u := deletion g (gamma.filter f) pi (d+c+t) (e-1) b eg ep
  unfold close at *
  omega

theorem E (d c e h L old newRank k lam i j s : Nat)
    (hh : 0 < h) (cap : e+h ≤ 2*d) (hl : L ≤ 8*d)
    (dist : close k lam L) (ho : old = k+i) (hi : i ≤ e)
    (hn : newRank+j = lam+s) (hj : j ≤ h-1) (hs : s ≤ e+(h-1)) :
    close old newRank (10*d) ∧ c+2*e+(h-1)+1 = c+2*e+h := by
  unfold close at *
  omega
#print axioms D
#print axioms E
end Ulam59


namespace R059
open Ulam59
variable {α : Type} [DecidableEq α]
def keep (s : List α) := fun x => !s.contains x
theorem lossBound {l : List α} (hl : l.Nodup) (s : List α) :
    lost (keep s) l ≤ s.length := by
  have h := Ulam59.split (keep s) l
  change (eraseSet l s).length + _ = _ at h
  have := eloss hl s
  omega

theorem rankAfter {u : List α} (v s : List α) {x : α} (hx : x ∉ u) (hs : x ∉ s) :
    (eraseSet (u++x::v) s).idxOf x = (eraseSet u s).length := by
  rw [eapp,freshCons _ _ hs,pos _ (fun h => hx ((emem ..).mp h).1)]

theorem alignRank {l p : List α} (nl : l.Nodup) (np : p.Nodup)
    {x : α} (xl : x ∈ l) (xp : x ∈ p) {W : List α} (xw : x ∉ W)
    (eq : eraseSet l W = eraseSet p W) :
    close (l.idxOf x) (p.idxOf x) W.length := by
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp xl
  obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp xp
  have h := congrArg (List.idxOf x) eq
  rw [rankAfter b W (freshLeft nl) xw,rankAfter v W (freshLeft np) xw] at h
  rw [pos b (freshLeft nl),pos v (freshLeft np)]
  have h1 := eloss (splitND nl) W
  have h2 := eloss (splitND np) W
  have h3 := esmall a W
  have h4 := esmall u W
  unfold close
  omega

theorem restored {l E : List α} {x : α} (xe : x ∈ E) :
    eraseSet (eraseSet l (E.erase x)) [x] = eraseSet l E := by
  rw [two]
  apply List.filter_congr
  intro y _
  by_cases h : y = x
  · simp [h,xe]
  · simp [List.mem_erase_of_ne h,h]

theorem rankBump {l : List α} (nl : l.Nodup) {x y : α} (xl : x ∈ l) (ne : y ≠ x) :
    (eraseSet l [x]).idxOf y ≤ l.idxOf y ∧
    l.idxOf y ≤ (eraseSet l [x]).idxOf y + 1 := by
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp xl
  have ha := freshLeft nl
  have hb : x ∉ b := (List.nodup_cons.mp (List.pairwise_append.mp nl).2.1).1
  have clean (s : List α) (hs : x ∉ s) : eraseSet s [x] = s := by
    apply List.filter_eq_self.mpr
    intro y hy
    have ny : y ≠ x := by intro h; exact hs (h ▸ hy)
    simp [ny]
  rw [eapp,clean a ha,show eraseSet (x::b) [x] = eraseSet b [x] by simp [eraseSet],clean b hb]
  exact bump a b ne

def dNode (v : ANode α) := {v with extra := v.extra-1, height := v.height+1,
                                   allowance := v.allowance+1}
def dList (v : ANode α) := if 0 < v.extra then [dNode v] else []

theorem d_covers {v : ANode α} {γ E H ρ W : List α} {x : α} {d : Nat}
    (fit : fits v γ E H) (ng : γ.Nodup) (nr : ρ.Nodup) (np : v.center.Nodup)
    (xe : x ∈ E) (xg : x ∈ γ) (xr : x ∈ ρ) (xw : x ∉ W)
    (aligned : eraseSet (eraseSet ρ v.free) W = eraseSet v.center W)
    (near : close (γ.idxOf x) (ρ.idxOf x) d)
    (size : v.free.length + v.extra ≤ 2*d) (wt : W.length ≤ 3*d)
    (allow : 6*d ≤ v.allowance) :
    dNode v ∈ dList v ∧ fits (dNode v) γ (E.erase x) (x::H) ∧
    (dNode v).free.length + 2*(dNode v).extra + (dNode v).height + 1 =
      v.free.length + 2*v.extra + v.height := by
  rcases fit with ⟨en,el,em,hn,hl,hm,al,disp⟩
  obtain ⟨xf,xp⟩ := em x xe
  have xh : x ∉ H := fun h => ((emem ..).mp (hm x h)).2 xe
  have he : 0 < v.extra := el ▸ List.length_pos_of_mem xe
  have xs : x ∉ E.erase x := en.not_mem_erase
  have wr := alignRank (endup nr v.free) np ((emem ..).mpr ⟨xr,xf⟩) xp xw aligned
  let l := eraseSet γ v.free
  let l' := eraseSet l (E.erase x)
  let p' := eraseSet v.center (E.erase x)
  have xl : x ∈ l' := (emem ..).mpr ⟨(emem ..).mpr ⟨xg,xf⟩,xs⟩
  have xp' : x ∈ p' := (emem ..).mpr ⟨xp,xs⟩
  have rx : close (l'.idxOf x) (p'.idxOf x) (6*d) := by
    dsimp [l',p',l]
    obtain ⟨a,b,hg⟩ := List.mem_iff_append.mp xg
    obtain ⟨r,s,hr⟩ := List.mem_iff_append.mp xr
    obtain ⟨u,w,hp⟩ := List.mem_iff_append.mp xp
    rw [hg] at ng near ⊢
    rw [hr] at nr near wr
    rw [hp] at np wr ⊢
    rw [pos b (freshLeft ng),pos s (freshLeft nr)] at near
    rw [rankAfter s _ (freshLeft nr) xf,pos w (freshLeft np)] at wr
    rw [eapp,freshCons _ _ xf,rankAfter _ _ (fun h => freshLeft ng ((emem ..).mp h).1) xs,
      rankAfter _ _ (freshLeft np) xs]
    have heq : (E.erase x).length = v.extra-1 := by rw [List.length_erase_of_mem xe,el]
    exact (Ulam59.D (keep v.free) (keep (E.erase x)) a r u d v.free.length v.extra
      W.length v.height he size wt near (lossBound (splitND ng) _) (lossBound (splitND nr) _) wr
      (heq ▸ lossBound (endup (splitND ng) v.free) (E.erase x))
      (heq ▸ lossBound (splitND np) (E.erase x))).1
  have rl : eraseSet l' [x] = eraseSet γ (v.free++E) := by rw [← two]; exact restored xe
  have rp : eraseSet p' [x] = eraseSet v.center E := restored xe
  refine ⟨by simp [dList,he],?_,by simp only [dNode]; omega⟩
  refine ⟨en.erase x,by simp [dNode,List.length_erase_of_mem xe,el],
    fun y hy => em y (List.erase_subset hy),List.nodup_cons.mpr ⟨xh,hn⟩,
    by simp only [dNode,List.length_cons]; omega,?_,?_,?_⟩
  · intro y hy
    rcases List.mem_cons.mp hy with h|h
    · exact h.symm ▸ xp'
    · obtain ⟨yp,ye⟩ := (emem ..).mp (hm y h)
      exact (emem ..).mpr ⟨yp,fun he' => ye (List.erase_subset he')⟩
  · change eraseSet (eraseSet γ (v.free++E.erase x)) (x::H) = eraseSet p' (x::H)
    rw [← two]
    change eraseSet l' ([x]++H) = eraseSet p' ([x]++H)
    rw [← two,← two (l := p'),rl,rp,al]
  · intro y hy
    change (eraseSet γ (v.free++E.erase x)).idxOf y ≤ p'.idxOf y + (v.allowance+1) ∧
      p'.idxOf y ≤ (eraseSet γ (v.free++E.erase x)).idxOf y + (v.allowance+1)
    rw [← two]
    change close (l'.idxOf y) (p'.idxOf y) (v.allowance+1)
    by_cases h : y = x
    · subst y; unfold close at *; omega
    · have hy' : y ∈ eraseSet v.center E := by rw [← rp,emem]; exact ⟨hy,by simp [h]⟩
      have old := disp y hy'
      rw [← rl,← rp] at old
      have h1 := rankBump (endup (endup ng v.free) (E.erase x)) xl h
      have h2 := rankBump (endup np (E.erase x)) xp' h
      change (eraseSet l' [x]).idxOf y ≤ l'.idxOf y ∧ l'.idxOf y ≤ (eraseSet l' [x]).idxOf y + 1 at h1
      change (eraseSet p' [x]).idxOf y ≤ p'.idxOf y ∧ p'.idxOf y ≤ (eraseSet p' [x]).idxOf y + 1 at h2
      unfold close
      omega
#print axioms d_covers
omit [DecidableEq α] in
theorem d_budget (d : Nat) (v : ANode α) :
    total (fun y : ANode α => (17*d)^y.height) (dList v) ≤
      (17*d)^v.height * (17*d) := by
  unfold dList
  split
  · simp [total,dNode,Nat.pow_succ]
  · simp [total]
#print axioms d_budget
end R059
namespace R059
open Ulam59
variable {α : Type} [DecidableEq α]


theorem eraseComm (l a b : List α) :
    eraseSet (eraseSet l a) b = eraseSet (eraseSet l b) a := by
  rw [two,two]
  apply List.filter_congr
  intro y _
  simp [or_comm]

theorem rankDrop {l : List α} (nl : l.Nodup) {x : α} (xl : x ∈ l)
    {s : List α} (xs : x ∉ s) :
    ∃ i ≤ s.length, l.idxOf x = (eraseSet l s).idxOf x + i := by
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp xl
  rw [rankAfter _ _ (freshLeft nl) xs,pos b (freshLeft nl)]
  have := eloss (splitND nl) s
  have := esmall a s
  exact ⟨a.length - (eraseSet a s).length,by omega,by omega⟩

theorem cutErase {a b : List α} {x : α} (h : (a++x::b).Nodup) :
    eraseSet (a++x::b) [x] = a++b := by
  have ha := freshLeft h
  have hb : x ∉ b := (List.nodup_cons.mp (List.pairwise_append.mp h).2.1).1
  have clean (s : List α) (hs : x ∉ s) : eraseSet s [x] = s := by
    apply List.filter_eq_self.mpr
    intro y hy
    have ny : y ≠ x := by intro e; exact hs (e ▸ hy)
    simp [ny]
  rw [eapp,clean a ha,show eraseSet (x::b) [x] = eraseSet b [x] by simp [eraseSet],clean b hb]

theorem cutPerm {p a b : List α} {x : α} (np : p.Nodup) (xp : x ∈ p)
    (cut : eraseSet p [x] = a++b) : p.Perm (a++x::b) := by
  obtain ⟨u,w,rfl⟩ := List.mem_iff_append.mp xp
  rw [cutErase np] at cut
  apply List.Perm.trans List.perm_middle
  rw [cut]
  exact List.perm_middle.symm

def eNode (v : ANode α) (x : α) (i : Nat) : ANode α :=
  let p := eraseSet v.center [x]
  {v with center := p.take i ++ x :: p.drop i, height := v.height-1,
          allowance := v.allowance+1}

def ePositions (d : Nat) (v : ANode α) (x : α) :=
  ((List.range (20*d+1)).map fun i => v.center.idxOf x - 10*d + i).filter
    fun j => decide (j ≤ (eraseSet v.center [x]).length ∧ j ≤ v.center.idxOf x + 10*d)

def eLabels (d : Nat) (v : ANode α) (K : List α) :=
  v.center.filter fun x => K.any fun y =>
    decide (y ∈ v.center ∧ v.center.idxOf x ≤ v.center.idxOf y + 17*d ∧
      v.center.idxOf y ≤ v.center.idxOf x + 17*d)

def eList (d : Nat) (v : ANode α) (K : List α) :=
  if 0 < v.height then
    (eLabels d v K).flatMap fun x => (ePositions d v x).map (eNode v x)
  else []

theorem e_mem {d i : Nat} {v : ANode α} {K : List α} {x y : α}
    (hv : 0 < v.height) (xp : x ∈ v.center) (yk : y ∈ K) (yp : y ∈ v.center)
    (near : close (v.center.idxOf x) (v.center.idxOf y) (17*d))
    (hi : i ≤ (eraseSet v.center [x]).length) (mv : close (v.center.idxOf x) i (10*d)) :
    eNode v x i ∈ eList d v K := by
  rw [eList,if_pos hv]
  refine List.mem_flatMap.mpr ⟨x,List.mem_filter.mpr ⟨xp,List.any_eq_true.mpr
    ⟨y,yk,decide_eq_true ⟨yp,near⟩⟩⟩,List.mem_map.mpr ⟨i,?_,rfl⟩⟩
  unfold close at mv
  exact List.mem_filter.mpr ⟨List.mem_map.mpr
    ⟨i-(v.center.idxOf x-10*d),List.mem_range.mpr (by omega),by omega⟩,
    decide_eq_true ⟨hi,mv.2⟩⟩

theorem e_covers {v : ANode α} {γ E H K : List α} {x y : α} {d : Nat}
    (fit : fits v γ E H) (ng : γ.Nodup) (np : v.center.Nodup)
    (xh : x ∈ H) (xl : x ∈ eraseSet γ (v.free++E))
    (yk : y ∈ K) (yp : y ∈ v.center)
    (near : close (v.center.idxOf x) (v.center.idxOf y) (17*d))
    (cap : v.extra + v.height ≤ 2*d) (lim : v.allowance ≤ 8*d)
    (low : v.height ≤ v.allowance) :
    ∃ w ∈ eList d v K, fits w γ E (H.erase x) ∧
      v.center.Perm w.center ∧ close (v.center.idxOf x) (w.center.idxOf x) (10*d) ∧
      w.free.length + 2*w.extra + w.height + 1 =
      v.free.length + 2*v.extra + v.height := by
  rcases fit with ⟨en,el,em,hn,hl,hm,al,disp⟩
  let l := eraseSet γ (v.free++E)
  let p := eraseSet v.center E
  let S := H.erase x
  have nl : l.Nodup := endup ng _
  have xs : x ∉ S := hn.not_mem_erase
  have hp := hm x xh
  obtain ⟨xp,xe⟩ := (emem ..).mp hp
  have hv : 0 < v.height := Nat.lt_of_lt_of_le (List.length_pos_of_mem xh) hl
  have sl : S.length ≤ v.height-1 := by simp only [S,List.length_erase_of_mem xh]; omega
  have xm : x ∈ eraseSet l S := (emem ..).mpr ⟨xl,xs⟩
  obtain ⟨a,b,ab⟩ := List.mem_iff_append.mp xm
  have nd := endup nl S
  rw [ab] at nd
  have cut : eraseSet (eraseSet v.center [x]) (E++S) = a++b := by
    rw [eraseComm,← two v.center E S]
    change eraseSet (eraseSet p (H.erase x)) [x] = _
    rw [restored xh]
    change eraseSet l H = eraseSet p H at al
    rw [← al,← restored (l := l) xh]
    change eraseSet (eraseSet l S) [x] = _
    rw [ab,cutErase nd]
  obtain ⟨u,r,ur,ua,rb⟩ := gap _ _ _ _ cut
  let q := u++x::r
  have perm : v.center.Perm q := cutPerm np xp ur
  have nq := perm.nodup np
  have xq : x ∈ q := perm.mem_iff.mp xp
  have xq' : x ∈ eraseSet q E := (emem ..).mpr ⟨xq,xe⟩
  have eq : eraseSet l S = eraseSet (eraseSet q E) S := by
    rw [ab,two]
    dsimp [q]
    rw [eapp,freshCons _ _ (by simp [xe,xs]),ua,rb]
  have mv : close (v.center.idxOf x) (q.idxOf x) (10*d) ∧
      v.free.length + 2*v.extra + (v.height-1) + 1 =
      v.free.length + 2*v.extra + v.height := by
    obtain ⟨i,hi,hoi⟩ := rankDrop np xp xe
    obtain ⟨j,hj,hj'⟩ := rankDrop nl xl xs
    have xes : x ∉ E++S := by simp [xe,xs]
    obtain ⟨s,hs,hs'⟩ := rankDrop nq xq xes
    rw [← two,← eq] at hs'
    rw [List.length_append,el] at hs
    rw [el] at hi
    have dx := disp x hp
    apply Ulam59.E d v.free.length v.extra v.height v.allowance _ _ (p.idxOf x)
      (l.idxOf x) i j s hv cap lim ⟨dx.2,dx.1⟩ hoi hi
    · omega
    · omega
    · omega
  let w := eNode v x u.length
  have wc : w.center = q := by simp only [w,eNode,ur,List.take_left,List.drop_left,q]
  have ix : q.idxOf x = u.length := pos r (freshLeft nq)
  refine ⟨w,e_mem hv xp yk yp near (by rw [ur,List.length_append]; omega)
    (by rw [← ix]; exact mv.1),?_,by rw [wc]; exact perm,by rw [wc]; exact mv.1,mv.2⟩
  refine ⟨en,el,?_,hn.erase x,sl,?_,?_,?_⟩
  · intro z hz
    rw [wc]
    exact ⟨(em z hz).1,perm.mem_iff.mp (em z hz).2⟩
  · intro z hz
    rw [wc]
    obtain ⟨zp,ze⟩ := (emem ..).mp (hm z (List.erase_subset hz))
    exact (emem ..).mpr ⟨perm.mem_iff.mp zp,ze⟩
  · rw [wc]; exact eq
  · intro z hz
    rw [wc] at hz ⊢
    change close (l.idxOf z) ((eraseSet q E).idxOf z) (v.allowance+1)
    by_cases zx : z = x
    · subst z
      have h := alignRank nl (endup nq E) xl xq' xs eq
      unfold close at h ⊢
      omega
    · obtain ⟨zq,ze⟩ := (emem ..).mp hz
      have zp : z ∈ p := (emem ..).mpr ⟨perm.mem_iff.mpr zq,ze⟩
      have old : close (l.idxOf z) (p.idxOf z) v.allowance := disp z zp
      have rm : eraseSet p [x] = eraseSet (eraseSet q E) [x] := by
        dsimp [p,q]
        rw [eraseComm v.center,eraseComm (u++x::r) E,ur,cutErase nq]
      have h1 := rankBump (endup np E) hp zx
      have h2 := rankBump (endup nq E) xq' zx
      change (eraseSet p [x]).idxOf z ≤ p.idxOf z ∧ p.idxOf z ≤ (eraseSet p [x]).idxOf z + 1 at h1
      rw [rm] at h1
      unfold close at old ⊢
      omega
#print axioms e_covers

omit [DecidableEq α] in
theorem tot_append (f : α → Nat) (a b : List α) :
    total f (a++b) = total f a + total f b := by
  induction a with
  | nil => simp [total]
  | cons x xs ih => simp [total,ih,Nat.add_assoc]


theorem e_count (d : Nat) (v : ANode α) (K : List α) (np : v.center.Nodup)
    (hk : K.length ≤ 9*d) (hd : 0 < d) : (eLabels d v K).length ≤ 315*d*d := by
  let band := fun y => (List.range (34*d+1)).filterMap
    (fun i => v.center[v.center.idxOf y - 17*d + i]?)
  have sub (x : α) (hx : x ∈ eLabels d v K) : x ∈ K.flatMap band := by
    obtain ⟨xp,h⟩ := List.mem_filter.mp hx
    obtain ⟨y,yk,hy⟩ := List.any_eq_true.mp h
    obtain ⟨_,h1,h2⟩ := of_decide_eq_true hy
    refine List.mem_flatMap.mpr ⟨y,yk,List.mem_filterMap.mpr
      ⟨v.center.idxOf x - (v.center.idxOf y - 17*d),List.mem_range.mpr (by omega),?_⟩⟩
    rw [show v.center.idxOf y - 17*d + (v.center.idxOf x - (v.center.idxOf y - 17*d)) =
      v.center.idxOf x by omega]
    obtain ⟨a,b,ab⟩ := List.mem_iff_append.mp xp
    rw [ab] at np ⊢
    rw [pos _ (freshLeft np),List.getElem?_append_right (by omega)]
    simp
  have empty : eraseSet (eLabels d v K) (K.flatMap band) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    simp [sub x hx]
  have bnd (ks : List α) : (ks.flatMap band).length ≤ ks.length * (34*d+1) := by
    induction ks with
    | nil => simp
    | cons y ys ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
      apply Nat.add_le_add ih
      exact Nat.le_trans (List.length_filterMap_le _ _) (by simp)
  have le := eloss (l := eLabels d v K) (np.sublist List.filter_sublist) (K.flatMap band)
  rw [empty,List.length_nil,Nat.zero_add] at le
  calc
    _ ≤ K.length*(34*d+1) := Nat.le_trans le (bnd K)
    _ ≤ 9*d*(35*d) := Nat.mul_le_mul hk (by omega)
    _ = 315*d*d := by rw [← Nat.mul_assoc,Nat.mul_right_comm 9 d 35]

theorem e_budget (d : Nat) (v : ANode α) (K : List α) (np : v.center.Nodup)
    (hk : K.length ≤ 9*d) (hd : 0 < d) :
    total (fun y : ANode α => (17*d)^y.height) (eList d v K) ≤
    6615*d*d*d*((17*d)^(v.height-1)) := by
  let f := fun y : ANode α => (17*d)^y.height
  let c := (17*d)^(v.height-1)
  have per (x : α) (is : List Nat) :
      total f (is.map (eNode v x)) = is.length * c := by
    induction is with
    | nil => simp [total]
    | cons i is ih =>
      simp only [List.map_cons,total,ih,List.length_cons,Nat.succ_mul]
      exact Nat.add_comm c _
  have aux (xs : List α) :
      total f (xs.flatMap fun x => (ePositions d v x).map (eNode v x))
      ≤ xs.length * (20*d+1) * c := by
    induction xs with
    | nil => simp [total]
    | cons x xs ih =>
      rw [List.flatMap_cons,tot_append,per,List.length_cons,Nat.succ_mul,Nat.add_mul,Nat.add_comm]
      have h : (ePositions d v x).length ≤ 20*d+1 := by
        unfold ePositions
        exact Nat.le_trans (List.length_filter_le _ _) (by simp)
      exact Nat.add_le_add ih (Nat.mul_le_mul_right _ h)
  have h : (eLabels d v K).length*(20*d+1) ≤ 6615*d*d*d := by
    calc
      _ ≤ 315*d*d*(21*d) := Nat.mul_le_mul (e_count d v K np hk hd) (by omega)
      _ = 6615*d*d*d := by
        rw [← Nat.mul_assoc, Nat.mul_right_comm (315*d) d 21,Nat.mul_right_comm 315 d 21]
  unfold eList
  split
  · exact Nat.le_trans (aux _) (Nat.mul_le_mul_right _ h)
  · simp [total]
#print axioms e_count
#print axioms e_budget
end R059


namespace R059
variable {α : Type} [DecidableEq α]
def cNode (v : ANode α) (x : α) (i : Nat) : ANode α :=
  {v with free := v.free.erase x, center := v.center.take i ++ x :: v.center.drop i,
          allowance := v.allowance+1}
def choices (d : Nat) (v : ANode α) (ρ : List α) (x : α) :=
  ((List.range (6*d+1)).map (fun i => (ρ.idxOf x - 3*d)+i)).filter
    (fun i => decide (i ≤ v.center.length ∧ i ≤ ρ.idxOf x + 3*d))
def cList (d : Nat) (v : ANode α) (ρ : List α) :=
  v.free.flatMap fun x => (choices d v ρ x).map (cNode v x)

theorem c_covers {v : ANode α} {γ E H ρ : List α} {x : α} {d : Nat}
    (fit : fits v γ E H) (ng : γ.Nodup) (nc : v.free.Nodup)
    (np : v.center.Nodup) (xc : x ∈ v.free) (xp : x ∉ v.center)
    (xg : x ∈ γ) (near : γ.idxOf x ≤ ρ.idxOf x + d ∧ ρ.idxOf x ≤ γ.idxOf x + d)
    (size : v.free.length + 2*v.extra + v.height ≤ 2*d)
    (allow : v.height ≤ v.allowance) :
    ∃ w ∈ cList d v ρ, fits w γ E H ∧
      w.free.length + 2*w.extra + w.height + 1 =
      v.free.length + 2*v.extra + v.height := by
  rcases fit with ⟨en,el,em,hn,hl,hm,al,disp⟩
  have xe : x ∉ E := fun h => (em x h).1 xc
  have xh : x ∉ H := fun h => xp ((emem ..).mp (hm x h)).1
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp xg
  let S := v.free.erase x ++ E
  have xs : x ∉ S := by
    have hx : x ∉ v.free.erase x := nc.not_mem_erase
    simp [S,hx,xe]
  have same (l : List α) (h : x ∉ l) : eraseSet l (v.free++E) = eraseSet l S := by
    apply List.filter_congr
    intro y hy
    have ne : y ≠ x := by intro e; exact h (e ▸ hy)
    simp [S,List.mem_erase_of_ne ne]
  have ga := freshLeft ng
  have gb : x ∉ b := (List.nodup_cons.mp (List.pairwise_append.mp ng).2.1).1
  have old : eraseSet (a++x::b) (v.free++E) = eraseSet a S ++ eraseSet b S := by
    rw [eapp,same a ga,← same b gb]
    simp [eraseSet,xc]
  rw [old] at disp al
  rw [eapp,two,two,two] at al
  obtain ⟨u,w,uw,ua,wb⟩ := gap _ _ _ _ al.symm
  rw [uw] at np xp
  have xu : x ∉ u := fun h => xp (List.mem_append_left _ h)
  have eq : (eraseSet a (S++H)).length = (eraseSet u (E++H)).length := by rw [ua]
  have l1 := eloss (splitND ng) (S++H)
  have l2 := eloss (splitND np) (E++H)
  have l3 := esmall a (S++H)
  have l4 := esmall u (E++H)
  simp only [S,List.length_append,List.length_erase_of_mem xc] at l1 l2 l3 l4 eq
  rw [pos b ga] at near
  refine ⟨cNode v x u.length, ?_, ?_, ?_⟩
  · apply List.mem_flatMap.mpr
    refine ⟨x,xc,List.mem_map.mpr ⟨u.length,by
      apply List.mem_filter.mpr
      constructor
      · exact List.mem_map.mpr ⟨u.length-(ρ.idxOf x-3*d),List.mem_range.mpr (by omega),by omega⟩
      · rw [uw]; simp; omega,rfl⟩⟩
  · have cen : (cNode v x u.length).center = u++x::w := by
      simp only [cNode,uw,List.take_left,List.drop_left]
    refine ⟨en,el,?_,hn,hl,?_,?_,?_⟩
    · intro y hy
      rw [cen]
      have hp := (em y hy).2
      rw [uw,List.mem_append] at hp
      exact ⟨fun h => (em y hy).1 (List.erase_subset h),by simp; exact hp.imp_right Or.inr⟩
    · rw [cen]
      intro y hy
      have hp := hm y hy
      rw [uw,emem,List.mem_append] at hp
      rw [emem]; simp; exact ⟨hp.1.imp_right Or.inr,hp.2⟩
    · rw [cen]
      change eraseSet (eraseSet (a++x::b) S) H = _
      rw [two,two,eapp,eapp,freshCons _ _ (by simp [xs,xh]),freshCons _ _ (by simp [xe,xh]),ua,wb]
    · rw [cen]
      intro y hy
      have eg : (cNode v x u.length).free ++ E = S := rfl
      rw [eg,eapp,freshCons _ _ xs,eapp,freshCons _ _ xe]
      simp only [cNode]
      by_cases ne : y = x
      · subst y
        have ag : x ∉ eraseSet a S := fun h => ga ((emem ..).mp h).1
        have ug : x ∉ eraseSet u E := fun h => xu ((emem ..).mp h).1
        rw [pos _ ag,pos _ ug]
        have a1 := eloss (endup (splitND ng) S) H
        have a2 := eloss (endup (splitND np) E) H
        have a3 := esmall (eraseSet a S) H
        have a4 := esmall (eraseSet u E) H
        rw [two,ua] at a2
        rw [two] at a1 a3
        rw [two,ua] at a4
        omega
      · rw [uw,eapp] at disp
        rw [eapp,freshCons _ _ xe,List.mem_append,List.mem_cons] at hy
        have hd := disp y (List.mem_append.mpr (hy.imp_right (fun h => h.resolve_left ne)))
        have m1 := bump (eraseSet a S) (eraseSet b S) ne
        have m2 := bump (eraseSet u E) (eraseSet w E) ne
        omega
  · have := List.length_pos_of_mem xc
    simp only [cNode,List.length_erase_of_mem xc]
    omega

theorem c_budget (d : Nat) (v : ANode α) (ρ : List α)
    (hd : 0 < d) (hc : v.free.length ≤ 2*d) :
    total (fun y : ANode α => (17*d)^y.height) (cList d v ρ) ≤
    14*d*d*((17*d)^v.height) := by
  let f := fun y : ANode α => (17*d)^y.height
  have per (x : α) (is : List Nat) :
      total f (is.map (cNode v x)) = is.length * f v := by
    induction is with
    | nil => simp [total]
    | cons i is ih =>
      simp only [List.map_cons,total,ih,List.length_cons,Nat.succ_mul]
      exact Nat.add_comm _ _
  have aux (xs : List α) :
      total f (xs.flatMap fun x => (choices d v ρ x).map (cNode v x))
      ≤ xs.length * (6*d+1) * f v := by
    induction xs with
    | nil => simp [total]
    | cons x xs ih =>
      rw [List.flatMap_cons,tot_append,per,List.length_cons,Nat.succ_mul,Nat.add_mul,Nat.add_comm]
      have h : (choices d v ρ x).length ≤ 6*d+1 := by
        unfold choices
        exact Nat.le_trans (List.length_filter_le _ _) (by simp)
      exact Nat.add_le_add ih (Nat.mul_le_mul_right _ h)
  have h : v.free.length*(6*d+1) ≤ 14*d*d := by
    calc
      _ ≤ 2*d*(7*d) := Nat.mul_le_mul hc (by omega)
      _ = 14*d*d := by rw [← Nat.mul_assoc, Nat.mul_right_comm 2 d 7]
  exact Nat.le_trans (aux v.free) (Nat.mul_le_mul_right _ h)
#print axioms gap
#print axioms c_covers
#print axioms c_budget
end R059


namespace R059
open Ulam59
variable {α : Type} [DecidableEq α]

def degree (v : ANode α) := v.free.length + 2*v.extra + v.height
def raw (d : Nat) (v : ANode α) (ρ K : List α) :=
  aList v ++ bList v K ++ cList d v ρ ++ dList v ++ eList d v K

theorem raw_degree {d : Nat} {v w : ANode α} {ρ K : List α}
    (h : w ∈ raw d v ρ K) :
    degree w + 1 = degree v ∧ w.allowance = v.allowance + 1 := by
  simp only [raw,List.mem_append] at h
  rcases h with (((ha|hb)|hc)|hd)|he
  · unfold aList at ha
    split at ha
    · obtain rfl := List.mem_singleton.mp ha
      refine ⟨?_, rfl⟩
      simp only [degree,aChild]; omega
    · contradiction
  · unfold bList at hb
    split at hb
    · obtain ⟨x,_,rfl⟩ := List.mem_map.mp hb
      refine ⟨?_, rfl⟩
      simp only [degree,bChild,List.length_cons]; omega
    · contradiction
  · obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp hc
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    have := List.length_pos_of_mem hx
    refine ⟨?_, rfl⟩
    simp only [degree,cNode,List.length_erase_of_mem hx]; omega
  · unfold dList at hd
    split at hd
    · obtain rfl := List.mem_singleton.mp hd
      refine ⟨?_, rfl⟩
      simp only [degree,dNode]; omega
    · contradiction
  · unfold eList at he
    split at he
    · obtain ⟨x,_,h⟩ := List.mem_flatMap.mp he
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      refine ⟨?_, rfl⟩
      simp only [degree,eNode]; omega
    · contradiction

def alternatives (d : Nat) (v : ANode α) (γ E H ρ K : List α) : Prop :=
  H.length < v.height ∨ (∃ x ∈ E, x ∈ K) ∨
  (∃ x ∈ v.free ++ E, close (γ.idxOf x) (ρ.idxOf x) d) ∨
  (∃ x ∈ H, ∃ y ∈ K, close (v.center.idxOf x) (v.center.idxOf y) (17*d))

def ready (d : Nat) (v : ANode α) (K : List α) : Prop :=
  v.center.Nodup ∧ degree v ≤ 2*d ∧ K.length ≤ 9*d

structure Setup (d : Nat) (v : ANode α) (γ ρ W K : List α) : Prop where
  good : ready d v K
  ng : γ.Nodup
  nr : ρ.Nodup
  nf : v.free.Nodup
  letters : ∀ x, x ∈ γ ↔ x ∈ v.free ∨ x ∈ v.center
  disjoint : ∀ x ∈ v.free, x ∉ v.center
  same : ∀ x ∈ γ, x ∈ ρ
  wk : ∀ x ∈ W, x ∈ K
  kp : ∀ x ∈ K, x ∈ v.center
  aligned : eraseSet (eraseSet ρ v.free) W = eraseSet v.center W
  wt : W.length ≤ 3*d
  lo : 6*d ≤ v.allowance
  hi : v.allowance ≤ 8*d

theorem raw_cover {v : ANode α} {d : Nat} {γ E H ρ W K : List α}
    (s : Setup d v γ ρ W K) (f : fits v γ E H) (alt : alternatives d v γ E H ρ K) :
    ∃ w ∈ raw d v ρ K, ∃ E' H', fits w γ E' H' := by
  obtain ⟨np,size,_⟩ := s.good
  unfold degree at size
  have lo := s.lo
  have em := f.2.2.1
  have hm := f.2.2.2.2.2.1
  simp only [raw,List.mem_append]
  rcases alt with ha|⟨x,xe,xk⟩|⟨x,hx,near⟩|⟨x,xh,y,yk,near⟩
  · obtain ⟨h,g⟩ := a_covers f ha
    exact ⟨_,.inl (.inl (.inl (.inl h))),_,_,g⟩
  · obtain ⟨h,g⟩ := b_covers f xe xk
    exact ⟨_,.inl (.inl (.inl (.inr h))),_,_,g⟩
  · rcases List.mem_append.mp hx with xf|xe
    · have xg := (s.letters x).mpr (.inl xf)
      obtain ⟨w,h,g,_⟩ := c_covers f s.ng s.nf np xf (s.disjoint x xf) xg near size (by omega)
      exact ⟨w,.inl (.inl (.inr h)),_,_,g⟩
    · by_cases xk : x ∈ K
      · obtain ⟨h,g⟩ := b_covers f xe xk
        exact ⟨_,.inl (.inl (.inl (.inr h))),_,_,g⟩
      have xg := (s.letters x).mpr (.inr (em x xe).2)
      obtain ⟨h,g,_⟩ := d_covers f s.ng s.nr np xe xg (s.same x xg)
        (fun h => xk (s.wk x h)) s.aligned near (by omega) s.wt lo
      exact ⟨_,.inl (.inr h),_,_,g⟩
  · obtain ⟨xp,xe⟩ := (emem ..).mp (hm x xh)
    have xl : x ∈ eraseSet γ (v.free++E) := by
      rw [emem,List.mem_append]
      exact ⟨(s.letters x).mpr (.inr xp),fun h => xe (h.resolve_left (fun h => s.disjoint x h xp))⟩
    obtain ⟨w,h,g,_⟩ := e_covers f s.ng np xh xl yk (s.kp y yk) near (by omega) s.hi (by omega)
    exact ⟨w,.inr h,_,_,g⟩


def mass (d : Nat) (v : ANode α) := (17*d)^v.height

theorem raw_budget {d : Nat} {v : ANode α} (ρ K : List α)
    (hd : 0 < d) (hr : ready d v K) :
    total (mass d) (raw d v ρ K) ≤ 500*d^2 * mass d v := by
  obtain ⟨np,size,hk⟩ := hr
  unfold degree at size
  have ha : total (mass d) (aList v) ≤ 1 * mass d v := by
    rw [Nat.one_mul]
    exact Nat.le_trans (Nat.le_mul_of_pos_right _ (show 0 < 17*d by omega)) (a_budget d v)
  have hb := b_budget d v K hk
  have hc := c_budget d v ρ hd (by omega)
  have ht := d_budget d v
  rw [Nat.mul_comm ((17*d)^v.height) (17*d)] at ht
  have he : total (mass d) (eList d v K) ≤ 390*d*d * mass d v := by
    cases hh : v.height with
    | zero => simp [eList,hh,total]
    | succ k =>
      have b := e_budget d v K np hk hd
      rw [hh,Nat.succ_sub_one] at b
      unfold mass
      rw [hh,Nat.pow_succ]
      apply Nat.le_trans b
      calc
        _ ≤ (390*17)*d*d*d*((17*d)^k) := by
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
            (Nat.mul_le_mul_right _ (by decide))))
        _ = _ := by ac_rfl
  rw [raw,tot_append,tot_append,tot_append,tot_append]
  apply Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ha hb) hc) ht) he)
  change 1 * mass d v + 9*d * mass d v + 14*d*d * mass d v +
    17*d * mass d v + 390*d*d * mass d v ≤ _
  rw [← Nat.add_mul,← Nat.add_mul,← Nat.add_mul,← Nat.add_mul]
  apply Nat.mul_le_mul_right
  have le : d ≤ d*d := Nat.le_mul_of_pos_right _ hd
  rw [Nat.mul_assoc 14,Nat.mul_assoc 390,Nat.pow_two]
  omega

open Classical in
noncomputable def children (F : List α → Prop) (d : Nat)
    (ρ K : ANode α → List α) (v : ANode α) :=
  if ready d v (K v) then
    (raw d v (ρ v) (K v)).filter (fun w => decide (meets F w))
  else []

theorem mem_children {F : List α → Prop} {d : Nat} {ρ K : ANode α → List α}
    {v w : ANode α} :
    w ∈ children F d ρ K v ↔ ready d v (K v) ∧ w ∈ raw d v (ρ v) (K v) ∧ meets F w := by
  classical
  by_cases h : ready d v (K v) <;> simp [children,h]

theorem children_budget (F : List α → Prop) {d : Nat} (hd : 0 < d)
    (ρ K : ANode α → List α) (v : ANode α) :
    total (mass d) (children F d ρ K v) ≤ 500*d^2 * mass d v := by
  have aux (p : ANode α → Bool) (l : List (ANode α)) :
      total (mass d) (l.filter p) ≤ total (mass d) l := by
    induction l with
    | nil => exact Nat.le_refl _
    | cons a l ih =>
      rw [List.filter_cons,total]
      split
      · exact Nat.add_le_add_left ih _
      · exact Nat.le_trans ih (Nat.le_add_left _ _)
  unfold children
  split
  · rename_i hr
    exact Nat.le_trans (aux _ _) (raw_budget _ _ hd hr)
  · exact Nat.zero_le _


theorem choose_actual {F : List α → Prop} {d : Nat} {ρ K : ANode α → List α}
    {v : ANode α} {γ E H W : List α}
    (hf : F γ) (s : Setup d v γ (ρ v) W (K v)) (f : fits v γ E H)
    (alt : alternatives d v γ E H (ρ v) (K v)) :
    ∃ w ∈ children F d ρ K v, degree w + 1 = degree v ∧
      w.allowance = v.allowance + 1 ∧ ∃ E' H', fits w γ E' H' := by
  obtain ⟨w,h,e,j,g⟩ := raw_cover s f alt
  obtain ⟨dec,inc⟩ := raw_degree h
  exact ⟨w,mem_children.mpr ⟨s.good,h,γ,e,j,hf,g⟩,dec,inc,e,j,g⟩

theorem root_fit {root : ANode α} {γ E : List α}
    (en : E.Nodup) (el : E.length = root.extra)
    (em : ∀ x ∈ E, x ∉ root.free ∧ x ∈ root.center)
    (al : eraseSet γ (root.free++E) = eraseSet root.center E) :
    fits root γ E [] := by
  refine ⟨en,el,em,by simp,by simp,by simp,by rw [al],?_⟩
  intro x _
  rw [al]
  omega

inductive AtLevel (ch : ANode α → List (ANode α)) (root : ANode α) :
    Nat → ANode α → Prop where
  | start : AtLevel ch root 0 root
  | next {i v w} : AtLevel ch root i v → w ∈ ch v → AtLevel ch root (i+1) w

theorem from_root {F : List α → Prop} {d s : Nat} (hd : 0 < d)
    (ρ K : ANode α → List α) {root : ANode α} (hr : root.height = 0)
    {γ E : List α} (hf : F γ) (en : E.Nodup) (el : E.length = root.extra)
    (em : ∀ x ∈ E, x ∉ root.free ∧ x ∈ root.center)
    (al : eraseSet γ (root.free++E) = eraseSet root.center E)
    (force : ∀ i v, i < 2*s → AtLevel (children F d ρ K) root i v →
      (∃ e h, fits v γ e h) →
      ∃ W e h, Setup d v γ (ρ v) W (K v) ∧ fits v γ e h ∧
        alternatives d v γ e h (ρ v) (K v)) :
    (∃ w, AtLevel (children F d ρ K) root (2*s) w ∧
      degree w + 2*s = degree root ∧ w.allowance = root.allowance + 2*s ∧
      ∃ e h, fits w γ e h) ∧
    frontierMass (children F d ρ K) (mass d) (2*s) root ≤ (500*d^2)^(2*s) := by
  constructor
  · have step (i : Nat) (hi : i ≤ 2*s) :
        ∃ w, AtLevel (children F d ρ K) root i w ∧
          degree w + i = degree root ∧ w.allowance = root.allowance + i ∧
          ∃ e h, fits w γ e h := by
      induction i with
      | zero => exact ⟨root,.start,rfl,rfl,E,[],root_fit en el em al⟩
      | succ i ih =>
        obtain ⟨v,hv,deg,allow,f⟩ := ih (by omega)
        obtain ⟨W,e,h,st,g,alt⟩ := force i v hi hv f
        obtain ⟨w,hw,dec,inc,fit⟩ := choose_actual hf st g alt
        exact ⟨w,.next hv hw,by omega,by omega,fit⟩
    exact step _ (Nat.le_refl _)
  · exact cover_mass _ ANode.height d s root hr (children_budget F hd ρ K)

#print axioms raw_degree
#print axioms raw_cover
#print axioms children_budget
#print axioms choose_actual
#print axioms from_root
end R059


namespace P007.Bridge
open R059
noncomputable section
variable {n d : ℕ}

def enc (d : ℕ) (u : Node n) : ANode (Fin n) :=
  ⟨u.C.toList,u.pi,u.e,u.h,u.L d⟩

theorem erase_cut (x E : Word n) :
    eraseSet x E = cut E.toFinset x := by
  unfold eraseSet cut
  apply List.filter_congr
  intro a _
  simp

theorem toFits {u : Node n} {x : Word n} {E H : Labels n}
    (sub : E ⊆ Finset.univ \ u.C) (card : E.card = u.e)
    (hs : H ⊆ Finset.univ \ (u.C ∪ E)) (len : H.card ≤ u.h)
    (al : cut H (leftWord u x E) = cut H (rightWord u E))
    (disp : ∀ a ∈ rightWord u E,
      absGap (pos a (leftWord u x E)) (pos a (rightWord u E)) ≤ u.L d) :
    fits (enc d u) x E.toList H.toList := by
  refine ⟨Finset.nodup_toList _,by simpa [enc] using card,?_,Finset.nodup_toList _,
    by simpa [enc] using len,?_⟩
  · intro a ha
    have h := (Finset.mem_sdiff.mp (sub (Finset.mem_toList.mp ha))).2
    simp [enc,u.valid.2,h]
  · dsimp only [enc]
    simp only [erase_cut,List.toFinset_append,Finset.toList_toFinset]
    refine ⟨?_,?_,?_⟩
    · intro a ha
      exact ((cut_order u.valid E).2 a).mpr (Finset.mem_sdiff.mp (hs (Finset.mem_toList.mp ha))).2
    · exact al
    · intro a ha
      have h := disp a ha
      unfold absGap pos leftWord rightWord at h
      omega

theorem memberFits (I : Input n d) {u : Node n} {x : Word n}
    (hx : x ∈ I.F) (hm : Member u d x) :
    ∃ E H : Labels n, fits (enc d u) x E.toList H.toList ∧
      H.card = dist (leftWord u x E) (rightWord u E) := by
  obtain ⟨E,sub,card,len,disp⟩ := hm
  obtain ⟨l,r⟩ := residualOrder I u hx E
  obtain ⟨H,hs,hh,al⟩ := activeWitness l r
  exact ⟨E,H,toFits sub card hs (hh.le.trans len) al disp,hh⟩

def Legal (w : ANode (Fin n)) := w.free.Nodup ∧ OrderOn w.free.toFinset w.center

def pack (u : Node n) (w : ANode (Fin n)) (ok : Legal w) : Node n :=
  ⟨⟨w.free.toFinset,w.center,ok.2⟩,w.extra,w.height,u.depth+1⟩

theorem toMember {u : Node n} {w : ANode (Fin n)} (ok : Legal w)
    {x E H : Word n} (f : fits w x E H) (hl : w.allowance = u.L d + 1) :
    Member (pack u w ok) d x := by
  obtain ⟨ne,el,em,nh,hb,_,al,disp⟩ := f
  refine ⟨E.toFinset,?_,by rw [List.toFinset_card_of_nodup ne]; exact el,?_,?_⟩
  · intro a ha
    have h := (em a (List.mem_toFinset.mp ha)).1
    simp [pack,h]
  · apply le_trans (dle H.toFinset ?_)
    · rw [List.toFinset_card_of_nodup nh]; exact hb
    · simp only [erase_cut,List.toFinset_append] at al
      exact al
  · simp only [erase_cut,List.toFinset_append] at disp
    intro a ha
    obtain ⟨l,r⟩ := disp a ha
    simp only [absGap,pos,leftWord,rightWord,pack,Node.L]
    unfold Node.L at hl
    omega

theorem legal_enc (u : Node n) : Legal (enc d u) :=
  ⟨Finset.nodup_toList _,by simpa [enc] using u.valid⟩

theorem insertPerm (l : Word n) (x : Fin n) (i : ℕ) :
    (l.take i ++ x :: l.drop i).Perm (x :: l) := by
  apply List.Perm.trans List.perm_middle
  rw [List.take_append_drop]

theorem rawLegal {v w : ANode (Fin n)} {ρ K : Word n}
    (ok : Legal v) (h : w ∈ raw d v ρ K) : Legal w := by
  obtain ⟨nf,np,mem⟩ := ok
  simp only [raw,List.mem_append] at h
  rcases h with (((ha|hb)|hc)|hd)|he
  · unfold aList at ha
    split at ha
    · obtain rfl := List.mem_singleton.mp ha
      exact ⟨nf,np,mem⟩
    · contradiction
  · unfold bList at hb
    split at hb
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hb
      have hx' := (List.mem_filter.mp hx).2
      simp at hx'
      refine ⟨List.nodup_cons.mpr ⟨hx'.2,nf⟩,endup np _,?_⟩
      intro a
      simp [bChild,mem,and_comm]
    · contradiction
  · obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp hc
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    have xp : x ∉ v.center := fun hy => (mem x).mp hy (List.mem_toFinset.mpr hx)
    have p := insertPerm v.center x i
    refine ⟨nf.erase x,p.symm.nodup (List.nodup_cons.mpr ⟨xp,np⟩),?_⟩
    intro a
    dsimp only [cNode]
    rw [p.mem_iff,List.mem_cons,mem,List.mem_toFinset,List.mem_toFinset,nf.mem_erase_iff]
    by_cases h : a = x <;> simp [h]
  · unfold dList at hd
    split at hd
    · obtain rfl := List.mem_singleton.mp hd
      exact ⟨nf,np,mem⟩
    · contradiction
  · unfold eList at he
    split at he
    · obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp he
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      have xp := (List.mem_filter.mp hx).1
      have p := cutPerm np xp (List.take_append_drop i (eraseSet v.center [x])).symm
      exact ⟨nf,p.nodup np,fun a => p.mem_iff.symm.trans (mem a)⟩
    · contradiction


theorem rawParam {u : Node n} {w : ANode (Fin n)} {ρ K : Word n}
    (h : w ∈ raw d (enc d u) ρ K) (ok : Legal w) : ParamStep u (pack u w ok) := by
  refine ⟨rfl,?_⟩
  simp only [pack,List.toFinset_card_of_nodup ok.1]
  simp only [raw,List.mem_append] at h
  rcases h with (((ha|hb)|hc)|hd)|he
  · unfold aList at ha
    split at ha
    · obtain rfl := List.mem_singleton.mp ha
      left; simp [aChild,enc] at *; omega
    · contradiction
  · unfold bList at hb
    split at hb
    · obtain ⟨x,_,rfl⟩ := List.mem_map.mp hb
      right; left; simp [bChild,enc] at *; omega
    · contradiction
  · obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp hc
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    have := List.length_pos_of_mem hx
    right; right; left
    simp only [cNode,List.length_erase_of_mem hx]
    simp only [enc,Finset.length_toList] at this ⊢; exact ⟨Nat.sub_add_cancel this,by simp⟩
  · unfold dList at hd
    split at hd
    · obtain rfl := List.mem_singleton.mp hd
      right; right; right; simp [dNode,enc] at *; omega
    · contradiction
  · unfold eList at he
    split at he
    · obtain ⟨x,_,h⟩ := List.mem_flatMap.mp he
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      left; simp [eNode,enc] at *; omega
    · contradiction

def unpack (u : Node n) (w : ANode (Fin n)) : Option (Node n) := by
  classical
  exact if h : Legal w then some (pack u w h) else none

def kids (d : ℕ) (u : Node n) (ρ : Word n) (K : Labels n) :=
  (raw d (enc d u) ρ K.toList).filterMap (unpack u)

theorem kids_param {u v : Node n} {ρ : Word n} {K : Labels n}
    (hv : v ∈ kids d u ρ K) : ParamStep u v := by
  obtain ⟨w,hw,eq⟩ := List.mem_filterMap.mp hv
  have ok := rawLegal (legal_enc u) hw
  simp only [unpack,dif_pos ok,Option.some.injEq] at eq
  exact eq ▸ rawParam hw ok

def weight (d : ℕ) (u : Node n) := (17*d)^u.h

theorem budget (I : Input n d) {u : Node n} (inv : u.inv I)
    (ρ : Word n) {K : Labels n} (hk : K.card ≤ 9*d) :
    total (weight d) (kids d u ρ K) ≤ 500*d^2 * weight d u := by
  have le (l : List (ANode (Fin n))) :
      total (weight d) (l.filterMap (unpack u)) ≤ total (mass d) l := by
    induction l with
    | nil => exact le_rfl
    | cons a l ih =>
      rw [List.filterMap_cons,total]
      by_cases h : Legal a
      · simp only [unpack,dif_pos h] at ih ⊢
        exact Nat.add_le_add (Nat.le_refl (mass d a)) ih
      · simp only [unpack,dif_neg h] at ih ⊢
        exact ih.trans (Nat.le_add_left _ _)
  have sm : degree (enc d u) ≤ 2*d := by
    have := M_le I
    unfold Node.inv Node.m at inv
    simp [degree,enc]; omega
  exact (le _).trans (raw_budget ρ K.toList I.range.1
    (show ready d (enc d u) K.toList from ⟨u.valid.1,sm,by simpa using hk⟩))


def Four (d : ℕ) (u : Node n) (x ρ : Word n) (E H K : Labels n) :=
  H.card < u.h ∨ (∃ a ∈ E, a ∈ K) ∨
    (∃ a ∈ u.C ∪ E, absGap (pos a x) (pos a ρ) ≤ d) ∨
    (∃ a ∈ H, ∃ b ∈ K, absGap (pos a u.pi) (pos b u.pi) ≤ 17*d)

theorem four_alt {u : Node n} {x ρ : Word n} {E H K : Labels n}
    (f : Four d u x ρ E H K) :
    alternatives d (enc d u) x E.toList H.toList ρ K.toList := by
  simp only [alternatives,enc,Finset.length_toList,Finset.mem_toList,List.mem_append]
  unfold Four absGap pos at f
  rcases f with h|h|⟨a,ha,z⟩|⟨a,ha,b,hb,z⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl ⟨a,Finset.mem_union.mp ha,by unfold Ulam59.close; omega⟩))
  · exact .inr (.inr (.inr ⟨a,ha,b,hb,by unfold Ulam59.close; omega⟩))

theorem step (I : Input n d) {u : Node n} (inv : u.inv I)
    {x ρ : Word n} (hx : x ∈ I.F) (hr : ρ ∈ I.F)
    (hm : Member u d x) (hl : u.L d ≤ 8*d)
    {W K : Labels n} (wt : W.card ≤ 3*d) (wk : W ⊆ K)
    (hk : K.card ≤ 9*d) (kp : K ⊆ Finset.univ \ u.C)
    (al : cut W (cut u.C ρ) = cut W u.pi)
    (force : ∀ E H : Labels n, fits (enc d u) x E.toList H.toList →
      H.card = dist (leftWord u x E) (rightWord u E) → Four d u x ρ E H K) :
    ∃ v ∈ kids d u ρ K, Member v d x ∧ ParamStep u v ∧ v.inv I ∧ v.L d = u.L d + 1 := by
  obtain ⟨E,H,f,minH⟩ := memberFits I hx hm
  have sm : degree (enc d u) ≤ 2*d := by
    have := M_le I
    unfold Node.inv Node.m at inv
    simp [degree,enc]; omega
  have st : Setup d (enc d u) x ρ W.toList K.toList := by
    refine ⟨⟨u.valid.1,sm,by simpa using hk⟩,(I.perm x hx).1,(I.perm ρ hr).1,
      Finset.nodup_toList _,?_,?_,?_,?_,?_,?_,by simpa using wt,?_,hl⟩
    · intro a
      simp [enc,(I.perm x hx).2,u.valid.2]; exact Classical.em _
    · intro a ha
      exact fun h => (u.valid.2 a).mp h (Finset.mem_toList.mp ha)
    · intro a _
      simp [(I.perm ρ hr).2]
    · intro a ha
      exact Finset.mem_toList.mpr (wk (Finset.mem_toList.mp ha))
    · intro a ha
      exact (u.valid.2 a).mpr (Finset.mem_sdiff.mp (kp (Finset.mem_toList.mp ha))).2
    · simpa only [enc,erase_cut,Finset.toList_toFinset] using al
    · exact Nat.le_add_right _ _
  obtain ⟨w,hw,e,h,g⟩ := raw_cover st f (four_alt (force E H f minH))
  have ok := rawLegal (legal_enc u) hw
  have ps := rawParam hw ok
  refine ⟨pack u w ok,List.mem_filterMap.mpr ⟨w,hw,by simp [unpack,ok]⟩,
    toMember ok g (raw_degree hw).2,ps,propagate I inv ps⟩

theorem common_step (I : Input n d) {u : Node n} (inv : u.inv I)
    {s : ℕ} (hs : M I = d+s) (hl : u.depth < 2*s)
    {x₀ : Word n} (hx₀ : x₀ ∈ I.F) (hm₀ : Member u d x₀) :
    ∃ ρ ∈ I.F, ∃ W : Labels n, W ⊆ Finset.univ \ u.C ∧
      W.card = value u.toCenter ρ ∧ cut W (cut u.C ρ) = cut W u.pi ∧
      (∀ y ∈ I.F, value u.toCenter y ≤ W.card) ∧
      d < u.C.card + u.e + u.h + W.card ∧
      ∀ K : Labels n, W ⊆ K → K.card ≤ 9*d → K ⊆ Finset.univ \ u.C →
        total (weight d) (kids d u ρ K) ≤ 500*d^2 * weight d u ∧
        (∀ v ∈ kids d u ρ K, ParamStep u v ∧ v.inv I ∧ v.L d = u.L d + 1) ∧
        ∀ x ∈ I.F, Member u d x →
          (∀ E H : Labels n, fits (enc d u) x E.toList H.toList →
            H.card = dist (leftWord u x E) (rightWord u E) → Four d u x ρ E H K) →
          ∃ v ∈ kids d u ρ K, Member v d x := by
  obtain ⟨ρ,hr,hc⟩ := comparison I u inv s hs hl hx₀ hm₀
  have hp : OrderOn u.C (cut u.C ρ) := by simpa using cut_order (I.perm ρ hr) u.C
  obtain ⟨W,sub,eq,al⟩ := activeWitness hp u.valid
  obtain ⟨mx,_,_,wt,lim,_,_,_,gt⟩ := hc W.card eq
  refine ⟨ρ,hr,W,sub,eq,al,mx,gt,?_⟩
  intro K wk hk kp
  refine ⟨budget I inv ρ hk,?_,?_⟩
  · intro v hv
    exact ⟨kids_param hv,propagate I inv (kids_param hv)⟩
  · intro x hx hm f
    obtain ⟨v,hv,g,_⟩ := step I inv hx hr hm lim wt wk hk kp al f
    exact ⟨v,hv,g⟩
end
end P007.Bridge
#print axioms P007.Bridge.memberFits
#print axioms P007.Bridge.toMember
#print axioms P007.Bridge.rawLegal
#print axioms P007.Bridge.kids_param
#print axioms P007.Bridge.budget
#print axioms P007.Bridge.step
#print axioms P007.Bridge.common_step

namespace R059
def atLeaf (children : α → List α) (P : α → Prop) : Nat → α → Prop
  | 0, v => P v
  | k+1, v => ∃ u ∈ children v, atLeaf children P k u

theorem path_and_mass (children : α → List α) (P : α → Prop) (w : α → Nat)
    (B k : Nat) (v : α) (hv : P v)
    (depth : α → Nat) (limit : Nat) (room : depth v + k ≤ limit)
    (step : ∀ x, P x → depth x < limit → ∃ y ∈ children x, P y ∧ depth y = depth x + 1)
    (budget : ∀ x, total w (children x) ≤ B*w x) :
    atLeaf children P k v ∧ frontierMass children w k v ≤ B^k*w v := by
  refine ⟨?_, frontier_bound children w B budget k v⟩
  induction k generalizing v with
  | zero => exact hv
  | succ k ih =>
    obtain ⟨y,hy,py,dy⟩ := step v hv (by omega)
    exact ⟨y,hy,ih y py (by omega)⟩

#print axioms path_and_mass
end R059


namespace P007.Bridge
noncomputable section
open R059 Classical
variable {n d s : ℕ}

def Live (I : Input n d) (s : ℕ) (u : Node n) :=
  u.inv I ∧ u.depth < 2*s ∧ ∃ x ∈ I.F, Member u d x

-- This is the ONLY remaining branch-selection hypothesis.
-- It refers to parent data only. The same K must work for all x.
def Force (I : Input n d) (s : ℕ) : Prop :=
  ∀ u : Node n, Live I s u → ∀ ρ ∈ I.F, ∀ W : Labels n,
    W ⊆ Finset.univ \ u.C → W.card = value u.toCenter ρ →
    cut W (cut u.C ρ) = cut W u.pi →
    (∀ y ∈ I.F, value u.toCenter y ≤ W.card) →
    d < u.C.card + u.e + u.h + W.card →
    ∃ K : Labels n, W ⊆ K ∧ K.card ≤ 9*d ∧ K ⊆ Finset.univ \ u.C ∧
      ∀ x ∈ I.F, Member u d x → ∀ E H : Labels n,
        fits (enc d u) x E.toList H.toList →
        H.card = dist (leftWord u x E) (rightWord u E) →
        Four d u x ρ E H K

def Plan (I : Input n d) (u : Node n) (l : List (Node n)) : Prop :=
  (∃ ρ ∈ I.F, ∃ K : Labels n, K.card ≤ 9*d ∧ l = kids d u ρ K) ∧
  total (weight d) l ≤ 500*d^2 * weight d u ∧
  (∀ v ∈ l, ParamStep u v ∧ v.inv I ∧ v.L d = u.L d + 1) ∧
  ∀ x ∈ I.F, Member u d x → ∃ v ∈ l, Member v d x

theorem plan_exists (I : Input n d) (hs : M I = d+s) (force : Force I s)
    {u : Node n} (live : Live I s u) : ∃ l, Plan I u l := by
  obtain ⟨x,hx,hm⟩ := live.2.2
  obtain ⟨ρ,hr,W,sub,len,al,mx,gt,stepK⟩ := common_step I live.1 hs live.2.1 hx hm
  obtain ⟨K,wk,hk,kp,f⟩ := force u live ρ hr W sub len al mx gt
  obtain ⟨b,p,c⟩ := stepK K wk hk kp
  exact ⟨kids d u ρ K,⟨ρ,hr,K,hk,rfl⟩,b,p,fun y hy m => c y hy m (f y hy m)⟩

def branch (I : Input n d) (hs : M I = d+s) (force : Force I s) (u : Node n) :=
  if h : Live I s u then (plan_exists I hs force h).choose else []

variable (I : Input n d) (hs : M I = d+s) (force : Force I s)

theorem chosen {u : Node n} (live : Live I s u) : Plan I u (branch I hs force u) := by
  rw [branch,dif_pos live]
  exact (plan_exists I hs force live).choose_spec

theorem branch_budget (u : Node n) :
    total (weight d) (branch I hs force u) ≤ 500*d^2 * weight d u := by
  by_cases live : Live I s u
  · exact (chosen I hs force live).2.1
  · rw [branch,dif_neg live]; exact Nat.zero_le _

theorem branch_param {u v : Node n} (hv : v ∈ branch I hs force u) :
    ParamStep u v ∧ v.inv I ∧ v.m+1 = u.m ∧ v.L d = u.L d+1 := by
  by_cases live : Live I s u
  · obtain ⟨p,inv,l⟩ := (chosen I hs force live).2.2.1 v hv
    have hu := live.1
    have dep := p.1
    unfold Node.inv at hu inv
    exact ⟨p,inv,by omega,l⟩
  · rw [branch,dif_neg live] at hv
    contradiction

theorem branch_step {x : Word n} (hx : x ∈ I.F) (u : Node n)
    (p : u.inv I ∧ Member u d x) (hl : u.depth < 2*s) :
    ∃ v ∈ branch I hs force u, (v.inv I ∧ Member v d x) ∧ v.depth = u.depth+1 := by
  have live : Live I s u := ⟨p.1,hl,x,hx,p.2⟩
  obtain ⟨v,hv,m⟩ := (chosen I hs force live).2.2.2 x hx p.2
  obtain ⟨ps,inv,_⟩ := branch_param I hs force hv
  exact ⟨v,hv,⟨inv,m⟩,ps.1⟩

theorem root_paths :
    ∃ r : Node n, r.depth = 0 ∧ r.h = 0 ∧ r.inv I ∧
      (∀ x ∈ I.F, atLeaf (branch I hs force) (fun v => v.inv I ∧ Member v d x) (2*s) r) ∧
      frontierMass (branch I hs force) (weight d) (2*s) r ≤ (500*d^2)^(2*s) := by
  obtain ⟨r,dep,rh,inv,_,all⟩ := existsRoot I
  have go (x : Word n) (hx : x ∈ I.F) :=
    path_and_mass (branch I hs force) (fun v => v.inv I ∧ Member v d x)
      (weight d) (500*d^2) (2*s) r ⟨inv,all x hx⟩ Node.depth (2*s)
      (by omega) (branch_step I hs force hx) (branch_budget I hs force)
  obtain ⟨x,hx⟩ := I.ne
  exact ⟨r,dep,rh,inv,fun y hy => (go y hy).1,by simpa [weight,rh] using (go x hx).2⟩


def leaves (ch : Node n → List (Node n)) : ℕ → Node n → List (Node n)
  | 0, u => [u]
  | k+1, u => (ch u).flatMap (leaves ch k)

theorem leaf_mass (ch : Node n → List (Node n)) (w : Node n → ℕ)
    (k : ℕ) (r : Node n) :
    total w (leaves ch k r) = frontierMass ch w k r := by
  induction k generalizing r with
  | zero => simp [leaves,total,frontierMass]
  | succ k ih =>
    rw [leaves,frontierMass]
    generalize ch r = l
    induction l with
    | nil => rfl
    | cons a l h =>
      rw [List.flatMap_cons,tot_append,ih,h,total]

theorem leaf_exists (ch : Node n → List (Node n)) (P : Node n → Prop)
    (k : ℕ) (r : Node n) (h : atLeaf ch P k r) :
    ∃ u ∈ leaves ch k r, P u := by
  induction k generalizing r with
  | zero => exact ⟨r,by simp [leaves],h⟩
  | succ k ih =>
    obtain ⟨v,hv,p⟩ := h
    obtain ⟨u,hu,pu⟩ := ih v p
    exact ⟨u,List.mem_flatMap.mpr ⟨v,hv,hu⟩,pu⟩

theorem leaf_inv (k : ℕ) (r : Node n) (inv : r.inv I) {u : Node n}
    (hu : u ∈ leaves (branch I hs force) k r) : u.inv I ∧ u.depth = r.depth + k := by
  induction k generalizing r with
  | zero =>
    simp only [leaves,List.mem_singleton] at hu
    subst u
    exact ⟨inv,rfl⟩
  | succ k ih =>
    rw [leaves] at hu
    obtain ⟨v,hv,h⟩ := List.mem_flatMap.mp hu
    obtain ⟨ps,vi,_⟩ := branch_param I hs force hv
    obtain ⟨ui,ud⟩ := ih v vi h
    have vd := ps.1
    exact ⟨ui,by omega⟩

theorem actual_frontier :
    ∃ r : Node n, r.depth = 0 ∧ r.h = 0 ∧ r.inv I ∧
      let vs := leaves (branch I hs force) (2*s) r
      (∀ u ∈ vs, u.inv I ∧ u.depth = 2*s ∧ u.m = d-s ∧ u.L d ≤ 8*d) ∧
      (∀ x ∈ I.F, ∃ u ∈ vs, Member u d x) ∧
      total (weight d) vs ≤ (500*d^2)^(2*s) := by
  obtain ⟨r,dep,rh,inv,paths,mass⟩ := root_paths I hs force
  refine ⟨r,dep,rh,inv,?_,?_,?_⟩
  · intro u hu
    obtain ⟨vi,vd⟩ := leaf_inv I hs force (2*s) r inv hu
    rw [dep,Nat.zero_add] at vd
    exact ⟨vi,vd,terminal I hs u vi vd⟩
  · intro x hx
    obtain ⟨v,hv,_,mem⟩ := leaf_exists _ _ _ _ (paths x hx)
    exact ⟨v,hv,mem⟩
  · rw [leaf_mass]; exact mass
end
end P007.Bridge
#print axioms P007.Bridge.plan_exists
#print axioms P007.Bridge.branch_param
#print axioms P007.Bridge.branch_budget
#print axioms P007.Bridge.branch_step
#print axioms P007.Bridge.root_paths
#print axioms P007.Bridge.actual_frontier
