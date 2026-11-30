import fan.Distance
import Ear
import Potential

namespace AssociaPartner
open OMA.S_mo_511219 AssociaPurity AssociaFan AssocPivot Finset
open scoped Classical

theorem parent_triangle {n} (T : Tri n) {l r a b : Fin n}
    (ear : (l,r) ∈ T.val) (ab : Present T a b) (al : a ≤ l) (rb : r ≤ b)
    (diff : (a,b) ≠ (l,r)) :
    (∃ x<l, Present T x l ∧ Present T x r) ∨ (∃ x, r<x ∧ Present T l x ∧ Present T r x) := by
  have gap := (T.prop.1 _ ear).1
  change l.val+2 ≤ r.val at gap
  obtain ⟨p,ap,pb,lp,rp⟩ := split_point T ab (by
    simp only [Fin.le_def] at al rb;omega)
  by_cases left : p≤l
  · by_cases eq : (p,b)=(l,r)
    · have ⟨hp,hb⟩ := Prod.mk.inj eq
      subst p;subst b;exact Or.inl ⟨a,ap,lp,ab⟩
    · exact parent_triangle T ear rp left rb eq
  by_cases right : r≤p
  · by_cases eq : (a,p)=(l,r)
    · have ⟨ha,hp⟩ := Prod.mk.inj eq
      subst a;subst p;exact Or.inr ⟨b,pb,ab,rp⟩
    · exact parent_triangle T ear lp al right eq
  have c1 := compat lp (.inl ear)
  have c2 := compat rp (.inl ear)
  apply False.elim
  apply diff
  apply Prod.ext <;> dsimp <;> apply le_antisymm <;> grind
termination_by b.val-a.val
decreasing_by all_goals simp only [Fin.lt_def,Fin.le_def] at *;omega

private theorem noCross {n} {T : Tri n} {z : Fin n × Fin n} (hz : z ∈ T.val) {a b}
    (p : Present T a b) : ¬Crosses z (a,b) := by
  rcases z with ⟨x,y⟩
  have h := compat (.inl hz) p
  exact fun c => c.elim h.1 h.2

private theorem same_incident {n} {j : Fin n} {d f : Fin n × Fin n}
    (_hd : IsDiag n d) (_hf : IsDiag n f) (i : incident j d) (k : incident j f) : ¬Crosses d f := by
  dsimp [IsDiag,incident,Crosses] at *
  simp only [Fin.ext_iff, Fin.lt_def] at *
  omega

def partnerRel {n} (l r : Fin n) (U V : Tri n) (d : Fin n × Fin n) : Prop :=
  V.val = insert d (U.val.erase (l,r))

theorem exists_partner {n} [NeZero n] (hn : 3 ≤ n) (T : Tri n) (j l r : Fin n)
    (hl : l.val+1=j.val) (hr : j.val+1=r.val) (sp : IsDiag n (0,j)) (ear : (l,r) ∈ T.val) :
    ∃ d : Fin n × Fin n, incident j d ∧ IsDiag n d ∧ ∃ V : Tri n, partnerRel l r T V d := by
  let last : Fin n := ⟨n-1,by omega⟩
  have ab : Present T 0 last := Or.inr (Or.inr ⟨rfl,by dsimp [last];omega,by change 0 < n-1;omega⟩)
  have jpos : 2≤j.val := sp.1
  have diff : ((0:Fin n),last)≠(l,r) := by
    intro h
    have he := congrArg (fun d : Fin n × Fin n => d.1.val) h
    change 0=l.val at he;omega
  have h := parent_triangle T ear ab (Fin.zero_le _) (by change r.val ≤ n-1;omega) diff
  have pure (V : Tri n) : V.val.card=T.val.card := by rw [triangulation_card hn T,triangulation_card hn V]
  rcases h with ⟨x,hx,hxl,hxr⟩|⟨x,hx,hlx,hrx⟩
  · let d := (x,j)
    have valid : IsDiag n d := by
      change x.val+2 ≤ j.val ∧ ¬(x.val=0 ∧ j.val+1=n)
      have := r.isLt
      change x.val<l.val at hx
      omega
    have inc : incident j d := Or.inr rfl
    refine ⟨d,inc,valid,exchange _ _ _ pure ear valid ((crosses_ear_iff _ _ _ hl hr _ valid).mpr inc).symm ?_⟩
    intro z hz hit
    have h₁ := noCross hz hxl
    have h₂ := noCross hz hxr
    have h₃ := T.prop.2.1 _ hz _ ear
    have e := (T.prop.1 _ hz).1
    change Crosses (x,j) z at hit
    simp only [Crosses,Fin.lt_def] at h₁ h₂ h₃ hit
    change x.val<l.val at hx
    apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
  · let d := (j,x)
    have valid : IsDiag n d := by
      change j.val+2 ≤ x.val ∧ ¬(j.val=0 ∧ x.val+1=n)
      change r.val<x.val at hx
      omega
    have inc : incident j d := Or.inl rfl
    refine ⟨d,inc,valid,exchange _ _ _ pure ear valid ((crosses_ear_iff _ _ _ hl hr _ valid).mpr inc).symm ?_⟩
    intro z hz hit
    have h₁ := noCross hz hlx
    have h₂ := noCross hz hrx
    have h₃ := T.prop.2.1 _ hz _ ear
    have e := (T.prop.1 _ hz).1
    change Crosses (j,x) z at hit
    simp only [Crosses,Fin.lt_def] at h₁ h₂ h₃ hit
    change r.val<x.val at hx
    apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega

private theorem unique_partner {n} {j l r : Fin n} (T V W : Tri n)
    {d f : Fin n × Fin n} (inc : incident j d) (inc' : incident j f)
    (rel : partnerRel l r T V d) (rel' : partnerRel l r T W f)
    (fresh : d ∉ T.val) : d=f ∧ V=W := by
  have dV : d ∈ V.val := rel ▸ mem_insert_self ..
  have fW : f ∈ W.val := rel' ▸ mem_insert_self ..
  have dW : d ∈ W.val := by
    by_contra miss
    obtain ⟨z,hz,hc⟩ := W.prop.2.2 d (V.prop.1 _ dV) miss
    rw [show W.val=_ from rel'] at hz
    rcases mem_insert.mp hz with rfl|hz
    · exact same_incident (V.prop.1 _ dV) (W.prop.1 _ fW) inc inc' hc
    · exact V.prop.2.1 d dV _ (rel ▸ mem_insert_of_mem hz) hc
  rw [show W.val=_ from rel'] at dW
  have eq : d=f := (mem_insert.mp dW).resolve_right (fun h => fresh (mem_of_mem_erase h))
  exact ⟨eq,Subtype.ext (rel.trans (eq ▸ rel'.symm))⟩

private theorem undo_swap {α : Type*} [DecidableEq α] (S : Finset α) {a b : α}
    (ha : a ∈ S) (hb : b ∉ S) : insert a ((insert b (S.erase a)).erase b) = S := by
  have no : b ∉ S.erase a := fun h => hb (mem_of_mem_erase h)
  rw [erase_insert no,insert_erase ha]

def unmarkedEar {n} [NeZero n] (j l r : Fin n) (T : Tri n) : Prop :=
  (l,r) ∈ T.val ∧ ¬∃ V : Tri n, partnerRel l r T V (0,j)

def oblique {n} [NeZero n] (j : Fin n) (U : Tri n) : Prop :=
  (0,j) ∉ U.val ∧ (U.val.filter (incident j)).card = 1

private theorem after_pair {n} [NeZero n] {T V : Tri n} {j l r : Fin n}
    (hl : l.val+1=j.val) (hr : j.val+1=r.val) (sp : IsDiag n (0,j))
    (dg : IsDiag n (l,r)) (ear : (l,r) ∈ T.val) {d : Fin n × Fin n}
    (inc : incident j d) (rel : partnerRel l r T V d) (neq : d ≠ (0,j)) :
    oblique j V ∧ (nonspokes T).card = (nonspokes V).card := by
  have none := (ear_mem_iff T j l r hl hr dg).mp ear
  have fresh : d ∉ T.val := fun hm => none d hm inc
  have only : V.val.filter (incident j) = {d} := by
    ext x
    rw [show V.val = _ from rel,mem_filter,mem_insert,mem_singleton]
    constructor
    · rintro ⟨hx,hinc⟩
      exact hx.resolve_right (fun he => none x (mem_of_mem_erase he) hinc)
    · rintro rfl; exact ⟨Or.inl rfl,inc⟩
  have noSp : (0,j) ∉ V.val := fun h => neq ((mem_singleton.mp
    (show (0,j) ∈ ({d} : Finset _) from only ▸ mem_filter.mpr ⟨h,Or.inr rfl⟩)).symm)
  have jpos : 2 ≤ j.val := sp.1
  have lpos : l.val ≠ 0 := by omega
  have dpos : d.1.val ≠ 0 := by
    intro z
    rcases inc with hin|hin
    · rw [hin] at z;omega
    · exact neq (Prod.ext (Fin.ext z) hin)
  have h := filter_exchange T.val ear fresh (fun e => e.1.val ≠ 0)
  change _ + (if l.val ≠ 0 then 1 else 0) = _ + (if d.1.val ≠ 0 then 1 else 0) at h
  rw [←show V.val=_ from rel,if_pos lpos,if_pos dpos] at h
  refine ⟨⟨noSp,by rw [only,card_singleton]⟩,?_⟩
  unfold nonspokes
  omega

private theorem from_oblique {n} [NeZero n] (hn : 3 ≤ n)
    (j l r : Fin n) (hl : l.val+1=j.val) (hr : j.val+1=r.val)
    (dg : IsDiag n (l,r)) (V : Tri n) (ob : oblique j V) :
    ∃ T : Tri n, unmarkedEar j l r T ∧ ∃ d, incident j d ∧ partnerRel l r T V d := by
  obtain ⟨d,hd,unique⟩ := card_eq_one_iff_existsUnique.mp ob.2
  obtain ⟨mem,inc⟩ := mem_filter.mp hd
  have no : (l,r) ∉ V.val := fun he => (ear_mem_iff V j l r hl hr dg).mp he d mem inc
  obtain ⟨T,hT⟩ := unique_incident_flip V j l r hl hr dg (fun S => by
    rw [triangulation_card hn V,triangulation_card hn S]) d mem inc
    (fun e he hi => unique e (mem_filter.mpr ⟨he,hi⟩))
  have rel : partnerRel l r T V d := by
    unfold partnerRel
    rw [hT,undo_swap _ mem no]
  have ear : (l,r) ∈ T.val := hT ▸ mem_insert_self ..
  refine ⟨T,⟨ear,?_⟩,d,inc,rel⟩
  rintro ⟨W,p⟩
  have neq := (unique_partner T V W inc (Or.inr rfl : incident j (0,j)) rel p
    (fun he => (ear_mem_iff T j l r hl hr dg).mp ear _ he inc)).1
  exact ob.1 (neq ▸ mem)

theorem partner_card {n} [NeZero n] (hn : 3 ≤ n) (j l r : Fin n)
    (hl : l.val+1=j.val) (hr : j.val+1=r.val) (sp : IsDiag n (0,j)) (k : ℕ) :
    Set.ncard {T : Tri n | unmarkedEar j l r T ∧ (nonspokes T).card=k} =
    Set.ncard {V : Tri n | oblique j V ∧ (nonspokes V).card=k} := by
  classical
  have dg : IsDiag n (l,r) := by
    have jpos : 2 ≤ j.val := sp.1
    change l.val+2 ≤ r.val ∧ ¬(l.val=0 ∧ r.val+1=n)
    omega
  let pick (T : Tri n) (h : unmarkedEar j l r T) := exists_partner hn T j l r hl hr sp h.1
  let d (T : Tri n) (h : unmarkedEar j l r T) := (pick T h).choose
  let U (T : Tri n) (h : unmarkedEar j l r T) := (pick T h).choose_spec.2.2.choose
  have inc (T) (h : unmarkedEar j l r T) : incident j (d T h) := (pick T h).choose_spec.1
  have rel (T) (h : unmarkedEar j l r T) : partnerRel l r T (U T h) (d T h) :=
    (pick T h).choose_spec.2.2.choose_spec
  have bits (T) (h : unmarkedEar j l r T) :=
    after_pair hl hr sp dg h.1 (inc T h) (rel T h) (fun eq => h.2 ⟨U T h,eq ▸ rel T h⟩)
  apply Set.ncard_congr (fun T ht => U T ht.1)
  · intro T ht
    exact ⟨(bits T ht.1).1,(bits T ht.1).2.symm.trans ht.2⟩
  · intro T S ht hs eq
    let V := U T ht.1
    have e1 := rel T ht.1
    have e2 := rel S hs.1
    have d1 : d T ht.1 ∈ V.val.filter (incident j) :=
      mem_filter.mpr ⟨e1 ▸ mem_insert_self ..,inc T ht.1⟩
    have d2 : d S hs.1 ∈ V.val.filter (incident j) :=
      mem_filter.mpr ⟨by dsimp [V]; rw [eq]; exact e2 ▸ mem_insert_self ..,inc S hs.1⟩
    obtain ⟨z,hz⟩ := card_eq_one.mp (bits T ht.1).1.2
    change V.val.filter _ = _ at hz
    rw [hz,mem_singleton] at d1 d2
    have undoT := undo_swap T.val ht.1.1 (fun hm => (ear_mem_iff T j l r hl hr dg).mp ht.1.1 _ hm (inc T ht.1))
    have undoS := undo_swap S.val hs.1.1 (fun hm => (ear_mem_iff S j l r hl hr dg).mp hs.1.1 _ hm (inc S hs.1))
    rw [←show (U T ht.1).val=_ from e1,eq,d1] at undoT
    rw [←show (U S hs.1).val=_ from e2,d2] at undoS
    exact Subtype.ext (undoT.symm.trans undoS)
  · rintro V ⟨ob,hk⟩
    obtain ⟨T,hT,f,hf,hrel⟩ := from_oblique hn j l r hl hr dg V ob
    have eq := (unique_partner T (U T hT) V (inc T hT) hf (rel T hT) hrel
      (fun hm => (ear_mem_iff T j l r hl hr dg).mp hT.1 _ hm (inc T hT))).2
    exact ⟨T,⟨hT,(bits T hT).2.trans (eq ▸ hk)⟩,eq⟩
theorem split_count {n} [NeZero n] (hn : 3 ≤ n) (j l r : Fin n)
    (hl : l.val+1=j.val) (hr : j.val+1=r.val) (sp : IsDiag n (0,j)) (k : ℕ) :
    Set.ncard {V : Tri n | oblique j V ∧ (nonspokes V).card=k} +
      Set.ncard {T : Tri n | (l,r)∈T.val ∧
        (∃ V : Tri n, V.val=insert (0,j) (T.val.erase (l,r))) ∧ (nonspokes T).card=k} =
      Set.ncard {T : Tri n | (l,r)∈T.val ∧ (nonspokes T).card=k} := by
  classical
  let _ : Finite (Tri n) := inferInstanceAs (Finite {s : Finset (Fin n × Fin n) // IsTriangulation n s})
  rw [←partner_card hn j l r hl hr sp k,←Set.ncard_union_eq]
  · congr 1
    ext T
    simp only [Set.mem_union,Set.mem_ofPred_eq,unmarkedEar,partnerRel]
    tauto
  · apply Set.disjoint_left.mpr
    intro T h₁ h₂
    exact h₁.1.2 h₂.2.1

end AssociaPartner
#print axioms AssociaPartner.split_count
