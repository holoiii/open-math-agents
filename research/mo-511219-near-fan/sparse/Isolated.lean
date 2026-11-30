import sparse.Minimal

namespace AssociaSparse
open OMA.S_mo_511219 Finset
open scoped Classical

private theorem walk_missing {n} (hn : 3 ≤ n) {T U : Tri n} (p : (assoc n).Walk T U) :
    (missing T U).card ≤ p.length := by
  simpa [missing_card] using missed_le_length hn T p

private theorem growth_one {n} (hn : 3 ≤ n) (T : Tri n) {U V : Tri n} (h : (assoc n).Adj U V) :
    ((missing T V) \ (missing T U)).card ≤ 1 := by
  let emb : ↥T.val ↪ Fin n × Fin n := ⟨Subtype.val,Subtype.val_injective⟩
  have sub : ((missing T V \ missing T U).map emb) ⊆ U.val \ V.val := by
    intro d hd
    obtain ⟨e,he,rfl⟩ := mem_map.mp hd
    apply mem_sdiff.mpr
    change e.val ∈ U.val ∧ e.val ∉ V.val
    simpa only [mem_sdiff,mem_missing,not_not,and_comm] using he
  rw [← card_map (f:=emb),← AssociaFan.adj_diff_one hn h]
  exact card_le_card sub

theorem tight_prefix {n} (hn : 3 ≤ n) {T U V : Tri n} (p : (assoc n).Walk T U)
    (adj : (assoc n).Adj U V) (eq : (p.concat adj).length = (missing T V).card) :
    p.length=(missing T U).card ∧ missing T U ⊆ missing T V ∧
    (missing T V).card=(missing T U).card+1 := by
  have add := growth_one hn T adj
  have b := walk_missing hn p
  have cc := card_sdiff_add_card_inter (missing T V) (missing T U)
  have bound := card_le_card (inter_subset_right (s₁:=missing T V) (s₂:=missing T U))
  rw [SimpleGraph.Walk.length_concat] at eq
  refine ⟨by omega,?_,by omega⟩
  have e : missing T V ∩ missing T U = missing T U :=
    eq_of_subset_of_card_le inter_subset_right (by omega)
  intro x hx
  exact (mem_inter.mp (e ▸ hx)).1

/-- A tight path can be peeled one diagonal at a time in reverse. -/
theorem tight_last {n} (hn : 3 ≤ n) {T U : Tri n} (h : Tight T U) (hne : U ≠ T) :
    ∃ V : Tri n, Tight T V ∧ (assoc n).Adj V U ∧ missing T V ⊆ missing T U ∧
      (missing T U).card=(missing T V).card+1 := by
  obtain ⟨p,hp⟩ := h
  cases p with
  | nil => exact False.elim (hne rfl)
  | cons adj tail =>
    obtain ⟨V,q,last,eq⟩ := SimpleGraph.Walk.exists_cons_eq_concat adj tail
    rw [eq] at hp
    obtain ⟨hq,ss,sz⟩ := tight_prefix hn q last hp
    exact ⟨V,⟨q,hq⟩,last,ss,sz⟩



private theorem exchange_adj {n : ℕ} {U V : Tri n} {x b : Fin n × Fin n}
    (_hx : x∈U.val) (hb : b∉U.val) (eq : V.val=insert b (U.val.erase x)) :
    (assoc n).Adj U V := by
  have B : b∈V.val := eq ▸ mem_insert_self ..
  have d : V.val \ U.val = {b} := by
    ext z; simp only [eq,mem_sdiff,mem_insert,mem_erase,mem_singleton]; grind
  exact ⟨fun he => hb (he ▸ B),Or.inr (show (V.val \ U.val).card=1 by rw [d,card_singleton])⟩

private theorem exchange_eq {n : ℕ} (hn : 3≤n) {U V : Tri n} {x b : Fin n × Fin n}
    (h : (assoc n).Adj U V) (hx : x ∈ U.val) (nx : x ∉ V.val)
    (hb : b ∈ V.val) (nb : b ∉ U.val) : V.val=insert b (U.val.erase x) := by
  obtain ⟨r,dr⟩ := card_eq_one.mp (AssociaFan.adj_diff_one hn h)
  obtain ⟨s,ds⟩ := card_eq_one.mp (AssociaFan.adj_diff_one hn h.symm)
  have a : x=r := mem_singleton.mp (dr ▸ mem_sdiff.mpr ⟨hx,nx⟩)
  have c : b=s := mem_singleton.mp (ds ▸ mem_sdiff.mpr ⟨hb,nb⟩)
  subst r;subst s
  ext z
  simp only [mem_insert,mem_erase]
  constructor
  · intro hz
    by_cases hu : z∈U.val
    · exact .inr ⟨fun e => nx (e ▸ hz),hu⟩
    · exact .inl (mem_singleton.mp (ds ▸ mem_sdiff.mpr ⟨hz,hu⟩))
  · rintro (rfl|⟨ne,hu⟩)
    · exact hb
    · by_contra nv
      exact ne (mem_singleton.mp (dr ▸ mem_sdiff.mpr ⟨hu,nv⟩))

private theorem undo_exchange {α} [DecidableEq α] {u v : Finset α} {x b : α}
    (hx : x∈u) (hb : b∉u) (e : v=insert b (u.erase x)) : insert x (v.erase b)=u := by
  rw [e,erase_insert (fun h => hb (mem_of_mem_erase h)),insert_erase hx]

private theorem congr_exchange_adj {n : ℕ} (hn : 3 ≤ n) {u v U V : Tri n} {x b : Fin n × Fin n}
    (adj : (assoc n).Adj u v) (_hu : b∈u.val) (hv : b∈v.val) (nu : x∉u.val) (_nv : x∉v.val)
    (eu : U.val=insert x (u.val.erase b)) (ev : V.val=insert x (v.val.erase b)) :
    (assoc n).Adj U V := by
  have eq : U.val \ V.val = u.val \ v.val := by
    ext z
    simp only [eu,ev,mem_sdiff,mem_insert,mem_erase]
    grind
  have sz := AssociaFan.adj_diff_one hn adj
  rw [← eq] at sz
  exact ⟨fun e => by simp [e] at sz, Or.inl sz⟩

private theorem miss_remove {n} (T : Tri n) {U V : Tri n} {x : ↥T.val} {b : Fin n × Fin n}
    (hb : b∉T.val) (eq : V.val=insert x.val (U.val.erase b)) :
    missing T V = (missing T U).erase x := by
  ext y; simp only [mem_missing,eq,mem_insert,mem_erase,not_or,mem_erase,mem_missing]
  have ne : y.val≠b := fun e => hb (e ▸ y.prop)
  have eq' : y.val=x.val ↔ y=x := Subtype.val_inj
  simp [ne,eq']

def PartnerOn {n} (T : Tri n) (S : Finset ↥T.val) (x : ↥T.val) (b : Fin n × Fin n) : Prop :=
  ∀ U : Tri n, missing T U ⊆ insert x S →
    (x.val ∈ U.val ↔ b ∉ U.val) ∧ ∃ V : Tri n, V.val =
      if x.val ∈ U.val then insert b (U.val.erase x.val) else insert x.val (U.val.erase b)

theorem tight_remove {n} (hn : 3≤n) (T : Tri n) (S : Finset ↥T.val) (x : ↥T.val)
    (b : Fin n × Fin n) (notT : b∉T.val) (part : PartnerOn T S x b)
    (U V : Tri n) (tight : Tight T U) (scope : missing T U ⊆ insert x S)
    (away : x.val ∉ U.val) (eq : V.val=insert x.val (U.val.erase b)) : Tight T V := by
  have bu : b∈U.val := by by_contra h; exact away ((part U scope).1.mpr h)
  obtain ⟨P,pt,adj,sub,sz⟩ := tight_last hn tight (fun e => away (e ▸ x.prop))
  have small := sub.trans scope
  by_cases hx : x.val ∈ P.val
  · have fwd := exchange_eq hn adj hx away bu ((part P small).1.mp hx)
    have same : V=P := Subtype.ext (eq.trans (undo_exchange hx ((part P small).1.mp hx) fwd))
    exact same ▸ pt
  · have bp : b∈P.val := by by_contra h;exact hx ((part P small).1.mpr h)
    obtain ⟨Q,qe⟩ := (part P small).2
    rw [if_neg hx] at qe
    obtain ⟨w,hw⟩ := tight_remove hn T S x b notT part P Q pt small hx qe
    have h := congr_exchange_adj hn adj bp bu hx away qe eq
    refine ⟨w.concat h,?_⟩
    rw [SimpleGraph.Walk.length_concat,hw,miss_remove T notT qe,miss_remove T notT eq,
      card_erase_of_mem ((mem_missing ..).mpr hx),card_erase_of_mem ((mem_missing ..).mpr away)]
    have pos := card_pos.mpr (show (missing T P).Nonempty from ⟨x,(mem_missing ..).mpr hx⟩)
    omega
termination_by (missing T U).card



theorem minFiber_insert_of_partner {n} (hn : 3≤n) (T : Tri n) (S : Finset ↥T.val) (x : ↥T.val)
    (fresh : x∉S) (b : Fin n × Fin n) (notT : b∉T.val) (part : PartnerOn T S x b) :
    minFiber T (insert x S) = minFiber T S := by
  classical
  let A := {U : Tri n | missing T U=S ∧ Tight T U}
  let B := {V : Tri n | missing T V=insert x S ∧ Tight T V}
  have forward (U : Tri n) (hU : U∈A) :
      ∃ V : Tri n, V∈B ∧ V.val=insert b (U.val.erase x.val) := by
    obtain ⟨miss,tw⟩ := hU
    have sub : missing T U ⊆ insert x S := miss ▸ subset_insert ..
    have hx : x.val∈U.val := by by_contra h; exact fresh (miss ▸ (mem_missing ..).mpr h)
    obtain ⟨V,eq⟩ := (part U sub).2
    rw [if_pos hx] at eq
    have vs : missing T V=insert x S := by
      ext y
      have nb : y.val ≠ b := fun e => notT (e ▸ y.prop)
      rw [←miss,mem_insert,mem_missing,mem_missing,eq,mem_insert,mem_erase]
      simp only [nb,false_or,not_and]
      grind
    obtain ⟨p,hp⟩ := tw
    refine ⟨V,⟨vs,⟨p.concat (exchange_adj hx ((part U sub).1.mp hx) eq),?_⟩⟩,eq⟩
    rw [SimpleGraph.Walk.length_concat,hp,miss,vs,card_insert_of_notMem fresh]
  let f (U : Tri n) (h : U∈A) := (forward U h).choose
  have bits (U : Tri n) (h : U∈A) := (forward U h).choose_spec
  change B.ncard=A.ncard
  symm
  apply Set.ncard_congr f (fun U h => (bits U h).1)
  · intro U V hU hV same
    have undo (W : Tri n) (hw : W∈A) : insert x.val ((f W hw).val.erase b)=W.val := by
      have ms := hw.1
      have sub : missing T W ⊆ insert x S := ms ▸ subset_insert ..
      have hx : x.val∈W.val := by by_contra h;exact fresh (ms ▸ (mem_missing ..).mpr h)
      exact undo_exchange hx ((part W sub).1.mp hx) (bits W hw).2
    exact Subtype.ext ((undo U hU).symm.trans (same ▸ undo V hV))
  · intro V hV
    obtain ⟨miss,tight⟩ := hV
    have sub : missing T V ⊆ insert x S := miss ▸ Subset.rfl
    have away : x.val∉V.val := (mem_missing ..).mp (miss ▸ mem_insert_self ..)
    have bv : b∈V.val := by by_contra h;exact away ((part V sub).1.mpr h)
    obtain ⟨U,eq⟩ := (part V sub).2
    rw [if_neg away] at eq
    have um : missing T U=S := by rw [miss_remove T notT eq,miss,erase_insert fresh]
    have hU : U∈A := ⟨um,tight_remove hn T S x b notT part V U tight sub away eq⟩
    exact ⟨U,hU,Subtype.ext ((bits U hU).2.trans (undo_exchange bv away eq))⟩

end AssociaSparse
#print axioms AssociaSparse.minFiber_insert_of_partner
