import Ear
import fan.Step
namespace AssocPivot
open OMA.S_mo_511219 Finset AssociaFan

theorem edge_exchange {n} (hn : 3 ≤ n) {U V : Tri n} (adj : (assoc n).Adj U V) :
    ∃ p ∈ U.val, ∃ q ∉ U.val, V.val = insert q (U.val.erase p) := by
  classical
  have card : U.val.card = V.val.card := by rw [AssociaPurity.triangulation_card hn U,AssociaPurity.triangulation_card hn V]
  have eq := Finset.card_sdiff_comm card
  have ord : (U.val \ V.val).card = 1 := by
    rcases (SimpleGraph.fromRel_adj _ _ _).mp adj with ⟨_,h|h⟩
    · exact h
    · exact eq.trans h
  obtain ⟨p,hp⟩ := Finset.card_eq_one.mp ord
  obtain ⟨q,hq⟩ := Finset.card_eq_one.mp (eq.symm.trans ord)
  have pp : p ∈ U.val ∧ p ∉ V.val := mem_sdiff.mp (hp ▸ mem_singleton_self p)
  have qq : q ∈ V.val ∧ q ∉ U.val := mem_sdiff.mp (hq ▸ mem_singleton_self q)
  refine ⟨p,pp.1,q,qq.2,?_⟩
  ext z
  by_cases zp : z=p
  · subst z; simp [pp.2,show p ≠ q from fun e => qq.2 (e ▸ pp.1)]
  by_cases zq : z=q
  · subst z; simp [qq.1]
  have hz : z ∈ V.val ↔ z ∈ U.val := by
    constructor
    · intro h
      by_contra neg
      exact zq (mem_singleton.mp (hq ▸ mem_sdiff.mpr ⟨h,neg⟩))
    · intro h
      by_contra neg
      exact zp (mem_singleton.mp (hp ▸ mem_sdiff.mpr ⟨h,neg⟩))
  simp [zp,zq,hz]

theorem filter_exchange {α} [DecidableEq α] (S : Finset α) {p q : α}
    (hp : p ∈ S) (hq : q ∉ S) (P : α → Prop) [DecidablePred P] :
    ((insert q (S.erase p)).filter P).card + (if P p then 1 else 0) =
      (S.filter P).card + (if P q then 1 else 0) := by
  have fresh : q ∉ (S.erase p).filter P := fun h => hq (mem_of_mem_erase (mem_filter.mp h).1)
  have old : P p → p ∈ S.filter P := fun h => mem_filter.mpr ⟨hp,h⟩
  rw [filter_insert,filter_erase]
  have positive : P p → 0 < (S.filter P).card := fun h => card_pos.mpr ⟨p,old h⟩
  by_cases a : P p <;> by_cases b : P q <;> simp [a,b,hq,hp] <;> have := positive a <;> omega

noncomputable def rebate {n} [NeZero n] (j : Fin n) (U : Tri n) : ℕ :=
  if (0,j) ∈ U.val then 0 else 2 - (U.val.filter (incident j)).card

noncomputable def level {n} [NeZero n] (j : Fin n) (U : Tri n) : ℤ :=
  ((nonspokes U).card : ℤ) + 1 - rebate j U

theorem level_edge {n} [NeZero n] (hn : 3 ≤ n) (j : Fin n) (vj : IsDiag n (0,j))
    {U V : Tri n} (adj : (assoc n).Adj U V) : level j U ≤ level j V + 1 := by
  classical
  obtain ⟨⟨a,b⟩,old,⟨z,c⟩,fresh,ex⟩ := edge_exchange hn adj
  have cnt (P : (Fin n × Fin n) → Prop) [DecidablePred P] :
      (V.val.filter P).card + (if P (a,b) then 1 else 0) =
      (U.val.filter P).card + (if P (z,c) then 1 else 0) := by
    rw [ex]; exact filter_exchange _ old fresh P
  have count := cnt (fun e => e.1.val ≠ 0)
  change (nonspokes V).card + (if a.val ≠ 0 then 1 else 0) =
      (nonspokes U).card + (if z.val ≠ 0 then 1 else 0) at count
  have bound (X : Tri n) : rebate j X ≤ 2 := by unfold rebate; split <;> omega
  have boundV := bound V
  unfold level
  by_cases hz : z = 0
  · subst z
    simp at count
    have qmem : (0,c) ∈ V.val := by simp [ex]
    by_cases same : c = j
    · subst c
      have zero : rebate j V = 0 := by simp [rebate,qmem]
      split_ifs at count <;> omega
    · by_cases mem : (0,j) ∈ U.val
      · have neq : (0,j) ≠ (a,b) := by
          obtain ⟨h,-⟩ := pivot_endpoints U V a b c old qmem fresh (by
            intro e he ne; rw [ex]; exact mem_insert_of_mem (mem_erase.mpr ⟨ne,he⟩))
          exact fun e => (ne_of_gt h.1) (congrArg Prod.fst e).symm
        have inV : (0,j) ∈ V.val := by rw [ex]; exact mem_insert_of_mem (mem_erase.mpr ⟨neq,mem⟩)
        simp only [rebate,mem,inV,if_true,Nat.cast_zero,sub_zero]
        split_ifs at count <;> omega
      · have sameCount := spoke_exchange_preserves U V j c a b vj mem old fresh ex same
        have notV : (0,j) ∉ V.val := by simp [ex,mem,Ne.symm same]
        have sameR : rebate j V = rebate j U := by simp [rebate,notV,mem,sameCount]
        split_ifs at count <;> omega
  · have hz0 : z.val ≠ 0 := by simpa using hz
    by_cases ha : a = 0
    · simp [ha,hz0] at count
      omega
    · have ha0 : a.val ≠ 0 := by simpa using ha
      simp [ha0,hz0] at count
      have notp : (0,j) ≠ (a,b) := fun e => ha (congrArg Prod.fst e).symm
      have notq : (0,j) ≠ (z,c) := fun e => hz (congrArg Prod.fst e).symm
      have fixed : (0,j) ∈ V.val ↔ (0,j) ∈ U.val := by simp [ex,notp,notq]
      by_cases center : (0,j) ∈ U.val
      · have mem := fixed.mpr center
        simp [rebate,center,mem,count]
      · have mem : (0,j) ∉ V.val := fun h => center (fixed.mp h)
        have inc := cnt (incident j)
        simp only [rebate,center,mem,if_false]
        split_ifs at inc <;> omega

end AssocPivot
