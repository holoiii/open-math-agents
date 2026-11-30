import Potential
import fan.Distance
namespace AssociaSparse
open OMA.S_mo_511219 Finset

def Exchangeable (n : ℕ) : Prop := ∀ (U : Tri n) (a : Fin n × Fin n), a ∈ U.val →
    ∃ (V : Tri n) (b : Fin n × Fin n), Crosses a b ∧ V.val = insert b (U.val.erase a)

theorem missed_le_length {n} (hn : 3 ≤ n) (T : Tri n) {A B : Tri n}
    (p : (assoc n).Walk A B) : (T.val \ B.val).card ≤ (T.val \ A.val).card + p.length := by
  induction p with
  | nil => simp
  | @cons u v w uv p ih =>
    have sub : T.val \ v.val ⊆ T.val \ u.val ∪ (u.val \ v.val) := by
      intro x hx
      by_cases h : x ∈ u.val
      · exact mem_union_right _ (mem_sdiff.mpr ⟨h,(mem_sdiff.mp hx).2⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,h⟩)
    have bound := (card_le_card sub).trans (card_union_le ..)
    rw [AssociaFan.adj_diff_one hn uv] at bound
    simp only [SimpleGraph.Walk.length_cons]
    omega

theorem prescribe_missing {n} (flips : Exchangeable n) (T : Tri n)
    (S : Finset (Fin n × Fin n)) (sub : S ⊆ T.val) :
    ∃ U : Tri n, ∃ w : (assoc n).Walk T U, w.length = S.card ∧ T.val \ U.val = S := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨T,.nil,rfl,sdiff_self⟩
  | @insert a S fresh ih =>
    obtain ⟨U,w,hw,hS⟩ := ih (fun b hb => sub (mem_insert_of_mem hb))
    have ha : a ∈ T.val := sub (mem_insert_self _ _)
    have present : a ∈ U.val := by
      by_contra no
      exact fresh (hS ▸ mem_sdiff.mpr ⟨ha,no⟩)
    obtain ⟨V,b,hcross,hnew⟩ := flips U a present
    have notT : b ∉ T.val := fun h => T.property.2.1 _ ha _ h hcross
    have notU : b ∉ U.val := fun h => U.property.2.1 _ present _ h hcross
    have adj : (assoc n).Adj U V := by
      constructor
      · intro same
        have hb : b ∈ V.val := by simp [hnew]
        exact notU (same ▸ hb)
      · right
        have dif : V.val \ U.val = {b} := by
          ext z
          simp only [hnew,mem_sdiff,mem_insert,mem_erase,mem_singleton]
          grind
        simp [dif]
    refine ⟨V,w.concat adj,by simp [hw,card_insert_of_notMem fresh],?_⟩
    rw [←hS,hnew]
    ext z
    simp only [mem_sdiff,mem_insert,mem_erase]
    grind

theorem all_shell_lower {n} (hn : 3 ≤ n) (flips : Exchangeable n) (T : Tri n) (k : ℕ) :
    (n-3).choose k ≤ s n T k := by
  classical
  let D := T.val.powersetCard k
  let pick (S : ↥D) := (prescribe_missing flips T S.val (mem_powersetCard.mp S.property).1).choose
  have chosen (S : ↥D) : ∃ w : (assoc n).Walk T (pick S),
      w.length = S.val.card ∧ T.val \ (pick S).val = S.val :=
    (prescribe_missing flips T S.val (mem_powersetCard.mp S.property).1).choose_spec
  let X := {U : Tri n | (assoc n).Reachable T U ∧ (assoc n).dist T U=k}
  have belongs (S : ↥D) : pick S ∈ X := by
    obtain ⟨w,hw,he⟩ := chosen S
    have reach : (assoc n).Reachable T (pick S) := ⟨w⟩
    obtain ⟨p,hp⟩ := reach.exists_walk_length_eq_dist
    have lo := missed_le_length hn T p
    have lower : S.val.card ≤ (assoc n).dist T (pick S) := by simpa [he,hp] using lo
    have up := (assoc n).dist_le w
    exact ⟨reach, (le_antisymm (up.trans_eq hw) lower).trans (mem_powersetCard.mp S.property).2⟩
  let f : ↥D → X := fun S => ⟨pick S,belongs S⟩
  have inj : Function.Injective f := by
    intro A B eq
    have h : pick A = pick B := congrArg Subtype.val eq
    exact Subtype.ext ((chosen A).choose_spec.2.symm.trans
      ((congrArg (fun u : Tri n => T.val \ u.val) h).trans (chosen B).choose_spec.2))
  let : Finite (Tri n) := inferInstanceAs (Finite {u : Finset (Fin n × Fin n) // IsTriangulation n u})
  have num := Nat.card_le_card_of_injective f inj
  have dom : Nat.card ↥D = (n-3).choose k := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe,Finset.card_powersetCard, AssociaPurity.triangulation_card hn T]
  rw [dom] at num
  exact num
end AssociaSparse
