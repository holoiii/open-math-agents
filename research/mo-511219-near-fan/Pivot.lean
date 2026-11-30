import OMAStatements.S_mo_511219
namespace AssocPivot
open OMA.S_mo_511219

/-- Inserting a spoke by a single exchange can only remove a diagonal between
two vertices that were already joined to its center. Perimeter edges are implicit. -/
theorem pivot_endpoints {n : ℕ} [NeZero n] (U V : Tri n) (a b c : Fin n)
    (old : (a,b) ∈ U.val) (new : (0,c) ∈ V.val) (fresh : (0,c) ∉ U.val)
    (keep : ∀ d ∈ U.val, d ≠ (a,b) → d ∈ V.val) :
    (0 < a ∧ a < c ∧ c < b) ∧
    (IsDiag n (0,a) → (0,a) ∈ U.val) ∧ (IsDiag n (0,b) → (0,b) ∈ U.val) := by
  obtain ⟨w,hw,hcross⟩ := U.property.2.2 _ (V.property.1 _ new) fresh
  have hw' : w = (a,b) := by
    by_contra neq
    exact V.property.2.1 _ new _ (keep _ hw neq) hcross
  subst w
  have inside : 0 < a ∧ a < c ∧ c < b := by
    rcases hcross with h | h
    · exact h
    · exact (Fin.not_lt_zero _ h.1).elim
  refine ⟨inside, ?_, ?_⟩
  · intro valid
    by_contra absent
    obtain ⟨⟨i,j⟩,hm,hc⟩ := U.property.2.2 _ valid absent
    have between : 0 < i ∧ i < a ∧ a < j := by
      rcases hc with h|h
      · exact h
      · exact (Fin.not_lt_zero _ h.1).elim
    have neq : (i,j) ≠ (a,b) := fun z => (ne_of_lt between.2.1) (congrArg Prod.fst z)
    have no := V.property.2.1 _ new _ (keep _ hm neq)
    have le : j ≤ c := by
      by_contra! h
      exact no (Or.inl ⟨between.1, lt_trans between.2.1 inside.2.1, h⟩)
    exact U.property.2.1 _ hm _ old (Or.inl ⟨between.2.1,between.2.2,lt_of_le_of_lt le inside.2.2⟩)
  · intro valid
    by_contra absent
    obtain ⟨⟨i,j⟩,hm,hc⟩ := U.property.2.2 _ valid absent
    have between : 0 < i ∧ i < b ∧ b < j := by
      rcases hc with h|h
      · exact h
      · exact (Fin.not_lt_zero _ h.1).elim
    have neq : (i,j) ≠ (a,b) := fun z => (ne_of_gt between.2.2) (congrArg Prod.snd z)
    have no := V.property.2.1 _ new _ (keep _ hm neq)
    have le : c ≤ i := by
      by_contra! h
      exact no (Or.inl ⟨between.1,h, lt_trans inside.2.2 between.2.2⟩)
    exact U.property.2.1 _ old _ hm (Or.inl ⟨lt_of_lt_of_le inside.2.1 le,between.2.1,between.2.2⟩)

end AssocPivot
