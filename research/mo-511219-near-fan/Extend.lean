import OMAStatements.S_mo_511219
namespace AssocPivot
open OMA.S_mo_511219 Finset

theorem cross_symm {n} {d e : Fin n × Fin n} (h : Crosses d e) : Crosses e d := h.symm

private theorem cross_irrefl {n} (d : Fin n × Fin n) : ¬ Crosses d d := by
  rintro (h|h) <;> exact (lt_irrefl _ h.1)

/-- Every noncrossing collection of diagonals extends to a maximal one. -/
theorem extend {n : ℕ} (A : Finset (Fin n × Fin n))
    (valid : ∀ d ∈ A, IsDiag n d)
    (nc : ∀ d ∈ A, ∀ e ∈ A, ¬ Crosses d e) :
    ∃ U : Tri n, A ⊆ U.val := by
  classical
  let good (S : Finset (Fin n × Fin n)) := A ⊆ S ∧ (∀ d ∈ S, IsDiag n d) ∧
    ∀ d ∈ S, ∀ e ∈ S, ¬ Crosses d e
  let choices := univ.filter good
  have hm {S} : S ∈ choices ↔ good S := by simp [choices]
  obtain ⟨S,hS,best⟩ := choices.exists_max_image Finset.card ⟨A,hm.mpr ⟨Subset.rfl,valid,nc⟩⟩
  obtain ⟨sub,ok,noncross⟩ := hm.mp hS
  refine ⟨⟨S,ok,noncross,?_⟩,sub⟩
  intro d hd missing
  by_contra! h
  have enlarged : good (insert d S) := by
    refine ⟨sub.trans (subset_insert _ _),?_,?_⟩
    · intro e he
      rcases mem_insert.mp he with rfl | mem
      · exact hd
      · exact ok _ mem
    · intro e he f hf
      rcases mem_insert.mp he with heq | heS <;> rcases mem_insert.mp hf with hfq | hfS
      all_goals try subst e
      all_goals try subst f
      · exact cross_irrefl _
      · exact h _ hfS
      · exact fun z => h _ heS (cross_symm z)
      · exact noncross _ heS _ hfS
  have bound := best _ (hm.mpr enlarged)
  rw [card_insert_of_notMem missing] at bound
  omega

/-- A diagonal crossing exactly one member of a triangulation can replace it,
once the common cardinality of triangulations has been established. -/
theorem exchange {n : ℕ} (U : Tri n) (a b : Fin n × Fin n)
    (pure : ∀ V : Tri n, V.val.card = U.val.card)
    (ha : a ∈ U.val) (hb : IsDiag n b) (cross : Crosses b a)
    (only : ∀ c ∈ U.val, Crosses b c → c = a) :
    ∃ V : Tri n, V.val = insert b (U.val.erase a) := by
  classical
  have notin : b ∉ U.val := fun h => U.property.2.1 _ h _ ha cross
  let S := insert b (U.val.erase a)
  obtain ⟨V,hV⟩ := extend S (by
    intro c hc
    rcases mem_insert.mp hc with rfl | hc
    · exact hb
    · exact U.property.1 _ (mem_of_mem_erase hc)) (by
    intro d hd e he
    rcases mem_insert.mp hd with hdq | hdS <;> rcases mem_insert.mp he with heq | heS
    all_goals try subst d
    all_goals try subst e
    · exact cross_irrefl _
    · exact fun z => (mem_erase.mp heS).1 (only _ (mem_of_mem_erase heS) z)
    · exact fun z => (mem_erase.mp hdS).1 (only _ (mem_of_mem_erase hdS) (cross_symm z))
    · exact U.property.2.1 _ (mem_of_mem_erase hdS) _ (mem_of_mem_erase heS))
  have eq : S.card = U.val.card := by
    simp [S, notin, card_erase_of_mem ha, Nat.sub_add_cancel (card_pos.mpr ⟨_,ha⟩)]
  exact ⟨V, (Finset.eq_of_subset_of_card_le hV (by rw [pure V,eq])).symm⟩

end AssocPivot
