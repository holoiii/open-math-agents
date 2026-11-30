import fan.Step

namespace AssociaFan
open OMA.S_mo_511219 Finset
open scoped Classical

theorem walk_to_fan {n : ℕ} [NeZero n] (T : Tri n) :
    ∃ p : (assoc n).Walk T (theFan n), p.length = (nonspokes T).card := by
  classical
  by_cases eq : T = theFan n
  · subst T
    refine ⟨.nil,?_⟩
    rw [(empty_iff_fan _).mpr rfl]
    rfl
  · obtain ⟨U,a,b,j,adj,hmem,_,hns⟩ := step T eq
    have dec : (nonspokes U).card + 1 = (nonspokes T).card := by
      rw [hns,card_erase_of_mem hmem]
      have pos := card_pos.mpr ⟨_,hmem⟩
      omega
    obtain ⟨p,hp⟩ := walk_to_fan U
    exact ⟨p.cons adj,by simp [hp,dec]⟩
termination_by (nonspokes T).card
decreasing_by omega

theorem adj_diff_one {n : ℕ} (hn : 3 ≤ n) {T U : Tri n} (adj : (assoc n).Adj T U) :
    (T.val \ U.val).card = 1 := by
  rcases adj.2 with h|h
  · exact h
  · exact (Finset.card_sdiff_comm (by rw [AssociaPurity.triangulation_card hn T,AssociaPurity.triangulation_card hn U])).trans h

theorem nonspokes_le_of_adj {n : ℕ} (hn : 3 ≤ n) {T U : Tri n} (adj : (assoc n).Adj T U) :
    (nonspokes T).card ≤ (nonspokes U).card + 1 := by
  have part : nonspokes T ⊆ nonspokes U ∪ (T.val \ U.val) := by
    intro e he
    obtain ⟨hT,hz⟩ := mem_filter.mp he
    by_cases hu : e ∈ U.val
    · exact mem_union_left _ (mem_filter.mpr ⟨hu,hz⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hT,hu⟩)
  exact (card_le_card part).trans ((card_union_le ..).trans_eq (by rw [adj_diff_one hn adj]))

theorem dist_to_fan {n : ℕ} [NeZero n] (hn : 3 ≤ n) (T : Tri n) :
    (assoc n).dist T (theFan n) = (nonspokes T).card := by
  obtain ⟨p,hp⟩ := walk_to_fan T
  apply le_antisymm ((assoc n).dist_le p |>.trans_eq hp)
  have lower {A B : Tri n} (w : (assoc n).Walk A B) :
      (nonspokes A).card ≤ w.length + (nonspokes B).card := by
    induction w with
    | nil => simp
    | cons adj w ih =>
      have h := nonspokes_le_of_adj hn adj
      simp only [SimpleGraph.Walk.length_cons]
      omega
  obtain ⟨w,hw⟩ := (show (assoc n).Reachable T (theFan n) from ⟨p⟩).exists_walk_length_eq_dist
  simpa [hw,(empty_iff_fan _).mpr rfl] using lower w

end AssociaFan
#print axioms AssociaFan.dist_to_fan
