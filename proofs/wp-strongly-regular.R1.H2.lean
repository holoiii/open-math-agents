import OMAReductions.R_wp_strongly_regular_R1

-- Step H2 of reduction wp-strongly-regular.R1 (reductions/wp-strongly-regular.R1.lean)
-- Credit: @julianibarz

namespace OMA_wp_strongly_regular_R1_H2

open SimpleGraph OMA.S_wp_strongly_regular

lemma exists_nonadj {V : Type} {G : SimpleGraph V} (htop : G ≠ ⊤) :
    ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v := by
  by_contra h
  push Not at h
  apply htop
  ext u v
  simp only [top_adj]
  exact ⟨fun h' => h'.ne, fun hne => h u v hne⟩

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {n k ℓ : ℕ}

lemma common_unique (hs : G.IsSRGWith n k ℓ 1) {u v : V} (hne : u ≠ v) (hna : ¬ G.Adj u v) :
    ∃ w, G.Adj u w ∧ G.Adj v w ∧ ∀ w', G.Adj u w' → G.Adj v w' → w' = w := by
  have hc := hs.of_not_adj hne hna
  obtain ⟨⟨w, hw⟩, huniq⟩ := Fintype.card_eq_one_iff.mp hc
  rw [mem_commonNeighbors] at hw
  refine ⟨w, hw.1, hw.2, fun w' h1 h2 => ?_⟩
  have := huniq ⟨w', (mem_commonNeighbors G).mpr ⟨h1, h2⟩⟩
  exact congrArg Subtype.val this

lemma dist_le_two (hs : G.IsSRGWith n k ℓ 1) (u v : V) : G.dist u v ≤ 2 := by
  by_cases huv : u = v
  · subst huv; simp
  by_cases ha : G.Adj u v
  · exact (dist_le (Walk.cons ha Walk.nil)).trans (by simp)
  obtain ⟨w, h1, h2, -⟩ := common_unique hs huv ha
  exact (dist_le (Walk.cons h1 (Walk.cons h2.symm Walk.nil))).trans (by simp)

lemma conn (hs : G.IsSRGWith n k ℓ 1) (htop : G ≠ ⊤) : G.Connected := by
  obtain ⟨u, -, -, -⟩ := exists_nonadj htop
  have : Nonempty V := ⟨u⟩
  rw [connected_iff]
  refine ⟨fun a b => ?_, ⟨u⟩⟩
  by_cases hab : a = b
  · subst hab; rfl
  by_cases ha : G.Adj a b
  · exact ha.reachable
  obtain ⟨w, h1, h2, -⟩ := common_unique hs hab ha
  exact ⟨Walk.cons h1 (Walk.cons h2.symm Walk.nil)⟩

lemma two (hs : G.IsSRGWith n k ℓ 1) {u v a b : V} (h1 : G.Adj u a) (h2 : G.Adj a v)
    (g1 : G.Adj u b) (g2 : G.Adj b v) (hd : G.dist u v = 2) :
    (Walk.cons h1 (Walk.cons h2 Walk.nil) : G.Walk u v) = Walk.cons g1 (Walk.cons g2 Walk.nil) := by
  have hne : u ≠ v := by
    rintro rfl
    simp at hd
  have hna : ¬ G.Adj u v := by
    intro h
    rw [(dist_eq_one_iff_adj).mpr h] at hd
    omega
  obtain ⟨w, -, -, hu⟩ := common_unique hs hne hna
  have ha := hu a h1 h2.symm
  have hb := hu b g1 g2.symm
  subst ha hb
  rfl

lemma geo (hs : G.IsSRGWith n k ℓ 1) : IsGeodetic G := by
  intro u v p q hp hq
  have h2 := dist_le_two hs u v
  rcases p with _ | ⟨h1, _ | ⟨h2', _ | ⟨h3, p'⟩⟩⟩ <;>
    rcases q with _ | ⟨g1, _ | ⟨g2, _ | ⟨g3, q'⟩⟩⟩ <;>
    simp only [Walk.length_nil, Walk.length_cons] at hp hq <;> try omega
  · rfl
  · rfl
  · exact two hs _ _ _ _ (by omega)

lemma girth_ne (hs : G.IsSRGWith n k ℓ 1) (hℓ : 0 < ℓ) (htop : G ≠ ⊤) :
    G.girth ≠ ((2 * G.diam + 1 : ℕ) : ℕ∞) := by
  obtain ⟨u, v, hne, hna⟩ := exists_nonadj htop
  obtain ⟨w, huw, hvw, -⟩ := common_unique hs hne hna
  have hc : 0 < Fintype.card (G.commonNeighbors u w) := by
    rw [hs.of_adj u w huw]; exact hℓ
  obtain ⟨⟨x, hx⟩⟩ := Fintype.card_pos_iff.mp hc
  rw [mem_commonNeighbors] at hx
  obtain ⟨hux, hwx⟩ := hx
  let c : G.Walk u u := Walk.cons hux (Walk.cons hwx.symm (Walk.cons huw.symm Walk.nil))
  have hcyc : c.IsCycle := by
    have h1 := hux.ne
    have h2 := hwx.ne
    have h3 := huw.ne
    simp only [c, Walk.cons_isCycle_iff, Walk.isPath_def, Walk.support_cons, Walk.support_nil,
      Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, Sym2.eq_iff]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;> grind
  have hg : G.girth ≤ 3 := (girth_le_length hcyc).trans (by simp [c])
  have hd2 : G.dist u v = 2 := by
    have := dist_le_two hs u v
    have h0 : G.dist u v ≠ 0 := by
      intro h
      exact hne (((conn hs htop).preconnected u v).dist_eq_zero_iff.mp h)
    have h1 : G.dist u v ≠ 1 := fun h => hna (dist_eq_one_iff_adj.mp h)
    omega
  have hdiam : 2 ≤ G.diam := by
    have : Nonempty V := ⟨u⟩
    rw [← hd2]
    exact dist_le_diam (connected_iff_ediam_ne_top.mp (conn hs htop))
  intro h
  have h' : G.girth = 2 * G.diam + 1 := by exact_mod_cast h
  omega

end OMA_wp_strongly_regular_R1_H2

theorem OMA.solution : OMA.R_wp_strongly_regular_R1.H2 := by
  intro V _ G _ n k ℓ hs hℓ htop
  exact ⟨OMA_wp_strongly_regular_R1_H2.conn hs htop,
    OMA_wp_strongly_regular_R1_H2.geo hs,
    OMA_wp_strongly_regular_R1_H2.girth_ne hs hℓ htop⟩
