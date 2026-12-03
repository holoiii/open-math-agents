import FormalConjectures.Wikipedia.BergeFulkersonConjecture

/-! Petersen's theorem via Tutte's condition and odd cuts. -/

open SimpleGraph Finset
open scoped Classical

private noncomputable def eb {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) : Finset (V × V) :=
  A.biUnion fun x => (G.neighborFinset x ∩ B).image (x, ·)

private lemma mem_eb {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A B : Finset V} {p : V × V} :
    p ∈ eb G A B ↔ p.1 ∈ A ∧ p.2 ∈ B ∧ G.Adj p.1 p.2 := by
  simp only [eb, mem_biUnion, mem_image, mem_inter, mem_neighborFinset, Prod.ext_iff]
  exact ⟨fun ⟨x, hx, y, ⟨hadj, hy⟩, h1, h2⟩ => ⟨h1 ▸ hx, h2 ▸ hy, h1 ▸ h2 ▸ hadj⟩,
    fun ⟨h1, h2, hadj⟩ => ⟨p.1, h1, p.2, ⟨hadj, h2⟩, rfl, rfl⟩⟩

private lemma card_eb {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) : (eb G A B).card = ∑ x ∈ A, (G.neighborFinset x ∩ B).card := by
  rw [eb, card_biUnion fun x _ y _ hxy => disjoint_left.2 fun p hx hy => by
    simp only [mem_image, Prod.ext_iff] at hx hy
    exact hxy (hx.choose_spec.2.1.trans hy.choose_spec.2.1.symm)]
  exact sum_congr rfl fun x _ => card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2

private lemma card_eb_swap {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) : (eb G A B).card = (eb G B A).card :=
  card_equiv (Equiv.prodComm V V) fun p => by
    simp only [mem_eb, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, G.adj_comm]; tauto

private noncomputable def cut {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Set V) : Finset (V × V) :=
  eb G A.toFinset Aᶜ.toFinset

private lemma mem_cut {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A : Set V} {p : V × V} :
    p ∈ cut G A ↔ p.1 ∈ A ∧ p.2 ∉ A ∧ G.Adj p.1 p.2 := by
  simp [cut, mem_eb]

private lemma cut_min {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hcubic : BergeFulkersonConjecture.IsCubic G)
    (hbridge : G.IsBridgeless) (A : Set V) (hOdd : Odd A.ncard) :
    3 ≤ (cut G A).card := by
  classical
  have hdeg (v : V) : (G.neighborFinset v ∩ A.toFinset).card +
      (G.neighborFinset v ∩ Aᶜ.toFinset).card = 3 := by
    rw [show G.neighborFinset v ∩ A.toFinset = (G.neighborFinset v).filter (· ∈ A) by ext; simp,
      show G.neighborFinset v ∩ Aᶜ.toFinset = (G.neighborFinset v).filter (· ∉ A) by ext; simp,
      card_filter_add_card_filter_not, card_neighborFinset_eq_degree]
    exact hcubic v
  have hIn : (∑ v ∈ A.toFinset, (G.neighborFinset v ∩ A.toFinset).card) =
      2 * (G.induce A).edgeFinset.card := by
    rw [← sum_set_coe A, ← (G.induce A).sum_degrees_eq_twice_card_edges]
    refine sum_congr rfl fun v _ => ?_
    simpa [SimpleGraph.card_neighborFinset_eq_degree] using
      congrArg card (G.map_neighborFinset_induce v).symm
  have hbal : 3 * A.ncard = 2 * (G.induce A).edgeFinset.card + (cut G A).card := by
    rw [Set.ncard_eq_toFinset_card' A, ← hIn, cut, card_eb, ← sum_add_distrib,
      show 3 * A.toFinset.card = ∑ _ ∈ A.toFinset, 3 by simp [mul_comm]]
    exact sum_congr rfl fun v _ => (hdeg v).symm
  have hne1 : (cut G A).card ≠ 1 := by
    intro hc
    obtain ⟨⟨x, y⟩, h1⟩ := card_eq_one.1 hc
    have hxy := mem_cut.1 (h1 ▸ mem_singleton_self _)
    apply hbridge s(x, y) hxy.2.2
    rw [isBridge_iff]
    rintro ⟨w⟩
    have hw : ∀ {a b}, (G.deleteEdges {s(x, y)}).Walk a b → a ∈ A → b ∈ A := by
      intro a b p; induction p with
      | nil => exact id
      | @cons u v _ hadj _ ih =>
        intro ha; apply ih; by_contra hb
        obtain ⟨hab, hne⟩ := deleteEdges_adj.1 hadj
        have heq := mem_singleton.1 (h1 ▸ mem_cut (p := (u, v)).2 ⟨ha, hb, hab⟩)
        exact hne (by rw [(Prod.mk.inj heq).1, (Prod.mk.inj heq).2]; simp)
    exact hxy.2.1 (hw w hxy.1)
  obtain ⟨k, hk⟩ := hOdd
  omega

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @BergeFulkersonConjecture.berge_fulkerson_conjecture.variants.petersen := by
  intro V _ _ G _ hcubic hbridge
  classical
  apply (SimpleGraph.tutte (G := G)).2
  intro U
  let C := ((⊤ : G.Subgraph).deleteVerts U).coe
  let part (c : C.ConnectedComponent) : Set V := Subtype.val '' c.supp
  let odd := C.oddComponents.toFinset
  let ccut (c : C.ConnectedComponent) := cut G (part c)
  have hdisj : (odd : Set C.ConnectedComponent).PairwiseDisjoint ccut := fun c _ c' _ hne =>
    disjoint_left.2 fun p hp hp' => by
      obtain ⟨a, ha, e1⟩ := (mem_cut.1 hp).1
      obtain ⟨b, hb, e2⟩ := (mem_cut.1 hp').1
      have : a = b := Subtype.val_injective (e1.trans e2.symm)
      exact hne (ConnectedComponent.eq_of_common_vertex ha (this ▸ hb))
  have hsub : odd.biUnion ccut ⊆ eb G univ U.toFinset := fun p hp => by
    obtain ⟨c, _, hpc⟩ := mem_biUnion.1 hp
    have hm := mem_cut.1 hpc
    have hp2 : p.2 ∈ U := by
      by_contra h
      obtain ⟨x', hx', e⟩ := hm.1
      exact hm.2.1 (ConnectedComponent.mem_coe_supp_of_adj hm.1
        (show p.2 ∈ ((⊤ : G.Subgraph).deleteVerts U).verts by simp [h])
        (Subgraph.deleteVerts_adj.2 ⟨trivial, show p.1 ∉ U from e ▸ by simpa using x'.2,
          trivial, h, hm.2.2⟩))
    exact mem_eb.2 ⟨mem_univ _, Set.mem_toFinset.2 hp2, hm.2.2⟩
  have hLo : 3 * odd.card ≤ (odd.biUnion ccut).card := by
    rw [card_biUnion hdisj, show 3 * odd.card = ∑ _ ∈ odd, 3 by simp [mul_comm]]
    exact sum_le_sum fun c hc => cut_min G hcubic hbridge (part c) (by
      rw [Set.ncard_image_of_injective _ Subtype.val_injective]
      exact (Set.mem_toFinset (s := C.oddComponents) (a := c)).1 hc)
  have hUp : (eb G univ U.toFinset).card = 3 * U.ncard := by
    rw [card_eb_swap, card_eb, Set.ncard_eq_toFinset_card' U]
    simp [show ∀ v : V, G.degree v = 3 from hcubic, mul_comm]
  have := hLo.trans (card_le_card hsub)
  rw [hUp, ← Set.ncard_eq_toFinset_card' C.oddComponents] at this
  show ¬ U.ncard < C.oddComponents.ncard
  omega
