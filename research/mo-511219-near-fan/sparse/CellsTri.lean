import sparse.CellsBound
import sparse.Degree
import sparse.ShellBound

namespace AssociaCells
open AssociaTrees AssociaSparse OMA.S_mo_511219 Finset
open scoped Classical

def project {n} (T : Tri n) : ↥T.val ↪ Arc :=
  ⟨fun i => natPair i.val,fun _ _ h => Subtype.ext (natPair.injective h)⟩

theorem project_missing {n} (_hn : 3 ≤ n) (t v : BT)
    (wt : width t+1=n) (wv : width v+1=n) :
    (missing (triOf t wt) (triOf v wv)).map (project (triOf t wt)) =
      arcs t 0 \ arcs v 0 := by
  classical
  ext e
  constructor
  · intro h
    obtain ⟨f,hf,rfl⟩ := mem_map.mp h
    obtain ⟨di,ht⟩ := (mem_filter.mp f.prop).2
    have hn := (mem_filter.mp hf).2
    exact mem_sdiff.mpr ⟨ht,fun hv => hn (mem_filter.mpr ⟨mem_univ _,di,hv⟩)⟩
  · intro hm
    obtain ⟨ht,hv⟩ := mem_sdiff.mp hm
    have bd := bounds ht
    simp only [zero_add] at bd
    let f : Fin n × Fin n := (⟨e.1,by omega⟩,⟨e.2,by omega⟩)
    have eq : natPair f = e := Prod.eta _
    have di : IsDiag n f := by
      refine ⟨bd.2.1,?_⟩
      intro bad
      rcases bad with ⟨x,y⟩
      change e.1=0 at x
      change e.2+1=n at y
      have hve := outer_mem (a:=0) (t:=v) (by omega)
      apply hv
      rwa [show (0,0+width v)=e from Prod.ext x.symm (by dsimp; omega)] at hve
    have hf : f ∈ (triOf t wt).val := mem_filter.mpr ⟨mem_univ _,di,eq ▸ ht⟩
    apply mem_map.mpr
    refine ⟨⟨f,hf⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,eq⟩
    intro hm
    exact hv (eq ▸ (mem_filter.mp hm).2.2)

noncomputable def cellGraph {n} (T : Tri n) (t : BT) : SimpleGraph ↥T.val :=
  SimpleGraph.fromRel fun d e => touches t 0 (project T d) (project T e)

theorem active_graph {n} (T : Tri n) (t : BT) (S : Finset ↥T.val) :
    (AssociaGrowth.active (cellGraph T t) S).map (project T) = active t 0 (S.map (project T)) := by
  classical
  ext e
  constructor
  · intro he
    obtain ⟨f,hf,rfl⟩ := mem_map.mp he
    obtain ⟨sf,g,sg,adj⟩ := mem_filter.mp hf
    exact mem_filter.mpr ⟨mem_map.mpr ⟨f,sf,rfl⟩,project T g,mem_map.mpr ⟨g,sg,rfl⟩,
      adj.2.elim id touches_symm⟩
  · intro he
    obtain ⟨hf,g,hg,adj⟩ := mem_filter.mp he
    obtain ⟨f,sf,rfl⟩ := mem_map.mp hf
    obtain ⟨g,sg,rfl⟩ := mem_map.mp hg
    exact mem_map.mpr ⟨f,mem_filter.mpr ⟨sf,g,sg,fun h => adj.1 (congrArg _ h),Or.inl adj⟩,rfl⟩

theorem triangulation_cell_bound {n} (hn : 3 ≤ n) (t : BT) (wt : width t+1=n)
    (bound : ∀ S, (fiber t 0 S).card ≤ 4 ^ (active t 0 S).card)
    (S : Finset ↥(triOf t wt).val) :
    ((Set.ncard {U : Tri n | missing (triOf t wt) U=S} : ℕ):ℝ) ≤
      AssociaGrowth.weight (cellGraph (triOf t wt) t) S := by
  classical
  let T := triOf t wt
  let D := {U : Tri n | missing T U=S}
  let A := fiber t 0 (S.map (project T))
  let E := equivTri hn
  let f (U : D) : BT := (E.symm U.val).val
  have hf (U : D) : f U ∈ A := by
    have sz := (E.symm U.val).prop
    have w : width (f U)+1=n := by unfold width; change (E.symm U.val).val.numNodes+1+1=n; omega
    have eq : triOf (f U) w = U.val := E.apply_symm_apply _
    obtain prop := U.prop
    change missing T U.val=S at prop
    rw [← eq] at prop
    apply mem_fiber.mpr
    refine ⟨by omega,?_⟩
    rw [← project_missing hn t (f U) wt w,prop]
  let g : D → ↥A := fun U => ⟨f U,hf U⟩
  have inj : Function.Injective g := by
    intro U V h
    apply Subtype.ext
    apply E.symm.injective
    exact Subtype.ext (congrArg (fun x : ↥A => x.val) h)
  have card : D.ncard ≤ A.card := by
    rw [← Nat.card_coe_set_eq,← Fintype.card_coe,← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective g inj
  have bd := card.trans (bound _)
  have ac := congrArg Finset.card (active_graph T t S)
  rw [card_map] at ac
  rw [← ac] at bd
  change (D.ncard : ℝ) ≤ 4 ^ (AssociaGrowth.active (cellGraph T t) S).card
  exact_mod_cast bd

end AssociaCells
