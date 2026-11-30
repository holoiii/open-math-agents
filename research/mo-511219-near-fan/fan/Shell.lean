import fan.TreeTri

namespace AssociaTrees
open OMA.S_mo_511219 AssociaFan Finset
open scoped Classical

theorem count_left (t : BT) (a : ℕ) :
    ((arcs t a).filter (fun e => e.1 = a)).card = spine t := by
  induction t generalizing a with
  | nil => simp [arcs]
  | node v l r il ir =>
    cases v
    have right : (arcs r (a+width l)).filter (fun e => e.1=a) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      have h := bounds (mem_filter.mp he).1
      have eq := (mem_filter.mp he).2
      have pos := width_pos l
      omega
    simp only [arcs,filter_insert,ite_true,filter_union,right,union_empty,spine_node]
    rw [card_insert_of_notMem, il]
    intro h
    exact outer_absent l r a (mem_union_left _ (mem_filter.mp h).1)

theorem nonspoke_count {n : ℕ} (t : BT) (w : width t+1=n) :
    (nonspokes (triOf t w)).card = t.numNodes - spine t := by
  classical
  have map_eq : (nonspokes (triOf t w)).map natPair =
      (arcs t 0).filter fun e => e.1 ≠ 0 := by
    ext e
    constructor
    · intro h
      obtain ⟨d,hd,rfl⟩ := mem_map.mp h
      obtain ⟨mem,hn⟩ := mem_filter.mp hd
      exact mem_filter.mpr ⟨(mem_filter.mp mem).2.2,hn⟩
    · intro he
      obtain ⟨hm,hn⟩ := mem_filter.mp he
      have bd := bounds hm
      let d : Fin n × Fin n := (⟨e.1,by omega⟩,⟨e.2,by omega⟩)
      have dg : IsDiag n d := ⟨bd.2.1,fun h => hn h.1⟩
      exact mem_map.mpr ⟨d,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,dg,hm⟩,hn⟩,rfl⟩
  have h := congrArg Finset.card map_eq
  rw [card_map] at h
  have parts := card_filter_add_card_filter_not (s:=arcs t 0) (fun e => e.1=0)
  rw [count_left,card_arcs] at parts
  rw [h]; exact Nat.eq_sub_of_add_eq (by simpa [Nat.add_comm] using parts)

/-- Fan shells of the registered flip graph are exactly binary trees with a
specified deficit between internal-node count and left-spine length. -/
theorem fan_shell {n : ℕ} [NeZero n] (hn : 3 ≤ n) (k : ℕ) :
    s n (theFan n) k = ((BinaryTree.treesOfNumNodesEq (n-2)).filter
       (fun t => n-2 - spine t = k)).card := by
  classical
  let S := (BinaryTree.treesOfNumNodesEq (n-2)).filter (fun t => n-2 - spine t = k)
  have inS (t : BT) : t ∈ S ↔ t.numNodes = n-2 ∧ n-2-spine t=k := by simp [S]
  unfold s
  symm
  change S.card = _
  rw [← Set.ncard_coe_finset]
  let f (t : BT) (ht : t ∈ S) : Tri n :=
    triOf t (by have := ((inS _).mp ht).1;dsimp [width];omega)
  apply Set.ncard_congr (fun t ht => f t ht)
  · intro t ht
    obtain ⟨p,_⟩ := walk_to_fan (f t ht)
    refine ⟨(show (assoc n).Reachable (f t ht) _ from ⟨p⟩).symm,?_⟩
    rw [SimpleGraph.dist_comm,dist_to_fan hn,nonspoke_count,((inS _).mp ht).1]
    exact ((inS _).mp ht).2
  · intro a b ha hb he
    exact inj_triOf _ _ he
  · rintro U ⟨_,dist⟩
    obtain ⟨t,w,rfl⟩ := surj_triOf hn U
    have size : t.numNodes = n-2 := by unfold width at w;omega
    rw [SimpleGraph.dist_comm,dist_to_fan hn,nonspoke_count,size] at dist
    exact ⟨t,(inS t).mpr ⟨size,dist⟩,rfl⟩
end AssociaTrees
#print axioms AssociaTrees.fan_shell
