import sparse.CellsFiber

namespace AssociaCells
open AssociaTrees BinaryTree Finset
open scoped Classical

private def R (t : BT) (a : ℕ) : Arc := (a,a+width t)
private def proper (t : BT) (a : ℕ) := (arcs t a).erase (R t a)

private theorem root_mem {t : BT} {a} (h : 0<t.numNodes) : R t a ∈ arcs t a :=
  outer_mem (by unfold width;omega)

private theorem proper_card {t : BT} {a} (h : 0<t.numNodes) :
    (proper t a).card = t.numNodes-1 := by rw [proper,card_erase_of_mem (root_mem h),card_arcs]

private theorem subs_left (l r : BT) (a : ℕ) : arcs l a ⊆ proper (.node () l r) a := by
  intro e he
  apply mem_erase.mpr
  refine ⟨?_,mem_insert_of_mem (mem_union_left _ he)⟩
  intro eq
  rw [eq] at he
  have := (bounds he).2.2
  have := width_pos r
  simp only [R,width_node] at *
  omega

private theorem subs_right (l r : BT) (a : ℕ) :
    arcs r (a+width l) ⊆ proper (.node () l r) a := by
  intro e he
  apply mem_erase.mpr
  refine ⟨?_,mem_insert_of_mem (mem_union_right _ he)⟩
  intro eq
  rw [eq] at he
  have := (bounds he).1
  have := width_pos l
  simp only [R] at *
  omega

private theorem left_touch {l r : BT} {a e f} (h : touches l a e f) :
    touches (.node () l r) a e f := by
  obtain ⟨ne,F,hF,he,hf⟩ := h
  exact ⟨ne,F,by simp [faceTriples,hF],he,hf⟩

private theorem right_touch {l r : BT} {a e f} (h : touches r (a+width l) e f) :
    touches (.node () l r) a e f := by
  obtain ⟨ne,F,hF,he,hf⟩ := h
  exact ⟨ne,F,by simp [faceTriples,hF],he,hf⟩

private theorem three_touch (l r : BT) (a : ℕ) :
    let t := BinaryTree.node () l r
    touches t a (R t a) (R l a) ∧ touches t a (R t a) (R r (a+width l)) ∧
      touches t a (R l a) (R r (a+width l)) := by
  dsimp only
  let C : Finset Arc := {(a,a+width l+width r),(a,a+width l),(a+width l,a+width l+width r)}
  have mem : C ∈ faceTriples (.node () l r) a := List.mem_cons_self ..
  have root : R (.node () l r) a ∈ C := by simp [R,C,add_assoc]
  have lf : R l a ∈ C := by simp [R,C]
  have rt : R r (a+width l) ∈ C := by simp [R,C]
  have w₁ := width_pos l; have w₂ := width_pos r
  refine ⟨⟨?_,C,mem,root,lf⟩,⟨?_,C,mem,root,rt⟩,⟨?_,C,mem,lf,rt⟩⟩ <;>
    simp only [R,width_node,ne_eq,Prod.mk.injEq] <;> omega

private theorem root_touches_child {t : BT} (a : ℕ) (many : 2 ≤ t.numNodes) :
    ∃ f ∈ proper t a, touches t a (R t a) f := by
  cases t with
  | nil => simp at many
  | node u l r =>
    cases u
    by_cases hl : 0<l.numNodes
    · exact ⟨_,subs_left l r a (root_mem hl),(three_touch l r a).1⟩
    · have hr : 0<r.numNodes := by simp only [numNodes] at many;omega
      exact ⟨_,subs_right l r a (root_mem hr),(three_touch l r a).2.1⟩

/-- Every nonroot edge in the tree touches its parent edge at a triangle. -/
private theorem touches_up {t : BT} {a e} (he : e∈proper t a) :
    ∃ f ∈ arcs t a, touches t a e f := by
  induction t generalizing a e with
  | nil => simp [proper,arcs] at he
  | node u l r il ir =>
    cases u
    obtain ⟨ne,hm⟩ := mem_erase.mp he
    simp only [arcs,mem_insert,mem_union] at hm
    rcases hm with eq|hm|hm
    · exact False.elim (ne (by simpa [R,add_assoc] using eq))
    · by_cases eq : e=R l a
      · exact ⟨_,root_mem (by simp), eq ▸ touches_symm (three_touch l r a).1⟩
      · obtain ⟨f,hf,h⟩ := il (mem_erase.mpr ⟨eq,hm⟩)
        exact ⟨f,mem_of_mem_erase (subs_left l r a hf),left_touch h⟩
    · by_cases eq : e=R r (a+width l)
      · exact ⟨_,root_mem (by simp), eq ▸ touches_symm (three_touch l r a).2.1⟩
      · obtain ⟨f,hf,h⟩ := ir (mem_erase.mpr ⟨eq,hm⟩)
        exact ⟨f,mem_of_mem_erase (subs_right l r a hf),right_touch h⟩

/-- Removing the outer edge still leaves no isolated proper edge as soon as
there are at least two proper edges. Sibling edges touch across their shared triangle. -/
private theorem active_full (t : BT) (a : ℕ) (many : 3 ≤ t.numNodes) :
    active t a (proper t a) = proper t a := by
  ext e
  constructor
  · exact fun h => (mem_filter.mp h).1
  · intro he
    apply mem_filter.mpr
    refine ⟨he,?_⟩
    cases t with
    | nil => simp at many
    | node u l r =>
      cases u
      obtain ⟨ne,hh⟩ := mem_erase.mp he
      simp only [arcs,mem_insert,mem_union] at hh
      simp only [numNodes] at many
      rcases hh with eq|hm|hm
      · exact False.elim (ne (by simpa [R,add_assoc] using eq))
      · by_cases eq : e=R l a
        · by_cases big : 2 ≤ l.numNodes
          · obtain ⟨f,hf,h⟩ := root_touches_child a big
            exact ⟨f,subs_left l r a (mem_of_mem_erase hf),left_touch (eq ▸ h)⟩
          · exact ⟨_,subs_right l r a (root_mem (by omega)), eq ▸ (three_touch l r a).2.2⟩
        · obtain ⟨f,hf,h⟩ := touches_up (mem_erase.mpr ⟨eq,hm⟩)
          exact ⟨f,subs_left l r a hf,left_touch h⟩
      · by_cases eq : e=R r (a+width l)
        · by_cases big : 2 ≤ r.numNodes
          · obtain ⟨f,hf,h⟩ := root_touches_child (a+width l) big
            exact ⟨f,subs_right l r a (mem_of_mem_erase hf),right_touch (eq ▸ h)⟩
          · exact ⟨_,subs_left l r a (root_mem (by omega)), eq ▸ touches_symm (three_touch l r a).2.2⟩
        · obtain ⟨f,hf,h⟩ := touches_up (mem_erase.mpr ⟨eq,hm⟩)
          exact ⟨f,subs_right l r a hf,right_touch h⟩

theorem uncut_bound (t : BT) (a : ℕ) :
    (fiber t a ((arcs t a).erase (a,a+width t))).card ≤
        4^(active t a ((arcs t a).erase (a,a+width t))).card := by
  classical
  let S := proper t a
  change (fiber t a S).card ≤ 4^(active t a S).card
  have totalBound : (fiber t a S).card ≤ catalan t.numNodes := by
    rw [←treesOfNumNodesEq_card_eq_catalan]
    exact card_le_card (filter_subset _ _)
  by_cases big : 3 ≤ t.numNodes
  · rw [show active t a S=S from active_full t a big, show S.card=t.numNodes-1 from proper_card (by omega)]
    apply totalBound.trans
    obtain ⟨m,eq⟩ : ∃ m, t.numNodes=m+1 := ⟨t.numNodes-1,by omega⟩
    rw [eq,Nat.add_sub_cancel]
    have h := Nat.centralBinom_le_four_pow (m+1)
    rw [←succ_mul_catalan_eq_centralBinom,pow_succ] at h
    have step : 4*catalan (m+1) ≤ (m+1+1)*catalan (m+1) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  · have pos : 1 ≤ 4^(active t a S).card := by exact Nat.one_le_pow _ _ (by decide)
    apply le_trans _ pos
    by_cases two : t.numNodes=2
    · have nonempty : S.Nonempty := card_pos.mp (by rw [show S.card=_ from proper_card (by omega),two];decide)
      have sub : fiber t a S ⊆ (treesOfNumNodesEq 2).erase t := by
        intro v hv
        obtain ⟨hw,diff⟩ := mem_fiber.mp hv
        have ne : v ≠ t := by
          rintro rfl
          rw [sdiff_self] at diff
          exact nonempty.ne_empty diff.symm
        have ww : v.numNodes=2 := by unfold width at hw;omega
        exact mem_erase.mpr ⟨ne,mem_treesOfNumNodesEq.mpr ww⟩
      refine (card_le_card sub).trans ?_
      rw [card_erase_of_mem (mem_treesOfNumNodesEq.mpr two),treesOfNumNodesEq_card_eq_catalan]
      norm_num [catalan_eq_centralBinom_div, Nat.centralBinom, Nat.choose]
    · rcases (show t.numNodes=0 ∨ t.numNodes=1 by omega) with h|h <;>
        rw [h] at totalBound <;> simpa using totalBound
end AssociaCells
#print axioms AssociaCells.uncut_bound
