import sparse.CellsFaces
import sparse.CellsFiber

namespace AssociaCells
open AssociaTrees BinaryTree Finset
open scoped Classical

theorem stretched_outside {o u : BT} {a p : ℕ} {e : Arc} (he : e ∈ arcs o a) :
    stretchArc p (width u-1) e ∉ arcs u p := by
  intro inside
  obtain ⟨l,g,r⟩ := bounds inside
  obtain ⟨_,gap,_⟩ := bounds he
  change p ≤ stretch p (width u-1) e.1 at l
  change stretch p (width u-1) e.2 ≤ p+width u at r
  have := width_pos u
  simp only [stretch] at l r
  split_ifs at l r <;> omega

noncomputable def outerMissing (o : BT) (a p d : ℕ) (S : Finset Arc) :=
  (arcs o a).filter fun e => stretchArc p d e ∈ S

theorem split_fiber {o u : BT} {a k : ℕ} (hk : k < width o) (hu : 2 ≤ width u)
    (S : Finset Arc) (ret : (a+k,a+k+width u) ∉ S) :
    (fiber (plug o k u) a S).card ≤
      (fiber o a (outerMissing o a (a+k) (width u-1) S)).card *
      (fiber u (a+k) (S ∩ arcs u (a+k))).card := by
  classical
  set p := a+k
  set d := width u-1
  let A := fiber o a (outerMissing o a p d S)
  let B := fiber u p (S ∩ arcs u p)
  change _ ≤ A.card * B.card
  rw [← card_product]
  apply le_trans _ (card_image_le (f := fun q : BT × BT => plug q.1 k q.2))
  apply card_le_card
  intro v hv
  obtain ⟨wv,miss⟩ := mem_fiber.mp hv
  have root : (p,p+width u) ∈ arcs (plug o k u) a := by
    rw [plug_arcs o u k a hk]
    exact mem_union_right _ (outer_mem hu)
  have vroot : (p,p+width u) ∈ arcs v a := by
    by_contra h; exact ret (miss ▸ mem_sdiff.mpr ⟨root,h⟩)
  obtain ⟨o',u',wu',ko',wo',eq⟩ := split_of_arc v a p (p+width u) vroot
  have ka : p-a=k := by dsimp [p]; omega
  have wu : width u'=width u := by omega
  have wo : width o'=width o := by rw [plug_width] at wv; omega
  rw [ka] at eq ko'
  refine mem_image.mpr ⟨(o',u'),mem_product.mpr ⟨mem_fiber.mpr ⟨wo,?_⟩,mem_fiber.mpr ⟨wu,?_⟩⟩,eq⟩
  all_goals rw [← eq,plug_arcs o u k a hk,plug_arcs o' u' k a ko',wu] at miss
  · ext e
    simp only [outerMissing,mem_filter,mem_sdiff]
    constructor
    · rintro ⟨h,ha⟩
      refine ⟨h,?_⟩
      rw [← miss]; apply mem_sdiff.mpr
      refine ⟨mem_union_left _ (mem_map.mpr ⟨e,h,rfl⟩),?_⟩
      simp only [mem_union,not_or]
      exact ⟨fun h' => ha (mem_map.mp h' |>.elim fun f ⟨hf,heq⟩ => (stretchArc p d).injective heq ▸ hf),
        by simpa only [wu] using (stretched_outside (u:=u') (p:=p) h)⟩
    · rintro ⟨h,hm⟩
      rw [← miss] at hm
      exact ⟨h,fun he => (mem_sdiff.mp hm).2 (mem_union_left _ (mem_map.mpr ⟨e,he,rfl⟩))⟩
  · ext e
    simp only [mem_inter,mem_sdiff]
    constructor
    · rintro ⟨h,ha⟩
      refine ⟨?_,h⟩
      rw [← miss]; apply mem_sdiff.mpr
      refine ⟨mem_union_right _ h,?_⟩
      rintro hm
      rcases mem_union.mp hm with he|he
      · obtain ⟨f,hf,rfl⟩ := mem_map.mp he
        exact stretched_outside hf h
      · exact ha he
    · rintro ⟨hm,h⟩
      rw [← miss] at hm
      exact ⟨h,fun he => (mem_sdiff.mp hm).2 (mem_union_right _ he)⟩

end AssociaCells
