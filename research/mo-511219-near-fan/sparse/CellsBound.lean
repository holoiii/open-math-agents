import sparse.CellsActive

namespace AssociaCells
open AssociaTrees BinaryTree Finset
open scoped Classical

theorem fiber_bound_of_uncut
    (uncut : ∀ t a, (fiber t a ((arcs t a).erase (a,a+width t))).card ≤
      4 ^ (active t a ((arcs t a).erase (a,a+width t))).card)
    (t : BT) (a : ℕ) (S : Finset Arc) :
    (fiber t a S).card ≤ 4 ^ (active t a S).card := by
  classical
  by_cases pos : (fiber t a S).Nonempty
  · obtain ⟨v,hv⟩ := pos
    obtain ⟨wv,miss⟩ := mem_fiber.mp hv
    have sub : S ⊆ (arcs t a).erase (a,a+width t) := by
      intro e he
      rw [← miss] at he
      obtain ⟨ht,hn⟩ := mem_sdiff.mp he
      apply mem_erase.mpr
      refine ⟨?_,ht⟩
      rintro rfl
      have h := bounds ht
      dsimp at h
      exact hn (wv ▸ outer_mem (t:=v) (by omega))
    by_cases all : (arcs t a).erase (a,a+width t) ⊆ S
    · rw [Subset.antisymm sub all]; exact uncut _ _
    · obtain ⟨⟨x,y⟩,ht,hs⟩ := Finset.not_subset.mp all
      obtain ⟨proper,ht⟩ := mem_erase.mp ht
      obtain ⟨o,u,wu,hk,wo,pl⟩ := split_of_arc t a x y ht
      have bd := bounds ht
      dsimp at bd
      have ow : width o < width t := by omega
      have uw : width u < width t := by
        by_contra! z
        apply proper
        exact Prod.ext (by dsimp;omega) (by dsimp;omega)
      have xp : a+(x-a)=x := by omega
      have cy : x+width u=y := by omega
      have cut := split_fiber (o:=o) (u:=u) (a:=a) hk (by omega) S (by rwa [xp,cy])
      have O := fiber_bound_of_uncut uncut o a (outerMissing o a (a+(x-a)) (width u-1) S)
      have I := fiber_bound_of_uncut uncut u (a+(x-a)) (S ∩ arcs u (a+(x-a)))
      rw [← pl]
      exact cut.trans ((Nat.mul_le_mul O I).trans (by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (split_active _ _ _ _ hk _)))
  · simp [Finset.not_nonempty_iff_eq_empty.mp pos]
termination_by width t

end AssociaCells
