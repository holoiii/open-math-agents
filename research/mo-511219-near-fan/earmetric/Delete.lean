import earmetric.Near

namespace AssociaEarMetric
open OMA.S_mo_511219 AssocPivot AssociaFan AssociaPurity Finset
open scoped Classical

def skip {m : ℕ} (j : Fin (m+1)) (a : Fin m) : Fin (m+1) :=
  ⟨if a.val < j.val then a.val else a.val+1, by split <;> omega⟩

private theorem skip_mono {m : ℕ} (j : Fin (m+1)) : StrictMono (skip j) := by
  intro a b h
  change a.val < b.val at h
  change (if a.val < j.val then a.val else a.val+1) <
    (if b.val < j.val then b.val else b.val+1)
  split_ifs <;> omega

private theorem skip_ne {m : ℕ} (j : Fin (m+1)) (a : Fin m) : skip j a ≠ j := by
  intro h; have e := congrArg Fin.val h
  dsimp [skip] at e; split_ifs at e <;> omega

private theorem exists_skip {m : ℕ} (j x : Fin (m+1)) (h : x ≠ j) :
    ∃ a : Fin m, skip j a = x := by
  have ne : x.val ≠ j.val := fun he => h (Fin.ext he)
  by_cases lt : x.val < j.val
  · exact ⟨⟨x.val,by omega⟩, Fin.ext (by simp [skip,lt])⟩
  · refine ⟨⟨x.val-1,by omega⟩, Fin.ext ?_⟩
    dsimp [skip]; split_ifs <;> omega

def skipEdge {m : ℕ} (j : Fin (m+1)) : (Fin m × Fin m) ↪ (Fin (m+1) × Fin (m+1)) :=
  (⟨skip j,(skip_mono j).injective⟩ : Fin m ↪ Fin (m+1)).prodMap
    ⟨skip j,(skip_mono j).injective⟩

private theorem skip_crosses {m : ℕ} (j : Fin (m+1)) (d e : Fin m × Fin m) :
    Crosses (skipEdge j d) (skipEdge j e) ↔ Crosses d e := by
  rcases d with ⟨a,b⟩;rcases e with ⟨c,d⟩
  change Crosses (skip j a, skip j b) (skip j c, skip j d) ↔ _
  simp only [Crosses,(skip_mono j).lt_iff_lt]

private theorem skip_diag {m} (j l r : Fin (m+1))
    (hl : l.val+1=j.val) (hr : j.val+1=r.val) (hsp : IsDiag (m+1) (0,j))
    (d : Fin m × Fin m) :
    IsDiag m d ↔ IsDiag (m+1) (skipEdge j d) ∧ skipEdge j d ≠ (l,r) := by
  rcases d with ⟨a,b⟩
  have hj := hsp.1; have hlast := hsp.2
  simp only [Fin.val_zero] at hj hlast
  change IsDiag m (a,b) ↔ IsDiag (m+1) (skip j a,skip j b) ∧ (skip j a,skip j b) ≠ (l,r)
  simp only [ne_eq,Prod.mk.injEq, Fin.ext_iff]
  dsimp [IsDiag,skip]
  split_ifs <;> simp_all only [true_and,false_and,not_false_eq_true,and_true] <;> omega

private theorem ear_not_map {m} (j l r : Fin (m+1))
    (hl : l.val+1=j.val) (hr : j.val+1=r.val) (hsp : IsDiag (m+1) (0,j))
    (S : Tri m) : (l,r) ∉ S.val.map (skipEdge j) := by
  intro mem
  obtain ⟨d,hd,eq⟩ := mem_map.mp mem
  exact ((skip_diag j l r hl hr hsp d).mp (S.prop.1 _ hd)).2 eq

def insertEar {m} (j l r : Fin (m+1))
    (hl : l.val+1=j.val) (hr : j.val+1=r.val) (hsp : IsDiag (m+1) (0,j))
    (S : Tri m) : Tri (m+1) :=
  ⟨insert (l,r) (S.val.map (skipEdge j)), by
    have hj : 2 ≤ j.val := hsp.1
    have hn : 3 ≤ m := by omega
    have v : IsDiag (m+1) (l,r) := by dsimp [IsDiag]; omega
    apply triangulation_of_card (by omega)
    · intro e he
      rcases mem_insert.mp he with rfl|he
      · exact v
      · obtain ⟨a,ha,rfl⟩ := mem_map.mp he
        exact ((skip_diag j l r hl hr hsp a).mp (S.prop.1 _ ha)).1
    · have dis (e) (h : e ∈ S.val.map (skipEdge j)) : ¬Crosses (l,r) e := by
        obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_map.mp h
        rw [crosses_ear_iff j l r hl hr _ ((skip_diag j l r hl hr hsp _).mp (S.prop.1 _ hab)).1]
        exact fun h => h.elim (skip_ne j a) (skip_ne j b)
      intro d hd e he
      rcases mem_insert.mp hd with eq|hd
      · subst d; rcases mem_insert.mp he with eq|he
        · subst e; simp [Crosses]
        · exact dis _ he
      · rcases mem_insert.mp he with eq|he
        · subst e; exact fun h => dis _ hd h.symm
        · obtain ⟨a,ha,rfl⟩ := mem_map.mp hd
          obtain ⟨b,hb,rfl⟩ := mem_map.mp he
          exact fun h => S.prop.2.1 a ha b hb ((skip_crosses j a b).mp h)
    · rw [card_insert_of_notMem (ear_not_map j l r hl hr hsp S),card_map,triangulation_card hn S]
      omega⟩

/-- Adding a vertex at the prescribed site and clipping off its ear gives
a bijection from the smaller polygon onto precisely the ear-containing triangulations. -/
noncomputable def earEquiv {m} (j l r : Fin (m+1))
    (hl : l.val+1=j.val) (hr : j.val+1=r.val) (hsp : IsDiag (m+1) (0,j)) :
    Tri m ≃ {U : Tri (m+1) // (l,r) ∈ U.val} := by
  classical
  apply Equiv.ofBijective (fun S : Tri m => ⟨insertEar j l r hl hr hsp S,
    mem_insert_self _ _⟩)
  constructor
  · intro S T heq
    have h := congrArg (fun v : {U : Tri (m+1) // (l,r) ∈ U.val} => v.val.val.erase (l,r)) heq
    change (insert (l,r) (S.val.map (skipEdge j))).erase (l,r) =
      (insert (l,r) (T.val.map (skipEdge j))).erase (l,r) at h
    rw [erase_insert (ear_not_map j l r hl hr hsp _),erase_insert (ear_not_map j l r hl hr hsp _)] at h
    exact Subtype.ext ((map_injective (skipEdge j)) h)
  · rintro ⟨U,ear⟩
    let S := univ.filter (fun d : Fin m × Fin m => IsDiag m d ∧ skipEdge j d ∈ U.val)
    have hj : 2 ≤ j.val := hsp.1
    have hn : 3 ≤ m := by omega
    have decomp : U.val.erase (l,r) = S.map (skipEdge j) := by
      apply Finset.ext; rintro ⟨a,b⟩
      constructor
      · intro h
        obtain ⟨neq,hab⟩ := mem_erase.mp h
        have missing := (ear_mem_iff U j l r hl hr (U.prop.1 _ ear)).mp ear
        obtain ⟨x,rfl⟩ := exists_skip j a (fun eq => missing _ hab (.inl eq))
        obtain ⟨y,rfl⟩ := exists_skip j b (fun eq => missing _ hab (.inr eq))
        refine mem_map.mpr ⟨(x,y),mem_filter.mpr ⟨mem_univ _,?_,hab⟩,rfl⟩
        exact (skip_diag j l r hl hr hsp _).mpr ⟨U.prop.1 _ hab,neq⟩
      · intro h
        obtain ⟨d,hd,he⟩ := mem_map.mp h
        rw [←he]
        obtain ⟨dg,hm⟩ := (mem_filter.mp hd).2
        exact mem_erase.mpr ⟨((skip_diag j l r hl hr hsp d).mp dg).2,hm⟩
    have valid : IsTriangulation m S := by
      apply triangulation_of_card hn
      · exact fun d h => (mem_filter.mp h).2.1
      · intro d hd e he hc
        exact U.prop.2.1 _ (mem_filter.mp hd).2.2 _ (mem_filter.mp he).2.2 ((skip_crosses j d e).mpr hc)
      · have size := congrArg Finset.card decomp
        rw [card_erase_of_mem ear,card_map,triangulation_card (by omega) U] at size
        omega
    refine ⟨⟨S,valid⟩,Subtype.ext (Subtype.ext ?_)⟩
    change insert (l,r) (S.map (skipEdge j)) = _
    rw [← decomp, insert_erase ear]

theorem nonspokes_insertEar {m} (j l r : Fin (m+1))
    (hl : l.val+1=j.val) (hr : j.val+1=r.val) (hsp : IsDiag (m+1) (0,j)) (S : Tri m) :
    nonspokes (insertEar j l r hl hr hsp S) = insert (l,r) ((nonspokes S).map (skipEdge j)) := by
  have hj : 2 ≤ j.val := hsp.1
  have lpos : l.val ≠ 0 := by omega
  have skipPos (a : Fin m) : (skip j a).val ≠ 0 ↔ a.val ≠ 0 := by
    dsimp [skip]; split_ifs <;> simp_all; omega
  apply Finset.ext; intro d
  constructor
  · intro h
    obtain ⟨hm,hn⟩ := mem_filter.mp h
    rcases mem_insert.mp hm with h|h
    · exact mem_insert.mpr (Or.inl h)
    · obtain ⟨e,he,rfl⟩ := mem_map.mp h
      exact mem_insert_of_mem (mem_map.mpr ⟨e,mem_filter.mpr ⟨he,(skipPos e.1).mp hn⟩,rfl⟩)
  · intro h
    rcases mem_insert.mp h with eq|hm
    · subst d
      exact mem_filter.mpr ⟨mem_insert_self _ _,lpos⟩
    · obtain ⟨e,he,rfl⟩ := mem_map.mp hm
      exact mem_filter.mpr ⟨mem_insert_of_mem (mem_map.mpr ⟨e,(mem_filter.mp he).1,rfl⟩),
        (skipPos e.1).mpr (mem_filter.mp he).2⟩

theorem earEquiv_nonspokes {m} (j l r : Fin (m+1))
    (hl : l.val+1=j.val) (hr : j.val+1=r.val) (hsp : IsDiag (m+1) (0,j)) (S : Tri m) :
    (nonspokes ((earEquiv j l r hl hr hsp S).val)).card = (nonspokes S).card + 1 := by
  change (nonspokes (insertEar j l r hl hr hsp S)).card = _
  rw [nonspokes_insertEar,card_insert_of_notMem,card_map]
  intro h
  obtain ⟨e,he,eq⟩ := mem_map.mp h
  exact ear_not_map j l r hl hr hsp S (mem_map.mpr ⟨e,(mem_filter.mp he).1,eq⟩)

end AssociaEarMetric

#print axioms AssociaEarMetric.earEquiv_nonspokes
