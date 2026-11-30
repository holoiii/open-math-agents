import earmetric.Delete

namespace AssociaSectors
open OMA.S_mo_511219 AssociaFan AssociaPurity Finset
open scoped Classical

abbrev N (a b : ℕ) := a+b+3
def L (a b : ℕ) : Fin (N a b) := ⟨a+1,by dsimp [N];omega⟩
def R (a b : ℕ) : Fin (N a b) := ⟨a+2,by dsimp [N];omega⟩

def low (a b : ℕ) (i : Fin (a+2)) : Fin (N a b) := ⟨i.val,by dsimp [N];omega⟩
def high (a b : ℕ) (i : Fin (b+2)) : Fin (N a b) :=
  ⟨if i.val=0 then 0 else i.val+a+1,by dsimp [N];split <;> omega⟩

private theorem lm (a b : ℕ) : StrictMono (low a b) := fun _ _ h => h
private theorem hm (a b : ℕ) : StrictMono (high a b) := by
  intro i j h
  change i.val < j.val at h
  change (if i.val=0 then 0 else i.val+a+1) < (if j.val=0 then 0 else j.val+a+1)
  split_ifs <;> omega

def edgeMap {s n : ℕ} (f : Fin s → Fin n) (mon : StrictMono f) :
    (Fin s × Fin s) ↪ (Fin n × Fin n) :=
  (⟨f,mon.injective⟩ : Fin s ↪ Fin n).prodMap ⟨f,mon.injective⟩
abbrev loE (a b : ℕ) := edgeMap (low a b) (lm a b)
abbrev hiE (a b : ℕ) := edgeMap (high a b) (hm a b)

private theorem transported {s n} (f : Fin s → Fin n) (mon : StrictMono f)
    (d e : Fin s × Fin s) : Crosses (edgeMap f mon d) (edgeMap f mon e) ↔ Crosses d e := by
  rcases d with ⟨u,v⟩;rcases e with ⟨w,z⟩
  change Crosses (f u,f v) (f w,f z) ↔ _
  simp only [Crosses,mon.lt_iff_lt]

private theorem lo_diag (a b : ℕ) (d : Fin (a+2) × Fin (a+2)) :
    IsDiag (a+2) d ↔ IsDiag (N a b) (loE a b d) ∧ loE a b d ≠ (0,L a b) := by
  rcases d with ⟨u,v⟩
  change _ ↔ IsDiag _ (low a b u,low a b v) ∧ (low a b u,low a b v) ≠ (0,L a b)
  simp only [ne_eq,Prod.mk.injEq,Fin.ext_iff,IsDiag,low,L,N,Fin.val_zero]
  omega

private theorem hi_diag (a b : ℕ) (d : Fin (b+2) × Fin (b+2)) :
    IsDiag (b+2) d ↔ IsDiag (N a b) (hiE a b d) ∧ hiE a b d ≠ (0,R a b) := by
  rcases d with ⟨u,v⟩
  change _ ↔ IsDiag _ (high a b u,high a b v) ∧ (high a b u,high a b v) ≠ (0,R a b)
  simp only [ne_eq,Prod.mk.injEq,Fin.ext_iff,IsDiag,high,R,N,Fin.val_zero]
  split_ifs <;> simp_all <;> try omega
  have nz : v.val ≠ 0 := fun h => ‹v ≠ 0› (Fin.ext h)
  omega

noncomputable def bridge (a b : ℕ) : Finset (Fin (N a b) × Fin (N a b)) :=
  ({(0,L a b),(0,R a b)} : Finset _).filter (IsDiag _)

def Marked {a b : ℕ} (U : Tri (N a b)) : Prop := bridge a b ⊆ U.val

private theorem lohi (a b : ℕ) (d : Fin (a+2) × Fin (a+2)) (e : Fin (b+2) × Fin (b+2))
    (hd : IsDiag (a+2) d) (he : IsDiag (b+2) e) :
    loE a b d ≠ hiE a b e ∧ ¬Crosses (loE a b d) (hiE a b e) := by
  rcases d with ⟨u,v⟩;rcases e with ⟨w,z⟩
  change (low a b u,low a b v) ≠ (high a b w,high a b z) ∧
    ¬ Crosses (low a b u,low a b v) (high a b w,high a b z)
  have h := he.1
  have k := hd.1
  dsimp at h k
  simp only [ne_eq,Prod.mk.injEq,Fin.ext_iff,Crosses,Fin.lt_def,low,high]
  split_ifs <;> omega

private theorem loBridge (a b : ℕ) (d : Fin (a+2) × Fin (a+2))
    (hd : IsDiag (a+2) d) (e) (he : e ∈ bridge a b) :
    loE a b d ≠ e ∧ ¬Crosses (loE a b d) e := by
  rcases d with ⟨u,v⟩
  rcases (by simpa [bridge] using he : (e=(0,L a b) ∨ e=(0,R a b)) ∧ _) with ⟨(rfl|rfl),_⟩
  all_goals
    change (low a b u,low a b v) ≠ (_,_) ∧ ¬Crosses (low a b u,low a b v) (_,_)
    have h := hd.2
    simp only [ne_eq,Prod.mk.injEq,Fin.ext_iff,Crosses,Fin.lt_def,low,L,R,Fin.val_zero] at *
    omega

private theorem hiBridge (a b : ℕ) (d : Fin (b+2) × Fin (b+2))
    (hd : IsDiag (b+2) d) (e) (he : e ∈ bridge a b) :
    hiE a b d ≠ e ∧ ¬Crosses (hiE a b d) e := by
  rcases d with ⟨u,v⟩
  rcases (by simpa [bridge] using he : (e=(0,L a b) ∨ e=(0,R a b)) ∧ _) with ⟨(rfl|rfl),_⟩
  all_goals
    change (high a b u,high a b v) ≠ (_,_) ∧ ¬Crosses (high a b u,high a b v) (_,_)
    have h := hd.1; have k := hd.2
    simp only [ne_eq,Prod.mk.injEq,Fin.ext_iff,Crosses,Fin.lt_def,high,L,R,Fin.val_zero] at *
    split_ifs <;> simp_all <;> omega

private theorem partition {a b : ℕ} (U : Tri (N a b)) (mark : Marked U)
    (d) (hd : d ∈ U.val) : d ∈ bridge a b ∨
      (∃ e, IsDiag (a+2) e ∧ loE a b e=d) ∨ (∃ e, IsDiag (b+2) e ∧ hiE a b e=d) := by
  classical
  by_cases h : d ∈ bridge a b
  · exact Or.inl h
  right
  have dg := U.prop.1 _ hd
  have neL : d ≠ (0,L a b) := by rintro rfl; exact h (by simp [bridge,dg])
  have neR : d ≠ (0,R a b) := by rintro rfl; exact h (by simp [bridge,dg])
  rcases d with ⟨u,v⟩
  by_cases lo : v.val ≤ a+1
  · left
    have hu := dg.1
    let e : Fin (a+2) × Fin (a+2) := (⟨u.val,by dsimp at hu;omega⟩,⟨v.val,by omega⟩)
    exact ⟨e,(lo_diag a b e).mpr ⟨dg,neL⟩,rfl⟩
  right
  have hi : u.val = 0 ∨ a+2 ≤ u.val := by
    by_contra! z
    have gd := dg.1
    dsimp at gd
    have uv := v.isLt
    dsimp [N] at uv
    by_cases ul : u.val < a+1
    · have val : IsDiag (N a b) (0,L a b) := by dsimp [IsDiag,L,N]; omega
      have br : (0,L a b) ∈ U.val := mark (by simp [bridge,val])
      apply U.prop.2.1 _ br _ hd
      left
      simp only [Fin.lt_def,Fin.val_zero,L]
      omega
    · have val : IsDiag (N a b) (0,R a b) := by dsimp [IsDiag,R,N]; omega
      have br : (0,R a b) ∈ U.val := mark (by simp [bridge,val])
      apply U.prop.2.1 _ br _ hd
      left
      simp only [Fin.lt_def,Fin.val_zero,R]
      omega
  have pre (w : Fin (N a b)) (hw : w.val=0 ∨ a+2 ≤ w.val) :
      ∃ k : Fin (b+2), high a b k = w := by
    rcases hw with h|h
    · exact ⟨0,Fin.ext (by simp [high,h])⟩
    · have lim := w.isLt
      dsimp [N] at lim
      refine ⟨⟨w.val-(a+1),by omega⟩, Fin.ext ?_⟩
      dsimp [high]; split_ifs <;> omega
  obtain ⟨x,hx⟩ := pre u hi
  obtain ⟨y,hy⟩ := pre v (Or.inr (by omega))
  have eq : hiE a b (x,y)=(u,v) := Prod.ext hx hy
  exact ⟨(x,y),(hi_diag a b _).mpr (eq ▸ ⟨dg,neR⟩),eq⟩

private theorem card_small {n : ℕ} (hn : 2 ≤ n) (T : Tri n) :
    T.val.card = n-3 := by
  by_cases h : 3 ≤ n
  · exact triangulation_card h T
  · have emp : T.val = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro ⟨u,v⟩ hd
      have dd := (T.prop.1 _ hd).1
      dsimp at dd; omega
    rw [emp,card_empty]; omega

private theorem count_bridge (a b : ℕ) :
    (bridge a b).card = (if a=0 then 0 else 1) + (if b=0 then 0 else 1) := by
  classical
  have ne : L a b ≠ R a b := by intro h; have := congrArg Fin.val h; dsimp [L,R] at this; omega
  have l : IsDiag (N a b) (0,L a b) ↔ a ≠ 0 := by dsimp [IsDiag,L,N]; omega
  have r : IsDiag (N a b) (0,R a b) ↔ b ≠ 0 := by dsimp [IsDiag,R,N]; omega
  unfold bridge
  rw [filter_insert,filter_singleton]
  split_ifs <;> simp_all

noncomputable def combine (a b : ℕ) (S : Tri (a+2)) (T : Tri (b+2)) : Tri (N a b) :=
  ⟨(S.val.map (loE a b) ∪ T.val.map (hiE a b)) ∪ bridge a b, by
    classical
    have ld (x) (h : x ∈ S.val.map (loE a b)) : IsDiag (N a b) x := by
      obtain ⟨z,hz,rfl⟩ := mem_map.mp h; exact ((lo_diag a b z).mp (S.prop.1 _ hz)).1
    have rd (x) (h : x ∈ T.val.map (hiE a b)) : IsDiag (N a b) x := by
      obtain ⟨z,hz,rfl⟩ := mem_map.mp h; exact ((hi_diag a b z).mp (T.prop.1 _ hz)).1
    have lr (x) (hx : x ∈ S.val.map (loE a b)) (y) (hy : y ∈ T.val.map (hiE a b)) :
        x ≠ y ∧ ¬Crosses x y := by
      obtain ⟨z,hz,rfl⟩ := mem_map.mp hx; obtain ⟨w,hw,rfl⟩ := mem_map.mp hy
      exact lohi a b z w (S.prop.1 _ hz) (T.prop.1 _ hw)
    have lb (x) (hx : x ∈ S.val.map (loE a b)) (y) (hy : y ∈ bridge a b) :
        x ≠ y ∧ ¬Crosses x y := by
      obtain ⟨z,hz,rfl⟩ := mem_map.mp hx
      exact loBridge a b z (S.prop.1 _ hz) y hy
    have rb (x) (hx : x ∈ T.val.map (hiE a b)) (y) (hy : y ∈ bridge a b) :
        x ≠ y ∧ ¬Crosses x y := by
      obtain ⟨z,hz,rfl⟩ := mem_map.mp hx
      exact hiBridge a b z (T.prop.1 _ hz) y hy
    apply triangulation_of_card (by dsimp [N];omega)
    · intro d hd
      rcases mem_union.mp hd with h|h
      · exact (mem_union.mp h).elim (ld _) (rd _)
      · exact (mem_filter.mp h).2
    · intro d hd e he
      simp only [mem_union] at hd he
      rcases hd with (h|h)|h <;> rcases he with (k|k)|k
      · obtain ⟨z,hz,rfl⟩ := mem_map.mp h; obtain ⟨w,hw,rfl⟩ := mem_map.mp k
        exact fun cr => S.prop.2.1 _ hz _ hw ((transported _ (lm a b) z w).mp cr)
      · exact (lr _ h _ k).2
      · exact (lb _ h _ k).2
      · exact fun cr => (lr _ k _ h).2 cr.symm
      · obtain ⟨z,hz,rfl⟩ := mem_map.mp h; obtain ⟨w,hw,rfl⟩ := mem_map.mp k
        exact fun cr => T.prop.2.1 _ hz _ hw ((transported _ (hm a b) z w).mp cr)
      · exact (rb _ h _ k).2
      · exact fun cr => (lb _ k _ h).2 cr.symm
      · exact fun cr => (rb _ k _ h).2 cr.symm
      · have h' := (mem_filter.mp h).1; have k' := (mem_filter.mp k).1
        simp only [mem_insert,mem_singleton] at h' k'
        rcases h' with rfl|rfl <;> rcases k' with rfl|rfl <;> simp [Crosses]
    · rw [card_union_of_disjoint (disjoint_left.mpr (by
          intro x hx hy; rcases mem_union.mp hx with h|h
          · exact (lb _ h _ hy).1 rfl
          · exact (rb _ h _ hy).1 rfl)),
        card_union_of_disjoint (disjoint_left.mpr (fun x hx hy => (lr x hx x hy).1 rfl)),
        card_map,card_map, count_bridge,card_small (by omega) S,card_small (by omega) T]
      dsimp [N]
      split_ifs <;> omega⟩

theorem lo_mem {a b : ℕ} (S : Tri (a+2)) (T : Tri (b+2)) (e)
    (dg : IsDiag (a+2) e) : loE a b e ∈ (combine a b S T).val ↔ e ∈ S.val := by
  change _ ∈ (_ ∪ _) ∪ _ ↔ _
  simp only [mem_union]
  constructor
  · rintro ((h|h)|h)
    · exact mem_map.mp h |>.elim fun _ ⟨mem,eq⟩ => (loE a b).injective eq ▸ mem
    · obtain ⟨d,hd,eq⟩ := mem_map.mp h
      exact False.elim ((lohi a b e d dg (T.prop.1 _ hd)).1 eq.symm)
    · exact False.elim ((loBridge a b e dg _ h).1 rfl)
  · exact fun h => Or.inl (Or.inl (mem_map.mpr ⟨_,h,rfl⟩))

theorem hi_mem {a b : ℕ} (S : Tri (a+2)) (T : Tri (b+2)) (e)
    (dg : IsDiag (b+2) e) : hiE a b e ∈ (combine a b S T).val ↔ e ∈ T.val := by
  change _ ∈ (_ ∪ _) ∪ _ ↔ _
  simp only [mem_union]
  constructor
  · rintro ((h|h)|h)
    · obtain ⟨d,hd,eq⟩ := mem_map.mp h
      exact False.elim ((lohi a b d e (S.prop.1 _ hd) dg).1 eq)
    · exact mem_map.mp h |>.elim fun _ ⟨mem,eq⟩ => (hiE a b).injective eq ▸ mem
    · exact False.elim ((hiBridge a b e dg _ h).1 rfl)
  · exact fun h => Or.inl (Or.inr (mem_map.mpr ⟨_,h,rfl⟩))

/-- Splitting off the face at the marked boundary edge gives two independently
triangulated sectors. The factors of size two are interpreted as empty triangulations. -/
noncomputable def sectorEquiv (a b : ℕ) :
    Tri (a+2) × Tri (b+2) ≃ {U : Tri (N a b) // Marked U} := by
  classical
  apply Equiv.ofBijective (fun q => ⟨combine a b q.1 q.2, by
    intro x hx; exact mem_union_right _ hx⟩)
  constructor
  · rintro ⟨s,t⟩ ⟨u,v⟩ h
    have eq := congrArg (fun y : {U : Tri (N a b) // Marked U} => y.val) h
    change combine a b s t = combine a b u v at eq
    apply Prod.ext <;> apply Subtype.ext <;> apply Finset.ext <;> intro e
    · by_cases dg : IsDiag (a+2) e
      · rw [←lo_mem s t e dg,←lo_mem u v e dg,eq]
      · exact ⟨fun h => (dg (s.prop.1 _ h)).elim, fun h => (dg (u.prop.1 _ h)).elim⟩
    · by_cases dg : IsDiag (b+2) e
      · rw [←hi_mem s t e dg,←hi_mem u v e dg,eq]
      · exact ⟨fun h => (dg (t.prop.1 _ h)).elim, fun h => (dg (v.prop.1 _ h)).elim⟩
  · rintro ⟨U,mark⟩
    let left := univ.filter (fun e => IsDiag (a+2) e ∧ loE a b e ∈ U.val)
    let right := univ.filter (fun e => IsDiag (b+2) e ∧ hiE a b e ∈ U.val)
    obtain ⟨S,s⟩ := AssocPivot.extend left (fun _ h => (mem_filter.mp h).2.1) (by
      intro d hd e he hc
      exact U.prop.2.1 _ (mem_filter.mp hd).2.2 _ (mem_filter.mp he).2.2 ((transported _ (lm a b) d e).mpr hc))
    obtain ⟨T,t⟩ := AssocPivot.extend right (fun _ h => (mem_filter.mp h).2.1) (by
      intro d hd e he hc
      exact U.prop.2.1 _ (mem_filter.mp hd).2.2 _ (mem_filter.mp he).2.2 ((transported _ (hm a b) d e).mpr hc))
    refine ⟨(S,T),Subtype.ext (Subtype.ext (Eq.symm ?_))⟩
    change U.val = (combine a b S T).val
    apply eq_of_subset_of_card_le _ (by rw [triangulation_card (by dsimp [N];omega) U,
      triangulation_card (by dsimp [N];omega) (combine a b S T)])
    intro d hd
    rcases partition U mark d hd with h|⟨e,dg,rfl⟩|⟨e,dg,rfl⟩
    · exact mem_union_right _ h
    · exact (lo_mem _ _ _ dg).mpr (s (mem_filter.mpr ⟨mem_univ _,dg,hd⟩))
    · exact (hi_mem _ _ _ dg).mpr (t (mem_filter.mpr ⟨mem_univ _,dg,hd⟩))

theorem combine_nonspokes {a b : ℕ} (S : Tri (a+2)) (T : Tri (b+2)) :
    nonspokes (combine a b S T) =
      (nonspokes S).map (loE a b) ∪ (nonspokes T).map (hiE a b) := by
  classical
  have high_pos (x : Fin (b+2)) : (high a b x).val ≠ 0 ↔ x.val ≠ 0 := by
    dsimp [high]; split_ifs <;> simp_all
  apply Finset.ext; intro e
  constructor
  · intro h
    obtain ⟨hu,hp⟩ := mem_filter.mp h
    change e ∈ (_ ∪ _) ∪ _ at hu
    simp only [mem_union] at hu ⊢
    rcases hu with (h|h)|h
    · obtain ⟨d,hd,rfl⟩ := mem_map.mp h
      exact .inl (mem_map.mpr ⟨d,mem_filter.mpr ⟨hd,hp⟩,rfl⟩)
    · obtain ⟨d,hd,rfl⟩ := mem_map.mp h
      exact .inr (mem_map.mpr ⟨d,mem_filter.mpr ⟨hd,(high_pos d.1).mp hp⟩,rfl⟩)
    · have he := (mem_filter.mp h).1
      simp only [mem_insert,mem_singleton] at he
      rcases he with rfl|rfl <;> exact (hp rfl).elim
  · intro he
    rcases mem_union.mp he with h|h
    · obtain ⟨d,hd,rfl⟩ := mem_map.mp h
      exact mem_filter.mpr ⟨(lo_mem _ _ _ (S.prop.1 _ (mem_filter.mp hd).1)).mpr (mem_filter.mp hd).1,
        (mem_filter.mp hd).2⟩
    · obtain ⟨d,hd,rfl⟩ := mem_map.mp h
      exact mem_filter.mpr ⟨(hi_mem _ _ _ (T.prop.1 _ (mem_filter.mp hd).1)).mpr (mem_filter.mp hd).1,
        (high_pos d.1).mpr (mem_filter.mp hd).2⟩

theorem sectorEquiv_nonspokes (a b : ℕ) (S : Tri (a+2)) (T : Tri (b+2)) :
    (nonspokes (sectorEquiv a b (S,T)).val).card =
      (nonspokes S).card + (nonspokes T).card := by
  change (nonspokes (combine a b S T)).card = _
  rw [combine_nonspokes,card_union_of_disjoint,card_map,card_map]
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨e,he,rfl⟩ := mem_map.mp hx
  obtain ⟨d,hd,eq⟩ := mem_map.mp hy
  exact (lohi a b e d (S.prop.1 _ (mem_filter.mp he).1) (T.prop.1 _ (mem_filter.mp hd).1)).1 eq.symm

end AssociaSectors

#print axioms AssociaSectors.sectorEquiv_nonspokes
