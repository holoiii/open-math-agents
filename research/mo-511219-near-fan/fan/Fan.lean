import OMAStatements.S_mo_511219

namespace AssociaFan
open OMA.S_mo_511219

/-- The side is present whenever it is an interior diagonal. -/
def Side {n} (T : Tri n) (a b : Fin n) : Prop := IsDiag n (a,b) → (a,b) ∈ T.val

private theorem cross_symm {n} {p q : Fin n × Fin n} (h : Crosses p q) : Crosses q p :=
  h.symm

private theorem diag_if_crossed {n} {p q : Fin n × Fin n} (h : Crosses p q) :
    IsDiag n q := by
  have h₁ := p.1.isLt
  have h₂ := p.2.isLt
  simp only [Crosses, Fin.lt_def] at h
  simp only [IsDiag]
  omega

private theorem no_cross_side {n} {T : Tri n} {e} (he : e ∈ T.val) {a b} (h : Side T a b) :
    ¬Crosses e (a,b) := fun hx => T.property.2.1 e he _ (h (diag_if_crossed hx)) hx

/-- The two outside corners of a longest nonspoke are visible from vertex zero. -/
theorem outside_sides {n} [NeZero n] {T : Tri n} {a b : Fin n}
    (hd : (a,b) ∈ T.val) (mx : ∀ d ∈ T.val, d.1.val ≠ 0 →
      d.2.val - d.1.val ≤ b.val-a.val) : Side T 0 a ∧ Side T 0 b := by
  have loop (v : Fin n) (hv : v=a ∨ v=b) : Side T 0 v := by
    intro diag
    by_contra absent
    obtain ⟨e,he,hx⟩ := T.property.2.2 _ diag absent
    have nc := T.property.2.1 _ hd _ he
    have ab := (T.property.1 _ hd).1
    simp only [Crosses,Fin.lt_def,Fin.val_zero] at hx nc
    have mm := mx e he (by omega)
    rcases hv with rfl | rfl <;> omega
  exact ⟨loop a (Or.inl rfl), loop b (Or.inr rfl)⟩

/-- Flip the diagonal of a quadrilateral bounded by four present polygon sides. -/
theorem flip_at {n} [NeZero n] {T : Tri n} {a j b : Fin n}
    (ha : 0 < a.val) (aj : a < j) (jb : j < b)
    (hd : (a,b) ∈ T.val) (outside : Side T 0 a ∧ Side T 0 b)
    (inside : Side T a j ∧ Side T j b) :
    IsTriangulation n (insert (0,j) (T.val.erase (a,b))) := by
  classical
  have across : Crosses (0,j) (a,b) := Or.inl ⟨by exact ha,aj,jb⟩
  have absent : (0,j) ∉ T.val := fun h => T.property.2.1 _ h _ hd across
  have aj' := aj; have jb' := jb
  change a.val < j.val at aj'
  change j.val < b.val at jb'
  have cross_only {z : Fin n × Fin n} (hz : z ∈ T.val) (hx : Crosses (0,j) z) :
      z = (a,b) := by
    have h₁ := no_cross_side hz outside.1
    have h₂ := no_cross_side hz outside.2
    have h₃ := no_cross_side hz inside.1
    have h₄ := no_cross_side hz inside.2
    simp only [Crosses,Fin.lt_def,Fin.val_zero] at hx h₁ h₂ h₃ h₄
    apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
  constructor
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact diag_if_crossed (cross_symm across)
    · exact T.property.1 _ (Finset.mem_erase.mp hz).2
  constructor
  · intro z hz w hw hx
    rcases Finset.mem_insert.mp hz with rfl | hz <;> rcases Finset.mem_insert.mp hw with rfl | hw
    · rcases hx with h | h <;> exact lt_irrefl _ h.1
    · exact (Finset.mem_erase.mp hw).1 (cross_only (Finset.mem_erase.mp hw).2 hx)
    · exact (Finset.mem_erase.mp hz).1 (cross_only (Finset.mem_erase.mp hz).2 (cross_symm hx))
    · exact T.property.2.1 _ (Finset.mem_erase.mp hz).2 _ (Finset.mem_erase.mp hw).2 hx
  · intro z hdiag hmiss
    let U := insert (0,j) (T.val.erase (a,b))
    have zne : z ≠ (0,j) := fun h => hmiss (h ▸ Finset.mem_insert_self ..)
    have newmem : (0,j) ∈ U := Finset.mem_insert_self .. 
    by_cases removed : z = (a,b)
    · exact ⟨_,newmem,removed ▸ cross_symm across⟩
    have zold : z ∉ T.val := fun hz => hmiss (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨removed,hz⟩))
    obtain ⟨e,he,hx⟩ := T.property.2.2 z hdiag zold
    by_cases isold : e = (a,b)
    swap
    · exact ⟨e,Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨isold,he⟩),hx⟩
    subst e
    by_cases hits : Crosses z (0,j)
    · exact ⟨_,newmem,hits⟩
    have side_conflict (u v : Fin n) (hs : Side T u v) (ne : (u,v) ≠ (a,b)) (hc : Crosses z (u,v)) :
        ∃ e ∈ U, Crosses z e :=
      ⟨(u,v),Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨ne,hs (diag_if_crossed hc)⟩),hc⟩
    have diffz : z.1.val ≠ 0 ∨ z.2.val ≠ j.val := by
      by_contra! h
      exact zne (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
    have quad : Crosses z (0,a) ∨ Crosses z (0,b) ∨ Crosses z (a,j) ∨ Crosses z (j,b) := by
      simp only [Crosses,Fin.lt_def,Fin.val_zero] at hx hits ⊢
      omega
    rcases quad with h|h|h|h
    · exact side_conflict _ _ outside.1 (by intro q; have := congrArg (fun p : Fin n × Fin n => p.1.val) q; simp at this; omega) h
    · exact side_conflict _ _ outside.2 (by intro q; have := congrArg (fun p : Fin n × Fin n => p.1.val) q; simp at this; omega) h
    · exact side_conflict _ _ inside.1 (by simp [jb.ne]) h
    · exact side_conflict _ _ inside.2 (by simp [aj.ne']) h

end AssociaFan
