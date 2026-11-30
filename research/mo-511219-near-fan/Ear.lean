import Extend
import Pivot
namespace AssocPivot
open OMA.S_mo_511219 Finset

def incident {n} (j : Fin n) (d : Fin n × Fin n) : Prop := d.1 = j ∨ d.2 = j

instance {n} (j : Fin n) (d : Fin n × Fin n) : Decidable (incident j d) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- All registered diagonals which meet the open ear cut must have endpoint j. -/
theorem crosses_ear_iff {n : ℕ} (j l r : Fin n) (left : l.val+1 = j.val)
    (right : j.val+1 = r.val) (d : Fin n × Fin n) (valid : IsDiag n d) :
    Crosses (l,r) d ↔ incident j d := by
  rcases d with ⟨a,b⟩
  change a.val + 2 ≤ b.val ∧ _ at valid
  change (l.val < a.val ∧ a.val < r.val ∧ r.val < b.val ∨
    a.val < l.val ∧ l.val < b.val ∧ b.val < r.val) ↔ a = j ∨ b = j
  simp only [Fin.ext_iff]
  omega

theorem ear_mem_iff {n} (U : Tri n) (j l r : Fin n)
    (left : l.val+1 = j.val) (right : j.val+1 = r.val) (valid : IsDiag n (l,r)) :
    (l,r) ∈ U.val ↔ ∀ d ∈ U.val, ¬ incident j d := by
  constructor
  · intro hm d hd inc
    exact U.property.2.1 _ hm _ hd ((crosses_ear_iff j l r left right d (U.property.1 _ hd)).mpr inc)
  · intro empty
    by_contra absent
    obtain ⟨d,hd,h⟩ := U.property.2.2 _ valid absent
    exact empty _ hd ((crosses_ear_iff j l r left right d (U.property.1 _ hd)).mp h)

theorem unique_incident_flip {n} (U : Tri n) (j l r : Fin n)
    (left : l.val+1 = j.val) (right : j.val+1 = r.val) (valid : IsDiag n (l,r))
    (pure : ∀ V : Tri n, V.val.card = U.val.card)
    (d : Fin n × Fin n) (hd : d ∈ U.val) (hit : incident j d)
    (unique : ∀ e ∈ U.val, incident j e → e = d) :
    ∃ V : Tri n, V.val = insert (l,r) (U.val.erase d) := by
  apply exchange U d (l,r) pure hd valid
  · exact (crosses_ear_iff j l r left right d (U.property.1 _ hd)).mpr hit
  · intro e he cross
    exact unique e he ((crosses_ear_iff j l r left right e (U.property.1 _ he)).mp cross)

/-- Before the central spoke is present, growing another spoke cannot remove
any diagonal at j, provided j is an interior vertex of the fan's index range. -/
theorem spoke_exchange_preserves {n} [NeZero n] (U V : Tri n) (j c a b : Fin n)
    (valid : IsDiag n (0,j)) (absent : (0,j) ∉ U.val)
    (dropped : (a,b) ∈ U.val) (fresh : (0,c) ∉ U.val)
    (eq : V.val = insert (0,c) (U.val.erase (a,b))) (other : c ≠ j) :
    V.val.filter (incident j) = U.val.filter (incident j) := by
  have keep : ∀ d ∈ U.val, d ≠ (a,b) → d ∈ V.val := by
    intro d hd h
    rw [eq]; exact mem_insert_of_mem (mem_erase.mpr ⟨h,hd⟩)
  obtain ⟨_,pa,pb⟩ := pivot_endpoints U V a b c dropped (by simp [eq]) fresh keep
  have ja : a ≠ j := by rintro rfl; exact absent (pa valid)
  have jb : b ≠ j := by rintro rfl; exact absent (pb valid)
  have zj : (0:Fin n) ≠ j := by
    intro h
    have := valid.1
    simp [←h] at this
  ext d
  simp only [mem_filter]
  constructor
  · rintro ⟨hd,h⟩
    rw [eq,mem_insert] at hd
    rcases hd with rfl|hd
    · exact False.elim (h.elim zj other)
    · exact ⟨mem_of_mem_erase hd,h⟩
  · rintro ⟨hd,h⟩
    refine ⟨keep _ hd ?_,h⟩
    rintro rfl
    exact h.elim ja jb

end AssocPivot
