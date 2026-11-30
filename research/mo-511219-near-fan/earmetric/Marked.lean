import earmetric.Sectors

namespace AssociaSectors
open OMA.S_mo_511219 AssocPivot AssociaFan AssociaEarMetric Finset
open scoped Classical

theorem sides_iff_origin_flip {n} [NeZero n] (T : Tri n) (j l r : Fin n)
    (hl : l.val+1=j.val) (hr : j.val+1=r.val) (hsp : IsDiag n (0,j))
    (ear : (l,r) ∈ T.val) :
    Side T 0 l ∧ Side T 0 r ↔ ∃ V : Tri n, V.val=insert (0,j) (T.val.erase (l,r)) := by
  have hj : 2 ≤ j.val := hsp.1
  constructor
  · intro hs
    refine ⟨⟨_,flip_at (by omega : 0 < l.val) (Fin.lt_def.mpr (by omega : l.val<j.val))
      (Fin.lt_def.mpr (by omega : j.val<r.val)) ear hs ?_⟩,rfl⟩
    constructor <;> intro dg <;> have h := dg.1 <;> dsimp at h <;> omega
  · rintro ⟨V,eq⟩
    have fresh : (0,j) ∉ T.val := fun h =>
      (ear_mem_iff T j l r hl hr (T.prop.1 _ ear)).mp ear _ h (.inr rfl)
    apply (pivot_endpoints T V l r j ear (by simp [eq]) fresh ?_).2
    intro d hd diff
    rw [eq]
    exact mem_insert_of_mem (mem_erase.mpr ⟨diff,hd⟩)

def J (a b : ℕ) : Fin (N a b+1) := ⟨a+2,by dsimp [N];omega⟩
def LL (a b : ℕ) : Fin (N a b+1) := ⟨a+1,by dsimp [N];omega⟩
def RR (a b : ℕ) : Fin (N a b+1) := ⟨a+3,by dsimp [N];omega⟩
theorem js (a b : ℕ) : IsDiag (N a b+1) (0,J a b) := by dsimp [IsDiag,J,N];omega

noncomputable abbrev earPolygon (a b : ℕ) (S : Tri (N a b)) : Tri (N a b+1) :=
  insertEar (J a b) (LL a b) (RR a b) rfl rfl (js a b) S

theorem marked_iff_sides (a b : ℕ) (S : Tri (N a b)) :
    Marked S ↔ Side (earPolygon a b S) 0 (LL a b) ∧ Side (earPolygon a b S) 0 (RR a b) := by
  have leq : skipEdge (J a b) (0,L a b) = (0,LL a b) := by
    apply Prod.ext <;> apply Fin.ext <;> dsimp [skipEdge,Function.Embedding.prodMap,skip,L,LL,J] <;> split_ifs; all_goals omega
  have req : skipEdge (J a b) (0,R a b) = (0,RR a b) := by
    apply Prod.ext <;> apply Fin.ext <;> dsimp [skipEdge,Function.Embedding.prodMap,skip,R,RR,J] <;> split_ifs; all_goals omega
  have neq (v : Fin (N a b+1)) : (0,v) ≠ (LL a b,RR a b) := by
    intro eq
    have h := congrArg (fun p : Fin (N a b+1) × Fin (N a b+1) => p.1.val) eq
    dsimp [LL] at h; omega
  have mem (e) (v : Fin (N a b+1)) (eq : skipEdge (J a b) e = (0,v)) :
      (0,v) ∈ (earPolygon a b S).val ↔ e ∈ S.val := by
    change _ ∈ insert _ (S.val.map _) ↔ _
    rw [mem_insert]
    rw [or_iff_right (neq v),←eq,mem_map]
    constructor
    · rintro ⟨d,hd,he⟩
      exact (skipEdge _).injective he ▸ hd
    · exact fun h => ⟨_,h,rfl⟩
  have dl : IsDiag (N a b+1) (0,LL a b) ↔ IsDiag (N a b) (0,L a b) := by
    dsimp [IsDiag,L,LL,N]; omega
  have dr : IsDiag (N a b+1) (0,RR a b) ↔ IsDiag (N a b) (0,R a b) := by
    dsimp [IsDiag,R,RR,N]; omega
  constructor
  · intro mark
    exact ⟨fun h => (mem _ _ leq).mpr (mark (by simp [bridge,dl.mp h])),
      fun h => (mem _ _ req).mpr (mark (by simp [bridge,dr.mp h]))⟩
  · intro side e he
    rcases (by simpa [bridge] using he : (e=(0,L a b) ∨ e=(0,R a b)) ∧ _) with ⟨(rfl|rfl),dg⟩
    · exact (mem _ _ leq).mp (side.1 (dl.mpr dg))
    · exact (mem _ _ req).mp (side.2 (dr.mpr dg))

theorem marked_iff_origin_flip (a b : ℕ) (S : Tri (N a b)) :
    Marked S ↔ ∃ V : Tri (N a b+1),
      V.val = insert (0,J a b) ((earPolygon a b S).val.erase (LL a b,RR a b)) := by
  rw [marked_iff_sides]
  exact sides_iff_origin_flip _ _ _ _ rfl rfl (js a b) (mem_insert_self ..)

end AssociaSectors
#print axioms AssociaSectors.marked_iff_origin_flip
