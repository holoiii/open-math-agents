import OMAStatements.S_mo_198811

/-! The 36-vertex counterexample is due to Haxell and Wdowinski
(arXiv:2309.12150, §3.1), as formalized in the upstream disproof by @alireza-karimi (PR #52081).
Index vertices by class and layer. The two nonzero layers consist of triangles.
An independent transversal must therefore pick a zero in each of four triples,
but the three squares in the zero layer forbid every such choice. -/

namespace Transversal

abbrev V := Fin 12 × Fin 3

def square (x y : Fin 12) : Prop :=
  (x.val % 3 < 2 ∧ y.val % 3 < 2 ∧ x.val / 6 = y.val / 6 ∧ x.val / 3 ≠ y.val / 3) ∨
  (x.val % 3 = 2 ∧ y.val % 3 = 2 ∧ x.val / 6 ≠ y.val / 6)

instance : DecidableRel square := fun _ _ => by unfold square; infer_instance

def edge (u v : V) : Prop :=
  u.2 = v.2 ∧ if u.2 = 0 then square u.1 v.1 else u.1.val / 3 = v.1.val / 3 ∧ u.1 ≠ v.1

instance : DecidableRel edge := fun _ _ => by unfold edge square; infer_instance

def G : SimpleGraph V where
  Adj := edge
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel G.Adj := inferInstanceAs (DecidableRel edge)

def ix (g : Fin 4) (j : Fin 3) : Fin 12 := ⟨3 * g.val + j.val, by omega⟩

end Transversal

open Transversal in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_198811.main) := by
  intro h
  obtain ⟨c, hc, hi⟩ := h 12 (by decide) V G Prod.fst (by decide) (by decide) (by decide)
    (fun u v w hv hw hne he => hne (Prod.ext he (hv.1.symm.trans hw.1)))
  have independent (i j : Fin 12) : ¬ edge (i, (c i).2) (j, (c j).2) := by
    have pair (x) : c x = (x, (c x).2) := Prod.ext (hc x) rfl
    exact fun hadj => hi i j (by rw [pair i, pair j]; exact hadj)
  have triangle : ∀ g : Fin 4, ∃ j : Fin 3, (c (ix g j)).2 = 0 := by
    intro g
    let layer := fun j => (c (ix g j)).2
    have obstruction : ∀ (s : Fin 3 → Fin 3), (∀ j, s j ≠ 0) →
        ∃ i j, edge (ix g i, s i) (ix g j, s j) := by
      fin_cases g <;> decide
    by_contra! missing
    obtain ⟨i,j,hij⟩ := obstruction layer missing
    exact independent _ _ hij
  choose z hz using triangle
  have squares : ∀ z : Fin 4 → Fin 3, ∃ g h, square (ix g (z g)) (ix h (z h)) := by decide
  obtain ⟨a,b,hab⟩ := squares z
  apply independent (ix a (z a)) (ix b (z b))
  simp [edge, hz, hab]
