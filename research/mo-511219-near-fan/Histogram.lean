import Exact

namespace AssocHist
open OMA.S_mo_511219 AssocPivot AssociaFan Finset
open scoped Classical

/-- Count the objects in class C at integer grade z; negative grades have count zero. -/
noncomputable def fiber {X : Type*} [Fintype X] (C : X → Prop) (h : X → ℕ) (z : ℤ) : ℤ :=
  ∑ x, if C x ∧ (h x : ℤ) = z then 1 else 0

theorem fiber_ncard {X : Type*} [Fintype X] (C : X → Prop) (h : X → ℕ) (z : ℤ) :
    fiber C h z = (Set.ncard {x | C x ∧ (h x : ℤ) = z} : ℤ) := by
  classical
  rw [fiber,Finset.sum_boole]
  congr 1
  rw [←Set.ncard_coe_finset]
  congr 1
  ext; simp

noncomputable def allAt {n : ℕ} (z : ℤ) : ℤ :=
  (Set.ncard {U : Tri n | ((nonspokes U).card : ℤ) = z} : ℤ)
noncomputable def earsAt {n : ℕ} (l r : Fin n) (z : ℤ) : ℤ :=
  (Set.ncard {U : Tri n | (l,r) ∈ U.val ∧ ((nonspokes U).card : ℤ) = z} : ℤ)
noncomputable def obliqueAt {n : ℕ} [NeZero n] (j : Fin n) (z : ℤ) : ℤ :=
  (Set.ncard {U : Tri n | ((0,j) ∉ U.val ∧ (U.val.filter (incident j)).card=1) ∧
    ((nonspokes U).card : ℤ) = z} : ℤ)

/-- Regrade the three disjoint classes by minus one, zero, or plus one. -/
theorem regrade {X : Type*} [Fintype X] (h : X → ℕ) (C D : X → Prop)
    (disjoint : ∀ x, C x → ¬D x) (s : X → ℤ)
    (spec : ∀ x, s x = (h x : ℤ) + (if C x then -1 else if D x then 0 else 1))
    (z : ℤ) : (Set.ncard {x | s x = z} : ℤ) =
      fiber (fun _ => True) h (z-1) + fiber C h (z+1) - fiber C h (z-1) +
      fiber D h z - fiber D h (z-1) := by
  classical
  have eq : (Set.ncard {x | s x = z} : ℤ) = ∑ x, if s x = z then 1 else 0 := by
    rw [Finset.sum_boole]; congr 1; rw [←Set.ncard_coe_finset]; congr 1; ext; simp
  rw [eq]
  simp only [fiber,←sum_add_distrib,←sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  have hs := spec x
  have hx := disjoint x
  by_cases c : C x
  · have d := hx c
    simp only [c,d,hs,if_true,if_false,true_and,false_and]
    split_ifs <;> omega
  · by_cases d : D x
    · simp only [c,d,hs,if_false,if_true,true_and,false_and]
      split_ifs <;> omega
    · simp only [c,d,hs,if_false,true_and,false_and]
      split_ifs <;> omega

theorem near_hist {n : ℕ} [NeZero n] (j l r : Fin n)
    (hl : l.val+1=j.val) (hr : j.val+1=r.val) (hsp : IsDiag n (0,j)) (z : ℤ) :
    (Set.ncard {U : Tri n | level j U = z} : ℤ) =
      allAt (n:=n) (z-1) + earsAt l r (z+1) - earsAt l r (z-1) +
        obliqueAt j z - obliqueAt j (z-1) := by
  classical
  let : Finite (Tri n) := inferInstanceAs (Finite {s : Finset (Fin n × Fin n) // IsTriangulation n s})
  let : Fintype (Tri n) := Fintype.ofFinite _
  let C (U : Tri n) := (l,r) ∈ U.val
  let D (U : Tri n) := (0,j) ∉ U.val ∧ (U.val.filter (incident j)).card=1
  have valid : IsDiag n (l,r) := by
    have hj : 2 ≤ j.val := hsp.1
    change l.val + 2 ≤ r.val ∧ ¬(l.val=0 ∧ r.val+1=n)
    omega
  have empty_iff (U : Tri n) : C U ↔ (U.val.filter (incident j)).card=0 := by
    rw [Finset.card_eq_zero,eq_empty_iff_forall_notMem]
    change (l,r) ∈ U.val ↔ _
    rw [ear_mem_iff U j l r hl hr valid]
    constructor
    · intro h e he; exact h e (mem_filter.mp he).1 (mem_filter.mp he).2
    · intro h e he hi; exact h e (mem_filter.mpr ⟨he,hi⟩)
  have disj (U : Tri n) (h : C U) : ¬D U := by
    have e := (empty_iff U).mp h
    rintro ⟨_,e'⟩; omega
  have spec (U : Tri n) : level j U =
      ((nonspokes U).card : ℤ) + (if C U then -1 else if D U then 0 else 1) := by
    have e := empty_iff U
    have forbid : C U → (0,j) ∉ U.val := fun h mem =>
      (ear_mem_iff U j l r hl hr valid).mp h _ mem (.inr rfl)
    unfold level rebate
    by_cases c : C U
    · have no := forbid c; have emp := e.mp c
      simp [c,no,emp]; omega
    · have pos : 0 < (U.val.filter (incident j)).card := by exact Nat.pos_of_ne_zero (fun h => c (e.mpr h))
      by_cases has : (0,j) ∈ U.val
      · have noD : ¬D U := fun h => h.1 has
        simp [c,has,noD]
      · by_cases one : (U.val.filter (incident j)).card=1
        · have d : D U := ⟨has,one⟩
          simp [c,has,one,d]
        · have noD : ¬ D U := fun h => one h.2
          simp [c,has,noD]; omega
  have R := regrade (fun U : Tri n => (nonspokes U).card) C D disj (level j) (fun x => by have hx := spec x; by_cases a : C x <;> by_cases b : D x <;> simpa [a,b] using hx) z
  simp only [fiber_ncard,true_and] at R
  exact R
end AssocHist
