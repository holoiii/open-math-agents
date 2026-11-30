import OMAReductions.R_mo_511219_R1
namespace AssociaChecked
open OMA.S_mo_511219 OMA.R_mo_511219_R1
open scoped Classical

/-- Every shell of the fan and its one-flip neighbors is log-concave,
uniformly in the polygon size, including arbitrary graph-automorphic images. -/
theorem family_from_checked_children (geometry : H1) (counting : H2) (bounds : H3)
    (n : ℕ) [NeZero n] (hn : 3 ≤ n) (X : Tri n) (f : (assoc n) ≃g (assoc n)) :
  let Fset := Finset.univ.filter (fun d : Fin n × Fin n => IsDiag n d ∧ d.1.val = 0)
  let fam (X : Tri n) := X.val = Fset ∨ ∃ j l r : Fin n,
    l.val+1 = j.val ∧ j.val+1 = r.val ∧ IsDiag n (0,j) ∧
    X.val = insert (l,r) (Fset.erase (0,j))
  fam X → ∀ k : ℕ, 1 ≤ k → s n (f X) (k-1) * s n (f X) (k+1) ≤ s n (f X) k ^ 2 := by
  classical
  intro Fset fam mem k hk
  simp only [NearShell.invariant]
  obtain ⟨af,an⟩ := geometry n hn
  obtain ⟨bf,bn⟩ := counting n hn
  obtain ⟨cf,cn⟩ := bounds n hn k hk
  rcases mem with root | ⟨j,l,r,hl,hr,v,root⟩
  · have eq (u : ℕ) := (congrArg (fun z : ℕ => (z:ℤ)) (af X root u)).trans (bf u)
    rw [←eq,←eq,←eq] at cf
    exact_mod_cast cf
  · have eq (u : ℕ) := (congrArg (fun z : ℕ => (z:ℤ)) (an X j l r hl hr v root u)).trans (bn j v u)
    have hj : 2 ≤ j.val := v.1
    have hj' : j.val+2 ≤ n := by have := v.2; simp only [Fin.val_zero,true_and] at this; omega
    have c := cn j hj hj'
    rw [←eq,←eq,←eq] at c
    exact_mod_cast c


end AssociaChecked
#print axioms AssociaChecked.family_from_checked_children
