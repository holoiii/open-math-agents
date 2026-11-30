import Mathlib
import OMAStatements.S_mo_510979
namespace SwapSchedules
open OMA.S_mo_510979

/-- Each trade records the two arrivals, with repetitions retained for counting. -/
private def arrivals {n : ℕ} (state : Fin n → Fin n) :
    List (Fin n × Fin n) → List (Fin n × Fin n)
  | [] => []
  | p :: ps => (p.1, state p.2) :: (p.2, state p.1) ::
      arrivals (fun j => state (Equiv.swap p.1 p.2 j)) ps

private theorem arrivals_length {n : ℕ} (xs : List (Fin n × Fin n)) (state : Fin n → Fin n) :
    (arrivals state xs).length = 2*xs.length := by
  induction xs generalizing state with
  | nil => rfl
  | cons p ps ih => simp [arrivals, ih]; omega

private theorem recorded {n : ℕ} (xs : List (Fin n × Fin n)) (t : ℕ)
    (state : Fin n → Fin n) (i : Fin n) :
    let final := ((xs.take t).foldl (fun st p j => st (Equiv.swap p.1 p.2 j)) state) i
    final = state i ∨ (i, final) ∈ arrivals state xs := by
  induction xs generalizing t state with
  | nil => exact Or.inl (by simp)
  | cons p ps ih =>
    cases t with
    | zero => exact Or.inl rfl
    | succ t =>
      obtain eq | mem := ih t (fun j => state (Equiv.swap p.1 p.2 j))
      · by_cases ha : i = p.1
        · subst i
          right
          simp only [List.take_succ_cons, List.foldl_cons, arrivals, List.mem_cons]
          exact Or.inl (Prod.ext rfl (eq.trans (by simp)))
        · by_cases hb : i = p.2
          · subst i
            right
            simp only [List.take_succ_cons, List.foldl_cons, arrivals, List.mem_cons]
            exact Or.inr (Or.inl (Prod.ext rfl (eq.trans (by simp))))
          · exact Or.inl (eq.trans (by simp [Equiv.swap_apply_of_ne_of_ne ha hb]))
      · right
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem)

/-- JetfiRex's counting bound: the initial n holdings and the two arrivals per trade
must include all n² box/token pairs. -/
theorem lower {n : ℕ} {xs : List (Fin n × Fin n)} (h : Complete xs) :
    n.choose 2 ≤ xs.length := by
  let ledger := List.ofFn (fun i : Fin n => (i,i)) ++ arrivals id xs
  have all_mem (p : Fin n × Fin n) : p ∈ ledger := by
    obtain ⟨t,ht⟩ := h.2 p.1 p.2
    have hr := recorded xs t.val id p.1
    change tokenAt xs t.val p.1 = p.1 ∨ (p.1, tokenAt xs t.val p.1) ∈ arrivals id xs at hr
    rw [ht] at hr
    obtain e | seen := hr
    · apply List.mem_append_left
      exact List.mem_ofFn.mpr ⟨p.1, Prod.ext rfl e.symm⟩
    · exact List.mem_append_right _ seen
  have count : n*n ≤ ledger.length := by
    calc
      n*n = (Finset.univ : Finset (Fin n × Fin n)).card := by simp
      _ ≤ ledger.toFinset.card := Finset.card_le_card fun p _ => List.mem_toFinset.mpr (all_mem p)
      _ ≤ ledger.length := List.toFinset_card_le _
  simp only [ledger, List.length_append, List.length_ofFn, arrivals_length] at count
  rw [Nat.choose_two_right, Nat.mul_sub, Nat.mul_one]
  omega

theorem least_of_witness {n : ℕ}
    (w : ∃ xs : List (Fin n × Fin n), xs.length = n.choose 2 ∧ Complete xs) :
    IsLeast {t : ℕ | ∃ xs : List (Fin n × Fin n), xs.length = t ∧ Complete xs} (n.choose 2) := by
  refine ⟨w, ?_⟩
  rintro t ⟨xs, rfl, h⟩
  exact lower h
end SwapSchedules
#print axioms SwapSchedules.lower
