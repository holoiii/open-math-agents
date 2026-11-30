import fan.Shell
import ballot.Count

namespace AssociaTrees
open AssociaFan OMA.S_mo_511219 AssociaPurity Finset
open scoped Classical

theorem fan_formula {n : ℕ} [NeZero n] (hn : 3 ≤ n) (k : ℕ) :
    ((Set.ncard {U : Tri n | (U.val.filter (fun d => d.1.val ≠ 0)).card = k} : ℕ) : ℤ) =
    (if n ≤ 2 then (if k=0 then 1 else 0) else if k ≤ n-3 then
       (((n-2-k) * (n-3+k).choose k / (n-2) : ℕ) : ℤ) else 0) := by
  rw [if_neg (by omega)]
  by_cases small : k ≤ n-3
  · have seteq : {U : Tri n | (U.val.filter (fun d => d.1.val ≠ 0)).card=k} =
        {U : Tri n | (assoc n).Reachable (theFan n) U ∧ (assoc n).dist (theFan n) U=k} := by
      ext U
      obtain ⟨p,_⟩ := walk_to_fan U
      have rr : (assoc n).Reachable (theFan n) U :=
        (show (assoc n).Reachable U (theFan n) from ⟨p⟩).symm
      simp [rr,SimpleGraph.dist_comm (u:=theFan n) (v:=U), dist_to_fan hn,nonspokes]
    rw [seteq,if_pos small]
    change ((s n (theFan n) k : ℕ):ℤ) = _
    rw [fan_shell hn,card_distance_eq (by omega) (by omega),show n-2+k-1=n-3+k by omega]
  · have empty : {U : Tri n | (U.val.filter (fun d => d.1.val ≠ 0)).card=k} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro U h
      change (U.val.filter _).card=k at h
      have b := card_le_card (filter_subset (fun d : Fin n × Fin n => d.1.val ≠ 0) U.val)
      rw [triangulation_card hn U,h] at b
      omega
    rw [empty,if_neg small];simp

end AssociaTrees
#print axioms AssociaTrees.fan_formula
