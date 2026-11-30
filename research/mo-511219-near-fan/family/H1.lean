import Exact
import OMAReductions.R_mo_511219_R1
theorem AssociaChecked.child1 : OMA.R_mo_511219_R1.H1 := by
  classical
  intro n inst hn
  let fan := AssociaFan.theFan n
  have reach (A B : OMA.S_mo_511219.Tri n) :
      (OMA.S_mo_511219.assoc n).Reachable A B :=
    (show (OMA.S_mo_511219.assoc n).Reachable A fan from ⟨(AssociaFan.walk_to_fan A).choose⟩).trans
      (show (OMA.S_mo_511219.assoc n).Reachable B fan from ⟨(AssociaFan.walk_to_fan B).choose⟩).symm
  constructor
  · intro T root k
    have eq : T = fan := Subtype.ext root
    subst T
    apply congrArg Set.ncard
    ext U
    change ((_ ∧ (OMA.S_mo_511219.assoc n).dist fan U = k) ↔
        (AssociaFan.nonspokes U).card = k)
    rw [SimpleGraph.dist_comm,AssociaFan.dist_to_fan hn U]
    simp [reach]
  · intro T j l r hl hr hsp root k
    have eq : T = AssociaEarMetric.nearFan j l r hl hr hsp := Subtype.ext root
    subst T
    apply congrArg Set.ncard
    ext U
    change ((_ ∧ (OMA.S_mo_511219.assoc n).dist (AssociaEarMetric.nearFan j l r hl hr hsp) U = k)
      ↔ AssocPivot.level j U = (k : ℤ))
    rw [SimpleGraph.dist_comm,←AssocPivot.distance_near_fan j l r hl hr hsp U]
    simp [reach]
