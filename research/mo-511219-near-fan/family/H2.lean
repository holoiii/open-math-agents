import Histogram
import earmetric.Fibers
import fan.Partner
import OMAReductions.R_mo_511219_R1

namespace AssociaH2
open OMA.S_mo_511219 AssocHist AssocPivot AssociaFan AssociaSectors AssociaFibers
open scoped Classical

private theorem all_nat {n} [NeZero n] (hn : 3 ≤ n) (q : ℕ) :
    allAt (n:=n) (q:ℤ) = NearFan.F n q := by
  simpa [allAt,nonspokes,NearFan.F] using AssociaTrees.fan_formula hn q

private theorem ear_nat (a b q : ℕ) :
    earsAt (LL a b) (RR a b) (q:ℤ) = NearFan.shift (NearFan.F (N a b)) 1 q := by
  simpa [earsAt,raw] using ear_fiber a b q

private theorem oblique_nat (a b q : ℕ) :
    obliqueAt (J a b) (q:ℤ) = NearFan.shift (NearFan.F (N a b)) 1 q -
      NearFan.shift (NearFan.P (N a b+1) (a+2)) 1 q := by
  let j := J a b;let l := LL a b;let r := RR a b
  have h := AssociaPartner.split_count (by dsimp [N];omega) j l r rfl rfl (js a b) q
  have hz := congrArg (fun t : ℕ => (t:ℤ)) h
  rw [Nat.cast_add] at hz
  have mark := marked_fiber a b q
  have ears := ear_fiber a b q
  change (Set.ncard {u : Tri (N a b+1) | AssociaPartner.oblique j u ∧ raw u=q}:ℤ) +
    (Set.ncard {u : Tri (N a b+1) | (l,r)∈u.val ∧ Origin u ∧ raw u=q}:ℤ) =
    (Set.ncard {u : Tri (N a b+1) | (l,r)∈u.val ∧ raw u=q}:ℤ) at hz
  have assocSet : {u : Tri (N a b+1) | (l,r)∈u.val ∧ Origin u ∧ raw u=q} =
      {u | ((LL a b,RR a b)∈u.val ∧ Origin u) ∧ raw u=q} := by ext; simp [l,r,and_assoc]
  rw [assocSet,mark,ears] at hz
  have claim : (Set.ncard {u : Tri (N a b+1) | AssociaPartner.oblique j u ∧ raw u=q}:ℤ) = _ :=
    eq_sub_of_add_eq hz
  simpa [obliqueAt,AssociaPartner.oblique,j,raw] using claim

private theorem minus_one (n : ℕ) [NeZero n] (j l r : Fin n) :
    allAt (n:=n) (-1)=0 ∧ earsAt l r (-1)=0 ∧ obliqueAt j (-1)=0 := by
  simp [allAt,earsAt,obliqueAt]

private theorem normalized (a b k : ℕ) :
    (Set.ncard {U : Tri (N a b+1) | level (J a b) U = (k:ℤ)} : ℤ) =
      NearFan.N (N a b+1) (a+2) k := by
  have h := near_hist (J a b) (LL a b) (RR a b) rfl rfl (js a b) (k:ℤ)
  rw [h]
  have hn : 3 ≤ N a b+1 := by dsimp [N];omega
  have diff : N a b + 1 - 1 = N a b := by omega
  cases k with
  | zero =>
    rw [Nat.cast_zero,zero_sub,zero_add]
    obtain ⟨base,ear,oblique⟩ := minus_one _ (J a b) (LL a b) (RR a b)
    change allAt (n:=_) (-1) + earsAt _ _ ((1:ℕ):ℤ) - earsAt _ _ (-1) +
      obliqueAt _ ((0:ℕ):ℤ) - obliqueAt _ (-1) = _
    rw [base,ear,oblique,ear_nat,oblique_nat]
    simp [NearFan.N,NearFan.shift,diff]
  | succ v =>
    rw [show ((v+1:ℕ):ℤ)-1=(v:ℤ) by omega, show ((v+1:ℕ):ℤ)+1=((v+2:ℕ):ℤ) by omega]
    rw [all_nat hn,ear_nat,ear_nat,oblique_nat,oblique_nat]
    cases v <;> simp [NearFan.N,NearFan.shift,diff] <;> ring

end AssociaH2

theorem AssociaChecked.child2 : OMA.R_mo_511219_R1.H2 := by
  classical
  intro n _ hn
  constructor
  · exact AssociaTrees.fan_formula hn
  · intro j hsp k
    change (Set.ncard {U : OMA.S_mo_511219.Tri n | AssocPivot.level j U=(k:ℤ)} : ℤ) =
      NearFan.N n j.val k
    have hj : 2 ≤ j.val := hsp.1
    have last : j.val + 1 ≠ n := fun e => hsp.2 ⟨rfl,e⟩
    obtain ⟨a,b,eq,he⟩ : ∃ a b : ℕ, n = AssociaSectors.N a b+1 ∧ j.val=a+2 := by
      refine ⟨j.val-2,n-j.val-2,?_,by omega⟩
      dsimp [AssociaSectors.N]; omega
    subst n
    have je : j = AssociaSectors.J a b := Fin.ext he
    rw [je]
    exact AssociaH2.normalized a b k

#print axioms AssociaChecked.child2
