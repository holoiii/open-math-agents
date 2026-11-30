import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2
import Mathlib

/-!
# Multiplicities of nine residues modulo 30

A repeated residue with a unit-distance neighbor can be translated and scaled
to the prefix 0, 0, 1. If all residues are distinct, the affine search instead
starts with a single zero. Three copies of the same residue give a third branch.
The remaining branch has a repeated residue and all neighbors of every repeated
residue lie at nonunit distance. The multiplicities and the unit-distance test
are invariant under translations and multiplication by units modulo 420.

Each branch asks for two distinct subsets with equal translated sum at the
same anchor. Taking the divisor to be 420 makes that collision a strict
violation of the projected capacity bound.
-/

open Finset
namespace OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H3_R1

/-- Distinct residue classes force an anchored collision. -/
def H1 : Prop :=
  ∀ A : Finset (ZMod 420), A.card = 9 → (0 : ZMod 420) ∈ A →
    AddSubgroup.closure (A : Set (ZMod 420)) = ⊤ →
    (∀ a ∈ A, ∀ b ∈ A, ¬ IsUnit (b - a)) →
    ¬ (∃ r : ℕ, 2 ≤ (A.filter (fun x => x.val % 30 = r)).card) →
    ∃ a ∈ A, ∃ S ∈ (A.erase a).powerset, ∃ T ∈ (A.erase a).powerset,
      S ≠ T ∧ (∑ x ∈ S, (x - a)) = ∑ x ∈ T, (x - a)

/-- A residue class of multiplicity at least three force an anchored collision. -/
def H2 : Prop :=
  ∀ A : Finset (ZMod 420), A.card = 9 → (0 : ZMod 420) ∈ A →
    AddSubgroup.closure (A : Set (ZMod 420)) = ⊤ →
    (∀ a ∈ A, ∀ b ∈ A, ¬ IsUnit (b - a)) →
    (∃ r : ℕ, 3 ≤ (A.filter (fun x => x.val % 30 = r)).card) →
    ∃ a ∈ A, ∃ S ∈ (A.erase a).powerset, ∃ T ∈ (A.erase a).powerset,
      S ≠ T ∧ (∑ x ∈ S, (x - a)) = ∑ x ∈ T, (x - a)

/-- A double class with a unit-distance neighbor force an anchored collision. -/
def H3 : Prop :=
  ∀ A : Finset (ZMod 420), A.card = 9 → (0 : ZMod 420) ∈ A →
    AddSubgroup.closure (A : Set (ZMod 420)) = ⊤ →
    (∀ a ∈ A, ∀ b ∈ A, ¬ IsUnit (b - a)) →
    (¬ (∃ r : ℕ, 3 ≤ (A.filter (fun x => x.val % 30 = r)).card)) → (∃ r : ℕ, 2 ≤ (A.filter (fun x => x.val % 30 = r)).card ∧ ∃ x ∈ A, (Nat.dist (x.val % 30) r).Coprime 30) →
    ∃ a ∈ A, ∃ S ∈ (A.erase a).powerset, ∃ T ∈ (A.erase a).powerset,
      S ≠ T ∧ (∑ x ∈ S, (x - a)) = ∑ x ∈ T, (x - a)

/-- Double classes isolated from unit-distance neighbors force an anchored collision. -/
def H4 : Prop :=
  ∀ A : Finset (ZMod 420), A.card = 9 → (0 : ZMod 420) ∈ A →
    AddSubgroup.closure (A : Set (ZMod 420)) = ⊤ →
    (∀ a ∈ A, ∀ b ∈ A, ¬ IsUnit (b - a)) →
    (¬ (∃ r : ℕ, 3 ≤ (A.filter (fun x => x.val % 30 = r)).card)) → (∃ r : ℕ, 2 ≤ (A.filter (fun x => x.val % 30 = r)).card) → ¬ (∃ r : ℕ, 2 ≤ (A.filter (fun x => x.val % 30 = r)).card ∧ ∃ x ∈ A, (Nat.dist (x.val % 30) r).Coprime 30) →
    ∃ a ∈ A, ∃ S ∈ (A.erase a).powerset, ∃ T ∈ (A.erase a).powerset,
      S ≠ T ∧ (∑ x ∈ S, (x - a)) = ∑ x ∈ T, (x - a)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2.H3 := by
  classical
  intro distinct triple adjacent isolated A size zero gen non
  have collision : ∃ a ∈ A, ∃ S ∈ (A.erase a).powerset, ∃ T ∈ (A.erase a).powerset,
      S ≠ T ∧ (∑ x ∈ S, (x - a)) = ∑ x ∈ T, (x - a) := by
    by_cases h3 : ∃ r : ℕ, 3 ≤ (A.filter (fun x => x.val % 30 = r)).card
    · exact triple A size zero gen non h3
    by_cases h2 : ∃ r : ℕ, 2 ≤ (A.filter (fun x => x.val % 30 = r)).card
    · by_cases h : ∃ r : ℕ, 2 ≤ (A.filter (fun x => x.val % 30 = r)).card ∧ ∃ x ∈ A, (Nat.dist (x.val % 30) r).Coprime 30
      · exact adjacent A size zero gen non h3 h
      · exact isolated A size zero gen non h3 h2 h
    · exact distinct A size zero gen non h2
  obtain ⟨a, ha, S, hs, T, ht, ne, eq⟩ := collision
  let r := (∑ x ∈ S, (x - a)).val
  have small : r < 420 := ZMod.val_lt _
  refine ⟨a,ha,420,by decide,dvd_rfl,r,small,?_⟩
  rw [Nat.div_self (by decide), Finset.one_lt_card]
  refine ⟨S, Finset.mem_filter.mpr ⟨hs,Nat.mod_eq_of_lt small⟩,T,Finset.mem_filter.mpr ⟨ht,?_⟩,ne⟩
  rw [←eq]
  exact Nat.mod_eq_of_lt small

end OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H3_R1
