import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H3_R1
import Mathlib

/-!
# Antipodal pairs in the isolated-repeat case

An antipodal pair differs by 210. Deleting one member and projecting modulo
210 preserves all the anchored subset-sum inequalities. Without an antipodal
pair, two distinct elements with the same residue modulo 30 generate, by
their difference, a cyclic subgroup of order seven or fourteen.
-/
open Finset
namespace OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H3_R1_H4_R1

/-- Any nine points with nonunit differences and an antipodal pair have an anchored collision. -/
def H1 : Prop :=
  ∀ A : Finset (ZMod 420), A.card = 9 →
    (∀ a ∈ A, ∀ b ∈ A, ¬ IsUnit (b - a)) →
    (∃ a ∈ A, a + 210 ∈ A) →
    ∃ a ∈ A, ∃ S ∈ (A.erase a).powerset, ∃ T ∈ (A.erase a).powerset,
      S ≠ T ∧ (∑ x ∈ S, (x - a)) = ∑ x ∈ T, (x - a)

/-- Isolated repeated residues force a collision when all points have distinct images modulo 210. -/
def H2 : Prop :=
  ∀ A : Finset (ZMod 420), A.card = 9 → (0 : ZMod 420) ∈ A →
    AddSubgroup.closure (A : Set (ZMod 420)) = ⊤ →
    (∀ a ∈ A, ∀ b ∈ A, ¬ IsUnit (b - a)) →
    (¬ (∃ r : ℕ, 3 ≤ (A.filter (fun x => x.val % 30 = r)).card)) → (∃ r : ℕ, 2 ≤ (A.filter (fun x => x.val % 30 = r)).card) → ¬ (∃ r : ℕ, 2 ≤ (A.filter (fun x => x.val % 30 = r)).card ∧ ∃ x ∈ A, (Nat.dist (x.val % 30) r).Coprime 30) →
    (¬ ∃ a ∈ A, a + 210 ∈ A) →
    ∃ a ∈ A, ∃ S ∈ (A.erase a).powerset, ∃ T ∈ (A.erase a).powerset,
      S ≠ T ∧ (∑ x ∈ S, (x - a)) = ∑ x ∈ T, (x - a)

theorem main : H1 → H2 → OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H3_R1.H4 := by
  intro antipodal separate A size zero gen non triple pair isolated
  by_cases twins : ∃ a ∈ A, a + 210 ∈ A
  · exact antipodal A size non twins
  · exact separate A size zero gen non triple pair isolated twins

end OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H3_R1_H4_R1
