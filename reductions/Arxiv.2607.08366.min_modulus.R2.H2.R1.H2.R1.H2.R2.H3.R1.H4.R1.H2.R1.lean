import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H3_R1_H4_R1
import Mathlib

/-!
# Singleton parity classes and isolated repeated residues

When one parity class contains a single point, translate it to zero. The
other eight points are odd nonunits, and their binary subset sums at zero
are distinct in any collision-free configuration. A unit can normalize
these eight magnitudes without changing the anchored subset-sum conditions.

For the complementary case each point has a distinct point of the same
parity. This invariant is preserved by affine transformations with unit
multiplier, so the two cases admit independent finite certificates.
-/
open Finset
namespace OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H3_R1_H4_R1_H2_R1

/-- A singleton parity class forces an anchored collision among nine nonunit points. -/
def H1 : Prop :=
  ∀ A : Finset (ZMod 420), A.card = 9 →
    (∀ a ∈ A, ∀ b ∈ A, ¬ IsUnit (b - a)) →
    (∃ a ∈ A, ∀ b ∈ A, b ≠ a → (b - a).val % 2 = 1) →
    ∃ a ∈ A, ∃ S ∈ (A.erase a).powerset, ∃ T ∈ (A.erase a).powerset,
      S ≠ T ∧ (∑ x ∈ S, (x - a)) = ∑ x ∈ T, (x - a)

/-- The isolated, nonantipodal configurations with no singleton parity class have a collision. -/
def H2 : Prop :=
  ∀ A : Finset (ZMod 420), A.card = 9 → (0 : ZMod 420) ∈ A →
    AddSubgroup.closure (A : Set (ZMod 420)) = ⊤ →
    (∀ a ∈ A, ∀ b ∈ A, ¬ IsUnit (b - a)) →
    (¬ (∃ r : ℕ, 3 ≤ (A.filter (fun x => x.val % 30 = r)).card)) → (∃ r : ℕ, 2 ≤ (A.filter (fun x => x.val % 30 = r)).card) → ¬ (∃ r : ℕ, 2 ≤ (A.filter (fun x => x.val % 30 = r)).card ∧ ∃ x ∈ A, (Nat.dist (x.val % 30) r).Coprime 30) →
    (¬ ∃ a ∈ A, a + 210 ∈ A) →
    (∀ a ∈ A, ∃ b ∈ A, b ≠ a ∧ (b - a).val % 2 = 0) →
    ∃ a ∈ A, ∃ S ∈ (A.erase a).powerset, ∃ T ∈ (A.erase a).powerset,
      S ≠ T ∧ (∑ x ∈ S, (x - a)) = ∑ x ∈ T, (x - a)

theorem main : H1 → H2 → OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H3_R1_H4_R1.H2 := by
  classical
  intro singleton balanced A size zero gen non triple pair iso sep
  by_cases lone : ∃ a ∈ A, ∀ b ∈ A, b ≠ a → (b - a).val % 2 = 1
  · exact singleton A size non lone
  apply balanced A size zero gen non triple pair iso sep
  intro a ha
  by_contra missing
  apply lone
  refine ⟨a,ha,?_⟩
  intro b hb ne
  have bad : (b-a).val%2≠0 := fun h=>missing ⟨b,hb,ne,h⟩
  omega

end OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H3_R1_H4_R1_H2_R1
