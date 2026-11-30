import OMAReductions.R_mo_506044_R1
import Mathlib.Tactic


namespace MO506044
open Finset OMA.S_mo_506044

private theorem real_choose_two (n : ℕ) : (n.choose 2 : ℝ) = (n:ℝ)*(n-1)/2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.choose_succ_succ n 1, Nat.choose_one_right]
    push_cast
    rw [ih]
    ring

theorem weight_total {v : ℕ} (A W : Finset (Fin v)) (α β : ℝ) :
    ∑ e ∈ W.powersetCard 2, twoClass A α β e =
      (W.card.choose 2 : ℝ)*α + ((W∩A).card.choose 2 : ℝ)*(1-α) +
        ((W\A).card.choose 2 : ℝ)*(β-α) := by
  classical
  have h₁ : (W.powersetCard 2).filter (· ⊆ A) = (W∩A).powersetCard 2 := by
    ext e; simp only [mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨⟨h,c⟩,a⟩; exact ⟨subset_inter h a,c⟩
    · rintro ⟨h,c⟩; exact ⟨⟨h.trans inter_subset_left,c⟩,h.trans inter_subset_right⟩
  have h₂ : (W.powersetCard 2).filter (fun e => Disjoint e A) = (W\A).powersetCard 2 := by
    ext e; simp only [mem_filter, mem_powersetCard,subset_sdiff]; tauto
  calc
    _ = ∑ e ∈ W.powersetCard 2, (α + (if e ⊆ A then 1-α else 0) +
            (if Disjoint e A then β-α else 0)) := by
      apply sum_congr rfl; intro e he
      have ec := (mem_powersetCard.mp he).2
      by_cases h : e ⊆ A
      · have hd : ¬ Disjoint e A := by
          intro hd
          have h0 := ((disjoint_self_iff_empty e).mp (hd.mono_right h))
          simp [h0] at ec
        simp [twoClass,h,hd]
      · by_cases hd : Disjoint e A <;> simp [twoClass,h,hd]
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.sum_filter, h₁, h₂, sum_const,
        card_powersetCard, nsmul_eq_mul]

noncomputable def spikeAlpha (k : ℕ) : ℝ := -((k:ℝ)-2)/2
noncomputable def spikeBeta (k : ℕ) : ℝ := ((k:ℝ)-2)*((k:ℝ)-1)/2

theorem pairSpike {v k : ℕ} (A W : Finset (Fin v)) (hW : W.card=k) :
    ∑ e ∈ W.powersetCard 2, twoClass A (spikeAlpha k) (spikeBeta k) e =
      (k.choose 2 : ℝ) * (((W\A).card : ℝ)-1) * (((W\A).card : ℝ)-2) / 2 := by
  rw [weight_total, hW]
  simp only [real_choose_two, spikeAlpha,spikeBeta]
  have hs := card_sdiff_add_card_inter W A
  rw [hW] at hs
  have hr : ((W∩A).card : ℝ) = k - ((W\A).card : ℝ) := by
    have ht : ((W\A).card : ℝ) + ((W∩A).card : ℝ) = k := by exact_mod_cast hs
    linarith
  rw [hr]; ring

theorem boundarySpike {v k : ℕ} (hk : 2 ≤ k) (hv : k ≤ v) (hb : k = 2 ∨ v ≤ k+2) :
    ∃ (A : Finset (Fin v)) (α β : ℝ), 0 < moment k 2 (twoClass A α β) ∧
      moment k 4 (twoClass A α β) = (moment k 2 (twoClass A α β))^2 := by
  classical
  obtain ⟨A,_,hA⟩ := exists_subset_card_eq (s := (univ : Finset (Fin v))) (by simpa using hv)
  have hm (p : ℕ) (hp : 0 < p) :
      moment k p (twoClass A (spikeAlpha k) (spikeBeta k)) = (k.choose 2 : ℝ)^p := by
    unfold moment
    rw [Finset.sum_eq_single A]
    · rw [pairSpike A A hA]
      simp
    · intro W hW hne
      have hw := (mem_powersetCard.mp hW).2
      rw [pairSpike A W hw]
      have ht : 0 < (W\A).card := by
        by_contra! hz
        have hsub := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega : (W\A).card=0))
        exact hne (eq_of_subset_of_card_le hsub (by omega))
      have ht2 : (W\A).card ≤ 2 := by
        rcases hb with h|h
        · have := card_le_card (sdiff_subset : W\A ⊆ W); omega
        · have sub : W\A ⊆ univ\A := by intro i hi; simpa [mem_sdiff] using (mem_sdiff.mp hi).2
          have u := card_le_card sub
          rw [card_sdiff_of_subset (subset_univ A),card_univ,Fintype.card_fin,hA] at u
          omega
      have : (W\A).card=1 ∨ (W\A).card=2 := by omega
      rcases this with h|h <;> simp [h, hp.ne']
    · simp [hA]
  refine ⟨A,spikeAlpha k,spikeBeta k,?_,?_⟩
  · rw [hm 2 (by decide)]
    exact pow_pos (by exact_mod_cast Nat.choose_pos hk) _
  · rw [hm 2 (by decide), hm 4 (by decide)]; ring

end MO506044


theorem OMA.solution : OMA.R_mo_506044_R1.H1 :=
  fun _ _ hk hv hb => MO506044.boundarySpike hk hv hb
