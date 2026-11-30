import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R2_H2_R1_H2_R1
import Mathlib

/-! Identification of a positive dyadic torsion growth rate. The stabilization theorem
used here is @olenzma’s torsion_growth, imported through the parent reductions. -/
namespace ShaGrowth
open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R2_H2_R1_H2_R1 Filter Topology
variable {G : Type} [AddCommGroup G]

def K (G : Type) [AddCommGroup G] (n : ℕ) : AddSubgroup G :=
  (nsmulAddMonoidHom (α := G) (2^n)).ker

def phi (G : Type) [AddCommGroup G] (n : ℕ) : K G (n+1) →+ G :=
  (nsmulAddMonoidHom (α := G) (2^n)).comp (K G (n+1)).subtype

private theorem inc (n : ℕ) : K G n ≤ K G (n+1) := by
  intro x hx
  change (2^n : ℕ) • x = 0 at hx
  change (2^(n+1) : ℕ) • x = 0
  rw [pow_succ', mul_smul, hx, smul_zero]

private theorem inclusion (n m : ℕ) (h : n ≤ m) : K G n ≤ K G m :=
  monotone_nat_of_le_succ (inc (G := G)) h

private theorem descend (n : ℕ) : (phi G (n+1)).range ≤ (phi G n).range := by
  rintro x ⟨v,rfl⟩
  have hv := v.property
  change (2^((n+1)+1) : ℕ) • (v:G) = 0 at hv
  refine ⟨⟨(2:ℕ) • (v:G), ?_⟩, ?_⟩
  · change (2^(n+1) : ℕ) • ((2:ℕ) • (v:G)) = 0
    rwa [← mul_smul, ← pow_succ]
  · change (2^n : ℕ) • ((2:ℕ) • (v:G)) = (2^(n+1) : ℕ) • (v:G)
    rw [← mul_smul, pow_succ]

private def kequiv (n : ℕ) : (phi G n).ker ≃ K G n where
  toFun u := ⟨(u.val:G),u.property⟩
  invFun u := ⟨⟨(u:G),inc n u.property⟩,u.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem growth_step (n : ℕ) : Nat.card (K G (n+1)) =
    Nat.card (phi G n).range * Nat.card (K G n) := by
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (phi G n).ker,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivRange (phi G n)).toEquiv,
      Nat.card_congr (kequiv n)]

theorem dyadic_index (n : ℕ) (hfin : Finite (K G (n+1))) :
    ∃ r : ℕ, Nat.card (phi G n).range = 2^r := by
  let : Finite (phi G n).range := Finite.of_surjective _ (phi G n).rangeRestrict_surjective
  have pg : IsPGroup 2 (Multiplicative (phi G n).range) := by
    intro u
    refine ⟨1,?_⟩
    change (2^1 : ℕ) • (Multiplicative.toAdd u) = 0
    apply Subtype.ext
    obtain ⟨v,hv⟩ := (Multiplicative.toAdd u).property
    change (2^1 : ℕ) • ((Multiplicative.toAdd u).val) = 0
    rw [← hv]
    change (2^1 : ℕ) • ((2^n : ℕ) • (v:G)) = 0
    rw [pow_one, ← mul_smul, ← pow_succ']
    exact v.property
  exact pg.exists_card_eq

theorem growth_of_limit (l : ℕ) (c : ℝ) (hl : 0 < l) (hc : 0 < c)
    (limit : Tendsto (fun n : ℕ => (Nat.card (K G n) : ℝ) / (l : ℝ)^n) atTop (𝓝 c)) :
    ∃ r N : ℕ, l = 2^r ∧ (∀ n, Finite (K G n)) ∧
        ∀ n ≥ N, Nat.card (phi G n).range = l := by
  have hlr : (0:ℝ) < l := by exact_mod_cast hl
  have evpos := limit.eventually (lt_mem_nhds hc)
  obtain ⟨M,hM⟩ := eventually_atTop.1 evpos
  have fin (n : ℕ) : Finite (K G n) := by
    let m := max n M
    have hm := hM m (le_max_right _ _)
    have hn : Nat.card (K G m) ≠ 0 := by
      intro h
      simp [h] at hm
    let := Nat.finite_of_card_ne_zero hn
    exact Finite.of_injective _ (AddSubgroup.inclusion_injective (inclusion (G:=G) n m (le_max_left _ _)))
  let V := (nsmulAddMonoidHom (α := G) 2).ker ⊓
    ⨅ n : ℕ, (nsmulAddMonoidHom (α := G) (2^n)).range
  have first : Finite {x : G // (2:ℕ) • x = 0} := by
    simpa only [K,pow_one,AddMonoidHom.mem_ker,nsmulAddMonoidHom_apply] using fin 1
  obtain ⟨pos,N,stable⟩ :=
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3.torsion_growth G 2 first
  let k := Nat.card V
  have hN (n : ℕ) (hn : N ≤ n) : Nat.card (phi G n).range = k := by
    have h := stable n hn
    change Nat.card (K G (n+1)) = k * Nat.card (K G n) at h
    rw [growth_step] at h
    exact Nat.eq_of_mul_eq_mul_right (pos n) h
  let u (n : ℕ) := (Nat.card (K G n) : ℝ) / (l:ℝ)^n
  have he : (fun n => u (n+1)) =ᶠ[atTop] (fun n => ((k:ℝ)/(l:ℝ)) * u n) := by
    filter_upwards [eventually_ge_atTop N] with n hn
    dsimp only [u]
    rw [growth_step, hN n hn, Nat.cast_mul, pow_succ]
    ring
  have h1 : Tendsto (fun n => u (n+1)) atTop (𝓝 c) := limit.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun n => ((k:ℝ)/(l:ℝ))*u n) atTop (𝓝 (((k:ℝ)/(l:ℝ))*c)) :=
    tendsto_const_nhds.mul limit
  have eqn := tendsto_nhds_unique (h1.congr' he) h2
  have eqkl : k = l := by
    field_simp [hlr.ne'] at eqn
    exact_mod_cast (show (k:ℝ)=(l:ℝ) by nlinarith)
  obtain ⟨r,hr⟩ := dyadic_index N (fin (N+1))
  exact ⟨r,N,eqkl.symm.trans ((hN N le_rfl).symm.trans hr),fin,fun n hn => (hN n hn).trans eqkl⟩

end ShaGrowth

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R2_H2_R1_H2_R1.H1 := by
  intro G inst l c hl hc
  dsimp only
  intro h
  exact ShaGrowth.growth_of_limit l c hl hc h
