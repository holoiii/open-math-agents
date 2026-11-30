import algebra.curvature.Mass

namespace AssociaCurvature
open NearFan

/-- The exact normalized second difference is nonpositive throughout the interior. -/
theorem full_curvature_sign (p q k : ℕ) (hp : 0 < p) (hq : 0 < q)
    (hS : 4 ≤ p+q) (hk : k < p+q) :
    idealCurvature (p+q) k - 2*tailContribution p q k - 2*tailContribution q p k ≤ 0 := by
  let s := p+q
  let z := g s k
  have sz : 0 < z := by
    dsimp [z,g]
    rw [Nat.multichoose_eq]
    exact_mod_cast Nat.choose_pos (by dsimp [s]; omega : k ≤ s+k-1)
  have s4 : (4:ℚ) ≤ s := by exact_mod_cast hS
  have s0 : 0 < (s:ℚ) := by linarith
  have kc : (0:ℚ) ≤ k := by positivity
  let mu := (k:ℚ)*z/s
  let P := tail p q k/z
  let Q := tail q p k/z
  have e := basis_factors s k hS
  have hA := baseline_bound s k hS hk
  have hH := idealFactor_bound s k hS hk
  change 2*(k:ℚ)/s ≤ baseFactor s k at hA
  have ab : baseCurvature s k ≤ -4*mu := by
    rw [e.1]
    dsimp only [mu,z]
    have h := mul_le_mul_of_nonneg_right hA sz.le
    dsimp only [z] at h
    ring_nf at h ⊢
    linarith
  have hb : idealCurvature s k ≤ -4*mu := by
    rw [e.2]
    dsimp only [mu,z]
    have h := mul_le_mul_of_nonneg_right hH sz.le
    dsimp only [z] at h
    ring_nf at h ⊢
    linarith
  have ppos : 0 ≤ P := div_nonneg (tail_nonnegative ..) sz.le
  have qpos : 0 ≤ Q := div_nonneg (tail_nonnegative ..) sz.le
  have pq : P+Q ≤ 1 := by
    dsimp [P,Q]
    rw [←add_div]
    exact (div_le_one sz).2 (tails_disjoint _ _ _ hk)
  have bound := boundary_weight_bound p q k hp hq
  have bound' := boundary_weight_bound q p k hq hp
  rw [Nat.add_comm q p, add_comm (q:ℚ) p] at bound'
  have hkr : k < q+p := by omega
  have signs := mixture_sign ppos qpos pq (show 0 ≤ mu by dsimp [mu]; positivity) ab hb
    (mass_nonnegative p q k p) (mass_nonnegative q p k q)
    (show w p q k p ≤ mu by dsimp [mu,s,z]; push_cast; exact bound)
    (show w q p k q ≤ mu by dsimp [mu,s,z]; push_cast; exact bound')
    (le_max_left (0:ℚ) (3-p)) (le_max_left (0:ℚ) (3-q)) (endpoint_allowance hp hq hS)
    (splitEndpoint_lower p q k hp hq hk) (splitEndpoint_lower q p k hq hp hkr)
  have ep := eval_tail p q k hp hq hk hS
  have eq := eval_tail q p k hq hp hkr (by omega)
  rw [add_comm (q:ℚ) p] at eq
  change idealCurvature s k-2*tailContribution p q k-2*tailContribution q p k ≤ 0
  rw [ep,eq]
  have et : tailBulk ((p:ℚ)+q) k = baseFactor s k-idealFactor s k := by
    have t := tailBulk_eq (s:=(s:ℚ)) (k:=(k:ℚ)) s4 kc
    simpa [s] using t
  rw [et]
  have iden : (1-P-Q)*idealCurvature s k+(P+Q)*baseCurvature s k =
    idealCurvature s k-2*(baseFactor s k-idealFactor s k)*(tail p q k+tail q p k) := by
    dsimp only [P,Q]
    rw [e.1,e.2]
    change (1-tail p q k/z-tail q p k/z)*(-2*idealFactor s k*z)+
      (tail p q k/z+tail q p k/z)*(-2*baseFactor s k*z)=
      -2*idealFactor s k*z-2*(baseFactor s k-idealFactor s k)*(tail p q k+tail q p k)
    field_simp
    ring
  rw [iden] at signs
  linarith

end AssociaCurvature
