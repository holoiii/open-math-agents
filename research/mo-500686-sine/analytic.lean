import OMAStatements.S_mo_500686

/-!
# A sign change in the random odd sine series

The MathOverflow question of Y. Zhao uses random signs on primes whose
exponent in the argument is exactly one. Fixing finitely many fair coins
has positive probability, so almost-sure nonnegativity would imply it for
every choice of signs. Start with the all-negative choice. Changing the
sign at a prime p in the band 2/3 ≤ px ≤ 5/6 lowers the series by at least
1/(2p²), including the contributions from all other odd multiples of p.
Finite bands and divergence of the prime harmonic series force the
weighted integrals of the baseline to be unbounded.

The Mellin transform gives the opposite bound. Multiplying the baseline
Dirichlet series by the zeta series yields an Euler product whose local
correction is 1+(q/(1−q))² at each odd prime, where q=p^(−s). The product
stays bounded as s decreases to 1. The resulting factor s−1 cancels the
growth of the sine transform.
-/

open Finset
namespace OMA.S_mo_500686

private theorem single_prime_mem (n q : ℕ) :
    q ∈ n.factorization.support.filter (fun r => n.factorization r = 1) ↔
      n.factorization q = 1 := by
  simp only [Finset.mem_filter, Finsupp.mem_support_iff]
  exact ⟨And.right, fun h => ⟨by omega, h⟩⟩

theorem coefficient_prime_power_mul (w : ℕ → Bool) {p m e : ℕ}
    (hp : p.Prime) (hm : m ≠ 0) (hpm : ¬ p ∣ m) :
    coefficient w (p^e*m) =
      if e = 1 ∧ w p = true then -coefficient w m else coefficient w m := by
  have hmp := Nat.factorization_eq_zero_of_not_dvd hpm
  have hd (q : ℕ) : (p^e*m).factorization q =
      (if p=q then e else 0) + m.factorization q := by
    rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hm, hp.factorization_pow]
    simp only [Finsupp.add_apply, Finsupp.single_apply]
  have absent : p ∉ m.factorization.support.filter (fun q => m.factorization q = 1) := by
    rw [single_prime_mem, hmp]
    decide
  by_cases he : e = 1
  · have sets : (p^e*m).factorization.support.filter (fun q => (p^e*m).factorization q = 1) =
        insert p (m.factorization.support.filter (fun q => m.factorization q = 1)) := by
      apply Finset.ext
      intro q
      rw [Finset.mem_insert, single_prime_mem, single_prime_mem, hd]
      by_cases hq : p = q
      · subst q
        simp [hmp, he]
      · simp [hq, Ne.symm hq]
    unfold coefficient
    rw [sets, Finset.prod_insert absent]
    simp only [he, true_and]
    cases w p <;> simp
  · have sets : (p^e*m).factorization.support.filter (fun q => (p^e*m).factorization q = 1) =
        m.factorization.support.filter (fun q => m.factorization q = 1) := by
      apply Finset.ext
      intro q
      rw [single_prime_mem, single_prime_mem, hd]
      by_cases hq : p = q
      · subst q
        simp [hmp, he]
      · simp [hq]
    unfold coefficient
    rw [sets]
    simp [he]

theorem coefficient_prime_mul (w : ℕ → Bool) {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0) :
    coefficient w (p*m) =
      if w p = true ∧ ¬ p^2 ∣ m then -coefficient w m else coefficient w m := by
  let e := m.factorization p
  let d := m / p^e
  have hd : d ≠ 0 := (Nat.ordCompl_pos p hm).ne'
  have hpd : ¬ p ∣ d := Nat.not_dvd_ordCompl hp hm
  have he : p^e*d=m := Nat.ordProj_mul_ordCompl_eq_self m p
  have he' : p^(e+1)*d=p*m := by rw [← he]; ring
  have mainM := coefficient_prime_power_mul (e := e) w hp hd hpd
  rw [he] at mainM
  rw [← he', coefficient_prime_power_mul w hp hd hpd, mainM]
  simp only [hp.pow_dvd_iff_le_factorization hm]
  change (if e + 1 = 1 ∧ w p = true then -coefficient w d else coefficient w d) =
    if w p = true ∧ ¬ 2 ≤ e then
      -(if e = 1 ∧ w p = true then -coefficient w d else coefficient w d)
    else if e = 1 ∧ w p = true then -coefficient w d else coefficient w d
  by_cases h0 : e = 0
  · cases w p <;> simp [h0]
  by_cases h1 : e = 1
  · cases w p <;> simp [h1]
  have h2 : 2 ≤ e := by omega
  simp [h0, h1, h2]

/-- A prime factor may be peeled off from the coefficient bit. The sign toggles
exactly when this prime has exponent one or two before removal. -/
def coefficientBit (w : ℕ → Bool) (n : ℕ) : Bool :=
  if _h : n ≤ 1 then false else
    let p := n.minFac
    let m := n/p
    (w p && decide (m % (p*p) ≠ 0)) ^^ coefficientBit w m
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (Nat.minFac_prime (by omega)).one_lt

theorem coefficientBit_correct (w : ℕ → Bool) (n : ℕ) :
    coefficient w n = if coefficientBit w n then -1 else 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [coefficientBit]
    split
    · rename_i small
      interval_cases n <;> simp [coefficient]
    · rename_i large
      let p := n.minFac
      let m := n/p
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpm : p*m = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
      have hm : m ≠ 0 := by intro hz; simp [hz] at hpm; omega
      have less : m<n := Nat.div_lt_self (by omega) hp.one_lt
      change coefficient w n = if ((w p && decide (m % (p*p) ≠ 0)) ^^ coefficientBit w m) then -1 else 1
      rw [← hpm, coefficient_prime_mul w hp hm, ih m less]
      simp only [Nat.dvd_iff_mod_eq_zero, pow_two]
      cases w p <;> cases coefficientBit w m <;> by_cases h : m%(p*p) = 0 <;> simp [h]

end OMA.S_mo_500686

open Filter MeasureTheory Finset
namespace OMA.S_mo_500686

private theorem coefficient_abs (w : ℕ → Bool) (n : ℕ) : |coefficient w n| = 1 := by
  simp only [coefficient, Finset.abs_prod]
  apply Finset.prod_eq_one
  intro p _
  split <;> simp

private theorem series_tail (K : ℕ) (hK : 0 < K) (w : ℕ → Bool) (x : ℝ) :
    sineSeries w x ≤ (∑ k ∈ Finset.range K,
      let n := 2*k+1; coefficient w n / (n:ℝ)^2 * Real.sin (2*Real.pi*(n:ℝ)*x)) +
      1 / (4*(K:ℝ)) := by
  let f (k : ℕ) :=
    let n := 2*k+1
    coefficient w n / (n:ℝ)^2 * Real.sin (2*Real.pi*(n:ℝ)*x)
  have bound (k : ℕ) : ‖f k‖ ≤ 1 / ((2*k+1:ℕ):ℝ)^2 := by
    simp only [f, Real.norm_eq_abs, abs_mul, abs_div, coefficient_abs, abs_of_nonneg (sq_nonneg (_ : ℝ))]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
  have summ : Summable f := by
    apply Summable.of_norm_bounded _ bound
    have h := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).comp_injective
        (show Function.Injective (fun k : ℕ => 2*k+1) from fun a b h => by dsimp at h; omega)
    exact h
  change (∑' k, f k) ≤ (∑ k ∈ Finset.range K, f k) + _
  apply le_of_tendsto summ.hasSum.tendsto_sum_nat
  filter_upwards [eventually_ge_atTop K] with m hm
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Finset.sum_range_add]
  apply add_le_add_right
  -- The reciprocal-square bound telescopes since (2k+1)² ≥ 4k(k+1).
  let v (i : ℕ) : ℝ := 1/(4*(K+i:ℕ))
  calc
    ∑ i ∈ Finset.range t, f (K+i) ≤ ∑ i ∈ Finset.range t, (v i - v (i+1)) := by
      apply Finset.sum_le_sum
      intro i _
      apply le_trans (le_trans (le_abs_self _) (bound (K+i)))
      have hi : 0 < (K:ℝ)+(i:ℝ) := by exact_mod_cast (by omega : 0<K+i)
      dsimp [v]
      push_cast
      field_simp
      nlinarith
    _ = v 0 - v t := Finset.sum_range_sub' v t
    _ ≤ _ := by
      have ht : 0 ≤ v t := by dsimp [v]; positivity
      simpa [v] using sub_le_self (v 0) ht

theorem prefix_disproves (K : ℕ) (hK : 0<K) (w : ℕ→Bool) (x : ℝ)
    (hx : x∈Set.Ioo (0:ℝ) (1/2))
    (hs : (∑ k ∈ Finset.range K, let n := 2*k+1; coefficient w n / (n:ℝ)^2 * Real.sin (2*Real.pi*(n:ℝ)*x)) +
          1/(4*(K:ℝ)-2)<0) :
    ¬(∀ᵐ u ∂signMeasure, ∀ y ∈ Set.Ioo (0:ℝ) (1/2), 0 ≤ sineSeries u y) := by
  let s := Finset.range (2*K)
  let C := (s : Set ℕ).pi (fun i => ({w i} : Set Bool))
  -- Fixing finitely many fair coin coordinates gives a positive-measure cylinder.
  have pos : 0 < signMeasure C := by
    dsimp only [C, signMeasure]
    rw [Measure.infinitePi_pi _ (fun i _ => measurableSet_singleton _)]
    apply bot_lt_iff_ne_bot.mpr
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.uniformOfFintype_apply]
    simp
  intro H
  apply pos.ne'
  apply measure_mono_null (t := {u | ¬ ∀ y ∈ Set.Ioo (0:ℝ) (1/2), 0 ≤ sineSeries u y}) _ (ae_iff.mp H)
  intro u hu valid
  have match_coeff (k:ℕ) (hk:k<K) : coefficient u (2*k+1) = coefficient w (2*k+1) := by
    apply Finset.prod_congr rfl
    intro p hp
    have hp' := (Finset.mem_filter.mp hp).1
    rw [Nat.support_factorization] at hp'
    have hpn := Nat.le_of_mem_primeFactors hp'
    have mem : p ∈ s := Finset.mem_range.mpr (by omega)
    have eql : u p = w p := (Set.mem_pi.mp hu) p mem
    rw [eql]
  have ht := series_tail K hK u x
  have eqs :
    (∑ k ∈ Finset.range K, let n := 2*k+1; coefficient u n / (n:ℝ)^2 * Real.sin (2*Real.pi*(n:ℝ)*x)) =
    (∑ k ∈ Finset.range K, let n := 2*k+1; coefficient w n / (n:ℝ)^2 * Real.sin (2*Real.pi*(n:ℝ)*x)) := by
    apply Finset.sum_congr rfl
    intro k hk
    dsimp only
    rw [match_coeff k (Finset.mem_range.mp hk)]
  rw [eqs] at ht
  have hb : 1/(4*(K:ℝ)) ≤ 1/(4*(K:ℝ)-2) := by
    have hK1 : 1 ≤ (K:ℝ) := by exact_mod_cast hK
    apply div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  linarith [valid x hx]

end OMA.S_mo_500686

open Filter MeasureTheory
namespace OMA.S_mo_500686

theorem universal_of_ae (a : ∀ᵐ ω ∂signMeasure, ∀ x ∈ Set.Ioo (0:ℝ) (1/2), 0≤ sineSeries ω x)
    (w : ℕ → Bool) (x : ℝ) (hx : x∈Set.Ioo (0:ℝ) (1/2)) : 0≤ sineSeries w x := by
  by_contra! neg
  let f (k : ℕ) : ℝ := let n := 2*k+1; coefficient w n / (n:ℝ)^2 * Real.sin (2*Real.pi*(n:ℝ)*x)
  change (∑' k, f k)<0 at neg
  have sm : Summable f := by
    by_contra no
    rw [tsum_eq_zero_of_not_summable no] at neg
    exact (lt_irrefl _) neg
  have den : Tendsto (fun k : ℕ => 4*(k:ℝ)-2) atTop atTop := by
    simpa only [sub_eq_add_neg] using ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop
      (by norm_num : (0:ℝ)<4)).atTop_add (tendsto_const_nhds (x:=(-2:ℝ)))
  have tail : Tendsto (fun k:ℕ => 1/(4*(k:ℝ)-2)) atTop (nhds 0) := tendsto_const_nhds.div_atTop den
  have close := ((sm.hasSum.tendsto_sum_nat.add tail).eventually_lt_const (by simpa using neg))
  obtain ⟨K,hK,hs⟩ := ((eventually_gt_atTop 0).and close).exists
  exact prefix_disproves K hK w x hx hs a

end OMA.S_mo_500686

namespace OMA.S_mo_500686.EulerBounds
open Finset

noncomputable def weight (s : ℝ) (n : ℕ) : ℝ := 1/(n:ℝ)^s
noncomputable def signed (s : ℝ) (n : ℕ) : ℝ :=
  if Odd n then coefficient (fun _ => true) n * weight s n else 0

theorem coefficient_mul {m n : ℕ} (hc : m.Coprime n) (w : ℕ → Bool) :
    coefficient w (m*n) = coefficient w m * coefficient w n := by
  let S (k : ℕ) := k.factorization.support.filter (fun p => k.factorization p = 1)
  have mem (k p : ℕ) : p∈S k ↔ k.factorization p=1 := by
    simp only [S, mem_filter, Finsupp.mem_support_iff]
    exact ⟨And.right, fun h => ⟨by omega, h⟩⟩
  have apart (p : ℕ) : m.factorization p = 0 ∨ n.factorization p = 0 := by
    by_contra! hn
    have hm' := Finsupp.mem_support_iff.mpr hn.1
    have hn' := Finsupp.mem_support_iff.mpr hn.2
    rw [Nat.support_factorization] at hm' hn'
    exact Finset.disjoint_left.mp hc.disjoint_primeFactors hm' hn'
  have sets : S (m*n)= S m ∪ S n := by
    apply Finset.ext
    intro p
    rw [mem_union, mem, mem, mem, Nat.factorization_mul_apply_of_coprime hc]
    rcases apart p with h|h <;> simp [h]
  have ds : Disjoint (S m) (S n) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    have a := (mem m p).mp hp
    have b := (mem n p).mp hq
    rcases apart p with h|h <;> omega
  change (∏ p ∈ S (m*n), _) = _ * _
  rw [sets, Finset.prod_union ds]
  rfl

theorem weight_mul (s:ℝ) (m n : ℕ) : weight s (m*n)=weight s m * weight s n := by
  simp [weight, Real.mul_rpow, mul_comm]
theorem signed_mul (s:ℝ) {m n : ℕ} (hc : m.Coprime n) :
    signed s (m*n)=signed s m * signed s n := by
  simp only [signed, Nat.odd_mul, coefficient_mul hc, weight_mul]
  by_cases a : Odd m <;> by_cases b : Odd n <;> simp [a,b]
  ring
theorem weight_summ {s : ℝ} (hs : 1<s) : Summable (weight s) :=
  Real.summable_one_div_nat_rpow.mpr hs
theorem weight_pos (s : ℝ) (n : ℕ) : 0 ≤ weight s n := by
  unfold weight
  positivity
theorem signed_summ {s : ℝ} (hs : 1<s) : Summable (fun n => ‖signed s n‖) := by
  apply Summable.of_norm_bounded (weight_summ hs)
  intro n
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), Real.norm_eq_abs]
  unfold signed
  split
  · rw [abs_mul, abs_of_nonneg (weight_pos s n), coefficientBit_correct]
    split <;> simp
  · simpa using weight_pos s n

theorem weight_pow (s : ℝ) (p a : ℕ) : weight s (p^a) = (weight s p)^a := by
  induction a with
  | zero => simp [weight]
  | succ a ih => rw [pow_succ, weight_mul, ih, pow_succ]

theorem weight_bounds {s : ℝ} (hs : 1<s) {p : ℕ} (hp : p.Prime) :
    0 ≤ weight s p ∧ weight s p ≤ 1/(p:ℝ) ∧ 1/(p:ℝ) ≤ 1/2 := by
  have h2 : (2:ℝ)≤p := by exact_mod_cast hp.two_le
  have h := Real.rpow_le_rpow_of_exponent_le (by linarith : (1:ℝ)≤p) hs.le
  rw [Real.rpow_one] at h
  exact ⟨weight_pos _ _, one_div_le_one_div_of_le (by linarith) h,
      one_div_le_one_div_of_le (by norm_num) h2⟩

theorem weight_local {s:ℝ} (hs : 1<s) {p : ℕ} (hp : p.Prime) :
    (∑' a:ℕ, weight s (p^a)) = (1-weight s p)⁻¹ := by
  simp only [weight_pow]
  have h := weight_bounds hs hp
  exact tsum_geometric_of_lt_one h.1 (by linarith [h.2.1,h.2.2])

theorem weight_prod {s : ℝ} (hs : 1<s) :
    HasProd (fun p : Nat.Primes => (1-weight s p.val)⁻¹) (∑' n, weight s n) := by
  have h := EulerProduct.eulerProduct_hasProd (f:=weight s) (by simp [weight])
    (fun {m n} _ => weight_mul s m n)
    (by simpa [Real.norm_eq_abs, abs_of_nonneg (weight_pos _ _)] using weight_summ hs)
    (by simp [weight, Real.zero_rpow (by linarith : s≠0)])
  have eqf : (fun p : Nat.Primes => ∑' a : ℕ, weight s (p.val^a)) = (fun p : Nat.Primes => (1-weight s p.val)⁻¹) := funext (fun p => weight_local hs p.property)
  rw [←eqf]
  exact h

theorem signed_prod {s : ℝ} (hs : 1<s) :
    HasProd (fun p : Nat.Primes => ∑' a:ℕ, signed s (p.val^a)) (∑' n, signed s n) :=
  EulerProduct.eulerProduct_hasProd (f:=signed s) (by simp [signed, coefficient, weight])
    (fun {m n} h => signed_mul s h) (signed_summ hs) (by simp [signed])

end OMA.S_mo_500686.EulerBounds

namespace OMA.S_mo_500686.EulerBounds
open Finset

private theorem signed_pp {s:ℝ} (p k : ℕ) (hp : p.Prime) (odd : Odd p) :
    signed s (p^k) = (if k = 1 then -1 else 1) * (weight s p)^k := by
  have hc := coefficient_prime_power_mul (e:=k) (m:=1) (fun _ => true) hp Nat.one_ne_zero hp.not_dvd_one
  simpa only [signed, if_pos (odd.pow (n:=k)), weight_pow, mul_one, coefficient, Nat.factorization_one,
      Finsupp.support_zero, Finset.filter_empty, Finset.prod_empty, and_true, hc] using congrArg (· * (weight s p)^k) hc

private theorem signed_two {s:ℝ} : (∑' e:ℕ, signed s (2^e)) = 1 := by
  rw [tsum_eq_single 0]
  · simp [signed, coefficient, weight]
  · intro k hk
    simp [signed, Nat.odd_pow_iff hk]

private theorem signed_odd_local {s:ℝ} (hs : 1<s) {p : ℕ} (hp : p.Prime) (odd : Odd p) :
    (∑' a:ℕ, signed s (p^a)) =
      1 - weight s p + (weight s p)^2 / (1-weight s p) := by
  let q := weight s p
  have h := weight_bounds hs hp
  have hq := (by linarith [h.2.1,h.2.2] : weight s p < 1)
  have summ := summable_geometric_of_lt_one h.1 hq
  have geo := tsum_geometric_of_lt_one h.1 hq
  have ss : Summable (fun k:ℕ => signed s (p^k)) :=
    (signed_summ hs).of_norm.comp_injective (Nat.pow_right_injective hp.two_le)
  rw [← ss.sum_add_tsum_nat_add 2]
  simp only [signed_pp _ _ hp odd]
  simp [Finset.sum_range_succ, pow_add, tsum_mul_right, geo]
  ring

theorem local_limits {s : ℝ} (hs : 1<s) (p : Nat.Primes) :
    1 ≤ (∑' a:ℕ, signed s (p.val^a)) * (1-weight s p.val)⁻¹ ∧
    (∑' a:ℕ, signed s (p.val^a)) * (1-weight s p.val)⁻¹ ≤
      Real.exp (4 / (p.val:ℝ)^2) := by
  let q := weight s p.val
  have b := weight_bounds hs p.property
  have hq : 0≤q := b.1
  have hi : q≤1/(p.val:ℝ) := b.2.1
  have half : q≤1/2 := hi.trans b.2.2
  have hd : 0 < 1-q := by linarith
  have pp : 0 < (p.val:ℝ) := by exact_mod_cast p.property.pos
  by_cases ht : p.val=2
  · rw [ht,signed_two]
    change 1 ≤ 1*(1-weight s 2)⁻¹ ∧ 1*(1-weight s 2)⁻¹ ≤ Real.exp (4/(2:ℝ)^2)
    change 0 ≤ weight s p.val at hq
    change 0 < 1-weight s p.val at hd
    change weight s p.val ≤ 1/2 at half
    rw [ht] at hd hq half
    have upper : (1-weight s 2)⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ hd).mpr (by linarith)
    have lower : 1 ≤ (1-weight s 2)⁻¹ := (one_le_inv₀ hd).mpr (by linarith)
    norm_num
    exact ⟨lower, upper.trans (by linarith [Real.add_one_le_exp 1])⟩
  · rw [signed_odd_local hs p.property (p.property.odd_of_ne_two ht)]
    change 1 ≤ (1-q+q^2/(1-q))*(1-q)⁻¹ ∧ _ ≤ _
    have eqn : (1-q+q^2/(1-q))*(1-q)⁻¹ = 1+(q/(1-q))^2 := by field_simp
    have hu : q/(1-q) ≤ 2/(p.val:ℝ) := by
      apply (div_le_iff₀ hd).mpr
      calc q ≤ 1/(p.val:ℝ) := hi
           _ = (2/(p.val:ℝ))*(1/2) := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have sq := mul_self_le_mul_self (by positivity : 0 ≤ q/(1-q)) hu
    have upper : (q/(1-q))^2 ≤ 4/(p.val:ℝ)^2 := by
      calc _ ≤ (2/(p.val:ℝ))^2 := by simpa [pow_two] using sq
           _ = _ := by ring
    change 1 ≤ (1-q+q^2/(1-q))*(1-q)⁻¹ ∧ (1-q+q^2/(1-q))*(1-q)⁻¹ ≤ _
    rw [eqn]
    exact ⟨by nlinarith [sq_nonneg (q/(1-q))], by linarith [Real.add_one_le_exp (4/(p.val:ℝ)^2)]⟩

end OMA.S_mo_500686.EulerBounds

open Filter Finset
namespace OMA.S_mo_500686.EulerBounds

private theorem zeta_lower {s : ℝ} (hs : 1 < s) :
    1/(s-1) ≤ ∑' n, weight s n := by
  let f := fun x:ℝ => x^(-s)
  have same (n : ℕ) : f n = weight s n := by simp [f, weight, Real.rpow_neg (Nat.cast_nonneg n)]
  have sm : Summable (fun n:ℕ => f n) := by simpa only [same] using weight_summ hs
  have ant : AntitoneOn f (Set.Ici ((1:ℕ):ℝ)) := by
    intro a ha b _ hab
    have ha' : 1 ≤ a := by simpa using ha
    exact Real.rpow_le_rpow_of_nonpos (by linarith) hab (by linarith)
  have hc := AntitoneOn.integral_le_tsum_comp_add 1 ant sm (fun t ht => by
    change 0≤ t^(-s)
    have ht' : (1:ℝ)<t := by simpa using ht
    positivity)
  simp only [same] at hc
  change (∫ t in Set.Ioi ((1:ℕ):ℝ), t ^ (-s)) ≤ _ at hc
  rw [integral_Ioi_rpow_of_lt (by linarith) (by norm_num)] at hc
  have sh := (weight_summ hs).sum_add_tsum_nat_add 1
  simp [weight, Real.zero_rpow (by linarith : s≠0)] at sh
  norm_num at hc
  calc 1/(s-1) = -1/(-s+1) := by field_simp [sub_ne_zero.mpr hs.ne', show -s+1 ≠ 0 by linarith]; ring
       _ ≤ _ := hc
       _ = _ := by simpa [weight] using sh

theorem odd_series_bound : ∃ C : ℝ, 0<C ∧ ∀ s:ℝ, 1<s →
    let F := ∑' k:ℕ, coefficient (fun _ => true) (2*k+1) / ((2*k+1:ℕ):ℝ)^s
    0 < F ∧ F ≤ C*(s-1) := by
  let g (n:ℕ) : ℝ := 4/(n:ℝ)^2
  have gs : Summable g := by
    simpa [g, div_eq_mul_inv] using (Real.summable_one_div_nat_pow.mpr (by decide : 1<2)).mul_left 4
  let C := Real.exp (∑' n, g n)
  refine ⟨C, Real.exp_pos _, ?_⟩
  intro s hs
  let f (p : Nat.Primes) := (∑' a:ℕ, signed s (p.val^a)) * (1-weight s p.val)⁻¹
  have lim : HasProd f ((∑' n, signed s n) * ∑' n, weight s n) :=
    (signed_prod hs).mul (weight_prod hs)
  have bounds (S : Finset Nat.Primes) :
      1 ≤ ∏ p ∈ S, f p ∧ ∏ p ∈ S, f p ≤ C := by
    have lo (p : Nat.Primes) : 1 ≤ f p := (local_limits hs p).1
    refine ⟨Finset.one_le_prod (fun p _ => lo p), ?_⟩
    calc ∏ p ∈ S, f p ≤ ∏ p ∈ S, Real.exp (g p.val) :=
          Finset.prod_le_prod (fun p _ => (zero_le_one.trans (lo p))) (fun p _ => (local_limits hs p).2)
         _ = Real.exp (∑ p ∈ S, g p.val) := (Real.exp_sum _ _).symm
         _ ≤ _ := by
           apply Real.exp_le_exp.mpr
           let emb : Nat.Primes ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
           have sum := gs.sum_le_tsum (S.map emb) (fun i _ => by dsimp [g]; positivity)
           rw [Finset.sum_map] at sum
           exact sum
  have lower := ge_of_tendsto lim (Filter.Eventually.of_forall (fun S => (bounds S).1))
  have upper := le_of_tendsto lim (Filter.Eventually.of_forall (fun S => (bounds S).2))
  have zl := zeta_lower hs
  have zpos : 0 < ∑' n, weight s n := lt_of_lt_of_le (by positivity) zl
  have fpos : 0 < ∑' n, signed s n := by
    by_contra! non
    have h := mul_nonpos_of_nonpos_of_nonneg non zpos.le
    linarith
  have total : ∑' n, signed s n = ∑' k:ℕ, coefficient (fun _ => true) (2*k+1) / ((2*k+1:ℕ):ℝ)^s := by
    have h := (signed_summ hs).of_norm
    have h1 : Function.Injective (fun k:ℕ => 2*k) := fun a b e => by dsimp at e; omega
    have h2 : Function.Injective (fun k:ℕ => 2*k+1) := fun a b e => by dsimp at e; omega
    have sep := tsum_even_add_odd (f:=signed s) (h.comp_injective h1) (h.comp_injective h2)
    simpa [signed, weight, Nat.odd_iff, div_eq_mul_inv] using sep.symm
  dsimp only
  rw [←total]
  refine ⟨fpos, ?_⟩
  apply (div_le_iff₀ (by linarith : 0 < s-1)).mp
  calc (∑' n, signed s n)/(s-1) = (∑' n, signed s n)*(1/(s-1)) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left zl fpos.le
       _ ≤ _ := upper

end OMA.S_mo_500686.EulerBounds

open Filter Finset
open scoped Topology
namespace OMA.S_mo_500686.Bands

/-- Odd prime reciprocal mass is already arbitrarily large on finite sets,
and this remains true slightly to the right of the line s=1. -/
theorem large_prime_mass (A : ℝ) :
    ∃ (S : Finset Nat.Primes) (e : ℝ), (∀ p∈S, p.val≠2) ∧ 0<e ∧ e<1/2 ∧
      A < ∑ p∈S, 1/(p.val:ℝ)^(1+e) := by
  have unbounded : ¬∀ S : Finset Nat.Primes, (∑ p∈S, 1/(p.val:ℝ)) ≤ A+1 := by
    intro h
    exact Nat.Primes.not_summable_one_div (summable_of_sum_le (fun p => by positivity) h)
  push Not at unbounded
  obtain ⟨T,ht⟩ := unbounded
  let two : Nat.Primes := ⟨2,Nat.prime_two⟩
  let S := T.erase two
  have mass : A < ∑ p∈S, 1/(p.val:ℝ) := by
    by_cases h : two ∈ T
    · have er := T.sum_erase_add (fun p : Nat.Primes => 1/(p.val:ℝ)) h
      change (∑ p∈S, 1/(p.val:ℝ)) + 1/(2:ℝ) = _ at er
      linarith
    · simpa [S, Finset.erase_eq_of_notMem h] using (lt_trans (by linarith : A<A+1) ht)
  let f (e:ℝ) := ∑ p∈S, 1/(p.val:ℝ)^(1+e)
  have cont : ContinuousAt f 0 := by
    unfold f
    apply Continuous.continuousAt
    apply continuous_finsetSum
    intro p _
    have positive : 0 < (p.val:ℝ) := by exact_mod_cast p.property.pos
    apply Continuous.div continuous_const
    · fun_prop (disch := positivity)
    · intro z; positivity
  have m0 : A < f 0 := by simpa [f] using mass
  have near : ∀ᶠ e in 𝓝[>] (0:ℝ), A < f e :=
    cont.continuousWithinAt.tendsto.eventually_const_lt m0
  have low : ∀ᶠ e in 𝓝[>] (0:ℝ), 0<e := self_mem_nhdsWithin
  have high : ∀ᶠ e in 𝓝[>] (0:ℝ), e<1/2 := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
  obtain ⟨e,he,hl,hu⟩ := (near.and (low.and high)).exists
  exact ⟨S,e,fun p hp eq => (Finset.mem_erase.mp hp).1 (Subtype.ext eq),hl,hu,he⟩

end OMA.S_mo_500686.Bands

open Filter Finset MeasureTheory
namespace OMA.S_mo_500686.Bands

def band (p : ℕ) : Set ℝ := Set.Icc (2/(3*(p:ℝ))) (5/(6*(p:ℝ)))

noncomputable instance (p : ℕ) : DecidablePred (· ∈ band p) := Classical.decPred _

private theorem band_inside {p : Nat.Primes} (hne : p.val ≠ 2) :
    band p.val ⊆ Set.Ioo (0:ℝ) (1/2) := by
  have h3 : (3:ℝ) ≤ p.val := by exact_mod_cast (by have := p.property.two_le; omega : 3≤p.val)
  rintro x ⟨hl,hu⟩
  refine ⟨lt_of_lt_of_le (by positivity) hl, lt_of_le_of_lt hu ?_⟩
  apply (div_lt_iff₀ (by positivity)).mpr
  linarith

private theorem weighted_band_factor {e x : ℝ} (he : e<1/2) (p : Nat.Primes)
    (hx : x ∈ band p.val) :
    (1/2:ℝ)*(p.val:ℝ)^(-e) ≤ ((1/2:ℝ)/(p.val:ℝ)^2)*x^(-2+e) := by
  have pos : 0 < (p.val:ℝ) := by exact_mod_cast p.property.pos
  have xpos : 0 < x := lt_of_lt_of_le (by positivity) hx.1
  have up : x ≤ (p.val:ℝ)⁻¹ := by
    calc x ≤ 5/(6*(p.val:ℝ)) := hx.2
         _ ≤ (p.val:ℝ)⁻¹ := by rw [div_le_iff₀ (by positivity)]; field_simp; linarith
  have pw := Real.rpow_le_rpow_of_nonpos xpos up (by linarith : -2+e≤0)
  rw [Real.inv_rpow pos.le, ←Real.rpow_neg pos.le] at pw
  rw [show -(-2+e)=(-e)+2 by ring, Real.rpow_add pos, Real.rpow_two] at pw
  calc _ = ((1/2:ℝ)/(p.val:ℝ)^2) * ((p.val:ℝ)^(-e) * (p.val:ℝ)^2) := by field_simp
       _ ≤ _ := mul_le_mul_of_nonneg_left pw (by positivity)

private theorem band_integral {p : Nat.Primes} (hne : p.val≠2) (e:ℝ) :
    (∫ x in Set.Ioo (0:ℝ) (1/2), (band p.val).indicator
      (fun _ => (1/2:ℝ)*(p.val:ℝ)^(-e)) x) = (1/12:ℝ)*(1/(p.val:ℝ)^(1+e)) := by
  have pos : 0 < (p.val:ℝ) := by exact_mod_cast p.property.pos
  rw [setIntegral_indicator (t:=band p.val) (show MeasurableSet (band p.val) from measurableSet_Icc), Set.inter_eq_right.mpr (band_inside hne),
      setIntegral_const, band, Real.volume_real_Icc]
  have hl : 0≤5/(6*(p.val:ℝ))-2/(3*(p.val:ℝ)) := by field_simp; nlinarith
  rw [max_eq_left hl, smul_eq_mul, Real.rpow_add pos, Real.rpow_one, Real.rpow_neg pos.le]
  field_simp
  ring

theorem integral_unbounded
    (hb : ∀ x ∈ Set.Ioo (0:ℝ) (1/2), ∀ S : Finset Nat.Primes,
      (∀ p∈S, p.val≠2) →
      (∑ p∈S, if x ∈ band p.val then (1/2:ℝ)/(p.val:ℝ)^2 else 0)
        ≤ sineSeries (fun _ => true) x)
    (hi : ∀ e:ℝ, 0<e → e<1/2 → IntegrableOn
      (fun x => sineSeries (fun _=>true) x * x^(-2+e)) (Set.Ioo (0:ℝ) (1/2)))
    (M : ℝ) : ∃ e : ℝ, 0<e ∧ e<1/2 ∧
      M < ∫ x in Set.Ioo (0:ℝ) (1/2), sineSeries (fun _ => true) x * x^(-2+e) := by
  obtain ⟨S,e,hS,he,he',hbig⟩ := large_prime_mass (12*M)
  refine ⟨e,he,he',lt_of_lt_of_le (b:= (1/12:ℝ)*(∑ p∈S,1/(p.val:ℝ)^(1+e))) (by linarith) ?_⟩
  let f (p:Nat.Primes) := (band p.val).indicator (fun _ => (1/2:ℝ)*(p.val:ℝ)^(-e))
  have good (p : Nat.Primes) : IntegrableOn (f p) (Set.Ioo (0:ℝ) (1/2)) :=
    (integrableOn_const (μ:=volume) (s:=Set.Ioo (0:ℝ) (1/2)) (C := (1/2:ℝ)*(p.val:ℝ)^(-e)) (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).indicator (show MeasurableSet (band p.val) from measurableSet_Icc)
  have cmp : (∫ x in Set.Ioo (0:ℝ) (1/2), ∑ p∈S, f p x) ≤
         ∫ x in Set.Ioo (0:ℝ) (1/2), sineSeries (fun _ => true) x * x^(-2+e) := by
    apply integral_mono_ae (integrable_finsetSum _ (fun p _ => good p)) (hi e he he')
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Set.Ioo (0:ℝ) (1/2)) measurableSet_Ioo] with x hx
    apply le_trans _ (mul_le_mul_of_nonneg_right (hb x hx S hS) (Real.rpow_nonneg hx.1.le _))
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro p _
    by_cases hp : x∈band p.val
    · simpa [f, hp] using weighted_band_factor he' p hp
    · simp [f, hp]
  rw [integral_finsetSum _ (fun p _ => good p)] at cmp
  rw [Finset.mul_sum]
  apply le_trans (le_of_eq ?_) cmp
  apply Finset.sum_congr rfl
  intro p hp
  exact (band_integral (hS p hp) e).symm

end OMA.S_mo_500686.Bands

open Filter Finset
namespace OMA.S_mo_500686.Bands

noncomputable def term (w : ℕ → Bool) (x:ℝ) (k:ℕ) : ℝ :=
  let n := 2*k+1
  coefficient w n / (n:ℝ)^2 * Real.sin (2*Real.pi*(n:ℝ)*x)

private theorem term_bound (w : ℕ → Bool) (x:ℝ) (k:ℕ) :
    ‖term w x k‖ ≤ 1 / ((2*k+1:ℕ):ℝ)^2 := by
  have ca : |coefficient w (2*k+1)|=1 := by rw [coefficientBit_correct]; split <;> simp
  simp only [term, Real.norm_eq_abs, abs_mul, abs_div, ca, abs_of_nonneg (sq_nonneg (_:ℝ))]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)

private theorem term_summ (w : ℕ → Bool) (x:ℝ) : Summable (term w x) := by
  apply Summable.of_norm_bounded _ (term_bound w x)
  exact (Real.summable_one_div_nat_pow.mpr (by decide : 1<2)).comp_injective
    (show Function.Injective (fun k:ℕ => 2*k+1) from fun a b h => by dsimp at h; omega)

private theorem band_sine {p:ℕ} (pp : 0<p) {x:ℝ} (hx : x∈band p) :
    Real.sin (2*Real.pi*(p:ℝ)*x) ≤ -1/2 := by
  have pos : 0<(p:ℝ) := by exact_mod_cast pp
  have h1 := (div_le_iff₀ (by positivity : 0<3*(p:ℝ))).mp hx.1
  have h2 := (le_div_iff₀ (by positivity : 0<6*(p:ℝ))).mp hx.2
  let z := 2*Real.pi*(p:ℝ)*x-3*Real.pi/2
  have hz : |z|≤Real.pi/3 := by
    apply abs_le.mpr
    have lower := mul_le_mul_of_nonneg_left h1 Real.pi_pos.le
    have upper := mul_le_mul_of_nonneg_left h2 Real.pi_pos.le
    dsimp [z]; constructor <;> nlinarith [Real.pi_pos]
  have c := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg z) (by linarith [Real.pi_pos] : Real.pi/3≤Real.pi) hz
  rw [Real.cos_abs, Real.cos_pi_div_three] at c
  rw [show 2*Real.pi*(p:ℝ)*x = (z-Real.pi/2)+2*Real.pi by dsimp [z]; ring,
      Real.sin_add_two_pi, Real.sin_sub_pi_div_two]
  linarith

private theorem unaffected {p n:ℕ} (w u : ℕ → Bool) (agree : ∀q, q≠p → w q = u q)
    (no : ¬ p∣n) : coefficient w n = coefficient u n := by
  apply Finset.prod_congr rfl
  intro q hq
  have hp := (Finset.mem_filter.mp hq).1
  rw [Nat.support_factorization] at hp
  have hne : q≠p := by rintro rfl; exact no (Nat.dvd_of_mem_primeFactors hp)
  rw [agree q hne]

private theorem odd_tail : (∑' j:ℕ, 1 / ((2*(j+1)+1:ℕ):ℝ)^2) ≤ 1/4 := by
  have sm := (Real.summable_one_div_nat_pow.mpr (by decide : 1<2)).comp_injective
    (show Function.Injective (fun j:ℕ => 2*(j+1)+1) from fun a b h => by dsimp at h; omega)
  apply le_of_tendsto sm.hasSum.tendsto_sum_nat
  apply Filter.Eventually.of_forall
  intro m
  let v (i:ℕ) : ℝ := 1/(4*((i:ℝ)+1))
  calc ∑ j∈Finset.range m, 1/((2*(j+1)+1:ℕ):ℝ)^2 ≤ ∑ j∈Finset.range m, (v j-v (j+1)) := by
        apply Finset.sum_le_sum
        intro j _
        dsimp [v]; push_cast; field_simp; nlinarith
       _ = v 0 - v m := Finset.sum_range_sub' v m
       _ ≤ _ := by have : 0≤v m := by dsimp [v]; positivity
                   simpa [v] using sub_le_self (v 0) this

theorem one_flip {p : ℕ} (hp : p.Prime) (odd : Odd p) {w u : ℕ → Bool} (base : w p=true)
    (flipped : u p=false) (agree : ∀q, q≠p → w q = u q) {x : ℝ} (hx : x∈band p) :
    sineSeries u x ≤ sineSeries w x - (1/2:ℝ)/(p:ℝ)^2 := by
  let o := p/2
  have po : 2*o+1=p := by have := Nat.odd_iff.mp odd; dsimp [o]; omega
  let idx (j:ℕ) := p*j+o
  have id' (j:ℕ) : 2*idx j+1=p*(2*j+1) := by dsimp [idx]; nlinarith [po]
  let d (k:ℕ) := term u x k - term w x k
  have inj : Function.Injective idx := by
    intro a b h
    have hh : p*a=p*b := Nat.add_right_cancel h
    exact Nat.eq_of_mul_eq_mul_left hp.pos hh
  have supp : Function.support d ⊆ Set.range idx := by
    intro k hk
    have hd : p ∣ 2*k+1 := by
      by_contra no
      have eq := unaffected w u agree no
      exact hk (by simp [d,term,eq])
    obtain ⟨v,hv⟩ := hd
    have ov : Odd v := (Nat.odd_mul.mp (hv ▸ (by exact ⟨k,rfl⟩ : Odd (2*k+1)))).2
    obtain ⟨j,hj⟩ := ov
    refine ⟨j, ?_⟩
    have hidx := id' j
    rw [←hj, ←hv] at hidx
    omega
  have sm : Summable d := (term_summ u x).sub (term_summ w x)
  have ss : Summable (fun j:ℕ => d (idx j)) := sm.comp_injective inj
  have tot : (∑' k, d k) = sineSeries u x - sineSeries w x :=
    (term_summ u x).tsum_sub (term_summ w x)
  have first : d (idx 0) ≤ -1/(p:ℝ)^2 := by
    have prime (a : ℕ→Bool) : coefficient a p = if a p then -1 else 1 := by
      simpa [coefficient] using coefficient_prime_power_mul (e:=1) (m:=1) a hp Nat.one_ne_zero hp.not_dvd_one
    have id0 : 2*idx 0+1=p := by simpa using id' 0
    have y := band_sine hp.pos hx
    simp only [d,term,id0,prime,base,flipped, ↓reduceIte, Bool.false_eq_true]
    have pos : 0 < (p:ℝ)^2 := by exact_mod_cast (pow_pos hp.pos 2)
    calc _ = (2*Real.sin (2*Real.pi*(p:ℝ)*x))/(p:ℝ)^2 := by ring
         _ ≤ _ := div_le_div_of_nonneg_right (by linarith) pos.le
  let b (j:ℕ) : ℝ := (2/(p:ℝ)^2) * (1 / ((2*(j+1)+1:ℕ):ℝ)^2)
  have tails (j:ℕ) : d (idx (j+1)) ≤ b j := by
    have hwu := term_bound w x (idx (j+1))
    have huu := term_bound u x (idx (j+1))
    rw [Real.norm_eq_abs, id'] at hwu huu
    push_cast at hwu huu
    have e1 := (abs_le.mp hwu).1
    have e2 := (abs_le.mp huu).2
    dsimp [d,b]
    push_cast
    calc term u x (idx (j+1))-term w x (idx (j+1)) ≤
          2/((p:ℝ)*(2*((j:ℝ)+1)+1))^2 := by
            simp only [div_eq_mul_inv] at e1 e2 ⊢; linarith
         _ = _ := by rw [mul_pow, div_mul_eq_div_div]; ring
  have smB : Summable b := by
    apply Summable.mul_left
    exact (Real.summable_one_div_nat_pow.mpr (by decide : 1<2)).comp_injective
      (show Function.Injective (fun j:ℕ => 2*(j+1)+1) from fun a b h => by dsimp at h; omega)
  have tailupper := Summable.tsum_le_tsum tails ((summable_nat_add_iff 1).mpr ss) smB
  have bsum : (∑' i,b i) ≤ (2/(p:ℝ)^2)*(1/4) := by
    unfold b
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left odd_tail (by positivity)
  have subt := ss.sum_add_tsum_nat_add 1
  rw [inj.tsum_eq supp, tot] at subt
  simp only [Finset.sum_range_one] at subt
  simp only [div_eq_mul_inv] at first bsum ⊢
  linarith

end OMA.S_mo_500686.Bands

open Finset MeasureTheory
namespace OMA.S_mo_500686.Bands

private def coins (S : Finset Nat.Primes) (n : ℕ) : Bool :=
  decide (∀ p∈S, p.val≠n)

private theorem finite_flips (x : ℝ) (S : Finset Nat.Primes)
    (odd : ∀ p∈S, p.val ≠ 2) (active : ∀ p∈S, x∈band p.val) :
    sineSeries (coins S) x + ∑ p∈S, (1/2:ℝ)/(p.val:ℝ)^2 ≤ sineSeries (fun _=>true) x := by
  induction S using Finset.induction_on with
  | empty =>
    have empty : coins ∅ = fun _ => true := by funext n; simp [coins]
    simp [empty]
  | @insert p S hp ih =>
    have h0 : coins S p.val=true := by
      apply decide_eq_true
      intro z hz h
      exact hp (Subtype.ext h ▸ hz)
    have h1 : coins (insert p S) p.val=false := by simp [coins]
    have agree (q : ℕ) (hq : q≠p.val) : coins S q = coins (insert p S) q := by
      simp [coins, Ne.symm hq]
    have descend := one_flip p.property (p.property.odd_of_ne_two (odd p (mem_insert_self _ _)))
      h0 h1 agree (active p (mem_insert_self _ _))
    have prev := ih (fun q hq => odd q (mem_insert_of_mem hq)) (fun q hq => active q (mem_insert_of_mem hq))
    rw [Finset.sum_insert hp]
    linarith

theorem prime_band_lower
    (a : ∀ᵐ ω ∂signMeasure, ∀ x ∈ Set.Ioo (0:ℝ) (1/2), 0 ≤ sineSeries ω x) :
    ∀ x ∈ Set.Ioo (0:ℝ) (1/2), ∀ S : Finset Nat.Primes, (∀ p∈S, p.val≠2) →
      (∑ p∈S, if x ∈ band p.val then (1/2:ℝ)/(p.val:ℝ)^2 else 0)
          ≤ sineSeries (fun _ => true) x := by
  intro x hx S hS
  let T := S.filter (fun p => x∈band p.val)
  have h := finite_flips x T (fun p hp => hS p (Finset.mem_filter.mp hp).1)
    (fun _ hp => (Finset.mem_filter.mp hp).2)
  rw [←Finset.sum_filter]
  change (∑ p∈T,(1/2:ℝ)/(p.val:ℝ)^2) ≤ _
  linarith [universal_of_ae a (coins T) x hx]

end OMA.S_mo_500686.Bands

open Filter MeasureTheory Set
namespace OMA.S_mo_500686.SineMellin

private noncomputable def universalBound : ℝ := ∑' n:ℕ, 1/(n:ℝ)^2

private theorem sine_uniform (w : ℕ→Bool) (x:ℝ) : |sineSeries w x| ≤ universalBound := by
  let g (n:ℕ) := 1/(n:ℝ)^2
  have gs : Summable g := Real.summable_one_div_nat_pow.mpr (by decide)
  have inj : Function.Injective (fun k:ℕ => 2*k+1) := fun a b h => by dsimp at h; omega
  let f (k:ℕ) := let n := 2*k+1; coefficient w n / (n:ℝ)^2 * Real.sin (2*Real.pi*(n:ℝ)*x)
  have h (k : ℕ) : ‖f k‖ ≤ g (2*k+1) := by
    have ca : |coefficient w (2*k+1)|=1 := by rw [coefficientBit_correct]; split <;> simp
    simp only [f, g, Real.norm_eq_abs, abs_mul, abs_div, ca, abs_of_nonneg (sq_nonneg (_:ℝ))]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
  have sm : Summable (fun k => ‖f k‖) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) h (gs.comp_injective inj)
  calc |sineSeries w x| = ‖∑' k, f k‖ := rfl
       _ ≤ ∑' k, ‖f k‖ := norm_tsum_le_tsum_norm sm
       _ ≤ ∑' k, g k := Summable.tsum_le_tsum_of_inj _ inj (fun n _ => by dsimp [g]; positivity) h sm gs

private theorem half_integral {e:ℝ} (he : 0<e) (hb : e<1/2) :
    (∫ x in Ioi (1/2:ℝ), x^(e-2)) ≤ 4 := by
  rw [integral_Ioi_rpow_of_lt (by linarith) (by norm_num)]
  rw [show e-2+1 = -(1-e) by ring, neg_div_neg_eq]
  have pw := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ)<1/2) (by norm_num : (1/2:ℝ)≤1)
    (by linarith : (-1:ℝ) ≤ -(1-e))
  norm_num at pw
  rw [show -(1-e)=e-1 by ring]
  apply (div_le_iff₀ (by linarith)).mpr
  linarith

theorem restricted_bound
    (full : ∃ M:ℝ, ∀ e:ℝ, 0<e → e<1/2 →
      IntegrableOn (fun x:ℝ => sineSeries (fun _=>true) x*x^(e-2)) (Ioi (0:ℝ)) ∧
      (∫ x in Ioi (0:ℝ), sineSeries (fun _=>true) x*x^(e-2)) ≤ M) :
    ∃ M:ℝ, ∀ e:ℝ, 0<e → e<1/2 →
      IntegrableOn (fun x:ℝ => sineSeries (fun _=>true) x*x^(-2+e)) (Ioo (0:ℝ) (1/2)) ∧
      (∫ x in Ioo (0:ℝ) (1/2), sineSeries (fun _=>true) x*x^(-2+e)) ≤ M := by
  obtain ⟨M,hM⟩ := full
  refine ⟨M+4*universalBound, ?_⟩
  intro e he hb
  rw [show -2+e=e-2 by ring]
  let F (x:ℝ) := sineSeries (fun _=>true) x*x^(e-2)
  obtain ⟨good, upper⟩ := hM e he hb
  have hright : IntegrableOn F (Ioi (1/2)) := good.mono_set (Ioi_subset_Ioi (by norm_num))
  have hleft : IntegrableOn F (Ioc 0 (1/2)) := good.mono_set (fun _ h => h.1)
  refine ⟨good.mono_set (fun _ h => h.1), ?_⟩
  change (∫x in Ioo 0 (1/2), F x) ≤ _
  have split : (∫x in Ioc 0 (1/2), F x)+(∫x in Ioi (1/2), F x) = ∫x in Ioi 0, F x := by
    rw [←setIntegral_union (s:=Ioc (0:ℝ) (1/2)) (t:=Ioi (1/2:ℝ)) (Set.disjoint_left.mpr (fun _ hl hr => (not_lt_of_ge hl.2) hr))
      measurableSet_Ioi hleft hright, Ioc_union_Ioi_eq_Ioi (by norm_num)]
  rw [integral_Ioc_eq_integral_Ioo] at split
  have b0 : 0≤universalBound := tsum_nonneg (fun _ => by positivity)
  have powerInt : IntegrableOn (fun x:ℝ => x^(e-2)) (Ioi (1/2:ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num)
  have major : -(∫x in Ioi (1/2), F x) ≤ 4*universalBound := by
    rw [←integral_neg]
    calc (∫ x in Ioi (1/2), -F x) ≤ ∫ x in Ioi (1/2), universalBound*x^(e-2) := by
          apply integral_mono_ae hright.neg (powerInt.const_mul _)
          filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (1/2:ℝ)) measurableSet_Ioi] with x hx
          have pos : 0<x := lt_trans (by norm_num : (0:ℝ)<1/2) hx
          have hl := (abs_le.mp (sine_uniform (fun _=>true) x)).1
          dsimp [F]; rw [←neg_mul]
          exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg pos.le _)
         _ = universalBound*(∫x in Ioi (1/2),x^(e-2)) := integral_const_mul _ _
         _ ≤ _ := by rw [mul_comm 4]; exact mul_le_mul_of_nonneg_left (half_integral he hb) b0
  change (∫x in Ioi 0, F x) ≤ M at upper
  linarith

end OMA.S_mo_500686.SineMellin

open MeasureTheory Set
namespace OMA.S_mo_500686

theorem disproof_of_full_mellin
    (full : ∃ M:ℝ, ∀ e:ℝ, 0<e → e<1/2 →
      IntegrableOn (fun x:ℝ => sineSeries (fun _=>true) x*x^(e-2)) (Ioi (0:ℝ)) ∧
      (∫ x in Ioi (0:ℝ), sineSeries (fun _=>true) x*x^(e-2)) ≤ M) :
    ¬(∀ᵐ ω ∂signMeasure, ∀ x ∈ Ioo (0:ℝ) (1/2), 0 ≤ sineSeries ω x) := by
  intro a
  obtain ⟨M,restricted⟩ := SineMellin.restricted_bound full
  obtain ⟨e,he,hb,larger⟩ := Bands.integral_unbounded (Bands.prime_band_lower a)
    (fun e he hb => (restricted e he hb).1) M
  exact larger.not_ge (restricted e he hb).2

end OMA.S_mo_500686

open Set MeasureTheory
namespace OMA.S_mo_500686.SineMellin

noncomputable def kernel (e x : ℝ) := Real.sin x * x^(e-2)

private theorem small_point {e x : ℝ} (hx : 0<x) : ‖kernel e x‖ ≤ x^(e-1) := by
  have H : |Real.sin x| ≤ x := by simpa [abs_of_pos hx] using Real.abs_sin_sub_sin_le x 0
  rw [kernel,Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.rpow_nonneg hx.le _)]
  calc
    _ ≤ x*x^(e-2) := by gcongr
    _ = x^(e-1) := by rw [show e-1=(e-2)+1 by ring,Real.rpow_add_one hx.ne']; ring

private theorem large_point {e x : ℝ} (hx : 0≤x) : ‖kernel e x‖ ≤ x^(e-2) := by
  rw [kernel,Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.rpow_nonneg hx _)]
  exact mul_le_of_le_one_left (Real.rpow_nonneg hx _) (Real.abs_sin_le_one _)

theorem kernel_norm_bound (e : ℝ) (he : 0<e) (hhalf : e<1/2) :
    IntegrableOn (kernel e) (Ioi 0) ∧
    (∫ x in Ioi 0, ‖kernel e x‖) ≤ 1/e+2 := by
  have measurable : Measurable (kernel e) := by unfold kernel; fun_prop
  have s : IntegrableOn (fun x : ℝ => x^(e-1)) (Ioc 0 1) :=
    (integrableOn_Ioc_iff_integrableOn_Ioo).mpr ((intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num)).mpr (by linarith))
  have l : IntegrableOn (fun x : ℝ => x^(e-2)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num)
  have si : IntegrableOn (kernel e) (Ioc 0 1) := by
    apply s.mono' measurable.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x h
    exact small_point h.1
  have li : IntegrableOn (kernel e) (Ioi 1) := by
    apply l.mono' measurable.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x h
    exact large_point (by exact le_trans zero_le_one h.le)
  rw [← Ioc_union_Ioi_eq_Ioi (show (0:ℝ)≤1 by norm_num)]
  refine ⟨si.union li,?_⟩
  rw [setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi si.norm li.norm]
  have S : (∫ x in Ioc (0:ℝ) 1, ‖kernel e x‖) ≤ ∫ x in Ioc (0:ℝ) 1, x^(e-1) := by
    apply setIntegral_mono_on si.norm s measurableSet_Ioc
    exact fun x hx => small_point hx.1
  have L : (∫ x in Ioi (1:ℝ), ‖kernel e x‖) ≤ ∫ x in Ioi (1:ℝ), x^(e-2) := by
    apply setIntegral_mono_on li.norm l measurableSet_Ioi
    exact fun x hx => large_point (le_trans zero_le_one hx.le)
  have exactS : (∫ x in Ioc (0:ℝ) 1, x^(e-1)) = 1/e := by
    rw [← intervalIntegral.integral_of_le (show (0:ℝ)≤1 by norm_num),
      integral_rpow (Or.inl (show -1<e-1 by linarith)),show e-1+1=e by ring,
      Real.zero_rpow he.ne',Real.one_rpow,sub_zero]
  rw [exactS] at S
  rw [integral_Ioi_rpow_of_lt (by linarith) (by norm_num),Real.one_rpow] at L
  have hi : (-1:ℝ)/(e-2+1) ≤ 2 := (div_le_iff_of_neg (by linarith)).mpr (by linarith)
  linarith

end OMA.S_mo_500686.SineMellin

open Set MeasureTheory Filter
namespace OMA.S_mo_500686.SineMellin

noncomputable def coeff (e : ℝ) (k : ℕ) : ℝ :=
  coefficient (fun _=>true) (2*k+1)/((2*k+1:ℕ):ℝ)^(1+e)

private noncomputable def scaled (c : ℝ) (f : ℝ → ℝ) (x : ℝ) := c*f (c*x)

private theorem scaled_int (c : ℝ) (hc : 0<c) (f : ℝ → ℝ) :
    (∫ x in Ioi 0, scaled c f x) = ∫ x in Ioi 0, f x := by
  unfold scaled
  rw [integral_const_mul,integral_comp_mul_left_Ioi f _ hc]
  simp [smul_eq_mul,hc.ne']

private theorem scaled_integrable (c : ℝ) (hc : 0<c) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) : IntegrableOn (scaled c f) (Ioi 0) := by
  apply Integrable.const_mul
  exact (integrableOn_Ioi_comp_mul_left_iff f 0 hc).mpr (by simpa using hf)

noncomputable def atom (e : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  ((2*Real.pi)^(1-e)*coeff e k)*scaled (2*Real.pi*((2*k+1:ℕ):ℝ)) (kernel e) x

theorem atom_eq (e : ℝ) (k : ℕ) (x : ℝ) (hx : 0<x) :
    atom e k x = (coefficient (fun _=>true) (2*k+1)/((2*k+1:ℕ):ℝ)^2 *
      Real.sin (2*Real.pi*((2*k+1:ℕ):ℝ)*x))*x^(e-2) := by
  let p := 2*Real.pi
  let n : ℝ := (2*k+1:ℕ)
  let a := coefficient (fun _=>true) (2*k+1)
  have hn : 0<n := by dsimp [n]; positivity
  have hp : 0<p := by dsimp [p]; positivity
  have hp1 : p^(1-e)*p*p^(e-2) = 1 := by
    rw [← Real.rpow_add_one hp.ne', ← Real.rpow_add hp, show 1-e+1+(e-2)=0 by ring,Real.rpow_zero]
  have hn1 : n*n^(e-2)/n^(1+e) = 1/n^2 := by
    rw [mul_comm n,← Real.rpow_add_one hn.ne',← Real.rpow_sub hn,show e-2+1-(1+e)= -(2:ℝ) by ring,
      Real.rpow_neg hn.le,show n^(2:ℝ) = n^2 by norm_cast,one_div]
  change (p^(1-e)*(a/n^(1+e)))*(p*n*(Real.sin (p*n*x)*(p*n*x)^(e-2))) = _
  rw [Real.mul_rpow (mul_nonneg hp.le hn.le) hx.le,Real.mul_rpow hp.le hn.le]
  calc
    _ = (a*Real.sin (p*n*x)*x^(e-2))*(p^(1-e)*p*p^(e-2))*(n*n^(e-2)/n^(1+e)) := by ring
    _ = _ := by rw [hp1,hn1]; change _ = (a/n^2*Real.sin (p*n*x))*x^(e-2); ring

theorem atom_integrable (e : ℝ) (he : 0<e) (hh : e<1/2) (k : ℕ) :
    IntegrableOn (atom e k) (Ioi 0) := by
  apply Integrable.const_mul
  exact scaled_integrable _ (by positivity) (kernel_norm_bound e he hh).1

theorem atom_integral (e : ℝ) (k : ℕ) :
    (∫ x in Ioi 0, atom e k x) = ((2*Real.pi)^(1-e)*coeff e k)*(∫ x in Ioi 0, kernel e x) := by
  unfold atom
  rw [integral_const_mul,scaled_int _ (by positivity)]

theorem atom_norm_integral (e : ℝ) (k : ℕ) :
    (∫ x in Ioi 0, ‖atom e k x‖) =
    |(2*Real.pi)^(1-e)*coeff e k| * (∫ x in Ioi 0, ‖kernel e x‖) := by
  let c : ℝ := 2*Real.pi*((2*k+1:ℕ):ℝ)
  have hc : 0<c := by dsimp [c]; positivity
  have eql (x : ℝ) : ‖atom e k x‖ =
      |(2*Real.pi)^(1-e)*coeff e k| * scaled c (fun y => ‖kernel e y‖) x := by
    change ‖((2*Real.pi)^(1-e)*coeff e k)*(c*kernel e (c*x))‖ =
      |(2*Real.pi)^(1-e)*coeff e k| * (c*‖kernel e (c*x)‖)
    rw [Real.norm_eq_abs,abs_mul,abs_mul c,abs_of_pos hc,Real.norm_eq_abs]
  simp_rw [eql]
  rw [integral_const_mul,scaled_int _ hc]

end OMA.S_mo_500686.SineMellin

open Set MeasureTheory Filter ENNReal
namespace OMA.S_mo_500686.SineMellin

private theorem coeff_abs (e : ℝ) (k : ℕ) :
    |coeff e k| = 1/((2*k+1:ℕ):ℝ)^(1+e) := by
  have nabs : |coefficient (fun _=>true) (2*k+1)| = 1 := by
    simp only [coefficient,Finset.abs_prod]
    exact Finset.prod_eq_one fun _ _ => by simp
  simp only [coeff,abs_div,nabs,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]

private theorem sum_integrable {μ : Measure ℝ} {f : ℕ → ℝ → ℝ}
    (hf : ∀ k, Integrable (f k) μ)
    (hs : Summable (fun k => ∫ x, ‖f k x‖ ∂μ)) :
    Integrable (fun x => ∑' k, f k x) μ := by
  refine ⟨AEStronglyMeasurable.tsum (fun k => (hf k).1),?_⟩
  have hn (k : ℕ) : ∫⁻ x, ‖f k x‖ₑ ∂μ = ‖∫ x, ‖f k x‖ ∂μ‖ₑ := by
    dsimp [enorm]
    rw [lintegral_coe_eq_integral _ (hf k).norm, ENNReal.coe_nnreal_eq]
    change ENNReal.ofReal (∫ x, ‖f k x‖ ∂μ) = ENNReal.ofReal ‖∫ x, ‖f k x‖ ∂μ‖
    rw [Real.norm_of_nonneg (integral_nonneg fun x => norm_nonneg (f k x))]
  unfold HasFiniteIntegral
  apply lt_of_le_of_lt (lintegral_mono fun x => enorm_tsum_le_tsum_enorm)
  rw [lintegral_tsum (fun k => (hf k).1.enorm),funext hn,lt_top_iff_ne_top]
  exact ENNReal.tsum_coe_ne_top_iff_summable.mpr (NNReal.summable_coe.mp hs.abs)

theorem mellin_formula (e : ℝ) (he : 0<e) (hh : e<1/2) :
    IntegrableOn (fun x : ℝ => sineSeries (fun _=>true) x*x^(e-2)) (Ioi 0) ∧
    (∫ x in Ioi 0, sineSeries (fun _=>true) x*x^(e-2)) =
      ((2*Real.pi)^(1-e)*(∑' k, coeff e k))*(∫ x in Ioi 0, kernel e x) := by
  have hs : Summable (fun k : ℕ => 1/((2*k+1:ℕ):ℝ)^(1+e)) :=
    (Real.summable_one_div_nat_rpow.mpr (by linarith : 1<1+e)).comp_injective
      (show Function.Injective (fun k : ℕ => 2*k+1) from fun a b eq => by dsimp at eq; omega)
  have sum_norm : Summable (fun k => ∫ x in Ioi 0, ‖atom e k x‖) := by
    simp_rw [atom_norm_integral e,abs_mul,coeff_abs e]
    exact (hs.mul_left _).mul_right _
  have hi := atom_integrable e he hh
  let f := fun x : ℝ => sineSeries (fun _=>true) x*x^(e-2)
  have age : (fun x => ∑' k, atom e k x) =ᵐ[volume.restrict (Ioi 0)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simp only [f,sineSeries]
    rw [← tsum_mul_right]
    exact tsum_congr fun k => atom_eq e k x hx
  refine ⟨(sum_integrable hi sum_norm).congr age,?_⟩
  change (∫ x in Ioi 0, f x) = _
  rw [← integral_congr_ae age,← integral_tsum_of_summable_integral_norm hi sum_norm]
  simp_rw [atom_integral,tsum_mul_right,tsum_mul_left]

end OMA.S_mo_500686.SineMellin

open Set MeasureTheory
namespace OMA.S_mo_500686.SineMellin

theorem full_bound : ∃ M : ℝ, ∀ e : ℝ, 0 < e → e < 1/2 →
    IntegrableOn (fun x : ℝ => sineSeries (fun _=>true) x*x^(e-2)) (Ioi 0) ∧
    (∫ x in Ioi 0, sineSeries (fun _=>true) x*x^(e-2)) ≤ M := by
  obtain ⟨C,hC,Euler⟩ := EulerBounds.odd_series_bound
  let p := 2*Real.pi
  have hp : 1 ≤ p := by dsimp [p]; linarith [Real.pi_gt_three]
  refine ⟨2*p*C,?_⟩
  intro e he hh
  obtain ⟨integrable,formula⟩ := mellin_formula e he hh
  refine ⟨integrable,?_⟩
  rw [formula]
  let F := ∑' k, coeff e k
  obtain ⟨hF0,hF1⟩ := Euler (1+e) (by linarith)
  change 0 < F at hF0
  change F ≤ C*(1+e-1) at hF1
  have hF : F ≤ C*e := by linarith
  let B := ∫ x in Ioi 0, kernel e x
  have hB : B ≤ 1/e+2 :=
    (le_abs_self B).trans ((norm_integral_le_integral_norm _).trans (kernel_norm_bound e he hh).2)
  have pp : 0 ≤ p^(1-e) := Real.rpow_nonneg (zero_le_one.trans hp) _
  have P1 : p^(1-e) ≤ p := (Real.rpow_le_rpow_of_exponent_le hp (by linarith : 1-e≤1)).trans_eq (Real.rpow_one p)
  have U : 0 ≤ 1/e+2 := by positivity
  have prod : p^(1-e)*F ≤ p*(C*e) := mul_le_mul P1 hF hF0.le (zero_le_one.trans hp)
  change p^(1-e)*F*B ≤ 2*p*C
  calc
    _ ≤ p^(1-e)*F*(1/e+2) := mul_le_mul_of_nonneg_left hB (mul_nonneg pp hF0.le)
    _ ≤ (p*(C*e))*(1/e+2) := mul_le_mul_of_nonneg_right prod U
    _ = p*C*(1+2*e) := by field_simp
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left (show 1+2*e≤2 by linarith) (mul_nonneg (zero_le_one.trans hp) hC.le)]

end OMA.S_mo_500686.SineMellin

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_500686.main) :=
  OMA.S_mo_500686.disproof_of_full_mellin OMA.S_mo_500686.SineMellin.full_bound
