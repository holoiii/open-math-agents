import OMAStatements.S_oeis_a329343

/-!
# Records of the primorial-digit spread

For a positive integer, the uppermost occupied place is the greatest place value
not exceeding the integer, and the lowest occupied place is the greatest place
value dividing it. Replacing one prime factor by its predecessor removes just
one prime from the inflation. This can lower the uppermost occupied place by at
most one, while the lowest occupied place cannot rise. Powers of two have
unbounded spread, so the first crossing of each level must attain it exactly.
-/

open OMA.S_oeis_a329343

namespace OMA.A329343

noncomputable def top (v : ℕ) : ℕ :=
  Nat.findGreatest (fun i => placeValue i ≤ v) v

noncomputable def low (v : ℕ) : ℕ :=
  Nat.findGreatest (fun i => placeValue i ∣ v) v

theorem pv_succ (i : ℕ) : placeValue (i+1) = placeValue i * Nat.nth Nat.Prime i :=
  Finset.prod_range_succ _ _

@[simp] theorem pv_zero : placeValue 0 = 1 := by simp [placeValue]

theorem pv_pos (i : ℕ) : 0 < placeValue i := by
  exact Finset.prod_pos fun j _ => (Nat.prime_nth_prime j).pos

theorem pv_strict : StrictMono placeValue := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [pv_succ]
  exact lt_mul_of_one_lt_right (pv_pos i) (Nat.prime_nth_prime i).one_lt

theorem pv_two (i : ℕ) : 2^i ≤ placeValue i := by
  induction i with
  | zero => simp
  | succ i hi =>
    rw [pv_succ, pow_succ]
    exact Nat.mul_le_mul hi (Nat.prime_nth_prime i).two_le

theorem pv_dvd {i j : ℕ} (h : i ≤ j) : placeValue i ∣ placeValue j := by
  induction j, h using Nat.le_induction with
  | base => exact dvd_refl _
  | succ j _ ih =>
    rw [pv_succ]
    exact ih.trans (dvd_mul_right _ _)

theorem top_le {v : ℕ} (h : 0 < v) : placeValue (top v) ≤ v :=
  Nat.findGreatest_spec (P := fun i => placeValue i ≤ v) (m := 0) (Nat.zero_le _) (by simpa using (show 1 ≤ v by omega))

theorem le_top {v i : ℕ} (hi : placeValue i ≤ v) : i ≤ top v :=
  Nat.le_findGreatest ((pv_strict.id_le i).trans hi) hi

theorem low_dvd {v : ℕ} (_h : 0 < v) : placeValue (low v) ∣ v :=
  Nat.findGreatest_spec (P := fun i => placeValue i ∣ v) (m := 0) (Nat.zero_le _) (by simp)

theorem le_low {v i : ℕ} (hv : 0 < v) (hi : placeValue i ∣ v) : i ≤ low v :=
  Nat.le_findGreatest ((pv_strict.id_le i).trans (Nat.le_of_dvd hv hi)) hi

theorem inflate_pos (n : ℕ) : 0 < inflate n := by
  have hpos (p : ℕ) : 0 < primorial p := by
    unfold primorial
    exact Finset.prod_pos fun r hr => (Finset.mem_filter.mp hr).2.pos
  unfold inflate Finsupp.prod
  exact Finset.prod_pos fun p _ => pow_pos (hpos p) _

theorem inflate_one : inflate 1 = 1 := by
  simp [inflate]

theorem inflate_two_pow (e : ℕ) : inflate (2^e) = 2^e := by
  rw [inflate, Nat.prime_two.factorization_pow, Finsupp.prod_single_index (by simp), (show primorial 2 = 2 by decide)]

private theorem inflate_prime {p : ℕ} (hp : p.Prime) : inflate p = primorial p := by
  rw [inflate, hp.factorization, Finsupp.prod_single_index (by simp), pow_one]

private theorem inflate_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    inflate (m*n) = inflate m * inflate n := by
  unfold inflate
  rw [Nat.factorization_mul hm.ne' hn.ne', Finsupp.prod_add_index' (fun p => pow_zero _)
    (fun p a b => pow_add (primorial p) a b)]

private theorem primorial_nth_eq (i : ℕ) :
    primorial (Nat.nth Nat.Prime i) = placeValue (i+1) := by
  have mono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  unfold primorial placeValue
  apply Finset.prod_bij' (fun p _ => Nat.count Nat.Prime p) (fun j _ => Nat.nth Nat.Prime j)
  · intro p hp
    obtain ⟨hle, hprime⟩ := Finset.mem_filter.mp hp
    apply Finset.mem_range.mpr
    apply Nat.lt_succ_of_le
    exact mono.le_iff_le.mp (by rw [Nat.nth_count hprime]; exact Nat.le_of_lt_succ (Finset.mem_range.mp hle))
  · intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (mono.monotone (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))),
      Nat.prime_nth_prime j⟩
  · intro p hp
    exact Nat.nth_count (Finset.mem_filter.mp hp).2
  · intro j _
    exact Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime j
  · intro p hp
    exact (Nat.nth_count (Finset.mem_filter.mp hp).2).symm

/-- Replacing one prime factor by its predecessor (or by one for the first prime)
removes just that prime from the inflated number. -/
theorem shrink {n : ℕ} (hn : 1 < n) :
    ∃ k i : ℕ, 0 < k ∧ k < n ∧ inflate n = inflate k * Nat.nth Nat.Prime i ∧
      placeValue (i+1) ≤ inflate n := by
  obtain ⟨p,hp,t,ht⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  have htpos : 0 < t := by by_contra! hz; simp_all
  let i := Nat.count Nat.Prime p
  have hpi : Nat.nth Nat.Prime i = p := Nat.nth_count hp
  have hn' : n = t * Nat.nth Nat.Prime i := by rw [ht, hpi, Nat.mul_comm]
  have hin : inflate n = inflate t * placeValue (i+1) := by
    rw [hn', inflate_mul htpos (Nat.prime_nth_prime i).pos,
      inflate_prime (Nat.prime_nth_prime i), primorial_nth_eq]
  have hsize : placeValue (i+1) ≤ inflate n := by
    rw [hin]
    exact Nat.le_mul_of_pos_left _ (inflate_pos _)
  cases hi : i with
  | zero =>
    refine ⟨t,0,htpos,?_,?_,by simpa [hi] using hsize⟩
    · rw [hn', hi]
      simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left (Nat.prime_nth_prime 0).one_lt htpos
    · simpa [hi, pv_succ] using hin
  | succ j =>
    refine ⟨t*Nat.nth Nat.Prime j,j+1,Nat.mul_pos htpos (Nat.prime_nth_prime j).pos,
      ?_,?_,by simpa [hi] using hsize⟩
    · rw [hn', hi]
      exact Nat.mul_lt_mul_of_pos_left
        (Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self _)) htpos
    · rw [hin, hi, inflate_mul htpos (Nat.prime_nth_prime j).pos,
        inflate_prime (Nat.prime_nth_prime j), primorial_nth_eq, pv_succ (j+1), Nat.mul_assoc]

theorem top_mem {v : ℕ} (hv : 0 < v) : top v ∈ support v := by
  have hle := top_le hv
  have hnext : v < placeValue (top v + 1) := by
    by_contra! h
    have := le_top h
    omega
  have hf : v / placeValue (top v) < Nat.nth Nat.Prime (top v) := by
    apply (Nat.div_lt_iff_lt_mul (pv_pos _)).2
    simpa [pv_succ, mul_comm] using hnext
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ?_), ?_⟩
  · exact (Nat.le_log_iff_pow_le (by decide) hv.ne').2 ((pv_two _).trans hle)
  · rw [Nat.mod_eq_of_lt hf]
    exact (Nat.div_pos hle (pv_pos _)).ne'

theorem le_top_of_mem {v i : ℕ} (hi : i ∈ support v) : i ≤ top v := by
  have hz := (Finset.mem_filter.mp hi).2
  apply le_top
  by_contra! h
  rw [Nat.div_eq_of_lt h, Nat.zero_mod] at hz
  exact hz rfl

theorem low_mem {v : ℕ} (hv : 0 < v) : low v ∈ support v := by
  classical
  have hd := low_dvd hv
  apply Finset.mem_filter.mpr
  constructor
  · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_log_of_pow_le Nat.one_lt_two
      ((pv_two _).trans (Nat.le_of_dvd hv hd))))
  · intro hz
    have hnext : placeValue (low v + 1) ∣ v := by
      rw [pv_succ]
      exact (Nat.dvd_div_iff_mul_dvd hd).mp (Nat.dvd_of_mod_eq_zero hz)
    have := le_low hv hnext
    omega

theorem low_le_of_mem {v i : ℕ} (hv : 0 < v) (hi : i ∈ support v) : low v ≤ i := by
  classical
  by_contra! h
  have hnext := (pv_dvd (show i+1 ≤ low v from h)).trans (low_dvd hv)
  have hd := (pv_dvd h.le).trans (low_dvd hv)
  rw [pv_succ] at hnext
  exact (Finset.mem_filter.mp hi).2 (Nat.mod_eq_zero_of_dvd ((Nat.dvd_div_iff_mul_dvd hd).mpr hnext))

/-- The first nonzero digit is the last place dividing the integer. The last
nonzero digit is the last place no greater than the integer. -/
theorem spread_eq {n : ℕ} (hn : 0 < inflate n) :
    spread n = top (inflate n) - low (inflate n) := by
  unfold spread
  apply le_antisymm
  · apply Finset.sup_le
    intro p hp
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp
    have hx' := le_top_of_mem hx
    have hy' := low_le_of_mem hn hy
    omega
  · have hp : (top (inflate n), low (inflate n)) ∈
        (support (inflate n)).product (support (inflate n)) :=
      Finset.mem_product.mpr ⟨top_mem hn, low_mem hn⟩
    exact Finset.le_sup (f := fun p : ℕ × ℕ => p.1 - p.2) hp

/-- Dividing the inflated value by one of the primes in its largest place
loses at most one place. The lowest occupied place cannot increase. -/
theorem spread_shrink {n : ℕ} (hn : 1 < n) :
    ∃ k, 0 < k ∧ k < n ∧ spread n ≤ spread k + 1 := by
  obtain ⟨k, i, hk, hkn, heq, hi⟩ := shrink hn
  refine ⟨k, hk, hkn, ?_⟩
  rw [spread_eq (inflate_pos n), spread_eq (inflate_pos k)]
  have hl : low (inflate k) ≤ low (inflate n) := by
    apply le_low (inflate_pos n)
    rw [heq]
    exact (low_dvd (inflate_pos k)).trans (dvd_mul_right _ _)
  have ht : top (inflate n) ≤ top (inflate k) + 1 := by
    by_cases hz : top (inflate n) = 0
    · omega
    let j := (top (inflate n)).pred
    have hj : top (inflate n) = j+1 := by dsimp [j]; omega
    have hi' : i ≤ j := by
      have := le_top hi
      omega
    have hprod : placeValue j * Nat.nth Nat.Prime j ≤ inflate k * Nat.nth Nat.Prime i := by
      have h := top_le (inflate_pos n)
      rwa [hj, pv_succ, heq] at h
    have hp := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hi'
    have hx : placeValue j ≤ inflate k := Nat.le_of_mul_le_mul_right
      ((Nat.mul_le_mul_left (placeValue j) hp).trans hprod) (Nat.prime_nth_prime i).pos
    have := le_top hx
    omega
  omega

theorem unbounded_spread (m : ℕ) : ∃ n, 0 < n ∧ m ≤ spread n := by
  let e := placeValue (m+1)
  have he : e ≤ 2^e := Nat.le_of_lt (Nat.lt_two_pow_self)
  have hpow : 0 < 2^e := Nat.two_pow_pos _
  refine ⟨2^e, hpow, ?_⟩
  rw [spread_eq (inflate_pos _), inflate_two_pow]
  have ht := le_top (i := m+1) he
  have hl : low (2^e) ≤ 1 := by
    by_contra! h
    have hd := (pv_dvd (show 2 ≤ low (2^e) by omega)).trans (low_dvd hpow)
    have hp : 3 ∣ placeValue 2 := by
      change 3 ∣ placeValue (1+1)
      rw [pv_succ, Nat.nth_prime_one_eq_three]
      exact dvd_mul_left _ _
    exact (by decide : ¬(3 ∣ (2 : ℕ))) (Nat.prime_three.dvd_of_dvd_pow (hp.trans hd))
  omega

theorem spread_one : spread 1 = 0 := by
  rw [spread_eq (inflate_pos _), inflate_one]
  have htop := top_le (show 0 < 1 by decide)
  have h₁ : top 1 = 0 := by
    by_contra! h
    have hh := pv_strict (show 0 < top 1 by omega)
    rw [pv_zero] at hh
    omega
  simp [h₁]

theorem record_positions (m : ℕ) :
    ∃ n : ℕ, 0 < n ∧ spread n = m ∧ ∀ k : ℕ, 0 < k → k < n → spread k < m := by
  classical
  let hw := unbounded_spread m
  let n := Nat.find hw
  obtain ⟨hn, hspread⟩ := Nat.find_spec hw
  have hmin : ∀ k : ℕ, 0 < k → k < n → spread k < m := by
    intro k hk hkn
    exact lt_of_not_ge (fun hle => Nat.find_min hw hkn ⟨hk, hle⟩)
  refine ⟨n, hn, le_antisymm ?_ hspread, hmin⟩
  by_cases he : n = 1
  · simp [he, spread_one]
  · obtain ⟨k, hk, hkn, hs⟩ := spread_shrink (show 1 < n by omega)
    have := hmin k hk hkn
    omega

end OMA.A329343

theorem OMA.solution : type_of% @OMA.S_oeis_a329343.main :=
  OMA.A329343.record_positions
