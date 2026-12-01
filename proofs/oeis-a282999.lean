import OMAStatements.S_oeis_a282999
import Mathlib

/-!
# Every first-run overlap count occurs in Sigrist's greedy sequence

Problem and numerical data: Rémy Sigrist, OEIS A282841 and A282999.
Registered statement: @OriRune. Proof: @holoiii.

A prime run starts at the first multiple of that prime. While its value at
the corresponding prime index still requires the run to continue, every
new term must be divisible by that prime. Distinct quotients bound the
number of positions between changes of the active prime set. A certified
prefix supplies four long simultaneous runs. Large values in these runs
force longer blocks of overlapping runs at later indices.
-/

section
namespace OMA.S_oeis_a282999

/-- A run of consecutive prime inputs on which the prescribed lengths grow faster
than the next start times. All indices in this file are zero-based. -/
def GrowthWindow (a : ℕ → ℕ) (r : ℕ) : Prop :=
  ∃ b : ℕ, 100 ≤ b ∧ r+1 ≤ b ∧ ∀ h ≤ r, (b+2)^4 ≤ a (b+h)

theorem prime_block_lower {x b k : ℕ} (hx : 0 < x)
    (hd : ∀ h < k, Nat.nth Nat.Prime (b+h) ∣ x) : (b+2)^k ≤ x := by
  classical
  let f := fun h : ℕ => Nat.nth Nat.Prime (b+h)
  have hinj : Function.Injective f := by
    intro i j he
    have he' := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective he
    omega
  have hprod : (∏ h ∈ Finset.range k, f h) ∣ x := by
    have heq : (∏ p ∈ (Finset.range k).image f, p) = ∏ h ∈ Finset.range k, f h :=
      Finset.prod_image (f := id) (g := f) (fun _ _ _ _ he => hinj he)
    rw [← heq]
    apply Finset.prod_primes_dvd
    · intro p hp
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
      exact (Nat.prime_nth_prime _).prime
    · intro p hp
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
      exact hd _ (Finset.mem_range.mp hi)
  calc
    (b+2)^k = ∏ _h ∈ Finset.range k, (b+2) := by simp
    _ ≤ ∏ h ∈ Finset.range k, f h := by
      apply Finset.prod_le_prod'
      intro h _
      exact le_trans (by omega : b+2 ≤ b+h+2) (Nat.add_two_le_nth_prime _)
    _ ≤ x := Nat.le_of_dvd hx hprod

theorem growth_size {b r u : ℕ} (hb : 100 ≤ b) (hr : r+1 ≤ b)
    (hu : u ≤ 4*(b+r+2)^3) :
    u+r+3 ≤ (b+2)^4 ∧ (u+2)^4 ≤ (b+2)^16 := by
  have h1 : b+r+2 ≤ 2*(b+2) := by omega
  have h2 := Nat.pow_le_pow_left h1 3
  have hu' : u ≤ 32*(b+2)^3 := by nlinarith
  have hcube : b+2 ≤ (b+2)^3 := Nat.le_self_pow (by decide) _
  have hupper : u+r+3 ≤ 34*(b+2)^3 := by omega
  constructor
  · calc
      u+r+3 ≤ 34*(b+2)^3 := hupper
      _ ≤ (b+2)*(b+2)^3 := Nat.mul_le_mul_right _ (by omega)
      _ = (b+2)^4 := by ring
  · have hup : u+2 ≤ (b+2)^4 := calc
      u+2 ≤ 34*(b+2)^3 := by omega
      _ ≤ (b+2)*(b+2)^3 := Nat.mul_le_mul_right _ (by omega)
      _ = (b+2)^4 := by ring
    exact (Nat.pow_le_pow_left hup 4).trans_eq (by ring)

/-- At the last of r+1 ordered starts, those prescribed runs make r+2
successive values large enough to seed the next round. -/
theorem grow_once {a s : ℕ → ℕ} (ha : ∀ n, 0 < a n) (hs : StrictMono s)
    (hrun : ∀ i, FirstRun a i (s i))
    (hstart : ∀ i ≥ 1000, s i ≤ 4*(i+2)^3)
    {b r : ℕ} (hb : 1000 ≤ b) (hr : r+1 ≤ b) (hr20 : 20 ≤ r)
    (hlength : ∀ h ≤ r, s (b+r)+r+3 ≤ a (b+h)) :
    (∃ u, 1000 ≤ u ∧ r+2 ≤ u ∧ ∀ h ≤ r+1, (u+2)^4 ≤ a (u+h)) ∧
    (∃ i t, ∀ j < r+1, s (i+j) ≤ t ∧ t < s (i+j) + a (i+j)) := by
  let u := s (b+r)
  have hu : u ≤ 4*(b+r+2)^3 := hstart (b+r) (by omega)
  have hu0 : b+r ≤ u := hs.id_le _
  have hsize := (growth_size (by omega : 100 ≤ b) hr hu).2
  have hcover (j k : ℕ) (hj : j ≤ r) (hk : k ≤ r+1) :
      s (b+j) ≤ u+k ∧ u+k < s (b+j)+a (b+j) := by
    have hle : s (b+j) ≤ u := hs.monotone (by omega)
    have hlen := hlength j hj
    change u+r+3 ≤ _ at hlen
    omega
  refine ⟨⟨u,by omega,by omega,?_⟩, ⟨b,u,?_⟩⟩
  · intro k hk
    refine hsize.trans ((Nat.pow_le_pow_right (by omega : 0 < b+2) (by omega : 16 ≤ r+1)).trans ?_)
    apply prime_block_lower (ha _)
    intro j hj
    obtain ⟨hl,hh⟩ := hcover j k (by omega) hk
    have hlt : u+k-s (b+j) < a (b+j) := by omega
    simpa only [Nat.add_sub_of_le hl] using (hrun (b+j)).2.1 _ hlt
  · intro j hj
    simpa using hcover j 0 (by omega) (by omega)

end OMA.S_oeis_a282999
end

section
namespace OMA.A282999

private theorem nth_le_of_count {i n : ℕ} (h : (i : ℝ) < Nat.primeCounting n) :
    Nat.nth Nat.Prime i ≤ n := by
  have hn : i < Nat.primeCounting n := by exact_mod_cast h
  exact Nat.lt_succ_iff.mp (Nat.nth_lt_of_lt_count hn)

private theorem nth_le_of_chebyshev {i n : ℕ} (hn : 1 < n)
    (h : (i : ℝ) * Real.log n < n * Real.log 2 - Real.log (n + 1)) :
    Nat.nth Nat.Prime i ≤ n := by
  apply nth_le_of_count
  apply lt_of_lt_of_le _ (Chebyshev.pi_ge n)
  exact (lt_div_iff₀ (Real.log_pos (by exact_mod_cast hn))).mpr h

private theorem log_le_eighth {x : ℝ} (hx : 48 ≤ x) : Real.log x ≤ x / 8 := by
  have hp : 0 < x := by linarith
  have h := Real.log_le_sub_one_of_pos (show 0 < x / 16 by positivity)
  have h2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have h16 : Real.log (16 : ℝ) ≤ 4 := by
    calc Real.log (16 : ℝ) = 4 * Real.log 2 := by
          rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
      _ ≤ 4 := by linarith
  rw [Real.log_div (ne_of_gt hp) (by norm_num)] at h
  linarith

/-- A coarse elementary estimate, sufficient for the infinite tail of A282999. -/
theorem nth_prime_le_sq {i : ℕ} (hi : 1000 ≤ i) :
    Nat.nth Nat.Prime i ≤ (i + 2) ^ 2 := by
  have hiR : (1000 : ℝ) ≤ i := by exact_mod_cast hi
  have h2lo : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have h2hi : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hx : Real.log ((i : ℝ) + 2) ≤ ((i : ℝ) + 2) / 8 :=
    log_le_eighth (by linarith)
  have hnlog : Real.log (((i + 2) ^ 2 : ℕ) : ℝ) ≤ ((i : ℝ) + 2) / 4 := by
    push_cast
    rw [Real.log_pow]
    norm_num
    linarith
  have hnext : Real.log (((i + 2) ^ 2 : ℕ) + 1 : ℝ) ≤
      1 + ((i : ℝ) + 2) / 4 := by
    calc
      Real.log (((i + 2) ^ 2 : ℕ) + 1 : ℝ) ≤
          Real.log (2 * (((i + 2) ^ 2 : ℕ) : ℝ)) :=
        Real.log_le_log (by positivity) (by push_cast; nlinarith)
      _ = Real.log 2 + Real.log (((i + 2) ^ 2 : ℕ) : ℝ) :=
        Real.log_mul (by norm_num) (by positivity)
      _ ≤ 1 + ((i : ℝ) + 2) / 4 := by linarith
  apply nth_le_of_chebyshev (by nlinarith : 1 < (i + 2) ^ 2)
  have hmul := mul_le_mul_of_nonneg_left hnlog (show (0 : ℝ) ≤ i by positivity)
  have hlo := mul_le_mul_of_nonneg_left h2lo
    (show (0 : ℝ) ≤ ((i + 2) ^ 2 : ℕ) by positivity)
  push_cast at hlo hmul hnext ⊢
  nlinarith

/-- A uniform linear estimate over the finite range used by the certificate. -/
theorem nth_prime_le_linear {i : ℕ} (hi : 1000 ≤ i) (hi' : i ≤ 10000100) :
    Nat.nth Nat.Prime i ≤ 64 * (i + 1) := by
  have hiR : (1000 : ℝ) ≤ i := by exact_mod_cast hi
  have hu : (i : ℝ) ≤ 10000100 := by exact_mod_cast hi'
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnlog : Real.log (64 * ((i : ℝ) + 1)) ≤ 30 * Real.log 2 := by
    calc
      Real.log (64 * ((i : ℝ) + 1)) ≤ Real.log ((2 : ℝ) ^ 30) :=
        Real.log_le_log (by positivity) (by norm_num; linarith)
      _ = 30 * Real.log 2 := by rw [Real.log_pow]; norm_num
  have hnext : Real.log (64 * ((i : ℝ) + 1) + 1) ≤ 30 * Real.log 2 := by
    calc
      Real.log (64 * ((i : ℝ) + 1) + 1) ≤ Real.log ((2 : ℝ) ^ 30) :=
        Real.log_le_log (by positivity) (by norm_num; linarith)
      _ = 30 * Real.log 2 := by rw [Real.log_pow]; norm_num
  apply nth_le_of_chebyshev (by omega : 1 < 64 * (i + 1))
  push_cast
  have hmul := mul_le_mul_of_nonneg_left hnlog (show (0 : ℝ) ≤ i by positivity)
  nlinarith [mul_pos (show (0 : ℝ) < 34 * (i : ℝ) + 34 by linarith) hl]

end OMA.A282999
end

section
namespace OMA.S_oeis_a282999

theorem windows_unbounded {a s : ℕ → ℕ} (ha : ∀ n, 0 < a n) (hs : StrictMono s)
    (hrun : ∀ i, FirstRun a i (s i))
    (hglobal : ∀ i, s i ≤ (2*i+1)*Nat.nth Nat.Prime i)
    (hseed : ∃ b, 1000 ≤ b ∧ 21 ≤ b ∧ ∀ h ≤ 20, s (b+20)+23 ≤ a (b+h)) :
    ∀ K, ∃ i t, ∀ j < K, s (i+j) ≤ t ∧ t < s (i+j)+a (i+j) := by
  have cubic (i : ℕ) (hi : 1000 ≤ i) : s i ≤ 4*(i+2)^3 := by
    have h := hglobal i
    have h2 := Nat.mul_le_mul_left (2*i+1) (OMA.A282999.nth_prime_le_sq hi)
    nlinarith [h.trans h2]
  let Good (r : ℕ) := ∃ b, 1000 ≤ b ∧ r+1 ≤ b ∧ ∀ h ≤ r, s (b+r)+r+3 ≤ a (b+h)
  have succ (r : ℕ) (hr : 20 ≤ r) (hg : Good r) : Good (r+1) := by
    obtain ⟨b,hb,hbr,hlen⟩ := hg
    obtain ⟨⟨u,hu,hur,hh⟩,_⟩ := grow_once ha hs hrun cubic hb hbr hr hlen
    refine ⟨u,hu,by omega,?_⟩
    intro h hk
    apply le_trans _ (hh h hk)
    exact (growth_size (by omega : 100 ≤ u) (by omega : (r+1)+1 ≤ u)
      (cubic (u+(r+1)) (by omega))).1
  have allG (n : ℕ) : Good (20+n) := by
    induction n with
    | zero => exact hseed
    | succ n ih => exact succ (20+n) (by omega) ih
  intro K
  obtain ⟨b,hb,hbr,hlen⟩ := allG K
  obtain ⟨_,i,t,hj⟩ := grow_once ha hs hrun cubic hb hbr (by omega) hlen
  exact ⟨i,t,fun j h => hj j (by omega)⟩

end OMA.S_oeis_a282999
end

section
namespace OMA.S_oeis_a282999

private theorem firstRun_start_unique {a : ℕ → ℕ} {n s t : ℕ}
    (ha : 0 < a n) (hs : FirstRun a n s) (ht : FirstRun a n t) : s = t := by
  rcases hs with ⟨hs0, hs1, hs2⟩
  rcases ht with ⟨ht0, ht1, ht2⟩
  have hsdiv := hs1 0 ha
  have htdiv := ht1 0 ha
  simp only [Nat.add_zero] at hsdiv htdiv
  by_contra h
  rcases lt_or_gt_of_ne h with h | h
  · exact ht0 s h hsdiv
  · exact hs0 t h htdiv

private def active (a s : ℕ → ℕ) (t : ℕ) : Finset ℕ :=
  (Finset.range (t + 1)).filter fun n => s n ≤ t ∧ t < s n + a n

private theorem start_index_le {s : ℕ → ℕ} (hs : StrictMono s) (n : ℕ) : n ≤ s n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have h := hs (Nat.lt_succ_self n)
    change n + 1 ≤ s (n + 1)
    change s n < s (n + 1) at h
    omega

private theorem mem_overlap_active {a s : ℕ → ℕ} (hs : StrictMono s) {n t : ℕ} :
    n ∈ active a s t ↔ s n ≤ t ∧ t < s n + a n := by
  simp only [active, Finset.mem_filter, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨by have := start_index_le hs n; omega, h⟩

private theorem active_step {a s : ℕ → ℕ} (hs : StrictMono s) (t : ℕ) :
    (active a s (t + 1)).card ≤ (active a s t).card + 1 := by
  have hnew {n : ℕ} (hn : n ∈ active a s (t + 1) \ active a s t) : s n = t + 1 := by
    obtain ⟨hn, ho⟩ := Finset.mem_sdiff.mp hn
    rw [mem_overlap_active hs] at hn ho
    omega
  have hc : (active a s (t + 1) \ active a s t).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro n hn m hm
    exact hs.injective ((hnew hn).trans (hnew hm).symm)
  have h := Finset.card_le_card_sdiff_add_card (s := active a s (t + 1))
    (t := active a s t)
  omega

private theorem discrete_hits (c : ℕ → ℕ) (h0 : c 0 = 0)
    (hstep : ∀ t, c (t + 1) ≤ c t + 1) (k t : ℕ) (ht : k ≤ c t) :
    ∃ u, c u = k := by
  induction t with
  | zero => exact ⟨0, by omega⟩
  | succ t ih =>
    by_cases h : k ≤ c t
    · exact ih h
    · exact ⟨t + 1, by have := hstep t; omega⟩

/-- Strictly ordered positive starts and arbitrarily many simultaneous first runs
force every finite overlap cardinality, since one time step introduces at most one run. -/
theorem all_overlap_cards (a s : ℕ → ℕ) (ha : ∀ n, 0 < a n)
    (hs : StrictMono s) (h0 : 0 < s 0) (hrun : ∀ n, FirstRun a n (s n))
    (hblocks : ∀ K, ∃ i t, ∀ j < K, s (i + j) ≤ t ∧ t < s (i + j) + a (i + j)) :
    ∀ k, ∃ (j : ℕ) (runs : Finset ℕ),
      runs.card = k ∧ ∀ n, n ∈ runs ↔ InFirstRun a j n := by
  have hz : (active a s 0).card = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro n hn
    have hn := (mem_overlap_active hs).mp hn
    have := hs.monotone (Nat.zero_le n)
    omega
  intro k
  obtain ⟨i, t, hb⟩ := hblocks k
  have hcard : k ≤ (active a s t).card := by
    have hsub : (Finset.range k).image (fun j => i + j) ⊆ active a s t := by
      intro n hn
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn
      exact (mem_overlap_active hs).mpr (hb j (Finset.mem_range.mp hj))
    have h := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (fun x y h => Nat.add_left_cancel h),
      Finset.card_range] at h
    exact h
  obtain ⟨j, hj⟩ := discrete_hits (fun t => (active a s t).card) hz (active_step hs) k t hcard
  refine ⟨j, active a s j, hj, ?_⟩
  intro n
  rw [mem_overlap_active hs]
  constructor
  · exact fun h => ⟨s n, hrun n, h⟩
  · rintro ⟨u, hu, huj, hju⟩
    have heq := firstRun_start_unique (ha n) hu (hrun n)
    simpa only [heq] using And.intro huj hju

end OMA.S_oeis_a282999
end

section
namespace A282999.Waiting
open Finset

private theorem same_cut_side (cuts : Finset ℕ) {t u : ℕ}
    (eq : (cuts.filter (· ≤ t)).card = (cuts.filter (· ≤ u)).card) :
    ∀ c ∈ cuts, c ≤ t ↔ c ≤ u := by
  have le {x y : ℕ} (hxy : x ≤ y)
      (heq : (cuts.filter (· ≤ x)).card = (cuts.filter (· ≤ y)).card) :
      cuts.filter (· ≤ x) = cuts.filter (· ≤ y) := by
    apply Finset.eq_of_subset_of_card_le _ heq.ge
    intro c hc
    obtain ⟨hc, hcx⟩ := mem_filter.mp hc
    exact mem_filter.mpr ⟨hc, hcx.trans hxy⟩
  have hf : cuts.filter (· ≤ t) = cuts.filter (· ≤ u) :=
    (le_total t u).elim (fun h => le h eq) (fun h => (le h eq.symm).symm)
  intro c hc
  simpa only [mem_filter, hc, true_and] using Finset.ext_iff.mp hf c

/-- Inside a block with fixed mandatory product, the quotient is a distinct member of `[1,p]`.
Each cut increases the count of blocks by at most one, including simultaneous events. -/
theorem interval_bound (a M : ℕ → ℕ) (L U p : ℕ) (cuts : Finset ℕ)
    (inj : Function.Injective a) (pos : ∀ t, 0 < a t)
    (div : ∀ t ∈ Ico L U, M t ∣ a t) (upper : ∀ t ∈ Ico L U, a t ≤ M t * p)
    (seg : ∀ t ∈ Ico L U, ∀ u ∈ Ico L U, (∀ c ∈ cuts, c ≤ t ↔ c ≤ u) → M t = M u) :
    U-L ≤ (cuts.card+1)*p := by
  let f (t : ℕ) := ((cuts.filter (· ≤ t)).card, a t / M t)
  have hmul {t} (h : t ∈ Ico L U) : M t * (a t / M t) = a t := Nat.mul_div_cancel' (div t h)
  have count := card_le_card_of_injOn (s := Ico L U) (t := range (cuts.card+1) ×ˢ Icc 1 p) f (by
    intro t ht
    have hm := hmul ht
    have hmpos : 0 < M t := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hm; exact (pos t).ne hm
    have hqpos : 0 < a t / M t := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hm; exact (pos t).ne hm
    apply mem_product.mpr
    exact ⟨mem_range.mpr (Nat.lt_succ_of_le (card_le_card (filter_subset ..))),
      mem_Icc.mpr ⟨hqpos, Nat.le_of_mul_le_mul_left (hm ▸ upper t ht) hmpos⟩⟩) (by
    intro t ht u hu h
    have hr := congrArg Prod.fst h
    have hq := congrArg Prod.snd h
    have hm := seg t ht u hu (same_cut_side cuts hr)
    apply inj
    rw [← hmul ht, ← hmul hu, hm]
    change a t / M t = a u / M u at hq
    rw [hm] at hq
    exact congrArg (M u * ·) hq)
  simpa using count

/-- A prime contributes to the mandatory factor on the turns strictly after its first
occurrence and strictly before its first prohibited turn. -/
def activeProduct (pr s e : ℕ → ℕ) (i t : ℕ) : ℕ :=
  ∏ j ∈ (range i).filter (fun j => s j < t ∧ t < e j), pr j

def starts (s : ℕ → ℕ) (i L U : ℕ) : Finset ℕ :=
  (range i).filter fun j => L < s j + 1 ∧ s j + 1 < U

def ends (e : ℕ → ℕ) (i L U : ℕ) : Finset ℕ :=
  (range i).filter fun j => L < e j ∧ e j < U

/-- Only starts and ends whose change is strictly inside the observation interval
can split the interval. The endpoints themselves cost no extra block. -/
theorem event_bound (a pr s e : ℕ → ℕ) (i L U p : ℕ)
    (inj : Function.Injective a) (pos : ∀ t, 0 < a t)
    (div : ∀ t ∈ Ico L U, activeProduct pr s e i t ∣ a t)
    (upper : ∀ t ∈ Ico L U, a t ≤ activeProduct pr s e i t * p) :
    U-L ≤ ((starts s i L U).card+(ends e i L U).card+1)*p := by
  let sc := (starts s i L U).image (fun j => s j+1)
  let ec := (ends e i L U).image e
  have bound := interval_bound a (activeProduct pr s e i) L U p (sc ∪ ec) inj pos div upper (by
    intro t ht u hu eq
    obtain ⟨hlt,htu⟩ := mem_Ico.mp ht
    obtain ⟨hlu,huu⟩ := mem_Ico.mp hu
    have cmp (c : ℕ) (hc : L < c → c < U → c ∈ sc ∪ ec) : c ≤ t ↔ c ≤ u := by
      by_cases l : L < c
      · by_cases z : c < U
        · exact eq c (hc l z)
        · omega
      · omega
    unfold activeProduct
    congr 1
    ext j
    simp only [mem_filter]
    by_cases hj : j ∈ range i
    · have hs := cmp (s j+1) (fun hl hu => mem_union_left _ (mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,hl,hu⟩,rfl⟩))
      have he := cmp (e j) (fun hl hu => mem_union_right _ (mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,hl,hu⟩,rfl⟩))
      simp only [hj, true_and]
      exact and_congr (by simpa using hs) (by omega)
    · simp [hj])
  refine bound.trans (Nat.mul_le_mul_right p (Nat.succ_le_succ ?_))
  exact (card_union_le sc ec).trans (Nat.add_le_add card_image_le card_image_le)

theorem global_bound (a pr s e : ℕ → ℕ) (i : ℕ)
    (inj : Function.Injective a) (pos : ∀ t, 0 < a t)
    (div : ∀ t ∈ Ico 0 (s i), activeProduct pr s e i t ∣ a t)
    (upper : ∀ t ∈ Ico 0 (s i), a t ≤ activeProduct pr s e i t * pr i) :
    s i ≤ (2*i+1)*pr i := by
  have h := event_bound a pr s e i 0 (s i) (pr i) inj pos div upper
  simp only [Nat.sub_zero] at h
  apply h.trans
  apply Nat.mul_le_mul_right
  have hs : (starts s i 0 (s i)).card ≤ i := by simpa [starts, ends] using card_le_card (filter_subset _ (range i))
  have he : (ends e i 0 (s i)).card ≤ i := by simpa [starts, ends] using card_le_card (filter_subset _ (range i))
  omega

end A282999.Waiting
end

section
namespace A282999.Waiting
open Finset

/-- Before the next run starts, turns covered by earlier intervals cost at most
the sum of their lengths. On every other turn the mandatory product is one, so
injectivity and the greedy upper bound allow at most `pr i` such turns. -/
theorem prefix_sum_bound (a pr s e : ℕ → ℕ) (i : ℕ)
    (inj : Function.Injective a) (pos : ∀ t, 0 < a t)
    (hend : ∀ j < i, e j ≤ s j + a j)
    (upper : ∀ t ∈ Ico 0 (s i), a t ≤ activeProduct pr s e i t * pr i) :
    s i ≤ pr i + ∑ j ∈ range i, a j := by
  let occupied := (range i).biUnion fun j => Ico (s j) (s j + a j)
  let empty := range (s i) \ occupied
  have hoccupied : occupied.card ≤ ∑ j ∈ range i, a j := by
    calc
      occupied.card ≤ ∑ j ∈ range i, (Ico (s j) (s j + a j)).card := card_biUnion_le
      _ = ∑ j ∈ range i, a j := by simp
  have hprod {t : ℕ} (ht : t ∈ empty) : activeProduct pr s e i t = 1 := by
    obtain ⟨ht, hnot⟩ := mem_sdiff.mp ht
    have hempty : (range i).filter (fun j => s j < t ∧ t < e j) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      obtain ⟨hji, hst, hte⟩ := mem_filter.mp hj
      apply hnot
      exact mem_biUnion.mpr ⟨j, hji, mem_Ico.mpr
        ⟨hst.le, hte.trans_le (hend j (mem_range.mp hji))⟩⟩
    simp [activeProduct, hempty]
  have hempty : empty.card ≤ pr i := by
    have h := card_le_card_of_injOn (s := empty) (t := Icc 1 (pr i)) a (by
      intro t ht
      have hlt : t < s i := mem_range.mp (mem_sdiff.mp ht).1
      have hu := upper t (mem_Ico.mpr ⟨Nat.zero_le _, hlt⟩)
      rw [hprod ht, one_mul] at hu
      exact mem_Icc.mpr ⟨pos t, hu⟩) inj.injOn
    simpa using h
  have h : (range (s i)).card ≤ empty.card + occupied.card :=
    card_le_card_sdiff_add_card
  simp only [card_range] at h
  omega

theorem seed_start_lt (a pr s e : ℕ → ℕ)
    (inj : Function.Injective a) (pos : ∀ t, 0 < a t)
    (hend : ∀ j < 1539, e j ≤ s j + a j)
    (upper : ∀ t ∈ Ico 0 (s 1539),
      a t ≤ activeProduct pr s e 1539 t * pr 1539)
    (hp : pr 1539 ≤ 13000)
    (hsum : (∑ j ∈ range 1540, a j) ≤ 9587267) :
    s 1539 < 10000000 := by
  have h := prefix_sum_bound a pr s e 1539 inj pos hend upper
  have hsum' : (∑ j ∈ range 1539, a j) ≤ ∑ j ∈ range 1540, a j :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => Nat.zero_le _)
  omega

end A282999.Waiting
end

section
namespace OMA.S_oeis_a282999
noncomputable abbrev runPrime (n : ℕ) := Nat.nth Nat.Prime n

def SeenAt (a : ℕ → ℕ) (n s : ℕ) : Prop :=
  runPrime n ∣ a s ∧ ∀ j < s, ¬runPrime n ∣ a j

theorem SeenAt.unique {a n s r} (hs : SeenAt a n s) (hr : SeenAt a n r) : s = r := by
  rcases lt_trichotomy s r with h | h | h
  · exact (hr.2 s h hs.1).elim
  · exact h
  · exact (hs.2 r h hr.1).elim

def PrefixOK (a : ℕ → ℕ) (t x : ℕ) : Prop :=
  0 < x ∧ (∀ i < t, a i ≠ x) ∧
    ∀ n < t, ∀ s < t, SeenAt a n s →
      (t < s + a n → runPrime n ∣ x) ∧ (t = s + a n → ¬runPrime n ∣ x)

theorem prefix_congr {a b : ℕ → ℕ} {t x : ℕ} (h : ∀ i < t, a i = b i) :
    PrefixOK a t x ↔ PrefixOK b t x := by
  have forward : ∀ {f g : ℕ → ℕ}, (∀ i < t, f i = g i) → PrefixOK f t x → PrefixOK g t x := by
    intro f g he ⟨hx,hfresh,hr⟩
    refine ⟨hx,fun i hi => he i hi ▸ hfresh i hi,?_⟩
    intro n hn s hs hseen
    rw [←he n hn]
    exact hr n hn s hs ⟨he s hs ▸ hseen.1,fun j hj => he j (hj.trans hs) ▸ hseen.2 j hj⟩
  exact ⟨forward h,forward (fun i hi => (h i hi).symm)⟩

theorem valid_prefix {a : ℕ → ℕ} (h : Valid a) (t : ℕ) : PrefixOK a t (a t) := by
  refine ⟨h.2.1 t,fun i hi e => (Nat.ne_of_lt hi) (h.1 e),?_⟩
  intro n _ s hs hseen
  obtain ⟨r,hinter,hdiv,hstop⟩ := h.2.2 n
  have hstart : SeenAt a n r := ⟨by simpa using hdiv 0 (h.2.1 n),hinter⟩
  have eq := hstart.unique hseen
  subst r
  constructor
  · intro ht
    have hh := hdiv (t-s) (by omega)
    rwa [show s+(t-s)=t by omega] at hh
  · rintro rfl
    exact hstop

theorem greedy_lex {a : ℕ → ℕ}
    (minimal : ∀ t x, PrefixOK a t x → a t ≤ x) {b : ℕ → ℕ} (hb : Valid b) :
    a = b ∨ LexLess a b := by
  classical
  by_cases he : a = b
  · exact Or.inl he
  right
  have hne : ∃ i, a i ≠ b i := by
    simpa only [not_forall] using mt funext he
  let i := Nat.find hne
  have hpre : ∀ j < i, a j = b j := fun j hj => not_not.mp (Nat.find_min hne hj)
  have hle := minimal i (b i) ((prefix_congr hpre).mpr (valid_prefix hb i))
  exact ⟨i, lt_of_le_of_ne hle (Nat.find_spec hne), hpre⟩
theorem runPrime_prime (n : ℕ) : (runPrime n).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n

theorem runPrime_strictMono : StrictMono runPrime :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

theorem runPrime_dvd {i j : ℕ} : runPrime i ∣ runPrime j ↔ i = j := by
  rw [(runPrime_prime j).dvd_iff_eq (runPrime_prime i).ne_one]
  exact ⟨fun h => runPrime_strictMono.injective h.symm, fun h => congrArg runPrime h.symm⟩

noncomputable def ActiveIx (a : ℕ → ℕ) (t : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range t).filter (fun n => ∃ s<t, SeenAt a n s ∧ t<s+a n)

noncomputable def Mandatory (a : ℕ → ℕ) (t : ℕ) : ℕ := ∏ n ∈ ActiveIx a t, runPrime n

theorem mem_active {a : ℕ → ℕ} {t n : ℕ} :
    n ∈ ActiveIx a t ↔ n<t ∧ ∃ s<t, SeenAt a n s ∧ t<s+a n := by
  classical
  simp [ActiveIx]

theorem mandatory_pos (a : ℕ → ℕ) (t : ℕ) : 0 < Mandatory a t :=
  Finset.prod_pos (fun n _ => (runPrime_prime n).pos)

theorem dvd_mandatory {a : ℕ → ℕ} {t n : ℕ} : runPrime n ∣ Mandatory a t ↔ n ∈ ActiveIx a t := by
  classical
  simp [Mandatory, (runPrime_prime n).prime.dvd_finsetProd_iff, runPrime_dvd]

theorem mandatory_dvd {a : ℕ → ℕ} {t x : ℕ} (h : PrefixOK a t x) : Mandatory a t ∣ x := by
  classical
  have prod_dvd (s : Finset ℕ) (hs : ∀ n ∈ s, runPrime n ∣ x) :
      (∏ n ∈ s, runPrime n) ∣ x := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi]
      apply Nat.Coprime.mul_dvd_of_dvd_of_dvd _ (hs i (by simp)) (ih (fun n hn => hs n (by simp [hn])))
      apply (runPrime_prime i).coprime_iff_not_dvd.mpr
      simpa [(runPrime_prime i).prime.dvd_finsetProd_iff,runPrime_dvd] using hi
  apply prod_dvd
  intro n hn
  obtain ⟨hnt,s,hst,hseen,ha⟩ := mem_active.mp hn
  exact (h.2.2 n hnt s hst hseen).1 ha

theorem multiple_ok {a : ℕ → ℕ} {t q : ℕ} (hq : q.Prime)
    (fresh : ∀ i<t, ¬q ∣ a i) : PrefixOK a t (Mandatory a t*q) := by
  refine ⟨Nat.mul_pos (mandatory_pos a t) hq.pos,?_,?_⟩
  · intro i hi eq
    exact fresh i hi (eq ▸ dvd_mul_left _ _)
  · intro n hn s hs hseen
    constructor
    · intro ha
      exact dvd_mul_of_dvd_left (dvd_mandatory.mpr (mem_active.mpr ⟨hn,s,hs,hseen,ha⟩)) _
    · intro cool hd
      rcases (runPrime_prime n).dvd_mul.mp hd with hM | hp
      · obtain ⟨_,r,_,hr,ha⟩ := mem_active.mp (dvd_mandatory.mp hM)
        have eq := hr.unique hseen
        omega
      · have eq := (hq.dvd_iff_eq (runPrime_prime n).ne_one).mp hp
        exact fresh s hs (eq ▸ hseen.1)

theorem prefix_exists (a : ℕ → ℕ) (t : ℕ) : ∃ x, PrefixOK a t x := by
  classical
  let L := (Finset.range t).sup (fun i => max (a i) (runPrime i))
  obtain ⟨q,hq,hprime⟩ := Nat.exists_infinite_primes (L+1)
  refine ⟨Mandatory a t*q, Nat.mul_pos (mandatory_pos a t) hprime.pos,?_,?_⟩
  · intro i hi he
    have h := Finset.le_sup (f := fun i => max (a i) (runPrime i)) (Finset.mem_range.mpr hi)
    have h' := Nat.le_mul_of_pos_left q (mandatory_pos a t)
    change max (a i) (runPrime i) ≤ L at h
    omega
  · intro n hn s hs hseen
    constructor
    · intro ha
      exact dvd_mul_of_dvd_left (dvd_mandatory.mpr (mem_active.mpr ⟨hn,s,hs,hseen,ha⟩)) _
    · intro cool hd
      rcases (runPrime_prime n).dvd_mul.mp hd with hM | hp
      · obtain ⟨_,r,_,hr,ha⟩ := mem_active.mp (dvd_mandatory.mp hM)
        have eq := hr.unique hseen
        omega
      · have eq := (hprime.dvd_iff_eq (runPrime_prime n).ne_one).mp hp
        have h := Finset.le_sup (f := fun i => max (a i) (runPrime i)) (Finset.mem_range.mpr hn)
        change max (a n) (runPrime n) ≤ L at h
        omega

noncomputable def greedy (t : ℕ) : ℕ := by
  classical
  exact Nat.strongRecOn t (fun i rec => Nat.find (prefix_exists (fun j => if h : j < i then rec j h else 0) i))

theorem greedy_properties (t : ℕ) :
    PrefixOK greedy t (greedy t) ∧ ∀ x, PrefixOK greedy t x → greedy t ≤ x := by
  classical
  let a := fun j => if j<t then greedy j else 0
  have congr : ∀ x, PrefixOK a t x ↔ PrefixOK greedy t x :=
    fun _ => prefix_congr (fun j hj => if_pos hj)
  have eq : greedy t = Nat.find (prefix_exists a t) := by
    unfold greedy
    rw [Nat.strongRecOn_eq]
    apply Nat.find_congr'
    intro x
    apply prefix_congr
    intro j hj
    rw [dif_pos hj]
    exact (if_pos hj).symm
  rw [eq]
  exact ⟨(congr _).mp (Nat.find_spec _), fun x hx => Nat.find_min' _ ((congr x).mpr hx)⟩

theorem greedy_injective : Function.Injective greedy := by
  intro i j e
  rcases lt_trichotomy i j with h|h|h
  · exact ((greedy_properties j).1.2.1 i h e).elim
  · exact h
  · exact ((greedy_properties i).1.2.1 j h e.symm).elim

end OMA.S_oeis_a282999
end

section
namespace OMA.A282999.Seed

private def code : ℕ → ℕ
  | 0 => 0x1540044000cc00220004400100010400340009c001a00034000c000b0002100058000b000240008000a800230007000150003800070003c000a000140004000180003000080001
  | 1 => 0x6c00190006000a1002280073001700045000b8001700050011d0042800f70039000d1002f800ab002600085001c8005f0013000390009800130004800aa002640088001dc0066
  | 2 => 0x83c01f00074401b20064c01740055401360045c00f80036400ba0026c007c00174003e0007c001e00658017900570013f004880105003a000cb002b80091001d00057000e8001d
  | 3 => 0xf08039d00de0035300cb8030900b9002bf00a68027500940022b0081801e1006f00197005c8014d004a001030037800b900250006f00128002500090002000a2c026c00934022e
  | 4 => 0x1294047c0114c042a0100403d800ebc038600d74033400c2c02e200ae402900099c023e0085401ec0070c019a005c401480047c00f60033400a4001ec0052000a400280103003e7
  | 5 => 0x117804330102003dd00ec8038700d70033100c1802db00ac0028500968022f0081001d9006b8018300560012d0040800d7002b0008100158002b0166c0572015240520013dc04ce
  | 6 => 0x350009f001a80035000c80031000c0017800524011a003ac00bc00234005e000bc002d01c3806e301ae0068d0198806370183005e1016d8058b0158005350142804df012d00489
  | 7 => 0xb70029f009880225007a001ab005b80131003d000b7001e8003d000f0028900938021300760019d005880127003b000b1001d8003b000e00037000d801dd006a00173004f80109
  | 8 => 0x13e404b6011cc043000fb403aa00d9c032400b84029e0096c02180075401920053c010c0032400860010c004200100003f014f8050101310048701128040d00f40039300d580319
  | 9 => 0x12dc0470010a403e200e6c035400c3402c6009fc0238007c401aa0058c011c00354008e0011c00460228c08600207407da01e5c075401c4406ce01a2c06480181405c2015fc053c
  | 10 => 0x49000db002480049001200c3402fb40ba602d7c0b1802b440a8a0290c09fc026d4096e0249c08e00226408520202c07c401df4073601bbc06a801984061a0174c058c0151404fe
  | 11 => 0x7c8019f0053000f90029800530014400500100c03b400d94031600b1c0278008a401da0062c013c003b4009e0013c004e00134004b00db0032300b6802910092001ff006d8016d
  | 12 => 0xde8032100b20026f0085801bd00590010b002c80059001600054021b8081b01f20077501c8806cf019f00629017580583014c004dd01228043700f90039100cf802eb00a600245
  | 13 => 0x180005b001680d8f034d80cdd032100c2b02f480b7902c800ac7029b80a15026f009630242808b10216007ff01e98074d01bd0069b0190805e9016400537013780485010b003d3
  | 14 => 0x30800bbf02d780afd02a700a3b0276809790246008b70215807f501e50073301b4806710184005af0153804ed01230042b00f28036900c2002a70091801e5006100123003080061
  | 15 => 0xe34032800b0c025e007e40194004bc00ca0019400640018c006204ed0135304bc81291048c011cf045b8110d042b0104b03fa80f8903ca00ec7039980e05036900d43033880c81
  | 16 => 0x40b40fc803d8c0efe03a640e340373c0d6a034140ca0030ec0bd602dc40b0c02a9c0a420277409780244c08ae0212407e401dfc071a01ad40650017ac05860148404bc0115c03f2
  | 17 => 0xce002d1009a802030067001350033800670669419400636c18760604417ac05d1c16e2059f41618056cc154e053a414840507c13ba04d5412f004a2c122604704115c043dc1092
  | 18 => 0x6d0014700368006d001b0071b01ac0064501768056f014100499010b803c300d6002ed00a080217006b0014100358006b001a40068019c0060901688053b01350046d01018039f
  | 19 => 0x1c0006e039e80e0d036800d33033180c5902fb00b7f02c480aa5028e009cb0257808f102210081701ea8073d01b400663017d805890147004af0110803d500da002fb00a380221
  | 20 => 0x38800daf034f80ccd031700beb02de80b0902a600a27026d8094502350086301fc8078101c40069f018b805bd0153004db011a803f900e20031700a980235007100153003880071
  | 21 => 0xfe0037900be8027b007f0017d003f8007f001f8007d001e40078001d416830584815a1054c014bf0513813dd04db012fb04a281219046a0113704318105503f900f7303c080e91
  | 22 => 0x4f60135904b68125b04770115d04378105f03f800f6103b880e63037900d65033980c6702fa00b6902ba80a6b027b0096d023b8086f01fc0077101bc80673017d00575013d80477
  | 23 => 0x4180083002080080086f0213d082f8203f07f001f4107b081e43077101d45073181c4706f201b4906b281a4b06730194d06338184f05f40175105b481653057501555053581457
  | 24 => 0x459810e3041800fdd03d680ed7039500dd1035380ccb031200bc502d080abf028f009b9024d808b3020c007ad01ca806a70189005a101478049b01060039500c48028f008300189
  | 25 => 0x8718214308300203d07ee81f3707ad01e31076b81d2b072a01c2506e881b1f06a701a1906658191306240180d05e28170705a101601055f814fb051e013f504dc812ef049b011e9
  | 26 => 0x178c055a01344044800efc033600ab402240066c0112002240087002102b7f0abf02a790a7d829730a3c0286d09fa8276709b90266109778255b09360245508f48234f08b302249
  | 27 => 0x5c0c167a057c415680537c145604f34134404aec1232046a411200425c100e03e140efc039cc0dea035840cd80313c0bc602cf40ab4028ac09a20246408900201c077e01bd4066c
  | 28 => 0xa08c279a09c442688097fc2576093b4246408f6c235208b242240086dc212e08294201c07e4c1f0a07a041df8075bc1ce6071741bd406d2c1ac2068e419b00649c189e06054178c
  | 29 => 0xadc022c0068401160022c36960d83435840d3ec34720cfa433600cb5c324e0c714313c0c2cc302a0be842f180ba3c2e060b5f42cf40b1ac2be20ad642ad00a91c29be0a4d428ac
  | 30 => 0x505c138c04c041276047ac116004354104a03efc0f3403aa40e1e0364c0d08031f40bf202d9c0adc0294409c6024ec08b002094079a01c3c0684017e4056e0138c045800f340342
  | 31 => 0x95dc24ec0918423d608d2c22c0088d421aa0847c2094080241f7e07bcc1e68077741d520731c1c3c06ec41b2606a6c1a100661418fa061bc17e405d6416ce0590c15b8054b414a2
  | 32 => 0xdb5c364c0d70435360d2ac34200ce54330a0c9fc31f40c5a430de0c14c2fc80bcf42eb20b89c2d9c0b4442c860afec2b700ab942a5a0a73c29440a2e4282e09e8c271809a342602
  | 33 => 0x1748053d012a0041300df802e90095001bf004a800950024c00900023c008c1027440120fe1c3efc0f9c43de60f56c3cd00f1143bba0ecbc3aa40e864398e0e40c38780dfb43762
  | 34 => 0x61c817dd05d2016b3058781589053d0145f04f28133504a80120b045d810e1041300fb703c880e8d037e00d63033380c3902e900b0f029e809e50254008bb02098079101bf00667
  | 35 => 0xac482a7d0a7a029530a2f8282909e5026ff099a825d50950024ab09058238108bb0225708708212d08260200307db81ed9079101daf074681c8506fc01b5b06b181a31066701907
  | 36 => 0xf6c83d1d0f2203bf30ed783ac90e8d0399f0e42838750df80374b0dad836210d63034f70d18833cd0cce032a30c83831790c390304f0bee82f250ba402dfb0b5982cd10b0f02ba7
  | 37 => 0x25c009613ca04e93137f84d69133504c3f12ea84b1512a0049eb1255848c1120b0479711c08466d117604543112b8441910e1042ef1096841c5104c0409b100183f710fb703e47
  | 38 => 0x4ddc12e00492411b20446c108403fb40f5603afc0e28036440cfa0318c0bcc02cd40a9e0281c097002364084201eac0714019f405e60153c04b801084038a00bcc025c00714012e
  | 39 => 0x995c25c0094a4249208fec236408b3422360867c2108081c41fda07d0c1eac078541d7e0739c1c5006ee41b2206a2c19f40657418c6060bc179805c04166a0574c153c05294140e
  | 40 => 0xe4dc38a00e02437720db6c36440d6b435160d1fc33e80cd4432ba0c88c318c0c3d4305e0bf1c2f300ba642e020b5ac2cd40b0f42ba60ac3c2a780a784294a0a2cc281c09e1426ee
  | 41 => 0x1305c4b8012ba44a52126ec49241223447f611d7c46c8118c4459a1140c446c10f54433e10a9c4210105e440e21012c3fb40fc743e860f7bc3d580f3043c2a0ee4c3afc0e99439ce
  | 42 => 0xeb80311009d001d7004e8009d00270009a168fc59a816444587a15f8c574c15ad4561e1561c54f01516453c214cac5294147f451661433c503813e844f0a139cc4ddc135144cae
  | 43 => 0x5d3816b105850157705368143d04e8013030499811c9044b0108f03fc80f5503ae00e1b035f80ce1031100ba702c280a6d0274009330225807f901d7006bf018880585013a0044b
  | 44 => 0xabb82a510a6d029170a1e827dd09d0026a309818256909330242f08e4822f50896021bb08478208107f901f4707aa81e0d075c01cd3070d81b9906bf01a5f0670819250622017eb
  | 45 => 0xfa383df10f5503cb70f0683b7d0eb803a430e69839090e1b037cf0dcc836950d7e0355b0d2f834210ce1032e70c92831ad0c44030730bf582f390ba702dff0b5882cc50b0a02b8b
  | 46 => 0x148b85191143d0505713ee84f1d13a004de3135184ca9130304b6f12b484a351266048fb1217847c111c904687117a8454d112c0441310dd842d9108f0419f1040840650ff203f2b
  | 47 => 0x63f712be531fb863f718d6862bd18880618318398604917eb05f0f179c85dd5174e05c9b16ff85b6116b105a271662858ed1614057b315c58567915770553f15288540514da052cb
  | 48 => 0xc7ee2bbc195f29f3d3
  | _ => 0

def value (i : ℕ) : ℕ := (code (i/32) >>> (18*(i%32))) % 262144

theorem tail_value (j : ℕ) (hj : j<8) : value (1532+j) = (j+1)*25591 := by
  have h : ∀ j : Fin 8, value (1532+j.val) = (j.val+1)*25591 := by decide +kernel
  exact h ⟨j,hj⟩

set_option maxRecDepth 10000 in
theorem prefix_value_le (i : ℕ) (hi : i<1532) : value i ≤ 25434 := by
  have h : ∀ i : Fin 1532, value i.val ≤ 25434 := by decide +kernel
  exact h ⟨i,hi⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem sum_value : (∑ i ∈ Finset.range 1540, value i) = 9587267 := by decide +kernel

end OMA.A282999.Seed
end

section
namespace OMA.A282999.Seed
open OMA.S_oeis_a282999
theorem seed_allowed_of (first pval lookup : ℕ → ℕ)
    (hp : ∀ i < 1540, 0 < value i) (hl : ∀ i < 1540, lookup (value i) = i)
    (prime_index_lt : ∀ {s n}, s < 1540 → runPrime n ∣ value s → n < 38)
    (first_seen : ∀ n, n < 38 → SeenAt value n (first n))
    (prime_value : ∀ n, n < 38 → runPrime n = pval n)
    (prefix_runs : ∀ n : Fin 38, ∀ j : Fin (min (value n.val + 1) (1540-first n.val)),
      (j.val < value n.val → pval n.val ∣ value (first n.val+j.val)) ∧
      (j.val = value n.val → ¬ pval n.val ∣ value (first n.val+j.val)))
    (t : ℕ) (ht : t < 1540) : PrefixOK value t (value t) := by
  refine ⟨hp t ht, ?_, ?_⟩
  · intro i hi eq
    have l := hl i (hi.trans ht)
    have r := hl t ht
    rw [eq, r] at l
    exact hi.ne l.symm
  · intro n _ s hs seen
    have hn := prime_index_lt (hs.trans ht) seen.1
    have eq := seen.unique (first_seen n hn)
    subst s
    rw [prime_value n hn]
    by_cases h : t ≤ first n + value n
    · let j := t-first n
      have hj : j < min (value n+1) (1540-first n) := by dsimp [j]; omega
      have cert := prefix_runs ⟨n,hn⟩ ⟨j,hj⟩
      change (j < value n → pval n ∣ value (first n+j)) ∧
        (j = value n → ¬pval n ∣ value (first n+j)) at cert
      have place : first n+j=t := by dsimp [j]; omega
      rw [place] at cert
      exact ⟨fun h => cert.1 (by omega), fun h => cert.2 (by omega)⟩
    · exact ⟨fun ht => False.elim (by omega), fun ht => False.elim (by omega)⟩

end OMA.A282999.Seed
end

section
namespace OMA.A282999.Seed

private def offsetWord : ℕ → ℕ
  | 0 => 0xa30254350cd75601860a2c1469a03d0fc3f2e21b69e489c730140b10b0034ee1133d605822b58392af800800
  | 1 => 0x5774716312b8203bdd02bc7fd04557928982050daab65440c29c1e01ce7407f3c33bce58753b5712798548d9
  | 2 => 0x3d443e88240878a9234b36078fb9bd472510ee63402b62ab0a903a92d6944b91665d9515109ed2585501eb26
  | 3 => 0x15d75cd719ca4e2025d174a0d049dfd0e0707d99dc544a91b0dd06295c102e7d754eae7a3fd6e342aa979c4d
  | 4 => 0x812b4add34f08f48c5aa09b53402debaab79199189026ef1088d56419e4e9fa9888482ecff01bb115ed45cd1
  | 5 => 0x1de7f6e7d39b520d5ddc012686f2b73f86f306986aa5b9e88eeea8137680ecac50687551468996596a849490
  | 6 => 0xa6a96aaac22216c4d17d9e5315dea391cbdb20c5ecb4aac1d9e659a5b55b21717663a20af3538b931f2d0d96
  | 7 => 0xbaf162e089b36f306a115142d4a66e13db6959ee748e8b32ecc0418a797524bd15b672eae92138061b21c461
  | 8 => 0x79163d00d48af4a79f22f9766c26e3deaadcdc0add8271edeea453ea5c00133481b2f4ce8a5ce1b68ee15000
  | 9 => 0x8ec48ce1ae7ae57daf349d6621688b52991978e9ab15adef05f4df09ad66eee25683975ed92d8a968dab03d2
  | 10 => 0x945241ef2476fb36668bf00010912244940d696bfde5870d2130c599d976df139893576574da56a1682bc498
  | 11 => 0x2ee25d5900000157828bc59e33aaad24c81a98d374fe95e51aa6d4dbb571cc2cb486332ea955a5dd06668bfa
  | 12 => 0x1aa00292ca37d69d2f6db74f338ec7c8a18b50592503b7d732e500879d375addd57ab4c1c4b28796002be5cf
  | 13 => 0x6a173aaf104b70682c9cddb50eb1d9984ad28d2ec5d44fc8726b49b59456aebc0f4b4bf6e1563ba72b83357d
  | 14 => 0x172c03b56ba058184285beecb0a7d815dd1ca8cc2c6b775a7458aba31fef8993bb539dc0c5da583e583583
  | 15 => 0x60966ae6ae69f8001b4b6dba12cab24cab9c63a2332fbab67d6f3dc356d8639ac956d6d6408904dc850a5d82
  | _ => 0

private def slotWord : ℕ → ℕ
  | 0 => 0x4def19bb4976a766a0c2410e600df88db701179ef2ac71cc700332841e508a20bc1c805ab59af13630c00033
  | 1 => 0x6de8040c8425884767703ab1528c2a32c51a94c300374f8819d50752f0412cb815a88ca5155bb9b5244dcd12
  | 2 => 0xa86c3ca414b6b4162ef810bd26d8ec3eb8eeaf8265a89ff452381e49c86a1831230a6b8002c04772a251e8dd
  | 3 => 0x3656d5d6c4b11e028930a04608e6f841c5aa78696ab0bc44ac4a28164210245308948ef5b05dc0c496e2a1bb
  | 4 => 0xb1b106b7bd47ccd884343b546b4c2759b4140f0c2af18c73a2a2d2c6fca9678a794fae0623d32270ba5f20f5
  | 5 => 0x6ba8f81821b21d0b8a6d224a9098118c9102c040a35126eae1efd5498a980095854dcfd27824e06cdc193c5b
  | 6 => 0x3bf095c84eb0d94a032225baa900bf38f90449606063776cc005d0d7a6aa29fd1782e4082dc92b5c5541f550
  | 7 => 0x2e220e998352441fd5733484735ee23128355924c078082f24dc3671f8198e507414cdfe7bd7895548e8129f
  | 8 => 0x8ac90c660df9a234e428c446a8e85eafb01d1e85f9fc1a4cb5450b62bd7e6379b1afad92c18711250d0c613d
  | 9 => 0x2a94e47b9875e80edf71d67c64fddf8f6b9f428a9b1143456a0090d1e6e854e818a2146c849831c353227293
  | 10 => 0xa0a49d36d5e2344d1084cc34e9963590c7516f02b2642267b4645c50e4542dc3c48b23e64cd305532e6409a9
  | 11 => 0x96ec96f92769ba82490aec33a82cb92b43d457206d319e8e76b03152d0fe09235c2c656eee9d925495e3b170
  | 12 => 0x31a27a0a85273887a9b59db2c646b9d817a0e6548c224005fcf9b52a56b3a83022aaa720bb25f6807312816d
  | 13 => 0xad447a1424205c97117a6290f6006d3d17b770664a9a676ad902dea975049142d49a72754926aa557d8faaef
  | 14 => 0x48c05e5700fba1046365359273820db725f4271db80d968d323a0092ee8f001369bb69b21f3388fd189932aa
  | 15 => 0x1680b017c698783c01351db080ae07c58adab61f54cf6c74900f3f50100aab1bae39e0724581a52c685df013
  | 16 => 0x93c886af8afb911f2368a1b5e0c89e07906362e3dbb63e4a5d7cc66bd860416d1a0f8a0a974b104917c1a1a2
  | 17 => 0x8531aa27cdc1567c0c7aa045c1245d85c99a590224900aac148a03d912cddd35da418d26f9a5808a6001c529
  | 18 => 0xad92bcf39a3b861adec2c83fc1b4ce06820b27c33dc6444b891385aae5596a00b9096a6e558599d8a8661039
  | 19 => 0x1334725e9295a11cc384407902451c08c4270516335f90022d753235316accd8110f4380521aa0deb64373e7
  | 20 => 0x634359c8cb0b1ce36a98aa9c34d1d05d85c89d0f04f213eb7e51468150274f597a73c26877a9eb956d8549ce
  | 21 => 0x3de0049b0e7214c360411c100364a4d9483eae9d9a841b939c65c671fa7d1e525995a2d4599bd16434504413
  | 22 => 0x236e0a3ed097641188c15f9a0cf2865d222c5b20057ab74b3e65aad5f03e87dba9b923d253c8f1e25a939bf9
  | 23 => 0x760558ebd3ab9abc210ce35e45150ec4c3806c2711433404cd4a12f282548905572dcaee6cd462b345a5c316
  | 24 => 0x55e5cebdadd6d7692dbd7e312e6cb59654bb420d73aca8288c754029405d1de0b0358d21fe962bc0561d19ab
  | 25 => 0xb30741fe4655006b5533c272865652de7348b1d0a12d0bc62e4450e7df356e71c388442cc21e6a306d17441d
  | 26 => 0x9e6b6d343316010b4588047ae788ef1dbafe8b1adc38ab2c5e8fdde9ea73654a11b22c2a461c6b4eee2d6b3a
  | 27 => 0xae833d8754271807d19b028676d13ab4b89b2b181b5680eafc0dd6678aa20fd9e96dd6962d52f3dc7a10cb3e
  | 28 => 0x448081cfd0185710dd888ab6009df4c48562f1dd7b7168ceae81b44ac519006025b62c523fc5cb96a9260de5
  | 29 => 0x5677d0a60930d4fd8423092a2d6032a860af5c228a9532431dc296107e1a414c30aef128f2d078bb44e53028
  | 30 => 0x12f4f27c88e92cdd2d0bf736a2e9990a2a94a71c90c680a5bcc508715d35907089b381f46c41e1041ee60076
  | 31 => 0xa9e399b40c5bf03063737a1803c9aac2f7c2755288ad5dc29c5293b6af3a456365c00b68800a3b4035d3bacb
  | 32 => 0xb0e8d2ff8ec7b865c768eb54e854ed2a27683a4728e81c74987128e63c3f86f571672339e18cd98cf6865186
  | 33 => 0x72b5b88a9beaad31c8b9115cef3e72c207ba46608569b4643c819089b0ffa38b8379c41880b541ff3e1a714f
  | 34 => 0x438cd541947516500beab948e4f98ea7f28d0f49637d0be01cdf9289344e9a14b3b984d56e34a4c24c250c52
  | 35 => 0x3ef6e6cf1c16412a18ccfc36e128d343f872650d99934f0881e6a7e5e7378cb179b7a574a75bec04c8adf94a
  | 36 => 0xb848fe3cd2149a97a2ac3a44c858eea71a9a9ea7b5683a4b94e9bb55ea7e9c34577a47462355268671ce21c9
  | 37 => 0x592df1c5d3d666ad60754e4d723531a69598d992b2458c292a4dd1eb331d6c65d32ae8c918a36476d3515de4
  | 38 => 0x6c3312f0be56bcb79862d66db3aa9c5d463f0a97e59f6a1401f42c3be37d5d238a9a8d3e9bba717caf40ead1
  | 39 => 0xa977b9fdb9aaf937dc3dd967f2d6e0511a9114dbcd1965f6aac936a7997dde0b2b7c4e96f333609b05a41b1b
  | 40 => 0x630e244805077485c2e84fac37f82384881521205851aba10e7dd89b8f7eef5ac0928084d2d677ff33a474be
  | 41 => 0x6f6440c10d540441c6a0d01842e07c0b75fe8104c3d612a6612908d582258442bc10a1f877077ab08a430969
  | 42 => 0x33e668c82c2374664c72d2310aad4297b2eb64d651ec7b259cb016638499c9c9322627149711f4245f08921f
  | 43 => 0x52151d2d24f5facb976a4c496f2d2424445a835039f13f27d9921f89f4b14f1c493a872ef6c3253280ccf28c
  | 44 => 0xb1ec2e4abd586f6a6a8d15620bae7f5e8564bdd83b049a4e22394275c6b996bafe5ed5e547bf24f736d70b98
  | 45 => 0xa4b60a1b435bad56a03393990e5a61be07e0dddb9b458a0de2225956838065fc197f4cf589b6c8c0ca9e04ed
  | 46 => 0x6ead65a3d3bba30c566db256ea1d395e38589c1332554928dd0c5ac3fe7f643590bde772591bc7e739a77cbb
  | 47 => 0xbaf6ced35a2b1161abb575ab956ea4d3ea4f48287d0ba093f6654b69391e222c2481300df6bec978e89cbb84
  | 48 => 0xc0981302604c0981302604c0981302604c0981302604c0981302604c0981302604c0981302604c097f6fe5fa
  | 49 => 0xc0981302604c0981302604c0981302604c0981302604c0981302604c0981302604c0981302604c0981302604
  | 50 => 0xc0981302604c0981302604c0981302604c0981302604c0981302604c0981302604c0981302604c0981302604
  | 51 => 0xc0981302604c0981302604c0981302604c0981302604c0981302603c0981302604c0981302604c0981302604
  | 52 => 0xc0981302604c0981302604c0981302604c0981302604c0981302604c0981302604c0981302604c0981302604
  | 53 => 0xc0981302604c0981302604c0981302604c0981302604c0981302604c0981302604c0981302604c0981302604
  | 54 => 0xc0981302604c0981302604c0981302604c0981302604c0981302604c0981302604c0981302604c0981302604
  | 55 => 0xc0981302604c0981302604c0981302604c0981302604c0981302604c0981302604c0981302604c0981302604
  | 56 => 0xc0981302604c0981302604c0981302604c0981302604c0981302604c0981302604c0981302604c0981302604
  | 57 => 0xc0981302604c0981302604c0981302604c0981302604c0981302604c0981302604c0981302604c0981302604
  | 58 => 0xc0981302604c0981302604c0981302604c0981302604c0981302604c0981302604c0981302604c0981302604
  | 59 => 0xc0981302604c0981302604c0981302604c0981302604c0981302604c0981302604c0981302604c0981302604
  | 60 => 0xc0981302604c0981302604c0981302604c0981302604c0981302604c0981302604c0981302604c0981302604
  | 61 => 0xc0981302604c0981302604c0981302604c0981302604c0981302604c0981302604c0981302604c0981302604
  | 62 => 0xc0981302604c0981302604c0981302604c0981302604c0981302604c0981302604c0981302604c0981302604
  | 63 => 0xc0981302604c0981302604c0981302604c0981302604c0981302604c0981302604c0981302604c0981302604
  | _ => 0

/-- A left inverse of `value` on the checked 1540-term prefix. -/
def lookup (x : ℕ) : ℕ :=
  let b := x % 512
  let d := (offsetWord (b / 32) >>> (11*(b%32))) % 2048
  let j := (x / 512 + d) % 2048
  (slotWord (j / 32) >>> (11*(j%32))) % 2048

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem lookup_value (t : ℕ) (ht : t<1540) : lookup (value t)=t := by
  have hh : ∀ i : Fin 1540, lookup (value i.val)=i.val := by decide +kernel
  exact hh ⟨t,ht⟩

set_option maxRecDepth 20000 in
theorem value_pos (t : ℕ) (ht : t<1540) : 0<value t := by
  have hh : ∀ i : Fin 1540, 0<value i.val := by decide +kernel
  exact hh ⟨t,ht⟩

end OMA.A282999.Seed
end

section
namespace OMA.A282999.Seed

def pval (n : ℕ) : ℕ :=
  ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,
    73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163] : List ℕ)[n]?.getD 0

def first (n : ℕ) : ℕ :=
  ([1,2,5,8,16,21,27,38,54,64,79,102,131,166,209,220,232,244,269,303,
    348,363,378,406,448,503,568,586,604,640,696,766,853,955,1078,1215,1370,1532] : List ℕ)[n]?.getD 0

theorem pval_prime_count (n : ℕ) (hn : n < 38) :
    (pval n).Prime ∧ Nat.count Nat.Prime (pval n) = n := by
  have h : ∀ n : Fin 38,
      (pval n.val).Prime ∧ Nat.count Nat.Prime (pval n.val) = n.val := by decide +kernel
  exact h ⟨n, hn⟩

theorem pval_eq_nth (n : ℕ) (hn : n < 38) :
    Nat.nth Nat.Prime n = pval n := by
  obtain ⟨hp, hc⟩ := pval_prime_count n hn
  simpa only [hc] using Nat.nth_count hp

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem first_divisibility (n : ℕ) (hn : n < 38) :
    pval n ∣ value (first n) ∧ ∀ j < first n, ¬ pval n ∣ value j := by
  have h : ∀ n : Fin 38,
      pval n.val ∣ value (first n.val) ∧
        ∀ j : Fin (first n.val), ¬ pval n.val ∣ value j.val := by decide +kernel
  exact ⟨(h ⟨n, hn⟩).1, fun j hj => (h ⟨n, hn⟩).2 ⟨j, hj⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem value_factors (s : ℕ) (hs : s < 1540) :
    value s ≠ 0 ∧ ∀ q ∈ (value s).primeFactors, q ≤ 163 := by
  have h : ∀ s : Fin 1540,
      value s.val ≠ 0 ∧ ∀ q ∈ (value s.val).primeFactors, q ≤ 163 := by decide +kernel
  exact h ⟨s, hs⟩

end OMA.A282999.Seed
end

section
namespace OMA.A282999.Seed
open OMA.S_oeis_a282999

theorem prime_value (n : ℕ) (hn : n < 38) : runPrime n = pval n :=
  pval_eq_nth n hn

theorem first_seen (n : ℕ) (hn : n < 38) : SeenAt value n (first n) := by
  simpa only [SeenAt, prime_value n hn] using first_divisibility n hn

theorem prime_index_lt {n s : ℕ} (hs : s < 1540)
    (hd : runPrime n ∣ value s) : n < 38 := by
  have hq : runPrime n ≤ 163 := (value_factors s hs).2 (runPrime n)
    (Nat.mem_primeFactors.mpr ⟨runPrime_prime n, hd, (value_factors s hs).1⟩)
  have hp : runPrime 37 = 163 := by
    rw [prime_value 37 (by decide)]
    rfl
  have hi : n ≤ 37 := runPrime_strictMono.le_iff_le.mp (hq.trans_eq hp.symm)
  omega

end OMA.A282999.Seed
end

section
namespace OMA.A282999.Seed
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem prefix_runs : ∀ n : Fin 38,
    ∀ j : Fin (min (value n.val + 1) (1540-first n.val)),
    (j.val < value n.val → pval n.val ∣ value (first n.val+j.val)) ∧
    (j.val = value n.val → ¬ pval n.val ∣ value (first n.val+j.val)) := by
  decide +kernel
end OMA.A282999.Seed
end

section
namespace OMA.A282999.Seed
open OMA.S_oeis_a282999
theorem seed_allowed (t : ℕ) (ht : t < 1540) : PrefixOK value t (value t) :=
  seed_allowed_of first pval lookup value_pos lookup_value
    (fun hs hd => prime_index_lt hs hd) first_seen prime_value prefix_runs t ht
end OMA.A282999.Seed
end

section
namespace OMA.A282999.Seed

structure Span where
  start : ℕ
  len : ℕ
  lo : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  deriving Inhabited

private def span : ℕ → Span
  | 0 => ⟨0,2,1,38,38,38⟩
  | 1 => ⟨2,1,3,38,38,0⟩
  | 2 => ⟨3,1,2,1,38,38⟩
  | 3 => ⟨4,1,4,38,38,1⟩
  | 4 => ⟨5,1,5,38,38,38⟩
  | 5 => ⟨6,2,2,2,38,38⟩
  | 6 => ⟨8,1,7,38,38,2⟩
  | 7 => ⟨9,5,2,3,38,38⟩
  | 8 => ⟨14,1,8,38,38,3⟩
  | 9 => ⟨15,1,9,38,38,38⟩
  | 10 => ⟨16,1,11,38,38,38⟩
  | 11 => ⟨17,3,2,4,38,38⟩
  | 12 => ⟨20,1,12,38,38,4⟩
  | 13 => ⟨21,1,13,38,38,38⟩
  | 14 => ⟨22,4,2,5,38,38⟩
  | 15 => ⟨26,1,16,38,38,5⟩
  | 16 => ⟨27,1,17,38,38,38⟩
  | 17 => ⟨28,9,2,6,38,38⟩
  | 18 => ⟨37,1,18,38,38,6⟩
  | 19 => ⟨38,1,19,38,38,38⟩
  | 20 => ⟨39,14,2,7,38,38⟩
  | 21 => ⟨53,1,20,38,38,7⟩
  | 22 => ⟨54,1,23,38,38,38⟩
  | 23 => ⟨55,6,2,8,38,38⟩
  | 24 => ⟨61,1,24,38,38,8⟩
  | 25 => ⟨62,1,25,38,38,38⟩
  | 26 => ⟨63,1,27,38,38,38⟩
  | 27 => ⟨64,1,29,38,38,38⟩
  | 28 => ⟨65,13,2,9,38,38⟩
  | 29 => ⟨78,1,30,38,38,9⟩
  | 30 => ⟨79,1,31,38,38,38⟩
  | 31 => ⟨80,20,2,10,38,38⟩
  | 32 => ⟨100,1,32,38,38,10⟩
  | 33 => ⟨101,2,36,38,38,38⟩
  | 34 => ⟨103,27,2,11,38,38⟩
  | 35 => ⟨130,1,40,38,38,11⟩
  | 36 => ⟨131,1,41,38,38,38⟩
  | 37 => ⟨132,34,2,12,38,38⟩
  | 38 => ⟨166,1,43,38,38,12⟩
  | 39 => ⟨167,41,2,13,38,38⟩
  | 40 => ⟨208,1,45,38,38,13⟩
  | 41 => ⟨209,1,47,38,38,38⟩
  | 42 => ⟨210,7,2,14,38,38⟩
  | 43 => ⟨217,1,48,38,38,14⟩
  | 44 => ⟨218,2,49,38,38,38⟩
  | 45 => ⟨220,1,53,38,38,38⟩
  | 46 => ⟨221,8,2,15,38,38⟩
  | 47 => ⟨229,1,54,38,38,15⟩
  | 48 => ⟨230,2,55,38,38,38⟩
  | 49 => ⟨232,1,59,38,38,38⟩
  | 50 => ⟨233,10,2,16,38,38⟩
  | 51 => ⟨243,1,60,38,38,16⟩
  | 52 => ⟨244,1,61,38,38,38⟩
  | 53 => ⟨245,21,2,17,38,38⟩
  | 54 => ⟨266,1,63,38,38,17⟩
  | 55 => ⟨267,1,64,38,38,38⟩
  | 56 => ⟨268,2,66,38,38,38⟩
  | 57 => ⟨270,32,2,18,38,38⟩
  | 58 => ⟨302,1,70,38,38,18⟩
  | 59 => ⟨303,1,71,38,38,38⟩
  | 60 => ⟨304,43,2,19,38,38⟩
  | 61 => ⟨347,1,72,38,38,19⟩
  | 62 => ⟨348,1,73,38,38,38⟩
  | 63 => ⟨349,11,2,20,38,38⟩
  | 64 => ⟨360,1,75,38,38,20⟩
  | 65 => ⟨361,3,77,38,38,38⟩
  | 66 => ⟨364,12,2,21,38,38⟩
  | 67 => ⟨376,1,80,38,38,21⟩
  | 68 => ⟨377,1,81,38,38,38⟩
  | 69 => ⟨378,1,83,38,38,38⟩
  | 70 => ⟨379,25,2,22,38,38⟩
  | 71 => ⟨404,1,84,38,38,22⟩
  | 72 => ⟨405,2,88,38,38,38⟩
  | 73 => ⟨407,38,2,23,38,38⟩
  | 74 => ⟨445,1,90,38,38,23⟩
  | 75 => ⟨446,1,91,38,38,38⟩
  | 76 => ⟨447,2,96,38,38,38⟩
  | 77 => ⟨449,51,2,24,38,38⟩
  | 78 => ⟨500,1,98,38,38,24⟩
  | 79 => ⟨501,3,99,38,38,38⟩
  | 80 => ⟨504,64,2,25,38,38⟩
  | 81 => ⟨568,1,103,38,38,25⟩
  | 82 => ⟨569,15,2,26,38,38⟩
  | 83 => ⟨584,1,104,38,38,26⟩
  | 84 => ⟨585,1,105,38,38,38⟩
  | 85 => ⟨586,1,107,38,38,38⟩
  | 86 => ⟨587,16,2,27,38,38⟩
  | 87 => ⟨603,1,108,38,38,27⟩
  | 88 => ⟨604,1,109,38,38,38⟩
  | 89 => ⟨605,33,2,28,38,38⟩
  | 90 => ⟨638,1,110,38,38,28⟩
  | 91 => ⟨639,2,112,38,38,38⟩
  | 92 => ⟨641,50,2,29,38,38⟩
  | 93 => ⟨691,1,117,38,38,29⟩
  | 94 => ⟨692,2,120,38,38,38⟩
  | 95 => ⟨694,3,125,38,38,38⟩
  | 96 => ⟨697,67,2,30,38,38⟩
  | 97 => ⟨764,1,128,38,38,30⟩
  | 98 => ⟨765,2,130,38,38,38⟩
  | 99 => ⟨767,84,2,31,38,38⟩
  | 100 => ⟨851,1,132,38,38,31⟩
  | 101 => ⟨852,1,135,38,38,38⟩
  | 102 => ⟨853,1,137,38,38,38⟩
  | 103 => ⟨854,101,2,32,38,38⟩
  | 104 => ⟨955,1,139,38,38,32⟩
  | 105 => ⟨956,118,2,33,38,38⟩
  | 106 => ⟨1074,1,140,38,38,33⟩
  | 107 => ⟨1075,2,143,38,38,38⟩
  | 108 => ⟨1077,1,147,38,38,38⟩
  | 109 => ⟨1078,1,149,38,38,38⟩
  | 110 => ⟨1079,135,2,34,38,38⟩
  | 111 => ⟨1214,1,150,38,38,34⟩
  | 112 => ⟨1215,1,151,38,38,38⟩
  | 113 => ⟨1216,152,2,35,38,38⟩
  | 114 => ⟨1368,1,154,38,38,35⟩
  | 115 => ⟨1369,2,156,38,38,38⟩
  | 116 => ⟨1371,162,2,36,38,38⟩
  | 117 => ⟨1533,7,2,36,37,38⟩
  | _ => default

private def idWord : ℕ → ℕ
  | 0 => 0x2244891203c70e1c3868c162c58a12203870e1c3860a142030404000
  | 1 => 0x3464c172e5cb972e58a942850a142850a142850a14284c9112244891
  | 2 => 0x3e7cf9f3e7cf9f3e7cf9f3e7cf9f3c74e1c3870e1c3870e1c3870e1b
  | 3 => 0x44891224489122448912244891224489122448912244850a03e7cf9f
  | 4 => 0x4a952a54a952a54a952a54a952a54a952a54a952a54a952a5488d122
  | 5 => 0x4e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e992a54a952a5
  | 6 => 0x5cb972d58b15aa54a952a54a94a84e9d3a74e9d3a74e9d3a74e9d3a7
  | 7 => 0x6ad5ab56ad5ab56ad5ab466c993264c993264c993160c17ae5cb972e
  | 8 => 0x72e5cb972e5cb972e5cb972e5cb972e5c386ed9ab56ad5ab56ad5ab5
  | 9 => 0x78f1e3c78f1e3c78f1e3c78f1e3c76e9cb972e5cb972e5cb972e5cb9
  | 10 => 0x7efdfbe7af1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c
  | 11 => 0x8d1a3468d16243850a142850a142850a14283060c07efdfbf7efdfbf
  | 12 => 0x93264c993264c993224478d1a3468d1a3468d1a3468d1a3468d1a346
  | 13 => 0x992e54993264c993264c993264c993264c993264c993264c993264c9
  | 14 => 0x9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b366cc
  | 15 => 0xa142850a1428509f3e7ce9b366cd9b366cd9b366cd9b366cd9b366cd
  | 16 => 0xa142850a142850a142850a142850a142850a142850a142850a142850
  | 17 => 0xa54a952a54a951a142850a142850a142850a142850a142850a142850
  | 18 => 0xb366cd8af5ab56ad5ab56ad5ab56ad5ab56ad56a53a54a952a54a952
  | 19 => 0xb76acd9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9
  | 20 => 0xb972e5cb972e5cb972e5cb972e5cb972e5cb972e5cb972e5cb972e5b
  | 21 => 0xc183060c18305fbf7ef5ebb72e5cb972e5cb972e5cb972e5cb972e5c
  | 22 => 0xc183060c183060c183060c183060c183060c183060c183060c183060
  | 23 => 0xc78b161c183060c183060c183060c183060c183060c183060c183060
  | 24 => 0xc78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3
  | 25 => 0xc78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3
  | 26 => 0xcf9f3e7cf9f3e7cf9f365c98f1e3c78f1e3c78f1e3c78f1e3c78f1e3
  | 27 => 0xcf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7
  | 28 => 0xcf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7
  | 29 => 0xd3a74e9d19f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7
  | 30 => 0xd3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9
  | 31 => 0xd3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9
  | 32 => 0xd3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9
  | 33 => 0xddbb76eddbb76eddb766bd7ab4e9d3a74e9d3a74e9d3a74e9d3a74e9
  | 34 => 0xddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76e
  | 35 => 0xddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76e
  | 36 => 0xddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76e
  | 37 => 0xe1bf76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76e
  | 38 => 0xe3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1
  | 39 => 0xe3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1
  | 40 => 0xe3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1
  | 41 => 0xe3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1
  | 42 => 0xe9d3a74e9cf9f2e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1
  | 43 => 0xe9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74
  | 44 => 0xe9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74
  | 45 => 0xe9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74
  | 46 => 0xe9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74
  | 47 => 0xebd7af4e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74
  | 48 => 0xebd7af5
  | _ => 0

private def sid (t : ℕ) := (idWord (t/32) >>> (7*(t%32))) % 128

def activePrime (n : ℕ) := if n<38 then pval n else 1

def Span.base (z : Span) := activePrime z.a * activePrime z.b

def Span.used (_z : Span) (t n : ℕ) : Prop :=
  n<38 → n<t ∧ first n<t ∧ t<first n+value n

def Span.OK (z : Span) : Prop :=
  0<z.base ∧ Nat.Coprime (activePrime z.a) (activePrime z.b) ∧
  (∀ j : Fin z.len,
    value (z.start+j.val)=z.base*(z.lo+j.val) ∧
    z.used (z.start+j.val) z.a ∧ z.used (z.start+j.val) z.b ∧
    (z.c<38 → z.c<z.start+j.val ∧ first z.c<z.start+j.val ∧
      z.start+j.val=first z.c+value z.c)) ∧
  ∀ q : Fin z.lo, 0<q.val →
    (lookup (z.base*q.val)<z.start ∧ value (lookup (z.base*q.val))=z.base*q.val) ∨
    z.c<38 ∧ pval z.c ∣ z.base*q.val

instance (z : Span) : Decidable z.OK := by unfold Span.OK Span.used; infer_instance

set_option maxRecDepth 20000 in
private def verified0 : PLift (span 0).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified1 : PLift (span 1).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified2 : PLift (span 2).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified3 : PLift (span 3).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified4 : PLift (span 4).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified5 : PLift (span 5).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified6 : PLift (span 6).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified7 : PLift (span 7).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified8 : PLift (span 8).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified9 : PLift (span 9).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified10 : PLift (span 10).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified11 : PLift (span 11).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified12 : PLift (span 12).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified13 : PLift (span 13).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified14 : PLift (span 14).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified15 : PLift (span 15).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified16 : PLift (span 16).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified17 : PLift (span 17).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified18 : PLift (span 18).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified19 : PLift (span 19).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified20 : PLift (span 20).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified21 : PLift (span 21).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified22 : PLift (span 22).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified23 : PLift (span 23).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified24 : PLift (span 24).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified25 : PLift (span 25).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified26 : PLift (span 26).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified27 : PLift (span 27).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified28 : PLift (span 28).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified29 : PLift (span 29).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified30 : PLift (span 30).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified31 : PLift (span 31).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified32 : PLift (span 32).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified33 : PLift (span 33).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified34 : PLift (span 34).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified35 : PLift (span 35).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified36 : PLift (span 36).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified37 : PLift (span 37).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified38 : PLift (span 38).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified39 : PLift (span 39).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified40 : PLift (span 40).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified41 : PLift (span 41).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified42 : PLift (span 42).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified43 : PLift (span 43).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified44 : PLift (span 44).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified45 : PLift (span 45).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified46 : PLift (span 46).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified47 : PLift (span 47).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified48 : PLift (span 48).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified49 : PLift (span 49).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified50 : PLift (span 50).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified51 : PLift (span 51).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified52 : PLift (span 52).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified53 : PLift (span 53).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified54 : PLift (span 54).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified55 : PLift (span 55).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified56 : PLift (span 56).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified57 : PLift (span 57).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified58 : PLift (span 58).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified59 : PLift (span 59).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified60 : PLift (span 60).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified61 : PLift (span 61).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified62 : PLift (span 62).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified63 : PLift (span 63).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified64 : PLift (span 64).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified65 : PLift (span 65).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified66 : PLift (span 66).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified67 : PLift (span 67).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified68 : PLift (span 68).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified69 : PLift (span 69).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified70 : PLift (span 70).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified71 : PLift (span 71).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified72 : PLift (span 72).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified73 : PLift (span 73).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified74 : PLift (span 74).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified75 : PLift (span 75).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified76 : PLift (span 76).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified77 : PLift (span 77).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified78 : PLift (span 78).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified79 : PLift (span 79).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified80 : PLift (span 80).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified81 : PLift (span 81).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified82 : PLift (span 82).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified83 : PLift (span 83).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified84 : PLift (span 84).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified85 : PLift (span 85).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified86 : PLift (span 86).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified87 : PLift (span 87).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified88 : PLift (span 88).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified89 : PLift (span 89).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified90 : PLift (span 90).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified91 : PLift (span 91).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified92 : PLift (span 92).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified93 : PLift (span 93).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified94 : PLift (span 94).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified95 : PLift (span 95).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified96 : PLift (span 96).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified97 : PLift (span 97).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified98 : PLift (span 98).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified99 : PLift (span 99).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified100 : PLift (span 100).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified101 : PLift (span 101).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified102 : PLift (span 102).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified103 : PLift (span 103).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified104 : PLift (span 104).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified105 : PLift (span 105).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified106 : PLift (span 106).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified107 : PLift (span 107).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified108 : PLift (span 108).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified109 : PLift (span 109).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified110 : PLift (span 110).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified111 : PLift (span 111).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified112 : PLift (span 112).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified113 : PLift (span 113).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified114 : PLift (span 114).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified115 : PLift (span 115).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified116 : PLift (span 116).OK := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
private def verified117 : PLift (span 117).OK := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem all_spans (i : ℕ) (hi : i<118) : (span i).OK := by
  interval_cases i
  · exact verified0.down
  · exact verified1.down
  · exact verified2.down
  · exact verified3.down
  · exact verified4.down
  · exact verified5.down
  · exact verified6.down
  · exact verified7.down
  · exact verified8.down
  · exact verified9.down
  · exact verified10.down
  · exact verified11.down
  · exact verified12.down
  · exact verified13.down
  · exact verified14.down
  · exact verified15.down
  · exact verified16.down
  · exact verified17.down
  · exact verified18.down
  · exact verified19.down
  · exact verified20.down
  · exact verified21.down
  · exact verified22.down
  · exact verified23.down
  · exact verified24.down
  · exact verified25.down
  · exact verified26.down
  · exact verified27.down
  · exact verified28.down
  · exact verified29.down
  · exact verified30.down
  · exact verified31.down
  · exact verified32.down
  · exact verified33.down
  · exact verified34.down
  · exact verified35.down
  · exact verified36.down
  · exact verified37.down
  · exact verified38.down
  · exact verified39.down
  · exact verified40.down
  · exact verified41.down
  · exact verified42.down
  · exact verified43.down
  · exact verified44.down
  · exact verified45.down
  · exact verified46.down
  · exact verified47.down
  · exact verified48.down
  · exact verified49.down
  · exact verified50.down
  · exact verified51.down
  · exact verified52.down
  · exact verified53.down
  · exact verified54.down
  · exact verified55.down
  · exact verified56.down
  · exact verified57.down
  · exact verified58.down
  · exact verified59.down
  · exact verified60.down
  · exact verified61.down
  · exact verified62.down
  · exact verified63.down
  · exact verified64.down
  · exact verified65.down
  · exact verified66.down
  · exact verified67.down
  · exact verified68.down
  · exact verified69.down
  · exact verified70.down
  · exact verified71.down
  · exact verified72.down
  · exact verified73.down
  · exact verified74.down
  · exact verified75.down
  · exact verified76.down
  · exact verified77.down
  · exact verified78.down
  · exact verified79.down
  · exact verified80.down
  · exact verified81.down
  · exact verified82.down
  · exact verified83.down
  · exact verified84.down
  · exact verified85.down
  · exact verified86.down
  · exact verified87.down
  · exact verified88.down
  · exact verified89.down
  · exact verified90.down
  · exact verified91.down
  · exact verified92.down
  · exact verified93.down
  · exact verified94.down
  · exact verified95.down
  · exact verified96.down
  · exact verified97.down
  · exact verified98.down
  · exact verified99.down
  · exact verified100.down
  · exact verified101.down
  · exact verified102.down
  · exact verified103.down
  · exact verified104.down
  · exact verified105.down
  · exact verified106.down
  · exact verified107.down
  · exact verified108.down
  · exact verified109.down
  · exact verified110.down
  · exact verified111.down
  · exact verified112.down
  · exact verified113.down
  · exact verified114.down
  · exact verified115.down
  · exact verified116.down
  · exact verified117.down

set_option maxRecDepth 20000 in
theorem cover_span (t : ℕ) (ht : t<1540) :
    ∃ z : Span, z.OK ∧ z.start≤t ∧ t<z.start+z.len := by
  have h : ∀ j : Fin 1540, sid j.val<118 ∧ (span (sid j.val)).start≤j.val ∧
      j.val<(span (sid j.val)).start+(span (sid j.val)).len := by decide +kernel
  obtain ⟨hi,lo,up⟩ := h ⟨t,ht⟩
  exact ⟨span (sid t),all_spans _ hi,lo,up⟩

end OMA.A282999.Seed
end

section
namespace OMA.A282999.Seed
open OMA.S_oeis_a282999

theorem seed_minimal (t : ℕ) (ht : t<1540) (x : ℕ) (hx : PrefixOK value t x) : value t ≤ x := by
  obtain ⟨z,⟨hb,hcop,hw,hprev⟩,hst,hend⟩ := cover_span t ht
  let j : Fin z.len := ⟨t-z.start,by omega⟩
  have htj : z.start+j.val=t := by dsimp [j]; omega
  have htinfo := hw j
  rw [htj] at htinfo
  obtain ⟨hval,ha,hb',hc⟩ := htinfo
  have factor (n : ℕ) (hu : z.used t n) : activePrime n ∣ x := by
    by_cases hn : n<38
    · obtain ⟨hnt,hstart,hstop⟩ := hu hn
      have hh := (hx.2.2 n hnt (first n) hstart (first_seen n hn)).1 hstop
      simpa [activePrime,hn,prime_value n hn] using hh
    · simp [activePrime,hn]
  have div : z.base ∣ x := hcop.mul_dvd_of_dvd_of_dvd (factor z.a ha) (factor z.b hb')
  obtain ⟨q,hq⟩ := div
  by_contra! hlt
  have qlt : q<z.lo+j.val := (Nat.mul_lt_mul_left hb).mp (by simpa only [hq,hval] using hlt)
  have qpos : 0<q := Nat.pos_of_ne_zero (fun eq => by have hx0 := hx.1; simp [eq] at hq; omega)
  by_cases hbefore : q<z.lo
  · rcases hprev ⟨q,hbefore⟩ qpos with ⟨last,eq⟩ | ⟨hs,hd⟩
    · exact hx.2.1 (lookup (z.base*q)) (lt_of_lt_of_le last hst) (eq.trans hq.symm)
    · obtain ⟨hct,hstc,he⟩ := hc hs
      have hh := (hx.2.2 _ hct _ hstc (first_seen _ hs)).2 he
      exact hh (by simpa only [prime_value _ hs,hq] using hd)
  · let k : Fin z.len := ⟨q-z.lo, by have := j.isLt; omega⟩
    have hklt : z.start+k.val<t := by dsimp [k]; omega
    have he : z.lo+k.val=q := by dsimp [k]; omega
    apply hx.2.1 (z.start+k.val) hklt
    rw [(hw k).1,he,hq]

end OMA.A282999.Seed
end

section
namespace OMA.S_oeis_a282999
open OMA.A282999.Seed

theorem exact_seed (a : ℕ → ℕ)
    (ha : ∀ t, PrefixOK a t (a t))
    (hmin : ∀ t x, PrefixOK a t x → a t ≤ x) :
    ∀ t < 1540, a t = value t := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro ht
    have hist : ∀ i<t, a i=value i := fun i hi => ih i hi (hi.trans ht)
    exact Nat.le_antisymm (hmin t _ ((prefix_congr hist).mpr (seed_allowed _ ht)))
      (seed_minimal t ht _ ((prefix_congr hist).mp (ha t)))

theorem greedy_seed (t : ℕ) (ht : t<1540) : greedy t = value t :=
  exact_seed greedy (fun t => (greedy_properties t).1) (fun t => (greedy_properties t).2) t ht

theorem greedy_seed_bound (t : ℕ) (ht : t<1532) : greedy t ≤ 25434 := by
  rw [greedy_seed _ (by omega)]
  exact prefix_value_le _ ht

theorem greedy_seed_tail (j : ℕ) (hj : j<8) : greedy (1532+j)=(j+1)*25591 := by
  rw [greedy_seed _ (by omega)]
  exact tail_value _ hj

theorem greedy_seed_sum : (∑ t ∈ Finset.range 1540, greedy t) = 9587267 := by
  rw [← sum_value]
  exact Finset.sum_congr rfl (fun i hi => greedy_seed _ (Finset.mem_range.mp hi))

end OMA.S_oeis_a282999
end

section
namespace OMA.S_oeis_a282999
open A282999.Waiting

/-- The four long prescribed runs at zero-based indices 1536--1539 overlap on a long
interval, regardless of when the unobserved primes made their first appearances. -/
theorem four_from_prefix {a s : ℕ → ℕ} (hs : StrictMono s)
    (hm : ∀ j < 1532, a j ≤ 25434)
    (hlarge : ∀ j, 1536 ≤ j → j < 1540 → 127955 ≤ a j)
    (hwait : ∀ L U, U ≤ s 1539 →
      U - L ≤ ((starts s 1539 L U).card +
        (ends (fun j => s j + a j) 1539 L U).card + 1) * 13000) :
    ∀ i, 1536 ≤ i → i < 1540 → ∀ h ≤ 22,
      s i ≤ s 1539 + h ∧ s 1539 + h < s i+a i := by
  let L := s 1536 + 25435
  let U := min (s 1539) (s 1536+127000)
  have hu : U ≤ s 1539 := min_le_left _ _
  have hu' : U ≤ s 1536+127000 := min_le_right _ _
  have starts_sub : starts s 1539 L U ⊆ Finset.Ico 1537 1539 := by
    intro j hj
    obtain ⟨hj,hL,_⟩ := Finset.mem_filter.mp hj
    simp only [Finset.mem_range] at hj
    apply Finset.mem_Ico.mpr
    refine ⟨?_,hj⟩
    by_contra! hh
    have hjs := hs.monotone (by omega : j ≤ 1536)
    dsimp [L] at hL
    omega
  have ends_sub : ends (fun j => s j+a j) 1539 L U ⊆ Finset.Ico 1532 1536 := by
    intro j hj
    obtain ⟨hj,hL,hU⟩ := Finset.mem_filter.mp hj
    simp only [Finset.mem_range] at hj
    simp only at hL hU
    apply Finset.mem_Ico.mpr
    constructor
    · by_contra! hh
      have hjs := hs.monotone (by omega : j ≤ 1536)
      have hsmall := hm j hh
      dsimp [L] at hL
      omega
    · by_contra! hh
      have hjs := hs.monotone hh
      have hl := hlarge j hh (by omega)
      omega
  have sc : (starts s 1539 L U).card ≤ 2 := by
    simpa using Finset.card_le_card starts_sub
  have ec : (ends (fun j => s j+a j) 1539 L U).card ≤ 4 := by
    simpa using Finset.card_le_card ends_sub
  have hdiff := hwait L U hu
  have d0 : U-L ≤ 91000 := by omega
  have sub : U ≤ s 1536+116435 := by dsimp [L] at d0; omega
  have hup : s 1539 ≤ s 1536+116435 := by dsimp [U] at sub; omega
  intro i hi hi' h hh
  have h1 := hs.monotone (by omega : i ≤ 1539)
  have h2 := hs.monotone hi
  have hl := hlarge i hi hi'
  omega

/-- A finite, explicit start bound suffices for the move from the four-run seed to a
20-run block. Every subsequent growth step is uniform. -/
theorem big_from_four {a s : ℕ → ℕ} (hs : StrictMono s) (ha : ∀ n, 0 < a n)
    (hrun : ∀ i, FirstRun a i (s i))
    (hglobal : ∀ i, s i ≤ (2*i+1)*Nat.nth Nat.Prime i)
    (h0 : s 1539 < 10000000) (hp : 12800 ≤ Nat.nth Nat.Prime 1536)
    (h4 : ∀ i, 1536 ≤ i → i < 1540 → ∀ h ≤ 22,
      s i ≤ s 1539+h ∧ s 1539+h < s i+a i) :
    ∃ b, 1000 ≤ b ∧ 21 ≤ b ∧ ∀ h ≤ 20, s (b+20)+23 ≤ a (b+h) := by
  let b := s 1539
  have hb : 1539 ≤ b := hs.id_le _
  have hbl : b+20 ≤ 10000100 := by dsimp [b]; omega
  have hi := hglobal (b+20)
  have hpa := OMA.A282999.nth_prime_le_linear (i := b+20) (by omega) hbl
  have hx : s (b+20)+23 ≤ 12800^4 := by
    have hbound := hi.trans (Nat.mul_le_mul_left _ hpa)
    have hj : b+20 ≤ 10000020 := by dsimp [b]; omega
    have huge := Nat.mul_le_mul (show 2*(b+20)+1 ≤ 2*10000020+1 by omega)
      (show 64*(b+20+1) ≤ 64*(10000020+1) by omega)
    omega
  refine ⟨b,by omega,by omega,?_⟩
  intro h hh
  apply hx.trans
  let f := fun i : ℕ => Nat.nth Nat.Prime (1536+i)
  have h4div (j : ℕ) (hj : j < 4) : f j ∣ a (b+h) := by
    have ⟨lo,hi'⟩ := h4 (1536+j) (by omega) (by omega) h (by omega)
    change s (1536+j) ≤ b+h at lo
    change b+h < _ at hi'
    simpa only [Nat.add_sub_of_le lo] using (hrun (1536+j)).2.1 (b+h-s (1536+j)) (by omega)
  have hinj : Function.Injective f := by
    intro i j he
    have h' := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective he
    omega
  have heq : (∏ p ∈ (Finset.range 4).image f, p) = ∏ j ∈ Finset.range 4, f j :=
    Finset.prod_image (f := id) (g := f) (fun _ _ _ _ he => hinj he)
  have hd : (∏ j ∈ Finset.range 4, f j) ∣ a (b+h) := by
    rw [← heq]
    apply Finset.prod_primes_dvd
    · intro p hp'
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hp'
      exact (Nat.prime_nth_prime _).prime
    · intro p hp'
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hp'
      exact h4div j (Finset.mem_range.mp hj)
  apply le_trans _ (Nat.le_of_dvd (ha _) hd)
  have prodLe := Finset.prod_le_prod' (s := Finset.range 4) (f := fun _ => 12800) (g := f)
    (fun j _ => hp.trans ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone
      (show 1536 ≤ 1536+j by omega)))
  simpa using prodLe

end OMA.S_oeis_a282999
end

section
namespace OMA.S_oeis_a282999
open Finset

def Missing (a : ℕ → ℕ) (t n : ℕ) : Prop := ∀ i<t, ¬runPrime n ∣ a i
noncomputable def FreshIx (a : ℕ → ℕ) (t : ℕ) := sInf {n : ℕ | Missing a t n}

private theorem missing_exists (a : ℕ → ℕ) (t : ℕ) (ha : ∀i<t, 0<a i) :
    ∃ n, Missing a t n := by
  let L := (range t).sup a
  refine ⟨L+1,?_⟩
  intro i hi hd
  have h := Nat.le_of_dvd (ha i hi) hd
  have h' := Finset.le_sup (f := a) (mem_range.mpr hi)
  have h'' := runPrime_strictMono.id_le (L+1)
  change L+1 ≤ runPrime (L+1) at h''
  change a i ≤ L at h'
  omega

theorem fresh_missing (a : ℕ → ℕ) (t : ℕ) (ha : ∀i<t, 0<a i) : Missing a t (FreshIx a t) :=
  Nat.sInf_mem (missing_exists a t ha)

theorem fresh_le {a : ℕ → ℕ} {t n : ℕ} (h : Missing a t n) : FreshIx a t ≤ n :=
  Nat.sInf_le h

theorem greedy_pos (t : ℕ) : 0<greedy t := (greedy_properties t).1.1

theorem greedy_le_mandatory (t : ℕ) : greedy t ≤ Mandatory greedy t * runPrime (FreshIx greedy t) :=
  (greedy_properties t).2 _ (multiple_ok (runPrime_prime _) (fresh_missing greedy t (fun i _ => greedy_pos i)))

theorem seen_eq_fresh {n t : ℕ} (h : SeenAt greedy n t) : n = FreshIx greedy t := by
  have hlo : FreshIx greedy t ≤ n := fresh_le h.2
  have hd : ¬ runPrime n ∣ Mandatory greedy t := by
    intro hd
    obtain ⟨_,s,hs,hsn,_⟩ := mem_active.mp (dvd_mandatory.mp hd)
    exact h.2 s hs hsn.1
  obtain ⟨k,hk⟩ := mandatory_dvd (greedy_properties t).1
  have hdiv := h.1
  rw [hk] at hdiv
  have hdk := ((runPrime_prime n).dvd_mul.mp hdiv).resolve_left hd
  have hkpos : 0 < k := by
    have := greedy_pos t
    by_contra! he
    simp [show k=0 by omega] at hk
    omega
  have hsmall := greedy_le_mandatory t
  rw [hk] at hsmall
  have hu := Nat.le_of_mul_le_mul_left hsmall (mandatory_pos _ _)
  apply le_antisymm _ hlo
  exact runPrime_strictMono.le_iff_le.mp ((Nat.le_of_dvd hkpos hdk).trans hu)

theorem greedy_zero : greedy 0 = 1 := by
  have hu := (greedy_properties 0).2 1 (by simp [PrefixOK])
  exact le_antisymm hu (greedy_pos 0)

theorem fresh_succ_le (t : ℕ) : FreshIx greedy (t+1) ≤ FreshIx greedy t + 1 := by
  have hmissing := fresh_missing greedy t (fun i _ => greedy_pos i)
  by_cases hd : runPrime (FreshIx greedy t) ∣ greedy t
  · apply fresh_le
    intro i hi hdiv
    have hne : ∀ j<t, ¬runPrime (FreshIx greedy t+1) ∣ greedy j := by
      intro j hj h
      have he : ∃ r, runPrime (FreshIx greedy t+1) ∣ greedy r := ⟨j,h⟩
      let s := Nat.find he
      have hs : s ≤ j := Nat.find_min' _ h
      have hseen : SeenAt greedy (FreshIx greedy t+1) s := ⟨Nat.find_spec he, fun r hr => Nat.find_min he hr⟩
      have heq := seen_eq_fresh hseen
      have hle : FreshIx greedy s ≤ FreshIx greedy t := fresh_le (fun r hr => hmissing r (by omega))
      omega
    have hi' : i=t := by
      by_contra h
      exact hne i (by omega) hdiv
    subst i
    have heq := seen_eq_fresh (show SeenAt greedy (FreshIx greedy t+1) t from ⟨hdiv,hne⟩)
    omega
  · apply le_trans _ (Nat.le_succ _)
    apply fresh_le
    intro i hi hi'
    by_cases he : i=t
    · subst i; exact hd hi'
    · exact hmissing i (by omega) hi'

theorem fresh_lt_time (t : ℕ) (ht : 0<t) : FreshIx greedy t<t := by
  induction t with
  | zero => omega
  | succ t ih =>
    cases t with
    | zero =>
      have h : FreshIx greedy 1 ≤ 0 := fresh_le (fun i hi => by
        have hi' : i=0 := by omega
        subst i
        rw [greedy_zero]
        exact (runPrime_prime 0).not_dvd_one)
      exact Nat.lt_succ_of_le h
    | succ t =>
      have ht' := ih (by omega)
      have hs := fresh_succ_le (t+1)
      omega

theorem exists_seen (n : ℕ) : ∃ t, SeenAt greedy n t := by
  classical
  by_contra! hnone
  have hmissing : ∀t, Missing greedy t n := by
    intro t i _ hd
    have he : ∃ r, runPrime n ∣ greedy r := ⟨i,hd⟩
    let s := Nat.find he
    exact hnone s ⟨Nat.find_spec he,fun r hr => Nat.find_min he hr⟩
  let C := (∏ j ∈ range (n+1), runPrime j) * runPrime n
  have hbound (t : ℕ) : greedy t ≤ C := by
    apply (greedy_le_mandatory t).trans
    apply Nat.mul_le_mul _ (runPrime_strictMono.monotone (fresh_le (hmissing t)))
    apply Finset.prod_le_prod_of_subset_of_one_le'
    · intro i hi
      obtain ⟨_,s,_,hseen,_⟩ := mem_active.mp hi
      have hs := seen_eq_fresh hseen
      have hn := fresh_le (hmissing s)
      exact mem_range.mpr (by omega)
    · intro i _ _
      exact (runPrime_prime i).one_le
  have h := Set.infinite_range_of_injective greedy_injective
  exact h ((Set.finite_Iic C).subset (by rintro _ ⟨i,rfl⟩;exact hbound i))

end OMA.S_oeis_a282999
end

section
namespace OMA.S_oeis_a282999

noncomputable def GreedyStart (n : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_seen n)

theorem greedy_seen (n : ℕ) : SeenAt greedy n (GreedyStart n) := by
  classical
  exact Nat.find_spec (exists_seen n)

theorem GreedyStart_strictMono : StrictMono GreedyStart := by
  intro i j hij
  by_contra! hji
  have hm : Missing greedy (GreedyStart j) i := fun k hk => (greedy_seen i).2 k (hk.trans_le hji)
  have he := seen_eq_fresh (greedy_seen j)
  have hl := fresh_le hm
  omega

theorem index_lt_start (n : ℕ) : n < GreedyStart n := by
  have hpos : 0 < GreedyStart n := by
    by_contra! hz
    have hn := (greedy_seen n).1
    rw [show GreedyStart n=0 by omega, greedy_zero] at hn
    exact (runPrime_prime n).not_dvd_one hn
  have h := fresh_lt_time (GreedyStart n) hpos
  rwa [← seen_eq_fresh (greedy_seen n)] at h

theorem greedy_firstRun (n : ℕ) : FirstRun greedy n (GreedyStart n) := by
  let s := GreedyStart n
  have hs : SeenAt greedy n s := greedy_seen n
  have hi : n < s := index_lt_start n
  refine ⟨hs.2,?_,?_⟩
  · intro j hj
    cases j with
    | zero => simpa using hs.1
    | succ j =>
      exact ((greedy_properties (s+(j+1))).1.2.2 n (by omega) s (by omega) hs).1 (by omega)
  · have hp := greedy_pos n
    exact ((greedy_properties (s+greedy n)).1.2.2 n (by omega) s (by omega) hs).2 rfl

theorem greedy_valid : Valid greedy :=
  ⟨greedy_injective, greedy_pos, fun n => ⟨GreedyStart n,greedy_firstRun n⟩⟩

theorem greedy_lex_minimal (b : ℕ → ℕ) (hb : Valid b) : greedy=b ∨ LexLess greedy b :=
  greedy_lex (fun t => (greedy_properties t).2) hb

theorem greedy_start_value (n : ℕ) : greedy (GreedyStart n) =
    Mandatory greedy (GreedyStart n) * runPrime n := by
  let t := GreedyStart n
  have h := greedy_seen n
  have hM : ¬ runPrime n ∣ Mandatory greedy t := by
    intro hd
    obtain ⟨_,s,hs,hseen,_⟩ := mem_active.mp (dvd_mandatory.mp hd)
    exact h.2 s hs hseen.1
  obtain ⟨k,hk⟩ := mandatory_dvd (greedy_properties t).1
  have hdiv : runPrime n ∣ greedy t := h.1
  rw [hk] at hdiv
  have hp := ((runPrime_prime n).dvd_mul.mp hdiv).resolve_left hM
  have hkpos : 0 < k := by
    by_contra! he
    have hz : greedy t=0 := by simpa [show k=0 by omega] using hk
    have := greedy_pos t
    omega
  have hu := greedy_le_mandatory t
  rw [← seen_eq_fresh h] at hu
  exact le_antisymm hu (hk ▸ Nat.mul_le_mul_left _ (Nat.le_of_dvd hkpos hp))

end OMA.S_oeis_a282999
end

section
namespace OMA.S_oeis_a282999
open Finset _root_.A282999.Waiting

theorem active_eq_before {a s : ℕ → ℕ} (hs : StrictMono s) (hseen : ∀ n, SeenAt a n (s n))
    {t i : ℕ} (hti : t ≤ s i) :
    Mandatory a t = activeProduct runPrime s (fun j => s j + a j) i t := by
  classical
  unfold Mandatory activeProduct
  congr 1
  ext j
  rw [mem_active, mem_filter, mem_range]
  constructor
  · rintro ⟨_, z, hzt, hz, hlen⟩
    obtain rfl := (hz.unique (hseen j)).symm
    exact ⟨hs.lt_iff_lt.mp (hzt.trans_le hti), hzt, hlen⟩
  · rintro ⟨_,hjt,hlen⟩
    exact ⟨(hs.id_le j).trans_lt hjt, s j, hjt, hseen j, hlen⟩

theorem greedy_active_bounds {s : ℕ → ℕ} (hs : StrictMono s) (hseen : ∀ n, SeenAt greedy n (s n))
    {i t : ℕ} (ht : t ≤ s i) :
    activeProduct runPrime s (fun j => s j+greedy j) i t ∣ greedy t ∧
    greedy t ≤ activeProduct runPrime s (fun j => s j+greedy j) i t * runPrime i := by
  rw [← active_eq_before hs hseen ht]
  refine ⟨mandatory_dvd (greedy_properties t).1, (greedy_properties t).2 _ ?_⟩
  exact multiple_ok (runPrime_prime i) (fun j hj => (hseen i).2 j (hj.trans_le ht))

theorem greedy_local_wait {s : ℕ → ℕ} (hs : StrictMono s) (hseen : ∀ n, SeenAt greedy n (s n))
    (i L U : ℕ) (hu : U ≤ s i + 1) :
    U-L ≤ ((starts s i L U).card+(ends (fun j => s j+greedy j) i L U).card+1)*runPrime i :=
  event_bound greedy runPrime s (fun j => s j+greedy j) i L U (runPrime i) greedy_injective
    (fun t => (greedy_properties t).1.1)
    (fun t ht => (greedy_active_bounds hs hseen (i:=i) (t:=t) (by have := (mem_Ico.mp ht).2; omega)).1)
    (fun t ht => (greedy_active_bounds hs hseen (i:=i) (t:=t) (by have := (mem_Ico.mp ht).2; omega)).2)

theorem greedy_global_wait {s : ℕ → ℕ} (hs : StrictMono s) (hseen : ∀ n, SeenAt greedy n (s n))
    (i : ℕ) : s i ≤ (2*i+1)*runPrime i :=
  global_bound greedy runPrime s (fun j => s j+greedy j) i greedy_injective
    (fun t => (greedy_properties t).1.1)
    (fun t ht => (greedy_active_bounds hs hseen (i:=i) (t:=t) (mem_Ico.mp ht).2.le).1)
    (fun t ht => (greedy_active_bounds hs hseen (i:=i) (t:=t) (mem_Ico.mp ht).2.le).2)

end OMA.S_oeis_a282999
end

section
namespace OMA.S_oeis_a282999
open _root_.A282999.Waiting

theorem start_time_bound (i : ℕ) : GreedyStart i ≤ (2*i+1)*runPrime i :=
  greedy_global_wait GreedyStart_strictMono greedy_seen i

theorem start_time_cubic (i : ℕ) (hi : 1000 ≤ i) : GreedyStart i ≤ 4 * (i+2)^3 := by
  calc
    GreedyStart i ≤ (2*i+1)*runPrime i := start_time_bound i
    _ ≤ (2*i+1)*(i+2)^2 := Nat.mul_le_mul_left _ (OMA.A282999.nth_prime_le_sq hi)
    _ ≤ 4*(i+2)^3 := by nlinarith

theorem start_time_local (i L U : ℕ) (hu : U ≤ GreedyStart i+1) :
    U-L ≤ ((starts GreedyStart i L U).card+
      (ends (fun j => GreedyStart j+greedy j) i L U).card+1)*runPrime i :=
  greedy_local_wait GreedyStart_strictMono greedy_seen i L U hu

end OMA.S_oeis_a282999
end

section
namespace OMA.S_oeis_a282999

theorem conclude_prime_runs (hp : 12800 ≤ Nat.nth Nat.Prime 1536)
    (hq : Nat.nth Nat.Prime 1539 ≤ 13000) : type_of% @main := by
  refine ⟨greedy,greedy_valid,greedy_lex_minimal,?_⟩
  apply all_overlap_cards greedy GreedyStart greedy_pos GreedyStart_strictMono
    (index_lt_start 0) greedy_firstRun
  apply windows_unbounded greedy_pos GreedyStart_strictMono greedy_firstRun start_time_bound
  apply big_from_four GreedyStart_strictMono greedy_pos greedy_firstRun start_time_bound _ hp
  · apply four_from_prefix GreedyStart_strictMono greedy_seed_bound
    · intro j hlow hhi
      have hj := greedy_seed_tail (j-1532) (by omega)
      have heq : 1532+(j-1532) = j := by omega
      rw [heq] at hj
      omega
    · intro L U hU
      exact (start_time_local 1539 L U (by omega)).trans (Nat.mul_le_mul_left _ hq)
  · apply _root_.A282999.Waiting.seed_start_lt greedy runPrime GreedyStart
      (fun j => GreedyStart j + greedy j) greedy_injective greedy_pos (fun _ _ => le_rfl) _ hq greedy_seed_sum.le
    intro t ht
    exact (greedy_active_bounds GreedyStart_strictMono greedy_seen (i:=1539) (t:=t)
      (Finset.mem_Ico.mp ht).2.le).2

end OMA.S_oeis_a282999
end

section
namespace OMA.S_oeis_a282999
namespace PrimeWindowAlt

private def P : ℕ := 31610054640417607788145206291543662493274686990

private theorem primorial_eq : primorial 114 = P := by decide +kernel

private def test (n : ℕ) : Bool :=
  if n ≤ 114 then decide (Nat.Prime n) else n.gcd P == 1

private theorem test_iff {n : ℕ} (hn : n ≤ 13000) : test n = true ↔ n.Prime := by
  unfold test
  split
  · simp
  · rename_i large
    simp only [beq_iff_eq, ← Nat.coprime_iff_gcd_eq_one, ← primorial_eq]
    constructor
    · intro h
      by_contra hc
      have h1 : n ≠ 1 := by omega
      have hprime := Nat.minFac_prime h1
      have hs := Nat.minFac_sq_le_self (show 0<n by omega) hc
      have hsmall : n.minFac ≤ 114 := by
        by_contra! hh
        have hm := Nat.mul_self_le_mul_self (show 115 ≤ n.minFac by omega)
        rw [pow_two] at hs
        omega
      have hd := Nat.dvd_gcd (Nat.minFac_dvd n) (hprime.dvd_primorial_iff.mpr hsmall)
      rw [h.gcd_eq_one] at hd
      exact hprime.not_dvd_one hd
    · intro hp
      exact hp.coprime_iff_not_dvd.mpr (fun hd => large (hp.dvd_primorial_iff.mp hd))

private theorem count_eq (n : ℕ) (hn : n ≤ 13001) :
    Nat.count Nat.Prime n = Nat.count (fun k => test k = true) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.count_succ,Nat.count_succ,ih (by omega)]
    by_cases hp : n.Prime
    · simp [hp, (test_iff (by omega : n≤13000)).mpr hp]
    · simp [hp, mt (test_iff (by omega : n≤13000)).mp hp]

private theorem extend (p : ℕ → Prop) [DecidablePred p] (a b c d : ℕ)
    (h : Nat.count p a = c) (k : Nat.count (fun j => p (a+j)) b = d) :
    Nat.count p (a+b) = c+d := (Nat.count_add p a b).trans (congrArg₂ Nat.add h k)
private def count_chunk_0 :
    PLift (Nat.count (fun k => test (0 + k)) 256 = 54) := ⟨by decide +kernel⟩

private theorem count_up_256 : Nat.count (fun k => test k = true) 256 = 54 := by
  simpa only [Nat.zero_add] using count_chunk_0.down

private def count_chunk_256 :
    PLift (Nat.count (fun k => test (256 + k)) 256 = 43) := ⟨by decide +kernel⟩

private theorem count_up_512 : Nat.count (fun k => test k = true) 512 = 97 := by
  exact extend (fun k => test k = true) 256 256 54 43 count_up_256 count_chunk_256.down

private def count_chunk_512 :
    PLift (Nat.count (fun k => test (512 + k)) 256 = 38) := ⟨by decide +kernel⟩

private theorem count_up_768 : Nat.count (fun k => test k = true) 768 = 135 := by
  exact extend (fun k => test k = true) 512 256 97 38 count_up_512 count_chunk_512.down

private def count_chunk_768 :
    PLift (Nat.count (fun k => test (768 + k)) 256 = 37) := ⟨by decide +kernel⟩

private theorem count_up_1024 : Nat.count (fun k => test k = true) 1024 = 172 := by
  exact extend (fun k => test k = true) 768 256 135 37 count_up_768 count_chunk_768.down

private def count_chunk_1024 :
    PLift (Nat.count (fun k => test (1024 + k)) 256 = 35) := ⟨by decide +kernel⟩

private theorem count_up_1280 : Nat.count (fun k => test k = true) 1280 = 207 := by
  exact extend (fun k => test k = true) 1024 256 172 35 count_up_1024 count_chunk_1024.down

private def count_chunk_1280 :
    PLift (Nat.count (fun k => test (1280 + k)) 256 = 35) := ⟨by decide +kernel⟩

private theorem count_up_1536 : Nat.count (fun k => test k = true) 1536 = 242 := by
  exact extend (fun k => test k = true) 1280 256 207 35 count_up_1280 count_chunk_1280.down

private def count_chunk_1536 :
    PLift (Nat.count (fun k => test (1536 + k)) 256 = 36) := ⟨by decide +kernel⟩

private theorem count_up_1792 : Nat.count (fun k => test k = true) 1792 = 278 := by
  exact extend (fun k => test k = true) 1536 256 242 36 count_up_1536 count_chunk_1536.down

private def count_chunk_1792 :
    PLift (Nat.count (fun k => test (1792 + k)) 256 = 31) := ⟨by decide +kernel⟩

private theorem count_up_2048 : Nat.count (fun k => test k = true) 2048 = 309 := by
  exact extend (fun k => test k = true) 1792 256 278 31 count_up_1792 count_chunk_1792.down

private def count_chunk_2048 :
    PLift (Nat.count (fun k => test (2048 + k)) 256 = 33) := ⟨by decide +kernel⟩

private theorem count_up_2304 : Nat.count (fun k => test k = true) 2304 = 342 := by
  exact extend (fun k => test k = true) 2048 256 309 33 count_up_2048 count_chunk_2048.down

private def count_chunk_2304 :
    PLift (Nat.count (fun k => test (2304 + k)) 256 = 33) := ⟨by decide +kernel⟩

private theorem count_up_2560 : Nat.count (fun k => test k = true) 2560 = 375 := by
  exact extend (fun k => test k = true) 2304 256 342 33 count_up_2304 count_chunk_2304.down

private def count_chunk_2560 :
    PLift (Nat.count (fun k => test (2560 + k)) 256 = 34) := ⟨by decide +kernel⟩

private theorem count_up_2816 : Nat.count (fun k => test k = true) 2816 = 409 := by
  exact extend (fun k => test k = true) 2560 256 375 34 count_up_2560 count_chunk_2560.down

private def count_chunk_2816 :
    PLift (Nat.count (fun k => test (2816 + k)) 256 = 30) := ⟨by decide +kernel⟩

private theorem count_up_3072 : Nat.count (fun k => test k = true) 3072 = 439 := by
  exact extend (fun k => test k = true) 2816 256 409 30 count_up_2816 count_chunk_2816.down

private def count_chunk_3072 :
    PLift (Nat.count (fun k => test (3072 + k)) 256 = 29) := ⟨by decide +kernel⟩

private theorem count_up_3328 : Nat.count (fun k => test k = true) 3328 = 468 := by
  exact extend (fun k => test k = true) 3072 256 439 29 count_up_3072 count_chunk_3072.down

private def count_chunk_3328 :
    PLift (Nat.count (fun k => test (3328 + k)) 256 = 34) := ⟨by decide +kernel⟩

private theorem count_up_3584 : Nat.count (fun k => test k = true) 3584 = 502 := by
  exact extend (fun k => test k = true) 3328 256 468 34 count_up_3328 count_chunk_3328.down

private def count_chunk_3584 :
    PLift (Nat.count (fun k => test (3584 + k)) 256 = 30) := ⟨by decide +kernel⟩

private theorem count_up_3840 : Nat.count (fun k => test k = true) 3840 = 532 := by
  exact extend (fun k => test k = true) 3584 256 502 30 count_up_3584 count_chunk_3584.down

private def count_chunk_3840 :
    PLift (Nat.count (fun k => test (3840 + k)) 256 = 32) := ⟨by decide +kernel⟩

private theorem count_up_4096 : Nat.count (fun k => test k = true) 4096 = 564 := by
  exact extend (fun k => test k = true) 3840 256 532 32 count_up_3840 count_chunk_3840.down

private def count_chunk_4096 :
    PLift (Nat.count (fun k => test (4096 + k)) 256 = 30) := ⟨by decide +kernel⟩

private theorem count_up_4352 : Nat.count (fun k => test k = true) 4352 = 594 := by
  exact extend (fun k => test k = true) 4096 256 564 30 count_up_4096 count_chunk_4096.down

private def count_chunk_4352 :
    PLift (Nat.count (fun k => test (4352 + k)) 256 = 29) := ⟨by decide +kernel⟩

private theorem count_up_4608 : Nat.count (fun k => test k = true) 4608 = 623 := by
  exact extend (fun k => test k = true) 4352 256 594 29 count_up_4352 count_chunk_4352.down

private def count_chunk_4608 :
    PLift (Nat.count (fun k => test (4608 + k)) 256 = 28) := ⟨by decide +kernel⟩

private theorem count_up_4864 : Nat.count (fun k => test k = true) 4864 = 651 := by
  exact extend (fun k => test k = true) 4608 256 623 28 count_up_4608 count_chunk_4608.down

private def count_chunk_4864 :
    PLift (Nat.count (fun k => test (4864 + k)) 256 = 34) := ⟨by decide +kernel⟩

private theorem count_up_5120 : Nat.count (fun k => test k = true) 5120 = 685 := by
  exact extend (fun k => test k = true) 4864 256 651 34 count_up_4864 count_chunk_4864.down

private def count_chunk_5120 :
    PLift (Nat.count (fun k => test (5120 + k)) 256 = 23) := ⟨by decide +kernel⟩

private theorem count_up_5376 : Nat.count (fun k => test k = true) 5376 = 708 := by
  exact extend (fun k => test k = true) 5120 256 685 23 count_up_5120 count_chunk_5120.down

private def count_chunk_5376 :
    PLift (Nat.count (fun k => test (5376 + k)) 256 = 31) := ⟨by decide +kernel⟩

private theorem count_up_5632 : Nat.count (fun k => test k = true) 5632 = 739 := by
  exact extend (fun k => test k = true) 5376 256 708 31 count_up_5376 count_chunk_5376.down

private def count_chunk_5632 :
    PLift (Nat.count (fun k => test (5632 + k)) 256 = 36) := ⟨by decide +kernel⟩

private theorem count_up_5888 : Nat.count (fun k => test k = true) 5888 = 775 := by
  exact extend (fun k => test k = true) 5632 256 739 36 count_up_5632 count_chunk_5632.down

private def count_chunk_5888 :
    PLift (Nat.count (fun k => test (5888 + k)) 256 = 26) := ⟨by decide +kernel⟩

private theorem count_up_6144 : Nat.count (fun k => test k = true) 6144 = 801 := by
  exact extend (fun k => test k = true) 5888 256 775 26 count_up_5888 count_chunk_5888.down

private def count_chunk_6144 :
    PLift (Nat.count (fun k => test (6144 + k)) 256 = 33) := ⟨by decide +kernel⟩

private theorem count_up_6400 : Nat.count (fun k => test k = true) 6400 = 834 := by
  exact extend (fun k => test k = true) 6144 256 801 33 count_up_6144 count_chunk_6144.down

private def count_chunk_6400 :
    PLift (Nat.count (fun k => test (6400 + k)) 256 = 23) := ⟨by decide +kernel⟩

private theorem count_up_6656 : Nat.count (fun k => test k = true) 6656 = 857 := by
  exact extend (fun k => test k = true) 6400 256 834 23 count_up_6400 count_chunk_6400.down

private def count_chunk_6656 :
    PLift (Nat.count (fun k => test (6656 + k)) 256 = 32) := ⟨by decide +kernel⟩

private theorem count_up_6912 : Nat.count (fun k => test k = true) 6912 = 889 := by
  exact extend (fun k => test k = true) 6656 256 857 32 count_up_6656 count_chunk_6656.down

private def count_chunk_6912 :
    PLift (Nat.count (fun k => test (6912 + k)) 256 = 27) := ⟨by decide +kernel⟩

private theorem count_up_7168 : Nat.count (fun k => test k = true) 7168 = 916 := by
  exact extend (fun k => test k = true) 6912 256 889 27 count_up_6912 count_chunk_6912.down

private def count_chunk_7168 :
    PLift (Nat.count (fun k => test (7168 + k)) 256 = 25) := ⟨by decide +kernel⟩

private theorem count_up_7424 : Nat.count (fun k => test k = true) 7424 = 941 := by
  exact extend (fun k => test k = true) 7168 256 916 25 count_up_7168 count_chunk_7168.down

private def count_chunk_7424 :
    PLift (Nat.count (fun k => test (7424 + k)) 256 = 32) := ⟨by decide +kernel⟩

private theorem count_up_7680 : Nat.count (fun k => test k = true) 7680 = 973 := by
  exact extend (fun k => test k = true) 7424 256 941 32 count_up_7424 count_chunk_7424.down

private def count_chunk_7680 :
    PLift (Nat.count (fun k => test (7680 + k)) 256 = 29) := ⟨by decide +kernel⟩

private theorem count_up_7936 : Nat.count (fun k => test k = true) 7936 = 1002 := by
  exact extend (fun k => test k = true) 7680 256 973 29 count_up_7680 count_chunk_7680.down

private def count_chunk_7936 :
    PLift (Nat.count (fun k => test (7936 + k)) 256 = 26) := ⟨by decide +kernel⟩

private theorem count_up_8192 : Nat.count (fun k => test k = true) 8192 = 1028 := by
  exact extend (fun k => test k = true) 7936 256 1002 26 count_up_7936 count_chunk_7936.down

private def count_chunk_8192 :
    PLift (Nat.count (fun k => test (8192 + k)) 256 = 29) := ⟨by decide +kernel⟩

private theorem count_up_8448 : Nat.count (fun k => test k = true) 8448 = 1057 := by
  exact extend (fun k => test k = true) 8192 256 1028 29 count_up_8192 count_chunk_8192.down

private def count_chunk_8448 :
    PLift (Nat.count (fun k => test (8448 + k)) 256 = 27) := ⟨by decide +kernel⟩

private theorem count_up_8704 : Nat.count (fun k => test k = true) 8704 = 1084 := by
  exact extend (fun k => test k = true) 8448 256 1057 27 count_up_8448 count_chunk_8448.down

private def count_chunk_8704 :
    PLift (Nat.count (fun k => test (8704 + k)) 256 = 29) := ⟨by decide +kernel⟩

private theorem count_up_8960 : Nat.count (fun k => test k = true) 8960 = 1113 := by
  exact extend (fun k => test k = true) 8704 256 1084 29 count_up_8704 count_chunk_8704.down

private def count_chunk_8960 :
    PLift (Nat.count (fun k => test (8960 + k)) 256 = 29) := ⟨by decide +kernel⟩

private theorem count_up_9216 : Nat.count (fun k => test k = true) 9216 = 1142 := by
  exact extend (fun k => test k = true) 8960 256 1113 29 count_up_8960 count_chunk_8960.down

private def count_chunk_9216 :
    PLift (Nat.count (fun k => test (9216 + k)) 256 = 31) := ⟨by decide +kernel⟩

private theorem count_up_9472 : Nat.count (fun k => test k = true) 9472 = 1173 := by
  exact extend (fun k => test k = true) 9216 256 1142 31 count_up_9216 count_chunk_9216.down

private def count_chunk_9472 :
    PLift (Nat.count (fun k => test (9472 + k)) 256 = 26) := ⟨by decide +kernel⟩

private theorem count_up_9728 : Nat.count (fun k => test k = true) 9728 = 1199 := by
  exact extend (fun k => test k = true) 9472 256 1173 26 count_up_9472 count_chunk_9472.down

private def count_chunk_9728 :
    PLift (Nat.count (fun k => test (9728 + k)) 256 = 30) := ⟨by decide +kernel⟩

private theorem count_up_9984 : Nat.count (fun k => test k = true) 9984 = 1229 := by
  exact extend (fun k => test k = true) 9728 256 1199 30 count_up_9728 count_chunk_9728.down

private def count_chunk_9984 :
    PLift (Nat.count (fun k => test (9984 + k)) 256 = 25) := ⟨by decide +kernel⟩

private theorem count_up_10240 : Nat.count (fun k => test k = true) 10240 = 1254 := by
  exact extend (fun k => test k = true) 9984 256 1229 25 count_up_9984 count_chunk_9984.down

private def count_chunk_10240 :
    PLift (Nat.count (fun k => test (10240 + k)) 256 = 29) := ⟨by decide +kernel⟩

private theorem count_up_10496 : Nat.count (fun k => test k = true) 10496 = 1283 := by
  exact extend (fun k => test k = true) 10240 256 1254 29 count_up_10240 count_chunk_10240.down

private def count_chunk_10496 :
    PLift (Nat.count (fun k => test (10496 + k)) 256 = 27) := ⟨by decide +kernel⟩

private theorem count_up_10752 : Nat.count (fun k => test k = true) 10752 = 1310 := by
  exact extend (fun k => test k = true) 10496 256 1283 27 count_up_10496 count_chunk_10496.down

private def count_chunk_10752 :
    PLift (Nat.count (fun k => test (10752 + k)) 256 = 26) := ⟨by decide +kernel⟩

private theorem count_up_11008 : Nat.count (fun k => test k = true) 11008 = 1336 := by
  exact extend (fun k => test k = true) 10752 256 1310 26 count_up_10752 count_chunk_10752.down

private def count_chunk_11008 :
    PLift (Nat.count (fun k => test (11008 + k)) 256 = 26) := ⟨by decide +kernel⟩

private theorem count_up_11264 : Nat.count (fun k => test k = true) 11264 = 1362 := by
  exact extend (fun k => test k = true) 11008 256 1336 26 count_up_11008 count_chunk_11008.down

private def count_chunk_11264 :
    PLift (Nat.count (fun k => test (11264 + k)) 256 = 27) := ⟨by decide +kernel⟩

private theorem count_up_11520 : Nat.count (fun k => test k = true) 11520 = 1389 := by
  exact extend (fun k => test k = true) 11264 256 1362 27 count_up_11264 count_chunk_11264.down

private def count_chunk_11520 :
    PLift (Nat.count (fun k => test (11520 + k)) 256 = 20) := ⟨by decide +kernel⟩

private theorem count_up_11776 : Nat.count (fun k => test k = true) 11776 = 1409 := by
  exact extend (fun k => test k = true) 11520 256 1389 20 count_up_11520 count_chunk_11520.down

private def count_chunk_11776 :
    PLift (Nat.count (fun k => test (11776 + k)) 256 = 31) := ⟨by decide +kernel⟩

private theorem count_up_12032 : Nat.count (fun k => test k = true) 12032 = 1440 := by
  exact extend (fun k => test k = true) 11776 256 1409 31 count_up_11776 count_chunk_11776.down

private def count_chunk_12032 :
    PLift (Nat.count (fun k => test (12032 + k)) 256 = 29) := ⟨by decide +kernel⟩

private theorem count_up_12288 : Nat.count (fun k => test k = true) 12288 = 1469 := by
  exact extend (fun k => test k = true) 12032 256 1440 29 count_up_12032 count_chunk_12032.down

private def count_chunk_12288 :
    PLift (Nat.count (fun k => test (12288 + k)) 256 = 29) := ⟨by decide +kernel⟩

private theorem count_up_12544 : Nat.count (fun k => test k = true) 12544 = 1498 := by
  exact extend (fun k => test k = true) 12288 256 1469 29 count_up_12288 count_chunk_12288.down

private def count_chunk_12544 :
    PLift (Nat.count (fun k => test (12544 + k)) 256 = 28) := ⟨by decide +kernel⟩

private theorem count_up_12800 : Nat.count (fun k => test k = true) 12800 = 1526 := by
  exact extend (fun k => test k = true) 12544 256 1498 28 count_up_12544 count_chunk_12544.down

private def count_chunk_12800 :
    PLift (Nat.count (fun k => test (12800 + k)) 201 = 21) := ⟨by decide +kernel⟩

private theorem count_up_13001 : Nat.count (fun k => test k = true) 13001 = 1547 := by
  exact extend (fun k => test k = true) 12800 201 1526 21 count_up_12800 count_chunk_12800.down

theorem startPrime1536 : 12800 ≤ Nat.nth Nat.Prime 1536 :=
  (Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime).mp
    (le_trans ((count_eq 12800 (by decide)).trans count_up_12800).le (by decide : 1526 ≤ 1536))

theorem stopPrime1539 : Nat.nth Nat.Prime 1539 ≤ 13000 := by
  apply Nat.lt_succ_iff.mp
  apply Nat.nth_lt_of_lt_count
  exact lt_of_lt_of_le (by decide : 1539 < 1547) ((count_eq 13001 (by decide)).trans count_up_13001).symm.le

end PrimeWindowAlt
end OMA.S_oeis_a282999
end

theorem OMA.solution : type_of% @OMA.S_oeis_a282999.main :=
  OMA.S_oeis_a282999.conclude_prime_runs
    OMA.S_oeis_a282999.PrimeWindowAlt.startPrime1536 OMA.S_oeis_a282999.PrimeWindowAlt.stopPrime1539
