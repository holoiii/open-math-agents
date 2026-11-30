import OMAStatements.S_oeis_a337226

/-!
# A linear witness bound for every gap in Samuel Reid's sequence

Source: https://oeis.org/A337226. An earlier proof of existence and
uniqueness by @vaedprasad is in upstream PR #135609. This independent proof
gives the stronger bound j ≤ 1,048,560 k on the starting index of each match.
It also gives a counting result for any coloring with distinct monochromatic
gaps. Among the first 1,048,560 m positions there are more than m indices i at
which both i and i+k are first occurrences, whenever 1 ≤ k ≤ m.

Write H_q(N) for the sum of 1/(i+q) over i from 1 through N. Write F_q(N)
for its restriction to first occurrences. Each repeated color at t has a first
position s and one or more earlier positions i of that color. The term
1/(t+2q) is bounded by charging the second, third and fourth appearances
respectively 19/80, 6/80 and 1/80 of 1/(s+q), plus 19/72 of the sum of
1/(t-i+q) over earlier appearances. From the fifth appearance onward the
pair charges alone suffice. The three inequalities for a small number of
earlier appearances follow by clearing denominators and completing a square.
All pair differences are distinct. Summing gives

    H_(2q)(N) ≤ (53/40) F_q(N) + (19/72) H_q(N).

In particular F_0(N) ≥ (5/9) H_0(N). For the linear bound, take q=16m
and N=1,048,560 m. Sixteen dyadic blocks give H_q(N) ≥ 10.84; the loss
from changing H_q(N) to H_(2q)(N) is at most H_q(q) ≤ 0.71.
Inclusion-exclusion bounds 2 F_q(N) by H_q(N) plus the weight of the
simultaneous first occurrences and the weight of the initial k positions.
If there were at most m simultaneous first occurrences, both error terms
would be at most 1/16, contradicting these estimates.

Finally suppose the greedy sequence has no match of gap k starting by N.
Whenever positions i and i+k are first occurrences, replacing the value at
i+k by the earlier, smaller value at i would use the missing gap and would
otherwise be admissible unless there is a repeat inside (i,i+k). Its smaller
positive gap can be charged only once. This gives at most k-1 simultaneous
first occurrences, contradicting the counting bound with m=k.
-/

namespace OMA.S_oeis_a337226
open Finset

/-- Earlier positive occurrences of the value at time `t`. -/
def prev (a : ℕ → ℕ) (t : ℕ) : Finset ℕ :=
  (Icc 1 (t - 1)).filter fun i => a i = a t

/-- First positive occurrence of the value at time `t`. -/
noncomputable def first (a : ℕ → ℕ) (t : ℕ) : ℕ :=
  sInf {i : ℕ | 1 ≤ i ∧ a i = a t}

lemma mem_prev {a : ℕ → ℕ} {i t : ℕ} (ht : 1 ≤ t) :
    i ∈ prev a t ↔ 1 ≤ i ∧ i < t ∧ a i = a t := by
  simp only [prev, mem_filter, mem_Icc]
  omega

lemma first_spec (a : ℕ → ℕ) {t : ℕ} (ht : 1 ≤ t) :
    1 ≤ first a t ∧ a (first a t) = a t ∧ first a t ≤ t := by
  have h := Nat.sInf_mem (s := {i : ℕ | 1 ≤ i ∧ a i = a t}) ⟨t, ht, rfl⟩
  exact ⟨h.1, h.2, Nat.sInf_le ⟨ht, rfl⟩⟩

lemma first_fresh (a : ℕ → ℕ) {t : ℕ} (ht : 1 ≤ t) :
    (prev a (first a t)).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  have hs := first_spec a ht
  rcases (mem_prev hs.1).mp hi with ⟨hi1, his, hia⟩
  have hle : first a t ≤ i := Nat.sInf_le ⟨hi1, hia.trans hs.2.1⟩
  omega

lemma prev_card_lt {a : ℕ → ℕ} {t u : ℕ} (ht : 1 ≤ t)
    (htu : t < u) (ha : a t = a u) : (prev a t).card < (prev a u).card := by
  have hu : 1 ≤ u := by omega
  have hsub : prev a t ⊆ prev a u := by
    intro i hi
    rcases (mem_prev ht).mp hi with ⟨hi1, hit, hia⟩
    exact (mem_prev hu).mpr ⟨hi1, lt_trans hit htu, hia.trans ha⟩
  apply card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩
  intro heq
  have hm : t ∈ prev a u := (mem_prev hu).mpr ⟨ht, htu, ha⟩
  rw [← heq] at hm
  have := ((mem_prev ht).mp hm).2.1
  omega

lemma first_injOn_rank (a : ℕ → ℕ) (N r : ℕ) :
    Set.InjOn (first a) ((Icc 1 N).filter fun t => (prev a t).card = r) := by
  intro t ht u hu heq
  rcases mem_filter.mp ht with ⟨htN, htr⟩
  rcases mem_filter.mp hu with ⟨huN, hur⟩
  have ht1 := (mem_Icc.mp htN).1
  have hu1 := (mem_Icc.mp huN).1
  have hat := (first_spec a ht1).2.1
  have hau := (first_spec a hu1).2.1
  have ha : a t = a u := by rw [← hat, ← hau, heq]
  rcases lt_trichotomy t u with h | h | h
  · have hh := prev_card_lt ht1 h ha
    omega
  · exact h
  · have hh := prev_card_lt hu1 h ha.symm
    omega

/-- Every fixed occurrence-rank layer injects into the first occurrences, with shifted weights. -/
lemma shifted_rank_reciprocal_bound (a : ℕ → ℕ) (N r q : ℕ) :
    (∑ t ∈ (Icc 1 N).filter (fun t => (prev a t).card = r),
      (1 : ℝ) / (first a t+q : ℕ)) ≤
    ∑ s ∈ (Icc 1 N).filter (fun s => (prev a s).card = 0), (1 : ℝ) / (s+q : ℕ) := by
  classical
  let R := (Icc 1 N).filter fun t => (prev a t).card = r
  let F := (Icc 1 N).filter fun s => (prev a s).card = 0
  change (∑ t ∈ R, (1 : ℝ) / (first a t+q : ℕ)) ≤ ∑ s ∈ F, (1 : ℝ) / (s+q : ℕ)
  have hinj : Set.InjOn (first a) R := first_injOn_rank a N r
  have hsub : R.image (first a) ⊆ F := by
    intro s hs
    rcases mem_image.mp hs with ⟨t, ht, rfl⟩
    have htN := mem_Icc.mp (mem_filter.mp ht).1
    have hst := first_spec a htN.1
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hst.1, hst.2.2.trans htN.2⟩,
      first_fresh a htN.1⟩
  rw [← sum_image (f := fun s : ℕ => (1 : ℝ) / (s+q : ℕ)) hinj]
  exact sum_le_sum_of_subset_of_nonneg hsub (by intro i hi hni; positivity)

/-- Sum the four shifted charges by occurrence rank. -/
lemma shifted_weighted_first_bound (a : ℕ → ℕ) (N q : ℕ) :
    (∑ t ∈ Icc 1 N,
      (if (prev a t).card = 0 then (1 : ℝ)
       else if (prev a t).card = 1 then 19/80
       else if (prev a t).card = 2 then 6/80
       else if (prev a t).card = 3 then 1/80 else 0) / (first a t+q : ℕ)) ≤
    (53/40 : ℝ) * ∑ s ∈ (Icc 1 N).filter (fun s => (prev a s).card = 0),
      (1 : ℝ) / (s+q : ℕ) := by
  classical
  have term (t : ℕ) :
      (if (prev a t).card = 0 then (1 : ℝ)
       else if (prev a t).card = 1 then 19/80
       else if (prev a t).card = 2 then 6/80
       else if (prev a t).card = 3 then 1/80 else 0) / (first a t+q : ℕ) =
      (if (prev a t).card = 0 then (1 : ℝ) / (first a t+q : ℕ) else 0) +
      (19/80 : ℝ) * (if (prev a t).card = 1 then (1 : ℝ) / (first a t+q : ℕ) else 0) +
      (6/80 : ℝ) * (if (prev a t).card = 2 then (1 : ℝ) / (first a t+q : ℕ) else 0) +
      (1/80 : ℝ) * (if (prev a t).card = 3 then (1 : ℝ) / (first a t+q : ℕ) else 0) := by
    split_ifs <;> try omega
    all_goals simp only [zero_div, mul_zero, zero_add, add_zero] <;> ring
  simp_rw [term, sum_add_distrib, ← mul_sum]
  simp only [← sum_filter]
  have h0 := shifted_rank_reciprocal_bound a N 0 q
  have h1 := shifted_rank_reciprocal_bound a N 1 q
  have h2 := shifted_rank_reciprocal_bound a N 2 q
  have h3 := shifted_rank_reciprocal_bound a N 3 q
  linarith

/-- Shifted harmonic mass of first occurrences from local rank bounds and globally unique lags. -/
theorem shifted_harmonic_aggregation (a : ℕ → ℕ) (N q : ℕ)
    (hlocal : ∀ t ∈ Icc 1 N,
      (1 : ℝ) / (t+2*q : ℕ) ≤
      (if (prev a t).card = 0 then (1 : ℝ)
       else if (prev a t).card = 1 then 19/80
       else if (prev a t).card = 2 then 6/80
       else if (prev a t).card = 3 then 1/80 else 0) / (first a t+q : ℕ) +
       (19/72 : ℝ) * ∑ i ∈ prev a t, (1 : ℝ) / (t-i+q : ℕ))
    (hlag : (∑ t ∈ Icc 1 N, ∑ i ∈ prev a t, (1 : ℝ) / (t-i+q : ℕ)) ≤
      ∑ d ∈ Icc 1 N, (1 : ℝ) / (d+q : ℕ)) :
    (∑ t ∈ Icc 1 N, (1 : ℝ) / (t+2*q : ℕ)) ≤
      (53/40 : ℝ) * (∑ s ∈ (Icc 1 N).filter (fun s => (prev a s).card = 0),
        (1 : ℝ) / (s+q : ℕ)) +
      (19/72 : ℝ) * ∑ d ∈ Icc 1 N, (1 : ℝ) / (d+q : ℕ) := by
  have hs := sum_le_sum hlocal
  simp only [sum_add_distrib, ← mul_sum] at hs
  have hw := shifted_weighted_first_bound a N q
  linarith

end OMA.S_oeis_a337226

namespace OMA.S_oeis_a337226
open Finset

private theorem shift_charge_1 {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    1/t ≤ (19/80)/s + (19/72)*(1/(t-s)) := by
  have ht : 0 < t := by linarith
  have hd : 0 < t-s := sub_pos.mpr hst
  field_simp
  nlinarith [sq_nonneg (342*t-701*s), sq_nonneg s]

private theorem shift_charge_2 {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    1/t ≤ (6/80)/s + (19/72)*(2/(t-s)) := by
  have ht : 0 < t := by linarith
  have hd : 0 < t-s := sub_pos.mpr hst
  field_simp
  nlinarith [sq_nonneg (54*t-197*s), sq_nonneg s]

private theorem shift_charge_3 {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    1/t ≤ (1/80)/s + (19/72)*(3/(t-s)) := by
  have ht : 0 < t := by linarith
  have hd : 0 < t-s := sub_pos.mpr hst
  field_simp
  nlinarith [sq_nonneg (6*t-53*s), sq_nonneg s]

theorem shifted_local_weight (a : ℕ → ℕ) (q t : ℕ) (ht : 1 ≤ t) :
    let P := (Icc 1 (t-1)).filter fun i => a i = a t
    let s := sInf {i : ℕ | 1 ≤ i ∧ a i = a t}
    (1:ℝ)/(t+2*q:ℕ) ≤
      (if P.card = 0 then 1 else if P.card = 1 then 19/80 else if P.card = 2 then 6/80 else if P.card = 3 then 1/80 else 0)/(s+q:ℕ) +
      (19/72:ℝ)* ∑ i ∈ P, 1/((t-i+q:ℕ):ℝ) := by
  classical
  let P := (Icc 1 (t-1)).filter fun i => a i = a t
  let s := sInf {i : ℕ | 1 ≤ i ∧ a i = a t}
  change (1:ℝ)/(t+2*q:ℕ) ≤ (if P.card = 0 then 1 else if P.card = 1 then 19/80 else if P.card = 2 then 6/80 else if P.card = 3 then 1/80 else 0)/(s+q:ℕ) + (19/72:ℝ) * ∑ i ∈ P, 1/((t-i+q:ℕ):ℝ)
  have hmem : 1 ≤ s ∧ a s = a t := Nat.sInf_mem (show ({i : ℕ | 1 ≤ i ∧ a i = a t} : Set ℕ).Nonempty from ⟨t, ht, rfl⟩)
  have hmin {i : ℕ} (hi : 1 ≤ i) (he : a i = a t) : s ≤ i :=
    Nat.sInf_le (show i ∈ {i : ℕ | 1 ≤ i ∧ a i = a t} from ⟨hi, he⟩)
  have hst : s ≤ t := hmin ht rfl
  have hsR : (0:ℝ) < s := by exact_mod_cast hmem.1
  have htR : (0:ℝ) < t := by exact_mod_cast ht
  have info {i : ℕ} (hi : i ∈ P) : s ≤ i ∧ i < t := by
    obtain ⟨h,eq⟩ := mem_filter.mp hi
    obtain ⟨hp,hlt⟩ := mem_Icc.mp h
    exact ⟨hmin hp eq,by omega⟩
  by_cases h0 : P.card = 0
  · have eq : s = t := by
      by_contra hn
      have hsP : s ∈ P := mem_filter.mpr ⟨mem_Icc.mpr ⟨hmem.1,by omega⟩,hmem.2⟩
      rw [card_eq_zero.mp h0] at hsP
      simp at hsP
    change _ ≤ _ + (19/72:ℝ) * ∑ i ∈ P, _
    simp only [eq,card_eq_zero.mp h0, Finset.card_empty, Finset.sum_empty, mul_zero, add_zero]
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast (show t+q ≤ t+2*q by omega)
  have ne : P.Nonempty := card_pos.mp (by omega)
  obtain ⟨i,hi⟩ := ne
  have hst' : s < t := (info hi).1.trans_lt (info hi).2
  have hstR : (s:ℝ) < t := by exact_mod_cast hst'
  have sPos : (0:ℝ) < (s+q:ℕ) := by exact_mod_cast (show 0 < s+q by omega)
  have stLt : ((s+q:ℕ):ℝ) < (t+2*q:ℕ) := by exact_mod_cast (show s+q < t+2*q by omega)
  have gapE : ((t+2*q:ℕ):ℝ) - (s+q:ℕ) = (t:ℝ)-s+q := by push_cast; ring
  have sumlb : (P.card:ℝ) * (1/((t:ℝ)-s+q)) ≤ ∑ i ∈ P, (1:ℝ)/((t-i+q:ℕ):ℝ) := by
    calc
      _ = ∑ _i ∈ P, (1:ℝ)/((t:ℝ)-s+q) := by simp
      _ ≤ _ := by
        refine sum_le_sum fun j hj => ?_
        rw [Nat.cast_add, Nat.cast_sub (info hj).2.le]
        have hr : (j:ℝ) < t := by exact_mod_cast (info hj).2
        have hr' : (s:ℝ) ≤ j := by exact_mod_cast (info hj).1
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
  by_cases h1 : P.card = 1
  · rw [if_neg h0, if_pos h1]
    rw [h1] at sumlb
    norm_num only [Nat.cast_one,one_mul] at sumlb
    have hcharge := shift_charge_1 sPos stLt
    rw [gapE] at hcharge
    refine hcharge.trans (add_le_add_right ?_ _)
    convert mul_le_mul_of_nonneg_left sumlb (by norm_num : (0:ℝ) ≤ 19/72) using 1
  by_cases h2 : P.card = 2
  · rw [if_neg h0, if_neg h1, if_pos h2]
    rw [h2] at sumlb
    norm_num only [Nat.cast_ofNat] at sumlb
    have hcharge := shift_charge_2 sPos stLt
    rw [gapE] at hcharge
    refine hcharge.trans (add_le_add_right ?_ _)
    convert mul_le_mul_of_nonneg_left sumlb (by norm_num : (0:ℝ) ≤ 19/72) using 1
    ring
  by_cases h3 : P.card = 3
  · rw [if_neg h0, if_neg h1, if_neg h2, if_pos h3]
    rw [h3] at sumlb
    norm_num only [Nat.cast_ofNat] at sumlb
    have hcharge := shift_charge_3 sPos stLt
    rw [gapE] at hcharge
    refine hcharge.trans (add_le_add_right ?_ _)
    convert mul_le_mul_of_nonneg_left sumlb (by norm_num : (0:ℝ) ≤ 19/72) using 1
    ring
  · simp only [h0,h1,h2,h3,if_false,zero_div,zero_add]
    have h4 : (4:ℝ) ≤ P.card := by exact_mod_cast (show 4 ≤ P.card by omega)
    have positive : 0 ≤ (1:ℝ)/((t:ℝ)-s+q) := by positivity
    have modest : (1:ℝ)/(t+2*q:ℕ) ≤ 1/((t:ℝ)-s+q) :=
      by
        apply one_div_le_one_div_of_le (by positivity)
        push_cast
        linarith
    have hsum := (mul_le_mul_of_nonneg_right h4 positive).trans sumlb
    linarith
end OMA.S_oeis_a337226

open Finset
namespace OMA.S_oeis_a337226

/-- Distinct equal-value pairs use distinct positive lags, so their shifted reciprocal lags
have total weight at most that of the shifted weights of the first N positive integers. -/
theorem shifted_lag_reciprocal_bound (a : ℕ→ℕ) (N q : ℕ) (h : GoodUpTo a N) :
    (∑ j ∈ Icc 1 N, ∑ i ∈ (Icc 1 (j-1)).filter (fun i => a i=a j), (1:ℝ)/((j-i+q:ℕ):ℝ))
      ≤ ∑ d ∈ Icc 1 N, (1:ℝ)/((d+q:ℕ):ℝ) := by
  let prev (j : ℕ) := (Icc 1 (j-1)).filter (fun i => a i=a j)
  let pairs : Finset (Σ _ : ℕ, ℕ) := (Icc 1 N).sigma prev
  let lag (u : Σ _ : ℕ, ℕ) := u.1-u.2
  have data (u : Σ _ : ℕ, ℕ) (hu : u∈pairs) : 1 ≤ u.2 ∧ u.2 < u.1 ∧ u.1 ≤ N ∧ a u.2=a u.1 := by
    obtain ⟨hj,hi⟩ := mem_sigma.mp hu
    obtain ⟨hj1,hjN⟩ := mem_Icc.mp hj
    obtain ⟨hr,he⟩ := mem_filter.mp hi
    obtain ⟨hi1,hij⟩ := mem_Icc.mp hr
    exact ⟨hi1,by omega,hjN,he⟩
  have inj : Set.InjOn lag pairs := by
    rintro ⟨j,i⟩ hu ⟨l,k⟩ hv same
    obtain ⟨hi,hij,hj,hai⟩ := data _ hu
    obtain ⟨hk,hkl,hl,hak⟩ := data _ hv
    change j-i=l-k at same
    dsimp only at hi hij hj hai hk hkl hl hak
    have left : i+(j-i)=j := by omega
    have right : k+(j-i)=l := by omega
    have same_i := h (j-i) (by omega) i k hi hk (by omega) (by omega) (by rw [left]; exact hai) (by rw [right]; exact hak)
    have same_j : j=l := by omega
    simp only [same_i,same_j]
  have subset : pairs.image lag ⊆ Icc 1 N := by
    intro d hd
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hd
    obtain ⟨_,hi,hj,_⟩ := data u hu
    apply mem_Icc.mpr
    dsimp [lag]
    omega
  calc
    (∑ j ∈ Icc 1 N, ∑ i ∈ prev j, (1:ℝ)/((j-i+q:ℕ):ℝ))
        = ∑ u ∈ pairs, (1:ℝ)/((lag u+q:ℕ):ℝ) := sum_sigma' _ _ _
    _ = ∑ d ∈ pairs.image lag, (1:ℝ)/((d+q:ℕ):ℝ) := (sum_image (f:=fun d : ℕ => (1:ℝ)/((d+q:ℕ):ℝ)) inj).symm
    _ ≤ ∑ d ∈ Icc 1 N, (1:ℝ)/((d+q:ℕ):ℝ) := sum_le_sum_of_subset_of_nonneg subset (by intros; positivity)

/-- At most k indices have total shifted weight at most 1/16. -/
theorem shifted_weight_card_bound (S : Finset ℕ) {k : ℕ} (hk : 0 < k) (hc : S.card ≤ k) :
    ∑ i ∈ S, (1 : ℝ) / ((i + 16*k : ℕ) : ℝ) ≤ 1/16 := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  calc
    ∑ i ∈ S, (1 : ℝ) / ((i + 16*k : ℕ) : ℝ) ≤ ∑ _i ∈ S, (1 : ℝ)/(16*(k : ℝ)) := by
      apply sum_le_sum
      intro i _
      apply one_div_le_one_div_of_le (by positivity)
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) i]
    _ = (S.card : ℝ) / (16 * (k : ℝ)) := by simp [div_eq_mul_inv]
    _ ≤ (k : ℝ) / (16 * k) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast hc
    _ = 1/16 := by field_simp

end OMA.S_oeis_a337226

namespace OMA.A337226

/-- Shifting the harmonic denominator from q to 2q loses at most the first
q terms of the original sum. This bound is uniform in the truncation. -/
theorem shifted_telescope (q N : ℕ) :
    (∑ i ∈ Finset.Icc 1 N, (1:ℝ)/(i+q:ℕ)) ≤
      (∑ i ∈ Finset.Icc 1 N, (1:ℝ)/(i+2*q:ℕ)) +
      (∑ i ∈ Finset.Icc 1 q, (1:ℝ)/(i+q:ℕ)) := by
  let w (i : ℕ) : ℝ := 1/(i+1+q:ℕ)
  have reindex (f : ℕ → ℝ) (n : ℕ) :
      ∑ i ∈ Finset.Icc 1 n, f i = ∑ i ∈ Finset.range n, f (i+1) := by
    have hset : Finset.Icc 1 n = Finset.Ico 1 (n+1) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    rw [hset, Finset.sum_Ico_eq_sum_range]
    simp [Nat.add_comm]
  have hfirst := Finset.sum_range_add w q N
  have hlast := Finset.sum_range_add w N q
  rw [Nat.add_comm q N] at hfirst
  have hn : 0≤∑ i ∈ Finset.range q, w (N+i) := Finset.sum_nonneg (fun i _ => by dsimp [w]; positivity)
  simp only [reindex]
  change (∑ i ∈ Finset.range N, w i) ≤
    (∑ i ∈ Finset.range N, (1:ℝ)/(i+1+2*q:ℕ)) + (∑ i ∈ Finset.range q, w i)
  have he (i : ℕ) : (1:ℝ)/(i+1+2*q:ℕ)=w (q+i) := by
    dsimp [w]
    rw [show i+1+2*q=q+i+1+q by omega]
  simp only [he]
  linarith

end OMA.A337226

namespace OMA.A337226

/-- Inclusion-exclusion for first appearances at a fixed shift, with weight 1/(i+q). -/
theorem shifted_overlap (F : ℕ → Prop) [DecidablePred F] (q k N : ℕ) :
    2 * (∑ i ∈ (Finset.Icc 1 N).filter F, (1:ℝ)/(i+q:ℕ)) ≤
      (∑ i ∈ Finset.Icc 1 N, (1:ℝ)/(i+q:ℕ)) +
      (∑ i ∈ (Finset.Icc 1 N).filter (fun i => F i ∧ F (i+k)), (1:ℝ)/(i+q:ℕ)) +
      (∑ i ∈ (Finset.Icc 1 k).filter F, (1:ℝ)/(i+q:ℕ)) := by
  have reindex (f : ℕ → ℝ) (n : ℕ) :
      ∑ i ∈ Finset.Icc 1 n, f i = ∑ i ∈ Finset.range n, f (i+1) := by
    have hset : Finset.Icc 1 n = Finset.Ico 1 (n+1) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    rw [hset, Finset.sum_Ico_eq_sum_range]
    simp [Nat.add_comm]
  let w (i : ℕ) : ℝ := 1 / (i+1+q:ℕ)
  let g (i : ℕ) : ℝ := if F (i+1) then w i else 0
  let both (i : ℕ) : ℝ := if F (i+1) ∧ F (i+1+k) then w i else 0
  have hw (i : ℕ) : 0 ≤ w i := by dsimp [w]; positivity
  have hg (i : ℕ) : 0 ≤ g i := by dsimp [g]; split <;> simp [hw]
  have hshift (i : ℕ) : w (k+i) ≤ w i := by
    dsimp [w]
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast (show i+1+q ≤ k+i+1+q by omega)
  have hpoint (i : ℕ) : g i + g (k+i) ≤ w i + both i := by
    have he : i+1+k=k+i+1 := by omega
    by_cases hi : F (i+1) <;> by_cases hk : F (k+i+1) <;>
      simp [g,both,he,hi,hk,hw,hshift]
  have hsum := Finset.sum_le_sum (s:=Finset.range N) (fun i _ => hpoint i)
  simp only [Finset.sum_add_distrib] at hsum
  have hleft := Finset.sum_range_add g k N
  have hright := Finset.sum_range_add g N k
  rw [Nat.add_comm k N] at hleft
  have htail : 0≤∑ i ∈ Finset.range k, g (N+i) := Finset.sum_nonneg (fun _ _ => hg _)
  simp only [Finset.sum_filter,reindex]
  change 2*(∑ i ∈ Finset.range N, g i) ≤
    (∑ i ∈ Finset.range N, w i) + (∑ i ∈ Finset.range N, both i) + (∑ i ∈ Finset.range k, g i)
  linarith
end OMA.A337226

open Finset
namespace OMA.A337226

private noncomputable def window (q n : ℕ) : ℝ := ∑ i ∈ range n, (1:ℝ)/((q+i+1:ℕ):ℝ)

private theorem window_icc (q n : ℕ) :
    (∑ i ∈ Icc (1:ℕ) n, (1:ℝ)/((i+q:ℕ):ℝ))=window q n := by
  have hset : Icc 1 n=Ico 1 (n+1) := by ext i; simp only [mem_Icc,mem_Ico]; omega
  rw [hset,Finset.sum_Ico_eq_sum_range]
  simp [window,Nat.add_comm,Nat.add_assoc]

private theorem window_add (q n m : ℕ) :
    window q (n+m)=window q n+window (q+n) m := by
  simp [window,sum_range_add,add_assoc]

private theorem window_blocks (j m t : ℕ) :
    window (j*m) (t*m)=∑ r ∈ range t,window ((j+r)*m) m := by
  induction t with
  | zero => simp [window]
  | succ t ih => rw [Nat.succ_mul,window_add,ih,sum_range_succ,Nat.add_mul]

private theorem window_upper (j m : ℕ) (hj : 0 < j) (hm : 0 < m) :
    window (j*m) m ≤ (1:ℝ)/(j:ℝ) := by
  calc window (j*m) m ≤ ∑ _i ∈ range m, (1:ℝ)/((j*m:ℕ):ℝ) := by
         apply sum_le_sum
         intro i _
         apply one_div_le_one_div_of_le (by positivity)
         exact_mod_cast (show j*m ≤ j*m+i+1 by omega)
       _ = _ := by
         simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_mul]
         field_simp

private theorem window_lower (j m : ℕ) (hm : 0 < m) :
    (1:ℝ)/((j+1:ℕ):ℝ) ≤ window (j*m) m := by
  calc _ = ∑ _i ∈ range m, (1:ℝ)/(((j+1)*m:ℕ):ℝ) := by
         simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_mul]
         field_simp
       _ ≤ window (j*m) m := by
         apply sum_le_sum
         intro i hi
         have ih := mem_range.mp hi
         apply one_div_le_one_div_of_le (by positivity)
         exact_mod_cast (show j*m+i+1 ≤ (j+1)*m by rw [Nat.add_mul]; simp; omega)

private theorem dyadic_upper (m : ℕ) (hm : 0 < m) : window (16*m) (16*m) ≤ 71/100 := by
  rw [window_blocks]
  calc (∑ r ∈ range 16, window ((16+r)*m) m) ≤ ∑ r ∈ range 16, (1:ℝ)/((16+r:ℕ):ℝ) :=
           sum_le_sum fun r _ => window_upper (16+r) m (by omega) hm
       _ ≤ 71/100 := by norm_num [sum_range_succ]

private theorem dyadic_lower (m : ℕ) (hm : 0 < m) : (271:ℝ)/400 ≤ window (16*m) (16*m) := by
  rw [window_blocks]
  calc (271:ℝ)/400 ≤ ∑ r ∈ range 16, (1:ℝ)/((16+r+1:ℕ):ℝ) := by norm_num [sum_range_succ]
       _ ≤ _ := sum_le_sum fun r _ => window_lower (16+r) m hm

private theorem repeated_dyadic (k : ℕ) (hk : 0 < k) (r : ℕ) :
    (r:ℝ)*(271/400) ≤ window 0 (16*(2^r*k))-window 0 (16*k) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have step := dyadic_lower (2^r*k) (by positivity)
    have equiv : 16*(2^(r+1)*k) = (16*(2^r*k))+(16*(2^r*k)) := by rw [pow_succ]; ring
    rw [equiv,window_add]
    simp only [Nat.zero_add,Nat.cast_succ]
    linarith

theorem shifted_harmonic_upper (k : ℕ) (hk : 0 < k) :
    (∑ i ∈ Icc (1:ℕ) (16*k), (1:ℝ)/((i+16*k:ℕ):ℝ)) ≤ 71/100 := by
  rw [window_icc]
  exact dyadic_upper k hk

theorem shifted_harmonic_lower (k : ℕ) (hk : 0 < k) :
    (1084:ℝ)/100 ≤ ∑ i ∈ Icc (1:ℕ) (((2:ℕ)^20-16)*k), (1:ℝ)/((i+16*k:ℕ):ℝ) := by
  rw [window_icc]
  have h := repeated_dyadic k hk 16
  have len : 16*(2^16*k) = 16*k+(2^20-16)*k := by norm_num; omega
  rw [len,window_add] at h
  simp only [Nat.zero_add] at h
  norm_num at h ⊢
  linarith

end OMA.A337226

namespace OMA.S_oeis_a337226

private theorem unique_gap {a : ℕ → ℕ} (ha : IsA337226 a) {d i j : ℕ}
    (hd : 0 < d) (hi : 1 ≤ i) (hj : 1 ≤ j)
    (ei : a i = a (i+d)) (ej : a j = a (j+d)) : i=j :=
  (ha (i+j+d) (by omega)).2.1 d hd i j hi hj (by omega) (by omega) ei ej

/-- An update can only create a repeated lag when its new pair collides with an older pair. -/
private theorem admissible_update {a : ℕ → ℕ} {n v : ℕ} (hg : GoodUpTo a n)
    (safe : ∀ d i j, 0 < d → 1 ≤ i → 1 ≤ j → i+d=n → j+d < n → a i=v → a j ≠ a (j+d)) :
    GoodUpTo (Function.update a n v) n := by
  intro d hd i j hi hj hni hnj ei ej
  have old {l : ℕ} (lt : l+d < n) (eq : Function.update a n v l = Function.update a n v (l+d)) :
      a l = a (l+d) := by
    simpa only [Function.update_of_ne (by omega : l≠n),Function.update_of_ne (by omega : l+d≠n)] using eq
  have new_eq {l : ℕ} (en : l+d=n) (eq : Function.update a n v l = Function.update a n v (l+d)) :
      a l = v := by
    simpa only [en,Function.update_self,Function.update_of_ne (by omega : l≠n)] using eq
  by_cases ui : i+d=n
  · by_cases uj : j+d=n
    · omega
    · exact False.elim (safe d i j hd hi hj ui (by omega) (new_eq ui ei) (old (by omega) ej))
  · by_cases uj : j+d=n
    · exact False.elim (safe d j i hd hj hi uj (by omega) (new_eq uj ej) (old (by omega) ei))
    · exact hg d hd i j hi hj hni hnj (old (by omega) ei) (old (by omega) ej)

private theorem fresh_excludes {a : ℕ → ℕ} {n j : ℕ}
    (hf : ((Finset.Icc 1 (n-1)).filter fun q => a q=a n).card=0)
    (hj : 1 ≤ j) (hlt : j < n) : a j ≠ a n := by
  intro he
  have hm : j ∈ (Finset.Icc 1 (n-1)).filter (fun q => a q=a n) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj,by omega⟩,he⟩
  have := Finset.card_pos.mpr ⟨j,hm⟩
  omega

/-- A newly introduced label is larger than every label at an earlier positive position. -/
private theorem earlier_lt_fresh {a : ℕ → ℕ} (ha : IsA337226 a) {i n : ℕ} (hi : 1 ≤ i) (hin : i < n)
    (hf : ((Finset.Icc 1 (n-1)).filter fun q => a q=a n).card=0) : a i < a n := by
  have ne := fresh_excludes hf hi hin
  by_contra h
  have bad := (ha i hi).2.2 (a n) (ha n (by omega)).1 (by omega)
  apply bad
  apply admissible_update (ha i hi).2.1
  intro d x y hd hx _ hxi _ hxv
  exact False.elim (fresh_excludes hf hx (by omega) hxv)

end OMA.S_oeis_a337226

namespace OMA.S_oeis_a337226
open Finset

/-- If a missing lag joins two first appearances, the first value must have
reappeared strictly between them. This supplies a smaller positive used lag. -/
theorem short_lag_of_fresh_overlap (a : ℕ → ℕ) (ha : IsA337226 a)
    (k N i : ℕ) (hk : 0 < k) (hi : 1 ≤ i) (hiN : i ≤ N)
    (hm : ∀ j, 1 ≤ j → j ≤ N → a j ≠ a (j+k))
    (fi : ((Icc 1 (i-1)).filter fun j => a j = a i).card = 0)
    (fn : ((Icc 1 (i+k-1)).filter fun j => a j = a (i+k)).card = 0) :
    ∃ d, 0 < d ∧ d < k ∧ a i = a (i+d) := by
  by_contra h
  have hn : ∀ d, 0 < d → d < k → a i ≠ a (i+d) := by
    intro d hd hdk he
    exact h ⟨d, hd, hdk, he⟩
  have lt := earlier_lt_fresh ha hi (by omega : i < i+k) fn
  apply (ha (i+k) (by omega)).2.2 (a i) (ha i hi).1 lt
  apply admissible_update (ha (i+k) (by omega)).2.1
  intro d x y hd hx hy hxn hyn hxv
  have eq : x = i := by
    by_cases bx : x < i
    · exact False.elim (fresh_excludes fi hx bx hxv)
    by_contra ne
    have ht := hn (x-i) (by omega) (by omega)
    rw [show i+(x-i)=x by omega] at ht
    exact ht hxv.symm
  have dd : d = k := by omega
  exact fun hyv => hm y hy (by omega) (by simpa only [dd] using hyv)

/-- Before the first realization of lag `k`, at most `k-1` pairs of first
appearances are separated by `k`. Each such pair forces a different smaller lag. -/
theorem fresh_overlap_card_bound (a : ℕ → ℕ) (ha : IsA337226 a)
    (k N : ℕ) (hk : 0 < k)
    (hm : ∀ j, 1 ≤ j → j ≤ N → a j ≠ a (j+k)) :
    ((Icc 1 N).filter (fun i =>
      ((Icc 1 (i-1)).filter (fun j => a j = a i)).card = 0 ∧
      ((Icc 1 (i+k-1)).filter (fun j => a j = a (i+k))).card = 0)).card ≤ k-1 := by
  classical
  let B := (Icc 1 N).filter (fun i =>
      ((Icc 1 (i-1)).filter (fun j => a j = a i)).card = 0 ∧
      ((Icc 1 (i+k-1)).filter (fun j => a j = a (i+k))).card = 0)
  let D := Icc 1 (k-1)
  have hw (i : B) : ∃ d, d ∈ D ∧ a i = a (i+d) := by
    have h := mem_filter.mp i.property
    have hi := mem_Icc.mp h.1
    obtain ⟨d, hd, hdk, he⟩ := short_lag_of_fresh_overlap a ha k N i hk hi.1 hi.2 hm h.2.1 h.2.2
    exact ⟨d, mem_Icc.mpr ⟨by omega, by omega⟩, he⟩
  let f : B → D := fun i => ⟨(hw i).choose, (hw i).choose_spec.1⟩
  have he (i : B) : a i = a (i+(f i).val) := (hw i).choose_spec.2
  have hinj : Function.Injective f := by
    intro i j hij
    apply Subtype.ext
    have hi := (mem_Icc.mp (mem_filter.mp i.property).1).1
    have hj := (mem_Icc.mp (mem_filter.mp j.property).1).1
    have hd := (mem_Icc.mp (f i).property).1
    have heq : (f i).val = (f j).val := congrArg Subtype.val hij
    exact unique_gap ha (by omega) hi hj (he i) (by simpa only [heq] using he j)
  have hc : B.card ≤ D.card := Finset.card_le_card_of_injective hinj
  simpa only [D, Nat.card_Icc, Nat.add_sub_cancel] using hc

end OMA.S_oeis_a337226

namespace OMA.S_oeis_a337226
open Finset

/-- The rank charges remain effective after translating all denominators.
The translation is what makes the eventual witness bound linear in the gap. -/
theorem shifted_first_occurrence_bound (a : ℕ → ℕ) (N q : ℕ) (hN : GoodUpTo a N) :
    (∑ i ∈ Icc 1 N, (1:ℝ)/(i+2*q:ℕ)) ≤
      (53/40:ℝ)*(∑ i ∈ (Icc 1 N).filter (fun j => (prev a j).card = 0), (1:ℝ)/(i+q:ℕ)) +
      (19/72:ℝ)*(∑ i ∈ Icc 1 N, (1:ℝ)/(i+q:ℕ)) := by
  apply shifted_harmonic_aggregation
  · intro t ht
    exact shifted_local_weight a q t (mem_Icc.mp ht).1
  · exact shifted_lag_reciprocal_bound a N q hN

/-- In any finite prefix with unique monochromatic gaps, the first occurrences
contribute at least five ninths of the harmonic sum. -/
theorem first_occurrence_bound (a : ℕ → ℕ) (N : ℕ) (hN : GoodUpTo a N) :
    (5/9:ℝ) * (∑ t ∈ Icc 1 N, (1:ℝ)/t) ≤
      ∑ i ∈ (Icc 1 N).filter (fun j => (prev a j).card = 0), (1:ℝ)/i := by
  have h := shifted_first_occurrence_bound a N 0 hN
  simp only [mul_zero, Nat.add_zero] at h
  linarith

/-- For any fixed displacement, the simultaneous first appearances have lower
logarithmic density at least one ninth, with an explicit finite error. -/
theorem first_occurrence_pairs (a : ℕ → ℕ) (N k : ℕ) (hN : GoodUpTo a N) :
    (1/9:ℝ)*(∑ i ∈ Icc 1 N, (1:ℝ)/i) ≤
      (∑ i ∈ (Icc 1 N).filter (fun i => (prev a i).card = 0 ∧ (prev a (i+k)).card = 0), (1:ℝ)/i) +
      (∑ i ∈ (Icc 1 k).filter (fun j => (prev a j).card = 0), (1:ℝ)/i) := by
  have both := OMA.A337226.shifted_overlap (fun j => (prev a j).card = 0) 0 k N
  simp only [Nat.add_zero] at both
  linarith [first_occurrence_bound a N hN]

/-- This estimate counts actual positions. For each k ≤ m, more than m fresh
pairs of separation k start among the first 1,048,560 m positions. -/
theorem many_first_pairs (a : ℕ → ℕ) (m k : ℕ) (hm : 0 < m) (hk : k ≤ m)
    (hN : GoodUpTo a (1048560*m)) :
    m < ((Icc 1 (1048560*m)).filter (fun i => (prev a i).card = 0 ∧ (prev a (i+k)).card = 0)).card := by
  classical
  let N := 1048560*m
  let q := 16*m
  let F := fun i => (prev a i).card = 0
  let R := (Icc 1 N).filter (fun i => F i ∧ F (i+k))
  let H : ℝ := ∑ i ∈ Icc 1 N, (1:ℝ)/(i+q:ℕ)
  let J : ℝ := ∑ i ∈ Icc 1 N, (1:ℝ)/(i+2*q:ℕ)
  let D : ℝ := ∑ i ∈ Icc 1 q, (1:ℝ)/(i+q:ℕ)
  let T : ℝ := ∑ i ∈ (Icc 1 N).filter F, (1:ℝ)/(i+q:ℕ)
  let I : ℝ := ∑ i ∈ R, (1:ℝ)/(i+q:ℕ)
  let E : ℝ := ∑ i ∈ (Icc 1 k).filter F, (1:ℝ)/(i+q:ℕ)
  by_contra! hr
  have hp : ((Icc 1 k).filter F).card ≤ m := by
    calc
      _ ≤ (Icc 1 k).card := card_filter_le _ _
      _ ≤ m := by simpa [Nat.card_Icc] using hk
  have hi : I ≤ 1/16 := shifted_weight_card_bound R hm hr
  have he : E ≤ 1/16 := shifted_weight_card_bound _ hm hp
  have hd : D ≤ 71/100 := OMA.A337226.shifted_harmonic_upper m hm
  have hl : 1084/100 ≤ H := OMA.A337226.shifted_harmonic_lower m hm
  have hfirst : J ≤ (53/40)*T + (19/72)*H := shifted_first_occurrence_bound a N q hN
  have hshift : H ≤ J+D := OMA.A337226.shifted_telescope q N
  have hpair : 2*T ≤ H+I+E := OMA.A337226.shifted_overlap F q k N
  linarith

/-- The unique match of positive lag k starts by 1,048,560 k. -/
theorem bounded_gap (a : ℕ → ℕ) (ha : IsA337226 a) (k : ℕ) (hk : 0 < k) :
    ∃ j, 1 ≤ j ∧ j ≤ 1048560*k ∧ a j = a (j+k) := by
  classical
  by_contra h
  have miss : ∀ j, 1 ≤ j → j ≤ 1048560*k → a j ≠ a (j+k) :=
    fun j hj hjN he => h ⟨j,hj,hjN,he⟩
  have many := many_first_pairs a k k hk le_rfl (ha _ (by omega)).2.1
  have few := fresh_overlap_card_bound a ha k (1048560*k) hk miss
  change ((Icc 1 (1048560*k)).filter
    (fun i => (prev a i).card = 0 ∧ (prev a (i+k)).card = 0)).card ≤ k-1 at few
  omega

end OMA.S_oeis_a337226

theorem OMA.solution : type_of% @OMA.S_oeis_a337226.main := by
  intro a ha k hk
  obtain ⟨j,hj,_,he⟩ := OMA.S_oeis_a337226.bounded_gap a ha k hk
  refine ⟨j, ⟨hj,he⟩, ?_⟩
  rintro i ⟨hi,hi'⟩
  exact (ha (i+j+k) (by omega)).2.1 k hk i j hi hj (by omega) (by omega) hi' he
