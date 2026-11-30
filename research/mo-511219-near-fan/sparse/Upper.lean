import sparse.Compare

namespace AssociaSparse
open Finset

noncomputable def growth (d i : ℕ) : ℝ := 4092*i / ((d:ℝ)-i)

private theorem product_budget (f : ℕ → ℝ) (t : ℕ) (pos : ∀ i < t, 0 ≤ f i) :
    (∏ i ∈ range t, (1+f i)) * (1 - ∑ i ∈ range t, f i) ≤ 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    have prev (i) (hi : i<t) := pos i (by omega)
    have sumNon : 0 ≤ ∑ i ∈ range t, f i := sum_nonneg (fun i h => prev i (mem_range.mp h))
    have prodNon : 0 ≤ ∏ i ∈ range t, (1+f i) :=
      prod_nonneg (fun i h => by linarith [prev i (mem_range.mp h)])
    have ft := pos t (by omega)
    have m := mul_nonneg sumNon ft
    rw [prod_range_succ,sum_range_succ,mul_assoc]
    apply le_trans _ (ih prev)
    apply mul_le_mul_of_nonneg_left _ prodNon
    nlinarith [sq_nonneg (f t)]

private theorem preceding (d t : ℕ) (e : ℝ) (he : 0 ≤ e)
    (ratio : ∀ i < t, (d.choose i:ℝ) ≤ e * (d.choose (i+1):ℝ)) :
    (∑ i ∈ range (t+1), (d.choose i:ℝ))*(1-e) ≤ d.choose t := by
  induction t with
  | zero =>
    simp
    linarith
  | succ t ih =>
    rw [sum_range_succ,add_mul]
    have old := ih (fun i h => ratio i (by omega))
    have now := ratio t (by omega)
    linarith

theorem upper_shell (d k t s : ℕ) (ht : t ≤ k+1) (large : 100000*(k+1)^3 ≤ d)
    (upper : (s:ℝ) ≤ ∑ j ∈ range (t+1), (d.choose j:ℝ)*∏ i ∈ range j,(1+growth d i)) :
    (s:ℝ) ≤ (d.choose t:ℝ)*(1+shellError d k) := by
  let K := k+1
  let x : ℝ := (K:ℝ)^2/d
  have big : (100000:ℝ)*(K:ℝ)^3 ≤ (d:ℝ) := by exact_mod_cast large
  have K1 : (1:ℝ) ≤ K := by dsimp [K]; exact_mod_cast Nat.le_add_left 1 k
  have Kpos : 0 < (K:ℝ) := by linarith
  have dp : (0:ℝ) < d := lt_of_lt_of_le (by positivity) big
  have cubic : (K:ℝ) ≤ (K:ℝ)^3 := by
    have h := mul_nonneg (sub_nonneg.mpr K1) (sq_nonneg (K:ℝ))
    nlinarith [mul_nonneg (sub_nonneg.mpr K1) Kpos.le]
  have dk : 100000*(K:ℝ) ≤ d := by linarith
  have xx : 0 ≤ x := by dsimp [x];positivity
  have xmax : 100000*x ≤ 1 := by
    dsimp [x]
    rw [←mul_div_assoc,div_le_iff₀ dp,one_mul]
    nlinarith [mul_nonneg (sub_nonneg.mpr K1) (sq_nonneg (K:ℝ))]
  have htK : t ≤ K := ht
  have pot (j : ℕ) (hj : j ≤ K) :
      (∏ i ∈ range j,(1+growth d i))*(1-4200*x) ≤ 1 := by
    have pos (i : ℕ) (hi : i<j) : 0 ≤ growth d i := by
      have hiK : (i:ℝ) ≤ K := by exact_mod_cast (by omega : i ≤ K)
      unfold growth
      apply div_nonneg (by positivity) (by linarith)
    have stack := product_budget (growth d) j pos
    have one (i : ℕ) (hi : i<j) : growth d i ≤ 4200*(K:ℝ)/d := by
      have hiK : (i:ℝ) ≤ K := by exact_mod_cast (by omega : i ≤ K)
      have eq : (0:ℝ) < (d:ℝ)-i := by linarith
      unfold growth
      apply (div_le_div_iff₀ eq dp).mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr hiK) dp.le,
        mul_nonneg (show 0≤(d:ℝ)-100000*K by linarith) Kpos.le,
        mul_nonneg (sub_nonneg.mpr hiK) Kpos.le]
    have lim : (∑ i ∈ range j, growth d i) ≤ 4200*x := calc
      _ ≤ ∑ _i ∈ range j, 4200*(K:ℝ)/d := sum_le_sum (fun i h => one i (mem_range.mp h))
      _ = (j:ℝ)*(4200*(K:ℝ)/d) := by simp
      _ ≤ (K:ℝ)*(4200*(K:ℝ)/d) := mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (by positivity)
      _ = _ := by dsimp [x];ring
    have pp : 0 ≤ ∏ i ∈ range j,(1+growth d i) := prod_nonneg (fun i h => by linarith [pos i (mem_range.mp h)])
    exact (mul_le_mul_of_nonneg_left (by linarith) pp).trans stack
  have budget (i : ℕ) (hi : i<t) : (d.choose i:ℝ) ≤ (2*x) * (d.choose (i+1):ℝ) := by
    have hiK : (i:ℝ)+1 ≤ K := by exact_mod_cast (by omega : i+1 ≤ K)
    have hdK : K ≤ d := by exact_mod_cast (by linarith : (K:ℝ) ≤ d)
    have hid : i ≤ d := by omega
    have hn := Nat.choose_succ_right_eq d i
    have hreal : (d.choose (i+1):ℝ)*((i:ℝ)+1) = (d.choose i:ℝ)*((d:ℝ)-i) := by
      rw [← Nat.cast_sub hid];exact_mod_cast hn
    have den : 0 < (d:ℝ)-i := by linarith
    have frac : ((i:ℝ)+1)/((d:ℝ)-i) ≤ 2*x := by
      dsimp [x]
      rw [←mul_div_assoc,div_le_div_iff₀ den dp]
      have h := mul_nonneg (show 0≤(K:ℝ)-((i:ℝ)+1) by linarith) dp.le
      have h₁ := mul_nonneg (sub_nonneg.mpr K1) Kpos.le
      have h₂ := mul_nonneg (show 0≤(d:ℝ)-2*i by linarith) (sq_nonneg (K:ℝ))
      nlinarith [mul_nonneg h₁ dp.le]
    have rel : (d.choose i:ℝ) = (((i:ℝ)+1)/((d:ℝ)-i))*(d.choose (i+1):ℝ) := by
      field_simp;linarith
    rw [rel]
    exact mul_le_mul_of_nonneg_right frac (by positivity)
  have err : 0 < 1-4200*x := by linarith
  have err' : 0 < 1-2*x := by linarith
  have step : (s:ℝ)*(1-4200*x) ≤ ∑ i ∈ range (t+1), (d.choose i:ℝ) := calc
    _ ≤ _ := mul_le_mul_of_nonneg_right upper err.le
    _ ≤ _ := by
      rw [sum_mul]
      apply sum_le_sum
      intro j hj
      rw [mul_assoc]
      simpa using mul_le_mul_of_nonneg_left (pot j (by have := mem_range.mp hj;omega)) (show (0:ℝ) ≤ d.choose j by positivity)
  have bound := (mul_le_mul_of_nonneg_right step err'.le).trans
    (preceding d t (2*x) (by positivity) budget)
  have undo : 1 ≤ (1+5000*x)*(1-4200*x)*(1-2*x) := by
    have ll : 1-4202*x ≤ (1-4200*x)*(1-2*x) := by nlinarith [sq_nonneg x]
    have pos := mul_nonneg xx (show 0 ≤ 1-100000*x by linarith)
    have ll' := mul_le_mul_of_nonneg_left ll (show 0 ≤ 1+5000*x by linarith)
    nlinarith
  have s0 : 0 ≤ (s:ℝ) := by positivity
  have concl : (s:ℝ) ≤ (d.choose t:ℝ)*(1+5000*x) := calc
    _ ≤ (s:ℝ)*((1+5000*x)*(1-4200*x)*(1-2*x)) := by simpa using mul_le_mul_of_nonneg_left undo s0
    _ = ((s:ℝ)*(1-4200*x)*(1-2*x))*(1+5000*x) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right bound (by linarith)
  simpa only [K,x,shellError,Nat.cast_add,Nat.cast_one,mul_div_assoc] using concl

/-- The whole analytic argument, conditional only on the two
combinatorial estimates on shell counts. -/
theorem strict_of_counts (d k : ℕ) (s : ℕ → ℕ) (hk : 1 ≤ k) (large : 100000*(k+1)^3 ≤ d)
    (lower : d.choose k ≤ s k)
    (count : ∀ t ≤ k+1, (s t:ℝ) ≤ ∑ j ∈ range (t+1), (d.choose j:ℝ)*
      ∏ i ∈ range j,(1+growth d i)) :
    s (k-1)*s (k+1) < (s k)^2 := by
  apply strict_shell d k _ _ _ hk large
  · exact upper_shell _ _ _ _ (by omega) large (count _ (by omega))
  · exact upper_shell _ _ _ _ le_rfl large (count _ le_rfl)
  · have he : 0 ≤ shellError d k := by unfold shellError; positivity
    have h : (d.choose k:ℝ) ≤ s k := by exact_mod_cast lower
    nlinarith [mul_nonneg (show (0:ℝ) ≤ d.choose k by positivity) he]

end AssociaSparse
#print axioms AssociaSparse.strict_of_counts
