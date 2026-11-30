import algebra.curvature.Signs

namespace AssociaCurvature

/-- Half the curvature correction from the tail beginning in coordinate p. -/
def tailRaw (p q k T U V W X Y : ℚ) : ℚ :=
  p*(W-2*X)+(5-3*k/(p+q))*T-3*(q+k-p)/(p+q)*W
  +(-21+9*(k-1)/(p+q))*U+9*(q+k-1-p)/(p+q)*X
  +(18-6*(k-2)/(p+q))*V-6*(q+k-2-p)/(p+q)*Y

/-- Coefficient multiplying the surviving tail mass. -/
def tailBulk (s k : ℚ) : ℚ :=
  (5-3*k/s)+(-21+9*(k-1)/s)*(k/(s+k-1))+
  (18-6*(k-2)/s)*(k*(k-1)/((s+k-2)*(s+k-1)))

/-- Boundary correction in the ordinary (nonzero denominator) case. -/
def endpoint (p q k : ℚ) : ℚ :=
  ((p+q-k-1)/(q+k-p-1))*
    (p-3+24*p*(k+q-1)/((p+q+k-2)*(p+q+k-1)))

theorem tail_decompose {p q k T U V W X Y : ℚ} (hs : p+q ≠ 0)
    (hd : p+q+k-1 ≠ 0) (he : p+q+k-2 ≠ 0) (ho : q+k-p-1 ≠ 0)
    (hu : (p+q+k-1)*U=k*T-p*W) (hv : (p+q+k-2)*V=(k-1)*U-p*X)
    (hx : (q+k-p-1)*X=(k-p)*W) (hy : (q+k-p-2)*Y=(k-p-1)*X) :
    tailRaw p q k T U V W X Y = tailBulk (p+q) k*T+endpoint p q k*W := by
  have u := (eq_div_iff hd).2 (by simpa [mul_comm] using hu : U*(p+q+k-1)=k*T-p*W)
  have v := (eq_div_iff he).2 (by simpa [mul_comm] using hv : V*(p+q+k-2)=(k-1)*U-p*X)
  have x := (eq_div_iff ho).2 (by simpa [mul_comm] using hx : X*(q+k-p-1)=(k-p)*W)
  have y : 6*(q+k-2-p)/(p+q)*Y=6*((k-p-1)*X)/(p+q) := by
    rw [show q+k-2-p=q+k-p-2 by ring]
    rw [← hy]; ring
  unfold tailRaw tailBulk endpoint
  rw [y,v,u,x]
  field_simp
  ring

theorem tail_decompose_singular {p W : ℚ} (hp : 1 ≤ p) :
    tailRaw p 1 p W 0 0 W 0 0 =
      tailBulk (p+1) p*W + ((p+1)*(2*p+3)/(2*p-1))*W := by
  have h0 : p+1 ≠ 0 := by linarith
  have h1 : p+1+p-2 ≠ 0 := by linarith
  have h2 : p+1+p-1 ≠ 0 := by linarith
  have h3 : 2*p-1 ≠ 0 := by linarith
  unfold tailRaw tailBulk
  rw [show p+1+p-2=2*p-1 by ring, show p+1+p-1=2*p by ring]
  set u := 2*p-1 with hu
  set v := p+1 with hv
  set t := 2*p with ht
  have hu0 : u ≠ 0 := by dsimp [u]; linarith
  have hv0 : v ≠ 0 := by dsimp [v]; linarith
  have ht0 : t ≠ 0 := by dsimp [t]; linarith
  field_simp [hu0,hv0,ht0] 
  subst t v u
  ring

theorem endpoint_lower {p q k : ℚ} (hp : 1 ≤ p) (_hq : 1 ≤ q) (hk : p ≤ k)
    (hr : k+1 ≤ p+q) (ho : 0 < q+k-p-1) :
    -(max 0 (3-p)) ≤ endpoint p q k := by
  have h1 : 0 ≤ (p+q-k-1)/(q+k-p-1) := div_nonneg (by linarith) ho.le
  have h2 : (p+q-k-1)/(q+k-p-1) ≤ 1 := (div_le_one ho).2 (by linarith)
  have h3 : 0 < p+q+k-2 := by linarith
  have h4 : 0 < p+q+k-1 := by linarith
  have hkq : 0 ≤ k+q-1 := by linarith
  have hp0 : 0 ≤ p := by linarith
  have h5 : 0 ≤ 24*p*(k+q-1)/((p+q+k-2)*(p+q+k-1)) :=
    div_nonneg (by positivity) (mul_nonneg h3.le h4.le)
  have h6 := mul_nonneg h1 h5
  unfold endpoint
  rcases le_total 3 p with ha | ha
  · rw [max_eq_left (by linarith : 3-p ≤ 0)]
    have h7 := mul_nonneg h1 (show 0 ≤ p-3 by linarith)
    linarith
  · rw [max_eq_right (by linarith : 0 ≤ 3-p)]
    have h7 := mul_le_mul_of_nonpos_right h2 (show p-3 ≤ 0 by linarith)
    linarith

theorem endpoint_allowance {p q : ℕ} (hp : 0<p) (hq : 0<q) (hs : 4 ≤ p+q) :
    max 0 (3-(p:ℚ))+max 0 (3-(q:ℚ)) ≤ 2 := by
  have h1 : (1:ℚ) ≤ p := by exact_mod_cast hp
  have h2 : (1:ℚ) ≤ q := by exact_mod_cast hq
  have h3 : (4:ℚ) ≤ p+q := by exact_mod_cast hs
  cases le_total (3:ℚ) p with
  | inl h =>
    rw [max_eq_left (by linarith : 3-(p:ℚ) ≤ 0)]
    rw [zero_add]
    exact max_le (by norm_num) (by linarith)
  | inr h =>
    rw [max_eq_right (by linarith : 0 ≤ 3-(p:ℚ))]
    rcases le_total (3:ℚ) q with hq' | hq'
    · rw [max_eq_left (by linarith : 3-(q:ℚ) ≤ 0)]
      linarith
    · rw [max_eq_right (by linarith : 0 ≤ 3-(q:ℚ))]
      linarith

end AssociaCurvature
