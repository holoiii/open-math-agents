import algebra.curvature.Boundary

namespace AssociaCurvature
open NearFan

private theorem g_pos {s : ℕ} (hs : 0 < s) (k : ℕ) : 0 < g s k := by
  simp only [g,Nat.multichoose_eq]
  exact_mod_cast Nat.choose_pos (by omega : k ≤ s+k-1)

theorem g_param {s : ℕ} (hs : 0 < s) (k : ℕ) :
    (s:ℚ)*g (s+1) k = (s+k)*g s k := by
  have h := Nat.choose_mul_succ_eq (s+k-1) k
  have a : s+k-1+1=s+k := by omega
  rw [a, show s+k-k=s by omega] at h
  simp only [g,Nat.multichoose_eq]
  rw [show s+1+k-1=s+k by omega]
  exact_mod_cast (by simpa [Nat.mul_comm] using h.symm :
    s*(s+k).choose k = (s+k)*(s+k-1).choose k)

theorem g_cross {s : ℕ} (hs : 0 < s) (k : ℕ) :
    (s:ℚ)*gZ (s+1) ((k:ℤ)-1) = k*g s k := by
  cases k with
  | zero => simp [gZ]
  | succ k =>
    rw [show ((k+1:ℕ):ℤ)-1=k by omega, gZ_nat, g_param hs k]
    simpa using (g_step s k hs).symm

def baseFactor (s k : ℚ) : ℚ :=
  (s+k)*(s+k+1)*(s+k+2)/(s*(s+1)*(s+2))-8+12*(s-1)/(s+k-1)

def idealFactor (s k : ℚ) : ℚ :=
  k/s*((s+k)*(s+k+1)/((s+1)*(s+2))+(s+k)/(s+1)+1)
  +12*(2*k*(s-1)/((s+k-1)*(s+k-2))-k/(s+k-1))

theorem tailBulk_eq {s k : ℚ} (hs : 4 ≤ s) (hk : 0 ≤ k) :
    tailBulk s k = baseFactor s k - idealFactor s k := by
  have ha : 0 < s := by linarith
  have hb : 0 < s+k-1 := by linarith
  have hc : 0 < s+k-2 := by linarith
  unfold tailBulk idealFactor baseFactor
  field_simp
  ring

theorem idealFactor_bound (s k : ℕ) (hs : 4 ≤ s) (hk : k < s) :
    2*(k:ℚ)/s ≤ idealFactor s k := by
  have sp : (4:ℚ) ≤ s := by exact_mod_cast hs
  have kp : (k:ℚ)+1 ≤ s := by exact_mod_cast hk
  by_cases h0 : k=0
  · simp [h0,idealFactor]
  have kp0 : (1:ℚ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have sos : 0 < (s:ℚ) := by linarith
  have e : 0 < (s:ℚ)+k-1 := by linarith
  have f : 0 < (s:ℚ)+k-2 := by linarith
  have a : 1 ≤ ((s:ℚ)+k)/(s+1) := (one_le_div (by positivity)).2 (by linarith)
  have b : 0 ≤ ((s:ℚ)+k)*(s+k+1)/((s+1)*(s+2)) := by positivity
  have c : (k:ℚ)/(s+k-1) ≤ 2*k*(s-1)/((s+k-1)*(s+k-2)) := by
    apply (div_le_div_iff₀ e (mul_pos e f)).2
    have H := mul_nonneg (by positivity : 0 ≤ (k:ℚ)*((s:ℚ)+k-1)) (show 0 ≤ (s:ℚ)-k by linarith)
    linarith
  have m := mul_le_mul_of_nonneg_left (show (2:ℚ) ≤ ((s:ℚ)+k)*(s+k+1)/((s+1)*(s+2))+
      (s+k)/(s+1)+1 by linarith) (by positivity : 0 ≤ (k:ℚ)/s)
  unfold idealFactor
  rw [show 2*(k:ℚ)/s=k/s*2 by ring]
  linarith

def baseCurvature (s k : ℕ) : ℚ := -2*(g (s+3) k-8*g s k+12*g (s-1) k)
def idealCurvature (s k : ℕ) : ℚ :=
  let h : ℤ := (k:ℤ)-1
  (-2)*(gZ (s+3) h+gZ (s+2) h+gZ (s+1) h+12*(2*gZ (s-1) h-gZ s h))

theorem basis_factors (s k : ℕ) (hs : 4 ≤ s) :
    baseCurvature s k = -2 * baseFactor s k * g s k ∧
    idealCurvature s k = -2 * idealFactor s k * g s k := by
  have hsp : 0 < s := by omega
  have sp : (4:ℚ) ≤ s := by exact_mod_cast hs
  have hn : 0 < s-1 := by omega
  have hp0 : (s:ℚ) ≠ 0 := by linarith
  have hkm : 0 < (s:ℚ)+k-2 := by have := Nat.cast_nonneg (α:=ℚ) k; linarith
  have hkm1 : 0 < (s:ℚ)+k-1 := by linarith
  have hsp1 : 0 < (s:ℚ)-1 := by linarith
  have hsp2 : 0 < (s:ℚ)-2 := by linarith
  have he1 : 0 < (s:ℚ)-1+k := by linarith
  have he2 : 0 < (s:ℚ)-2+k := by linarith
  have H (a : ℕ) (ha : 0 < a) : g (a+1) k = ((a:ℚ)+k)*g a k/a :=
    (eq_div_iff (by positivity)).2 (by rw [mul_comm, g_param ha k])
  have A1 := H s hsp
  have A2 := H (s+1) (by omega)
  have A3 := H (s+2) (by omega)
  have A0 := g_param hn k
  rw [show s-1+1=s by omega] at A0
  push_cast [show 1 ≤ s by omega] at A0 A1 A2 A3
  have sm (e : ℕ) (he : 0 < e) :
    gZ (e+1) ((k:ℤ)-1) = k*g e k / (e:ℚ) :=
    (eq_div_iff (by positivity)).2 (by rw [mul_comm, g_cross he k])
  have B1 := sm s hsp
  have B2 := sm (s+1) (by omega)
  have B3 := sm (s+2) (by omega)
  have B0 := sm (s-1) hn
  rw [show s-1+1=s by omega] at B0
  have Bm := sm (s-2) (by omega)
  rw [show s-2+1=s-1 by omega] at Bm
  have Am := g_param (s:=s-2) (by omega) k
  rw [show s-2+1=s-1 by omega] at Am
  push_cast [show 1 ≤ s by omega,show 2 ≤ s by omega] at B0 Bm B1 B2 B3 Am
  have E0 : g (s-1) k = ((s:ℚ)-1)*g s k/(s-1+k) :=
    (eq_div_iff (by linarith)).2 (by linarith only [A0])
  have Em : g (s-2) k = ((s:ℚ)-2)*g (s-1) k/(s-2+k) :=
    (eq_div_iff (by linarith)).2 (by linarith only [Am])
  constructor
  · unfold baseCurvature baseFactor
    rw [A3,A2,A1,E0]
    field_simp
    ring
  · unfold idealCurvature idealFactor
    dsimp only
    rw [B3,B2,B1,B0,Bm,Em,E0,A2,A1]
    field_simp
    ring
end AssociaCurvature
