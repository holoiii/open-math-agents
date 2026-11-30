import algebra.Edge

namespace NearFan
open Finset

theorem P_two (v k : ℕ) : P v 2 k = F (v-2) k := by
  unfold P
  rw [Finset.sum_eq_single 0]
  · simp [show F 2 0=1 by decide]
  · intro i _ hi
    simp [show F 2 i=0 by simp [F,hi]]
  · simp

theorem P_reflect {v j : ℕ} (hj : j ≤ v) (k : ℕ) : P v (v-j) k = P v j k := by
  unfold P
  rw [Nat.sub_sub_self hj]
  rw [←Finset.sum_range_reflect (f:=fun i => F j i * F (v-j) (k-i)) (k+1)]
  apply sum_congr rfl
  intro i hi
  have h : i ≤ k := by simpa using mem_range.mp hi
  rw [show k+1-1-i=k-i by omega,Nat.sub_sub_self h]
  ring

theorem N_reflect {v j : ℕ} (hj : j ≤ v) (k : ℕ) : N v (v-j) k = N v j k := by
  unfold N shift
  simp only [P_reflect hj]

private theorem F_out {v k : ℕ} (hk : v-2<k) : F v k=0 := by
  unfold F
  split_ifs <;> omega

theorem N_out {v j k : ℕ} (hj : 2≤j) (he : j+2≤v) (ho : v-2<k) : N v j k=0 := by
  have ff {u l : ℕ} (hu : 3≤u) (hl : u-3<l) : F u l=0 := by
    simp [F,show ¬u≤2 by omega,show ¬l≤u-3 by omega]
  have pp (l : ℕ) (hl : v-4<l) : P v j l=0 := by
    apply sum_eq_zero
    intro i _
    by_cases h : j - 2 < i
    · rw [F_out h,zero_mul]
    · rw [F_out (show v-j-2<l-i by omega),mul_zero]
  unfold N shift
  rw [if_pos (show 1≤k by omega),if_pos (show 1≤k by omega),if_pos (show 2≤k by omega),
    if_pos (show 1≤k by omega),if_pos (show 2≤k by omega)]
  rw [ff (by omega) (by omega),ff (by omega) (by omega),ff (by omega) (by omega),
    ff (by omega) (by omega),pp _ (by omega),pp _ (by omega)]
  ring

private theorem g_dim (p k : ℕ) (hp : 0<p) : (p:ℚ)*g (p+1) k = ((p:ℚ)+k)*g p k := by
  have h:= Nat.choose_succ_right_eq (p+k) k
  rw [show p+k-k=p by omega] at h
  rw [←g_step p k hp]
  simp only [g,Nat.multichoose_eq,show p+1+k-1=p+k by omega,show p+(k+1)-1=p+k by omega]
  exact_mod_cast (by simpa [Nat.mul_comm] using h.symm :
      p*(p+k).choose k = (k+1)*(p+k).choose (k+1))

def rising (x : ℚ) : ℕ → ℚ
  | 0 => 1
  | r+1 => rising x r * (x+r)

private theorem rising_add (x : ℚ) (h b : ℕ) :
    rising x (h+b) = rising x h * rising (x+h) b := by
  induction b with
  | zero => simp [rising]
  | succ b ih =>
    rw [Nat.add_succ,rising,ih,rising,Nat.cast_add]
    ring

private theorem shifted_row {p t : ℕ} (hp : 0<p) (h b : ℕ) :
    rising p h * rising ((t:ℚ)+1) b * g (p+h) (t+b) =
      rising ((p:ℚ)+t) (h+b)*g p t := by
  induction h with
  | zero =>
    simp only [rising,Nat.add_zero,zero_add,one_mul]
    induction b with
    | zero => simp [rising]
    | succ b ih =>
      rw [rising,rising,Nat.add_succ]
      have step:=g_step p (t+b) hp
      push_cast at step
      linear_combination (rising ((t:ℚ)+1) b)*step + ((p:ℚ)+t+b)*ih
  | succ h ih =>
    rw [rising,Nat.succ_add,rising,Nat.add_succ]
    have st:=g_dim (p+h) (t+b) (by omega)
    push_cast at st ⊢
    linear_combination (rising p h)*(rising ((t:ℚ)+1) b)*st+((p:ℚ)+t+h+b)*ih

def edgeScale (p t : ℕ) : ℚ := rising p 3 * rising ((t:ℚ)+1) 4

theorem edgeScale_pos {p t : ℕ} (hp : 0<p) : 0 < edgeScale p t := by
  have positive : (0:ℚ)<p := by exact_mod_cast hp
  dsimp [edgeScale,rising]
  positivity

/-- All fifteen coefficients needed for three neighboring edge shells share
one positive scale and one common baseline g(p,t). -/
theorem edge_cell {p t : ℕ} (hp : 0<p) {h b : ℕ} (hh : h≤2) (hb : b≤4) :
    edgeScale p t * (F (p+h+2) (t+b) : ℚ) =
      max 0 ((p:ℚ)+h-t-b) * rising ((p:ℚ)+t) (h+b) *
      rising ((p:ℚ)+h+1) (2-h) * rising ((t:ℚ)+b+1) (4-b) * g p t := by
  have t1 : rising (p:ℚ) 3 = rising p h * ((p:ℚ)+h) * rising ((p:ℚ)+h+1) (2-h) := by
    calc
      _ = rising (p:ℚ) ((h+1)+(2-h)) := by congr 1; omega
      _ = _ := by rw [rising_add,rising,Nat.cast_add,Nat.cast_one]; rw [add_assoc]
  have t2 : rising ((t:ℚ)+1) 4 = rising ((t:ℚ)+1) b * rising ((t:ℚ)+b+1) (4-b) := by
    calc
      _ = rising ((t:ℚ)+1) (b+(4-b)) := by congr 1; omega
      _ = _ := by rw [rising_add]; congr 2; ring
  have z:=shifted_row (t:=t) hp h b
  have f : ((p:ℚ)+h)*(F (p+h+2) (t+b):ℚ) =
      max 0 ((p:ℚ)+h-t-b)*g (p+h) (t+b) := by
    rw [F_row (by omega)]
    have pos : 0<((p:ℚ)+h) := by exact_mod_cast (show 0<p+h by omega)
    push_cast
    by_cases pos' : (t:ℚ)+b ≤ p+h
    · rw [max_eq_right (by apply sub_nonneg.mpr; exact (div_le_one pos).mpr pos'),
        max_eq_right (by linarith)]
      field_simp
      ring
    · rw [max_eq_left (by apply sub_nonpos.mpr; exact (one_le_div pos).mpr (by linarith)),
        max_eq_left (by linarith)]
      ring
  unfold edgeScale
  rw [t1,t2]
  calc
    _ = (rising p h*rising ((t:ℚ)+1) b) * (((p:ℚ)+h)*(F (p+h+2) (t+b):ℚ)) *
        rising ((p:ℚ)+h+1) (2-h)*rising ((t:ℚ)+b+1) (4-b) := by ring
    _ = _ := by
      rw [f]
      linear_combination (max 0 ((p:ℚ)+h-t-b))*rising ((p:ℚ)+h+1) (2-h)*rising ((t:ℚ)+b+1) (4-b)*z

end NearFan
