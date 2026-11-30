import algebra.Core

namespace NearFan
open Finset

theorem w_vanish {p q i : ℕ} {k : ℤ} (h : k < i) : w p q k i = 0 := by
  simp [w,gZ,show k-(i:ℤ)<0 by omega]

private theorem horizontal (p q : ℕ) (k : ℤ) (i : ℕ) (hp : 0<p) (hq : 0<q) :
    ((i:ℚ)+1)*((q:ℚ)+k-(i+1))*w p q k (i+1) = ((p:ℚ)+i)*(k-i)*w p q k i := by
  have h₁ := g_step p i hp
  have h₂ := gZ_step q (k - (i+1:ℕ)) hq
  rw [show k-(↑(i+1):ℤ)+1=k-i by omega] at h₂
  push_cast at h₂
  unfold w
  calc
    _ = (((i:ℚ)+1)*g p (i+1)) * (((q:ℚ)+k-(i+1))*gZ q (k-(i+1:ℕ))) := by ring
    _ = (((p:ℚ)+i)*g p i) * ((k-i)*gZ q (k-i)) := by rw [h₁]; congr 1; push_cast; linear_combination -h₂
    _ = _ := by ring

private theorem telescope (f : ℕ → ℚ) (n : ℕ) : ∑ r ∈ range n,(f (r+1)-f r) = f n-f 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih]; ring

theorem tail_moment (p q : ℕ) (k : ℤ) (hp : 0<p) (hq : 0<q) :
    ((p:ℚ)+q)*tailMoment p q k = (p:ℚ)*k*tail p q k + p*(q+k-p)*w p q k p := by
  let f (r : ℕ) := ((p+r:ℕ):ℚ)*((q:ℚ)+k-(p+r))*w p q k (p+r)
  have hf (r : ℕ) : f (r+1)-f r = ((p:ℚ)*k-(p+q)*(p+r))*w p q k (p+r) := by
    dsimp only [f]
    rw [←Nat.add_assoc]
    push_cast
    have h := horizontal p q k (p+r) hp hq
    push_cast at h
    linear_combination h
  have ht := telescope f (k.toNat+1)
  simp_rw [hf] at ht
  have hz : w p q k (p+(k.toNat+1))=0 := w_vanish (by omega)
  simp [f,hz] at ht
  unfold tailMoment tail
  simp only [←mul_sum, sub_mul,Finset.sum_sub_distrib] at ht
  rw [mul_sum, mul_sum]
  calc
    _ = ∑ r ∈ range (k.toNat+1), ((p:ℚ)+q)*(p+r)*w p q k (p+r) := by apply sum_congr rfl; intro r hr; push_cast; ring
    _ = _ := by simp only [←mul_sum] at *; linarith

private theorem vertical (p q : ℕ) (k : ℤ) (i : ℕ) (hp : 0<p) (hq : 0<q) :
    ((p:ℚ)+q+k-1)*w p q (k-1) i = ((i:ℚ)+1)*w p q k (i+1)+(k-i)*w p q k i := by
  have h₁ := g_step p i hp
  have h₂ := gZ_step q (k-1-i) hq
  rw [show k-1-i+1=k-i by omega] at h₂
  push_cast at h₂
  unfold w
  rw [show k-↑(i+1:ℕ)=k-1-i by omega]
  linear_combination -(gZ q (k-1-i))*h₁ - (g p i)*h₂

private theorem tail_cap (p q : ℕ) (k : ℤ) (n : ℕ) (h : k.toNat+1≤n) :
    tail p q k = ∑ r ∈ range n,w p q k (p+r) := by
  unfold tail
  apply sum_subset (range_mono h)
  intro r _ hr
  apply w_vanish
  simp only [mem_range,not_lt] at hr
  omega

theorem tail_step (p q : ℕ) (k : ℤ) (hp : 0<p) (hq : 0<q) :
    ((p:ℚ)+q+k-1)*tail p q (k-1) = k*tail p q k - p*w p q k p := by
  let f (r : ℕ) := ((p+r:ℕ):ℚ)*w p q k (p+r)
  have hf (r : ℕ) : f (r+1)-f r = ((p:ℚ)+q+k-1)*w p q (k-1) (p+r)-k*w p q k (p+r) := by
    dsimp only [f]
    rw [←Nat.add_assoc]
    push_cast
    have h := vertical p q k (p+r) hp hq
    push_cast at h
    linear_combination -h
  have ht := telescope f (k.toNat+1)
  simp_rw [hf] at ht
  have hz : w p q k (p+(k.toNat+1))=0 := w_vanish (by omega)
  simp [f,hz] at ht
  rw [tail_cap p q (k-1) (k.toNat+1) (by omega),tail]
  simp only [←mul_sum] at ht
  linarith

end NearFan
