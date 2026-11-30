import algebra.curvature.Boundary
import algebra.curvature.Tail

namespace AssociaCurvature
open NearFan

def splitEndpoint (p q k : ℕ) : ℚ :=
  if k < p then 0 else if q=1 then ((p:ℚ)+1)*(2*p+3)/(2*p-1) else endpoint p q k

def tailContribution (p q : ℕ) (k : ℤ) : ℚ :=
  tailRaw p q k (tail p q k) (tail p q (k-1)) (tail p q (k-2))
    (w p q k p) (w p q (k-1) p) (w p q (k-2) p)

theorem weight_inactive (p q i : ℕ) {k : ℤ} (h : k < i) : w p q k i = 0 := by
  simp [w, gZ,show k-(i:ℤ) < 0 by omega]

theorem tail_inactive (p q : ℕ) {k : ℤ} (h : k < p) : tail p q k = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  apply w_vanish
  omega

theorem above_cut (p q : ℕ) (hq : 0 < q) (k : ℤ) (i : ℕ) :
    ((q:ℚ)+k-i-1)*w p q (k-1) i = ((k:ℚ)-i)*w p q k i := by
  have he := gZ_step q (k-1-i) hq
  rw [show k-1-(i:ℤ)+1=k-i by omega] at he
  push_cast at he
  unfold w
  linear_combination -g p i*he

theorem eval_tail (p q k : ℕ) (hp : 0 < p) (hq : 0 < q) (hr : k < p+q)
    (hs : 4 ≤ p+q) :
    tailContribution p q k = tailBulk (p+q) k*tail p q k + splitEndpoint p q k*w p q k p := by
  have pc : (1:ℚ) ≤ p := by exact_mod_cast hp
  have qc : (1:ℚ) ≤ q := by exact_mod_cast hq
  have sc : (4:ℚ) ≤ p+q := by exact_mod_cast hs
  have rc : (k:ℚ)+1 ≤ p+q := by exact_mod_cast hr
  have k0 : (0:ℚ) ≤ k := by positivity
  unfold tailContribution
  by_cases hi : k < p
  · unfold tailRaw
    simp [splitEndpoint,hi,tail_inactive _ _ (show (k:ℤ) < p by omega),
      tail_inactive _ _ (show (k:ℤ)-1 < p by omega),tail_inactive _ _ (show (k:ℤ)-2 < p by omega),
      weight_inactive _ _ p (show (k:ℤ) < p by omega),weight_inactive _ _ p (show (k:ℤ)-1 < p by omega),
      weight_inactive _ _ p (show (k:ℤ)-2 < p by omega)]
  rw [splitEndpoint, if_neg hi]
  by_cases hq1 : q=1
  · subst q
    have hkp : k=p := by omega
    subst k
    have last : tail p 1 p=w p 1 p p := by
      unfold tail
      rw [Finset.sum_eq_single 0]
      · simp
      · intro i hi hz
        apply w_vanish
        omega
      · simp
    simp only [if_true, Int.cast_natCast, last, tail_inactive p 1 (show (p:ℤ)-1 < p by omega),
      tail_inactive p 1 (show (p:ℤ)-2 < p by omega),weight_inactive _ _ p (show (p:ℤ)-1 < p by omega),
      weight_inactive _ _ p (show (p:ℤ)-2 < p by omega),Nat.cast_one]
    exact tail_decompose_singular pc
  rw [if_neg hq1]
  push_cast
  have hq2 : (2:ℚ) ≤ q := by exact_mod_cast (show 2 ≤ q by omega)
  have kc : (p:ℚ) ≤ k := by exact_mod_cast (show p ≤ k by omega)
  apply tail_decompose (by linarith) (by linarith) (by linarith) (by linarith)
  · simpa using tail_step p q (k:ℤ) hp hq
  · have h := tail_step p q ((k:ℤ)-1) hp hq
    rw [show (k:ℤ)-1-1=k-2 by omega] at h
    push_cast at h
    linarith only [h]
  · simpa using above_cut p q hq k p
  · have h := above_cut p q hq ((k:ℤ)-1) p
    rw [show (k:ℤ)-1-1=k-2 by omega] at h
    push_cast at h
    linarith only [h]

theorem splitEndpoint_lower (p q k : ℕ) (hp : 0 < p) (hq : 0 < q) (hr : k < p+q) :
    -(max 0 (3-(p:ℚ))) ≤ splitEndpoint p q k := by
  have pc : (1:ℚ) ≤ p := by exact_mod_cast hp
  have qc : (1:ℚ) ≤ q := by exact_mod_cast hq
  have rc : (k:ℚ)+1 ≤ p+q := by exact_mod_cast hr
  unfold splitEndpoint
  split_ifs with h j
  · linarith [le_max_left (0:ℚ) (3-p)]
  · have hd : 0 < 2*(p:ℚ)-1 := by linarith
    have he : 0 ≤ ((p:ℚ)+1)*(2*p+3)/(2*p-1) := by positivity
    linarith [le_max_left (0:ℚ) (3-p)]
  · have hh : (p:ℚ) ≤ k := by exact_mod_cast (show p ≤ k by omega)
    have hq2 : (2:ℚ) ≤ q := by exact_mod_cast (show 2 ≤ q by omega)
    exact endpoint_lower pc qc hh rc (by linarith)

end AssociaCurvature
