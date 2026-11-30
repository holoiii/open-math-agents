import algebra.curvature.GeometryFree
import algebra.curvature.Ideal
import algebra.curvature.Interval

namespace NearFan
open AssociaCurvature

theorem all_curvature (p q k : ℕ) (hp : 0<p) (hq : 0<q) (hs : 4≤p+q) (hk : k<p+q) :
    curv (p+q+1:ℕ) k (N (p+q+4) (p+2) k) (N (p+q+4) (p+2) (k+1)) (N (p+q+4) (p+2) (k+2))≤0 := by
  rw [Series.near_curvature p q k hp hq hk,Series.ideal_coeff p q k (by omega)]
  exact full_curvature_sign p q k hp hq hs hk

private theorem Fzero (n : ℕ) : F n 0=1 := by
  by_cases h:n≤2
  · simp [F,h]
  · simp [F,h,Nat.div_self (show 0<n-2 by omega)]

theorem interior_lc (p q : ℕ) (hp : 0<p) (hq : 0<q) (hs : 4≤p+q)
    (last : 0 ≤ N (p+q+4) (p+2) (p+q+1)) {k : ℕ} (hk : 1≤k) (he : k≤p+q) :
    N (p+q+4) (p+2) (k-1)*N (p+q+4) (p+2) (k+1) ≤ N (p+q+4) (p+2) k^2 := by
  let f (j:ℕ) : ℚ := N (p+q+4) (p+2) j
  have h0 : 0 ≤ f 0 := by simp [f,N,shift,Fzero]
  have hn : 0 ≤ f (p+q+1) := by dsimp [f]; exact_mod_cast last
  have c := (interval_lc f (p+q+1) (p+q+1) (by omega) h0 hn
    (fun j hj => all_curvature p q j hp hq hs (by omega))).2 (k-1) (by omega)
  rw [show k-1+1=k by omega,show k-1+2=k+1 by omega] at c
  dsimp only [f] at c
  exact_mod_cast c

#print axioms all_curvature
#print axioms interior_lc
end NearFan
