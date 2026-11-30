import algebra.curvature.Finite
import algebra.curvature.Extract
import algebra.curvature.Endgame

namespace NearFan.Series
open Finset PowerSeries
open scoped PowerSeries

def Vanish (f : PS) (l : ℕ) : Prop := ∀ i ≤ l, coeff i f=0

private theorem E_low (p l : ℕ) (hp : 0<p) (hl : l≤p) : Vanish (E p) l := by
  intro i hi; simp only [E,coeff_mk]
  by_cases e:i=p
  · subst i; simp [show (p:ℚ)≠0 by exact_mod_cast hp.ne']
  · simp [show ¬p ≤ i by omega]

private theorem vanish_mul_left {f : PS} {l : ℕ} (hf : Vanish f l) (h : PS) : Vanish (h*f) l := by
  intro i hi
  rw [coeff_mul]
  apply sum_eq_zero
  rintro ⟨a,b⟩ hb
  have h' : a+b=i := mem_antidiagonal.mp hb
  rw [hf b (by omega),mul_zero]

private theorem E_prod_low (p q : ℕ) (hp : 0<p) (hq : 0<q) : Vanish (E p*E q) (p+q+1) := by
  intro i hi
  rw [coeff_mul]
  apply sum_eq_zero
  rintro ⟨a,b⟩ hb
  have H : a+b=i := mem_antidiagonal.mp hb
  by_cases h:a≤p
  · rw [E_low p p hp le_rfl a h,zero_mul]
  · rw [E_low q q hq le_rfl b (by omega),mul_zero]

private noncomputable def corr (p q : ℕ) : PS := (X*(1-X))*(E p*I q)

private theorem near_agrees (p q : ℕ) (hp : 0<p) (hq : 0<q) {t : ℕ} (ht : t ≤ p+q+1) :
    coeff t (near (p+q+4) (p+2)) = coeff t (ideal p q-corr p q-corr q p) := by
  have eq : near (p+q+4) (p+2) = ideal p q-corr p q-corr q p
      + X*E (p+q+2) + (1+X-2*X^2)*E (p+q+1) - (X*(1-X))*(E p*E q) := by
    unfold near ideal corr
    rw [show p+q+4-1=p+q+1+2 by omega,show p+q+4-(p+2)=q+2 by omega,
      fan_split p hp,fan_split q hq, fan_split (p+q+2) (by omega),fan_split (p+q+1) (by omega)]
    ring
  have h1 := vanish_mul_left (E_low (p+q+2) (p+q+1) (by omega) (by omega)) X t ht
  have h2 := vanish_mul_left (E_low (p+q+1) (p+q+1) (by omega) le_rfl) (1+X-2*X^2) t ht
  have h3 := vanish_mul_left (E_prod_low p q hp hq) (X*(1-X)) t ht
  rw [eq]; simp [h1,h2,h3]

private theorem curv_coeff (d k : ℕ) (f : PS) : coeff k (D (d+1) (D d f)) =
    AssociaCurvature.curv d k (coeff k f) (coeff (k+1) f) (coeff (k+2) f) := by
  simp only [D_coeff,AssociaCurvature.curv,Nat.cast_add,Nat.cast_one]; ring

/-- Exact finite normalized curvature before the final comparison, in terms of the two beta-binomial tails. -/
theorem near_curvature (p q k : ℕ) (hp : 0<p) (hq : 0<q) (hk : k<p+q) :
    AssociaCurvature.curv (p+q+1:ℕ) k (N (p+q+4) (p+2) k) (N (p+q+4) (p+2) (k+1))
      (N (p+q+4) (p+2) (k+2)) = coeff k (D (p+q+2) (D (p+q+1) (ideal p q)))
       -2*AssociaCurvature.tailContribution p q k - 2*AssociaCurvature.tailContribution q p k := by
  symm
  rw [←near_coeff,←near_coeff,←near_coeff,near_agrees p q hp hq (show k≤p+q+1 by omega),
    near_agrees p q hp hq (show k+1≤p+q+1 by omega),near_agrees p q hp hq (show k+2≤p+q+1 by omega),←curv_coeff]
  simp only [D_sub,map_sub,corr]
  rw [atom_raw p q k hp hq,show p+q+2=q+p+2 by omega,show p+q+1=q+p+1 by omega,atom_raw q p k hq hp]
  rfl

end NearFan.Series
