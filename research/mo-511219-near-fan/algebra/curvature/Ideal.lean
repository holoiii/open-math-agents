import algebra.curvature.Finite
import algebra.curvature.Extract

namespace NearFan.Series
open scoped PowerSeries
open Finset PowerSeries

private theorem factor_D (s c : ℕ) (f : PS) :
    D s (f*J (s+c)) = ((1-X)*derivative ℚ f+(c:PS)*f)*J (s+c) := by
  have ee := D_J (s+c)
  simp [D] at ee
  simp [D,Derivation.leibniz,smul_eq_mul]
  linear_combination f*ee

private noncomputable def poly : PS := -4*X^5+8*X^4-5*X^3+X^2-2*X+1
private noncomputable def poly1 : PS := 12*X^5-36*X^4+37*X^3-15*X^2
private noncomputable def poly2 : PS := -48*X^5+168*X^4-218*X^3+126*X^2-30*X

set_option maxRecDepth 4096 in
private theorem poly_first : (1-X)*derivative ℚ poly+2*poly=poly1 := by
  unfold poly poly1
  have hz (n:ℕ) : derivative ℚ (n:PS)=0 := (derivative ℚ).map_natCast n
  have h4 : derivative ℚ (4:PS)=0 := hz 4
  have h8 : derivative ℚ (8:PS)=0 := hz 8
  have h5 : derivative ℚ (5:PS)=0 := hz 5
  have h2 : derivative ℚ (2:PS)=0 := hz 2
  simp [Derivation.leibniz,smul_eq_mul,h4,h8,h5,h2]; ring

private theorem poly_second : (1-X)*derivative ℚ poly1+poly1=poly2 := by
  unfold poly1 poly2
  have hz (n:ℕ) : derivative ℚ (n:PS)=0 := (derivative ℚ).map_natCast n
  have ha : derivative ℚ (12:PS)=0 := hz 12
  have hb : derivative ℚ (36:PS)=0 := hz 36
  have hc : derivative ℚ (37:PS)=0 := hz 37
  have hd : derivative ℚ (15:PS)=0 := hz 15
  simp [Derivation.leibniz,smul_eq_mul,ha,hb,hc,hd]; ring

private theorem ideal_form (p q : ℕ) : ideal p q = poly*J (p+q+3) := by
  unfold ideal I poly
  have hj := J_shift (p+q+2) 1
  simp only [pow_one] at hj
  have hj' : J (p+1)*J (q+1)=J (p+q+2) := by rw [←J_add]; congr 1; omega
  rw [show ((1-2*X)*J (p+1))*((1-2*X)*J (q+1))=(1-2*X)^2*(J (p+1)*J (q+1)) by ring,hj',←hj]
  ring

theorem ideal_coeff (p q k : ℕ) (hs : 0 < p+q) :
    coeff k (D (p+q+2) (D (p+q+1) (ideal p q))) = AssociaCurvature.idealCurvature (p+q) k := by
  let s := p+q
  change coeff k (D (s+2) (D (s+1) (ideal p q)))=AssociaCurvature.idealCurvature s k
  have h₁ : D (s+1) (poly*J (s+3))=poly1*J (s+3) := by rw [factor_D (s+1) 2 poly,show ((2:ℕ):PS)=2 by norm_num,poly_first]
  have h₂ : D (s+2) (poly1*J (s+3))=poly2*J (s+3) := by rw [factor_D (s+2) 1 poly1,show ((1:ℕ):PS)=1 by norm_num,one_mul,poly_second]
  rw [ideal_form,show p+q+3=s+3 by rfl,h₁,h₂]
  have hshift (e : ℕ) (he:e ≤ s+3) : J (s+3-e)=(1-X)^e*J (s+3) := by simpa [Nat.sub_add_cancel he] using (J_shift (s+3-e) e).symm
  have E : poly2*J (s+3) = term (-2) 1 (J (s+3)+J (s+2)+J (s+1)+C 12*(C 2*J (s-1)-J s)) := by
    rw [show s+2=s+3-1 by omega,show s+1=s+3-2 by omega,show s-1=s+3-4 by omega,hshift 1 (by omega),hshift 2 (by omega),hshift 4 (by dsimp [s] at *; omega)]
    have e3 : J s=(1-X)^3*J (s+3) := by simpa using hshift 3 (by omega)
    rw [e3]
    simp only [term,map_neg,map_ofNat,pow_one,poly2]; ring
  rw [E,←coeffZ_nat]; simp [AssociaCurvature.idealCurvature]

end NearFan.Series
