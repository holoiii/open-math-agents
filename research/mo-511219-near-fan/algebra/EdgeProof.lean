import algebra.EdgeRows

namespace NearFan

private def edgeNum (p t h b : ℕ) : ℚ :=
  max 0 ((p:ℚ)+h-t-b)*rising ((p:ℚ)+t) (h+b)*rising ((p:ℚ)+h+1) (2-h)*
    rising ((t:ℚ)+b+1) (4-b)

private def edgeTerm (p t h i b : ℕ) : ℚ :=
  if i≤b then edgeNum p t h (b-i) else 0

private def edgeValue (p t b : ℕ) : ℚ :=
  edgeTerm p t 2 1 b + edgeTerm p t 1 0 b + edgeTerm p t 1 1 b -
  2*edgeTerm p t 1 2 b - edgeTerm p t 0 1 b + edgeTerm p t 0 2 b

private theorem scaled0 {p : ℕ} (hp : 0<p) :
    edgeScale p 0*(N (p+4) 2 0:ℚ) = edgeValue p 0 0*g p 0 := by
  unfold edgeValue edgeTerm N shift
  simp only [P_two, show p+4-1=p+1+2 by omega, show p+4-2=p+0+2 by omega]
  norm_num
  have c10 : edgeScale p 0*(F (p+1+2) (0+0):ℚ)=edgeNum p 0 1 0*g p 0 := edge_cell (h:=1) (b:=0) hp (by decide) (by decide)
  simp only [g_zero,mul_one] at c10
  linear_combination (1)*c10

private theorem scaled1 {p : ℕ} (hp : 0<p) :
    edgeScale p 0*(N (p+4) 2 1:ℚ) = edgeValue p 0 1*g p 0 := by
  unfold edgeValue edgeTerm N shift
  simp only [P_two, show p+4-1=p+1+2 by omega, show p+4-2=p+0+2 by omega]
  norm_num
  have c20 : edgeScale p 0*(F (p+2+2) (0+0):ℚ)=edgeNum p 0 2 0*g p 0 := edge_cell (h:=2) (b:=0) hp (by decide) (by decide)
  have c11 : edgeScale p 0*(F (p+1+2) (0+1):ℚ)=edgeNum p 0 1 1*g p 0 := edge_cell (h:=1) (b:=1) hp (by decide) (by decide)
  have c10 : edgeScale p 0*(F (p+1+2) (0+0):ℚ)=edgeNum p 0 1 0*g p 0 := edge_cell (h:=1) (b:=0) hp (by decide) (by decide)
  have c00 : edgeScale p 0*(F (p+0+2) (0+0):ℚ)=edgeNum p 0 0 0*g p 0 := edge_cell (h:=0) (b:=0) hp (by decide) (by decide)
  simp only [g_zero,mul_one] at c20 c11 c10 c00
  linear_combination (1)*c20+(1)*c11+(1)*c10+(-1)*c00

private theorem scaled2 {p t : ℕ} (hp : 0<p) :
    edgeScale p t*(N (p+4) 2 (t+2):ℚ) = edgeValue p t 2*g p t := by
  unfold edgeValue edgeTerm N shift
  simp only [P_two, show p+4-1=p+1+2 by omega, show p+4-2=p+0+2 by omega]
  simp only [if_pos (show 1≤t+2 by omega),if_pos (show 2≤t+2 by omega),show t+2-1=t+1 by omega,show t+2-2=t+0 by omega]
  norm_num
  have c21 : edgeScale p t*(F (p+2+2) (t+1):ℚ)=edgeNum p t 2 1*g p t := edge_cell (h:=2) (b:=1) hp (by decide) (by decide)
  have c12 : edgeScale p t*(F (p+1+2) (t+2):ℚ)=edgeNum p t 1 2*g p t := edge_cell (h:=1) (b:=2) hp (by decide) (by decide)
  have c11 : edgeScale p t*(F (p+1+2) (t+1):ℚ)=edgeNum p t 1 1*g p t := edge_cell (h:=1) (b:=1) hp (by decide) (by decide)
  have c10 : edgeScale p t*(F (p+1+2) (t+0):ℚ)=edgeNum p t 1 0*g p t := edge_cell (h:=1) (b:=0) hp (by decide) (by decide)
  have c01 : edgeScale p t*(F (p+0+2) (t+1):ℚ)=edgeNum p t 0 1*g p t := edge_cell (h:=0) (b:=1) hp (by decide) (by decide)
  have c00 : edgeScale p t*(F (p+0+2) (t+0):ℚ)=edgeNum p t 0 0*g p t := edge_cell (h:=0) (b:=0) hp (by decide) (by decide)
  linear_combination (1)*c21+(1)*c12+(1)*c11+(-2)*c10+(-1)*c01+(1)*c00

private theorem scaled3 {p t : ℕ} (hp : 0<p) :
    edgeScale p t*(N (p+4) 2 (t+3):ℚ) = edgeValue p t 3*g p t := by
  unfold edgeValue edgeTerm N shift
  simp only [P_two, show p+4-1=p+1+2 by omega, show p+4-2=p+0+2 by omega]
  simp only [if_pos (show 1≤t+3 by omega),if_pos (show 2≤t+3 by omega),show t+3-1=t+2 by omega,show t+3-2=t+1 by omega]
  norm_num
  have c22 : edgeScale p t*(F (p+2+2) (t+2):ℚ)=edgeNum p t 2 2*g p t := edge_cell (h:=2) (b:=2) hp (by decide) (by decide)
  have c13 : edgeScale p t*(F (p+1+2) (t+3):ℚ)=edgeNum p t 1 3*g p t := edge_cell (h:=1) (b:=3) hp (by decide) (by decide)
  have c12 : edgeScale p t*(F (p+1+2) (t+2):ℚ)=edgeNum p t 1 2*g p t := edge_cell (h:=1) (b:=2) hp (by decide) (by decide)
  have c11 : edgeScale p t*(F (p+1+2) (t+1):ℚ)=edgeNum p t 1 1*g p t := edge_cell (h:=1) (b:=1) hp (by decide) (by decide)
  have c02 : edgeScale p t*(F (p+0+2) (t+2):ℚ)=edgeNum p t 0 2*g p t := edge_cell (h:=0) (b:=2) hp (by decide) (by decide)
  have c01 : edgeScale p t*(F (p+0+2) (t+1):ℚ)=edgeNum p t 0 1*g p t := edge_cell (h:=0) (b:=1) hp (by decide) (by decide)
  linear_combination (1)*c22+(1)*c13+(1)*c12+(-2)*c11+(-1)*c02+(1)*c01

private theorem scaled4 {p t : ℕ} (hp : 0<p) :
    edgeScale p t*(N (p+4) 2 (t+4):ℚ) = edgeValue p t 4*g p t := by
  unfold edgeValue edgeTerm N shift
  simp only [P_two, show p+4-1=p+1+2 by omega, show p+4-2=p+0+2 by omega]
  simp only [if_pos (show 1≤t+4 by omega),if_pos (show 2≤t+4 by omega),show t+4-1=t+3 by omega,show t+4-2=t+2 by omega]
  norm_num
  have c23 : edgeScale p t*(F (p+2+2) (t+3):ℚ)=edgeNum p t 2 3*g p t := edge_cell (h:=2) (b:=3) hp (by decide) (by decide)
  have c14 : edgeScale p t*(F (p+1+2) (t+4):ℚ)=edgeNum p t 1 4*g p t := edge_cell (h:=1) (b:=4) hp (by decide) (by decide)
  have c13 : edgeScale p t*(F (p+1+2) (t+3):ℚ)=edgeNum p t 1 3*g p t := edge_cell (h:=1) (b:=3) hp (by decide) (by decide)
  have c12 : edgeScale p t*(F (p+1+2) (t+2):ℚ)=edgeNum p t 1 2*g p t := edge_cell (h:=1) (b:=2) hp (by decide) (by decide)
  have c03 : edgeScale p t*(F (p+0+2) (t+3):ℚ)=edgeNum p t 0 3*g p t := edge_cell (h:=0) (b:=3) hp (by decide) (by decide)
  have c02 : edgeScale p t*(F (p+0+2) (t+2):ℚ)=edgeNum p t 0 2*g p t := edge_cell (h:=0) (b:=2) hp (by decide) (by decide)
  linear_combination (1)*c23+(1)*c14+(1)*c13+(-2)*c12+(-1)*c03+(1)*c02

private theorem deduce {D G z₀ z₁ z₂ v₀ v₁ v₂ : ℚ} (hd : 0<D)
    (a : D*z₀=v₀*G) (b : D*z₁=v₁*G) (c : D*z₂=v₂*G) (hv : 0≤v₁^2-v₀*v₂) :
    z₀*z₂≤z₁^2 := by
  apply le_of_mul_le_mul_left (a:=D^2) _ (sq_pos_of_pos hd)
  calc
    _ = (v₀*v₂)*G^2 := by calc
          D^2*(z₀*z₂) = (D*z₀)*(D*z₂) := by ring
          _ = _ := by rw [a,c];ring
    _ ≤ v₁^2*G^2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ = _ := by rw [←mul_pow,←b];ring

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem positive_inside (t y : ℕ) :
    0 ≤ (edgeValue (t+3+y) t 3)^2 - edgeValue (t+3+y) t 2 * edgeValue (t+3+y) t 4 := by
  have ht : (0:ℚ)≤t := by positivity
  have hy : (0:ℚ)≤y := by positivity
  have c00 : edgeNum (t+3+y) t 0 0 = ((t:ℚ) + 1)*((t:ℚ) + 2)*((t:ℚ) + 3)*((t:ℚ) + 4)*((y:ℚ) + 3)*((t:ℚ) + (y:ℚ) + 4)*((t:ℚ) + (y:ℚ) + 5) := by
    have cl : max 0 (((t+3+y:ℕ):ℚ)+(0:ℕ)-(t:ℕ)-(0:ℕ)) = (y:ℚ) + 3 := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]; ring
  have c01 : edgeNum (t+3+y) t 0 1 = ((t:ℚ) + 2)*((t:ℚ) + 3)*((t:ℚ) + 4)*((y:ℚ) + 2)*((t:ℚ) + (y:ℚ) + 4)*((t:ℚ) + (y:ℚ) + 5)*(2*(t:ℚ) + (y:ℚ) + 3) := by
    have cl : max 0 (((t+3+y:ℕ):ℚ)+(0:ℕ)-(t:ℕ)-(1:ℕ)) = (y:ℚ) + 2 := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]; ring
  have c02 : edgeNum (t+3+y) t 0 2 = ((t:ℚ) + 3)*((t:ℚ) + 4)*((y:ℚ) + 1)*((t:ℚ) + (y:ℚ) + 4)*((t:ℚ) + (y:ℚ) + 5)*(2*(t:ℚ) + (y:ℚ) + 3)*(2*(t:ℚ) + (y:ℚ) + 4) := by
    have cl : max 0 (((t+3+y:ℕ):ℚ)+(0:ℕ)-(t:ℕ)-(2:ℕ)) = (y:ℚ) + 1 := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]; ring
  have c03 : edgeNum (t+3+y) t 0 3 = (y:ℚ)*((t:ℚ) + 4)*((t:ℚ) + (y:ℚ) + 4)*((t:ℚ) + (y:ℚ) + 5)*(2*(t:ℚ) + (y:ℚ) + 3)*(2*(t:ℚ) + (y:ℚ) + 4)*(2*(t:ℚ) + (y:ℚ) + 5) := by
    have cl : max 0 (((t+3+y:ℕ):ℚ)+(0:ℕ)-(t:ℕ)-(3:ℕ)) = (y:ℚ) := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]; ring
  have c10 : edgeNum (t+3+y) t 1 0 = ((t:ℚ) + 1)*((t:ℚ) + 2)*((t:ℚ) + 3)*((t:ℚ) + 4)*((y:ℚ) + 4)*((t:ℚ) + (y:ℚ) + 5)*(2*(t:ℚ) + (y:ℚ) + 3) := by
    have cl : max 0 (((t+3+y:ℕ):ℚ)+(1:ℕ)-(t:ℕ)-(0:ℕ)) = (y:ℚ) + 4 := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]; ring
  have c11 : edgeNum (t+3+y) t 1 1 = ((t:ℚ) + 2)*((t:ℚ) + 3)*((t:ℚ) + 4)*((y:ℚ) + 3)*((t:ℚ) + (y:ℚ) + 5)*(2*(t:ℚ) + (y:ℚ) + 3)*(2*(t:ℚ) + (y:ℚ) + 4) := by
    have cl : max 0 (((t+3+y:ℕ):ℚ)+(1:ℕ)-(t:ℕ)-(1:ℕ)) = (y:ℚ) + 3 := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]; ring
  have c12 : edgeNum (t+3+y) t 1 2 = ((t:ℚ) + 3)*((t:ℚ) + 4)*((y:ℚ) + 2)*((t:ℚ) + (y:ℚ) + 5)*(2*(t:ℚ) + (y:ℚ) + 3)*(2*(t:ℚ) + (y:ℚ) + 4)*(2*(t:ℚ) + (y:ℚ) + 5) := by
    have cl : max 0 (((t+3+y:ℕ):ℚ)+(1:ℕ)-(t:ℕ)-(2:ℕ)) = (y:ℚ) + 2 := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]; ring
  have c13 : edgeNum (t+3+y) t 1 3 = ((t:ℚ) + 4)*((y:ℚ) + 1)*((t:ℚ) + (y:ℚ) + 5)*(2*(t:ℚ) + (y:ℚ) + 3)*(2*(t:ℚ) + (y:ℚ) + 4)*(2*(t:ℚ) + (y:ℚ) + 5)*(2*(t:ℚ) + (y:ℚ) + 6) := by
    have cl : max 0 (((t+3+y:ℕ):ℚ)+(1:ℕ)-(t:ℕ)-(3:ℕ)) = (y:ℚ) + 1 := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]; ring
  have c14 : edgeNum (t+3+y) t 1 4 = (y:ℚ)*((t:ℚ) + (y:ℚ) + 5)*(2*(t:ℚ) + (y:ℚ) + 3)*(2*(t:ℚ) + (y:ℚ) + 4)*(2*(t:ℚ) + (y:ℚ) + 5)*(2*(t:ℚ) + (y:ℚ) + 6)*(2*(t:ℚ) + (y:ℚ) + 7) := by
    have cl : max 0 (((t+3+y:ℕ):ℚ)+(1:ℕ)-(t:ℕ)-(4:ℕ)) = (y:ℚ) := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]; ring
  have c21 : edgeNum (t+3+y) t 2 1 = ((t:ℚ) + 2)*((t:ℚ) + 3)*((t:ℚ) + 4)*((y:ℚ) + 4)*(2*(t:ℚ) + (y:ℚ) + 3)*(2*(t:ℚ) + (y:ℚ) + 4)*(2*(t:ℚ) + (y:ℚ) + 5) := by
    have cl : max 0 (((t+3+y:ℕ):ℚ)+(2:ℕ)-(t:ℕ)-(1:ℕ)) = (y:ℚ) + 4 := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]; ring
  have c22 : edgeNum (t+3+y) t 2 2 = ((t:ℚ) + 3)*((t:ℚ) + 4)*((y:ℚ) + 3)*(2*(t:ℚ) + (y:ℚ) + 3)*(2*(t:ℚ) + (y:ℚ) + 4)*(2*(t:ℚ) + (y:ℚ) + 5)*(2*(t:ℚ) + (y:ℚ) + 6) := by
    have cl : max 0 (((t+3+y:ℕ):ℚ)+(2:ℕ)-(t:ℕ)-(2:ℕ)) = (y:ℚ) + 3 := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]; ring
  have c23 : edgeNum (t+3+y) t 2 3 = ((t:ℚ) + 4)*((y:ℚ) + 2)*(2*(t:ℚ) + (y:ℚ) + 3)*(2*(t:ℚ) + (y:ℚ) + 4)*(2*(t:ℚ) + (y:ℚ) + 5)*(2*(t:ℚ) + (y:ℚ) + 6)*(2*(t:ℚ) + (y:ℚ) + 7) := by
    have cl : max 0 (((t+3+y:ℕ):ℚ)+(2:ℕ)-(t:ℕ)-(3:ℕ)) = (y:ℚ) + 2 := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]; ring
  have identity : (edgeValue (t+3+y) t 3)^2 - edgeValue (t+3+y) t 2 * edgeValue (t+3+y) t 4 = ((t:ℚ) + 4)*((t:ℚ) + (y:ℚ) + 5)*(2*(t:ℚ) + (y:ℚ) + 3)*(450*(t:ℚ)^9 + 225*(t:ℚ)^8*(y:ℚ)^2 + 2475*(t:ℚ)^8*(y:ℚ) + 10812*(t:ℚ)^8 + 930*(t:ℚ)^7*(y:ℚ)^3 + 10440*(t:ℚ)^7*(y:ℚ)^2 + 52398*(t:ℚ)^7*(y:ℚ) + 114684*(t:ℚ)^7 + 1681*(t:ℚ)^6*(y:ℚ)^4 + 24574*(t:ℚ)^6*(y:ℚ)^3 + 148745*(t:ℚ)^6*(y:ℚ)^2 + 482528*(t:ℚ)^6*(y:ℚ) + 704880*(t:ℚ)^6 + 1728*(t:ℚ)^5*(y:ℚ)^5 + 32619*(t:ℚ)^5*(y:ℚ)^4 + 252150*(t:ℚ)^5*(y:ℚ)^3 + 1055373*(t:ℚ)^5*(y:ℚ)^2 + 2524434*(t:ℚ)^5*(y:ℚ) + 2766426*(t:ℚ)^5 + 1102*(t:ℚ)^4*(y:ℚ)^6 + 25914*(t:ℚ)^4*(y:ℚ)^5 + 253361*(t:ℚ)^4*(y:ℚ)^4 + 1353664*(t:ℚ)^4*(y:ℚ)^3 + 4338642*(t:ℚ)^4*(y:ℚ)^2 + 8205761*(t:ℚ)^4*(y:ℚ) + 7188804*(t:ℚ)^4 + 446*(t:ℚ)^3*(y:ℚ)^7 + 12640*(t:ℚ)^3*(y:ℚ)^6 + 152036*(t:ℚ)^3*(y:ℚ)^5 + 1017841*(t:ℚ)^3*(y:ℚ)^4 + 4182734*(t:ℚ)^3*(y:ℚ)^3 + 10865215*(t:ℚ)^3*(y:ℚ)^2 + 16967976*(t:ℚ)^3*(y:ℚ) + 12366600*(t:ℚ)^3 + 112*(t:ℚ)^2*(y:ℚ)^8 + 3722*(t:ℚ)^2*(y:ℚ)^7 + 53526*(t:ℚ)^2*(y:ℚ)^6 + 437414*(t:ℚ)^2*(y:ℚ)^5 + 2243386*(t:ℚ)^2*(y:ℚ)^4 + 7514784*(t:ℚ)^2*(y:ℚ)^3 + 16409044*(t:ℚ)^2*(y:ℚ)^2 + 21793388*(t:ℚ)^2*(y:ℚ) + 13577136*(t:ℚ)^2 + 16*(t:ℚ)*(y:ℚ)^9 + 610*(t:ℚ)*(y:ℚ)^8 + 10224*(t:ℚ)*(y:ℚ)^7 + 99264*(t:ℚ)*(y:ℚ)^6 + 618252*(t:ℚ)*(y:ℚ)^5 + 2581482*(t:ℚ)*(y:ℚ)^4 + 7313156*(t:ℚ)*(y:ℚ)^3 + 13772228*(t:ℚ)*(y:ℚ)^2 + 15892800*(t:ℚ)*(y:ℚ) + 8630208*(t:ℚ) + (y:ℚ)^10 + 43*(y:ℚ)^9 + 822*(y:ℚ)^8 + 9246*(y:ℚ)^7 + 68049*(y:ℚ)^6 + 343827*(y:ℚ)^5 + 1214456*(y:ℚ)^4 + 2985380*(y:ℚ)^3 + 4942656*(y:ℚ)^2 + 5037120*(y:ℚ) + 2419200) := by
    norm_num [edgeValue,edgeTerm,c00,c01,c02,c03,c10,c11,c12,c13,c14,c21,c22,c23]; ring
  rw [identity]
  positivity

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem positive_endcap (t : ℕ) :
    0 ≤ (edgeValue (t+2) t 3)^2 - edgeValue (t+2) t 2 * edgeValue (t+2) t 4 := by
  have ht : (0:ℚ)≤t := by positivity
  have c00 : edgeNum (t+2) t 0 0 = 2*((t:ℚ) + 1)*((t:ℚ) + 2)*((t:ℚ) + 3)^2*((t:ℚ) + 4)^2 := by
    have cl : max 0 (((t+2:ℕ):ℚ)+(0:ℕ)-(t:ℕ)-(0:ℕ)) = 2 := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]; ring
  have c01 : edgeNum (t+2) t 0 1 = 2*((t:ℚ) + 1)*((t:ℚ) + 2)*((t:ℚ) + 3)^2*((t:ℚ) + 4)^2 := by
    have cl : max 0 (((t+2:ℕ):ℚ)+(0:ℕ)-(t:ℕ)-(1:ℕ)) = 1 := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]; ring
  have c02 : edgeNum (t+2) t 0 2 = 0 := by
    have cl : max 0 (((t+2:ℕ):ℚ)+(0:ℕ)-(t:ℕ)-(2:ℕ)) = 0 := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]
  have c03 : edgeNum (t+2) t 0 3 = 0 := by
    have cl : max 0 (((t+2:ℕ):ℚ)+(0:ℕ)-(t:ℕ)-(3:ℕ)) = 0 := by
      rw [max_eq_left (by push_cast; linarith)]
    unfold edgeNum
    rw [cl]
    norm_num [rising]
  have c10 : edgeNum (t+2) t 1 0 = 6*((t:ℚ) + 1)^2*((t:ℚ) + 2)*((t:ℚ) + 3)*((t:ℚ) + 4)^2 := by
    have cl : max 0 (((t+2:ℕ):ℚ)+(1:ℕ)-(t:ℕ)-(0:ℕ)) = 3 := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]; ring
  have c11 : edgeNum (t+2) t 1 1 = 4*((t:ℚ) + 1)*((t:ℚ) + 2)*((t:ℚ) + 3)*((t:ℚ) + 4)^2*(2*(t:ℚ) + 3) := by
    have cl : max 0 (((t+2:ℕ):ℚ)+(1:ℕ)-(t:ℕ)-(1:ℕ)) = 2 := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]; ring
  have c12 : edgeNum (t+2) t 1 2 = 4*((t:ℚ) + 1)*((t:ℚ) + 2)*((t:ℚ) + 3)*((t:ℚ) + 4)^2*(2*(t:ℚ) + 3) := by
    have cl : max 0 (((t+2:ℕ):ℚ)+(1:ℕ)-(t:ℕ)-(2:ℕ)) = 1 := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]; ring
  have c13 : edgeNum (t+2) t 1 3 = 0 := by
    have cl : max 0 (((t+2:ℕ):ℚ)+(1:ℕ)-(t:ℕ)-(3:ℕ)) = 0 := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]
  have c14 : edgeNum (t+2) t 1 4 = 0 := by
    have cl : max 0 (((t+2:ℕ):ℚ)+(1:ℕ)-(t:ℕ)-(4:ℕ)) = 0 := by
      rw [max_eq_left (by push_cast; linarith)]
    unfold edgeNum
    rw [cl]
    norm_num [rising]
  have c21 : edgeNum (t+2) t 2 1 = 12*((t:ℚ) + 1)*((t:ℚ) + 2)^2*((t:ℚ) + 3)*((t:ℚ) + 4)*(2*(t:ℚ) + 3) := by
    have cl : max 0 (((t+2:ℕ):ℚ)+(2:ℕ)-(t:ℕ)-(1:ℕ)) = 3 := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]; ring
  have c22 : edgeNum (t+2) t 2 2 = 8*((t:ℚ) + 1)*((t:ℚ) + 2)*((t:ℚ) + 3)*((t:ℚ) + 4)*(2*(t:ℚ) + 3)*(2*(t:ℚ) + 5) := by
    have cl : max 0 (((t+2:ℕ):ℚ)+(2:ℕ)-(t:ℕ)-(2:ℕ)) = 2 := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]; ring
  have c23 : edgeNum (t+2) t 2 3 = 8*((t:ℚ) + 1)*((t:ℚ) + 2)*((t:ℚ) + 3)*((t:ℚ) + 4)*(2*(t:ℚ) + 3)*(2*(t:ℚ) + 5) := by
    have cl : max 0 (((t+2:ℕ):ℚ)+(2:ℕ)-(t:ℕ)-(3:ℕ)) = 1 := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]; ring
  have identity : (edgeValue (t+2) t 3)^2 - edgeValue (t+2) t 2 * edgeValue (t+2) t 4 = 12*((t:ℚ) + 1)^2*((t:ℚ) + 2)^2*((t:ℚ) + 3)^2*((t:ℚ) + 4)^3*(19*(t:ℚ)^3 + 106*(t:ℚ)^2 + 203*(t:ℚ) + 132) := by
    norm_num [edgeValue,edgeTerm,c00,c01,c02,c03,c10,c11,c12,c13,c14,c21,c22,c23]; ring
  rw [identity]
  positivity

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem positive_first (y : ℕ) :
    0 ≤ (edgeValue (y+3) 0 1)^2 - edgeValue (y+3) 0 0 * edgeValue (y+3) 0 2 := by
  have hy : (0:ℚ)≤y := by positivity
  have c00 : edgeNum (y+3) 0 0 0 = 24*((y:ℚ) + 3)*((y:ℚ) + 4)*((y:ℚ) + 5) := by
    have cl : max 0 (((y+3:ℕ):ℚ)+(0:ℕ)-(0:ℕ)-(0:ℕ)) = (y:ℚ) + 3 := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]; ring
  have c01 : edgeNum (y+3) 0 0 1 = 24*((y:ℚ) + 2)*((y:ℚ) + 3)*((y:ℚ) + 4)*((y:ℚ) + 5) := by
    have cl : max 0 (((y+3:ℕ):ℚ)+(0:ℕ)-(0:ℕ)-(1:ℕ)) = (y:ℚ) + 2 := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]; ring
  have c10 : edgeNum (y+3) 0 1 0 = 24*((y:ℚ) + 3)*((y:ℚ) + 4)*((y:ℚ) + 5) := by
    have cl : max 0 (((y+3:ℕ):ℚ)+(1:ℕ)-(0:ℕ)-(0:ℕ)) = (y:ℚ) + 4 := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]; ring
  have c11 : edgeNum (y+3) 0 1 1 = 24*((y:ℚ) + 3)^2*((y:ℚ) + 4)*((y:ℚ) + 5) := by
    have cl : max 0 (((y+3:ℕ):ℚ)+(1:ℕ)-(0:ℕ)-(1:ℕ)) = (y:ℚ) + 3 := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]; ring
  have c12 : edgeNum (y+3) 0 1 2 = 12*((y:ℚ) + 2)*((y:ℚ) + 3)*((y:ℚ) + 4)*((y:ℚ) + 5)^2 := by
    have cl : max 0 (((y+3:ℕ):ℚ)+(1:ℕ)-(0:ℕ)-(2:ℕ)) = (y:ℚ) + 2 := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]; ring
  have c20 : edgeNum (y+3) 0 2 0 = 24*((y:ℚ) + 3)*((y:ℚ) + 4)*((y:ℚ) + 5) := by
    have cl : max 0 (((y+3:ℕ):ℚ)+(2:ℕ)-(0:ℕ)-(0:ℕ)) = (y:ℚ) + 5 := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]; ring
  have c21 : edgeNum (y+3) 0 2 1 = 24*((y:ℚ) + 3)*((y:ℚ) + 4)^2*((y:ℚ) + 5) := by
    have cl : max 0 (((y+3:ℕ):ℚ)+(2:ℕ)-(0:ℕ)-(1:ℕ)) = (y:ℚ) + 4 := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]; ring
  have identity : (edgeValue (y+3) 0 1)^2 - edgeValue (y+3) 0 0 * edgeValue (y+3) 0 2 = 288*((y:ℚ) + 3)^2*((y:ℚ) + 4)^2*((y:ℚ) + 5)^2*((y:ℚ)^2 + 7*(y:ℚ) + 14) := by
    norm_num [edgeValue,edgeTerm,c00,c01,c10,c11,c12,c20,c21]; ring
  rw [identity]
  positivity

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem positive_second (y : ℕ) :
    0 ≤ (edgeValue (y+3) 0 2)^2 - edgeValue (y+3) 0 1 * edgeValue (y+3) 0 3 := by
  have hy : (0:ℚ)≤y := by positivity
  have c00 : edgeNum (y+3) 0 0 0 = 24*((y:ℚ) + 3)*((y:ℚ) + 4)*((y:ℚ) + 5) := by
    have cl : max 0 (((y+3:ℕ):ℚ)+(0:ℕ)-(0:ℕ)-(0:ℕ)) = (y:ℚ) + 3 := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]; ring
  have c01 : edgeNum (y+3) 0 0 1 = 24*((y:ℚ) + 2)*((y:ℚ) + 3)*((y:ℚ) + 4)*((y:ℚ) + 5) := by
    have cl : max 0 (((y+3:ℕ):ℚ)+(0:ℕ)-(0:ℕ)-(1:ℕ)) = (y:ℚ) + 2 := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]; ring
  have c02 : edgeNum (y+3) 0 0 2 = 12*((y:ℚ) + 1)*((y:ℚ) + 3)*((y:ℚ) + 4)^2*((y:ℚ) + 5) := by
    have cl : max 0 (((y+3:ℕ):ℚ)+(0:ℕ)-(0:ℕ)-(2:ℕ)) = (y:ℚ) + 1 := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]; ring
  have c10 : edgeNum (y+3) 0 1 0 = 24*((y:ℚ) + 3)*((y:ℚ) + 4)*((y:ℚ) + 5) := by
    have cl : max 0 (((y+3:ℕ):ℚ)+(1:ℕ)-(0:ℕ)-(0:ℕ)) = (y:ℚ) + 4 := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]; ring
  have c11 : edgeNum (y+3) 0 1 1 = 24*((y:ℚ) + 3)^2*((y:ℚ) + 4)*((y:ℚ) + 5) := by
    have cl : max 0 (((y+3:ℕ):ℚ)+(1:ℕ)-(0:ℕ)-(1:ℕ)) = (y:ℚ) + 3 := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]; ring
  have c12 : edgeNum (y+3) 0 1 2 = 12*((y:ℚ) + 2)*((y:ℚ) + 3)*((y:ℚ) + 4)*((y:ℚ) + 5)^2 := by
    have cl : max 0 (((y+3:ℕ):ℚ)+(1:ℕ)-(0:ℕ)-(2:ℕ)) = (y:ℚ) + 2 := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]; ring
  have c13 : edgeNum (y+3) 0 1 3 = 4*((y:ℚ) + 1)*((y:ℚ) + 3)*((y:ℚ) + 4)*((y:ℚ) + 5)^2*((y:ℚ) + 6) := by
    have cl : max 0 (((y+3:ℕ):ℚ)+(1:ℕ)-(0:ℕ)-(3:ℕ)) = (y:ℚ) + 1 := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]; ring
  have c20 : edgeNum (y+3) 0 2 0 = 24*((y:ℚ) + 3)*((y:ℚ) + 4)*((y:ℚ) + 5) := by
    have cl : max 0 (((y+3:ℕ):ℚ)+(2:ℕ)-(0:ℕ)-(0:ℕ)) = (y:ℚ) + 5 := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]; ring
  have c21 : edgeNum (y+3) 0 2 1 = 24*((y:ℚ) + 3)*((y:ℚ) + 4)^2*((y:ℚ) + 5) := by
    have cl : max 0 (((y+3:ℕ):ℚ)+(2:ℕ)-(0:ℕ)-(1:ℕ)) = (y:ℚ) + 4 := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]; ring
  have c22 : edgeNum (y+3) 0 2 2 = 12*((y:ℚ) + 3)^2*((y:ℚ) + 4)*((y:ℚ) + 5)*((y:ℚ) + 6) := by
    have cl : max 0 (((y+3:ℕ):ℚ)+(2:ℕ)-(0:ℕ)-(2:ℕ)) = (y:ℚ) + 3 := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; ring
    unfold edgeNum
    rw [cl]
    norm_num [rising]; ring
  have identity : (edgeValue (y+3) 0 2)^2 - edgeValue (y+3) 0 1 * edgeValue (y+3) 0 3 = 48*((y:ℚ) + 3)^2*((y:ℚ) + 4)^2*((y:ℚ) + 5)^2*((y:ℚ)^4 + 16*(y:ℚ)^3 + 95*(y:ℚ)^2 + 272*(y:ℚ) + 348) := by
    norm_num [edgeValue,edgeTerm,c00,c01,c02,c10,c11,c12,c13,c20,c21,c22]; ring
  rw [identity]
  positivity

private theorem case_inside (t y : ℕ) :
    N ((t+3+y)+4) 2 (t+2)*N ((t+3+y)+4) 2 (t+4) ≤ N ((t+3+y)+4) 2 (t+3)^2 := by
  have hp : 0 < t+3+y := by omega
  have hh := deduce (edgeScale_pos hp) (scaled2 (t:=t) hp) (scaled3 (t:=t) hp) (scaled4 (t:=t) hp) (positive_inside t y)
  exact_mod_cast hh

private theorem case_endcap (t : ℕ) :
    N ((t+2)+4) 2 (t+2)*N ((t+2)+4) 2 (t+4) ≤ N ((t+2)+4) 2 (t+3)^2 := by
  have hp : 0 < t+2 := by omega
  have hh := deduce (edgeScale_pos hp) (scaled2 (t:=t) hp) (scaled3 (t:=t) hp) (scaled4 (t:=t) hp) (positive_endcap t)
  exact_mod_cast hh

private theorem case_first (y : ℕ) :
    N ((y+3)+4) 2 (0+0)*N ((y+3)+4) 2 (0+2) ≤ N ((y+3)+4) 2 (0+1)^2 := by
  have hp : 0 < y+3 := by omega
  have hh := deduce (edgeScale_pos hp) (scaled0 hp) (scaled1 hp) (scaled2 (t:=0) hp) (positive_first y)
  exact_mod_cast hh

private theorem case_second (y : ℕ) :
    N ((y+3)+4) 2 (0+1)*N ((y+3)+4) 2 (0+3) ≤ N ((y+3)+4) 2 (0+2)^2 := by
  have hp : 0 < y+3 := by omega
  have hh := deduce (edgeScale_pos hp) (scaled1 hp) (scaled2 (t:=0) hp) (scaled3 (t:=0) hp) (positive_second y)
  exact_mod_cast hh

/-- The entire shell row at either outermost flippable fan diagonal is log-concave. -/
theorem edge_lc {n k : ℕ} (hn : 4≤n) (hk : 1≤k) :
    N n 2 (k-1)*N n 2 (k+1) ≤ N n 2 k^2 := by
  by_cases tail : n-2 ≤ k
  · rw [N_out (by omega : 2≤2) (by omega : 2+2≤n) (by omega : n-2<k+1),mul_zero]
    exact sq_nonneg _
  by_cases small : n≤6
  · interval_cases n <;> interval_cases k <;> decide
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le' hn
  by_cases h1 : k=1
  · subst k
    obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le' (show 3≤p by omega)
    exact case_first y
  by_cases h2 : k=2
  · subst k
    obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le' (show 3≤p by omega)
    exact case_second y
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le' (show 3≤k by omega)
  by_cases last : p=t+2
  · subst p
    simpa only [show t+3-1=t+2 by omega] using case_endcap t
  · obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le (show t+3≤p by omega)
    rw [hy,show t+3-1=t+2 by omega]
    exact case_inside t y

theorem reflected_edge_lc {n k : ℕ} (hn : 4≤n) (hk : 1≤k) :
    N n (n-2) (k-1)*N n (n-2) (k+1) ≤ N n (n-2) k^2 := by
  simpa only [N_reflect (show 2≤n by omega)] using edge_lc hn hk

end NearFan
#print axioms NearFan.edge_lc
#print axioms NearFan.reflected_edge_lc
