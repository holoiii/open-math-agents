import OMAReductions.R_arxiv_2610_22151_R1

/-!
A sharp spectral comparison for every nonnegative weighted graph.
In the conjugate-standard hook, disjoint transposition-fixed projections
annihilate each other and overlapping ones make angle 60 degrees. A
weighted Schur bound selects a pivot edge for the lower Rayleigh bound.
For the upper bound, symmetrize a polytabloid with both ends of the pivot
in one row. Its energy is zero on the pivot, at most 3/2 on incident
edges and at most 2 elsewhere. All calculations use the original
tabloid action in Alon's Conjecture 1.5.
-/

namespace AlonAdjacent

open scoped BigOperators
variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B]

private def flip (i j : A) : Equiv.Perm (A → B) where
  toFun t := t ∘ Equiv.swap i j
  invFun t := t ∘ Equiv.swap i j
  left_inv t := by funext u; simp
  right_inv t := by funext u; simp

omit [Fintype A] [Fintype B] in
private theorem rotate {i j k : A} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (t : A → B) :
    (t ∘ Equiv.swap i j) ∘ Equiv.swap i k = (t ∘ Equiv.swap j k) ∘ Equiv.swap i j := by
  funext u
  by_cases hi : u = i <;> by_cases hj : u = j <;> by_cases hk : u = k <;>
    simp_all [Function.comp_def, Equiv.swap_apply_def, Ne.symm hij, Ne.symm hik, Ne.symm hjk]

omit [Fintype A] [Fintype B] in
private theorem cycle {i j k : A} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (t : A → B) :
    (t ∘ Equiv.swap i k) ∘ Equiv.swap j k = (t ∘ Equiv.swap j k) ∘ Equiv.swap i j := by
  funext u
  by_cases hi : u = i <;> by_cases hj : u = j <;> by_cases hk : u = k <;>
    simp_all [Function.comp_def, Equiv.swap_apply_def, Ne.symm hij, Ne.symm hik, Ne.symm hjk]

theorem adjacent_energy {i j k : A} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (x : (A → B) → ℝ) (h : ∀ t, x (t ∘ Equiv.swap i j) = x t) :
    2 * (∑ t, x t * (x t - x (t ∘ Equiv.swap i k))) ≤ 3 * ∑ t, x t ^ 2 := by
  classical
  let y (t : A → B) := x (t ∘ Equiv.swap i k)
  let z (t : A → B) := x (t ∘ Equiv.swap j k)
  have hy : ∑ t, y t ^ 2 = ∑ t, x t ^ 2 :=
    Equiv.sum_comp (flip i k) (fun t => x t ^ 2)
  have hz : ∑ t, z t ^ 2 = ∑ t, x t ^ 2 :=
    Equiv.sum_comp (flip j k) (fun t => x t ^ 2)
  have hxy : (∑ t, x t * y t) = ∑ t, x t * z t := by
    rw [← Equiv.sum_comp (flip i j) (fun t => x t * y t)]
    apply Finset.sum_congr rfl
    intro t _
    change x (t ∘ Equiv.swap i j) * x ((t ∘ Equiv.swap i j) ∘ Equiv.swap i k) = _
    rw [h, rotate hij hik hjk, h]
  have hyz : (∑ t, y t * z t) = ∑ t, x t * z t := by
    rw [← Equiv.sum_comp (flip i k) (fun t => y t * z t)]
    apply Finset.sum_congr rfl
    intro t _
    change x ((t ∘ Equiv.swap i k) ∘ Equiv.swap i k) *
      x ((t ∘ Equiv.swap i k) ∘ Equiv.swap j k) = _
    rw [cycle hij hik hjk, h]
    have inv : (t ∘ Equiv.swap i k) ∘ Equiv.swap i k = t := by funext u; simp
    rw [inv]
  have hs : 0 ≤ ∑ t, (x t + y t + z t) ^ 2 := Finset.sum_nonneg (fun t _ => sq_nonneg _)
  have expansion (t : A → B) : (x t + y t + z t)^2 = x t^2 + y t^2 + z t^2 +
      2*(x t*y t) + 2*(x t*z t) + 2*(y t*z t) := by ring
  simp only [expansion, Finset.sum_add_distrib, ← Finset.mul_sum, hy, hz, hxy, hyz] at hs
  change 2 * (∑ t, x t * (x t - y t)) ≤ _
  simp_rw [mul_sub, ← sq]
  rw [Finset.sum_sub_distrib, hxy]
  linarith

theorem arbitrary_energy (i j : A) (x : (A → B) → ℝ) :
    ∑ t, x t * (x t - x (t ∘ Equiv.swap i j)) ≤ 2 * ∑ t, x t ^ 2 := by
  classical
  let y (t : A → B) := x (t ∘ Equiv.swap i j)
  have hy : ∑ t, y t ^ 2 = ∑ t, x t ^ 2 :=
    Equiv.sum_comp (flip i j) (fun t => x t ^ 2)
  have hs : 0 ≤ ∑ t, (x t + y t)^2 := Finset.sum_nonneg (fun t _ => sq_nonneg _)
  have expansion (t : A → B) : (x t + y t)^2 = x t^2 + y t^2 + 2*(x t*y t) := by ring
  simp only [expansion, Finset.sum_add_distrib, ← Finset.mul_sum, hy] at hs
  change (∑ t, x t * (x t - y t)) ≤ _
  simp_rw [mul_sub, ← sq]
  rw [Finset.sum_sub_distrib]
  linarith

theorem fixed_energy (i j : A) (x : (A → B) → ℝ) (h : ∀ t, x (t ∘ Equiv.swap i j) = x t) :
    ∑ t, x t * (x t - x (t ∘ Equiv.swap i j)) = 0 := by simp [h]

/-- Twice the single-edge energy cap, with the pivot edge counted in either order. -/
def edgeCost (p q i j : A) : ℝ :=
  if (i=p ∧ j=q) ∨ (i=q ∧ j=p) then 0
  else if i=p ∨ i=q ∨ j=p ∨ j=q then 3 else 4

theorem edge_bound {p q i j : A} (hpq : p ≠ q) (hij : i ≠ j)
    (x : (A → B) → ℝ) (h : ∀ t, x (t ∘ Equiv.swap p q) = x t) :
    2 * (∑ t, x t * (x t - x (t ∘ Equiv.swap i j))) ≤ edgeCost p q i j * ∑ t, x t ^ 2 := by
  have h' : ∀ t, x (t ∘ Equiv.swap q p) = x t := by simpa [Equiv.swap_comm q p] using h
  by_cases same : (i=p ∧ j=q) ∨ (i=q ∧ j=p)
  · rcases same with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simp [edgeCost, fixed_energy _ _ _ h]
    · simp [edgeCost, fixed_energy _ _ _ h']
  by_cases inc : i=p ∨ i=q ∨ j=p ∨ j=q
  · rw [edgeCost, if_neg same, if_pos inc]
    rcases inc with rfl | rfl | rfl | rfl
    · exact adjacent_energy hpq hij (fun v => same (Or.inl ⟨rfl,v.symm⟩)) x h
    · exact adjacent_energy hpq.symm hij (fun v => same (Or.inr ⟨rfl,v.symm⟩)) x h'
    · rw [Equiv.swap_comm i j]
      exact adjacent_energy hpq hij.symm (fun v => same (Or.inr ⟨v.symm,rfl⟩)) x h
    · rw [Equiv.swap_comm i j]
      exact adjacent_energy hpq.symm hij.symm (fun v => same (Or.inl ⟨v.symm,rfl⟩)) x h'
  · rw [edgeCost, if_neg same, if_neg inc]
    linarith [arbitrary_energy i j x]

theorem weighted_upper {n : ℕ} {p q : Fin n} (hpq : p ≠ q)
    (x : (Fin n → B) → ℝ) (h : ∀ t, x (t ∘ Equiv.swap p q) = x t)
    (w : Fin n → Fin n → ℝ) (hw : ∀ i j, i < j → 0 ≤ w i j) :
    2 * (∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), w i j *
      ∑ t, x t * (x t - x (t ∘ Equiv.swap i j))) ≤
    (∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), w i j * edgeCost p q i j) *
      ∑ t, x t ^ 2 := by
  classical
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hlt := (Finset.mem_filter.mp hj).2
  have he := mul_le_mul_of_nonneg_left (edge_bound hpq hlt.ne x h) (hw _ _ hlt)
  linarith only [he]


end AlonAdjacent

namespace HookMetric
open scoped BigOperators
variable {A E : Type*} [Fintype A] [Fintype E]

def dot (x y : A → ℝ) : ℝ := ∑ t, x t * y t

theorem weighted_bound (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    (K : E → E → ℝ) (hK : ∀ e f, K e f = K f e) (D : ℝ) (hD : 0 ≤ D)
    (hrow : ∀ e, ∑ f, w f * K e f ≤ D)
    (x : A → ℝ) (v : E → A → ℝ)
    (hproj : ∀ e, dot x (v e) = dot (v e) (v e))
    (hcross : ∀ e f, 2 * dot (v e) (v f) ≤ K e f * (dot (v e) (v e) + dot (v f) (v f))) :
    ∑ e, w e * dot x (v e) ≤ D * dot x x := by
  classical
  let y (t : A) := ∑ e, w e * v e t
  let N (e : E) := dot (v e) (v e)
  have hn (e : E) : 0 ≤ N e := Finset.sum_nonneg fun t _ => mul_self_nonneg _
  have hxy : dot x y = ∑ e, w e * dot x (v e) := by
    simp only [dot, y, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    apply Finset.sum_congr rfl
    intro t _
    ring
  have hyy : dot y y = ∑ e, ∑ f, w e * w f * dot (v e) (v f) := by
    simp only [dot, y, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f _
    apply Finset.sum_congr rfl
    intro t _
    ring
  have hu : (∑ e, ∑ f, w e * w f * (K e f * N e)) ≤ D * dot x y := by
    rw [hxy, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e _
    calc
      _ = w e * N e * ∑ f, w f * K e f := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro f _
        ring
      _ ≤ w e * N e * D := mul_le_mul_of_nonneg_left (hrow e) (mul_nonneg (hw _) (hn _))
      _ = D * (w e * dot x (v e)) := by rw [hproj]; ring
  have hu' : (∑ e, ∑ f, w e * w f * (K e f * N f)) ≤ D * dot x y := by
    convert hu using 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    apply Finset.sum_congr rfl
    intro f _
    rw [hK f e, mul_comm (w f) (w e)]
  have hyy' : dot y y ≤ D * dot x y := by
    have h : 2 * dot y y ≤ (∑ e, ∑ f, w e * w f * (K e f * N e)) +
          (∑ e, ∑ f, w e * w f * (K e f * N f)) := by
      rw [hyy, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro e _
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro f _
      have := mul_le_mul_of_nonneg_left (hcross e f) (mul_nonneg (hw e) (hw f))
      dsimp only [N]
      linarith only [this]
    linarith
  have hs : 0 ≤ ∑ t, (y t - D * x t)^2 := Finset.sum_nonneg fun t _ => sq_nonneg _
  have expand (t : A) : (y t - D * x t)^2 = (y t * y t) - (2*D)*(x t*y t) + (D*D)*(x t*x t) := by ring
  simp only [expand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hs
  change 0 ≤ dot y y - (2*D)*dot x y + (D*D)*dot x x at hs
  by_cases hd : D = 0
  · subst D
    have zero : ∀ t, y t = 0 := by
      have h' : ∑ t, (y t)^2 = 0 := by
        simp only [dot, ← sq] at hyy'
        exact le_antisymm (by simpa using hyy') (Finset.sum_nonneg fun t _ => sq_nonneg _)
      intro t
      have ht := (Finset.sum_eq_zero_iff_of_nonneg fun t _ => sq_nonneg (y t)).mp h' t (Finset.mem_univ t)
      exact sq_eq_zero_iff.mp ht
    rw [←hxy]
    simp [dot,zero]
  · rw [← hxy]
    exact le_of_not_gt fun hn => by
      have hl := mul_lt_mul_of_pos_left hn (lt_of_le_of_ne hD (Ne.symm hd))
      nlinarith [hyy']
end HookMetric


namespace HookProjection
open scoped BigOperators
open HookMetric
variable {A B : Type*} [DecidableEq A]
abbrev V (A B : Type*) := (A → B) → ℝ
def F (i j : A) (x : V A B) (t : A → B) : ℝ := x (t ∘ Equiv.swap i j)
noncomputable def P (i j : A) (x : V A B) (t : A → B) : ℝ := (x t + F i j x t)/2
theorem f_swap (i j : A) (x : V A B) : F i j x = F j i x := by
  funext t; simp only [F,Equiv.swap_comm i j]
theorem p_swap (i j : A) (x : V A B) : P i j x = P j i x := by
  funext t; simp only [P,f_swap i j x]
theorem f_inv (i j : A) (x : V A B) : F i j (F i j x) = x := by
  funext t; apply congrArg x; funext u; simp [Function.comp_def]
theorem braid {i j k : A} (hi : i ≠ j) (hj : i ≠ k) (hk : j ≠ k) (x : V A B) :
    F i j (F i k (F i j x)) = F j k x := by
  funext t; apply congrArg x; funext a
  have hji := hi.symm; have hki := hj.symm; have hkj := hk.symm
  by_cases h₁ : a = i <;> by_cases h₂ : a = j <;> by_cases h₃ : a = k <;>
    simp_all [Function.comp_def,Equiv.swap_apply_def]
theorem p_idem (i j : A) (x : V A B) : P i j (P i j x) = P i j x := by
  funext t; change ((x t + F i j x t)/2 + (F i j x t + F i j (F i j x) t)/2)/2 = _; rw [f_inv]; dsimp only [P]; ring
theorem p_anti (i j : A) (x : V A B) (h : F i j x = -x) : P i j x = 0 := by
  funext t; simp [P,h]
theorem ff_p (i j k l : A) (x : V A B) (t) :
    F i j (P k l x) t = (F i j x t + F i j (F k l x) t)/2 := rfl
theorem f_neg (i j : A) (x : V A B) : F i j (-x) = - F i j x := rfl

section
variable [Fintype A] [Fintype B]
def perm (i j : A) : Equiv.Perm (A → B) where
  toFun t := t ∘ Equiv.swap i j
  invFun t := t ∘ Equiv.swap i j
  left_inv t := by funext u; simp
  right_inv t := by funext u; simp
theorem f_self (i j : A) (x y : V A B) :
    dot (F i j x) y = dot x (F i j y) := by
  rw [dot, ←(Equiv.sum_comp (perm i j)) (fun t => F i j x t * y t)]
  apply Finset.sum_congr rfl
  intro t _
  change F i j (F i j x) t * _ = _
  rw [f_inv]; rfl
theorem p_self (i j : A) (x y : V A B) :
    dot (P i j x) y = dot x (P i j y) := by
  have hx (t : A → B) : P i j x t * y t = (x t * y t + F i j x t * y t)/2 := by dsimp [P]; ring
  have hy (t : A → B) : x t * P i j y t = (x t * y t + x t * F i j y t)/2 := by dsimp [P]; ring
  simp only [dot,hx,hy,← Finset.sum_div,Finset.sum_add_distrib]
  rw [show (∑ t, F i j x t * y t) = ∑ t, x t * F i j y t from f_self _ _ _ _]
theorem proj_norm (i j : A) (x : V A B) : dot x (P i j x) = dot (P i j x) (P i j x) := by
  rw [p_self,p_idem]
theorem dot_swap (x y : V A B) : dot x y = dot y x := by simp only [dot,mul_comm]
theorem dual_bound (x y : V A B) : 2*dot x y ≤ dot x x + dot y y := by
  simp only [dot,Finset.mul_sum,←Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun t _ => by nlinarith [sq_nonneg (x t - y t)]
theorem cross_zero (i j k l : A) (x : V A B) (h : P i j (P k l x) = 0) :
    dot (P i j x) (P k l x) = 0 := by
  rw [p_self,h]; simp [dot]
theorem cross_half (i j k l : A) (x : V A B)
    (h : ∀ t, P k l (P i j (P k l x)) t = P k l x t/4) :
    2*dot (P i j x) (P k l x) ≤ (1/2 : ℝ) * (dot (P i j x) (P i j x) + dot (P k l x) (P k l x)) := by
  let y := P k l x
  let z := P i j y
  have hz : dot z z = dot y y /4 := by
    rw [show dot z z = dot y z from (proj_norm _ _ _).symm]
    have hy : dot y z = dot y (P k l z) := by
      change dot (P k l x) z = dot (P k l x) (P k l z)
      rw [←p_self k l (P k l x) z,p_idem]
    rw [hy]
    simp only [dot,z,y,h,←mul_div_assoc,←Finset.sum_div]
  have hr : dot (P i j x) (P k l x) = dot (P i j x) z := by
    change dot (P i j x) y = dot (P i j x) (P i j y)
    rw [←p_self i j (P i j x) y,p_idem]
  have p (t : A → B) : 0 ≤ (P i j x t - 2*z t)^2 := sq_nonneg _
  have hh : 4 * dot (P i j x) z ≤ dot (P i j x) (P i j x) + 4 * dot z z := by
    simp only [dot,Finset.mul_sum,←Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun t _ => by nlinarith only [p t]
  rw [hr]
  rw [hz] at hh
  dsimp only [y] at *
  linarith
end
end HookProjection

namespace HookProjection
open scoped BigOperators
variable {A B : Type*} [DecidableEq A]
def outside (a : A) (x : V A B) := ∀ i j : A, i ≠ j → i ≠ a → j ≠ a → F i j x = -x

theorem braid' {i j k : A} (a : i ≠ j) (b : i ≠ k) (c : j ≠ k) (x : V A B) :
    F i j (F i k (F i j x)) = F i k (F i j (F i k x)) := by
  rw [braid a b c, braid b a c.symm]
  exact f_swap _ _ _
theorem disj_comm {i j k l : A} (a:i≠k) (b:i≠l) (c:j≠k) (d:j≠l) (x : V A B) :
    F i j (F k l x) = F k l (F i j x) := by
  funext t; apply congrArg x; funext v
  have ha:=a.symm; have hb:=b.symm; have hc:=c.symm; have hd:=d.symm
  by_cases h₁ : v=i <;> by_cases h₂ : v=j <;> by_cases h₃ : v=k <;> by_cases h₄ : v=l <;>
    simp_all [Function.comp_def,Equiv.swap_apply_def]
theorem p_add (i j : A) (x y : V A B) : P i j (x+y) = P i j x + P i j y := by
  funext t; simp [P,F]; ring
theorem p_smul (i j : A) (r : ℝ) (x : V A B) : P i j (r • x) = r • P i j x := by
  funext t; simp [P,F]; ring
theorem p_zero (i j : A) : P i j (0 : V A B) = 0 := by funext t; simp [P,F]
theorem sandwich_gen {i j k a : A} {x : V A B} (h : outside a x)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (t : A → B) :
    P i j (P i k (P i j x)) t = P i j x t / 4 := by
  by_cases h₁ : i = a
  · subst a
    have hneg := h j k jk ij.symm ik.symm
    have h₃ : F i j (F i k (F i j x)) = -x := (braid ij ik jk x).trans hneg
    have h₄ : F i k (F i j x) = -F i j x := by
      have h' := congrArg (F i j) h₃
      rwa [f_inv] at h'
    have h₅ : F i j (F i k x) = -F i k x := by
      have h' := congrArg (F i k) ((braid' ij ik jk x).symm.trans h₃)
      rwa [f_inv] at h'
    change (( (x t + F i j x t)/2 + (F i k x t+F i k (F i j x) t)/2)/2 +
      ((F i j x t + F i j (F i j x) t)/2 + (F i j (F i k x) t + F i j (F i k (F i j x)) t)/2)/2)/2 = _
    rw [h₃,h₄,h₅,f_inv]; simp only [Pi.neg_apply,P]; ring
  · by_cases h₂ : j = a
    · subst a
      have hneg := h i k ik h₁ jk.symm
      have h₃ : F i j (F i k (F i j x)) = - F i k (F i j x) := by
        rw [braid' ij ik jk,hneg,f_neg,f_neg]
      change (( (x t + F i j x t)/2 + (F i k x t+F i k (F i j x) t)/2)/2 +
        ((F i j x t + F i j (F i j x) t)/2 + (F i j (F i k x) t + F i j (F i k (F i j x)) t)/2)/2)/2 = _
      rw [h₃,hneg,f_neg,f_inv]; simp only [Pi.neg_apply,P]; ring
    · rw [p_anti i j x (h i j ij h₁ h₂),p_zero,p_zero]; simp
theorem orthog_gen {i j k l a : A} {x : V A B} (h : outside a x)
    (ij:i≠j) (kl:k≠l) (ik:i≠k) (il:i≠l) (jk:j≠k) (jl:j≠l) :
    P i j (P k l x) = 0 := by
  by_cases h₁ : k = a ∨ l = a
  · have hin : i ≠ a ∧ j ≠ a := by rcases h₁ with h|h <;> subst a <;> exact ⟨by assumption,by assumption⟩
    have hn := h i j ij hin.1 hin.2
    funext t
    change ((x t + F k l x t)/2 + (F i j x t + F i j (F k l x) t)/2)/2 = 0
    rw [disj_comm ik il jk jl,hn,f_neg]; simp; ring
  · rw [p_anti k l x (h k l kl (fun e=>h₁ (.inl e)) (fun e=>h₁ (.inr e))), p_zero]
def hookSpace (A B : Type*) [DecidableEq A] : Submodule ℝ (V A B) :=
  Submodule.span ℝ {x | ∃ a, outside a x}
theorem sandwich {i j k : A} {x : V A B} (h : x ∈ hookSpace A B)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (t : A → B) :
    P i j (P i k (P i j x)) t = P i j x t / 4 := by
  induction h using Submodule.span_induction with
  | mem y hy => obtain ⟨a,ha⟩ := hy; exact sandwich_gen ha ij ik jk t
  | zero => simp [p_zero]
  | add x y _ _ hx hy => simp only [p_add,Pi.add_apply,hx,hy]; ring
  | smul r x _ hx => simp only [p_smul,Pi.smul_apply,smul_eq_mul,hx]; ring
theorem orthog {i j k l : A} {x : V A B} (h : x ∈ hookSpace A B)
    (ij:i≠j) (kl:k≠l) (ik:i≠k) (il:i≠l) (jk:j≠k) (jl:j≠l) :
    P i j (P k l x) = 0 := by
  induction h using Submodule.span_induction with
  | mem y hy => obtain ⟨a,ha⟩ := hy; exact orthog_gen ha ij kl ik il jk jl
  | zero => simp [p_zero]
  | add x y _ _ hx hy => simp [p_add,hx,hy]
  | smul r x _ hx => simp [p_smul,hx]
end HookProjection

namespace HookProjection
open HookMetric
open scoped BigOperators
abbrev Edge (n : ℕ) := {e : Fin n × Fin n // e.1 < e.2}
def touch {n : ℕ} (e f : Edge n) : Prop := e.val.1 = f.val.1 ∨ e.val.1 = f.val.2 ∨ e.val.2 = f.val.1 ∨ e.val.2 = f.val.2
instance {n : ℕ} (e f : Edge n) : Decidable (touch e f) := by unfold touch; infer_instance
noncomputable def pairK {n : ℕ} (e f : Edge n) : ℝ := if e = f then 1 else if touch e f then 1/2 else 0
theorem pairK_symm {n : ℕ} (e f : Edge n) : pairK e f = pairK f e := by
  have h : touch e f ↔ touch f e := by unfold touch; grind
  simp only [pairK,h]; by_cases eq : e = f <;> simp [eq,Ne.symm]
theorem pairK_nonneg {n : ℕ} (e f : Edge n) : 0 ≤ pairK e f := by
  unfold pairK; positivity
noncomputable abbrev ep {n : ℕ} (e : Edge n) (x : V (Fin n) (Fin n)) := P e.val.1 e.val.2 x
theorem sandwich_one {A B : Type*} [DecidableEq A] {i j k : A} {x : V A B}
    [Fintype A] [Fintype B] (h : x ∈ hookSpace A B) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    2 * dot (P i j x) (P i k x) ≤ 1/2 * (dot (P i j x) (P i j x) + dot (P i k x) (P i k x)) :=
  cross_half i j i k x (sandwich h ik ij jk.symm)
theorem overlap_est {n : ℕ} (e f : Edge n) {x : V (Fin n) (Fin n)} (h : x ∈ hookSpace _ _) :
    2 * dot (ep e x) (ep f x) ≤ pairK e f * (dot (ep e x) (ep e x) + dot (ep f x) (ep f x)) := by
  rcases e with ⟨⟨i,j⟩,hij⟩
  rcases f with ⟨⟨k,l⟩,hkl⟩
  change i < j at hij
  change k < l at hkl
  by_cases he : i=k ∧ j=l
  · obtain ⟨rfl,rfl⟩ := he
    simp [ep,pairK,two_mul]
  have neq : (⟨(i,j),hij⟩:Edge n) ≠ ⟨(k,l),hkl⟩ := by
    intro eq; exact he (Prod.mk.inj (Subtype.mk.inj eq))
  simp only [pairK,if_neg neq,ep,touch]
  by_cases a:i=k
  · subst k
    have q : j ≠ l := fun h=> he ⟨rfl,h⟩
    simpa using sandwich_one h hij.ne hkl.ne q
  by_cases b:i=l
  · subst l
    have q : j ≠ k := by omega
    simp only [or_true,true_or,if_true]
    rw [p_swap k i x]
    exact sandwich_one h hij.ne hkl.ne.symm q
  by_cases c:j=k
  · subst k
    have q : i ≠ l := by omega
    simp only [or_true,true_or,if_true]
    rw [p_swap i j x]
    exact sandwich_one h hij.ne.symm hkl.ne q
  by_cases d:j=l
  · subst l
    simp only [or_true,if_true]
    rw [p_swap i j x,p_swap k j x]
    exact sandwich_one h hij.ne.symm hkl.ne.symm a
  simp only [a,b,c,d,or_self,if_false,zero_mul]
  rw [cross_zero i j k l x (orthog h hij.ne hkl.ne a b c d),mul_zero]
theorem edge_energy {n} (e : Edge n) (x : V (Fin n) (Fin n)) :
    (∑ t, x t * (x t - F e.val.1 e.val.2 x t)) = 2*dot x x - 2*dot x (ep e x) := by
  simp only [dot,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro t _; dsimp only [ep,P]; ring
theorem hook_weighted {n} (w : Edge n → ℝ) (hw : ∀ f, 0 ≤ w f) {x : V (Fin n) (Fin n)}
    (hx : x ∈ hookSpace _ _) (e : Edge n)
    (hm : ∀ a : Edge n, (∑ f, w f * pairK a f) ≤ ∑ f, w f * pairK e f) :
    (∑ f, w f * (2-2*pairK e f)) * dot x x ≤
      ∑ f, w f * ∑ t, x t * (x t - F f.val.1 f.val.2 x t) := by
  let R := ∑ f, w f * pairK e f
  have hr : 0 ≤ R := Finset.sum_nonneg fun f _ => mul_nonneg (hw f) (pairK_nonneg e f)
  have hb := weighted_bound w hw pairK pairK_symm R hr hm x (fun f => ep f x)
    (fun f => proj_norm _ _ _) (fun f g=> overlap_est f g hx)
  simp_rw [edge_energy]
  have left : (∑ f, w f * (2-2*pairK e f)) * dot x x =
      2 * (∑ f,w f) * dot x x - 2*(R*dot x x) := by
    dsimp only [R]; simp only [Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro f _; ring
  have right : (∑ f, w f * (2*dot x x -2*dot x (ep f x))) =
      2 * (∑ f,w f) * dot x x - 2 * ∑ f,w f * dot x (ep f x) := by
    simp only [Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro f _; ring
  rw [left,right]
  linarith
end HookProjection

namespace HookProjection
open HookMetric
open scoped BigOperators
theorem edge_sum {n} (f : Fin n → Fin n → ℝ) :
    (∑ e : Edge n, f e.val.1 e.val.2) =
     ∑ i, ∑ j ∈ Finset.univ.filter (fun j=>i<j), f i j := by
  classical
  let S := Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2)
  have hS : ∀ a : Fin n × Fin n, a ∈ S ↔ a.1 < a.2 := by simp [S]
  rw [← Finset.sum_subtype S hS (fun p => f p.1 p.2)]
  dsimp only [S]
  rw [Finset.sum_filter,Fintype.sum_prod_type]
  simp_rw [Finset.sum_filter]
theorem cost_comp {n} (e f : Edge n) :
    AlonAdjacent.edgeCost e.val.1 e.val.2 f.val.1 f.val.2 ≤ 3 * (2-2*pairK e f) := by
  rcases e with ⟨⟨i,j⟩,hij⟩
  rcases f with ⟨⟨k,l⟩,hkl⟩
  change i < j at hij
  change k < l at hkl
  by_cases he : i=k ∧ j=l
  · rcases he with ⟨rfl,rfl⟩; norm_num [AlonAdjacent.edgeCost,pairK]
  have h1 : ¬(k=i ∧ l=j ∨ k=j ∧ l=i) := by
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> first | exact he ⟨rfl,rfl⟩ | omega
  have neq : (⟨(i,j),hij⟩:Edge n) ≠ ⟨(k,l),hkl⟩ := fun h=> he (Prod.mk.inj (Subtype.mk.inj h))
  dsimp only
  simp only [AlonAdjacent.edgeCost,if_neg h1,pairK,if_neg neq,touch]
  by_cases h : k=i ∨ k=j ∨ l=i ∨ l=j
  · have hs : i=k ∨ i=l ∨ j=k ∨ j=l := by grind
    norm_num [h,hs]
  · have hs : ¬(i=k ∨ i=l ∨ j=k ∨ j=l) := by grind
    norm_num [h,hs]
theorem select_pivot {n : ℕ} (hn : 2 ≤ n) (w : Fin n → Fin n → ℝ)
    (hw : ∀ i j, i < j → 0 ≤ w i j) :
    ∃ p q : Fin n, p < q ∧ ∀ x ∈ hookSpace (Fin n) (Fin n),
      (∑ i, ∑ j ∈ Finset.univ.filter (fun j=>i<j), w i j * AlonAdjacent.edgeCost p q i j)
      * (∑ t, (x t)^2) ≤ 3 * (∑ i, ∑ j ∈ Finset.univ.filter (fun j=>i<j),
        w i j * ∑ t, x t * (x t - x (t ∘ Equiv.swap i j))) := by
  classical
  let z : Edge n := ⟨(⟨0,by omega⟩,⟨1,by omega⟩),by change 0 < 1; decide⟩
  let W := fun f : Edge n => w f.val.1 f.val.2
  have hw' (f : Edge n) : 0 ≤ W f := hw _ _ f.property
  obtain ⟨e,_,he⟩ := Finset.exists_max_image (Finset.univ : Finset (Edge n))
    (fun a=>∑ f,W f*pairK a f) ⟨z,Finset.mem_univ _⟩
  refine ⟨e.val.1,e.val.2,e.property,?_⟩
  intro x hx
  have hl := hook_weighted W hw' hx e (fun a=>he a (Finset.mem_univ a))
  have hc : ∑ f : Edge n, W f * AlonAdjacent.edgeCost e.val.1 e.val.2 f.val.1 f.val.2 ≤
      3 * ∑ f : Edge n, W f * (2-2*pairK e f) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro f _
    have := mul_le_mul_of_nonneg_left (cost_comp e f) (hw' f)
    linarith only [this]
  have hd : 0 ≤ dot x x := Finset.sum_nonneg fun t _ => mul_self_nonneg _
  have hcc := mul_le_mul_of_nonneg_right hc hd
  have hh : (∑ f, W f * AlonAdjacent.edgeCost e.val.1 e.val.2 f.val.1 f.val.2) * dot x x ≤
      3 * ∑ f, W f * ∑ t, x t * (x t - F f.val.1 f.val.2 x t) := by linarith
  rw [← edge_sum (fun i j => w i j * AlonAdjacent.edgeCost e.val.1 e.val.2 i j),
    ← edge_sum (fun i j => w i j * ∑ t, x t * (x t - x (t ∘ Equiv.swap i j)))]
  simpa only [W, dot,← sq,F] using hh
end HookProjection

namespace AlonFixed

open scoped BigOperators

abbrev Rows (n : ℕ) := Fin n → ℕ

abbrev Boxes {n : ℕ} (shape : Rows n) :=
  {b : Fin n × Fin n // b.2.val < shape b.1}

abbrev Tabloid (n : ℕ) := Fin n → Fin n

def isPartition {n : ℕ} (shape : Rows n) : Prop :=
  Antitone shape ∧ (∑ i, shape i) = n

def dominates {n : ℕ} (σ τ : Rows n) : Prop :=
  ∀ r : ℕ, (∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i => i.val < r), τ i) ≤
    ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i => i.val < r), σ i

/-- A tabloid records the row occupied by each label. The signed column
stabilizer sum of the tabloid of a tableau gives its polytabloid. -/
noncomputable def polytabloid {n : ℕ} {shape : Rows n}
    (T : Boxes shape ≃ Fin n) : Tabloid n → ℝ := by
  classical
  let row (i : Fin n) := (T.symm i).val.1
  let col (i : Fin n) := (T.symm i).val.2
  exact fun tab => ∑ g ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter
      (fun g => ∀ i, col (g i) = col i),
    if tab = (fun i => row (g.symm i)) then (((Equiv.Perm.sign g : ℤˣ) : ℤ) : ℝ) else 0

/-- The tabloid permutation representation uses the delta-function
basis. Polytabloids lie in the subspace of tabloids of the right shape. -/
noncomputable def specht {n : ℕ} (shape : Rows n) : Submodule ℝ (Tabloid n → ℝ) :=
  Submodule.span ℝ (Set.range (fun T : Boxes shape ≃ Fin n => polytabloid T))


theorem shape_le {n : ℕ} (s : Rows n) (total : (∑ i,s i) = n) (i : Fin n) : s i ≤ n := by
  rw [← total]
  exact Finset.single_le_sum (f := s) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

noncomputable def boxEquiv {n : ℕ} (s : Rows n) (total : (∑ i,s i)=n) : Boxes s ≃ Fin n := by
  classical
  let e : Boxes s ≃ (Σ i : Fin n, Fin (s i)) :=
    { toFun := fun b => ⟨b.val.1, ⟨b.val.2.val,b.property⟩⟩
      invFun := fun b => ⟨(b.1,⟨b.2.val, lt_of_lt_of_le b.2.isLt (shape_le s total _)⟩), b.2.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact e.trans (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_sigma,Fintype.card_fin] using total))

def tabRow {n : ℕ} {s : Rows n} (T : Boxes s ≃ Fin n) (i : Fin n) := (T.symm i).val.1

def tabCol {n : ℕ} {s : Rows n} (T : Boxes s ≃ Fin n) (i : Fin n) := (T.symm i).val.2

theorem own_row {n : ℕ} {s : Rows n} (T : Boxes s ≃ Fin n) : polytabloid T (tabRow T) = 1 := by
  classical
  change (∑ g ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun g => ∀ k, tabCol T (g k)=tabCol T k),
    if tabRow T = (fun k => tabRow T (g.symm k)) then (((Equiv.Perm.sign g : ℤˣ) : ℤ) : ℝ) else 0) = 1
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · have h : tabRow T = (fun k => tabRow T ((1 : Equiv.Perm (Fin n)).symm k)) := by funext k; rfl
    rw [if_pos h]; simp
  · intro g hg hg1
    apply if_neg
    intro hr
    apply hg1
    apply Equiv.ext
    intro k
    change g k=k
    apply T.symm.injective
    apply Subtype.ext
    apply Prod.ext
    · have h := congrFun hr (g k)
      change tabRow T (g k) = tabRow T k
      simpa only [g.symm_apply_apply] using h
    · exact (Finset.mem_filter.mp hg).2 k
  · simp

theorem arrange {n : ℕ} {s : Rows n} (total : (∑ k,s k)=n) (r : Fin n) (wide : 2 ≤ s r)
    {i j : Fin n} (ne : i≠j) : ∃ T : Boxes s ≃ Fin n, tabRow T i = tabRow T j := by
  classical
  let T := boxEquiv s total
  have hr := shape_le s total r
  let a : Fin 2 → Boxes s := fun k => ⟨(r,⟨k.val,by omega⟩),by change k.val < s r; omega⟩
  let b : Fin 2 → Fin n := ![i,j]
  have ha : Function.Injective (T ∘ a) := T.injective.comp (by
    intro k l eq
    exact Fin.ext (congrArg (fun h : Boxes s => h.val.2.val) eq))
  have hb : Function.Injective b := by
    intro k l eq
    fin_cases k <;> fin_cases l <;> simp_all [b,Ne.symm ne]
  obtain ⟨f,h⟩ := Equiv.Perm.exists_extending_pair (T ∘ a) b ha hb
  have h0 : (T.trans f) (a 0)=i := h 0
  have h1 : (T.trans f) (a 1)=j := h 1
  exact ⟨T.trans f, by rw [←h0,←h1]; simp only [tabRow,Equiv.symm_apply_apply]; rfl⟩

end AlonFixed

namespace AlonFixed
open scoped BigOperators

noncomputable def colGroup {n : ℕ} {s : Rows n} (T : Boxes s ≃ Fin n) : Finset (Equiv.Perm (Fin n)) := by
  classical
  exact Finset.univ.filter (fun g => ∀ k,tabCol T (g k)=tabCol T k)

@[simp] theorem mem_colGroup {n : ℕ} {s : Rows n} (T : Boxes s ≃ Fin n) (g : Equiv.Perm (Fin n)) :
    g∈colGroup T ↔ ∀ k,tabCol T (g k)=tabCol T k := by classical simp [colGroup]

noncomputable def signReal {n : ℕ} (g : Equiv.Perm (Fin n)) : ℝ := (((Equiv.Perm.sign g : ℤˣ) : ℤ) : ℝ)

theorem poly_formula {n : ℕ} {s : Rows n} (T : Boxes s ≃ Fin n) (tab : Tabloid n) :
    polytabloid T tab = ∑ g ∈ colGroup T, if tab=tabRow T ∘ g.symm then signReal g else 0 := by
  classical rfl

theorem move_comp {A : Type*} (s : Equiv.Perm A) (u v : A→A) :
    u ∘ s = v ↔ u=v ∘ s.symm := by
  constructor
  · intro h; funext k; simpa [Function.comp_def] using congrFun h (s.symm k)
  · intro h; funext k; simpa [Function.comp_def] using congrFun h (s k)

theorem relabel_poly {n : ℕ} {s : Rows n} (T : Boxes s ≃ Fin n) (p : Equiv.Perm (Fin n))
    (tab : Tabloid n) : polytabloid T (tab ∘ p) = polytabloid (T.trans p) tab := by
  classical
  rw [poly_formula,poly_formula]
  apply Finset.sum_equiv (MulAut.conj p).toEquiv
  · intro g
    simp only [mem_colGroup]
    change (∀ k,tabCol T (g k)=tabCol T k) ↔ ∀ k,tabCol T (p.symm (p (g (p.symm k))))=tabCol T (p.symm k)
    simp only [Equiv.symm_apply_apply]
    exact ⟨fun h k => h _,fun h k => by simpa only [Equiv.symm_apply_apply] using h (p k)⟩
  · intro g _
    have hrow : tabRow (T.trans p) ∘ (((MulAut.conj p).toEquiv g).symm) = (tabRow T ∘ g.symm) ∘ p.symm := by
      funext k
      change tabRow T (p.symm (p (g.symm (p.symm k))))=tabRow T (g.symm (p.symm k))
      rw [Equiv.symm_apply_apply]
    have hsign : signReal ((MulAut.conj p).toEquiv g)=signReal g := by
      change signReal (p*g*p⁻¹)=signReal g
      have e : Equiv.Perm.sign (p*g*p⁻¹)=Equiv.Perm.sign g := by
        rw [map_mul,map_mul,map_inv,mul_comm (Equiv.Perm.sign p) (Equiv.Perm.sign g),mul_assoc,mul_inv_cancel,mul_one]
      simp only [signReal,e]
    simp only [hrow,hsign,move_comp p tab (tabRow T ∘ g.symm)]

theorem column_swap {n : ℕ} {s : Rows n} (T : Boxes s ≃ Fin n) {i j : Fin n} (ne : i≠j)
    (same : tabCol T i=tabCol T j) (tab : Tabloid n) :
    polytabloid T (tab ∘ Equiv.swap i j) = -polytabloid T tab := by
  classical
  rw [poly_formula,poly_formula,←Finset.sum_neg_distrib]
  let c := Equiv.swap i j
  apply Finset.sum_equiv (Equiv.mulLeft c)
  · intro g
    simp only [mem_colGroup]
    change (∀ k,tabCol T (g k)=tabCol T k) ↔ ∀ k,tabCol T (c (g k))=tabCol T k
    simp only [c,Equiv.apply_swap_eq_self same]
  · intro g _
    have hrow : tabRow T ∘ ((Equiv.mulLeft c g).symm) = (tabRow T ∘ g.symm) ∘ c.symm := rfl
    have hsign : signReal (Equiv.mulLeft c g) = -signReal g := by
      change signReal (Equiv.swap i j*g) = -signReal g
      simp [signReal,Equiv.Perm.sign_swap ne]
    simp only [hrow,hsign]
    change (if tab ∘ c=tabRow T ∘ g.symm then signReal g else 0) =
      -(if tab=(tabRow T ∘ g.symm) ∘ c.symm then -signReal g else 0)
    by_cases h : tab ∘ c = tabRow T ∘ g.symm
    · simp only [if_pos h,if_pos ((move_comp c _ _).mp h),neg_neg]
    · simp only [if_neg h,if_neg (fun h' => h ((move_comp c _ _).mpr h')),neg_zero]

end AlonFixed

namespace AlonFixed

theorem fixed_vector {n : ℕ} {s : Rows n} (total : (∑ k,s k)=n)
    (r : Fin n) (wide : 2 ≤ s r) {i j : Fin n} (ne : i≠j) :
    ∃ x ∈ specht s, x≠0 ∧ ∀ tab, x (tab ∘ Equiv.swap i j) = x tab := by
  classical
  obtain ⟨T,same⟩ := arrange total r wide ne
  let c := Equiv.swap i j
  let x := polytabloid T + polytabloid (T.trans c)
  have member (U : Boxes s ≃ Fin n) : polytabloid U ∈ specht s :=
    Submodule.subset_span ⟨U,rfl⟩
  refine ⟨x,(specht s).add_mem (member _) (member _),?_,?_⟩
  · intro h
    have h0 := congrFun h (tabRow T)
    have hs : tabRow T ∘ c = tabRow T := funext (Equiv.apply_swap_eq_self same)
    change polytabloid T (tabRow T) + polytabloid (T.trans c) (tabRow T) = 0 at h0
    rw [← relabel_poly,hs,own_row] at h0
    norm_num at h0
  · intro tab
    change polytabloid T (tab ∘ c) + polytabloid (T.trans c) (tab ∘ c) =
      polytabloid T tab + polytabloid (T.trans c) tab
    have hs : (tab ∘ c) ∘ c = tab := by funext k; simp [c,Function.comp_def]
    simp only [← relabel_poly,hs,add_comm]

end AlonFixed

namespace AlonFixed
open scoped BigOperators

theorem outside_polytabloid {n : ℕ} {s : Rows n} (r : Fin n) (two : s r=2)
    (thin : ∀ k≠r,s k≤1) (T : Boxes s ≃ Fin n) : ∃ a, HookProjection.outside a (polytabloid T) := by
  classical
  have unique {k l : Fin n} (hk : (tabCol T k).val ≠ 0) (hl : (tabCol T l).val ≠ 0) : k=l := by
    have coords (j : Fin n) (h : (tabCol T j).val ≠ 0) : tabRow T j=r ∧ (tabCol T j).val=1 := by
      have bound : (tabCol T j).val < s (tabRow T j) := (T.symm j).property
      have row : tabRow T j = r := by
        by_contra other
        have := thin (tabRow T j) other
        omega
      exact ⟨row, by rw [row,two] at bound; omega⟩
    apply T.symm.injective
    apply Subtype.ext
    apply Prod.ext
    · exact (coords k hk).1.trans (coords l hl).1.symm
    · exact Fin.ext ((coords k hk).2.trans (coords l hl).2.symm)
  obtain ⟨a,ex⟩ : ∃ a : Fin n, ∀ k≠a, (tabCol T k).val = 0 := by
    by_cases h : ∃ k : Fin n, (tabCol T k).val ≠ 0
    · obtain ⟨a,ha⟩ := h
      exact ⟨a, fun k ne => by by_contra hk; exact ne (unique hk ha)⟩
    · exact ⟨r,fun k _ => by by_contra hk; exact h ⟨k,hk⟩⟩
  refine ⟨a,fun i j h hi hj => ?_⟩
  funext tab
  exact column_swap T h (Fin.ext ((ex i hi).trans (ex j hj).symm)) tab

theorem specht_le_hook {n : ℕ} {s : Rows n} (r : Fin n) (two : s r=2) (thin : ∀ k≠r,s k≤1) :
    specht s ≤ HookProjection.hookSpace (Fin n) (Fin n) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨T,rfl⟩
  exact Submodule.subset_span (outside_polytabloid r two thin T)

theorem wide_of_dominates {n : ℕ} {σ τ : Rows n} (dom : dominates σ τ) (anti : Antitone τ)
    {r : Fin n} (wide : 2 ≤ τ r) : ∃ k : Fin n, 2 ≤ σ k := by
  let z : Fin n := ⟨0,by have := r.isLt; omega⟩
  have filt : (Finset.univ : Finset (Fin n)).filter (fun i => i.val<1) = {z} := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    exact ⟨fun h => Fin.ext (by change i.val=0; omega),fun h => by rw [h]; exact Nat.zero_lt_succ 0⟩
  have head := dom 1
  simp only [filt,Finset.sum_singleton] at head
  exact ⟨z,wide.trans ((anti (show z≤r from Nat.zero_le _)).trans head)⟩

end AlonFixed

namespace AlonFixed
open scoped BigOperators

noncomputable def energy {n : ℕ} (w : Fin n → Fin n → ℝ) (x : Tabloid n → ℝ) : ℝ :=
  ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), w i j *
    ∑ t, x t * (x t - x (t ∘ Equiv.swap i j))

noncomputable def minEigenvalue {n : ℕ} (s : Rows n) (w : Fin n → Fin n → ℝ) : ℝ :=
  sInf {r | ∃ x ∈ specht s, x ≠ 0 ∧ r = energy w x / (∑ t, (x t)^2)}

private theorem norm_pos {n : ℕ} {x : Tabloid n → ℝ} (hx : x ≠ 0) : 0 < ∑ t, (x t)^2 := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by simpa [funext_iff] using hx
  exact Finset.sum_pos' (fun t _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩

theorem hook_certificate {n : ℕ} {σ τ : Rows n} (hs : isPartition σ) (ht : isPartition τ)
    (hd : dominates σ τ) (r : Fin n) (htwo : τ r = 2) (hthin : ∀ k ≠ r, τ k ≤ 1)
    (w : Fin n → Fin n → ℝ) (hw : ∀ i j, i < j → 0 ≤ w i j) :
    ∃ p q : Fin n, p < q ∧
      let D := ∑ i, ∑ j ∈ Finset.univ.filter (fun j=>i<j), w i j * AlonAdjacent.edgeCost p q i j
      2 * minEigenvalue σ w ≤ D ∧ D ≤ 3 * minEigenvalue τ w := by
  classical
  have hn : 2 ≤ n := by
    have hh := Finset.single_le_sum (f := τ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
    rw [ht.2, htwo] at hh
    exact hh
  obtain ⟨p,q,hpq,hlo⟩ := HookProjection.select_pivot hn w hw
  obtain ⟨r',hr'⟩ := wide_of_dominates hd ht.1 (show 2 ≤ τ r by omega)
  obtain ⟨x,hx,hxn,hxf⟩ := fixed_vector hs.2 r' hr' hpq.ne
  obtain ⟨y,hy,hyn,_⟩ := fixed_vector ht.2 r (show 2 ≤ τ r by omega) hpq.ne
  let D := ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), w i j * AlonAdjacent.edgeCost p q i j
  have D0 : 0 ≤ D := by
    apply Finset.sum_nonneg; intro i _
    apply Finset.sum_nonneg; intro j hj
    apply mul_nonneg (hw _ _ (Finset.mem_filter.mp hj).2)
    unfold AlonAdjacent.edgeCost
    split
    · exact le_rfl
    · split <;> norm_num
  have hσ : minEigenvalue σ w ≤ D / 2 := by
    unfold minEigenvalue
    by_cases bounded : BddBelow {v | ∃ x ∈ specht σ, x ≠ 0 ∧ v = energy w x / (∑ t, (x t)^2)}
    · apply (csInf_le bounded ⟨x,hx,hxn,rfl⟩).trans
      apply (div_le_iff₀ (norm_pos hxn)).mpr
      have hh := AlonAdjacent.weighted_upper hpq.ne x hxf w hw
      change 2*energy w x ≤ D * _ at hh
      linarith
    · rw [Real.sInf_of_not_bddBelow bounded]
      positivity
  have hτ : D/3 ≤ minEigenvalue τ w := by
    unfold minEigenvalue
    apply le_csInf
    · exact ⟨_,y,hy,hyn,rfl⟩
    rintro v ⟨z,hz,hzn,rfl⟩
    apply (le_div_iff₀ (norm_pos hzn)).mpr
    have hh := hlo z ((specht_le_hook r htwo hthin) hz)
    change D * _ ≤ 3 * energy w z at hh
    linarith
  refine ⟨p,q,hpq,?_⟩
  change 2 * minEigenvalue σ w ≤ D ∧ D ≤ 3 * minEigenvalue τ w
  constructor <;> linarith

end AlonFixed
theorem OMA.solution : OMA.R_arxiv_2610_22151_R1.H1 := by
  intro n σ τ hs ht hd r htwo hthin w hw
  exact AlonFixed.hook_certificate hs ht hd r htwo hthin w hw
