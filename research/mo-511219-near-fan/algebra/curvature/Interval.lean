import algebra.curvature.Signs

namespace AssociaCurvature
open NearFan

/-- A discretely concave sequence is nonnegative between nonnegative endpoints. -/
theorem nonneg_of_discrete_concavity (f : ℕ → ℚ) (n : ℕ)
    (h0 : 0 ≤ f 0) (hn : 0 ≤ f n)
    (hc : ∀ j, j+2 ≤ n → f j+f (j+2) ≤ 2*f (j+1)) :
    ∀ i, i ≤ n → 0 ≤ f i := by
  have desc : ∀ t j, j+1+t ≤ n → f (j+1)<0 → f (j+1)<f j → f (j+1+t)<0 := by
    intro t
    induction t with
    | zero => intro j hj hb hs; exact hb
    | succ t ih =>
      intro j hj hb hs
      have rise := hc j (by omega)
      have less : f (j+2) < f (j+1) := by linarith
      have tail := ih (j+1) (by omega) (lt_trans less hb) less
      rw [show j+1+(t+1)=j+1+1+t by omega]
      exact tail
  intro i
  induction i with
  | zero => exact fun _ => h0
  | succ i hi =>
    intro he
    by_contra! bad
    have prev := hi (by omega)
    have neg := desc (n-(i+1)) i (by omega) bad (by linarith)
    rw [show i+1+(n-(i+1))=n by omega] at neg
    linarith

/-- Nonnegative endpoints of the unnormalized sequence suffice when normalized curvature
is nonpositive. This statement produces nonnegativity and ordinary log-concavity together. -/
theorem interval_lc (f : ℕ → ℚ) (s n : ℕ) (hs : 0<s)
    (h0 : 0 ≤ f 0) (hn : 0 ≤ f n)
    (hc : ∀ j, j+2 ≤ n → curv s j (f j) (f (j+1)) (f (j+2)) ≤ 0) :
    (∀ j, j ≤ n → 0 ≤ f j) ∧ (∀ j, j+2 ≤ n → f j*f (j+2) ≤ (f (j+1))^2) := by
  have gp (k : ℕ) : 0 < g s k := by
    simp only [g,Nat.multichoose_eq]
    exact_mod_cast Nat.choose_pos (by omega : k ≤ s+k-1)
  let norm := fun j => f j/g s j
  have nc (j : ℕ) (hj : j+2 ≤ n) : norm j + norm (j+2) ≤ 2*norm (j+1) := by
    have h := hc j hj
    rw [normalized_curv hs] at h
    have sf : (0:ℚ) < s := by exact_mod_cast hs
    have pos : 0 < ((s:ℚ)+j)*(s+j+1)*g s j := by have := gp j; positivity
    have val := nonpos_of_mul_nonpos_right h pos
    dsimp [norm]
    ring_nf at val ⊢
    linarith
  have nneg := nonneg_of_discrete_concavity norm n (div_nonneg h0 (gp 0).le)
    (div_nonneg hn (gp n).le) nc
  have raw (j : ℕ) (hj : j ≤ n) : 0 ≤ f j := by
    apply (div_le_div_iff_of_pos_right (gp j)).mp
    simpa [norm] using nneg j hj
  refine ⟨raw, ?_⟩
  intro j hj
  exact lc_of_curv (by exact_mod_cast hs) (by positivity) (raw j (by omega)) (raw (j+2) hj) (hc j hj)

end AssociaCurvature
