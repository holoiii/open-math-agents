import sparse.Lower
import fan.Partner

namespace AssociaSparse
open OMA.S_mo_511219 AssociaPurity AssocPivot

private theorem protected_side {n} {T : Tri n} {p q : Fin n}
    (present : Present T p q) {z : Fin n × Fin n} (mem : z ∈ T.val) :
    ¬Crosses z (p,q) := by
  rcases z with ⟨a,b⟩
  have h := compat (.inl mem) present
  exact fun c => c.elim h.1 h.2

private theorem crossed_diag {n} {d e : Fin n × Fin n} (c : Crosses d e) : IsDiag n d := by
  have := e.1.isLt;have := e.2.isLt
  simp only [Crosses,Fin.lt_def] at c
  unfold IsDiag;omega

/-- Every diagonal in a maximal noncrossing family is flippable. -/
theorem exchangeable {n : ℕ} (hn : 3 ≤ n) : Exchangeable n := by
  classical
  intro T e
  rcases e with ⟨a,b⟩
  intro ab
  let start : Fin n := ⟨0,by omega⟩
  let stop : Fin n := ⟨n-1,by omega⟩
  have root : Present T start stop := Or.inr (Or.inr
    ⟨rfl,by dsimp [stop];omega,by change 0 < n-1;omega⟩)
  have diag := T.prop.1 _ ab
  have diff : (start,stop) ≠ (a,b) := by
    rintro eq
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj eq
    apply diag.2
    exact ⟨h₁ ▸ rfl,by rw [←h₂];dsimp [stop];omega⟩
  obtain ⟨p,ap,pb,apSide,pbSide⟩ := split_point T (.inl ab) diag.1
  have pure (U : Tri n) : U.val.card=T.val.card := by rw [triangulation_card hn U,triangulation_card hn T]
  obtain ⟨x,xa,xas,xbs⟩|⟨x,bx,axs,bxs⟩ := AssociaPartner.parent_triangle T ab root
    (show start ≤ a from Nat.zero_le _) (show b ≤ stop by change b.val≤n-1;omega) diff
  · have cross : Crosses (x,p) (a,b) := Or.inl ⟨xa,ap,pb⟩
    obtain ⟨V,hV⟩ := exchange T (a,b) (x,p) pure ab (crossed_diag cross) cross (by
      intro z hz h
      have h₁ := protected_side xas hz
      have h₂ := protected_side xbs hz
      have h₃ := protected_side apSide hz
      have h₄ := protected_side pbSide hz
      simp only [Crosses,Fin.lt_def] at h h₁ h₂ h₃ h₄
      simp only [Fin.lt_def] at xa ap pb
      apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega)
    exact ⟨V,(x,p),cross.symm,hV⟩
  · have cross : Crosses (p,x) (a,b) := Or.inr ⟨ap,pb,bx⟩
    obtain ⟨V,hV⟩ := exchange T (a,b) (p,x) pure ab (crossed_diag cross) cross (by
      intro z hz h
      have h₁ := protected_side axs hz
      have h₂ := protected_side bxs hz
      have h₃ := protected_side apSide hz
      have h₄ := protected_side pbSide hz
      simp only [Crosses,Fin.lt_def] at h h₁ h₂ h₃ h₄
      simp only [Fin.lt_def] at bx ap pb
      apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega)
    exact ⟨V,(p,x),cross.symm,hV⟩

theorem shell_binomial_lower {n : ℕ} (hn : 3 ≤ n) (T : Tri n) (k : ℕ) :
    (n-3).choose k ≤ s n T k := all_shell_lower hn (exchangeable hn) T k
end AssociaSparse
#print axioms AssociaSparse.shell_binomial_lower
