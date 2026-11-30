import algebra.FinishCore
import algebra.EdgeProof
import algebra.EdgeLast
import algebra.Right

namespace NearFan

/-- The ballot row and the entire one-flip correction are log-concave at every distance. -/
theorem finished : ∀ n : ℕ, 3 ≤ n → ∀ k : ℕ, 1 ≤ k → F n (k-1)*F n (k+1) ≤ F n k^2 ∧
      ∀ j : ℕ, 2 ≤ j → j+2 ≤ n → N n j (k-1)*N n j (k+1) ≤ N n j k^2 := by
  apply finish_core edge_lc
  intro p q hp hq _
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  obtain ⟨lo,mid,hi⟩ := right_values fan_top fan_penult fan_antepenult a b
  rw [show a.succ+b.succ+4=a+b+6 by omega,show a.succ+2=a+3 by omega,
    show a.succ+b.succ+1=a+b+3 by omega,show a.succ+b.succ+2=a+b+4 by omega,show a.succ+b.succ=a+b+2 by omega,
    lo,mid,hi]
  exact last_numeric a b

end NearFan

#print axioms NearFan.finished
