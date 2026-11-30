import algebra.Interior
import algebra.EdgeRows

namespace NearFan

private theorem small_near {n j k : ℕ} (hn : n≤7) (hk : 1≤k) (hj : 2≤j) (he : j+2≤n) :
    N n j (k-1)*N n j (k+1) ≤ N n j k^2 := by
  by_cases hx : n-2 < k+1
  · rw [N_out hj he hx,mul_zero]; exact sq_nonneg _
  have jh : j≤5 := by omega
  have kh : k≤4 := by omega
  interval_cases n <;> interval_cases j <;> interval_cases k <;> first | omega | decide +kernel

theorem finish_core
    (edge : ∀ {n k : ℕ}, 4≤n → 1≤k → N n 2 (k-1)*N n 2 (k+1) ≤ N n 2 k^2)
    (endpoint : ∀ (p q : ℕ), 0<p → 0<q → 4≤p+q →
      0≤N (p+q+4) (p+2) (p+q+1) ∧
      N (p+q+4) (p+2) (p+q)*N (p+q+4) (p+2) (p+q+2) ≤ N (p+q+4) (p+2) (p+q+1)^2) :
    ∀ n : ℕ, 3≤n → ∀ k : ℕ, 1≤k → F n (k-1)*F n (k+1)≤F n k^2 ∧
      ∀ j : ℕ, 2≤j → j+2≤n → N n j (k-1)*N n j (k+1) ≤ N n j k^2 := by
  intro n hn k hk
  refine ⟨fan_lc hn hk,?_⟩
  intro j hj he
  by_cases lo : n≤7
  · exact small_near lo hk hj he
  by_cases left : j=2
  · subst j; exact edge (by omega) hk
  by_cases right : n-j=2
  · have eq := edge (n:=n) (k:=k) (by omega) hk
    have e (u:ℕ) : N n 2 u = N n j u := by calc
      _ = N n (n-j) u := by rw [right]
      _ = _ := N_reflect (by omega) u
    simpa only [e] using eq
  obtain ⟨p,rfl⟩ : ∃ p:ℕ,j=p+2 := ⟨j-2,by omega⟩
  obtain ⟨q,rfl⟩ : ∃ q:ℕ,n=p+q+4 := ⟨n-p-4,by omega⟩
  have hp : 0<p := by omega
  have hq : 0<q := by omega
  have hs : 4≤p+q := by omega
  obtain ⟨h0,hl⟩ := endpoint p q hp hq hs
  by_cases ht : k≤p+q
  · exact interior_lc p q hp hq hs h0 hk ht
  by_cases ht' : k=p+q+1
  · subst k; simpa using hl
  rw [N_out hj he (by omega : p+q+4-2 < k+1),mul_zero]; exact sq_nonneg _

end NearFan
