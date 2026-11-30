import Mathlib

namespace AssociaGrowth
open Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]
noncomputable def active (G : SimpleGraph V) (S : Finset V) :=
  S.filter fun x => ∃ y ∈ S, G.Adj x y
noncomputable def weight (G : SimpleGraph V) (S : Finset V) : ℝ :=
  4 ^ (active G S).card
noncomputable def mass (G : SimpleGraph V) (j : ℕ) : ℝ :=
  ∑ S ∈ (univ : Finset V).powersetCard j, weight G S
omit [Fintype V] [DecidableEq V] in
@[simp] theorem mem_active (G : SimpleGraph V) (S : Finset V) (x : V) : x ∈ active G S ↔ x∈S ∧ ∃ y ∈ S,G.Adj x y := Finset.mem_filter

omit [Fintype V] in
private theorem outside (G : SimpleGraph V) (S : Finset V) (x : V)
    (h : ¬∃ y ∈ S, G.Adj x y) : weight G (insert x S)=weight G S := by
  have eq : active G (insert x S) = active G S := by
    ext z
    simp only [mem_active, mem_insert]
    constructor
    · rintro ⟨hz,y,hy,adj⟩
      rcases hz with rfl|hz
      · rcases hy with rfl|hy
        · exact False.elim (G.irrefl adj)
        · exact False.elim (h ⟨_,hy,adj⟩)
      · rcases hy with rfl|hy
        · exact False.elim (h ⟨_,hz,adj.symm⟩)
        · exact ⟨hz,y,hy,adj⟩
    · rintro ⟨hz,y,hy,adj⟩;exact ⟨Or.inr hz,y,Or.inr hy,adj⟩
  simp [weight,eq]

private theorem insertion (G : SimpleGraph V) [DecidableRel G.Adj] (deg : ∀ x, G.degree x ≤ 4)
    (S : Finset V) (x : V) : weight G (insert x S) ≤ 1024*weight G S := by
  have sub : active G (insert x S) ⊆ insert x (active G S ∪ G.neighborFinset x) := by
    intro z hz
    obtain ⟨hz,⟨w,hw,hwz⟩⟩ := (mem_active ..).mp hz
    rcases mem_insert.mp hz with rfl|hz
    · exact mem_insert_self .. 
    apply mem_insert_of_mem
    rcases mem_insert.mp hw with rfl|hw
    · exact mem_union_right _ ((G.mem_neighborFinset _ _).mpr hwz.symm)
    · exact mem_union_left _ ((mem_active ..).mpr ⟨hz,w,hw,hwz⟩)
  have size := card_le_card sub
  have hi := card_insert_le x (active G S ∪ G.neighborFinset x)
  have hu := card_union_le (active G S) (G.neighborFinset x)
  have hd : (G.neighborFinset x).card ≤ 4 := deg x
  calc
    weight G (insert x S) ≤ (4:ℝ)^((active G S).card+5) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    _ = _ := by rw [pow_add];unfold weight;ring

private theorem local_sum (G : SimpleGraph V) [DecidableRel G.Adj] (deg : ∀ x, G.degree x≤4)
    (S : Finset V) :
    ∑ x ∈ univ \ S, weight G (insert x S) ≤
      (((Fintype.card V - S.card : ℕ):ℝ) + 4092*S.card) * weight G S := by
  let D := univ \ S
  let bad := D.filter (fun x => ∃ y ∈ S, G.Adj x y)
  have sub : bad ⊆ S.biUnion (fun y => G.neighborFinset y) := by
    intro x hx
    obtain ⟨y,hy,adj⟩ := (mem_filter.mp hx).2
    exact mem_biUnion.mpr ⟨y,hy,(G.mem_neighborFinset _ _).mpr adj.symm⟩
  have maxbad : bad.card ≤ 4*S.card := calc
    _ ≤ _ := card_le_card sub
    _ ≤ ∑ y ∈ S, (G.neighborFinset y).card := card_biUnion_le
    _ ≤ ∑ _ ∈ S, 4 := sum_le_sum fun x _ => deg x
    _ = _ := by simp [mul_comm]
  have total : D.card = Fintype.card V - S.card := by simp [D,card_sdiff_of_subset]
  have estimate (x : V) : weight G (insert x S) ≤
      (1 + 1023*(if ∃ y ∈ S,G.Adj x y then (1:ℝ) else 0))*weight G S := by
    by_cases hx : ∃ y ∈ S,G.Adj x y
    · norm_num [hx];exact insertion G deg S x
    · simp [hx,outside G S x hx]
  calc
    _ ≤ ∑ x ∈ D, (1 + 1023*(if ∃ y ∈ S,G.Adj x y then (1:ℝ) else 0))*weight G S :=
      sum_le_sum fun x _ => estimate x
    _ = ((D.card:ℝ)+1023*bad.card)*weight G S := by
      rw [←sum_mul,sum_add_distrib,←mul_sum,sum_boole];simp [bad]
    _ ≤ _ := by
      rw [total]
      apply mul_le_mul_of_nonneg_right _ (by unfold weight;positivity)
      have b : (bad.card:ℝ) ≤ 4*S.card := by exact_mod_cast maxbad
      linarith

private theorem count_extensions (j : ℕ) (w : Finset V → ℝ) :
    (∑ S ∈ (univ : Finset V).powersetCard j, ∑ x ∈ univ \ S, w (insert x S)) =
    (j+1 : ℕ) * ∑ S ∈ (univ : Finset V).powersetCard (j+1), w S := by
  classical
  let A := (univ : Finset V).powersetCard j
  let B := (univ : Finset V).powersetCard (j+1)
  have eq : (∑ S ∈ A, ∑ x ∈ univ \ S, w (insert x S)) = ∑ S ∈ B, ∑ _x ∈ S, w S := by
    rw [sum_sigma',sum_sigma']
    apply sum_nbij' (fun p => ⟨insert p.2 p.1,p.2⟩) (fun p => ⟨p.1.erase p.2,p.2⟩)
    · rintro ⟨s,x⟩ h
      simp only [mem_sigma,A,B,mem_powersetCard,subset_univ,true_and,mem_sdiff,mem_univ] at h ⊢
      exact ⟨by rw [card_insert_of_notMem h.2,h.1],mem_insert_self ..⟩
    · rintro ⟨s,x⟩ h
      simp only [mem_sigma,A,B,mem_powersetCard,subset_univ,true_and,mem_sdiff,mem_univ] at h ⊢
      exact ⟨by rw [card_erase_of_mem h.2,h.1];omega,notMem_erase x s⟩
    · rintro ⟨s,x⟩ h
      have hx : x ∉ s := (mem_sdiff.mp (mem_sigma.mp h).2).2
      simp [erase_insert hx]
    · rintro ⟨s,x⟩ h
      simp [insert_erase (mem_sigma.mp h).2]
    · simp
  rw [eq, mul_sum]
  apply sum_congr rfl
  intro s hs
  have h := (mem_powersetCard.mp hs).2
  simp [h]

theorem growth_bound (G : SimpleGraph V) [DecidableRel G.Adj] (deg : ∀ x, G.degree x≤4)
    {j : ℕ} (hj : j≤Fintype.card V) :
    mass G j ≤ ((Fintype.card V).choose j : ℝ) *
      ∏ i ∈ range j, (1 + (4092:ℝ)*i/((Fintype.card V:ℝ)-i)) := by
  let d := Fintype.card V
  change mass G j ≤ (d.choose j : ℝ) * ∏ i ∈ range j, (1 + (4092:ℝ)*i/((d:ℝ)-i))
  induction j with
  | zero => simp [mass,weight,active]
  | succ j ih =>
    have lt : j<d := hj
    have step := calc
      (j+1:ℕ) * mass G (j+1) =
          ∑ S ∈ (univ : Finset V).powersetCard j, ∑ x ∈ univ \ S, weight G (insert x S) :=
        (count_extensions j (weight G)).symm
      _ ≤ ∑ S ∈ (univ : Finset V).powersetCard j,
          (((d-j:ℕ):ℝ)+4092*j)*weight G S := by
        apply sum_le_sum
        intro S hS
        simpa only [(mem_powersetCard.mp hS).2] using local_sum G deg S
      _ = (((d-j:ℕ):ℝ)+4092*j)*mass G j := (mul_sum ..).symm
    have hchoose : (d.choose (j+1):ℝ)*(j+1)=(d.choose j:ℝ)*(d-j:ℕ) := by
      exact_mod_cast Nat.choose_succ_right_eq d j
    have pos : (0:ℝ)<d-j := by apply sub_pos.mpr;exact_mod_cast lt
    have p : 0 < (j:ℝ)+1 := by positivity
    apply (mul_le_mul_iff_right₀ p).mp
    rw [prod_range_succ]
    have upper := mul_le_mul_of_nonneg_left (ih lt.le) (by positivity :
      0 ≤ ((d-j:ℕ):ℝ)+4092*j)
    push_cast [Nat.cast_sub lt.le] at hchoose step upper
    let P : ℝ := ∏ i ∈ range j, (1 + (4092:ℝ)*i/((d:ℝ)-i))
    have fact : (d:ℝ)-j+4092*j = ((d:ℝ)-j)*(1+4092*j/((d:ℝ)-j)) := by
      field_simp [pos.ne']
    calc
      _ ≤ _ := step.trans upper
      _ = (d.choose j : ℝ)*((d:ℝ)-j)*P*(1+4092*j/((d:ℝ)-j)) := by rw [fact];dsimp [P];ring
      _ = _ := by rw [←hchoose];dsimp [P];ring

theorem weight_insert_le (G : SimpleGraph V) [DecidableRel G.Adj] (deg : ∀ x, G.degree x ≤ 4)
    (S : Finset V) (x : V) : weight G (insert x S) ≤ 1024 * weight G S :=
  insertion G deg S x

theorem sum_insert_layer (j : ℕ) (w : Finset V → ℝ) :
    (∑ S ∈ (univ : Finset V).powersetCard j, ∑ x ∈ univ \ S, w (insert x S)) =
    (j+1 : ℕ) * ∑ S ∈ (univ : Finset V).powersetCard (j+1), w S :=
  count_extensions j w

end AssociaGrowth
#print axioms AssociaGrowth.growth_bound
