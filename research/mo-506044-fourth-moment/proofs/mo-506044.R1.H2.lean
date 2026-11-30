import OMAReductions.R_mo_506044_R1
import Mathlib


/-! Sharp constant for pair weights on triples of six points.
The proof splits the twenty sums into ten complementary pairs. The odd
part comes from six centered vertex degrees, and its second and fourth
moments can be evaluated explicitly. The even component enters the bound
through its total squared norm. A three-vertex class attains equality.
Source: Brendan McKay, https://mathoverflow.net/questions/506044 .
-/

open Finset
namespace QuarticSix

/-- Representatives of complementary triples on six vertices. -/
def reps : Finset (Finset (Fin 6)) :=
  ((Finset.univ : Finset (Fin 6)).powersetCard 3).filter (fun s => (0 : Fin 6) ∈ s)

/-- The sum of the centered vertex weights on a triple. -/
def odd (a : Fin 6 → ℝ) (s : Finset (Fin 6)) : ℝ := ∑ i∈s, a i

end QuarticSix

open Finset
namespace QuarticSix

theorem sum_reps (f : Finset (Fin 6) → ℝ) :
    (∑ s∈reps, f s) =
      f {0,1,2} + f {0,1,3} + f {0,1,4} + f {0,1,5} + f {0,2,3} + f {0,2,4} + f {0,2,5} + f {0,3,4} + f {0,3,5} + f {0,4,5} := by
  rw [show reps = {{0,1,2},{0,1,3},{0,1,4},{0,1,5},{0,2,3},{0,2,4},{0,2,5},{0,3,4},{0,3,5},{0,4,5}} by decide +kernel]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  ring

private theorem sum_six (f : Fin 6 → ℝ) :
    (∑ i, f i) = f 0+f 1+f 2+f 3+f 4+f 5 := by
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  change f 0+(f 1+(f 2+(f 3+(f 4+f 5)))) = _
  ring

private theorem triple (a : Fin 6 → ℝ) (i j : Fin 6)
    (hi : 0≠i) (hj : 0≠j) (ij : i≠j) :
    odd a {0,i,j} = a 0 + a i + a j := by
  simp [odd, hi, hj, ij, add_assoc]

/-- Complementation and the zero-sum constraint turn the two power sums on
ten triples into symmetric polynomials in the six vertex weights. -/
theorem odd_moments (a : Fin 6→ℝ) (hz : ∑ i,a i=0) :
    (∑ s∈reps,(odd a s)^2) = 3*(∑ i,a i^2) ∧
    (∑ s∈reps,(odd a s)^4) = 3*((∑ i,a i^2)^2-(∑ i,a i^4)) := by
  rw [sum_six] at hz
  have last : a 5 = -(a 0+a 1+a 2+a 3+a 4) := by linarith
  constructor <;> rw [sum_reps] <;>
    simp (disch := decide) only [sum_six, triple, last] <;> ring

/-- The odd component on complementary triples in six vertices has normalized
fourth moment at most 5/18. One pair accounts for at most half its quadratic mass. -/
theorem odd_bound (a : Fin 6→ℝ) (hz : ∑ i,a i=0) :
    (∑ s∈reps,(odd a s)^2) = 3*(∑ i,a i^2) ∧
    (∑ s∈reps,(odd a s)^4) ≤ (5/18:ℝ)*(∑ s∈reps,(odd a s)^2)^2 ∧
    ∀ s∈reps, (odd a s)^2 ≤ (∑ t∈reps,(odd a t)^2)/2 := by
  obtain ⟨two,four⟩ := odd_moments a hz
  refine ⟨two, ?_, ?_⟩
  · have cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 6))
      (fun _ => (1:ℝ)) (fun i => a i^2)
    simp only [one_mul, one_pow, Finset.sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, Nat.cast_ofNat, ←pow_mul] at cs
    rw [four,two]
    nlinarith
  · intro s hs
    have card : s.card=3 := by simpa [reps] using (Finset.mem_filter.mp hs).1
    have compl_card : sᶜ.card=3 := by simp [Finset.card_compl,card]
    have cs (t : Finset (Fin 6)) : (∑ i∈t,a i)^2 ≤ (t.card:ℝ) * ∑ i∈t,a i^2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq t (fun _ => (1:ℝ)) a
    have hc := cs sᶜ
    have hh := cs s
    rw [card] at hh
    rw [compl_card] at hc
    have flip : (∑ i∈sᶜ,a i) = -(∑ i∈s,a i) := by linarith [Finset.sum_add_sum_compl s a]
    have squares := Finset.sum_add_sum_compl s (fun i => a i^2)
    rw [flip, neg_sq] at hc
    rw [two]; unfold odd
    norm_num at hc hh
    nlinarith

end QuarticSix


namespace QuarticSix
open Finset OMA.S_mo_506044

private theorem edge_incidence (W E : Finset (Fin 6)) (h : E.card = 2) :
    (W.filter (· ∈ E)).card + (if E ⊆ Wᶜ then 1 else 0) =
      1 + (if E ⊆ W then 1 else 0) := by
  obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp h
  have ht : W.filter (· ∈ ({i,j} : Finset (Fin 6))) =
      ({i,j} : Finset (Fin 6)).filter (· ∈ W) := by ext x; simp [and_comm]
  rw [ht]
  by_cases hi : i ∈ W <;> by_cases hj : j ∈ W <;>
    simp [Finset.filter_insert, Finset.filter_singleton, insert_subset_iff, hi, hj, ne]

private theorem paired_sum (F : Finset (Fin 6) → ℝ) :
    (∑ W ∈ (univ : Finset (Fin 6)).powersetCard 3, F W) =
      ∑ W ∈ reps, (F W + F Wᶜ) := by
  have split : (univ : Finset (Fin 6)).powersetCard 3 =
      reps ∪ reps.image (fun W => Wᶜ) := by decide +kernel
  have separate : Disjoint reps (reps.image (fun W => Wᶜ)) := by decide +kernel
  rw [split, sum_union separate, sum_image, sum_add_distrib]
  exact fun _ _ _ _ eq => compl_injective eq

/-- Centering the six weighted degrees identifies the odd part of every triple score. -/
theorem pairing (w : Finset (Fin 6) → ℝ) :
    ∃ (a : Fin 6 → ℝ) (e : Finset (Fin 6) → ℝ), (∑ i, a i) = 0 ∧
      moment 3 2 w = 2 * ∑ W ∈ reps, ((e W)^2 + (odd a W)^2) ∧
      moment 3 4 w = 2 * ∑ W ∈ reps, ((e W)^4 + 6*(e W)^2*(odd a W)^2 + (odd a W)^4) := by
  classical
  let edges := (univ : Finset (Fin 6)).powersetCard 2
  let score (W : Finset (Fin 6)) := ∑ E ∈ W.powersetCard 2, w E
  let deg (i : Fin 6) := ∑ E ∈ edges, if i ∈ E then w E else 0
  let T := ∑ E ∈ edges, w E
  let a (i : Fin 6) := deg i / 2 - T / 6
  let e (W : Finset (Fin 6)) := (score W + score Wᶜ) / 2
  have expand (W : Finset (Fin 6)) :
      score W = ∑ E ∈ edges, if E ⊆ W then w E else 0 := by
    have eqs : edges.filter (· ⊆ W) = W.powersetCard 2 := by
      ext E
      simp [edges, mem_powersetCard, and_comm]
    rw [← sum_filter, eqs]
  have count (W : Finset (Fin 6)) :
      ∑ i ∈ W, deg i = score W + T - score Wᶜ := by
    rw [expand, expand]
    simp only [deg, T, ← sum_add_distrib, ← sum_sub_distrib]
    rw [sum_comm]
    apply sum_congr rfl
    intro E hE
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have h := edge_incidence W E (mem_powersetCard.mp hE).2
    by_cases s : E ⊆ W <;> by_cases t : E ⊆ Wᶜ
    all_goals
      simp only [s, t, ↓reduceIte] at h ⊢
      first
      | rw [show (W.filter (· ∈ E)).card = 0 by omega]
      | rw [show (W.filter (· ∈ E)).card = 1 by omega]
      | rw [show (W.filter (· ∈ E)).card = 2 by omega]
      push_cast
      ring
  have total : (∑ i, deg i) = 2*T := by
    have emp : (∅ : Finset (Fin 6)).powersetCard 2 = ∅ := by decide
    simpa [score, T, edges, emp, two_mul] using count univ
  have odd_eq (W : Finset (Fin 6)) (hw : W ∈ reps) :
      odd a W = (score W - score Wᶜ) / 2 := by
    have hz := (mem_powersetCard.mp (mem_filter.mp hw).1).2
    simp only [odd, a, sum_sub_distrib, ←sum_div, sum_const, hz, nsmul_eq_mul]
    rw [count]
    ring
  refine ⟨a, e, ?_, ?_, ?_⟩
  · simp only [a, sum_sub_distrib, ←sum_div, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, total]
    ring
  · unfold moment
    rw [paired_sum, mul_sum]
    apply sum_congr rfl
    intro W hw
    change (score W)^2 + (score Wᶜ)^2 = _
    rw [odd_eq W hw]
    dsimp only [e]
    ring
  · unfold moment
    rw [paired_sum, mul_sum]
    apply sum_congr rfl
    intro W hw
    change (score W)^4 + (score Wᶜ)^4 = _
    rw [odd_eq W hw]
    dsimp only [e]
    ring

end QuarticSix


namespace QuarticSix

open Finset

/-- Optimization after splitting the complementary triples into their even and odd parts. -/
theorem bound_from_moments {ι : Type*} (s : Finset ι) (e o : ι → ℝ)
    (h4 : (∑ i ∈ s, (o i)^4) ≤ (5/18:ℝ) * (∑ i ∈ s, (o i)^2)^2)
    (hi : ∀ i ∈ s, (o i)^2 ≤ (∑ j ∈ s, (o j)^2)/2) :
    2 * (∑ i ∈ s, ((e i)^4 + 6*(e i)^2*(o i)^2 + (o i)^4)) ≤
      (71/124:ℝ) * (2 * (∑ i ∈ s, ((e i)^2 + (o i)^2)))^2 := by
  let E := ∑ i ∈ s, (e i)^2
  let O := ∑ i ∈ s, (o i)^2
  have he : (∑ i ∈ s, (e i)^4) ≤ E^2 := by
    simpa only [E, ← pow_mul, Nat.reduceMul] using
      (Finset.sum_sq_le_sq_sum_of_nonneg (s := s) (f := fun i => (e i)^2)
        (fun i _ => sq_nonneg _))
  have cross : (∑ i ∈ s, 6*(e i)^2*(o i)^2) ≤ 3*E*O := by
    calc
      _ ≤ ∑ i ∈ s, (6*(e i)^2)*(O/2) := Finset.sum_le_sum fun i h =>
        mul_le_mul_of_nonneg_left (hi i h) (by positivity)
      _ = _ := by simp only [← Finset.sum_mul, ← Finset.mul_sum, E]; ring
  simp only [Finset.sum_add_distrib]
  change (∑ i ∈ s, (o i)^4) ≤ (5/18:ℝ)*O^2 at h4
  change 2 * (_ + _ + _) ≤ (71/124:ℝ)*(2*(E+O))^2
  nlinarith only [he, cross, h4, sq_nonneg (9*E-22*O)]

end QuarticSix


namespace MO506044
open Finset OMA.S_mo_506044

private theorem real_choose_two (n : ℕ) : (n.choose 2 : ℝ) = (n:ℝ)*(n-1)/2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.choose_succ_succ n 1, Nat.choose_one_right]
    push_cast
    rw [ih]
    ring

theorem weight_total {v : ℕ} (A W : Finset (Fin v)) (α β : ℝ) :
    ∑ e ∈ W.powersetCard 2, twoClass A α β e =
      (W.card.choose 2 : ℝ)*α + ((W∩A).card.choose 2 : ℝ)*(1-α) +
        ((W\A).card.choose 2 : ℝ)*(β-α) := by
  classical
  have h₁ : (W.powersetCard 2).filter (· ⊆ A) = (W∩A).powersetCard 2 := by
    ext e; simp only [mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨⟨h,c⟩,a⟩; exact ⟨subset_inter h a,c⟩
    · rintro ⟨h,c⟩; exact ⟨⟨h.trans inter_subset_left,c⟩,h.trans inter_subset_right⟩
  have h₂ : (W.powersetCard 2).filter (fun e => Disjoint e A) = (W\A).powersetCard 2 := by
    ext e; simp only [mem_filter, mem_powersetCard,subset_sdiff]; tauto
  calc
    _ = ∑ e ∈ W.powersetCard 2, (α + (if e ⊆ A then 1-α else 0) +
            (if Disjoint e A then β-α else 0)) := by
      apply sum_congr rfl; intro e he
      have ec := (mem_powersetCard.mp he).2
      by_cases h : e ⊆ A
      · have hd : ¬ Disjoint e A := by
          intro hd
          have h0 := ((disjoint_self_iff_empty e).mp (hd.mono_right h))
          simp [h0] at ec
        simp [twoClass,h,hd]
      · by_cases hd : Disjoint e A <;> simp [twoClass,h,hd]
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.sum_filter, h₁, h₂, sum_const,
        card_powersetCard, nsmul_eq_mul]


end MO506044


namespace MO506044
open Finset OMA.S_mo_506044
private def sixA : Finset (Fin 6) := {0,1,2}
private def sixSlice := (univ : Finset (Fin 6)).powersetCard 3
private def sixIndex (W : Finset (Fin 6)) := (W ∩ sixA).card
private def sixTerm (a b : ℝ) (j : ℕ) : ℝ :=
  if j=0 then 3*b else if j=1 then 2*a+b else if j=2 then 1+2*a else 3

theorem six_moment (p : ℕ) (a b : ℝ) : moment 3 p (twoClass sixA a b) =
    (3*b)^p + 9*(2*a+b)^p + 9*(1+2*a)^p + 3^p := by
  have term (W : Finset (Fin 6)) (hW : W ∈ sixSlice) :
      ∑ e ∈ W.powersetCard 2, twoClass sixA a b e = sixTerm a b (sixIndex W) := by
    have hw := (mem_powersetCard.mp hW).2
    have hb := card_sdiff_add_card_inter W sixA
    have hj : sixIndex W ≤ 3 := (card_le_card inter_subset_left).trans (le_of_eq hw)
    rw [weight_total, hw]
    change _ = sixTerm a b ((W∩sixA).card)
    change (W∩sixA).card ≤ 3 at hj
    interval_cases hc : (W ∩ sixA).card <;>
      have ht : (W\sixA).card = _ := Nat.eq_sub_of_add_eq (hb.trans hw) <;>
      norm_num [ht,sixTerm,Nat.choose] <;> ring
  have ct : ∀ j : Fin 4, (sixSlice.filter (fun W => sixIndex W = j.val)).card =
      (if j.val=0 ∨ j.val=3 then 1 else 9) := by decide +kernel
  have ht : ∀ W ∈ sixSlice, sixIndex W ∈ range 4 := by
    intro W hW
    have h1 : sixIndex W ≤ W.card := card_le_card inter_subset_left
    have h2 := (mem_powersetCard.mp hW).2
    exact mem_range.mpr (by omega)
  calc
    _ = ∑ W ∈ sixSlice, (sixTerm a b (sixIndex W))^p := by
      apply sum_congr rfl; intro W hW; rw [term W hW]
    _ = ∑ j ∈ range 4, ∑ W ∈ sixSlice.filter (fun W => sixIndex W = j), (sixTerm a b (sixIndex W))^p :=
      (sum_fiberwise_of_maps_to ht _).symm
    _ = ∑ j ∈ range 4, ((sixSlice.filter (fun W => sixIndex W = j)).card : ℝ) * (sixTerm a b j)^p := by
      apply sum_congr rfl; intro j _
      rw [← nsmul_eq_mul, ← sum_const]
      apply sum_congr rfl; intro W h; rw [(mem_filter.mp h).2]
    _ = _ := by
      rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one]
      have c0 := ct 0
      have c1 := ct 1
      have c2 := ct 2
      have c3 := ct 3
      norm_num at c0 c1 c2 c3
      simp only [c0,c1,c2,c3]
      norm_num [sixTerm]

theorem six_witness :
    ∃ (A : Finset (Fin 6)) (α β : ℝ), 0 < moment 3 2 (twoClass A α β) ∧
      moment 3 4 (twoClass A α β) = (71/124:ℝ)*(moment 3 2 (twoClass A α β))^2 := by
  let r := Real.sqrt 44
  let a := (3*r-44)/70
  let b := (53-6*r)/35
  refine ⟨sixA,a,b,?_,?_⟩
  · rw [six_moment]; positivity
  · rw [six_moment,six_moment]
    have hr : r^2=44 := Real.sq_sqrt (by norm_num)
    dsimp [a,b]
    linear_combination (norm := ring) (32076/37975 - 729*r^2/37975)*hr
end MO506044

theorem OMA.solution : OMA.R_mo_506044_R1.H2 := by
  refine ⟨?_, MO506044.six_witness⟩
  intro w
  obtain ⟨a,e,hz,hm₂,hm₄⟩ := QuarticSix.pairing w
  obtain ⟨_,hf,hc⟩ := QuarticSix.odd_bound a hz
  rw [hm₂, hm₄]
  exact QuarticSix.bound_from_moments QuarticSix.reps e (QuarticSix.odd a) hf hc
