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

private theorem six_bound : (71/124 : ℝ) ∈ OMA.S_mo_506044.admissible 6 3 := by
  intro w
  obtain ⟨a,e,hz,hm₂,hm₄⟩ := QuarticSix.pairing w
  obtain ⟨_,hf,hc⟩ := QuarticSix.odd_bound a hz
  rw [hm₂, hm₄]
  exact QuarticSix.bound_from_moments QuarticSix.reps e (QuarticSix.odd a) hf hc




open Finset
namespace QuarticVariation

/-- Coordinate transitivity identifies the exact squared norm of each evaluation
functional on the subspace. The extremizing vector has coordinates of the
orthogonal projection of the corresponding coordinate unit vector. -/
theorem coordinate_bound {ι : Type*} [Fintype ι] [Nonempty ι]
    (S : Submodule ℝ (ι → ℝ))
    (transport : ∀ i j (y : ι → ℝ), y∈S → ∃ z∈S,
      z j=y i ∧ (∑ k,z k^2)=(∑ k,y k^2)) :
    let C := (Module.finrank ℝ S : ℝ) / Fintype.card ι
    (∀ y∈S, ∀ i, y i^2 ≤ C*(∑ k,y k^2)) ∧
    ∀ i, ∃ z∈S, z i=C ∧ (∑ k,z k^2)=C := by
  classical
  let E := EuclideanSpace ℝ ι
  let eqv : E ≃ₗ[ℝ] (ι→ℝ) := WithLp.linearEquiv 2 ℝ _
  let T : Submodule ℝ E := S.comap eqv.toLinearMap
  let iso : T ≃ₗ[ℝ] S := eqv.ofSubmodule' S
  let r := Module.finrank ℝ T
  let b := stdOrthonormalBasis ℝ T
  let val (x : T) (i : ι) : ℝ := eqv x.val i
  let L (i : ι) := ∑ a : Fin r, (val (b a) i)^2
  let N := Fintype.card ι
  let C : ℝ := (r:ℝ)/N
  have dims : Module.finrank ℝ T = Module.finrank ℝ S := iso.finrank_eq
  have NP : 0 < (N:ℝ) := by exact_mod_cast Fintype.card_pos (α:=ι)
  have coords (x:T) (i:ι) : (∑ a:Fin r, b.repr x a * val (b a) i) = val x i := by
    let h := congrArg (fun x:T => val x i) (b.sum_repr x)
    change eqv (∑ a, b.repr x a • b a : T).val i = _ at h
    simpa [val, Submodule.coe_sum, map_sum, Finset.sum_apply] using h
  have norm (x:T) : (∑ i,val x i^2) = ‖x‖^2 :=
    (EuclideanSpace.real_norm_sq_eq x.val).symm
  have repr (x:T) : (∑ a:Fin r,(b.repr x a)^2) = ‖x‖^2 := by
    rw [←EuclideanSpace.real_norm_sq_eq, b.repr.norm_map]
  have each (x:T) (j:ι) : val x j^2 ≤ L j * ∑ k,val x k^2 := by
    have cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r))
      (fun a => (b.repr x a)) (fun a => val (b a) j)
    rw [coords, repr] at cs
    simpa [L,norm,mul_comm] using cs
  have trace : (∑ i,L i) = r := by
    unfold L
    rw [Finset.sum_comm]
    simp [norm, b.orthonormal.norm_eq_one]
  have proj (i:ι) : ∃ z∈S, z i=L i ∧ (∑ k,z k^2)=L i := by
    let v : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 (fun a => val (b a) i)
    let z : T := b.repr.symm v
    have iz : b.repr z = v := b.repr.apply_symm_apply v
    refine ⟨val z, z.property, ?_, ?_⟩
    · rw [←coords, iz]
      simp only [v, L, sq]
    · rw [norm, ←repr, iz]
  have bnd (y : ι→ℝ) (hy:y∈S) (i:ι) : y i^2 ≤ C*∑ k,y k^2 := by
    have individually (j:ι) : y i^2 ≤ L j * ∑ k,y k^2 := by
      obtain ⟨z,hz,zij,sums⟩ := transport i j y hy
      let zz : T := ⟨eqv.symm z, by change eqv (eqv.symm z)∈S; simpa using hz⟩
      have u := each zz j
      change z j^2 ≤ L j * ∑ k,z k^2 at u
      rwa [zij,sums] at u
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => individually j)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ←Finset.sum_mul, trace] at h
    change y i^2 ≤ (r:ℝ)/(N:ℝ)*_
    rwa [div_mul_eq_mul_div, le_div_iff₀ NP, mul_comm (y i^2)]
  have le (i:ι) : L i ≤ C := by
    obtain ⟨z,hz,zi,nz⟩ := proj i
    have h := bnd z hz i
    rw [zi,nz] at h
    have c0 : 0≤C := by dsimp [C]; positivity
    by_contra! bad
    nlinarith [mul_pos (sub_pos.mpr bad) (c0.trans_lt bad)]
  have flat (i:ι) : L i = C := by
    have all : (∑ j : ι, (C-L j))=0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, trace]
      change (N:ℝ)*((r:ℝ)/N)-r=0
      field_simp; ring
    have h := Finset.single_le_sum (f:=fun j=>C-L j) (fun j _ => sub_nonneg.mpr (le j)) (mem_univ i)
    rw [all] at h
    linarith [le i]
  have ratio : (Module.finrank ℝ S : ℝ) / Fintype.card ι=C := by dsimp [C,r,N]; rw [dims]
  dsimp only
  rw [ratio]
  exact ⟨bnd, fun i => flat i ▸ proj i⟩

end QuarticVariation


namespace MO506044Projection
open Finset
abbrev Slice (v k : ℕ) := ↥((univ : Finset (Finset (Fin v))).filter (fun W => W.card = k))
end MO506044Projection

namespace MO506044Projection
open Finset OMA.S_mo_506044
private theorem sliceCard {v k : ℕ} (W : Slice v k) : W.val.card=k := by simpa using W.prop
theorem card_slice (v k : ℕ) : Fintype.card (Slice v k) = v.choose k := by
  change Fintype.card ↥((univ : Finset (Finset (Fin v))).filter (fun W => W.card = k)) = _
  rw [Fintype.card_coe]
  have he : (univ.filter fun W : Finset (Fin v) => W.card=k) = univ.powersetCard k := by ext; simp
  rw [he,card_powersetCard]; simp
private def permSlice {v k : ℕ} (e : Equiv.Perm (Fin v)) : Equiv.Perm (Slice v k) :=
  e.finsetCongr.subtypeEquiv fun W => by simp [Equiv.finsetCongr_apply]
private theorem sendSlice {v k : ℕ} (A B : Slice v k) :
    ∃ e : Equiv.Perm (Fin v), permSlice e A = B := by
  classical
  have h : A.val.card = B.val.card := (sliceCard A).trans (sliceCard B).symm
  let E : {x // x ∈ A.val} ≃ {x // x ∈ B.val} := Fintype.equivOfCardEq (by simpa using h)
  let F : {x // x ∉ A.val} ≃ {x // x ∉ B.val} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl]; simp [h])
  let e := Equiv.subtypeCongr E F
  refine ⟨e,Subtype.ext (eq_of_subset_of_card_le ?_ ?_)⟩
  · change A.val.map e.toEmbedding ⊆ B.val
    intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hb
    change e a ∈ B.val
    simpa [e,Equiv.subtypeCongr, Equiv.sumCompl_symm_apply_of_pos ha] using (E ⟨a,ha⟩).prop
  · change B.val.card ≤ (A.val.map e.toEmbedding).card
    simp [h]
noncomputable def pairMap (v k : ℕ) : (Slice v 2 → ℝ) →ₗ[ℝ] (Slice v k → ℝ) where
  toFun w W := ∑ e, if e.val ⊆ W.val then w e else 0
  map_add' u w := by ext W; simp [ite_add_zero,Finset.sum_add_distrib]
  map_smul' c w := by ext W; simp [Finset.mul_sum, mul_ite]
theorem rank_pairMap (v k : ℕ) : Module.finrank ℝ (pairMap v k).range ≤ v.choose 2 := by
  simpa [Module.finrank_pi,card_slice] using (pairMap v k).finrank_range_le
theorem transport_pairMap (v k : ℕ) (i j : Slice v k) (y : Slice v k → ℝ) (hy : y ∈ (pairMap v k).range) :
    ∃ z ∈ (pairMap v k).range, z j = y i ∧ (∑ W, z W ^ 2) = ∑ W, y W ^ 2 := by
  obtain ⟨e,hij⟩ := sendSlice i j
  obtain ⟨w,rfl⟩ := hy
  let a : Equiv.Perm (Slice v k) := permSlice e
  let b : Equiv.Perm (Slice v 2) := permSlice e
  let z := pairMap v k (w ∘ b.symm)
  have hz (W : Slice v k) : z (a W) = pairMap v k w W := by
    change (∑ f : Slice v 2, if f.val ⊆ (a W).val then w (b.symm f) else 0) = _
    symm
    apply Fintype.sum_equiv b
    intro f
    change (if f.val ⊆ W.val then w f else 0) =
      if f.val.map e.toEmbedding ⊆ W.val.map e.toEmbedding then w (b.symm (b f)) else 0
    simp
  refine ⟨z,⟨_,rfl⟩,hij ▸ hz i,?_⟩
  exact (Fintype.sum_equiv a _ _ (fun W => congrArg (·^2) (hz W).symm)).symm

theorem moment_pairMap (v k p : ℕ) (w : Finset (Fin v) → ℝ) :
    moment k p w = ∑ W, (pairMap v k (fun e => w e.val) W)^p := by
  classical
  let T := (univ : Finset (Finset (Fin v))).filter (fun W => W.card=k)
  let P := (univ : Finset (Finset (Fin v))).filter (fun W => W.card=2)
  have hT : T = univ.powersetCard k := by ext; simp [T]
  unfold moment
  rw [← hT, ←Finset.sum_attach]
  apply sum_congr rfl; intro W _
  congr 1
  change _ = ∑ e : ↥P, if e.val ⊆ W.val then w e.val else 0
  rw [← Finset.attach_eq_univ, Finset.sum_attach P (fun e => if e ⊆ W.val then w e else 0), ← Finset.sum_filter]
  congr 1; ext e; simp [P, and_comm]
end MO506044Projection

namespace MO506044Projection
open Finset OMA.S_mo_506044

theorem slice_coordinate_bound {v k : ℕ} (w : Slice v 2 → ℝ) (W : Slice v k) :
    (pairMap v k w W)^2 ≤ ((v.choose 2 : ℝ) / v.choose k) * ∑ Z, (pairMap v k w Z)^2 := by
  letI : Nonempty (Slice v k) := ⟨W⟩
  have t := (QuarticVariation.coordinate_bound _ (transport_pairMap v k)).1
    (pairMap v k w) ⟨_,rfl⟩ W
  rw [card_slice] at t
  refine t.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact div_le_div_of_nonneg_right (by exact_mod_cast rank_pairMap v k) (by positivity)

theorem admissible_choose_ratio (v k : ℕ) :
    ((v.choose 2 : ℝ) / v.choose k) ∈ admissible v k := by
  intro w
  rw [moment_pairMap v k 4 w,moment_pairMap v k 2 w]
  let y := pairMap v k (fun e => w e.val)
  let c : ℝ := v.choose 2 / (v.choose k : ℝ)
  change ∑ W, y W^4 ≤ c*(∑ W, y W^2)^2
  calc
    _ ≤ ∑ W, (c*(∑ Z, y Z^2)) * y W^2 := by
      apply sum_le_sum; intro W _
      rw [show y W^4 = y W^2*y W^2 by ring]
      exact mul_le_mul_of_nonneg_right (slice_coordinate_bound _ W) (sq_nonneg _)
    _ = _ := by rw [← mul_sum]; ring
end MO506044Projection


namespace MO506044Projection
open OMA.S_mo_506044

/-- The incidence-rank bound is strictly below one throughout the interior. -/
private theorem lt_choose_interior {v k : ℕ} (lo : 3 ≤ k) (hi : k+3 ≤ v) :
    v.choose 2 < v.choose k := by
  have hp : 0 < v.choose 2 := Nat.choose_pos (by omega)
  have h3 : v.choose 2 < v.choose 3 := by
    have hm := Nat.choose_succ_right_eq v 2
    have hfac : 3 < v-2 := by omega
    have h := Nat.mul_lt_mul_of_pos_left hfac hp
    change v.choose 3 * 3 = v.choose 2 * (v-2) at hm
    omega
  have step {r : ℕ} (hl : 3 ≤ r) : r ≤ v/2 → v.choose 3 ≤ v.choose r := by
    induction r, hl using Nat.le_induction with
    | base => simp
    | succ r _ ih =>
      intro hr
      exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  by_cases side : k ≤ v/2
  · exact h3.trans_le (step lo side)
  rw [← Nat.choose_symm (show k ≤ v by omega)]
  exact h3.trans_le (step (by omega) (by omega))

theorem strict_interior {v k : ℕ} (lo : 3 ≤ k) (hi : k+3 ≤ v) :
    ∃ c ∈ admissible v k, c < 1 := by
  refine ⟨_, admissible_choose_ratio v k, ?_⟩
  have hp : 0 < (v.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (show k ≤ v by omega)
  apply (div_lt_one hp).mpr
  exact_mod_cast lt_choose_interior lo hi

end MO506044Projection



open Finset

namespace MO506044Projection

/-- A pointwise mass cap of 3/5 improves the upper bound on collision mass
to 13/25. The latter bound is attained by two masses in ratio 3:2. -/
theorem capped_square_sum {ι : Type*} [Fintype ι] (a : ι → ℝ)
    (hn : ∀ i, 0 ≤ a i) (hc : ∀ i, a i ≤ (3/5 : ℝ) * ∑ j, a j) :
    (∑ i, a i ^ 2) ≤ (13/25 : ℝ) * (∑ j, a j)^2 := by
  classical
  let S := ∑ j, a j
  have sn : 0 ≤ S := Finset.sum_nonneg (fun j _ => hn j)
  change _ ≤ (13/25 : ℝ) * S^2
  by_cases small : ∀ i, a i ≤ S/2
  · calc
      (∑ i, a i^2) ≤ ∑ i, S/2 * a i := by
        apply Finset.sum_le_sum
        intro i _
        simpa [sq] using mul_le_mul_of_nonneg_right (small i) (hn i)
      _ = S/2*S := by rw [← Finset.mul_sum]
      _ ≤ _ := by nlinarith [sq_nonneg S]
  push Not at small
  obtain ⟨m, hm⟩ := small
  let rest := (Finset.univ : Finset ι).erase m
  let T := ∑ j ∈ rest, a j
  have split : T + a m = S := Finset.sum_erase_add _ _ (Finset.mem_univ m)
  have one (j : ι) (hj : j ∈ rest) : a j ≤ T :=
    Finset.single_le_sum (fun i _ => hn i) hj
  have rsq : (∑ j ∈ rest, a j^2) ≤ T*T := by
    calc
      _ ≤ ∑ j ∈ rest, T * a j := by
        apply Finset.sum_le_sum
        intro j hj
        simpa [sq] using mul_le_mul_of_nonneg_right (one j hj) (hn j)
      _ = _ := by rw [← Finset.mul_sum]
  have split2 : (∑ j ∈ rest, a j^2) + a m^2 = ∑ j, a j^2 :=
    Finset.sum_erase_add _ _ (Finset.mem_univ m)
  have cap : a m ≤ 3/5 * S := hc m
  have pos : 0 ≤ a m - 2/5 * S := by linarith
  have neg : a m - 3/5 * S ≤ 0 := by linarith
  have mul := mul_nonpos_of_nonneg_of_nonpos pos neg
  have tt : T = S - a m := by linarith
  rw [tt] at rsq
  nlinarith

/-- For v ≥ 7, the incidence-rank ratio is at most 3/5 away from the
boundary layers. The worst ratio is 21/35 at (v,k)=(7,3) or (7,4). -/
theorem interior_choose_cap {v k : ℕ} (hv : 7 ≤ v) (lo : 3 ≤ k) (hi : k+3 ≤ v) :
    (v.choose 2 : ℝ) / v.choose k ≤ 3/5 := by
  have step {r : ℕ} (hl : 3 ≤ r) : r ≤ v/2 → v.choose 3 ≤ v.choose r := by
    induction r, hl using Nat.le_induction with
    | base => simp
    | succ r _ ih =>
      intro hr
      exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  have hmid : v.choose 3 ≤ v.choose k := by
    by_cases side : k ≤ v/2
    · exact step lo side
    rw [← Nat.choose_symm (show k ≤ v by omega)]
    exact step (by omega) (by omega)
  have hm := Nat.choose_succ_right_eq v 2
  change v.choose 3 * 3 = v.choose 2 * (v-2) at hm
  have hl := Nat.mul_le_mul_left (v.choose 2) (show 5 ≤ v-2 by omega)
  have nn : v.choose 2 * 5 ≤ v.choose k * 3 := by omega
  have rr : (v.choose 2 : ℝ) * 5 ≤ (v.choose k : ℝ) * 3 := by exact_mod_cast nn
  have positive : 0 < (v.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (show k ≤ v by omega)
  exact (div_le_div_iff₀ positive (by norm_num : (0 : ℝ) < 5)).mpr (by linarith)

open OMA.S_mo_506044 in
/-- All interior subset layers on at least seven vertices have quartic
constant at most 13/25, uniformly over all real pair weights. -/
theorem global_thirteen_twentyfive {v k : ℕ} (hv : 7 ≤ v) (lo : 3 ≤ k) (hi : k+3 ≤ v) :
    (13/25 : ℝ) ∈ admissible v k := by
  intro w
  rw [moment_pairMap v k 4 w, moment_pairMap v k 2 w]
  let y := pairMap v k (fun e => w e.val)
  have hc (W : Slice v k) : y W^2 ≤ (3/5 : ℝ) * ∑ Z, y Z^2 :=
    (slice_coordinate_bound _ W).trans
      (mul_le_mul_of_nonneg_right (interior_choose_cap hv lo hi) (by positivity))
  have bound := capped_square_sum (fun W => y W^2) (fun W => sq_nonneg (y W)) hc
  simpa only [← pow_mul] using bound

end MO506044Projection


theorem OMA.solution : OMA.R_mo_506044_R1.H2 := by
  refine ⟨?_, MO506044.six_witness⟩
  intro v k lo hi
  by_cases h : v = 6
  · subst v
    have hk : k = 3 := by omega
    subst k
    simpa using six_bound
  · simpa [h] using (MO506044Projection.global_thirteen_twentyfive (v := v) (k := k) (by omega) lo hi)
