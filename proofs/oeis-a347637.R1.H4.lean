import OMAReductions.R_oeis_a347637_R1
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

section
open OMA.S_oeis_a347637

namespace OMA.A347637

private theorem winning {k t : ℕ} {c : Position} :
    winsWithFuel k (t+1) c = true ↔ ∃ i j, i ≠ j ∧ k+1 ≤ c i ∧
      winsWithFuel k t (move k c i j) = false := by
  simp [winsWithFuel, List.any_eq_true, List.mem_finRange, and_assoc]

/-- Heap zero is distinguished. A bounded side heap may receive two consecutive
transfers when initially empty. -/
def SideBound (k : ℕ) (c : Position) : Prop := ∀ v : Fin 4, v ≠ 0 → c v ≤ 2*k

theorem move_total {k : ℕ} (c : Position) {i j : Fin 4} (hne : i ≠ j) (hc : k+1 ≤ c i) :
    (∑ v, move k c i j v) + 1 = ∑ v, c v := by
  have hp (v : Fin 4) :
      move k c i j v + (if v = i then k+1 else 0) = c v + (if v = j then k else 0) := by
    by_cases hvi : v = i
    · subst v
      simp [move, hne]
      omega
    · by_cases hvj : v = j <;> simp [move, hvi, hvj, hne.symm]
  have hs := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun v _ => hp v)
  simp only [Finset.sum_add_distrib] at hs
  simp at hs
  omega

theorem box_reply {k : ℕ} (c : Position) (hc : SideBound k c) (hl : 2*k+2 ≤ c 0)
    {i j : Fin 4} (hne : i ≠ j) (hi : k+1 ≤ c i) :
    ∃ a b : Fin 4, a ≠ b ∧ k+1 ≤ move k c i j a ∧ SideBound k (move k (move k c i j) a b) := by
  by_cases hj : 0 < c j
  · refine ⟨j,i,hne.symm,?_,?_⟩
    · simp [move, hne.symm]
      omega
    · intro v hv
      have hbound := hc v hv
      by_cases hvi : v = i
      · subst v
        simp [move, hne]
        omega
      by_cases hvj : v = j
      · subst v
        simp [move, hvi]
        omega
      · simpa [move, hvi, hvj] using hbound
  · have hz : c j = 0 := by omega
    have hj0 : j ≠ 0 := by rintro rfl; omega
    refine ⟨0,j,hj0.symm,?_,?_⟩
    · simp only [move, if_neg hj0.symm]
      split <;> omega
    · intro v hv
      have hbound := hc v hv
      by_cases hvj : v = j
      · subst v
        simp [move, hv, hne.symm, hz]
        omega
      · simp only [move, if_neg hv, if_neg hvj]
        split <;> omega

theorem bounded_sum {k : ℕ} (c : Position) (hc : SideBound k c) :
    (∑ v, c v) ≤ c 0 + 6*k := by
  have h₁ := hc 1 (by decide)
  have h₂ := hc 2 (by decide)
  have h₃ := hc 3 (by decide)
  simp [Fin.sum_univ_succ]
  omega

/-- A losing finite layer propagates to every larger layer of the same parity.
The side heaps stay bounded under the response, so the distinguished heap can
always afford two moves in the inductive step. -/
theorem propagate {k M : ℕ} (hM : 8*k ≤ M)
    (seed : ∀ c : Position, (∑ v, c v) = M → SideBound k c → nextWins k c = false)
    (t : ℕ) (c : Position) (hs : (∑ v, c v) = M+2*t) (hb : SideBound k c) :
    nextWins k c = false := by
  induction t generalizing c with
  | zero => exact seed c (by simpa using hs) hb
  | succ t ih =>
    have hsum : (∑ v, c v) = (M+2*t+1)+1 := by omega
    have hmain : 2*k+2 ≤ c 0 := by have := bounded_sum c hb; omega
    rw [nextWins, hsum]
    by_contra! h
    obtain ⟨i,j,hne,hlegal,hlose⟩ := winning.mp (Bool.eq_true_of_not_eq_false h)
    obtain ⟨a,b,hab,hleg,hbound⟩ := box_reply c hb hmain hne hlegal
    have s₁ := move_total c hne hlegal
    have s₂ := move_total (move k c i j) hab hleg
    have sum' : (∑ v, move k (move k c i j) a b v) = M+2*t := by omega
    have lose' := ih _ sum' hbound
    rw [nextWins, sum'] at lose'
    have win' := winning.mpr ⟨a,b,hab,hleg,lose'⟩
    rw [hlose] at win'
    contradiction

end OMA.A347637
end

section
open OMA.S_oeis_a347637

namespace OMA.A347637.SingleToken

/-- Put a single transferable block on top of four bounded residual heaps. -/
def board (k : ℕ) (r : Position) (i : Fin 4) : Position :=
  fun v => if v = i then k + r v else r v

private def consume (r : Position) (i : Fin 4) : Position :=
  fun v => if v = i then r v - 1 else r v

private lemma step (k : ℕ) (r : Position) {i j : Fin 4} (hne : i ≠ j) :
    move k (board k r i) i j = board k (consume r i) j := by
  funext v
  by_cases h : v = i
  · subst v
    simp [move, board, consume, hne]
    omega
  by_cases h' : v = j
  · subst v
    simp [move, board, consume, hne.symm, Nat.add_comm]
  simp [move, board, consume, h, h']

private lemma bounded {k : ℕ} {r : Position} (hr : ∀ v, r v ≤ k) (i : Fin 4) :
    ∀ v, consume r i v ≤ k := by
  intro v
  have hv := hr v
  by_cases h : v = i
  · subst v
    simp [consume]
    omega
  simpa [consume, h] using hv

private lemma wins_iff (k : ℕ) (c : Position) : nextWins k c = true ↔
    ∃ i j, i ≠ j ∧ k + 1 ≤ c i ∧ nextWins k (move k c i j) = false := by
  cases hs : ∑ v, c v with
  | zero =>
    constructor
    · simp [nextWins, hs, winsWithFuel]
    · rintro ⟨i,j,hij,hi,_⟩
      have := move_total c hij hi
      omega
  | succ t =>
    have fuel : winsWithFuel k (t + 1) c = true ↔
        ∃ i j, i ≠ j ∧ k + 1 ≤ c i ∧ winsWithFuel k t (move k c i j) = false := by
      simp [winsWithFuel, List.any_eq_true, List.mem_finRange, and_assoc]
    rw [nextWins, hs, fuel]
    constructor <;> rintro ⟨i,j,hij,hi,hw⟩ <;> refine ⟨i,j,hij,hi,?_⟩ <;>
      have hm := move_total c hij hi <;>
      have he : (∑ v, move k c i j v) = t := by omega
    · simpa [nextWins, he] using hw
    · simpa [nextWins, he] using hw

/-- The unique block moves to its destination and the old source loses one
residual pebble. A winning move hands the block to a smallest residual heap. -/
theorem loses_iff_min (k : ℕ) (r : Position) (i : Fin 4) (hr : ∀ v, r v ≤ k) :
    nextWins k (board k r i) = false ↔ ∀ v, r i ≤ r v := by
  generalize hn : (∑ v, board k r i v) = n
  induction n using Nat.strong_induction_on generalizing r i with
  | h n ih =>
    have after_move (j : Fin 4) (hne : i ≠ j) (hi : 0 < r i) :
        nextWins k (move k (board k r i) i j) = false ↔
          ∀ v, consume r i j ≤ consume r i v := by
      have legal : k+1 ≤ board k r i i := by simp [board]; omega
      have hm := move_total (board k r i) hne legal
      rw [step k r hne] at hm ⊢
      apply ih _ (by omega) _ _ (bounded hr i) rfl
    constructor
    · intro hlose
      obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ r Finset.univ_nonempty
      have hmin (v : Fin 4) := hj v (Finset.mem_univ v)
      by_cases hle : r i ≤ r j
      · exact fun v => hle.trans (hmin v)
      have hij : i ≠ j := by intro h; subst j; omega
      have ri : 0 < r i := by omega
      have hjlose := (after_move j hij ri).mpr (by
        intro v
        have hv := hmin v
        by_cases he : v = i <;> simp [consume, hij.symm, he] <;> omega)
      have hw := (wins_iff k _).mpr ⟨i,j,hij,by simp [board]; omega,hjlose⟩
      simp [hlose] at hw
    · intro hmin
      apply Bool.eq_false_of_not_eq_true
      intro hw
      obtain ⟨a,j,haj,ha,hjlose⟩ := (wins_iff k _).mp hw
      have hai : a = i := by
        by_contra h
        have := hr a
        simp [board, h] at ha
        omega
      subst a
      have ri : 0 < r i := by simp [board] at ha; omega
      have hcontra := (after_move j haj ri).mp hjlose i
      have hj := hmin j
      simp [consume, haj.symm] at hcontra
      omega

end OMA.A347637.SingleToken
end

section
open OMA.S_oeis_a347637

namespace OMA.A347637

abbrev LabelPerm := Equiv.Perm (Fin 4)

private theorem wins_move {k t : ℕ} {c : Position} :
    winsWithFuel k (t+1) c = true ↔ ∃ i j, i ≠ j ∧ k+1 ≤ c i ∧
      winsWithFuel k t (move k c i j) = false := by
  simp [winsWithFuel, List.any_eq_true, List.mem_finRange, and_assoc]

theorem relabel_move (k : ℕ) (c : Position) (σ : LabelPerm) (i j : Fin 4) :
    move k (c ∘ σ) i j = move k c (σ i) (σ j) ∘ σ := by
  funext v
  simp [move]

/-- The Boolean game outcome is invariant under relabelling the four vertices. -/
theorem relabel_fuel (k t : ℕ) (c : Position) (σ : LabelPerm) :
    winsWithFuel k t (c ∘ σ) = winsWithFuel k t c := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    apply Bool.eq_iff_iff.mpr
    rw [wins_move, wins_move]
    constructor
    · rintro ⟨i,j,hne,hi,hl⟩
      rw [relabel_move, ih] at hl
      exact ⟨σ i,σ j,σ.injective.ne hne,hi,hl⟩
    · rintro ⟨i,j,hne,hi,hl⟩
      refine ⟨σ.symm i,σ.symm j,σ.symm.injective.ne hne,by simpa using hi,?_⟩
      simpa [relabel_move, ih] using hl

theorem relabel_total (c : Position) (σ : LabelPerm) :
    (∑ i, (c ∘ σ) i) = ∑ i, c i :=
  Equiv.sum_comp σ c

theorem relabel_outcome (k : ℕ) (c : Position) (σ : LabelPerm) :
    nextWins k (c ∘ σ) = nextWins k c := by
  rw [nextWins, nextWins, relabel_total, relabel_fuel]

theorem canonical_edge (i j : Fin 4) (hne : i ≠ j) :
    ∃ σ : LabelPerm, σ 0 = 0 ∧
       ((σ 0 = i ∧ σ 1 = j) ∨ (σ 1 = i ∧ σ 0 = j) ∨ (σ 1 = i ∧ σ 2 = j)) := by
  fin_cases i <;> fin_cases j <;> first
    | exact (hne rfl).elim
    | exact ⟨Equiv.refl _, by decide⟩
    | exact ⟨Equiv.swap 1 2, by decide⟩
    | exact ⟨Equiv.swap 1 3, by decide⟩
    | exact ⟨Equiv.swap 2 3, by decide⟩
    | exact ⟨(Equiv.swap 1 2).trans (Equiv.swap 1 3), by decide⟩
    | exact ⟨(Equiv.swap 1 3).trans (Equiv.swap 1 2), by decide⟩

end OMA.A347637
end

section
open OMA.S_oeis_a347637

namespace OMA.A347637

private def mate (v : Fin 4) : Fin 4 := v + 2

private theorem mate_invol : ∀ v, mate (mate v) = v := by decide
private theorem mate_ne : ∀ v, mate v ≠ v := by decide

private theorem mate_inj {i j : Fin 4} : mate i = mate j ↔ i = j := by
  constructor
  · intro h
    simpa [mate_invol] using congrArg mate h
  · exact congrArg mate

private def Symmetric (c : Position) : Prop := ∀ v, c (mate v) = c v

private theorem mirror {k : ℕ} {c : Position} (hc : Symmetric c) {i j : Fin 4}
    (hne : i ≠ j) (hi : k+1 ≤ c i) :
    let d := move k c i j
    mate i ≠ mate j ∧ k+1 ≤ d (mate i) ∧
    Symmetric (move k d (mate i) (mate j)) := by
  dsimp only
  refine ⟨fun h => hne (mate_inj.mp h), ?_, ?_⟩
  · have hm := hc i
    simp only [move, if_neg (mate_ne i)]
    split <;> omega
  · intro v
    have hs := hc v
    have hd : i = mate v ↔ v = mate i := by
      constructor <;> intro h
      · rw [h, mate_invol]
      · rw [h, mate_invol]
    have he : j = mate v ↔ v = mate j := by
      constructor <;> intro h
      · rw [h, mate_invol]
      · rw [h, mate_invol]
    have hv := mate_ne v
    have hi' := mate_ne i
    have hj' := mate_ne j
    simp only [move, mate_inj]
    split_ifs <;> first | omega | grind

private theorem wins_iff {k t : ℕ} {c : Position} :
    winsWithFuel k (t+1) c = true ↔ ∃ i j, i ≠ j ∧ k+1 ≤ c i ∧
      winsWithFuel k t (move k c i j) = false := by
  simp [winsWithFuel, List.any_eq_true, List.mem_finRange, and_assoc]

theorem mirrored_loses (k t : ℕ) (c : Position) (hc : Symmetric c) :
    winsWithFuel k (2*t) c = false := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    rw [show 2 * (t+1) = (2*t+1)+1 by omega]
    by_contra! h
    obtain ⟨i,j,hn,hc',hlose⟩ := wins_iff.mp (Bool.eq_true_of_not_eq_false h)
    obtain ⟨hne,hlen,hs⟩ := mirror hc hn hc'
    have hwin := wins_iff.mpr ⟨mate i,mate j,hne,hlen,ih _ hs⟩
    rw [hlose] at hwin
    contradiction

theorem even_total (k t : ℕ) :
    ∃ c : Position, (∑ i, c i) = 2*t ∧ nextWins k c = false := by
  let c : Position := fun i => if i.val % 2 = 0 then t else 0
  have hs : Symmetric c := by
    have parity : ∀ i : Fin 4, (mate i).val % 2 = i.val % 2 := by decide
    intro v
    simp [c, parity]
  have hc : (∑ i, c i) = 2*t := by simp [Fin.sum_univ_succ, c]; omega
  refine ⟨c, hc, ?_⟩
  rw [nextWins, hc]
  exact mirrored_loses _ _ _ hs

theorem terminal_total (k m : ℕ) (hm : m ≤ 4*k) :
    ∃ c : Position, (∑ i, c i) = m ∧ nextWins k c = false := by
  let c : Position := fun i => min k (m - i.val*k)
  have hs : (∑ i, c i) = m := by
    simp [Fin.sum_univ_succ, c]
    omega
  refine ⟨c, hs, ?_⟩
  rw [nextWins, hs]
  cases m with
  | zero => rfl
  | succ l =>
    by_contra! h
    obtain ⟨i,j,_,hi,_⟩ := wins_iff.mp (Bool.eq_true_of_not_eq_false h)
    have := Nat.min_le_left k (l+1 - i.val*k)
    dsimp [c] at hi
    omega

end OMA.A347637
end

section
open OMA.S_oeis_a347637

namespace OMA.A347637.TwoEmpty

def splitBoard (k a b : ℕ) : Position := ![0,0,k+a,k+b]
def stack (k x y : ℕ) : Position := ![0,0,x,2*k+y]

theorem wins_iff (k : ℕ) (c : Position) : nextWins k c = true ↔
    ∃ i j, i ≠ j ∧ k+1 ≤ c i ∧ nextWins k (move k c i j) = false := by
  cases hs : ∑ v, c v with
  | zero =>
    constructor
    · simp [nextWins, hs, winsWithFuel]
    · rintro ⟨i,j,hij,hi,_⟩
      have := move_total c hij hi
      omega
  | succ t =>
    have fuel : winsWithFuel k (t+1) c = true ↔
        ∃ i j, i ≠ j ∧ k+1 ≤ c i ∧ winsWithFuel k t (move k c i j) = false := by
      simp [winsWithFuel, List.any_eq_true, List.mem_finRange, and_assoc]
    rw [nextWins, hs, fuel]
    constructor <;> rintro ⟨i,j,hij,hi,hw⟩ <;> refine ⟨i,j,hij,hi,?_⟩ <;>
      have hm := move_total c hij hi <;>
      have he : (∑ v, move k c i j v) = t := by omega
    · simpa [nextWins, he] using hw
    · simpa [nextWins, he] using hw

private lemma terminal {k : ℕ} {c : Position} (h : ∀ i, c i ≤ k) : nextWins k c = false := by
  apply Bool.eq_false_of_not_eq_true
  intro hw
  obtain ⟨i,_,_,hi,_⟩ := (wins_iff k c).mp hw
  have := h i
  omega

private theorem single_win {k : ℕ} (r : Position) (hr : ∀ i, r i ≤ k)
    (i j : Fin 4) (h : r j < r i) : nextWins k (SingleToken.board k r i) = true := by
  apply Bool.eq_true_of_not_eq_false
  intro hl
  have := (SingleToken.loses_iff_min k r i hr).mp hl j
  omega

private theorem dump {k x y : ℕ} (hx : x ≤ k) (hy : y ≤ k) (hy2 : 2 ≤ y)
    (j : Fin 4) (hj : j = 0 ∨ j = 1) : nextWins k (move k (stack k x y) 3 j) = true := by
  let r : Position := fun v => if v=j then k else ![0,0,x,y-1] v
  let w : Fin 4 := if j=0 then 1 else 0
  have hr (v : Fin 4) : r v ≤ k := by
    obtain hj | hj := hj <;> subst j <;> fin_cases v <;> simp [r] <;> omega
  have hw : r w < r 3 := by
    obtain hj | hj := hj <;> subst j <;> simp [r,w] <;> omega
  have heq : move k (stack k x y) 3 j = SingleToken.board k r 3 := by
    funext v
    obtain hj | hj := hj <;> subst j <;> fin_cases v <;> simp [move,stack,r,SingleToken.board] <;> omega
  exact heq ▸ single_win r hr 3 w hw

/-- With two empty heaps, sending a block to a zero hands the opponent a
one-block game with a strictly smaller residual available. The other move
un-stacks the blocks onto the two nonempty heaps. -/
theorem unstack {k x y : ℕ} (hx : x ≤ k) (hy : y ≤ k) (hy2 : 2 ≤ y) :
    nextWins k (stack k x y) = true ↔ nextWins k (splitBoard k x (y-1)) = false := by
  have hm : move k (stack k x y) 3 2 = splitBoard k x (y-1) := by
    funext v; fin_cases v <;> simp [move,stack,splitBoard] <;> omega
  rw [wins_iff]
  constructor
  · rintro ⟨i,j,hne,hi,hl⟩
    have hi3 : i=3 := by fin_cases i <;> simp_all [stack]; omega
    subst i
    fin_cases j
    · have := dump hx hy hy2 0 (Or.inl rfl)
      simp_all
    · have := dump hx hy hy2 1 (Or.inr rfl)
      simp_all
    · simpa [hm] using hl
    · exact (hne rfl).elim
  · intro hl
    exact ⟨3,2,by decide,by simp [stack]; omega,hm ▸ hl⟩

private theorem split_win_lt {k a b : ℕ} (hab : a < b) (hb : b ≤ k) :
    nextWins k (splitBoard k a b) = true := by
  induction a generalizing b with
  | zero =>
    let r : Position := ![0,0,k,b]
    have hr (i : Fin 4) : r i ≤ k := by fin_cases i <;> simp [r]; omega
    have h := single_win r hr 3 0 (by simpa [r] using hab)
    have heq : splitBoard k 0 b = SingleToken.board k r 3 := by
      funext v; fin_cases v <;> simp [r,splitBoard,SingleToken.board]
    exact heq ▸ h
  | succ a ih =>
    have hm : move k (splitBoard k (a+1) b) 2 3 = stack k a b := by
      funext v; fin_cases v <;> simp [move,splitBoard,stack] <;> omega
    have hl : nextWins k (stack k a b) = false := by
      apply Bool.eq_false_of_not_eq_true
      intro hw
      have hw' := (unstack (by omega) hb (by omega)).mp hw
      have hv := ih (b:=b-1) (by omega) (by omega)
      simp_all
    exact (wins_iff _ _).mpr ⟨2,3,by decide,by simp [splitBoard], hm ▸ hl⟩

private theorem split_swap (k a b : ℕ) :
    nextWins k (splitBoard k a b) = nextWins k (splitBoard k b a) := by
  have he : splitBoard k a b ∘ (Equiv.swap 2 3 : LabelPerm) = splitBoard k b a := by
    funext v; fin_cases v <;> simp [splitBoard,Equiv.swap_apply_def]
  rw [← relabel_outcome k (splitBoard k a b) (Equiv.swap 2 3),he]

theorem split_loses_iff {k a b : ℕ} (ha : a ≤ k) (hb : b ≤ k) :
    nextWins k (splitBoard k a b) = false ↔ a=b := by
  constructor
  · intro hl
    by_contra hn
    rcases lt_or_gt_of_ne hn with hh | hh
    · have hw := split_win_lt hh hb
      simp_all
    · have hw := split_win_lt hh ha
      rw [split_swap] at hl
      simp_all
  · rintro rfl
    let p : Position := ![0,k+a,0,k+a]
    have hs : (∑ i, p i) = 2*(k+a) := by simp [p,Fin.sum_univ_succ]; omega
    have hp : nextWins k p = false := by
      rw [nextWins,hs]
      apply mirrored_loses
      intro v; fin_cases v <;> rfl
    have he : p ∘ (Equiv.swap 1 2 : LabelPerm) = splitBoard k a a := by
      funext v; fin_cases v <;> simp [p,splitBoard,Equiv.swap_apply_def]
    rw [← he,relabel_outcome]
    exact hp

/-- A stack at height 2k+y (y≥2) loses precisely when unstacking leaves
unequal residuals. -/
theorem stack_loses_iff {k x y : ℕ} (hx : x ≤ k) (hy : y ≤ k) (hy2 : 2 ≤ y) :
    nextWins k (stack k x y) = false ↔ x ≠ y-1 := by
  have h := (unstack hx hy hy2).trans (split_loses_iff hx (by omega))
  cases hw : nextWins k (stack k x y) <;> simp [hw] at h ⊢ <;> tauto

/-- At heights 2k and 2k+1, transferring to an empty heap ends the game. -/
theorem stack_wins_low {k x y : ℕ} (hk : 0 < k) (hx : x ≤ k) (hy : y ≤ 1) :
    nextWins k (stack k x y) = true := by
  apply (wins_iff _ _).mpr
  refine ⟨3,0,by decide,by simp [stack]; omega,terminal ?_⟩
  intro v; fin_cases v <;> simp [move,stack] <;> omega

end OMA.A347637.TwoEmpty
end

section
open OMA.S_oeis_a347637

namespace OMA.A347637.Blocks

/-- A heap with b whole blocks and r residual pebbles physically contains
k*b+r pebbles. A residual of k is allowed. -/
def board (k : ℕ) (b r : Position) : Position := fun v => k*b v+r v

def remove (b : Position) (i : Fin 4) : Position :=
  fun v => if v=i then b v-1 else b v

def fill (k : ℕ) (r : Position) (i : Fin 4) : Position :=
  fun v => if v=i then k else r v

def transfer (b : Position) (i j : Fin 4) : Position :=
  fun v => if v=i then b v-1 else if v=j then b v+1 else b v

theorem remove_sum (b : Position) (i : Fin 4) (h : 0< b i) :
    (∑ v, remove b i v)+1 = ∑ v, b v := by
  fin_cases i <;> simp [Fin.sum_univ_succ,remove] at h ⊢ <;> omega

theorem transfer_sum (b : Position) (i j : Fin 4) (hn : i≠j) (h : 0< b i) :
    (∑ v, transfer b i j v) = ∑ v, b v := by
  fin_cases i <;> fin_cases j <;> simp_all [Fin.sum_univ_succ,transfer] <;> omega

theorem normalize_board (k : ℕ) (b r : Position) {i : Fin 4} (hb : 0< b i) (hr : r i=0) :
    board k (remove b i) (fill k r i) = board k b r := by
  funext v
  by_cases hv : v=i
  · subst v
    obtain ⟨u,hu⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b i≠0)
    simp [board,remove,fill,hu,hr,Nat.mul_succ]
  · simp [board,remove,fill,hv]

theorem move_board (k : ℕ) (b r : Position) {i j : Fin 4}
    (hn : i≠j) (hb : 0< b i) (hr : 0< r i) :
    move k (board k b r) i j = board k (transfer b i j) (remove r i) := by
  funext v
  by_cases hv : v=i
  · subst v
    obtain ⟨u,hu⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b i≠0)
    simp [board,transfer,remove,move,hu,Nat.mul_succ]
    omega
  · by_cases hz : v=j
    · subst v
      simp [board,transfer,remove,move,hn.symm,Nat.mul_succ]
      omega
    · simp [board,transfer,remove,move,hv,hz]

theorem legal {k : ℕ} {b r : Position} {i : Fin 4} (hb : 0< b i) (hr : 0< r i) :
    k+1 ≤ board k b r i := by
  have h := Nat.le_mul_of_pos_right k hb
  simp [board]; omega

/-- A candidate losing-position predicate can be checked independently for
each block count. Replacing a block on residual zero by k residual pebbles
preserves the physical board and reduces the block count. Any other move
simply transfers one block and spends one residual pebble at its source. -/
theorem sound {k B : ℕ} (P : Position → Position → Prop)
    (normalize : ∀ b r, (∑ i, b i) ≤ B → (∀ i, r i≤ k) →
      (∃ i, 0< b i ∧ r i=0) →
      ∃ i, 0< b i ∧ r i=0 ∧ (P b r ↔ P (remove b i) (fill k r i)))
    (ordinary : ∀ b r, (∑ i, b i) ≤ B → (∀ i, r i≤ k) →
      (∀ i, 0< b i → 0< r i) →
      (P b r ↔ ∀ i j, i≠j → 0< b i → ¬P (transfer b i j) (remove r i))) :
    ∀ b r, (∑ i, b i) ≤ B → (∀ i, r i≤ k) →
      (nextWins k (board k b r)=false ↔ P b r) := by
  intro b r hB hr
  generalize he : (∑ i, board k b r i)+(∑ i, b i) = n
  induction n using Nat.strong_induction_on generalizing b r with
  | h n ih =>
    by_cases hz : ∃ i, 0< b i ∧ r i=0
    · obtain ⟨i,hi,hrz,hp⟩ := normalize b r hB hr hz
      have hb := remove_sum b i hi
      have hphys := normalize_board k b r hi hrz
      have hlim (v : Fin 4) : fill k r i v ≤ k := by
        by_cases hv : v=i <;> simp [fill,hv,hr]
      have hsmall : (∑ v, board k (remove b i) (fill k r i) v)+(∑ v, remove b i v)< n := by
        rw [hphys]; omega
      have hresult := ih _ hsmall _ _ (by omega) hlim rfl
      simpa [hphys, ← hp] using hresult
    · have hpos (i : Fin 4) (hi : 0< b i) : 0< r i := by
        by_contra! hh
        exact hz ⟨i,hi,by omega⟩
      have hchild (i j : Fin 4) (hne : i≠j) (hi : 0< b i) :
          (nextWins k (move k (board k b r) i j)=false ↔ P (transfer b i j) (remove r i)) := by
        have hleg := legal (k:=k) hi (hpos i hi)
        have hm := move_total (board k b r) hne hleg
        have hphys := move_board k b r hne hi (hpos i hi)
        have hcount := transfer_sum b i j hne hi
        have hlim (v : Fin 4) : remove r i v ≤ k := by
          by_cases hv : v=i
          · subst v; simpa [remove] using (Nat.sub_le (r i) 1).trans (hr i)
          · simpa [remove,hv] using hr v
        rw [hphys] at hm ⊢
        exact ih _ (by omega) _ _ (by omega) hlim rfl
      rw [ordinary b r hB hr hpos]
      constructor
      · intro hl i j hn hi hbad
        have hw := (TwoEmpty.wins_iff k _).mpr ⟨i,j,hn,legal hi (hpos i hi),(hchild i j hn hi).mpr hbad⟩
        rw [hl] at hw
        contradiction
      · intro hp
        apply Bool.eq_false_of_not_eq_true
        intro hw
        obtain ⟨i,j,hn,hleg,hbad⟩ := (TwoEmpty.wins_iff k _).mp hw
        have hi : 0< b i := by
          by_contra! hh
          have hz' : b i=0 := by omega
          have := hr i
          simp [board,hz'] at hleg
          omega
        exact hp i j hn hi ((hchild i j hn hi).mp hbad)

end OMA.A347637.Blocks
end

section
open OMA.S_oeis_a347637

namespace OMA.A347637.Blocks

def ordered (r : Position) : Prop := r 0 ≤ r 1 ∧ r 1 ≤ r 2 ∧ r 2 ≤ r 3

private noncomputable def mkPerm (f : Fin 4 → Fin 4) (hf : Function.Bijective f) : LabelPerm :=
  Equiv.ofBijective f hf

/-- Delete the selected coordinate and append it at the end. -/
noncomputable def putLast (i : Fin 4) : LabelPerm :=
  if i=0 then mkPerm ![1,2,3,0] (by decide)
  else if i=1 then mkPerm ![0,2,3,1] (by decide)
  else if i=2 then Equiv.swap 2 3
  else Equiv.refl _

/-- Swap the source with the first coordinate having its residual. -/
def firstEqual (r : Position) (i : Fin 4) : Fin 4 :=
  if r 0 = r i then 0 else if r 1 = r i then 1 else if r 2 = r i then 2 else 3

def decPerm (r : Position) (i : Fin 4) : LabelPerm := Equiv.swap i (firstEqual r i)

theorem ordered_fill {k : ℕ} {r : Position} (ho : ordered r) (hc : ∀ i, r i≤ k) (i : Fin 4) :
    ordered (fill k r i ∘ putLast i) := by
  obtain ⟨h₁,h₂,h₃⟩ := ho
  have h := hc 3
  fin_cases i <;> simp [ordered,fill,putLast,mkPerm,Equiv.ofBijective,Function.comp_apply,
      Equiv.swap_apply_def] <;> omega

theorem ordered_remove {r : Position} (ho : ordered r) (i : Fin 4) :
    ordered (remove r i ∘ decPerm r i) := by
  obtain ⟨h₁,h₂,h₃⟩ := ho
  fin_cases i <;> simp [ordered,remove,decPerm,firstEqual,Function.comp_apply,Equiv.swap_apply_def]
  all_goals (try split_ifs) <;> simp_all <;> omega

theorem board_comp (k : ℕ) (b r : Position) (σ : LabelPerm) :
    board k (b ∘ σ) (r ∘ σ) = board k b r ∘ σ := rfl

/-- Every sorted oracle transition is checked with the same canonical
permutation used in the arithmetic certificate. Ties require no assumption
about the oracle, since correctness is established for every sorted representative. -/
theorem sorted_sound_with_base {k B T : ℕ} (P Done : Position → Position → Prop)
    (known : ∀ b r, ordered r → (∑ i,b i)≤ B → (∀ i,r i≤ k) →
      (∑ i,board k b r i)≤ T → Done b r → (nextWins k (board k b r)=false ↔ P b r))
    (normalize : ∀ b r, ordered r → (∑ i,b i)≤ B → (∀ i,r i≤ k) →
      (∑ i,board k b r i)≤ T → ¬Done b r → (∃ i, 0< b i ∧ r i=0) →
      ∃ i, 0< b i ∧ r i=0 ∧
        (P b r ↔ P (remove b i ∘ putLast i) (fill k r i ∘ putLast i)))
    (ordinary : ∀ b r, ordered r → (∑ i,b i)≤ B → (∀ i,r i≤ k) →
      (∑ i,board k b r i)≤ T → ¬Done b r → (∀ i, 0< b i → 0< r i) →
      (P b r ↔ ∀ i j, i≠j → 0< b i →
        ¬P (transfer b i j ∘ decPerm r i) (remove r i ∘ decPerm r i))) :
    ∀ b r, ordered r → (∑ i,b i)≤ B → (∀ i,r i≤ k) → (∑ i, board k b r i)≤ T →
      (nextWins k (board k b r)=false ↔ P b r) := by
  intro b r ho hB hr hT
  generalize he : (∑ i,board k b r i)+(∑ i,b i)=n
  induction n using Nat.strong_induction_on generalizing b r with
  | h n ih =>
    by_cases hdone : Done b r
    · exact known b r ho hB hr hT hdone
    by_cases hz : ∃ i, 0< b i ∧ r i=0
    · obtain ⟨i,hi,hrz,hp⟩ := normalize b r ho hB hr hT hdone hz
      have hb := remove_sum b i hi
      have hphys := normalize_board k b r hi hrz
      have hlim (v : Fin 4) : (fill k r i ∘ putLast i) v≤ k := by
        change fill k r i (putLast i v)≤ k
        by_cases hv : putLast i v=i <;> simp [fill,hv,hr]
      have hboard := board_comp k (remove b i) (fill k r i) (putLast i)
      rw [hphys] at hboard
      have hsum : (∑ v,board k (remove b i ∘ putLast i) (fill k r i ∘ putLast i) v)=
          ∑ v,board k b r v := by rw [hboard,relabel_total]
      have hcount := relabel_total (remove b i) (putLast i)
      have hm := ih _ (show (∑ v,board k (remove b i ∘ putLast i) (fill k r i ∘ putLast i) v)+
          (∑ v,(remove b i ∘ putLast i) v)< n by omega) _ _ (ordered_fill ho hr i)
          (by omega) hlim (by omega) rfl
      simpa only [hboard,relabel_outcome,←hp] using hm
    · have hpos (i : Fin 4) (hi : 0< b i) : 0< r i := by
        by_contra! hh
        exact hz ⟨i,hi,by omega⟩
      have hchild (i j : Fin 4) (hne : i≠j) (hi : 0< b i) :
          (nextWins k (move k (board k b r) i j)=false ↔
            P (transfer b i j ∘ decPerm r i) (remove r i ∘ decPerm r i)) := by
        have hleg := legal (k:=k) hi (hpos i hi)
        have hm := move_total (board k b r) hne hleg
        have hphys := move_board k b r hne hi (hpos i hi)
        have hb := transfer_sum b i j hne hi
        have hlim (v : Fin 4) : (remove r i ∘ decPerm r i) v≤ k := by
          change remove r i (decPerm r i v)≤ k
          by_cases hv : decPerm r i v=i
          · simpa [remove,hv] using (Nat.sub_le (r i) 1).trans (hr i)
          · simpa [remove,hv] using hr (decPerm r i v)
        have hboard := board_comp k (transfer b i j) (remove r i) (decPerm r i)
        rw [← hphys] at hboard
        have hsum : (∑ v,board k (transfer b i j ∘ decPerm r i) (remove r i ∘ decPerm r i) v)=
            ∑ v,move k (board k b r) i j v := by rw [hboard,relabel_total]
        have hcount := relabel_total (transfer b i j) (decPerm r i)
        have hx := ih _ (show (∑ v,board k (transfer b i j ∘ decPerm r i) (remove r i ∘ decPerm r i) v)+
            (∑ v,(transfer b i j ∘ decPerm r i) v)< n by omega) _ _ (ordered_remove ho i)
            (by omega) hlim (by omega) rfl
        simpa only [hboard,relabel_outcome] using hx
      rw [ordinary b r ho hB hr hT hdone hpos]
      constructor
      · intro hl i j hn hi hbad
        have hw := (TwoEmpty.wins_iff k _).mpr
          ⟨i,j,hn,legal hi (hpos i hi),(hchild i j hn hi).mpr hbad⟩
        rw [hl] at hw
        contradiction
      · intro hp
        apply Bool.eq_false_of_not_eq_true
        intro hw
        obtain ⟨i,j,hn,hleg,hbad⟩ := (TwoEmpty.wins_iff k _).mp hw
        have hi : 0< b i := by
          by_contra! hh
          have hz' : b i=0 := by omega
          have := hr i
          simp [board,hz'] at hleg
          omega
        exact hp i j hn hi ((hchild i j hn hi).mp hbad)

theorem sorted_sound {k B T : ℕ} (P : Position → Position → Prop)
    (normalize : ∀ b r, ordered r → (∑ i,b i)≤ B → (∀ i,r i≤ k) →
      (∑ i,board k b r i)≤ T → (∃ i, 0< b i ∧ r i=0) →
      ∃ i, 0< b i ∧ r i=0 ∧
        (P b r ↔ P (remove b i ∘ putLast i) (fill k r i ∘ putLast i)))
    (ordinary : ∀ b r, ordered r → (∑ i,b i)≤ B → (∀ i,r i≤ k) →
      (∑ i,board k b r i)≤ T → (∀ i, 0< b i → 0< r i) →
      (P b r ↔ ∀ i j, i≠j → 0< b i →
        ¬P (transfer b i j ∘ decPerm r i) (remove r i ∘ decPerm r i))) :
    ∀ b r, ordered r → (∑ i,b i)≤ B → (∀ i,r i≤ k) → (∑ i, board k b r i)≤ T →
      (nextWins k (board k b r)=false ↔ P b r) :=
  sorted_sound_with_base P (fun _ _ => False)
    (fun _ _ _ _ _ _ h => h.elim)
    (fun b r ho hb hr ht _ => normalize b r ho hb hr ht)
    (fun b r ho hb hr ht _ => ordinary b r ho hb hr ht)

end OMA.A347637.Blocks
end

section
open OMA.S_oeis_a347637
namespace OMA.A347637.Blocks.ParityStrategy

def Orients (n : Nat) (P Q : Prop) := if n%2=1 then P→Q else Q→P

theorem of_equiv {n : Nat} {P Q : Prop} (h : P ↔ Q) : Orients n P Q := by
  unfold Orients
  split
  · exact h.mp
  · exact h.mpr

theorem trans {n : Nat} {P Q R : Prop} (a : Orients n P Q) (b : Orients n Q R) : Orients n P R := by
  by_cases hp:n%2=1
  · simp only [Orients,hp,ite_true] at *
    exact b ∘ a
  · simp only [Orients,hp,ite_false] at *
    exact a ∘ b

theorem sorted_oriented {k B T : ℕ} (P Done : Position → Position → Prop)
    (known : ∀ b r, ordered r → (∑ i,b i)≤ B → (∀ i,r i≤ k) →
      (∑ i,board k b r i)≤ T → Done b r → Orients (∑ i,board k b r i) (P b r) (nextWins k (board k b r)=false))
    (normalize : ∀ b r, ordered r → (∑ i,b i)≤ B → (∀ i,r i≤ k) →
      (∑ i,board k b r i)≤ T → ¬Done b r → (∃ i, 0< b i ∧ r i=0) →
      ∃ i, 0< b i ∧ r i=0 ∧
        (P b r ↔ P (remove b i ∘ putLast i) (fill k r i ∘ putLast i)))
    (ordinary : ∀ b r, ordered r → (∑ i,b i)≤ B → (∀ i,r i≤ k) →
      (∑ i,board k b r i)≤ T → ¬Done b r → (∀ i, 0< b i → 0< r i) →
      (Orients (∑ i,board k b r i) (P b r) (∀ i j, i≠j → 0< b i →
        ¬P (transfer b i j ∘ decPerm r i) (remove r i ∘ decPerm r i)))) :
    ∀ b r, ordered r → (∑ i,b i)≤ B → (∀ i,r i≤ k) → (∑ i, board k b r i)≤ T →
      Orients (∑ i,board k b r i) (P b r) (nextWins k (board k b r)=false) := by
  intro b r ho hB hr hT
  generalize he : (∑ i,board k b r i)+(∑ i,b i)=n
  induction n using Nat.strong_induction_on generalizing b r with
  | h n ih =>
    by_cases hdone : Done b r
    · exact known b r ho hB hr hT hdone
    by_cases hz : ∃ i, 0< b i ∧ r i=0
    · obtain ⟨i,hi,hrz,hp⟩ := normalize b r ho hB hr hT hdone hz
      have hb := remove_sum b i hi
      have hphys := normalize_board k b r hi hrz
      have hlim (v : Fin 4) : (fill k r i ∘ putLast i) v≤ k := by
        change fill k r i (putLast i v)≤ k
        by_cases hv : putLast i v=i <;> simp [fill,hv,hr]
      have hboard := board_comp k (remove b i) (fill k r i) (putLast i)
      rw [hphys] at hboard
      have hsum : (∑ v,board k (remove b i ∘ putLast i) (fill k r i ∘ putLast i) v)=
          ∑ v,board k b r v := by rw [hboard,relabel_total]
      have hcount := relabel_total (remove b i) (putLast i)
      have hm := ih _ (show (∑ v,board k (remove b i ∘ putLast i) (fill k r i ∘ putLast i) v)+
          (∑ v,(remove b i ∘ putLast i) v)< n by omega) _ _ (ordered_fill ho hr i)
          (by omega) hlim (by omega) rfl
      rw [hsum] at hm
      simpa only [hboard,relabel_outcome,←hp] using hm
    · have hpos (i : Fin 4) (hi : 0< b i) : 0< r i := by
        by_contra! hh
        exact hz ⟨i,hi,by omega⟩
      have hchild (i j : Fin 4) (hne : i≠j) (hi : 0< b i) :
          Orients (∑ v,move k (board k b r) i j v)
            (P (transfer b i j ∘ decPerm r i) (remove r i ∘ decPerm r i))
            (nextWins k (move k (board k b r) i j)=false) := by
        have hleg := legal (k:=k) hi (hpos i hi)
        have hm := move_total (board k b r) hne hleg
        have hphys := move_board k b r hne hi (hpos i hi)
        have hb := transfer_sum b i j hne hi
        have hlim (v : Fin 4) : (remove r i ∘ decPerm r i) v≤ k := by
          change remove r i (decPerm r i v)≤ k
          by_cases hv : decPerm r i v=i
          · simpa [remove,hv] using (Nat.sub_le (r i) 1).trans (hr i)
          · simpa [remove,hv] using hr (decPerm r i v)
        have hboard := board_comp k (transfer b i j) (remove r i) (decPerm r i)
        rw [← hphys] at hboard
        have hsum : (∑ v,board k (transfer b i j ∘ decPerm r i) (remove r i ∘ decPerm r i) v)=
            ∑ v,move k (board k b r) i j v := by rw [hboard,relabel_total]
        have hcount := relabel_total (transfer b i j) (decPerm r i)
        have hx := ih _ (show (∑ v,board k (transfer b i j ∘ decPerm r i) (remove r i ∘ decPerm r i) v)+
            (∑ v,(transfer b i j ∘ decPerm r i) v)< n by omega) _ _ (ordered_remove ho i)
            (by omega) hlim (by omega) rfl
        rw [hsum] at hx
        simpa only [hboard,relabel_outcome] using hx
      apply trans (ordinary b r ho hB hr hT hdone hpos)
      by_cases odd : (∑ v,board k b r v)%2=1
      · rw [Orients,if_pos odd]
        intro forecast
        apply Bool.eq_false_of_not_eq_true
        intro win
        obtain ⟨i,j,hn,leg,loss⟩ := (TwoEmpty.wins_iff k _).mp win
        have hi : 0< b i := by
          by_contra! hh
          have hz' : b i=0 := by omega
          have := hr i
          simp [board,hz'] at leg
          omega
        have degree := move_total (board k b r) hn leg
        have sub := hchild i j hn hi
        rw [Orients,if_neg (by omega)] at sub
        exact forecast i j hn hi (sub loss)
      · rw [Orients,if_neg odd]
        intro loss i j hn hi predicted
        have leg := legal (k:=k) hi (hpos i hi)
        have degree := move_total (board k b r) hn leg
        have sub := hchild i j hn hi
        rw [Orients,if_pos (by omega)] at sub
        have win := (TwoEmpty.wins_iff k _).mpr ⟨i,j,hn,leg,sub predicted⟩
        rw [loss] at win
        contradiction

end OMA.A347637.Blocks.ParityStrategy
end

section
section
namespace K4Guard

inductive Tree where
  | leaf (n : Nat)
  | node (q : Nat) (l r : Tree)
deriving DecidableEq

def Tree.eval (g : Nat → Bool) : Tree → Nat
  | .leaf n => n
  | .node q l r => if g q then l.eval g else r.eval g

inductive Scalar where
  | yes | no | pos (q : Nat) | neg (q : Nat) | node (q : Nat) (l r : Scalar)
deriving DecidableEq

def Scalar.den (g : Nat → Bool) : Scalar → Prop
  | .yes => True
  | .no => False
  | .pos q => g q = true
  | .neg q => ¬g q = true
  | .node q t f => if g q then t.den g else f.den g

def merge (q : Nat) (a b : Scalar) : Scalar :=
  if a=b then a else if a=Scalar.yes ∧ b=Scalar.no then .pos q
    else if a=Scalar.no ∧ b=Scalar.yes then .neg q else .node q a b
theorem merge_ok (g : Nat → Bool) (q : Nat) (a b : Scalar) :
    (merge q a b).den g ↔ (if g q then a.den g else b.den g) := by
  unfold merge
  split <;> rename_i h
  · subst b; simp
  split <;> rename_i h'
  · rcases h' with ⟨rfl,rfl⟩; cases hh : g q <;> simp [Scalar.den,hh]
  split <;> rename_i h''
  · rcases h'' with ⟨rfl,rfl⟩; cases hh : g q <;> simp [Scalar.den,hh]
  · rfl

def Tree.project (i : Nat) : Tree → Scalar
  | .leaf n => if n.testBit i then .yes else .no
  | .node q l r => merge q (l.project i) (r.project i)

theorem Tree.project_ok (t : Tree) (i : Nat) (g : Nat → Bool) :
    (t.project i).den g ↔ (t.eval g).testBit i = true := by
  induction t with
  | leaf n => cases h : n.testBit i <;> simp [Tree.project,Tree.eval,Scalar.den,h]
  | node q l r hl hr =>
    simp only [Tree.project,merge_ok,Tree.eval]
    cases h : g q <;> simp [h,hl,hr]

abbrev Facts := List (Nat × Bool)
def agree (g : Nat → Bool) (fs : Facts) : Prop := ∀ p∈fs, g p.1 = p.2

def Tree.partialEval (fs : Facts) : Tree → Option Nat
  | .leaf v => some v
  | .node q l r =>
    if (q,true)∈fs then l.partialEval fs else if (q,false)∈fs then r.partialEval fs else
      match l.partialEval fs, r.partialEval fs with
      | some x, some y => if x=y then some x else none
      | _,_ => none

theorem Tree.partial_ok (g : Nat → Bool) {fs : Facts} (ha : agree g fs) :
    ∀ (t : Tree) v, t.partialEval fs = some v → t.eval g = v
  | .leaf n, v, hv => by simpa only [partialEval,eval,Option.some.injEq] using hv
  | .node q l r, v, hv => by
    unfold partialEval at hv
    by_cases yes : (q,true)∈fs
    · rw [if_pos yes] at hv
      simpa only [eval,ha _ yes,if_true] using l.partial_ok g ha v hv
    rw [if_neg yes] at hv
    by_cases no : (q,false)∈fs
    · rw [if_pos no] at hv
      simpa only [eval,ha _ no,Bool.false_eq_true,if_false] using r.partial_ok g ha v hv
    rw [if_neg no] at hv
    split at hv
    · rename_i n m hn hm
      by_cases he : n=m
      · rw [if_pos he] at hv
        have hn' : n=v := Option.some.inj hv
        have hl := l.partial_ok g ha n hn
        have hr := r.partial_ok g ha m hm
        simpa only [eval,hl,hr,←he,hn',ite_self]
      · simp only [if_neg he,reduceCtorEq] at hv
    · contradiction

def partialList (fs : Facts) : List Tree → Option (List Nat)
  | [] => some []
  | t::ts => do return (← t.partialEval fs) :: (← partialList fs ts)
theorem partialList_ok (g : Nat → Bool) {fs : Facts} (ha : agree g fs) :
    ∀ (ts : List Tree) vs, partialList fs ts = some vs → ts.map (Tree.eval g) = vs
  | [], _, h => by simpa [partialList] using h
  | t::ts, vs, h => by
    cases h₁ : t.partialEval fs with
    | none => simp [partialList,h₁] at h
    | some x =>
      cases h₂ : partialList fs ts with
      | none => simp [partialList,h₁,h₂] at h
      | some xs =>
        have hv : x::xs = vs := by simpa [partialList,h₁,h₂] using h
        simpa [←hv,t.partial_ok g ha x h₁,partialList_ok g ha ts xs h₂]

inductive Cover where
  | good
  | bad (c : Nat)
  | branch (q : Nat) (l r : Cover)
def verify (cs : List Facts) (ts : List Tree) (law : List Nat → Bool) : Cover → Facts → Bool
  | .good,fs => (partialList fs ts).any law
  | .bad i,fs =>
    match cs[i]? with
    | none => false
    | some premise => premise.all fun p => decide (p∈fs)
  | .branch q l r,fs =>
    verify cs ts law l ((q,true)::fs) && verify cs ts law r ((q,false)::fs)

theorem verify_ok {cs : List Facts} {g : Nat → Bool}
    (theory : ∀ c∈cs, ¬ agree g c) (ts : List Tree) (law : List Nat → Bool) :
    ∀ tree fs, agree g fs → verify cs ts law tree fs = true → law (ts.map (Tree.eval g)) = true
  | .good, fs, ha, hv => by
    cases he : partialList fs ts with
    | none => simp [verify,he] at hv
    | some vs => simpa [verify,he,partialList_ok g ha ts vs he] using hv
  | .bad i, fs, ha, hv => by
    cases he : cs[i]? with
    | none => simp [verify,he] at hv
    | some c =>
      exfalso
      apply theory c (List.mem_of_getElem? he)
      have hall : ∀ p∈c, p∈fs := by simpa [verify,he,List.all_eq_true] using hv
      exact fun p hp => ha p (hall p hp)
  | .branch q l r, fs, ha, hv => by
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp hv
    cases he : g q with
    | true =>
      apply verify_ok theory ts law l _ _ hl
      intro p hp; rcases List.mem_cons.mp hp with h|h
      · simpa [h] using he
      · exact ha p h
    | false =>
      apply verify_ok theory ts law r _ _ hr
      intro p hp; rcases List.mem_cons.mp hp with h|h
      · simpa [h] using he
      · exact ha p h
end K4Guard
end

section
namespace K4Guard

inductive Ref where
  | no | yes | fwd (j : Nat) | rev (j : Nat)
deriving DecidableEq
def Ref.ev (g : Nat → Bool) : Ref → Bool
  | .no => false
  | .yes => true
  | .fwd j => g j
  | .rev j => !g j
def newNode (j : Nat) (l r : Tree) : Tree := if l=r then l else .node j l r
lemma newNode_ok (g : Nat → Bool) (j : Nat) (l r : Tree) :
    (newNode j l r).eval g = if g j then l.eval g else r.eval g := by
  unfold newNode; split <;> rename_i h
  · subst r; simp
  · rfl

def Tree.rename (m : Nat → Ref) : Tree → Tree
  | .leaf n => .leaf n
  | .node i l r => match m i with
    | .no => r.rename m
    | .yes => l.rename m
    | .fwd j => newNode j (l.rename m) (r.rename m)
    | .rev j => newNode j (r.rename m) (l.rename m)

def Tree.bounded (n : Nat) : Tree → Bool
  | .leaf _ => true
  | .node i l r => decide (i< n) && l.bounded n && r.bounded n
theorem Tree.rename_ok (t : Tree) {n : Nat} (ht : t.bounded n = true)
    (m : Nat → Ref) (g g' : Nat → Bool) (h : ∀ j< n,g j=(m j).ev g') :
    t.eval g = (t.rename m).eval g' := by
  induction t with
  | leaf v => rfl
  | node i l r hl hr =>
    obtain ⟨⟨hi,hlt⟩,hrt⟩ := Bool.and_eq_true_iff.mp ht |> fun ⟨a,b⟩ => And.intro (Bool.and_eq_true_iff.mp a) b
    have he := h i (of_decide_eq_true hi)
    cases hh : m i with
    | no => simp [Tree.eval,Tree.rename,hh,Ref.ev,hh ▸ he,hr hrt] at *
    | yes => simp [Tree.eval,Tree.rename,hh,Ref.ev,hh ▸ he,hl hlt] at *
    | fwd j => simp [Tree.eval,Tree.rename,hh,Ref.ev,hh ▸ he,newNode_ok,hl hlt,hr hrt] at *
    | rev j =>
      rw [hh] at he
      simp only [Ref.ev] at he
      simp only [Tree.eval,Tree.rename,hh,he,newNode_ok,hl hlt,hr hrt]
      cases g' j <;> rfl
theorem Tree.eval_congr (t : Tree) {n : Nat} (ht : t.bounded n = true)
    (g g' : Nat → Bool) (h : ∀ i< n,g i=g' i) : t.eval g=t.eval g' := by
  induction t with
  | leaf => rfl
  | node i l r hl hr =>
    obtain ⟨⟨hi,bl⟩,br⟩ := Bool.and_eq_true_iff.mp ht |> fun ⟨a,b⟩ => And.intro (Bool.and_eq_true_iff.mp a) b
    simp [Tree.eval,h i (of_decide_eq_true hi),hl bl,hr br]
end K4Guard
end

section
namespace K4Linear
structure V where
  a : Int
  b : Int
  c : Int
  d : Int
  e : Int
deriving DecidableEq

def V.dot (w x : V) := w.a*x.a+w.b*x.b+w.c*x.c+w.d*x.d+w.e*x.e
def V.nn (x : V) : Prop := 0≤ x.a ∧ 0≤ x.b ∧ 0≤ x.c ∧ 0≤ x.d ∧ 0≤ x.e
instance (x : V) : Decidable x.nn := inferInstanceAs (Decidable (_∧_∧_∧_∧_))
def V.zero : V := ⟨0,0,0,0,0⟩
def V.linear (s : Int) (x y : V) : V :=
  ⟨s*x.a+y.a,s*x.b+y.b,s*x.c+y.c,s*x.d+y.d,s*x.e+y.e⟩
theorem V.linear_dot (s : Int) (w v x : V) :
    (V.linear s w v).dot x=s*w.dot x+v.dot x := by simp [V.linear,V.dot]; ring
theorem V.dot_linear (w x y : V) (s : Int) :
    w.dot (V.linear s x y)=s*w.dot x+w.dot y := by simp [V.linear,V.dot]; ring
theorem V.dot_nn {x y : V} (hx : x.nn) (hy : y.nn) : 0≤ x.dot y := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := hx
  obtain ⟨u1,u2,u3,u4,u5⟩ := hy
  unfold V.dot
  positivity
structure C where
  w : V
  cap : Int
def C.holds (x : V) (c : C) : Prop := c.w.dot x ≤ c.cap
def tot : List C → List Nat → C
  | c::cs,k::ks => let t := tot cs ks; ⟨.linear k c.w t.w, k*c.cap+t.cap⟩
  | _,_ => ⟨.zero,0⟩
theorem tot_ok (x : V) (cs : List C) (ks : List Nat)
    (h : ∀ c∈cs,c.holds x) : (tot cs ks).holds x := by
  induction cs generalizing ks with
  | nil => simp [tot,C.holds,V.zero,V.dot]
  | cons c cs ih =>
    cases ks with
    | nil => simp [tot,C.holds,V.zero,V.dot]
    | cons k ks =>
      have hc := h c (.head _)
      have ht := ih ks (fun q hq => h q (.tail _ hq))
      change (V.linear k c.w (tot cs ks).w).dot x ≤ k*c.cap+(tot cs ks).cap
      rw [V.linear_dot]
      exact add_le_add (mul_le_mul_of_nonneg_left hc (by positivity)) ht
def reject (cs : List C) (ks : List Nat) : Bool :=
  let t := tot cs ks
  decide (t.w.nn ∧ t.cap<0)
theorem reject_no (x : V) (hx : x.nn) (cs : List C) (ks : List Nat)
    (h : ∀ c∈cs,c.holds x) : reject cs ks=false := by
  apply Bool.eq_false_iff.mpr
  intro hr
  obtain ⟨hw,hc⟩ := of_decide_eq_true hr
  have hu := V.dot_nn hw hx
  have hl := tot_ok x cs ks h
  exact (not_lt_of_ge (le_trans hu hl)) hc
def bit (b : Bool) : Int := if b then 1 else 0
def odd (n : Int) : Bool := decide (n%2=1)
def quo (x : V) : V := ⟨x.a/2,x.b/2,x.c/2,x.d/2,x.e/2⟩
def rem (x : V) : V := ⟨bit (odd x.a),bit (odd x.b),bit (odd x.c),bit (odd x.d),bit (odd x.e)⟩
theorem odd_decomp (n : Int) : 2*(n/2)+bit (odd n)=n := by
  unfold bit odd
  split <;> simp_all <;> omega
theorem decomp (x : V) : V.linear 2 (quo x) (rem x)=x := by
  cases x
  simp [V.linear,quo,rem,odd_decomp]
theorem quo_nn {x : V} (hx : x.nn) : (quo x).nn := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := hx
  simp only [quo,V.nn]
  exact ⟨by omega,by omega,by omega,by omega,by omega⟩
theorem dot_decomp (w x : V) : w.dot x=2*w.dot (quo x)+w.dot (rem x) := by
  rw [← V.dot_linear,decomp]
def C.shift (r : V) (c : C) : C := ⟨c.w,(c.cap-c.w.dot r)/2⟩
theorem C.shift_ok {x : V} {q : C} (h : q.holds x) : (q.shift (rem x)).holds (quo x) := by
  have hq := dot_decomp q.w x
  change q.w.dot x ≤ q.cap at h
  change q.w.dot (quo x) ≤ (q.cap-q.w.dot (rem x))/2
  omega
inductive A where
  | le (w : V) (c : Int)
  | par (w : V)
def A.value (x : V) : A → Bool
  | .le w c => decide (w.dot x≤ c)
  | .par w => decide (w.dot x%2=0)
def A.ineq (b : Bool) : A → Option C
  | .le w c => if b then some ⟨w,c⟩ else some ⟨.linear (-1) w .zero,-c-1⟩
  | .par _ => none
def A.compat (b : Bool) (r : V) : A → Bool
  | .le _ _ => true
  | .par w => decide ((w.dot r%2=0) ↔ b=true)
theorem A.ineq_ok {x : V} {a : A} {b : Bool} (h : a.value x=b) :
  ∀ c∈a.ineq b,c.holds x := by
  cases a with
  | par _ => simp [A.ineq]
  | le w cap =>
    cases b with
    | false =>
      intro c hc
      simp [A.ineq] at hc
      subst c
      change decide (w.dot x≤ cap)=false at h
      have hh := of_decide_eq_false h
      change (V.linear (-1) w V.zero).dot x ≤ -cap-1
      rw [V.linear_dot]
      have hz : V.zero.dot x=0 := by simp [V.zero,V.dot]
      rw [hz]
      omega
    | true =>
      intro c hc
      simp [A.ineq] at hc
      subst c
      change w.dot x ≤ cap
      exact of_decide_eq_true h
theorem A.compat_ok {x : V} {a : A} {b : Bool} (h : a.value x=b) : a.compat b (rem x)=true := by
  cases a with
  | le _ _ => rfl
  | par w =>
    have hd := dot_decomp w x
    cases b <;> simp_all [A.compat,A.value] <;> omega
def everyBit (f : Bool → Bool) : Bool := f false && f true
theorem everyBit_ok {f : Bool → Bool} (h : everyBit f=true) (b : Bool) : f b=true := by
  cases b with
  | false => exact (Bool.and_eq_true_iff.mp h).1
  | true => exact (Bool.and_eq_true_iff.mp h).2
def everyRem (f : V → Bool) : Bool :=
  everyBit fun a => everyBit fun b => everyBit fun c => everyBit fun d => everyBit fun e =>
    f ⟨bit a,bit b,bit c,bit d,bit e⟩
theorem everyRem_ok {f : V → Bool} (h : everyRem f=true) (x : V) : f (rem x)=true :=
  everyBit_ok (everyBit_ok (everyBit_ok (everyBit_ok (everyBit_ok h (odd x.a)) (odd x.b)) (odd x.c)) (odd x.d)) (odd x.e)
end K4Linear
end

section
namespace K4Linear
abbrev Lit := A × Bool
def signed (atoms : List A) (fs : K4Guard.Facts) : List Lit :=
  fs.map fun ab => ((atoms[ab.1]?).getD (.le .zero (-1)), ab.2)
def flags (atoms : List A) (x : V) (i : Nat) : Bool :=
  ((atoms[i]?).getD (.le .zero (-1))).value x
def constraints (ls : List Lit) : List C := ls.filterMap fun (a,b) => a.ineq b
def tryR (rs : List (List Nat)) (cs : List C) : Bool := rs.any (reject cs)
def noCore (ls : List Lit) (rs : List (List Nat)) : Bool :=
  let cs := constraints ls
  tryR rs cs || everyRem fun r =>
    !(ls.all fun (a,b) => a.compat b r) || tryR rs (cs.map (C.shift r))
theorem tryR_ne {x : V} (hx : x.nn) (cs : List C) (rs : List (List Nat)) (h : ∀ c∈cs, c.holds x) :
    tryR rs cs=false := by
  simp only [tryR,List.any_eq_false]
  intro k hk
  simp [reject_no x hx cs k h]
theorem noCore_ne {x : V} (hx : x.nn) (ls : List Lit) (rs : List (List Nat))
    (h : ∀ p∈ls, p.1.value x=p.2) : noCore ls rs ≠ true := by
  let cs := constraints ls
  have hc : ∀ c∈cs, c.holds x := by
    intro c hh
    obtain ⟨p,hp,hep⟩ := List.mem_filterMap.mp hh
    exact A.ineq_ok (h p hp) c hep
  intro hg
  obtain hr|hr := Bool.or_eq_true_iff.mp hg
  · change tryR rs cs=true at hr
    rw [tryR_ne hx cs rs hc] at hr
    contradiction
  · have hq := everyRem_ok hr x
    have hp : (ls.all fun (a,b) => a.compat b (rem x))=true := by
      apply List.all_eq_true.mpr
      exact fun p hp => A.compat_ok (h p hp)
    have hshift : ∀ c∈cs.map (C.shift (rem x)), c.holds (quo x) := by
      intro c hh
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hh
      exact C.shift_ok (hc q hq)
    change (!(ls.all fun (a,b) => a.compat b (rem x)) || tryR rs (cs.map (C.shift (rem x))))=true at hq
    simp [hp,tryR_ne (quo_nn hx) _ rs hshift] at hq
theorem certCore {atoms : List A} {x : V} (hx : x.nn) (fs : K4Guard.Facts) (rs : List (List Nat))
    (hc : noCore (signed atoms fs) rs=true) : ¬K4Guard.agree (flags atoms x) fs := by
  intro h
  apply noCore_ne hx _ rs _ hc
  intro p hp
  obtain ⟨ab,hab,rfl⟩ := List.mem_map.mp hp
  exact h ab hab
def allCores (ats : List A) : List K4Guard.Facts → List (List (List Nat)) → Bool
  | [],_ => true
  | _::_,[] => false
  | c::cs,r::rs => noCore (signed ats c) r && allCores ats cs rs
theorem allCores_ok {ats : List A} {x : V} (hx : x.nn) (cs : List K4Guard.Facts)
    (rs : List (List (List Nat))) (h : allCores ats cs rs=true) : ∀ c∈cs, ¬K4Guard.agree (flags ats x) c := by
  induction cs generalizing rs with
  | nil => simp
  | cons c cs ih =>
    cases rs with
    | nil => simp [allCores] at h
    | cons r rs =>
      obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
      exact List.forall_mem_cons.mpr ⟨certCore hx c r h1,ih rs h2⟩
end K4Linear
end

section
namespace K4Linear

structure Aff where
  r0 : V
  r1 : V
  r2 : V
  r3 : V
  r4 : V
  bias : V

def Aff.apply (m : Aff) (x : V) : V :=
  ⟨m.r0.dot x+m.bias.a,m.r1.dot x+m.bias.b,m.r2.dot x+m.bias.c,
    m.r3.dot x+m.bias.d,m.r4.dot x+m.bias.e⟩
def Aff.push (m : Aff) (w : V) : V :=
  .linear w.a m.r0 (.linear w.b m.r1 (.linear w.c m.r2 (.linear w.d m.r3 (.linear w.e m.r4 .zero))))
theorem Aff.dot_apply (m : Aff) (w x : V) :
    w.dot (m.apply x)=(m.push w).dot x+w.dot m.bias := by
  simp only [Aff.apply,Aff.push,V.linear_dot]
  simp [V.dot,V.zero]
  ring
def Aff.lit (m : Aff) : A → Lit
  | .le w cap => (.le (m.push w) (cap-w.dot m.bias),true)
  | .par w => (.par (m.push w), decide (w.dot m.bias%2=0))
def sat (x : V) (p : Lit) : Prop := p.1.value x=p.2
theorem Aff.lit_ok (m : Aff) (a : A) (x : V) : sat x (m.lit a) ↔ a.value (m.apply x)=true := by
  cases a with
  | le w cap => simp [sat,Aff.lit,A.value,Aff.dot_apply]; omega
  | par w =>
    simp only [sat,Aff.lit,A.value,decide_eq_true_eq,decide_eq_decide]
    rw [Aff.dot_apply]
    omega
def flip (p : Lit) : Lit := (p.1,!p.2)
theorem sat_flip (x : V) (p : Lit) : sat x (flip p) ↔ ¬sat x p := by
  obtain ⟨a,b⟩ := p
  cases b <;> cases h : a.value x <;> simp [sat,flip,h]
def smallRays : List (List Nat) := [[1,1],[1,0],[0,1],[1],[1,2],[1,3]]
def eqPair (p q : Lit) : Bool := noCore [p,flip q] smallRays && noCore [flip p,q] smallRays
theorem eqPair_ok {x : V} (hx : x.nn) {p q : Lit} (he : eqPair p q=true) : sat x p ↔ sat x q := by
  have nega (a b : Lit) (ht : noCore [a,b] smallRays=true) (ha : sat x a) (hb : sat x b) : False := by
    apply noCore_ne hx _ smallRays _ ht
    intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact ha
    · exact hb
  obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp he
  constructor <;> intro ht <;> by_contra hn
  · exact nega _ _ h1 ht ((sat_flip ..).mpr hn)
  · exact nega _ _ h2 ((sat_flip ..).mpr hn) ht
def atA (ats : List A) (i : Nat) : A := (ats[i]?).getD (.le .zero (-1))
def refLit (ats : List A) : K4Guard.Ref → Lit
  | .yes => (.le .zero 0,true)
  | .no => (.le .zero 0,false)
  | .fwd i => (atA ats i,true)
  | .rev i => (atA ats i,false)
theorem refLit_ok (ats : List A) (r : K4Guard.Ref) (x : V) :
    sat x (refLit ats r) ↔ r.ev (flags ats x)=true := by
  cases r <;> simp [sat,refLit,K4Guard.Ref.ev,flags,atA,A.value,V.zero,V.dot]
def translated (m : Aff) (raw co : List A) (rs : List K4Guard.Ref) : Bool :=
  (List.range raw.length).all fun i =>
    eqPair (m.lit (atA raw i)) (refLit co (rs[i]?.getD .no))
theorem translated_ok {m : Aff} {raw co : List A} {rs : List K4Guard.Ref}
    (h : translated m raw co rs=true) {x : V} (hx : x.nn) (i : Nat) (hi : i< raw.length) :
    flags raw (m.apply x) i=(rs[i]?.getD .no).ev (flags co x) := by
  have hq := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  have he := eqPair_ok hx hq
  apply Bool.eq_iff_iff.mpr
  exact (m.lit_ok (atA raw i) x).symm.trans (he.trans (refLit_ok ..))
end K4Linear
end

section
namespace K4Linear
theorem dot_rem (w x : V) : w.dot x % 2 = (rem w).dot x % 2 := by
  have ht : w.dot x = 2 * (quo w).dot x + (rem w).dot x := by
    rw [←V.linear_dot,decomp]
  omega
def reduceLit : Lit → Lit
  | (.par w,b) => if rem w=.zero then (.le .zero 0,b) else (.par (rem w),b)
  | l => l
theorem reduceLit_sat (x : V) (p : Lit) : sat x (reduceLit p) ↔ sat x p := by
  obtain ⟨p,b⟩ := p
  cases p with
  | le w c => rfl
  | par w =>
    have hd := dot_rem w x
    by_cases h : rem w=.zero
    · simp [h,V.zero,V.dot] at hd
      simp [reduceLit,h,sat,A.value,V.zero,V.dot,hd]
    · simp [reduceLit,h,sat,A.value,hd]
def eqPairFast (p q : Lit) : Bool :=
  let a := reduceLit p
  let b := reduceLit q
  match a.1, b.1 with
  | .par u, .par v => decide (u=v ∧ a.2=b.2)
  | _,_ => eqPair a b
theorem eqPairFast_ok {x : V} (hx : x.nn) (p q : Lit) (h : eqPairFast p q=true) :
    sat x p ↔ sat x q := by
  apply (reduceLit_sat x p).symm.trans
  apply Iff.trans _ (reduceLit_sat x q)
  unfold eqPairFast at h
  generalize ha : reduceLit p=a at *
  generalize hb : reduceLit q=b at *
  obtain ⟨a,s⟩ := a
  obtain ⟨b,t⟩ := b
  cases a <;> cases b <;> try exact eqPair_ok hx h
  obtain ⟨rfl,rfl⟩ := of_decide_eq_true h
  rfl
def translatedFast (m : Aff) (raw co : List A) (rs : List K4Guard.Ref) : Bool :=
  (List.range raw.length).all fun i =>
    eqPairFast (m.lit (atA raw i)) (refLit co (rs[i]?.getD .no))
theorem translatedFast_ok {m : Aff} {raw co : List A} {rs : List K4Guard.Ref}
    (h : translatedFast m raw co rs=true) {x : V} (hx : x.nn) (i : Nat) (hi : i< raw.length) :
    flags raw (m.apply x) i=(rs[i]?.getD .no).ev (flags co x) := by
  have hq := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  have he := eqPairFast_ok hx _ _ hq
  apply Bool.eq_iff_iff.mpr
  exact (m.lit_ok (atA raw i) x).symm.trans (he.trans (refLit_ok ..))
end K4Linear
end

section
namespace K4Wire
open K4Guard K4Linear

def words (w : Nat) : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,k => k%(2^w)::words w n (k >>> w)

def rows (codes : List Nat) : List (List Nat) :=
  codes.foldr (fun v rs =>
    if v=0 then []::rs else match rs with
    | [] => [[v-1]]
    | r::tail => ((v-1)::r)::tail) []

def signed (w k : Nat) : Int :=
  let t := k%(2^w)
  if t<2^(w-1) then t else (t : Int)-2^w

def vector (w k : Nat) : V :=
  ⟨signed w k,signed w (k >>> w),signed w (k >>> (2*w)),signed w (k >>> (3*w)),signed w (k >>> (4*w))⟩
def atom (vw cw n : Nat) : A :=
  let w := vector vw (n >>> (1+cw))
  if n%2=1 then .par w else .le w (signed cw (n >>> 1))
def ref (n : Nat) : Ref :=
  if n=0 then .no else if n=1 then .yes else if n%2=0 then .fwd (n/2-1) else .rev (n/2-1)
def affine (w n : Nat) : Aff :=
  ⟨vector w n,vector w (n >>> (5*w)),vector w (n >>> (10*w)),vector w (n >>> (15*w)),
    vector w (n >>> (20*w)),vector w (n >>> (25*w))⟩
def tree (codes : List Nat) : Tree :=
  let append (st : List Tree) (v : Nat) :=
    if v%2=0 then .leaf (v/2)::st else match st with
    | r::l::rest => .node (v/2) l r::rest
    | _ => []
  (codes.foldl append []).head?.getD (.leaf 0)
def cover (codes : List Nat) : Cover :=
  let append (st : List Cover) (v : Nat) :=
    if v=0 then .good::st else if v%2=1 then .bad (v/2)::st else match st with
    | r::l::rest => .branch (v/2-1) l r::rest
    | _ => []
  (codes.foldl append []).head?.getD .good
def facts (codes : List Nat) : List Facts :=
  (rows codes).map fun r => r.map fun n => (n/2,decide (n%2=1))
def rays (codes : List Nat) : List (List (List Nat)) := (rows codes).map rows
def moves (w : Nat) (codes : List Nat) : List (List (Nat × Nat)) :=
  (rows codes).map fun r => r.map fun n => (n >>> w,n%(2^w))

structure Classifier where
  atoms : List A
  root : Tree
def Classifier.eval (z : Classifier) (x : V) : Nat := z.root.eval (K4Linear.flags z.atoms x)
structure Entry where
  raw : Classifier
  matrix : Aff
  refs : List Ref
def Entry.normal (d : Entry) := d.raw.root.rename (fun i => d.refs[i]?.getD .no)
def Entry.valid (ats : List A) (d : Entry) : Bool :=
  d.raw.root.bounded d.raw.atoms.length && translatedFast d.matrix d.raw.atoms ats d.refs
theorem Entry.rename_consistent {ats : List A} {d : Entry} (hv : d.valid ats=true) {x : V} (hx : x.nn) :
    d.raw.eval (d.matrix.apply x) = d.normal.eval (K4Linear.flags ats x) := by
  obtain ⟨hb,ht⟩ := Bool.and_eq_true_iff.mp hv
  apply Tree.rename_ok d.raw.root hb
  exact translatedFast_ok ht hx

structure Group where
  atoms : List A
  entries : List Entry
  clauses : List Facts
  weights : List (List (List Nat))
  regions : Cover
def Group.real (o : Group) (x : V) : List Nat :=
  o.entries.map fun e => e.raw.eval (e.matrix.apply x)
def Group.finite (o : Group) (law : List Nat → Bool) : Bool :=
  verify o.clauses (o.entries.map Entry.normal) law o.regions []
theorem Group.sound {o : Group} {law : List Nat → Bool}
    (hr : o.entries.all (Entry.valid o.atoms)=true)
    (ha : allCores o.atoms o.clauses o.weights=true)
    (hf : o.finite law=true) {x : V} (hx : x.nn) : law (o.real x)=true := by
  let g := K4Linear.flags o.atoms x
  have cert := verify_ok (g := g) (allCores_ok hx _ _ ha) (o.entries.map Entry.normal)
    law o.regions [] (by simp [agree]) hf
  have eq : o.real x=(o.entries.map Entry.normal).map (Tree.eval g) := by
    simp only [Group.real,List.map_map]
    apply List.map_congr_left
    intro d hd
    exact Entry.rename_consistent (List.all_eq_true.mp hr d hd) hx
  exact eq ▸ cert

end K4Wire
end

section
namespace K4Guard
def getBit (xs : List Nat) (j t : Nat) : Bool := (xs[j]?.getD 0).testBit t
def maskLaw (ms : List (List (Nat × Nat))) (xs : List Nat) : Bool :=
  ms.zipIdx.all fun (es,i) => getBit xs 0 i == !(es.any fun (j,t) => getBit xs j t)
theorem atBit {ms : List (List (Nat × Nat))} {xs : List Nat} (law : maskLaw ms xs=true)
    (i : Nat) (edges : List (Nat × Nat)) (hm : (edges,i) ∈ ms.zipIdx) :
    getBit xs 0 i=true ↔ ∀ p∈edges, ¬getBit xs p.1 p.2=true := by
  have hb := List.all_eq_true.mp law (edges,i) hm
  have he := beq_iff_eq.mp hb
  change getBit xs 0 i = !(edges.any fun (j,t) => getBit xs j t) at he
  rw [he]
  simp
end K4Guard
end
end

section
namespace K4Packed

def digit (w : Nat) : Nat → Nat → Nat
  | 0, value => value % 2^w
  | i+1,value => digit w i (value/2^w)

def read (w : Nat) : List (Nat × Nat) → Nat → Option Nat
  | [],_ => none
  | (n,value)::cs,i => if i< n then some (digit w i value) else read w cs (i-n)

def unpack (w : Nat) : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,value => (value%2^w) :: unpack w n (value/2^w)

theorem len_unpack (w n v : Nat) : (unpack w n v).length=n := by
  induction n generalizing v <;> simp [unpack, *]

theorem unpack_digit (w n v i : Nat) (h : i< n) :
    (unpack w n v)[i]?=some (digit w i v) := by
  induction n generalizing v i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih _ _ (by omega)

theorem read_eq (w i : Nat) (cs : List (Nat × Nat)) :
    read w cs i = (cs.flatMap (fun r => unpack w r.1 r.2))[i]? := by
  induction cs generalizing i with
  | nil => simp [read]
  | cons e es ih =>
    rcases e with ⟨n,v⟩
    simp only [read,List.flatMap_cons]
    split
    · rename_i h
      rw [List.getElem?_append_left (by simpa only [len_unpack] using h),unpack_digit _ _ _ _ h]
    · rename_i h
      rw [List.getElem?_append_right (by simp only [len_unpack]; omega),len_unpack,ih]

end K4Packed
end

section
namespace K4Quick

inductive Store where
  | leaf (n bits : Nat)
  | node (cut : Nat) (left right : Store)

def Store.chunks : Store → List (Nat × Nat)
  | .leaf n bits => [(n,bits)]
  | .node _ l r => l.chunks ++ r.chunks

def amount (cs : List (Nat × Nat)) := (cs.map Prod.fst).sum

def Store.valid : Store → Bool
  | .leaf .. => true
  | .node cut l r => (cut == amount l.chunks) && l.valid && r.valid

def Store.pick (w : Nat) : Store → Nat → Option Nat
  | .leaf n bits,i => if i< n then some ((bits >>> (w*i))%(2^w)) else none
  | .node c l r,i => if i< c then l.pick w i else r.pick w (i-c)

theorem digit_shift (w i v : Nat) : K4Packed.digit w i v=(v >>> (w*i))%(2^w) := by
  induction i generalizing v with
  | zero => simp [K4Packed.digit]
  | succ i ih =>
    rw [K4Packed.digit,ih]
    simp [Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,Nat.mul_succ,pow_add,Nat.mul_comm]

theorem append_read (w : Nat) (as bs : List (Nat × Nat)) (i : Nat) :
    K4Packed.read w (as++bs) i =
      if i< amount as then K4Packed.read w as i else K4Packed.read w bs (i-amount as) := by
  induction as generalizing i with
  | nil => simp [amount,K4Packed.read]
  | cons a xs ih =>
    obtain ⟨n,b⟩ := a
    simp only [List.cons_append,K4Packed.read]
    change _ = if i< n+amount xs then _ else _
    by_cases h : i< n
    · have hs : i< n+amount xs := by omega
      simp [h,hs]
    · simp only [h,ite_false,ih]
      by_cases h2 : i-n< amount xs
      · have hz : i< n+amount xs := by omega
        simp [h2,hz]
      · have hz : ¬i< n+amount xs := by omega
        simp only [h2,hz,ite_false,Nat.sub_sub]
        rfl

theorem Store.pick_ok (w : Nat) : ∀ (s : Store), s.valid=true → ∀ i, s.pick w i = K4Packed.read w s.chunks i
  | .leaf n bits,_,i => by simp [Store.pick,Store.chunks,K4Packed.read,digit_shift]
  | .node n l r,h,i => by
    obtain ⟨⟨hn,hl⟩,hr⟩ := (show (_ ∧ _) ∧ _ from by simpa only [Store.valid,Bool.and_eq_true] using h)
    obtain rfl : n=amount l.chunks := beq_iff_eq.mp hn
    simp only [Store.pick,Store.chunks,append_read,Store.pick_ok w l hl,Store.pick_ok w r hr]
end K4Quick
end

section
namespace K4Quick
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def snodeData : Store := (.node 2240
(.node 1120
(.node 544
(.node 256
(.node 128
(.node 64
(.node 32
(.leaf 32 0x16000800003401f007806003c00980f007401c02000e002a02c01b0068050034000809000401900e00c002e024017000404002c004007002000101600a001a02800d000407802400000e000400001a008001e03000f001c05801c00680a0034000012000001801c00b0028048014000008002400800e004000001800100000280000030040014000006000000800800300000080000010000004000)
(.leaf 32 0x2e020007e05803f00a407807c013810009c00f01e01e000004000000ec0a807401c81400e400101c01c0002044001000006806c00780c003c035026000006803800100cc09000000080d00c4030018018005a03c02f000008000001700b00b00000220000058028000000406805401480c00a402201e014004e040027005405804c01280a0094000012000004801c023005c04802e0000100000021))
(.node 32
(.leaf 32 0x1a03000be03005f016c0b80bc02e816017402e01e02e005c04002e00000580b400000a000005903602c00ae068057000408000202b00f000000101a02a00a603005301400780a4028810014400f012000804806404f0000058002027018000000101a026009603004b01240b8094000016000003001c0240000044000011c0a808c022814011400101e0220002040001000006808402080c010403d)
(.leaf 32 0x5c000800005807a01fc0800f803f02d01f400105800080000ac07b000415000200002001c000105203880f00a007401dc1380ea03b026000000104a000000209007201cc1180000008220000001042038000207c00100001000dc00081f01b400003c000000203406b01a80600d403200f01a406802003400cc02c067018c0500c602880b0194063014031800007406300000500c400081c0004000)))
(.node 64
(.node 32
(.leaf 32 0x3e0500000078001000023012204f045024809d08804d013810c09b0248210000000841026409208004c0124058094025c1f812804b0260254001058000000208009300041f0002000020000000107a03781200f008e023c1d800000083a01e408d072043011807007a022c1c0110045037022400106c00080000d408700041a0002000033021407a06404001080c4082020c1800fa00082f0204001)
(.leaf 32 0x7806000000e80bf000014800005f02800000a704005e000007c0bb00000f017400004d000400008c05781701140b202dc22000005b04300000b504005a00000a800002cc26000000082002c4000096058000012800000041e814405703c02a80ad07605600001240ab000024000200003a02a400005200001500a00a4029c13814c000025029400008e00080000900a300001101260000200284000))
(.node 32
(.leaf 32 0x3806a01c00e00de037c1b8112000035021c00006606e01a80c80d8036c1881b206d03001f400005e04080000580d4035c0801aa06b02d01f400005603d800008007000001481a405f02101c0000040068000007c0cf00000f017400084603080cd08a0630198110000032c21800006502003240000540000190130000031c27800200002003140000960620000128000030c27000000083d02f40c1)
(.leaf 32 0x7408000000a40fc03fc1401fa07f027000000104800000020840f000041001f400081f00000f90a400000021180e503dc2281d007b04403c80f508607a01941080f3000028800000084103bc0f1040078000007c00000042001d807702003b40000a000080000580e903ac1f81d2075026025400004004980000800e700002581cc00004a00040c307a06881c80f00e300001d01a607103903740e1))))
(.node 128
(.node 64
(.node 32
(.leaf 32 0xa40900002150000000423023c05c03d044811d07808e020e0e8113046c1c800008d01c045011907008b02300dc11700041b0000000835045400106800000020800f000041481f8000820044400103e0500002118109043c228216087044043010d086000816a10400103c410021400004b000400007a00082100f0001041c1d820a0830530000001092000800011810300001e81f608103c04040ad)
(.leaf 32 0x8a000028011013f000020827c000040000400007a09c82780f013b00001d0274000829000412704009c000207c06d048423026c06683d04b813507809882680ec1330418248264000048000000107409802360a40fc04bc14024c00082004b400103e05d800211812b00001e824609503c04a400007409400000a40fc049c14024c07f024049400104409200020f8000000410024400081f0000121))
(.node 32
(.leaf 32 0x800ae02c008015f00042802ba0af05d00000010b8000800005815b025c1002b400083e05640010b60008000080156055c2d000200004b02c01550b200080000f4001054c1e02a404783a00041510720a602a007014f046410029c00081f000414d0b000000020cc147052c10029400081f05240010ae0a40002158001000019028c042016051407f0400a2000207c14300042a800200004604f4141)
(.leaf 32 0x400c000000a817f02cc2f000200003d000417d0780be02680e800105ec1c800000084605cc17908a00002f011017605dc2181e800004105d40000800ba000005800003ac1e82d60b903c05c40000740b602e00e416f00001982dc00003205b40db02c00001ae0a400100001002d400081f01b400108c0b400000f411400002302a80b304505601650880b102c810c09b058c1000f60008410584001)))
(.node 64
(.node 32
(.leaf 32 0xac000834018800000041903340cf031067408305e0ce00020b819b000430800200001606541990200cc00fc0ac197000415032c00086000000010400ca000207c19300042a80020c905f000400008c0c60320114000063c22031c00004106340000800c300000f416b062c1e031400003a05b01890720c400c40cc187000019030c000816000000108c0bf0308114000060c2200000c10430000181)
(.leaf 32 0x7c0e000021a8000000410037c00083e06f40010b600083781a400100001003700dd05a06e40000d0000800012c0c406dc2c836c000067000400007a00083680f01ad06cc1d836400084906c01b10cc00080001201ae06bc328000000864000400007400083580e41a506ac0e03520d503800041180400d4000207c001069c2c034c00086300000010660cf83480801a300040f83440008570684001))
(.node 32
(.leaf 32 0x2c00003c004000003581480020ef02800040000400ee000207c1db00040f03b400084d000000108c0da83b01141bb075c2203980eb04307401d50400ea00020a8001074c2603a20e904f00000010de00080001081cf000428839a0e706e00040000da00080001041cb00042003880e502007240010a00e303901741c7000436000200005c00041c50d600000020581bf070c1f838404b0200704001)
(.node 32
(.leaf 32 0x80100000005800007fc1f800000083d07741fd0780fe00000e81df07ec1c83f00fd01c00041f907000080000cc1f700001903ea0fb031000000102c00003e804000000042303d00f904500001f10880f603e010c1ef00002103dc00005100001ed0dc00001121041eb00002003d400001600001e907e00001d40f41dd079c1e03cc00003a077c1e50720f200000cc1e300001903c20f103100000da)
(.leaf 32 0xf6110043e1e800000043c8000000878000421d0ee00084381d821b085c3a843410c87408602190e600080001c80010000388002000046083c21508a0dd8428110000084c2180021090200844001054000842013000107481e800210703c08341b307400084180e420b000419840c105020082420803e10384101c000000042b8002000032000000108c0ff0408114000080c2204040000410804000))))))
(.node 288
(.node 128
(.node 64
(.node 32
(.leaf 32 0x6c11d848024800108fc48847811f08e000023d0580000470240001000047800211d04608e400011c000047023400008dc46000000088b08982351141170468224233000044000211907508c400110e000846021800108bc42800000087508ac22d108000045820c00100000a845011508208a40001020008000000227000040000000087f00042250fc112043c1f4001088c15044211107c0004000)
(.leaf 32 0xea13000021d024400040684bc12e80c097425606c12d04b8244000096c16000011b89f096025905811b8000278000095c4e800000088b094425511400004a8224000094c4e000012909b00000010fe12404a01f8000093c3c049c00089a0934001132126049600000000044c0494000897000424912c00000021d424700043a04881230950914001128000000224c000000406848412080c0904236))
(.node 32
(.leaf 32 0xec00005001c427f09f8520002000010000002c13413e000226400000043a84f400087409e400112613c000228c00000040684ec13a80c09d426e06c13904e824400009cc23046e00009f09c4259144138000228426f000050000000088b09a426d11400004d822400009ac4e000013509b00001f40fe13084d01f8000099c3c04c4133077099426413000000021d8000098c3880020fa09a0000001)
(.leaf 32 0x134150053826429f000000053c0000a70a7400014c000800029429b00003a00020000750a640000e814c000024c297000451800200000d0a5429401814a051a0d82910a4c488000149046000428f13e14705200b00010a3c20800200009e000000111614305182280000a2c44800014509c000028913600005100400000a1c08800000087f09ec2850fc00005081e027d0a0c3b850414089809e0001)))
(.node 64
(.node 32
(.leaf 32 0xea1600000054001000008057815f0110af02bd16004a80001d42bb00004b00020000750ae400002a15c000000022700043f853415b07e00002b50f015085681dc2b30ab44c05641510a30ac42af15415800002bc001000057055c0000ad00040000ec15105581c42ab0a9c5205541548ac01f400015615400002a8001000008054415300a0a902a515203e80002a02a300004380020000750a6c000)
(.leaf 32 0x15e00000022b82df00045680000008750b0c00113400085b82942c300043a85b40008740b6400112600080000342d70b580605ac1678160b482d516816a00021d00010b4c1e00000008b30b4400006c16800002c8000000445856e16708a0ae82cd112166058a2202c70b2c3a859400008700002c910c000059021400100004a80001630b1000000113816205841d42c300003a000000089b0b042bf))
(.node 32
(.leaf 32 0x5418000001ec00100003c05fc17289a0bf42dc13200084961d42fb00043a05f40008930a5c00001a17c05ee0302f70bcc1b05ec0000160bd02f516c000800027c00100004585d417908a0bb02f111217800002200000bbc3a85dc00008700002ed10c00000021d42eb00000a800400007f0b6c2e90fc17405cc1f42e701ec5a80000008780b742e50ee17200002602e30b785185c41700aa0b84001)
(.node 32
(.leaf 32 0x17600000022e8000000445863018f08a000031d11218e06362202c700004e000018d09b0000319020000057c1fc2610c5c3f000018b07809883150ee00006281d80000c4c38855618901000002a601a188061e03030f0c281b061c0000160bd030d17218586182e000100005b800203108b0c10309114183061022430700004400001658750c1400002a11400001fc2fc0c0c3f060417f87d0b9c301)
(.leaf 32 0x14000054a03433f0cf806067c19b8360cf400013e19e00003180010cec62867219d0c400040001860008670308001000045866019b08a000033511219a00002200000ccc3a86640000870cc42ed00400080001fc0010cbc3f0604197078000432d0ee000800003432b0ca806065418f8c10c9832907e00006502e432700046000020000360c9032517e00000022f832300045e86401910bc0c84001)))))
(.node 128
(.node 64
(.node 32
(.leaf 32 0x14a14d80021d435f00043a048800000d0d7435c0181ae06a830435b0d681b06b21ad0cd00000011981ac000232c3560d5c6500000008c90d54001190000800022c3490d4c4500001a90890d4434d1101a800002540000d3c5880001a70c700002b0138000069826c0000d2c0800001a501100002bd0fe13d86901f80000d1c3c04fa1a307700003450ec00006881c43430d085205540000100000341)
(.leaf 32 0x1361be070004037d0dfc0886fa1bf0b002540010ea15d80021d400000043f86c01bd07e0de43780fa00080001e03680ddc3b86ec1b90980dd43691461ba06e62a82b0000457055c0008760da43710e21b806da29036f0db85600fa0008ab0aa00010201b486d802836a0dac5480fa0008a80a8c0010ea14d80022683670d844c86cc1b18000d90365160000000229c00000044c06c416f8970004000))
(.node 32
(.leaf 32 0xf01d0000026839f00004c853e1cf0980e7400012e00005761d439b00003a05b200000d0e643980181cc070e35038a0e5c1b07241cb0d3000039516e00007283440000e4c2300020000160e303911a41c707203440000e3c5b80020000d0000038d19e00000022e438b00000500020000b90e2400106c000871033800100004586f61c308a0df03851121c207042203830df04a800200009c0df0381)
(.leaf 32 0x181e0076e2cc3b90efc6e87781df0dc0ef40001b600001122e40000eec6d07741dc0d9000400006c1dc00001100010b4c45876c18487f0ec83b50fc00007681e03b300004d05400000750ec40000e817d00000343af0eb806075c1d38d80eb400006c1d6000035c3a90eac6b07540000d5000000108800087500e8000000445874c17907f0e703a50fc1d207421f40000e8c15074400007b0000001)))
(.node 64
(.node 32
(.leaf 32 0x1ca1f000020580000f7c72005800088b0f643dd11416087b82243db0f6844000217789c0b100010fe00087b01f82e800040687ac1ea80c0f543cb06c1ea000038c3d300000b07a21e90e200040001441e687a03843cf000070079c0008df00000011b81e60000378001000045879400007f0f143c90fc1d207901e03c700004d078c16e09909302650ea1e200021d00000f0c4a800000080d0f043c0)
(.leaf 32 0x1da00000021d83ff0fec3a87fc0008740ff40010e41fe00023b000000043886e01fd0100fe436c0ea1fc00021d03f7000475800200000d0fd43f40181fa07d60d83f300007187e40000160fb83f11d41f787e03a400100001600020310e800003ed1ce1f600003980f000044587d400007f0f983e90fc00007d01e03e700004d049a16e0750f940010e8000048c0343e30f880607c41ef03600043e1))
(.node 32
(.leaf 32 0x1e820f88403cc00001c079000220f0b710740001e200000023c0000106c77800000088b10204191142060830224417105444070620b0750a8c001138000882826c413103c3a882400081510404111dc00000020d4000000408081c1bf875103400112c1fe00021d440a102c420000000815000840910400080001fc001101c3f06f220307800044050ee20208002602e3100c3a88040008740004401)
(.node 32
(.leaf 32 0x21421b888042443b10fc84087821f105000043d20e000000235000101c083000021d10510e0439208000000240c001000081000221b101000400011621a00001fc2de000006886421880c10c441a06c212086040042a10bc7b00022170ff000042d1fc21600023cc00010ac7e800004a8fc10984291f600088503e842700007c80020000f810940001ee00000023d8001108c7a88382110c60000421)
(.leaf 32 0x154230000244c00100000808b422f00a117436b15022e000221c45b000489000000087511640010e822c00023ac001115c88800200000d115445401822a086a36044f114c868886229110114400021e00008a03d400000041b089c000044112c44d16e22600003c0000000487000000080d1124448018224086a360442111c8688862230e41114000218000888842c0000de40b01120000361104000)))))))
(.node 544
(.node 256
(.node 128
(.node 64
(.node 32
(.leaf 32 0x1dc240000246400000041a88fc000918000000102023c08f804447b0df83a88f400089611e400122e00000021d447700044b08ec0008ec11d400122c00080001fc00111cc3f044823907800044710ee23808d426046f11b85185c400087511b40010e800088d83b446b00048a800000087611a44640ea23400021d046700043908cc0008ec119400122800000021c4463117c5206de2310ab1184001)
(.leaf 32 0x1825009220d8495127c80093624f0e1000449d17e0000938490000000491893224d12208a400024224b893048000000048f892c00011e00040001c2000892807c492124c8e824800011c000000111623a092022822e123c44891c242888122448d0ea246000221c001122c43091411791b000000112a00089102c4486121c63800200011a0000001138000890826c48311f43a890400081511fc481))
(.node 32
(.leaf 32 0x11800009801184bf00009b00000008b9000400026a25709784d04b512ec99897400013200044b911a25c000221c00112dc98800225b130000000111a25989684bc00008b006896025912e12c400025a00080000004af000096000000092b00044ad25425609541f400112ac1f044211112900044a925000089501d84a7128c46894c25287412904a524e0008000498001000092800200000d12844a0)
(.leaf 32 0x25013289c01d8000137c9280020ff947000000111a26e00021d04db000428000000081513644d802826c097a0d84c3135ca309a426b046135400011800009a84e0000134ca280001be14400044d128626289a05084cb133c14899a267141025400028000009984fc00000049f000226513d00004c927826400001184c700009d898c000138000000127426200024e400100009c097c26113700044c1)))
(.node 64
(.node 32
(.leaf 32 0x6c2798a005504fb13fc16000027f0d400004fd11800009f854c0000004a909ec27d02c00004f92a200009f054000013dca780000008e500004f50c227a00001d038f00006a09d82790d213c04f1118000072653800013bca689dc00094c00004ed29600000022d84eb0000a509d4000949000400026a27209d04d0000139c9980002730f400004e529000003fe4ac4dd138c95000027112913784e1)
(.leaf 32 0x1a428f0a40118001147cae000200015b000051d2b400000022cc089146c6e8a340000b900005192b228c000256000100009a8a2028b13400005152660000a283d0000144ca4000028903f00005112ae00000024ac506143c950000287129142050d2501410a181d8000142c928a14284956000400007e000005851c5070004aa800000088d14140010e8282000214027800040a8a0428081414044e9))
(.node 32
(.leaf 32 0x2680000a804cc53f14f4990a7c0000f800002c61e80000a7852000014ec1f800029d15714e05392c204a80002345370000b0000200012b13745352540000a684a44de14cc940000299076000053124a2980a5c5582aa14bcaf855000003f000052d014296054a3282a300000a8a5429481414a45171a828e0a500d8524149ca2800029304600045252bc0008000508522148c16000228f95d0000521)
(.leaf 32 0x2662b000004c8000157c468abc0000870cc455d26200000024ac001156c950ab42ac07d0b9c55907c18000004a4001155c94000200001515545540282aa0a840d854c154cb68aa22a90d400041f41242a70aa05b054f0004b5800000096a000454d2d20000002314549152c080a940008d400040002d00000a9059c5470000b30a8a2a316500000012c82a2000258c5430004b1000000093514d8541))))
(.node 128
(.node 64
(.node 32
(.leaf 32 0x2642c000003e000015fc5880002bf17300001051e80000af852000015ec1f80002bd15700005392562830af04a800015dc948a102bb12800005750ec0000ae849457315c8ab055400003f000034102a2b80ade05056f158c1b0adc0000e315a456d02c2b58ad85c82f40000b88ad40000e100040001b62b28ad0350001159cb80acc00004400040002de21b8ac85b800100009a8ab82b11340000561)
(.leaf 32 0xe82d000024983fc0004928b3c2ce1560dbc59d2be15400020fc599166c050b341b58ca0a8c00111a2cc00021d05970004a6000200001516545940282ca0b080d858d164cb68b202c90d400045911ce00000022fc58f0004bd0b1c00014f000400018a2c58b183500010a1cbc80002c517816240002ee2c38b105d80000004730b0c00097516140012e800080004d4579160c9a00002c1133160457d))
(.node 32
(.leaf 32 0x11a15180023e000100007a00022df14816f45b911a2de00020345ba16ecbe800000097c000000107e2da8b7055c5b616dcb0812a00088d14dc00111a2da00025803fc0004468b622d912f000000101a0010b604b800100009580022d712a0de45ad2520008b584a05ab168c4c0b542d30a316a45a71542d40002124000000457012400088d16940010e80008b485ec00000043b0b442cf88d1684001)
(.leaf 32 0x31a0000002630000177cc580002ef0c300040003142ee00006245db0000b200020000e3173c5d902c2e98bb0620001175cc380022eb186175400130a0000ba861039300007100ec2e90f600005d12a20000ba02dc0000004510b902e714e00005cd3062e58b984140010000c10b9400096317240013020008000600000171cbf8b8c00017e000000126a2d78b884d05b3170c998b842df93217005c1)))
(.node 64
(.node 32
(.leaf 32 0x1c8300000016c00017fc6300020000b600001591a804480000d85fb0000cb8bf22fd0fe00000010880008bf01d05f70000cb000200013517d40002562fa00002342c300040a8be42f881417c45c506c2ed0be06545e417bc0b0bd42f718817ac5ed30a0000bd864c43600003e800000099417985e93260000bd0648000179c7b000000099100005e5320000000263c5dd178cc70bc400006a17805e1)
(.leaf 32 0x2ac1b78c4057c61f0004550c3c0009a0000400007e30c0c3802861b0dac650c34000887186400133e000000223461700043a0c2c00094c000461533c000800005461318480a0c242fb0d8182061121a2fe8c20674609183cce0c1c0000e3182c60d18c306000066c0010000cd0000305105000000133200000020d8607000022000203e81518146040283020bec3605fc180c868bfa30119817f8601))
(.node 32
(.leaf 32 0x1e80008c8052063f18e8468c7c00080d18f063d2fa24000025f063b0004d2000000083f18d46392ae31c0b6e2346370004b00c6c0009a3000000111a31a00025806330004760a4a00092b00046312542560c604a400118bc940c5c31409818b462c1462d4800223462b00043a000231517b18a400134400000021d86271888468c4c000874189400124c31200023b06230004d08000000925188461d)
(.node 32
(.leaf 32 0x2c0000cc06c465c197cd5800232f0cd000065d36000000026bc65b0000d700020000e3195065902c32b0cb06ac001195cd680000009ac1954000098000800027864d194cd58ca032900a000065135400080006a4000193cd40c9c0009a7000400034c0000c9869400000049a8c6432513412d46492663240c824c8644191c468c8c0008870004645262245096c3e0001190c58890c3211730004000)
(.leaf 32 0x3843398d0070467b19fce00cfc000043000467d11a33e000225800112dc468cf033d1bf00006791b4000800003467519dc2d0cec0001be000400000033a00006f40000004de00023391bb19c466b0b60008ce00f866e19bcdd00020001b919b466c37000000026dc0000004db00023351b5000466936833409462346671998150cca3331b30004000364000800005466319880a0cc43258361968661))))))
(.node 288
(.node 128
(.node 64
(.node 32
(.leaf 32 0x3a800080005346921a7ce98d3234f0461a740003a20000d387380021a6cc0000034d1d200000013060000d307440001a5ce8000034b1cf1a5400008c34a00006000001a4ce700000009cd0004691398000000242868a1a3cc000003471cb000468d1180000d180b068b0000e500020000fc1a0c6893920000d107206851a1ce38d0c0009c6000000138a0008d087100000004e18d0400097b0004000)
(.leaf 32 0x3ba00080007700010000e10d7235f1c100006bd3800000d7876c0001aeced000035d01600005113783570d706ec0001adcdb0d6035b1b51ad46b413035580026d00001acc928d643589d9000400002c000050e7606af0004eb800000088d1ab400105435600021406ab0004eb000000081b1aa46a80343540d020d86901a9caa0d403531d100006a50580000d486000001a8cea80003511ce00006a1))
(.node 32
(.leaf 32 0x2ae0000dc07980950000de0d5c36f1bb00006dd36c3580db86d40001b6cda000036d1251b646d73b236c00002ac07d00000b000036b01100006d53ca03e800006c6d31b480d0da435f8f61b286d106c3678da07900001498230d963670e21b306cd3c600080007880010000a200000831e11b1c6c93c036400000d86c400001b0d8c0001df1b0c6c53bc362000005800100008500023611091b006c1)
(.leaf 32 0x5438000027b80011bfcf6800200001b1bf46fc03437e0dd83d86f71becf60df037d0161be40013d62ef00027a808900005b0de037b1de1bc46f53be37a00021a40001bcc7c0002379184000400006c000830c0d80011bbc1e0ddc00097a1bb40003d200000027086df1bace080003751c01ba46e408637400003e00001b9c5880003731e800006e53ce000800076c0001b8ced000037101600006e1)))
(.node 64
(.node 32
(.leaf 32 0xea39000027440010000de000238f1bb19c471d36c0008e386d471b1c504c0e3438b9d61c640013e438c000279c0000004468e2c00082a00047153e631480026d07131c38468e2400082a1c4400136438800021d470f00047400000009251c347083b23860e162ac07d0004af8e140009f21c240013e200080000587021c1c088e0a3831e501f40013e038200022587030004f7800000088d1c04001)
(.leaf 32 0x6c3a0000011073d1cfcc98e7c0001fa000000121c39e00027e40010000e10e3e39d1c119ec73938039c0e5e10c7331cdc468e6c000896000473526239a096c7e000000047c00023990b11cc07313d000080007dc0000004ed80023971da1cb472911a396000203463c1cacfb0e540009f5000000102c3918e5055c7261c9cf3012a00088d1c940012c039200027d00000004468e440009601c84001))
(.node 32
(.leaf 32 0x43b0000083000000050580023af0c81d747584140008eb830c75a1d6d0480020001b919b4759410000000281c0011d5d0300023ab2051d5475211a3aa0ea607c2071d4d02000200020300040000363a80e9e06874f1cec6c0e823a70fd1d2874d4040008e9880474b0000b880f60009e0110c7493563a30e9080074700041500000009ff1d140003fc3a18e887f40000004fe00003a11fb0000001)
(.node 32
(.leaf 32 0x1823b98f008640001dfc230ef63bf2181df40000583be000250c0010000890eec3bd1711de40010580008ef00700011ddd0b80020002161dd400042a0008ee885000000041b0ee23b917600006364263b68ee08480001dbc730edc000a11000000116c0008ed88400000005078ebe3b520e1d9076941a3b4000010c0011d9c468ecc0008960004765098000896c2347621d8cdf80000dc80d1d841b7)
(.leaf 32 0x1a3d00f3e03079f1e701b00003cf22f000079d45c00000028b479b1e69160f3411b22b1e6478c4543cc000022c7941e5d148f2c00002c1e5400129a00080008a078f1e4d138f2400082c00047911303c800028980010001128f1c0002241e3400144600080002bc7891e2d110f1400022100000014403c28f1087c0001e1c9c8f0c000a1e000400043a3c2000287000100010d8f043c0a1a1e0476b)))))
(.node 128
(.node 64
(.node 32
(.leaf 32 0x48000000028fc00000040500023df23e1edc7bd0003de00028d42c30004760f74000a3200047b947a0008f708f000000050d0f623db0ec1ed40014643da00028ec0011ecd1d0f64000a3900000010f63d58f608e07af1eb91b800203ea3600047ad46a3d600028d00000004050f4a3d50001ea47a846600080fa2a47a70005190f4c000a2800000011d83d200028c87a300051880023d12300000001)
(.leaf 32 0x363ef80029340000005260000000a4b1f740014943eb8fb83b07db00040d8fb23ed249000426515c3ec00029200000004050fa23eb0021f547d40fa000812a3b07d30004438fa4000a4700000011d83e8000221c7cf00051d0f9c000a4600000011d83e58f9891400000080d8f903e524500007c948800080004f400100012180023e300a1efc7c54743e2000221c7c21f0d210000000a411f047c0))
(.node 32
(.leaf 32 0x4b600000021d47ff0005190ffc000a5a00047fd4b200000020347fb045c06022e3fd0151fe47f80283fc0fd22bc7ed1fdc408fec3f9a511fd40014b03fa000095c00100012b0fe23f92551f240004a83f78fe094c0010000d40fdc00025200040004a23f600021d07ea1fad2804920000ae00000013263e38fd00707cd1f9c0e0fbc3f324f1f847e51d83f200028c80011f8c0d8fb03f124e0000001)
(.leaf 32 0xea40f904099400000080a903a40f26500002ae3a00008000990001206c08903040d23a206400112c3e10f86044001205d31902040b000205400146a3a380021d4813000519000240926200048114c2000000286880a203c3a901c000a3220340014c000090188e880b00052f80000009b920148094bc3d79010974001201d1a900c000a5c000000102240010080007a9200cf29004000a322004001)))
(.node 64
(.node 32
(.leaf 32 0x4e241d908013483f20f80005be000270000083d4de41e00029b8001000136907400026c000000140240e107007482120dc0e906041b26b20c88350ea41a00028c800120cc0a845e3f10151f7c0014d400000029a482f000534105441707520b400102a415905899c0010994b2845e0008112094829008414104e16c00102543a904c0008961e280010ea412000225882300051d1044000a660000001)
(.leaf 32 0x14843010be8d800101f52e800242f27c21740014f60000002040856216c0110b442ca7a000407d15042c000221c85700053c8000000875215400110e42a00023ac001214d3c000000080d214411701808b90a006c84f21380d109c41c8af211884d02000010989dc848212c269094000a7621240004ea00080009d084700013980020002722114841020421908813422c00047490840000860004000))
(.node 32
(.leaf 32 0x50c00000021d487f00044b10fc0008ec21f400150a00000021d487a21ec42000019881521dc87910800010f0a100010001000002000283000487502043790e83b087300044b10e243928200000010f611010e0a04000000408000243728021a086d00443600029f00f000043a90d400088700048694fe0009022068862219c3a90cc00088721940014fc00090c83b086300053e80000009b92170861)
(.node 32
(.leaf 32 0x5240000002a4489f00014800000008100ac000015e44e000022489b226458913400028f000400023844c0002a380010000c210ec44b01921f0895032446112822088f224c3a9124000887000489102a1179120a3400000040a911a000a8c00000015160000002a2888b000544910c445075222400102a4159110a20001221d4380000008102200885008442110682800102543a91040008962204001)
(.leaf 32 0x47046000008dc00001f405000045f00022f400046600000fa90c00122ed4d80000008ec22e400146445c000206c24c000406916c45a80c22d48ae06c0001168a688b122ccf19164000a990000001530000116004000122bd4b8000000a1b22b48ac434456112e2c08ab2274c3114e45529622a40010a2454000089c2a300054a913c45304d22948a327a452000221c00000054a114400029322808a1))))))))
(.node 1120
(.node 544
(.node 256
(.node 128
(.node 64
(.node 32
(.leaf 32 0x46400000023b08df000519000046f01b00048dd53e00000020348db1e7c060f3e46d01523648d802846c11a08ac8d6235c5791aa46b276000400053c46a0002a748d2234cf28000000a9c23440010fc000800064c8c7233c0e000046701c233000049a14d800092c8cb000125119400000a00008c900446400001f4000025521917446300a231400001445e11888f88c300010d118400007b22fc8c1)
(.leaf 32 0x15e48000002248ff12480f91fc0002a5000000132647e000090c8fb00007611c200080d23e48f801847c11e80d800023dc5091ec000aa000008f554800080000548f323c80a11e44748af23c40004e400011e00408ec23bd5191dc476aa2000400005800084ca9f400023ad5080004751390b0c001326474000090c8e0239c0511cc00000a239400048647111c8a6c000238d501148000aa02384001))
(.node 32
(.leaf 32 0x4d249000009a091f000008800048f00424740000b6000012a990912246c08923400001124509194c648c00008689170000dc922a48b25e2300000022000117c990001244d4b00000008752444001464488000205424c000406921c48680c243490806c0001218a6890a242d548000000aa80000909142000000205490724180a120c47e8b0241490154e44f1208a9890300008400004810a80004000)
(.leaf 32 0x3215800002bc93f00004480fa000a0124f40004c849e00001d48e1000406927449c80c24e493706c0001270ac800000040d926c49a81a24d492515e4971268ac493324c40c80024992a100040004b00009260ac092f0000790000000aaf24b092d0320008662ab800024ad5680004952ac24a492844400080004e4927000555924c000aaa000000140248e1248074000248c0e924200026a01ec000)))
(.node 64
(.node 32
(.leaf 32 0x344b000006e495d257c5212bc000236000007d02000012b800895b00013d000003ea83000495957000000021d495700044392ac0008152554001004000000203495325480612a44a603600009515344a792a0adc00100015b129a4a72b500040001f8000000206c94b25280d129449f0b0252494054e4a092909c8942251d5a00004a3272251494435a0d780009109430001008000000ab30000001)
(.leaf 32 0x57a000800086c97f25f90d12fc4b701d25e497d0484be12f404097b00055e000203dabb0ac000043a4bc12e4ae897325dd5a80024bb116000097502a4ba000264c00100005780020fa0af00049710fc00092e0ac096f00015c8000000984259496d03200012d806496a00014600e000028a25a40005124b40000040000259c0212cc00020a00000955064ac12c804096300000812b44b12802584000))
(.node 32
(.leaf 32 0x36001000003499f1e7c060f3e4cf015267499c0284ce132a2bc999266d6080004cd08b00049975804cb13300b0001265c4e0000000a7100000013264c79328070000264c0e132400024b26440004944c800000280000cc52191744c700a263400001445e13188f898b09310d131400007b26209894700008000028000000806930c4c280c261498006c4c19308afc00000055f13040000a10004981)
(.leaf 32 0x58800000020549bf26f80a137c4dc0af26f40000204dc9378b0c9bb26e93d000200001f0004265580000800064c9ae26dc0e13604db01c00009b549e00013683b09b300011900004d901b26c400049000080003b09af00000d8f90000243268c9ad0144d493588e89ab1f0443935400024100040000144d293508f8000269c000f784d32c20ff00014864711348a6c001238c761344000a322684001))))
(.node 128
(.node 64
(.node 32
(.leaf 32 0x1d84f000008c89a100000693bc4ee80c27749da06c4ed93b8b24000000564000200001527649d80284ec13a22bc9d700016013ac0001ad00049d555e4e993a8b1c00100001500024e92c600000013264e513a0070000273c0e00004e724f00009cd1d84e600008c8002272c0d800200024300049c90144e41358028001271d1f000000080d27149c40184e213800d8000270c3393824e12c50000001)
(.leaf 32 0x49600094003b08e1000076139600024300049fd01400093f88e82a31f040693f44fc80c27e49f406c00013f02349f700056893ec000ad000009f546400080000549f327c80a13e44f4acf27c49eb59c4f713e0b3400027bcc200001582c327b40000044f613d4b3000100005793d400008923440013264f4136e90c9e1279c0513cc00000a279400048600013c8a6c9e300016593c40002ca0004000))
(.node 32
(.leaf 32 0x5b800014408e8000000457943c0002db2874a145b450e1430b64a19286d00800050d2d800000010320008536b5c000285d00942a50b27400000015ac0008000b54a1300056a000200000d2844a10018508141a0d8a0f270833941c0002d3000000102a5061416050a0b281c5780025052d228240010200001410b400010008c993fc50301c27fca05038500940893c001280c76140400023200009cb)
(.leaf 32 0x5c228c0002804a3928fc0e800051f01d28f40004d251e00009a0a3b000008800051d00400040004c84891470044a37000008922851b26328d424c43451a00006e4a3228cd2f0002000011000000201a518145e030a2f289c1b000051708d28b40015c05149458874a2b000554000051500800040005be0001450b7800100000a944c51281428948fd160512143ea9c89e288d6800005112dd0004a21)))
(.node 64
(.node 32
(.leaf 32 0xea53000008c80020b0132000252f011296ca5d47452e0f822589aa000008800252d263000000101a52c14ae030a5729481b000052b2e92950a555d00008000234a53000573800200001b2944a500345281480064a44293c5794985272e6293400011600090448b0a4b2928160002523ae50000a495c8524148c22c001291d7180000008930000a455c40000002b3ca430ac16714840002c32904000)
(.leaf 32 0x15e5400000968a7f06e44494fc000a3229f40005e00008000034a7b29e80614f4539836276ca795de53b14f0bb8a77000576800000083e29d0a755d800080002a400000040d94e453881a29c4a6515e53800009c8a6f29ac0814da5372eb26e400044e53600009440000004c214ce5350190004a6915200014d022400000051894285332ea000400040252f94c8074000298c0e800053126b0000a61))
(.node 32
(.leaf 32 0x325500000a28a9f000144953c0000100000a3a5064ac1538040a9b00000812b454d2802a6495503454c00006e4a9709fc08000019880d2a54a9401854a15140d80002a4d5f151a5492f52a3ca915e85480002bcc00000057900005472f100040000725460000bbc0002a2d5b01e000081b2a24a88034544127c2c0a872a055392825432782a08a855a000015083b0a830000d6800200021d0ff0000)
(.node 32
(.leaf 32 0x6c0001580bfcabd2afd7f157c000aa724240005fa55c1578040aba2aed7e00020002a70004ab95f600000021b00002add7d0000000a1b2ad4ab443455a1546074aac2acc57956255907b29340001165569560be4aaf2ab97c0000000af7000000147400005ce1d4aab2aa54a95540000af011000015e5540000ad4aa72a995d00880002db2a940015b40ac9548bd80010000c2153a5510190000aa1)
(.leaf 32 0x1808b95c0054adf2b780a15bc5698af2b60add5b600095b8b04ad92b6d8115b400002c0000ad506e0008000c0c0012b5c4595ac0003022b540000ea00015a8c040010000c9959856901c1f34ad103800015a093c0012b3c76159c000a320004acd0363ec000290c0012b2c0515943e280a0004ac947c56400028683a22b1c76158c562a322b10ac560000000028ec000000406958456080c2b04ab6))))))
(.node 288
(.node 128
(.node 64
(.node 32
(.leaf 32 0x43458000001ec02c00052180020000ec2bf40014645718002034afb2be80615f457b8360000af929800095f0c1000000040a95ec57a8142bd4aee15e57915e8b040002bcc16000056a2c02bc0af105856a00009c40002bbca200000009932ba4aed03800015d8070aeb00012595d400024a000400048657295d0028ae700000515cc000a4300048e41d857200028c8ae323780d800000080d2b84117)
(.leaf 32 0x1458f16400008bd2c7c5493ea0000ec27d400048658e13c8a809f500007616340002322c640000360010002034b172c5806162c5898360000b1529858a15f0c1c2d300040a96245888142c44b0a15e5871620b040002c3c4595a80002c02c34af14565860002c18b0b00018280000009932c14b090380001610070b07000125960c00024a00b000048657f1608028b0300000515fe58123e2c04000))
(.node 32
(.leaf 32 0x61600096807b00002cfd8500000008152cf4b3c02859e166c040b392ced84800259d23200048d159e00016702bcb3700018400000009932cb8b350384d81668070b3326d525966450024a2cc49ff01459796600088c82cbc7605460002432c6cb2d0145960000028b1d2cad1f164c5950002ca4b2846a14d8000b08b27000076000200021a2c94b1e0f659096488e08c02c8d1b00005912350004000)
(.leaf 32 0x14000166090cafe2d7c0516bc00000a2bfcb5d47c5ae0000868b5b00003d96b459200a0000b2001a5ac16ae030b572d4c1b16aa5ab30e000000161a5aa0000c3000000040a96a45a88142d44b4e15e5a800000409b92d3d0e80000009932d28b4d0384ff96980700002d2d278000501a432d18b490145a413f8028b4726a12191c40008ec2d140014644e58002034b432d0806168459f0360000b41)))
(.node 64
(.node 32
(.leaf 32 0x4865be9700a6cb7f2df9658000000aa000000015404fa80023b0b7b00051915c600000d2de4b780185bc16e60d80002ddd8396ea5bb16900040003d800016e8c5000000040a96e45b88142dc4b664565b816da0440002dbd6180025b7313000400015e5b596d896000100018916d4000b112d9cb696205b40002c3c00000041c00000009932d80b6503800016c8070b6300012596c400024a2d84000)
(.leaf 32 0x205ce1740b90b9f2e798b80e00003160000b9d62a0000002b0c00009316180025cd0af00043883265c817300703fc2e5c0e172a5cb24f2b8c3fc4965ca07f8928b930ff00517225c90021f54b911d8151800290cb7c2e3c05171c51000a2e04b8d47c5c49718000b8b2e291a8536000ac22c9c0014345c417041ecb852e1d1c0f5e5c32360004b220145c117080007a92e0c5493ea0008ec27d4001))
(.node 32
(.leaf 32 0x15e5e00000594bbf2ef58e177c00031b00000011125de00021e00000004c997745a6a432ec4bb90145da97708e8bb7000043976c00024100000010145da000090c0002ecd4d93c65d92a00a8c0001d85d800008c89cb000006975c5d680c2eb4ba906c0001758c68baa2ead7a0000000b19000000102a5d4174e050ba72e640c97365d30af2e84ba56305d2000007c0002e8d8b974400008b0004000)
(.node 32
(.leaf 32 0x4620008000034bdf2f780617bc5ed8360000bdd0ce5ee0002c8000027080a97b45ec8142f64bcf15e5ec00009c80002f5c0817aa5eb2f900000014565e897a89440002f4d8f97a4000b1e000400059a00017a0c740000004c9979c0002432f28bcd0145e61770028bcb00012191c40000ec280800101a5e4178e030bc72f101b16aa5e32ef2f1400107c2fb9270054bc32f080a17845dd8b00000bc1)
(.leaf 32 0x54a0001800c840000004c997e05ff01c2fccbfd0385fd97f893cae32e092597f4000a4a2fd8bf91d85fc000206c7ea2fdd24800200000a2fd4b921d85fa000221ca2000047617e45f881b0004bf148a000000290c0012fbc0517dc51000a0004bed47c5f4934e3b0beb00051900025f523d00040004345f297d03b0be700051917cc000a3b0004a200f65f2170e028be32e107617c4000a322f84001)))))
(.node 128
(.node 64
(.node 32
(.leaf 32 0x65800000029800000004dc800000080d3074c1c01860e18300d8000306d869834000b2b0000c196540008000054c1730580a182c5ff8af3024c1510260a181e074001304d9480006090680004c11648608000061800002557018166073280004c0d64e6060000c9800100000a8000605325000400003a00098102a0c073004d680006032693014c0464814d8000c8cc0300040f98040003220004000)
(.leaf 32 0x4586201878268c3f30f999000004a9490000c3d1dc0008000cc400130ed0d187400033030e400011661c0000c78c370001418000000b2f0004c3565c0008000a0cc3030cd969864000b0130c40001165778000b0c000000500985061701d2084c2d03a00018589ac00130ac3a9854000a320004c2902a1178002990001309c08984c40d0110004c254c66120002868c1f308c3a9844610a323080c21))
(.node 32
(.leaf 32 0x66a0008000804c5b317c0e800062f01d31740004d262e00009a028700013218a862d011316400002262a98b098cc5700010d18ac0001b90a1c0014c800080001d4c5300051918a4000815000000101a628189e030c4f312c1b000062733431340012c46260002cc800100000d989462481a3124c2f15e61a1890cccc43311c45988c00030131140005060001888b983fc00011d000262114d30d8c41)
(.leaf 32 0x2200019000008bd31fcf293ea00000d31f4c7c01863e18f20d800031ed8d000263d08e000000103663c18ee068c7731805798d463b33931c8c7505800018e806400031cd80935400033831c4c6d05800018e0218c6f00019b80006370f200040005a400018d844cc6b00011900e0000019318cc695c863418cec04ba200010400006332c231940014b400018c8cd800000050e80006312db3184001)))
(.node 64
(.node 32
(.leaf 32 0x3465019202bcc99327d58993c64e819000402c5b664d9938d046790005a0000264d277000000155e64b1930028c9700040c800200033f0000c9567c64a0000cf4c931fa99e1924000b3b0004c916740000002804c89323c0e800064701d32340004d264600009a0c8b000008800064500424742bc4c862a1910044c8700000898aa643263321400043464200006e4c81320d2f118064125d0000b22)
(.leaf 32 0xea6600002258a2000043a997c65e8150004cbd4ca000000299000132ec0899745100110004cb94c6659997000081532dd6106f800087532d4001464000996898800100010d195e65907532c400146465800029800012880dc995865725e1ebccad4ba0009644044ca932ac000f526551e527d40010ea65400028c8ca700052d000200000d3294ca401865219440d8000328d86800000081b3284ca0))
(.node 32
(.leaf 32 0x4e467019ae040cda337da3800266f346337400104e00099b8d14cdb0000c997440002f9336436503a00019b02180f000011599a066b2080000cd568866999a88040010001a199a4000b3b0004cd16840008000990000333c5300006670da000000140265e1998074cbf332c0e999066526b3148cc90ea4fa80029a4cc70005341986663075331400102a2a3198899c001000008998266100420a037d)
(.node 32
(.leaf 32 0xea68019fe21ccfe33fda80000000a7e000000101a67e19f6030cfb33e41b000067d30d3068b5603667c19ee068cf733345799c267b34f33a8cf502067819e8d1ccf133cda299e40000b1284c0004740008000d38cec33bc58800067734d33b400003a00000027d4ceb0001a60000000b4b3390ce969400019d045cce6339c360000000b490000ce54a403d8000b70000338da4000067133c0004000)
(.leaf 32 0x34690000024c000347c459a3c0002640000d1d6ae0008000d580010e0d6d9a3468aa640000d1954e68c0002c04d170000161a2c00035500000015c06871a2806c000344d7e9a2068935434440016a60000002d48001343c3a800200035134340014c40000002610d06342c0c90f86850190000d091100009a101d4d070004438002614a830004d0502068210e8040001340d401a0400081a307cd01)))))))
(.node 576
(.node 288
(.node 128
(.node 64
(.node 32
(.leaf 32 0x6c60000002d88d3c34fdb0800069f13934f40016c00008000730d3b0005af800200000d34e4d3801869c1a680d89db34ddaf1a6c000b5d34d40016b8000000286cd3334c90d1a646860af346cd316726951a60a14d2f00001600006972640000d2d6b66960000d5cd2b0001ad0000000ac23470d296b26941a4622cd270001429a4c00035734940014c80001a48d600010001a200006912853484000)
(.leaf 32 0x46a6b00002dc40000004ab9ab46af0001ea4d5d6e06ae00028c8d5b0005b7800000088d35640014646ac0002db8001355db680000008153554d540286aa1aa20d8000354db600006a9256000000145a6a81a9e8b0d4f12f5b59a9c6a1b6a353400026a6a59a98da47960001141a8c6a536835240010580009a90260d470005b3800200021635140006cc6a20002d940010000249a806a13643504000))
(.node 32
(.leaf 32 0x2c06a08002234d7f0004b01afc000a3a35f40016f80000002234d7a35edbd800000100d35dcd796f60001af00800010001bd00020002190004d752ae6b91ae88e8d730004b00f843e19570004d716f26b51ae0000d6f00051a824800088d35b40014640009ad8de000135adbb8000000a1a3590d6911a6b400028c8d670005bb00026b323a35940016ea0000002dd0d5f358db98f5e6b13720004d61)
(.leaf 32 0x7160008000e28d9f0001c4800200001e3674d9907e6cd9b38e1822c0005c41b34000131000400070e6ca9b30e18d973658000124000385000083d70841d0000404d76364c709af86c90e1362cd917066c69b20234d8f00051900026c700d12d87e201a3ef8002e080000005c09b14000b803614d8911a6c40002034d86361dbf8002132b7e12d80012ae6c01b08df4d833608f0800204a88d3604001)))
(.node 64
(.node 32
(.leaf 32 0x10e0009b80e4800135ac0d1b726df08d36f400110e6de0002e4400136ec761b74000b9000000016e86da1b7055886036ddb900026db27c36d400171e00000020fcdaf36cc0110b46d90ca36c400110e6d80002e380000004469b5c00088736b40012980009b58e3400000040a9b546d481436a4da806c000022a06cda736980d1b4c6ca0493678da507e0001b48e30da0368dc31b4400097e3684000)
(.leaf 32 0x7340000002e64ddf0005cc1bb66ef08d377400101a6c31bb8e5c001221c1f9baa6ed37d3764dd83ba000812a234dd70004b01bac000b96000000111a6ea0002580dd30004761ba4000b95000000111a6e79ba04bc0000cc4069b986e712f0000dcd0460008000e500010000c000026e503f371cdc91d86e4000258087121c81f80026e339336fcdc50046e200029f0dc3000461800000088d3704001))
(.node 32
(.leaf 32 0x74e0000002e98dff00006300026ff3a50004dfd748000000286cdfb37e90d1bf46f496137e4def7466fa9bf0e88df70004289bec0003680a8c0017426f81be8e188a537cdd01be400039f37c40f973c44f80000fc1050000249bdc00013337b4deb1626f60000e740010001ce1bd4000b9b000400020a6e59bd03d8dd1379c7b1bc06f31323788de511a6f2000221c001378c06896c44800d2234001)
(.node 32
(.leaf 32 0x7560001c40ea8e1f3879b20002000139387400155670e0002ea40000004809c2470d0e10000e191c270b8000e080930001c09c2c00038038540002ae0001c28df4e130000f0800004aa193820e112ae708000055ce0a383dbc9c1c00021a38340006e87059c18dcc8c00000ab800045f2190004e097440000002234e070005191c0c00080d093000102a7021c06050e0337f01b00007013a83800e01)
(.leaf 32 0x2c27201c6ced0e3738fc0f1c7071f3a70000e3d03c71e1c745ace3b0001d98000000a4438e40002020000002ec800000047b020a00004938d400026603e8002404e3300010c9c6400008d238400102a7181c5e050e2f38b41b00007173b100000010367161c56068e2b386c249c487153b038a4e271ec0009c50ebc0010001d7000271303438940001c40000002eb4e22388c7b0002198bac0000e21)))))
(.node 128
(.node 64
(.node 32
(.leaf 32 0x7342ef0000e64e5f0001cc1cbc00003f0000e5d6fa72e00007740000254c01ca272d03f396400007e7299cb0e4ce5700000d1cac0003743950e552ac4af00000fc0002570c000027293b9000000111a728000221ce4f00040692aa0008153934e4c0287261c860d8e44392ddc1c907253b7392469a76c0000002504e46391d6e8000000bb50004e452ce00097acec400100000d9c8472081a3904e34)
(.leaf 32 0x6f27400498868e7f0001ba1cfa73f37300040002ae0000004054e7b39e80a1cf473a83639e493874c73b9cf0f000010001701cec0003bf000400043673a1ce6868e733990709cdc73902439c4e6f07e7380002ef8001024dde820a0001cc39b4e687787349cd8eec00139acaf000073500d25d000109200083fe124001399c95000273303439940007740000002414e5b398c7b00007310f63980000))
(.node 32
(.leaf 32 0x6c0001d40bd4e9c3a7c069d3c000bca0004e9d7920008000f200003a6c1e000200001b3a64e9803474c1d163d8e8f3a5c249d2874b3c73a5400026a0009afa8b0a4b3a4de300007493c53a44e9026a000948e1400002915e21d1c082bc33a340007847460000f045180004809d087450e10000e891c27440000e04e870001c01d0c0001570000e856fa0008000864e083a0cab9d040001573828e81)
(.leaf 32 0x367601d7e068ebf3ac0249d7c00001e3af4eb807e75d1d78f38ebb0001e680020003683ae40007980000002414eb43adc7b000275b0a90000eb526600000028c4eb23acc5000020000bc3ac40017960008000404ea93abc7080007570e10000ead7060001d58234eab000119000475500d00040004320009d5055cea53a9d1d1d4c3e096026a80002ae0009d48de400000040a9d447508143a84e9a)))
(.node 64
(.node 32
(.leaf 32 0x7b476e9dc0f64ede3b7d218000000bd800000017ae0000002c2c0013b6deb0002000219000000103676c1dae068ed738d0b09dac7683b438dced571a7689da8f540003b4c761da400016b00040003981fe0000124ecf0001b71d9a7673d4000400026676600028c8ecb0001e980020000153b24ec80287641d820d8ec23b1d771d887633c908dcec57a40008b98f440003b0de800020003cf0000001)
(.leaf 32 0x7be7801dfef780000005ee800000088d3bf4efb74277e0000124ef80000249df40003bb3be4ef777877c00000fc0010001ee1dec000bdb3bd4aa43c20008000414eee3bcc7b00007790f63bc40007327780000e60eef00001f80007429803944eed07e77600000fce533badc99dd44aa81a3ba40006e87740a140fc0000cc40a9dcc7728143b94ed906c0001dc8f48ee329d1771db47711673b70ee1))
(.node 32
(.leaf 32 0x1c20001e40e0c0013c7c469e3c000a320004f1d01a25b00028640013c6cab9e346ba1570004f196f278c0002868f133c5c469e2c78aa323c50f157ca0000002dd80000005ba00000008153c44f100287881e0e0d80003c3d179e1278730b3c2cf0d7c87861946f8c0000005d300027853e200040007c27840002f8000100010d9e0c782a1a3c14ef41c277f1e08124f023c0c3d9d2a0001352ab4f01)
(.node 32
(.leaf 32 0x2d07a00000fbcf3f0000c4000200001b3cf4f3c03479e1e46124f283cedf71e6c79d1353ce40007cc79c00006000003cdde387f800023a0004f3529a7949e688b0f333cbca39e64798bed00000957d80001e605f40010001f5800279721a3cb40007d479600004d4f2b0001f49e5400018000000017d0000986a600f243c9df39e4c000be63c9400026a5778000f080000004809e387910e135f0f21)
(.leaf 32 0x26a0008000fcc0003d7d611ebc000b6e0000f5d7e400000027300003d6dee18c20009013d54f591c20001eb0384f570001c09eac00038014440004327a71ea855cf530000ab9e9e7a93793d440004347a80000dd051100050c800200008d3d340014647a6000203400000040a9e947a48143d24f3e06c7a09e90fc4f433d1cb400007a311c3d1400156c0009e88fc00000004069e84000acf0000001))))))
(.node 288
(.node 128
(.node 64
(.node 32
(.leaf 32 0x6e04fa8000054f7f3df80a1efc7b90363910f7d7fc7ba9ef82b8f763dec069ef4000bfd3ddcf797f80009ef0fec0010001fd046e000bf900000014a67b99ee8b700010001fc000000081b3dc4f700347b81eb4124f643dbdfb9ed67b702c0000f6d1ec0001ed8f989aa0001fb1ed47b382c0000f692627b40000fd40000f49fa00007b31a03d940004642ef00003d8f5c3d8de29ec47b03e63d84000)
(.leaf 32 0x1ec0008058f70f9d3e7ce51f3c000c0200040006800009f38e300000005d69f307cd00a3e640011ec00080001ac0003e5e009f2c0004003e547ea6787ca0002cec0013e4dff80000009013e2cf911c20001f20384f8f0001c09f1c0003803e340002ae0001f18df4e1314e10c9e9c7c51573e240002ae7a79f10de4f8700010d1f0c0003743e0cf856e64601f08dc80002c88ab80007c100022f4f81))
(.node 32
(.leaf 32 0x6b79f80b08fbf000446800000088d3ef40014640009f78de000100010d1f6e7dd08d3ee40014647dc0002dd80012881ba1f687db3731ebcfb56e4000964455cfb13ecc000f527d937027d400111a7d800028c8faf0005b700020000153eb4fac0287d61f4a0d80003ead8680007d54053e98fa98087d400024300013e9e018000000b4e00000010367d21f46068fa33e48249f367d13b03e84fa0)
(.leaf 32 0x2c20000002dacfda3f7df980007ef4083f7443680e7ee0002cec0013f6e0300020002190000fd958a0001fb10080000004809f8a7eb0e13f20fd51c27e91fa8e0cf4c3f4c4693ea000b813f440017007e61fa0234fcf0004069f9a7e737f00040006fc000000255cfca3f2dbe9b062db08d3f240012c05100002234fc73f180680027e337b00000014320009f8855cfc32880ab80027e13793eecfc1)))
(.node 64
(.node 32
(.leaf 32 0x368001ffe068fff3f5c249fd67ff4123fccffd07e7fc9ff8808cf13fee049ff40000b13ac40008227fa9ff02c40003fdda69fec0000e100000018207fa000103c0000006071fda7f940d0000ff13467f79fe06440000005a480007f7252024c0008180001fd902c00033880f1fd47f003f3f90fe94040009fd1028fe700041380027f34093f940003267b08000f7cfe33f847080007f1131370c000)
(.leaf 32 0x8360000003068001407c46800200041940740016f00000002415016406c7b1ba280d0f60001019264000a030235017000443800278e980000501507e80a1b920fc001404dc9a02400081a3c4d01111a808201e21d00e403e0c0000000b91000000102a806201605100b40041b2008805405401500982e803a010d4c0000e2c53000080341607d800182a00000030510030000d300028014130004000))
(.node 32
(.leaf 32 0x7ee81d2080e5503f000016000081f219000103d84a81e000108503b0002120000000ac240b103984681c20664d50370001caa06c00042140d40014320002069088001000204000081939540c4000034818000014000040bc9aa05c000219000102d84200080010800011701ee2054812a1900010297688140002f99027000016204c00041f000000183c80f204806c000408e0ea04081141c4084001)
(.node 32
(.leaf 32 0x86600000028b505f41791620bc340c3241750536d482e0000709058416e18a0b400002c4164001238000800096d056415e181a92000a1641540006cc82a00030bc0010000f3a0a46a142e413905185a00020a10b104f000615800200042a34ec00102a826209605104b41101b1d848253fe411d0492d2000a0910a4001081a14208c2cbc27411400084c000000286d04341090d208480e04940ad041)
(.leaf 32 0x880000a1001d507f00061f8000000b7441e107d3b283e20f697400101f5b9000283d43e41e400187a000000205907241dc0220ec83a8b8000407d3e083a000225907300061e000000088d41c400112c83800027b800141be1d800000081b41b506c03483620c00d906541ae1d0000835439000106966883400030e0000419e1ba0cc000c36000400086a830a0c862906300007100008314340000001)))))
(.node 128
(.node 64
(.node 32
(.leaf 32 0x6fa850213f124001025446a13c0009604274001890000000223509b0004b02134000875426400188e0000002235096425cdf800051d00d424d09537e00021291180010002228002000138000509102c845a1201d508f0004b0211a8474440000001372336a11910c00000040b0002845442421108900884400030f85d0000446a10c00089600050858820009ad605107e420c46a1040008964204001)
(.leaf 32 0x17e85ea180e890bf00056a217c0004300aec0018a885ba17914d0bb42e8e80492000c5242e40008a285c024114089f00000b0dca0001e742d400038085a1bd62c50b300022780020000db42490b11a884c21603510a742bc21a15485708d42b400112c000a1580344b642ae27000000080d42a000189a000000313000000061aa14c000c4b42890a511a8520002034d86428e25000253601642710a1))
(.node 32
(.leaf 32 0x2c87000000590d7437e2121bc00001443740006e886d21b87650db00012e800003e81600010d900886c00002e000001f49c000286b45b000000111a86a00022590d3000406a1a40008040000001036868219e0690cf43101b000086745a433400035c863a1982310c9432e2ca19400090f0004000326000219116000000062b800086345600050c58aa000000286d0c343090d21848591e643050b6)
(.leaf 32 0x8c80000002c690fe43fca8800200046343f40008c4000800086d0fb43e90d21f48758e143d50f962087c21ec0590f70006308002049c601b9400085487a21df17d0f043ce2f00028791d100010f101a66a000279c0010618f380028771bb00050ed8ba876000117000000046da1c48750d400010e91a8873800113438f00021aa1cc00044b439400002c00021c8df50e3000224800004a93843550e1)))
(.node 64
(.node 32
(.leaf 32 0x38488f2240f7cf00447e350000000a3a00001af11a88e223515111b0000f38d880001e744640008bc88c222f17c6c4000234a22c0008cb3bd51158d0000800036d10e444c6a00008890d4444400086a888000112d10f00000b0000742938435510d02c88600000590d7442e21221486901444240006e88840d6405800028e80da20c88281a44150fc06c880220919d101440e3300008814650000001)
(.leaf 32 0x11a8a000022580013c749c000289f01644f509002c000a27910913b00040a1e2689d08d44e513812c89ba2711cc000000620000000081b44d513403489a224e0d800044ce39225889947144bd1318e089800031bc00100018d225c00002a44b40008dc0008000bb912944ae36a254000c6c000400001a89400031ac00000050da24c892a1a44951141c288ea24879d121448cdca2440001c20004d7d))
(.node 32
(.leaf 32 0x43200022c109515f000238a0760002c240b115d8468ae22ae70915b000223a2b4000471456400143200022b11ec00100020400008ab44745540000288aa0000140000454ce122a400021900011518e200080011a514f45310c80008a747a45340018f281380011e1146452c0a80008a5477451d1498388a400031d800000063a800280fc7440740011b689fa288351098450c6a00008a10430005141)
(.node 32
(.leaf 32 0x90a8c000020b000145fd439a8e00080645f117d9086eb000120d17845ed0900008bd0e645e40019040008000021177000640800200001b45d51740348ba22ce0d916845ce33a2e400006b45a91718b48b722e0b8116f0006400000000c7f45b40015e88b600011f800145ad538000000a6500011698fa00080011f000000050da2cc8b2a1a45951453ce8a822c8fdd15e458e23a2c400002c0001161)
(.leaf 21 0x21b46551944348ca23100d9191464e46a324000c8c000400086a8c6a32122d18f00024500008c748900040007c88c5a3190280000006442314000ae8000118990e00080008b5187461916230c3b5a99461517e6d48c2000083d182460e430efa0002794159181)))))))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def st1 : Store := (.node 832
(.node 416
(.node 192
(.node 96
(.node 32
(.leaf 32 0x1f096807403801b00d006403068c00b8054028013009004402000f007023401a00b005001cd1600800340140080030010004000)
(.node 32
(.leaf 32 0x69301f4114d2403b348810407003701b40d4bfc0330af07a00605d801700b4058690015011020402734791e00483873471a342f8)
(.leaf 32 0x2f302f1a78d3a05b0ec1a70d3620402b042cd340531e1814404069934c0134d2e696025012609069502340e80783fe34a0230072)))
(.node 32
(.leaf 32 0x7f03f01f40f807b03d01e40f007703b01d40e807303901c408006f35201b40d86a335104300d014a03301940c86a12139a80d3e)
(.node 32
(.leaf 32 0x91048027413809b04d026413009704b0254128093051023cd506a73530df8d4a08b045022411008704302141080830410204100)
(.leaf 32 0x6b13581abc2fc6ae35682cc1700b786c02d4d586ab05902c41600af05702b41580ab05502a41500a705302941480a33550484d52))))
(.node 96
(.node 32
(.leaf 32 0x6771de9af41680db86d1af01726bb06b035402c0d30b69ae84240cf0671ae48e86b835b8324d6c0c735a86c41880c3b5a1accd64)
(.node 32
(.leaf 32 0xff3639b1852e0fb07d1b143c26c401f9b0c7cc6c207903c4cfe6c107703b41d80eb07503a4d800fe073027cd7e10006e055cd7c)
(.leaf 32 0x11f08f047423811b08d046423011708b04542281130890444d9e06a0d09b38d9a6cc0609b2c2106ca3648416d901030668406214)))
(.node 64
(.node 32
(.leaf 32 0x14f21204f4daa1ee36a04e41a814509b04d625212a1f40710b921800a38f700841343699b481e81480938df02484833688ad8da0)
(.leaf 32 0x5ca0689b802b80340ad1b7c2b06de1cd02f0dba15336e1b6cdb46d936c05348186d714c85242501330aa03482881430a11188dac))
(.node 32
(.leaf 32 0x6ed3760388bee0e42099bacdd43cf1d185d4dd26e837387fc2e016f373038c2e46e50b51b90dc66e218d05942c81633708f082c1)
(.leaf 32 0x6fa37c9be016c6f70cd1bd82dc16c0d19bd4de81930c91bccde46f10be82e831818b2168844de00f50c31bbc3081970e39bb81ec)))))
(.node 192
(.node 96
(.node 32
(.leaf 32 0x1382349c1c3827060dd06e43701b7382876c3681da0d99c10e0670220b86b4e0270002e1bfc3501a737f06948406fd37e1744df6)
(.node 32
(.leaf 32 0x19c08683003b84790da91343807100eb1c3ce1c19b38683cc3a01aa0ef9c302c21ce1e70724e1670a1da9c241ae7080e146d8376)
(.leaf 32 0x1fd38f8374e3c1fb38e9c703f01f738d87d4e341870f91c64e307171859c583d87150629c50e261e7b8907943c81d5388977c3bc)))
(.node 32
(.leaf 32 0x21f10f087443821b10d03842e272a3089890e527283939c98e4a20f9038320e4820e10508244107233910814e423953900804400)
(.node 32
(.leaf 32 0x23f11f08f447823b11d08e447023711b08d446823311908c446072c39588b445822b11508a445022711308944482231110884440)
(.leaf 32 0x25f12f09744b825b12d09644b025712b09544a825312909444a024f127093449824b125092449024712309144882431210904480))))
(.node 96
(.node 32
(.leaf 32 0x27f13f09f44f827b13d09e44f027713b09d44e827313909c44e026f13709b44d826b13509a44d026713309944c826313109844c0)
(.node 32
(.leaf 32 0x29f14f0a7453829b16882f8e5c72d14b0a545282931490a4452028f1470a3451828b1450a245102871430a145082831410a04500)
(.leaf 32 0x7340471ccc5782bb15d0ae45707323988ad45682b31590ac45602af1570ab45582ab1551cc0e5e2a71530a945482a31510a84540)))
(.node 64
(.node 32
(.leaf 32 0x73939c0b745b82db16d0b645b02d716b0b545a82bd1691cdc5a02cf1670b345982cb1651cd85902c71631cd43f42c31610b04580)
(.leaf 32 0x74314d0bf4e841513a08be45f02f717b1d0083473f1e81cf85e00fc1771cf4e782eb1751cec8ce73a1730b945c82e31710b845c0))
(.node 32
(.leaf 32 0x31f18f0c7463831b3a48c6463031718b0c54e903131890c4462030f3a39d1861845a3a28c246107441830c146083031810c04600)
(.leaf 32 0x33f19f0cf467833b19d0ce467033719b0cd46683331990cc466032f1970cb465832b1fc8ca46503271930c946483231910c84e94))))))
(.node 416
(.node 192
(.node 96
(.node 32
(.leaf 32 0x74d3a61d2c71235b1ad0d646b03571ab0d546a83531a90d446a034f1a70d3469834b1a50d246903471a30d146883431a10d04680)
(.node 32
(.leaf 32 0x3df3209840eb221907c0e047aa7581f28fb00183821b31d5ceac7550e518b860e7541e60da07407531ba1d48c4c7513a81d3ce9c)
(.leaf 32 0x7693b41d9c6ea5c63b301ac7262f23b29d90c3a3992051060ec67623b08280ec06323af9808ebc6513ae9d70eb664b3ad06906f2)))
(.node 32
(.leaf 32 0x6470118eb47683a73b90ebc8cc1943b88e9884261a3b80ec403c3d43b78e3039a76e2e797c0eda1cc3b6059ced676a3168ef00a4)
(.node 32
(.leaf 32 0x63121299246d67810509e007b077f3bf0dc0efa3633be1decef47792fd1de06fa3cbbbb819c0be3c53bb0ec0eea3db1e21dd0ee6)
(.leaf 32 0x7933c90ff4f227901749e3c7f078e3c69e3079a0633c581a47e078a1fb987cf125cd3c40530f0e3c73c30e00f0a3e33c21e0cf04))))
(.node 96
(.node 32
(.leaf 32 0x6303d21e8cf446293d08f907307a03cf9e78f3a79c3cd9e68c4a7993cc0dfcbbc3600651e5c6dc41c1ae08bcf2c4033ca9e50c16)
(.node 32
(.leaf 32 0x7b621f1ed4f687b324690e4f647b12f39990f607af06610c08a47ae3d69eb08587ab0f31ea88507a93d41e9cf4c3b33d28eec58a)
(.leaf 32 0x47a3e20278f867c23e09f00f7e41622b11548be7be02a0660f7a7bc2271eec8984423dd19b4f727b833319d488844321a9edc8e6)))
(.node 64
(.node 32
(.leaf 32 0x47f3eb9f58faa7d42389f4cfa47d13e81f3cf9c44b3e69178ca87cc17d9f2cf9468417a90c88d07c93e41f1c8c87c61741118f8a)
(.leaf 32 0x49f24f127493849b24d126493049724b1254928493249124492048f2471f7c91848b3ef1f749100092429f7075c7db3ed1f64fb0))
(.node 32
(.leaf 32 0x4bf25f12f49784bb25d12e49704b725b12d49684b325912c49604af25712b49584ab25512a49504a725312949484a32511284940)
(.leaf 32 0x4df26f13749b84db26d13649b04d726b13549a84d326913449a04cf26713349984cb26513249904c726313149884c32611304980)))))
(.node 224
(.node 96
(.node 32
(.leaf 32 0x4ff27f13f49f84fb27d13e49f04f727b13d49e84f327913c49e04ef27713b49d84eb27513a49d04e727313949c84e327113849c0)
(.node 32
(.leaf 32 0x51f28f1474a3851b28d1464a3051728b1454a285132891444a2050f2871434a1850b2851424a105072831414a085032811404a00)
(.leaf 32 0x53f29f14f4a7853b29d14e4a7053729b14d4a6853329914c4a6052f29714b4a5852b29514a4a505272931494a485232911484a40)))
(.node 64
(.node 32
(.leaf 32 0x55f2af1574ab855b2ad1564ab05572ab1554aa85532a91544aa054f2a71534a9854b2a51524a905472a31514a885432a11504a80)
(.leaf 32 0x57f2bf15f4af857b2bd15e4af05772bb15d4ae85732b915c4ae056f2b715b4ad856b2b515a4ad05672b31594ac85632b11584ac0))
(.node 32
(.leaf 32 0x59f2cf1674b3859b2cd1664b305972cb1654b285932c91644b2058f2c71634b1858b2c51624b105872c31614b085832c11604b00)
(.leaf 32 0xa711b096f4b785bb2dd16e4b705b72db16d4b685b32d916c4b605af2d716b4b585ab2d516a4b505a72d31694b485a32d11684b40))))
(.node 96
(.node 32
(.leaf 32 0x6462072a10b88a831b4aa08c0aa8154029fd4fc6871f529f54f8a7b53d29e54f05eb2f097d14eea7653aa7694e85bf2e129cd4e4)
(.node 32
(.leaf 32 0xa931172a4842ea9154817c4c76a8f0d12a3951aa8c2f797946d45e42f697c951641f5452a255109ac543aa18260a852f00de82be)
(.leaf 32 0x5be1cf077554a05031a2a91546aa2550a475540a9f54f17b0c78a9d54e2a6d30ea9a4ebaa65530a973020e5005e43754b2a55528)))
(.node 64
(.node 32
(.leaf 32 0xab655aaad1566ab20822ac4c0238d5582abcc6662f30daab955aaac51c9008c444114d697a4802aab5552aa46daaa816f2a9d54c)
(.leaf 32 0xac632f2134cb865b562ab10cb05c156198508d8ac2560ab0157e0de2e72af8be66551c5aaf557819e55daae95725fc55c193556e))
(.node 32
(.leaf 32 0x1f456b2b54cf8ad421dab4d5a418a22811255a28183392b40cdc445332ab3ccd8ace218ab3559866f341999d596aca564ab2158e)
(.leaf 11 0x3452b6cd105e832e915d390ada56cab615ae)))))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def st2 : Store := (.node 832
(.node 416
(.node 192
(.node 96
(.node 32
(.leaf 32 0x1f80f004403801b00d004003001606a01d402a7e13f0003801e013009003401800b005001cd16008003569000a0030010004000)
(.node 32
(.leaf 32 0x3f01f1fa00887e70228104fcc29e01b47c806815c0191c4c98802f12b158c0587e50155f902040273479f8c0480230a79f88040)
(.leaf 32 0x73f3f79fb80b83133f69fb00ba2043f58418d347ea02901440a004f34c1fa409804b02501244b204702340f405246a0210230072)))
(.node 32
(.leaf 32 0x8a3fb81f40f807b03d01e4fec09c03b05940e809b039899808006d3fa9fd007006b3650ba4fe63c93f91544afa0633f89a80fe0)
(.node 32
(.leaf 32 0xe522e9fe86020770448b5413017004b416c4140ad37c027c13c0911688234d4a08b83c01f865e0873fc92d450608304d0b6cff0)
(.leaf 32 0x1ab14ca0041788003ff82ccffc0b786c02d41686ab3fe82c45860af85700d415812405502a41ac4c33fe00b45180a30491fec140))))
(.node 96
(.node 32
(.leaf 32 0x80a06f1af41b80dbc049af01720d7404201c2700d30a2834500c8050671ae48646b8065201041a80335a87a90040c335a0428180)
(.node 32
(.leaf 32 0x81436382e902681240883e41f00f707b04801e8810075064901e0ef079025c1d82dc40720350180fe4059c101c816d07103841c0)
(.leaf 32 0x81d40e04744be11b08d04646ac30c16ea06c97881a40c94e10301070871b38e766c90801b2c22e81740b041420881506684041c6)))
(.node 64
(.node 32
(.leaf 32 0x82109f04f427882038884e437e81f18304d426813309904c426012f09704b425812b09504a425012709304943c881e3688f6830e)
(.leaf 32 0x15f0af1b8104c15b0ad20942b01570ab05542a815338f0545048823411053429814b03383242901470a304dc28827d0a11db4280))
(.node 32
(.leaf 32 0x17f0bf05f42f817b4189bad06082f0bb20b82e81730b907fd05a82c41583482d816b0b7a0a8dc682941410f904e16303505842c0)
(.leaf 32 0x19f0cf20ec16c19b41d20e4dcc1970cb063d07019341b8644de410b0c720d81fe83506f8844de071b41a20cc3091830c120c8300)))))
(.node 192
(.node 96
(.node 32
(.leaf 32 0x8454221c1d0861c042100506aa1150e0876c10c1da0d983143601af377210508083f0d520f835083d37f20f03481a30d10684340)
(.node 32
(.leaf 32 0x19c08687750944790da9eec0b471042487543a81d3386a12012a1cf0ef87343981ce0e5211c1f81c74231c243886aa0e146f03b0)
(.leaf 32 0x1fd42c03750ae1fb38e87e43ee85642a87581e01f642a1c650a6852428a14035a84f42721350981e7b89212c3a01e309d07843bc)))
(.node 32
(.leaf 32 0x86243082c10c021b10d08642e221710b08550be85e42e9c9842020f9059a70e4885c14ea16d0b420e3912164e422031010806128)
(.node 32
(.leaf 32 0x23f11f08f447823b11d08e447023711b08d446823311908c446077111708b4458312128889c45029408f152437286502f21910c6)
(.leaf 32 0x14913508910d48691a08c150d0257110219ca6e86612900104a024f127093449824b125092449024712309144882431210904480))))
(.node 96
(.node 32
(.leaf 32 0x3461a821d04f887313d21c85d487143815e50de51d04080dd0dc26f13721b44d85b243604604c62f918b899003a26916821ac658)
(.node 32
(.leaf 32 0x29f25fa1ec53829b0470528e5e1c81880ae852487a16721e45208782590a350ee28b19f8a010ec28743a8c904e20191410a04514)
(.leaf 32 0x88414d220c5082af153a2085423a60508ad043a05315909c8a32277440a2009742ab2868aa50fe35743f21f50f82a315101a0540)))
(.node 64
(.node 32
(.leaf 32 0x73916f222899822b4448b6511031e16b09d85a973a1601a983ca88716d0c2510c2cb16522145902c715c0b143f42cf1610c0c582)
(.leaf 32 0x3e115f224111e2fb39a0b346b648b17b1e485e80bd1790bc444288e17011d85d8515446843028277717222305622e3171222c850))
(.node 32
(.leaf 32 0x89b0758d6463831b0b303ec63089a10f8c546285ae1a8a2641b489844b9d1867413b44b225461089412a01586a48934492244600)
(.leaf 32 0x8a8453949867833b45322951488a34510cd42383392ab12e11428a01970b984d089f3c78ca465032744f100d13a3231912270e94))))))
(.node 416
(.node 192
(.node 96
(.node 32
(.leaf 32 0x35f45b22d46b88b445981951642b505315e116257345822bc5128ae4568d351588ab1338d2443c1ec05422a84b43544548bac680)
(.node 32
(.leaf 32 0x37f1bf0df46f837b1bd0de46f03771bb0dd46e83731b90dc46e036f1b70db4e8836b1b50da46d03671b30d946c83631b10d846c0)
(.leaf 32 0x39f1cf0e7473839b1cd0e647303971cb0e547283931c90e4472038f1c70e3471838b1c50e247103871c30e147083831c10e04700)))
(.node 32
(.leaf 32 0x3bf1df0ef47783bb1dd0ee51788bb117a2e87683b31d90ec47603af1d70eb47583ab1d50ea51723a745c22dced63a31d10e84740)
(.node 32
(.leaf 32 0x3df1ef0f747b83db4608f651803d71950f547a83d30b39dec7a01771e70f347983cb45fa2f85e63c71e30f147883c31e10f0517a)
(.leaf 32 0x3ff17aa3251908c7034a31918a3f71fb0fd47e83f31f90fe87e08c41f70fb47d83eb1f50fa47d03e71f30f947c83e33e7230d184))))
(.node 96
(.node 32
(.leaf 32 0x41f20f107483841b20d10648301ae3cf9e78f3a17a209104482040f207103481840b20510248104072030ed91968ca2011004800)
(.node 32
(.leaf 32 0x8d32da1ed51a48d14681424f6443721b1990f6073123490c08a48cf35419dd19c7ab0f310a519a8cc3d410948484232111084840)
(.leaf 32 0x47a3e223791ba7c20f723711b64162b823688be8d902a05b8cec7bc22623611ae44246b19b51aa8d423099d444c26121a91288e6)))
(.node 64
(.node 32
(.leaf 32 0x8e83eb9f591ce7d42389f4d1cc4784729f3c19844b47211788e08e323711b48d86841ff06f86424621dc2388b74463470a3811be)
(.leaf 32 0x49f24f127493849b24d126493049724b1254928adf2492b795baadc24710e91da8ec475a3a91d20092429f709081233ed1204900))
(.node 32
(.leaf 32 0xaed19812f55d8aeb5752ba55d0ae70dc14455ccae55722b8d5c448f570ab80b564ab25512a49504a725312949484a32511284940)
(.leaf 32 0x4df26f13749b84db26d13649b055d57b2bd49a84d326913449a04cf2671334696af426512c15e64c7114abc8a40af15782bbd5dc)))))
(.node 224
(.node 96
(.node 32
(.leaf 32 0xab57c13f49f84fb27d13e49f04f727b13d49e84f327913c49e04ef27713b49d8af727513a49d04e727313949c84e327113849c0)
(.node 32
(.leaf 32 0x3028f2c11606b0258080b96000d557fabf8a1c5a32562bf55f850c28188a8a0450a287a5d8a10afb57d2be4412444042996c9fe)
(.leaf 32 0xb1229f2c4562053b29d14e52260b2587ac3961a53329914c4a6052f5860c0961652b2952c2961290b58406d160eb06582947c400)))
(.node 64
(.node 32
(.leaf 32 0x55f58e965d63855b2ad2c6d634b1918b0a4563055304995ed3fab1758b2894a98b1558a02e0a900485899514a885432a11504a80)
(.leaf 32 0x57f59223e0af857a2bb9549646b222ac8d386325072b925f467cb2159015b4ad856b2b515a4ad05672b32c7cac852c2b12c78ac0))
(.node 32
(.leaf 32 0x59f2cf167565059b5939664b30b262cb165451e5932c91644b2058f2c71634b1858b2c51624b105872c31614b08b2528e16044f0)
(.leaf 32 0x5bf2df124d66a54d0818cad6681164b192e56665102dd89d414a1115992cc5660b2f28bacb965ab2c29eacad654b292d11684b40))))
(.node 96
(.node 32
(.leaf 32 0x5df2ef1774bb85db2ed1764bb05d72eb1754ba85d32e91744ba05cf2e71734b985cb2e51724b905c72e31714b885c32e11704b80)
(.node 32
(.leaf 32 0x5ff2ff17f4bf85fb2fd17e4bf05f72fb17d4be85f32f917c4be05ef2f717b4bd85eb2f517a4bd05e72f31794bc85e32f11784bc0)
(.leaf 32 0x61f30f1874c3861b30d1864c3061730b1854c286133091844c2060f3071834c1860b3051824c106073031814c086033011804c00)))
(.node 64
(.node 32
(.leaf 32 0x63f31f18f4c7863b31d18e4c7063731b18d4c6863331918c4c6062f31718b4c5862b31518a4c506273131894c486233111884c40)
(.leaf 32 0xada32f1a193dab3959c2cdd66c65732b1954ca86533291944ca064f3271934c9864b3251924c906473231914c886433211904c80))
(.node 32
(.leaf 32 0xb445a1ab556844533d9ad05680b3f59f112567a11025a2b40cdc445332ab3c96cace218acf159866f223199d596b3b331ace958e)
(.leaf 11 0x3452d2168e6875a3115d39066656ca79d68a)))))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def st3 : Store := (.node 832
(.node 416
(.node 192
(.node 96
(.node 32
(.leaf 32 0x1f9d800740140ec00d8a0d1dc01700b005402800f00900440320100070034018018005921c00e00900340140085860018004000)
(.node 32
(.leaf 32 0xf601f1fa0d247e702281051e427101b40d42b611617d80c49885d828c966805802b01501111e28f047780941063be36c9f88040)
(.leaf 32 0x8f502f016035405b02d1a70d3c20402b01540a82b31e181460a004f47a23ccec804b16c812609069502340f407804334a0230072)))
(.node 32
(.leaf 32 0x8fe04493391fa01a250a3f011409c17181d40e909b03981c408033e47da29d1f46a33510fe8fe614a47c81951f08f7213a3d8d3e)
(.node 32
(.leaf 32 0xe504f24086020770410b541300f204b0254414093051027c1200911688234d4a08b83f82685ee087843021520290047f89c8ff0)
(.leaf 32 0xbf3580bcc2fc0bb3ff83601700b70ce150cd7e0b912a02c45860af93e02b41a60ab29d8c704a690605324150ee9043550ad9206))))
(.node 96
(.node 32
(.leaf 32 0xdf3279af41c80db06d036416c0d743303541a81530b69b6c42480506704081980cb1e80324d6c9080c407a920e0c38611accd64)
(.node 32
(.leaf 32 0x91007f02e839090f07d24381f090d0c003d47cc0f3076a0dc1e06c148603b815c2d704ba42c1d00e74851c101c41000bd8385212)
(.leaf 32 0x4c108f245823811a48a828c2308880ae045413a81a48a244c22006a48907785d210b0609b2c5b06ca08304172221030140404214)))
(.node 64
(.node 32
(.leaf 32 0x82309f0a7cdaa13b09d247027014548d84d62561471ee84c426091a48c807808491809984d01e8148093849424881e48b9cc4240)
(.leaf 32 0x15f0a89b805ba9234911b342b01573b302f028c13d0a903452420220a708e524014b14c852425012e48f834829a91e0a1118923a))
(.node 32
(.leaf 32 0x6ed37624a42f817d418a4a02f01770c8a49c2e81e30cb87fc1d49260b7038c3066e5492a0a82d03a5377059504e9243708f082c0)
(.leaf 32 0x9344999be03be1d34991bd8330931498065476e193c979c9432018f49720d925a18b0c5084525818701c061430992b0e3a4a825e)))))
(.node 192
(.node 96
(.node 32
(.leaf 32 0x1bf0df06f43781bb0dd06e43701b70db06d43681b30d9031527893b0b321052741ab0e7a4e52701a749b86943489360d124d4df6)
(.node 32
(.leaf 32 0x1ce0f003010941db0ed07643b01d70eb250cbd29424a087443a09400e59c302c293f0e5072452e70a49f24f43887080e10704380)
(.leaf 32 0x1fd4a303743f89450fd07e43f01f70fb07d43e81f30f907c43e01ef0f707b435a1eb42707a43d01e70f307943c870f0f10785288)))
(.node 32
(.leaf 32 0x55643082c043821b10d08642e221710b085442885e3939c9929420f905832129285c14e941129020e3910a14e429473900804128)
(.node 32
(.leaf 32 0x23f1258a8129a30011d0fc049a23712b88d529823311913d858e3b62ff08b44582db115089d296294113089444820811108844ac)
(.leaf 32 0x25f12f09744b825b12d096409a07b017219c26c3464a789444a059f12725384984a211f0c8c94a568273090c94801c1210904480))))
(.node 96
(.node 32
(.leaf 32 0x2881a8254866a87308ea54511a2af43809d44e88a91588a10b4c26f273a1b52a026b13509a44d026713309944c826313109844c0)
(.node 32
(.leaf 32 0x7d01ba1ed2ac02404702f8e5e70b14b0ae85240c416715545208781470a2d2aa95419f8a012a6002152a16457808418d88f0514)
(.leaf 32 0x73414d220d2c8963153a5885428b84b08ad043a9604af8b912bc2bb440a5752b895b15525690fe3574aca560a0e95727e81a0152)))
(.node 64
(.node 32
(.leaf 32 0x2df311209863c081444891d2d29684b389d85a873a4389a985a088716d0b3510c4a04b30b2465096515c0b145882cf1610b005a4)
(.leaf 32 0x2ff15f0b805f815e3a08be45f032f2ca8bd48343c81c925bc5e08134b70bb4c1c2eb4b681a48ce777196a2305cc96c17125ad2d4))
(.node 32
(.leaf 32 0x31f4bc0c752ee2520d725d863031719925d4e90313115a5d062097318725c821030b1850c252e236c4b80c146a42c12cba244494)
(.leaf 32 0x8a822b26012fe33b08b8ce50f297e19b0a706683334be8cc466048b19725f065889f1fca5ed2f45a11930c952f22a31a68c84640))))))
(.node 416
(.node 192
(.node 96
(.node 32
(.leaf 32 0x35f45b261480c35b1ad0d651642b51ab0d546a89844580c4851234b462a60d1582dc1a50ca443c1ec43b26086883434c08d04462)
(.node 32
(.leaf 32 0x37f1bf0df46f837b1bd0de46f03771bb0dd46e83731b90dc46e036f1b70db530c3dc1b50da07403671b30fcc6c8363395987ce9c)
(.leaf 32 0x98d30f1d9c73839b4c601ac72698b4c50130c3a3991cb90613127624c41aa475a38b1c50d7130e02324218f8eb63831c10e04700)))
(.node 32
(.leaf 32 0x19e4ca03787683a74c98ebd32499120287188423b34c80b2078a3d41c30ef439a98f4c70ea4eda1cc1daa0a4ed66f31d10ef00a4)
(.node 32
(.leaf 32 0x3df1ef0fa025a781090a66533077f3bf0f54efa3d33711dec8143cf1e70fd07983cb45f819d32e3e73bb0f1ceea3db1e2265932a)
(.leaf 32 0x1a31ff267d33c8c71f89e3c69c3f73b42674ec06a11f926706108c41f71b107d83eb1f5266cc9299a3c30f948325311f10f847c0))))
(.node 96
(.node 32
(.leaf 32 0x41f4d490788389a83d09d5073031a20b269c61a17a207269882079920610347d236017926948104074d2268d3444032012685340)
(.node 32
(.leaf 32 0x43f21f10f487843b3ef95d135c9ad4d610d53569aa21910c486042f21710b485842b2151ea85fa7a921310948484233d28eec840)
(.leaf 32 0x45f22f11748b845b22d26c08b04574d78d4c8a845322911448a044f227113489844b225112489044722311148884432211104880)))
(.node 64
(.node 32
(.leaf 32 0x5054d99f591ce47b23d11e48f047723b11d48e847347211c48e09b201918d88d846b23511a48d07c945e23888c89b117411848c0)
(.leaf 32 0xb515a82d3d69cb4d299926493049724b12549285bd5a62d2d69448f5a4a6e53708a024512241649b72429f7136c1233ed26d5368))
(.node 32
(.leaf 32 0x29e25f2d60ff4aeb15612e49704b725b12d49684b325912c49604af5abad589584ab5aaad50950b5303d0b281542875a9159097a)
(.leaf 32 0x4df26f13749b84db26d13649b052d5aeac305042481d8934499e0ac2cb13341d64cb5ae13255e64a3114ad6ca40b5a261ad655dc)))))
(.node 224
(.node 96
(.node 32
(.leaf 32 0x4ff5b22d8c9f8b621a493bc9f04f72c2961048849e5b0ad809dc4d426993b09e0af75af93a49d05535af13949c84e327113849c0)
(.node 32
(.leaf 32 0x3025309cd606b025808ac0a3051728b1454a285132891444a2050f2871434a1850b2850c64a108da576ad996ca5032811404a00)
(.leaf 32 0xb1229f2dbca7849b5b72db46223065b62c38a6827a0250d016d652f5b515756d20b55b42d9ca500e919e9494a48523582947c400)))
(.node 64
(.node 32
(.leaf 32 0x29b2af0c0961e2305bb15d96ea5575ba2dcd6e451e2a91544aa054f2a71534a7254b0321524a905472a313d0a8856d4eaadc56e0)
(.leaf 32 0xb7e5beadf16f657b2bd15e4af05774768fe0a124552b92de94c2b212b71588a8ab792b515a4a8049c2cd95956f0b272b02ddcacc))
(.node 32
(.leaf 32 0x2b22cc9675716b8a05295b17128920b18c5451e4c75c42e1cb20b862c72e15708b832c51624b10b825c093e8b16b8028e2dfc5d4)
(.leaf 32 0x5bf1f6ae3966a5bb2dd0cad6680335c696d4b685b32d916c57185382d716b4b585ab2d516a4b505a75889694b485a325512a49e2))))
(.node 96
(.node 32
(.leaf 32 0x5df0a61774bb8a831b4ae48c0ab912ebae414fcac02e904394f83aa2e71734b985cb2e51724b905c72e31714b885c32e1195d71e)
(.node 32
(.leaf 32 0xa9301a17f4bf85fb2fd17e4bf05f72fb17d4be85f32f917c4be05ef2f717b4bd85eb54527d8d0eb945c99794bc85e32f11784bc0)
(.leaf 32 0xb9a5cc877573061b30d1864c30617200ae5cc286135cb1844c2060f5ca98347104003051824c10a973020e5005e62a1c4aa55528)))
(.node 64
(.node 32
(.leaf 32 0x63f5d198f4c7863b5d12e84c020a03e5ae80c6863331918c4c6062f31718b573eb9e21bae75738aab3131894c486233162e6cc40)
(.leaf 32 0x65f32f1974cb865b32d1964cb0ba65619954ca8ac236b0e1d57eba53271934c9864b3251e1d7486f93231914c886433211904c80))
(.node 32
(.leaf 32 0x67f33f19f4cf867b33d19e4cf067733b19d4ce867333919c4ce066f33719b4cd866b33519a4cd06673331994cc86633311984cc0)
(.leaf 11 0x3452ea174e5d33431a14d086833411a04d00)))))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def st4 : Store := (.node 832
(.node 416
(.node 192
(.node 96
(.node 32
(.leaf 32 0x1f096899048601b00d006401601700b0054028013007007402000f008803401800a00e002401000700300140080030011628002)
(.node 32
(.leaf 32 0x3f01f411408808034881011e403701b42b42b65b723726e806002f28c96680587e50155f911e20a3477a3981060230a780840a0)
(.leaf 32 0x5f0eb01753803130ec01640b00574df9b24d347ea1e18144c369be34c01340989bd4de012660a04702340e80520434dd80e40e0)))
(.node 32
(.leaf 32 0x8fe3fb933938607b03d270811409c12301d40e909b03986d13828a703701bd1f406b03501a40d00671ec0d64afa06321381840c0)
(.node 32
(.leaf 32 0xe522e9fe8602077044a7140000ea04b016c12855237c027c13c09114d023408208b83f81f811008718b821410890004d0b6d388)
(.leaf 32 0x1ab05f02f42aa0bb05d02cc1700b706c14ad38e6ab24402c643a0af857024c1a61242520a8c1500a73fe24141489c60490284140))))
(.node 96
(.node 32
(.leaf 32 0x67732787f4d7e0db404a7301729cb06b27281a81530b685441a084a06704088e86b8065097c1909c906307a90f40c34e41acc180)
(.node 32
(.leaf 32 0x18c35a03f41f897625883e43c26c407b1b407cc84804ba420cfe9cd07683c81d80eb0b8149cd800c20731c101b81000720864f62)
(.leaf 32 0x11f08f04753ac5424eaa7506ac30c01991909789d340ca748ce610f0d08778218055060a74422e1074e8041539e9ce0140406214)))
(.node 64
(.node 32
(.leaf 32 0x8214ed0a7c27813b388a76427014512a04d625612a0991d6426012f0a38f713b091836984d01e8148093a75c3c812309104841ea)
(.leaf 32 0x5ca17da78422c92349c05642b00e10ab278028c13d0fe05782a08234efa7782989dd0a5047025013348f83493b8143119a3853b6))
(.node 32
(.leaf 32 0x6ed05e05ec0400e23ce05e53d09e70c8a7993ca9e40b6086101c16a0cc038c32e20249305a53c61670b305953c49240b107302c0)
(.leaf 32 0x6fa1dfa0ec16c9424f586648a21830d19bc43281938789c953d46cc4948635220842216884431012001c21303089314f48604300)))))
(.node 192
(.node 96
(.node 32
(.leaf 32 0x1bf234a7c10867064f786e437081b0e0876c4cc1da0d983152801af0d70d1c35883f34e86a493a1a74f727b48406fd23817453d8)
(.node 32
(.leaf 32 0x19c0f007750da4790da87643809f7111078d3ec9f54fa27cc12a05c0ef8eb074e1ce20427c83901820e307153e26aa0e146f0376)
(.leaf 32 0x1710ff07fd3fe1fb23aa7f8aa09fd0f9a180e3471b01aa7f03e07170f727ed3f49f942727e00621e7a150b343a06e809d177d288)))
(.node 32
(.leaf 32 0x8624308ad140423a10d8ded402a0010b0db4e527281091c9929420f107083441820b105082441020710308144082031eb8806400)
(.node 32
(.leaf 32 0x5891258924478300161051129c31811b0ced29825011954c52ca7712ff08b4458312115089d40829411308944482230faa80c4ac)
(.leaf 32 0x33443609750d4a0c46501584b0257017282c16425312909454144d212628254104a211f281c49004a171a8189e82452b5086940a))))
(.node 96
(.node 32
(.leaf 32 0x27f13f09f44f827b13d09e44f02af16a96c542433d04089c5422a10137283c4d850117c04604c6a0e04328344ca2691338984658)
(.node 32
(.leaf 32 0x7d14f0a7453802415f0a64e5c2971882854524a141670a4542628f1470a3451828b1450a245102871430a145082831410a04500)
(.leaf 32 0x2fa17f286057896314a8ae45702b715b0d5c56a05316409c92bc2bb50b8ab4558a161552568e5e2ba1530a951b42a02be0a84646)))
(.node 64
(.node 32
(.leaf 32 0x32031605705b822b44494c91102d716b02645a888343882385f22c316d0b40598a191651cd92be53a1631cd4e720b011a8b005a4)
(.leaf 32 0x2ff51090a144003250f89891682f72ca8bd543c2f317928754382ef4b52394c1c25a1750ba48c4a1b17222305624e650d22285fa))
(.node 32
(.leaf 32 0xa2518f28912ae31b18d14244827f910fa5d54465ae1a894e01b430f3a38c3467430b44b079447274429b9fad4442c12cba244494)
(.leaf 32 0x33f2b822a52fe4994530ccc670a2e19b0cd545aa2c2ab0cc514232f5158b984d0a2a3bf13e9452327514289c64823d4c1a27144c))))))
(.node 416
(.node 192
(.node 96
(.node 32
(.leaf 32 0xa371af1d2d340a3651a8c754682a70530d55162a3351922bc6a034f2baa8c469834b518161443c89f1a30d148063545178d107c6)
(.node 32
(.leaf 32 0xa3e1bf0df4262a3d07c0e046fe3771f2a8f06e875a1b91d5cc62a3b51d28e460e7541b50da07403671b30d94820a383959d3ce9c)
(.leaf 32 0xa431cf0e7548439b1cd0e647303971cb0e547283931c90e4472038f1c70e3475a64a5209000c183871c3290147e5e31ef06906f2)))
(.node 32
(.leaf 32 0x7d81df03787424211dd0ee47703b71178ed47784233b80ac803c3af1d70ef548e3ab1d50ea548c3bb1d30e9548a6f3316a9100a4)
(.node 32
(.leaf 32 0x3783d38f746d67811ed0f64fe46535250f7c7a8a491e911f47a06811b70fd07983cb5240f247903c53bb0ec07843db0b09ae932a)
(.leaf 32 0x7931ff293cf223fb1fd0ca949c3ee1fb2934ec03f31f90fc429a78a526187c7383eb3c40fa47d03c73c30e00f0a2ab3c20f85496))))
(.node 96
(.node 32
(.leaf 32 0x41f20e9e90f44a5752b0f9083041752a9054828a5420918ace9a40f207294c81836020510254a441c5288ed8808a503ca98a06b8)
(.node 32
(.leaf 32 0x43f21f10f487843b246a97887062a21b10d486843306610c08a442f3541eb14ba7ab3e229711207a93d4296d4b4a5952c0ed058a)
(.leaf 32 0x454238a3788b845b22d26c14c6a62530a6114c045302a297c8a044f227113489844b225112489044722311148884432211104880)))
(.node 64
(.node 32
(.leaf 32 0x47f5349dad1cea6822f9f4c8ee7d25338b10f9c47323911e88d89b253318d94caa6423510c86422e823323882067c60a091851be)
(.leaf 32 0x4a024f2ead69c53b24d170893049724b1254928baa5d492449204af1841f7d4da48b53623a94d6487243121490848324112054d4))
(.node 32
(.leaf 32 0x4bf198127d5d84bb25d12e4970ae725b12d575e4b42592eb95c48545abaeb4a244e825512a4950b5325312944884a35a91285758)
(.leaf 32 0x4de04c13882844da27093649b052d26b2bd49a84d32cf934499e0ac2cb1510998bb25d892c17604c7114ad6c9884c32611304980)))))
(.node 224
(.node 96
(.node 32
(.leaf 32 0xab27f2decad2b6227b13e49d2bb81a01610a8a4f35db93c49e04ef27713b49d8bb65afaed57684e74b609089f8bb327213749ca)
(.node 32
(.leaf 32 0x51f28f1498a38bbb2758ac0a2abba57f8d04a285a35dc9444a2050f2871434a1850b28515d099a5732831414a0850328116c89fe)
(.leaf 32 0x53f29f16996200aa5e11530b5e7fd5b614d50785335e0a56ca60bc058615756d2bbf5df2d9ca50bbd13981c57785232911484a40)))
(.node 64
(.node 32
(.leaf 32 0x29b5e50c0961e2c75bb23b56eabc918b15557905532bc8194cf8bc71108c7d78cb1558a152578a2595e215b04800b52c0af0c48e)
(.leaf 32 0xbcd5bea3e09fa5512bd89d4af057a2462324872353255a5f48acb21590150cb3256b27baf305b249c2b02f2cac8b272b69584ac4))
(.node 32
(.leaf 32 0x3b15eb1674b3856605296797aa8920b18c54b285930ad2d857a8b865e99634b18b835e92f457a00792c308c4b16bcf2c12f38b00)
(.leaf 32 0x5c31b0ab7d7bab3940aaf70b70bdb5c696d4b685b332daf69718bd95992f60b584ac5ebacb8b505a743706dcb48b292d11684b40))))
(.node 96
(.node 32
(.leaf 32 0x6462ef2f88b88be11b4ae48bb05d72eb1754ba85d31f529f4ba05cf2e717354f05cb2f097257c05c82e32f7d4e8a8f32f2f78b80)
(.node 32
(.leaf 32 0x5ea01a17e97caa910e517e4c7617c37e2f90be85f32f917c4be05ef2f717b4bd85eb5f198a4bd05e72f31794bc864b2f00de82be)
(.leaf 32 0x5be30f18757dc6321d9afb57d83633ca2fad7d4a9f54f1844c20be95ca98357d0389092af9cc106073031814c08be63059804f54)))
(.node 64
(.node 32
(.leaf 32 0x63f3ae17d8c78ab248898e4c706373e5aabcc346341c58f54c606335f910097e2bf0301906d342aab3128d90c5caa85cfae6d7de)
(.leaf 32 0x65f34507a57f25bb32d1964192a735fc2fdcf94bf65fa9944ca0ba53271934c98a855fa19257489b455d991551cbf355c1904c80))
(.node 32
(.leaf 32 0x1f433f19f57fa67b33d2ff168018a33b19d567abfb42399c4ce066f33719b4cd8bfa218acf0cd06673331994cc86633311984cc0)
(.leaf 11 0x6009a24d10687426b0017fe68334105dd7fc)))))))
end K4Quick
end

section
namespace K4Atlas
open K4Linear K4Guard

private def unpack (width : Nat) : Nat → Nat → List Nat
  | 0,_ => []
  | n+1, v => (v%2^width) :: unpack width n (v/2^width)

private def chunks (width : Nat) (packed : List (Nat × Nat)) : List Nat :=
  packed.flatMap fun (n,w) => unpack width n w

private def signed (width value : Nat) : Int :=
  let n := value % 2^width
  if 2^(width-1) ≤ n then (n:Int) - 2^width else (n:Int)

private def atom (word : Nat) : A :=
  let w : V := ⟨signed 4 word,signed 4 (word/16),signed 4 (word/256),
    signed 4 (word/4096),signed 4 (word/65536)⟩
  if 2^26 ≤ word then .par w else .le w (signed 6 (word/2^20))

private def atomDataStore : K4Quick.Store :=
(.node 832
(.node 416
(.node 192
(.node 96
(.node 32
(.leaf 32 0x8002202007c041f780803ef10000002000fc04001f0788001f10000001e20fc03c400000803f00100021e20007c0401ff80803f0f100001e20003c04000000083f0001001e2000ffc4001f07888000f1107e1e2210004441f807808000f017e1e002003c005ff800080f0001)
(.node 32
(.leaf 32 0x7e1e0210040045e8ff883ff1f1003c2202fc7fc41ff88883eff200061e203004444417808081ff0127de2400f7c4081ef8108030ff01061e1e20ffc4080ff900c00000103e1e430040405ef8f883dff110003c00207fc44418879001ff002021e022ffc7c81f87f9081f0011)
(.leaf 32 0x7e1c42000438041878f0bde10f17de1e020fc07c41878f8820f1e1061ffe2fb83c09ef8708bff0ff205e3e04fffc3ca00080080f00110620042fc78440080f00bf0f0e101e0042ff8400600880801e0f0206020210044441f0ff883ef1f10000024003840440788883ef1110)))
(.node 32
(.leaf 32 0x7bfe20203c7c05f7f80080e20017c02000083c0081108003fff10101ffe0207f8004080080401100105ffe020fffc04178700bdf111079fc200f83c841eff0803cff20002020200407841f87890000ff020203e200078800108780bdfef0106040200c478400077f88302f20)
(.node 32
(.leaf 32 0x3ffe220bc3c4808f080bffff0103ffe020bc7c0410ff8081f000101e3c030000401ff8780bf0ff0101e02020bc7c4417ff8883f0f1207ffe220fc448008000801f11108022202fbfc4040f8f8080012008002000ffc3804080080bc0f10001fe0040fc7c0408f8803fe1101)
(.leaf 32 0x7fe1e401007c40107108011f0f10601c42f83fc81ef8ff8be00e018000222ffc7fc410f800bdf10e179e3fe214b840200800081f1100802220008040000f808083ff00107e1e020fc40040f9000010f200061e4020c40401fff900820ef01023c0020fc7c441017083f0e0f2))))
(.node 96
(.node 32
(.leaf 32 0x7e05e2effc041f0fff8bff10e1800022003c3c081907f8bef1ff177e01c20c3c801ef87013e00f1005fe00207fc7c40f8810010f2f1043fe041400005fff8880410f107be1fe4043c0802f0081000f1f17de4200fc38441efff88bf1ef018002022f380441e7f8f8bd0f0f1)
(.node 32
(.leaf 32 0x5fc202ff80441f87f900501f200fe24021443808087010bff00f10de41e2f83c041f780f0bfff0f103e024007c78040f90803f10e10065e1e20fc7804178f0081010007a1c200ffc780408ff008310e117dc02201c3c40807ff8880f10e17ffe3e207c4385f7800807f1021)
(.leaf 32 0xa03c04ec03805e0700082e0102065e00208bc00418f0008110100023c200ffc4800190080031e10101dfe020cbc801ff10800110fe10003c200878045e7f888810f1207de1c22f7fc7c4170888001e1007c03c20efc3846000808071f0210e40200fbfc4420080083eff1f1)))
(.node 64
(.node 32
(.leaf 32 0x79e3e400c4038807f800810e0e17801c20f7c3f843f88013d00f1007fe3e204b8402008808beff01103e21e20004081ff80708100011781e0200fc43c408f8083fe10117bfe02203c43c5fff80880ff0f105fe1e20ffc3c417807082f0f01081fe241c3c4481817083ff01e1)
(.leaf 32 0x7e01e2ffc40801f888880f120001fe024087800820789004000017fe002008383c410f87885ff01103fe002ff83c44078810010ef117de3e400bc08441708013d0e0100e401e40807c4027008101ff0f105e21e213fc04417f8f881e1002041c2040380005e78f08042e010))
(.node 32
(.leaf 32 0x79fe1e2007c3c41f887082f001105e21c204bfc40087888baf0e1077e1c40f7fc081c7f080bbe00117de4020fff804408fff8bef1e017bfc202fc43bc407f8f8befe0117fc2020f3f8405f07f8801f0111741fc20ec3f88010008007f110177fe0020c078400f88084000010)
(.leaf 32 0x65e040ff88040078f8880f1ff17bde022fb87c041878f90010ef17bfc0220078040178708800e12080220000bc8401e7f810072011001e1c2217c4385e07f9001fe10109c040207c0bc5d7fff8bd0e11001e03c2fffc8000f8108400110079fc0221bc4045c07f103d0f010)))))
(.node 192
(.node 96
(.node 32
(.leaf 32 0x7801e200443c41ff0088bdf0f1101e03e20380805f000800200f020440200ffc3c440787f881f0e0105e1fe20fc3fc5f7ff8882e10f10e1e044f03f881ff08800101fe17de1e40fb843c4107908851e0020e01e04e7bc4402887810110010023c0200c8004018f00880ef0f1)
(.node 32
(.leaf 32 0x3e3fe2effc445f07878841ff027fe1fe207c3fc410077882f01f10421fe204438040f90083eef02079de0220fc8441ff809000f0f017fc21e20bc7fc417880880f101007e3fe2fb800400781008601f200fe2022e43bc802879103df00e10be3e230040445f7878881f01f1)
(.leaf 32 0x3ffe20407bc5f8fff8bde0f110a020041bc08803780090320f010441e020fc07841887008110e1005e03c20fc04040707f88100f200641e40f403841ff01083ee11007fc03e2f3ffc44390788bef0210802022007c04400f810001f0f0101e4020fbc3f85f78078baff111)))
(.node 32
(.leaf 32 0x1e5e0218444000788800610e010020000fc40001ef8008021fff17be01c408003841700793ff0ef10a3fe22003cbc5cffff8b9ff0208002222f83fc440878f8bf0e1117a1fe22f83fc0400710082021007e1fe22003ffc4087f00820fff1041e1c2f784042008080000ff01)
(.node 32
(.leaf 32 0x420004fc44001ef90000301002782200004400001f080102ef0017820000f0040001880003f110017dc00030040001ef080000ef002083e2400ffc048000000bf00001063e2000803c0417ff8103f200203ffe04f403804100700bd00100000420008438040f008085ff102)
(.leaf 32 0x7c02040b83c05e000803f1010107e0404f7804000707810001e017a0200013fc4083f8881032e100001e400ec38004080780bce000100240000fc000c0f780082f00030022000f844001e79000010100103c200203f8005e7880001f10017be2000ff80005f0800002f0002))))
(.node 96
(.node 32
(.leaf 32 0x7a1e400f00440018708103010007e02202f838004187901000ef027dfe200007fc05ef808087f020279fc400007c40010788082f21010bc00061c3c00830ff81050f00300204000783c040080803e1010079e040003c3805e780803df01007e20200f7c08001800813c10100)
(.node 32
(.leaf 32 0x7ffe002103c405e87f80850100005fe0040bc4480180f88051ff100e03e400bc3c09d7888000fff02023de02ffffc08100f808510002721dc021800404187801810ef01041e0060004401f008803c0f200021e0020438404007f00810f1017a1e200fc380041008013f01100)
(.leaf 32 0x843e2007c448028ff90000f10179fe200efc4400387881820ff027c1de40100b841f788803ff110007e3e041048001f8f88001ff1027bfe20007c44042817808402e0171c20001003c04311008031ff1079e2200043f809f87080beef20001e400007f8008087f813ff2000)))
(.node 64
(.node 32
(.leaf 32 0x3e0440f3bc0400f89003e0e100043e200f7ffc08070800be1e100761c2001c0400808ff80c000101063fe4003fc4002788903ff020007e2200fbffc08078100030ff0307e40020c0400439009005120007fde0040c3fc0818800804f022005e2200084000017f88001ff100)
(.leaf 32 0xa0042003c448030f9000720e107de20401887c41f781003fe0f01020240013fc00c18009003f2020001c420f83c08000f01000e01010603e400c7c801d707903bee0107fc0200fc3bc080078903ef1e10003fe40f47c4001888803e1f1007ffc0020b8000c278900051f200))
(.node 32
(.leaf 32 0xe20400f03840020878083f20007a1c002f43f8802f8900bd100007de1c0207cbc0417f80186120207be1e02107c40017108001f0f02061c4021440840281088021e1007c01c20104048017810005e10020a3e42008b8401ff078103f220007fe200f3ff805f7ff80bd11000)
(.leaf 32 0x202200ebf8401dff100071100008200000c784002f80800001f0103de2021c03c1020080001e010209e02000fcbc0418070181e0e0104024001c40005e0f8803d1010075c22000bc484017080007120000a1c0060780805cf00803e0fe017de4000fbbc0041f878180f0220))))))
(.node 416
(.node 192
(.node 96
(.node 32
(.leaf 32 0xc201c2180884030f7883afe0207dc1e020443808188780bceff017be22000840400080781071010073de40017c880028f8803d01100041c2000384801ef78008701102001c200ebc08000f080005111007bc2200fc3c801f07780bce01000c20200e3f8801f700803ce1000)
(.node 32
(.leaf 32 0x79e0040080004000007880f00e179e002003c03c5f880083df00200600024f0400401f00093e0001005c01e2f000041f8800881f002007e0044f780040070079041f210063e02008003c417f87901ff0f27a001c2f40004000100802100e103c002217fc0480790788611010)
(.leaf 32 0x23c1e208043c5c8707082e00120c0002204383c40008083e01010781e0400438044007870800f0f17e02020f43c081e00808030e0127e020220c3c0880070793eff0107be00221fc0089e7f010011f0e1041e0220404384179008861f0f2002004007803c40080083e10010)))
(.node 32
(.leaf 32 0x7bc4020003c045e7f8083bf10107de20201c3c04c1078793a0ef107c1c2400c7c481d877903cf101004201e20fc43c81890003f1f010021e1e40004385eff80801f10110a041e21008384200078b9f1e107fe2020f43bc81c87f0839e11107ffe0400bc03c9d7880800ff0f2)
(.node 32
(.leaf 32 0x7de0040ff803c4080810021f0107bfe1e4040b840300810011e20077c202003c4841ff8010000f0f201c0022f03f841f70888000f0207be1c40ff800400ff80801000f18000022f47fc80000f883e0e2107a3e0200c44041f0f80803f10107dfe1e40bc40402788103eff210)
(.leaf 32 0x63c0200800481d709003c1fe100e02240f83c4801f89083fe12000be002000043c40f780880ff01004040201c003d1e8789004e10020be23e213c00401f907884e001206001c60780385e070080201020783e020fbfc3c5e88008061f01075c20001c43c403801083e10e20))))
(.node 96
(.node 32
(.leaf 32 0x2001e4147c08030f810071001073de04017c808028f8083d010107c1fc401c40881f879100302110045fe20083804007081003100e10e020240038041d780103e0e0100a22020fc3c081f07078bce00100c20020e3f808010f8900302f1075c020003c03c9d7f0083bfe020)
(.node 32
(.leaf 32 0x601c240c00401f800888300f220001de4104bc40178900830122009e20421808040000088390e1100e05c200c43c401787f901f0ff2000042017c3c4807817887f01020c2022003c0441e79010071f2000823c200c40441f7007881100e206201e2f3bc3c5ef88080210010)
(.leaf 32 0x77e0220fbc04400f87890700f130401fe4fc03840288f900720f100a20440e3f8401d779003af011002003c203c3fc808877882001f17201dc20c03c0c0807788200f037c00220f003c81f007f88100e110001fc20403c440007f8bf00e010400204fc00441e807903c00110)))
(.node 64
(.node 32
(.leaf 32 0xa04200f3c8441e708883dfff2079c1fe2f3c0441f787f88510f200c21e40e783c802f81100510f107a00220e43b841ef808805200107bfe240f3c4080308810072001071c0220040048010878804f0f037fe3c20ec3bc4018889005201000a24020f7c7840000788bcf0f10)
(.leaf 32 0xde40021c0400430f0013aee0010be200208380042880000a000011800002380000480000092000010a5e2021c7c008307f008601e010de02021f8400828978838ef1000602400e7c0481cf8790072e1007a1e220083ffc8087ff902010e10a1fe241804440300870bae2010))
(.node 32
(.leaf 32 0xa1e2020f838043f9000841e1010602202080b805d007808100e0306202020c03c0810008085f02010de04021c004043087013ae0e010be020218884003778808520e010a40002e83c004087001820000106220020c3c00810080082f1001041e002044400008780105f2001)
(.leaf 32 0x7e00020bc0005f8800082e00017820002f440005e0000083000017fffc021c3840830f881010e0010002002044800008000085ff00109fe002f7fc0042780013f0e1000bc1e041484001e7070083eff01061e0020fffc08108f00820ff010a1e402183c804300f013a0ee01)))))
(.node 224
(.node 96
(.node 32
(.leaf 32 0x9e1e021408405fff00102100010e220040384000287000bef000277c0002fb8400028880080f10010c020021cb8004001000be01001061c002fc04005e00800bd010010a4220017fc009ef800107200010c1e004fbf80040f0000811000100400020040005f0800083e0001)
(.node 32
(.leaf 32 0x81fe02103c009f7f10007022017fe44000c8440017f88102e01007fe1c041c404080700800500e010a202021c8380418008080002017c002020c03804180780bf001017800202f40040427890085f00027bde4001c3c4043810803e0e2010201c02000040408810005f0f01)
(.leaf 32 0x7e1dc02f8000042f9080862020109e2002f7bc0081f100080e2100085c2000ffc405f077008310f02001c002fb84005df080007020010e20004107c409f7ff0085ff201063e0021fc400dcf70800500102043fc02f7f88001f870086102010e002041c3fc08287f80810ff01)))
(.node 64
(.node 32
(.leaf 32 0x7fe0041880409efff0085ff10103de004e7b8005df788003112010a402020bcbc04180f80832f1000a1e004ffc04040887808520f010841c020f8040430810001e200109e1e04fffbc04000700842000105c1e041fc040dff880083f0002023e00214bc00421700083e1001)
(.leaf 32 0xbfc0041c44801e7f78080fe0020021e02fc43c05f780808000f027c21e02ebbc401f7090003f120177de4000c80004379780b9fe1000dffe04e78380400f800bef10010e1e008f78000418800082e100179dc002f47c004210781000f00207fe402fc7c0043809013e1f001))
(.node 32
(.leaf 32 0x424000f3c4005e800008401201783e00203fc805ef8800bbfe00177ffc02f3fc0041ff801bb0ee01081e002047800819700087f00020dfe00617c000df8080103020010e22002fbc00041880013f100020042000f83c005ff080006110010a3e4021408804397800810ef02)
(.leaf 32 0xde002207c83c4217880831220008204001880401cf088006011017be2400ebfc401d8078084001007c004020840801e78080bdff2017dc4200f3c3c05df870087002010641c0207c3808378781bf00102060040213c84040100803e00f010c20202ec3c004187001be02001))))
(.node 96
(.node 32
(.leaf 32 0x7be01e2fc380402f00793ce00e107de1e20ffc3c8108870820f0f10a1e042183c0843008713a0e0e10a1e0220f8038420f008830101104041c2e8003c4080071831001106001e40bc03c410000885f00210de00421c000443080713ae00e10be00221840000297808860f0e1)
(.node 32
(.leaf 32 0x6420200bfc0481700083ff00e20e200240380040280070851001107e0022088004039007083000110000042f80004418007083000f17e00022f000045e80008be000e104001e41484041ef7810070f0110e04020f8380840800708000011022004017c03c40f807884f00f1)
(.leaf 32 0x5e41e20c043c5f87878832f0107fe002204403c429007884200e107c0022f3f8040097008061002009e01e4fff83c4000070bf000f10fe0026e7b8040280009021f0e17bfc0400fc038430801087000120e1e1e4143c3c4087878840f0f105e2042fbf8080381010bff2020)))
(.node 64
(.node 32
(.leaf 32 0x60004213c80440100083e000f10c20022147c0843878090502021021c1e41c44081e7f07880100f17e201e2fbc004407801000000f27c201e2ff803c80f80793aef0107dc20400fc4085df781039fe0100dfe1e4004038408807081e00f273c01c2efbc0401888108520011)
(.leaf 32 0xa01e221c400002907888710f0206204001803f843000f087e0102085e0220c48080208010062001073c20201cb8040187808860101175fe020ec003c42000083e000210420040f3c00441808103dff0217dc4020f3c03c438001083200e103e01c41bc03cc1800083f00012))
(.node 32
(.leaf 32 0x21c201c03c482801108720f0100003c20403bc9df0788031012105e05e20c007c5f807f8b9e0e100421fc20fc08043807f90500ff10201fe21003fc5e807f88400f0207c1fe20fc3fc81080f083001110401fe20803c441807f881001100a01e421803c843000f13a00ee1)
(.leaf 11 0x20400002817888701f020c1e0221083c4418811039e01100601e221800445e787100510f21)))))))
private def atomData : List (Nat × Nat) := atomDataStore.chunks
private theorem atomDataStore_ok : atomDataStore.valid=true := by decide +kernel


private def nodeData : List (Nat × Nat) := K4Quick.snodeData.chunks

private def rootData : List (Nat × Nat) := [
(32,0x97c243085820507cc1d9064418505a417a05a4167050813704b011f044010403e00ce02e409f01b0061015404d010c03700c802b0080011),
(32,0x1d446fe1b506aa199061418185f31658571155852b140c4da128845611284330fd83e40f5c3c20ec039a0d783400cb03110be42d80a58277),
(32,0x3144c1e2f80bc92ebcb7a2d64b442c60afc2b88ac32a58a7c2964a3128489fb277c9c62680987255093b243c8fa23708b721487fc1e84783),
(25,0x119645d9136441d0d141b904d4034fae3e00f4b3c48ee73b28ea339f0e4e38c4e0536acd5634e8cfd3298c7e)]

def atoms : List A := (chunks 27 atomData).map atom
private def nodes : Array Nat := (chunks 39 nodeData).toArray
private def roots : Array Nat := (chunks 14 rootData).toArray
private def base : Nat → Nat
  | 2 => 0 | 3 => 10 | 4 => 30 | 5 => 65 | 6 => 121 | _ => 205

def root (b j : Nat) : Nat := roots[base b + j]?.getD 0

private def edge (i : Nat) : Nat := nodes[i-2]?.getD 0
private def test (w : Nat) := w / 2^28
private def yes (w : Nat) := w / 2^14 % 2^14
private def no (w : Nat) := w % 2^14

def treeAt : Nat → Nat → Tree
  | 0,i => .leaf (i%2)
  | fuel+1,i =>
    if i<2 then .leaf i else
      let w := edge i
      .node (test w) (treeAt fuel (yes w)) (treeAt fuel (no w))

def walk (g : Nat → Bool) : Nat → Nat → Nat
  | 0,i => i%2
  | fuel+1,i =>
    if i<2 then i else
      let w := edge i
      if g (test w) then walk g fuel (yes w) else walk g fuel (no w)

theorem walk_eq (g : Nat → Bool) (fuel i : Nat) :
    walk g fuel i = (treeAt fuel i).eval g := by
  induction fuel generalizing i with
  | zero => rfl
  | succ fuel ih =>
    simp only [walk,treeAt]
    split
    · rfl
    · simp only [Tree.eval]
      split <;> apply ih

def depth : Nat := 18

def tree (b j : Nat) : Tree := treeAt depth (root b j)

def classify (b j : Nat) (x : V) : Bool :=
  decide (walk (flags atoms x) depth (root b j) = 1)

theorem classify_iff (b j : Nat) (x : V) :
    classify b j x = true ↔ (tree b j).eval (flags atoms x) = 1 := by
  simp only [classify,decide_eq_true_eq,walk_eq,tree]

end K4Atlas

namespace K4Atlas
open K4Linear K4Guard

private theorem unpack_same (w n v : Nat) : K4Packed.unpack w n v=unpack w n v := by
  induction n generalizing v <;> simp [K4Packed.unpack,unpack, *]

private theorem packed_same (w : Nat) (cs : List (Nat × Nat)) (i : Nat) :
    K4Packed.read w cs i=(chunks w cs)[i]? := by
  rw [K4Packed.read_eq]
  simp only [chunks,unpack_same]

def fastAtom (i : Nat) : A := ((atomDataStore.pick 27 i).map atom).getD (.le .zero (-1))
def fastRoot (b j : Nat) : Nat := (K4Packed.read 14 rootData (base b+j)).getD 0
theorem edgeStore_ok : K4Quick.snodeData.valid=true := by decide +kernel
def fastEdge (i : Nat) : Nat := (K4Quick.snodeData.pick 39 (i-2)).getD 0

theorem fastAtom_ok (i : Nat) : fastAtom i=(atoms[i]?).getD (.le .zero (-1)) := by
  rw [fastAtom,K4Quick.Store.pick_ok 27 _ atomDataStore_ok]
  change ((K4Packed.read 27 atomData i).map atom).getD _=_
  simp [packed_same,atoms]
theorem fastRoot_ok (b j : Nat) : fastRoot b j=root b j := by
  simp [fastRoot,packed_same,root,roots]
private theorem fastEdge_ok (i : Nat) : fastEdge i=edge i := by
  rw [fastEdge,K4Quick.Store.pick_ok 39 _ edgeStore_ok]
  change (K4Packed.read 39 nodeData (i-2)).getD 0=_
  simp [packed_same,edge,nodes]

def fastTree : Nat → Nat → Tree
  | 0,i => .leaf (i%2)
  | fuel+1,i => if i<2 then .leaf i else
    let w := fastEdge i
    .node (test w) (fastTree fuel (yes w)) (fastTree fuel (no w))

theorem fastTree_ok (fuel i : Nat) : fastTree fuel i=treeAt fuel i := by
  induction fuel generalizing i with
  | zero => rfl
  | succ fuel ih => simp [fastTree,treeAt,fastEdge_ok,ih]

end K4Atlas
namespace K4Atlas
open K4Linear K4Guard OMA.R_oeis_a347637_R1

private def field (width : Nat) (data : List (Nat × Nat)) : Nat → Option Nat :=
  data.foldr (fun p next i => if i< p.1 then some ((p.2 >>> (width*i))%2^width) else next (i-p.1))
    (fun _ => none)

private theorem field_read (w : Nat) (cs : List (Nat × Nat)) (i : Nat) :
    field w cs i = K4Packed.read w cs i := by
  induction cs generalizing i with
  | nil => rfl
  | cons p cs ih =>
    obtain ⟨n,z⟩ := p
    by_cases hi : i< n
    · simp [field,K4Packed.read,hi,K4Quick.digit_shift]
    · simpa [field,K4Packed.read,hi] using ih (i-n)

private def fFlag (x : Fin 5 → Int) (i : Nat) : Bool :=
  let w := (field 27 atomData i).getD 0
  let t := ∑ v : Fin 5, signed 4 (w / 16^v.val) * x v
  if i<1675 then if 2^26≤ w then decide (t%2=0) else decide (t≤ signed 6 (w/2^20)) else false

private def advance (g : Nat → Bool) (i : Nat) :=
  let w := (field 39 nodeData (i-2)).getD 0
  if i<2 then i else if g (w / 2^28) then (w / 2^14)%2^14 else w%2^14

private def query (b j : Nat) (g : Nat → Bool) : Bool :=
  decide (((advance g)^[18]) ((field 14 rootData (base b+j)).getD 0) % 2 = 1)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem prescribed (b j : Nat) (x : Fin 5 → Int) :
    (Classical.choose affine_partition) b j x = query b j (fFlag x) := by
  exact (Classical.choose_spec affine_partition).1 b j x

private theorem atomCount : (chunks 27 atomData).length=1675 := by decide +kernel

private theorem fFlag_eq (x : Fin 5 → Int) (i : Nat) :
    fFlag x i = flags atoms ⟨x 0,x 1,x 2,x 3,x 4⟩ i := by
  by_cases h : i<1675
  · have hi : i < (chunks 27 atomData).length := by rwa [atomCount]
    have src := List.getElem?_eq_getElem hi
    simp only [fFlag, h, if_true, field_read, packed_same, flags, atoms,
      List.getElem?_map, src, Option.map_some, Option.getD_some]
    generalize (chunks 27 atomData)[i] = z
    by_cases hp : 67108864≤ z
    · simp [hp,atom,A.value,V.dot,Fin.sum_univ_succ,add_assoc]
    · simp [hp,atom,A.value,V.dot,Fin.sum_univ_succ,add_assoc]
  · have hi : (chunks 27 atomData).length ≤ i := by rw [atomCount]; omega
    simp [fFlag,h,flags,atoms,List.getElem?_eq_none hi,A.value,V.zero,V.dot]

private theorem advance_walk (g : Nat → Bool) (fuel i : Nat) :
    (((advance g)^[fuel]) i)%2 = walk g fuel i := by
  induction fuel generalizing i with
  | zero => rfl
  | succ f ih =>
    rw [Function.iterate_succ_apply]
    by_cases hi : i<2
    · have hf : advance g i=i := by simp [advance,hi]
      rw [hf, Function.iterate_fixed hf]
      simp [walk,hi,Nat.mod_eq_of_lt hi]
    · have hw : (field 39 nodeData (i-2)).getD 0=edge i := by
        simp [field_read,packed_same,edge,nodes]
      simp only [advance,hw,hi,if_false,walk]
      by_cases he : g (edge i / 268435456)=true <;> simp [test,yes,no,he,ih]

theorem prescribed_classification (b j : Nat) (x : Fin 5 → Int) :
    (Classical.choose affine_partition) b j x = classify b j ⟨x 0,x 1,x 2,x 3,x 4⟩ := by
  rw [prescribed]
  have hf : fFlag x=flags atoms ⟨x 0,x 1,x 2,x 3,x 4⟩ := funext (fFlag_eq x)
  have hr : (field 14 rootData (base b+j)).getD 0=root b j := by
    simp [field_read,packed_same,root,roots]
  simp only [query,advance_walk,hr,hf,classify,depth]
  rfl

end K4Atlas
end

section
open OMA.S_oeis_a347637

namespace OMA.A347637.Blocks

structure Counts where
  q0 : ℕ
  q1 : ℕ
  q2 : ℕ
  q3 : ℕ
  deriving DecidableEq

def Counts.position (q : Counts) : Position := ![q.q0,q.q1,q.q2,q.q3]

def placements (B : ℕ) : List Counts :=
  (List.range (B+1)).flatMap fun a =>
    (List.range (B-a+1)).flatMap fun b =>
      (List.range (B-a-b+1)).flatMap fun c =>
        (List.range (B-a-b-c+1)).map fun d => ⟨a,b,c,d⟩

def AllCases {α : Type} (Q : α → Prop) : List α → Prop
  | [] => True
  | q::qs => Q q ∧ AllCases Q qs

theorem AllCases.get {α : Type} {Q : α → Prop} {l : List α} {q : α}
    (h : AllCases Q l) (hq : q∈l) : Q q := by
  induction l with
  | nil => simp at hq
  | cons a l ih =>
    obtain rfl|hf := List.mem_cons.mp hq
    · exact h.1
    · exact ih h.2 hf

theorem counts_mem (B : ℕ) (b : Position) (h : (∑ i,b i)≤ B) :
    Counts.mk (b 0) (b 1) (b 2) (b 3) ∈ placements B := by
  simp only [placements,List.mem_flatMap,List.mem_range,List.mem_map]
  simp [Fin.sum_univ_succ] at h
  exact ⟨b 0,by omega,b 1,by omega,b 2,by omega,b 3,by omega,rfl⟩

def Layer (k T : ℕ) (P Done : Position → Position → Prop) (b : Position) : Prop :=
  (∀ r, ordered r → (∀ i,r i≤ k) → (∑ i,board k b r i)≤ T → Done b r →
      (nextWins k (board k b r)=false ↔ P b r)) ∧
  (∀ r, ordered r → (∀ i,r i≤ k) → (∑ i,board k b r i)≤ T → ¬Done b r →
    (∃ i, 0< b i ∧ r i=0) →
      ∃ i, 0< b i ∧ r i=0 ∧
        (P b r ↔ P (remove b i ∘ putLast i) (fill k r i ∘ putLast i))) ∧
  (∀ r, ordered r → (∀ i,r i≤ k) → (∑ i,board k b r i)≤ T → ¬Done b r →
    (∀ i, 0< b i → 0< r i) →
      (P b r ↔ ∀ i j, i≠j → 0< b i →
        ¬P (transfer b i j ∘ decPerm r i) (remove r i ∘ decPerm r i)))

/-- A finite conjunction of independent placement laws suffices. The nested
enumeration visits exactly the nonnegative block vectors with total at most B. -/
theorem of_placement_cases {k B T : ℕ} (P Done : Position → Position → Prop)
    (H : AllCases (fun q => Layer k T P Done q.position) (placements B)) :
    ∀ b r, ordered r → (∑ i,b i)≤ B → (∀ i,r i≤ k) → (∑ i,board k b r i)≤ T →
      (nextWins k (board k b r)=false ↔ P b r) := by
  have hall (b : Position) (h : (∑ i,b i)≤ B) : Layer k T P Done b := by
    have he : (Counts.mk (b 0) (b 1) (b 2) (b 3)).position=b := by
      funext i; fin_cases i <;> rfl
    simpa only [he] using H.get (counts_mem B b h)
  exact sorted_sound_with_base P Done
    (fun b r ho hb => (hall b hb).1 r ho)
    (fun b r ho hb => (hall b hb).2.1 r ho)
    (fun b r ho hb => (hall b hb).2.2 r ho)

end OMA.A347637.Blocks
end

section
open OMA.S_oeis_a347637
namespace OMA.A347637.Blocks.Oracle
def B2P0 (k a b c d : Int) : Prop :=
  (if (a = 0) then ((b = k) ∧ (c = k) ∧ (d = k)) else (let h : Int := ((a + b) - c); (if (c = d) then False else (if (h ≤ (-2)) then False else (if (h = (-1)) then False else (if (h = 0) then False else (if ((h % 2) = 0) then True else False)))))))
def B2P1 (k a b c d : Int) : Prop :=
  (if (a = 0) then ((b ≤ c) ∧ (b ≤ d)) else (let h : Int := ((a + b) - c); (if (b = c) then (if (c = d) then True else (if (h ≤ (-2)) then False else (if (h = (-1)) then False else (if (h = 0) then False else (if ((h % 2) = 0) then True else False))))) else (if (c = d) then True else (if (h ≤ (-2)) then True else (if (h = (-1)) then True else (if (h = 0) then True else (if ((h % 2) = 0) then True else False))))))))
def B2P2 (k a b c d : Int) : Prop :=
  (if (a = 0) then ((c ≤ b) ∧ (c ≤ d)) else (let h : Int := ((a + b) - c); (if (b = c) then (if (c = d) then True else (if (h ≤ (-2)) then False else (if (h = (-1)) then False else (if (h = 0) then False else (if ((h % 2) = 0) then True else False))))) else (if (c = d) then False else (if (h ≤ (-2)) then False else (if (h = (-1)) then False else (if (h = 0) then True else (if ((h % 2) = 0) then True else False))))))))
def B2P3 (k a b c d : Int) : Prop :=
  (if (a = 0) then ((d ≤ b) ∧ (d ≤ c)) else (let h : Int := ((a + b) - c); (if (b = c) then (if (c = d) then True else False) else False)))
def B2P4 (k a b c d : Int) : Prop :=
  (if (a = 0) then ((c < (b - 1)) ∧ (¬ (d = (b - 1)))) else (let h : Int := ((a + b) - c); (if (c = d) then False else (if (h ≤ (-2)) then False else (if (h = (-1)) then False else (if (h = 0) then False else (if ((h % 2) = 0) then True else False)))))))
def B2P5 (k a b c d : Int) : Prop :=
  (if (a = 0) then ((b = c) ∧ ((b = 0) ∨ (¬ (b = d)))) else (let h : Int := ((a + b) - c); (if (a = b) then (if (b = c) then (if (c = d) then True else (if (h ≤ (-2)) then False else (if (h = (-1)) then False else (if (h = 0) then False else (if ((h % 2) = 0) then True else False))))) else (if (c = d) then False else (if (h ≤ (-2)) then False else (if (h = (-1)) then False else (if (h = 0) then True else (if ((h % 2) = 0) then True else False)))))) else (if (b = c) then (if (c = d) then False else (if (h ≤ (-2)) then False else (if (h = (-1)) then False else (if (h = 0) then False else (if ((h % 2) = 0) then True else False))))) else (if (c = d) then False else (if (h ≤ (-2)) then False else (if (h = (-1)) then False else (if (h = 0) then True else (if ((h % 2) = 0) then True else False)))))))))
def B2P6 (k a b c d : Int) : Prop :=
  (if (a = 0) then ((b = d) ∧ ((b = 0) ∨ (¬ (b = c)))) else (let h : Int := ((a + b) - c); (if (a = b) then (if (b = c) then (if (c = d) then True else False) else False) else False)))
def B2P7 (k a b c d : Int) : Prop :=
  (if (a = 0) then ((b < (c - 1)) ∧ (¬ (d = (c - 1)))) else (let h : Int := ((a + b) - c); (if (b = c) then (if (c = d) then False else (if (h ≤ (-2)) then False else (if (h = (-1)) then False else (if (h = 0) then False else (if ((h % 2) = 0) then True else False))))) else (if (h ≤ (-2)) then True else (if (h = (-1)) then False else (if (h = 0) then True else (if ((h % 2) = 0) then True else False)))))))
def B2P8 (k a b c d : Int) : Prop :=
  (if (a = 0) then ((c = d) ∧ ((c = 0) ∨ (¬ (c = b)))) else (let h : Int := ((a + b) - c); (if (a = b) then (if (c = d) then True else False) else (if (b = c) then False else (if (c = d) then True else False)))))
def B2P9 (k a b c d : Int) : Prop :=
  (if (a = 0) then ((b < (d - 1)) ∧ (¬ (c = (d - 1)))) else (let h : Int := ((a + b) - c); (if (b = c) then (if (c = d) then False else (if ((c + 1) = d) then False else True)) else (if (c = d) then (if (h ≤ (-2)) then True else (if (h = (-1)) then False else (if (h = 0) then True else (if ((h % 2) = 0) then True else False)))) else (if ((c + 1) = d) then False else True)))))
def B3P0 (k a b c d : Int) : Prop :=
  K4Atlas.classify 3 0 ⟨k,a,b,c,d⟩ = true
def B3P1 (k a b c d : Int) : Prop :=
  K4Atlas.classify 3 1 ⟨k,a,b,c,d⟩ = true
def B3P2 (k a b c d : Int) : Prop :=
  K4Atlas.classify 3 2 ⟨k,a,b,c,d⟩ = true
def B3P3 (k a b c d : Int) : Prop :=
  K4Atlas.classify 3 3 ⟨k,a,b,c,d⟩ = true
def B3P4 (k a b c d : Int) : Prop :=
  K4Atlas.classify 3 4 ⟨k,a,b,c,d⟩ = true
def B3P5 (k a b c d : Int) : Prop :=
  K4Atlas.classify 3 5 ⟨k,a,b,c,d⟩ = true
def B3P6 (k a b c d : Int) : Prop :=
  K4Atlas.classify 3 6 ⟨k,a,b,c,d⟩ = true
def B3P7 (k a b c d : Int) : Prop :=
  K4Atlas.classify 3 7 ⟨k,a,b,c,d⟩ = true
def B3P8 (k a b c d : Int) : Prop :=
  K4Atlas.classify 3 8 ⟨k,a,b,c,d⟩ = true
def B3P9 (k a b c d : Int) : Prop :=
  K4Atlas.classify 3 9 ⟨k,a,b,c,d⟩ = true
def B3P10 (k a b c d : Int) : Prop :=
  K4Atlas.classify 3 10 ⟨k,a,b,c,d⟩ = true
def B3P11 (k a b c d : Int) : Prop :=
  K4Atlas.classify 3 11 ⟨k,a,b,c,d⟩ = true
def B3P12 (k a b c d : Int) : Prop :=
  K4Atlas.classify 3 12 ⟨k,a,b,c,d⟩ = true
def B3P13 (k a b c d : Int) : Prop :=
  K4Atlas.classify 3 13 ⟨k,a,b,c,d⟩ = true
def B3P14 (k a b c d : Int) : Prop :=
  K4Atlas.classify 3 14 ⟨k,a,b,c,d⟩ = true
def B3P15 (k a b c d : Int) : Prop :=
  K4Atlas.classify 3 15 ⟨k,a,b,c,d⟩ = true
def B3P16 (k a b c d : Int) : Prop :=
  K4Atlas.classify 3 16 ⟨k,a,b,c,d⟩ = true
def B3P17 (k a b c d : Int) : Prop :=
  K4Atlas.classify 3 17 ⟨k,a,b,c,d⟩ = true
def B3P18 (k a b c d : Int) : Prop :=
  K4Atlas.classify 3 18 ⟨k,a,b,c,d⟩ = true
def B3P19 (k a b c d : Int) : Prop :=
  K4Atlas.classify 3 19 ⟨k,a,b,c,d⟩ = true
def B4P0 (k a b c d : Int) : Prop :=
  K4Atlas.classify 4 0 ⟨k,a,b,c,d⟩=true
def B4P1 (k a b c d : Int) : Prop :=
  K4Atlas.classify 4 1 ⟨k,a,b,c,d⟩=true
def B4P2 (k a b c d : Int) : Prop :=
  K4Atlas.classify 4 2 ⟨k,a,b,c,d⟩=true
def B4P3 (k a b c d : Int) : Prop :=
  K4Atlas.classify 4 3 ⟨k,a,b,c,d⟩=true
def B4P4 (k a b c d : Int) : Prop :=
  K4Atlas.classify 4 4 ⟨k,a,b,c,d⟩=true
def B4P5 (k a b c d : Int) : Prop :=
  K4Atlas.classify 4 5 ⟨k,a,b,c,d⟩=true
def B4P6 (k a b c d : Int) : Prop :=
  K4Atlas.classify 4 6 ⟨k,a,b,c,d⟩=true
def B4P7 (k a b c d : Int) : Prop :=
  K4Atlas.classify 4 7 ⟨k,a,b,c,d⟩=true
def B4P8 (k a b c d : Int) : Prop :=
  K4Atlas.classify 4 8 ⟨k,a,b,c,d⟩=true
def B4P9 (k a b c d : Int) : Prop :=
  K4Atlas.classify 4 9 ⟨k,a,b,c,d⟩=true
def B4P10 (k a b c d : Int) : Prop :=
  K4Atlas.classify 4 10 ⟨k,a,b,c,d⟩=true
def B4P11 (k a b c d : Int) : Prop :=
  K4Atlas.classify 4 11 ⟨k,a,b,c,d⟩=true
def B4P12 (k a b c d : Int) : Prop :=
  K4Atlas.classify 4 12 ⟨k,a,b,c,d⟩=true
def B4P13 (k a b c d : Int) : Prop :=
  K4Atlas.classify 4 13 ⟨k,a,b,c,d⟩=true
def B4P14 (k a b c d : Int) : Prop :=
  K4Atlas.classify 4 14 ⟨k,a,b,c,d⟩=true
def B4P15 (k a b c d : Int) : Prop :=
  K4Atlas.classify 4 15 ⟨k,a,b,c,d⟩=true
def B4P16 (k a b c d : Int) : Prop :=
  K4Atlas.classify 4 16 ⟨k,a,b,c,d⟩=true
def B4P17 (k a b c d : Int) : Prop :=
  K4Atlas.classify 4 17 ⟨k,a,b,c,d⟩=true
def B4P18 (k a b c d : Int) : Prop :=
  K4Atlas.classify 4 18 ⟨k,a,b,c,d⟩=true
def B4P19 (k a b c d : Int) : Prop :=
  K4Atlas.classify 4 19 ⟨k,a,b,c,d⟩=true
def B4P20 (k a b c d : Int) : Prop :=
  K4Atlas.classify 4 20 ⟨k,a,b,c,d⟩=true
def B4P21 (k a b c d : Int) : Prop :=
  K4Atlas.classify 4 21 ⟨k,a,b,c,d⟩=true
def B4P22 (k a b c d : Int) : Prop :=
  K4Atlas.classify 4 22 ⟨k,a,b,c,d⟩=true
def B4P23 (k a b c d : Int) : Prop :=
  K4Atlas.classify 4 23 ⟨k,a,b,c,d⟩=true
def B4P24 (k a b c d : Int) : Prop :=
  K4Atlas.classify 4 24 ⟨k,a,b,c,d⟩=true
def B4P25 (k a b c d : Int) : Prop :=
  K4Atlas.classify 4 25 ⟨k,a,b,c,d⟩=true
def B4P26 (k a b c d : Int) : Prop :=
  K4Atlas.classify 4 26 ⟨k,a,b,c,d⟩=true
def B4P27 (k a b c d : Int) : Prop :=
  K4Atlas.classify 4 27 ⟨k,a,b,c,d⟩=true
def B4P28 (k a b c d : Int) : Prop :=
  K4Atlas.classify 4 28 ⟨k,a,b,c,d⟩=true
def B4P29 (k a b c d : Int) : Prop :=
  K4Atlas.classify 4 29 ⟨k,a,b,c,d⟩=true
def B4P30 (k a b c d : Int) : Prop :=
  K4Atlas.classify 4 30 ⟨k,a,b,c,d⟩=true
def B4P31 (k a b c d : Int) : Prop :=
  K4Atlas.classify 4 31 ⟨k,a,b,c,d⟩=true
def B4P32 (k a b c d : Int) : Prop :=
  K4Atlas.classify 4 32 ⟨k,a,b,c,d⟩=true
def B4P33 (k a b c d : Int) : Prop :=
  K4Atlas.classify 4 33 ⟨k,a,b,c,d⟩=true
def B4P34 (k a b c d : Int) : Prop :=
  K4Atlas.classify 4 34 ⟨k,a,b,c,d⟩=true
def B5P0 (k a b c d : Int) : Prop :=
  K4Atlas.classify 5 0 ⟨k,a,b,c,d⟩=true
def B5P1 (k a b c d : Int) : Prop :=
  K4Atlas.classify 5 1 ⟨k,a,b,c,d⟩=true
def B5P2 (k a b c d : Int) : Prop :=
  K4Atlas.classify 5 2 ⟨k,a,b,c,d⟩=true
def B5P3 (k a b c d : Int) : Prop :=
  K4Atlas.classify 5 3 ⟨k,a,b,c,d⟩=true
def B5P4 (k a b c d : Int) : Prop :=
  K4Atlas.classify 5 4 ⟨k,a,b,c,d⟩=true
def B5P5 (k a b c d : Int) : Prop :=
  K4Atlas.classify 5 5 ⟨k,a,b,c,d⟩=true
def B5P6 (k a b c d : Int) : Prop :=
  K4Atlas.classify 5 6 ⟨k,a,b,c,d⟩=true
def B5P7 (k a b c d : Int) : Prop :=
  K4Atlas.classify 5 7 ⟨k,a,b,c,d⟩=true
def B5P8 (k a b c d : Int) : Prop :=
  K4Atlas.classify 5 8 ⟨k,a,b,c,d⟩=true
def B5P9 (k a b c d : Int) : Prop :=
  K4Atlas.classify 5 9 ⟨k,a,b,c,d⟩=true
def B5P10 (k a b c d : Int) : Prop :=
  K4Atlas.classify 5 10 ⟨k,a,b,c,d⟩=true
def B5P11 (k a b c d : Int) : Prop :=
  K4Atlas.classify 5 11 ⟨k,a,b,c,d⟩=true
def B5P12 (k a b c d : Int) : Prop :=
  K4Atlas.classify 5 12 ⟨k,a,b,c,d⟩=true
def B5P13 (k a b c d : Int) : Prop :=
  K4Atlas.classify 5 13 ⟨k,a,b,c,d⟩=true
def B5P14 (k a b c d : Int) : Prop :=
  K4Atlas.classify 5 14 ⟨k,a,b,c,d⟩=true
def B5P15 (k a b c d : Int) : Prop :=
  K4Atlas.classify 5 15 ⟨k,a,b,c,d⟩=true
def B5P16 (k a b c d : Int) : Prop :=
  K4Atlas.classify 5 16 ⟨k,a,b,c,d⟩=true
def B5P17 (k a b c d : Int) : Prop :=
  K4Atlas.classify 5 17 ⟨k,a,b,c,d⟩=true
def B5P18 (k a b c d : Int) : Prop :=
  K4Atlas.classify 5 18 ⟨k,a,b,c,d⟩=true
def B5P19 (k a b c d : Int) : Prop :=
  K4Atlas.classify 5 19 ⟨k,a,b,c,d⟩=true
def B5P20 (k a b c d : Int) : Prop :=
  K4Atlas.classify 5 20 ⟨k,a,b,c,d⟩=true
def B5P21 (k a b c d : Int) : Prop :=
  K4Atlas.classify 5 21 ⟨k,a,b,c,d⟩=true
def B5P22 (k a b c d : Int) : Prop :=
  K4Atlas.classify 5 22 ⟨k,a,b,c,d⟩=true
def B5P23 (k a b c d : Int) : Prop :=
  K4Atlas.classify 5 23 ⟨k,a,b,c,d⟩=true
def B5P24 (k a b c d : Int) : Prop :=
  K4Atlas.classify 5 24 ⟨k,a,b,c,d⟩=true
def B5P25 (k a b c d : Int) : Prop :=
  K4Atlas.classify 5 25 ⟨k,a,b,c,d⟩=true
def B5P26 (k a b c d : Int) : Prop :=
  K4Atlas.classify 5 26 ⟨k,a,b,c,d⟩=true
def B5P27 (k a b c d : Int) : Prop :=
  K4Atlas.classify 5 27 ⟨k,a,b,c,d⟩=true
def B5P28 (k a b c d : Int) : Prop :=
  K4Atlas.classify 5 28 ⟨k,a,b,c,d⟩=true
def B5P29 (k a b c d : Int) : Prop :=
  K4Atlas.classify 5 29 ⟨k,a,b,c,d⟩=true
def B5P30 (k a b c d : Int) : Prop :=
  K4Atlas.classify 5 30 ⟨k,a,b,c,d⟩=true
def B5P31 (k a b c d : Int) : Prop :=
  K4Atlas.classify 5 31 ⟨k,a,b,c,d⟩=true
def B5P32 (k a b c d : Int) : Prop :=
  K4Atlas.classify 5 32 ⟨k,a,b,c,d⟩=true
def B5P33 (k a b c d : Int) : Prop :=
  K4Atlas.classify 5 33 ⟨k,a,b,c,d⟩=true
def B5P34 (k a b c d : Int) : Prop :=
  K4Atlas.classify 5 34 ⟨k,a,b,c,d⟩=true
def B5P35 (k a b c d : Int) : Prop :=
  K4Atlas.classify 5 35 ⟨k,a,b,c,d⟩=true
def B5P36 (k a b c d : Int) : Prop :=
  K4Atlas.classify 5 36 ⟨k,a,b,c,d⟩=true
def B5P37 (k a b c d : Int) : Prop :=
  K4Atlas.classify 5 37 ⟨k,a,b,c,d⟩=true
def B5P38 (k a b c d : Int) : Prop :=
  K4Atlas.classify 5 38 ⟨k,a,b,c,d⟩=true
def B5P39 (k a b c d : Int) : Prop :=
  K4Atlas.classify 5 39 ⟨k,a,b,c,d⟩=true
def B5P40 (k a b c d : Int) : Prop :=
  K4Atlas.classify 5 40 ⟨k,a,b,c,d⟩=true
def B5P41 (k a b c d : Int) : Prop :=
  K4Atlas.classify 5 41 ⟨k,a,b,c,d⟩=true
def B5P42 (k a b c d : Int) : Prop :=
  K4Atlas.classify 5 42 ⟨k,a,b,c,d⟩=true
def B5P43 (k a b c d : Int) : Prop :=
  K4Atlas.classify 5 43 ⟨k,a,b,c,d⟩=true
def B5P44 (k a b c d : Int) : Prop :=
  K4Atlas.classify 5 44 ⟨k,a,b,c,d⟩=true
def B5P45 (k a b c d : Int) : Prop :=
  K4Atlas.classify 5 45 ⟨k,a,b,c,d⟩=true
def B5P46 (k a b c d : Int) : Prop :=
  K4Atlas.classify 5 46 ⟨k,a,b,c,d⟩=true
def B5P47 (k a b c d : Int) : Prop :=
  K4Atlas.classify 5 47 ⟨k,a,b,c,d⟩=true
def B5P48 (k a b c d : Int) : Prop :=
  K4Atlas.classify 5 48 ⟨k,a,b,c,d⟩=true
def B5P49 (k a b c d : Int) : Prop :=
  K4Atlas.classify 5 49 ⟨k,a,b,c,d⟩=true
def B5P50 (k a b c d : Int) : Prop :=
  K4Atlas.classify 5 50 ⟨k,a,b,c,d⟩=true
def B5P51 (k a b c d : Int) : Prop :=
  K4Atlas.classify 5 51 ⟨k,a,b,c,d⟩=true
def B5P52 (k a b c d : Int) : Prop :=
  K4Atlas.classify 5 52 ⟨k,a,b,c,d⟩=true
def B5P53 (k a b c d : Int) : Prop :=
  K4Atlas.classify 5 53 ⟨k,a,b,c,d⟩=true
def B5P54 (k a b c d : Int) : Prop :=
  K4Atlas.classify 5 54 ⟨k,a,b,c,d⟩=true
def B5P55 (k a b c d : Int) : Prop :=
  K4Atlas.classify 5 55 ⟨k,a,b,c,d⟩=true
def selected (q : Counts) (k a b c d : ℤ) : Prop :=
  match q.q0,q.q1,q.q2,q.q3 with
  | 2,0,0,0 => B2P0 k a b c d
  | 1,1,0,0 => B2P1 k a b c d
  | 1,0,1,0 => B2P2 k a b c d
  | 1,0,0,1 => B2P3 k a b c d
  | 0,2,0,0 => B2P4 k a b c d
  | 0,1,1,0 => B2P5 k a b c d
  | 0,1,0,1 => B2P6 k a b c d
  | 0,0,2,0 => B2P7 k a b c d
  | 0,0,1,1 => B2P8 k a b c d
  | 0,0,0,2 => B2P9 k a b c d
  | 3,0,0,0 => B3P0 k a b c d
  | 2,1,0,0 => B3P1 k a b c d
  | 2,0,1,0 => B3P2 k a b c d
  | 2,0,0,1 => B3P3 k a b c d
  | 1,2,0,0 => B3P4 k a b c d
  | 1,1,1,0 => B3P5 k a b c d
  | 1,1,0,1 => B3P6 k a b c d
  | 1,0,2,0 => B3P7 k a b c d
  | 1,0,1,1 => B3P8 k a b c d
  | 1,0,0,2 => B3P9 k a b c d
  | 0,3,0,0 => B3P10 k a b c d
  | 0,2,1,0 => B3P11 k a b c d
  | 0,2,0,1 => B3P12 k a b c d
  | 0,1,2,0 => B3P13 k a b c d
  | 0,1,1,1 => B3P14 k a b c d
  | 0,1,0,2 => B3P15 k a b c d
  | 0,0,3,0 => B3P16 k a b c d
  | 0,0,2,1 => B3P17 k a b c d
  | 0,0,1,2 => B3P18 k a b c d
  | 0,0,0,3 => B3P19 k a b c d
  | 4,0,0,0 => B4P0 k a b c d
  | 3,1,0,0 => B4P1 k a b c d
  | 3,0,1,0 => B4P2 k a b c d
  | 3,0,0,1 => B4P3 k a b c d
  | 2,2,0,0 => B4P4 k a b c d
  | 2,1,1,0 => B4P5 k a b c d
  | 2,1,0,1 => B4P6 k a b c d
  | 2,0,2,0 => B4P7 k a b c d
  | 2,0,1,1 => B4P8 k a b c d
  | 2,0,0,2 => B4P9 k a b c d
  | 1,3,0,0 => B4P10 k a b c d
  | 1,2,1,0 => B4P11 k a b c d
  | 1,2,0,1 => B4P12 k a b c d
  | 1,1,2,0 => B4P13 k a b c d
  | 1,1,1,1 => B4P14 k a b c d
  | 1,1,0,2 => B4P15 k a b c d
  | 1,0,3,0 => B4P16 k a b c d
  | 1,0,2,1 => B4P17 k a b c d
  | 1,0,1,2 => B4P18 k a b c d
  | 1,0,0,3 => B4P19 k a b c d
  | 0,4,0,0 => B4P20 k a b c d
  | 0,3,1,0 => B4P21 k a b c d
  | 0,3,0,1 => B4P22 k a b c d
  | 0,2,2,0 => B4P23 k a b c d
  | 0,2,1,1 => B4P24 k a b c d
  | 0,2,0,2 => B4P25 k a b c d
  | 0,1,3,0 => B4P26 k a b c d
  | 0,1,2,1 => B4P27 k a b c d
  | 0,1,1,2 => B4P28 k a b c d
  | 0,1,0,3 => B4P29 k a b c d
  | 0,0,4,0 => B4P30 k a b c d
  | 0,0,3,1 => B4P31 k a b c d
  | 0,0,2,2 => B4P32 k a b c d
  | 0,0,1,3 => B4P33 k a b c d
  | 0,0,0,4 => B4P34 k a b c d
  | 5,0,0,0 => B5P0 k a b c d
  | 4,1,0,0 => B5P1 k a b c d
  | 4,0,1,0 => B5P2 k a b c d
  | 4,0,0,1 => B5P3 k a b c d
  | 3,2,0,0 => B5P4 k a b c d
  | 3,1,1,0 => B5P5 k a b c d
  | 3,1,0,1 => B5P6 k a b c d
  | 3,0,2,0 => B5P7 k a b c d
  | 3,0,1,1 => B5P8 k a b c d
  | 3,0,0,2 => B5P9 k a b c d
  | 2,3,0,0 => B5P10 k a b c d
  | 2,2,1,0 => B5P11 k a b c d
  | 2,2,0,1 => B5P12 k a b c d
  | 2,1,2,0 => B5P13 k a b c d
  | 2,1,1,1 => B5P14 k a b c d
  | 2,1,0,2 => B5P15 k a b c d
  | 2,0,3,0 => B5P16 k a b c d
  | 2,0,2,1 => B5P17 k a b c d
  | 2,0,1,2 => B5P18 k a b c d
  | 2,0,0,3 => B5P19 k a b c d
  | 1,4,0,0 => B5P20 k a b c d
  | 1,3,1,0 => B5P21 k a b c d
  | 1,3,0,1 => B5P22 k a b c d
  | 1,2,2,0 => B5P23 k a b c d
  | 1,2,1,1 => B5P24 k a b c d
  | 1,2,0,2 => B5P25 k a b c d
  | 1,1,3,0 => B5P26 k a b c d
  | 1,1,2,1 => B5P27 k a b c d
  | 1,1,1,2 => B5P28 k a b c d
  | 1,1,0,3 => B5P29 k a b c d
  | 1,0,4,0 => B5P30 k a b c d
  | 1,0,3,1 => B5P31 k a b c d
  | 1,0,2,2 => B5P32 k a b c d
  | 1,0,1,3 => B5P33 k a b c d
  | 1,0,0,4 => B5P34 k a b c d
  | 0,5,0,0 => B5P35 k a b c d
  | 0,4,1,0 => B5P36 k a b c d
  | 0,4,0,1 => B5P37 k a b c d
  | 0,3,2,0 => B5P38 k a b c d
  | 0,3,1,1 => B5P39 k a b c d
  | 0,3,0,2 => B5P40 k a b c d
  | 0,2,3,0 => B5P41 k a b c d
  | 0,2,2,1 => B5P42 k a b c d
  | 0,2,1,2 => B5P43 k a b c d
  | 0,2,0,3 => B5P44 k a b c d
  | 0,1,4,0 => B5P45 k a b c d
  | 0,1,3,1 => B5P46 k a b c d
  | 0,1,2,2 => B5P47 k a b c d
  | 0,1,1,3 => B5P48 k a b c d
  | 0,1,0,4 => B5P49 k a b c d
  | 0,0,5,0 => B5P50 k a b c d
  | 0,0,4,1 => B5P51 k a b c d
  | 0,0,3,2 => B5P52 k a b c d
  | 0,0,2,3 => B5P53 k a b c d
  | 0,0,1,4 => B5P54 k a b c d
  | 0,0,0,5 => B5P55 k a b c d
  | _,_,_,_ => False
def verdict (k : ℕ) (b r : Position) : Prop :=
  if (∑ i,b i) ≤ 1 then nextWins k (board k b r)=false
  else selected ⟨b 0,b 1,b 2,b 3⟩ k (r 0) (r 1) (r 2) (r 3)
def direct (b r : Position) : Prop :=
  (∑ i,b i)≤1 ∨ (∑ i,b i)=2 ∧ r 0=0
end OMA.A347637.Blocks.Oracle
end

section
open OMA.S_oeis_a347637

namespace OMA.A347637.Blocks.Oracle

abbrev IPosition := Fin 4 → ℤ

def integers (r : Position) : IPosition := fun i => (r i : ℤ)

def read (k : ℕ) (b : Position) (x : IPosition) : Prop :=
  selected ⟨b 0,b 1,b 2,b 3⟩ k (x 0) (x 1) (x 2) (x 3)

def decI (x : IPosition) (s : Fin 4) : IPosition := fun v => if v=s then x s-1 else x v

def edges (b : Position) : List (Fin 4 × Fin 4) :=
  (List.finRange 4).flatMap fun i =>
    if 0< b i then ((List.finRange 4).filter (fun j => decide (j≠i))).map (fun j => (i,j))
    else []

theorem edges_iff (b : Position) (i j : Fin 4) :
    (i,j) ∈ edges b ↔ i≠j ∧ 0< b i := by
  simp only [edges,List.mem_flatMap,List.mem_finRange,true_and]
  constructor
  · rintro ⟨t,ht⟩
    split_ifs at ht with h
    · simp only [List.mem_map,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq,
        Prod.mk.injEq] at ht
      obtain ⟨s,hs,rfl,rfl⟩ := ht
      exact ⟨hs.symm,h⟩
    · simp at ht
  · rintro ⟨hne,h⟩
    refine ⟨i,?_⟩
    simp [h,hne.symm]

theorem allCases_iff {α : Type} (P : α → Prop) (l : List α) :
    AllCases P l ↔ ∀ i∈l,P i := by
  induction l with
  | nil => simp [AllCases]
  | cons a l ih => simp [AllCases,ih]

/-- Integer form of the ordinary rule. For concrete placements and an equality
pattern, the edge list and all selected block counts compute in Lean's kernel. -/
def rawOrd (k : ℕ) (b : Position) (first : Fin 4 → Fin 4) (x : IPosition) : Prop :=
  read k b x ↔ AllCases (fun e : Fin 4 × Fin 4 =>
    ¬read k (transfer b e.1 e.2 ∘ Equiv.swap e.1 (first e.1)) (decI x (first e.1))) (edges b)

def rawNorm (k : ℕ) (b : Position) (x : IPosition) (i : Fin 4) : Prop :=
  read k b x ↔ read k (remove b i ∘ putLast i)
    ((fun v => if v=i then (k : ℤ) else x v) ∘ putLast i)

theorem read_eq_verdict (k : ℕ) {b : Position} (r : Position) (hb : 2≤∑ i,b i) :
    verdict k b r ↔ read k b (integers r) := by
  simp [verdict,read,integers,show ¬(∑ i,b i)≤1 by omega]

theorem first_value (r : Position) (i : Fin 4) : r (firstEqual r i) = r i := by
  fin_cases i <;> simp [firstEqual] <;> (try split_ifs) <;> simp_all

theorem dec_integer (r : Position) (i : Fin 4) (hp : 0< r i) :
    integers (remove r i ∘ decPerm r i)=decI (integers r) (firstEqual r i) := by
  funext v
  have h := first_value r i
  by_cases hs : i=firstEqual r i
  · rw [←hs]
    by_cases hv : v=i
    · subst v; simp [integers,remove,decPerm,←hs,decI]; omega
    · simp [integers,remove,decPerm,←hs,decI,hv]
  · by_cases hv : v=firstEqual r i
    · subst v; simp [integers,remove,decPerm,decI]; omega
    · by_cases hi : v=i
      · subst v; simp [integers,remove,decPerm,decI,hv,Ne.symm hs,h]
      · simp [integers,remove,decPerm,decI,Equiv.swap_apply_def,hv,hi]

theorem ordinary_of_raw {k : ℕ} {b r : Position} (hb : 2≤∑ i,b i)
    (hp : ∀ i,0< b i→0< r i)
    (h : rawOrd k b (firstEqual r) (integers r)) :
    verdict k b r ↔ ∀ i j, i≠j → 0< b i →
      ¬verdict k (transfer b i j ∘ decPerm r i) (remove r i ∘ decPerm r i) := by
  rw [read_eq_verdict k r hb]
  rw [rawOrd,allCases_iff] at h
  rw [h]
  have child (i j : Fin 4) (he : i≠j) (hi : 0< b i) :
      verdict k (transfer b i j ∘ decPerm r i) (remove r i ∘ decPerm r i) ↔
        read k (transfer b i j ∘ Equiv.swap i (firstEqual r i)) (decI (integers r) (firstEqual r i)) := by
    rw [read_eq_verdict,dec_integer r i (hp i hi)]
    · rfl
    · rw [relabel_total,transfer_sum b i j he hi]
      exact hb
  constructor
  · intro hall i j he hi
    exact fun hv => hall (i,j) ((edges_iff b i j).mpr ⟨he,hi⟩) ((child i j he hi).mp hv)
  · intro hall e he
    obtain ⟨i,j⟩ := e
    obtain ⟨hne,hi⟩ := (edges_iff b i j).mp he
    exact fun hc => hall i j hne hi ((child i j hne hi).mpr hc)

theorem normalize_of_raw {k : ℕ} {b r : Position} {i : Fin 4} (hb : 3≤∑ u,b u)
    (hi : 0< b i) (h : rawNorm k b (integers r) i) :
    verdict k b r ↔ verdict k (remove b i ∘ putLast i) (fill k r i ∘ putLast i) := by
  rw [read_eq_verdict k r (by omega),read_eq_verdict]
  · have he : integers (fill k r i ∘ putLast i) =
        ((fun v => if v=i then (k:ℤ) else integers r v) ∘ putLast i) := by
      funext u
      by_cases hu : putLast i u = i <;> simp [integers,Function.comp_apply,fill,hu]
    rw [he]
    exact h
  · rw [relabel_total]
    have := remove_sum b i hi
    omega

end OMA.A347637.Blocks.Oracle
end

section
open OMA.S_oeis_a347637
namespace OMA.A347637.Blocks.Oracle
theorem moves_1 (b : Position) (Q : Fin 4 → Fin 4 → Prop) (h0 : 0< b 0) (h1 : b 1=0) (h2 : b 2=0) (h3 : b 3=0) :
    (∀ i j, i≠j → 0< b i → Q i j) ↔ Q 0 1 ∧ Q 0 2 ∧ Q 0 3 ∧ True := by
  simp (disch := omega) [Fin.forall_fin_succ,h0,h1,h2,h3,and_assoc]
theorem moves_2 (b : Position) (Q : Fin 4 → Fin 4 → Prop) (h0 : b 0=0) (h1 : 0< b 1) (h2 : b 2=0) (h3 : b 3=0) :
    (∀ i j, i≠j → 0< b i → Q i j) ↔ Q 1 0 ∧ Q 1 2 ∧ Q 1 3 ∧ True := by
  simp (disch := omega) [Fin.forall_fin_succ,h0,h1,h2,h3,and_assoc]
theorem moves_3 (b : Position) (Q : Fin 4 → Fin 4 → Prop) (h0 : 0< b 0) (h1 : 0< b 1) (h2 : b 2=0) (h3 : b 3=0) :
    (∀ i j, i≠j → 0< b i → Q i j) ↔ Q 0 1 ∧ Q 0 2 ∧ Q 0 3 ∧ Q 1 0 ∧ Q 1 2 ∧ Q 1 3 ∧ True := by
  simp (disch := omega) [Fin.forall_fin_succ,h0,h1,h2,h3,and_assoc]
theorem moves_4 (b : Position) (Q : Fin 4 → Fin 4 → Prop) (h0 : b 0=0) (h1 : b 1=0) (h2 : 0< b 2) (h3 : b 3=0) :
    (∀ i j, i≠j → 0< b i → Q i j) ↔ Q 2 0 ∧ Q 2 1 ∧ Q 2 3 ∧ True := by
  simp (disch := omega) [Fin.forall_fin_succ,h0,h1,h2,h3,and_assoc]
theorem moves_5 (b : Position) (Q : Fin 4 → Fin 4 → Prop) (h0 : 0< b 0) (h1 : b 1=0) (h2 : 0< b 2) (h3 : b 3=0) :
    (∀ i j, i≠j → 0< b i → Q i j) ↔ Q 0 1 ∧ Q 0 2 ∧ Q 0 3 ∧ Q 2 0 ∧ Q 2 1 ∧ Q 2 3 ∧ True := by
  simp (disch := omega) [Fin.forall_fin_succ,h0,h1,h2,h3,and_assoc]
theorem moves_6 (b : Position) (Q : Fin 4 → Fin 4 → Prop) (h0 : b 0=0) (h1 : 0< b 1) (h2 : 0< b 2) (h3 : b 3=0) :
    (∀ i j, i≠j → 0< b i → Q i j) ↔ Q 1 0 ∧ Q 1 2 ∧ Q 1 3 ∧ Q 2 0 ∧ Q 2 1 ∧ Q 2 3 ∧ True := by
  simp (disch := omega) [Fin.forall_fin_succ,h0,h1,h2,h3,and_assoc]
theorem moves_7 (b : Position) (Q : Fin 4 → Fin 4 → Prop) (h0 : 0< b 0) (h1 : 0< b 1) (h2 : 0< b 2) (h3 : b 3=0) :
    (∀ i j, i≠j → 0< b i → Q i j) ↔ Q 0 1 ∧ Q 0 2 ∧ Q 0 3 ∧ Q 1 0 ∧ Q 1 2 ∧ Q 1 3 ∧ Q 2 0 ∧ Q 2 1 ∧ Q 2 3 ∧ True := by
  simp (disch := omega) [Fin.forall_fin_succ,h0,h1,h2,h3,and_assoc]
theorem moves_8 (b : Position) (Q : Fin 4 → Fin 4 → Prop) (h0 : b 0=0) (h1 : b 1=0) (h2 : b 2=0) (h3 : 0< b 3) :
    (∀ i j, i≠j → 0< b i → Q i j) ↔ Q 3 0 ∧ Q 3 1 ∧ Q 3 2 ∧ True := by
  simp (disch := omega) [Fin.forall_fin_succ,h0,h1,h2,h3,and_assoc]
theorem moves_9 (b : Position) (Q : Fin 4 → Fin 4 → Prop) (h0 : 0< b 0) (h1 : b 1=0) (h2 : b 2=0) (h3 : 0< b 3) :
    (∀ i j, i≠j → 0< b i → Q i j) ↔ Q 0 1 ∧ Q 0 2 ∧ Q 0 3 ∧ Q 3 0 ∧ Q 3 1 ∧ Q 3 2 ∧ True := by
  simp (disch := omega) [Fin.forall_fin_succ,h0,h1,h2,h3,and_assoc]
theorem moves_10 (b : Position) (Q : Fin 4 → Fin 4 → Prop) (h0 : b 0=0) (h1 : 0< b 1) (h2 : b 2=0) (h3 : 0< b 3) :
    (∀ i j, i≠j → 0< b i → Q i j) ↔ Q 1 0 ∧ Q 1 2 ∧ Q 1 3 ∧ Q 3 0 ∧ Q 3 1 ∧ Q 3 2 ∧ True := by
  simp (disch := omega) [Fin.forall_fin_succ,h0,h1,h2,h3,and_assoc]
theorem moves_11 (b : Position) (Q : Fin 4 → Fin 4 → Prop) (h0 : 0< b 0) (h1 : 0< b 1) (h2 : b 2=0) (h3 : 0< b 3) :
    (∀ i j, i≠j → 0< b i → Q i j) ↔ Q 0 1 ∧ Q 0 2 ∧ Q 0 3 ∧ Q 1 0 ∧ Q 1 2 ∧ Q 1 3 ∧ Q 3 0 ∧ Q 3 1 ∧ Q 3 2 ∧ True := by
  simp (disch := omega) [Fin.forall_fin_succ,h0,h1,h2,h3,and_assoc]
theorem moves_12 (b : Position) (Q : Fin 4 → Fin 4 → Prop) (h0 : b 0=0) (h1 : b 1=0) (h2 : 0< b 2) (h3 : 0< b 3) :
    (∀ i j, i≠j → 0< b i → Q i j) ↔ Q 2 0 ∧ Q 2 1 ∧ Q 2 3 ∧ Q 3 0 ∧ Q 3 1 ∧ Q 3 2 ∧ True := by
  simp (disch := omega) [Fin.forall_fin_succ,h0,h1,h2,h3,and_assoc]
theorem moves_13 (b : Position) (Q : Fin 4 → Fin 4 → Prop) (h0 : 0< b 0) (h1 : b 1=0) (h2 : 0< b 2) (h3 : 0< b 3) :
    (∀ i j, i≠j → 0< b i → Q i j) ↔ Q 0 1 ∧ Q 0 2 ∧ Q 0 3 ∧ Q 2 0 ∧ Q 2 1 ∧ Q 2 3 ∧ Q 3 0 ∧ Q 3 1 ∧ Q 3 2 ∧ True := by
  simp (disch := omega) [Fin.forall_fin_succ,h0,h1,h2,h3,and_assoc]
theorem moves_14 (b : Position) (Q : Fin 4 → Fin 4 → Prop) (h0 : b 0=0) (h1 : 0< b 1) (h2 : 0< b 2) (h3 : 0< b 3) :
    (∀ i j, i≠j → 0< b i → Q i j) ↔ Q 1 0 ∧ Q 1 2 ∧ Q 1 3 ∧ Q 2 0 ∧ Q 2 1 ∧ Q 2 3 ∧ Q 3 0 ∧ Q 3 1 ∧ Q 3 2 ∧ True := by
  simp (disch := omega) [Fin.forall_fin_succ,h0,h1,h2,h3,and_assoc]
theorem moves_15 (b : Position) (Q : Fin 4 → Fin 4 → Prop) (h0 : 0< b 0) (h1 : 0< b 1) (h2 : 0< b 2) (h3 : 0< b 3) :
    (∀ i j, i≠j → 0< b i → Q i j) ↔ Q 0 1 ∧ Q 0 2 ∧ Q 0 3 ∧ Q 1 0 ∧ Q 1 2 ∧ Q 1 3 ∧ Q 2 0 ∧ Q 2 1 ∧ Q 2 3 ∧ Q 3 0 ∧ Q 3 1 ∧ Q 3 2 ∧ True := by
  simp (disch := omega) [Fin.forall_fin_succ,h0,h1,h2,h3,and_assoc]
end OMA.A347637.Blocks.Oracle
end

section
open OMA.S_oeis_a347637
namespace OMA.A347637.Blocks.Oracle
theorem perm_0_0 (a b c d : ℕ) (h0 : a< b) (h1 : b< c) (h2 : c< d) :
    decPerm ![a,b,c,d] 0 = Equiv.swap 0 0 := by
  simp [decPerm, firstEqual]
theorem dec_0_0 (a b c d : ℕ) (h0 : a< b) (h1 : b< c) (h2 : c< d) :
    remove ![a,b,c,d] 0 ∘ decPerm ![a,b,c,d] 0 = ![a-1,b,c,d] := by
  rw [perm_0_0 a b c d h0 h1 h2]
  funext v; fin_cases v <;> simp [remove,Equiv.swap_apply_def, Function.comp_apply] <;> omega
theorem perm_0_1 (a b c d : ℕ) (h0 : a< b) (h1 : b< c) (h2 : c< d) :
    decPerm ![a,b,c,d] 1 = Equiv.swap 1 1 := by
  have he0 : a≠b := by omega
  simp [decPerm, firstEqual, he0]
theorem dec_0_1 (a b c d : ℕ) (h0 : a< b) (h1 : b< c) (h2 : c< d) :
    remove ![a,b,c,d] 1 ∘ decPerm ![a,b,c,d] 1 = ![a,b-1,c,d] := by
  rw [perm_0_1 a b c d h0 h1 h2]
  funext v; fin_cases v <;> simp [remove,Equiv.swap_apply_def, Function.comp_apply] <;> omega
theorem perm_0_2 (a b c d : ℕ) (h0 : a< b) (h1 : b< c) (h2 : c< d) :
    decPerm ![a,b,c,d] 2 = Equiv.swap 2 2 := by
  have he0 : a≠c := by omega
  have he1 : b≠c := by omega
  simp [decPerm, firstEqual, he0, he1]
theorem dec_0_2 (a b c d : ℕ) (h0 : a< b) (h1 : b< c) (h2 : c< d) :
    remove ![a,b,c,d] 2 ∘ decPerm ![a,b,c,d] 2 = ![a,b,c-1,d] := by
  rw [perm_0_2 a b c d h0 h1 h2]
  funext v; fin_cases v <;> simp [remove,Equiv.swap_apply_def, Function.comp_apply] <;> omega
theorem perm_0_3 (a b c d : ℕ) (h0 : a< b) (h1 : b< c) (h2 : c< d) :
    decPerm ![a,b,c,d] 3 = Equiv.swap 3 3 := by
  have he0 : a≠d := by omega
  have he1 : b≠d := by omega
  have he2 : c≠d := by omega
  simp [decPerm, firstEqual, he0, he1, he2]
theorem dec_0_3 (a b c d : ℕ) (h0 : a< b) (h1 : b< c) (h2 : c< d) :
    remove ![a,b,c,d] 3 ∘ decPerm ![a,b,c,d] 3 = ![a,b,c,d-1] := by
  rw [perm_0_3 a b c d h0 h1 h2]
  funext v; fin_cases v <;> simp [remove,Equiv.swap_apply_def, Function.comp_apply] <;> omega
theorem perm_1_0 (a b c d : ℕ) (h0 : a< b) (h1 : b< c) (h2 : c=d) :
    decPerm ![a,b,c,d] 0 = Equiv.swap 0 0 := by
  simp [decPerm, firstEqual]
theorem dec_1_0 (a b c d : ℕ) (h0 : a< b) (h1 : b< c) (h2 : c=d) :
    remove ![a,b,c,d] 0 ∘ decPerm ![a,b,c,d] 0 = ![a-1,b,c,d] := by
  rw [perm_1_0 a b c d h0 h1 h2]
  funext v; fin_cases v <;> simp [remove,Equiv.swap_apply_def, Function.comp_apply] <;> omega
theorem perm_1_1 (a b c d : ℕ) (h0 : a< b) (h1 : b< c) (h2 : c=d) :
    decPerm ![a,b,c,d] 1 = Equiv.swap 1 1 := by
  have he0 : a≠b := by omega
  simp [decPerm, firstEqual, he0]
theorem dec_1_1 (a b c d : ℕ) (h0 : a< b) (h1 : b< c) (h2 : c=d) :
    remove ![a,b,c,d] 1 ∘ decPerm ![a,b,c,d] 1 = ![a,b-1,c,d] := by
  rw [perm_1_1 a b c d h0 h1 h2]
  funext v; fin_cases v <;> simp [remove,Equiv.swap_apply_def, Function.comp_apply] <;> omega
theorem perm_1_2 (a b c d : ℕ) (h0 : a< b) (h1 : b< c) (h2 : c=d) :
    decPerm ![a,b,c,d] 2 = Equiv.swap 2 2 := by
  have he0 : a≠c := by omega
  have he1 : b≠c := by omega
  simp [decPerm, firstEqual, he0, he1]
theorem dec_1_2 (a b c d : ℕ) (h0 : a< b) (h1 : b< c) (h2 : c=d) :
    remove ![a,b,c,d] 2 ∘ decPerm ![a,b,c,d] 2 = ![a,b,c-1,d] := by
  rw [perm_1_2 a b c d h0 h1 h2]
  funext v; fin_cases v <;> simp [remove,Equiv.swap_apply_def, Function.comp_apply] <;> omega
theorem perm_1_3 (a b c d : ℕ) (h0 : a< b) (h1 : b< c) (h2 : c=d) :
    decPerm ![a,b,c,d] 3 = Equiv.swap 3 2 := by
  have he0 : a≠d := by omega
  have he1 : b≠d := by omega
  have he2 : c=d := by omega
  simp [decPerm, firstEqual, he0, he1, he2]
theorem dec_1_3 (a b c d : ℕ) (h0 : a< b) (h1 : b< c) (h2 : c=d) :
    remove ![a,b,c,d] 3 ∘ decPerm ![a,b,c,d] 3 = ![a,b,c-1,d] := by
  rw [perm_1_3 a b c d h0 h1 h2]
  funext v; fin_cases v <;> simp [remove,Equiv.swap_apply_def, Function.comp_apply] <;> omega
theorem perm_2_0 (a b c d : ℕ) (h0 : a< b) (h1 : b=c) (h2 : c< d) :
    decPerm ![a,b,c,d] 0 = Equiv.swap 0 0 := by
  simp [decPerm, firstEqual]
theorem dec_2_0 (a b c d : ℕ) (h0 : a< b) (h1 : b=c) (h2 : c< d) :
    remove ![a,b,c,d] 0 ∘ decPerm ![a,b,c,d] 0 = ![a-1,b,c,d] := by
  rw [perm_2_0 a b c d h0 h1 h2]
  funext v; fin_cases v <;> simp [remove,Equiv.swap_apply_def, Function.comp_apply] <;> omega
theorem perm_2_1 (a b c d : ℕ) (h0 : a< b) (h1 : b=c) (h2 : c< d) :
    decPerm ![a,b,c,d] 1 = Equiv.swap 1 1 := by
  have he0 : a≠b := by omega
  simp [decPerm, firstEqual, he0]
theorem dec_2_1 (a b c d : ℕ) (h0 : a< b) (h1 : b=c) (h2 : c< d) :
    remove ![a,b,c,d] 1 ∘ decPerm ![a,b,c,d] 1 = ![a,b-1,c,d] := by
  rw [perm_2_1 a b c d h0 h1 h2]
  funext v; fin_cases v <;> simp [remove,Equiv.swap_apply_def, Function.comp_apply] <;> omega
theorem perm_2_2 (a b c d : ℕ) (h0 : a< b) (h1 : b=c) (h2 : c< d) :
    decPerm ![a,b,c,d] 2 = Equiv.swap 2 1 := by
  have he0 : a≠c := by omega
  have he1 : b=c := by omega
  simp [decPerm, firstEqual, he0, he1]
theorem dec_2_2 (a b c d : ℕ) (h0 : a< b) (h1 : b=c) (h2 : c< d) :
    remove ![a,b,c,d] 2 ∘ decPerm ![a,b,c,d] 2 = ![a,b-1,c,d] := by
  rw [perm_2_2 a b c d h0 h1 h2]
  funext v; fin_cases v <;> simp [remove,Equiv.swap_apply_def, Function.comp_apply] <;> omega
theorem perm_2_3 (a b c d : ℕ) (h0 : a< b) (h1 : b=c) (h2 : c< d) :
    decPerm ![a,b,c,d] 3 = Equiv.swap 3 3 := by
  have he0 : a≠d := by omega
  have he1 : b≠d := by omega
  have he2 : c≠d := by omega
  simp [decPerm, firstEqual, he0, he1, he2]
theorem dec_2_3 (a b c d : ℕ) (h0 : a< b) (h1 : b=c) (h2 : c< d) :
    remove ![a,b,c,d] 3 ∘ decPerm ![a,b,c,d] 3 = ![a,b,c,d-1] := by
  rw [perm_2_3 a b c d h0 h1 h2]
  funext v; fin_cases v <;> simp [remove,Equiv.swap_apply_def, Function.comp_apply] <;> omega
theorem perm_3_0 (a b c d : ℕ) (h0 : a< b) (h1 : b=c) (h2 : c=d) :
    decPerm ![a,b,c,d] 0 = Equiv.swap 0 0 := by
  simp [decPerm, firstEqual]
theorem dec_3_0 (a b c d : ℕ) (h0 : a< b) (h1 : b=c) (h2 : c=d) :
    remove ![a,b,c,d] 0 ∘ decPerm ![a,b,c,d] 0 = ![a-1,b,c,d] := by
  rw [perm_3_0 a b c d h0 h1 h2]
  funext v; fin_cases v <;> simp [remove,Equiv.swap_apply_def, Function.comp_apply] <;> omega
theorem perm_3_1 (a b c d : ℕ) (h0 : a< b) (h1 : b=c) (h2 : c=d) :
    decPerm ![a,b,c,d] 1 = Equiv.swap 1 1 := by
  have he0 : a≠b := by omega
  simp [decPerm, firstEqual, he0]
theorem dec_3_1 (a b c d : ℕ) (h0 : a< b) (h1 : b=c) (h2 : c=d) :
    remove ![a,b,c,d] 1 ∘ decPerm ![a,b,c,d] 1 = ![a,b-1,c,d] := by
  rw [perm_3_1 a b c d h0 h1 h2]
  funext v; fin_cases v <;> simp [remove,Equiv.swap_apply_def, Function.comp_apply] <;> omega
theorem perm_3_2 (a b c d : ℕ) (h0 : a< b) (h1 : b=c) (h2 : c=d) :
    decPerm ![a,b,c,d] 2 = Equiv.swap 2 1 := by
  have he0 : a≠c := by omega
  have he1 : b=c := by omega
  simp [decPerm, firstEqual, he0, he1]
theorem dec_3_2 (a b c d : ℕ) (h0 : a< b) (h1 : b=c) (h2 : c=d) :
    remove ![a,b,c,d] 2 ∘ decPerm ![a,b,c,d] 2 = ![a,b-1,c,d] := by
  rw [perm_3_2 a b c d h0 h1 h2]
  funext v; fin_cases v <;> simp [remove,Equiv.swap_apply_def, Function.comp_apply] <;> omega
theorem perm_3_3 (a b c d : ℕ) (h0 : a< b) (h1 : b=c) (h2 : c=d) :
    decPerm ![a,b,c,d] 3 = Equiv.swap 3 1 := by
  have he0 : a≠d := by omega
  have he1 : b=d := by omega
  simp [decPerm, firstEqual, he0, he1]
theorem dec_3_3 (a b c d : ℕ) (h0 : a< b) (h1 : b=c) (h2 : c=d) :
    remove ![a,b,c,d] 3 ∘ decPerm ![a,b,c,d] 3 = ![a,b-1,c,d] := by
  rw [perm_3_3 a b c d h0 h1 h2]
  funext v; fin_cases v <;> simp [remove,Equiv.swap_apply_def, Function.comp_apply] <;> omega
theorem perm_4_0 (a b c d : ℕ) (h0 : a=b) (h1 : b< c) (h2 : c< d) :
    decPerm ![a,b,c,d] 0 = Equiv.swap 0 0 := by
  simp [decPerm, firstEqual]
theorem dec_4_0 (a b c d : ℕ) (h0 : a=b) (h1 : b< c) (h2 : c< d) :
    remove ![a,b,c,d] 0 ∘ decPerm ![a,b,c,d] 0 = ![a-1,b,c,d] := by
  rw [perm_4_0 a b c d h0 h1 h2]
  funext v; fin_cases v <;> simp [remove,Equiv.swap_apply_def, Function.comp_apply] <;> omega
theorem perm_4_1 (a b c d : ℕ) (h0 : a=b) (h1 : b< c) (h2 : c< d) :
    decPerm ![a,b,c,d] 1 = Equiv.swap 1 0 := by
  have he0 : a=b := by omega
  simp [decPerm, firstEqual, he0]
theorem dec_4_1 (a b c d : ℕ) (h0 : a=b) (h1 : b< c) (h2 : c< d) :
    remove ![a,b,c,d] 1 ∘ decPerm ![a,b,c,d] 1 = ![a-1,b,c,d] := by
  rw [perm_4_1 a b c d h0 h1 h2]
  funext v; fin_cases v <;> simp [remove,Equiv.swap_apply_def, Function.comp_apply] <;> omega
theorem perm_4_2 (a b c d : ℕ) (h0 : a=b) (h1 : b< c) (h2 : c< d) :
    decPerm ![a,b,c,d] 2 = Equiv.swap 2 2 := by
  have he0 : a≠c := by omega
  have he1 : b≠c := by omega
  simp [decPerm, firstEqual, he0, he1]
theorem dec_4_2 (a b c d : ℕ) (h0 : a=b) (h1 : b< c) (h2 : c< d) :
    remove ![a,b,c,d] 2 ∘ decPerm ![a,b,c,d] 2 = ![a,b,c-1,d] := by
  rw [perm_4_2 a b c d h0 h1 h2]
  funext v; fin_cases v <;> simp [remove,Equiv.swap_apply_def, Function.comp_apply] <;> omega
theorem perm_4_3 (a b c d : ℕ) (h0 : a=b) (h1 : b< c) (h2 : c< d) :
    decPerm ![a,b,c,d] 3 = Equiv.swap 3 3 := by
  have he0 : a≠d := by omega
  have he1 : b≠d := by omega
  have he2 : c≠d := by omega
  simp [decPerm, firstEqual, he0, he1, he2]
theorem dec_4_3 (a b c d : ℕ) (h0 : a=b) (h1 : b< c) (h2 : c< d) :
    remove ![a,b,c,d] 3 ∘ decPerm ![a,b,c,d] 3 = ![a,b,c,d-1] := by
  rw [perm_4_3 a b c d h0 h1 h2]
  funext v; fin_cases v <;> simp [remove,Equiv.swap_apply_def, Function.comp_apply] <;> omega
theorem perm_5_0 (a b c d : ℕ) (h0 : a=b) (h1 : b< c) (h2 : c=d) :
    decPerm ![a,b,c,d] 0 = Equiv.swap 0 0 := by
  simp [decPerm, firstEqual]
theorem dec_5_0 (a b c d : ℕ) (h0 : a=b) (h1 : b< c) (h2 : c=d) :
    remove ![a,b,c,d] 0 ∘ decPerm ![a,b,c,d] 0 = ![a-1,b,c,d] := by
  rw [perm_5_0 a b c d h0 h1 h2]
  funext v; fin_cases v <;> simp [remove,Equiv.swap_apply_def, Function.comp_apply] <;> omega
theorem perm_5_1 (a b c d : ℕ) (h0 : a=b) (h1 : b< c) (h2 : c=d) :
    decPerm ![a,b,c,d] 1 = Equiv.swap 1 0 := by
  have he0 : a=b := by omega
  simp [decPerm, firstEqual, he0]
theorem dec_5_1 (a b c d : ℕ) (h0 : a=b) (h1 : b< c) (h2 : c=d) :
    remove ![a,b,c,d] 1 ∘ decPerm ![a,b,c,d] 1 = ![a-1,b,c,d] := by
  rw [perm_5_1 a b c d h0 h1 h2]
  funext v; fin_cases v <;> simp [remove,Equiv.swap_apply_def, Function.comp_apply] <;> omega
theorem perm_5_2 (a b c d : ℕ) (h0 : a=b) (h1 : b< c) (h2 : c=d) :
    decPerm ![a,b,c,d] 2 = Equiv.swap 2 2 := by
  have he0 : a≠c := by omega
  have he1 : b≠c := by omega
  simp [decPerm, firstEqual, he0, he1]
theorem dec_5_2 (a b c d : ℕ) (h0 : a=b) (h1 : b< c) (h2 : c=d) :
    remove ![a,b,c,d] 2 ∘ decPerm ![a,b,c,d] 2 = ![a,b,c-1,d] := by
  rw [perm_5_2 a b c d h0 h1 h2]
  funext v; fin_cases v <;> simp [remove,Equiv.swap_apply_def, Function.comp_apply] <;> omega
theorem perm_5_3 (a b c d : ℕ) (h0 : a=b) (h1 : b< c) (h2 : c=d) :
    decPerm ![a,b,c,d] 3 = Equiv.swap 3 2 := by
  have he0 : a≠d := by omega
  have he1 : b≠d := by omega
  have he2 : c=d := by omega
  simp [decPerm, firstEqual, he0, he1, he2]
theorem dec_5_3 (a b c d : ℕ) (h0 : a=b) (h1 : b< c) (h2 : c=d) :
    remove ![a,b,c,d] 3 ∘ decPerm ![a,b,c,d] 3 = ![a,b,c-1,d] := by
  rw [perm_5_3 a b c d h0 h1 h2]
  funext v; fin_cases v <;> simp [remove,Equiv.swap_apply_def, Function.comp_apply] <;> omega
theorem perm_6_0 (a b c d : ℕ) (h0 : a=b) (h1 : b=c) (h2 : c< d) :
    decPerm ![a,b,c,d] 0 = Equiv.swap 0 0 := by
  simp [decPerm, firstEqual]
theorem dec_6_0 (a b c d : ℕ) (h0 : a=b) (h1 : b=c) (h2 : c< d) :
    remove ![a,b,c,d] 0 ∘ decPerm ![a,b,c,d] 0 = ![a-1,b,c,d] := by
  rw [perm_6_0 a b c d h0 h1 h2]
  funext v; fin_cases v <;> simp [remove,Equiv.swap_apply_def, Function.comp_apply] <;> omega
theorem perm_6_1 (a b c d : ℕ) (h0 : a=b) (h1 : b=c) (h2 : c< d) :
    decPerm ![a,b,c,d] 1 = Equiv.swap 1 0 := by
  have he0 : a=b := by omega
  simp [decPerm, firstEqual, he0]
theorem dec_6_1 (a b c d : ℕ) (h0 : a=b) (h1 : b=c) (h2 : c< d) :
    remove ![a,b,c,d] 1 ∘ decPerm ![a,b,c,d] 1 = ![a-1,b,c,d] := by
  rw [perm_6_1 a b c d h0 h1 h2]
  funext v; fin_cases v <;> simp [remove,Equiv.swap_apply_def, Function.comp_apply] <;> omega
theorem perm_6_2 (a b c d : ℕ) (h0 : a=b) (h1 : b=c) (h2 : c< d) :
    decPerm ![a,b,c,d] 2 = Equiv.swap 2 0 := by
  have he0 : a=c := by omega
  simp [decPerm, firstEqual, he0]
theorem dec_6_2 (a b c d : ℕ) (h0 : a=b) (h1 : b=c) (h2 : c< d) :
    remove ![a,b,c,d] 2 ∘ decPerm ![a,b,c,d] 2 = ![a-1,b,c,d] := by
  rw [perm_6_2 a b c d h0 h1 h2]
  funext v; fin_cases v <;> simp [remove,Equiv.swap_apply_def, Function.comp_apply] <;> omega
theorem perm_6_3 (a b c d : ℕ) (h0 : a=b) (h1 : b=c) (h2 : c< d) :
    decPerm ![a,b,c,d] 3 = Equiv.swap 3 3 := by
  have he0 : a≠d := by omega
  have he1 : b≠d := by omega
  have he2 : c≠d := by omega
  simp [decPerm, firstEqual, he0, he1, he2]
theorem dec_6_3 (a b c d : ℕ) (h0 : a=b) (h1 : b=c) (h2 : c< d) :
    remove ![a,b,c,d] 3 ∘ decPerm ![a,b,c,d] 3 = ![a,b,c,d-1] := by
  rw [perm_6_3 a b c d h0 h1 h2]
  funext v; fin_cases v <;> simp [remove,Equiv.swap_apply_def, Function.comp_apply] <;> omega
theorem perm_7_0 (a b c d : ℕ) (h0 : a=b) (h1 : b=c) (h2 : c=d) :
    decPerm ![a,b,c,d] 0 = Equiv.swap 0 0 := by
  simp [decPerm, firstEqual]
theorem dec_7_0 (a b c d : ℕ) (h0 : a=b) (h1 : b=c) (h2 : c=d) :
    remove ![a,b,c,d] 0 ∘ decPerm ![a,b,c,d] 0 = ![a-1,b,c,d] := by
  rw [perm_7_0 a b c d h0 h1 h2]
  funext v; fin_cases v <;> simp [remove,Equiv.swap_apply_def, Function.comp_apply] <;> omega
theorem perm_7_1 (a b c d : ℕ) (h0 : a=b) (h1 : b=c) (h2 : c=d) :
    decPerm ![a,b,c,d] 1 = Equiv.swap 1 0 := by
  have he0 : a=b := by omega
  simp [decPerm, firstEqual, he0]
theorem dec_7_1 (a b c d : ℕ) (h0 : a=b) (h1 : b=c) (h2 : c=d) :
    remove ![a,b,c,d] 1 ∘ decPerm ![a,b,c,d] 1 = ![a-1,b,c,d] := by
  rw [perm_7_1 a b c d h0 h1 h2]
  funext v; fin_cases v <;> simp [remove,Equiv.swap_apply_def, Function.comp_apply] <;> omega
theorem perm_7_2 (a b c d : ℕ) (h0 : a=b) (h1 : b=c) (h2 : c=d) :
    decPerm ![a,b,c,d] 2 = Equiv.swap 2 0 := by
  have he0 : a=c := by omega
  simp [decPerm, firstEqual, he0]
theorem dec_7_2 (a b c d : ℕ) (h0 : a=b) (h1 : b=c) (h2 : c=d) :
    remove ![a,b,c,d] 2 ∘ decPerm ![a,b,c,d] 2 = ![a-1,b,c,d] := by
  rw [perm_7_2 a b c d h0 h1 h2]
  funext v; fin_cases v <;> simp [remove,Equiv.swap_apply_def, Function.comp_apply] <;> omega
theorem perm_7_3 (a b c d : ℕ) (h0 : a=b) (h1 : b=c) (h2 : c=d) :
    decPerm ![a,b,c,d] 3 = Equiv.swap 3 0 := by
  have he0 : a=d := by omega
  simp [decPerm, firstEqual, he0]
theorem dec_7_3 (a b c d : ℕ) (h0 : a=b) (h1 : b=c) (h2 : c=d) :
    remove ![a,b,c,d] 3 ∘ decPerm ![a,b,c,d] 3 = ![a-1,b,c,d] := by
  rw [perm_7_3 a b c d h0 h1 h2]
  funext v; fin_cases v <;> simp [remove,Equiv.swap_apply_def, Function.comp_apply] <;> omega
theorem split_pos (r : Position) : ∃ a b c d : ℕ, r=![a,b,c,d] := by
  exact ⟨r 0,r 1,r 2,r 3,by funext i; fin_cases i <;> rfl⟩
end OMA.A347637.Blocks.Oracle
end

section
open OMA.S_oeis_a347637

namespace OMA.A347637.Blocks.Oracle

structure Pattern where
  ab : Bool
  bc : Bool
  cd : Bool
  zero : Bool
  deriving DecidableEq

def patterns : List Pattern :=
  [false,true].flatMap fun x => [false,true].flatMap fun y =>
    [false,true].flatMap fun z => [true,false].map fun w => ⟨x,y,z,w⟩

def pattern (r : Position) : Pattern :=
  ⟨decide (r 0=r 1),decide (r 1=r 2),decide (r 2=r 3),decide (r 0=0)⟩

def relation (v : Bool) (a b : ℕ) : Prop := if v then a=b else a< b

def fits (p : Pattern) (a b c d : ℕ) : Prop :=
  relation p.ab a b ∧ relation p.bc b c ∧ relation p.cd c d ∧ if p.zero then a=0 else 0< a

def firsts (p : Pattern) : Fin 4 → Fin 4 :=
  let u : Fin 4 := if p.ab then 0 else 1
  let v : Fin 4 := if p.bc then u else 2
  ![0,u,v,if p.cd then v else 3]

def least (b : Position) : Fin 4 := if 0< b 0 then 0 else if 0< b 1 then 1 else if 0< b 2 then 2 else 3

def hasZero (b : Position) (p : Pattern) : Bool := p.zero && decide (firsts p (least b)=0)

def rawCase (k : ℕ) (b : Position) (p : Pattern) (x : IPosition) : Prop :=
  if hasZero b p then rawNorm k b x (least b) else rawOrd k b (firsts p) x

def needed (b : Position) (p : Pattern) : Bool :=
  decide (2<(∑ i,b i)) || (decide ((∑ i,b i)=2) && !p.zero)

def law (k T : ℕ) (q : Counts) (p : Pattern) : Prop :=
  if needed q.position p then
    ∀ a b c d : ℕ, fits p a b c d → d≤ k →
      k*(q.q0+q.q1+q.q2+q.q3)+(a+b+c+d)≤ T →
      rawCase k q.position p (integers ![a,b,c,d])
  else True

theorem pattern_mem (p : Pattern) : p∈patterns := by
  rcases p with ⟨x,y,z,w⟩
  cases x <;> cases y <;> cases z <;> cases w <;> decide

theorem matches_pattern (r : Position) (ho : ordered r) :
    fits (pattern r) (r 0) (r 1) (r 2) (r 3) := by
  rcases ho with ⟨h0,h1,h2⟩
  unfold fits relation pattern
  simp only [decide_eq_true_eq]
  split_ifs <;> omega

theorem pattern_firsts (r : Position) (ho : ordered r) : firsts (pattern r)=firstEqual r := by
  obtain ⟨a,b,c,d,rfl⟩ := split_pos r
  rcases ho with ⟨h0,h1,h2⟩
  change a≤ b at h0
  change b≤ c at h1
  change c≤ d at h2
  funext i
  by_cases hab : a=b <;> by_cases hac : a=c <;> by_cases had : a=d <;>
    by_cases hbc : b=c <;> by_cases hbd : b=d <;> by_cases hcd : c=d
  all_goals first | omega | (fin_cases i <;> simp_all [firsts,pattern,firstEqual])

theorem least_pos (b : Position) (h : ∃ i,0< b i) : 0< b (least b) := by
  obtain ⟨v,hv⟩ := h
  by_cases ha : 0< b 0 <;> by_cases hb : 0< b 1 <;> by_cases hc : 0< b 2
  all_goals fin_cases v <;> simp_all [least]

theorem least_zero {b r : Position} (ho : ordered r) (hz : ∃ i,0< b i ∧ r i=0) :
    r (least b)=0 := by
  rcases ho with ⟨h0,h1,h2⟩
  obtain ⟨v,hv,he⟩ := hz
  by_cases ha : 0< b 0 <;> by_cases hb : 0< b 1 <;> by_cases hc : 0< b 2
  all_goals fin_cases v <;> simp_all [least]

theorem first_le {r : Position} (ho : ordered r) (v : Fin 4) : r 0≤ r v := by
  obtain ⟨h0,h1,h2⟩ := ho
  fin_cases v <;> simp <;> omega

theorem hasZero_iff {b r : Position} (ho : ordered r) (occ : ∃ i,0< b i) :
    hasZero b (pattern r)=true ↔ ∃ i,0< b i ∧ r i=0 := by
  simp only [hasZero,Bool.and_eq_true,pattern_firsts r ho,decide_eq_true_eq]
  simp only [pattern,decide_eq_true_eq]
  constructor
  · rintro ⟨hr,hf⟩
    have h := first_value r (least b)
    rw [hf,hr] at h
    exact ⟨least b,least_pos b occ,h.symm⟩
  · intro h
    have hz := least_zero ho h
    have hmin : r 0=0 := by have := first_le ho (least b); omega
    exact ⟨hmin,by simp [firstEqual,hmin,hz]⟩

theorem needed_iff (b r : Position) :
    needed b (pattern r)=true ↔ ¬direct b r := by
  simp [needed,direct,pattern]
  omega

theorem concrete_of_law {k T : ℕ} {q : Counts} (r : Position) (ho : ordered r)
    (cap : ∀ i,r i≤ k) (total : (∑ i,board k q.position r i)≤ T) (hd : ¬direct q.position r)
    (laws : AllCases (law k T q) patterns) :
    rawCase k q.position (pattern r) (integers r) := by
  have h := laws.get (pattern_mem (pattern r))
  rw [law,if_pos ((needed_iff q.position r).mpr hd)] at h
  have hs : k*(q.q0+q.q1+q.q2+q.q3)+(r 0+r 1+r 2+r 3)≤ T := by
    rw [show q.q0+q.q1+q.q2+q.q3=(∑ i,q.position i) by
      simp [Counts.position,Fin.sum_univ_succ]; omega, Finset.mul_sum]
    change (∑ i,k*q.position i)+(r 0+r 1+r 2+r 3)≤ T
    have hsum : r 0+r 1+r 2+r 3=∑ i,r i := by simp [Fin.sum_univ_succ]; omega
    rw [hsum, ← Finset.sum_add_distrib]
    exact total
  have he : (![r 0,r 1,r 2,r 3] : Position)=r := by funext i; fin_cases i <;> rfl
  simpa only [he] using h _ _ _ _ (matches_pattern r ho) (cap 3) hs

end OMA.A347637.Blocks.Oracle
end

section
open OMA.S_oeis_a347637

namespace OMA.A347637.Blocks

-- Choose a positive residual at every nonempty heap, including exact multiples of k.
private theorem rep (k n : ℕ) (hk : 0< k) :
    ∃ b r : ℕ, k*b+r=n ∧ r≤ k ∧ (n≠0 → 0< r) := by
  cases n with
  | zero => exact ⟨0,0,by simp,by omega,by simp⟩
  | succ n =>
    refine ⟨n/k,n%k+1,?_,?_,by omega⟩
    · have h := Nat.mod_add_div n k
      omega
    · have h := Nat.mod_lt n hk
      omega

/-- In the seven-slice anchor all physical boards have total 6k+9. For k≥9
they admit at most six blocks, even when one or more piles are exact multiples of k. -/
theorem six_of_total {k : ℕ} (hk : 9≤ k) (p : Position) (hs : (∑ i, p i) = 6*k+9) :
    ∃ b r : Position, board k b r=p ∧ (∑ i, b i)≤6 ∧ (∀ i, r i≤ k) ∧
      (∀ i, p i≠0 → 0< r i) := by
  choose b r hp hr hpos using fun i => rep k (p i) (by omega)
  refine ⟨b,r,funext hp,?_,hr,hpos⟩
  have hpSum : k*(∑ i,b i)+(∑ i,r i) = 6*k+9 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    simpa only [hp] using hs
  have hex : ∃ i, p i≠0 := by
    by_contra! h
    simp [h] at hs
  obtain ⟨v,hv⟩ := hex
  have hrSum : 0<∑ i,r i := by
    have h := hpos v hv
    fin_cases v <;> simp [Fin.sum_univ_succ] at h ⊢ <;> omega
  by_contra! h
  have hbig := Nat.mul_le_mul_left k (show 7 ≤ ∑ i,b i by omega)
  omega

end OMA.A347637.Blocks
end

section
open OMA.S_oeis_a347637

namespace OMA.A347637

private theorem wins_iff_move {k t : ℕ} {c : Position} :
    winsWithFuel k (t+1) c = true ↔ ∃ i j, i ≠ j ∧ k+1 ≤ c i ∧
      winsWithFuel k t (move k c i j) = false := by
  simp [winsWithFuel, List.any_eq_true, List.mem_finRange, and_assoc]

/-- Any losing position above the terminal range admits a two-move path
to another losing position. Both moves remove exactly one pebble. -/
theorem descend_two {k n : ℕ} (c : Position) (hs : (∑ i, c i) = n+2)
    (hn : 4*k < n+2) (hlose : nextWins k c = false) :
    ∃ e : Position, (∑ i, e i) = n ∧ nextWins k e = false := by
  have hlarge : ∃ i, k+1 ≤ c i := by
    by_contra! h
    have h₀ := h 0
    have h₁ := h 1
    have h₂ := h 2
    have h₃ := h 3
    simp [Fin.sum_univ_succ] at hs
    omega
  obtain ⟨i,hi⟩ := hlarge
  let j : Fin 4 := if i = 0 then 1 else 0
  have hij : i ≠ j := by by_cases h : i = 0 <;> simp [j,h]
  have hchild : winsWithFuel k (n+1) (move k c i j) = true := by
    by_contra! h
    have hwin := wins_iff_move.mpr ⟨i,j,hij,hi,Bool.eq_false_of_not_eq_true h⟩
    rw [nextWins, hs] at hlose
    simp [hlose] at hwin
  obtain ⟨a,b,hab,ha,hend⟩ := wins_iff_move.mp hchild
  have hsum₁ := move_total c hij hi
  have hsum₂ := move_total (move k c i j) hab ha
  have he : (∑ v, move k (move k c i j) a b v) = n := by omega
  exact ⟨_, he, by simpa [nextWins, he] using hend⟩

/-- A single losing position gives a losing position at every smaller total
of the same parity. Below the terminal threshold, distribute the pebbles
among four heaps of at most k. -/
theorem descend {k n : ℕ} (t : ℕ) (c : Position) (hs : (∑ i, c i) = n+2*t)
    (hlose : nextWins k c = false) :
    ∃ e : Position, (∑ i, e i) = n ∧ nextWins k e = false := by
  by_cases hn : n ≤ 4*k
  · exact terminal_total k n hn
  induction t generalizing c with
  | zero => exact ⟨c, by simpa using hs, hlose⟩
  | succ t ih =>
    obtain ⟨e,he,hlose'⟩ := descend_two (n:=n+2*t) c (by omega) (by omega) hlose
    exact ih e he hlose'

/-- A single family of finite seeds implies the conjecture. -/
theorem conjecture_of_seed
    (seed : ∀ k : ℕ, Odd k → 3 ≤ k → ∀ c : Position, (∑ i, c i) = 10*k+3 →
      (∀ i : Fin 4, i ≠ 0 → c i ≤ 2*k) → nextWins k c = false) :
    type_of% @OMA.S_oeis_a347637.main := by
  intro k hk hk3 m _
  rcases Nat.even_or_odd m with ⟨t,ht⟩ | ⟨t,ht⟩
  · rw [show m = 2*t by omega]
    exact even_total k t
  let M := 10*k+3
  let N := max M m
  let c : Position := fun i => if i = 0 then N else 0
  have hs : (∑ i, c i) = N := by simp [c]
  have hseed := propagate (M:=M) (k:=k) (by dsimp [M]; omega) (seed k hk hk3)
    ((N-M)/2) c
  have hlose : nextWins k c = false := by
    apply hseed
    · rw [hs]
      dsimp [N,M]
      omega
    · intro i hi
      simp [c, hi]
  exact descend ((N-m)/2) c (by rw [hs]; dsimp [N,M]; omega) hlose

end OMA.A347637
end

section
open OMA.S_oeis_a347637

namespace OMA.A347637.Phases

/-- The six descriptions of sorted side configurations in phases zero and one. -/
def tagOK (k : ℕ) (tag : Fin 6) (a b c : ℕ) : Prop :=
  match tag.val with
  | 0 => 0 < c ∧ c ≤ k
  | 1 => 0 < c ∧ b = 0
  | 2 => 0 < b ∧ b ≤ k ∧ 2 ≤ c ∧ 0 < a
  | 3 => 0 < b ∧ b ≤ k ∧ 2 ≤ c ∧ k+2 ≤ c
  | 4 => b = k+1 ∧ a = 0
  | _ => b = k+1 ∧ c = k+1 ∧ a ≤ k

def tagPhase (t : Fin 6) : ℕ := if t.val < 2 then 0 else 1

def Allowed (k e : ℕ) (p : Position) : Prop :=
  ∃ σ : LabelPerm, σ 0 = 0 ∧ p (σ 1) ≤ p (σ 2) ∧ p (σ 2) ≤ p (σ 3) ∧
    p (σ 3) ≤ 2*k ∧ p (σ 1)+p (σ 2)+p (σ 3) ≤ 4*k ∧
    ∃ tag : Fin 6, tagPhase tag = e ∧ tagOK k tag (p (σ 1)) (p (σ 2)) (p (σ 3))

def side (i : Fin 4) : ℕ := if i = 0 then 0 else 1

def Reply (k e : ℕ) (p : Position) (i j : Fin 4) : Prop :=
  ∃ u v : Fin 4, u ≠ v ∧ k+1 ≤ move k p i j u ∧
  ∃ f : ℕ, e+1 = f+side i+side u ∧ Allowed k f (move k (move k p i j) u v)

private noncomputable def perm (r : Fin 4 → Fin 4) (h : Function.Bijective r) : LabelPerm :=
  Equiv.ofBijective r h


section
variable (k r a b c : ℕ) (hk : 2 ≤ k) (hr : 2*k+2 ≤ r)
    (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ 2*k) (hs : a+b+c ≤ 4*k)
include hk hr hab hbc hc hs
section
variable (h0 : 1 ≤ c) (h1 : c ≤ k)
include h0 h1
private theorem transfer_0_1_2
    (hi : k + 1 ≤ a)
    : Reply k 0 (![r,a,b,c] : Position) 1 2 := by
  omega
private theorem transfer_0_1_3
    (hi : k + 1 ≤ a)
    : Reply k 0 (![r,a,b,c] : Position) 1 3 := by
  omega
private theorem transfer_0_1_0
    (hi : k + 1 ≤ a)
    : Reply k 0 (![r,a,b,c] : Position) 1 0 := by
  omega
private theorem transfer_0_2_1
    (hi : k + 1 ≤ b)
    : Reply k 0 (![r,a,b,c] : Position) 2 1 := by
  omega
private theorem transfer_0_2_3
    (hi : k + 1 ≤ b)
    : Reply k 0 (![r,a,b,c] : Position) 2 3 := by
  omega
private theorem transfer_0_2_0
    (hi : k + 1 ≤ b)
    : Reply k 0 (![r,a,b,c] : Position) 2 0 := by
  omega
private theorem transfer_0_3_1
    (hi : k + 1 ≤ c)
    : Reply k 0 (![r,a,b,c] : Position) 3 1 := by
  omega
private theorem transfer_0_3_2
    (hi : k + 1 ≤ c)
    : Reply k 0 (![r,a,b,c] : Position) 3 2 := by
  omega
private theorem transfer_0_3_0
    (hi : k + 1 ≤ c)
    : Reply k 0 (![r,a,b,c] : Position) 3 0 := by
  omega
private theorem transfer_0_0_1
    : Reply k 0 (![r,a,b,c] : Position) 0 1 := by
  by_cases z2 : 1 ≤ a
  · refine ⟨1,0,by decide,?_, 0,by decide,perm ![0,1,2,3] (by decide),rfl,?_,?_,?_,?_, 0,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
  · refine ⟨0,1,by decide,?_, 1,by decide,perm ![0,2,3,1] (by decide),rfl,?_,?_,?_,?_, 3,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
private theorem transfer_0_0_2
    : Reply k 0 (![r,a,b,c] : Position) 0 2 := by
  by_cases z2 : b ≤ a + 1
  · by_cases z4 : a ≤ 0
    · refine ⟨0,1,by decide,?_, 1,by decide,perm ![0,3,1,2] (by decide),rfl,?_,?_,?_,?_, 2,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
    · refine ⟨2,0,by decide,?_, 0,by decide,perm ![0,2,1,3] (by decide),rfl,?_,?_,?_,?_, 0,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
  · refine ⟨2,0,by decide,?_, 0,by decide,perm ![0,1,2,3] (by decide),rfl,?_,?_,?_,?_, 0,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
private theorem transfer_0_0_3
    : Reply k 0 (![r,a,b,c] : Position) 0 3 := by
  by_cases z2 : c ≤ b
  · by_cases z4 : c ≤ a + 1
    · refine ⟨3,0,by decide,?_, 0,by decide,perm ![0,3,1,2] (by decide),rfl,?_,?_,?_,?_, 0,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
    · refine ⟨3,0,by decide,?_, 0,by decide,perm ![0,1,3,2] (by decide),rfl,?_,?_,?_,?_, 0,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
  · by_cases z4 : a ≤ 0
    · refine ⟨3,1,by decide,?_, 0,by decide,perm ![0,2,3,1] (by decide),rfl,?_,?_,?_,?_, 0,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
    · refine ⟨3,0,by decide,?_, 0,by decide,perm ![0,1,2,3] (by decide),rfl,?_,?_,?_,?_, 0,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
end
section
variable (h0 : 1 ≤ c) (h1 : b ≤ 0)
include h0 h1
private theorem transfer_1_1_2
    (hi : k + 1 ≤ a)
    : Reply k 0 (![r,a,b,c] : Position) 1 2 := by
  omega
private theorem transfer_1_1_3
    (hi : k + 1 ≤ a)
    : Reply k 0 (![r,a,b,c] : Position) 1 3 := by
  omega
private theorem transfer_1_1_0
    (hi : k + 1 ≤ a)
    : Reply k 0 (![r,a,b,c] : Position) 1 0 := by
  omega
private theorem transfer_1_2_1
    (hi : k + 1 ≤ b)
    : Reply k 0 (![r,a,b,c] : Position) 2 1 := by
  omega
private theorem transfer_1_2_3
    (hi : k + 1 ≤ b)
    : Reply k 0 (![r,a,b,c] : Position) 2 3 := by
  omega
private theorem transfer_1_2_0
    (hi : k + 1 ≤ b)
    : Reply k 0 (![r,a,b,c] : Position) 2 0 := by
  omega
private theorem transfer_1_3_1
    (hi : k + 1 ≤ c)
    : Reply k 0 (![r,a,b,c] : Position) 3 1 := by
  refine ⟨0,2,by decide,?_, 0,by decide,perm ![0,3,1,2] (by decide),rfl,?_,?_,?_,?_, 0,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
private theorem transfer_1_3_2
    (hi : k + 1 ≤ c)
    : Reply k 0 (![r,a,b,c] : Position) 3 2 := by
  refine ⟨0,1,by decide,?_, 0,by decide,perm ![0,3,1,2] (by decide),rfl,?_,?_,?_,?_, 0,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
private theorem transfer_1_3_0
    (hi : k + 1 ≤ c)
    : Reply k 0 (![r,a,b,c] : Position) 3 0 := by
  refine ⟨0,1,by decide,?_, 0,by decide,perm ![0,2,3,1] (by decide),rfl,?_,?_,?_,?_, 0,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
private theorem transfer_1_0_1
    : Reply k 0 (![r,a,b,c] : Position) 0 1 := by
  by_cases z2 : c ≤ k
  · refine ⟨0,1,by decide,?_, 1,by decide,perm ![0,2,3,1] (by decide),rfl,?_,?_,?_,?_, 3,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
  · refine ⟨3,2,by decide,?_, 0,by decide,perm ![0,3,1,2] (by decide),rfl,?_,?_,?_,?_, 0,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
private theorem transfer_1_0_2
    : Reply k 0 (![r,a,b,c] : Position) 0 2 := by
  by_cases z2 : c ≤ k
  · refine ⟨0,1,by decide,?_, 1,by decide,perm ![0,3,1,2] (by decide),rfl,?_,?_,?_,?_, 2,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
  · refine ⟨3,1,by decide,?_, 0,by decide,perm ![0,3,1,2] (by decide),rfl,?_,?_,?_,?_, 0,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
private theorem transfer_1_0_3
    : Reply k 0 (![r,a,b,c] : Position) 0 3 := by
  by_cases z2 : c ≤ k
  · refine ⟨3,1,by decide,?_, 0,by decide,perm ![0,2,3,1] (by decide),rfl,?_,?_,?_,?_, 0,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
  · refine ⟨3,0,by decide,?_, 0,by decide,perm ![0,1,2,3] (by decide),rfl,?_,?_,?_,?_, 1,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
end
section
variable (h0 : 1 ≤ b) (h1 : b ≤ k) (h2 : 2 ≤ c) (h3 : 1 ≤ a)
include h0 h1 h2 h3
private theorem transfer_2_1_2
    (hi : k + 1 ≤ a)
    : Reply k 1 (![r,a,b,c] : Position) 1 2 := by
  omega
private theorem transfer_2_1_3
    (hi : k + 1 ≤ a)
    : Reply k 1 (![r,a,b,c] : Position) 1 3 := by
  omega
private theorem transfer_2_1_0
    (hi : k + 1 ≤ a)
    : Reply k 1 (![r,a,b,c] : Position) 1 0 := by
  omega
private theorem transfer_2_2_1
    (hi : k + 1 ≤ b)
    : Reply k 1 (![r,a,b,c] : Position) 2 1 := by
  omega
private theorem transfer_2_2_3
    (hi : k + 1 ≤ b)
    : Reply k 1 (![r,a,b,c] : Position) 2 3 := by
  omega
private theorem transfer_2_2_0
    (hi : k + 1 ≤ b)
    : Reply k 1 (![r,a,b,c] : Position) 2 0 := by
  omega
private theorem transfer_2_3_1
    (hi : k + 1 ≤ c)
    : Reply k 1 (![r,a,b,c] : Position) 3 1 := by
  by_cases z2 : c ≤ k + a
  · refine ⟨1,0,by decide,?_, 0,by decide,perm ![0,3,1,2] (by decide),rfl,?_,?_,?_,?_, 0,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
  · by_cases z4 : k + b + 1 ≤ c
    · refine ⟨1,0,by decide,?_, 0,by decide,perm ![0,1,2,3] (by decide),rfl,?_,?_,?_,?_, 0,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
    · refine ⟨1,0,by decide,?_, 0,by decide,perm ![0,1,3,2] (by decide),rfl,?_,?_,?_,?_, 0,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
private theorem transfer_2_3_2
    (hi : k + 1 ≤ c)
    : Reply k 1 (![r,a,b,c] : Position) 3 2 := by
  by_cases z2 : k + a + 1 ≤ c
  · by_cases z4 : b ≤ a + 1
    · refine ⟨2,0,by decide,?_, 0,by decide,perm ![0,2,1,3] (by decide),rfl,?_,?_,?_,?_, 0,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
    · by_cases z6 : k + b + 1 ≤ c
      · refine ⟨2,0,by decide,?_, 0,by decide,perm ![0,1,2,3] (by decide),rfl,?_,?_,?_,?_, 0,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
      · refine ⟨2,0,by decide,?_, 0,by decide,perm ![0,1,3,2] (by decide),rfl,?_,?_,?_,?_, 0,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
  · by_cases z4 : a + 1 ≤ b
    · refine ⟨2,0,by decide,?_, 0,by decide,perm ![0,3,1,2] (by decide),rfl,?_,?_,?_,?_, 0,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
    · refine ⟨2,0,by decide,?_, 0,by decide,perm ![0,3,2,1] (by decide),rfl,?_,?_,?_,?_, 0,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
private theorem transfer_2_3_0
    (hi : k + 1 ≤ c)
    : Reply k 1 (![r,a,b,c] : Position) 3 0 := by
  refine ⟨0,3,by decide,?_, 1,by decide,perm ![0,1,2,3] (by decide),rfl,?_,?_,?_,?_, 2,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
private theorem transfer_2_0_1
    : Reply k 1 (![r,a,b,c] : Position) 0 1 := by
  by_cases z2 : c ≤ k + a
  · by_cases z4 : k + 1 ≤ c
    · by_cases z6 : 2 ≤ a
      · refine ⟨1,0,by decide,?_, 1,by decide,perm ![0,1,2,3] (by decide),rfl,?_,?_,?_,?_, 2,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
      · refine ⟨1,2,by decide,?_, 1,by decide,perm ![0,1,3,2] (by decide),rfl,?_,?_,?_,?_, 4,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
    · refine ⟨1,3,by decide,?_, 1,by decide,perm ![0,1,2,3] (by decide),rfl,?_,?_,?_,?_, 3,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
  · refine ⟨1,0,by decide,?_, 1,by decide,perm ![0,1,2,3] (by decide),rfl,?_,?_,?_,?_, 3,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
private theorem transfer_2_0_2
    : Reply k 1 (![r,a,b,c] : Position) 0 2 := by
  by_cases z2 : a + 1 ≤ b
  · refine ⟨2,0,by decide,?_, 1,by decide,perm ![0,1,2,3] (by decide),rfl,?_,?_,?_,?_, 2,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
  · by_cases z4 : b ≤ 1
    · by_cases z6 : k + 1 ≤ c
      · refine ⟨2,1,by decide,?_, 1,by decide,perm ![0,2,1,3] (by decide),rfl,?_,?_,?_,?_, 4,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
      · refine ⟨2,3,by decide,?_, 1,by decide,perm ![0,2,1,3] (by decide),rfl,?_,?_,?_,?_, 3,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
    · refine ⟨2,0,by decide,?_, 1,by decide,perm ![0,2,1,3] (by decide),rfl,?_,?_,?_,?_, 2,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
private theorem transfer_2_0_3
    : Reply k 1 (![r,a,b,c] : Position) 0 3 := by
  by_cases z2 : c ≤ b + 1
  · refine ⟨3,1,by decide,?_, 1,by decide,perm ![0,3,2,1] (by decide),rfl,?_,?_,?_,?_, 2,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
  · refine ⟨3,0,by decide,?_, 1,by decide,perm ![0,1,2,3] (by decide),rfl,?_,?_,?_,?_, 2,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
end
section
variable (h0 : 1 ≤ b) (h1 : b ≤ k) (h2 : 2 ≤ c) (h3 : k + 2 ≤ c)
include h0 h1 h2 h3
private theorem transfer_3_1_2
    (hi : k + 1 ≤ a)
    : Reply k 1 (![r,a,b,c] : Position) 1 2 := by
  omega
private theorem transfer_3_1_3
    (hi : k + 1 ≤ a)
    : Reply k 1 (![r,a,b,c] : Position) 1 3 := by
  omega
private theorem transfer_3_1_0
    (hi : k + 1 ≤ a)
    : Reply k 1 (![r,a,b,c] : Position) 1 0 := by
  omega
private theorem transfer_3_2_1
    (hi : k + 1 ≤ b)
    : Reply k 1 (![r,a,b,c] : Position) 2 1 := by
  omega
private theorem transfer_3_2_3
    (hi : k + 1 ≤ b)
    : Reply k 1 (![r,a,b,c] : Position) 2 3 := by
  omega
private theorem transfer_3_2_0
    (hi : k + 1 ≤ b)
    : Reply k 1 (![r,a,b,c] : Position) 2 0 := by
  omega
private theorem transfer_3_3_1
    (hi : k + 1 ≤ c)
    : Reply k 1 (![r,a,b,c] : Position) 3 1 := by
  by_cases z2 : 1 ≤ a
  · by_cases z4 : c ≤ k + a
    · refine ⟨1,0,by decide,?_, 0,by decide,perm ![0,3,1,2] (by decide),rfl,?_,?_,?_,?_, 0,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
    · by_cases z6 : k + b + 1 ≤ c
      · refine ⟨1,0,by decide,?_, 0,by decide,perm ![0,1,2,3] (by decide),rfl,?_,?_,?_,?_, 0,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
      · refine ⟨1,0,by decide,?_, 0,by decide,perm ![0,1,3,2] (by decide),rfl,?_,?_,?_,?_, 0,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
  · refine ⟨0,2,by decide,?_, 1,by decide,perm ![0,3,1,2] (by decide),rfl,?_,?_,?_,?_, 2,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
private theorem transfer_3_3_2
    (hi : k + 1 ≤ c)
    : Reply k 1 (![r,a,b,c] : Position) 3 2 := by
  by_cases z2 : c ≤ k + a + 1
  · by_cases z4 : a + 1 ≤ b
    · refine ⟨2,0,by decide,?_, 0,by decide,perm ![0,3,1,2] (by decide),rfl,?_,?_,?_,?_, 0,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
    · by_cases z6 : k + b ≤ c
      · refine ⟨2,0,by decide,?_, 0,by decide,perm ![0,2,3,1] (by decide),rfl,?_,?_,?_,?_, 0,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
      · refine ⟨2,0,by decide,?_, 0,by decide,perm ![0,3,2,1] (by decide),rfl,?_,?_,?_,?_, 0,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
  · by_cases z4 : k + b + 1 ≤ c
    · by_cases z6 : b ≤ a + 1
      · refine ⟨2,0,by decide,?_, 0,by decide,perm ![0,2,1,3] (by decide),rfl,?_,?_,?_,?_, 0,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
      · refine ⟨2,0,by decide,?_, 0,by decide,perm ![0,1,2,3] (by decide),rfl,?_,?_,?_,?_, 0,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
    · refine ⟨2,0,by decide,?_, 0,by decide,perm ![0,1,3,2] (by decide),rfl,?_,?_,?_,?_, 0,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
private theorem transfer_3_3_0
    (hi : k + 1 ≤ c)
    : Reply k 1 (![r,a,b,c] : Position) 3 0 := by
  by_cases z2 : k + b + 1 ≤ c
  · refine ⟨0,1,by decide,?_, 1,by decide,perm ![0,2,3,1] (by decide),rfl,?_,?_,?_,?_, 2,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
  · refine ⟨0,1,by decide,?_, 1,by decide,perm ![0,3,2,1] (by decide),rfl,?_,?_,?_,?_, 2,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
private theorem transfer_3_0_1
    : Reply k 1 (![r,a,b,c] : Position) 0 1 := by
  by_cases z2 : c ≤ k + b
  · refine ⟨3,0,by decide,?_, 1,by decide,perm ![0,3,2,1] (by decide),rfl,?_,?_,?_,?_, 2,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
  · refine ⟨3,0,by decide,?_, 1,by decide,perm ![0,2,3,1] (by decide),rfl,?_,?_,?_,?_, 2,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
private theorem transfer_3_0_2
    : Reply k 1 (![r,a,b,c] : Position) 0 2 := by
  by_cases z2 : b ≤ a + 1
  · by_cases z4 : a ≤ 0
    · refine ⟨2,1,by decide,?_, 1,by decide,perm ![0,2,1,3] (by decide),rfl,?_,?_,?_,?_, 3,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
    · refine ⟨2,0,by decide,?_, 1,by decide,perm ![0,2,1,3] (by decide),rfl,?_,?_,?_,?_, 3,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
  · refine ⟨2,0,by decide,?_, 1,by decide,perm ![0,1,2,3] (by decide),rfl,?_,?_,?_,?_, 3,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
private theorem transfer_3_0_3
    : Reply k 1 (![r,a,b,c] : Position) 0 3 := by
  by_cases z2 : a ≤ 0
  · refine ⟨3,1,by decide,?_, 1,by decide,perm ![0,2,1,3] (by decide),rfl,?_,?_,?_,?_, 2,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
  · refine ⟨3,0,by decide,?_, 1,by decide,perm ![0,1,2,3] (by decide),rfl,?_,?_,?_,?_, 2,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
end
section
variable (h0 : k + 1 ≤ b) (h1 : b ≤ k + 1) (h2 : a ≤ 0)
include h0 h1 h2
private theorem transfer_4_1_2
    (hi : k + 1 ≤ a)
    : Reply k 1 (![r,a,b,c] : Position) 1 2 := by
  omega
private theorem transfer_4_1_3
    (hi : k + 1 ≤ a)
    : Reply k 1 (![r,a,b,c] : Position) 1 3 := by
  omega
private theorem transfer_4_1_0
    (hi : k + 1 ≤ a)
    : Reply k 1 (![r,a,b,c] : Position) 1 0 := by
  omega
private theorem transfer_4_2_1
    (hi : k + 1 ≤ b)
    : Reply k 1 (![r,a,b,c] : Position) 2 1 := by
  refine ⟨3,2,by decide,?_, 0,by decide,perm ![0,3,1,2] (by decide),rfl,?_,?_,?_,?_, 0,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
private theorem transfer_4_2_3
    (hi : k + 1 ≤ b)
    : Reply k 1 (![r,a,b,c] : Position) 2 3 := by
  refine ⟨3,0,by decide,?_, 0,by decide,perm ![0,1,2,3] (by decide),rfl,?_,?_,?_,?_, 1,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
private theorem transfer_4_2_0
    (hi : k + 1 ≤ b)
    : Reply k 1 (![r,a,b,c] : Position) 2 0 := by
  refine ⟨3,1,by decide,?_, 0,by decide,perm ![0,2,3,1] (by decide),rfl,?_,?_,?_,?_, 0,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
private theorem transfer_4_3_1
    (hi : k + 1 ≤ c)
    : Reply k 1 (![r,a,b,c] : Position) 3 1 := by
  refine ⟨2,0,by decide,?_, 0,by decide,perm ![0,2,3,1] (by decide),rfl,?_,?_,?_,?_, 0,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
private theorem transfer_4_3_2
    (hi : k + 1 ≤ c)
    : Reply k 1 (![r,a,b,c] : Position) 3 2 := by
  refine ⟨2,1,by decide,?_, 0,by decide,perm ![0,3,1,2] (by decide),rfl,?_,?_,?_,?_, 0,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
private theorem transfer_4_3_0
    (hi : k + 1 ≤ c)
    : Reply k 1 (![r,a,b,c] : Position) 3 0 := by
  refine ⟨2,1,by decide,?_, 0,by decide,perm ![0,2,3,1] (by decide),rfl,?_,?_,?_,?_, 0,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
private theorem transfer_4_0_1
    : Reply k 1 (![r,a,b,c] : Position) 0 1 := by
  by_cases z2 : k + 2 ≤ c
  · refine ⟨2,0,by decide,?_, 1,by decide,perm ![0,2,1,3] (by decide),rfl,?_,?_,?_,?_, 3,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
  · refine ⟨2,1,by decide,?_, 1,by decide,perm ![0,2,3,1] (by decide),rfl,?_,?_,?_,?_, 4,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
private theorem transfer_4_0_2
    : Reply k 1 (![r,a,b,c] : Position) 0 2 := by
  refine ⟨2,1,by decide,?_, 1,by decide,perm ![0,1,2,3] (by decide),rfl,?_,?_,?_,?_, 2,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
private theorem transfer_4_0_3
    : Reply k 1 (![r,a,b,c] : Position) 0 3 := by
  by_cases z2 : c ≤ b
  · refine ⟨3,1,by decide,?_, 1,by decide,perm ![0,1,3,2] (by decide),rfl,?_,?_,?_,?_, 2,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
  · refine ⟨3,0,by decide,?_, 1,by decide,perm ![0,1,2,3] (by decide),rfl,?_,?_,?_,?_, 4,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
end
section
variable (h0 : k + 1 ≤ b) (h1 : b ≤ k + 1) (h2 : k + 1 ≤ c) (h3 : c ≤ k + 1) (h4 : a ≤ k)
include h0 h1 h2 h3 h4
private theorem transfer_5_1_2
    (hi : k + 1 ≤ a)
    : Reply k 1 (![r,a,b,c] : Position) 1 2 := by
  omega
private theorem transfer_5_1_3
    (hi : k + 1 ≤ a)
    : Reply k 1 (![r,a,b,c] : Position) 1 3 := by
  omega
private theorem transfer_5_1_0
    (hi : k + 1 ≤ a)
    : Reply k 1 (![r,a,b,c] : Position) 1 0 := by
  omega
private theorem transfer_5_2_1
    (hi : k + 1 ≤ b)
    : Reply k 1 (![r,a,b,c] : Position) 2 1 := by
  refine ⟨3,0,by decide,?_, 0,by decide,perm ![0,2,3,1] (by decide),rfl,?_,?_,?_,?_, 1,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
private theorem transfer_5_2_3
    (hi : k + 1 ≤ b)
    : Reply k 1 (![r,a,b,c] : Position) 2 3 := by
  refine ⟨3,2,by decide,?_, 0,by decide,perm ![0,1,2,3] (by decide),rfl,?_,?_,?_,?_, 0,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
private theorem transfer_5_2_0
    (hi : k + 1 ≤ b)
    : Reply k 1 (![r,a,b,c] : Position) 2 0 := by
  refine ⟨3,1,by decide,?_, 0,by decide,perm ![0,2,3,1] (by decide),rfl,?_,?_,?_,?_, 1,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
private theorem transfer_5_3_1
    (hi : k + 1 ≤ c)
    : Reply k 1 (![r,a,b,c] : Position) 3 1 := by
  refine ⟨2,0,by decide,?_, 0,by decide,perm ![0,2,3,1] (by decide),rfl,?_,?_,?_,?_, 1,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
private theorem transfer_5_3_2
    (hi : k + 1 ≤ c)
    : Reply k 1 (![r,a,b,c] : Position) 3 2 := by
  refine ⟨2,3,by decide,?_, 0,by decide,perm ![0,1,2,3] (by decide),rfl,?_,?_,?_,?_, 0,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
private theorem transfer_5_3_0
    (hi : k + 1 ≤ c)
    : Reply k 1 (![r,a,b,c] : Position) 3 0 := by
  refine ⟨2,1,by decide,?_, 0,by decide,perm ![0,2,3,1] (by decide),rfl,?_,?_,?_,?_, 1,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
private theorem transfer_5_0_1
    : Reply k 1 (![r,a,b,c] : Position) 0 1 := by
  by_cases z2 : 1 ≤ a
  · refine ⟨1,0,by decide,?_, 1,by decide,perm ![0,1,2,3] (by decide),rfl,?_,?_,?_,?_, 5,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
  · refine ⟨2,1,by decide,?_, 1,by decide,perm ![0,2,3,1] (by decide),rfl,?_,?_,?_,?_, 4,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
private theorem transfer_5_0_2
    : Reply k 1 (![r,a,b,c] : Position) 0 2 := by
  by_cases z2 : k + a + 1 ≤ b
  · refine ⟨2,1,by decide,?_, 1,by decide,perm ![0,1,2,3] (by decide),rfl,?_,?_,?_,?_, 2,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
  · refine ⟨2,0,by decide,?_, 1,by decide,perm ![0,1,2,3] (by decide),rfl,?_,?_,?_,?_, 2,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
private theorem transfer_5_0_3
    : Reply k 1 (![r,a,b,c] : Position) 0 3 := by
  by_cases z2 : a ≤ 0
  · refine ⟨3,1,by decide,?_, 1,by decide,perm ![0,1,3,2] (by decide),rfl,?_,?_,?_,?_, 2,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega
  · refine ⟨3,0,by decide,?_, 1,by decide,perm ![0,1,3,2] (by decide),rfl,?_,?_,?_,?_, 2,by decide,?_⟩ <;> simp [tagOK, perm, Equiv.ofBijective, move] <;> omega

set_option maxHeartbeats 800000 in
end
end
theorem canonical {k r a b c : ℕ} (hk : 2 ≤ k) (hr : 2*k+2 ≤ r)
    (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ 2*k) (hs : a+b+c ≤ 4*k)
    (tag : Fin 6) (ht : tagOK k tag a b c) (i j : Fin 4)
    (hne : i ≠ j) (hi : k+1 ≤ (![r,a,b,c] : Position) i) :
    Reply k (tagPhase tag) (![r,a,b,c] : Position) i j := by
  fin_cases tag
  · simp [tagOK] at ht
    fin_cases i <;> fin_cases j <;> simp at hi
    · exact (hne rfl).elim
    · apply transfer_0_0_1 <;> first | assumption | omega
    · apply transfer_0_0_2 <;> first | assumption | omega
    · apply transfer_0_0_3 <;> first | assumption | omega
    · apply transfer_0_1_0 <;> first | assumption | omega
    · exact (hne rfl).elim
    · apply transfer_0_1_2 <;> first | assumption | omega
    · apply transfer_0_1_3 <;> first | assumption | omega
    · apply transfer_0_2_0 <;> first | assumption | omega
    · apply transfer_0_2_1 <;> first | assumption | omega
    · exact (hne rfl).elim
    · apply transfer_0_2_3 <;> first | assumption | omega
    · apply transfer_0_3_0 <;> first | assumption | omega
    · apply transfer_0_3_1 <;> first | assumption | omega
    · apply transfer_0_3_2 <;> first | assumption | omega
    · exact (hne rfl).elim
  · simp [tagOK] at ht
    fin_cases i <;> fin_cases j <;> simp at hi
    · exact (hne rfl).elim
    · apply transfer_1_0_1 <;> first | assumption | omega
    · apply transfer_1_0_2 <;> first | assumption | omega
    · apply transfer_1_0_3 <;> first | assumption | omega
    · apply transfer_1_1_0 <;> first | assumption | omega
    · exact (hne rfl).elim
    · apply transfer_1_1_2 <;> first | assumption | omega
    · apply transfer_1_1_3 <;> first | assumption | omega
    · apply transfer_1_2_0 <;> first | assumption | omega
    · apply transfer_1_2_1 <;> first | assumption | omega
    · exact (hne rfl).elim
    · apply transfer_1_2_3 <;> first | assumption | omega
    · apply transfer_1_3_0 <;> first | assumption | omega
    · apply transfer_1_3_1 <;> first | assumption | omega
    · apply transfer_1_3_2 <;> first | assumption | omega
    · exact (hne rfl).elim
  · simp [tagOK] at ht
    fin_cases i <;> fin_cases j <;> simp at hi
    · exact (hne rfl).elim
    · apply transfer_2_0_1 <;> first | assumption | omega
    · apply transfer_2_0_2 <;> first | assumption | omega
    · apply transfer_2_0_3 <;> first | assumption | omega
    · apply transfer_2_1_0 <;> first | assumption | omega
    · exact (hne rfl).elim
    · apply transfer_2_1_2 <;> first | assumption | omega
    · apply transfer_2_1_3 <;> first | assumption | omega
    · apply transfer_2_2_0 <;> first | assumption | omega
    · apply transfer_2_2_1 <;> first | assumption | omega
    · exact (hne rfl).elim
    · apply transfer_2_2_3 <;> first | assumption | omega
    · apply transfer_2_3_0 <;> first | assumption | omega
    · apply transfer_2_3_1 <;> first | assumption | omega
    · apply transfer_2_3_2 <;> first | assumption | omega
    · exact (hne rfl).elim
  · simp [tagOK] at ht
    fin_cases i <;> fin_cases j <;> simp at hi
    · exact (hne rfl).elim
    · apply transfer_3_0_1 <;> first | assumption | omega
    · apply transfer_3_0_2 <;> first | assumption | omega
    · apply transfer_3_0_3 <;> first | assumption | omega
    · apply transfer_3_1_0 <;> first | assumption | omega
    · exact (hne rfl).elim
    · apply transfer_3_1_2 <;> first | assumption | omega
    · apply transfer_3_1_3 <;> first | assumption | omega
    · apply transfer_3_2_0 <;> first | assumption | omega
    · apply transfer_3_2_1 <;> first | assumption | omega
    · exact (hne rfl).elim
    · apply transfer_3_2_3 <;> first | assumption | omega
    · apply transfer_3_3_0 <;> first | assumption | omega
    · apply transfer_3_3_1 <;> first | assumption | omega
    · apply transfer_3_3_2 <;> first | assumption | omega
    · exact (hne rfl).elim
  · simp [tagOK] at ht
    fin_cases i <;> fin_cases j <;> simp at hi
    · exact (hne rfl).elim
    · apply transfer_4_0_1 <;> first | assumption | omega
    · apply transfer_4_0_2 <;> first | assumption | omega
    · apply transfer_4_0_3 <;> first | assumption | omega
    · apply transfer_4_1_0 <;> first | assumption | omega
    · exact (hne rfl).elim
    · apply transfer_4_1_2 <;> first | assumption | omega
    · apply transfer_4_1_3 <;> first | assumption | omega
    · apply transfer_4_2_0 <;> first | assumption | omega
    · apply transfer_4_2_1 <;> first | assumption | omega
    · exact (hne rfl).elim
    · apply transfer_4_2_3 <;> first | assumption | omega
    · apply transfer_4_3_0 <;> first | assumption | omega
    · apply transfer_4_3_1 <;> first | assumption | omega
    · apply transfer_4_3_2 <;> first | assumption | omega
    · exact (hne rfl).elim
  · simp [tagOK] at ht
    fin_cases i <;> fin_cases j <;> simp at hi
    · exact (hne rfl).elim
    · apply transfer_5_0_1 <;> first | assumption | omega
    · apply transfer_5_0_2 <;> first | assumption | omega
    · apply transfer_5_0_3 <;> first | assumption | omega
    · apply transfer_5_1_0 <;> first | assumption | omega
    · exact (hne rfl).elim
    · apply transfer_5_1_2 <;> first | assumption | omega
    · apply transfer_5_1_3 <;> first | assumption | omega
    · apply transfer_5_2_0 <;> first | assumption | omega
    · apply transfer_5_2_1 <;> first | assumption | omega
    · exact (hne rfl).elim
    · apply transfer_5_2_3 <;> first | assumption | omega
    · apply transfer_5_3_0 <;> first | assumption | omega
    · apply transfer_5_3_1 <;> first | assumption | omega
    · apply transfer_5_3_2 <;> first | assumption | omega
    · exact (hne rfl).elim

end OMA.A347637.Phases
end

section
open OMA.S_oeis_a347637
namespace OMA.A347637.Phases
private theorem side_perm (σ : LabelPerm) (h0 : σ 0 = 0) (i : Fin 4) :
    side (σ i) = side i := by
  have he : σ i = 0 ↔ i = 0 := by rw [← h0, σ.injective.eq_iff, h0]
  simp [side, he]

theorem reply {k e : ℕ} {p : Position} (hk : 2 ≤ k) (hr : 2*k+2 ≤ p 0)
    (h : Allowed k e p) (i j : Fin 4) (hne : i ≠ j) (hi : k+1 ≤ p i) :
    Reply k e p i j := by
  obtain ⟨σ,h0,hab,hbc,hc,hs,tag,he,ht⟩ := h
  subst e
  let q := p ∘ σ
  have hq : q = ![p 0,p (σ 1),p (σ 2),p (σ 3)] := by
    funext v; fin_cases v <;> simp [q,h0]
  have hne' : σ.symm i ≠ σ.symm j := σ.symm.injective.ne hne
  have hi' : k+1 ≤ q (σ.symm i) := by simpa [q] using hi
  rw [hq] at hi'
  have hh := canonical hk hr hab hbc hc hs tag ht (σ.symm i) (σ.symm j) hne' hi'
  rw [← hq] at hh
  obtain ⟨u,v,hn,hu,f,hf,τ,ht₀,hrest⟩ := hh
  have hmove : move k q (σ.symm i) (σ.symm j) = move k p i j ∘ σ := by
    simpa [q] using relabel_move k p σ (σ.symm i) (σ.symm j)
  rw [hmove] at hu hrest
  rw [relabel_move] at hrest
  refine ⟨σ u,σ v,σ.injective.ne hn,hu,f,?_,τ.trans σ,by simp [ht₀,h0],?_⟩
  · have hs₁ := side_perm σ h0 (σ.symm i)
    have hs₂ := side_perm σ h0 u
    simpa [hs₂, ← hs₁] using hf
  · exact hrest

end OMA.A347637.Phases
end

section
open OMA.S_oeis_a347637

namespace OMA.A347637.Phases

def S (p : Position) : ℕ := p 1+p 2+p 3

/-- The side sum in the current phase is t+4+e modulo k. -/
def Phase (k t e : ℕ) (p : Position) : Prop :=
  ∃ q : ℤ, (S p : ℤ) = t+4+(e : ℤ)+(k : ℤ)*q

private theorem sideSum_perm (p : Position) (σ : LabelPerm) (h0 : σ 0 = 0) :
    p (σ 1)+p (σ 2)+p (σ 3) = S p := by
  have h := relabel_total p σ
  simp [Fin.sum_univ_succ, Function.comp_apply, h0] at h
  unfold S
  omega

private theorem move_balance {k : ℕ} {p : Position} {i j : Fin 4}
    (hne : i ≠ j) (hi : k+1 ≤ p i) :
    (S (move k p i j) : ℤ) = (S p : ℤ) - (side i : ℤ) +
      (k : ℤ)*((side j : ℤ)-(side i : ℤ)) := by
  fin_cases i <;> fin_cases j <;> simp_all [S,move,side] <;> omega

private theorem next_phase {k t e f : ℕ} {p : Position} {i j u v : Fin 4}
    (h : Phase k (t+1) e p) (hf : e+1 = f+side i+side u)
    (hne : i ≠ j) (hi : k+1 ≤ p i) (hn : u ≠ v) (hu : k+1 ≤ move k p i j u) :
    Phase k t f (move k (move k p i j) u v) := by
  obtain ⟨q,hq⟩ := h
  refine ⟨q+(side j : ℤ)-(side i : ℤ)+(side v : ℤ)-(side u : ℤ), ?_⟩
  rw [move_balance hn hu, move_balance hne hi, hq]
  push_cast
  have hf' : (e : ℤ)+1 = f+(side i : ℤ)+(side u : ℤ) := by exact_mod_cast hf
  linear_combination hf'

private theorem winning {k n : ℕ} {p : Position} :
    winsWithFuel k (n+1) p = true ↔ ∃ i j, i ≠ j ∧ k+1 ≤ p i ∧
      winsWithFuel k n (move k p i j) = false := by
  simp [winsWithFuel, List.any_eq_true, List.mem_finRange, and_assoc]

theorem propagate {k : ℕ} (hk : 2 ≤ k)
    (seed : ∀ e p, (∑ i, p i) = 6*k+9 → Allowed k e p → Phase k 0 e p →
      nextWins k p = false) (t : ℕ) {e : ℕ} {p : Position}
    (hs : (∑ i, p i) = 6*k+9+2*t) (ha : Allowed k e p) (hp : Phase k t e p) :
    nextWins k p = false := by
  induction t generalizing e p with
  | zero => exact seed e p (by simpa using hs) ha hp
  | succ t ih =>
    have ha₀ := ha
    obtain ⟨σ,h0,_,_,_,hcap,_⟩ := ha₀
    rw [sideSum_perm p σ h0] at hcap
    have hmain : 2*k+2 ≤ p 0 := by
      simp [Fin.sum_univ_succ] at hs
      unfold S at hcap
      omega
    have hsum : (∑ i, p i) = (6*k+9+2*t+1)+1 := by omega
    rw [nextWins,hsum]
    by_contra! h
    obtain ⟨i,j,hne,hi,hlose⟩ := winning.mp (Bool.eq_true_of_not_eq_false h)
    obtain ⟨u,v,hn,hu,f,hf,hal⟩ := reply hk hmain ha i j hne hi
    have ht₁ := move_total p hne hi
    have ht₂ := move_total (move k p i j) hn hu
    have hs' : (∑ w, move k (move k p i j) u v w) = 6*k+9+2*t := by omega
    have hl := ih hs' hal (next_phase hp hf hne hi hn hu)
    rw [nextWins,hs'] at hl
    have hw := winning.mpr ⟨u,v,hn,hu,hl⟩
    rw [hlose] at hw
    contradiction

/-- A single quadratically sized seed settles all totals for each k. -/
theorem all_totals {k : ℕ} (hk : 7 ≤ k)
    (seed : ∀ e p, (∑ i, p i) = 6*k+9 → Allowed k e p → Phase k 0 e p →
      nextWins k p = false) (m : ℕ) :
    ∃ p : Position, (∑ i, p i) = m ∧ nextWins k p = false := by
  rcases Nat.even_or_odd m with ⟨v,hv⟩ | ⟨v,hv⟩
  · rw [show m=2*v by omega]
    exact even_total k v
  let t := k*(m+3)-3
  have hm : m+3 ≤ k*(m+3) := Nat.le_mul_of_pos_left _ (by omega)
  have he : t+3 = k*(m+3) := by unfold t; omega
  let p : Position := ![6*k+8+2*t,0,0,1]
  have hs : (∑ i, p i) = 6*k+9+2*t := by simp [p,Fin.sum_univ_succ]; omega
  have ha : Allowed k 0 p := by
    refine ⟨Equiv.refl _, rfl, ?_, ?_, ?_, ?_, 0,rfl, ?_⟩ <;> simp [p,tagOK] <;> omega
  have hp : Phase k t 0 p := by
    refine ⟨-((m : ℤ)+3),?_⟩
    have he' : (t : ℤ)+3 = (k : ℤ)*((m : ℤ)+3) := by exact_mod_cast he
    simp [S,p]
    linear_combination -he'
  have hl := propagate (by omega : 2 ≤ k) seed t hs ha hp
  apply descend ((6*k+9+2*t-m)/2) p _ hl
  rw [hs]
  omega

end OMA.A347637.Phases
end

section
namespace OMA.A347637

/-- In either phase the allowed side sums form three or four exact slices,
starting at 4+e and spaced k apart. -/
theorem phase_slices {k e s : ℕ} (hk : 7 ≤ k) (he : e ≤ 1) (hs : s ≤ (3+e)*k) :
    (∃ q : ℤ, (s : ℤ) = 4+(e : ℤ)+(k : ℤ)*q) ↔
    ∃ l : ℕ, l ≤ 2+e ∧ s = l*k+4+e := by
  constructor
  · rintro ⟨q,hq⟩
    have hk' : (0 : ℤ) ≤ k := by omega
    have hq0 : 0 ≤ q := by
      by_contra! hn
      have h1 : q ≤ -1 := by omega
      have h2 := Int.mul_le_mul_of_nonneg_left h1 hk'
      simp at h2
      omega
    have hqSmall : q ≤ 2+(e : ℤ) := by
      by_contra! hn
      have hlo : 3+(e : ℤ) ≤ q := by omega
      have hmul := Int.mul_le_mul_of_nonneg_left hlo hk'
      have hs' : (s : ℤ) ≤ (3+(e : ℤ))*(k : ℤ) := by exact_mod_cast hs
      rw [mul_comm (3+(e : ℤ)) (k : ℤ)] at hs'
      omega
    refine ⟨q.toNat, by omega, ?_⟩
    have heq : (s : ℤ) = (q.toNat : ℤ)*(k : ℤ)+4+(e : ℤ) := by
      rw [Int.toNat_of_nonneg hq0,mul_comm q (k : ℤ)]
      omega
    exact_mod_cast heq
  · rintro ⟨l,_,rfl⟩
    refine ⟨l,?_⟩
    push_cast
    rw [mul_comm (l : ℤ) (k : ℤ)]
    omega

end OMA.A347637
end

section
open OMA.S_oeis_a347637

namespace OMA.A347637.Phases

/-- It suffices to check three possible side sums in phase zero and four in
phase one. In each slice, the three sides are already sorted. -/
theorem of_seven_slices {k : ℕ} (hk : 7 ≤ k)
    (seed : ∀ (tag : Fin 6) (a b c l : ℕ), a ≤ b → b ≤ c → c ≤ 2*k →
      a+b+c ≤ 4*k → tagOK k tag a b c → l ≤ 2+tagPhase tag →
      a+b+c = l*k+4+tagPhase tag →
      nextWins k (![6*k+9-(a+b+c),a,b,c] : Position) = false)
    (m : ℕ) : ∃ p : Position, (∑ i, p i) = m ∧ nextWins k p = false := by
  apply all_totals hk _ m
  intro e p ht ha hp
  obtain ⟨σ,h0,hab,hbc,hcap,htot,tag,he,hclass⟩ := ha
  subst e
  let a := p (σ 1)
  let b := p (σ 2)
  let c := p (σ 3)
  have hsum : a+b+c=S p := by
    have h := relabel_total p σ
    simp [Fin.sum_univ_succ, Function.comp_apply, h0] at h
    dsimp [a,b,c,S]
    omega
  have hp' : ∃ q : ℤ, ((a+b+c : ℕ) : ℤ) = 4+(tagPhase tag : ℤ)+(k : ℤ)*q := by
    rw [hsum]
    simpa [Phase] using hp
  have hphase : tagPhase tag ≤ 1 := by fin_cases tag <;> decide
  have hbound : a+b+c ≤ (3+tagPhase tag)*k := by
    change tagOK k tag a b c at hclass
    change a ≤ b at hab
    change b ≤ c at hbc
    change c ≤ 2*k at hcap
    change a+b+c ≤ 4*k at htot
    fin_cases tag <;> simp [tagOK,tagPhase] at hclass ⊢ <;> omega
  obtain ⟨l,hl,hsl⟩ := (phase_slices hk hphase hbound).mp hp'
  have hloss := seed tag a b c l hab hbc hcap htot hclass hl hsl
  have ht' : p 0+a+b+c = 6*k+9 := by
    simp [Fin.sum_univ_succ] at ht
    unfold S at hsum
    omega
  have heq : p ∘ σ = ![6*k+9-(a+b+c),a,b,c] := by
    funext v; fin_cases v <;> simp [h0] <;> omega
  rw [← relabel_outcome k p σ,heq]
  exact hloss

end OMA.A347637.Phases
end

section
open OMA.S_oeis_a347637

namespace OMA.A347637.Blocks

/-- All six seed shapes and all seven side sums of the phase argument. -/
def anchorSide (k x y z : ℕ) : Prop :=
  x ≤ y ∧ y ≤ z ∧ z ≤ 2*k ∧ x+y+z ≤ 4*k ∧
  ∃ (tag : Fin 6) (l : ℕ), Phases.tagOK k tag x y z ∧
    l ≤ 2+Phases.tagPhase tag ∧ x+y+z = l*k+4+Phases.tagPhase tag

/-- Choose any three heaps as the sorted sides, the fourth is the reservoir. -/
def anchor (k : ℕ) (p : Position) : Prop :=
  ∃ i j l : Fin 4, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ anchorSide k (p i) (p j) (p l)

/-- For a physically ordered position these are the four guards used in the
arithmetic certificates, indexed by the omitted reservoir heap. -/
def orderedAnchor (k : ℕ) (p : Position) : Prop :=
  anchorSide k (p 1) (p 2) (p 3) ∨ anchorSide k (p 0) (p 2) (p 3) ∨
  anchorSide k (p 0) (p 1) (p 3) ∨ anchorSide k (p 0) (p 1) (p 2)

theorem orderedAnchor_of_anchor {k : ℕ} {p : Position} (hp : ordered p) (ha : anchor k p) :
    orderedAnchor k p := by
  obtain ⟨i,j,l,hij,hil,hjl,hs⟩ := ha
  have hs1 := hs.1
  have hs2 := hs.2.1
  have he : ((p i,p j,p l) = (p 1,p 2,p 3) ∨ (p i,p j,p l) = (p 0,p 2,p 3) ∨
      (p i,p j,p l) = (p 0,p 1,p 3) ∨ (p i,p j,p l) = (p 0,p 1,p 2)) := by
    obtain ⟨h0,h1,h2⟩ := hp
    fin_cases i <;> fin_cases j <;> fin_cases l <;> simp_all [Prod.mk.injEq] <;> omega
  unfold orderedAnchor
  simp only [Prod.mk.injEq] at he
  rcases he with ⟨e,f,g⟩ | ⟨e,f,g⟩ | ⟨e,f,g⟩ | ⟨e,f,g⟩
  · exact Or.inl (by simpa only [e,f,g] using hs)
  · exact Or.inr (Or.inl (by simpa only [e,f,g] using hs))
  · exact Or.inr (Or.inr (Or.inl (by simpa only [e,f,g] using hs)))
  · exact Or.inr (Or.inr (Or.inr (by simpa only [e,f,g] using hs)))

theorem anchor_comp {k : ℕ} {p : Position} (h : anchor k p) (σ : LabelPerm) :
    anchor k (p ∘ σ) := by
  obtain ⟨i,j,l,hij,hil,hjl,ha⟩ := h
  exact ⟨σ.symm i,σ.symm j,σ.symm l,σ.symm.injective.ne hij,σ.symm.injective.ne hil,
    σ.symm.injective.ne hjl,by simpa using ha⟩

/-- The stable (block count, residual index) ordering sorts the physical
board, even when different block counts give the same height. -/
theorem board_le_of_priority {k : ℕ} {b r : Position} (hr : ordered r)
    (hc : ∀ i, r i ≤ k) (i j : Fin 4) (h : b i < b j ∨ (b i = b j ∧ i ≤ j)) :
    board k b r i ≤ board k b r j := by
  rcases h with hl | ⟨he,hl⟩
  · have hm := Nat.mul_le_mul_left k (show b i+1 ≤ b j by omega)
    rw [Nat.mul_succ] at hm
    have hi := hc i
    simp only [board]
    omega
  · have hh : r i ≤ r j := by
      obtain ⟨h0,h1,h2⟩ := hr
      fin_cases i <;> fin_cases j <;> simp_all <;> omega
    simp [board,he,hh]

theorem board_ordered_of_priority {k : ℕ} {b r : Position} (hr : ordered r)
    (hc : ∀ i, r i ≤ k) (σ : LabelPerm)
    (h : ∀ i j : Fin 4, i < j → b (σ i) < b (σ j) ∨ (b (σ i)=b (σ j) ∧ σ i ≤ σ j)) :
    ordered (board k b r ∘ σ) :=
  ⟨board_le_of_priority hr hc _ _ (h 0 1 (by decide)),
   board_le_of_priority hr hc _ _ (h 1 2 (by decide)),
   board_le_of_priority hr hc _ _ (h 2 3 (by decide))⟩

/-- Canonical sorted residuals preserve the choice of physical anchor under
a permutation. At total 6k+9 there are exactly three to six transferable blocks. -/
theorem sorted_anchor_rep {k : ℕ} (hk : 9 ≤ k) (p : Position)
    (hs : (∑ i, p i)=6*k+9) (ha : anchor k p) :
    ∃ (b r : Position) (σ : LabelPerm), board k b r ∘ σ = p ∧ ordered r ∧
      3 ≤ (∑ i,b i) ∧ (∑ i,b i) ≤ 6 ∧ (∀ i, r i ≤ k) ∧
      (∀ i, 0 < b i → 0 < r i) ∧ (∑ i, board k b r i)=6*k+9 ∧ anchor k (board k b r) := by
  obtain ⟨b,r,hp,hb,hc,hpos⟩ := six_of_total hk p hs
  let τ := Tuple.sort r
  have mono : Monotone (r ∘ τ) := Tuple.monotone_sort r
  have ho : ordered (r ∘ τ) := ⟨mono (by decide),mono (by decide),mono (by decide)⟩
  have hsum := relabel_total b τ
  have hadj := board_comp k b r τ
  rw [hp] at hadj
  have he : board k (b ∘ τ) (r ∘ τ) ∘ τ.symm = p := by
    rw [hadj]
    funext v
    simp
  have hlow : 3 ≤ ∑ i,b i := by
    by_contra! hbad
    have hb' : (∑ i,b i) ≤ 2 := by omega
    have hm := Nat.mul_le_mul_left k hb'
    have htot : k * (∑ i,b i)+(∑ i,r i)=6*k+9 := by
      rw [Finset.mul_sum, ←Finset.sum_add_distrib]
      simpa only [← hp,board] using hs
    have := hc 0; have := hc 1; have := hc 2; have := hc 3
    simp [Fin.sum_univ_succ] at htot hm
    omega
  refine ⟨b ∘ τ,r ∘ τ,τ.symm,he,ho,by omega,by omega,fun i => hc (τ i),?_,?_,?_⟩
  · intro i hi
    apply hpos (τ i)
    change 0 < b (τ i) at hi
    have hm := Nat.mul_pos (show 0< k by omega) hi
    rw [←hp]
    change k*b (τ i)+r (τ i)≠0
    omega
  · rw [hadj,relabel_total,hs]
  · rw [hadj]
    exact anchor_comp ha τ

/-- Proving the sorted block predicate on the arithmetic anchor domains now
suffices for every positive total, using the previously proved phase strategy. -/
theorem all_of_sorted_anchors {k : ℕ} (hk : 9 ≤ k) (P : Position → Position → Prop)
    (correct : ∀ b r, ordered r → (∑ i,b i)≤6 → (∀ i,r i≤ k) →
      (∑ i,board k b r i)≤6*k+9 → ((nextWins k (board k b r)=false) ↔ P b r))
    (seeds : ∀ b r, ordered r → 3≤(∑ i,b i) → (∑ i,b i)≤6 →
      (∀ i, r i≤ k) → (∀ i, 0< b i → 0< r i) → (∑ i,board k b r i)=6*k+9 →
      anchor k (board k b r) → P b r)
    (m : ℕ) : ∃ p : Position, (∑ i,p i)=m ∧ nextWins k p = false := by
  apply Phases.of_seven_slices (by omega) _ m
  intro tag x y z l hxy hyz hcap hsides htag hl hsum
  let p : Position := ![6*k+9-(x+y+z),x,y,z]
  have ht : (∑ i,p i)=6*k+9 := by simp [p,Fin.sum_univ_succ]; omega
  have ha : anchor k p := ⟨1,2,3,by decide,by decide,by decide,hxy,hyz,hcap,hsides,
    tag,l,htag,hl,hsum⟩
  obtain ⟨b,r,σ,he,ho,hlo,hhi,hc,hpos,htot,hd⟩ := sorted_anchor_rep hk p ht ha
  have hgood := (correct b r ho hhi hc htot.le).mpr (seeds b r ho hlo hhi hc hpos htot hd)
  change nextWins k p=false
  rw [←he,relabel_outcome,hgood]

end OMA.A347637.Blocks
end

section
open OMA.S_oeis_a347637

namespace OMA.A347637.Blocks

/-- Quantifier-free side guard in the anchor certificate. -/
def anchorSideFormula (k x y z : ℕ) : Prop :=
  x ≤ y ∧ y ≤ z ∧ z ≤ 2*k ∧ x+y+z ≤ 4*k ∧
  (((0 < z ∧ (z ≤ k ∨ y=0)) ∧
    (x+y+z=4 ∨ x+y+z=k+4 ∨ x+y+z=2*k+4)) ∨
   (((0< y ∧ y≤ k ∧ 2≤ z ∧ (0< x ∨ k+2≤ z)) ∨
     (y=k+1 ∧ (x=0 ∨ (z=k+1 ∧ x≤ k)))) ∧
    (x+y+z=5 ∨ x+y+z=k+5 ∨ x+y+z=2*k+5 ∨ x+y+z=3*k+5)))

theorem anchorSide_iff_formula (k x y z : ℕ) :
    anchorSide k x y z ↔ anchorSideFormula k x y z := by
  have sums0 (s : ℕ) : (∃ l : ℕ, l≤2 ∧ s=l*k+4) ↔ (s=4 ∨ s=k+4 ∨ s=2*k+4) := by
    constructor
    · rintro ⟨l,hl,hs⟩
      rcases (show l=0 ∨ l=1 ∨ l=2 by omega) with rfl | rfl | rfl <;> simp_all
    · rintro (h|h|h)
      · exact ⟨0,by decide,by simpa using h⟩
      · exact ⟨1,by decide,by simpa using h⟩
      · exact ⟨2,by decide,h⟩
  have sums1 (s : ℕ) : (∃ l : ℕ, l≤3 ∧ s=l*k+4+1) ↔
      (s=5 ∨ s=k+5 ∨ s=2*k+5 ∨ s=3*k+5) := by
    constructor
    · rintro ⟨l,hl,hs⟩
      rcases (show l=0 ∨ l=1 ∨ l=2 ∨ l=3 by omega) with rfl | rfl | rfl | rfl <;> simp_all
    · rintro (h|h|h|h)
      · exact ⟨0,by decide,by simpa using h⟩
      · exact ⟨1,by decide,by simpa using h⟩
      · exact ⟨2,by decide,by omega⟩
      · exact ⟨3,by decide,by omega⟩
  constructor
  · rintro ⟨hxy,hyz,hmax,hsum,tag,l,ht,hl,hs⟩
    refine ⟨hxy,hyz,hmax,hsum,?_⟩
    fin_cases tag <;> simp [Phases.tagOK,Phases.tagPhase] at ht hl hs
    all_goals first
      | exact Or.inl ⟨by tauto,(sums0 _).mp ⟨l,hl,hs⟩⟩
      | exact Or.inr ⟨by tauto,(sums1 _).mp ⟨l,hl,hs⟩⟩
  · rintro ⟨hxy,hyz,hmax,hsum,hh⟩
    refine ⟨hxy,hyz,hmax,hsum,?_⟩
    rcases hh with ⟨⟨hz,hz'|hy⟩,hs⟩ | ⟨hshape,hs⟩
    · obtain ⟨l,hl,he⟩ := (sums0 _).mpr hs
      exact ⟨0,l,⟨hz,hz'⟩,hl,by simpa [Phases.tagPhase] using he⟩
    · obtain ⟨l,hl,he⟩ := (sums0 _).mpr hs
      exact ⟨1,l,⟨hz,hy⟩,hl,by simpa [Phases.tagPhase] using he⟩
    · obtain ⟨l,hl,he⟩ := (sums1 _).mpr hs
      rcases hshape with ⟨hy,hy',hz,hx|hz'⟩ | ⟨hy,hx|⟨hz,hx⟩⟩
      · exact ⟨2,l,⟨hy,hy',hz,hx⟩,hl,he⟩
      · exact ⟨3,l,⟨hy,hy',hz,hz'⟩,hl,he⟩
      · exact ⟨4,l,⟨hy,hx⟩,hl,he⟩
      · exact ⟨5,l,⟨hy,hz,hx⟩,hl,he⟩

end OMA.A347637.Blocks
end

section
namespace K4Linear.Six

def point (k a b c : ℤ) : V := ⟨k,a,b,c,k⟩

def fixed (a b c : ℤ) : A → Option Bool
  | .le w t =>
    let s := w.a+w.e
    let v := w.dot (point 9 a b c)
    if s≤0 ∧ v≤ t then some true else if 0≤ s ∧ t< v then some false else none
  | .par w => some (decide (w.dot (point 9 a b c)%2=0))

theorem fixed_ok (a b c : ℤ) (g : A) {k : ℤ} (hk : 9≤ k) (ho : k%2=1) {v : Bool}
    (h : fixed a b c g=some v) : g.value (point k a b c)=v := by
  have form (w : V) (s : ℤ) :
      w.dot (point s a b c) = (w.a+w.e)*s + (w.b*a+w.c*b+w.d*c) := by
    simp [V.dot,point]; ring
  cases g with
  | le w t =>
    simp only [fixed] at h
    split at h
    · rename_i yes
      obtain ⟨hs,hv⟩ := yes
      have hh := mul_le_mul_of_nonpos_left hk hs
      rw [form] at hv
      simp only [A.value,form,Option.some.injEq] at h ⊢
      subst v
      exact decide_eq_true (by omega)
    · split at h
      · rename_i no
        obtain ⟨hs,hv⟩ := no
        have hh := mul_le_mul_of_nonneg_left hk hs
        rw [form] at hv
        simp only [A.value,form,Option.some.injEq] at h ⊢
        subst v
        exact decide_eq_false (by omega)
      · cases h
  | par w =>
    simp only [fixed,Option.some.injEq] at h
    subst v
    simp only [A.value,form]
    have he (x y : ℤ) : (x*k+y)%2=(x*9+y)%2 := by
      rw [Int.add_emod,Int.add_emod (x*9),Int.mul_emod,Int.mul_emod x 9,ho]
      rfl
    rw [he]

def restrictTree (g : Nat → Option Bool) : K4Guard.Tree → Option Bool
  | .leaf n => some (decide (n=1))
  | .node i y n =>
    match g i with
    | some true => restrictTree g y
    | some false => restrictTree g n
    | none => let u := restrictTree g y; if u=restrictTree g n then u else none

theorem partial_ok (g : Nat → Option Bool) (f : Nat → Bool)
    (agree : ∀ i v, g i=some v → f i=v) (t : K4Guard.Tree) {v : Bool}
    (h : restrictTree g t=some v) : decide (t.eval f=1)=v := by
  induction t with
  | leaf n => exact Option.some.inj h
  | node i y n iy ino =>
    cases he : g i with
    | some b =>
      have hf:=agree i b he
      cases b <;> simp [restrictTree,K4Guard.Tree.eval,he,hf] at h ⊢
      · exact ino h
      · exact iy h
    | none =>
      simp only [restrictTree,he] at h
      split at h
      · rename_i same
        cases hf : f i
        · simp only [K4Guard.Tree.eval,hf,Bool.false_eq_true,if_false]
          exact ino (same ▸ h)
        · simp only [K4Guard.Tree.eval,hf,if_true]
          exact iy h
      · cases h

def cert (j : Nat) (a b c : ℤ) : Option Bool :=
  restrictTree (fun i => fixed a b c ((K4Atlas.atoms[i]?).getD (.le .zero (-1)))) (K4Atlas.tree 5 j)

theorem cert_ok (j : Nat) (a b c : ℤ) {k : ℤ} (hk : 9≤ k) (ho : k%2=1) {v : Bool}
    (h : cert j a b c=some v) : K4Atlas.classify 5 j (point k a b c)=v := by
  have hh := partial_ok _ (flags K4Atlas.atoms (point k a b c))
    (fun i _ hi => fixed_ok a b c _ hk ho hi) (K4Atlas.tree 5 j) h
  have he := K4Atlas.classify_iff 5 j (point k a b c)
  cases v <;> simp_all

end K4Linear.Six

namespace K4Linear.Six

def fastCert (j : Nat) (a b c : ℤ) : Option Bool :=
  restrictTree (fun i => fixed a b c (K4Atlas.fastAtom i))
    (K4Atlas.fastTree K4Atlas.depth (K4Atlas.fastRoot 5 j))

theorem fastCert_ok (j : Nat) (a b c : ℤ) : fastCert j a b c=cert j a b c := by
  simp only [fastCert,cert,K4Atlas.fastAtom_ok,K4Atlas.fastTree_ok,K4Atlas.fastRoot_ok,K4Atlas.tree]

end K4Linear.Six

open OMA.S_oeis_a347637

namespace OMA.A347637.Blocks.Oracle.Six

abbrev Boundary := ℕ → Position → Position → Bool

/-- The forward map of the sorted normalization permutation is executable. -/
def lastMap (i : Fin 4) : Fin 4 → Fin 4 :=
  if i=0 then ![1,2,3,0] else if i=1 then ![0,2,3,1]
  else if i=2 then Equiv.swap 2 3 else id

theorem lastMap_eq (i : Fin 4) : lastMap i = ⇑(putLast i) := by
  fin_cases i <;> rfl

def edgeValue (f : Position → Position → Bool) (b r : Position) : Bool :=
  (edges b).all fun e =>
    !f (transfer b e.1 e.2 ∘ decPerm r e.1) (remove r e.1 ∘ decPerm r e.1)

theorem edgeValue_iff (f : Position → Position → Bool) (b r : Position) :
    edgeValue f b r = true ↔ ∀ i j, i≠j → 0< b i →
    ¬ (f (transfer b i j ∘ decPerm r i) (remove r i ∘ decPerm r i) = true) := by
  simp only [edgeValue,List.all_eq_true,Bool.not_eq_true']
  constructor
  · intro h i j hn hi
    simpa using h (i,j) ((edges_iff b i j).2 ⟨hn,hi⟩)
  · rintro h ⟨i,j⟩ he
    obtain ⟨hn,hi⟩ := (edges_iff b i j).1 he
    simpa using h i j hn hi

def normalize (low : Boundary) (k : ℕ) (b r : Position) : Bool :=
  let i := least b
  low k (remove b i ∘ lastMap i) (fill k r i ∘ lastMap i)

def play (low : Boundary) (k : ℕ) : ℕ → Position → Position → Bool
  | 0,b,r => normalize low k b r
  | n+1,b,r =>
    if r (least b)=0 then normalize low k b r
    else edgeValue (play low k n) b r

theorem at_zero (low : Boundary) (k n : ℕ) (b r : Position) (h : r (least b)=0) :
    play low k n b r = low k (remove b (least b) ∘ putLast (least b))
      (fill k r (least b) ∘ putLast (least b)) := by
  cases n <;> simp [play,normalize,h,lastMap_eq]

def hybrid (low : Boundary) (P : Position → Position → Prop) (k : ℕ)
    (b r : Position) : Prop :=
  if (∑ i,b i)=6 then play low k (∑ i,r i) b r=true else P b r

theorem exact_six (low : Boundary) (P : Position → Position → Prop) (k T : ℕ)
    (small : ∀ b r, ordered r → (∑ i,b i)≤5 → (∀ i,r i≤ k) → (∑ i,board k b r i)≤ T →
      (nextWins k (board k b r)=false ↔ P b r))
    (boundary : ∀ b r, (∑ i,b i)=5 → (low k b r=true ↔ P b r)) :
    ∀ b r, ordered r → (∑ i,b i)≤6 → (∀ i,r i≤ k) → (∑ i,board k b r i)≤ T →
      (nextWins k (board k b r)=false ↔ hybrid low P k b r) := by
  apply sorted_sound_with_base (hybrid low P k) (fun b _ => (∑ i,b i)≤5)
  · intro b r hr _ hc hT hn
    simpa [hybrid,show (∑ i,b i)≠6 by omega] using small b r hr hn hc hT
  · intro b r hr hb _ _ hn hz
    have h6 : (∑ i,b i)=6 := by omega
    have hzero := least_zero hr hz
    obtain ⟨j,hj,_⟩ := hz
    have hi := least_pos b ⟨j,hj⟩
    have hsum := remove_sum b (least b) hi
    have h5 : (∑ i,(remove b (least b) ∘ putLast (least b)) i)=5 := by
      rw [relabel_total]
      omega
    refine ⟨least b,hi,hzero,?_⟩
    simp only [hybrid,h6,if_true,h5,show (5:ℕ)≠6 by decide,if_false]
    rw [at_zero low k _ b r hzero]
    exact boundary _ _ h5
  · intro b r _ hb _ _ hn hp
    have h6 : (∑ i,b i)=6 := by omega
    have hex : ∃ i,0< b i := by
      by_contra! h
      have he (i : Fin 4) : b i=0 := by have := h i; omega
      simp [he] at h6
    have hpos := hp (least b) (least_pos b hex)
    have hsum : 0<(∑ i,r i) := by
      generalize hi : least b = i at hpos
      fin_cases i <;> simp [Fin.sum_univ_succ] at hpos ⊢ <;> omega
    obtain ⟨n,hs⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hsum)
    simp only [hybrid,h6,if_true,hs,play,if_neg (Nat.ne_of_gt hpos),edgeValue_iff]
    apply forall_congr'
    intro i
    apply forall_congr'
    intro j
    apply forall_congr'
    intro hij
    apply forall_congr'
    intro hi
    have ht := transfer_sum b i j hij hi
    have hd := remove_sum r i (hp i hi)
    have ht' : (∑ v,(transfer b i j ∘ decPerm r i) v)=6 := by rw [relabel_total,ht,h6]
    have hd' : (∑ v,(remove r i ∘ decPerm r i) v)=n := by rw [relabel_total]; omega
    rw [ht',hd',if_pos rfl]

end OMA.A347637.Blocks.Oracle.Six

open OMA.S_oeis_a347637
open K4Linear.Six

namespace OMA.A347637.Blocks.Oracle.Six

structure Leaf where
  j : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  v : Bool
  deriving DecidableEq


def leafOK (r : Leaf) := decide (fastCert r.j r.a r.b r.c=some r.v)

def leafGroup0 : List Leaf := [⟨4,0,1,2,true⟩, ⟨4,0,2,3,true⟩, ⟨4,1,1,2,false⟩, ⟨4,1,2,3,false⟩, ⟨5,0,1,1,false⟩, ⟨5,1,1,1,false⟩, ⟨7,0,1,1,false⟩, ⟨7,1,1,1,true⟩, ⟨10,0,1,2,true⟩, ⟨10,0,2,3,true⟩, ⟨10,1,1,2,false⟩, ⟨10,1,2,3,false⟩]
def leafGroup1 : List Leaf := [⟨11,0,1,2,true⟩, ⟨11,0,2,3,true⟩, ⟨11,1,1,1,false⟩, ⟨11,1,1,2,false⟩, ⟨11,1,2,3,false⟩, ⟨13,0,1,1,false⟩, ⟨13,1,1,1,false⟩, ⟨16,0,1,2,true⟩, ⟨16,0,2,2,false⟩, ⟨16,0,2,3,true⟩, ⟨16,0,3,3,false⟩, ⟨16,1,1,2,false⟩]
def leafGroup2 : List Leaf := [⟨16,1,2,2,true⟩, ⟨16,1,2,3,false⟩, ⟨16,1,3,3,true⟩, ⟨16,2,2,2,false⟩, ⟨17,1,1,1,true⟩, ⟨20,0,2,3,true⟩, ⟨20,1,2,3,false⟩, ⟨21,0,1,2,true⟩, ⟨21,0,2,3,true⟩, ⟨21,0,3,4,true⟩, ⟨21,1,1,1,false⟩, ⟨21,1,1,2,false⟩]
def leafGroup3 : List Leaf := [⟨21,1,2,3,false⟩, ⟨21,1,3,4,false⟩, ⟨23,0,1,1,true⟩, ⟨23,0,1,2,false⟩, ⟨23,0,2,3,false⟩, ⟨23,1,1,1,false⟩, ⟨26,0,1,1,false⟩, ⟨26,0,1,2,false⟩, ⟨26,0,2,2,false⟩, ⟨26,0,3,3,false⟩, ⟨26,1,1,1,false⟩, ⟨26,1,1,2,false⟩]
def leafGroup4 : List Leaf := [⟨26,1,2,2,true⟩, ⟨26,2,2,2,false⟩, ⟨27,1,1,1,true⟩, ⟨30,0,1,1,false⟩, ⟨30,0,1,2,true⟩, ⟨30,0,1,3,false⟩, ⟨30,0,2,2,false⟩, ⟨30,0,2,3,true⟩, ⟨30,0,3,3,false⟩, ⟨30,0,3,4,true⟩, ⟨30,1,1,1,true⟩, ⟨30,1,1,2,false⟩]
def leafGroup5 : List Leaf := [⟨30,1,1,3,false⟩, ⟨30,1,2,2,true⟩, ⟨30,1,2,3,false⟩, ⟨30,1,3,3,true⟩, ⟨30,1,3,4,false⟩, ⟨30,2,2,2,false⟩, ⟨30,2,2,3,true⟩, ⟨30,2,3,3,false⟩, ⟨35,0,2,3,true⟩, ⟨36,0,2,3,true⟩, ⟨36,0,3,4,true⟩, ⟨36,0,4,4,false⟩]
def leafGroup6 : List Leaf := [⟨36,1,3,4,false⟩, ⟨38,0,0,1,false⟩, ⟨38,0,1,1,false⟩, ⟨38,0,1,2,true⟩, ⟨38,0,2,3,true⟩, ⟨38,0,3,4,true⟩, ⟨38,1,1,1,true⟩, ⟨38,1,2,4,true⟩, ⟨41,0,0,1,false⟩, ⟨41,0,0,2,false⟩, ⟨41,0,1,1,false⟩, ⟨41,0,1,2,false⟩]
def leafGroup7 : List Leaf := [⟨41,0,2,2,false⟩, ⟨41,0,3,3,false⟩, ⟨41,1,1,2,false⟩, ⟨41,1,2,2,true⟩, ⟨42,0,1,1,false⟩, ⟨43,0,1,1,false⟩, ⟨45,0,0,1,true⟩, ⟨45,0,0,2,true⟩, ⟨45,0,1,1,false⟩, ⟨45,0,1,2,false⟩, ⟨45,0,1,3,true⟩, ⟨45,0,2,2,false⟩]
def leafGroup8 : List Leaf := [⟨45,0,2,3,true⟩, ⟨45,0,3,3,false⟩, ⟨45,0,3,4,true⟩, ⟨45,0,4,4,false⟩, ⟨45,1,1,1,true⟩, ⟨45,1,1,2,false⟩, ⟨45,1,1,3,false⟩, ⟨45,1,2,2,true⟩, ⟨45,1,2,3,false⟩, ⟨45,1,3,3,true⟩, ⟨45,2,2,3,true⟩, ⟨45,2,3,3,false⟩]
def leafGroup9 : List Leaf := [⟨46,0,1,1,false⟩, ⟨46,0,2,2,false⟩, ⟨46,0,3,3,false⟩, ⟨47,0,1,1,false⟩, ⟨50,0,0,0,false⟩, ⟨50,0,0,1,false⟩, ⟨50,0,0,2,false⟩, ⟨50,0,0,3,false⟩, ⟨50,0,0,4,true⟩, ⟨50,0,1,1,false⟩, ⟨50,0,1,2,true⟩, ⟨50,0,1,3,false⟩]
def leafGroup10 : List Leaf := [⟨50,0,1,4,false⟩, ⟨50,0,2,2,false⟩, ⟨50,0,2,3,true⟩, ⟨50,0,2,4,false⟩, ⟨50,0,3,3,false⟩, ⟨50,0,3,4,true⟩, ⟨50,0,3,5,false⟩, ⟨50,0,4,4,false⟩, ⟨50,1,1,1,true⟩, ⟨50,1,1,2,false⟩, ⟨50,1,1,3,true⟩, ⟨50,1,2,2,true⟩]
def leafGroup11 : List Leaf := [⟨50,1,2,3,false⟩, ⟨50,1,2,4,true⟩, ⟨50,1,3,3,true⟩, ⟨50,1,3,4,false⟩, ⟨50,2,2,3,true⟩, ⟨50,2,2,4,false⟩, ⟨51,0,0,1,false⟩, ⟨51,0,0,2,false⟩, ⟨51,0,2,2,false⟩, ⟨51,0,3,3,false⟩, ⟨52,0,0,1,true⟩, ⟨52,0,1,1,false⟩]
def leafList : List Leaf := leafGroup0 ++ leafGroup1 ++ leafGroup2 ++ leafGroup3 ++ leafGroup4 ++ leafGroup5 ++ leafGroup6 ++ leafGroup7 ++ leafGroup8 ++ leafGroup9 ++ leafGroup10 ++ leafGroup11
end OMA.A347637.Blocks.Oracle.Six

open OMA.S_oeis_a347637

namespace OMA.A347637.Blocks.Oracle.Six

def scan {α : Type} (f : α → Option Bool) : List α → Option Bool
  | [] => some true
  | a::xs => match f a with
    | some true => some false
    | some false => scan f xs
    | none => none

theorem scan_ok {α : Type} (f : α → Option Bool) (g : α → Bool)
    (hg : ∀ a v,f a=some v → g a=v) (xs : List α) {v : Bool} (h : scan f xs=some v) :
    xs.all (fun a => !g a)=v := by
  induction xs with
  | nil => exact Option.some.inj h
  | cons a xs ih =>
    cases he : f a with
    | none => simp [scan,he] at h
    | some b =>
      have hb := hg a b he
      cases b <;> simp only [scan,he] at h
      · simpa [hb] using ih h
      · simpa [hb] using Option.some.inj h

abbrev AbstractBoundary := Position → Position → Option Bool
def tracePlay (known : AbstractBoundary) : ℕ → Position → Position → Option Bool
  | 0,b,r => known b r
  | n+1,b,r => if r (least b)=0 then known b r else
      scan (fun e : Fin 4 × Fin 4 =>
        tracePlay known n (transfer b e.1 e.2 ∘ decPerm r e.1) (remove r e.1 ∘ decPerm r e.1)) (edges b)

theorem tracePlay_ok {low : Boundary} {known : AbstractBoundary} {k : ℕ}
    (hok : ∀ b r v,known b r=some v → normalize low k b r=v)
    (n : ℕ) (b r : Position) {v : Bool} (h : tracePlay known n b r=some v) :
    play low k n b r=v := by
  induction n generalizing b r v with
  | zero => exact hok b r v h
  | succ n ih =>
    by_cases hz : r (least b)=0
    · simp only [tracePlay,play,if_pos hz] at h ⊢
      exact hok b r v h
    · simp only [tracePlay,play,if_neg hz,edgeValue] at h ⊢
      apply scan_ok _ _ (fun e v he => ih _ _ he) _ h

end OMA.A347637.Blocks.Oracle.Six

open OMA.S_oeis_a347637

namespace OMA.A347637.Blocks.Oracle.Six

structure Height where
  q : ℕ
  r : ℕ
deriving DecidableEq

def Height.val (x : Height) (k : ℕ) := k*x.q+x.r
def Height.plus (x y : Height) : Height := ⟨x.q+y.q,x.r+y.r⟩
def Height.possLe (x y : Height) : Bool := decide (x.q< y.q ∨ x.val 9≤ y.val 9)
def Height.possLt (x y : Height) := (x.plus ⟨0,1⟩).possLe y
def Height.possEq (x y : Height) := x.possLe y && y.possLe x

theorem Height.val_plus (x y : Height) (k : ℕ) : (x.plus y).val k=x.val k+y.val k := by
  simp [Height.plus,Height.val]; ring

theorem Height.le_ok {x y : Height} {k : ℕ} (hk : 9≤ k) (h : x.val k≤ y.val k) :
    x.possLe y=true := by
  apply decide_eq_true
  by_cases hq : x.q< y.q
  · exact Or.inl hq
  · right
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hk
    have hm := Nat.mul_le_mul_left t (Nat.le_of_not_gt hq)
    simp only [Height.val,ht,Nat.add_mul] at h ⊢
    omega

theorem Height.lt_ok {x y : Height} {k : ℕ} (hk : 9≤ k) (h : x.val k< y.val k) :
    x.possLt y=true := by
  apply Height.le_ok hk
  simpa [Height.plus,Height.val,Nat.add_assoc] using Nat.succ_le_of_lt h

theorem Height.eq_ok {x y : Height} {k : ℕ} (hk : 9≤ k) (h : x.val k=y.val k) :
    x.possEq y=true := Bool.and_eq_true_iff.mpr ⟨Height.le_ok hk h.le,Height.le_ok hk h.ge⟩

def sideModel (le lt eq : Height → Height → Prop) (x y z : Height) : Prop :=
  (le x y ∧ (le y z ∧ (le z ⟨2,0⟩ ∧ (le ((x.plus y).plus z) ⟨4,0⟩ ∧ (((lt ⟨0,0⟩ z ∧ (le z ⟨1,0⟩ ∨ eq y ⟨0,0⟩)) ∧ (eq ((x.plus y).plus z) ⟨0,4⟩ ∨ (eq ((x.plus y).plus z) ⟨1,4⟩ ∨ eq ((x.plus y).plus z) ⟨2,4⟩))) ∨ (((lt ⟨0,0⟩ y ∧ (le y ⟨1,0⟩ ∧ (le ⟨0,2⟩ z ∧ (lt ⟨0,0⟩ x ∨ le ⟨1,2⟩ z)))) ∨ (eq y ⟨1,1⟩ ∧ (eq x ⟨0,0⟩ ∨ (eq z ⟨1,1⟩ ∧ le x ⟨1,0⟩)))) ∧ (eq ((x.plus y).plus z) ⟨0,5⟩ ∨ (eq ((x.plus y).plus z) ⟨1,5⟩ ∨ (eq ((x.plus y).plus z) ⟨2,5⟩ ∨ eq ((x.plus y).plus z) ⟨3,5⟩)))))))))
instance (le lt eq : Height → Height → Prop) [DecidableRel le] [DecidableRel lt] [DecidableRel eq]
    (x y z : Height) : Decidable (sideModel le lt eq x y z) := by unfold sideModel; infer_instance

theorem side_mono {l t e L T E : Height → Height → Prop}
    (hle : ∀ x y, l x y → L x y) (hlt : ∀ x y, t x y → T x y) (heq : ∀ x y, e x y → E x y)
    (x y z : Height) : sideModel l t e x y z → sideModel L T E x y z :=
  (And.imp (hle _ _) (And.imp (hle _ _) (And.imp (hle _ _) (And.imp (hle _ _) (Or.imp (And.imp (And.imp (hlt _ _) (Or.imp (hle _ _) (heq _ _))) (Or.imp (heq _ _) (Or.imp (heq _ _) (heq _ _)))) (And.imp (Or.imp (And.imp (hlt _ _) (And.imp (hle _ _) (And.imp (hle _ _) (Or.imp (hlt _ _) (hle _ _))))) (And.imp (heq _ _) (Or.imp (heq _ _) (And.imp (heq _ _) (hle _ _))))) (Or.imp (heq _ _) (Or.imp (heq _ _) (Or.imp (heq _ _) (heq _ _))))))))))

def possibleSide (x y z : Height) : Bool :=
  decide (sideModel (fun u v => u.possLe v=true) (fun u v => u.possLt v=true)
    (fun u v => u.possEq v=true) x y z)

theorem possible_of_side (x y z : Height) {k : ℕ} (hk : 9≤ k)
    (h : anchorSide k (x.val k) (y.val k) (z.val k)) : possibleSide x y z=true := by
  have h' := (anchorSide_iff_formula ..).mp h
  apply decide_eq_true
  apply side_mono (fun _ _ => Height.le_ok hk) (fun _ _ => Height.lt_ok hk) (fun _ _ => Height.eq_ok hk)
  simpa [sideModel,Height.plus,Height.val,Nat.mul_add,anchorSideFormula,Nat.mul_comm, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h'

def potential (b r : Position) : Bool :=
  let x := fun i => (⟨b i,r i⟩ : Height)
  (List.finRange 4).any fun i => (List.finRange 4).any fun j => (List.finRange 4).any fun l =>
    decide (i≠j ∧ i≠l ∧ j≠l) && possibleSide (x i) (x j) (x l)

theorem potential_of_anchor {k : ℕ} (hk : 9≤ k) (b r : Position)
    (h : anchor k (board k b r)) : potential b r=true := by
  obtain ⟨i,j,l,hij,hil,hjl,hs⟩ := h
  simp only [potential,List.any_eq_true,List.mem_finRange,true_and,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨i,j,l,⟨hij,hil,hjl⟩,possible_of_side _ _ _ hk hs⟩

def tri (b r : Position) (i j l : Fin 4) :=
  decide (b i≤1 ∧ b j≤1 ∧ b l≤1 ∧ (r i+r j+r l=4 ∨ r i+r j+r l=5))

def quick (b r : Position) := tri b r 0 1 2 || tri b r 0 1 3 || tri b r 0 2 3 || tri b r 1 2 3

private theorem quick_of_tri (b r : Position) (i j l : Fin 4) (hi : i≠j) (hj : i≠l) (hl : j≠l)
    (h : tri b r i j l=true) : quick b r=true := by
  fin_cases i <;> fin_cases j <;> fin_cases l <;>
    simp_all [quick,tri] <;> omega

private theorem trio_le (r : Position) (i j l : Fin 4) (hi : i≠j) (hj : i≠l) (hl : j≠l) :
    r i+r j+r l≤∑ v,r v := by
  fin_cases i <;> fin_cases j <;> fin_cases l <;>
    simp_all [Fin.sum_univ_succ] <;> omega

theorem quick_of_anchor {k : ℕ} (hk : 9≤ k) (b r : Position) (hr : (∑ i,r i)=9)
    (hp : ∀ i,0< b i → 0< r i) (ha : anchor k (board k b r)) : quick b r=true := by
  obtain ⟨i,j,l,hi,hj,hl,h⟩ := ha
  have hm := trio_le r i j l hi hj hl
  have bounded (v : Fin 4) (hv : board k b r v≤2*k) : b v≤1 := by
    by_contra! hh
    have hb := Nat.mul_le_mul_left k (by omega : 2≤ b v)
    have hpos := hp v (by omega)
    simp only [board,Nat.mul_comm k 2] at hv hb
    omega
  have hs (m n : ℕ) (hn : 0< n ∧ n< k)
      (he : board k b r i+board k b r j+board k b r l = m*k+n) : r i+r j+r l=n := by
    have eqn : k*(b i+b j+b l)+(r i+r j+r l)=k*m+n := by
      simp only [Nat.mul_add,Nat.mul_comm k m,board] at he ⊢
      omega
    have hh := congrArg (fun u => u%k) eqn
    simp only [Nat.mul_add_mod,Nat.mod_eq_of_lt hn.2] at hh
    by_cases eqk : r i+r j+r l=k
    · simp [eqk] at hh; omega
    · rwa [Nat.mod_eq_of_lt (show r i+r j+r l< k by omega)] at hh
  obtain ⟨hxy,hyz,hz,_,hc⟩ := (anchorSide_iff_formula ..).mp h
  apply quick_of_tri b r i j l hi hj hl
  apply decide_eq_true
  refine ⟨bounded i (by omega),bounded j (by omega),bounded l hz,?_⟩
  rcases hc with ⟨_,h|h|h⟩ | ⟨_,h|h|h|h⟩
  all_goals first
    | exact Or.inl (hs 0 4 (by omega) (by simpa using h))
    | exact Or.inl (hs 1 4 (by omega) (by simpa using h))
    | exact Or.inl (hs 2 4 (by omega) h)
    | exact Or.inr (hs 0 5 (by omega) (by simpa using h))
    | exact Or.inr (hs 1 5 (by omega) (by simpa using h))
    | exact Or.inr (hs 2 5 (by omega) h)
    | exact Or.inr (hs 3 5 (by omega) h)

def sixRoots : List (Counts × Counts) :=
  [(⟨0,0,0,6⟩,⟨0,0,4,5⟩),
   (⟨0,0,0,6⟩,⟨0,1,3,5⟩),
   (⟨0,0,0,6⟩,⟨0,2,2,5⟩),
   (⟨0,0,0,6⟩,⟨1,1,2,5⟩),
   (⟨0,0,0,6⟩,⟨1,1,3,4⟩),
   (⟨0,0,0,6⟩,⟨1,2,2,4⟩),
   (⟨0,0,1,5⟩,⟨0,0,4,5⟩),
   (⟨0,0,1,5⟩,⟨0,1,4,4⟩),
   (⟨0,0,1,5⟩,⟨0,2,3,4⟩),
   (⟨0,0,1,5⟩,⟨1,1,3,4⟩),
   (⟨0,0,1,5⟩,⟨1,2,2,4⟩),
   (⟨0,0,5,1⟩,⟨0,1,4,4⟩),
   (⟨0,1,0,5⟩,⟨0,2,3,4⟩),
   (⟨0,1,0,5⟩,⟨1,1,3,4⟩),
   (⟨0,1,0,5⟩,⟨1,2,2,4⟩),
   (⟨0,1,1,4⟩,⟨0,1,4,4⟩),
   (⟨0,1,4,1⟩,⟨0,1,4,4⟩),
   (⟨1,0,0,5⟩,⟨1,1,3,4⟩),
   (⟨1,0,0,5⟩,⟨1,2,2,4⟩),
   (⟨1,1,0,4⟩,⟨1,1,3,4⟩)]

end OMA.A347637.Blocks.Oracle.Six

open OMA.S_oeis_a347637

namespace OMA.A347637.Blocks.Oracle.Six

def pack (p : Position) : Counts := ⟨p 0,p 1,p 2,p 3⟩
theorem pack_pos (p : Position) : (pack p).position=p := by funext i; fin_cases i <;> rfl
def count (p : Counts) := p.q0+p.q1+p.q2+p.q3
theorem pack_count (p : Position) : count (pack p) = ∑ i,p i := by simp [count,pack,Fin.sum_univ_succ]; omega

def sixBoards := (placements 6).filter fun q => decide (count q=6)
def nineRows := (placements 9).filter fun r =>
  decide (count r=9 ∧ r.q0≤ r.q1 ∧ r.q1≤ r.q2 ∧ r.q2≤ r.q3)
def positive (q r : Counts) : Bool := (List.finRange 4).all fun i =>
  decide (q.position i=0 ∨ 0< r.position i)
def covered (q r : Counts) : Bool :=
  !(positive q r && quick q.position r.position && potential q.position r.position) || decide ((q,r)∈sixRoots)

def nineSmall : List Counts := [⟨0,0,0,9⟩,⟨0,0,1,8⟩,⟨0,0,2,7⟩,⟨0,0,3,6⟩,⟨0,0,4,5⟩,⟨0,1,1,7⟩,⟨0,1,2,6⟩,⟨0,1,3,5⟩,⟨0,1,4,4⟩,⟨0,2,2,5⟩,⟨0,2,3,4⟩,⟨0,3,3,3⟩,⟨1,1,1,6⟩,⟨1,1,2,5⟩,⟨1,1,3,4⟩,⟨1,2,2,4⟩,⟨1,2,3,3⟩,⟨2,2,2,3⟩]
private theorem rows_ok : nineRows=nineSmall := by decide +kernel
private def group0 : List Counts := [⟨0,0,0,6⟩,⟨0,0,1,5⟩,⟨0,0,2,4⟩]
private theorem geo0 : group0.all (fun q => nineSmall.all (covered q)) = true := by decide +kernel
private def group1 : List Counts := [⟨0,0,3,3⟩,⟨0,0,4,2⟩,⟨0,0,5,1⟩]
private theorem geo1 : group1.all (fun q => nineSmall.all (covered q)) = true := by decide +kernel
private def group2 : List Counts := [⟨0,0,6,0⟩,⟨0,1,0,5⟩,⟨0,1,1,4⟩]
private theorem geo2 : group2.all (fun q => nineSmall.all (covered q)) = true := by decide +kernel
private def group3 : List Counts := [⟨0,1,2,3⟩,⟨0,1,3,2⟩,⟨0,1,4,1⟩]
private theorem geo3 : group3.all (fun q => nineSmall.all (covered q)) = true := by decide +kernel
private def group4 : List Counts := [⟨0,1,5,0⟩,⟨0,2,0,4⟩,⟨0,2,1,3⟩]
private theorem geo4 : group4.all (fun q => nineSmall.all (covered q)) = true := by decide +kernel
private def group5 : List Counts := [⟨0,2,2,2⟩,⟨0,2,3,1⟩,⟨0,2,4,0⟩]
private theorem geo5 : group5.all (fun q => nineSmall.all (covered q)) = true := by decide +kernel
private def group6 : List Counts := [⟨0,3,0,3⟩,⟨0,3,1,2⟩,⟨0,3,2,1⟩]
private theorem geo6 : group6.all (fun q => nineSmall.all (covered q)) = true := by decide +kernel
private def group7 : List Counts := [⟨0,3,3,0⟩,⟨0,4,0,2⟩,⟨0,4,1,1⟩]
private theorem geo7 : group7.all (fun q => nineSmall.all (covered q)) = true := by decide +kernel
private def group8 : List Counts := [⟨0,4,2,0⟩,⟨0,5,0,1⟩,⟨0,5,1,0⟩]
private theorem geo8 : group8.all (fun q => nineSmall.all (covered q)) = true := by decide +kernel
private def group9 : List Counts := [⟨0,6,0,0⟩,⟨1,0,0,5⟩,⟨1,0,1,4⟩]
private theorem geo9 : group9.all (fun q => nineSmall.all (covered q)) = true := by decide +kernel
private def group10 : List Counts := [⟨1,0,2,3⟩,⟨1,0,3,2⟩,⟨1,0,4,1⟩]
private theorem geo10 : group10.all (fun q => nineSmall.all (covered q)) = true := by decide +kernel
private def group11 : List Counts := [⟨1,0,5,0⟩,⟨1,1,0,4⟩,⟨1,1,1,3⟩]
private theorem geo11 : group11.all (fun q => nineSmall.all (covered q)) = true := by decide +kernel
private def group12 : List Counts := [⟨1,1,2,2⟩,⟨1,1,3,1⟩,⟨1,1,4,0⟩]
private theorem geo12 : group12.all (fun q => nineSmall.all (covered q)) = true := by decide +kernel
private def group13 : List Counts := [⟨1,2,0,3⟩,⟨1,2,1,2⟩,⟨1,2,2,1⟩]
private theorem geo13 : group13.all (fun q => nineSmall.all (covered q)) = true := by decide +kernel
private def group14 : List Counts := [⟨1,2,3,0⟩,⟨1,3,0,2⟩,⟨1,3,1,1⟩]
private theorem geo14 : group14.all (fun q => nineSmall.all (covered q)) = true := by decide +kernel
private def group15 : List Counts := [⟨1,3,2,0⟩,⟨1,4,0,1⟩,⟨1,4,1,0⟩]
private theorem geo15 : group15.all (fun q => nineSmall.all (covered q)) = true := by decide +kernel
private def group16 : List Counts := [⟨1,5,0,0⟩,⟨2,0,0,4⟩,⟨2,0,1,3⟩]
private theorem geo16 : group16.all (fun q => nineSmall.all (covered q)) = true := by decide +kernel
private def group17 : List Counts := [⟨2,0,2,2⟩,⟨2,0,3,1⟩,⟨2,0,4,0⟩]
private theorem geo17 : group17.all (fun q => nineSmall.all (covered q)) = true := by decide +kernel
private def group18 : List Counts := [⟨2,1,0,3⟩,⟨2,1,1,2⟩,⟨2,1,2,1⟩]
private theorem geo18 : group18.all (fun q => nineSmall.all (covered q)) = true := by decide +kernel
private def group19 : List Counts := [⟨2,1,3,0⟩,⟨2,2,0,2⟩,⟨2,2,1,1⟩]
private theorem geo19 : group19.all (fun q => nineSmall.all (covered q)) = true := by decide +kernel
private def group20 : List Counts := [⟨2,2,2,0⟩,⟨2,3,0,1⟩,⟨2,3,1,0⟩]
private theorem geo20 : group20.all (fun q => nineSmall.all (covered q)) = true := by decide +kernel
private def group21 : List Counts := [⟨2,4,0,0⟩,⟨3,0,0,3⟩,⟨3,0,1,2⟩]
private theorem geo21 : group21.all (fun q => nineSmall.all (covered q)) = true := by decide +kernel
private def group22 : List Counts := [⟨3,0,2,1⟩,⟨3,0,3,0⟩,⟨3,1,0,2⟩]
private theorem geo22 : group22.all (fun q => nineSmall.all (covered q)) = true := by decide +kernel
private def group23 : List Counts := [⟨3,1,1,1⟩,⟨3,1,2,0⟩,⟨3,2,0,1⟩]
private theorem geo23 : group23.all (fun q => nineSmall.all (covered q)) = true := by decide +kernel
private def group24 : List Counts := [⟨3,2,1,0⟩,⟨3,3,0,0⟩,⟨4,0,0,2⟩]
private theorem geo24 : group24.all (fun q => nineSmall.all (covered q)) = true := by decide +kernel
private def group25 : List Counts := [⟨4,0,1,1⟩,⟨4,0,2,0⟩,⟨4,1,0,1⟩]
private theorem geo25 : group25.all (fun q => nineSmall.all (covered q)) = true := by decide +kernel
private def group26 : List Counts := [⟨4,1,1,0⟩,⟨4,2,0,0⟩,⟨5,0,0,1⟩]
private theorem geo26 : group26.all (fun q => nineSmall.all (covered q)) = true := by decide +kernel
private def group27 : List Counts := [⟨5,0,1,0⟩,⟨5,1,0,0⟩,⟨6,0,0,0⟩]
private theorem geo27 : group27.all (fun q => nineSmall.all (covered q)) = true := by decide +kernel
private theorem boards_ok : sixBoards=group0++group1++group2++group3++group4++group5++group6++group7++group8++group9++group10++group11++group12++group13++group14++group15++group16++group17++group18++group19++group20++group21++group22++group23++group24++group25++group26++group27 := by decide +kernel
private theorem guard_table : sixBoards.all (fun q => nineRows.all (covered q))=true := by
  simp only [boards_ok,rows_ok,List.all_append,geo0,geo1,geo2,geo3,geo4,geo5,geo6,geo7,geo8,geo9,geo10,geo11,geo12,geo13,geo14,geo15,geo16,geo17,geo18,geo19,geo20,geo21,geo22,geo23,geo24,geo25,geo26,geo27]; rfl

theorem root_mem {k : ℕ} (hk : 9≤ k) {b r : Position} (hr : ordered r)
    (hb : (∑ i,b i)=6) (hpos : ∀ i,0< b i → 0< r i)
    (hs : (∑ i,board k b r i)=6*k+9) (ha : anchor k (board k b r)) :
    (pack b,pack r)∈sixRoots := by
  have hsum : k*(∑ i,b i) + (∑ i,r i)=6*k+9 := by
    simpa only [Finset.mul_sum,←Finset.sum_add_distrib,board] using hs
  rw [hb,Nat.mul_comm k 6] at hsum
  have h9 : (∑ i,r i)=9 := by omega
  have hB : pack b∈sixBoards := by
    simp only [sixBoards,List.mem_filter,decide_eq_true_eq,pack_count]
    exact ⟨counts_mem 6 b hb.le,hb⟩
  have hR : pack r∈nineRows := by
    simp only [nineRows,List.mem_filter,decide_eq_true_eq,pack_count]
    exact ⟨counts_mem 9 r h9.le,h9,hr⟩
  have hp : positive (pack b) (pack r)=true := by
    simp only [positive,List.all_eq_true,List.mem_finRange,forall_const,pack_pos,decide_eq_true_eq]
    intro i
    by_cases hi : b i=0
    · exact Or.inl hi
    · exact Or.inr (hpos i (Nat.pos_of_ne_zero hi))
  have hq := quick_of_anchor hk b r h9 hpos ha
  have hpot := potential_of_anchor hk b r ha
  have check := List.all_eq_true.mp (List.all_eq_true.mp guard_table _ hB) _ hR
  simpa only [covered,hp,pack_pos,hq,hpot,Bool.true_and,Bool.not_true,Bool.false_or,decide_eq_true_eq] using check

end OMA.A347637.Blocks.Oracle.Six

open OMA.S_oeis_a347637

namespace OMA.A347637.Blocks.Oracle.Six

def multisetRank (b : Position) : ℕ :=
  (b 1+b 2+b 3+2).choose 3 + (b 2+b 3+1).choose 2 + b 3

def atlasBoundary (k : ℕ) (b r : Position) : Bool :=
  K4Atlas.classify 5 (multisetRank b) ⟨k,r 0,r 1,r 2,r 3⟩

def take (xs : List Leaf) (j a b c : ℕ) : Option Bool :=
  match xs with
  | [] => none
  | e::es => if e.j=j ∧ e.a=a ∧ e.b=b ∧ e.c=c then some e.v else take es j a b c

theorem take_ok (xs : List Leaf) (ok : xs.all leafOK=true) (j a b c : ℕ) {v : Bool}
    (h : take xs j a b c=some v) : K4Linear.Six.cert j a b c=some v := by
  induction xs with
  | nil => cases h
  | cons e xs ih =>
    obtain ⟨check,rest⟩ := Bool.and_eq_true_iff.mp ok
    simp only [take] at h
    split at h
    · rename_i eqs
      obtain ⟨rfl,rfl,rfl,rfl⟩ := eqs
      simpa only [Option.some.inj h,K4Linear.Six.fastCert_ok] using (of_decide_eq_true check : K4Linear.Six.fastCert e.j e.a e.b e.c=some e.v)
    · exact ih rest h

def known (b r : Position) : Option Bool :=
  let i := least b; let l := lastMap i
  take leafList (multisetRank (remove b i ∘ l)) (r (l 0)) (r (l 1)) (r (l 2))

private theorem last_spec (i : Fin 4) : lastMap i 0≠i ∧ lastMap i 1≠i ∧ lastMap i 2≠i ∧ lastMap i 3=i := by
  fin_cases i <;> decide

theorem known_ok (checked : leafList.all leafOK=true) {k : ℕ} (hk : 9≤ k) (ho : k%2=1) (b r : Position) {v : Bool}
    (h : known b r=some v) : normalize atlasBoundary k b r=v := by
  let i := least b
  let l := lastMap i
  have key := take_ok leafList checked (multisetRank (remove b i ∘ l)) (r (l 0)) (r (l 1)) (r (l 2)) h
  have base := K4Linear.Six.cert_ok _ _ _ _ (k:=(k:ℤ)) (by exact_mod_cast hk)
    (by exact_mod_cast ho) key
  obtain ⟨h0,h1,h2,h3⟩ : l 0≠i ∧ l 1≠i ∧ l 2≠i ∧ l 3=i := last_spec i
  change K4Atlas.classify 5 (multisetRank (remove b i ∘ l))
    ⟨k,fill k r i (l 0),fill k r i (l 1),fill k r i (l 2),fill k r i (l 3)⟩=v
  simpa only [fill,if_neg h0,if_neg h1,if_neg h2,h3,if_pos rfl,if_true,K4Linear.Six.point] using base

def rootOK (p : Counts × Counts) :=
  decide (tracePlay known 9 p.1.position p.2.position = some true)

end OMA.A347637.Blocks.Oracle.Six

open OMA.S_oeis_a347637
namespace OMA.A347637.Blocks.Oracle.Six

structure Cell where
  b : Counts
  r : Counts
  v : Bool

def cellCode (b r : Counts) :=
  ((((((b.q0*8+b.q1)*8+b.q2)*8+b.q3)*10+r.q0)*10+r.q1)*10+r.q2)*10+r.q3

inductive Book where
  | page (xs : List Cell)
  | fork (cap : ℕ) (lo hi : Book)

def Book.pageOf (key : ℕ) : Book → List Cell
  | .page xs => xs
  | .fork cap lo hi => if key≤ cap then lo.pageOf key else hi.pageOf key

def Book.all (f : Cell → Bool) : Book → Bool
  | .page xs => xs.all f
  | .fork _ lo hi => lo.all f && hi.all f

theorem Book.page_ok (t : Book) (f : Cell → Bool) (ok : t.all f=true) (key : ℕ) :
    (t.pageOf key).all f=true := by
  induction t with
  | page _ => exact ok
  | fork cap lo hi a b =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp ok
    simp only [Book.pageOf]
    split <;> first | exact a hl | exact b hr

def predict (book : Book) (n : ℕ) (b r : Position) : Option Bool :=
  let q := pack b; let s := pack r
  let key := cellCode q s
  let row := (book.pageOf key).find? fun row => decide (row.b=q ∧ row.r=s ∧ count row.r=n)
  row.map Cell.v

def iterate (f : ℕ → Position → Position → Option Bool) :
    ℕ → Position → Position → Option Bool
  | 0,b,r => known b r
  | n+1,b,r => if r (least b)=0 then known b r else
      scan (fun e : Fin 4 × Fin 4 =>
        f n (transfer b e.1 e.2 ∘ decPerm r e.1) (remove r e.1 ∘ decPerm r e.1)) (edges b)

def testCell (book : Book) (p : Cell) : Bool :=
  decide (iterate (predict book) (count p.r) p.b.position p.r.position = some p.v)

theorem lookup_step (book : Book) (ok : book.all (testCell book)=true)
    (n : ℕ) (b r : Position) {v : Bool} (h : predict book n b r=some v) :
    iterate (predict book) n b r=some v := by
  let xs := book.pageOf (cellCode (pack b) (pack r))
  let test := fun row : Cell => decide (row.b=pack b ∧ row.r=pack r ∧ count row.r=n)
  change (xs.find? test).map Cell.v=some v at h
  cases he : xs.find? test with
  | none => simp [he] at h
  | some p =>
    have hh : decide (p.b=pack b ∧ p.r=pack r ∧ count p.r=n)=true := List.find?_some (p:=test) (a:=p) he
    obtain ⟨hq,hr,hn⟩ := of_decide_eq_true hh
    have keep := book.page_ok (testCell book) ok (cellCode (pack b) (pack r))
    have good := List.all_eq_true.mp keep p (List.mem_of_find?_eq_some he)
    have claim := of_decide_eq_true good
    have val : p.v=v := by simpa [he] using h
    change iterate (predict book) (count p.r) p.b.position p.r.position = some p.v at claim
    rw [hn,hq,hr,val,pack_pos,pack_pos] at claim
    exact claim

theorem scan_refine {α : Type} (f g : α → Option Bool)
    (hg : ∀ a v,f a=some v → g a=some v) (xs : List α) {v : Bool} (h : scan f xs=some v) :
    scan g xs=some v := by
  induction xs with
  | nil => exact h
  | cons a xs ih =>
    cases he : f a with
    | none => simp [scan,he] at h
    | some w =>
      have hh := hg a w he
      cases w <;> simp only [scan,he,hh] at h ⊢
      · exact ih h
      · exact h

theorem predict_ok (book : Book) (ok : book.all (testCell book)=true)
    (n : ℕ) (b r : Position) {v : Bool} (h : predict book n b r=some v) :
    tracePlay known n b r=some v := by
  have step := lookup_step book ok n b r h
  induction n generalizing b r v with
  | zero => exact step
  | succ n ih =>
    by_cases hz : r (least b)=0
    · simpa only [tracePlay,iterate,if_pos hz] using step
    · simp only [tracePlay,iterate,if_neg hz] at step ⊢
      exact scan_refine _ _ (fun _ _ h => ih _ _ h (lookup_step book ok _ _ _ h)) _ step

end OMA.A347637.Blocks.Oracle.Six

namespace OMA.A347637.Blocks.Oracle.Six
def page0 : List Cell := [⟨⟨0,0,0,6⟩,⟨0,0,0,1⟩,true⟩,⟨⟨0,0,0,6⟩,⟨0,0,0,2⟩,true⟩,⟨⟨0,0,0,6⟩,⟨0,0,0,3⟩,true⟩,⟨⟨0,0,0,6⟩,⟨0,0,1,3⟩,false⟩,⟨⟨0,0,0,6⟩,⟨0,0,1,4⟩,true⟩,⟨⟨0,0,0,6⟩,⟨0,0,2,4⟩,false⟩,⟨⟨0,0,0,6⟩,⟨0,0,3,3⟩,false⟩,⟨⟨0,0,0,6⟩,⟨0,0,3,5⟩,false⟩]
def page1 : List Cell := [⟨⟨0,0,0,6⟩,⟨0,0,4,5⟩,true⟩,⟨⟨0,0,0,6⟩,⟨0,1,1,2⟩,false⟩,⟨⟨0,0,0,6⟩,⟨0,1,1,3⟩,true⟩,⟨⟨0,0,0,6⟩,⟨0,1,1,4⟩,false⟩,⟨⟨0,0,0,6⟩,⟨0,1,2,3⟩,false⟩,⟨⟨0,0,0,6⟩,⟨0,1,3,4⟩,false⟩,⟨⟨0,0,0,6⟩,⟨0,1,3,5⟩,true⟩,⟨⟨0,0,0,6⟩,⟨0,2,2,4⟩,false⟩]
def page2 : List Cell := [⟨⟨0,0,0,6⟩,⟨0,2,2,5⟩,true⟩,⟨⟨0,0,0,6⟩,⟨1,1,1,3⟩,false⟩,⟨⟨0,0,0,6⟩,⟨1,1,1,4⟩,true⟩,⟨⟨0,0,0,6⟩,⟨1,1,2,4⟩,false⟩,⟨⟨0,0,0,6⟩,⟨1,1,2,5⟩,true⟩,⟨⟨0,0,0,6⟩,⟨1,1,3,4⟩,true⟩,⟨⟨0,0,0,6⟩,⟨1,2,2,4⟩,true⟩,⟨⟨0,0,1,5⟩,⟨0,0,0,0⟩,false⟩]
def page3 : List Cell := [⟨⟨0,0,1,5⟩,⟨0,0,0,1⟩,false⟩,⟨⟨0,0,1,5⟩,⟨0,0,0,2⟩,false⟩,⟨⟨0,0,1,5⟩,⟨0,0,1,1⟩,false⟩,⟨⟨0,0,1,5⟩,⟨0,0,1,2⟩,false⟩,⟨⟨0,0,1,5⟩,⟨0,0,1,3⟩,false⟩,⟨⟨0,0,1,5⟩,⟨0,0,1,4⟩,false⟩,⟨⟨0,0,1,5⟩,⟨0,0,2,2⟩,false⟩,⟨⟨0,0,1,5⟩,⟨0,0,2,4⟩,false⟩]
def page4 : List Cell := [⟨⟨0,0,1,5⟩,⟨0,0,3,3⟩,false⟩,⟨⟨0,0,1,5⟩,⟨0,0,4,4⟩,false⟩,⟨⟨0,0,1,5⟩,⟨0,0,4,5⟩,true⟩,⟨⟨0,0,1,5⟩,⟨0,1,1,2⟩,false⟩,⟨⟨0,0,1,5⟩,⟨0,1,1,3⟩,false⟩,⟨⟨0,0,1,5⟩,⟨0,1,1,4⟩,false⟩,⟨⟨0,0,1,5⟩,⟨0,1,2,3⟩,false⟩,⟨⟨0,0,1,5⟩,⟨0,1,3,4⟩,false⟩]
def page5 : List Cell := [⟨⟨0,0,1,5⟩,⟨0,1,4,4⟩,true⟩,⟨⟨0,0,1,5⟩,⟨0,2,2,4⟩,false⟩,⟨⟨0,0,1,5⟩,⟨0,2,3,4⟩,true⟩,⟨⟨0,0,1,5⟩,⟨1,1,1,2⟩,true⟩,⟨⟨0,0,1,5⟩,⟨1,1,1,3⟩,false⟩,⟨⟨0,0,1,5⟩,⟨1,1,2,3⟩,true⟩,⟨⟨0,0,1,5⟩,⟨1,1,2,4⟩,false⟩,⟨⟨0,0,1,5⟩,⟨1,1,3,3⟩,false⟩]
def page6 : List Cell := [⟨⟨0,0,1,5⟩,⟨1,1,3,4⟩,true⟩,⟨⟨0,0,1,5⟩,⟨1,2,2,3⟩,false⟩,⟨⟨0,0,1,5⟩,⟨1,2,2,4⟩,true⟩,⟨⟨0,0,2,4⟩,⟨0,0,0,1⟩,false⟩,⟨⟨0,0,2,4⟩,⟨0,0,0,2⟩,false⟩,⟨⟨0,0,2,4⟩,⟨0,0,1,1⟩,false⟩,⟨⟨0,0,2,4⟩,⟨0,0,1,2⟩,false⟩,⟨⟨0,0,2,4⟩,⟨0,0,2,2⟩,false⟩]
def page7 : List Cell := [⟨⟨0,0,2,4⟩,⟨0,0,3,3⟩,false⟩,⟨⟨0,0,2,4⟩,⟨0,0,4,4⟩,false⟩,⟨⟨0,0,2,4⟩,⟨0,1,1,2⟩,false⟩,⟨⟨0,0,2,4⟩,⟨0,1,1,3⟩,false⟩,⟨⟨0,0,2,4⟩,⟨0,1,2,3⟩,false⟩,⟨⟨0,0,2,4⟩,⟨0,2,3,3⟩,false⟩,⟨⟨0,0,2,4⟩,⟨1,1,1,1⟩,false⟩,⟨⟨0,0,2,4⟩,⟨1,1,2,2⟩,false⟩]
def page8 : List Cell := [⟨⟨0,0,2,4⟩,⟨1,1,2,3⟩,false⟩,⟨⟨0,0,2,4⟩,⟨1,1,3,3⟩,false⟩,⟨⟨0,0,2,4⟩,⟨1,2,2,3⟩,false⟩,⟨⟨0,0,3,3⟩,⟨0,0,0,1⟩,true⟩,⟨⟨0,0,3,3⟩,⟨0,0,1,1⟩,true⟩,⟨⟨0,0,3,3⟩,⟨0,0,1,2⟩,true⟩,⟨⟨0,0,3,3⟩,⟨0,1,1,2⟩,false⟩,⟨⟨0,0,4,2⟩,⟨0,0,1,1⟩,false⟩]
def page9 : List Cell := [⟨⟨0,0,4,2⟩,⟨0,0,4,4⟩,false⟩,⟨⟨0,0,4,2⟩,⟨0,1,3,4⟩,false⟩,⟨⟨0,0,5,1⟩,⟨0,0,4,4⟩,false⟩,⟨⟨0,0,5,1⟩,⟨0,1,4,4⟩,true⟩,⟨⟨0,1,0,5⟩,⟨0,0,0,0⟩,false⟩,⟨⟨0,1,0,5⟩,⟨0,0,0,1⟩,false⟩,⟨⟨0,1,0,5⟩,⟨0,0,0,2⟩,false⟩,⟨⟨0,1,0,5⟩,⟨0,0,0,3⟩,false⟩]
def page10 : List Cell := [⟨⟨0,1,0,5⟩,⟨0,0,1,1⟩,false⟩,⟨⟨0,1,0,5⟩,⟨0,0,1,3⟩,false⟩,⟨⟨0,1,0,5⟩,⟨0,0,1,4⟩,false⟩,⟨⟨0,1,0,5⟩,⟨0,0,2,2⟩,false⟩,⟨⟨0,1,0,5⟩,⟨0,0,3,3⟩,false⟩,⟨⟨0,1,0,5⟩,⟨0,0,3,5⟩,false⟩,⟨⟨0,1,0,5⟩,⟨0,0,4,4⟩,false⟩,⟨⟨0,1,0,5⟩,⟨0,1,1,2⟩,false⟩]
def page11 : List Cell := [⟨⟨0,1,0,5⟩,⟨0,1,1,3⟩,false⟩,⟨⟨0,1,0,5⟩,⟨0,1,1,4⟩,false⟩,⟨⟨0,1,0,5⟩,⟨0,1,2,3⟩,false⟩,⟨⟨0,1,0,5⟩,⟨0,1,2,4⟩,true⟩,⟨⟨0,1,0,5⟩,⟨0,1,3,3⟩,true⟩,⟨⟨0,1,0,5⟩,⟨0,1,3,4⟩,false⟩,⟨⟨0,1,0,5⟩,⟨0,2,2,3⟩,true⟩,⟨⟨0,1,0,5⟩,⟨0,2,2,4⟩,false⟩]
def page12 : List Cell := [⟨⟨0,1,0,5⟩,⟨0,2,3,4⟩,true⟩,⟨⟨0,1,0,5⟩,⟨1,1,1,3⟩,false⟩,⟨⟨0,1,0,5⟩,⟨1,1,1,4⟩,false⟩,⟨⟨0,1,0,5⟩,⟨1,1,2,4⟩,false⟩,⟨⟨0,1,0,5⟩,⟨1,1,3,3⟩,false⟩,⟨⟨0,1,0,5⟩,⟨1,1,3,4⟩,true⟩,⟨⟨0,1,0,5⟩,⟨1,2,2,3⟩,false⟩,⟨⟨0,1,0,5⟩,⟨1,2,2,4⟩,true⟩]
def page13 : List Cell := [⟨⟨0,1,1,4⟩,⟨0,0,1,1⟩,false⟩,⟨⟨0,1,1,4⟩,⟨0,0,1,2⟩,false⟩,⟨⟨0,1,1,4⟩,⟨0,0,1,3⟩,true⟩,⟨⟨0,1,1,4⟩,⟨0,0,2,2⟩,false⟩,⟨⟨0,1,1,4⟩,⟨0,0,3,3⟩,false⟩,⟨⟨0,1,1,4⟩,⟨0,0,4,4⟩,false⟩,⟨⟨0,1,1,4⟩,⟨0,1,1,1⟩,true⟩,⟨⟨0,1,1,4⟩,⟨0,1,1,2⟩,true⟩]
def page14 : List Cell := [⟨⟨0,1,1,4⟩,⟨0,1,1,3⟩,false⟩,⟨⟨0,1,1,4⟩,⟨0,1,2,2⟩,true⟩,⟨⟨0,1,1,4⟩,⟨0,1,2,3⟩,false⟩,⟨⟨0,1,1,4⟩,⟨0,1,3,3⟩,true⟩,⟨⟨0,1,1,4⟩,⟨0,1,3,4⟩,false⟩,⟨⟨0,1,1,4⟩,⟨0,1,4,4⟩,true⟩,⟨⟨0,1,1,4⟩,⟨0,2,2,2⟩,false⟩,⟨⟨0,1,1,4⟩,⟨0,2,2,3⟩,true⟩]
def page15 : List Cell := [⟨⟨0,1,1,4⟩,⟨0,2,3,3⟩,false⟩,⟨⟨0,1,1,4⟩,⟨1,1,1,1⟩,false⟩,⟨⟨0,1,1,4⟩,⟨1,1,1,2⟩,false⟩,⟨⟨0,1,1,4⟩,⟨1,1,2,2⟩,false⟩,⟨⟨0,1,1,4⟩,⟨1,1,2,3⟩,false⟩,⟨⟨0,1,1,4⟩,⟨1,1,3,3⟩,false⟩,⟨⟨0,1,1,4⟩,⟨1,2,2,3⟩,false⟩,⟨⟨0,1,2,3⟩,⟨0,0,0,1⟩,false⟩]
def page16 : List Cell := [⟨⟨0,1,2,3⟩,⟨0,0,0,2⟩,false⟩,⟨⟨0,1,2,3⟩,⟨0,0,1,1⟩,false⟩,⟨⟨0,1,2,3⟩,⟨0,0,1,2⟩,false⟩,⟨⟨0,1,2,3⟩,⟨0,0,2,2⟩,false⟩,⟨⟨0,1,2,3⟩,⟨0,0,3,3⟩,false⟩,⟨⟨0,1,2,3⟩,⟨0,1,1,1⟩,false⟩,⟨⟨0,1,2,3⟩,⟨0,1,1,2⟩,false⟩,⟨⟨0,1,2,3⟩,⟨0,2,2,2⟩,false⟩]
def page17 : List Cell := [⟨⟨0,1,3,2⟩,⟨0,0,0,1⟩,false⟩,⟨⟨0,1,3,2⟩,⟨0,0,1,1⟩,false⟩,⟨⟨0,1,3,2⟩,⟨0,0,1,2⟩,true⟩,⟨⟨0,1,3,2⟩,⟨0,0,2,3⟩,true⟩,⟨⟨0,1,3,2⟩,⟨0,1,1,1⟩,false⟩,⟨⟨0,1,3,2⟩,⟨0,1,1,2⟩,false⟩,⟨⟨0,1,3,2⟩,⟨0,1,2,3⟩,false⟩,⟨⟨0,1,3,2⟩,⟨0,1,3,4⟩,false⟩]
def page18 : List Cell := [⟨⟨0,1,4,1⟩,⟨0,1,2,3⟩,false⟩,⟨⟨0,1,4,1⟩,⟨0,1,3,4⟩,false⟩,⟨⟨0,1,4,1⟩,⟨0,1,4,4⟩,true⟩,⟨⟨0,2,0,4⟩,⟨0,0,2,2⟩,false⟩,⟨⟨0,2,0,4⟩,⟨0,0,3,3⟩,false⟩,⟨⟨0,2,0,4⟩,⟨0,1,1,1⟩,true⟩,⟨⟨0,2,0,4⟩,⟨0,1,1,2⟩,false⟩,⟨⟨0,2,0,4⟩,⟨0,1,1,3⟩,false⟩]
def page19 : List Cell := [⟨⟨0,2,0,4⟩,⟨0,1,2,2⟩,true⟩,⟨⟨0,2,0,4⟩,⟨0,1,2,3⟩,false⟩,⟨⟨0,2,0,4⟩,⟨0,1,3,3⟩,true⟩,⟨⟨0,2,0,4⟩,⟨0,1,3,4⟩,false⟩,⟨⟨0,2,0,4⟩,⟨0,2,2,2⟩,false⟩,⟨⟨0,2,0,4⟩,⟨0,2,2,3⟩,true⟩,⟨⟨0,2,0,4⟩,⟨0,2,3,3⟩,false⟩,⟨⟨0,2,0,4⟩,⟨1,1,3,3⟩,false⟩]
def page20 : List Cell := [⟨⟨0,2,0,4⟩,⟨1,2,2,3⟩,false⟩,⟨⟨0,2,1,3⟩,⟨0,0,1,1⟩,false⟩,⟨⟨0,2,1,3⟩,⟨0,0,2,2⟩,false⟩,⟨⟨0,2,1,3⟩,⟨0,0,3,3⟩,false⟩,⟨⟨0,2,1,3⟩,⟨0,1,1,1⟩,false⟩,⟨⟨0,2,1,3⟩,⟨0,1,1,2⟩,false⟩,⟨⟨0,2,1,3⟩,⟨0,1,2,2⟩,true⟩,⟨⟨0,2,1,3⟩,⟨0,1,3,3⟩,true⟩]
def page21 : List Cell := [⟨⟨0,2,1,3⟩,⟨0,2,2,2⟩,false⟩,⟨⟨0,2,2,2⟩,⟨0,0,1,1⟩,false⟩,⟨⟨0,2,2,2⟩,⟨0,1,1,1⟩,false⟩,⟨⟨0,2,2,2⟩,⟨0,1,1,2⟩,false⟩,⟨⟨0,2,2,2⟩,⟨0,1,2,3⟩,false⟩,⟨⟨0,2,3,1⟩,⟨0,1,1,2⟩,false⟩,⟨⟨0,2,3,1⟩,⟨0,1,2,3⟩,false⟩,⟨⟨0,2,3,1⟩,⟨0,1,3,4⟩,false⟩]
def page22 : List Cell := [⟨⟨0,2,4,0⟩,⟨0,1,2,3⟩,false⟩,⟨⟨0,3,0,3⟩,⟨0,0,1,1⟩,false⟩,⟨⟨0,3,0,3⟩,⟨0,1,1,2⟩,false⟩,⟨⟨0,3,0,3⟩,⟨0,1,2,2⟩,true⟩,⟨⟨0,3,0,3⟩,⟨0,1,2,3⟩,false⟩,⟨⟨0,3,0,3⟩,⟨0,1,3,3⟩,true⟩,⟨⟨0,3,0,3⟩,⟨0,2,2,2⟩,false⟩,⟨⟨0,3,1,2⟩,⟨0,0,1,1⟩,false⟩]
def page23 : List Cell := [⟨⟨0,3,1,2⟩,⟨0,1,1,1⟩,false⟩,⟨⟨0,3,2,1⟩,⟨0,0,1,1⟩,false⟩,⟨⟨0,3,2,1⟩,⟨0,1,1,2⟩,false⟩,⟨⟨0,3,2,1⟩,⟨0,1,2,3⟩,false⟩,⟨⟨0,3,3,0⟩,⟨0,1,1,2⟩,false⟩,⟨⟨0,3,3,0⟩,⟨0,1,2,3⟩,false⟩,⟨⟨0,4,0,2⟩,⟨0,1,1,1⟩,true⟩,⟨⟨0,4,2,0⟩,⟨0,1,1,2⟩,false⟩]
def page24 : List Cell := [⟨⟨0,4,2,0⟩,⟨0,1,2,3⟩,false⟩,⟨⟨1,0,0,5⟩,⟨0,0,0,0⟩,false⟩,⟨⟨1,0,0,5⟩,⟨0,0,0,1⟩,false⟩,⟨⟨1,0,0,5⟩,⟨0,0,0,2⟩,false⟩,⟨⟨1,0,0,5⟩,⟨0,0,0,3⟩,false⟩,⟨⟨1,0,0,5⟩,⟨0,0,0,4⟩,true⟩,⟨⟨1,0,0,5⟩,⟨0,0,1,2⟩,true⟩,⟨⟨1,0,0,5⟩,⟨0,0,1,3⟩,false⟩]
def page25 : List Cell := [⟨⟨1,0,0,5⟩,⟨0,0,1,4⟩,false⟩,⟨⟨1,0,0,5⟩,⟨0,0,2,3⟩,true⟩,⟨⟨1,0,0,5⟩,⟨0,0,2,4⟩,false⟩,⟨⟨1,0,0,5⟩,⟨0,0,3,3⟩,false⟩,⟨⟨1,0,0,5⟩,⟨0,0,3,4⟩,true⟩,⟨⟨1,0,0,5⟩,⟨0,0,3,5⟩,false⟩,⟨⟨1,0,0,5⟩,⟨0,0,4,4⟩,false⟩,⟨⟨1,0,0,5⟩,⟨0,1,1,1⟩,true⟩]
def page26 : List Cell := [⟨⟨1,0,0,5⟩,⟨0,1,1,2⟩,false⟩,⟨⟨1,0,0,5⟩,⟨0,1,1,3⟩,true⟩,⟨⟨1,0,0,5⟩,⟨0,1,2,2⟩,true⟩,⟨⟨1,0,0,5⟩,⟨0,1,2,3⟩,false⟩,⟨⟨1,0,0,5⟩,⟨0,1,2,4⟩,true⟩,⟨⟨1,0,0,5⟩,⟨0,1,3,3⟩,true⟩,⟨⟨1,0,0,5⟩,⟨0,1,3,4⟩,false⟩,⟨⟨1,0,0,5⟩,⟨0,2,2,3⟩,true⟩]
def page27 : List Cell := [⟨⟨1,0,0,5⟩,⟨0,2,2,4⟩,false⟩,⟨⟨1,0,0,5⟩,⟨1,1,1,2⟩,true⟩,⟨⟨1,0,0,5⟩,⟨1,1,1,3⟩,false⟩,⟨⟨1,0,0,5⟩,⟨1,1,1,4⟩,false⟩,⟨⟨1,0,0,5⟩,⟨1,1,2,3⟩,true⟩,⟨⟨1,0,0,5⟩,⟨1,1,2,4⟩,false⟩,⟨⟨1,0,0,5⟩,⟨1,1,3,3⟩,false⟩,⟨⟨1,0,0,5⟩,⟨1,1,3,4⟩,true⟩]
def page28 : List Cell := [⟨⟨1,0,0,5⟩,⟨1,2,2,3⟩,false⟩,⟨⟨1,0,0,5⟩,⟨1,2,2,4⟩,true⟩,⟨⟨1,0,1,4⟩,⟨0,0,0,1⟩,true⟩,⟨⟨1,0,1,4⟩,⟨0,0,0,2⟩,true⟩,⟨⟨1,0,1,4⟩,⟨0,0,1,1⟩,false⟩,⟨⟨1,0,1,4⟩,⟨0,0,1,2⟩,false⟩,⟨⟨1,0,1,4⟩,⟨0,0,1,3⟩,true⟩,⟨⟨1,0,1,4⟩,⟨0,0,2,2⟩,false⟩]
def page29 : List Cell := [⟨⟨1,0,1,4⟩,⟨0,0,2,3⟩,true⟩,⟨⟨1,0,1,4⟩,⟨0,0,3,3⟩,false⟩,⟨⟨1,0,1,4⟩,⟨0,0,3,4⟩,true⟩,⟨⟨1,0,1,4⟩,⟨0,0,4,4⟩,false⟩,⟨⟨1,0,1,4⟩,⟨0,1,1,1⟩,true⟩,⟨⟨1,0,1,4⟩,⟨0,1,1,2⟩,false⟩,⟨⟨1,0,1,4⟩,⟨0,1,1,3⟩,false⟩,⟨⟨1,0,1,4⟩,⟨0,1,2,2⟩,true⟩]
def page30 : List Cell := [⟨⟨1,0,1,4⟩,⟨0,1,2,3⟩,false⟩,⟨⟨1,0,1,4⟩,⟨0,1,3,3⟩,true⟩,⟨⟨1,0,1,4⟩,⟨0,2,2,3⟩,true⟩,⟨⟨1,0,1,4⟩,⟨0,2,3,3⟩,false⟩,⟨⟨1,0,1,4⟩,⟨1,1,1,1⟩,false⟩,⟨⟨1,0,1,4⟩,⟨1,1,1,2⟩,false⟩,⟨⟨1,0,1,4⟩,⟨1,1,1,3⟩,true⟩,⟨⟨1,0,1,4⟩,⟨1,1,2,2⟩,false⟩]
def page31 : List Cell := [⟨⟨1,0,1,4⟩,⟨1,1,2,3⟩,false⟩,⟨⟨1,0,1,4⟩,⟨1,1,3,3⟩,false⟩,⟨⟨1,0,1,4⟩,⟨1,2,2,3⟩,false⟩,⟨⟨1,0,2,3⟩,⟨0,0,0,1⟩,false⟩,⟨⟨1,0,2,3⟩,⟨0,0,0,2⟩,false⟩,⟨⟨1,0,2,3⟩,⟨0,0,1,1⟩,false⟩,⟨⟨1,0,2,3⟩,⟨0,0,1,2⟩,false⟩,⟨⟨1,0,2,3⟩,⟨0,1,1,2⟩,false⟩]
def page32 : List Cell := [⟨⟨1,0,2,3⟩,⟨0,1,2,2⟩,true⟩,⟨⟨1,0,2,3⟩,⟨1,1,1,2⟩,false⟩,⟨⟨1,0,3,2⟩,⟨0,0,0,1⟩,false⟩,⟨⟨1,0,3,2⟩,⟨0,0,1,1⟩,false⟩,⟨⟨1,0,3,2⟩,⟨0,0,1,2⟩,true⟩,⟨⟨1,0,3,2⟩,⟨0,0,2,3⟩,true⟩,⟨⟨1,0,3,2⟩,⟨0,0,3,4⟩,true⟩,⟨⟨1,0,3,2⟩,⟨0,1,1,1⟩,true⟩]
def page33 : List Cell := [⟨⟨1,0,3,2⟩,⟨0,1,2,4⟩,true⟩,⟨⟨1,0,4,1⟩,⟨0,0,2,3⟩,true⟩,⟨⟨1,0,4,1⟩,⟨0,0,3,4⟩,true⟩,⟨⟨1,0,4,1⟩,⟨0,0,4,4⟩,false⟩,⟨⟨1,0,4,1⟩,⟨0,1,3,4⟩,false⟩,⟨⟨1,0,5,0⟩,⟨0,0,2,3⟩,true⟩,⟨⟨1,1,0,4⟩,⟨0,0,1,1⟩,false⟩,⟨⟨1,1,0,4⟩,⟨0,0,1,2⟩,true⟩]
def page34 : List Cell := [⟨⟨1,1,0,4⟩,⟨0,0,1,3⟩,false⟩,⟨⟨1,1,0,4⟩,⟨0,0,2,2⟩,false⟩,⟨⟨1,1,0,4⟩,⟨0,0,2,3⟩,true⟩,⟨⟨1,1,0,4⟩,⟨0,0,3,3⟩,false⟩,⟨⟨1,1,0,4⟩,⟨0,0,3,4⟩,true⟩,⟨⟨1,1,0,4⟩,⟨0,1,1,1⟩,true⟩,⟨⟨1,1,0,4⟩,⟨0,1,1,2⟩,false⟩,⟨⟨1,1,0,4⟩,⟨0,1,1,3⟩,false⟩]
def page35 : List Cell := [⟨⟨1,1,0,4⟩,⟨0,1,2,2⟩,true⟩,⟨⟨1,1,0,4⟩,⟨0,1,2,3⟩,false⟩,⟨⟨1,1,0,4⟩,⟨0,1,3,3⟩,true⟩,⟨⟨1,1,0,4⟩,⟨0,1,3,4⟩,false⟩,⟨⟨1,1,0,4⟩,⟨0,2,2,2⟩,false⟩,⟨⟨1,1,0,4⟩,⟨0,2,2,3⟩,true⟩,⟨⟨1,1,0,4⟩,⟨0,2,3,3⟩,false⟩,⟨⟨1,1,0,4⟩,⟨1,1,1,1⟩,false⟩]
def page36 : List Cell := [⟨⟨1,1,0,4⟩,⟨1,1,1,3⟩,true⟩,⟨⟨1,1,0,4⟩,⟨1,1,2,2⟩,false⟩,⟨⟨1,1,0,4⟩,⟨1,1,2,3⟩,true⟩,⟨⟨1,1,0,4⟩,⟨1,1,3,3⟩,false⟩,⟨⟨1,1,0,4⟩,⟨1,1,3,4⟩,true⟩,⟨⟨1,1,0,4⟩,⟨1,2,2,3⟩,false⟩,⟨⟨1,1,1,3⟩,⟨0,0,1,1⟩,false⟩,⟨⟨1,1,1,3⟩,⟨0,0,1,2⟩,false⟩]
def page37 : List Cell := [⟨⟨1,1,1,3⟩,⟨0,0,2,2⟩,false⟩,⟨⟨1,1,1,3⟩,⟨0,0,3,3⟩,false⟩,⟨⟨1,1,1,3⟩,⟨0,1,1,1⟩,false⟩,⟨⟨1,1,1,3⟩,⟨0,1,1,2⟩,false⟩,⟨⟨1,1,1,3⟩,⟨0,1,2,2⟩,true⟩,⟨⟨1,1,1,3⟩,⟨0,2,2,2⟩,false⟩,⟨⟨1,1,1,3⟩,⟨1,1,1,2⟩,false⟩,⟨⟨1,1,1,3⟩,⟨1,1,2,2⟩,false⟩]
def page38 : List Cell := [⟨⟨1,1,1,3⟩,⟨1,1,3,3⟩,false⟩,⟨⟨1,1,2,2⟩,⟨0,0,1,1⟩,true⟩,⟨⟨1,1,2,2⟩,⟨0,0,1,2⟩,false⟩,⟨⟨1,1,2,2⟩,⟨0,0,2,3⟩,false⟩,⟨⟨1,1,2,2⟩,⟨0,1,1,1⟩,false⟩,⟨⟨1,1,2,2⟩,⟨1,1,1,1⟩,true⟩,⟨⟨1,1,3,1⟩,⟨0,0,1,2⟩,true⟩,⟨⟨1,1,3,1⟩,⟨0,0,2,3⟩,true⟩]
def page39 : List Cell := [⟨⟨1,1,3,1⟩,⟨0,0,3,4⟩,true⟩,⟨⟨1,1,3,1⟩,⟨0,1,1,1⟩,false⟩,⟨⟨1,1,3,1⟩,⟨0,1,1,2⟩,false⟩,⟨⟨1,1,3,1⟩,⟨0,1,2,3⟩,false⟩,⟨⟨1,1,3,1⟩,⟨0,1,3,4⟩,false⟩,⟨⟨1,1,4,0⟩,⟨0,0,2,3⟩,true⟩,⟨⟨1,1,4,0⟩,⟨0,1,2,3⟩,false⟩,⟨⟨1,2,0,3⟩,⟨0,0,1,2⟩,true⟩]
def page40 : List Cell := [⟨⟨1,2,0,3⟩,⟨0,0,2,2⟩,false⟩,⟨⟨1,2,0,3⟩,⟨0,0,2,3⟩,true⟩,⟨⟨1,2,0,3⟩,⟨0,0,3,3⟩,false⟩,⟨⟨1,2,0,3⟩,⟨0,1,1,2⟩,false⟩,⟨⟨1,2,0,3⟩,⟨0,1,2,2⟩,true⟩,⟨⟨1,2,0,3⟩,⟨0,1,2,3⟩,false⟩,⟨⟨1,2,0,3⟩,⟨0,1,3,3⟩,true⟩,⟨⟨1,2,0,3⟩,⟨0,2,2,2⟩,false⟩]
def page41 : List Cell := [⟨⟨1,2,0,3⟩,⟨1,1,1,2⟩,false⟩,⟨⟨1,2,0,3⟩,⟨1,1,2,2⟩,false⟩,⟨⟨1,2,0,3⟩,⟨1,1,3,3⟩,false⟩,⟨⟨1,2,1,2⟩,⟨0,0,1,1⟩,false⟩,⟨⟨1,2,1,2⟩,⟨0,1,1,1⟩,false⟩,⟨⟨1,2,1,2⟩,⟨1,1,1,1⟩,true⟩,⟨⟨1,2,2,1⟩,⟨0,0,1,2⟩,true⟩,⟨⟨1,2,2,1⟩,⟨0,0,2,3⟩,true⟩]
def page42 : List Cell := [⟨⟨1,2,2,1⟩,⟨0,1,1,1⟩,false⟩,⟨⟨1,2,2,1⟩,⟨0,1,1,2⟩,false⟩,⟨⟨1,2,2,1⟩,⟨0,1,2,3⟩,false⟩,⟨⟨1,2,3,0⟩,⟨0,0,1,2⟩,true⟩,⟨⟨1,2,3,0⟩,⟨0,0,2,3⟩,true⟩,⟨⟨1,2,3,0⟩,⟨0,1,1,2⟩,false⟩,⟨⟨1,2,3,0⟩,⟨0,1,2,3⟩,false⟩,⟨⟨1,3,0,2⟩,⟨0,0,1,1⟩,false⟩]
def page43 : List Cell := [⟨⟨1,3,0,2⟩,⟨0,1,1,1⟩,true⟩,⟨⟨1,3,0,2⟩,⟨1,1,1,1⟩,false⟩,⟨⟨1,3,1,1⟩,⟨0,0,1,1⟩,false⟩,⟨⟨1,3,1,1⟩,⟨0,1,1,1⟩,false⟩,⟨⟨1,3,2,0⟩,⟨0,0,1,2⟩,true⟩,⟨⟨1,3,2,0⟩,⟨0,0,2,3⟩,true⟩,⟨⟨1,3,2,0⟩,⟨0,1,1,2⟩,false⟩,⟨⟨1,3,2,0⟩,⟨0,1,2,3⟩,false⟩]
def page44 : List Cell := [⟨⟨2,0,0,4⟩,⟨1,1,1,1⟩,false⟩,⟨⟨2,0,0,4⟩,⟨1,1,1,3⟩,false⟩,⟨⟨2,0,0,4⟩,⟨1,1,2,2⟩,false⟩,⟨⟨2,0,0,4⟩,⟨1,1,3,3⟩,false⟩,⟨⟨2,0,0,4⟩,⟨1,2,2,3⟩,false⟩,⟨⟨2,0,1,3⟩,⟨1,1,1,2⟩,false⟩,⟨⟨2,0,2,2⟩,⟨1,1,1,1⟩,false⟩,⟨⟨2,1,0,3⟩,⟨1,1,1,2⟩,false⟩]
def page45 : List Cell := [⟨⟨2,1,0,3⟩,⟨1,1,2,2⟩,false⟩,⟨⟨2,1,0,3⟩,⟨1,1,3,3⟩,false⟩,⟨⟨2,1,1,2⟩,⟨0,1,1,1⟩,true⟩,⟨⟨2,1,1,2⟩,⟨1,1,1,1⟩,true⟩,⟨⟨2,2,0,2⟩,⟨0,1,1,1⟩,true⟩,⟨⟨2,2,0,2⟩,⟨1,1,1,1⟩,false⟩,⟨⟨3,0,1,2⟩,⟨1,1,1,1⟩,false⟩,⟨⟨3,1,0,2⟩,⟨1,1,1,1⟩,false⟩]
def seedBook : Book := (.fork 2020011 (.fork 690112 (.fork 130134 (.fork 60224 (.fork 60035 (.page page0) (.page page1)) (.fork 130000 (.page page2) (.fork 130024 (.page page3) (.page page4)))) (.fork 201122 (.fork 131133 (.page page5) (.fork 200022 (.page page6) (.page page7))) (.fork 340011 (.page page8) (.fork 690003 (.page page9) (.page page10))))) (.fork 830222 (.fork 760112 (.fork 690224 (.page page11) (.fork 691224 (.page page12) (.page page13))) (.fork 760223 (.page page14) (.fork 830001 (.page page15) (.page page16)))) (.fork 1321133 (.fork 900134 (.page page17) (.fork 1320113 (.page page18) (.page page19))) (.fork 1390133 (.page page20) (.fork 1530134 (.page page21) (.page page22)))))) (.fork 5800012 (.fork 5171134 (.fork 5170013 (.fork 2720112 (.page page23) (.page page24)) (.fork 5170111 (.page page25) (.fork 5170223 (.page page26) (.page page27)))) (.fork 5241122 (.fork 5240022 (.page page28) (.fork 5240122 (.page page29) (.page page30))) (.fork 5310112 (.page page31) (.fork 5380111 (.page page32) (.page page33))))) (.fork 6430012 (.fork 5870012 (.fork 5800113 (.page page34) (.fork 5801111 (.page page35) (.page page36))) (.fork 5871122 (.page page37) (.fork 6010023 (.page page38) (.page page39)))) (.fork 7060011 (.fork 6430222 (.page page40) (.fork 6570023 (.page page41) (.page page42))) (.fork 7200123 (.page page43) (.fork 10911112 (.page page44) (.page page45)))))))
end OMA.A347637.Blocks.Oracle.Six

namespace OMA.A347637.Blocks.Oracle.Six
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem checkedPage0 : page0.all (testCell seedBook)=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem checkedPage1 : page1.all (testCell seedBook)=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem checkedPage2 : page2.all (testCell seedBook)=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem checkedPage3 : page3.all (testCell seedBook)=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem checkedPage4 : page4.all (testCell seedBook)=true := by decide +kernel
end OMA.A347637.Blocks.Oracle.Six

namespace OMA.A347637.Blocks.Oracle.Six
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem checkedPage5 : page5.all (testCell seedBook)=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem checkedPage6 : page6.all (testCell seedBook)=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem checkedPage7 : page7.all (testCell seedBook)=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem checkedPage8 : page8.all (testCell seedBook)=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem checkedPage9 : page9.all (testCell seedBook)=true := by decide +kernel
end OMA.A347637.Blocks.Oracle.Six

namespace OMA.A347637.Blocks.Oracle.Six
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem checkedPage10 : page10.all (testCell seedBook)=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem checkedPage11 : page11.all (testCell seedBook)=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem checkedPage12 : page12.all (testCell seedBook)=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem checkedPage13 : page13.all (testCell seedBook)=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem checkedPage14 : page14.all (testCell seedBook)=true := by decide +kernel
end OMA.A347637.Blocks.Oracle.Six

namespace OMA.A347637.Blocks.Oracle.Six
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem checkedPage15 : page15.all (testCell seedBook)=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem checkedPage16 : page16.all (testCell seedBook)=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem checkedPage17 : page17.all (testCell seedBook)=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem checkedPage18 : page18.all (testCell seedBook)=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem checkedPage19 : page19.all (testCell seedBook)=true := by decide +kernel
end OMA.A347637.Blocks.Oracle.Six

namespace OMA.A347637.Blocks.Oracle.Six
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem checkedPage20 : page20.all (testCell seedBook)=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem checkedPage21 : page21.all (testCell seedBook)=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem checkedPage22 : page22.all (testCell seedBook)=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem checkedPage23 : page23.all (testCell seedBook)=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem checkedPage24 : page24.all (testCell seedBook)=true := by decide +kernel
end OMA.A347637.Blocks.Oracle.Six

namespace OMA.A347637.Blocks.Oracle.Six
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem checkedPage25 : page25.all (testCell seedBook)=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem checkedPage26 : page26.all (testCell seedBook)=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem checkedPage27 : page27.all (testCell seedBook)=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem checkedPage28 : page28.all (testCell seedBook)=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem checkedPage29 : page29.all (testCell seedBook)=true := by decide +kernel
end OMA.A347637.Blocks.Oracle.Six

namespace OMA.A347637.Blocks.Oracle.Six
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem checkedPage30 : page30.all (testCell seedBook)=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem checkedPage31 : page31.all (testCell seedBook)=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem checkedPage32 : page32.all (testCell seedBook)=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem checkedPage33 : page33.all (testCell seedBook)=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem checkedPage34 : page34.all (testCell seedBook)=true := by decide +kernel
end OMA.A347637.Blocks.Oracle.Six

namespace OMA.A347637.Blocks.Oracle.Six
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem checkedPage35 : page35.all (testCell seedBook)=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem checkedPage36 : page36.all (testCell seedBook)=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem checkedPage37 : page37.all (testCell seedBook)=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem checkedPage38 : page38.all (testCell seedBook)=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem checkedPage39 : page39.all (testCell seedBook)=true := by decide +kernel
end OMA.A347637.Blocks.Oracle.Six

namespace OMA.A347637.Blocks.Oracle.Six
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem checkedPage40 : page40.all (testCell seedBook)=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem checkedPage41 : page41.all (testCell seedBook)=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem checkedPage42 : page42.all (testCell seedBook)=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem checkedPage43 : page43.all (testCell seedBook)=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem checkedPage44 : page44.all (testCell seedBook)=true := by decide +kernel
end OMA.A347637.Blocks.Oracle.Six

namespace OMA.A347637.Blocks.Oracle.Six
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem checkedPage45 : page45.all (testCell seedBook)=true := by decide +kernel
end OMA.A347637.Blocks.Oracle.Six

namespace OMA.A347637.Blocks.Oracle.Six
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
private theorem short0 : leafGroup0.all leafOK=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
private theorem short1 : leafGroup1.all leafOK=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
private theorem short2 : leafGroup2.all leafOK=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
private theorem short3 : leafGroup3.all leafOK=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
private theorem short4 : leafGroup4.all leafOK=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
private theorem short5 : leafGroup5.all leafOK=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
private theorem short6 : leafGroup6.all leafOK=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
private theorem short7 : leafGroup7.all leafOK=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
private theorem short8 : leafGroup8.all leafOK=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
private theorem short9 : leafGroup9.all leafOK=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
private theorem short10 : leafGroup10.all leafOK=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
private theorem short11 : leafGroup11.all leafOK=true := by decide +kernel
theorem leafList_ok : leafList.all leafOK=true := by
  simp only [leafList,List.all_append,short0, short1, short2, short3, short4, short5, short6, short7, short8, short9, short10, short11]; rfl
end OMA.A347637.Blocks.Oracle.Six

open OMA.S_oeis_a347637
namespace OMA.A347637.Blocks.Oracle.Six
private theorem book_of_pages (f : Cell → Bool)
    (h0 : page0.all f=true) (h1 : page1.all f=true) (h2 : page2.all f=true) (h3 : page3.all f=true) (h4 : page4.all f=true) (h5 : page5.all f=true) (h6 : page6.all f=true) (h7 : page7.all f=true) (h8 : page8.all f=true) (h9 : page9.all f=true) (h10 : page10.all f=true) (h11 : page11.all f=true) (h12 : page12.all f=true) (h13 : page13.all f=true) (h14 : page14.all f=true) (h15 : page15.all f=true) (h16 : page16.all f=true) (h17 : page17.all f=true) (h18 : page18.all f=true) (h19 : page19.all f=true) (h20 : page20.all f=true) (h21 : page21.all f=true) (h22 : page22.all f=true) (h23 : page23.all f=true) (h24 : page24.all f=true) (h25 : page25.all f=true) (h26 : page26.all f=true) (h27 : page27.all f=true) (h28 : page28.all f=true) (h29 : page29.all f=true) (h30 : page30.all f=true) (h31 : page31.all f=true) (h32 : page32.all f=true) (h33 : page33.all f=true) (h34 : page34.all f=true) (h35 : page35.all f=true) (h36 : page36.all f=true) (h37 : page37.all f=true) (h38 : page38.all f=true) (h39 : page39.all f=true) (h40 : page40.all f=true) (h41 : page41.all f=true) (h42 : page42.all f=true) (h43 : page43.all f=true) (h44 : page44.all f=true) (h45 : page45.all f=true) : seedBook.all f=true :=
  (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨h0,h1⟩),(Bool.and_eq_true_iff.mpr ⟨h2,(Bool.and_eq_true_iff.mpr ⟨h3,h4⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨h5,(Bool.and_eq_true_iff.mpr ⟨h6,h7⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨h8,(Bool.and_eq_true_iff.mpr ⟨h9,h10⟩)⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨h11,(Bool.and_eq_true_iff.mpr ⟨h12,h13⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨h14,(Bool.and_eq_true_iff.mpr ⟨h15,h16⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨h17,(Bool.and_eq_true_iff.mpr ⟨h18,h19⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨h20,(Bool.and_eq_true_iff.mpr ⟨h21,h22⟩)⟩)⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨h23,h24⟩),(Bool.and_eq_true_iff.mpr ⟨h25,(Bool.and_eq_true_iff.mpr ⟨h26,h27⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨h28,(Bool.and_eq_true_iff.mpr ⟨h29,h30⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨h31,(Bool.and_eq_true_iff.mpr ⟨h32,h33⟩)⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨h34,(Bool.and_eq_true_iff.mpr ⟨h35,h36⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨h37,(Bool.and_eq_true_iff.mpr ⟨h38,h39⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨h40,(Bool.and_eq_true_iff.mpr ⟨h41,h42⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨h43,(Bool.and_eq_true_iff.mpr ⟨h44,h45⟩)⟩)⟩)⟩)⟩)⟩)
private theorem book_ok : seedBook.all (testCell seedBook)=true :=
  book_of_pages _ checkedPage0 checkedPage1 checkedPage2 checkedPage3 checkedPage4 checkedPage5 checkedPage6 checkedPage7 checkedPage8 checkedPage9 checkedPage10 checkedPage11 checkedPage12 checkedPage13 checkedPage14 checkedPage15 checkedPage16 checkedPage17 checkedPage18 checkedPage19 checkedPage20 checkedPage21 checkedPage22 checkedPage23 checkedPage24 checkedPage25 checkedPage26 checkedPage27 checkedPage28 checkedPage29 checkedPage30 checkedPage31 checkedPage32 checkedPage33 checkedPage34 checkedPage35 checkedPage36 checkedPage37 checkedPage38 checkedPage39 checkedPage40 checkedPage41 checkedPage42 checkedPage43 checkedPage44 checkedPage45
def bookSeed (p : Counts × Counts) : Bool :=
  decide (predict seedBook 9 p.1.position p.2.position = some true)
private theorem roots_ok : sixRoots.all bookSeed=true := by decide +kernel

theorem six_seed {k : ℕ} (hk : 9≤ k) (ho : k%2=1) (b r : Position) (hr : ordered r)
    (hb : (∑ i,b i)=6) (hpos : ∀ i,0< b i→0< r i) (hs : (∑ i,board k b r i)=6*k+9)
    (ha : anchor k (board k b r)) : play atlasBoundary k (∑ i,r i) b r=true := by
  have hm := root_mem hk hr hb hpos hs ha
  have h := List.all_eq_true.mp roots_ok (pack b,pack r) hm
  have ev := of_decide_eq_true h
  have cert := predict_ok seedBook book_ok 9 (pack b).position (pack r).position ev
  have res := tracePlay_ok (low:=atlasBoundary) (known:=known) (k:=k)
    (fun b r _ hh => known_ok leafList_ok hk ho b r hh) _ _ _ cert
  have hsum : k*(∑ i,b i)+(∑ i,r i)=6*k+9 := by
    simpa only [Finset.mul_sum,←Finset.sum_add_distrib,board] using hs
  rw [hb,Nat.mul_comm k 6] at hsum
  simpa only [pack_pos,show (∑ i,r i)=9 by omega] using res

end OMA.A347637.Blocks.Oracle.Six

open OMA.S_oeis_a347637
namespace OMA.A347637.Blocks.Oracle.Six

theorem all_of_five {k : ℕ} (hk : 9≤ k) (ho : k%2=1) (P : Position → Position → Prop)
    (small : ∀ b r, ordered r → (∑ i,b i)≤5 → (∀ i,r i≤ k) → (∑ i,board k b r i)≤6*k+9 →
      (nextWins k (board k b r)=false ↔ P b r))
    (boundary : ∀ b r, (∑ i,b i)=5 → (atlasBoundary k b r=true ↔ P b r))
    (seeds : ∀ b r, ordered r → 3≤(∑ i,b i) → (∑ i,b i)≤5 → (∀ i,r i≤ k) →
      (∀ i,0< b i→0< r i) → (∑ i,board k b r i)=6*k+9 → anchor k (board k b r) → P b r)
    (m : ℕ) : ∃ p : Position, (∑ i,p i)=m ∧ nextWins k p=false := by
  apply all_of_sorted_anchors hk (hybrid atlasBoundary P k)
    (exact_six atlasBoundary P k (6*k+9) small boundary) _ m
  intro b r hr h3 h6 cap hp total anchor
  by_cases hs : (∑ i,b i)=6
  · simpa only [hybrid,if_pos hs] using six_seed hk ho b r hr hs hp total anchor
  · simpa only [hybrid,if_neg hs] using seeds b r hr h3 (by omega) cap hp total anchor

end OMA.A347637.Blocks.Oracle.Six
end

section
open OMA.S_oeis_a347637

namespace OMA.A347637.Blocks

private theorem omitted_total (p : Position) (i j s : Fin 4)
    (hij : i≠j) (his : i≠s) (hjs : j≠s) :
    ∃ v : Fin 4, (∑ w,p w)=p v+(p i+p j+p s) := by
  fin_cases i <;> fin_cases j <;> fin_cases s <;>
    simp_all [Fin.sum_univ_succ] <;>
    first | exact ⟨0,by omega⟩ | exact ⟨1,by omega⟩ | exact ⟨2,by omega⟩ | exact ⟨3,by omega⟩

/-- Every direct anchor has a distinguished residual equal to 4 or 5, even
before sorting the residuals. This follows from the seven permitted side sums. -/
theorem anchor_residual {k : ℕ} {b r : Position} (hk : 9≤ k) (hr : ∀ i,r i≤ k)
    (ht : (∑ i,board k b r i)=6*k+9) (ha : anchor k (board k b r)) :
    ∃ i : Fin 4, r i=4 ∨ r i=5 := by
  obtain ⟨i,j,s,hij,his,hjs,_,_,_,_,tag,l,_,_,hsl⟩ := ha
  obtain ⟨v,hv⟩ := omitted_total (board k b r) i j s hij his hjs
  rw [ht,hsl] at hv
  have he : Phases.tagPhase tag≤1 := by fin_cases tag <;> decide
  have hz : k*(b v+l)+(r v+4+Phases.tagPhase tag)=6*k+9 := by
    rw [Nat.mul_add,Nat.mul_comm k l]
    unfold board at hv
    omega
  have hvle := hr v
  have hbl : b v+l=6 := by
    by_contra heq
    by_cases hlow : b v+l≤5
    · have := Nat.mul_le_mul_left k hlow
      omega
    · have := Nat.mul_le_mul_left k (show 7≤ b v+l by omega)
      omega
  rw [hbl] at hz
  exact ⟨v,by omega⟩

/-- When a six-block board of total at most 6k+9 normalizes to five blocks,
some residual on a different heap is at most three. -/
theorem six_normalize_small {k : ℕ} {b r : Position} (hb : (∑ w,b w)=6)
    (ht : (∑ w,board k b r w)≤6*k+9) (i : Fin 4) :
    ∃ j : Fin 4, j≠i ∧ fill k r i j≤3 := by
  have hsum : (∑ w,r w)≤9 := by
    have h : k*(∑ w,b w)+(∑ w,r w)≤6*k+9 := by
      rw [Finset.mul_sum,← Finset.sum_add_distrib]
      exact ht
    rw [hb] at h
    omega
  by_contra! hn
  have g (j : Fin 4) (h : j≠i) : 4≤ r j := by
    have hsmall := hn j h
    simp [fill,h] at hsmall
    omega
  have h0 := g 0
  have h1 := g 1
  have h2 := g 2
  have h3 := g 3
  fin_cases i <;> simp [Fin.sum_univ_succ] at * <;> omega

theorem ordinary_keeps_small {r : Position} {M : ℕ} (h : ∃ i, r i≤ M) (s : Fin 4)
    (σ : LabelPerm) : ∃ i, (remove r s ∘ σ) i≤ M := by
  obtain ⟨i,hi⟩ := h
  refine ⟨σ.symm i,?_⟩
  by_cases he : i=s <;> simp [Function.comp_apply,remove,he] at * <;> omega

end OMA.A347637.Blocks
end

section
open OMA.S_oeis_a347637
namespace OMA.A347637.Blocks.ParityStrategy
theorem of_odd_anchors {k : ℕ} (hk : 9 ≤ k) (P : Position → Position → Prop)
    (correct : ∀ b r, ordered r → (∑ i,b i)≤6 → (∀ i,r i≤ k) →
      (∑ i,board k b r i)≤6*k+9 → Orients (∑ i,board k b r i) (P b r) (nextWins k (board k b r)=false))
    (seeds : ∀ b r, ordered r → 3≤(∑ i,b i) → (∑ i,b i)≤6 →
      (∀ i, r i≤ k) → (∀ i, 0< b i → 0< r i) → (∑ i,board k b r i)=6*k+9 →
      anchor k (board k b r) → P b r)
    (m : ℕ) : ∃ p : Position, (∑ i,p i)=m ∧ nextWins k p = false := by
  apply Phases.of_seven_slices (by omega) _ m
  intro tag x y z l hxy hyz hcap hsides htag hl hsum
  let p : Position := ![6*k+9-(x+y+z),x,y,z]
  have ht : (∑ i,p i)=6*k+9 := by simp [p,Fin.sum_univ_succ]; omega
  have ha : anchor k p := ⟨1,2,3,by decide,by decide,by decide,hxy,hyz,hcap,hsides,
    tag,l,htag,hl,hsum⟩
  obtain ⟨b,r,σ,he,ho,hlo,hhi,hc,hpos,htot,hd⟩ := sorted_anchor_rep hk p ht ha
  have step := correct b r ho hhi hc htot.le
  rw [Orients,htot,if_pos (by omega)] at step
  have hgood := step (seeds b r ho hlo hhi hc hpos htot hd)
  change nextWins k p=false
  rw [←he,relabel_outcome,hgood]


end OMA.A347637.Blocks.ParityStrategy
open OMA.A347637.Blocks.ParityStrategy

namespace OMA.A347637.Blocks.Oracle.Six
theorem reachable_six (low : Boundary) (P : Position → Position → Prop) (k : ℕ)
    (small : ∀ b r, ordered r → (∑ i,b i)≤5 → (∀ i,r i≤ k) → (∑ i,board k b r i)≤6*k+9 →
      Orients (∑ i,board k b r i) (P b r) (nextWins k (board k b r)=false))
    (boundary : ∀ b r, (∑ i,b i)=5 → (∃ v,r v≤5) → (low k b r=true ↔ P b r)) :
    ∀ b r, ordered r → (∑ i,b i)≤6 → (∀ i,r i≤ k) → (∑ i,board k b r i)≤6*k+9 →
      Orients (∑ i,board k b r i) (hybrid low P k b r) (nextWins k (board k b r)=false) := by
  apply sorted_oriented (hybrid low P k) (fun b _ => (∑ i,b i)≤5)
  · intro b r hr _ hc hT hn
    simpa [hybrid,show (∑ i,b i)≠6 by omega] using small b r hr hn hc hT
  · intro b r hr hb _ ht hn hz
    have h6 : (∑ i,b i)=6 := by omega
    have hzero := least_zero hr hz
    obtain ⟨j,hj,_⟩ := hz
    have hi := least_pos b ⟨j,hj⟩
    have hsum := remove_sum b (least b) hi
    have h5 : (∑ i,(remove b (least b) ∘ putLast (least b)) i)=5 := by
      rw [relabel_total]
      omega
    refine ⟨least b,hi,hzero,?_⟩
    simp only [hybrid,h6,if_true,h5,show (5:ℕ)≠6 by decide,if_false]
    rw [at_zero low k _ b r hzero]
    obtain ⟨v,_,small⟩ := six_normalize_small h6 ht (least b)
    apply boundary _ _ h5
    refine ⟨(putLast (least b)).symm v,?_⟩
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using (show fill k r (least b) v≤5 by omega)
  · intro b r _ hb _ _ hn hp
    apply of_equiv
    have h6 : (∑ i,b i)=6 := by omega
    have hex : ∃ i,0< b i := by
      by_contra! h
      have he (i : Fin 4) : b i=0 := by have := h i; omega
      simp [he] at h6
    have hpos := hp (least b) (least_pos b hex)
    have hsum : 0<(∑ i,r i) := by
      generalize hi : least b = i at hpos
      fin_cases i <;> simp [Fin.sum_univ_succ] at hpos ⊢ <;> omega
    obtain ⟨n,hs⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hsum)
    simp only [hybrid,h6,if_true,hs,play,if_neg (Nat.ne_of_gt hpos),edgeValue_iff]
    apply forall_congr'
    intro i
    apply forall_congr'
    intro j
    apply forall_congr'
    intro hij
    apply forall_congr'
    intro hi
    have ht := transfer_sum b i j hij hi
    have hd := remove_sum r i (hp i hi)
    have ht' : (∑ v,(transfer b i j ∘ decPerm r i) v)=6 := by rw [relabel_total,ht,h6]
    have hd' : (∑ v,(remove r i ∘ decPerm r i) v)=n := by rw [relabel_total]; omega
    rw [ht',hd',if_pos rfl]


theorem all_of_reachable_five {k : ℕ} (hk : 9≤ k) (ho : k%2=1) (P : Position → Position → Prop)
    (small : ∀ b r, ordered r → (∑ i,b i)≤5 → (∀ i,r i≤ k) → (∑ i,board k b r i)≤6*k+9 →
      Orients (∑ i,board k b r i) (P b r) (nextWins k (board k b r)=false))
    (boundary : ∀ b r, (∑ i,b i)=5 → (∃ v,r v≤5) → (atlasBoundary k b r=true ↔ P b r))
    (seeds : ∀ b r, ordered r → 3≤(∑ i,b i) → (∑ i,b i)≤5 → (∀ i,r i≤ k) →
      (∀ i,0< b i→0< r i) → (∑ i,board k b r i)=6*k+9 → anchor k (board k b r) → P b r)
    (m : ℕ) : ∃ p : Position, (∑ i,p i)=m ∧ nextWins k p=false := by
  apply of_odd_anchors hk (hybrid atlasBoundary P k)
    (reachable_six atlasBoundary P k small boundary) _ m
  intro b r hr h3 h6 cap hp total anchor
  by_cases hs : (∑ i,b i)=6
  · simpa only [hybrid,if_pos hs] using six_seed hk ho b r hr hs hp total anchor
  · simpa only [hybrid,if_neg hs] using seeds b r hr h3 (by omega) cap hp total anchor


end OMA.A347637.Blocks.Oracle.Six
end

section
namespace K4Atlas
open K4Guard K4Linear

def moveOK : List Nat → Bool
  | [] => false
  | v::vs => (v == 1) == !(vs.any (· == 1))

def moveEvidence (ts : List Tree) (fs : Facts) : Bool :=
  match ts with
  | [] => false
  | root::children =>
    match root.partialEval fs with
    | none => false
    | some v => if v=1
      then children.all (fun t => t.partialEval fs == some 0)
      else children.any (fun t => t.partialEval fs == some 1)

theorem moveEvidence_sound {g : Nat → Bool} {fs : Facts} (h : agree g fs) (ts : List Tree)
    (ev : moveEvidence ts fs = true) : moveOK (ts.map (Tree.eval g)) = true := by
  cases ts with
  | nil => simp [moveEvidence] at ev
  | cons t rest =>
    cases he : t.partialEval fs with
    | none => simp [moveEvidence,he] at ev
    | some v =>
      have hv := Tree.partial_ok g h t v he
      by_cases one : v=1
      · rw [one] at he hv
        simp only [moveEvidence,he,ite_true,List.all_eq_true,beq_iff_eq] at ev
        have no : (rest.map (Tree.eval g)).any (· == 1)=false := by
          apply Bool.eq_false_iff.mpr
          intro yes
          obtain ⟨_,hx,hy⟩ := List.any_eq_true.mp yes
          obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
          have z := Tree.partial_ok g h u 0 (ev u hu)
          simp [z] at hy
        simp [moveOK,hv,no]
      · simp only [moveEvidence,he,one,ite_false,List.any_eq_true,beq_iff_eq] at ev
        obtain ⟨u,hu,proof⟩ := ev
        have yes : (rest.map (Tree.eval g)).any (· == 1)=true :=
          List.any_eq_true.mpr ⟨u.eval g,List.mem_map.mpr ⟨u,hu,rfl⟩,by
            simp [Tree.partial_ok g h u 1 proof]⟩
        simp [moveOK,hv,one,yes]

def validate (cs : Array Facts) (accept : Facts → Bool) : Cover → Facts → Bool
  | .good,fs => accept fs
  | .bad i,fs => (cs[i]?).any (fun premise => premise.all (fun p => decide (p∈fs)))
  | .branch i l r,fs => validate cs accept l ((i,true)::fs) && validate cs accept r ((i,false)::fs)

theorem validate_sound {cs : Array Facts} {g : Nat → Bool} {P : Prop} {accept : Facts → Bool}
    (theory : ∀ c∈cs.toList, ¬agree g c)
    (conclusion : ∀ fs, agree g fs → accept fs = true → P) :
    ∀ tr fs, agree g fs → validate cs accept tr fs = true → P
  | .good,fs,ha,hv => conclusion fs ha hv
  | .bad i,fs,ha,hv => by
    simp only [validate,Option.any_eq_true, List.all_eq_true,decide_eq_true_eq] at hv
    obtain ⟨c,hc,hf⟩ := hv
    have hi := Array.mem_of_getElem? hc
    exact False.elim (theory c (by simpa using hi) (fun x hx => ha x (hf x hx)))
  | .branch i l r,fs,ha,hv => by
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp hv
    cases he : g i with
    | true =>
      apply validate_sound theory conclusion l _ _ hl
      intro p hp
      rcases List.mem_cons.mp hp with h|h
      · simpa [h] using he
      · exact ha p h
    | false =>
      apply validate_sound theory conclusion r _ _ hr
      intro p hp
      rcases List.mem_cons.mp hp with h|h
      · simpa [h] using he
      · exact ha p h

theorem validate_moves {cs : Array Facts} {g : Nat → Bool} {fs : Facts} {ts : List Tree}
    (theory : ∀ c∈cs.toList, ¬agree g c) (start : agree g fs) (tr : Cover)
    (chk : validate cs (moveEvidence ts) tr fs = true) : moveOK (ts.map (Tree.eval g)) = true :=
  validate_sound theory (fun _ ha hov => moveEvidence_sound ha ts hov) tr fs start chk

end K4Atlas
end

section
namespace K4Atlas
open K4Guard K4Linear

def lower (s : Nat) (x : V) : V :=
  ⟨x.a, x.b-(if s=1 then 1 else 0), x.c-(if s=2 then 1 else 0),
        x.d-(if s=3 then 1 else 0), x.e-(if s=4 then 1 else 0)⟩

def decrement (s : Nat) (w : V) : Int :=
  (if s=1 then w.b else 0) + (if s=2 then w.c else 0) +
  (if s=3 then w.d else 0) + (if s=4 then w.e else 0)

theorem dot_lower (s : Nat) (w x : V) : w.dot (lower s x)=w.dot x-decrement s w := by
  unfold V.dot lower decrement
  split_ifs <;> ring

def moved (s : Nat) : A → A × Bool
  | .le w c => (.le w (c+decrement s w),false)
  | .par w => (.par w,decide (decrement s w%2=1))

theorem moved_value (s : Nat) (q : A) (x : V) :
    q.value (lower s x) =
      if (moved s q).2 then !((moved s q).1.value x) else (moved s q).1.value x := by
  cases q with
  | le w c =>
    by_cases lo : w.dot x-decrement s w ≤ c
    · have hi : w.dot x ≤ c+decrement s w := by omega
      simp [moved,A.value,dot_lower,lo,hi]
    · have hi : ¬w.dot x ≤ c+decrement s w := by omega
      simp [moved,A.value,dot_lower,lo,hi]
  | par w =>
    simp only [moved,A.value,dot_lower]
    have t := Int.emod_two_eq (decrement s w)
    have u := Int.emod_two_eq (w.dot x)
    by_cases h : decrement s w%2=1 <;> by_cases j : w.dot x%2=0 <;> simp [h,j] <;> omega

def equivalent : A → A → Bool
  | .le w c, .le v d => decide (w=v ∧ c=d)
  | .par w, .par v => decide (w=v)
  | _,_ => false

theorem equivalent_eq {a b : A} (h : equivalent a b=true) : a=b := by
  cases a <;> cases b <;> simp_all [equivalent]

abbrev fallback : A := .le .zero (-1)

def bankFlag (xs : Array A) (x : V) (i : Nat) : Bool :=
  ((xs[i]?).getD fallback).value x

def mapRef (raw : Array A) (m : Array Nat) (i : Nat) : Ref :=
  if i< raw.size then
    let w := m[i]?.getD 0
    if w%2=1 then .rev (w/2) else .fwd (w/2)
  else .no

def mapValid (s : Nat) (raw bank : Array A) (m : Array Nat) : Bool :=
  (List.range raw.size).all fun i =>
    let q := moved s ((raw[i]?).getD fallback)
    let w := m[i]?.getD 0
    equivalent q.1 ((bank[w/2]?).getD fallback) && (q.2 == decide (w%2=1))

theorem mapValid_sound {s : Nat} {raw bank : Array A} {m : Array Nat}
    (h : mapValid s raw bank m=true) (x : V) (i : Nat) :
    bankFlag raw (lower s x) i = (mapRef raw m i).ev (bankFlag bank x) := by
  by_cases hi : i< raw.size
  · have hi' := (List.all_eq_true.mp h) i (List.mem_range.mpr hi)
    obtain ⟨same,flip⟩ := Bool.and_eq_true_iff.mp hi'
    have sam := equivalent_eq same
    have fl := beq_iff_eq.mp flip
    simp only [bankFlag,moved_value,sam,fl,mapRef,hi,ite_true]
    by_cases bit : m[i]?.getD 0 %2=1 <;> simp [bit,Ref.ev,bankFlag]
  · have hh : raw[i]?=none := by simp [hi]
    simp [bankFlag,mapRef,hi,Ref.ev,A.value,fallback,V.zero,V.dot]

theorem rename_all (t : Tree) (m : Nat → Ref) (g h : Nat → Bool)
    (proven : ∀ i,g i=(m i).ev h) : t.eval g = (t.rename m).eval h := by
  induction t with
  | leaf => rfl
  | node i l r hl hr =>
    have hi := proven i
    cases hm : m i <;> simp [hm,Ref.ev] at hi <;>
      simp [Tree.eval,Tree.rename,hm,newNode_ok,hi,hl,hr] <;> split <;> simp_all

theorem read_shift {s b j : Nat} {bank : Array A} {m : Array Nat}
    (ok : mapValid s atoms.toArray bank m=true) (x : V) :
    classify b j (lower s x) = true ↔
      ((tree b j).rename (mapRef atoms.toArray m)).eval (bankFlag bank x) = 1 := by
  rw [classify_iff]
  have changeFlags : ∀ i, flags atoms (lower s x) i =
      (mapRef atoms.toArray m i).ev (bankFlag bank x) := by
    intro i
    simpa only [flags,bankFlag,List.getElem?_toArray] using mapValid_sound ok x i
  rw [rename_all (tree b j) _ _ _ changeFlags]
end K4Atlas
end

section
namespace K4Atlas
open K4Guard K4Linear

/-- A signed guard code consists of its atom index and a low bit indicating negation. -/
def codeEval (g : Nat → Bool) (c : Nat) := if c%2=1 then !g (c/2) else g (c/2)

def locate (fs : Facts) (c : Nat) : Option Bool :=
  let j := c/2
  if (j,true)∈fs then some (decide (c%2≠1)) else
  if (j,false)∈fs then some (decide (c%2=1)) else none

theorem locate_ok {g : Nat → Bool} {fs : Facts} (ok : agree g fs) {c : Nat} {b : Bool}
    (h : locate fs c=some b) : codeEval g c=b := by
  by_cases p : (c/2,true)∈fs
  · have eq := ok _ p
    by_cases hi : c%2=1 <;> simp_all [locate,codeEval]
  · by_cases n : (c/2,false)∈fs
    · have eq := ok _ n
      by_cases hi : c%2=1 <;> simp_all [locate,codeEval]
    · simp [locate,p,n] at h

def fastPart (m : Nat → Nat) (fs : Facts) : Tree → Option Nat
  | .leaf n => some n
  | .node q l r =>
    match locate fs (m q) with
    | some true => fastPart m fs l
    | some false => fastPart m fs r
    | none =>
      match fastPart m fs l, fastPart m fs r with
      | some x,some y => if x=y then some x else none
      | _,_ => none

theorem fastPart_ok (m : Nat → Nat) {g : Nat → Bool} {fs : Facts} (ok : agree g fs) :
    ∀ t n, fastPart m fs t=some n → t.eval (fun i => codeEval g (m i))=n
  | .leaf v,n,h => by simpa [Tree.eval,fastPart] using h
  | .node q l r,n,h => by
    cases he : locate fs (m q) with
    | some v =>
      have hh := locate_ok ok he
      cases v
      · exact (by simpa [Tree.eval,hh] using fastPart_ok m ok r n (by simpa [fastPart,he] using h))
      · exact (by simpa [Tree.eval,hh] using fastPart_ok m ok l n (by simpa [fastPart,he] using h))
    | none =>
      cases hl : fastPart m fs l with
      | none => simp [fastPart,he,hl] at h
      | some left =>
        cases hr : fastPart m fs r with
        | none => simp [fastPart,he,hl,hr] at h
        | some right =>
          by_cases eq : left=right
          · subst right
            obtain rfl : left=n := by simpa [fastPart,he,hl,hr] using h
            simp [Tree.eval,fastPart_ok m ok l _ hl,fastPart_ok m ok r _ hr]
          · simp [fastPart,he,hl,hr,eq] at h

abbrev Call := Nat × Nat

def fastProgram (b j : Nat) := fastTree depth (fastRoot b j)

def oneCall (b : Nat) (maps : Nat → Nat → Nat) (fs : Facts) (c : Call) :=
  fastPart (maps c.2) fs (fastProgram b c.1)

def cell (b : Nat) (maps : Nat → Nat → Nat) (xs : List Call) (fs : Facts) :=
  match xs with
  | [] => false
  | hd::tl =>
    match oneCall b maps fs hd with
    | none => false
    | some v => if v=1 then tl.all (fun c => oneCall b maps fs c == some 0)
                        else tl.any (fun c => oneCall b maps fs c == some 1)

def realCall (b : Nat) (x : V) (c : Call) :=
  walk (flags atoms (lower c.2 x)) depth (root b c.1)

def mapOK (maps : Nat → Nat → Nat) (g : Nat → Bool) (x : V) (s : Nat) :=
  ∀ i, flags atoms (lower s x) i = codeEval g (maps s i)

theorem oneCall_ok {b : Nat} {maps : Nat → Nat → Nat} {x : V} {g : Nat → Bool}
    {fs : Facts} (hf : agree g fs) {c : Call} {n : Nat}
    (hs : mapOK maps g x c.2) (h : oneCall b maps fs c=some n) : realCall b x c=n := by
  have haveTree := fastPart_ok (maps c.2) hf _ _ h
  have eq : flags atoms (lower c.2 x) = fun i => codeEval g (maps c.2 i) := funext hs
  simpa only [realCall,walk_eq,eq,fastProgram,fastTree_ok,fastRoot_ok] using haveTree

theorem cell_sound {b : Nat} {maps : Nat → Nat → Nat} {g : Nat → Bool} {x : V}
    {fs : Facts} (hf : agree g fs) (xs : List Call) (valid : ∀ c∈xs,mapOK maps g x c.2)
    (ev : cell b maps xs fs=true) : moveOK (xs.map (realCall b x))=true := by
  cases xs with
  | nil => simp [cell] at ev
  | cons t rest =>
    cases he : oneCall b maps fs t with
    | none => simp [cell,he] at ev
    | some v =>
      have hv := oneCall_ok hf (valid t (.head _)) he
      by_cases one : v=1
      · rw [one] at hv he
        simp only [cell,he,ite_true,List.all_eq_true,beq_iff_eq] at ev
        have hn : (rest.map (realCall b x)).any (· == 1)=false := by
          apply Bool.eq_false_iff.mpr
          intro yes
          obtain ⟨_,u,hv⟩ := List.any_eq_true.mp yes
          obtain ⟨c,hc,rfl⟩ := List.mem_map.mp u
          have hz := oneCall_ok hf (valid c (.tail _ hc)) (ev c hc)
          simp [hz] at hv
        simp [moveOK,hv,hn]
      · simp only [cell,he,one,ite_false,List.any_eq_true,beq_iff_eq] at ev
        obtain ⟨c,hc,pr⟩ := ev
        have yes : (rest.map (realCall b x)).any (· == 1)=true :=
          List.any_eq_true.mpr ⟨_,List.mem_map.mpr ⟨c,hc,rfl⟩,by
            simp [oneCall_ok hf (valid c (.tail _ hc)) pr]⟩
        simp [moveOK,hv,one,yes]

end K4Atlas
end

section
section
namespace K4Anchor
open K4Linear K4Guard K4Atlas

structure Term where
  key : Nat
  atom : A

def used : List Term :=
  [⟨13,.le ⟨0,1,0,0,0⟩ 0⟩, ⟨21,.le ⟨0,0,1,0,0⟩ 0⟩, ⟨27,.le ⟨0,0,0,1,0⟩ 0⟩,
   ⟨52,.le ⟨2,1,0,-1,-1⟩ 1⟩, ⟨54,.par ⟨1,1,1,1,1⟩⟩, ⟨73,.par ⟨0,1,0,1,1⟩⟩,
   ⟨77,.le ⟨1,0,-2,1,0⟩ 1⟩, ⟨143,.le ⟨1,1,-1,-1,-1⟩ 3⟩, ⟨157,.le ⟨1,0,1,-2,1⟩ 1⟩,
   ⟨158,.le ⟨2,1,-1,0,-1⟩ 2⟩, ⟨159,.le ⟨1,1,-1,-1,-1⟩ 1⟩, ⟨162,.le ⟨1,1,-1,1,-1⟩ 3⟩,
   ⟨175,.par ⟨0,0,1,1,1⟩⟩, ⟨284,.le ⟨2,0,1,0,-2⟩ 2⟩, ⟨307,.le ⟨1,-1,0,1,-1⟩ 1⟩,
   ⟨311,.le ⟨1,-1,1,-1,-1⟩ 3⟩, ⟨312,.le ⟨0,1,-1,0,0⟩ (-3)⟩, ⟨353,.le ⟨0,1,0,1,-1⟩ 1⟩,
   ⟨360,.le ⟨1,1,1,0,-1⟩ 1⟩, ⟨430,.le ⟨0,2,-2,-1,0⟩ (-4)⟩, ⟨539,.le ⟨0,0,0,0,1⟩ 0⟩,
   ⟨558,.le ⟨2,1,0,-1,-1⟩ 3⟩, ⟨559,.le ⟨0,2,1,-1,1⟩ 4⟩, ⟨593,.le ⟨1,0,-1,0,0⟩ 1⟩,
   ⟨598,.le ⟨2,0,1,-1,-1⟩ 4⟩, ⟨623,.le ⟨3,0,0,0,-2⟩ 5⟩, ⟨624,.le ⟨1,0,1,2,-1⟩ 2⟩,
   ⟨625,.le ⟨1,0,1,-1,0⟩ 2⟩, ⟨626,.le ⟨0,0,1,-1,1⟩ 0⟩, ⟨663,.le ⟨0,2,-1,1,0⟩ 7⟩,
   ⟨664,.le ⟨0,1,-1,-1,1⟩ 5⟩, ⟨665,.le ⟨0,1,-1,1,0⟩ 3⟩, ⟨666,.le ⟨0,2,1,1,-1⟩ 2⟩,
   ⟨820,.le ⟨2,0,1,0,-2⟩ 1⟩, ⟨876,.le ⟨0,1,2,-1,1⟩ 4⟩, ⟨924,.le ⟨2,1,0,0,-2⟩ 2⟩,
   ⟨933,.le ⟨0,1,-2,-1,0⟩ (-7)⟩, ⟨934,.le ⟨0,2,-1,-2,0⟩ (-3)⟩, ⟨935,.le ⟨0,1,0,1,-1⟩ (-1)⟩,
   ⟨936,.le ⟨0,1,-2,1,-1⟩ (-7)⟩, ⟨1009,.le ⟨0,2,1,-1,0⟩ (-3)⟩, ⟨1079,.le ⟨1,2,0,1,-1⟩ 4⟩,
   ⟨1080,.le ⟨0,2,2,1,0⟩ 3⟩, ⟨1081,.le ⟨1,0,2,1,-1⟩ 2⟩, ⟨1082,.le ⟨0,1,-1,2,1⟩ 4⟩,
   ⟨1110,.le ⟨0,0,1,-2,-1⟩ (-8)⟩, ⟨1111,.le ⟨0,2,2,0,1⟩ 5⟩, ⟨1114,.le ⟨0,1,-2,0,0⟩ (-1)⟩,
   ⟨1165,.le ⟨0,1,-1,2,1⟩ 5⟩]

def defaultTerm : Term := ⟨0,.le .zero (-1)⟩
def term (i : Nat) := used[i]?.getD defaultTerm

private theorem termOK (i : Nat) (hi : i< used.length) : fastAtom (term i).key=(term i).atom := by
  have h : ∀ i : Fin 49, equivalent (fastAtom (term i.val).key) (term i.val).atom=true := by decide +kernel
  exact equivalent_eq (h ⟨i,hi⟩)

structure Entry where
  blocks : Nat
  index : Nat
  bits : Facts

/-- Each short literal cube certifies an entire subtree of the game classifier. -/
def entries : List Entry :=
  [⟨4,0,[(0,false),(4,true),(7,true)]⟩,
   ⟨4,1,[(0,false),(4,true),(8,false),(9,false),(10,true)]⟩,
   ⟨4,2,[(0,false),(4,true),(10,true),(11,false)]⟩,
   ⟨4,3,[(0,false),(4,true),(9,false),(10,true)]⟩,
   ⟨4,20,[(1,false),(4,true),(15,true),(16,false)]⟩,
   ⟨5,0,[(0,false),(4,false),(21,false),(22,false)]⟩,
   ⟨5,1,[(1,false),(4,false),(12,true),(23,false)]⟩,
   ⟨5,2,[(2,false),(4,false),(6,false),(12,true),(25,false),(26,false),(27,false),(28,false)]⟩,
   ⟨5,3,[(0,false),(4,false),(29,false),(30,false),(32,true)]⟩,
   ⟨5,3,[(0,false),(4,false),(31,false),(32,false)]⟩,
   ⟨5,20,[(0,false),(4,false)]⟩,
   ⟨5,30,[(0,false),(4,false),(33,false)]⟩,
   ⟨5,35,[(1,false),(4,false),(24,false),(34,false)]⟩,
   ⟨5,36,[(1,false),(3,false),(4,false)]⟩,
   ⟨5,37,[(1,false),(4,false),(36,true),(37,true),(39,true)]⟩,
   ⟨5,37,[(4,false),(5,true),(14,false),(17,false),(20,false),(35,false),(38,false),(39,false)]⟩,
   ⟨5,45,[(1,false),(4,false),(13,false),(18,false),(40,false)]⟩,
   ⟨5,50,[(2,false),(4,false),(41,false),(42,false),(43,false),(44,false)]⟩,
   ⟨5,51,[(2,false),(4,false),(19,true),(45,true),(46,false),(47,true)]⟩,
   ⟨5,55,[(4,false),(20,false),(48,false)]⟩]

def compatible (x : V) (fs : Facts) : Prop := ∀ v∈fs, (term v.1).atom.value x=v.2

private def source (fs : Facts) : Facts := fs.map fun p => ((term p.1).key,p.2)

private def validity (e : Entry) := (e.bits.all fun v => decide (v.1< used.length)) &&
  (fastPart (fun i => 2*i) (source e.bits) (fastProgram e.blocks e.index) == some 1)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3500000 in
private theorem valid : ∀ e ∈ entries, validity e=true := by
  exact List.all_eq_true.mp (show entries.all validity=true by decide)

/-- The local, arithmetic predicates imply the canonical game classification. -/
theorem entitled {e : Entry} (he : e∈entries) {x : V} (hc : compatible x e.bits) :
    classify e.blocks e.index x=true := by
  obtain ⟨hindices,hpart⟩ := Bool.and_eq_true_iff.mp (valid e he)
  have agree' : agree (flags atoms x) (source e.bits) := by
    intro lit hlit
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hlit
    have idx := of_decide_eq_true (List.all_eq_true.mp hindices p hp)
    change ((atoms[(term p.1).key]?).getD (.le .zero (-1))).value x=p.2
    rw [←fastAtom_ok,termOK _ idx]
    exact hc p hp
  apply (classify_iff ..).mpr
  have ht := fastPart_ok (fun i=>2*i) agree' (fastProgram e.blocks e.index) 1 (by simpa only [beq_iff_eq] using hpart)
  have gid (g : Nat→Bool) : (fun i => codeEval g (2*i))=g := by funext i; simp [codeEval, Nat.mul_comm]
  rw [gid] at ht
  simpa [fastProgram,fastTree_ok,fastRoot_ok,tree] using ht

end K4Anchor
end

section
open OMA.S_oeis_a347637 OMA.A347637 OMA.A347637.Blocks K4Linear
namespace K4Anchor

/-- A stable permutation of the four heaps and the indices of its admissible certificates. -/
structure Row where
  q : Counts
  p0 : Fin 4
  p1 : Fin 4
  p2 : Fin 4
  p3 : Fin 4
  ids : List Nat

def Row.perm (w : Row) : Fin 4 → Fin 4 := ![w.p0,w.p1,w.p2,w.p3]
def Row.check (w : Row) : Bool :=
  decide ((∀ i j, w.perm i=w.perm j → i=j) ∧ (∀ j, ∃ i, w.perm i=j) ∧
    (∀ i j, i< j → w.q.position (w.perm i)< w.q.position (w.perm j) ∨
      (w.q.position (w.perm i)=w.q.position (w.perm j) ∧ w.perm i≤ w.perm j)))

def guard (k : Nat) (p : Position) (w : Row) :=
  anchorSideFormula k (p w.p1) (p w.p2) (p w.p3) ∨ anchorSideFormula k (p w.p0) (p w.p2) (p w.p3) ∨
  anchorSideFormula k (p w.p0) (p w.p1) (p w.p3) ∨ anchorSideFormula k (p w.p0) (p w.p1) (p w.p2)

theorem Row.guard_of_anchor (w : Row) (hw : w.check=true) {k : Nat} {r : Position}
    (hr : ordered r) (hc : ∀ i, r i≤ k) (ha : anchor k (board k w.q.position r)) :
    guard k (board k w.q.position r) w := by
  obtain ⟨h1,h2,h3⟩ := of_decide_eq_true hw
  let σ : LabelPerm := Equiv.ofBijective w.perm ⟨fun _ _ => h1 _ _,h2⟩
  have hs := orderedAnchor_of_anchor (board_ordered_of_priority hr hc σ h3) (anchor_comp ha σ)
  simpa only [guard,σ,orderedAnchor,Function.comp_apply,Equiv.ofBijective_apply,Row.perm,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Matrix.head_cons,Matrix.tail_cons,←anchorSide_iff_formula] using hs

def allows (x : V) : List Nat → Prop
  | [] => False
  | i::is => compatible x ((entries[i]?.getD ⟨0,0,[]⟩).bits) ∨ allows x is

def physical (q : Counts) (k a b c d : Nat) : Position :=
  ![q.q0*k+a,q.q1*k+b,q.q2*k+c,q.q3*k+d]

def law (w : Row) : Prop := ∀ k a b c d : Nat, 9≤ k → Odd k → a≤ b → b≤ c → c≤ d → d≤ k →
  (0< w.q.q0 → 0< a) → (0< w.q.q1 → 0< b) → (0< w.q.q2 → 0< c) → (0< w.q.q3 → 0< d) →
  w.q.q0*k+a+w.q.q1*k+b+w.q.q2*k+c+w.q.q3*k+d=6*k+9 →
  guard k (physical w.q k a b c d) w → allows ⟨k,a,b,c,d⟩ w.ids
end K4Anchor
end

section
open OMA.S_oeis_a347637 OMA.A347637 OMA.A347637.Blocks K4Linear K4Atlas
namespace K4Anchor

def total (q : Counts) := q.q0+q.q1+q.q2+q.q3
def rank (q : Counts) := (q.q1+q.q2+q.q3+2).choose 3 + (q.q2+q.q3+1).choose 2 + q.q3

def validId (B j i : Nat) : Bool :=
  match entries[i]? with
  | none => false
  | some e => decide (e.blocks=B ∧ e.index=j ∧ (B=4 ∨ B=5))

theorem allows_sound {B j : Nat} {x : V} (ids : List Nat) (h : ids.all (validId B j)=true)
    (hw : allows x ids) : (B=4 ∨ B=5) ∧ classify B j x=true := by
  induction ids with
  | nil => exact hw.elim
  | cons i ids ih =>
    obtain ⟨hi,ht⟩ := Bool.and_eq_true_iff.mp h
    obtain hwin | hrest := hw
    · cases he : entries[i]? with
      | none => simp [validId,he] at hi
      | some e =>
        obtain ⟨hB,hj,h45⟩ := of_decide_eq_true (by simpa [validId,he] using hi)
        have mem := List.mem_of_getElem? he
        exact ⟨h45,by simpa only [←hB,←hj] using entitled mem (by simpa [he] using hwin)⟩
    · exact ih ht hrest

def rowOK (w : Row) := w.check && w.ids.all (validId (total w.q) (rank w.q))

theorem checked_anchors (table : List Row)
    (cover : (placements 5).all (fun q => decide (total q<3 ∨ q∈table.map Row.q))=true)
    (checked : table.all rowOK=true) (hrows : ∀ w∈table, law w)
    {k : Nat} (hk : 9≤ k) (ho : Odd k) (b r : Position)
    (hr : ordered r) (hb0 : 3≤∑ i,b i) (hb1 : (∑ i,b i)≤5)
    (hc : ∀ i,r i≤ k) (hp : ∀ i,0< b i → 0< r i)
    (ht : (∑ i,board k b r i)=6*k+9) (ha : anchor k (board k b r)) :
    let B := b 0+b 1+b 2+b 3
    let j := rank ⟨b 0,b 1,b 2,b 3⟩
    (B=4 ∨ B=5) ∧ classify B j ⟨k,r 0,r 1,r 2,r 3⟩=true := by
  let q := Counts.mk (b 0) (b 1) (b 2) (b 3)
  have hq := of_decide_eq_true (List.all_eq_true.mp cover q (counts_mem 5 b hb1))
  have hs : total q=∑ i,b i := by simp [total,q,Fin.sum_univ_succ,Nat.add_assoc]
  obtain ⟨w,hw,hwq⟩ := List.mem_map.mp (hq.resolve_left (by omega))
  obtain ⟨hperm,hkey⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked w hw)
  have eqb : w.q.position=b := by rw [hwq]; funext i; fin_cases i <;> rfl
  have eqp : physical w.q k (r 0) (r 1) (r 2) (r 3)=board k b r := by
    rw [hwq]
    funext i
    fin_cases i <;> simp [physical,q,board,Nat.mul_comm]
  have hg := w.guard_of_anchor hperm hr hc (by simpa only [eqb] using ha)
  rw [eqb,←eqp] at hg
  have htot : w.q.q0*k+r 0+w.q.q1*k+r 1+w.q.q2*k+r 2+w.q.q3*k+r 3=6*k+9 := by
    simpa [hwq,q,Fin.sum_univ_succ,board,Nat.mul_comm,Nat.add_assoc] using ht
  have hwin := hrows w hw k (r 0) (r 1) (r 2) (r 3) hk ho hr.1 hr.2.1 hr.2.2 (hc 3)
    (by simpa only [hwq,q] using hp 0) (by simpa only [hwq,q] using hp 1)
    (by simpa only [hwq,q] using hp 2) (by simpa only [hwq,q] using hp 3) htot hg
  simpa only [hwq,q,total] using allows_sound w.ids hkey hwin

end K4Anchor
end

section
open OMA.S_oeis_a347637 OMA.A347637 OMA.A347637.Blocks K4Linear
namespace K4Anchor
def rows0 : List Row :=
  [⟨⟨3,0,0,0⟩,1,2,3,0,[]⟩,
   ⟨⟨2,1,0,0⟩,2,3,1,0,[]⟩,
   ⟨⟨2,0,1,0⟩,1,3,2,0,[]⟩,
   ⟨⟨2,0,0,1⟩,1,2,3,0,[]⟩,
   ⟨⟨1,2,0,0⟩,2,3,0,1,[]⟩,
   ⟨⟨1,1,1,0⟩,3,0,1,2,[]⟩,
   ⟨⟨1,1,0,1⟩,2,0,1,3,[]⟩,
   ⟨⟨1,0,2,0⟩,1,3,0,2,[]⟩,
   ⟨⟨1,0,1,1⟩,1,0,2,3,[]⟩,
   ⟨⟨1,0,0,2⟩,1,2,0,3,[]⟩,
   ⟨⟨0,3,0,0⟩,0,2,3,1,[]⟩,
   ⟨⟨0,2,1,0⟩,0,3,2,1,[]⟩]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem law0 : AllCases law rows0 := by
  simp only [rows0,AllCases,and_true]
  and_intros
  all_goals
    intro k a b c d hk hodd hs₀ hs₁ hs₂ hs₃ hp₀ hp₁ hp₂ hp₃ ht hg
    obtain ⟨u,hu⟩ := hodd
    simp [guard,physical] at hg
    change False
    simp at hp₀ hp₁ hp₂ hp₃ ht
    rcases hg with hg | hg | hg | hg
    all_goals
      obtain ⟨g0,g1,g2,g3,ph⟩ := hg
      rcases ph with ⟨g4,g5|g5|g5⟩ | ⟨g4,g5|g5|g5|g5⟩
    all_goals omega
end K4Anchor
end

section
open OMA.S_oeis_a347637 OMA.A347637 OMA.A347637.Blocks K4Linear
namespace K4Anchor
def rows1 : List Row :=
  [⟨⟨0,2,0,1⟩,0,2,3,1,[]⟩,
   ⟨⟨0,1,2,0⟩,0,3,1,2,[]⟩,
   ⟨⟨0,1,1,1⟩,0,1,2,3,[]⟩,
   ⟨⟨0,1,0,2⟩,0,2,1,3,[]⟩,
   ⟨⟨0,0,3,0⟩,0,1,3,2,[]⟩,
   ⟨⟨0,0,2,1⟩,0,1,3,2,[]⟩,
   ⟨⟨0,0,1,2⟩,0,1,2,3,[]⟩,
   ⟨⟨0,0,0,3⟩,0,1,2,3,[]⟩,
   ⟨⟨2,2,0,0⟩,2,3,0,1,[]⟩,
   ⟨⟨2,1,1,0⟩,3,1,2,0,[]⟩,
   ⟨⟨2,1,0,1⟩,2,1,3,0,[]⟩,
   ⟨⟨2,0,2,0⟩,1,3,0,2,[]⟩]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem law1 : AllCases law rows1 := by
  simp only [rows1,AllCases,and_true]
  and_intros
  all_goals
    intro k a b c d hk hodd hs₀ hs₁ hs₂ hs₃ hp₀ hp₁ hp₂ hp₃ ht hg
    obtain ⟨u,hu⟩ := hodd
    simp [guard,physical] at hg
    change False
    simp at hp₀ hp₁ hp₂ hp₃ ht
    rcases hg with hg | hg | hg | hg
    all_goals
      obtain ⟨g0,g1,g2,g3,ph⟩ := hg
      rcases ph with ⟨g4,g5|g5|g5⟩ | ⟨g4,g5|g5|g5|g5⟩
    all_goals omega
end K4Anchor
end

section
open OMA.S_oeis_a347637 OMA.A347637 OMA.A347637.Blocks K4Linear
namespace K4Anchor
def rows2 : List Row :=
  [⟨⟨2,0,1,1⟩,1,2,3,0,[]⟩,
   ⟨⟨2,0,0,2⟩,1,2,0,3,[]⟩,
   ⟨⟨1,3,0,0⟩,2,3,0,1,[]⟩,
   ⟨⟨1,2,1,0⟩,3,0,2,1,[]⟩,
   ⟨⟨1,2,0,1⟩,2,0,3,1,[]⟩,
   ⟨⟨1,1,2,0⟩,3,0,1,2,[]⟩,
   ⟨⟨1,1,1,1⟩,0,1,2,3,[]⟩,
   ⟨⟨1,1,0,2⟩,2,0,1,3,[]⟩,
   ⟨⟨1,0,3,0⟩,1,3,0,2,[]⟩,
   ⟨⟨1,0,2,1⟩,1,0,3,2,[]⟩,
   ⟨⟨1,0,1,2⟩,1,0,2,3,[]⟩,
   ⟨⟨1,0,0,3⟩,1,2,0,3,[]⟩]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem law2 : AllCases law rows2 := by
  simp only [rows2,AllCases,and_true]
  and_intros
  all_goals
    intro k a b c d hk hodd hs₀ hs₁ hs₂ hs₃ hp₀ hp₁ hp₂ hp₃ ht hg
    obtain ⟨u,hu⟩ := hodd
    simp [guard,physical] at hg
    change False
    simp at hp₀ hp₁ hp₂ hp₃ ht
    rcases hg with hg | hg | hg | hg
    all_goals
      obtain ⟨g0,g1,g2,g3,ph⟩ := hg
      rcases ph with ⟨g4,g5|g5|g5⟩ | ⟨g4,g5|g5|g5|g5⟩
    all_goals omega
end K4Anchor
end

section
open OMA.S_oeis_a347637 OMA.A347637 OMA.A347637.Blocks K4Linear
namespace K4Anchor
def rows3 : List Row :=
  [⟨⟨0,3,1,0⟩,0,3,2,1,[]⟩,
   ⟨⟨0,3,0,1⟩,0,2,3,1,[]⟩,
   ⟨⟨0,2,2,0⟩,0,3,1,2,[]⟩,
   ⟨⟨0,2,1,1⟩,0,2,3,1,[]⟩,
   ⟨⟨0,2,0,2⟩,0,2,1,3,[]⟩,
   ⟨⟨0,1,3,0⟩,0,3,1,2,[]⟩,
   ⟨⟨0,1,2,1⟩,0,1,3,2,[]⟩,
   ⟨⟨0,1,1,2⟩,0,1,2,3,[]⟩,
   ⟨⟨0,1,0,3⟩,0,2,1,3,[]⟩,
   ⟨⟨0,0,4,0⟩,0,1,3,2,[]⟩,
   ⟨⟨0,0,3,1⟩,0,1,3,2,[]⟩,
   ⟨⟨0,0,2,2⟩,0,1,2,3,[]⟩]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem law3 : AllCases law rows3 := by
  simp only [rows3,AllCases,and_true]
  and_intros
  all_goals
    intro k a b c d hk hodd hs₀ hs₁ hs₂ hs₃ hp₀ hp₁ hp₂ hp₃ ht hg
    obtain ⟨u,hu⟩ := hodd
    simp [guard,physical] at hg
    change False
    simp at hp₀ hp₁ hp₂ hp₃ ht
    rcases hg with hg | hg | hg | hg
    all_goals
      obtain ⟨g0,g1,g2,g3,ph⟩ := hg
      rcases ph with ⟨g4,g5|g5|g5⟩ | ⟨g4,g5|g5|g5|g5⟩
    all_goals omega
end K4Anchor
end

section
open OMA.S_oeis_a347637 OMA.A347637 OMA.A347637.Blocks K4Linear
namespace K4Anchor
def rows4 : List Row :=
  [⟨⟨0,0,1,3⟩,0,1,2,3,[]⟩,
   ⟨⟨0,0,0,4⟩,0,1,2,3,[]⟩,
   ⟨⟨3,2,0,0⟩,2,3,1,0,[]⟩,
   ⟨⟨3,1,1,0⟩,3,1,2,0,[]⟩,
   ⟨⟨3,1,0,1⟩,2,1,3,0,[]⟩,
   ⟨⟨3,0,2,0⟩,1,3,2,0,[]⟩,
   ⟨⟨3,0,1,1⟩,1,2,3,0,[]⟩,
   ⟨⟨3,0,0,2⟩,1,2,3,0,[]⟩,
   ⟨⟨2,3,0,0⟩,2,3,0,1,[]⟩,
   ⟨⟨2,2,1,0⟩,3,2,0,1,[]⟩,
   ⟨⟨2,2,0,1⟩,2,3,0,1,[]⟩,
   ⟨⟨2,1,2,0⟩,3,1,0,2,[]⟩]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem law4 : AllCases law rows4 := by
  simp only [rows4,AllCases,and_true]
  and_intros
  all_goals
    intro k a b c d hk hodd hs₀ hs₁ hs₂ hs₃ hp₀ hp₁ hp₂ hp₃ ht hg
    obtain ⟨u,hu⟩ := hodd
    simp [guard,physical] at hg
    change False
    simp at hp₀ hp₁ hp₂ hp₃ ht
    rcases hg with hg | hg | hg | hg
    all_goals
      obtain ⟨g0,g1,g2,g3,ph⟩ := hg
      rcases ph with ⟨g4,g5|g5|g5⟩ | ⟨g4,g5|g5|g5|g5⟩
    all_goals omega
end K4Anchor
end

section
open OMA.S_oeis_a347637 OMA.A347637 OMA.A347637.Blocks K4Linear
namespace K4Anchor
def rows5 : List Row :=
  [⟨⟨2,1,1,1⟩,1,2,3,0,[]⟩,
   ⟨⟨2,1,0,2⟩,2,1,0,3,[]⟩,
   ⟨⟨2,0,3,0⟩,1,3,0,2,[]⟩,
   ⟨⟨2,0,2,1⟩,1,3,0,2,[]⟩,
   ⟨⟨2,0,1,2⟩,1,2,0,3,[]⟩,
   ⟨⟨2,0,0,3⟩,1,2,0,3,[]⟩,
   ⟨⟨1,3,1,0⟩,3,0,2,1,[]⟩,
   ⟨⟨1,3,0,1⟩,2,0,3,1,[]⟩,
   ⟨⟨1,2,2,0⟩,3,0,1,2,[]⟩,
   ⟨⟨1,2,1,1⟩,0,2,3,1,[]⟩,
   ⟨⟨1,2,0,2⟩,2,0,1,3,[]⟩,
   ⟨⟨1,1,3,0⟩,3,0,1,2,[]⟩]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem law5 : AllCases law rows5 := by
  simp only [rows5,AllCases,and_true]
  and_intros
  all_goals
    intro k a b c d hk hodd hs₀ hs₁ hs₂ hs₃ hp₀ hp₁ hp₂ hp₃ ht hg
    obtain ⟨u,hu⟩ := hodd
    simp [guard,physical] at hg
    change False
    simp at hp₀ hp₁ hp₂ hp₃ ht
    rcases hg with hg | hg | hg | hg
    all_goals
      obtain ⟨g0,g1,g2,g3,ph⟩ := hg
      rcases ph with ⟨g4,g5|g5|g5⟩ | ⟨g4,g5|g5|g5|g5⟩
    all_goals omega
end K4Anchor
end

section
open OMA.S_oeis_a347637 OMA.A347637 OMA.A347637.Blocks K4Linear
namespace K4Anchor
def rows6 : List Row :=
  [⟨⟨1,1,2,1⟩,0,1,3,2,[]⟩,
   ⟨⟨1,1,1,2⟩,0,1,2,3,[]⟩,
   ⟨⟨1,1,0,3⟩,2,0,1,3,[]⟩,
   ⟨⟨1,0,3,1⟩,1,0,3,2,[]⟩,
   ⟨⟨1,0,2,2⟩,1,0,2,3,[]⟩,
   ⟨⟨1,0,1,3⟩,1,0,2,3,[]⟩,
   ⟨⟨1,0,0,4⟩,1,2,0,3,[]⟩,
   ⟨⟨0,3,2,0⟩,0,3,2,1,[]⟩,
   ⟨⟨0,3,1,1⟩,0,2,3,1,[]⟩,
   ⟨⟨0,3,0,2⟩,0,2,3,1,[]⟩,
   ⟨⟨0,2,3,0⟩,0,3,1,2,[]⟩,
   ⟨⟨0,2,2,1⟩,0,3,1,2,[]⟩]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem law6 : AllCases law rows6 := by
  simp only [rows6,AllCases,and_true]
  and_intros
  all_goals
    intro k a b c d hk hodd hs₀ hs₁ hs₂ hs₃ hp₀ hp₁ hp₂ hp₃ ht hg
    obtain ⟨u,hu⟩ := hodd
    simp [guard,physical] at hg
    change False
    simp at hp₀ hp₁ hp₂ hp₃ ht
    rcases hg with hg | hg | hg | hg
    all_goals
      obtain ⟨g0,g1,g2,g3,ph⟩ := hg
      rcases ph with ⟨g4,g5|g5|g5⟩ | ⟨g4,g5|g5|g5|g5⟩
    all_goals omega
end K4Anchor
end

section
open OMA.S_oeis_a347637 OMA.A347637 OMA.A347637.Blocks K4Linear
namespace K4Anchor
def rows7 : List Row :=
  [⟨⟨0,2,1,2⟩,0,2,1,3,[]⟩,
   ⟨⟨0,2,0,3⟩,0,2,1,3,[]⟩,
   ⟨⟨0,1,3,1⟩,0,1,3,2,[]⟩,
   ⟨⟨0,1,2,2⟩,0,1,2,3,[]⟩,
   ⟨⟨0,1,1,3⟩,0,1,2,3,[]⟩,
   ⟨⟨0,1,0,4⟩,0,2,1,3,[]⟩,
   ⟨⟨0,0,3,2⟩,0,1,3,2,[]⟩,
   ⟨⟨0,0,2,3⟩,0,1,2,3,[]⟩,
   ⟨⟨0,0,1,4⟩,0,1,2,3,[]⟩]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem law7 : AllCases law rows7 := by
  simp only [rows7,AllCases,and_true]
  and_intros
  all_goals
    intro k a b c d hk hodd hs₀ hs₁ hs₂ hs₃ hp₀ hp₁ hp₂ hp₃ ht hg
    obtain ⟨u,hu⟩ := hodd
    simp [guard,physical] at hg
    change False
    simp at hp₀ hp₁ hp₂ hp₃ ht
    rcases hg with hg | hg | hg | hg
    all_goals
      obtain ⟨g0,g1,g2,g3,ph⟩ := hg
      rcases ph with ⟨g4,g5|g5|g5⟩ | ⟨g4,g5|g5|g5|g5⟩
    all_goals omega
end K4Anchor
end

section
open OMA.S_oeis_a347637 OMA.A347637 OMA.A347637.Blocks K4Linear
namespace K4Anchor
def rows8 : List Row :=
  [⟨⟨4,0,0,0⟩,1,2,3,0,[0]⟩,
   ⟨⟨3,1,0,0⟩,2,3,1,0,[1]⟩,
   ⟨⟨3,0,1,0⟩,1,3,2,0,[2]⟩,
   ⟨⟨3,0,0,1⟩,1,2,3,0,[3]⟩,
   ⟨⟨0,4,0,0⟩,0,2,3,1,[4]⟩,
   ⟨⟨5,0,0,0⟩,1,2,3,0,[5]⟩,
   ⟨⟨4,1,0,0⟩,2,3,1,0,[6]⟩,
   ⟨⟨4,0,1,0⟩,1,3,2,0,[7]⟩,
   ⟨⟨4,0,0,1⟩,1,2,3,0,[8,9]⟩,
   ⟨⟨1,4,0,0⟩,2,3,0,1,[10]⟩,
   ⟨⟨1,0,4,0⟩,1,3,0,2,[11]⟩,
   ⟨⟨0,5,0,0⟩,0,2,3,1,[12]⟩]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem law8 : AllCases law rows8 := by
  simp only [rows8,AllCases,and_true]
  and_intros
  all_goals
    intro k a b c d hk hodd hs₀ hs₁ hs₂ hs₃ hp₀ hp₁ hp₂ hp₃ ht hg
    obtain ⟨u,hu⟩ := hodd
    simp [guard,physical] at hg
    simp [allows,compatible,entries,term,used,A.value,V.dot]
    simp at hp₀ hp₁ hp₂ hp₃ ht
    rcases hg with hg | hg | hg | hg
    all_goals
      obtain ⟨g0,g1,g2,g3,ph⟩ := hg
      rcases ph with ⟨g4,g5|g5|g5⟩ | ⟨g4,g5|g5|g5|g5⟩
    all_goals omega
end K4Anchor
end

section
open OMA.S_oeis_a347637 OMA.A347637 OMA.A347637.Blocks K4Linear
namespace K4Anchor
def rows9 : List Row :=
  [⟨⟨0,4,1,0⟩,0,3,2,1,[13]⟩,
   ⟨⟨0,4,0,1⟩,0,2,3,1,[14,15]⟩,
   ⟨⟨0,1,4,0⟩,0,3,1,2,[16]⟩,
   ⟨⟨0,0,5,0⟩,0,1,3,2,[17]⟩,
   ⟨⟨0,0,4,1⟩,0,1,3,2,[18]⟩,
   ⟨⟨0,0,0,5⟩,0,1,2,3,[19]⟩]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem law9 : AllCases law rows9 := by
  simp only [rows9,AllCases,and_true]
  and_intros
  all_goals
    intro k a b c d hk hodd hs₀ hs₁ hs₂ hs₃ hp₀ hp₁ hp₂ hp₃ ht hg
    obtain ⟨u,hu⟩ := hodd
    simp [guard,physical] at hg
    simp [allows,compatible,entries,term,used,A.value,V.dot]
    simp at hp₀ hp₁ hp₂ hp₃ ht
    rcases hg with hg | hg | hg | hg
    all_goals
      obtain ⟨g0,g1,g2,g3,ph⟩ := hg
      rcases ph with ⟨g4,g5|g5|g5⟩ | ⟨g4,g5|g5|g5|g5⟩
    all_goals omega
end K4Anchor
end

section
open OMA.S_oeis_a347637 OMA.A347637 OMA.A347637.Blocks K4Linear K4Atlas
namespace K4Anchor

def rows : List Row := rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7 ++ rows8 ++ rows9

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
theorem covers : (placements 5).all (fun q => decide (total q<3 ∨ q∈rows.map Row.q))=true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
theorem allChecked : rows.all rowOK=true := by decide +kernel

theorem arithmetic_seeds {k : Nat} (hk : 9≤ k) (ho : Odd k) (b r : Position)
    (hr : ordered r) (hb0 : 3≤∑ i,b i) (hb1 : (∑ i,b i)≤5)
    (hc : ∀ i,r i≤ k) (hp : ∀ i,0< b i → 0< r i)
    (ht : (∑ i,board k b r i)=6*k+9) (ha : anchor k (board k b r)) :
    let B := b 0+b 1+b 2+b 3
    let j := rank ⟨b 0,b 1,b 2,b 3⟩
    (B=4 ∨ B=5) ∧ classify B j ⟨k,r 0,r 1,r 2,r 3⟩=true := by
  apply checked_anchors rows covers allChecked _ hk ho b r hr hb0 hb1 hc hp ht ha
  intro w hw
  simp only [rows,List.mem_append,or_assoc] at hw
  rcases hw with hw|hw|hw|hw|hw|hw|hw|hw|hw|hw
  · exact law0.get hw
  · exact law1.get hw
  · exact law2.get hw
  · exact law3.get hw
  · exact law4.get hw
  · exact law5.get hw
  · exact law6.get hw
  · exact law7.get hw
  · exact law8.get hw
  · exact law9.get hw
end K4Anchor
end

section
open OMA.S_oeis_a347637 OMA.A347637 OMA.A347637.Blocks OMA.A347637.Blocks.Oracle
namespace K4Anchor

end K4Anchor
end
end

section
open OMA.S_oeis_a347637

namespace OMA.A347637

def pos4 (a b c d : ℕ) : Position := ![a, b, c, d]

def stateIndex (b c d : ℕ) : ℕ :=
  let s := b + c + d
  let t := c + d
  s * (s + 1) * (s + 2) / 6 + t * (t + 1) / 2 + d

def valAt (bits b c d : ℕ) : Bool := bits.testBit (stateIndex b c d)

def stepAt (old a b c d : ℕ) : Bool :=
  (decide (4 ≤ a) && (!valAt old (b+3) c d || !valAt old b (c+3) d || !valAt old b c (d+3))) ||
  (decide (4 ≤ b) && (!valAt old (b-4) c d || !valAt old (b-4) (c+3) d || !valAt old (b-4) c (d+3))) ||
  (decide (4 ≤ c) && (!valAt old b (c-4) d || !valAt old (b+3) (c-4) d || !valAt old b (c-4) (d+3))) ||
  (decide (4 ≤ d) && (!valAt old b c (d-4) || !valAt old (b+3) c (d-4) || !valAt old b (c+3) (d-4)))

theorem eta4 (c : Position) : c = pos4 (c 0) (c 1) (c 2) (c 3) := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)))) i

private theorem sum_pos4 (a b c d : ℕ) : (∑ i, pos4 a b c d i) = a + b + c + d := by
  simp [pos4, Fin.sum_univ_succ, Nat.add_assoc]

theorem step_sound (bits n : ℕ)
    (ih : ∀ c : Position, (∑ i, c i) = n → winsWithFuel 3 n c = valAt bits (c 1) (c 2) (c 3))
    {a b c d : ℕ} (hs : a + b + c + d = n + 1) :
    winsWithFuel 3 (n+1) (pos4 a b c d) = stepAt bits a b c d := by
  let p := pos4 a b c d
  let tab (i j : Fin 4) := let q := move 3 p i j; valAt bits (q 1) (q 2) (q 3)
  have branch (i j : Fin 4) :
      (decide (i ≠ j ∧ 4 ≤ p i) && !winsWithFuel 3 n (move 3 p i j)) =
        (decide (i ≠ j ∧ 4 ≤ p i) && !tab i j) := by
    by_cases h : i ≠ j ∧ 4 ≤ p i
    · have hm := move_total (k := 3) p h.1 h.2
      rw [show (∑ v, p v) = n + 1 from (sum_pos4 _ _ _ _).trans hs] at hm
      rw [ih _ (by omega)]
    · simp [h]
  rw [winsWithFuel]
  change ((List.finRange 4).any fun i => (List.finRange 4).any fun j =>
      decide (i ≠ j ∧ 4 ≤ p i) && !winsWithFuel 3 n (move 3 p i j)) = _
  simp_rw [branch]
  rw [show List.finRange 4 = [0, 1, 2, 3] from rfl]
  simp [List.any, tab, move, p, pos4, stepAt, Bool.and_or_distrib_left, Bool.or_assoc]

end OMA.A347637
end

section
open OMA.S_oeis_a347637

namespace OMA.A347637.Sorted

/-- Four-input sorting network with five comparators. -/
def order (a b c d : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let p := min a b
  let q := max a b
  let r := min c d
  let s := max c d
  let y := max p r
  let z := min q s
  (min p r, min y z, max y z, max q s)

private def cmp (p : Position) (i j : Fin 4) : Position :=
  if p i ≤ p j then p else p ∘ Equiv.swap i j

private theorem cmp_at (p : Position) (i j v : Fin 4) :
    cmp p i j v = if v = i then min (p i) (p j)
      else if v = j then max (p i) (p j) else p v := by
  unfold cmp
  split
  · rename_i h
    by_cases hi : v = i
    · subst v
      simp [Nat.min_eq_left h]
    · by_cases hj : v = j
      · subst v
        simp [hi, Nat.max_eq_right h]
      · simp [hi, hj]
  · rename_i h
    have h' : p j ≤ p i := by omega
    by_cases hi : v = i
    · subst v
      simp [Nat.min_eq_right h']
    · by_cases hj : v = j
      · subst v
        simp [hi, Nat.max_eq_left h']
      · simp [hi, hj, Equiv.swap_apply_of_ne_of_ne hi hj]

private theorem cmp_wins (k f : ℕ) (p : Position) (i j : Fin 4) :
    winsWithFuel k f (cmp p i j) = winsWithFuel k f p := by
  unfold cmp
  split
  · rfl
  · apply relabel_fuel

private def network (p : Position) : Position :=
  cmp (cmp (cmp (cmp (cmp p 0 1) 2 3) 0 2) 1 3) 1 2

private theorem wins_network (k f : ℕ) (p : Position) :
    winsWithFuel k f (network p) = winsWithFuel k f p := by
  simp only [network, cmp_wins]

private theorem network_order (p : Position) :
    let q := order (p 0) (p 1) (p 2) (p 3)
    network p = pos4 q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  funext v
  fin_cases v <;> simp [network, cmp_at, pos4, order] <;> ac_rfl

theorem order_sorted (a b c d : ℕ) :
    let q := order a b c d
    q.1 ≤ q.2.1 ∧ q.2.1 ≤ q.2.2.1 ∧ q.2.2.1 ≤ q.2.2.2 := by
  simp [order]
  omega

theorem order_sum (a b c d : ℕ) :
    let q := order a b c d
    q.1 + q.2.1 + q.2.2.1 + q.2.2.2 = a+b+c+d := by
  simp [order]
  omega

/-- A sorted triple a≤ b≤ c has colexicographic rank a+binom(b+1,2)+binom(c+2,3).
At a fixed total the fourth heap is determined by the first three. -/
def rank (a b c : ℕ) : ℕ := c*(c+1)*(c+2)/6 + b*(b+1)/2 + a

def lookup (bits a b c d : ℕ) : Bool :=
  let q := order a b c d
  bits.testBit (rank q.1 q.2.1 q.2.2.1)

/-- Evaluate the twelve possible directed moves against the preceding outcome layer. -/
def step (k old a b c d : ℕ) : Bool :=
  (decide (k+1 ≤ a) &&
    (!lookup old (a-(k+1)) (b+k) c d ||
     !lookup old (a-(k+1)) b (c+k) d ||
     !lookup old (a-(k+1)) b c (d+k))) ||
  (decide (k+1 ≤ b) &&
    (!lookup old (a+k) (b-(k+1)) c d ||
     !lookup old a (b-(k+1)) (c+k) d ||
     !lookup old a (b-(k+1)) c (d+k))) ||
  (decide (k+1 ≤ c) &&
    (!lookup old (a+k) b (c-(k+1)) d ||
     !lookup old a (b+k) (c-(k+1)) d ||
     !lookup old a b (c-(k+1)) (d+k))) ||
  (decide (k+1 ≤ d) &&
    (!lookup old (a+k) b c (d-(k+1)) ||
     !lookup old a (b+k) c (d-(k+1)) ||
     !lookup old a b (c+k) (d-(k+1))))

private theorem step_sound (k bits n : ℕ)
    (ih : ∀ p : Position, (∑ i, p i) = n →
      winsWithFuel k n p = lookup bits (p 0) (p 1) (p 2) (p 3))
    {a b c d : ℕ} (hs : a+b+c+d = n+1) :
    winsWithFuel k (n+1) (pos4 a b c d) = step k bits a b c d := by
  let p := pos4 a b c d
  let tab (i j : Fin 4) := let q := move k p i j; lookup bits (q 0) (q 1) (q 2) (q 3)
  have branch (i j : Fin 4) :
      (decide (i ≠ j ∧ k+1 ≤ p i) && !winsWithFuel k n (move k p i j)) =
        (decide (i ≠ j ∧ k+1 ≤ p i) && !tab i j) := by
    by_cases h : i ≠ j ∧ k+1 ≤ p i
    · have hm := move_total (k := k) p h.1 h.2
      have hp : (∑ v, p v) = n+1 := by simpa [p, pos4, Fin.sum_univ_succ, Nat.add_assoc] using hs
      rw [ih _ (by omega)]
    · simp [h]
  rw [winsWithFuel]
  change ((List.finRange 4).any fun i => (List.finRange 4).any fun j =>
      decide (i ≠ j ∧ k+1 ≤ p i) && !winsWithFuel k n (move k p i j)) = _
  simp_rw [branch]
  rw [show List.finRange 4 = [0, 1, 2, 3] from rfl]
  simp [List.any, tab, move, p, pos4, step, Bool.and_or_distrib_left, Bool.or_assoc]

/-- Check a single total, visiting each orbit of heap labels once. The offsets
in the inner loops enumerate b ≥ a and c ≥ b, and the upper bounds give d ≥ c. -/
def checkRow (k n old new : ℕ) : Bool :=
  (List.range (n/4+1)).all fun a =>
    (List.range ((n-a)/3+1-a)).all fun ib =>
      let b := a+ib
      (List.range ((n-a-b)/2+1-b)).all fun ic =>
        let c := b+ic
        step k old a b c (n-a-b-c) == new.testBit (rank a b c)

private theorem row_correct {k n a b c d old new : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) (hs : a+b+c+d = n) (h : checkRow k n old new = true) :
    step k old a b c d = new.testBit (rank a b c) := by
  simp only [checkRow, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  have h' := h a (by omega) (b-a) (by omega)
  rw [show a+(b-a) = b by omega] at h'
  have h'' := h' (c-b) (by omega)
  rwa [show b+(c-b) = c by omega, show n-a-b-c = d by omega] at h''

/-- If every sorted row passes its recurrence, the table gives the public game
outcome at every labelled configuration through the last verified total. -/
theorem table_sound {k M : ℕ} (rows : ℕ → ℕ) (zero : rows 0 = 0)
    (checks : ∀ n : Fin M, checkRow k (n.val+1) (rows n.val) (rows (n.val+1)) = true)
    (n : ℕ) (hn : n ≤ M) (p : Position) (hs : (∑ i, p i) = n) :
    winsWithFuel k n p = lookup (rows n) (p 0) (p 1) (p 2) (p 3) := by
  induction n generalizing p with
  | zero => simp [winsWithFuel, zero, lookup]
  | succ n ih =>
    let q := order (p 0) (p 1) (p 2) (p 3)
    have hsum := order_sum (p 0) (p 1) (p 2) (p 3)
    have hp : p 0 + p 1 + p 2 + p 3 = n+1 := by simpa [Fin.sum_univ_succ, Nat.add_assoc] using hs
    have ht : q.1 + q.2.1 + q.2.2.1 + q.2.2.2 = n+1 := hsum.trans hp
    obtain ⟨h₁,h₂,h₃⟩ := order_sorted (p 0) (p 1) (p 2) (p 3)
    rw [← wins_network k (n+1) p, network_order p]
    exact (step_sound k (rows n) n (ih (by omega)) ht).trans
      (row_correct h₁ h₂ h₃ ht (checks ⟨n, by omega⟩))

/-- Translate the last row's bit test on the bounded side heaps into a seed
for all labelled positions. The distinguished heap is determined by the total. -/
theorem seed {k M : ℕ} (rows : ℕ → ℕ) (zero : rows 0 = 0)
    (checks : ∀ n : Fin M, checkRow k (n.val+1) (rows n.val) (rows (n.val+1)) = true)
    (bits : ∀ b c d : Fin (2*k+1), lookup (rows M) (M-b.val-c.val-d.val) b c d = false)
    (p : Position) (hs : (∑ i, p i) = M) (hb : ∀ i : Fin 4, i ≠ 0 → p i ≤ 2*k) :
    nextWins k p = false := by
  have ht : p 0 + p 1 + p 2 + p 3 = M := by simpa [Fin.sum_univ_succ, Nat.add_assoc] using hs
  rw [nextWins, hs, table_sound rows zero checks M (by omega) p hs]
  have h := bits ⟨p 1, by have := hb 1 (by decide); omega⟩
    ⟨p 2, by have := hb 2 (by decide); omega⟩ ⟨p 3, by have := hb 3 (by decide); omega⟩
  simpa only [show M-p 1-p 2-p 3 = p 0 by omega] using h

end OMA.A347637.Sorted
end

section
namespace OMA.A347637.Sorted.K3

/-- Winning positions in colexicographic order on the three smaller heaps. -/
private def rowBits : ℕ → ℕ
  | 0 => 0x0
  | 1 => 0x0
  | 2 => 0x0
  | 3 => 0x0
  | 4 => 0x1
  | 5 => 0x3
  | 6 => 0x17
  | 7 => 0x437
  | 8 => 0xcbe
  | 9 => 0x302cfe
  | 10 => 0x313dec
  | 11 => 0x801f179f8
  | 12 => 0x584df37ba1
  | 13 => 0x10000f805f3e7c1
  | 14 => 0x30026f9dfe7fb06
  | 15 => 0x1000004f0007e05fb73203
  | 16 => 0x300000df0ceffbdfffc0bb
  | 17 => 0xf0000df7046f9bbcfe8017
  | 18 => 0x200000045f0219dff3dffffbfbc25f7
  | 19 => 0x6000008cf702097eb09fe7dae280cae
  | 20 => 0x100000000049f000209dff0e7bfff7ffffffdb07ffe
  | 21 => 0x20000000042501022affb043bf5f51532224112d88
  | 22 => 0x3000000000009be00000219dbf010e7bfff3efffffffffff83f3f9fc
  | 23 => 0x4000000000000000000000000000000000100027cb0202dffdf08626e021360eccb37801
  | 24 => 0x400000000000004df00000000433bfe00030e7bbfe0b3efffff7fffffffdcffb1ff7ffe9
  | 25 => 0x300000000000000000000000000000000000000000020011c860300029de4e0478eb7e0100020142621d84e70000
  | 26 => 0xb0000000000000000137c0000000000219dff00002061cf7ffc010f3efffff377ffffffffffffffffffffff7fbf7
  | 27 => 0x800000000000000000000000000000000000000000000000000100004410000402002580804006d30020593002241200440180002004110001
  | 28 => 0x5800000000000000000004df000000000000008677fc0000001030e7bfff00c0e1e7dffffe1f3f7ffffff7efffffffffffffffffffdfffffbff
  | 29 => 0x4000110400000020000108040100000904004008185002680100004c0141000000000004c100001
  | 30 => 0xb0000000000000000000000026f80000000000000000219dff000000000040c39efffc00806070f3efffff03c3e7effffffe7f7fffffffffffffffffffffffffffffbffffffff
  | 31 => 0x100004410000000000800004201000008000008200200200051200040010300004800200100000800000000000080000000
  | 32 => 0xb0000000000000000000000000004df0000000000000000000010ceff80000000000001030e7bfff0000020181c3cfbffffc0381e1f3f7ffffff0fcfeffffffffefdfffffffffffffffffffffffffffffffffffffff
  | 33 => 0x80002208000000000000200001080400000002000002080080040000048100020004060a0000800020000110000408000000000000000000000000000
  | _ => 0

set_option maxHeartbeats 0 in
private theorem rows_checked : ∀ n : Fin 33,
    OMA.A347637.Sorted.checkRow 3 (n.val+1) (rowBits n.val) (rowBits (n.val+1)) = true := by
  intro n
  fin_cases n <;> decide +kernel

theorem bounded_seed (p : OMA.S_oeis_a347637.Position) (hs : (∑ i, p i) = 33)
    (hb : ∀ i : Fin 4, i ≠ 0 → p i ≤ 6) : OMA.S_oeis_a347637.nextWins 3 p = false := by
  exact OMA.A347637.Sorted.seed rowBits rfl rows_checked (by decide +kernel) p hs hb

end OMA.A347637.Sorted.K3
end

section
namespace OMA.A347637.Sorted.K5

/-- Winning positions in colexicographic order on the three smaller heaps. -/
private def rowBits : ℕ → ℕ
  | 0 => 0x0
  | 1 => 0x0
  | 2 => 0x0
  | 3 => 0x0
  | 4 => 0x0
  | 5 => 0x0
  | 6 => 0x1
  | 7 => 0x3
  | 8 => 0x17
  | 9 => 0x437
  | 10 => 0x100cbf
  | 11 => 0x800302cff
  | 12 => 0x1800b13dfe
  | 13 => 0x300005804f17dfe
  | 14 => 0x300027845f37fec
  | 15 => 0x1000001f0022f84df3fbf8
  | 16 => 0xb00000df0426f8cfe7fba0
  | 17 => 0x100000001f0000c5f0467f0dfe7e7c0
  | 18 => 0x30000000df02185ff0c6ff1df8ffb01
  | 19 => 0x20000000004f000000cff0009dff0cefc1ffdf3201
  | 20 => 0x6000000000df0002185ff0e38dff1cffe3fc2fc007
  | 21 => 0x10000000000001e00000000dff00000bdfd021bffb1dfe0bffce8003
  | 22 => 0x3000000000008be00000218dff030e79fff1e7bffe3dff97c50c00be
  | 23 => 0x4000000000000000f000000000019fe0000000bff500021bff2063bfcb3fe067fa080017
  | 24 => 0xc000000000000005f00000000433bfe01030e7bffe0f3efbffd3effffb7fff8790012dfb
  | 25 => 0x3c00000000000084ff00000000037f680000023bfa101067ff8f0effc5f7c25072000043f
  | 26 => 0x17c0000000000018dff00002061cf7ffe070f3efffff3f7effffb7effffbffd80644b37f37
  | 27 => 0x4000000000000000013fc0000000000639bb700000020cff64601010effb0f031eff85f7df84ebf8900400100cff
  | 28 => 0x16000000000000008237fc0000001030e7bfff00c0e1e7dffffe1f3f7efffff7f7fffffffdfff4bf32248cdf7eeff
  | 29 => 0xb600000000000041866edc0000001010aff32b00402063dfe49e03073fff45f0c7ff84ffbd19202e2001800a139ee
  | 30 => 0xc00000000000000000210dff000000000040438efffc00806070f3efffff03c3e7effffffe7f7f7fffffffffffffdffffecdbc066f9dffffdfe
  | 31 => 0x1080000000000000000201325000000008041459fcdec0080003073fee65f00c0616ffdc9be041f7fe8cff484509204714c00180025845836388
  | 32 => 0x20000000000000000000000000000c300000000000000000000108eff80000000000001030e3bfff0000020181c3cfbffffc0381e1f3f7ffffff0fcfefeffffffefffffffffffffffffdfffd89dff08effbfffffbfc
  | 33 => 0x1000000000000000000001001008000000000020000027624b0010000180429ffb9b740100203167fcccdd0101e7dffb1bfa08004318200104254001e50804b0426e8cc070000
  | 34 => 0xb000000000000000000000000000000040b000000000000000000000000201dff0000000000000000081873dfff800000000806070f3efffff00300e0787cfdffffffc0f87e7f7ffffffff3fdfffffffffffffffffffffffffffbffffc33fff1dfff7ffe7ffea
  | 35 => 0x100000000000000000000001020000300000000000000000000002000000000400000000203cc447002002018089bdf7335c02006163e7399cf50203040863040010000004001200100002c61844f0c6611c0000001
  | 36 => 0x160000000000000000000000000000000000005f0000000000000000000000000000209dff000000000000000000001030e7bfff00000000000040303879f7ffff800400c0381e1f3f7ffffff00f03e1f9fdffffffffc3f9fefffffffffff7fffffffffffffffffffffffffffe7ffff787ffff3fffd7fffffbf5
  | 37 => 0x10000002000000000000000000000000000000000000000200000000001c42008008000000000042878840600400601091f58ee72940403028214338200040000000080022000010000040841840784084471ce00000000005
  | 38 => 0xb00000000000000000000000000000000000000009be00000000000000000000000000000000219dff0000000000000000000000001030e7bfff0000000000000000806070f3efffff000000200601c0f0f9fbffffff801c03c0f87e7f7ffffffff03f0fe7fbffffffffffcffbffffffffffffffffffffffffffffffffeffffffdfeffffffeffffb7ffffbffeffff7
  | 39 => 0x400000000003080010000004000000000001028400a00100000000044840108024008000141a4850de08000806000000004001080000002000004000800800084040801400084003c000000000008
  | 40 => 0x2c000000000000000000000000000000000000000000004df0000000000000000000000000000000000000433bfe00000000000000000000000000001030e7bfff00000000000000000000806070f3efffff0000000000400c0381e1f3f7ffffff000c00e01e07c3f3fbffffffff807c0fc3f9fefffffffffff0ff3fefffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffff
  | 41 => 0x4000000000020800100000000008000000000002040000400100000000000042020000010002000000090880000002000100602800000001000410000000001000001000001000000080800000000000000000000800100000000000001
  | 42 => 0xb0000000000000000000000000000000000000000000000000137c00000000000000000000000000000000000000000219dff0000000000000000000000000000000002061cf7ffe000000000000000000000000806070f3efffff00000000000000400c0381e1f3f7ffffff0002001801c03c0f87e7f7ffffffff003c03e07e1fcff7ffffffffff81fc3fcffbfffffffffffff3ff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffff
  | 43 => 0x40000000000208001000000000000008000000000002040000400000020000000000000404000002000200000000008884000000100004000028120000000040000200c00000000042000020000000080000002000100000000100000000000000000000000000004000000000000
  | 44 => 0x580000000000000000000000000000000000000000000000000000004df000000000000000000000000000000000000000000000008677fc00000000000000000000000000000000000001030e7bfff0000000000000000000000000000100c0e1e7dffffe000000000000000000400c0381e1f3f7ffffff00000002001801c03c0f87e7f7ffffffff000e007807c0fc3f9fefffffffffff00fc0fe1fe7fdfffffffffffff87fcffdffffffffffffffff7feffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 45 => 0x8000000000041000200000000000000000080000000000020400004000000000020000000000000404000002000100000000000002100800000020000400000002411000000002000008018050000000001000000400000000002080000040000008000000004020000000000000000000000000000000000000000000000000000
  | 46 => 0xb00000000000000000000000000000000000000000000000000000000000026f8000000000000000000000000000000000000000000000000000219dff000000000000000000000000000000000000000000040c39efffc000000000000000000000000000000000806070f3efffff0000000000000000000000080180703c3e7effffffe000000000002001801c03c0f87e7f7ffffffff0003000e007807c0fc3f9fefffffffffff003e01f81fc3fcffbfffffffffffff03fc3fe7feffffffffffffffff9ffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 47 => 0x40000000000208001000000000000000000000010000000000004080000800000000000000200000000000004040000020000000100000000000000100800000020000200000000000884200000000400000800001404800000000080000010030000000000080000000800000000200000000080001000000000008000000000000000000000000000000000000000000000000000000
  | 48 => 0xb0000000000000000000000000000000000000000000000000000000000000000004df00000000000000000000000000000000000000000000000000000000010ceff8000000000000000000000000000000000000000000000001030e7bfff0000000000000000000000000000000000000020181c3cfbffffc000000000000000000000000000400c0381e1f3f7ffffff0000000000000000400300380781f0fcfeffffffffe00010003000e007807c0fc3f9fefffffffffff000f003e01f81fc3fcffbfffffffffffff00fe07f87fcffdffffffffffffffff0ffcffefffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 49 => 0x10000000000082000400000000000000000000000000080000000000020400004000000000000000000040000000000000808000004000000000001000000000000001008000000200001000000000000001080200000000400000400000000481100000000010000001001802800000000004000000020000000000008000000001000000040000000000100400000000000000000000000000000000000000000000000000000000000000000000
  | 50 => 0xb0000000000000000000000000000000000000000000000000000000000000000000000004df000000000000000000000000000000000000000000000000000000000000000219dff00000000000000000000000000000000000000000000000000000081873dfff80000000000000000000000000000000000000000000806070f3efffff00000000000000000000000000000000100300e0787cfdffffffc000000000000000000002001801c03c0f87e7f7ffffffff0000000020006001c00f00f81f87f3fdffffffffffe0007000f003e01f81fc3fcffbfffffffffffff003f00fe07f87fcffdffffffffffffffff03fe1ff9ffdfffffffffffffffffff3ffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 51 => 0x400000000002080010000000000000000000000000000000020000000000008100001000000000000000000000000200000000000004040000020000000000000000200000000000000201000000040000000010000000000000000802000000004000002000000000000882100000000010000000800000500900000000000800000002003000000000000400000000040000000001000000000002000010000000000000200000000000000000000000000000000000000000000000000000000000000000000000
  | 52 => 0x160000000000000000000000000000000000000000000000000000000000000000000000000000004df000000000000000000000000000000000000000000000000000000000000000000000219dff000000000000000000000000000000000000000000000000000000000001030e7bfff000000000000000000000000000000000000000000000000040303879f7ffff80000000000000000000000000000000000000400c0381e1f3f7ffffff00000000000000000000000000800600700f03e1f9fdffffffffc00000000000010003000e007807c0fc3f9fefffffffffff0000c000e001e007c03f03f87f9ff7ffffffffffffe001f003f00fe07f87fcffdffffffffffffffff00ff03fe1ff9ffdfffffffffffffffffff0ffe7ffbffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 53 => 0x2000000000010400080000000000000000000000000000000000000800000000000204000040000000000000000000000000000080000000000001010000008000000000000000000001000000000000001008000000200000000000002000000000000000100400000000800000200000000000000010801000000000100000004000000000901100000000000800000001000c00a00000000000080000000004000000000000080000000000080000000400000000000004008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0

set_option maxHeartbeats 0 in
private theorem rows_checked : ∀ n : Fin 53,
    OMA.A347637.Sorted.checkRow 5 (n.val+1) (rowBits n.val) (rowBits (n.val+1)) = true := by
  intro n
  fin_cases n <;> decide +kernel

theorem bounded_seed (p : OMA.S_oeis_a347637.Position) (hs : (∑ i, p i) = 53)
    (hb : ∀ i : Fin 4, i ≠ 0 → p i ≤ 10) : OMA.S_oeis_a347637.nextWins 5 p = false := by
  exact OMA.A347637.Sorted.seed rowBits rfl rows_checked (by decide +kernel) p hs hb

end OMA.A347637.Sorted.K5
end

section
open OMA.S_oeis_a347637 OMA.A347637.Phases

namespace OMA.A347637.Sorted

def phaseTest (k : ℕ) (tag : Fin 6) (a b c : ℕ) : Bool :=
  match tag.val with
  | 0 => decide (0 < c ∧ c ≤ k)
  | 1 => decide (0 < c ∧ b = 0)
  | 2 => decide (0 < b ∧ b ≤ k ∧ 2 ≤ c ∧ 0 < a)
  | 3 => decide (0 < b ∧ b ≤ k ∧ 2 ≤ c ∧ k+2 ≤ c)
  | 4 => decide (b = k+1 ∧ a = 0)
  | _ => decide (b = k+1 ∧ c = k+1 ∧ a ≤ k)

private theorem phaseTest_eq (k : ℕ) (tag : Fin 6) (a b c : ℕ) :
    phaseTest k tag a b c = true ↔ tagOK k tag a b c := by
  fin_cases tag <;> simp [phaseTest,tagOK]

/-- Only the first two sides need to be enumerated once a slice is fixed. -/
def phasesChecked (k bits : ℕ) : Bool :=
  (List.finRange 6).all fun tag =>
    (List.range (3 + tagPhase tag)).all fun l =>
      (List.range (2*k+1)).all fun a =>
        (List.range (2*k+1)).all fun b =>
          let s := l*k+4+tagPhase tag
          let c := s-a-b
          !(decide (a ≤ b ∧ b ≤ c ∧ c ≤ 2*k ∧ a+b+c = s ∧ s ≤ 4*k) &&
            phaseTest k tag a b c && lookup bits (6*k+9-s) a b c)

theorem phase_all_totals {k M : ℕ} (hk : 7 ≤ k) (hM : M = 6*k+9)
    (rows : ℕ → ℕ) (zero : rows 0 = 0)
    (checks : ∀ n : Fin M, checkRow k (n.val+1) (rows n.val) (rows (n.val+1)) = true)
    (anchors : phasesChecked k (rows M) = true) (m : ℕ) :
    ∃ c : Position, (∑ i, c i) = m ∧ nextWins k c = false := by
  apply of_seven_slices hk _ m
  intro tag a b c l hab hbc hc hcSum htag hl hsum
  have hv := (phaseTest_eq k tag a b c).mpr htag
  have ha : a < 2*k+1 := by omega
  have hb : b < 2*k+1 := by omega
  have hli : l < 3+tagPhase tag := by omega
  simp only [phasesChecked, List.all_eq_true, List.mem_finRange, List.mem_range] at anchors
  have h := anchors tag (by simp) l hli a ha b hb
  rw [show l*k+4+tagPhase tag-a-b = c by omega, ← hsum] at h
  simp [hab,hbc,hc,hcSum,hv] at h
  let p : Position := ![6*k+9-(a+b+c),a,b,c]
  have hs : (∑ v, p v) = M := by simp [p, Fin.sum_univ_succ]; omega
  change nextWins k p = false
  rw [nextWins,hs,table_sound rows zero checks M (by omega) p hs]
  simpa [p] using h

end OMA.A347637.Sorted
end

section
open OMA.S_oeis_a347637

namespace OMA.A347637.Sorted.K7Phase

private def rowBits : ℕ → ℕ
  | 0 => 0x0
  | 1 => 0x0
  | 2 => 0x0
  | 3 => 0x0
  | 4 => 0x0
  | 5 => 0x0
  | 6 => 0x0
  | 7 => 0x0
  | 8 => 0x1
  | 9 => 0x3
  | 10 => 0x17
  | 11 => 0x437
  | 12 => 0x100cbf
  | 13 => 0x800302cff
  | 14 => 0x100001800b13dff
  | 15 => 0x1000000300005804f17dff
  | 16 => 0x3000000b00027845f37ffe
  | 17 => 0x300000000b000004f0022f84df3fffe
  | 18 => 0x300000004f000045f0426f8cff7ffec
  | 19 => 0x20000000001f00000045f00084df0467f8dff7fbf8
  | 20 => 0x16000000000df0000084df0208cff0c6ff9dfeffba0
  | 21 => 0x10000000000003e00000000c5f000208cff0218dff0ceff1ffefe7c0
  | 22 => 0x3000000000001be000000185ff010218dff0619dfe1cfff3ff8ffb00
  | 23 => 0x4000000000000004f000000000019fe00000609dff010619dfe0639ffe1dffc3ffdf3200
  | 24 => 0xc00000000000000df00000000030bfe01030238dff030639ffe0e3bff83dffe7fc2fc001
  | 25 => 0x10000000000000000003c0000000000000dff00000000c17bfe00010e1bfff030e3bff80e7bffc3ffe0fffce8001
  | 26 => 0x30000000000000000117c0000000000018dff000020604f3ffe0707067bfff070e7bffc1e7ffc07fff97c50c0007
  | 27 => 0x8000000000000000000000f000000000000000033fc000000000060bfff00000023c37ffa01031e3bffb071e7ffc01effff17fe067fa080003
  | 28 => 0x18000000000000000000005f000000000000000677fc000000103027bfff00c0e1e0df7ffe0f0f0efffff0f1effff03effc02ffff87900000bf
  | 29 => 0x100000000000000000000000007800000000000000000084ff0000000000000186fffc0000000011e3bff500002067cfffe603073efffcb0f3effc013ffffacfc250720000017
  | 30 => 0x30000000000000000000000002f80000000000000000018dff000000000040c09efffc00806070f06fffff03c3e3e1dffffe1f1f1effffa1f3ffffa27ff8050ffd80600012dfe
  | 31 => 0x100000000000000000000000000000f0000000000000000000000027f80000000000000000639fff000000000000479ffed40000001037efffa3004060efdfff1c070f7fffc4b1f7ff800c7ffffa0f890040000043f
  | 32 => 0x300000000000000000000000000005f000000000000000000001046ff8000000000000103067bfff0000020181c3c3bffffc0381e1f3f1effffe0fc7e7e7fffffa3f3f7ffffeb3f7fffb50fe08900f3000044b37ffb
  | 33 => 0xf0000000000000000000000000004ff0000000000000000000030cfff80000000000000011effbb5000000000040dfbfec880000203077fffb0d00c0e1effff0be0f1f7ff845f3ffe004a0fff7200e2000000100cff
  | 34 => 0x5f000000000000000000000000008dff0000000000000000081871dfff800000000806070f1effffe00300e0787cfcffffff40f87e7f7f7fffff31fcfefefffffd67f7ffffffdb7fffffb00fc22000c42258cdf7ff37
  | 35 => 0x400000000000000000000000000000004ff000000000000000000000010219fff00000000000000000018f3bdda00000000000001077ff73210000000080c3dffdc80c00806071f7ff705f01c1e7fffe09fe1f7ffe08deb7f0211200f9c400080000800303dff
  | 36 => 0x140000000000000000000000000000008dff00000000000000000000003063bfff00000000000040303879f7ffff800400c0381e1f3f7ffffff00f03e1f9fdfdfffffec3f9feff7ffffffef3fdfeffffffebeff7ffffff4bfffde6000f28844b0c66f9dffeacff
  | 37 => 0xb40000000000000000000000000000219fff000000000000000000003070c77bb70000000000000010187bef3991800000000802071f7de620b0010020183cfff79817c0180e1f7ffde04ff03c7efff811bfefeff021964bfe0844000e10000100001800f17fff
  | 38 => 0x9b6000000000000000000000000101063bfff0000000000000000806070f1efffff000000200601c0f0f9fbffffff801c03c0f87e7f7ffffffff03f0fe7fbfdffffffffcffbfeff7ffffffdf7fdfffffffffbffeffffee44bfcf388449c618cdf1ceffbfefd7dff
  | 39 => 0x4000000000000000000000000000000000011bb60000000000000000000000203030c77bb70000000000000000802051f39e732b000000000200403079ffce312780040040180e1f7ff9c445f003006078fdffe7213fc0383e7ffffa08dff0f1fffe0433dbf7e830844002f82100003800000a00027045e3fbee
  | 40 => 0x2700000000000000000000000000000102063bfff0000000000000000000080207071efffff0000000000400c0381e1f3f7ffffff000c00e01e07c3f3fbffffffff807c0fc3f9feff7ffffffff0ff3feffbffffffffffdffbfefffffffffffffffffffffd9bffffff798cdbf0c618cdf0e39dff3dfffffdfbfffe
  | 41 => 0x2642000000000000000000000000000010008673250000000000000000040080a0b0f39e737b000000000040000180e1f7df1c665f000400000600c0b1fbef8c626f800c00c0383e7ffdf388cff00701e1fbfff7c8637fc0c0fefffd0619fff4e105021088008f8892100001e0800004b00004580426c0cf87e388
  | 42 => 0x200000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000001c30000000000000000000000000000000002041c77ffe00000000000000000000000080607071efffff00000000000000400c0381e1f1f7ffffff0002001801c03c0f87e7f7ffffffff003c03e07e1fcff7ffffffffff81fc3fcffbfefffffffffff3ff7feffbffffffffffffffffffffffffdfffffffffff73bfffef1ce39dffc20e39dff1e7bfff7ffffffff7fbfc
  | 43 => 0x201000000000000000000000000000000000200008c402000000000000000000000400000010e31c624b00000000000800000c008143f3df1ce6dd000200000080040182c7ff9e38ccdd000800200e03c3e7ffcf18c6fe801c01c0b8fcfff9e619dfd00807e7f7ffec18e7ff408000818300440001c102144200003f2a1800004b8000084dd0208cc00c6e01dc0f0000
  | 44 => 0x5000000000000000000000000000000000000000000000000000000000b0000000000000000000000000000000000000000000000000702c00000000000000000000000000000000000001000e7bfff0000000000000000000000000000100c0e1e3dffffe000000000000000000400c0381e1f1f7ffffff00000002001801c03c0f87e7f7ffffffff000e007807c0fc3f9fefffffffffff00fc0fe1fe7fdff7ffffffffff87fcffdffbfffffffffffff7fffffffffffffffffffffffffffffffbffffffffffbcf7ffffec71e7bfff061e7bfff3effffffffff7ffefffea
  | 45 => 0x40000000000000000000000000000000000020100000400300000000000000000000000000000000000043080000000000000000008000000000040138e18c44700010000001000400c0104cfbf9e39ccd50004000001400c0b0fcfbf1c719cf5001400600e0b8fefdf9e31cefa802007c3f1fcf9f30e3bff5010000402060c0010000100000000210000138000410000005c281000844f010218cc10619c001ce003c0000000
  | 46 => 0xb00000000000000000000000000000000000000000000000000000000000002d800000000000000000000000000000000000000000000000000001805f000000000000000000000000000000000000000000040039efffc000000000000000000000000000000000806070f3efffff0000000000000000000000080180703c3e3effffffe000000000002001801c03c0f87e7f7ffffffff0003000e007807c0fc3f9fefffffffffff003e01f81fc3fcffbfffffffffffff03fc3fe7feffdfffffffffffff9ffdfffffffffffffffffffffffffffffffffffffffffffffffffeffffffffff9e7dffffffe0e3efffff0f3effffe7fffffefffff3fffffbf6
  | 47 => 0x10000000000000000000000000000000000000000080400000000c00000000000000000000000000000000000000000100000000000000000000000010000000000000061821080000000001000000000000000000401f1c30840700020000002800c008121fdf3f3c739ca70008000800c018261fcf1e38e38da5002000e05c3f1fd78f3873cfd080400c000102818700040000200000000000040000420000002080000007000100001080983030208443030639c020e380003c000000000001
  | 48 => 0xb0000000000000000000000000000000000000000000000000000000000000000004df00000000000000000000000000000000000000000000000000000000010026f8000000000000000000000000000000000000000000000001000e7bfff0000000000000000000000000000000000000020181c3cfbffffc000000000000000000000000000400c0381e1f3f7ffffff0000000000000000400300380781f0fcfeffffffffe00010003000e007807c0fc3f9fefffffffffff000f003e01f81fc3fcffbfffffffffffff00fe07f87fcffdffffffffffffffff0ffcffefffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffe3effffffefc1f7ffffff1f7fffffaffffffeffffffffeffffd
  | 49 => 0x800000000000000000000000000000000000000000000020100000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000002000000000000000000003c3041000200020000000000000000000220503e18208026000400020018008010463eae1e78e38925001000180181306e1e2e1c71e19b2100400600a00008140c38002000008000000000000001000010400000000002000000040000008000000004020406041000702010208407070e380001e0000000000000000005
  | 50 => 0xb0000000000000000000000000000000000000000000000000000000000000000000000004df000000000000000000000000000000000000000000000000000000000000000008dff00000000000000000000000000000000000000000000000000000080873dfff80000000000000000000000000000000000000000000806070f3efffff00000000000000000000000000000000100300e0787cfdffffffc000000000000000000002001801c03c0f87e7f7ffffffff0000000020006001c00f00f81f87f3fdffffffffffe0007000f003e01f81fc3fcffbfffffffffffff003f00fe07f87fcffdffffffffffffffff03fe1ff9ffdfffffffffffffffffff3ffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffe7ffffffffff3fffffffb3fffffffefffffff7ffff7fffffff7
  | 51 => 0x10000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000001810000001000000004000000000000000000000080582040000800040000000000000000008240800c10200024000800060010010220cc9c2c1cf0e1120100200000140240001028187000400000800c000000000000000800008100000000000000800000008000000002000000000800010001000000080004020400008000102080010f0e00000000000000000000000009
  | _ => 0

set_option maxHeartbeats 0 in
private theorem rows_checked : ∀ n : Fin 51,
    OMA.A347637.Sorted.checkRow 7 (n.val+1) (rowBits n.val) (rowBits (n.val+1)) = true := by
  intro n
  fin_cases n <;> decide +kernel

set_option maxHeartbeats 0 in
theorem all_totals (m : ℕ) :
    ∃ c : Position, (∑ i, c i) = m ∧ nextWins 7 c = false :=
  phase_all_totals (M := 51) (by decide) rfl rowBits rfl rows_checked (by decide +kernel) m

end OMA.A347637.Sorted.K7Phase
end

section
open OMA.S_oeis_a347637

namespace OMA.A347637

/-- A single odd layer of losing positions in the bounded box settles every total
for this transfer size. Propagation gives a losing position above the requested
total, and descent supplies one at the requested total. -/
theorem all_totals_of_odd_layer {k M : ℕ} (hodd : Odd M) (hlarge : 8*k ≤ M)
    (seed : ∀ c : Position, (∑ i, c i) = M → SideBound k c → nextWins k c = false)
    (m : ℕ) : ∃ c : Position, (∑ i, c i) = m ∧ nextWins k c = false := by
  obtain ⟨u,hu⟩ := hodd
  rcases Nat.even_or_odd m with ⟨t,ht⟩ | ⟨t,ht⟩
  · rw [show m = 2*t by omega]
    exact even_total k t
  let N := max M m
  let c : Position := fun i => if i = 0 then N else 0
  have hs : (∑ i, c i) = N := by simp [c]
  have hseed := propagate (M:=M) (k:=k) hlarge seed
    ((N-M)/2) c
  have hlose : nextWins k c = false := by
    apply hseed
    · rw [hs]
      dsimp [N]
      omega
    · intro i hi
      simp [c, hi]
  exact descend ((N-m)/2) c (by rw [hs]; dsimp [N]; omega) hlose


end OMA.A347637
end

section
open OMA.S_oeis_a347637 OMA.A347637 OMA.A347637.Blocks OMA.A347637.Blocks.Oracle
open OMA.A347637.Blocks.ParityStrategy
namespace K4Fallback
private def inDomain (b r : Position) : Prop := 2≤∑ i,b i ∧ ((∑ i,b i)=5 → ∃ i,r i≤5)
private def predicted (k : Nat) (b r : Position) : Prop :=
  K4Atlas.classify (∑ i,b i) (Six.multisetRank b) ⟨k,r 0,r 1,r 2,r 3⟩=true

theorem cofinal : OMA.R_oeis_a347637_R1.H4 := by
  classical
  intro k odd ge available m
  refine ⟨0,?_⟩
  change ∃ p : Position, (∑ i,p i)=m ∧ nextWins k p=false
  by_cases hk : 9≤ k
  · have ho : k%2=1 := by obtain ⟨s,e⟩:=odd;omega
    let P := fun b r : Position =>
      if inDomain b r then predicted k b r else nextWins k (board k b r)=false
    apply Six.all_of_reachable_five hk ho P _ _ _ m
    · intro b r hr upper hc ht
      by_cases domain : inDomain b r
      · have h := available hk b r hr hc domain.1 upper ht domain.2
        dsimp only at h
        rw [K4Atlas.prescribed_classification] at h
        simp only [P,if_pos domain]
        exact h
      · apply of_equiv
        simp [P,domain]
    · intro b r hb small
      have dom : inDomain b r := ⟨by omega,fun _=> small⟩
      simp only [P,dom,if_true,predicted,hb,Six.atlasBoundary]
    · intro b r hr lo hi hc hp total anchor
      obtain ⟨v,hv⟩ := anchor_residual hk hc total anchor
      have dom : inDomain b r := ⟨by omega,fun _ => ⟨v,by omega⟩⟩
      rw [show P b r = predicted k b r by simp [P,dom]]
      obtain ⟨_,pred⟩ := K4Anchor.arithmetic_seeds hk odd b r hr lo hi hc hp total anchor
      simpa only [predicted,Fin.sum_univ_four,Six.multisetRank,K4Anchor.rank] using pred
  · have small : k=3 ∨ k=5 ∨ k=7 := by obtain ⟨z,hz⟩ := odd; omega
    rcases small with rfl|rfl|rfl
    · exact all_totals_of_odd_layer (k:=3) (M:=33) (by decide) (by decide) Sorted.K3.bounded_seed m
    · exact all_totals_of_odd_layer (k:=5) (M:=53) (by decide) (by decide) Sorted.K5.bounded_seed m
    · exact Sorted.K7Phase.all_totals m
end K4Fallback
end

theorem OMA.solution : OMA.R_oeis_a347637_R1.H4 := by
  exact K4Fallback.cofinal
