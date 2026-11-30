import OMAReductions.R_SnakeInBox_coil_small_dimensions_R1_H3_R1_H1_R1

/-!
# Two crossings of a coordinate in a long induced cycle of the seven-cube

Following the parity-sheet reduction by @holoiii and the original projection by
@steveDOTdigital, restore the missing bit to work in the physical seven-cube.
A closed walk crosses every coordinate cut an even number of times. If the
cycle omits a coordinate, it lies in a six-cube, where counting the unused
edges at its vertices bounds its size by 38. If it crosses a coordinate
twice, cutting at those edges gives two induced six-cube paths with common
endpoints and disjoint interiors. H1 is the resulting finite path-packing
problem. H2 retains the fixed five directions and the lower bounds on the
number of times all seven coordinates occur.
-/

-- Credit: @holoiii

namespace OMA.R_SnakeInBox_coil_small_dimensions_R1_H3_R1_H1_R1_H2_R1

/-- Opposite six-cube facets cut a seven-cube coil with two crossings
into induced paths with common endpoints and disjoint interiors. -/
def H1 : Prop :=
  let path (k : ℕ) (p : ℕ → BitVec 6) := ∀ i j, i < j → j < k →
    p i ≠ p j ∧ ((p i ^^^ p j).toNat ∈ ({1,2,4,8,16,32} : Finset ℕ) ↔ j = i + 1)
  ∀ m l : ℕ, 2 ≤ l → l ≤ m → ∀ p q : ℕ → BitVec 6,
    p 0 = q 0 → p (m-1) = q (l-1) → path m p → path l q →
    (∀ i j, 0 < i → i + 1 < m → 0 < j → j + 1 < l → p i ≠ q j) → m + l ≤ 48

/-- The remaining physical cycles retain their five different initial directions.
Each direction occurs at least four times, and one occurs at least eight times. -/
def H2 : Prop :=
  ∀ n : ℕ, ∀ hn : 50 ≤ n, Even n → ∀ F : Fin n → BitVec 7,
    let D := ({1,2,4,8,16,32,64} : Finset (BitVec 7))
    let count (c : BitVec 7) := (Finset.univ.filter (fun i : Fin n =>
      F i ^^^ F ⟨(i.val + 1)%n,Nat.mod_lt _ (by omega)⟩ = c)).card
    Function.Injective F →
    (∀ i j, (F i ^^^ F j).toNat ∈ ({1,2,4,8,16,32,64} : Finset ℕ) ↔
      Nat.dist i.val j.val = 1 ∨ Nat.dist i.val j.val = n-1) →
    (∀ i : Fin n, i.val < 6 → (F i).toNat%64 = ([0,0,1,3,7,15] : List ℕ)[i.val]!) →
    (∀ c∈D, Even (count c) ∧ 4 ≤ count c) → (∃ c∈D, 8 ≤ count c) → False

end OMA.R_SnakeInBox_coil_small_dimensions_R1_H3_R1_H1_R1_H2_R1

namespace OMA.R_SnakeInBox_coil_small_dimensions_R1_H3_R1_H1_R1_H2_R1.Shell

/-- Restore the deleted coordinate from the index parity and the Hamming
parity of the remaining six bits. -/
theorem physical_lift (n : ℕ) (hn : 50≤n) (ev : Even n) (p : ℕ → BitVec 6)
    (inj : ∀ s t : ℕ, t<n → t%2=0 → p s=p (s+t) → t=0)
    (arc : ∀ s t : ℕ, t<n → t%2=1 →
      (((p s ^^^ p (s+t)).toNat ∈ ({0,1,2,4,8,16,32} : Finset ℕ)) ↔ t=1 ∨ t=n-1)) :
    ∃ F : Fin n → BitVec 7, Function.Injective F ∧
      (∀ a b, (F a ^^^ F b).toNat ∈ ({1,2,4,8,16,32,64}:Finset ℕ) ↔
          Nat.dist a.val b.val=1 ∨ Nat.dist a.val b.val=n-1) ∧
      ∀ a, (F a).toNat%64=(p a.val).toNat := by
  let lift (s : Bool) (v : BitVec 6) := BitVec.ofNat 7
    (v.toNat+64*((((0x6996966996696996 : Nat).testBit v.toNat).toNat+s.toNat)%2))
  let sheet (j : ℕ) := decide (j%2=1)
  let R (v w : BitVec 6) := (v ^^^ w).toNat∈({0,1,2,4,8,16,32}:Finset ℕ)
  let A (v w : BitVec 7) := (v ^^^ w).toNat∈({1,2,4,8,16,32,64}:Finset ℕ)
  let F (i : Fin n) := lift (sheet i.val) (p i.val)
  have adjL : ∀ h k : Bool, ∀ u v : BitVec 6, A (lift h u) (lift k v) ↔ h≠k ∧ R u v := by
    intro h k; cases h <;> cases k <;> decide +kernel
  have low : ∀ h : Bool, ∀ u : BitVec 6, (lift h u).toNat%64=u.toNat := by decide +kernel
  have injL (h k : Bool) (u v : BitVec 6) (e : lift h u=lift k v) : h=k ∧ u=v := by
    have same : u.toNat=v.toNat := (low h u).symm.trans ((congrArg (fun z : BitVec 7=>z.toNat%64) e).trans (low k v))
    have eq := BitVec.eq_of_toNat_eq same
    subst v
    have fixed : ∀ t : BitVec 6, lift false t≠lift true t := by decide +kernel
    cases h <;> cases k <;> simp_all
    exact fixed u e.symm
  have sheet_iff (a b : Nat) : sheet a=sheet b ↔ a%2=b%2 := by
    by_cases ha : a%2=1 <;> by_cases hb : b%2=1 <;> simp [sheet,ha,hb] <;> omega
  have hn2 : n%2=0 := Nat.even_iff.mp ev
  have di (i j : Fin n) (hle : i.val≤j.val) (eq : F i=F j) : i=j := by
    obtain ⟨hs,hp⟩ := injL _ _ _ _ eq
    have parity : (j.val-i.val)%2=0 := by have := (sheet_iff _ _).mp hs; omega
    have ht := inj i.val (j.val-i.val) (by omega) parity (by simpa [Nat.add_sub_of_le hle] using hp)
    exact Fin.ext (by omega)
  have dt (i j : Fin n) (hle : i.val≤j.val) :
      A (F i) (F j) ↔ Nat.dist i.val j.val=1 ∨ Nat.dist i.val j.val=n-1 := by
    have dist : Nat.dist i.val j.val=j.val-i.val := by simp [Nat.dist]; omega
    rw [dist,show A (F i) (F j) ↔ _ from adjL _ _ _ _]
    by_cases h : (j.val-i.val)%2=1
    · have ne : sheet i.val≠sheet j.val := by rw [ne_eq,sheet_iff]; omega
      have z := arc i.val (j.val-i.val) (by omega) h
      rw [and_iff_right ne]; simpa only [Nat.add_sub_of_le hle,R] using z
    · have eq : sheet i.val=sheet j.val := by rw [sheet_iff]; omega
      simp only [eq,ne_eq,not_true_eq_false,false_and,false_iff,not_or]
      omega
  refine ⟨F,?_,?_,fun a=>low _ _⟩
  · intro a b hab
    rcases le_total a.val b.val with h|h
    · exact di _ _ h hab
    · exact (di _ _ h hab.symm).symm
  · intro a b
    rcases le_total a.val b.val with h|h
    · exact dt _ _ h
    · have z := dt b a h
      simpa only [A,BitVec.xor_comm (F b) _,Nat.dist_comm b.val _] using z

end OMA.R_SnakeInBox_coil_small_dimensions_R1_H3_R1_H1_R1_H2_R1.Shell

namespace OMA.R_SnakeInBox_coil_small_dimensions_R1_H3_R1_H1_R1_H2_R1.Shell

/-- Exchange a specified coordinate of the physical seven-cube with the
highest coordinate. Tracking the exact flipped direction is needed when the
number of crossings of the selected facet is prescribed. -/
theorem flip_to_high (c : BitVec 7) (hc : c∈({1,2,4,8,16,32,64}:Finset (BitVec 7))) :
    ∃ F : Equiv.Perm (BitVec 7),
      (∀ a b, (F a ^^^ F b).toNat ∈ ({1,2,4,8,16,32,64}:Finset ℕ) ↔
        (a ^^^ b).toNat∈({1,2,4,8,16,32,64}:Finset ℕ)) ∧
      ∀ a b, F a ^^^ F b = 64 ↔ a ^^^ b=c := by
  let C := ({1,2,4,8,16,32,64}:Finset (BitVec 7))
  let swap (d z : BitVec 7) := if decide (z &&& d=0) = decide (z &&& 64=0)
    then z else z ^^^ d ^^^ 64
  have invol : ∀ d∈C, ∀ z : BitVec 7, swap d (swap d z)=z := by decide +kernel
  have map : ∀ d∈C, ∀ k∈C, ∀ z : BitVec 7, swap d z ^^^ swap d (z ^^^ k)=
      (if k=d then 64 else if k=64 then d else k) := by decide +kernel
  let F : Equiv.Perm (BitVec 7) := ⟨swap c,swap c,invol c hc,invol c hc⟩
  have edges (a b : BitVec 7) (h : a ^^^ b∈C) : F a ^^^ F b =
      (if a ^^^ b=c then 64 else if a ^^^ b=64 then c else a ^^^ b) := by
    simpa [F, ←BitVec.xor_assoc] using map c hc (a ^^^ b) h a
  have preserve (a b : BitVec 7) (h : a ^^^ b∈C) : F a ^^^ F b∈C := by
    rw [edges _ _ h]
    split
    · decide +kernel
    · split <;> assumption
  have iff' (a b : BitVec 7) : F a ^^^ F b∈C ↔ a ^^^ b∈C := by
    refine ⟨fun h => ?_,preserve _ _⟩
    have h' := preserve (F a) (F b) h
    change swap c (swap c a) ^^^ swap c (swap c b) ∈ C at h'
    simpa only [invol c hc] using h'
  have nat_iff : ∀ x : BitVec 7, x.toNat∈({1,2,4,8,16,32,64}:Finset ℕ) ↔ x∈C := by decide +kernel
  refine ⟨F,fun a b => (nat_iff _).trans ((iff' a b).trans (nat_iff _).symm),?_⟩
  intro a b
  constructor
  · intro h
    have old := (iff' a b).mp (by rw [h]; decide +kernel)
    have he := edges a b old
    rw [h] at he
    split at he <;> rename_i e
    · exact e
    · split at he <;> simp_all
  · intro h
    have he := edges a b (by rw [h]; exact hc)
    simpa [h] using he

end OMA.R_SnakeInBox_coil_small_dimensions_R1_H3_R1_H1_R1_H2_R1.Shell

namespace OMA.R_SnakeInBox_coil_small_dimensions_R1_H3_R1_H1_R1_H2_R1.Shell

open Finset

theorem cycle_neighbor_card {V : Type*} [DecidableEq V] (n : ℕ) (hn : 3≤n)
    (F : Fin n → V) (inj : Function.Injective F) (R : V → V → Prop) [∀ a, DecidablePred (R a)]
    (arc : ∀ i j, R (F i) (F j) ↔ Nat.dist i.val j.val=1 ∨ Nat.dist i.val j.val=n-1) :
    ∀ v ∈ Finset.univ.image F, ((Finset.univ.image F).filter (R v)).card=2 := by
  let next (i : Fin n) : Fin n := ⟨if i.val+1=n then 0 else i.val+1, by split <;> omega⟩
  let prev (i : Fin n) : Fin n := ⟨if i.val=0 then n-1 else i.val-1, by split <;> omega⟩
  have adj (i j : Fin n) : R (F i) (F j) ↔ j=next i ∨ j=prev i := by
    rw [arc]
    simp only [Fin.ext_iff, next, prev, Nat.dist]
    split <;> split <;> omega
  have diff (i : Fin n) : F (next i)≠F (prev i) := fun h => by
    have z := congrArg Fin.val (inj h)
    dsimp only [next,prev] at z
    split at z <;> split at z <;> omega
  rintro v hv
  obtain ⟨i,_,rfl⟩ := mem_image.mp hv
  have ex : ((Finset.univ.image F).filter (R (F i))) = {F (next i), F (prev i)} := by
    ext x
    simp only [mem_filter,mem_image,mem_univ,true_and,mem_insert,mem_singleton]
    constructor
    · rintro ⟨⟨j,rfl⟩,h⟩
      rcases (adj i j).mp h with rfl|rfl <;> simp
    · rintro (rfl|rfl)
      · exact ⟨⟨_,rfl⟩,(adj i _).mpr (Or.inl rfl)⟩
      · exact ⟨⟨_,rfl⟩,(adj i _).mpr (Or.inr rfl)⟩
  rw [ex]; simp [diff i]

end OMA.R_SnakeInBox_coil_small_dimensions_R1_H3_R1_H1_R1_H2_R1.Shell

namespace OMA.R_SnakeInBox_coil_small_dimensions_R1_H3_R1_H1_R1_H2_R1.Shell
open Finset
open scoped BigOperators
theorem outside_excess {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (R : V → W → Prop) [∀ a, DecidablePred (R a)] [∀ b,DecidablePred (fun a => R a b)]
    (E : Finset V) (O : Finset W) (d r c : ℕ)
    (reg : ∀ a ∈ E, (univ.filter (R a)).card=d)
    (degE : ∀ a ∈ E, (O.filter (R a)).card=2)
    (degO : ∀ b ∈ O, (E.filter (fun a => R a b)).card=2)
    (cap : ∀ b ∉ O, (E.filter (fun a => R a b)).card≤r) :
    let f (b : W) := (E.filter (fun a => R a b)).card
    d*E.card ≤ 2*E.card + c*(Fintype.card W-E.card) +
      (r-c)*(Oᶜ.filter (fun b => c<f b)).card := by
  intro f
  have counts (T : Finset W) : ∑ a ∈ E, (T.filter (R a)).card = ∑ b ∈ T, f b := by
    simp only [f,Finset.card_filter]
    rw [sum_comm]
  have balance : E.card=O.card := by
    have h := counts O
    rw [sum_congr rfl degE, sum_congr rfl degO] at h
    simpa using h
  have all_count : ∑ b : W, f b = d*E.card := by
    rw [←counts univ,sum_congr rfl reg]
    simp [Nat.mul_comm]
  have hc : ∑ b ∈ O, f b = 2*E.card := by
    rw [sum_congr rfl degO,balance]; simp [Nat.mul_comm]
  have hi : (∑ b ∈ Oᶜ, f b) ≤ c*(Fintype.card W-E.card)+(r-c)*(Oᶜ.filter (fun b => c<f b)).card := by
    calc
      _ ≤ ∑ b ∈ Oᶜ, (c+(r-c)*(if c<f b then 1 else 0)) := by
        refine sum_le_sum (fun b hb => ?_)
        have bound : f b≤r := cap b (mem_compl.mp hb)
        split <;> simp_all; omega
      _ = _ := by
        rw [sum_add_distrib,←mul_sum,Finset.card_filter]
        simp [Finset.card_compl,←balance,Nat.mul_comm]
  have h := sum_add_sum_compl O f
  rw [hc,all_count] at h
  omega

end OMA.R_SnakeInBox_coil_small_dimensions_R1_H3_R1_H1_R1_H2_R1.Shell


namespace OMA.R_SnakeInBox_coil_small_dimensions_R1_H3_R1_H1_R1_H2_R1.Cut

private theorem unary_rules : ∀ x : BitVec 7,
    ((fun (v : BitVec 7) => v.getLsbD 6) x = false → (fun (v : BitVec 7) => v.truncate 6) x = 0 → x = 0) ∧
    ((fun (v : BitVec 7) => v.getLsbD 6) x = false →
      (x.toNat ∈ ({1,2,4,8,16,32,64} : Finset ℕ) ↔
        ((fun (v : BitVec 7) => v.truncate 6) x).toNat ∈ ({1,2,4,8,16,32} : Finset ℕ))) ∧
    ((fun (v : BitVec 7) => v.getLsbD 6) x = true →
      (x.toNat ∈ ({1,2,4,8,16,32,64} : Finset ℕ) ↔ (fun (v : BitVec 7) => v.truncate 6) x = 0)) ∧
    (x.toNat ∈ ({1,2,4,8,16,32,64} : Finset ℕ) → (x.toNat=64 ↔ (fun (v : BitVec 7) => v.getLsbD 6) x=true)) := by
  decide +kernel

theorem bits_rules : ∀ u v : BitVec 7,
    ((fun (v : BitVec 7) => v.getLsbD 6) u = (fun (v : BitVec 7) => v.getLsbD 6) v → (fun (v : BitVec 7) => v.truncate 6) u = (fun (v : BitVec 7) => v.truncate 6) v → u = v) ∧
    ((fun (v : BitVec 7) => v.getLsbD 6) u = (fun (v : BitVec 7) => v.getLsbD 6) v → ((fun (v w : BitVec 7) => (v ^^^ w).toNat ∈ ({1,2,4,8,16,32,64} : Finset ℕ)) u v ↔ (fun (v w : BitVec 6) => (v ^^^ w).toNat ∈ ({1,2,4,8,16,32} : Finset ℕ)) ((fun (v : BitVec 7) => v.truncate 6) u) ((fun (v : BitVec 7) => v.truncate 6) v))) ∧
    ((fun (v : BitVec 7) => v.getLsbD 6) u ≠ (fun (v : BitVec 7) => v.getLsbD 6) v → ((fun (v w : BitVec 7) => (v ^^^ w).toNat ∈ ({1,2,4,8,16,32,64} : Finset ℕ)) u v ↔ (fun (v : BitVec 7) => v.truncate 6) u = (fun (v : BitVec 7) => v.truncate 6) v)) ∧
    ((fun (v w : BitVec 7) => (v ^^^ w).toNat ∈ ({1,2,4,8,16,32,64} : Finset ℕ)) u v → ((u ^^^ v).toNat = 64 ↔ (fun (v : BitVec 7) => v.getLsbD 6) u ≠ (fun (v : BitVec 7) => v.getLsbD 6) v)) := by
  intro u v
  have h0 : (fun (v : BitVec 7) => v.getLsbD 6) (u ^^^ v) = false ↔ (fun (v : BitVec 7) => v.getLsbD 6) u = (fun (v : BitVec 7) => v.getLsbD 6) v := by
    simp only [BitVec.getLsbD_xor]
    cases u.getLsbD 6 <;> cases v.getLsbD 6 <;> decide
  have h1 : (fun (v : BitVec 7) => v.getLsbD 6) (u ^^^ v) = true ↔ (fun (v : BitVec 7) => v.getLsbD 6) u ≠ (fun (v : BitVec 7) => v.getLsbD 6) v := by
    simp only [BitVec.getLsbD_xor]
    cases u.getLsbD 6 <;> cases v.getLsbD 6 <;> decide
  obtain ⟨z,s,o,e⟩ := unary_rules (u ^^^ v)
  simp only [BitVec.truncate_eq_setWidth, BitVec.setWidth_xor,
    h0, h1] at z s o e
  exact ⟨fun h he => BitVec.xor_eq_zero_iff.mp (z h (BitVec.xor_eq_zero_iff.mpr he)),
    s,fun h => (o h).trans BitVec.xor_eq_zero_iff,e⟩

end OMA.R_SnakeInBox_coil_small_dimensions_R1_H3_R1_H1_R1_H2_R1.Cut

namespace OMA.R_SnakeInBox_coil_small_dimensions_R1_H3_R1_H1_R1_H2_R1.Cut

private theorem constant_block (f : ℕ → Bool) (a b : ℕ)
    (step : ∀ j, a ≤ j → j+1 < b → f j = f (j+1))
    (j : ℕ) (haj : a ≤ j) (hjb : j < b) : f j = f a := by
  induction j with
  | zero =>
    have h : a = 0 := by omega
    rw [h]
  | succ j ih =>
    by_cases h : j + 1 = a
    · rw [h]
    · exact (step j (by omega) hjb).symm.trans (ih (by omega) (by omega))

theorem split_ordered {n k : ℕ} (hn : 50 ≤ n) (hk : 0 < k) (hl : k < n)
    (v : ℕ → BitVec 7)
    (inj : ∀ i j, i < j → j < n → v i ≠ v j)
    (adj : ∀ i j, i < j → j < n →
      ((fun (v w : BitVec 7) => (v ^^^ w).toNat ∈ ({1,2,4,8,16,32,64} : Finset ℕ)) (v i) (v j) ↔ j = i+1 ∨ (i=0 ∧ j=n-1)))
    (sheet : ∀ i, i+1 < n → ((fun (v : BitVec 7) => v.getLsbD 6) (v i) ≠ (fun (v : BitVec 7) => v.getLsbD 6) (v (i+1)) ↔ i+1 = k))
    (wrap : (fun (v : BitVec 7) => v.getLsbD 6) (v 0) ≠ (fun (v : BitVec 7) => v.getLsbD 6) (v (n-1))) :
    (fun (n : ℕ) => ∃ m l : ℕ, ∃ p q : ℕ → BitVec 6,
    m + l = n ∧ l ≤ m ∧ 2 ≤ l ∧ p 0 = q 0 ∧ p (m-1) = q (l-1) ∧
    (fun (m : ℕ) (p : ℕ → BitVec 6) => ∀ i j, i < j → j < m →
    p i ≠ p j ∧ ((fun (v w : BitVec 6) => (v ^^^ w).toNat ∈ ({1,2,4,8,16,32} : Finset ℕ)) (p i) (p j) ↔ j = i + 1)) m p ∧ (fun (m : ℕ) (p : ℕ → BitVec 6) => ∀ i j, i < j → j < m →
    p i ≠ p j ∧ ((fun (v w : BitVec 6) => (v ^^^ w).toNat ∈ ({1,2,4,8,16,32} : Finset ℕ)) (p i) (p j) ↔ j = i + 1)) l q ∧
    ∀ i j, 0 < i → i+1 < m → 0 < j → j+1 < l → p i ≠ q j) n := by
  let p (i : ℕ) := (fun (v : BitVec 7) => v.truncate 6) (v i)
  let q (j : ℕ) := (fun (v : BitVec 7) => v.truncate 6) (v (n-1-j))
  have before (i : ℕ) (hi : i < k) : (fun (v : BitVec 7) => v.getLsbD 6) (v i) = (fun (v : BitVec 7) => v.getLsbD 6) (v 0) := by
    apply constant_block (fun j => (fun (v : BitVec 7) => v.getLsbD 6) (v j)) 0 k _ i (by omega) hi
    intro j _ hj
    by_contra h
    have := (sheet j (by omega)).mp h
    omega
  have after (j : ℕ) (hj : k ≤ j) (hjn : j < n) : (fun (v : BitVec 7) => v.getLsbD 6) (v j) = (fun (v : BitVec 7) => v.getLsbD 6) (v k) := by
    apply constant_block (fun j => (fun (v : BitVec 7) => v.getLsbD 6) (v j)) k n _ j hj hjn
    intro t ht htn
    by_contra h
    have := (sheet t htn).mp h
    omega
  have d : (fun (v : BitVec 7) => v.getLsbD 6) (v (k-1)) ≠ (fun (v : BitVec 7) => v.getLsbD 6) (v k) := by
    have h := (sheet (k-1) (by omega)).mpr (by omega)
    rwa [Nat.sub_add_cancel hk] at h
  have start : p 0 = q 0 := by
    apply ((bits_rules _ _).2.2.1 wrap).mp
    apply (adj 0 (n-1) (by omega) (by omega)).mpr
    exact Or.inr ⟨rfl,rfl⟩
  have stop : p (k-1) = q (n-k-1) := by
    have h : n-1-(n-k-1) = k := by omega
    simp only [p,q,h]
    apply ((bits_rules _ _).2.2.1 d).mp
    exact (adj _ _ (by omega) hl).mpr (Or.inl (by omega))
  have P : (fun (m : ℕ) (p : ℕ → BitVec 6) => ∀ i j, i < j → j < m →
    p i ≠ p j ∧ ((fun (v w : BitVec 6) => (v ^^^ w).toNat ∈ ({1,2,4,8,16,32} : Finset ℕ)) (p i) (p j) ↔ j = i + 1)) k p := by
    intro i j hij hj
    have h := (before i (by omega)).trans (before j hj).symm
    constructor
    · exact fun he => inj i j hij (by omega) ((bits_rules _ _).1 h he)
    · exact ((bits_rules _ _).2.1 h).symm.trans
        ((adj i j hij (by omega)).trans (by omega))
  have Q : (fun (m : ℕ) (p : ℕ → BitVec 6) => ∀ i j, i < j → j < m →
    p i ≠ p j ∧ ((fun (v w : BitVec 6) => (v ^^^ w).toNat ∈ ({1,2,4,8,16,32} : Finset ℕ)) (p i) (p j) ↔ j = i + 1)) (n-k) q := by
    intro i j hij hj
    let a := n-1-j
    let b := n-1-i
    have ha : k ≤ a := by dsimp [a]; omega
    have hab : a < b := by dsimp [a,b]; omega
    have hbn : b < n := by dsimp [b]; omega
    have same := (after a ha (by omega)).trans (after b (by omega) hbn).symm
    constructor
    · exact fun he => inj a b hab hbn ((bits_rules _ _).1 same he.symm)
    · have sym : (fun (v w : BitVec 6) => (v ^^^ w).toNat ∈ ({1,2,4,8,16,32} : Finset ℕ)) (q i) (q j) ↔ (fun (v w : BitVec 6) => (v ^^^ w).toNat ∈ ({1,2,4,8,16,32} : Finset ℕ)) (q j) (q i) := by
        simp only [BitVec.xor_comm (q i) (q j)]
      exact sym.trans (((bits_rules _ _).2.1 same).symm.trans
        ((adj a b hab hbn).trans (by dsimp [a,b]; omega)))
  have dis (i j : ℕ) (hi : 0 < i) (hk' : i+1 < k) (hj : 0 < j)
      (hl' : j+1 < n-k) : p i ≠ q j := by
    intro he
    have ha : k ≤ n-1-j := by omega
    have opposite : (fun (v : BitVec 7) => v.getLsbD 6) (v i) ≠ (fun (v : BitVec 7) => v.getLsbD 6) (v (n-1-j)) := by
      rw [before i (by omega), after _ ha (by omega)]
      intro h
      apply wrap
      exact h.trans (after _ (by omega) (by omega)).symm
    have edge := ((bits_rules _ _).2.2.1 opposite).mpr he
    have := (adj i _ (by omega) (by omega)).mp edge
    omega
  have sizes : 2 ≤ k ∧ 2 ≤ n-k := by
    constructor
    · by_contra h
      have he : k-1=0 := by omega
      rw [he] at stop
      exact (Q 0 (n-k-1) (by omega) (by omega)).1 (start.symm.trans stop)
    · by_contra h
      have he : n-k-1=0 := by omega
      rw [he] at stop
      exact (P 0 (k-1) (by omega) (by omega)).1 (start.trans stop.symm)
  by_cases h : n-k ≤ k
  · exact ⟨k,n-k,p,q,by omega,h,sizes.2,start,stop,P,Q,dis⟩
  · exact ⟨n-k,k,q,p,by omega,by omega,sizes.1,start.symm,stop.symm,Q,P,
      fun i j hi hki hj hlj he => dis j i hj hlj hi hki he.symm⟩

end OMA.R_SnakeInBox_coil_small_dimensions_R1_H3_R1_H1_R1_H2_R1.Cut

namespace OMA.R_SnakeInBox_coil_small_dimensions_R1_H3_R1_H1_R1_H2_R1.Cut

private theorem residue (n a i : ℕ) (ha : a+1 < n) (hi : i ≤ n) :
    (a+1+i)%n = if a+1+i<n then a+1+i else a+1+i-n := by
  split
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem from_marks {n : ℕ} (hn : 50 ≤ n) (v : Fin n → BitVec 7)
    (inj : Function.Injective v)
    (adj : ∀ i j : Fin n, (fun (v w : BitVec 7) => (v ^^^ w).toNat ∈ ({1,2,4,8,16,32,64} : Finset ℕ)) (v i) (v j) ↔ Nat.dist i.val j.val = 1 ∨
      Nat.dist i.val j.val = n-1)
    (a b : Fin n) (hab : a < b)
    (marked : ∀ i : Fin n, (fun (v : BitVec 7) => v.getLsbD 6) (v i) ≠ (fun (v : BitVec 7) => v.getLsbD 6) (v ⟨(i.val+1)%n,Nat.mod_lt _ (by omega)⟩) ↔
      i = a ∨ i = b) : (fun (n : ℕ) => ∃ m l : ℕ, ∃ p q : ℕ → BitVec 6,
    m + l = n ∧ l ≤ m ∧ 2 ≤ l ∧ p 0 = q 0 ∧ p (m-1) = q (l-1) ∧
    (fun (m : ℕ) (p : ℕ → BitVec 6) => ∀ i j, i < j → j < m →
    p i ≠ p j ∧ ((fun (v w : BitVec 6) => (v ^^^ w).toNat ∈ ({1,2,4,8,16,32} : Finset ℕ)) (p i) (p j) ↔ j = i + 1)) m p ∧ (fun (m : ℕ) (p : ℕ → BitVec 6) => ∀ i j, i < j → j < m →
    p i ≠ p j ∧ ((fun (v w : BitVec 6) => (v ^^^ w).toNat ∈ ({1,2,4,8,16,32} : Finset ℕ)) (p i) (p j) ↔ j = i + 1)) l q ∧
    ∀ i j, 0 < i → i+1 < m → 0 < j → j+1 < l → p i ≠ q j) n := by
  let r (i : ℕ) : Fin n := ⟨(a.val+1+i)%n,Nat.mod_lt _ (by omega)⟩
  have hA : a.val+1 < n := by have := b.isLt; change a.val < b.val at hab; omega
  have ab : a.val < b.val := hab
  have bn := b.isLt
  have wrap : r n = r 0 := by apply Fin.ext; simp [r]
  have next (i : ℕ) : r (i+1) = ⟨((r i).val+1)%n,Nat.mod_lt _ (by omega)⟩ := by
    apply Fin.ext
    simp only [r, ←Nat.add_assoc, Nat.mod_add_mod]
  have rotation (i j : ℕ) (hij : i<j) (hj : j<n) :
      r i ≠ r j ∧
      ((Nat.dist (r i).val (r j).val=1 ∨ Nat.dist (r i).val (r j).val=n-1) ↔
        j=i+1 ∨ (i=0 ∧ j=n-1)) := by
    simp only [r, ne_eq, Fin.mk.injEq, Nat.dist, residue n a.val i hA (by omega),
      residue n a.val j hA (by omega)]
    split <;> split <;> omega
  have flags (i : ℕ) (hi : i<n) :
      ((fun (v : BitVec 7) => v.getLsbD 6) (v (r i)) ≠ (fun (v : BitVec 7) => v.getLsbD 6) (v (r (i+1))) ↔ i+1=n ∨ i+1=b.val-a.val) := by
    rw [next, marked]
    simp only [r, Fin.ext_iff, residue n a.val i hA (by omega)]
    split <;> omega
  apply split_ordered hn (k:=b.val-a.val) (by omega) (by omega) (fun i => v (r i))
  · intro i j hij hj
    exact fun e => (rotation i j hij hj).1 (inj e)
  · intro i j hij hj
    exact (adj _ _).trans (rotation i j hij hj).2
  · intro i hi
    exact (flags i (by omega)).trans (by omega)
  · have e := (flags (n-1) (by omega)).mpr (Or.inl (by omega))
    rw [Nat.sub_add_cancel (by omega : 1≤n), wrap] at e
    exact Ne.symm e

theorem two_paths {n : ℕ} (hn : 50 ≤ n) (v : Fin n → BitVec 7)
    (inj : Function.Injective v)
    (adj : ∀ i j : Fin n, (fun (v w : BitVec 7) => (v ^^^ w).toNat ∈ ({1,2,4,8,16,32,64} : Finset ℕ)) (v i) (v j) ↔ Nat.dist i.val j.val = 1 ∨
      Nat.dist i.val j.val = n-1)
    (two : ((Finset.univ : Finset (Fin n)).filter (fun i =>
      ((v i ^^^ v ⟨(i.val+1)%n,Nat.mod_lt _ (by omega)⟩).toNat = 64))).card=2) :
    (fun (n : ℕ) => ∃ m l : ℕ, ∃ p q : ℕ → BitVec 6,
    m + l = n ∧ l ≤ m ∧ 2 ≤ l ∧ p 0 = q 0 ∧ p (m-1) = q (l-1) ∧
    (fun (m : ℕ) (p : ℕ → BitVec 6) => ∀ i j, i < j → j < m →
    p i ≠ p j ∧ ((fun (v w : BitVec 6) => (v ^^^ w).toNat ∈ ({1,2,4,8,16,32} : Finset ℕ)) (p i) (p j) ↔ j = i + 1)) m p ∧ (fun (m : ℕ) (p : ℕ → BitVec 6) => ∀ i j, i < j → j < m →
    p i ≠ p j ∧ ((fun (v w : BitVec 6) => (v ^^^ w).toNat ∈ ({1,2,4,8,16,32} : Finset ℕ)) (p i) (p j) ↔ j = i + 1)) l q ∧
    ∀ i j, 0 < i → i+1 < m → 0 < j → j+1 < l → p i ≠ q j) n := by
  obtain ⟨a,b,ne,marks⟩ := Finset.card_eq_two.mp two
  have marked (i : Fin n) : (fun (v : BitVec 7) => v.getLsbD 6) (v i) ≠ (fun (v : BitVec 7) => v.getLsbD 6) (v ⟨(i.val+1)%n,Nat.mod_lt _ (by omega)⟩) ↔
      i=a ∨ i=b := by
    have hi := i.isLt
    have edge : (fun (v w : BitVec 7) => (v ^^^ w).toNat ∈ ({1,2,4,8,16,32,64} : Finset ℕ)) (v i) (v ⟨(i.val+1)%n,Nat.mod_lt _ (by omega)⟩) := by
      apply (adj _ _).mpr
      by_cases h : i.val+1<n
      · simp only [Nat.mod_eq_of_lt h, Nat.dist]; omega
      · have e : i.val+1=n := by omega
        simp only [e, Nat.mod_self, Nat.dist]; omega
    rw [←(bits_rules _ _).2.2.2 edge]
    have u := Finset.ext_iff.mp marks i
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] using u
  rcases lt_or_gt_of_ne ne with hab|hba
  · exact from_marks hn v inj adj a b hab marked
  · exact from_marks hn v inj adj b a hba (fun i => (marked i).trans or_comm)

end OMA.R_SnakeInBox_coil_small_dimensions_R1_H3_R1_H1_R1_H2_R1.Cut

namespace OMA.R_SnakeInBox_coil_small_dimensions_R1_H3_R1_H1_R1_H2_R1.Cut

/-- A permutation carries as many positions from false to true as from true to false. -/
theorem even_state_changes {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → Bool) (e : Equiv.Perm α) :
    Even ((Finset.univ : Finset α).filter (fun x => f x ≠ f (e x))).card := by
  let S := (Finset.univ : Finset α).filter (fun x => f x = true)
  let T := (Finset.univ : Finset α).filter (fun x => f (e x) = true)
  have map : T.map e.toEmbedding = S := by
    ext x
    simp [T,S]
  have size : T.card=S.card := by rw [←map,Finset.card_map]
  have changed : (Finset.univ.filter (fun x => f x ≠ f (e x))) = (S\T) ∪ (T\S) := by
    ext x
    simp only [S,T,Finset.mem_union,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_univ,true_and]
    cases f x <;> cases f (e x) <;> decide
  have dis : Disjoint (S\T) (T\S) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (Finset.mem_sdiff.mp hx).2 ((Finset.mem_sdiff.mp hy).1)
  have a := Finset.card_sdiff_add_card_inter S T
  have b := Finset.card_sdiff_add_card_inter T S
  rw [Finset.inter_comm T S] at b
  rw [changed,Finset.card_union_of_disjoint dis]
  exact ⟨(S\T).card,by omega⟩

theorem even_flips {n : ℕ} (hn : 3 ≤ n) (v : Fin n → BitVec 7)
    (adj : ∀ i j : Fin n, (fun (x y : BitVec 7) => (x ^^^ y).toNat ∈ ({1,2,4,8,16,32,64} : Finset ℕ)) (v i) (v j) ↔ Nat.dist i.val j.val=1 ∨
      Nat.dist i.val j.val=n-1) (c : BitVec 7)
    (hc : c∈({1,2,4,8,16,32,64}:Finset (BitVec 7))) :
    Even ((Finset.univ : Finset (Fin n)).filter (fun i =>
      v i ^^^ v ⟨(i.val+1)%n, Nat.mod_lt _ (by omega)⟩ = c)).card := by
  obtain ⟨F,hF,flip⟩ := OMA.R_SnakeInBox_coil_small_dimensions_R1_H3_R1_H1_R1_H2_R1.Shell.flip_to_high c hc
  let succ (i : Fin n) : Fin n := ⟨(i.val+1)%n, Nat.mod_lt _ (by omega)⟩
  have rot (i : Fin n) : finRotate n i=succ i := by
    have : NeZero n := ⟨by omega⟩
    apply Fin.ext
    simp [finRotate_apply, Fin.add_def, succ, Nat.mod_eq_of_lt (by omega : 1<n)]
  have edge (i : Fin n) : (fun (x y : BitVec 7) => (x ^^^ y).toNat ∈ ({1,2,4,8,16,32,64} : Finset ℕ)) (F (v i)) (F (v (succ i))) := by
    apply (hF _ _).mpr
    apply (adj _ _).mpr
    have hi := i.isLt
    by_cases h : i.val+1<n
    · simp only [succ,Nat.mod_eq_of_lt h,Nat.dist]; omega
    · have e : i.val+1=n := by omega
      simp only [succ,e,Nat.mod_self,Nat.dist]; omega
  have cnt : (Finset.univ.filter (fun i => (v i ^^^ v (succ i))=c)) =
      Finset.univ.filter (fun i => (fun (x : BitVec 7) => x.getLsbD 6) (F (v i)) ≠ (fun (x : BitVec 7) => x.getLsbD 6) (F (v (finRotate n i)))) := by
    apply Finset.filter_congr
    intro i _
    rw [rot, ←(bits_rules _ _).2.2.2 (edge i)]
    exact (flip _ _).symm.trans BitVec.toNat_eq
  change Even ((Finset.univ : Finset (Fin n)).filter (fun i => v i ^^^ v (succ i)=c)).card
  rw [cnt]
  exact even_state_changes (fun i => (fun (x : BitVec 7) => x.getLsbD 6) (F (v i))) (finRotate n)

end OMA.R_SnakeInBox_coil_small_dimensions_R1_H3_R1_H1_R1_H2_R1.Cut

namespace OMA.R_SnakeInBox_coil_small_dimensions_R1_H3_R1_H1_R1_H2_R1.Shell
open Finset
open OMA.R_SnakeInBox_coil_small_dimensions_R1_H3_R1_H1_R1_H2_R1.Cut

/-- A Q6 induced cycle (or a disjoint union of cycles) never has the fifty
vertices required by a putative Q7 counterexample. Count the four unused
neighbors of each selected vertex against the six slots at an omitted one. -/
theorem six_cycle_bound {n : ℕ} (hn : 3≤n) (F : Fin n → BitVec 6)
    (inj : Function.Injective F) (adj : ∀ i j, (fun (v w : BitVec 6) => (v ^^^ w).toNat ∈ ({1,2,4,8,16,32} : Finset ℕ)) (F i) (F j) ↔
      Nat.dist i.val j.val=1 ∨ Nat.dist i.val j.val=n-1) : n≤38 := by
  let _ : Fintype (BitVec 6) := Fintype.ofEquiv (Fin 64) (BitVec.equivFin (m:=6)).toEquiv.symm
  let S := univ.image F
  have card : S.card=n := by simp [S, Finset.card_image_of_injective _ inj]
  have cardU : Fintype.card (BitVec 6)=64 := by decide
  have reg : ∀ a : BitVec 6, (univ.filter ((fun (v w : BitVec 6) => (v ^^^ w).toNat ∈ ({1,2,4,8,16,32} : Finset ℕ)) a)).card=6 := by decide +kernel
  have reg' : ∀ b : BitVec 6, (univ.filter (fun a => (fun (v w : BitVec 6) => (v ^^^ w).toNat ∈ ({1,2,4,8,16,32} : Finset ℕ)) a b)).card=6 := by decide +kernel
  have deg := cycle_neighbor_card n hn F inj (fun (v w : BitVec 6) => (v ^^^ w).toNat ∈ ({1,2,4,8,16,32} : Finset ℕ)) adj
  have deg' (b) (hb : b∈S) : (S.filter (fun a => (fun (v w : BitVec 6) => (v ^^^ w).toNat ∈ ({1,2,4,8,16,32} : Finset ℕ)) a b)).card=2 := by
    simpa only [BitVec.xor_comm b _] using deg b hb
  have cap (b : BitVec 6) (_ : b∉S) : (S.filter (fun a => (fun (v w : BitVec 6) => (v ^^^ w).toNat ∈ ({1,2,4,8,16,32} : Finset ℕ)) a b)).card≤6 := by
    exact le_trans (card_le_card (filter_subset_filter _ (subset_univ _))) (reg' b).le
  have bound := outside_excess (fun (v w : BitVec 6) => (v ^^^ w).toNat ∈ ({1,2,4,8,16,32} : Finset ℕ)) S S 6 6 6 (fun a _ => reg a) deg deg' cap
  simp only [card, cardU, Nat.sub_self,Nat.zero_mul,Nat.add_zero] at bound
  omega

theorem high_used {n : ℕ} (hn : 50≤n) (F : Fin n → BitVec 7)
    (inj : Function.Injective F) (adj : ∀ i j, (fun (v w : BitVec 7) => (v ^^^ w).toNat ∈ ({1,2,4,8,16,32,64} : Finset ℕ)) (F i) (F j) ↔
      Nat.dist i.val j.val=1 ∨ Nat.dist i.val j.val=n-1) :
    ∃ i : Fin n, (F i ^^^ F ⟨(i.val+1)%n,Nat.mod_lt _ (by omega)⟩).toNat=64 := by
  by_contra! h
  have step (j : ℕ) (hj : j+1<n) : (fun (v : BitVec 7) => v.getLsbD 6) (F ⟨j,by omega⟩) = (fun (v : BitVec 7) => v.getLsbD 6) (F ⟨j+1,hj⟩) := by
    have edge : (fun (v w : BitVec 7) => (v ^^^ w).toNat ∈ ({1,2,4,8,16,32,64} : Finset ℕ)) (F ⟨j,by omega⟩) (F ⟨j+1,hj⟩) := (adj _ _).mpr (Or.inl (by simp [Nat.dist]))
    by_contra e
    have z := (bits_rules _ _).2.2.2 edge |>.mpr e
    have g := h ⟨j,by omega⟩
    apply g
    simpa only [Nat.mod_eq_of_lt hj] using z
  have constant (j : ℕ) (hj : j<n) : (fun (v : BitVec 7) => v.getLsbD 6) (F ⟨j,hj⟩)=(fun (v : BitVec 7) => v.getLsbD 6) (F ⟨0,by omega⟩) := by
    induction j with
    | zero => rfl
    | succ k ih => exact (step k hj).symm.trans (ih (by omega))
  have eqflag (i j : Fin n) : (fun (v : BitVec 7) => v.getLsbD 6) (F i)=(fun (v : BitVec 7) => v.getLsbD 6) (F j) := (constant i.val i.isLt).trans (constant j.val j.isLt).symm
  have inj' : Function.Injective (fun i => (fun (v : BitVec 7) => v.truncate 6) (F i)) :=
    fun i j hij => inj ((bits_rules _ _).1 (eqflag i j) hij)
  have bad := six_cycle_bound (by omega : 3≤n) _ inj' (fun i j =>
    (((bits_rules _ _).2.1 (eqflag i j)).symm.trans (adj i j)))
  omega

theorem every_axis_used {n : ℕ} (hn : 50≤n) (F : Fin n → BitVec 7)
    (inj : Function.Injective F) (adj : ∀ i j, (fun (v w : BitVec 7) => (v ^^^ w).toNat ∈ ({1,2,4,8,16,32,64} : Finset ℕ)) (F i) (F j) ↔
      Nat.dist i.val j.val=1 ∨ Nat.dist i.val j.val=n-1)
    (c : BitVec 7) (hc : c∈({1,2,4,8,16,32,64}:Finset (BitVec 7))) :
    ∃ i : Fin n, F i ^^^ F ⟨(i.val+1)%n,Nat.mod_lt _ (by omega)⟩=c := by
  obtain ⟨g,arc,flip⟩ := flip_to_high c hc
  obtain ⟨i,hi⟩ := high_used hn (g ∘ F) (g.injective.comp inj) (fun i j => (arc _ _).trans (adj i j))
  exact ⟨i,(flip _ _).mp (BitVec.eq_of_toNat_eq hi)⟩

end OMA.R_SnakeInBox_coil_small_dimensions_R1_H3_R1_H1_R1_H2_R1.Shell

namespace OMA.R_SnakeInBox_coil_small_dimensions_R1_H3_R1_H1_R1_H2_R1.Shell
open Finset
open OMA.R_SnakeInBox_coil_small_dimensions_R1_H3_R1_H1_R1_H2_R1.Cut

/-- Count the transitions in each of the seven coordinate directions. This
uses the original cyclic order and includes its closing edge. -/
theorem transition_sum {n : ℕ} (hn : 3≤n) (F : Fin n → BitVec 7)
    (adj : ∀ i j, (fun (v w : BitVec 7) => (v ^^^ w).toNat ∈ ({1,2,4,8,16,32,64} : Finset ℕ)) (F i) (F j) ↔ Nat.dist i.val j.val=1 ∨ Nat.dist i.val j.val=n-1) :
    ∑ c ∈ ({1,2,4,8,16,32,64} : Finset (BitVec 7)),
      (univ.filter (fun i : Fin n=> F i ^^^ F ⟨(i.val+1)%n,Nat.mod_lt _ (by omega)⟩=c)).card=n := by
  let C := ({1,2,4,8,16,32,64}:Finset (BitVec 7))
  let d (i : Fin n) := F i ^^^ F ⟨(i.val+1)%n,Nat.mod_lt _ (by omega)⟩
  have mem (i : Fin n) : d i∈C := by
    have w : (fun (v w : BitVec 7) => (v ^^^ w).toNat ∈ ({1,2,4,8,16,32,64} : Finset ℕ)) (F i) (F ⟨(i.val+1)%n,Nat.mod_lt _ (by omega)⟩) := by
      apply (adj _ _).mpr
      by_cases h : i.val+1<n
      · simp only [Nat.mod_eq_of_lt h,Nat.dist]; omega
      · have e : i.val+1=n := by omega
        simp only [e,Nat.mod_self,Nat.dist]; omega
    exact (show ∀ x : BitVec 7, x.toNat∈({1,2,4,8,16,32,64}:Finset ℕ)→x∈C from by decide +kernel) _ w
  change (∑ c ∈ C, (univ.filter (fun i=>d i=c)).card)=n
  simp only [Finset.card_filter]
  rw [sum_comm]
  simp [mem]

/-- Transferring the two-cut obstruction back to any original coordinate
shows that every coordinate in a hypothetical Q7 cycle of length ≥ 50 would
have at least four transitions. At least one of the seven has at least eight. -/
theorem transition_counts {n : ℕ} (hn : 50≤n) (F : Fin n → BitVec 7)
    (inj : Function.Injective F)
    (adj : ∀ i j, (fun (v w : BitVec 7) => (v ^^^ w).toNat ∈ ({1,2,4,8,16,32,64} : Finset ℕ)) (F i) (F j) ↔ Nat.dist i.val j.val=1 ∨ Nat.dist i.val j.val=n-1)
    (bad : ¬ (fun (n : ℕ) => ∃ m l : ℕ, ∃ p q : ℕ → BitVec 6,
    m + l = n ∧ l ≤ m ∧ 2 ≤ l ∧ p 0 = q 0 ∧ p (m-1) = q (l-1) ∧
    (fun (m : ℕ) (p : ℕ → BitVec 6) => ∀ i j, i < j → j < m →
    p i ≠ p j ∧ ((fun (v w : BitVec 6) => (v ^^^ w).toNat ∈ ({1,2,4,8,16,32} : Finset ℕ)) (p i) (p j) ↔ j = i + 1)) m p ∧ (fun (m : ℕ) (p : ℕ → BitVec 6) => ∀ i j, i < j → j < m →
    p i ≠ p j ∧ ((fun (v w : BitVec 6) => (v ^^^ w).toNat ∈ ({1,2,4,8,16,32} : Finset ℕ)) (p i) (p j) ↔ j = i + 1)) l q ∧
    ∀ i j, 0 < i → i+1 < m → 0 < j → j+1 < l → p i ≠ q j) n) :
    let C := ({1,2,4,8,16,32,64} : Finset (BitVec 7))
    let edges (c : BitVec 7) := (univ.filter (fun i : Fin n =>
      F i ^^^ F ⟨(i.val+1)%n,Nat.mod_lt _ (by omega)⟩=c)).card
    (∀ c∈C, Even (edges c) ∧ 4≤edges c) ∧ (∃ c∈C, 8≤edges c) := by
  intro C edges
  have he (c) (hc : c∈C) : Even (edges c) := even_flips (by omega) F adj c hc
  have lower (c) (hc : c∈C) : 4≤edges c := by
    obtain ⟨i,hi⟩ := every_axis_used hn F inj adj c hc
    have nz : 0<edges c := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    have even := he c hc
    by_contra! small
    have two : edges c=2 := by rcases even with ⟨k,hk⟩; omega
    obtain ⟨g,arc,flip⟩ := flip_to_high c hc
    apply bad (two_paths hn (g ∘ F) (g.injective.comp inj) (fun i j => (arc _ _).trans (adj i j)) ?_)
    convert two using 2
    apply filter_congr
    intro i _
    change (g (F i) ^^^ g (F _)).toNat=64 ↔ F i ^^^ F _=c
    exact (BitVec.toNat_injective.eq_iff (a:=g (F i) ^^^ g (F _)) (b:=64)).trans (flip _ _)
  refine ⟨fun c hc => ⟨he c hc,lower c hc⟩,?_⟩
  by_contra! no
  have sum : ∑c∈C, edges c=n := transition_sum (by omega) F adj
  have sumle : (∑c∈C, edges c) ≤ (∑_c∈C, 6) := by
    apply sum_le_sum
    intro c hc
    have := no c hc
    obtain ⟨j,h⟩ := he c hc
    omega
  have count : C.card=7 := by decide
  simp only [sum_const, nsmul_eq_mul,count] at sumle
  omega

end OMA.R_SnakeInBox_coil_small_dimensions_R1_H3_R1_H1_R1_H2_R1.Shell

namespace OMA.R_SnakeInBox_coil_small_dimensions_R1_H3_R1_H1_R1_H2_R1

theorem main : H1 → H2 → OMA.R_SnakeInBox_coil_small_dimensions_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2 n hn ev p _per inj arc p0 p1 p2 p3 p4 p5
  obtain ⟨F,fi,fa,labels⟩ := OMA.R_SnakeInBox_coil_small_dimensions_R1_H3_R1_H1_R1_H2_R1.Shell.physical_lift n hn ev p inj arc
  have bad : ¬ (fun (n : ℕ) => ∃ m l : ℕ, ∃ p q : ℕ → BitVec 6,
    m + l = n ∧ l ≤ m ∧ 2 ≤ l ∧ p 0 = q 0 ∧ p (m-1) = q (l-1) ∧
    (fun (m : ℕ) (p : ℕ → BitVec 6) => ∀ i j, i < j → j < m →
    p i ≠ p j ∧ ((fun (v w : BitVec 6) => (v ^^^ w).toNat ∈ ({1,2,4,8,16,32} : Finset ℕ)) (p i) (p j) ↔ j = i + 1)) m p ∧ (fun (m : ℕ) (p : ℕ → BitVec 6) => ∀ i j, i < j → j < m →
    p i ≠ p j ∧ ((fun (v w : BitVec 6) => (v ^^^ w).toNat ∈ ({1,2,4,8,16,32} : Finset ℕ)) (p i) (p j) ↔ j = i + 1)) l q ∧
    ∀ i j, 0 < i → i+1 < m → 0 < j → j+1 < l → p i ≠ q j) n := by
    rintro ⟨m,l,a,b,sz,ord,small,start,stop,pa,pb,dis⟩
    have := h1 m l small ord a b start stop pa pb dis
    omega
  obtain ⟨minimum,maximum⟩ := OMA.R_SnakeInBox_coil_small_dimensions_R1_H3_R1_H1_R1_H2_R1.Shell.transition_counts hn F fi fa bad
  apply h2 n hn ev F fi fa _ minimum maximum
  intro i hi
  rw [labels]
  have cases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 := by omega
  rcases cases with h|h|h|h|h|h <;> simp [h,p0,p1,p2,p3,p4,p5]

end OMA.R_SnakeInBox_coil_small_dimensions_R1_H3_R1_H1_R1_H2_R1
