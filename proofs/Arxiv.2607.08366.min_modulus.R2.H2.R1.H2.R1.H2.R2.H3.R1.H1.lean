import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H3_R1
import Mathlib

/-!
# Nine distinct first coordinates in the order-420 case

Assume nine residues generate the additive group, have pairwise nonunit
differences, and occupy distinct residue classes modulo 30. If they have no
anchored subset-sum collision, that property and the nine distinct classes
persist under affine changes of coordinates. Taking a least ordered projection
allows a checked prefix search. It stops as soon as a digit repeats. Two
capacities, fourteen on the whole row and two on nontrivial unit-edge
components, leave exactly 1,984 projected rows. Fixed collisions and finite field calculations eliminate 1,939 rows.
In each of the other 45 rows, eight points have the same parity. Translating
and halving those points transfers their subset sums to the group of order
210. A finite search excludes every realization of those 45 rows.

This continues the branch of Fonollosa's minimum-modulus conjecture descending
from @oglesbyn's reduction to nine generating residues.
-/

section
namespace FiniteModuli
theorem affine_outside {N p : ℕ} [NeZero N] (hp : p.Prime) (hd : p∣N)
    (A : Finset (ZMod N)) (zA : 0∈A) (gen : AddSubgroup.closure (A : Set (ZMod N))=⊤)
    (u : (ZMod N)ˣ) (t : ZMod N) :
    ∃ b ∈ (A.image fun a => (u : ZMod N)*a+t), ¬p∣b.val := by
  let f := ZMod.castHom hd (ZMod p)
  have : Fact p.Prime := ⟨hp⟩
  by_contra! bad
  have all0 (x : ZMod N) (hx : x∈A) : f ((u:ZMod N)*x+t)=0 := by
    let w := (u:ZMod N)*x+t
    have dvd := bad w (Finset.mem_image_of_mem _ hx)
    have he : f w=(w.val : ZMod p) := by
      rw [←map_natCast f]; exact congrArg f (ZMod.natCast_zmod_val w).symm
    exact he.trans ((ZMod.natCast_eq_zero_iff _ _).mpr dvd)
  have ft : f t=0 := by simpa using all0 0 zA
  have hker : AddSubgroup.closure (A : Set (ZMod N)) ≤ f.toAddMonoidHom.ker := by
    apply (AddSubgroup.closure_le _).mpr
    intro x hx
    change f x=0
    have e := all0 x hx
    rw [map_add,map_mul,ft,add_zero] at e
    exact (u.isUnit.map f).mul_right_inj.mp (e.trans (mul_zero _).symm)
  have add1 : (1:ZMod N)∈AddSubgroup.closure (A : Set (ZMod N)) := gen ▸ trivial
  have f1 : f 1=0 := hker add1
  simp at f1


end FiniteModuli
end

section
open Finset Arxiv.«2607.08366»
namespace FiniteModuli.CubeCRT

/-- All anchored binary subset sums are distinct. -/
def Cubes {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) : Prop :=
  ∀ z∈A, Set.InjOn (fun T : Finset G => ∑ x∈T,(x-z)) ((A.erase z).powerset : Set (Finset G))

def left {M Q : ℕ} (h : M.Coprime Q) : ZMod (M*Q) →+* ZMod M :=
  (RingHom.fst _ _).comp (ZMod.chineseRemainder h).toRingHom

def right {M Q : ℕ} (h : M.Coprime Q) : ZMod (M*Q) →+* ZMod Q :=
  (RingHom.snd _ _).comp (ZMod.chineseRemainder h).toRingHom

theorem left_val {M Q : ℕ} [NeZero M] [NeZero Q] (h : M.Coprime Q) (x : ZMod (M*Q)) :
    (left h x).val=x.val%M := by
  rw [←ZMod.natCast_zmod_val x,map_natCast,ZMod.val_natCast,ZMod.natCast_zmod_val]

theorem right_val {M Q : ℕ} [NeZero M] [NeZero Q] (h : M.Coprime Q) (x : ZMod (M*Q)) :
    (right h x).val=x.val%Q := by
  rw [←ZMod.natCast_zmod_val x,map_natCast,ZMod.val_natCast,ZMod.natCast_zmod_val]

theorem ext {M Q : ℕ} {h : M.Coprime Q} {x y : ZMod (M*Q)} (l : left h x=left h y)
    (r : right h x=right h y) : x=y := (ZMod.chineseRemainder h).injective (Prod.ext l r)

/-- A coprime edge in the first coordinate forces the same prime coordinate. -/
theorem edge_equal_right {M Q : ℕ} [Fact Q.Prime] {h : M.Coprime Q} {x y : ZMod (M*Q)}
    (non : ¬ IsUnit (x-y)) (e : IsUnit (left h x-left h y)) : right h x=right h y := by
  by_contra diff
  apply non
  let f := ZMod.chineseRemainder h
  have hr : IsUnit (right h x-right h y) := isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr diff)
  have both : IsUnit (f (x-y)) := Prod.isUnit_iff.mpr ⟨by change IsUnit (left h (x-y)); rwa [map_sub],
    by change IsUnit (right h (x-y)); rwa [map_sub]⟩
  simpa [f] using both.map f.symm.toRingHom

end FiniteModuli.CubeCRT
end

section
open Finset
namespace FiniteModuli.CubeCRT

private theorem mul_left_unit {N : ℕ} (u : (ZMod N)ˣ) : Function.Injective (fun x : ZMod N => (u:ZMod N)*x) :=
  (Units.mulLeft u).injective

/-- Reanchoring and scaling preserve all binary cubes, independently of multiset validity. -/
theorem cube_affine {N : ℕ} (A : Finset (ZMod N)) (u : (ZMod N)ˣ) (a : ZMod N) (cube : Cubes A) :
    Cubes (A.image (fun x => (u:ZMod N)*(x-a))) := by
  classical
  let f := fun x : ZMod N => (u:ZMod N)*(x-a)
  let r := fun x : ZMod N => (↑u⁻¹ :ZMod N)*x+a
  have rf (x : ZMod N) : r (f x)=x := by simp [r,f,←mul_assoc]
  have fr (x : ZMod N) : f (r x)=x := by simp [r,f,←mul_assoc]
  have inj : Function.Injective r := Function.LeftInverse.injective fr
  intro z hz S hS T hT eq
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
  have incl (U : Finset (ZMod N)) (hU : U⊆(A.image f).erase (f b)) : U.image r⊆A.erase b := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    obtain ⟨ne,ih⟩ := mem_erase.mp (hU ht)
    obtain ⟨k,hk,rfl⟩ := mem_image.mp ih
    rw [rf]
    exact mem_erase.mpr ⟨fun e => ne (congrArg f e),hk⟩
  have sum (U : Finset (ZMod N)) : (∑x∈U.image r,(x-b))=(↑u⁻¹:ZMod N)*(∑x∈U,(x-f b)) := by
    rw [sum_image (fun _ _ _ _ he => inj he),mul_sum]
    apply sum_congr rfl
    intro t _
    calc r t-b = r t-r (f b) := by rw [rf]
         _ = (↑u⁻¹:ZMod N)*(t-f b) := by dsimp [r];ring
  apply Finset.image_injective inj
  apply cube b hb (mem_powerset.mpr (incl S (mem_powerset.mp hS)))
    (mem_powerset.mpr (incl T (mem_powerset.mp hT)))
  change (∑x∈S.image r,(x-b))=∑x∈T.image r,(x-b)
  rw [sum,sum]
  exact congrArg ((↑u⁻¹:ZMod N)*·) eq

theorem nonunit_affine {N : ℕ} (A : Finset (ZMod N)) (u : (ZMod N)ˣ) (a : ZMod N)
    (non : ∀ x∈A,∀ y∈A,x≠y → ¬IsUnit (x-y)) :
    let B := A.image (fun x => (u:ZMod N)*(x-a))
    ∀ x∈B,∀ y∈B,x≠y → ¬IsUnit (x-y) := by
  dsimp only
  intro x hx y hy ne unit
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hy
  apply non b hb c hc (fun e => ne (congrArg (fun t : ZMod N => (u:ZMod N)*(t-a)) e))
  have eq : (u:ZMod N)*(b-a)-u*(c-a)=u*(b-c) := by ring
  rw [eq] at unit
  exact isUnit_of_mul_isUnit_right unit

theorem closure_affine {N : ℕ} (A : Finset (ZMod N)) (u : (ZMod N)ˣ) (a : ZMod N)
    (zero : 0∈A) (gen : AddSubgroup.closure (A:Set (ZMod N))=⊤) :
    AddSubgroup.closure (A.image (fun x => (u:ZMod N)*(x-a)):Set (ZMod N))=⊤ := by
  let B := A.image (fun x => (u:ZMod N)*(x-a))
  let S := AddSubgroup.closure (B : Set (ZMod N))
  let m := AddMonoidHom.mulLeft (u:ZMod N)
  have elem (x : ZMod N) (hx : x∈A) : (u:ZMod N)*(x-a)∈S := AddSubgroup.subset_closure (mem_image_of_mem _ hx)
  have at0 := elem 0 zero
  have ua : (u:ZMod N)*a∈S := by simpa using S.neg_mem at0
  have sub : AddSubgroup.closure (A:Set (ZMod N))≤S.comap m := by
    apply (AddSubgroup.closure_le _).mpr
    intro x hx
    change (u:ZMod N)*x∈S
    have val := S.add_mem (elem x hx) ua
    simpa only [mul_sub,sub_add_cancel] using val
  rw [gen] at sub
  apply top_unique
  intro x _
  have member := sub (show ((↑u⁻¹:ZMod N)*x)∈(⊤:AddSubgroup (ZMod N)) from trivial)
  change (u:ZMod N)*((↑u⁻¹:ZMod N)*x)∈S at member
  simpa only [←mul_assoc,Units.mul_inv,one_mul] using member

end FiniteModuli.CubeCRT
end

section
namespace FiniteModuli.CubeCRT

/-- A bounded walk through coprime first-coordinate differences. -/
def paths {n : ℕ} (M : ℕ) (b : Fin n → ℕ) : ℕ → Fin n → Fin n → Bool
  | 0, i, j => i==j
  | k+1, i, j => i==j || (List.finRange n).any (fun v => decide (i≠v ∧
      (Nat.dist (b v) (b i)).Coprime M) && paths M b k v j)

end FiniteModuli.CubeCRT
end

section
open Finset
namespace FiniteModuli.CubeCRT

/-- Relabeling by distinct physical points preserves all anchored subset-sum inequalities. -/
theorem indexed_cube {G I : Type*} [AddCommGroup G] [DecidableEq G] [DecidableEq I]
    {A : Finset G} (cube : Cubes A) (P : I → G) (inj : Function.Injective P)
    (inside : ∀ i, P i ∈ A) (e : I) {S T : Finset I}
    (hs : e ∉ S) (ht : e ∉ T)
    (eq : ∑ i ∈ S, (P i - P e) = ∑ i ∈ T, (P i - P e)) : S = T := by
  classical
  have sub (U : Finset I) (avoid : e ∉ U) : U.image P ⊆ A.erase (P e) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact mem_erase.mpr ⟨fun h => avoid (inj h ▸ hi), inside i⟩
  apply Finset.image_injective inj
  apply cube (P e) (inside e) (mem_powerset.mpr (sub S hs)) (mem_powerset.mpr (sub T ht))
  simpa only [sum_image (fun _ _ _ _ h => inj h)] using eq

end FiniteModuli.CubeCRT
end


section
open FiniteModuli.CubeCRT
namespace FiniteModuli.Coarse420

/-- The extra factor of two in 60 preserves the unit test modulo 30. -/
private theorem lift_unit :
    ∀ x y : ZMod 60, (Nat.dist (y.val%30) (x.val%30)).Coprime 30 → IsUnit (x-y) := by
  decide +kernel

theorem edge {x y : ZMod 420} (non : ¬IsUnit (x-y))
    (unit : (Nat.dist (y.val%30) (x.val%30)).Coprime 30) :
    right (M:=60) (Q:=7) (by decide) x=right (M:=60) (Q:=7) (by decide) y := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  apply edge_equal_right non
  apply lift_unit
  rw [left_val,left_val,Nat.mod_mod_of_dvd _ (by decide : 30∣60),Nat.mod_mod_of_dvd _ (by decide : 30∣60)]
  exact unit

end FiniteModuli.Coarse420
end

section
namespace FiniteModuli.Hist420

/-- Thirty base-1024 lanes, with lane zero least significant. -/
def pack (f : Nat → Nat) (b : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => f b + 1024 * pack f (b+1) n

def laneOnes := pack (fun _ => 1) 0 30

def rotate (R z : Nat) : Nat :=
  ((R % 2^(10*(30-z%30))) <<< (10*(z%30))) + (R >>> (10*(30-z%30)))

def histogram : List Nat → Nat
  | [] => 1
  | z::L => let R := histogram L; R + rotate R z

def overflowMask (strong : Bool) (R : Nat) : Nat := (R + (if strong then 509 else 497)*laneOnes) &&& (512*laneOnes)

def bin (L : List Nat) (r : Nat) : Nat :=
  (L.sublists.map (fun s => s.sum%30)).count r

private theorem pack_add (f g : Nat → Nat) (n b : Nat) :
    pack f b n + pack g b n = pack (fun i => f i+g i) b n := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    simp only [pack]
    rw [← ih]
    omega

private theorem pack_scale (f : Nat → Nat) (c n b : Nat) :
    c*pack f b n = pack (fun i => c*f i) b n := by
  induction n generalizing b with
  | zero => simp [pack]
  | succ n ih =>
    simp only [pack, Nat.mul_add]
    rw [← ih]
    ring

private theorem pack_split (f : Nat → Nat) (a k b : Nat) :
    pack f b (a+k) = pack f b a + 1024^a * pack f (b+a) k := by
  induction a generalizing b with
  | zero => simp [pack]
  | succ a ih =>
    rw [Nat.succ_add,pack,ih]
    simp only [pack,pow_succ,show b+1+a=b+(a+1) by omega]
    ring

private theorem pack_bound (f : Nat → Nat) (bound : ∀ i, f i<1024) (n b : Nat) :
    pack f b n < 1024^n := by
  induction n generalizing b with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,pow_succ]
    have h := ih (b+1)
    have h' := bound b
    omega

private theorem pack_congr (f g : Nat → Nat) (n b c : Nat)
    (h : ∀ j<n, f (b+j)=g (c+j)) : pack f b n=pack g c n := by
  induction n generalizing b c with
  | zero => rfl
  | succ n ih =>
    simp only [pack]
    rw [show f b=g c by simpa using h 0 (by omega)]
    congr 1
    rw [ih (b+1) (c+1) (fun j hj => by
      simpa only [Nat.add_assoc,Nat.add_comm 1 j] using h (j+1) (by omega))]

private theorem left_index {d j : Nat} (hd : d<30) (hj : j<d) :
    ((0+j+30-d)%30)=30-d+j := by
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

private theorem right_index {d j : Nat} (hd : d<30) (hj : j<30-d) :
    ((d+j+30-d)%30)=0+j := by
  rw [show d+j+30-d=30+j by omega,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega),Nat.zero_add]

private theorem rotate_pack (f : Nat → Nat) (z : Nat) (bound : ∀ i, f i<1024) :
    rotate (pack f 0 30) z = pack (fun i => f ((i+30-z%30)%30)) 0 30 := by
  let d := z%30
  have hd : d<30 := Nat.mod_lt _ (by decide)
  let k := 30-d
  have hkd : k+d=30 := by dsimp [k]; omega
  have hp (a : Nat) : 2^(10*a)=1024^a := by rw [pow_mul]; norm_num
  have lo := pack_bound f bound k 0
  have split := pack_split f k d 0
  rw [hkd,Nat.zero_add] at split
  unfold rotate
  change ((pack f 0 30 % 2^(10*k)) <<< (10*d)) + (pack f 0 30 >>> (10*k)) = _
  rw [split,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,hp,hp]
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lo,
    Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0<1024)),Nat.div_eq_of_lt lo,zero_add]
  let g := fun i => f ((i+30-d)%30)
  have split' := pack_split g d k 0
  rw [show d+k=30 by omega,Nat.zero_add] at split'
  change _ = pack g 0 30
  rw [split']
  have first : pack g 0 d = pack f k d := by
    apply pack_congr
    intro j hj
    exact congrArg f (left_index hd hj)
  have second : pack g d k = pack f 0 k := by
    apply pack_congr
    intro j hj
    exact congrArg f (right_index hd hj)
  rw [first,second]
  ac_rfl

private theorem bin_cons (z : Nat) (L : List Nat) (r : Nat) (hr : r<30) :
    bin (z::L) r=bin L r+bin L ((r+30-z%30)%30) := by
  unfold bin
  rw [((List.sublists_cons_perm_append z L).map _).count_eq, List.map_append,List.count_append]
  congr 1
  simp only [List.count_eq_countP,List.countP_map]
  apply List.countP_congr
  intro s _
  simp only [Function.comp_apply,List.sum_cons,beq_iff_eq]
  rw [Nat.add_mod]
  have hz := Nat.mod_lt z (by decide : 0<30)
  have hs := Nat.mod_lt s.sum (by decide : 0<30)
  omega

private theorem histogram_pack (L : List Nat) (hL : L.length≤8) :
    histogram L = pack (bin L) 0 30 := by
  induction L with
  | nil => decide +kernel
  | cons z L ih =>
    have hl : L.length≤8 := by simp only [List.length_cons] at hL; omega
    have bound (i : Nat) : bin L i<1024 := by
      have h := List.count_le_length (a:=i) (l:=L.sublists.map (fun s => s.sum%30))
      rw [List.length_map,List.length_sublists] at h
      have h' := Nat.pow_le_pow_right (by decide : 0 < 2) hl
      change _ < 1024
      exact lt_of_le_of_lt (h.trans h') (by decide)
    rw [histogram,ih hl,rotate_pack _ _ bound,pack_add]
    apply pack_congr
    intro j hj
    simpa using (bin_cons z L j hj).symm

private theorem mask_zero (f : Nat → Nat) (b n : Nat) (h : ∀ i<n, f (b+i)<512) :
    pack f b n &&& pack (fun _ => 512) b n=0 := by
  induction n generalizing b with
  | zero => simp [pack]
  | succ n ih =>
    have hb : f b<512 := by simpa using h 0 (by omega)
    have hh := ih (b+1) (fun i hi => by simpa only [Nat.add_assoc,Nat.add_comm 1 i] using h (i+1) (by omega))
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [Nat.testBit_and,Nat.zero_testBit,pack]
    rw [Nat.add_comm (f b) _,Nat.add_comm 512 _]
    change ((2^10 * pack f (b+1) n+f b).testBit j &&
      (2^10 * pack (fun _ => 512) (b+1) n+512).testBit j) = false
    rw [Nat.testBit_two_pow_mul_add _ (show f b<2^10 by omega),
      Nat.testBit_two_pow_mul_add _ (show 512<2^10 by decide)]
    by_cases hj : j<10
    · simp only [hj,if_true]
      change ((f b).testBit j && (2^9).testBit j)=false
      rw [Nat.testBit_two_pow]
      by_cases he : 9=j
      · subst j
        simpa using Nat.testBit_lt_two_pow (x:=f b) (i:=9) hb
      · simp [he]
    · simp only [hj,if_false]
      rw [←Nat.testBit_and,hh,Nat.zero_testBit]

theorem over_sound (strong : Bool) (L : List Nat) (hL : L.length ≤ 8) (h : overflowMask strong (histogram L) ≠ 0) :
    ∃ r<30, (if strong then 2 else 14) < ((L.sublists.map (fun s => s.sum%30)).count r) := by
  by_contra! hn
  apply h
  unfold overflowMask laneOnes
  rw [histogram_pack _ hL,pack_scale,pack_scale,pack_add]
  apply mask_zero
  intro j hj
  have := hn j hj
  rw [Nat.zero_add]
  change bin L j + (if strong then 509 else 497)*1 < 512
  change (if strong then 2 else 14) ≥ bin L j at this
  cases strong <;> simp only [Bool.false_eq_true, ↓reduceIte, mul_one] at * <;> omega

end FiniteModuli.Hist420

namespace FiniteModuli.Hist420
open Finset

private theorem sublist_recovers {α : Type*} [DecidableEq α] {Y s : List α} (hn : Y.Nodup)
    (sub : s.Sublist Y) :
    s=Y.filter (fun x => decide (x∈s.toFinset)) := by
  let p := fun x => decide (x∈s.toFinset)
  have sp : s.Sublist (Y.filter p) := by
    apply List.sublist_filter_iff.mpr
    exact ⟨s,sub,(List.filter_eq_self.mpr (fun x hx => by simpa [p] using hx)).symm⟩
  apply sp.eq_of_length_le
  rw [←List.toFinset_card_of_nodup (hn.filter p),←List.toFinset_card_of_nodup (hn.sublist sub)]
  apply Finset.card_le_card
  intro x hx
  have := (List.mem_filter.mp (List.mem_toFinset.mp hx)).2
  simpa [p] using this

private theorem proj_sum (s : List (ZMod 420)) :
    (s.map (fun x => x.val%30)).sum%30=s.sum.val%30 := by
  induction s with
  | nil => simp
  | cons x t ih =>
    simp only [List.map_cons,List.sum_cons,ZMod.val_add]
    rw [Nat.mod_mod_of_dvd _ (by decide : 30∣420),Nat.add_mod _ (t.map _).sum,ih,Nat.mod_mod,
      ←Nat.add_mod]

theorem over_physical (strong : Bool) {A : Finset (ZMod 420)} (cube : CubeCRT.Cubes A)
    (X : List (ZMod 420)) (a : ZMod 420) (ha : a∈X) (hn : X.Nodup)
    (incl : ∀ x∈X, x∈A) (hlen : X.length≤9)
    (fixed : strong=true → ∀ x∈X,CubeCRT.right (M:=60) (Q:=7) (by decide) x=CubeCRT.right (M:=60) (Q:=7) (by decide) a) :
    overflowMask strong (histogram ((X.erase a).map (fun x => (x-a).val%30)))=0 := by
  let Y := X.erase a
  let f := fun x : ZMod 420 => (x-a).val%30
  let v := fun s : List (ZMod 420) => ((s.map (fun x => x-a)).sum).val
  have nd : Y.Nodup := hn.erase a
  have bound : (Y.map f).length≤8 := by
    rw [List.length_map,show Y.length=X.length-1 from List.length_erase_of_mem ha]
    omega
  by_contra wrong
  obtain ⟨r,_,tooMany⟩ := over_sound strong (Y.map f) bound wrong
  have weight (s : List (ZMod 420)) : (s.map f).sum%30=v s%30 := by
    simpa [f,v,List.map_map,Function.comp_def] using proj_sum (s.map (fun x => x-a))
  let B := Y.sublists.toFinset.filter (fun s => v s%30=r)
  have count : B.card=((Y.map f).sublists.map (fun s => s.sum%30)).count r := by
    rw [List.sublists_map,List.map_map,List.count_eq_countP,List.countP_map]
    rw [show B.card=List.countP (fun s => decide (v s%30=r)) Y.sublists from
      List.Nodup.card_eq_countP nd.sublists]
    apply List.countP_congr
    intro s _
    simp [Function.comp_apply,weight]
  let divisor := if strong then 210 else 30
  let limit := if strong then 2 else 14
  have sameSeven (on : strong=true) (w : List (ZMod 420)) (sub : w.Sublist Y) : v w%7=0 := by
    let q := CubeCRT.right (M:=60) (Q:=7) (by decide)
    have vanish (l : List (ZMod 420)) (hl : ∀ x∈l,x∈X) : q ((l.map (fun x => x-a)).sum)=0 := by
      induction l with
      | nil => simp
      | cons z zs ih =>
        simp only [List.map_cons,List.sum_cons,map_add,map_sub]
        rw [show q z=q a from fixed on z (hl z List.mem_cons_self),sub_self,zero_add]
        exact ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have zero := vanish w (fun x hx => List.mem_of_mem_erase (sub.subset hx))
    have val := CubeCRT.right_val (M:=60) (Q:=7) (by decide) ((w.map (fun x => x-a)).sum)
    change (q _).val=v w%7 at val
    rw [zero] at val
    simpa using val.symm
  have cap : B.card≤limit := by
    rw [←Finset.card_range limit]
    apply Finset.card_le_card_of_injOn (fun s => v s/divisor)
    · intro s _
      apply Finset.mem_range.mpr
      change v s/divisor<limit
      have h : v s<420 := ZMod.val_lt _
      cases strong <;> simp_all [divisor,limit] <;> omega
    · intro s hs t ht e
      obtain ⟨ms,rs⟩ := Finset.mem_filter.mp hs
      obtain ⟨mt,rt⟩ := Finset.mem_filter.mp ht
      have ss := List.mem_sublists.mp (List.mem_toFinset.mp ms)
      have st := List.mem_sublists.mp (List.mem_toFinset.mp mt)
      have power {w : List (ZMod 420)} (hw : w.Sublist Y) : w.toFinset∈(A.erase a).powerset := by
        apply Finset.mem_powerset.mpr
        intro x hx
        obtain ⟨hne,hx⟩ := hn.mem_erase_iff.mp (hw.subset (List.mem_toFinset.mp hx))
        exact Finset.mem_erase.mpr ⟨hne,incl x hx⟩
      have eqset : s.toFinset=t.toFinset := by
        apply cube a (incl _ ha) (power ss) (power st)
        change (∑ x∈s.toFinset,(x-a))=∑ x∈t.toFinset,(x-a)
        rw [List.sum_toFinset _ (nd.sublist ss),List.sum_toFinset _ (nd.sublist st)]
        apply ZMod.val_injective
        change v s=v t
        change v s/divisor=v t/divisor at e
        cases on : strong with
        | false => simp only [divisor,on,Bool.false_eq_true,↓reduceIte] at e; omega
        | true =>
          simp only [divisor,on,↓reduceIte] at e
          have joint : v s%210=v t%210 :=
            (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 30 7)).mp
              ⟨rs.trans rt.symm,(sameSeven on s ss).trans (sameSeven on t st).symm⟩
          omega
      rw [sublist_recovers nd ss,eqset,←sublist_recovers nd st]
  change B.card ≤ (if strong then 2 else 14) at cap
  omega

private theorem erase_project_lift {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α→β) (X : List α) (z : β) (hz : z∈X.map f) :
    ∃ a∈X, f a=z ∧ (X.map f).erase z=(X.erase a).map f := by
  induction X with
  | nil => simp at hz
  | cons x X ih =>
    by_cases eq : f x=z
    · subst z
      exact ⟨x,by simp,rfl,by simp⟩
    · have hz' : z∈X.map f := by simpa [Ne.symm eq] using hz
      obtain ⟨a,ha,fa,he⟩ := ih hz'
      have ne : x≠a := fun h => eq ((congrArg f h).trans fa)
      exact ⟨a,by simp [ha],fa,by simp [List.erase_cons_tail,eq,ne,he]⟩

private theorem proj_sub (x a : ZMod 420) :
    (x-a).val%30=(x.val%30+30-a.val%30)%30 := by
  have e : (x-a).val=(420-a.val+x.val)%420 := Fin.val_sub (a:=x) (b:=a)
  rw [e,Nat.mod_mod_of_dvd _ (by decide : 30∣420)]
  have := ZMod.val_lt a
  omega

theorem over_projected (strong : Bool) {A : Finset (ZMod 420)} (cube : CubeCRT.Cubes A)
    (X : List (ZMod 420)) (hn : X.Nodup) (incl : ∀ x∈X, x∈A) (hlen : X.length≤9)
    (z : Nat) (hz : z∈X.map (fun x => x.val%30))
    (fixed : strong=true → ∀ x∈X,∀ y∈X,CubeCRT.right (M:=60) (Q:=7) (by decide) x=CubeCRT.right (M:=60) (Q:=7) (by decide) y) :
    overflowMask strong (histogram (((X.map (fun x => x.val%30)).erase z).map (fun b => (b+30-z)%30)))=0 := by
  obtain ⟨a,ha,fa,eq⟩ := erase_project_lift (fun x : ZMod 420 => x.val%30) X z hz
  rw [eq,List.map_map,←fa]
  simpa only [Function.comp_def,proj_sub] using over_physical strong cube X a ha hn incl hlen (fun on x hx => fixed on x hx a ha)

end FiniteModuli.Hist420
end

section
open Finset
open scoped List
namespace FiniteModuli.CubeCRT420
open FiniteModuli.CubeCRT

/-- The four invariant hypotheses, with the list recording an arbitrary ordering of the points. -/
structure Admitted420 (L : List (ZMod 420)) : Prop where
  length : L.length=9
  nodup : L.Nodup
  zero : 0∈L
  generate : AddSubgroup.closure (L.toFinset : Set (ZMod 420))=⊤
  cube : Cubes L.toFinset
  non : ∀ x∈L.toFinset,∀y∈L.toFinset,x≠y → ¬IsUnit (x-y)

theorem Admitted420.permute {L W : List (ZMod 420)} (h : Admitted420 L) (perm : W.Perm L) : Admitted420 W := by
  have eq := List.toFinset_eq_of_perm W L perm
  exact ⟨perm.length_eq.trans h.length,perm.nodup_iff.mpr h.nodup,perm.mem_iff.mpr h.zero,
    eq ▸ h.generate,eq ▸ h.cube,eq ▸ h.non⟩

theorem Admitted420.remap {L : List (ZMod 420)} (h : Admitted420 L)
    (u : (ZMod 420)ˣ) (a : ZMod 420) (ha : a∈L) :
    Admitted420 (L.map fun x => (u:ZMod 420)*(x-a)) := by
  let f := fun x : ZMod 420 => (u:ZMod 420)*(x-a)
  have inj : Function.Injective f := fun _ _ e => sub_left_inj.mp ((Units.mulLeft u).injective e)
  have fi : (L.map f).toFinset=L.toFinset.image f := by ext x; simp
  refine ⟨by simpa using h.length,h.nodup.map inj,?_,?_,?_,?_⟩
  · exact List.mem_map.mpr ⟨a,ha,by simp⟩
  · change AddSubgroup.closure ((L.map f).toFinset:Set (ZMod 420))=⊤
    rw [fi]; exact closure_affine L.toFinset u a (by simpa using h.zero) h.generate
  · change Cubes (L.map f).toFinset
    rw [fi]; exact cube_affine _ _ _ h.cube
  · change ∀x∈(L.map f).toFinset,∀y∈(L.map f).toFinset,x≠y→¬IsUnit (x-y)
    rw [fi]; exact nonunit_affine _ _ _ h.non

/-- The first-coordinate representative used by the physical Z/420 profile. -/
def coordinate30 (x : ZMod 420) : ℕ := x.val%30

theorem coordinate30_eq (x : ZMod 420) : coordinate30 x=x.val%30 := rfl

def affine30 (u t x : ℕ) := (u*(x+30-t))%30

private theorem coordinate30_remap (u : ℕ) (hu : u.Coprime 30) (a : ZMod 420) :
    ∃ U : (ZMod 420)ˣ, ∀x,coordinate30 ((U:ZMod 420)*(x-a))=affine30 u (coordinate30 a) (coordinate30 x) := by
  let dvd : 30 ∣ 420 := by decide
  let p := ZMod.castHom dvd (ZMod 30)
  obtain ⟨U,hU⟩ := ZMod.unitsMap_surjective dvd (ZMod.unitOfCoprime u hu)
  have eq : p (U : ZMod 420)=(u : ZMod 30) := congrArg Units.val hU
  have value (x : ZMod 420) : (p x).val=coordinate30 x := by
    rw [←ZMod.natCast_zmod_val x,map_natCast,ZMod.val_natCast,ZMod.natCast_zmod_val]
    rfl
  refine ⟨U,fun x => ?_⟩
  rw [←value,map_mul,map_sub,eq]
  unfold affine30
  rw [←ZMod.val_natCast (n:=30)]
  apply congrArg ZMod.val
  have lt := ZMod.val_lt (p a)
  rw [←value,←value,Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_add]
  have hz : (30 : ZMod 30)=0 := by decide
  simp [hz]

theorem exists_nondivisible {X : List (ZMod 420)} (ad : Admitted420 X) {p : ℕ} (hp : p.Prime)
    (hd : p∣30) : ∃ z∈X.map coordinate30, ¬p∣z := by
  obtain ⟨a,ha,nd⟩ := FiniteModuli.affine_outside hp (hd.trans (by decide : 30∣420)) X.toFinset
    (List.mem_toFinset.mpr ad.zero) ad.generate 1 0
  have hx : a∈X := by simpa using ha
  refine ⟨coordinate30 a,List.mem_map.mpr ⟨a,hx,rfl⟩,?_⟩
  exact fun h => nd ((Nat.dvd_mod_iff hd).mp h)

private theorem lift_perm {α β : Type*} (f : α→β) {W : List β} {L : List α} (p : W.Perm (L.map f)) :
    ∃ T : List α,W=T.map f ∧ T.Perm L := by
  change Relation.Comp (fun w l => w=l.map f) List.Perm W L
  rw [List.eq_map_comp_perm]
  exact p

private theorem append_lt_append {A B : List ℕ} (h : A<B) (len : A.length=B.length) (X Y : List ℕ) :
    A++X<B++Y := by
  induction A generalizing B with
  | nil =>
    have : B=[] := List.length_eq_zero_iff.mp (by simpa using len.symm)
    subst B; simp at h
  | cons a A ih =>
    cases B with
    | nil => simp at len
    | cons b B =>
      rw [List.cons_lt_cons_iff] at h
      rw [List.cons_append,List.cons_append,List.cons_lt_cons_iff]
      exact h.imp_right fun ⟨e,lt⟩ => ⟨e,ih lt (by simpa using len)⟩

private theorem sorted_of_minimal {α : Type*} (f : α→ℕ) (L : List α)
    (min : ∀T : List α,T.Perm L → L.map f≤T.map f) : (L.map f).Pairwise (·≤·) := by
  classical
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons,List.pairwise_cons]
    constructor
    · rintro _ hm
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
      have p := List.perm_cons_erase (List.mem_cons_of_mem a hb)
      have m := min _ p.symm
      by_contra! small
      exact (not_lt_of_ge m) (List.cons_lt_cons_iff.mpr (Or.inl small))
    · apply ih
      intro T p
      have m := min (a::T) (p.cons a)
      by_contra! small
      exact (not_lt_of_ge m) (List.cons_lt_cons_iff.mpr (Or.inr ⟨rfl,small⟩))

private theorem fn_rep {L : List (ZMod 420)} (h : L.length=9) : ∃ f : Fin 9→ZMod 420,List.ofFn f=L := by
  exact ⟨fun i => L[i.val]'(by omega),by
    apply List.ext_getElem
    · rw [List.length_ofFn,h]
    · intro i hi hl; rw [List.getElem_ofFn]⟩

/-- Choose a physical witness whose row of first coordinates is lexicographically smallest
among all orderings of all admissible witnesses, including its own affine images. -/
private theorem choose_row_with (P : List (ZMod 420) → Prop) (ex : ∃ L,Admitted420 L ∧ P L) :
    ∃ L,Admitted420 L ∧ P L ∧ ∀T,Admitted420 T → P T → L.map coordinate30≤T.map coordinate30 := by
  classical
  let F : Set (Fin 9→ZMod 420) := { f | Admitted420 (List.ofFn f) ∧ P (List.ofFn f) }
  have non : F.Nonempty := by
    obtain ⟨L,hL,hP⟩ := ex
    obtain ⟨f,rfl⟩ := fn_rep hL.length
    exact ⟨f,hL,hP⟩
  obtain ⟨f,hf,best⟩ := Set.exists_min_image F (fun f => (List.ofFn f).map coordinate30) (Set.toFinite _) non
  refine ⟨List.ofFn f,hf.1,hf.2,?_⟩
  intro T hT hP
  obtain ⟨g,rfl⟩ := fn_rep hT.length
  exact best g ⟨hT,hP⟩

theorem canonical_admitted_with (P : List (ZMod 420) → Prop) (ex : ∃ L,Admitted420 L ∧ P L)
    (permP : ∀ {L T : List (ZMod 420)}, P L → T.Perm L → P T)
    (remapP : ∀ {L : List (ZMod 420)}, P L → ∀ (u : (ZMod 420)ˣ) (a : ZMod 420),
      P (L.map fun x => (u:ZMod 420)*(x-a))) :
    ∃ L,Admitted420 L ∧ P L ∧ (L.map coordinate30).Pairwise (·≤·) ∧
    ∀ k t,t∈(L.map coordinate30).take k → ∀u : ℕ,u.Coprime 30 → ∀W : List ℕ,
      W.Perm (((L.map coordinate30).take k).map (affine30 u t)) → (L.map coordinate30).take k≤W := by
  obtain ⟨L,hL,hP,min⟩ := choose_row_with P ex
  refine ⟨L,hL,hP,sorted_of_minimal _ _ (fun T p => min T (hL.permute p) (permP hP p)),?_⟩
  intro k t ht u hu W perm
  rw [←List.map_take] at ht perm ⊢
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
  obtain ⟨U,hU⟩ := coordinate30_remap u hu a
  let f := fun x : ZMod 420 => (U:ZMod 420)*(x-a)
  have reord : W.Perm (((L.take k).map f).map coordinate30) := by
    simpa only [List.map_map,Function.comp_def,f,hU] using perm
  obtain ⟨T,e,Tperm⟩ := lift_perm coordinate30 reord
  let tail := (L.drop k).map f
  have full : (T++tail).Perm (L.map f) := by
    calc T++tail ~ ((L.take k).map f)++tail := Tperm.append_right _
         _ = L.map f := by rw [←List.map_append,List.take_append_drop]
  have minimal := min _ ((hL.remap U a (List.mem_of_mem_take ha)).permute full) (permP (remapP hP U a) full)
  by_contra! bad
  have le := perm.length_eq
  simp only [List.length_map] at le
  have contra := append_lt_append bad (by simpa using le) (tail.map coordinate30) ((L.drop k).map coordinate30)
  rw [e,←List.map_append,←List.map_append,List.take_append_drop] at contra
  exact (not_lt_of_ge minimal) contra

theorem admitted_of_set (A : Finset (ZMod 420)) (length : A.card = 9) (zero : 0 ∈ A)
    (generate : AddSubgroup.closure (A : Set (ZMod 420)) = ⊤) (cube : Cubes A)
    (non : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬IsUnit (x-y)) : Admitted420 A.toList := by
  exact ⟨by simpa using length, A.nodup_toList, by simpa using zero,
    by simpa using generate, by simpa using cube, by simpa using non⟩

theorem canonical_head {L : List (ZMod 420)} (ad : Admitted420 L)
    (sorted : (L.map coordinate30).Pairwise (·≤·)) : ∃ R, L.map coordinate30 = 0::R := by
  have z : 0 ∈ L.map coordinate30 :=
    List.mem_map.mpr ⟨0,ad.zero,by simp [coordinate30]⟩
  cases e : L.map coordinate30 with
  | nil => simp [e] at z
  | cons a R =>
    rw [e,List.mem_cons] at z
    rw [e,List.pairwise_cons] at sorted
    refine ⟨R,?_⟩
    have eq : a=0 := z.elim Eq.symm (fun hz => Nat.eq_zero_of_le_zero (sorted.1 0 hz))
    simp [eq]

end FiniteModuli.CubeCRT420
namespace FiniteModuli.CubeCRT420
open CubeCRT

private def toBase : ZMod 420→+*ZMod 30 := ZMod.castHom (by decide) (ZMod 30)

private theorem base_value (x : ZMod 420) : (toBase x).val=coordinate30 x := by
  rw [←ZMod.natCast_zmod_val x,map_natCast,ZMod.val_natCast,ZMod.natCast_zmod_val]
  rfl

theorem canonical_distinct {A : Finset (ZMod 420)} (size : A.card=9) (zero : 0∈A)
    (gen : AddSubgroup.closure (A : Set (ZMod 420))=⊤)
    (non : ∀a∈A,∀b∈A,¬IsUnit (b-a)) (cube : Cubes A)
    (unique : ¬∃ r : Nat, 2≤(A.filter fun x=>x.val%30=r).card) :
    ∃ X,Admitted420 X ∧ (X.map coordinate30).Nodup ∧ (X.map coordinate30).Pairwise (·≤·) ∧
      ∀ k t,t∈(X.map coordinate30).take k → ∀u : ℕ,u.Coprime 30 → ∀W : List ℕ,
        W.Perm (((X.map coordinate30).take k).map (affine30 u t)) → (X.map coordinate30).take k≤W := by
  have initial : (A.toList.map toBase).Nodup := by
    apply A.nodup_toList.map_on
    intro x hx y hy eq
    have same := congrArg ZMod.val eq
    simp only [base_value,coordinate30] at same
    by_contra ne
    apply unique
    exact ⟨x.val%30, Finset.one_lt_card.mpr
      ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_toList.mp hx,rfl⟩,
        y,Finset.mem_filter.mpr ⟨Finset.mem_toList.mp hy,same.symm⟩,ne⟩⟩
  have stable (L : List (ZMod 420)) (h : (L.map toBase).Nodup) (v : (ZMod 420)ˣ) (a : ZMod 420) :
      ((L.map (fun x => (v:ZMod 420)*(x-a))).map toBase).Nodup := by
    let g (x : ZMod 30) := toBase (v:ZMod 420)*(x-toBase a)
    have inj : Function.Injective g := fun x y e => by
      dsimp [g] at e
      exact sub_left_inj.mp ((v.isUnit.map toBase).mul_right_inj.mp e)
    simpa only [List.map_map,Function.comp_def,map_mul,map_sub,g] using h.map inj
  obtain ⟨X,ad,proj,sorted,least⟩ := canonical_admitted_with (fun L => (L.map toBase).Nodup)
    ⟨A.toList,admitted_of_set A size zero gen cube (fun x hx y hy _=>non y hy x hx),initial⟩
    (fun h p => (p.map toBase).nodup_iff.mpr h) (fun h u a=>stable _ h u a)
  refine ⟨X,ad,?_,sorted,least⟩
  simpa only [List.map_map,Function.comp_def,base_value] using proj.map (ZMod.val_injective 30)

end FiniteModuli.CubeCRT420
end

section
namespace FiniteModuli.Base420

def readRow : Nat → Nat → List Nat
  | 0,_ => []
  | k+1,p => (p &&& 31)::readRow k (p >>> 5)

def units : List Nat := [1,7,11,13,17,19,23,29]
def unitBits : Nat := 545925250
def rot (d x : Nat) : Nat := ((x <<< d) ||| (x >>> (30-d))) &&& 1073741823
def spread (x : Nat) : Nat :=
  x ||| rot 1 x ||| rot 7 x ||| rot 11 x ||| rot 13 x ||| rot 17 x ||| rot 19 x ||| rot 23 x ||| rot 29 x

def closed (support : Nat) : Nat → Nat → Nat
  | 0,x => x
  | k+1,x => let b := support &&& spread x
             if b=x then x else closed support k b

def cube (a : Nat) : List Nat → Nat → Bool
  | [],_ => true
  | x::xs,b => let y := rot ((x+30-a)%30) b
               b &&& y = 0 && cube a xs (b ||| y)

def componentFails (r : List Nat) (a : Nat) : Bool :=
  let mask := r.foldl (fun h x => h ||| (1 <<< x)) 0
  let comp := closed mask 9 (1 <<< a)
  let members := r.filter (fun x => comp.testBit x)
  r.contains a && members.any (fun x => x != a) &&
    Hist420.overflowMask true (Hist420.histogram ((members.erase a).map (fun b => (b+30-a)%30))) != 0

def place (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y::ys => if x ≤ y then x::y::ys else y::place x ys

def sortRow : List Nat → List Nat
  | [] => []
  | x::xs => place x (sortRow xs)

def earlier : List Nat → List Nat → Bool
  | [],[] => false
  | [],_::_ => true
  | _::_,[] => false
  | x::xs,y::ys => x<y || (x=y && earlier xs ys)

def reject (r : List Nat) (_z reason : Nat) : Bool :=
  if reason≤72 then
    let a := r[(reason-1)/8]?.getD 0
    let u := units[(reason-1)%8]?.getD 0
    earlier (sortRow (r.map (fun b => (u*(b+30-a))%30))) r
  else if reason≤81 then
    let a := r[reason-73]?.getD 0
    Hist420.overflowMask false (Hist420.histogram ((r.erase a).map (fun b => (b+30-a)%30))) != 0
  else if reason≤90 then
    componentFails r (r[reason-82]?.getD 0)
  else if reason≤93 then
    let prime := [2,3,5][reason-91]?.getD 1
    r.length == 9 && r.all (fun b => b%prime==0)
  else false

end FiniteModuli.Base420
end

section
namespace FiniteModuli.Base420
open CubeCRT420

private theorem place_perm (x : ℕ) (xs : List ℕ) : (place x xs).Perm (x::xs) := by
  induction xs with
  | nil => exact .refl _
  | cons y ys ih =>
    unfold place
    split
    · exact .refl _
    · exact (ih.cons y).trans (.swap x y ys)

private theorem sortRow_perm (xs : List ℕ) : (sortRow xs).Perm xs := by
  induction xs with
  | nil => exact .refl _
  | cons x xs ih => exact (place_perm x _).trans (ih.cons x)

private theorem earlier_lt (xs ys : List ℕ) (h : earlier xs ys=true) : xs<ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [earlier] at h
    | cons y ys => exact List.nil_lt_cons y ys
  | cons x xs ih =>
    cases ys with
    | nil => simp [earlier] at h
    | cons y ys =>
      simp only [earlier,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
      exact List.cons_lt_cons_iff.mpr (h.imp_right fun ⟨e,l⟩ => ⟨e,ih ys l⟩)

theorem reject_affine_false (r : List ℕ) (z c : ℕ) (hc : c≤72) (zero : 0∈r)
    (canon : ∀a∈r,∀u:ℕ,u.Coprime 30 → ∀W:List ℕ,
      W.Perm (r.map (affine30 u a)) → r≤W) : reject r z c=false := by
  let a := r[(c-1)/8]?.getD 0
  let u := units[(c-1)%8]?.getD 0
  have ha : a∈r := by
    cases h : r[(c-1)/8]? with
    | none => simpa [a,h] using zero
    | some v => simpa [a,h] using List.mem_of_getElem? h
  have hu : u.Coprime 30 := by
    have check : ∀i:Fin 8,(units[i.val]?.getD 0).Coprime 30 := by decide +kernel
    exact check ⟨_,Nat.mod_lt (c-1) (by decide)⟩
  have bound := canon a ha u hu _ (sortRow_perm _)
  simp only [reject,if_pos hc]
  change earlier (sortRow (r.map (affine30 u a))) r=false
  apply Bool.eq_false_iff.mpr
  exact fun b => (not_lt_of_ge bound) (earlier_lt _ _ b)

end FiniteModuli.Base420
end

section
namespace FiniteModuli.Base420

theorem rot_witness {a x bits i : ℕ} (ha : a < 30)
    (hi : (rot ((x+30-a)%30) bits).testBit i = true) :
    ∃ j, bits.testBit j = true ∧ (i : ZMod 30) = (j : ZMod 30) + ((x : ZMod 30) - a) := by
  let d := (x+30-a)%30
  have hd : d < 30 := Nat.mod_lt _ (by decide)
  have heq : (d : ZMod 30) = (x : ZMod 30) - a := by
    dsimp only [d]
    rw [ZMod.natCast_mod, Nat.cast_sub (by omega : a ≤ x+30), Nat.cast_add,
      ZMod.natCast_self,add_zero]
  change (rot d bits).testBit i = true at hi
  simp only [rot,Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,
    Bool.and_eq_true,Bool.or_eq_true] at hi
  rcases hi.1 with l | r
  · have hle : d ≤ i := of_decide_eq_true l.1
    exact ⟨i-d, l.2, by rw [←heq, ←Nat.cast_add, Nat.sub_add_cancel hle]⟩
  · exact ⟨30-d+i,r,by
      rw [←heq,←Nat.cast_add, show 30-d+i+d=30+i by omega, Nat.cast_add,
        ZMod.natCast_self,zero_add]⟩

private theorem from_rot {d bits i : ℕ} (hd : d < 30) (hu : IsUnit (d : ZMod 30))
    (h : (rot d bits).testBit i = true) :
    ∃ j, bits.testBit j = true ∧ IsUnit ((i : ZMod 30) - j) := by
  have eqd : (d+30-0)%30=d := by omega
  obtain ⟨j,hj,e⟩ := rot_witness (a:=0) (x:=d) (by decide) (eqd ▸ h)
  refine ⟨j,hj,?_⟩
  simpa [e] using hu

theorem spread_source {b i : Nat} (h : (spread b).testBit i = true) :
    b.testBit i = true ∨ ∃ j, b.testBit j = true ∧ IsUnit ((i : ZMod 30)-j) := by
  simp only [spread,Nat.testBit_or,Bool.or_eq_true] at h
  rcases h with (((((((h|h)|h)|h)|h)|h)|h)|h)|h
  · exact Or.inl h
  all_goals exact Or.inr (from_rot (by decide) (by decide) h)

theorem mask_mem (r : List Nat) (b i : Nat) :
    (r.foldl (fun h x => h ||| (1 <<< x)) b).testBit i = true ↔ b.testBit i = true ∨ i ∈ r := by
  induction r generalizing b with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    simp only [Nat.testBit_or, Bool.or_eq_true, Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq, List.mem_cons]
    aesop

theorem closed_preserves (r : List Nat) (P : Nat → Prop)
    (step : ∀ i∈r, ∀ j, P j → IsUnit ((i : ZMod 30)-j) → P i)
    (k b : Nat) (hb : ∀ i, b.testBit i = true → P i) :
    ∀ i, (closed (r.foldl (fun h x => h ||| (1 <<< x)) 0) k b).testBit i = true → P i := by
  induction k generalizing b with
  | zero => exact hb
  | succ k ih =>
    simp only [closed]
    split
    · exact hb
    · apply ih
      intro i hi
      simp only [Nat.testBit_and,Bool.and_eq_true] at hi
      obtain ⟨hm,hs⟩ := hi
      have hmem : i∈r := by simpa using (mask_mem r 0 i).mp hm
      rcases spread_source hs with old|⟨j,hj,hu⟩
      · exact hb _ old
      · exact step _ hmem _ (hb _ hj) hu

theorem component_right_fixed {A : Finset (ZMod 420)}
    (non : ∀ x∈A,∀ y∈A,x≠y → ¬IsUnit (x-y))
    (X : List (ZMod 420)) (incl : ∀ x∈X, x∈A) (v : Nat)
    (hv : v∈X.map (fun x => x.val%30))
    (c : Nat) (hc : c = closed ((X.map (fun x => x.val%30)).foldl
      (fun h x => h ||| (1 <<< x)) 0) 9 (1 <<< v))
    (t : ZMod 420) (ht : t∈X) (bt : c.testBit (t.val%30)=true) (nt : t.val%30 ≠ v) :
    ∀ x∈X, c.testBit (x.val%30)=true → ∀ y∈X, c.testBit (y.val%30)=true →
      CubeCRT.right (M:=60) (Q:=7) (by decide) x=CubeCRT.right (M:=60) (Q:=7) (by decide) y := by
  let q := CubeCRT.right (M:=60) (Q:=7) (by decide)
  let res (x : ZMod 420) := x.val%30
  have unitDist : ∀ i j : Fin 30, IsUnit ((i.val : ZMod 30)-j.val) → (Nat.dist j.val i.val).Coprime 30 := by
    decide +kernel
  let P (j : Nat) := j=v ∨
    (∃ b∈X, res b=v) ∧ (∃ b∈X, res b=j) ∧
    ∀ x∈X, res x=j → ∀ y∈X, res y=v → q x=q y
  have prop : ∀ i, c.testBit i=true → P i := by
    rw [hc]
    apply closed_preserves
    · intro i hi j hj hu
      obtain ⟨a,ha,ra⟩ := List.mem_map.mp hi
      change res a=i at ra
      have edge (x y : ZMod 420) (hx : x∈X) (hy : y∈X) (rx : res x=i) (ry : res y=j) :
          q x=q y := by
        by_cases eq : x=y
        · rw [eq]
        apply Coarse420.edge (non x (incl _ hx) y (incl _ hy) eq)
        apply unitDist ⟨res x,Nat.mod_lt _ (by decide)⟩ ⟨res y,Nat.mod_lt _ (by decide)⟩
        change IsUnit ((res x : ZMod 30)-res y)
        rwa [rx,ry]
      by_cases seed : j=v
      · exact Or.inr ⟨List.mem_map.mp hv,⟨a,ha,ra⟩,fun x hx rx y hy ry => edge x y hx hy rx (ry.trans seed.symm)⟩
      · obtain ⟨base,⟨b,hb,rb⟩,fixed⟩ := hj.resolve_left seed
        exact Or.inr ⟨base,⟨a,ha,ra⟩,fun x hx rx y hy ry => (edge x b hx hb rx rb).trans (fixed b hb rb y hy ry)⟩
    · intro i hi
      simp only [Nat.one_shiftLeft,Nat.testBit_two_pow,decide_eq_true_eq] at hi
      exact Or.inl hi.symm
  obtain ⟨⟨b,hb,rb⟩,_,fixed⟩ := (prop _ bt).resolve_left nt
  have all (x : ZMod 420) (hx : x∈X) (bx : c.testBit (res x)=true) : q x=q b := by
    rcases prop _ bx with r | ⟨_,_,fx⟩
    · exact (fixed t ht rfl x hx r).symm.trans (fixed t ht rfl b hb rb)
    · exact fx x hx rfl b hb rb
  intro x hx bx y hy by'
  exact (all x hx bx).trans (all y hy by').symm

private theorem closed_keeps (s fuel b i : ℕ) (hs : s.testBit i=true) (hb : b.testBit i=true) :
    (closed s fuel b).testBit i=true := by
  induction fuel generalizing b with
  | zero => exact hb
  | succ n ih =>
    simp only [closed]
    split
    · exact hb
    · apply ih
      simp [Nat.testBit_and,hs,spread,Nat.testBit_or,hb]

theorem component_fails_false {A : Finset (ZMod 420)} (ok : CubeCRT.Cubes A)
    (non : ∀ x∈A,∀ y∈A, x≠y → ¬IsUnit (x-y))
    (X : List (ZMod 420)) (nd : X.Nodup) (incl : ∀ x∈X, x∈A)
    (hlen : X.length≤9) (v : ℕ) : componentFails (X.map (fun x => x.val%30)) v=false := by
  let res (x : ZMod 420) := x.val%30
  let r := X.map res
  let m := r.foldl (fun h x => h ||| (1 <<< x)) 0
  let c := closed m 9 (1 <<< v)
  let Y := X.filter (fun x => c.testBit (res x))
  let members := r.filter (fun x => c.testBit x)
  have row : members=Y.map res := List.filter_map
  change (r.contains v && members.any (fun x => x != v) &&
    (Hist420.overflowMask true (Hist420.histogram ((members.erase v).map (fun b => (b+30-v)%30))) != 0))=false
  by_cases hv : v∈r
  case neg =>
    have no : r.contains v=false := by simpa using hv
    rw [no]; rfl
  have yes : r.contains v=true := by simpa using hv
  rw [yes,Bool.true_and]
  cases ha : members.any (fun x => x != v) with
  | false => rfl
  | true =>
    obtain ⟨w,hw,ne⟩ := List.any_eq_true.mp ha
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (row ▸ hw)
    obtain ⟨tx,tbit⟩ := List.mem_filter.mp ht
    have fixed := component_right_fixed non X incl v hv c rfl t tx tbit (bne_iff_ne.mp ne)
    have seed : c.testBit v=true := closed_keeps m 9 _ _ ((mask_mem r 0 v).mpr (.inr hv))
      (by simp [Nat.one_shiftLeft])
    have anchor : v∈members := List.mem_filter.mpr ⟨hv,seed⟩
    have h := Hist420.over_projected true ok Y (nd.filter _) (fun x hx => incl x (List.mem_filter.mp hx).1)
      ((List.length_filter_le _ _).trans hlen) v (row ▸ anchor)
      (fun _ x hx y hy => fixed x (List.mem_filter.mp hx).1 (List.mem_filter.mp hx).2
        y (List.mem_filter.mp hy).1 (List.mem_filter.mp hy).2)
    change Hist420.overflowMask true (Hist420.histogram (((Y.map res).erase v).map (fun b => (b+30-v)%30)))=0 at h
    rw [←row] at h
    simp only [Bool.true_and,h,bne_self_eq_false]

end FiniteModuli.Base420
end

section
namespace FiniteModuli.Base420
open CubeCRT420

private theorem gen_check (X : List (ZMod 420)) (ad : Admitted420 X) (k p : ℕ)
    (hp : p.Prime) (hd : p∣30) :
    let r := (X.map coordinate30).take k
    (r.length==9 && r.all (fun x => x%p==0))=false := by
  let R := X.map coordinate30
  change ((R.take k).length==9 && (R.take k).all (fun x => x%p==0))=false
  by_cases len : (R.take k).length=9
  · have rl : R.length=9 := by simp [R,ad.length]
    have full : R.length≤k := by rw [List.length_take] at len; omega
    rw [List.take_of_length_le full]
    obtain ⟨z,hz,non⟩ := exists_nondivisible ad hp hd
    have nall : R.all (fun x => x%p==0)=false := by
      apply Bool.eq_false_iff.mpr
      intro h
      exact non (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp (List.all_eq_true.mp h z hz)))
    simp [nall]
  · rw [show ((R.take k).length==9)=false from beq_eq_false_iff_ne.mpr len]
    rfl

theorem physical_prefix_good (X : List (ZMod 420)) (ad : Admitted420 X) (k z : ℕ)
    (zero : 0∈(X.map coordinate30).take k)
    (canon : ∀t∈(X.map coordinate30).take k, ∀u : ℕ,u.Coprime 30 → ∀W : List ℕ,
      W.Perm (((X.map coordinate30).take k).map (affine30 u t)) → (X.map coordinate30).take k≤W) :
    ∀ c, reject ((X.map coordinate30).take k) z c=false := by
  let Y := X.take k
  let r := (X.map coordinate30).take k
  have row : r=Y.map (fun x => x.val%30) := by simp only [r,Y,List.map_take]; rfl
  have incl : ∀ x∈Y,x∈X.toFinset := fun _ h => List.mem_toFinset.mpr ((List.take_sublist _ _).subset h)
  have nd : Y.Nodup := ad.nodup.sublist (List.take_sublist _ _)
  have len : Y.length≤9 := by simp [Y,ad.length]
  intro c
  by_cases aff : c≤72
  · exact reject_affine_false r z c aff zero canon
  by_cases hist : c≤81
  · let a := r[c-73]?.getD 0
    have ha : a∈r := by
      cases e : r[c-73]? with
      | none => simpa [a,e] using zero
      | some n => simpa [a,e] using List.mem_of_getElem? e
    have h := Hist420.over_projected false ad.cube Y nd incl len a (row ▸ ha) (by simp)
    rw [←row] at h
    change reject r z c=false
    simp only [reject,if_neg aff,if_pos hist]
    change (Hist420.overflowMask false (Hist420.histogram ((r.erase a).map (fun b => (b+30-a)%30))) != 0)=false
    simp [h]
  by_cases comp : c≤90
  · change reject r z c=false
    simp only [reject,if_neg aff,if_neg hist,if_pos comp]
    rw [row]
    exact component_fails_false ad.cube ad.non Y nd incl len _
  simp only [reject,if_neg aff,if_neg hist,if_neg comp]
  split
  · rename_i hc
    have cases : c=91 ∨ c=92 ∨ c=93 := by omega
    rcases cases with rfl | rfl | rfl
    · exact gen_check X ad k 2 (by decide) (by decide)
    · exact gen_check X ad k 3 (by decide) (by decide)
    · exact gen_check X ad k 5 (by decide) (by decide)
  · rfl

theorem census_mem (M : List ℕ → Prop) (base : M [0])
    (grow : ∀ r z, 1≤r.length → r.length<9 → M r → r.getLast?.getD 0≤z → z<30 →
      (∀ c, reject (r++[z]) z c=false) → M (r++[z]))
    (X : List (ZMod 420)) (ad : Admitted420 X) (sorted : (X.map coordinate30).Pairwise (·≤·))
    (canon : ∀ k t,t∈(X.map coordinate30).take k → ∀u : ℕ,u.Coprime 30 → ∀W : List ℕ,
      W.Perm (((X.map coordinate30).take k).map (affine30 u t)) → (X.map coordinate30).take k≤W) :
    M (X.map coordinate30) := by
  let R := X.map coordinate30
  have len : R.length=9 := by simp [R,ad.length]
  obtain ⟨tail,head⟩ := canonical_head ad sorted
  change R=0::tail at head
  have lookup (k : ℕ) : k<9 → M (R.take (k+1)) := by
    induction k with
    | zero => intro _; simpa [head,List.take_succ_cons] using base
    | succ k ih =>
      intro hk
      have h0 : k<R.length := by omega
      have h1 : k+1<R.length := by omega
      have len' := List.length_take_of_le (l:=R) (Nat.le_of_lt h1)
      have prev := List.take_succ_eq_append_getElem h0
      have step := List.take_succ_eq_append_getElem h1
      have lower := List.pairwise_iff_getElem.mp sorted k (k+1) h0 h1 (by omega)
      have bound : R[k+1]<30 := by
        obtain ⟨x,_,e⟩ := List.mem_map.mp (show R[k+1]∈R from List.getElem_mem ..)
        rw [←e]; exact Nat.mod_lt _ (by decide)
      have zero : 0∈R.take (k+1+1) := by rw [head]; simp
      rw [step]
      apply grow _ _ (by omega) (by omega) (ih (by omega)) _ bound
      · rw [←step]
        exact physical_prefix_good X ad _ _ zero (canon _)
      · rw [prev,List.getLast?_concat]; exact lower
  simpa only [show 8+1=9 by decide,List.take_of_length_le (Nat.le_of_eq len)] using lookup 8 (by decide)

end FiniteModuli.Base420
end

section
namespace FiniteModuli.Base420

def encode : List ℕ → ℕ
  | [] => 0
  | x::xs => x+32*encode xs

theorem encode_bound (xs : List ℕ) (digits : ∀x∈xs,x<32) : encode xs<2^(5*xs.length) := by
  induction xs with
  | nil => decide +kernel
  | cons x xs ih =>
    have hi := ih (fun t ht => digits t (List.mem_cons_of_mem _ ht))
    have hx := digits x List.mem_cons_self
    rw [encode,List.length_cons,Nat.mul_succ,pow_add]
    omega

theorem readRow_encode (xs : List ℕ) (digits : ∀x∈xs,x<32) :
    readRow xs.length (encode xs)=xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := digits x List.mem_cons_self
    have tail := ih (fun t ht => digits t (List.mem_cons_of_mem _ ht))
    simp only [encode,List.length_cons,readRow]
    change ((x+32*encode xs) &&& (2^5-1)) ::
      readRow xs.length ((x+32*encode xs) >>> 5)=x::xs
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
    change ((x+32*encode xs)%32)::readRow xs.length ((x+32*encode xs)/32)=x::xs
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx,Nat.add_mul_div_left _ _ (by decide),
      Nat.div_eq_of_lt hx,zero_add,tail]

theorem encode_append_one (xs : List ℕ) (z : ℕ) :
    encode (xs++[z])=encode xs+(z <<< (5*xs.length)) := by
  rw [Nat.shiftLeft_eq]
  induction xs with
  | nil => simp [encode]
  | cons x xs ih =>
    simp only [List.cons_append,encode,List.length_cons,Nat.mul_succ,pow_add] at ih ⊢
    rw [ih]
    ring

theorem last_encode_append (xs : List ℕ) (z : ℕ) (digits : ∀x∈xs,x<32) (hz : z<32) :
    ((encode (xs++[z]) >>> (5*xs.length)) &&& 31)=z := by
  have bound := encode_bound xs digits
  rw [encode_append_one,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt bound,zero_add]
  change (z &&& (2^5-1))=z
  exact (Nat.and_two_pow_sub_one_eq_mod _ _).trans (Nat.mod_eq_of_lt hz)

theorem last_encode (r : List ℕ) (hn : r≠[]) (digits : ∀x∈r,x<32) :
    ((encode r >>> (5*(r.length-1))) &&& 31)=r.getLast?.getD 0 := by
  obtain ⟨s,a,e⟩ : ∃ s a, r=s++[a] := ⟨r.dropLast,r.getLast hn,(List.dropLast_concat_getLast hn).symm⟩
  subst r
  rw [List.getLast?_concat]
  simp only [List.length_append,List.length_cons,List.length_nil,zero_add,Nat.add_sub_cancel,Option.getD_some]
  exact last_encode_append s a (fun x hx => digits x (List.mem_append_left _ hx))
    (digits a (List.mem_append_right _ List.mem_cons_self))

end FiniteModuli.Base420
end

section
namespace FiniteModuli.Base420

theorem readRow_get (k B i : ℕ) (hi : i<k) :
    (readRow k B)[i]?.getD 0 = ((B >>> (5*i)) &&& 31) := by
  induction k generalizing B i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => simp [readRow]
    | succ i =>
      simp only [readRow,List.getElem?_cons_succ]
      rw [ih _ _ (by omega),←Nat.shiftRight_add,Nat.mul_succ,Nat.add_comm 5]

/-- The packed row specifies the ordering of the physical points even when residues repeat. -/
theorem order_by_packed_profile {A : Finset (ZMod 420)} (size : A.card=9)
    (B : ℕ) (hperm : (readRow 9 B).Perm (A.toList.map (fun x => x.val%30))) :
    ∃ P : Fin 9 → ZMod 420, Function.Injective P ∧ (∀ i, P i∈A) ∧
      ∀ i, (P i).val%30 = ((B >>> (5*i.val)) &&& 31) := by
  classical
  let f (x : ZMod 420) := x.val%30
  have h : Relation.Comp (fun l v => l=List.map f v) List.Perm (readRow 9 B) A.toList := by
    rw [List.eq_map_comp_perm]
    exact hperm
  obtain ⟨v,hv,perm⟩ := h
  have len : v.length=9 := by simpa [size] using perm.length_eq
  let ix (i : Fin 9) : Fin v.length := ⟨i.val, by rw [len]; exact i.isLt⟩
  refine ⟨fun i => v.get (ix i), ?_, ?_, ?_⟩
  · intro i j he
    have nd := perm.nodup_iff.mpr A.nodup_toList
    exact Fin.ext (congrArg (fun z : Fin v.length => z.val) (List.nodup_iff_injective_get.mp nd he))
  · intro i
    exact Finset.mem_toList.mp (perm.subset (List.get_mem ..))
  · intro i
    rw [←readRow_get _ _ _ i.isLt,hv]
    simp [List.getElem?_map,List.getElem?_eq_getElem (show i.val<v.length from (ix i).isLt), ix, f]

theorem ordered_admitted {X : List (ZMod 420)} (ad : CubeCRT420.Admitted420 X) (B : Nat)
    (row : readRow 9 B=X.map (fun x=>x.val%30)) :
    ∃ P : Fin 9 → ZMod 420, Function.Injective P ∧ (∀i,P i∈X.toFinset) ∧
      ∀i,(P i).val%30=((B >>> (5*i.val)) &&& 31) := by
  apply order_by_packed_profile ((List.toFinset_card_of_nodup ad.nodup).trans ad.length)
  rw [row]
  exact (List.toFinset_toList ad.nodup).symm.map _

end FiniteModuli.Base420
end

section
namespace FiniteModuli.Base420.Distinct.Priority
open CubeCRT420

def weight (x : Nat) := 1 <<< (29-x)
def score (r : List Nat) := (r.map weight).sum

def compareRows (u a : Nat) : List Nat→Nat→Nat→Bool
  | [],x,y => x<y
  | t::ts,x,y => compareRows u a ts (x+weight t) (y+weight (affine30 u a t))

theorem compare_eq (u a : Nat) (r : List Nat) (x y : Nat) :
    compareRows u a r x y=decide (x+score r<y+score (r.map (affine30 u a))) := by
  induction r generalizing x y with
  | nil => simp [score,compareRows]
  | cons t ts ih =>
    simp only [compareRows,ih,score,List.map_cons,List.sum_cons,Nat.add_assoc]

private theorem score_lt (a : Nat) (xs : List Nat) (sorted : xs.Pairwise (·<·))
    (digits : ∀x∈xs,x≤29) (larger : ∀x∈xs,a<x) : score xs<weight a := by
  induction xs generalizing a with
  | nil => simp [score,weight,Nat.one_shiftLeft]
  | cons x xs ih =>
    obtain ⟨front,rest⟩ := List.pairwise_cons.mp sorted
    have hx := digits x List.mem_cons_self
    have next := ih x rest (fun t ht=>digits t (List.mem_cons_of_mem _ ht)) front
    have lo := larger x List.mem_cons_self
    have pow := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 29-x+1≤29-a)
    simp only [score,List.map_cons,List.sum_cons,weight,Nat.one_shiftLeft] at *
    rw [pow_succ] at pow
    omega

private theorem lex_head {a b : Nat} {S T : List Nat} (h : a::S≤b::T) :
    a≤b ∧ (a=b→S≤T) := by
  rcases lt_or_eq_of_le h with h|h
  · rcases List.cons_lt_cons_iff.mp h with ab|⟨rfl,s⟩
    · exact ⟨ab.le,fun e=>False.elim (ab.ne e)⟩
    · exact ⟨le_rfl,fun _=>s.le⟩
  · cases h; exact ⟨le_rfl,fun _=>le_rfl⟩

private theorem score_le {xs ys : List Nat} (len : xs.length=ys.length)
    (sorted : ys.Pairwise (·<·)) (digits : ∀x∈ys,x≤29) (lex : xs≤ys) : score ys ≤ score xs := by
  induction xs generalizing ys with
  | nil =>
    obtain rfl : ys=[] := List.length_eq_zero_iff.mp len.symm
    exact le_rfl
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      obtain ⟨h,eq⟩ := lex_head lex
      obtain ⟨larger,sorted'⟩ := List.pairwise_cons.mp sorted
      rcases Nat.eq_or_lt_of_le h with rfl|lt
      · have s := ih (by simpa using len) sorted' (fun z hz=>digits z (List.mem_cons_of_mem _ hz)) (eq rfl)
        simpa only [score,List.map_cons,List.sum_cons] using Nat.add_le_add_left s (weight x)
      · have hlt := score_lt x (y::ys) sorted digits (by
          intro z hz
          rcases List.mem_cons.mp hz with rfl|mem
          · exact lt
          · exact lt.trans (larger _ mem))
        exact hlt.le.trans (by simp [score])

theorem canonical_score (r : List Nat) (a u : Nat) (ha : a∈r) (hu : u.Coprime 30)
    (digits : ∀x∈r,x<30) (nd : r.Nodup)
    (least : ∀ W : List Nat, W.Perm (r.map (affine30 u a)) → r ≤ W) : compareRows u a r 0 0=false := by
  let T := r.map (affine30 u a)
  let W := T.mergeSort (fun a b=>decide (a≤b))
  have perm : W.Perm T := List.mergeSort_perm ..
  have hb := digits a ha
  have distinct : T.Nodup := by
    apply nd.map_on
    intro x hx y hy h
    have lessx := digits x hx
    have lessy := digits y hy
    have e : u*(x+(30-a)) ≡ u*(y+(30-a)) [MOD 30] := by
      rw [Nat.ModEq]
      simpa only [affine30,show x+30-a=x+(30-a) from by omega,show y+30-a=y+(30-a) from by omega] using h
    have e' := (Nat.ModEq.cancel_left_of_coprime hu.symm e).add_right_cancel' (30-a)
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt lessx,Nat.mod_eq_of_lt lessy] using e'
  have sorted : W.Pairwise (·≤·) := List.pairwise_mergeSort' _ _
  have strict := sorted.and (perm.nodup_iff.mpr distinct)
  have inc : W.Pairwise (·<·) := strict.imp (fun ⟨le,ne⟩=>Nat.lt_of_le_of_ne le ne)
  have little (z) (hz : z∈W) : z≤29 := by
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp (perm.subset hz)
    exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have s := score_le (by simpa [T] using perm.length_eq.symm) inc little (least W perm)
  have m : score W=score T := (perm.map weight).sum_eq
  rw [m] at s
  simpa [compare_eq,Nat.not_lt_of_ge s]

end FiniteModuli.Base420.Distinct.Priority

namespace FiniteModuli.Base420.Distinct.Priority
open CubeCRT420

def word : List Nat→Nat
  | [] => 0
  | x::xs => weight x ||| word xs

private theorem word_perm {xs ys : List Nat} (p : xs.Perm ys) : word xs=word ys := by
  induction p with
  | nil => rfl
  | cons a _ ih => simp [word,ih]
  | swap a b xs =>
    simp only [word]
    rw [←Nat.or_assoc,Nat.or_comm (weight b) (weight a),Nat.or_assoc]
  | trans _ _ ih jh => exact ih.trans jh

private theorem word_eq_score {xs : List Nat} (nd : xs.Nodup) (digits : ∀x∈xs,x<30) :
    word xs=score xs := by
  have sortedEq (ys : List Nat) (h : ys.Pairwise (·<·)) (less : ∀x∈ys,x<30) : word ys=score ys := by
    induction ys with
    | nil => rfl
    | cons a ys ih =>
      obtain ⟨big,sorted⟩ := List.pairwise_cons.mp h
      have bs := score_lt a ys sorted (fun x hx=> Nat.le_of_lt_succ (less x (List.mem_cons_of_mem a hx))) big
      have e := Nat.two_pow_add_eq_or_of_lt (i:=29-a) (b:=score ys) (by simpa [weight,Nat.one_shiftLeft] using bs) 1
      rw [word,ih sorted (fun x hx=>less x (List.mem_cons_of_mem a hx))]
      simpa only [score,List.map_cons,List.sum_cons,weight,Nat.one_shiftLeft,Nat.mul_one] using e.symm
  let W := xs.mergeSort (fun a b=>decide (a≤b))
  have p : W.Perm xs := List.mergeSort_perm ..
  have le : W.Pairwise (·≤·) := List.pairwise_mergeSort' _ _
  have lt := le.and (p.nodup_iff.mpr nd)
  exact (word_perm p).symm.trans ((sortedEq W (lt.imp (fun ⟨l,n⟩ => Nat.lt_of_le_of_ne l n))
    (fun x hx => digits x (p.subset hx))).trans ((p.map weight).sum_eq))

def compareBits (u a : Nat) : List Nat→Nat→Nat→Bool
  | [],x,y => x<y
  | t::ts,x,y => compareBits u a ts (x ||| weight t) (y ||| weight (affine30 u a t))

private theorem compare_bits_eq (u a : Nat) (r : List Nat) (x y : Nat) :
    compareBits u a r x y=decide ((x ||| word r)<(y ||| word (r.map (affine30 u a)))) := by
  induction r generalizing x y with
  | nil => simp [compareBits,word]
  | cons t ts ih => simp only [compareBits,ih,word,List.map_cons,Nat.or_assoc]

theorem canonical_bits (r : List Nat) (a u : Nat) (ha : a∈r) (hu : u.Coprime 30)
    (digits : ∀x∈r,x<30) (nd : r.Nodup)
    (least : ∀ W : List Nat, W.Perm (r.map (affine30 u a)) → r ≤ W) : compareBits u a r 0 0=false := by
  have h := canonical_score r a u ha hu digits nd least
  have dt : (r.map (affine30 u a)).Nodup := by
    apply nd.map_on
    intro x hx y hy eq
    have ax := digits a ha
    have de : u*(x+(30-a)) ≡ u*(y+(30-a)) [MOD 30] := by
      rw [Nat.ModEq]
      simpa only [affine30,show x+30-a=x+(30-a) from by omega,show y+30-a=y+(30-a) from by omega] using eq
    have h' := (Nat.ModEq.cancel_left_of_coprime hu.symm de).add_right_cancel' (30-a)
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt (digits x hx),Nat.mod_eq_of_lt (digits y hy)] using h'
  have bounded (x) (hx : x∈r.map (affine30 u a)) : x<30 := by
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
    exact Nat.mod_lt _ (by decide)
  simpa only [compare_bits_eq,Nat.zero_or,word_eq_score nd digits,word_eq_score dt bounded,
    compare_eq,Nat.zero_add] using h

end FiniteModuli.Base420.Distinct.Priority

namespace FiniteModuli.Base420.Distinct
open CubeCRT420

def reject (r : List Nat) (z code : Nat) : Bool :=
  if code≤72 then
    let a := r[(code-1)/8]?.getD 0
    let u := units[(code-1)%8]?.getD 0
    Priority.compareBits u a r 0 0
  else if code=94 then r.dropLast.contains z else Base420.reject r z code

private theorem physical_fast (X : List (ZMod 420)) (ad : Admitted420 X) (k z : Nat)
    (zero : 0∈(X.map coordinate30).take k)
    (canon : ∀t∈(X.map coordinate30).take k,∀u : Nat,u.Coprime 30 → ∀W : List Nat,
      W.Perm (((X.map coordinate30).take k).map (affine30 u t)) →
        (X.map coordinate30).take k ≤ W)
    (nd : ((X.map coordinate30).take k).Nodup)
    (last : z=((X.map coordinate30).take k).getLast?.getD 0) :
    ∀c, reject ((X.map coordinate30).take k) z c=false := by
  let r := (X.map coordinate30).take k
  intro c
  by_cases low : c≤72
  · change reject r z c=false
    rw [reject,if_pos low]
    let a := r[(c-1)/8]?.getD 0
    let u := units[(c-1)%8]?.getD 0
    have ha : a∈r := by
      cases e : r[(c-1)/8]? with
      | none => simpa [a,e] using zero
      | some _ => simpa [a,e] using List.mem_of_getElem? e
    have hu : u.Coprime 30 := by
      have h : ∀ i : Fin 8,(units[i.val]?.getD 0).Coprime 30 := by decide +kernel
      exact h ⟨_,Nat.mod_lt _ (by decide)⟩
    apply Priority.canonical_bits r a u ha hu _ nd (canon a ha u hu)
    intro t ht
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp (List.mem_of_mem_take ht)
    exact Nat.mod_lt _ (by decide)
  by_cases rep : c=94
  · change reject r z c=false
    rw [reject,if_neg low,if_pos rep]
    have ne : r≠[] := List.ne_nil_of_mem zero
    have rform : r=r.dropLast++[r.getLast ne] := (List.dropLast_concat_getLast ne).symm
    have nd' : r.Nodup := nd
    have nz := ((List.nodup_append.mp (rform ▸ nd')).2.2)
    have zz : z=r.getLast ne := by simpa [r,List.getLast?_eq_some_getLast ne] using last
    exact Bool.eq_false_iff.mpr (fun h => nz z (List.mem_of_elem_eq_true h) _ (by simp) zz)
  · simpa [reject,low,rep] using physical_prefix_good X ad k z zero canon c

theorem census_mem (M : List ℕ → Prop) (base : M [0])
    (grow : ∀ r z, 1≤r.length → r.length<9 → M r → r.getLast?.getD 0≤z → z<30 →
      (∀ c, reject (r++[z]) z c=false) → M (r++[z]))
    (X : List (ZMod 420)) (ad : Admitted420 X) (sorted : (X.map coordinate30).Pairwise (·≤·))
    (canon : ∀ k t,t∈(X.map coordinate30).take k → ∀u : ℕ,u.Coprime 30 → ∀W : List ℕ,
      W.Perm (((X.map coordinate30).take k).map (affine30 u t)) → (X.map coordinate30).take k≤W) (nd : (X.map coordinate30).Nodup) :
    M (X.map coordinate30) := by
  let R := X.map coordinate30
  have len : R.length=9 := by simp [R,ad.length]
  obtain ⟨tail,head⟩ := canonical_head ad sorted
  change R=0::tail at head
  have lookup (k : ℕ) : k<9 → M (R.take (k+1)) := by
    induction k with
    | zero => intro _; simpa [head,List.take_succ_cons] using base
    | succ k ih =>
      intro hk
      have h0 : k<R.length := by omega
      have h1 : k+1<R.length := by omega
      have len' := List.length_take_of_le (l:=R) (Nat.le_of_lt h1)
      have prev := List.take_succ_eq_append_getElem h0
      have step := List.take_succ_eq_append_getElem h1
      have lower := List.pairwise_iff_getElem.mp sorted k (k+1) h0 h1 (by omega)
      have bound : R[k+1]<30 := by
        obtain ⟨x,_,e⟩ := List.mem_map.mp (show R[k+1]∈R from List.getElem_mem ..)
        rw [←e]; exact Nat.mod_lt _ (by decide)
      have zero : 0∈R.take (k+1+1) := by rw [head]; simp
      rw [step]
      apply grow _ _ (by omega) (by omega) (ih (by omega)) _ bound
      · rw [←step]
        apply physical_fast X ad _ _ zero (canon _) (nd.sublist (List.take_sublist _ _))
        rw [step,List.getLast?_concat]; rfl
      · rw [prev,List.getLast?_concat]; exact lower
  simpa only [show 8+1=9 by decide,List.take_of_length_le (Nat.le_of_eq len)] using lookup 8 (by decide)

end FiniteModuli.Base420.Distinct
end

section
namespace FiniteModuli.Base420.Distinct

def AllowedPath (r : List ℕ) (low : ℕ) : List ℕ → Prop
  | [] => True
  | z::zs => low≤z ∧ z<30 ∧ (∀ c,reject (r++[z]) z c=false) ∧ AllowedPath (r++[z]) z zs

end FiniteModuli.Base420.Distinct
end

section
namespace FiniteModuli.Base420.Distinct

def digitHead (w x : Nat) := x &&& ((1 <<< w)-1)

structure Cursor where
  bits : Nat
  leaf : Nat

def children (child : Nat → Cursor → Option Cursor) (r : List Nat) :
    Nat → Nat → Cursor → Option Cursor
  | 0,_,s => some s
  | n+1,z,s =>
    let c := s.bits &&& 127
    let t := {s with bits := s.bits >>> 7}
    if c=0 then
      match child z t with
      | none => none
      | some u => children child r n (z+1) u
    else if reject (r++[z]) z c then children child r n (z+1) t else none

def walk (width limit rows : Nat) : Nat → List Nat → Nat → Cursor → Option Cursor
  | 0,r,_,s =>
    if s.leaf<limit && digitHead width (rows >>> (width*s.leaf)) == encode r then
      some {s with leaf := s.leaf+1}
    else none
  | d+1,r,low,s =>
    children (fun z t => walk width limit rows d (r++[z]) z t) r (30-low) low s

def forest (k d width limit leaves : Nat) : Nat → Nat → Cursor → Option Cursor
  | 0,_,s => some s
  | n+1,rows,s =>
    let p := digitHead (5*k) rows
    let low := (p >>> (5*(k-1))) &&& 31
    match walk width limit leaves d (readRow k p) low s with
    | none => none
    | some t => forest k d width limit leaves n (rows >>> (5*k)) t

theorem children_focus (child : Nat → Cursor → Option Cursor) (r : List Nat)
    (n low z : Nat) (s out : Cursor) (ok : children child r n low s=some out)
    (lo : low≤z) (hi : z<low+n) (good : ∀ c,reject (r++[z]) z c=false) :
    ∃ t u,child z t=some u := by
  induction n generalizing low s with
  | zero => omega
  | succ n ih =>
    let c := s.bits &&& 127
    let t := {s with bits := s.bits >>> 7}
    change (if c=0 then
      (match child low t with | none => none | some u => children child r n (low+1) u)
      else if reject (r++[low]) low c then children child r n (low+1) t else none)=some out at ok
    by_cases cz : c=0
    · cases hit : child low t with
      | none => simp [cz,hit] at ok
      | some u =>
        have rest : children child r n (low+1) u=some out := by
          simpa [cz,hit] using ok
        by_cases e : low=z
        · subst z; exact ⟨t,u,hit⟩
        · exact ih _ _ rest (by omega) (by omega)
    · by_cases yes : reject (r++[low]) low c=true
      · have rest : children child r n (low+1) t=some out := by
          simpa [cz,yes] using ok
        have ne : low≠z := by
          intro e; subst z; rw [good] at yes; contradiction
        exact ih _ _ rest (by omega) (by omega)
      · simp [cz,yes] at ok

theorem walk_hits (width limit leaves : Nat) (d : Nat) (r : List Nat) (low : Nat)
    (s out : Cursor) (ok : walk width limit leaves d r low s=some out)
    (tail : List Nat) (len : tail.length=d) (allowed : AllowedPath r low tail) :
    ∃ j<limit,digitHead width (leaves >>> (width*j))=encode (r++tail) := by
  induction tail generalizing d r low s out with
  | nil =>
    have hz : d=0 := by simpa using len.symm
    rw [hz,walk] at ok
    split at ok
    next h =>
      simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
      exact ⟨s.leaf,h.1,by simpa using h.2⟩
    next => contradiction
  | cons z zs ih =>
    change zs.length+1=d at len
    subst d
    obtain ⟨lo,hi,good,rest⟩ := allowed
    obtain ⟨t,u,h⟩ := children_focus _ r _ low z s out ok lo (by omega) good
    simpa only [List.append_assoc,List.singleton_append] using ih _ _ _ t u h rfl rest

theorem forest_focus (k d width limit leaves n rows : Nat) (s out : Cursor)
    (ok : forest k d width limit leaves n rows s=some out) (i : Nat) (hi : i<n) :
    let p := digitHead (5*k) (rows >>> (5*k*i))
    ∃ t u, walk width limit leaves d (readRow k p) ((p >>> (5*(k-1))) &&& 31) t=some u := by
  induction n generalizing i rows s with
  | zero => omega
  | succ n ih =>
    let p := digitHead (5*k) rows
    cases h : walk width limit leaves d (readRow k p) ((p >>> (5*(k-1))) &&& 31) s with
    | none =>
      simp [forest,show digitHead (5*k) rows=p from rfl,h] at ok
    | some t =>
      have rest : forest k d width limit leaves n (rows >>> (5*k)) t=some out := by
        simpa only [forest,show digitHead (5*k) rows=p from rfl,h] using ok
      cases i with
      | zero => simpa [p] using (show ∃ a b,walk width limit leaves d (readRow k p) ((p >>> (5*(k-1))) &&& 31) a=some b from ⟨s,t,h⟩)
      | succ j =>
        have next := ih _ t rest j (by omega)
        simpa [Nat.mul_succ,Nat.add_comm (5*k*j) (5*k),← Nat.shiftRight_add] using next

end FiniteModuli.Base420.Distinct
end

section
namespace FiniteModuli.Base420.Distinct
open CubeCRT420

theorem path_append_iff (r xs ys : List ℕ) :
    AllowedPath r (r.getLast?.getD 0) (xs++ys) ↔ AllowedPath r (r.getLast?.getD 0) xs ∧
      AllowedPath (r++xs) ((r++xs).getLast?.getD 0) ys := by
  induction xs generalizing r with
  | nil => simp [AllowedPath]
  | cons x xs ih =>
    have h := ih (r++[x])
    simp only [List.getLast?_concat,Option.getD_some,List.append_assoc,List.singleton_append] at h
    simp only [List.cons_append,AllowedPath,h]
    tauto

theorem staged_census (M : ℕ → List ℕ → Prop) (seed : M 1 [0])
    (advance : ∀ k d, ((k=1 ∧ d=2) ∨ (k=3 ∧ d=3) ∨ (k=6 ∧ d=3)) →
      ∀ r zs, r.length=k → zs.length=d → M k r → AllowedPath r (r.getLast?.getD 0) zs →
      M (k+d) (r++zs))
    (X : List (ZMod 420)) (ad : Admitted420 X) (sorted : (X.map coordinate30).Pairwise (·≤·))
    (canon : ∀ k t,t∈(X.map coordinate30).take k → ∀u : ℕ,u.Coprime 30 → ∀W : List ℕ,
      W.Perm (((X.map coordinate30).take k).map (affine30 u t)) → (X.map coordinate30).take k≤W) (nd : (X.map coordinate30).Nodup) :
    M 9 (X.map coordinate30) := by
  let Reach (r : List ℕ) := ∃ zs, r=[0]++zs ∧ AllowedPath [0] 0 zs
  have base : Reach [0] := ⟨[],rfl,trivial⟩
  have grow (r : List ℕ) (z : ℕ) (_ : 1≤r.length) (_ : r.length<9) (reach : Reach r)
      (lo : r.getLast?.getD 0≤z) (hi : z<30) (ok : ∀c,reject (r++[z]) z c=false) :
      Reach (r++[z]) := by
    obtain ⟨zs,e,path⟩ := reach
    subst r
    refine ⟨zs++[z],List.append_assoc _ _ _,(path_append_iff [0] zs [z]).mpr ⟨path,?_⟩⟩
    exact ⟨lo,hi,ok,trivial⟩
  obtain ⟨zs,e,path⟩ := census_mem Reach base grow X ad sorted canon nd
  have len : zs.length=8 := by
    have h := congrArg List.length e
    simp only [List.length_map,ad.length,List.length_append,List.length_cons,List.length_nil] at h
    omega
  let a := zs.take 2
  let b := (zs.drop 2).take 3
  let c := (zs.drop 2).drop 3
  have lens : a.length=2 ∧ b.length=3 ∧ c.length=3 := by simp [a,b,c,len]
  have split : a++(b++c)=zs := by simp only [a,b,c,List.take_append_drop]
  have allp : AllowedPath [0] 0 (a++(b++c)) := split ▸ path
  obtain ⟨p1,p2⟩ := (path_append_iff [0] a (b++c)).mp allp
  obtain ⟨p2,p3⟩ := (path_append_iff ([0]++a) b c).mp p2
  have m3 := advance 1 2 (.inl ⟨rfl,rfl⟩) [0] a rfl lens.1 seed p1
  have m6 := advance 3 3 (.inr (.inl ⟨rfl,rfl⟩)) ([0]++a) b (by simp [lens.1]) lens.2.1 m3 p2
  have m9 := advance 6 3 (.inr (.inr ⟨rfl,rfl⟩)) (([0]++a)++b) c (by simp [lens.1,lens.2.1]) lens.2.2 m6 p3
  change M 9 ((([0]++a)++b)++c) at m9
  rw [List.append_assoc,List.append_assoc,split,←e] at m9
  exact m9

end FiniteModuli.Base420.Distinct
end

section
namespace FiniteModuli.Base420
private def distinctLookup (pages : Array Nat) (w mask i : Nat) := ((pages[i/32]?.getD 0) >>> (w*(i%32))) &&& mask
private def distinct1DB : Array Nat := #[
0x0]
private def distinct1D := distinctLookup distinct1DB 5 31
def distinct1 (i : Nat) := distinct1D i
private def distinct3DB : Array Nat := #[
0x51406180f2814503c6048c06181820284040806100a2010407840c081610282048408080e101820284040806100820]
private def distinct3D := distinctLookup distinct3DB 15 32767
def distinct3 (i : Nat) := distinct3D i
private def distinct6IB : Array Nat := #[
0x130012001180110010800f800e800e000d800c800c000b800b000a80098009000880080007800680060005800500040003800300028002000180010000800000,
0xc810c010b810b010a810981090108810801070106010581048103810301020101810101008100013c803480340033802a002380230020801900188018001380,
0x22012181210120811f811e811e011b811a811a01198119011881180117811701168115811501140113811301120111811101108110010f810e810e010d810d01,
0x3881378136813601358135013481340133813301328131813101308130012d812d012c812c012b812b012a812a01298128012701258124812401238123012281,
0x5d015c815c015801578157015681558154815301520151815101508150014f014c014a814a01498149014881478145814481438141813d013a813a0139813901,
0x7b017a817901758175017481738172017181710170816f816d816d016c016b016a016781670166816601638163016281620161816101608160015f815f015d81,
0x1c021b821b021a821a0219021882180217821702160215821502138213021182110210820e820e020d820c020b820b020a8283018201808180017e017c017b81,
0x3502348234023382330232823102308230022e022d822d022c022b022a822a02290227822702258225022482240223822302228222022182210220021f821e02,
0x56025582550254825302518250824f824f024c824c024b824a024982458242024182410240023e823d823d023c823c023b823a02398239023882378236823602,
0x710270026f826f026c826c02680267826702668266026582650264826302628262026102608260025f825e025d825d025c825c025b025a825a02578257025682,
0x3303328330832e032c832b032a83298329032703258325032483238322832183208320031f8380027e027d827b827b0279027882778275827502740273827182,
0x5783568355835503548353034f034e834c03498348834803478345834483440343834183408340033e033d033c833c0339833883378336833583348334033383,
0x378436843604358434843404330432847a8378037483740373836f836c036b036a836a0367036603628361836103608360035f835f035d835c835b835b035a83,
0x53054f054c0547854505448544053d053785368536053585348533853305328573846f846b0466046104608460045f845f044f044c844c04478444843e843d04,
0x4c086a07610760075f875f075b875a875587548753074f074c074b874787458744874407438765865b064b86450673856b0566056105608560055f055a055585,
0x198a188a180a170a168a158a150a148a140a138a130a128a120a118a110a108a100a0f8a0e8a0e0a0d8a0d0a0c8a0c0a0b8a0b0a0a8a0a0a5f0953095f085308,
0x340a330a328a300a2f8a2f0a2e8a2e0a2d0a2c8a2b8a2b0a2a8a2a0a298a290a288a270a268a258a238a228a210a208a1f8a1f0a1e0a1d0a1c8a1b8a1b0a1a0a,
0x150b148b0f0b0e8b0e0b0d8b0d0b0c0b0b8b0b0b0a8b5f0a5a0a598a588a4d8a4d0a4c0a4b8a478a470a460a458a448a440a430a388a378a370a360a358a348a,
0x288b280b278b270b268b260b258b250b248b230b228b218b210b208b200b1f8b1f0b1e8b1e0b1d8b1d0b1c8b1b8b1b0b1a0b190b188b180b170b168b160b158b,
0x3f0b3d8b3d0b3c8b3b8b3b0b3a8b390b380b378b370b368b360b348b340b338b330b328b320b318b310b308b300b2f8b2f0b2e0b2d0b2c0b2b8b2b0b298b290b,
0x588b580b578b560b550b548b540b528b520b518b508b4f8b4f0b4e8b4e0b4d8b4c0b4b8b4b0b4a0b490b470b450b440b430b428b420b418b410b408b400b3f8b,
0x730b720b710b708b700b6f0b6e8b690b688b680b678b668b660b658b648b638b628b620b610b608b5f8b5e8b5e0b5d8b5d0b5c8b5c0b5b8b5b0b5a8b5a0b590b,
0x190c188c180c158c150c838b830b828b820b818b810b808b800b7f0b7e8b7e0b7d8b7d0b7c8b7b0b798b790b788b780b778b770b768b760b758b750b748b740b,
0x2f0c2e8c2e0c2d0c2c8c2b8c2b0c2a0c298c290c288c280c278c270c268c260c250c248c238c228c218c210c208c200c1f8c1f0c1e8c1e0c1b8c1b0c1a0c198c,
0x460c458c448c440c438c430c420c408c3f8c3e0c3d0c3c8c3b8c3b0c3a8c3a0c390c378c370c368c360c358c348c340c330c328c320c318c310c308c300c2f8c,
0x5d8c5d0c5c8c5c0c5b8c5b0c5a8c5a0c598c590c588c578c568c550c548c530c528c520c518c508c500c4f8c4e8c4d8c4c0c4b8c4a8c4a0c498c488c478c470c,
0x760c758c750c748c738c730c728c720c708c6f0c6e0c6d0c6c8c6c0c6b0c6a8c6a0c688c668c660c658c648c638c630c628c618c610c608c5f8c5f0c5e8c5e0c,
0x2c8d2c0d2b0d2a0d298d290d288d280d250d238d228d208d200d1f8d830c828c810c808c800c7f0c7e0c7d8c7c8c7c0c7b8c7a8c7a0c798c790c780c778c770c,
0x490d478d458d450d448d440d430d420d3f8d3e0d3d8d3c8d3b8d3b0d3a8d3a0d390d378d370d360d358d348d340d330d328d318d310d300d2f8d2e8d2e0d2d0d,
0x688d678d660d658d648d640d630d628d610d608d5f8d5f0d5e8d5e0d5d0d5c8d5b0d5a0d598d590d588d520d518d508d4f0d4e8d4d8d4d0d4c0d4b8d4a8d4a0d,
0x3b8e3b0e3a8e390e358e348e330e328e318e300e298e290e820d810d808d7c8d7b0d7a8d798d790d788d780d770d728d720d710d708d6e0d6d8d6c8d6a8d690d,
0x328f7f0e7e0e7d8e7a0e790e778e6e0e6d0e6c8e6b8e6a8e638e628e620e608e5f0e580e560e520e4f8e4e8e4c0e4a8e498e458e430e428e418e400e3f8e3e0e,
0x5c8f5c0f5b0f5a0f598f590f588f580f568f560f540f528f498f470f458f448f440f420f408f3f8f3e0f3d0f3c8f3b0f3a8f390f378f370f360f358f348f340f,
0x788f780f778f770f728f720f710f708f700f6f0f6e0f6d8f6d0f6c0f6a8f698f688f678f668f660f658f648f640f630f628f620f618f5f8f5f0f5e0f5d8f5d0f,
0x5a905a1059905890521050904f104e904d904d104c104b904a904a104910479047104590441043103c90830f820f808f800f7f8f7e0f7d0f7c8f7a8f7a0f798f,
0x5b1159915891519150114f914e914d114c114b914a11471144117d907a1078907710751072106e106c906a9063906310621060905f105e905e105d105c105b10,
0x6e126d926c926c126a9269126892679266125e925e125d125c925b12599259125812521251924e924b928091799178116a9163116291619160915f115e115c91,
0x779375137113709370136f136e136d936c136a9363936313621360935f935f135e935e135d135c135b135a935a13599358935813821280927f92799278127712,
0x6e956d156c956b956a956a156995689567956695649564156395631562956215619560955f955f15801463946194821380937f937e937d937d13799378937813,
0x7996791678967816711670966f166d166c966c166a96699683158215819580157e957d957d157995791578957815779576157515731572157115709570156f15,
0x82197d997d19789978197799751980187e187d987918789878187798759871187098701882177e977d977217711770176c976b97831682168196809680167f96,
0x369e361e349e341e301e2f9e2d1e2b1e291e289e271e249e1f9e1f1e831d831c821c819c809c831b821b819b809b801b7f9b7e9b7e1b7d9b7d1b821a7d9a789a,
0x3d1f3c9f3c1f399f391f379f369f359f349f341f321f311f301f2f9f2e9f2d1f2c9f2b1f2a9f291f289f271f249f239f229f219f1f9f5f9e5a9e5a1e589e391e,
0x7b1f759f751f749f739f719f709f6e9f6d1f6c1f6a1f631f629f621f619f611f601f5f9f5f1f5e1f5d1f599f589f579f569f559f549f541f531f529f419f409f,
0x62a160215f2157a154a1532136a135a134a12aa180a07c207b207aa0752073a0712070a0392037a036a0362031202fa02d202ca023a0821f819f809f801f7b9f,
0x532481a37ba37b23752373a371236ea36d2362a36223612360235fa35f235d235a2358a341a33d237fa2712270a2572256a2542240a23c22392236226d216a21,
0x7529802871a870a881a780277fa77ba77b27752773a771276ea76d276c2763265fa681a580257fa574a571a570a56ea562a5622561a560255fa5802462a461a4,
0x4dad4bad41ad412d3dad3cad3bad392d36ad342d332d602c5b2c5aac592c58ac412c3fac3f2c3d2c3cac39ac392c372c36ac34ac342c332c322c81ab7b2a8029,
0x5db05d305b305ab05a3058b041b041303cb078af712f6f2f5d2f5b2f5a2f412f40af3faf3caf362f342f7e2e7dae75ae752e75ad752d67ad5d2d5aad592d50ad,
0x40b53fb53cb575347133703378b2753271326eb267b266b264b262b2603278b175b166b15db15d315c315b315ab15931793075b0753071306eb062b062306030,
0x533e5a3d593c4bbc73bb4dbb4bbb773a6aba60b96c386ab860b85f386ab75b37473778b677366236613660b65d365b3658b647b6473644b6783570b56f355b35,
0x38c337c336c335c334c333c3604255c254c253c248c247c246c245c244c243c239c238c237c236c235c234c233c232c223c222c221c220c21fc26f415b406f3f,
0x45cc444c73cb7aca75c96c496b4956c953c849c848c846c845c843c854c757c654c636c633c655c573c456c455c454c448c447c446c443c474c36c4356c354c3,
0x754f6ace6c4d59cd5ccc5b4c59cc474c]
private def distinct6I := distinctLookup distinct6IB 16 65535
private def distinct6PB : Array Nat := #[
0x31025207030dc61a8c34186630c86188c30185e30b86168c2c185630a86148c28184e30986128c24185820ac41508291050209c41308251048208c41,
0x5242c405a70ace151c30305e60b0c15982a305260cca18942f285650a8a149428284e5098a1b1034206640c8818102f205c40ac81510292050409c81,
0x7a8af30d861a4c36285230986120c251448289841288241046209e90ad21]
private def distinct6P := distinctLookup distinct6PB 15 32767
private def distinct6SB : Array Nat := #[
0x91a26819e6719a66196651926418e6e1765d1725b96c5a968599625815e5715a55954549505394c5,
0x52128e1f67d1f27c1ee7b1ea7a1e6791e2781de771da761d6751d2741f86d9b46c9b06b1aa6a1a66,
0xc26e9b26a9a266992629825e9725a96256952788da348ca2e8b22a8a226892228821e8721a862168,
0xaae8b9ae4b8ae0b7adcb6ad8be2b6ad2b2ac2aeab2aaaa2a6a92a2a829ea729aa6296ae2769d2729,
0xbb6cdab68d9b64d8b60d7b5cde336cd332cc32ecb32aca326c9322c831ec731ace2f6bd2f2bc2eeb,
0x9c250e3f6fd3f2fc3eefb3eafa3e6f93e2f83f8ed3b2ec3aeeb3aaea3a6e93a0e7bb8ddb74dcb70d,
0xb4eb3a4f92dcb52ccb12bcad2aca929cb91dc751cc711bc6d1ac6919c651e4370d4330c42d0ac290,
0xce397ddf57cdf17e5b76d5b36c5b95dd755cd715bd6d5e5374d5334c52f4b52b4e4f73d4f33c4ef3,
0xe6b7ae6779d6798de358]
private def distinct6S := distinctLookup distinct6SB 10 1023
def distinct6 (i : Nat) : Nat :=
  let s := distinct6I i
  (((distinct6P (s &&& 127)) <<< 5) ||| ((distinct6S (s >>> 7)) <<< 20)) &&& 1073741823
private def distinctRowIB : Array Nat := #[
0x2401118088a0439021b810d0086004d5016a00968049402480123008e4047002370110808380416020a010480820040e02060102808100406020201008080004dc003b00,
0x1d818e40c6e0634031801dc00ad8056402b1814c00a5e05260291014840a40051c026f8136409aa04cd0266012f0097604b702318117008b40459022c011540898044b02,
0x68825d40ee0076f03b201cdc0e60072e039301c940e44071c037181b7c0dbc06d9036c01b540d9a06bc035b819880cb8065b032d019640caa064c0325019200c8c064503,
0x9802cb8165a0b26059282c9016440b21059002c7c163c0b1c057182b8815bc0adc056d82b6815b20ad8056b82b5415a80ad3056902b44159a0abc055d02ae4156e0b6904,
0xb803dbc1e6e0f35079803cb81e5a0f26079283c881f160d8a069b834d41a600d2f06968362c16ea0b7405b802dbc16dc0b6b05b502da416c80b6205b082cdc166a0b3405,
0x25059202c8c16440b1d858e82c7216370b17058b02c5216250bc68562c2b1a138a09c68462c2314117508ba045c022de116e08b5845a822c8116208b0846341f160f7507,
0xa805cdc2e60172e0b9305c942e44171a0b8c05c542dc616df0b6f05b642db016d50b5505a902d4416900b4705a302cca16630b31059702cb6165a0b29859442c9c164c0b,
0x5e062ec316e18aa0c548629c314c18a50c520628c314418a00c4b86258312a18920c480623c311c188d0c4606224310218800c3f861f8331a17750bb805dbc2eb217520b,
0x98064bc325c192c0c9306494324619220c9086470323419190c8c06458322a19130c718638431c018df0c6f0637431b818db0c6d0636431b018d60c6a86350319a18cc0c,
0x6f06b6435b01ad50dc906620330e19860cba865c832e219700cb7865b432c819590cac0655432a819530ca90654432a0194e0ca386518328a19370c9b064cc326419310c,
0x9707cb03e4c1f250f9107cc03a5e1d920dc606e20370e1b860dac86d6036a41b510da806cdc366c1b330d9906cc436601b2f0d9706cb036341b190d8c06c5435c61adf0d,
0xb788e484318218810c38861842e4217110b8085bc42da216410b18856042aa215410a98854842a2215010a70851c428c214510c407e183ee01f6f0f9b87ccc3e621f300f,
0x978adc052c6295214a88a4c0525e292614910a4845240291c148d0a464522a28df14660a2ec516e28a414518a240511e288c14c909e204b0c259211c608e20470c237011,
0xa90c5406260312e18930c4946244311c188d0c460622a30df186f0c36461b030d518668c2f0616e30a418510c240611c308c18b80bd905ec62f5217a88bcc05a5e2d3015,
0xa80ecd876683b321d988ecc0765e3b2e1d968ecb076343b191d8c0ec5475be3ade1d6c8eb6075aa3b701cb78e59072a439501c980dcb86e60353019970cdc062de316418,
0xac1055082a6415120a810538828e414620a2906187ede3f311f980fcb87e5a3f2c1f930fc947e443f8a1ec38f4d07a603d2f1ec90ee3077143b871dc30ed6076a43b511d,
0xc6136289b0e4d8626ac135449aa04d2e25c9126188f14458722c910e30870e438621b790e488318418a20c39061882e2416f20b7105b482d2416720b19058882c2416020,
0x9298488c1bc60d8306a981c0c0c4605b302d18128c09060463021180fcc072603730c917e48bb0c5b8a2cc396648af1857872bc315dbcaf0c556f2ac514e48a3184f9226,
0x971bdbcda5c6d2536911b360d9aa6cb736b19ac88d6386acc355b9adbcd25c692a34929a488d1b0676f329719494ca4464db326d19360c9aa64d4328218dbcc25c612a30,
0x6f20b6105aa836f40a8204b8fe5c7d6f3da81ecb8f64a7b223d8c1ec54f5bc7ad83d6a9ea88f51c7a8c3db79e5bceedc77623bb09ddbcea5c752d3a929d488ea5a736f38,
0xfa2079103a881c440da206910328818440ba2059102a88144409a2049102288104407a20351018896d43a721d190e8a872e4296214950a448550419720cb10630831541,
0x272293114928a484522228d114608a29451322c5111f088f344792239511c88855442a22149109c884d44242211d108a88444421a2101107c883d441e2208d1044882044,
0x19a30c918548c2946142309d184c8d5245a822cdd166a8b30459722c6916308b154566a2af1156e8aaa455222a89152e8a95454922a41151c8a8c4544a298d14c28a5345,
0x4c2325d192a8c9246482323d191c8c8d46462322919128c82463ea31f118f68c7a463ca31e118c28c60462f2317518ac8c55462a23141189e8c4e4626a30d9186a8c3446,
0x68a3341199e8ccb46652332519908cc746632331119868cc14660232f119768cb9465c232dd196a8cb24658a32c1195e8cae4656a32ad194a8ca346502327d19348c9946,
0x99a34c91a628d2d4696234851a408d1d468e234691a328d18468ba34591a2a8d0f4683a34191a048d01467e233e919f28cf8467aa33d119e68ce946742339519c88cd246,
0x4523a251d108e874742a3a111d068e82473ea39f11cf68e7a473ca39e11f0e8d8346c0a35a11ace8d6346b02357d1abc8d5c46aaa354d1aa28d4f46a7235351a948d3446,
0x5e23ae51d708eb7475b23ad51d668eb24758a3ab91d5a8eab4753a3a991d488ea3475023a7d1d388e9b474d23a651d308e97474b23a4d1d248e91474823a351d188e8b47,
0x9423c851e3a8f1c478da3c691e2e8f16478aa3c511e1e8f02477e23be11dee8ef5477923ba51dca8ee44768a3b411d9a8ecb476523b251d8e8ec6476223b0d1d828ec047,
0x72a4391219a90c9486424315217890bb485ba42d9216690b24857242ad230e8f6747b223d811ebe8f5647aa23d491e9e8f4e47a6a3d291e928f33479823cb51e588f2947,
0xa4a4521226c91324898a44c1225e912e4896244ad225091214890244712236911a488ca4461222c9115488a24425220a9104487ea43f121f290f8487ba43d121e690e848,
0x8e24c6d261e930e4982a4c11260292fd497e24be125d292e84972a4e492318918748c3245fd22f2917848bb2458d22bc915a48ac2454d22a2915048a7245352298914b48,
0xae25d612eac97544ba9a5d452ea0974e4ba625d292e9297834ab3a55792ab895564aa7a55292a3a95174a8b2560126ec935e49ad24cd12664932c4995a4ca12642932049,
0x15a80a94052a0285013282313c9c9e484f22278a53c4a9f874ec32760136ec9b924cc62661d330c99834cbfa65e532f099764cc925e1d2f0c97834bc025d9d2ec0975e4b,
0x58a82b54158a0ab5054282994146a0a15050282794138a096504928245411ea08c5044a81f140f2a06150302817940baa057502aa815140a0a04e5026a80d94064a03150,
0xaea85714298a14a5099284b14240a11d508e2843d421ca1075083284114204a101507e283ed41f4a0f9507c283c941d0a0e55072283454186a0c2505fa82ed416aa0b250,
0x74a8b954598a2c3516028afd457aa2b6515a28ac94562a2ae5156a8aad454ca2a35150a8a81452ca292514628a2d4512a27c513da89e944f2a38750c02859d42c0a15e50,
0x7c29bd94de6a6e95372a9b914eeca54c52a4294bd4a56a519528aa94514998a4bb525ba9575469ea32d519628ca54650a31e518da8c5d462aa314518128bf145f6a2f851,
0x5bacd3d625ab117588aac2dd6124b08c5844ac1ed60f2b17657bbab57556b8ab4f55a52ad7552b8a91e5495a9c814e3ca71b538ca9c554e28a707538229bf14df6a6f953,
0xae2f5257a86bd425e8f2f4757a2cbd125e8f2ec75762cbafb5d7d2ebd175d2bae85d72aeb917658b9165caeadd296e92b7445ba12db396d84b6be5b50ada516d22b74f5a,
0x57331d998eacc746637b31b598d8cc6b66323317d98bccc546621b31059880cc3e6619b30bd9a54ca756537b2d099284c715627c3139589c8c515618a30add86b8c1435f,
0x37349b1a4d6d26a6934b49a1a4ced2666920348f9a46cd2336919348bda45ad2246973344099dfccef8673633df59a16cd0366813340199f8ccf86678b33b99990ccb266,
0x9d34c41a61ed30e698234c09a602d2fd697e34beda5e2d2f0697734bb5a5a4d2d1696434b1da588d2c2696034ac9a562d2ae6956b4a1da4eed276693a349cda4e4d27169,
0x87b5411aa04d4fc6a7db53a5a9cad4d26a68b532da990d4c76a62b530da984d4b96a5ab52cda964d4b16a57352b5a956d4876ac1b4e01a6d4d36969a0b4cf9a67ad33b69,
0x74b639db1ccd8e56cc1b5d05ae7cd73d6b94b5c3dae08d7026b78b5bc1addcd6e96b7335b45ad90d6c76b5cb5ad9ad64d6b16b5735aadaf06d5776ab4b54a5aa3cd5106a,
0x9db6ce9b66adb2d6d94b6c85b63cdb8b6cc53660db2f2d9776cb5365a5b26ad92d6c94b649db242d91e6c883643db212d9086c83b6411b204d8ff6c7eb63f1b1f6d8ec6c,
0x77b93b9c9d2e4e6724f3921dc90ae51e718138bedc53ae2867142b8e29c314df836fbcb7dddbed2df776eb53762db714db836dc036de5b6eedb6a6db4b6d05b67cdb3d6d,
0x9d3a4e5d270e929748f3a46dd306e70f738239c09cde2e6ee73c1b9601cafee57e72beb9501ca7ce53c7295394a5ca1ee50e7286b9431ca08e503728139405ca00e4f172,
0xbf3b5f1dad2ed6676b2bb579dabaed5b76b53ad75d71ce98374c13a601d2fee97e74be3a5edd2d2e96674b2ba579d2bae95c74adba505d280e93f749f3a4f5d278e93b74,
0x9e3f4a9fa52fd8f7dc1bedf9f6f8fb297d87bec31f614fb047d813ec01f5ccfb047cc83ddd1eed2f7107a813d3ede9d2f5837987bcc11e604f38e78c83be0ddef8ef8376,
0xc5c260e12fd097c84bbc25d212cb095d84adc24d6125b091e84c1c1cfa0e09059281c8c0e46030b017e80bec0609ff24fd917ec2bf60dfb00fd7f7ebf3f5f5fa80fd3e7e,
0x734739639c91d798daf46d3236111b048d7fc6bf235f11af78d7b46bca371f19928bc7c5e3a2ef9158f89bf44da626cd136589adc4d76231f0f8a87be435761721098f84,
0xbcc8d4a4299214890bcc7d7a3ea51f518fa647d223e7d1f2f8f95c7c9e3e371f198f8ac7c523ef31d528e984749e3a431d1b8e8d474563a091cf88e7bc73ce39d71ce78e,
0xc1cad2a56532b1b958d4ac52561f2b0495814abe255ef2af595794ab4655912ac795624ab0255792ab9955b4aad655672ab29558caaba555b2a8b9544cad2e512f277992,
0x80cbbda5de92ef29775cbba25dcd2ee497644baee5d652eae97a64b4ca5a632d2b96954b4a25a332d18968a4b4125a032cf29675cb3a259cd2ce4965b4b2ba59172c8296,
0xa5ccd2a6693332b9994ccc6e6633338198c04c57a6257312998944c46e621f310598824c40a620130fc987c4c3b261d730e998734c39662a72f49978c4bc5a5e232f0497,
0xa44ecc276353b159d7bcebae75c93ac89d5e4eaee75673ab29d574ee02730137809abfcd5da6ab935549aa9cd5326a97358599c1ccdfe66f3335e99ac4cd5a66ab334c99,
0x825264a8f0b4780a3bfd1d2e8e63452ba295514a28a314514a29b50bae85d54357a0a95052282533f1b9f8bcfc527f093d359e884f4127a053cf89e734f3967af33b529d,
0xbfd6deab6ed5b7aacaf55dfeaaa55581a9afd4d7aa257511ba8c453e4a9b114d86a6ac535569aa74d52a6a75357a96a54b49a5a452cc696614b2ea58d52c62962d4b15a5,
0x825a40ad1fb68fbb47c5a43ecd65674cb29f59412c9ed64f2b278d93bac99164b2b257593eec58f62c2b16058acac56362aeb156d8aa2c5436388b0c457e06bb115b81ad,
0xa65e4aef299773ebb825d60ee6d37377b8b4dc43ee2097102b87e5c3eee2a56f15b787dbbaeded36d4cb6c1dae02d6d36b4cb5a0dacfad6776b3ab5c1da57ad2bb690fb4,
0x7de85c73f139d73cdb7e6dbb368d9925cba3654972a319513cac7e4e3f22f98f5dc6bfe2dfb12fd8783c2b4e0d7b06b78354c0a66052702997f19bf75df5a6f7077969bc]
private def distinctRowI := distinctLookup distinctRowIB 17 131071
private def distinctRowPB : Array Nat := #[
0x728820b5441058a2083041041720820b504105882082a4104181c820b4e4105872082a39041b18820d0c4106462083031041718820b4c4105862082a31041418820d0a4106652083029041714820b4a41054520829290414148209ca4104c52082628c41,
0x720c20b106105483083071441828a20b945105aa2883041441720a20a905105472882e31441598a20a8c5105262882831441b48820da04106902083381041940820c1c41060d2083661041930820c184105cc2083651041a28820cd441064a2083051041,
0x824830bd24185a920c2c49061524830c1041858820c2a4106199c830c8e41860720c2f3906169c830b0e41854720c293906141c830d4c41866620c3231061818830bcc4185a620c2c31061518830a4c41850620c2731061828c20b9461058a3083041841,
0x82ca30bd65185ab28c2c594617a8a30b5451858a28c35494619a4a30c5251860928c2f49461624a30ad251854928c353946189ca30c0e5185e728c2d3946159ca30a8e51852728c2b31461518a30a4c51850628c30510617a8830b5441858a20c3249061,
0x7a8c30b5461858a30c3349861924c30c126185e930c2d49861624c30ad261854930c3041861520c30c8e61862730c303986179cc30a8e61852730c3389461abca30cde51862f28c3079461ab4a30cda51860d28c2f694617b0a30b585186ab28c3159461,
0x7ad230b1691862f38c2f69c617ace30b567185ea38c2d51c61628e30c527185e938c2d49c61624e30ad271854938c3591861ac0c30ce061865030c32798618bcc30c1e61860d30c2f69861930c30c186185ec30c2d6186182cc30bd661858b30c3051861,
0xd51ca1838c40d1462060a3103041881720c40a9062067178c357b4619bda30c1ed1860f58c2f6ac619c5230cde91862f48c2f62461]
private def distinctRowP := distinctLookup distinctRowPB 25 33554431
private def distinctRowSB : Array Nat := #[
0xb4d359a7924ee49b4935927904ee09b4133826504ede9b3d357a66f4c9e983d347266a4c949d591aa22d447208d411682290459c8839165228a44148,
0xa3d537aa4f541eae395a72ace551ca839596ab0d559aaab5536aa4d541aa7b55c62b6c5698acb15862acc5558a9b15262a0c53d8add93baa7544ee69,
0xdd559aab155728ad5156a2b9356e6accd589aad35566ae495b92b525664ac495692ab25720adc15a82b3055a0aac15482a7054a0adbd5a7ab2f555ea,
0xb39907338d66dacb35956b20d63dacde57baaf555e6abdc5798aeb15ea0bac17b7af4f5e5ebabd717af6d5e5abab56f6af9a56f2ae595ab2b36562ca,
0xe559bab335662ace4d9b9b2d36566ce499b933526664cc4996932b26720cdc19a8331065a0cac19383250671ecdbd997b2af64dec93d907b38e669cc,
0xdc9b8936d26f20ddc1ba837306e20db41b5836706ca0de3dbb7b72f6e1edb3db57b66f6c9ed83dbcd337a66f2ce619bc3358672ccdd99ab3336662cc,
0xe59dab3b167728ed51d6a3b9076a0ecc1d883ad07520ee69bccb7796f30dde1b9c37966eecdcd9b8b37956eeadcd5b8ab6d56f26ddcdb99b6d36d66d,
0xb55f9a3f937ee6fccdf89bed37d66fe49fb93f327e24fb49f593f717e62fbc5f58be717f20fdc1fa83f307e20fb41f583e707ca0fe69dccbb9876b0e,
0xd4e199c31385a70ace1c9437286a50cca18942d285650a4a139437a7f32fde5fbc3f587eeefd5df9bbf967eecfcd9f8b3f957eeafd55f9abf157deaf,
0xcde3bac7358deb1dce399c6f38d671e6a1bd439986f30e621bc4358872d0dda1ab4336862d0dd61aac335862b0b561ca435486690c5216a439386e70,
0xe567bacf359e2b3bd676acf9a96f52e665bccb9896f12d625cb4b7696ad2cda58b4b9596eb2d5659acb1595ab2e525aa4ad496672c4e559cb798eef1,
0xd62bbbd757ae6f5c5ebcb5776aead5cdab8b579aa7334d669cc5358a72d4d5a99b5316a7373e6a7cccf799f313de27bbcf379f2d3dda7ab4f369e2d3,
0x1bd637abf337de6fbc5f9ab6f56e66dbcdb59b7316de2dac5b7aaf335de6bacd798aef15]
private def distinctRowS := distinctLookup distinctRowSB 15 32767
def distinctRow (i : Nat) : Nat :=
  let s := distinctRowI i
  (((distinctRowP (s &&& 255)) <<< 5) ||| ((distinctRowS (s >>> 8)) <<< 30)) &&& 35184372088831
end FiniteModuli.Base420
end

section
namespace FiniteModuli.Base420.Distinct

def frontRow (k i : Nat) : Nat :=
  (if k=1 then distinct1 i else if k=3 then distinct3 i else if k=6 then distinct6 i else if k=9 then distinctRow i else 0)%2^(5*k)

def frontSlice (k start : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => frontRow k start ||| (frontSlice k (start+1) n <<< (5*k))

theorem front_slice_get (k start count i : Nat) (hi : i<count) :
    ((frontSlice k start count >>> (5*k*i)) &&& ((1 <<< (5*k))-1)) = frontRow k (start+i) := by
  induction count generalizing start i with
  | zero => omega
  | succ n ih =>
    change (((frontRow k start ||| (frontSlice k (start+1) n <<< (5*k))) >>> (5*k*i)) &&& _)=_
    have bound : frontRow k start < 2^(5*k) := Nat.mod_lt _ (Nat.two_pow_pos _)
    cases i with
    | zero =>
      apply Nat.eq_of_testBit_eq
      intro j
      simp only [Nat.mul_zero,Nat.shiftRight_zero,Nat.add_zero,Nat.testBit_and,Nat.testBit_or,
        Nat.testBit_shiftLeft,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one]
      by_cases h : j<5*k
      · simp [h,show ¬j≥5*k by omega]
      · simp [h,Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bound
          (Nat.pow_le_pow_right (by decide) (by omega : 5*k≤j)))]
    | succ i =>
      rw [← show start+1+i=start+(i+1) by omega,←ih (start+1) i (by omega)]
      apply Nat.eq_of_testBit_eq
      intro j
      have h : 5*k≤5*k*(i+1)+j := by rw [Nat.mul_succ]; omega
      have zero := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bound (Nat.pow_le_pow_right (by decide) h))
      simp [Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftRight,Nat.testBit_shiftLeft,zero,h,
        show 5*k*(i+1)+j-5*k=5*k*i+j by rw [Nat.mul_succ]; omega]



def frontCount : Nat → Nat
  | 1 => 1
  | 3 => 25
  | 6 => 1704
  | 9 => 1984
  | _ => 0

def Certified (k d start size : Nat) : Prop :=
  ∃ off count tape, off+count ≤ frontCount (k+d) ∧
    (forest k d (5*(k+d)) count (frontSlice (k+d) off count) size
      (frontSlice k start size) ⟨tape,0⟩).isSome=true

def Covers (k d : Nat) : List Nat → Nat → Prop
  | [],offset => frontCount k≤offset
  | n::ns,offset => Certified k d offset n ∧ Covers k d ns (offset+n)

theorem covers_get (k d : Nat) (ns : List Nat) (start i : Nat)
    (h : Covers k d ns start) (lo : start ≤ i) (hi : i<frontCount k) :
    ∃ a n, a ≤ i ∧ i<a+n ∧ Certified k d a n := by
  induction ns generalizing start with
  | nil => change frontCount k ≤ start at h; omega
  | cons n ns ih =>
    obtain ⟨head,rest⟩ := h
    by_cases cut : i<start+n
    · exact ⟨start,n,lo,cut,head⟩
    · exact ih (start+n) rest (by omega)

def RowMember (k : Nat) (r : List Nat) : Prop :=
  (∃ i<frontCount k,frontRow k i=encode r) ∧ ∀a∈r,a<32

private theorem path_bounded (r : List Nat) (low : Nat) (zs : List Nat)
    (h : AllowedPath r low zs) : ∀a∈zs,a<32 := by
  induction zs generalizing r low with
  | nil => simp
  | cons z zs ih =>
    obtain ⟨_,hb,_,tail⟩ := h
    intro a ha
    rcases List.mem_cons.mp ha with rfl|mem
    · omega
    · exact ih _ _ tail a mem

theorem advance_by_forest (k d : Nat) (hk : 0<k) (sizes : List Nat) (covered : Covers k d sizes 0)
    (r zs : List Nat) (len : r.length=k) (lenz : zs.length=d)
    (mem : RowMember k r) (path : AllowedPath r (r.getLast?.getD 0) zs) :
    RowMember (k+d) (r++zs) := by
  obtain ⟨⟨i,hi,he⟩,digits⟩ := mem
  obtain ⟨start,n,lo,lt,off,count,tape,fit,ok⟩ := covers_get k d sizes 0 i covered (Nat.zero_le _) hi
  let j := i-start
  have hj : j<n := by dsimp [j]; omega
  have eq : digitHead (5*k) (frontSlice k start n >>> (5*k*j))=encode r := by
    change (_ &&& _)=_
    rw [front_slice_get k start n j hj,show start+j=i by dsimp [j]; omega,he]
  obtain ⟨out,result⟩ := Option.isSome_iff_exists.mp ok
  obtain ⟨before,after,visited⟩ := forest_focus _ _ _ _ _ _ _ _ out result j hj
  rw [eq,←len,readRow_encode r digits,last_encode r (by intro h; simp [h] at len; omega) digits] at visited
  obtain ⟨h,hlt,leaf⟩ := walk_hits _ _ _ _ _ _ before after visited zs lenz path
  rw [len] at leaf
  refine ⟨⟨off+h,by omega,?_⟩,?_⟩
  · exact (front_slice_get (k+d) off count h hlt).symm.trans leaf
  · exact fun a ha => (List.mem_append.mp ha).elim (digits a) (path_bounded _ _ _ path a)

end FiniteModuli.Base420.Distinct
end

section
namespace FiniteModuli.Base420.Distinct
open CubeCRT CubeCRT420

theorem distinct_of_cover (h1 : ∃ s,Covers 1 2 s 0) (h3 : ∃ s,Covers 3 3 s 0) (h6 : ∃ s,Covers 6 3 s 0)
    {A : Finset (ZMod 420)} (size : A.card=9) (zero : 0∈A)
    (gen : AddSubgroup.closure (A : Set (ZMod 420))=⊤)
    (non : ∀a∈A,∀b∈A,¬IsUnit (b-a)) (cube : Cubes A)
    (ht : ¬∃r : Nat,2≤(A.filter (fun x => x.val%30=r)).card) :
    ∃ (i : Fin 1984) (B : Finset (ZMod 420)) (P : Fin 9→ZMod 420),
      Cubes B ∧ Function.Injective P ∧ (∀j,P j∈B) ∧
      (∀j,(P j).val%30 = ((distinctRow i.val >>> (5*j.val))%32)) ∧
      ∀j l,j≠l → ¬IsUnit (P j-P l) := by
  obtain ⟨X,ad,nd,sorted,least⟩ := canonical_distinct size zero gen non cube ht
  have first : RowMember 1 [0] := ⟨⟨0,by decide,by decide +kernel⟩,by simp⟩
  have pass (k d : Nat) (route : (k=1 ∧ d=2) ∨ (k=3 ∧ d=3) ∨ (k=6 ∧ d=3)) :
      ∃ s,Covers k d s 0 := by
    rcases route with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h1
    · exact h3
    · exact h6
  have grow (k d) (route : (k=1 ∧ d=2) ∨ (k=3 ∧ d=3) ∨ (k=6 ∧ d=3)) :=
    Exists.elim (pass k d route) (fun s h => advance_by_forest k d (by omega) s h)
  obtain ⟨⟨i,hi,he⟩,digits⟩ := staged_census RowMember first grow X ad sorted least nd
  have bound (i : Nat) : distinctRow i<2^45 := by
    change (_ &&& (2^45-1))<2^45
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)
  change distinctRow i%2^45=encode (X.map coordinate30) at he
  rw [Nat.mod_eq_of_lt (bound i)] at he
  have row : readRow 9 (distinctRow i)=X.map (fun x=>x.val%30) := by
    rw [he,← ad.length,← List.length_map (f:=coordinate30),readRow_encode _ digits]
    exact List.map_congr_left fun x _ => coordinate30_eq x
  obtain ⟨P,inj,inside,pos⟩ := ordered_admitted ad _ row
  refine ⟨⟨i,hi⟩,X.toFinset,P,ad.cube,inj,inside,?_,?_⟩
  · intro j; rw [pos]; exact Nat.and_two_pow_sub_one_eq_mod _ 5
  · exact fun j l ne => ad.non _ (inside j) _ (inside l) (inj.ne ne)

end FiniteModuli.Base420.Distinct
end

section
namespace FiniteModuli.Base420.Distinct
/-- Two-level canonical prefix lookup, returning the symbol and its code length. -/
private def lzTag (width first second x : Nat) : Nat :=
  let t := (first >>> (20*(x &&& ((1 <<< width)-1)))) &&& 1048575
  if t &&& 15 != 0 then t else
    let b := (t >>> 4) &&& 15
    (second >>> (12*((t >>> 8)+((x >>> width) &&& ((1 <<< b)-1))))) &&& 4095

private def lzDistance (s x : Nat) : Nat × Nat :=
  if s < 4 then (s+1,x) else
    let b := (s >>> 1)-1
    (1+((2+(s &&& 1)) <<< b)+(x &&& ((1 <<< b)-1)),x >>> b)

/-- Reverse-order LZ reconstruction places the most recent seven-bit symbol at
the low end. Overlapping copies repeat the distance-sized suffix periodically. -/
private def lzTape : Nat → Nat → Nat → Nat
  | 0,_,out => out
  | n+1,x,out =>
    if x=1 then out else
      let t := lzTag 7 0x28700085500157005240087700824000f60080302610008350007700004002670081400036008030241000845000c700524002f700824000660080302210001050053600004001d700814008650080301e200085500137005240056700824000d60080301c1000835005e600004001f700814000260080301a1000845000a700524002d700824000560080301810001050016600004001a7008140086500803010300085500147005240057700824000f60080300e100083500047000040025700814000360080300c1000845000b700524002e700824000660080300a10001050053600004001b70081400865008030062000855000e7005240054700824000d6008030041000835005e600004001e700814000260080300210008450008700524002770082400056008030001000105001660000400187008140086500803 0x5ce46b5bb4da43c89a4ab4ca4ec45b50b4da8ab89a47b4ca51c46b5bb4da09c89a4ab4ca48c45b50b4da8ab89a47b4ca8bd46b5bb4da43c89a4ab4ca4ec45b50b4da8ab89a47b4ca51c46b5bb4da09c89a4ab4ca48c45b50b4da8ab89a47b4ca4fe46b5bb4da43c89a4ab4ca4ec45b50b4da8ab89a47b4ca51c46b5bb4da09c89a4ab4ca48c45b50b4da8ab89a47b4ca8bd46b5bb4da43c89a4ab4ca4ec45b50b4da8ab89a47b4ca51c46b5bb4da09c89a4ab4ca48c45b50b4da8ab89a47b4ca3683588885a82482384493d93f93a93082c85583e82081c84ba3ba42a31a49a38a40a11a3483285985882282183392892991992b82a83c8378178128 x
      let c := t >>> 4
      let y := x >>> (t &&& 15)
      if c<128 then lzTape n y ((out <<< 7) ||| c) else
        let (run,z) := lzDistance (c-128) y
        let d := lzTag 5 0x26000094000e4000a3000f500064000c4000830012500074000d4000a30010400054000b4000830001000094000e4000a30004500064000c4000830011500074000d4000a30010400054000b400083 0x18b13602713614813602713615913602713614813602713601a13602713614813602713615913602713614813602713616b13602713614813602713615913602713614813602713601a136027136148136027136159136027136148136027136036006 z
        let (offset,left) := lzDistance (d >>> 4) (z >>> (d &&& 15))
        let span := 7*(run+2)
        let back := 7*offset
        let slice := if span≤back then
          (out >>> (back-span)) &&& ((1 <<< span)-1)
        else
          let length := ((span+back-1)/back)*back
          let mask := (1 <<< back)-1
          ((out &&& mask)*(((1 <<< length)-1)/mask)) >>> (length-span)
        lzTape n left ((out <<< span) ||| slice)

private def lzBlocks : Nat → Nat
  | 0 => 0xb65fc83fc095f08da8faf23eddce803ed6b4a0703e8a63e941583ed9a017171f40a6cb75ebccebc8fb58f7a01f40da53047d575f57c38bc13208d7d1c96429e31fe147e8d844761399bccc5d25c41c9124184e74765a9a16b9a49061809ada04761151ec8e89ecf723d4547216006a63714d83626e4aea90f98bf3e88ba9ace05111131d5b4172c7ea9f59ee7dbdc2e83684d67395d13ea3b595d910baac8ddf95d41b6814c7daed159c7c9c7e82d736b51794875aeb2531c66d8b75a048d12a06509d941b5a2daddc6a6877cdaf22bbe64e9e215b6acf0152d6706a82b3a13b261ad93089224671293418b120c4dddfc1fb284dbcfd79a4ec0d0b97fc92b5bae6b0118a645f1854735a2ed2ff09d45deba8a3689b25889581313754a75494e634a382885cfd8db0fb45c74ee6e99c02e72d466b47994a62c3244040b99d97754d9c24649fe15cc4745e1ec5eec7347ea0e7f0745d9c98484a83b4e2c960560614f4a58b3fff9687e6e2757bcd98ba197a30968b9b905db1cc5e5c417675754774213d02c1fd8a7eb605665a00d20bb3d439d1db23419fef5ba10910ac803f8d4d212dc6004c5e93c45f1c4de38cd0d3f964d6155dedd985403017c4947a980eaf49e3a7c7c43d4ac3d96758cc65ac0e61914d1604a14aeb4cf017a88ddd99e9cd476cf350a29f3b2aec92a7e26cc2782ea1317264ab93ba9f9a2c722dd277570264e9c98a4c9dd27b1124532e2e637fd44b52ce4d2853bffd99d097c833e422a4abca8910aea4b07a8cb3425d4267a7e7f09685066f9ba1341f159d19e93a6a746090ed2bab72aa4c3692855010910a8d15bc9198eae6ffc85e7980004522752a6ae910d2ec82bffbadd80fc75127eea811fd806b92aaddb130b095fea814e7d34c4b628a3ea0a3a79258bd027226234ba5c5108f607fa42e42282af4e9bb102160bd89109599d45e64c5771e6dcaea887ac8df57542c891add4ffb1dc1dc8c6eb807bd1fe1e6b928f9964c3b6814a221f3428eb88487529c7a7b7b036be7de95739918e97e3699e9ca3a40b6df243329482c25899f3b8dbbd8b9a1b3e60936e4f9e1e4f9d735f4970e579d33c572a67ffcaf511b3e9d3f6300b129d3cc70ab2bb9a5959bef3f3edb543e7b233c97307856a510618a3e4a8447be87281109a4ce939d04cfe9ebfed11244aaf926790fced11ded9223693ae8b9c399b4ba936eec0f4332a0dd136373b27648cf35744630bcada225384b0a2d09fd8291313724d9a2ae36931d8894c54819a264d6565bbda67b5da6229874171b3970319d010821d80224b869cd09e996e668dece4d689ce1d31c74f1c41740210111dc3b545a2e86ca535a8365b3d110035dc5314bb3753a96a245a402c2da8744c6ca2b8d4ee1d39c6ed39bca876a2d4049ca1f6028223531fbac161daa7c4a962cb081cf68889bdb9ed907705971a0b82b112043d604a2dda4d29131db8e8a71314c73684090ded07211cf58ab5b9c1159e22e836a63b68cbd54b69bc62e9379e622ebb7746d312a7a192c09e4aa4da729bad4a2a6f6e63379f2fdb7b4b3050168188a8436308625fbd2973199cbdbc88e7dfba2a8c65198b81a47f9d732074289e1cd39cea735bcf9a73e6644008eec5a1d97168bb6e51e912603ec4c52f30cf5823f65ec8eb10c11193809e423a9c929ce9851d41513d3475752539cd4a8ce2c549112848d495d53eebfef7d198a6639fcf25c719c71e62804b680e191cd221fd8810b110db288e8d4dc7a2e6e67f39acddc7366ec11ea2224b49aa707a98f6992c110cf7c462739e11ec62e3671fd4c7016355b4c930028f69967c7657384565718e998d8e9ddb7b1407c70a55b28f0145291fd6499e28b7045a93144c4d3027313bc71a7c7127d5c53c95d8f18f16901c5fc082adcfb7469c0f82d1c9cbcd68632dc40e88f84b7c7038da11c9f545ac8c43854395a9382191c9b016a4302cb4567fb14e16d02b0777fbeb045e37a59f7519bb124c12205749d6a7b6d91a2c4f512e2736d33d144e8920a0c7b0a6f3d11470f77144ecf42b2562a08fd4223efebc8984a6c9ce1937270ca782e59e40e086b60ec64a2ab9bbbf669e4a5935787bb9340b4ccddd765027ce8add4ac5d456698d35eb6c34220b4176c8b55beb2e0d14e8359394579c9c8830eaa5a5b3c3a3b4df77504ce62563573a738a5f7781b4692c14d39c0bc6a9a541cb54edd04a154292224a7fbfaf29b853d0d75151943b4b3faa2b9ecb3c39774ca08992c84248a76860294db3967877690d04b9442ab9c1082392bab72a7e219da70b90e9f72b362acd9a159dfd1abe8247d603fc53a9b0a1f874cce2856714598a1d11a33a687456da1659591d1a74a14a847147de28a8c514f5d5d910fd91483210fad52aac0dbc8f17fe434c1cc4a10ceae8da1b3d7220e23cabacf4cf9c926227070eb25b7747d858f16e241a2ceeddbb6c2182c886162908c28501848ada081599b41cc7d070fbdf8f78c8ea7366c0359d9c374fe6ab8ac20e54ac95520fe6a8283efd501c7dc90285aa473ed5124b204b2d0cfc691357cb889dc6f62dc73e06c1db2bdc0aca11aea2ee8e59616d3ef4769b05026ad86d0074d6cc4c156cb8b2295b88cb8203a2c21499accce976175b02b2a0477f1e72732a2ee89ea728894ed040852181488582450e690a955e0d8c033f6e12e89751140a9d0ee5daf6a8b6724d71b5889e720a6fc83ae372f250e7abaa02d3d39055d2f856a97176ac84983d5593b6a67ec4986ec517201ed883a92e4aaf13e60a1ef14d87b3d0a86452174a80a0cfd5d237ba095202f0fb1d3771d0e654d747bb74239fc37c38b07ada43c3941c3ba4e4c4dc57c8593b05480d4bbc64b6f67e7c418ce2de653a15e03bdd2f36854937ecf96fc9144a9926e6b4e90011688dd2f3eadae68b5399e4ac265a9a07d4d219ba5cdcec683691d3d2db4bd55526316d1d98f1e1d8c86d8ea58cdd91125a683b66361e1d48f315a0f082160a1c45b6a0b969965d37df908d89129629dcce54db2ed9598307b41ed982528884ae5e76ec6034ca14c60f528e9a419e29a8235f66d5e8360bc3b4b2e7bdcf3cb0adf9ddb7a98e925775f9e9ba400375e7a6e83b9506edcf4dd08d09373d1c8cf3a83014793280db9bdf9fd033a86813b76a290a444642a4830282fb82341f40ca2e549507d422d0548c814446906c0e2943235c82a5a051d570fbb4a9002b194b06da0be889777607123618d7b032a0d627e58589f8618f0f13c2cbe88898896250a60bc27b5a6eeb60b9798703cc48b08959760d4cf0765e2a38212d3eba1c2f82df21a6351235a9f25ae8347a54a8ae0d448d6969cd74dd8a5957214546b135d18f420d5454ff91187431b9bc0c4b2791a44222354da8f91f6693d4d498e9895aca269a3515eabfe8d694db8cd47142713a6231c76e289dc71ea8aafffc21cd12d4b0024b4f0f86017ff1428132130c66e28d38e2d691c1025ff60918b9aa4556c24c862d6f189e11
  | 1 => 0x903d233461c26681d33763839386ddcd1802d69ae7b8f24fad895dc6ee27d57f93da7195502fef6192421439b1897e299c84c891c0e4980db96a3887e1fe3c87f84f1259dc63132d466fdb00252f42f33f36cdd16d5cf86cbaf3de33fec749a4e9e1fd18f14d40e92eecbaaffb2d4e3415e45fd07f8adf77722e6c2d845c7915fd3bba5511529ec30246b755af4ead3253d96ce188c0cf0d083f2095c8181f1d9aed4075b14e35da4e337350a71c431bc2dad511f2cd91d147b4997b5e584bb5963ae47ba26ebeb266de15beb25ed51b48a7d16893e76a8803c4b1c497d272eb9e54d62d71c59b275f498b6b8fd87c74a7201629798438eafb4d6d18d045a1786a8a26cc8a2d9b2eb53ae3b9b5676acfec3c8dd5cf943facf53c3aac396bc93cf21ec72fc0142afa63ad11fa3e986afbb6e9ab949acd5ce443fda8e49f960fa4f19c22ab536b4dd84d36d04721a891add56904b5932dd8234e00358962dd79a76838a4189ac45b2da6db0ec6d29b8379fbb72baac1ceb5e787a67ab1b4314e75af30f8f8f9a8639d6b8f0e95726a6db19a4d7c91f1e69da4a76b9a2f90b0079895cf523dd4d7eaa029935fb484bac50c9dc88493733a3e8acb9ab481ce102d679e5a4cf8d95d170c639e73d745d1d084ad556c0b77426c2499ccb93b3324fef8bd62b43f8e115cc8a7a402788bcd4bac4e6150c71a7ea81c818e2af2ac71e7c5f5fb1242d0fdd470e8b456b38779a747c754c48264931562bb30829243ea992240d2226b49935ac9a9b80ba8d2302518a89c24719da68c39d31781aaec96ae1200fac08e4ab8a19aa7073811e1ce591e1f9d9df5a60a8724d3d4aa4848ab508255c544d4b5dbc61812bb92619b9a8533b14fd85455a5dfa3c273847917fe88603f0fc3fc119e935139f9d6882f4de1eeccc51339e6898e621c27eb8d6cd5de11c5a382e3a2005c61139868913ec1f631f1c93d773877ae3e3b3d57279d8ef6ea3ed91ae2098f9dc68d225fb34d505d84e79eb6b89c1e35b9098c5a299ed514454451c81ea4b83e14d09cc2f0e5a9d6b0f8d94a71872d5156a2f8c5a2341ad3a64665769519a8d335cc88fe3e658c335a017387b56e3a6f5f0445edbbd7953621ed67688eed8730c688218eb12a5b75b54a41fda923f3b411f872598fce6caeb242fcf33a9892885734459540bf29312b9ea47a740724872694a74de30d5048a8814392057834d6a73dda8ba8fcf3c97140e7a8cd081f04417d7353c08f26c23ba48e05023e3b3de0bb3b2898ece651a63b216cf1b7da1462b6ee72f79b3c56e611b5895a11704c515d1215db482677ae28ce34f692268acb8b3c3c513dac53d3a0198af38389b1c4ddf91c6b66d8e69278c44962110f4442d67a805cbd278e1d6e7da6cf5008d3fc2d249cee93ceea5a4e0a9328d5ba9672c716cce2ecece8869cae2a1454e8aabb8d73c3b0661779a6e93ba493bbd5b1407698743846a4ef58745591ad33425d7aa64b95c54c3941aa46d11e753d0a1c3e287d028747d29a2bc4c0ede10fce2fea1b31434551527a2246b6335da4115318698c6
  | 2 => 0xab79b71f27172398877c32b62ba3a89094c2f6c25ac1082ff9216e970427a82c58e061ae83168c35bc62784559e83f443f9dbbf1868dd627b8aba9ba10e7723f4d575c8552e18e403ab8230d39ee4848a4076ed53d613845ab8308e917a2a868d3a60470634d8a714d3dc026c45dcf1479f647cb91603d5f2dcf5523f089a3893c5127b0bc089d3034e1a88e1cd71581ca694e522964ea9e940c0c2dc55a285a6d558eda4ab02e288b6236e408a21f914d51c5ee28cd1839216b8e0981378108981758a28ae04a1b155d4e38d38b5c71db8a2771c550ffca052714b1c7be5a61f0b6094b5a7e0a7e029ea61e5d078a7298c971d6a8c284eb0bc50d964661b8bd0f6c0e220ab19a8d3c86aca374f340e2e9154630d3b0fd0040346bfb116c0a4e229060df629a2dc94a36b8ae02d222f5429aaa9c73bf495ace3d261bb799a7b8a04dae3b06a29424a4260a426f7ce3b734e37c702b3cf228f52691424c5164a0ae6115a346b28b261b66c1d008dccd1a740403e28f38e2483b28af2346f261b58578a17fd287af04c7fac7e98f8d2b74c414e71c21da73f115592661926a910eacd91622471566d55320c6d38fd71c9c7671fee38d6a8a89490136f035b3158f50a96db349ade103536f07fc5279c485452cf540f4bdea79228347132201963ac3a346d4559344586047281985884c2dc76c49192758d9118128a960c3546b145486e15aa1ea6a34e1dd4502851bd5153c72001be08a2a3a9156b895461ad66ba693d5ed20fa83241b20ff418d
  | 3 => 0x2a87c0a381f890e3ddfe4ff3972e44a0edb27f0770b3a03a05306bf256e8cd18044b45ca2466eb0b3536ee51075449736ac1e403c28e51e69a13fcdbd722d4853e6aec07a6aab7ca06c34410c3116ba9e711f602b842782226c53c33d987bdae0d91f3ad1919381366f3f8b6c38fa83a8dd03d8e47d629e95d85efaa8a200231498393e10190d4c3c50df33e90fc833523b80cd5366a5b77b0bc796383e3b1bbd81623e3619fb39bd9f3b783b0c983bb0bbd50ea7305017ab3df6148c928a1977f17def8b1d317007179950cad49b9f85100d73fb22b79f0da60f16c2f76ef2bf5e6c16ff7376383e6fa1d8272e71a79518f840b2006043f2c0097601ec5bab3d19f96c63e3b5b21517f086dd425fc7d2ee6947f620918ff7e1ba1f83dc284c0e1b7972166363a22f3807ed8bd6cbdf7543ec0d7fc39655fa722a6d179de086288c3510ba6d85e78ef1249763b76eff5017f728a68b2e1c28a162f778edc6e9515c7c7cc72c90aa73eefd48a9e8731cfbb253788a83c7
  | 4 => 0x621ee4e7cf681289dfda73d7404381992b57f63fd1803fd01b7dbdd5fc21d20128ba6751a88783fe9c6ea077783bf3b827fa0b3ffa0d86b9127bc5cc1bc413fde142a027e0bf3fd9a44d5c8cfe486f013d2a656edb86b401151828652e50c97fa35e50e9adbde30a1b2c2a18f877533b97fa4df865009ab89e189b4243cfea881273a6e396cf3885d9cfb25f9412abc21c812d19b98a5b6734b16299dee52f4405b9fe0cbe5dbcd7d49fb3de551ddecfca51c2c945d77f4bc27f159edc08f480d11aecbb24e70ad25a197fe5c7168ffbcb47fb6a9fe6c43911abf7149e69c5edd85ebd2233786c9eea65dff48099ec9d0a3964f6cb8782c3f4f30352bff4294a6994f0a2311ab806d20034ce80d9c136977615991d5368e8531275db1c581aa7fcd6cc0105d553a2c2fb59e6e85e5d4551210890fc7e8e0ec85b9b68811c81c980cd3f115858803f074184244081acb04a5c1540b31dca59179e435ac0794120d88a59f49290fe3ff4b7d6abfb09a3fc4b222fb774bb09dfb09d78455f26dd9e4ec11ad2d6b4391b0aaf0bba921feaa046a21ba9e595aa2a2b03770ac1e9505ac69a2c42c90897096ba8bf86d785842a4f971ca7e10b6271593522bd59bd6acc965455151a0d15303
  | 5 => 0x144725848e021585613d923bb123dcc01acb1d98747fabffc0480d026831dafe7ceba02290606339c194d4c34207cb652e47fc40f214dd04798d4d75f17382bed54b5c222e91ad47fdcc0f58458cdd91cbdf37e74b52eac5ab018395ddeffcceed29b95563a530806fc88af28d88cdb55bb4ab0937f6255e98a284b69db2de7617f1acb1d0c425f8022bc2ea0cd812057f0e989c1d85f276369ded805e08901770ab0b9154e269fb74b4f2e1b1790caca407f83c6f97b69c4484b1568ca7744d0c2d748bfcc2d19df5324e27483640a2366ea01ba42b0387965961e7366aa54c6b5043f859e0a226e29ff3fc07aa12c2f242d0090348a4db95536abf8a9844ffa161938a5487423579b8bd6109a3c44a7ad17b5378fb65d49de144a4328825265777734dec812972fe2c91ac972749f8c3a0e59c07dabc0307952568d792cb0784e87bc0bdc26a5ba55fb768debf6ebd2a1ebdc1bfbf37f7b143596b6cb84520b4cdfd8d65bef4defd866538863b9e3368047a89ebe468e95f3ef2ce01ac3dfbe8bbf898e43638f5c31d35b257e30b29515303
  | 6 => 0x1dc87468563a41dc218b4c8dc0da19a7f65d947fe2573b81d84717537f2cdf86a5be4add35b274d060e42f70ab6e3b9e31eb6a65c0a3f02e85294d329e1f231095873eb67d53fbca7774bdde20266ce200f25d8a70dbd9df95312761a80d074a03284612e2a6bac090c41eb2ed864344c0ba53ff5133a9c08411cf8245d95bfb53a32a7bc88f951677707e26b21dd990ece6de110e04cb6f86f0ec33de9e5215b8abad563a42f0d0d65d6add43103eb059fe573977cd3b5ff25d8cfe180550b33f446db4dbcb1c60ff7dfb61ac05a1fe19d4bb7b7bdde399c2b0377d8269d6c7db33fcc4798faa8689963ec48f3505a934d0acd03b5df8815028eadff401acfc89e1154fff905f801b87374c38a17f151e429ba0e1cb74856e8a1111e385480d9a0061c4b7487201a1c97820d51529e97c20eb55834d89bf4479144d089027b2bbd16dfc8dee0a1d6d2a96a4130a543bb92bdbcc91b0a292f2a7fe45257d8841464bf515b7060ede61d453ffe2401078a07fdd25d2187959db7cb5164c6838b183078d62696a864cb4d5f2a5c95a2060e594a57e203e948bde24d578d8155b81915303e02a65732ddb971ee4aef3319e4b2a2a0c1e03
  | 7 => 0x1312c08424325a05b8edcac40ba35f52b1f6602d6fefe83fb9affef46b91ff75524229e97d5fbdf6cffbc2ce5b413fefd22f1fafe6badd5da474a2b373d1edeec473c4a11e9b608155a5d6114813b90c039502aba4169ebe858a585ff95acf70bbb61382586f79bfe3b08a40b21741e29f0efa1a5aa4b458227f9d2266e46f0455db2af4a0ec31b5d0cbea47a0314a17d2875bae2b7f670560d0e4696aed2e23becf01849225d58ba8b12d7c340ff79340d4ffb6dec2a810ca4180d5c976d15deb94b2c93d949965dbc7a3575e0a1e4bcc4e912b3a3ecc80865aa16f7acc670858758a1f8dfb81b7737de9b2f6d96afc62256b617f26108a6ce4e9a0c1cdb4d15bacdff1509963fa2eb7644410278577eea08333f15f0107c16de490f3f69b4ba906517401cf096ad49851552caec4d197ec2914389babfd14cb45d4547fa70e15e7a67e7693eb25072567b18210c1efee55cdf1c7b6037b713a497590dacfa04c22176e5fc45b7259e336daa78a422c956f93e606c09a59ca14934ca78a66180efca92e93b09606a97060e5c622604f79d0108750c67d402eb99d558b46e241fdf414ace559ed2a6f58b11e3015aec5a8cb450548303284a99594bd60106758337103c2494ab653742018398580d59711586ef8501375dd1c7a0e1d4090500446060d145418394f07bb044033ec4741e4b92cb2e3b06a9f6c5679603
  | 8 => 0x42dad2db21c3cb882e5e0ff343355f7c336cea976ec42560e350fc0468ee808a40de5f7b0606b29ccefe92ec97cc4f5740e73b3a1d230253d33590f2ed0851cd2433343fc1836f8094853ec0a2c684bb71dd5355807b41ed3c953709a7b0ab6c0229027dea0fc239aee877f12416c2ba84b7647ac873062fd73886a717f9084c1c9cdb11ffdec93df94cc8ffe45342fc62423b7820e0e58639f397e7516603962f2c2b6c40e74812c4c9f8b7c9bdde8ea6424a636bffe21d67d6dd04a11544583875f95afa7fcc485ae066dd4f3f7ffe545d680a4a2a1ca22aed85d43c3d6a80e5fa4fc2bdb3da2d43b3efeb57e57704c20f59fe3e02508e0cadff5c59aeb6c224fd45d4cf12f9ebfb4b667dad0b65fa500ad96050d56cb56a4c2e45976dfbaeda9b8473eb016d0cf039131229f1e26ea2adf82dd0b6067f6c559f20472251cb8a541e8a8335e1ca4b506949d001038439f9f0a28f612812c2fbeb063d5501c946795ca82d55d4a58457018394183
  | 9 => 0x436f62f420f41007ac8e75b13345127f8935f12af47e2fac877db3742ed304097dd77cd3befa16f5019a7faca2bdf034ede694b0a28328a7770845b2ca84a97aa656cd962868cf4203fc8440397ffa01292db4d2ef2938a185166d54877c07b6aa54bdba6a9edd085409013bed0f05382f30d9e730e0daa59e9a653c52fc4161d846a557d8cea09b7b363e1059bde91004a82494ba333bca181bd421df179d8473bae135adea6cd60797f33e1e96961e60e6415591b894ba345168976340817b1321d7714a536109885f802d8c5b060b89abb207ecb7b0a1dfba5951ac262ccfe0bcc5686d6019e18bce9bade0120cfd8d09077f6340884f08509b5dc37dadd067ec45d96ab7645d668956bae3f4b961b595aa2a226fb5072e700f6a7e8970ab5acdf306b4aff80f419b631ab9669ecd88a049723d44fbc4ddec86c5a194ef70b61e286a795ce335211287980fb96a77c1aaa2b0a9fd935b2b8492041ffea0b5d95166d05a0b57e78957c4d08169683b7ee683420b186bcbad40572de5b7795ecbcbb1c19e5bee4e4f4ae0774107ba966c53642d68fc7707f9d07294a787470539c3b1e3d89d2d29cb3dce4442f2eb13f1876a135b3bd03930f75e9657e2f018a54253d6ac8659a009a05902f39cff9017789f89a12dfa8a297f16126eecdd98b29a211b08a40adab752ec961e6105b1f1cfc60306d02d53fc0b85caafb557164190c84624a7f3431190e44632343fc1836f942ac53acb4a8a83981f6198ad804fbb011e17162594f188ad76454198183
  | 10 => 0x6a097aa74f6eee76246eaeefbc56ff0295b80acb729163711319fc48410248ebbde9dac162e8addc116d7583bbf2f708aedb2e918f676437e3a022a82d07095602f5033d9131dec6d55f1b190caf80174a3c279ad87ec28efbe53782c62bc01528e7560ab8bc574b554e6a51c1e12279d7bb6ab67d93cfbdc2acb2c3d6b164b3195e96d45a3a8f477c3983e9de8d823d649029053e9af5b21369a051c1f79c21e564b2ab7ea67c2e059da7ee56885c7e09043dda1dfb182c437e3389caeddbcf0e3b4e49667f848c121708cfe4bece9e1feb118995c0e43dc31a8ba11106fc046840c1c4400807303e05cc698255a71bae4bfd99aed6344610cc76871d93d2ff3999fd3cbb941cf4df9965cfd33877b1c25694021be741ca422de50f510f65e51925ad61c59213599990fa0cc0f9ee6d9d4c128fcaad4e59842eadbd10556e8a5653b395b22c0c0e83c3a0d5a7996e920df4c77b4a6e59721a3cb86d7d88f75590390c3e56762ebb1138203d6107f7485c9ff9064c108c9a0bfb08aa27684501cec84f099d28a4d06737649b81bb069c246c54a11486564b258068f7dd15e2588d5d4b35524fc4d060c09caa0d06627a550e33e67bd56ecb12b7801833fa102b12b843b6a7359be5dd688232a65cf9005696eca8cb223f143a47108096bdc4af4b0e594b1fedcdf2f47fa707ad4203a14eda69c3c6e2db92f3301ed976cb2ef56d1c3683daa68a70032cb30d4037cd054049564591f422f2f2c62d06566c9834de320e61a42a59e9a653c52ae22b91f53c341ccead930cb7951a29d578060d80ae4b2db7b6f9ccca797199b454198183
  | 11 => 0xb3babeb90c2045f5ee579eec99eeb19dddb0cc87cff0dad7678ea70a94f688f461b8949508a5f1f60087c16cdd2042967f125e80bdb5b4502f7f1fb280e108089bb056139338a427ca8a5a5ef2cd3ef17e25120208b129d37b6c1c3070dc124f92a2a9cb2ec5cf800098044c0b8f51425c1bfd78c160de1735440a79ec4e324d57c81e8992eb4e21eb9d6fc573bf6a3a06b8e6765df4c04e078d75130fbe25f21c270bfe473e11c056037e9ecb7c6ac1685b20433b989906f468bddbdcc712f79413f4af735c39d97812f2ab393d4460ea4e28fc90e85bf563ae4c99d33d6665b90dd70b923ddfd70bedd43323f577b7b110abfa460a24b0c2fc3ca35afb74b9afb76dab9aa7a0259c7f454d09355050825b423061e51783df0e8220b0ec258a80d36792efe79766279203df043ccf7b1025891422d01c890b200c8daaba46bb376d46f6291c44f7c9a5409948030f29e191e4eabb25776268334d060d8a5b3ec8bde017b279f670b97e17761c2bf46d99958eadc87054f3b19097be43cfc2fb94c7e65070f2b173f4a2970bed81413f72a4c389c554f617b1fbc769d1160afa52aec060c1de4a83066
  | 12 => 0x2797ae646c0ca350be67317c782f33711ba134217b95da4cb8a5c0502389d655b09c9589daee791ee595b18bf874bc92e956ee1447ae4d59b065da8ac0708e256b6b947508ecba0d1e674f817e9961342a25638dd1ca40153e6909fba0698c34a2a011f405ccfa6c0ac4b075306c4ebdd28e9a419e294f6c2a93d8d63a5a733dc98e7ba5e4bdb9b56cb68b6d73e115ba1e7e7c567d95c70acd51f6adb98b625567d6e7a2a1f76f4c4ffbaef79e9b3597a5d0ee1e9708e5a669cef9e916ea01d4fe6a768ad93f01d63f7ec9d92eb94596ab5f4e3200c41ff6915349ee144c9121e06d83daa600a9ebf4a841b27388244d8f5c2b718f5b0d63d72b63e961c398bbe54ccdba5f1d397c76e51a956e0b5b2dd940eb3542420e0ed14ef6e46c3bdfc7d9892eee5b601eff513c38b49af8770973ef05de289bb2ca5564ba9b74a899b46f0e9624239a79cd0d539b523f1392ec87f972e059caa010b5b12ab5761fbd1d38a80de23eb6566d27a5bc7781f01fc780ad550d55644ad56e0321380ba5701b3b200ac4c3941c3de14543229b0ca4ada87212968c99596c4a4aaf0b7a0adef5c3918b8bd34c5eea005ed4dfee1d1580082ea9b7e14665ff1377d2223f74ccb87ab065ead0005dc32cb8e516e61158bc1ff06e80771089093c949f43965f725165a5d9e8788912fd4608555db01839100c1995b830be3a891d6265263aec3787e72a2b92930750c971159a0cd34183573321e7e536b6de4a0c183
  | 13 => 0x76984f8c18016004b68cc94dc0cea5f49da79fe866607d22ffca04f6a87baddf27f1b6c3ed6e188908c139bf820f0c13aa02decbd0365b421d0da2dea2aef9df99dd9ddd2c8d22c24403894a92550eaa923df60115542d97ada0955b701e10d44ac220eb2d3ced008b19e4b115cd67da45c2a8139030290f080997cd15a6d24924ad0d215a195be21345383884310e09702c96a73e9b4081cf9f7fb7a18fb5a2db92e4301db1759552543f53641fa00bebd822fcbf165f97f5f2fcbf37a7e9d5e905fe9b1d6ff496227a6bab27a2600ebfa3d22a07515afda802106fa57a325cf48bc0da06a4e9a8c491cea64922129017b25ee83ba326c82f319273795651022dc05e4aeea20dae6cb6edaa2a392487379e4ad661b260f5415061bb6784760847b564a4c2e45420a87da843a2b2b50095add699c55f6bc3ebebcb3cb5cc7680c8acd8008d91f09bbba408b4d24d4a81c96e084e0b4145f285a9e95af91ce5e2629ce16f0f2d10667f8bf0b272cb89eb89e2c5f4f585e13ead25ba6395c96eb06580ece74509e2b55b7589553b532e7ef0158995c9edc2da3c204cb2b66ba76da76d34833c52ad32ca47ed38b807a57132bde92ec3b99eecf167b1e847cf323d05613ed83682c2b50d40335e735805664d4d98b335e7c537a37622b99fa17b965600a812183b33e2a4d74ab00b4f1782b86f9ae514ddeaa00b965951a2a2b1899503541dd06883066
  | 14 => 0x41d9143f6372c9444701910d4bf7217a435bc297ef42bbd70f5bdaadddd067929d07b3b1a68962d3d6d2503d52cff1f883f2210003f39a22a61fe3ed03ce037b3ea601631cdad158bc1e759402f08e388758559602a82b812075d7992ab87bfbc117fb95e045fce9604c4b9631f3926a77c953886a434962da753ec85d15cd8431a4fb212bded59b328d82bc5db77e87e85adf864e9b45441906d6f7f407ad77edad2f47ad2defc3216cd7e1cd741b24835a4248a49952cf2501ebd0bf004a73484493abbdfd95ca6496bbb60e50e6e508c3f16d51ec259cfef0599f465caee0dc05ff1714dff14dfc3db0a29275bf7c1e97426a285b208c6bcaab6b2d43dcee787be1989bd6bdb6b42b644581290054b60e8933f0c07ba22d673eb03deb20a2acd2d418243de999c2d963c29353b9d44e28bbd2c091c1dc5dedce882fb9edcfded91ef6e471f7b645bfe848a24231ec096406bf44a4b409745802fa37b4de2deb7fd41ffbe91b9047022bc5bdabb86284725f8a19745807941e9537a7c03ca182a8d8009280da189b84ed2e13bb81dd3deec9450c8724bd792e14d20a474382de2d96ffade8435cfe87a0a4e66aee0736a28a6fa29be815eb2d85aa297cf701c2d0e3f8558e697e6ee17427d159fc651047ec14b6c4de805910063b2f9e75d1208da5205cf30f84f322ac001688ee84c0b0032d55e4ee6f3c703cb3aa3fb9d971c97843bab363be4bba8fd13ae648d27b455a9fd3cedffbf25a9e9e55242adada154b603b7fe8b67fc49fd02dd96e67d6031325bdfdb62765a96dbe9ee65b0137fee6b6d8cf61909312227cc576d37a5fb658bad7a169bf8fa90a0be5122fb391c6beed58a823f5089e3039d43f0ecbef86eee4d23768c921d366c9d9624d77e9814feee9da4f72493b17646ca2efcd803dd111d88f7b108fbf1891a67e647e24ef61e22bfaa4dd63ade84956c76bd152511be6cd98989595b2b21c3d752004b27f4af02c89c808a2d1a6b3be5852e1582bc52002f109cfeb08c119f510d5ff575c75152f1c45edfa064931cc5ef3e8083d1be801fdfe3983e62af33f19c2110b631c5837796399151a6
  | 15 => 0x6d5fb1ffb55a40284b646edab3db800d5d97fbbae837e16f774ca7d37eeee2abddd2c3ddd326f525793b9bb4d6a44f3966e46e1b9206bd237edb2afe2a3327222dcc4f800632af5a86f88ce96a237e416883c3391e1815c9324a20b693add59e881fe4db66b1688c3b5fa2cf33a2d115f8ff5f454474bedf669c7f08908469366a84afd21d5737e91b0893489ecdbd3d1a7926910bdaa768d9449bed9119b1776ac3a3efb410de755f925bd9a7b32c9342a17923aaee0c2336f9b917e8b18204a77508270e59b7a7bec1cb3af457dea0f71cdd1057b344fa8d586b3e60e43867d1d5f47026738ec1dc5cb74ac00c7a020f4e083f1f1cc1f5599a2b2e2433de55bb2a4efc1a6c79b2d7baddf93f28d1e105f99bdce8a6508e66f6577c1b6cd56b4035132c1e86b16508e5b2f59e4adb5da3cf5501fc99789fd0a284712302bc73a7242c2a4067bf42987a68a88e672f0d18e655dcadee90a518d37e054037d8276e915d813770a1bbf64aecb6f6381ea20643c17c7a947ae7501691ed9238bfeb26e970615e331c56d20e3bf112137f176c28feb2896af388489c37ec5df8c43b1b1ef1075baf93f84eef4677a42a37718e82bfaa408300d14244003cd8a3aaca6077d522f337a592bbf447dfe4b2155e7ff14c17f6d8b29fd395f7f9fd81a7f508e4a5a3414a5feb2c001d72b8f8073e03bc732b5105596022128466372bd5152f01b25780dc88f53abac2e938af0c0e59bc00235cfe8bc36fac0affa3adad15cfa845f728d800bd25cc0e6900e68a9b9ae2515c60614555b95c8a98d796399151a6
  | 16 => 0x360e55ea9a2ac9037a48890f47bd41ee217022928916d8916a6e053505f69cb5082467b17b68100beeee12719c373ffb2f21b37a4896437857f5f332f456f257e2586c2e27c1a84b355797c3d8605d4bf638ef68489077a03be3236a548194baf1ac104f88022ec5acc5e09bad8b3608e33ef6b36e757749da799a8caf18091ab7a5c8414656d112fda9c8fa1c2f233e1fa8da2ad77d30d1de2cff525fe149c4a89a112952684ed7290262b8671d7eb9021054d6610bc5017d9e6b458db667d1634b2a4102837676f5ceb6c1d5d20657c366d365e91e792de9e10601a20f6cbd8de7bedcaf205f6ff7bb347ee8d1e39bdd9d7fba3f7bc512c9f62d83115f8dbdbaa2b287bbecdfec34599bb9169090bd56500f04add440354c0b179a41f2921094d593bbd232593a09ff69d9e550c26f4615a092f83d66c8ed6e11514fdd3e5080080a8f731b17f540e2951029e63b5353c0353316d07efd3559208f48cf4d95cf34b61d73001b86e49a908ea90eeabf079799bbbfa2dcc80abc8a4b59a72d69d2d5761e05ac219466a1c140724bb248df6513add527f3c09b63fa3cedb21d9d19e6744292bff66ccfec111bab61e8b7c7b4f47f4523d16d154684234366a8ab884690e6cd923add51b0921b48c369046c22bd9bd45519242342dde21be1d1094c87789b0fe4e643e1301b2ac00251259bc73128a97d9681c39de39baae42409ecdbd3e5a7ca69bd25eb482be3284605037ec3eb7b5d84ce7fe8b623847d407dc9687456bd83dd7b4505563882cd159591ac8acbc7c734b4571cd8e6
  | 17 => 0x1311d08e9bc743bb64e360ec21ca366c9c97b076c951164e902ab99cdec60b2c01caebf76ea82acbc1fc345c01cadde54ad20ac4c17923a497548c81e7432d5fc94ba5ffb3abc500bed3c3717f3b1c2849d27fb4812902ab90182b6cb13079cfc183b6c9f4149845814c56ea702c4c3ecc4ee55b0a11615b2b78b0424a6c27d3ef01aaa04375929d0f456bb2ffc7a7f60469bf9c28b34de292ec1f7355f68c24aa8d82e81e6237467e1cad5fe09ae4d37b187e15eb5dd300960778ff45010ecf2f04be605d103dc45ed68aaa12c5f0f54454dbf37754ef89dcd0e2777b80e1daba5744ef859aa4469f11ad126a5ec89d11f3b1ac54ea07d9d3744d90800705ca33aebc3b2ab366eee3cdc73045e9f1c10f7d3ac60eae911341d5b77981eba42341c6709f8b17810644fd52272727eb96e75be8ad64bf2ad27989543980eb717496b34e0b08482530dec111a97a242fc2c76bf45a045a117d1f8111f957975b56dd91b130b9a877e12093172e35c94230fc5b000aa0673ff45f819456f2fa403a8a9bc10671d948074dfc817cabc99ac70865cccea8eacecb8e4aced95d25710ed88ff6a75cdc7667e5889641e4b7543a3a9f7780472d645c89701601837da1415d4bfc6c2adb8f4bcad4350e8e77765d625701228e2e9cfbff6ba438f6722f12c6d24553eb086a680cdace1baea4e22ea5e9a4943ff471ea106fe409660e7aeea8ae1763aec34ab182a02b598b455f83c15cda8ac003e004c16260b75774e5345456db8cdda38f8e6
  | 18 => 0x1543f904b8eee01837f2d930046de67b704a8a8b679bbe17ed16ce3bce0370b58f0847cd28d312659e11d6496121cd3df19b1aad7bc7cdef8697e0db9779a4dbbf7c9776be6b42748380c48996df447d08997ceda8826c491c7cc8f84b39a65986863b895992c3ea158bc31f0325ce02c7f6ac36c7f6e4bc3288fde0d220699bae00a91141edda36f74d383c6f3ff2240878b44dc1e42f242a1e48305966ec1678b17a5a3e0f400d221e90b012eaa5c3caab6638b8046537517534214806430128a575f4823a8e901f745912feda719642d9651ebffe080953d3ae96d6a4f5c2713c362520b6986f2438619defac55218dd879253dabf63a4d0202e398a1f4a22fc007b9ecdbb63b38ec99527484d1393ad27496dc8979ec04724b00880e11cb06bb69798c3811cc0ba7b968a42d15a386138345d56abe6b55bf0150b50d2cf9fbff0404a929816a1f6a1388aa5ad0ac4e383c159cd15906ad63ad3c3014d09f5843534086d62bab0f64d22c9b2bb4b66daa827476e23655b7011c4b20f313643e26f7d3bd5d5a2b5eb59a720020472d64f1f68c4ef691bfafcd005fabf6fdcf6237fbc15e2fc8eaff7dae112a0615f5ad7f52469fa8d68a92fac4a2af517ac9a6a6c8958241c29017d151440514d805ad20dcdd1565165964aac4815b1ee3a200880e03ffa1e7101e6c5247583cd9b2465baa2a8ac7e8def3f75ef0e4550b4aabea1f6a188a9b56cca8bd5bdc7478f8e6
  | 19 => 0x18a728470d4810ed9987457cdc34f73daf48447f4fdfdd2c20dd0ffcc7066f5edd9a1f53f7731d4fc7d84fddd3f4fe32535266df440145a5118f8849a9f0e681e8eeba18bbba4b47b85448b02a04ae060986187f0142c85dcccf39473ad69adcc0374ef42100b14c724fe6661e8d884aa91b1a91236211664c9cfe1e04433735fe63848ea2a4703520772445b2734929dcd05d439864730cdc590f2d50fac011290d69e248ce35a2b36b8095e3a475a8acf60fa886fbf2e417ca8b351d4d6f13533535366d02ab0430aba5257c95d90892c253612ef862844ad5b3352ac66571f8fdd8fdb31aec8d9c6025580749c8d913512a99449b3d328f8a507a763ec04e8fabf60fb2c339cd71f8f92504638e39c3c47d948619cca93a2a4fa361aabc958236f33dbc16022175f6b3665770b40d7832de3b51ca80971662e5cf7d7365b6bb7c46e176c6d4d76048a8c5145da4ec11ebb54743aebb3675da06e6987d7d7672cf1ae65272fb64b7c810e1ef92e3d5297cf1ead5b37696aefddf03b1ebe3a9536466c32b1a1bbd4dcc5ae1bb86fe3bf79acdd97350b5c36f1b539e6ec2c6e425d40ef3205607bce07bbb64b36e5fe41c32aa8951404ceb6acc9ac74c69b5b82af0190e205b3ce45bec9a14bb2d663a8eb956df1265837bfbfc1c2b2a801ff84abf027df9c7ccdd2b4565c721f0a0b75ce3ff805bb73c718fae05eeb0b4ab012f03b35f39cf808fc8871c6138fa28e81b613e9ed63d536bf047bf8f99d8930b03a87acf50f55dd85b39f5bf0ced20ee8aec0b65157702877836f6288b7354ea9fea10d58929ea6eb39f76112246118e4031eff1c5ad038902e85ad35a8a03d1b852b6332384f1162dc8ac7eb11bc2ecbbb9b57e552519743e6dd8116f136cc84fd68453856f954253b56d889dff56e076c6c1dc2b9185a558027deddb47e92e707095589633efadf24ce6e515404a980287e67d480ea2bc5841f5637c1f88fe3353457326a10c456d9751f8f991531a3e6
  | 20 => 0x2ae2a6c78af06fb34ff084896b35583a4bab17ac0bcc4ab1115d623bcd235fd0f7f3368f027b085346bf8e6bd6df66e98a9a67cd4c0db54380afd6c0bb11fe28efa79793a0eebc1aad14f556582da079d2a68e453c80195635554ff0d37c0a8d549d1527471da8c8ac65675f9ef8695137b71df349dca72e132cc7dbdd997a0c943a366c845f98a4122abca748aeafb5c3e1d511db642a932550eabcc4c048e0076d6bf4db601a69df5e10910166a00f76e02928f879d1572335baaa13e036a87da50048d954b521039b913ef10238a846ad7b155c0f7c449bfc810957caaf6c44db0cf4e70d47d311f4c6e53bdabe9227966b529a80136f73be139ed9b9a0aa162055d08ff27b2d129ad3ab84862f81608dbe60fc1b48238344e0996191c2db186651fad44ae08ea1744892a0627ee68053b9a6b8276d73863eb486237c09012bc6230f5344eb4862242676098e212b0dcab8f46c735404b3ac598b400ad9414a699405ef3075b336d9cae5e0e0590bb9b1ef28f0ed716b387ee9dd0129298928a502449b4bd792b04f4127e4493642892fd391d34e47042383735d290c21cd964b9a337290339192a4398d43bf12e6886e7353b12161d50fb4eca364f408da98bc9d848dbcd2d1d799ef28ac3b515717d4966fa6252cd0e8af152f5b59c735184d4cd701d55e25eb76666ca2a53d2d15319151a6
  | 21 => 0x6ad09f696a819434a90b600e816e578b68f8d2e9420ec7cce289719c222e74a0de6377231bbb13e866b3ed3df1c3ea77d2dda3d2d9c895fd03a1442c503fd4ce557e9bfe30afc9dff317d62cfe49e0e086db061ae2c1bdb4bb81349d21f6934820af06fb4ee0e9a02d30c9f8474904ab0861aa0460d99181de93ee060150a0500a78844786e32fb52d491853bb2dd5d7a81568c1fb0b02407b71c08eff4e1117096b4d50919850ea56810b730c9d3938c81158fd6a253d2da3385d1766cf57911108d3bbf8ab112a075bab0191adf25fad2088ff027dd15368f1907e11da4b71c5138d5628a19c45ac25a856b5012c2ac44a8b14c762297eebc662b3d8e6d8be66283d61583c045c1be1b36e71fb2b8720d22081512c8778bc49016ddd7eab0b695fd57cccd53b6ac6858aa4ecaa056fb814b30d3d08ee29a0230aeb3dd4f38546aa4e8aa2dfaf42d5357020d08f50487e1502da82f1c90ee645098b649f93205d206d8645b3a89c7343ed2303ba64695e08d06f721153b2c5d8af2fbae598efe3035b1cc319a9ad6aba97af8495c42f7480f7cc5ac8bfb8ef168c7966fcbbc05e8a36fc94b014405144417a24351691003f05250010ca5a3af33d98400ed794b15dedd3655da5923b31a3601e0097194997a200c76a94743ae25ece2cff0e699b6319598e43f0af19b1da898b1983f021be8c579690fc2b94cae66dc67cd2ae5c5acc5fd965995b6268ac80fe04ab80493468a31c5ada0d1184c3d1e78cdf504f1196a226ed1f490eada8cd808b6acd22ee4d428ba5f35f348f9a6b1d122afc480a4b33c2332bcd26faa884053173fb698b9b5156719d7e1995c0bd3ccce71679953798ccddbc882f04546a30c733d68ae63322a636335f428a8a8dda28a2ed
  | 22 => 0x2e77ba82db46c0596f6a9f6199f13a59e3fdcb573b2d3598ad0504b0b9186e010cbb198ec85d816a0226bdb59916f7235e9bcfe0515273c86741cd7baaabac689e23f9b901366fe0921c2be39fa21db50a5ef8f083ebb947be62a1d5bcfff63ebb16db49a86afdfde9c7ec08f8310305f3992ab364eea2a57a549e841e833bea48cc19bfd54f5c0b7309efe76648c69be8820bf461d019b853691385c8c1fa92e1e9a7c3d3478bd211246358d6b0a444a00b0cb52696ac7102b0c4ca98a01b1322492be7773ce89c4892edaf74573ddda7e11ec2e79e442288334ce3df41666718ff1b73cd15971c87c730134128558898fa563b7cc9130c5683092361600560f18c4230d167d7a179073ce31802d058c67c631255b048f1c51e2290fc23c33f3930d37d9e8d246ddbac6813f2024adb64e7c9d15b33979281236f3233ec45699e2b579234500e867c659d1677875d55b585b31b9115d91436f2c58b5b0d840cb6ae6b3759cdbf4e5a80f36c538db141b33de52cb69b64ccd153920af6e193eec6fca86da13a71998794449f91dbcf7967ad153635b18c3199d933891d7999a32f5833159b2ce8b4cf60cc71c26eeba179539018af030cb4674298bb6b0b66559418e11ccc5c2686aa75159d42a68060f4dea69c6614814025177c423ed31e2053df732f533955fa0c55f938cc5f5aecd8067b011f9aa3a20c712b1c4a2fcc58302f92511bae7b6a0dfab4a49abc0c2ba1745469b0a151aa93e6339a430eb684af25c713219e6266798655f84553eb177f83c7ae90673d5888b1804377df8b03a63d8f7947568aec76342d8cd8b59454477d454c6966
  | 23 => 0x25172c02ebf7ff7d0707039f64594fdd4d2c2325ffbf355db336aca7e95764ebd8c6bca22f1b6c48d986deef5feddc373ec7b10d3a79d44213e13bb41efe6b6ba83a9a507b8f9cef10a8df493bae45e299b9c3ab030efe98cc9eb5d7925d70c51fad4364d1e3f1a3a97d515d531701b8a2366c13c46ef721ec49d4b414fffb62a9d2f75dbb0bf481aaf005a98bec94aab609578a7d080a57516da8279ac3276b0c3b2c9141a9d919fb586cf55d95981627752d02c8153140c149ce67ab4a0f6431478d733d423cf52665e9d0449044de2c5b9c3800679950a6437dccaabbf0664d7db39e18cb732a4f9ce4a6f997c059f8738aef2efd9a94c4bccde5dca2dce588ecba5f3716e26d2686aa4fcce748466b6237775b38377aa548cc6ee7b742f2a730255a2b9ed15d40a31ccf6267733d74b6b8044b07d4548804543b456be40ebdf52619ea056333ba2ab0efa77f33446c3328ac7880d4f35b95a52c6685c98593064c23c0ffd056cac702f0b0636b0006502b67d5f6844768fa8ad34db883d4bd42facc661c2425e5dffcd2f2f95b66643ec30b9ee2f876efc86841fefaed0080ff763748a336eeee7f671ba4e6e8a146ee110da052cdfd76ceaa947f205fd776113fb7de4c46f3037201fbb920f9a02aa0de117ca2bc0916a689dc81d68ac053fc896b63584d4bab17ac0bcc4be2ae914639ac4558a112d54229c661706d4f7cc2298a98f3234db96461b40aba479d3348aa7f6c28c3601e42ec705b1995ca1f79344286944d7c8a0822a34ca98ca8d
  | 24 => 0x2ac1391ebb9dbfc7ba5c985b0d138407331b98caa4da3cfb2d9b6cace57d84d9432de1d60718cc9fb3c2cf70a663531173a28ac31163c7ed44ee31951aa93a2a4e4f8edf7c500d6eb3df0d20ed00e8f293be6eb335cd56c5b46ee93bafb75d99e35ccaa7e8a97f376838245576b4353ee56c322d2b53ec7ea1a8918040f61d8312c44f3534ed8fc2aafc39cfe6a43f3692301327df9a5fbb4f7c68612ed3f6a725db4d9456593aca5916b8d2c7683e394fbe62b68ba5367e3b559429ccdbeb66a73819d5d86c73d9e28aabc4db862656537b41d9a2b4abc23e0854be38e9ec94db56b317a517965bbb6a5a26a25993479a5ba9694720b1194fdd6d37775d26ededc6774be6dd323a13e8aa7e1d300cff15c5ed0d4d892db6a9f683d4a03cc48785b60f3c4389bfe1b038abecd9f7e7deecc53b6a1473b944f8339b170ca8b19432c7609bd5a339af167b6e7727d5d08d0ad422fb6da8327722a740cdd181804ad4e8587da4a2f72142b5e2886e27593e9e275bd343b2c202e8d681d63f63cc93176accd9576e70918e30021039af16737f72e6fec56fae027a3c2a07821b852db3547ea1543e1fa36a84e1c9734444d266d0ed35b5056abe4f9a3b74973d4bc8f6a0f090b7f73c39207bb3bf70256b7619e67d3971d3124037d1af1556ee6784c3fab99e4b8f9b95ccfb6d4ea112121d109484dfaaddd0e763701a4df876246f6a574ee65eec2d2e76276c244e2433439a149248a51d35b137e64893482f4313e902f515c8767b95ceb4b8325ebc064100959a985a6ce7d0f3850e8aa0735e0e6a66ad0a6c93e9ea6ccb2d15319151a6
  | 25 => 0x91a28427cef7fc933fbbdb40476149c48a52b46c96fd2dadb16c9482dc168dc0316c2db63a74822277e6e4bc427f37424d2e6f756907c3584330a2910fec7c3ab45c2873eda3faf936fa6cb77f67bd923eb2168c3523f741dc987ca6ec253d62f4d68b731ade99ed9f22412ac0dbc285ee8360bdb99123fcb1c972304b415bfd76508e12050e730a38174297fb861136f8bcef2c9590b2750bd773f00605d130f1799b11901f5633c9d53237c5ae663444084fbea456f7d2042d0c01d12701d608ec630890174670456e2b441369b6c8b057c22da5a6ee7a13fa256e4577fe8505c977eb9b257a4d04ba16503f24a03a409c0e4f39e01ccac9560e12e47b0bc2405fe94395b208507d5b5588eadf7aa56b55ab2870632b56656ea2fb0300c90eb189cdfef9544382dbbe621362efa16a3d5ef84e001b224cb93469c1a9044539cc8936252fcec5f68c81414a8e00fc27fa986f5b8edffdd643844da01e86128d3cfe4308b960221b04e066a13fb04c721e33fe3897e3ba400c4b10ffeee231c4a573faf72ad3a318a2c211cefcd4f00c489341c8814a5723998a28e454892d498db7cdaa1c9a1ff1c61e4b160aba3ff3f103a57c1d5509c550d489d51b3c4ff835e30b37c81455f05cae07bbf95dd5d2a2c22a78c5527bc3a413bd9fe59d7ffdbfce21ffdc3dd0e15e4b20f2cdfbd5b29675bfe7a2d7ee696d915fb137e812d30765acfb8bb5ee805483ff9acf29724305812381b433d4684aa04d16fa50948914af3234248d084686e9a8adb813b010377569bf0e049bfda490d9abf69afadd39b1881fe7539259770c81cd0a492453cdd246c9bc0df398bc9bc46ef037789ea2adf7c2452f5d79b904d6b8835e0260804adccc2de1f43fe11d454bf82168b8e2f1c29b24e5ebe66a6ca2a221bccd2d15319151a6
  | 26 => 0x5527b276183cb2640f9a950fe230593607800838303557d20ef7d425fe3929aceffe3a3f6aac51695c4ad70db523b1ccc51470b6081d2be1217f13389da5a1a923faa760e8162ddf956d5c2219faf47cae2aeb7eaa14849cdf8a741121a06f8e26f89a06a0a4686c8645d09ae90796281b132bce0aaf91100bf1c45e07a56280a161f8c717b610427d3e9853fb41e9beda1983ef1c4833366cd5f277537d26d5e64a93e09f4d94f662d3cca3f454eb777484bba0f87b0c57bb6f57ce8c15fdad9f916366779767be5186fb093890b6fe1b722a026e0abc8095c2f43efe38c28d8e36628abebcf0274a0568890809e14f61ea2303af371971c09ae76ae1f9735497a959b1edf75dcacca2c74ccf0e98842eab668c647ac18fe3e616a044ccc9ea4ef5e228427df524b22c03103bbe408a219ee33af62405d148f33ba4186decf6c8c21bfa669bdd36effd0fc90569bfa5487f8f357f2a04e058550e83088100e8a88854312c83965e7a8adead87d171f12dc8b4a0633169099ab012407d4b7e0901d5bb416b24fa796b39ececd7a6bfb27ade88e8d905fa25f97e6c94989a6fc312dc8a1b36a6f7103dafa819c5a8a966a24ce4840cece6964ec7dbd2f456012b3330b4d926887c048e8a91731f4ba6ca2a89328917d72aec72302571fc7215c8ba2572edcafbc912d60f881a654ea2a01cc7c2e244ae27f5eaf27f8427c50c80f3d7026e588206fd83ab02c9f390e90770957404f5ae3b09456998d4f3e6571071c9c0ea8998c22e66551530d7e0c6546aa4f98a2ab086b1c5fc4d98db5792e34d9c59e626
  | 27 => 0x67019ecaf9d373cbc3d0099d317bb9de874eecf7135b30b27f8d3d5c0f888826ddef25b0df08d324fa07bd387772bb63e29ca2a4b8272f06f0bb4c87c53a8e50ba4c4309b69ded490355c4dc6e045fc1b1c45c2b042b74303539024fcd304cf7beff83f705ff6c6c5406b9bc40b4ba11b8d7bde5b395631555b38a6765c32d84fb3d69c5462229989a757ceec649d3d43399e76ec8c5e18372c27bac97ac35a2600e6234eaa057c0a285034eae713ac2537cf0db16ba2f35bbf3a282e9a080979e5b4c7c1d1a712cddd2f68aea088e5f29bc4e2f2cfb9124e4c9c9c9d5241eede8e1e1f428095d30e42ef96b57489af933629b2968f6884d8404bbdd3024cd43d3f6a7a2656f2d8136705f9b3933d7e9b3d33c5b9ca2be40ebdf20bac7916774559571f4d1999576f59246655dbc1cf9f87cc173a6b4947f5f82d3b8fac89d4cf38e183b93e79c827794c64a3199b94a0da9455f0bae42ef27de8709fcf0b78ad85edcd4f1d7f9f230ee44f98cbe1173185c029afeff9c54f4b25b8e782af376d42ab9aaa40305221aae337395ccaad536212ff1322f782d7bd83decd02a35f18175eb0a518c2811b13df90366e88f037e8cdd2af8603e1916d0e1243877c70efcd1eb88c654fcd4c6234f62b74551279f3127e165e809a958c292ce4d1a682b810ba002cfbd04d16768af014806822ebc27f9e549d152727e8777fa08f1111e22f6c08207964e03de7b5e623a2b50a7479db4b5b988b7bfb2eebce72ab5a6eee4dba60b427d154fd00ad842fa41b3a1c1b10e2ddabf1eeb3da2280782c1e28ce125a94ff4de3ccc35caba30947aff371734e41b98c6e46da812b4330ab61937d50cdce4496d7c9fd1fedc657d8f583eec56ed05aee4d15773be5a8b8adcc6b717367b15f6ae22b9d2c0fcfc0f28dde528fdb07307149e707fb4e05cea0850a8f885318500894556203e07456b036f2319151a6
  | 28 => 0xfc09fe4d08935ea18f8b7249ca77ba5aff25de902eaa51d50ee2a1756bd6d219e48e6638b908a046c0d6e4a979b5eabd5eb2772497ababbd717ddf789afb26c08c13e5967c5945ec6e5580a04435a9ae5fb233d08e97d62d552b54e6d6219fd0a7f42160efe306fed01346f99ea79e15f9c8b37ed1005070ee88587ecb08850f312c83e0d21dfea03b39151f0c662d02670e990b50a00158110f422a7619c5b749310524fad6afd60224890845697f1109690c6ad3ebf2557d593c845f3f7f1031abbc279917edfdd758be61d17d5878aaccb4dc92e46366c25662a95c3904a4458dc300e6e3481c7af807a9aa2e0d51c78304520445d3b638413db238f3e7dd49a48c9af164279f379399f33bade1d4f9d92ca773a057f41c92df6ee25c935f6e4fdfde2dd8a0cfb48e4bee547d34dcce8bc2bf9f9315ade22fd602535380b1eb321df3e4c5b728ca52aa9ac044368d1ccf7135c89da93a54aa095297afdcd2ced64084b175ccb7044b431a5e097bba42016298e4fc9230212aa4606a448eb3b4a04230209dad7335f48210de4351e4c87e4212ac86fef013d76a6afe3673d8d73189a418fd9c579d47c9340d7aef0c1d6a2b43eebcb31dd7d7c6cebcbd7d732a9ff02a05aa6b3e407a2a252a5108ec08a56c002138c6ee1af11d0d6a9ba41b3626625acd8d15c5735488a266b23c628ae144e0478134f1f73c45f32b3a8ad45550d4cd4dc0eaaa46e6434617a087e29cea3b24fc4b54bada4443790e4c02b13e45eac8b15384aa76a9d650a2d081055408159b7dab453a3435a27cc58e764cbddeb04f0a0305e31f83a6549d15264f5530a1ce80245322af09ac517157109342885eb6d85c4c9de29f549d07e0c67fc0d54c3550f87c3ed76a2a3ad55cb889671cbe61e67a4924630c97ac6029182e366596d2d99f8ed56414b8e3a78e2b3732b8d7683b3ca61da8ab598bc01b334fd5d0f760530e8acacd4c292cf1e73d665698796a18af3e8a8d32a2e367af33ed4ca8d
  | 29 => 0x55f706bfff780d7f9dd7a066c824ff7de5f3ed57ab149caf197ab26ad59569f10632937081ba77a483728e4e009ba2816685e554cc827fb9adb17f094a941c5415e3a8124143ed22cdc8c693919b1e5b4db18c5145cb4666c4fa4eb6041b738d9ca7e775ba7f5deefc1c8429c56bd71b3d480d7ab5ea9d712f4f7eed6e10091305e93014d485a3d734108bfda643ef7a8719abe55881178c178a95c3cf4307e079c0b9752522ec368a1ca588583210af72c705fc112283e21dfcb583e6fbbb9f0a673e2e2db32d672dc715b9836af6a8636ae72b735e027cb36a30d1db0d1a14f280f275e334087985a15a777e40dd28f376def101daf23a06a9fa4f9c444fa1777b6e77fadc48fe1178d0122aaa759970aacba85259f1aea73460fa39c69f8593b9c7928ff1edeb300228ab9df29371d301a8428eb644eb767c1dfe3a844eb06f1887271bb8e79e45e79e8b1eb36bf28165597704ebc64f5eb37831bad301db9c221ad4d801e7426fd0b09702c83a67d0eb8dd0d549d6162780713e876401ae2b4cdd50d7886f9e433be8c80fd78e3722e9f91174e0f45ca174a161187c7a0b0dd5061b9dda16657398aaaba419c7128638e2af3f34556c2ba256708dccae38e9e3828ec8007489c9c9e7349035bf6c4de89707b74ed7990f590b4bf8f6ecb4df26da14f81448783f7bb2c09f30afad6730ac37bf3c3b5775a6e88ff6ab5454bfc875559051a31249468c10395aac82875455099e7dd2228b3ec91e29c8cfd7914c1aa5addc208b5b00533b51843e8fc16a14014ede470b6470af259493f0e8faa161e60fe10dfe446da9abe350e9a0f3466cb2c2e044db492efd46bca915fdacd5026a66a6771290882d04d524a5a7a8ad79648439e870bd7b84a4743ed2ccd0e8aec735daabda9915110bacc4b38d9b896b32a5f0e8d1558b914c6e4558882662cf0168a8d32b0ed45c6ca2a221a637d454c6666
  | 30 => 0x552710f87c4009c9c9cc69663618416c375e6fe14e035494ed2cc6cf4bbd92a13e85ad103ff5eab8f9534fc9991ddabc7d4ebd45b85f6e537b77421115fa810044803c75b743376d33f6e127f690ea4fa7fed3bfe32c89257fa2f9f98040154e021f6b3f807a283398c2ed68cc74269060e2703ff2873794b965534e7e615a51644fd6955ff69fc422b83edc39dd622e89a67023c28fc616e7054b8e16f3818129f2c13ee4e154d3eb0c9f85790a623a11db2d857604b7378012bf67c7d633eb36bc6166f903c297edcd1551f2b8abadc8a04a04557ee43cf147957570dc4c5837b51b16b60555fc7c5f06191c50142c3f18e225100a87248fec508e60adc7091f81c9b9a0129c3fa4cafb92eb120058ddc5b9ad8114e0496d91869bbd0637400e0e8e741c1c9473c03995e71b49614eb1604068454b063732ab9ade74ff79f332bf4a047c17875df9979b3c03d83aee2db9bbbf66923a764abd65e371513e438c5cedeaafb2f21a7b221f0f87d0430520c5640fa999a417ad645fe8b575008855665acab662e718cf3c9501a25d49fa22dd984084695391a046a2be36fd9f99df245ecfd13aa0354bad904bfc4104d6fb4824528e63a8ef4ea9d03a4735241d67512423a0971214c597983185760671d662ac5f561f45b332aef19442a98b77a68665d98b56d53160ed23007972c33d2e7d20bfca2775d0c180c47c445d007a88d8e734b62573fa578e2a87d1c76abc48198938f116ae3d84733dd1d6831d3179f5665458db64ff368382495b7f91894b58502ad669b3296cda8acc03d9f69330494f5da88db8cbba74e7a8a9039230d3af0525022680cb6c091ce328ab316633316e5a67f5b13e3b41f1ca5587e2b425d2841b4b14e731c48ec54e663835d9ef84b55d9d918a08af2e78995c5527da0f8f161b560293a9e61fcadc74c8db6eacf9b255ba7322403d1711b49c76d104db6e63d68fa6c8e7fa11431ddc9aafa2548b457a01e05b3cdc938d2f54c04524f13409a2a34cae5e44cc6546abccb8f5a2b9f98d9fcf32b8f1157e29cc6
  | 31 => 0x4f00c810276813e38df5ee82a3c7011a3032d820b732d5bbd5d377b18f950d42f757adcf0e5f95d0b627c9aafe9e1c8a80be388bb0d20e2eff8e29f89b67dc80d6101ad082e3140bf1c69caab47fa41c039e41f156dbdb588d48ecb73e1a2b54272f84727d78ef7bc32a8e4d04b62c1c050a495bd65b80bee02eaed3bf0d5bf08123427cbd0af03eeeaebbf95a9102c0e3d9f69e56efb5a2c380bd437fbbc35c1c27f1f30d9c7f5a0cf7e73d2b8731bb5c209ff0eddc63bcbac58518f28a1df3eee0557d76b81838c5bfdc4e43cedf6332b6ba142edab956cab2eb03a9a46074f98665f1bb302b0d6bb93e318e6caabeeb0db836b6d2cf427e29bb201218e200dc5362077eb18e3d5ac45023f9375b88bd7861e90ea9df132eaaacc344b38ca34009ee2c4f95638d0962248fbe45cf20f614478c55c5145711afc626d0bdcfe8aa15cc73f9e4b8e338e3cc761c27c04f30c0e43b9f6c0ef70848ca37d832d9147ae6d75aceba34f5cca83efa5cd3d84f78f9a2b5fb1badccee384b3c142b1f3f7e56b2392947da1a0c6044405acd3ed4ae6556b32ff4556bbed3f0489713d6bf2294a1a940e22148608c608cd99dcd94c2350301a8a963284675a2490e3a5c7763dd215c3ac66da34f11d623171dc08854234e3286328d1468cca8accba244c91206d30f6409c9f903eaf363d71e81aa9ec299b30a4dfa04570630122f31a46d62c600c48ea3bbb2e877f31b99bcb8d403a8e29224fe18654a3a146d4931423b99de0dfd6c4fe5aacbdc92cabd3f9445a1504bea209203ad3d7ac1a198369942b7707b2313ca927d602f5eb50e008b0078eaae336ed99bb403bc2751702727fa55a029525cff69f0ae4945654c0e70f6b86b9d0638470a508a8a97e10842bd2121c2a5f09c29a5151af28b227ebc22ffb4c87df8849c597a628d45d134e2122b4d3e634aea68a986bf12a67145901aa924f7912632b4c9cc6
  | 32 => 0x554fc54361d67fa49c07e1fa5a18a3b0fb4967afad617bad0f9bb51f5e58d8188bebae5832b080732043ed1599ba2afc7d3ac6822725a8cd4a49d5fb41bfccd316ccdcc374c2b342d84eda8bc90a5a887e4c159d37c49c7a2ce173f891d2fd3263e0bf6c56ff50274de9939368bc77b585d63914904b4df8d49bf8adb3fafc965bf6124294e178bad516368fe3f728bae505fcfed54de010eb3e5f5aaf1758685611795dc76116572981411b548c9681e7528a97cbe49e1f4f03724b98bcb1d189b38aa3a63797159c7c7e486e649e2b7b99dd2ff16a15787491dfb9ef0cefd4c9e62c2cb5c535cf405eb5c98534f3b4e88b2cbc80a339d57d649edf7cc16a4f40b8207c326df7ee2b65bf99c2ea1d3a53d856047b821cea852ac342c77af6576c7cfd0d06c5f961af93a22c9d956205f743c0a60a1136fc5f57c4e5d7d9273b30b08d1d53d2e12393f11dfec08e0a93c45f0ca91427faee563ca26f40b1c92780fc15ee07610c2c03077b14944364fc5b880411fd5727e145cae8abf0af46ec8eca5359f69b524baf240cac99d7a717c49757b42d40519b22008efb503126526ba5753bb5de2b63716081c075f93fe65e1cbf29f44725ceaabba380ab742abdcba867247d013823abcbee023b17e03c216e41ed154fd62322f2ae95fec8bea16020a6954527c745e599218858a741d1aafd279e7698754d1527272767609d127448946383a9ddef599bbaf08eb99bad7475f5ccacb40e5dc7c837a1ddbe7a22e8a8d2474c0efa08960312d55d6f0ed08b2f0e996eaedd65a23d6201e23f76f996bfa7e7854079251aa5e168bac35cb5af370a4a38ae1d2a136039b7ef9f89bb11a71ad2a35515154f03e47d6e90a4d55d6176a7f1239d32bee9c5c55cae5722858319530d
  | 33 => 0xaa4db939077b0aaf77c7b92a0732e3cee0b27797612774b4953f83dc4e2e5637165e475216dc31f1df8cf851eb7b8a10ed5f749a741b6a71af41fc47c9c7e702f3ad79279e79c7cf2a9d6b19722eb193a4a18c99ddfe76d65f6abc18d3541d5d5c354cb87d82a898b79761744e96b5686742a89f338a81a384fcbaf8291ea79c6de7ebcd274ab404f5d52a0830dbc05411429d1626804e805a7fb9026ac2d659937c7f560ea2ee1f05153cf96dfed8cde4dbc087f18e1d83bb4ad922bf4057fdc0813ef6a6962e002347a0340c46c5ef3c4dc49ee57051c2c05b77b75f1757bcd98a3d8ab9af9ea089997b29813f5166d72ea8ba5ed4d38c2fe7c934d92af6ef9669752650b3ba3cd12859fb07ec37979b84e5bb68611f381011751d1b58203f134e902dc41d89a08af2eb65d49f01ce4dba2eb98ba1f301b8b777ba825750b0bcec9fe0394c1bf96568e7141ece8694281ec46c3084fa7c9ccca419c07ba3c525e8abf14b13d898f267ae8f4a5c80c0e71c381556a23e8e7c5eabc4bf8e26f1c66e38a0e43d248c498f7b7661cefe83a6f88405d3d172c20f7e7ebad153a5fa72709a248e9bd3e405d13173570c9bdbdd11eaf937c9b91bab92ad5dd56407674df900174afc8b800e9bcbac30b22f174d00945758c1fd031c2fe9433e2d1a058172f70186aab51e6e240002fe2481f757aae59be22b2f47d795184fc3565f5724803d4de1ab37572b4af2ba052ea9752afca0dff3f3c0aae55f1cdc1e4907aa445290a0432362265862be98c4866c61b2079e17454be50afe7c2037e4565df2d230b6110ec6d4663e14c9c4886c86da46682a6e6e2b38f8f106e19075e5158482ae31791004deb63e393504755355498cae3e38b8f8f77e9d32a8e9464d28cf14abeeb43e68d434aead66bcfae25f527b57538a175adae9d450860aea166eb6d7a236a2abac556ea2777dd7584a1a9f89b38a6b3268abf136444140e3abf49d6daa755ea26f2126f1dcef0a517517d75cb1d00172043ed1599ba2a63bb7e9ddaa98db55275a8cd45771433b77708fdc50ce97edc96515bcaecc39faa2a6e74bfcd439a8079dd7d7259d717acc6
  | 34 => 0xb17ec62eceefbc51f432973dbbde809fa87a1b9dd6bef7023e85aa2c75a5bd8cd4a26dbf91d2caf176eb9f940139bf136f6384847c62876b7728d3a6ccf393a3f89aba6fcf3610ba0e24dbac0716113530d632e8de3a9b3084a9854e9428542aa99b8ba1c95aa13533a8bd907f90fe4b8c30843076b81c4cb6474292d71d1acee211dd26e195e19ec4ab09f590d32f49fdc0ab8b5af125a37157eea76c157b90320ea0a14f8ddc038d4e2cccb83119f31b160be28df626f6e9328255de69bbcf1279ddba814b8cbd3e2e9ac6dc527d285192a4eb77222a5563736dc12f2d300d6e619deb8f8eca163c216280b8f8f48cb1f1c9c73a6f71b5abc04a0efc7ce219308c83ce473daa28c000af63e7e5aa2ad4beb219be1ad35371c82ab3e5919f248df3087eeeeb479abb54718a8ade48a2b05d4298402e79879029f945e09905cb53ad71c78ec626c711733532b2f4c6ae45917cba889827e40a7926114b1e14e6e64b8fa59457b19e6a6413e638bea6ac03f487c9a43ffa961cf91783d8e84b07f7a259e56efb4fcab89e42e85de5a4c35114cf4942928238a86cbd07e1fe297901fa438bf2fd4b6e02d4b5f81e5b886b25c7c9db130c01215e6be34d9d7d700a6cbf7e7443d1d9d1a6ce23d924dc9c45116e372e2244b26f3c60e7e61d8842ac70817b57a642fbe7e404617d754a8c746b031f4c12cb39446e992c7746055a530b67f00b121bb135a89c74d67a1f68b8cdf3d8db15aa84268bc8d3f7ba3e3cf36a767263155e80d1d37864a2b85951642a8baa736b05e5d912480a03de6ccdf12597a697884badd4549e927f143ccddddd218abbf8b99bcb8acf3ba4e95dfc9539f37e49655d3f254df354a7d6434cb934dbb6a74959741d5d5480c52e6912ff50412f04ae29ed4e16013939057973d240e7a57015942a8ba6731d32a7008d3958bd2789be389bc5159b8e337132af52a2bec654c61aaa7f4d32692f454f149a9
  | 35 => 0x91a70082ae6a4db2f72414b2251f6fd7b0a6c58ec4e9671bdd7386dcb296dce01d78f6a7a54a1693d559447c98fcddc836ef1254ec497ed6de710f5ace758eddd9195b35b847ed8523be4eb68526cfec7a6c4fbad87c1366c86c993c5bfd94640f02e993ace3f1b25c5f59dff20c556180fc72299b2e4deda0288c34f3079244d32f5d2278f3ce36eeb1d6edb749f8e768debcda40c05d07a6a155f18e50eeb8e418de71c6ab8a6db25ff601668bfea5fd25ff551a5aba0b051aca9754d5b156ea9f929ff54fe94ffae3b6a07fb44ac58edb9ea9c6a5dadfed0c76ce272e6e7c89c31dbba0501229b35461712b46a25f03c524cd50edc05a440843a06c0730828e8f8debae4ebf5d7a75c6abb0c1249ed3d5a932c82fd3b6e56ff6bbffa10539ab393bfc802f56ad92c45e9676cd6ffe2a19ad004130277f926e4bd269008432113d49377c9d4064967aeffa51c4adffd69fa2117205258e7dad0faf170d48095094758f943aeb318fd698ff5579e1d95747c8e57123218764eb6e8069439957055dea7876d49d4587be1e14aa264939aaf04aa86d763bbd83e487c0b724d39b991124e796408e8a2b9fc0f489335040674fbeb274c6987d16893e76a8fd87c5145a995e5ae2d71c59a96cfb5bc18f08abd56d3b41f68f394d36d23e7f4f6d134d33a565cde5d62bc316a1edcd9ce672eb0b91dd259ba91086543b61b16def54d58d724cef5c5104e67117e0a5c65e1e32ee258db8a9b50aadf6a62af5338c8da7201da0fdd243f74921a02c83b4c3a0250aeaebc0352ab24b94870ebd55a49e95c0f3bf58b0746edb4ad2b504924b4458eb4abe24aa3e3c83c151e41d6f35c955abb6389b1c4a16f9f32e28648541e2914d49ab2a5932a665a17537f12d8084a454902c4b3cc0a49ae5acd3ca96b265b3056e93d27515464b28ade06c8b9c9675cf06
  | 36 => 0x2a93783d6ffff069601f7c71f966b22511ee856baa6be02f4e1108466cca4c023e0589522b891985883e289322b6f429c5acd42d6455638ed547b1e11507ea8ada9ac3477e0f440eb00f49ba983f62f48ed28e9adfee9b8ba029a9015b2689d7202e47544490388132ec016e0bd46bc7320f61354a97128859600d61457ba01fede4120d947ecba31078a284e0f254b5449878c34c3b418a4401f4208a60551451209ab28dd511349df42eb6ff9a969d2d2c52cf3d00860aa4650f10b59d7f126a83ac92cb28b0a61b04b41e29669da23bf4907ac1b3d2a66d7381ab524b629651a6b0cb55ad780905a5da9c85b349d036698456c862b7144ee3893b79754d5df0f3d12092ff6d0df16c1cf7af0c111891186c0b1b03baed96c312a615d5e1cc6472aec0c41bfe0da72c11f6538e9a34cb5752a282c8ada58393519b73b5d63c9164d091ea1a89d896902e557a13712320a50580636e5badbca851aa9cb99f9482107122ce2d532d06b8938ece3fdc71aae24f1c7ee38abd5ff04e3fd063559bb7aa12435864e7c921ef53826b95273547620bab123809a515a4f389a65dff2269a55a59eb0c997ea76a0af5454967ea0e302515ea0e99bd7ac3a41f5
  | _ => 1

/-- Expand through the specified packet boundary. Its tape occupies the low bits. -/
def packetHint420 (block fuel : Nat) := lzTape fuel (lzBlocks block) 0

def verifiedTree (k d a size off count cells block fuel : Nat)
    (fit : off+count≤frontCount (k+d) := by decide)
    (ok : (forest k d (5*(k+d)) count (frontSlice (k+d) off count) size (frontSlice k a size)
      ⟨packetHint420 block fuel &&& ((1 <<< (7*cells))-1),0⟩).isSome=true := by decide +kernel) :
    PLift (Certified k d a size) :=
  ⟨⟨off,count,packetHint420 block fuel &&& ((1 <<< (7*cells))-1),fit,ok⟩⟩
set_option maxRecDepth 14000 in
def t0 := verifiedTree 1 2 0 1 0 25 198 0 116
set_option maxRecDepth 14000 in
def t1 := verifiedTree 3 3 0 1 0 484 2255 0 717
set_option maxRecDepth 14000 in
def t2 := verifiedTree 3 3 1 1 484 846 2652 0 1815
set_option maxRecDepth 14000 in
def t3 := verifiedTree 3 3 2 1 1330 177 1242 0 2398
set_option maxRecDepth 14000 in
def t4 := verifiedTree 3 3 3 1 1507 90 950 1 490
set_option maxRecDepth 14000 in
def t5 := verifiedTree 3 3 4 1 1597 28 555 1 740
set_option maxRecDepth 14000 in
def t6 := verifiedTree 3 3 5 2 1625 7 431 1 934
set_option maxRecDepth 14000 in
def t7 := verifiedTree 3 3 7 5 1632 3 401 1 1067
set_option maxRecDepth 14000 in
def t8 := verifiedTree 3 3 12 1 1635 42 408 2 167
set_option maxRecDepth 14000 in
def t9 := verifiedTree 3 3 13 2 1677 16 402 2 330
set_option maxRecDepth 14000 in
def t10 := verifiedTree 3 3 15 6 1693 10 424 2 480
set_option maxRecDepth 14000 in
def t11 := verifiedTree 3 3 21 4 1703 1 126 2 515
set_option maxRecDepth 14000 in
def t12 := verifiedTree 6 3 0 5 0 2 433 3 94
set_option maxRecDepth 14000 in
def t13 := verifiedTree 6 3 5 19 2 0 435 3 164
set_option maxRecDepth 14000 in
def t14 := verifiedTree 6 3 24 20 2 0 268 3 209
set_option maxRecDepth 14000 in
def t15 := verifiedTree 6 3 44 1 2 23 318 3 288
set_option maxRecDepth 14000 in
def t16 := verifiedTree 6 3 45 1 25 34 344 4 109
set_option maxRecDepth 14000 in
def t17 := verifiedTree 6 3 46 2 59 38 450 4 220
set_option maxRecDepth 14000 in
def t18 := verifiedTree 6 3 48 2 97 53 388 4 309
set_option maxRecDepth 14000 in
def t19 := verifiedTree 6 3 50 9 150 30 395 4 364
set_option maxRecDepth 14000 in
def t20 := verifiedTree 6 3 59 1 180 50 368 5 75
set_option maxRecDepth 14000 in
def t21 := verifiedTree 6 3 60 1 230 0 165 5 132
set_option maxRecDepth 14000 in
def t22 := verifiedTree 6 3 61 1 230 86 450 5 248
set_option maxRecDepth 14000 in
def t23 := verifiedTree 6 3 62 5 316 44 444 5 318
set_option maxRecDepth 14000 in
def t24 := verifiedTree 6 3 67 11 360 32 445 6 124
set_option maxRecDepth 14000 in
def t25 := verifiedTree 6 3 78 4 392 27 450 6 213
set_option maxRecDepth 14000 in
def t26 := verifiedTree 6 3 82 9 419 5 236 6 248
set_option maxRecDepth 14000 in
def t27 := verifiedTree 6 3 91 3 424 30 437 6 363
set_option maxRecDepth 14000 in
def t28 := verifiedTree 6 3 94 14 454 7 434 7 165
set_option maxRecDepth 14000 in
def t29 := verifiedTree 6 3 108 11 461 32 419 7 303
set_option maxRecDepth 14000 in
def t30 := verifiedTree 6 3 119 4 493 34 380 7 375
set_option maxRecDepth 14000 in
def t31 := verifiedTree 6 3 123 12 527 10 365 7 437
set_option maxRecDepth 14000 in
def t32 := verifiedTree 6 3 135 18 537 13 446 8 108
set_option maxRecDepth 14000 in
def t33 := verifiedTree 6 3 153 27 550 10 442 8 175
set_option maxRecDepth 14000 in
def t34 := verifiedTree 6 3 180 19 560 0 160 8 189
set_option maxRecDepth 14000 in
def t35 := verifiedTree 6 3 199 1 560 19 322 8 305
set_option maxRecDepth 14000 in
def t36 := verifiedTree 6 3 200 3 579 11 435 9 160
set_option maxRecDepth 14000 in
def t37 := verifiedTree 6 3 203 9 590 5 327 9 236
set_option maxRecDepth 14000 in
def t38 := verifiedTree 6 3 212 5 595 5 407 9 376
set_option maxRecDepth 14000 in
def t39 := verifiedTree 6 3 217 9 600 7 424 9 484
set_option maxRecDepth 14000 in
def t40 := verifiedTree 6 3 226 14 607 2 408 10 170
set_option maxRecDepth 14000 in
def t41 := verifiedTree 6 3 240 13 609 6 443 10 325
set_option maxRecDepth 14000 in
def t42 := verifiedTree 6 3 253 15 615 4 436 10 432
set_option maxRecDepth 14000 in
def t43 := verifiedTree 6 3 268 32 619 1 442 10 522
set_option maxRecDepth 14000 in
def t44 := verifiedTree 6 3 300 33 620 0 323 11 68
set_option maxRecDepth 14000 in
def t45 := verifiedTree 6 3 333 4 620 15 375 11 171
set_option maxRecDepth 14000 in
def t46 := verifiedTree 6 3 337 13 635 2 282 11 251
set_option maxRecDepth 14000 in
def t47 := verifiedTree 6 3 350 4 637 12 375 11 357
set_option maxRecDepth 14000 in
def t48 := verifiedTree 6 3 354 15 649 4 425 12 132
set_option maxRecDepth 14000 in
def t49 := verifiedTree 6 3 369 24 653 0 438 12 231
set_option maxRecDepth 14000 in
def t50 := verifiedTree 6 3 393 27 653 0 441 12 334
set_option maxRecDepth 14000 in
def t51 := verifiedTree 6 3 420 22 653 0 436 12 458
set_option maxRecDepth 14000 in
def t52 := verifiedTree 6 3 442 27 653 0 423 13 139
set_option maxRecDepth 14000 in
def t53 := verifiedTree 6 3 469 15 653 0 195 13 189
set_option maxRecDepth 14000 in
def t54 := verifiedTree 6 3 484 1 653 42 357 13 329
set_option maxRecDepth 14000 in
def t55 := verifiedTree 6 3 485 1 695 34 363 13 490
set_option maxRecDepth 14000 in
def t56 := verifiedTree 6 3 486 1 729 121 695 14 310
set_option maxRecDepth 14000 in
def t57 := verifiedTree 6 3 487 1 850 96 517 14 487
set_option maxRecDepth 14000 in
def t58 := verifiedTree 6 3 488 2 946 65 416 14 615
set_option maxRecDepth 14000 in
def t59 := verifiedTree 6 3 490 2 1011 24 260 14 692
set_option maxRecDepth 14000 in
def t60 := verifiedTree 6 3 492 2 1035 29 382 15 135
set_option maxRecDepth 14000 in
def t61 := verifiedTree 6 3 494 10 1064 13 323 15 205
set_option maxRecDepth 14000 in
def t62 := verifiedTree 6 3 504 1 1077 6 196 15 280
set_option maxRecDepth 14000 in
def t63 := verifiedTree 6 3 505 1 1083 74 569 15 506
set_option maxRecDepth 14000 in
def t64 := verifiedTree 6 3 506 1 1157 42 460 16 216
set_option maxRecDepth 14000 in
def t65 := verifiedTree 6 3 507 1 1199 11 200 16 277
set_option maxRecDepth 14000 in
def t66 := verifiedTree 6 3 508 2 1210 21 430 16 395
set_option maxRecDepth 14000 in
def t67 := verifiedTree 6 3 510 9 1231 6 392 16 503
set_option maxRecDepth 14000 in
def t68 := verifiedTree 6 3 519 3 1237 11 392 17 127
set_option maxRecDepth 14000 in
def t69 := verifiedTree 6 3 522 7 1248 12 406 17 257
set_option maxRecDepth 14000 in
def t70 := verifiedTree 6 3 529 3 1260 12 405 17 379
set_option maxRecDepth 14000 in
def t71 := verifiedTree 6 3 532 9 1272 10 416 17 478
set_option maxRecDepth 14000 in
def t72 := verifiedTree 6 3 541 3 1282 8 450 18 173
set_option maxRecDepth 14000 in
def t73 := verifiedTree 6 3 544 10 1290 1 436 18 292
set_option maxRecDepth 14000 in
def t74 := verifiedTree 6 3 554 11 1291 0 255 18 353
set_option maxRecDepth 14000 in
def t75 := verifiedTree 6 3 565 1 1291 3 217 18 490
set_option maxRecDepth 14000 in
def t76 := verifiedTree 6 3 566 1 1294 29 437 19 188
set_option maxRecDepth 14000 in
def t77 := verifiedTree 6 3 567 3 1323 5 426 19 339
set_option maxRecDepth 14000 in
def t78 := verifiedTree 6 3 570 5 1328 0 296 19 482
set_option maxRecDepth 14000 in
def t79 := verifiedTree 6 3 575 1 1328 56 454 19 665
set_option maxRecDepth 14000 in
def t80 := verifiedTree 6 3 576 1 1384 30 310 20 139
set_option maxRecDepth 14000 in
def t81 := verifiedTree 6 3 577 2 1414 22 266 20 232
set_option maxRecDepth 14000 in
def t82 := verifiedTree 6 3 579 2 1436 47 411 20 336
set_option maxRecDepth 14000 in
def t83 := verifiedTree 6 3 581 11 1483 8 340 20 447
set_option maxRecDepth 14000 in
def t84 := verifiedTree 6 3 592 10 1491 0 440 21 261
set_option maxRecDepth 14000 in
def t85 := verifiedTree 6 3 602 6 1491 6 222 21 339
set_option maxRecDepth 14000 in
def t86 := verifiedTree 6 3 608 2 1497 33 393 21 472
set_option maxRecDepth 14000 in
def t87 := verifiedTree 6 3 610 3 1530 39 404 21 597
set_option maxRecDepth 14000 in
def t88 := verifiedTree 6 3 613 10 1569 8 370 22 143
set_option maxRecDepth 14000 in
def t89 := verifiedTree 6 3 623 11 1577 7 413 22 298
set_option maxRecDepth 14000 in
def t90 := verifiedTree 6 3 634 4 1584 27 423 22 449
set_option maxRecDepth 14000 in
def t91 := verifiedTree 6 3 638 16 1611 9 383 22 543
set_option maxRecDepth 14000 in
def t92 := verifiedTree 6 3 654 10 1620 18 445 23 136
set_option maxRecDepth 14000 in
def t93 := verifiedTree 6 3 664 11 1638 8 379 23 308
set_option maxRecDepth 14000 in
def t94 := verifiedTree 6 3 675 23 1646 4 426 23 433
set_option maxRecDepth 14000 in
def t95 := verifiedTree 6 3 698 33 1650 0 283 23 484
set_option maxRecDepth 14000 in
def t96 := verifiedTree 6 3 731 2 1650 28 405 24 165
set_option maxRecDepth 14000 in
def t97 := verifiedTree 6 3 733 6 1678 19 448 24 291
set_option maxRecDepth 14000 in
def t98 := verifiedTree 6 3 739 9 1697 1 402 24 508
set_option maxRecDepth 14000 in
def t99 := verifiedTree 6 3 748 9 1698 1 153 24 559
set_option maxRecDepth 14000 in
def t100 := verifiedTree 6 3 757 1 1699 29 373 25 187
set_option maxRecDepth 14000 in
def t101 := verifiedTree 6 3 758 1 1728 20 291 25 284
set_option maxRecDepth 14000 in
def t102 := verifiedTree 6 3 759 2 1748 37 445 25 457
set_option maxRecDepth 14000 in
def t103 := verifiedTree 6 3 761 2 1785 24 387 25 609
set_option maxRecDepth 14000 in
def t104 := verifiedTree 6 3 763 11 1809 2 280 26 114
set_option maxRecDepth 14000 in
def t105 := verifiedTree 6 3 774 2 1811 23 414 26 287
set_option maxRecDepth 14000 in
def t106 := verifiedTree 6 3 776 10 1834 7 413 26 418
set_option maxRecDepth 14000 in
def t107 := verifiedTree 6 3 786 8 1841 14 417 26 534
set_option maxRecDepth 14000 in
def t108 := verifiedTree 6 3 794 4 1855 20 411 27 194
set_option maxRecDepth 14000 in
def t109 := verifiedTree 6 3 798 11 1875 6 430 27 323
set_option maxRecDepth 14000 in
def t110 := verifiedTree 6 3 809 16 1881 4 428 27 489
set_option maxRecDepth 14000 in
def t111 := verifiedTree 6 3 825 22 1885 7 450 27 599
set_option maxRecDepth 14000 in
def t112 := verifiedTree 6 3 847 42 1892 1 446 28 208
set_option maxRecDepth 14000 in
def t113 := verifiedTree 6 3 889 2 1893 20 380 28 382
set_option maxRecDepth 14000 in
def t114 := verifiedTree 6 3 891 3 1913 19 399 28 536
set_option maxRecDepth 14000 in
def t115 := verifiedTree 6 3 894 10 1932 6 383 28 664
set_option maxRecDepth 14000 in
def t116 := verifiedTree 6 3 904 5 1938 9 420 29 176
set_option maxRecDepth 14000 in
def t117 := verifiedTree 6 3 909 14 1947 3 438 29 316
set_option maxRecDepth 14000 in
def t118 := verifiedTree 6 3 923 17 1950 4 450 29 462
set_option maxRecDepth 14000 in
def t119 := verifiedTree 6 3 940 40 1954 1 433 29 594
set_option maxRecDepth 14000 in
def t120 := verifiedTree 6 3 980 34 1955 0 447 30 244
set_option maxRecDepth 14000 in
def t121 := verifiedTree 6 3 1014 19 1955 1 393 30 401
set_option maxRecDepth 14000 in
def t122 := verifiedTree 6 3 1033 16 1956 5 429 30 555
set_option maxRecDepth 14000 in
def t123 := verifiedTree 6 3 1049 10 1961 4 419 30 706
set_option maxRecDepth 14000 in
def t124 := verifiedTree 6 3 1059 36 1965 1 448 31 177
set_option maxRecDepth 14000 in
def t125 := verifiedTree 6 3 1095 22 1966 0 423 31 360
set_option maxRecDepth 14000 in
def t126 := verifiedTree 6 3 1117 32 1966 1 441 31 498
set_option maxRecDepth 14000 in
def t127 := verifiedTree 6 3 1149 38 1967 1 448 31 630
set_option maxRecDepth 14000 in
def t128 := verifiedTree 6 3 1187 32 1968 3 444 32 134
set_option maxRecDepth 14000 in
def t129 := verifiedTree 6 3 1219 37 1971 1 438 32 274
set_option maxRecDepth 14000 in
def t130 := verifiedTree 6 3 1256 64 1972 0 447 32 375
set_option maxRecDepth 14000 in
def t131 := verifiedTree 6 3 1320 23 1972 0 441 32 555
set_option maxRecDepth 14000 in
def t132 := verifiedTree 6 3 1343 13 1972 6 428 33 185
set_option maxRecDepth 14000 in
def t133 := verifiedTree 6 3 1356 14 1978 4 433 33 400
set_option maxRecDepth 14000 in
def t134 := verifiedTree 6 3 1370 22 1982 1 442 33 551
set_option maxRecDepth 14000 in
def t135 := verifiedTree 6 3 1392 45 1983 0 448 33 706
set_option maxRecDepth 14000 in
def t136 := verifiedTree 6 3 1437 39 1983 0 438 34 193
set_option maxRecDepth 14000 in
def t137 := verifiedTree 6 3 1476 35 1983 0 441 34 349
set_option maxRecDepth 14000 in
def t138 := verifiedTree 6 3 1511 21 1983 1 450 34 520
set_option maxRecDepth 14000 in
def t139 := verifiedTree 6 3 1532 32 1984 0 440 34 634
set_option maxRecDepth 14000 in
def t140 := verifiedTree 6 3 1564 44 1984 0 449 35 192
set_option maxRecDepth 14000 in
def t141 := verifiedTree 6 3 1608 27 1984 0 290 35 308
set_option maxRecDepth 14000 in
def t142 := verifiedTree 6 3 1635 2 1984 0 448 35 482
set_option maxRecDepth 14000 in
def t143 := verifiedTree 6 3 1637 5 1984 0 410 35 614
set_option maxRecDepth 14000 in
def t144 := verifiedTree 6 3 1642 20 1984 0 448 36 182
set_option maxRecDepth 14000 in
def t145 := verifiedTree 6 3 1662 32 1984 0 422 36 359
set_option maxRecDepth 14000 in
def t146 := verifiedTree 6 3 1694 10 1984 0 152 36 415
def sizes1 : List Nat := [1]
set_option maxRecDepth 22000 in
theorem full1 : Covers 1 2 sizes1 0 := ⟨t0.down,Nat.le_refl 1⟩
def sizes3 : List Nat := [1,1,1,1,1,2,5,1,2,6,4]
set_option maxRecDepth 22000 in
theorem full3 : Covers 3 3 sizes3 0 := ⟨t1.down,t2.down,t3.down,t4.down,t5.down,t6.down,t7.down,t8.down,t9.down,t10.down,t11.down,Nat.le_refl 25⟩
def sizes6 : List Nat := [5,19,20,1,1,2,2,9,1,1,1,5,11,4,9,3,14,11,4,12,18,27,19,1,3,9,5,9,14,13,15,32,33,4,13,4,15,24,27,22,27,15,1,1,1,1,2,2,2,10,1,1,1,1,2,9,3,7,3,9,3,10,11,1,1,3,5,1,1,2,2,11,10,6,2,3,10,11,4,16,10,11,23,33,2,6,9,9,1,1,2,2,11,2,10,8,4,11,16,22,42,2,3,10,5,14,17,40,34,19,16,10,36,22,32,38,32,37,64,23,13,14,22,45,39,35,21,32,44,27,2,5,20,32,10]
set_option maxRecDepth 22000 in
theorem full6 : Covers 6 3 sizes6 0 := ⟨t12.down,t13.down,t14.down,t15.down,t16.down,t17.down,t18.down,t19.down,t20.down,t21.down,t22.down,t23.down,t24.down,t25.down,t26.down,t27.down,t28.down,t29.down,t30.down,t31.down,t32.down,t33.down,t34.down,t35.down,t36.down,t37.down,t38.down,t39.down,t40.down,t41.down,t42.down,t43.down,t44.down,t45.down,t46.down,t47.down,t48.down,t49.down,t50.down,t51.down,t52.down,t53.down,t54.down,t55.down,t56.down,t57.down,t58.down,t59.down,t60.down,t61.down,t62.down,t63.down,t64.down,t65.down,t66.down,t67.down,t68.down,t69.down,t70.down,t71.down,t72.down,t73.down,t74.down,t75.down,t76.down,t77.down,t78.down,t79.down,t80.down,t81.down,t82.down,t83.down,t84.down,t85.down,t86.down,t87.down,t88.down,t89.down,t90.down,t91.down,t92.down,t93.down,t94.down,t95.down,t96.down,t97.down,t98.down,t99.down,t100.down,t101.down,t102.down,t103.down,t104.down,t105.down,t106.down,t107.down,t108.down,t109.down,t110.down,t111.down,t112.down,t113.down,t114.down,t115.down,t116.down,t117.down,t118.down,t119.down,t120.down,t121.down,t122.down,t123.down,t124.down,t125.down,t126.down,t127.down,t128.down,t129.down,t130.down,t131.down,t132.down,t133.down,t134.down,t135.down,t136.down,t137.down,t138.down,t139.down,t140.down,t141.down,t142.down,t143.down,t144.down,t145.down,t146.down,Nat.le_refl 1704⟩
end FiniteModuli.Base420.Distinct
end

section
namespace FiniteModuli.Base420.Distinct
open CubeCRT CubeCRT420
theorem distinct_profile
    {A : Finset (ZMod 420)} (size : A.card=9) (zero : 0∈A)
    (gen : AddSubgroup.closure (A : Set (ZMod 420))=⊤)
    (non : ∀a∈A,∀b∈A,¬IsUnit (b-a)) (cube : Cubes A)
    (ht : ¬∃r : Nat,2≤(A.filter (fun x => x.val%30=r)).card) :
    ∃ (i : Fin 1984) (B : Finset (ZMod 420)) (P : Fin 9→ZMod 420),
      Cubes B ∧ Function.Injective P ∧ (∀j,P j∈B) ∧
      (∀j,(P j).val%30 = ((distinctRow i.val >>> (5*j.val))%32)) ∧
      ∀j l,j≠l → ¬IsUnit (P j-P l) :=
  distinct_of_cover ⟨_,full1⟩ ⟨_,full3⟩ ⟨_,full6⟩ size zero gen non cube ht
end FiniteModuli.Base420.Distinct
end

section
section
open Finset
namespace FiniteModuli.BinaryLift

structure Pair (I : Type*) where
  anchor : I
  pos : Finset I
  neg : Finset I

def Pair.gap {I G : Type*} [AddCommGroup G] (r : Pair I) (f : I → G) : G :=
  (∑ i ∈ r.pos, (f i-f r.anchor)) - ∑ i ∈ r.neg, (f i-f r.anchor)

def Pair.proper {I : Type*} (r : Pair I) : Prop :=
  r.anchor∉r.pos ∧ r.anchor∉r.neg ∧ r.pos≠r.neg

theorem split_gap {I : Type*} (r : Pair I) (m : ℤ) (b y : I → ℤ) :
    r.gap (fun i => b i+m*y i) = r.gap b+m*r.gap y := by
  have e (i : I) : b i+m*y i-(b r.anchor+m*y r.anchor)=b i-b r.anchor + m*(y i-y r.anchor) := by ring
  simp only [Pair.gap,e,sum_add_distrib,←mul_sum]
  ring

theorem gap_cast {I : Type*} (r : Pair I) (f : I → ℤ) (n : ℕ) :
    ((r.gap f : ℤ) : ZMod n)=r.gap (fun i => (f i : ZMod n)) := by
  simp only [Pair.gap,Int.cast_sub,Int.cast_sum]

theorem parity_required {I : Type*} [DecidableEq I] {m : ℕ}
    {A : Finset (ZMod (2*m))} (cube : CubeCRT.Cubes A)
    (P : I → ZMod (2*m)) (inj : Function.Injective P) (inside : ∀ i,P i∈A)
    (b y : I → ℤ) (rep : ∀ i, P i=((b i + (m : ℤ)*y i : ℤ) : ZMod (2*m)))
    (r : Pair I) (proper : r.proper) (carry : ℤ) (collision : r.gap b=m*carry) :
    (carry : ZMod 2)+r.gap (fun i => (y i : ZMod 2))=1 := by
  have nz : r.gap P≠0 := by
    intro h
    exact proper.2.2 (CubeCRT.indexed_cube cube P inj inside r.anchor proper.1 proper.2.1 (sub_eq_zero.mp h))
  have odd : ((carry + r.gap y : ℤ) : ZMod 2) ≠ 0 := by
    intro zero
    obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp zero
    apply nz
    rw [show P=(fun i => ((b i+(m : ℤ)*y i : ℤ) : ZMod (2*m))) from funext rep,←gap_cast,split_gap,collision]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    refine ⟨k,?_⟩
    rw [←mul_add,hk,Nat.cast_mul,Nat.cast_ofNat]
    ring
  rw [Int.cast_add, gap_cast] at odd
  exact (by decide : ∀ x : ZMod 2,x≠0 → x=1) _ odd

theorem impossible {I J : Type*} [DecidableEq I] {m : ℕ} [NeZero m]
    {A : Finset (ZMod (2*m))} (cube : CubeCRT.Cubes A)
    (P : I → ZMod (2*m)) (inj : Function.Injective P) (inside : ∀ i,P i∈A)
    (b : I → ℤ) (rows : Finset J) (r : J → Pair I) (carry : J → ℤ)
    (proj : ∀ i, (((P i).val%m : ℕ) : ℤ)=b i)
    (valid : ∀ j∈rows, (r j).proper ∧ (r j).gap b=m*carry j)
    (cancel : ∀ y : I → ZMod 2, (∑ j∈rows,(r j).gap y)=0)
    (inconsistent : (∑ j∈rows,(carry j : ZMod 2)) ≠ (rows.card : ZMod 2)) : False := by
  let y (i : I) : ℤ := ((P i).val/m : ℕ)
  have rep (i : I) : P i=((b i + (m : ℤ)*y i : ℤ) : ZMod (2*m)) := by
    have split := Nat.mod_add_div (P i).val m
    have ints : ((P i).val : ℤ)=b i+(m : ℤ)*y i := by
      rw [←proj i]
      simpa only [y,Nat.cast_add,Nat.cast_mul] using congrArg (fun n : ℕ => (n : ℤ)) split.symm
    rw [←ints]
    simp
  have eqs (j : J) (hj : j∈rows) := parity_required cube P inj inside b y rep (r j)
    (valid j hj).1 (carry j) (valid j hj).2
  have eq := Finset.sum_congr rfl eqs
  apply inconsistent
  simpa only [Finset.sum_add_distrib,cancel,add_zero,Finset.sum_const,nsmul_eq_mul,mul_one] using eq

def coeff {I : Type*} [DecidableEq I] (r : Pair I) (i : I) : ZMod 2 :=
  r.gap (fun j => if j=i then 1 else 0)

private theorem dot_gap {I : Type*} [Fintype I] [DecidableEq I] (r : Pair I) (y : I → ZMod 2) :
    ∑ i, coeff r i*y i = r.gap y := by
  classical
  have part (s : Finset I) :
      ∑ i, (∑ j∈s, ((if j=i then 1 else 0 : ZMod 2) - (if r.anchor=i then 1 else 0)))*y i
      = ∑ j∈s,(y j-y r.anchor) := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp [sub_mul,Finset.sum_sub_distrib,ite_mul]
  simp only [coeff,Pair.gap,sub_mul]
  rw [Finset.sum_sub_distrib,part,part]

theorem cancel_of_coeff {I J : Type*} [Fintype I] [DecidableEq I]
    (s : Finset J) (r : J → Pair I) (h : ∀ i, (∑ j∈s,coeff (r j) i)=0) (y : I → ZMod 2) :
    (∑ j∈s,(r j).gap y)=0 := by
  simp_rw [←dot_gap]
  rw [Finset.sum_comm]
  simp only [←Finset.sum_mul,h,zero_mul,Finset.sum_const_zero]

end FiniteModuli.BinaryLift
end

section
open Finset FiniteModuli.BinaryLift
namespace FiniteModuli.Parity420

abbrev proj60 := CubeCRT.left (M:=60) (Q:=7) (by decide)
abbrev proj7 := CubeCRT.right (M:=60) (Q:=7) (by decide)

private theorem map_gap {G H I : Type*} [AddCommGroup G] [AddCommGroup H]
    (f : G →+ H) (r : Pair I) (P : I → G) : f (r.gap P)=r.gap (fun i => f (P i)) := by
  simp only [Pair.gap,map_sub,map_sum]

theorem required {I : Type*} [DecidableEq I] {A : Finset (ZMod 420)} (cube : CubeCRT.Cubes A)
    (P : I → ZMod 420) (inj : Function.Injective P) (inside : ∀ i,P i∈A)
    (b y : I → ℤ) (rep : ∀ i,proj60 (P i)=((b i+30*y i : ℤ) : ZMod 60))
    (r : Pair I) (proper : r.proper) (carry : ℤ) (collision : r.gap b=30*carry)
    (field : r.gap (fun i => proj7 (P i))=0) :
    (carry : ZMod 2)+r.gap (fun i => (y i : ZMod 2))=1 := by
  have odd : ((carry+r.gap y : ℤ) : ZMod 2) ≠ 0 := by
    intro zero
    obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp zero
    have left : r.gap (fun i => proj60 (P i))=0 := by
      simp_rw [rep]
      rw [←gap_cast, split_gap, collision, ←mul_add, hk]
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      exact ⟨k,by ring⟩
    have hgap : r.gap P=0 := by
      apply CubeCRT.ext (M:=60) (Q:=7) (h:=by decide)
      · change proj60.toAddMonoidHom (r.gap P)=proj60 0
        rw [map_gap,map_zero]
        exact left
      · change proj7.toAddMonoidHom (r.gap P)=proj7 0
        rw [map_gap,map_zero]
        exact field
    exact proper.2.2 (CubeCRT.indexed_cube cube P inj inside r.anchor proper.1 proper.2.1 (sub_eq_zero.mp hgap))
  rw [Int.cast_add,gap_cast] at odd
  exact (by decide : ∀ x : ZMod 2,x≠0 → x=1) _ odd

theorem impossible {I J : Type*} [DecidableEq I] [Fintype I] [DecidableEq J]
    {A : Finset (ZMod 420)} (cube : CubeCRT.Cubes A)
    (P : I → ZMod 420) (inj : Function.Injective P) (inside : ∀ i,P i∈A)
    (b : I → ℤ) (coord : ∀ i, ((P i).val % 30 : ℕ) = b i)
    (rows : Finset J) (r : J → Pair I) (carry : J → ℤ)
    (valid : ∀ j∈rows, (r j).proper ∧ (r j).gap b=30*carry j)
    (fields : ∀ j∈rows, (r j).gap (fun i => proj7 (P i))=0)
    (cancel : ∀ i, (∑ j∈rows, coeff (r j) i)=0)
    (inconsistent : (∑ j∈rows,(carry j : ZMod 2)) ≠ (rows.card : ZMod 2)) : False := by
  let y (i : I) : ℤ := ((P i).val / 30 : ℕ)
  have rep (i : I) : proj60 (P i)=((b i+30*y i : ℤ) : ZMod 60) := by
    have h := Nat.mod_add_div (P i).val 30
    have e : b i + 30*y i = ((P i).val : ℤ) := by
      rw [←coord i]
      dsimp [y]
      exact_mod_cast h
    rw [e,Int.cast_natCast]
    apply ZMod.val_injective
    rw [CubeCRT.left_val,ZMod.val_natCast]
  have equations (j : J) (hj : j∈rows) := required cube P inj inside b y rep (r j)
    (valid j hj).1 (carry j) (valid j hj).2 (fields j hj)
  have eq := Finset.sum_congr rfl equations
  apply inconsistent
  simpa only [Finset.sum_add_distrib,cancel_of_coeff rows r cancel,add_zero,Finset.sum_const,nsmul_eq_mul,mul_one] using eq

end FiniteModuli.Parity420
end

section
open Finset FiniteModuli.CubeCRT FiniteModuli.BinaryLift FiniteModuli.Parity420
namespace FiniteModuli.PairClique420
private theorem group_gap {I K R : Type*} [Fintype K] [DecidableEq K] [CommRing R]
    (r : Pair I) (g : I → K) (y : K → R) :
    (∑ k, (r.gap (fun i => if g i=k then 1 else 0))*y k)=r.gap (fun i => y (g i)) := by
  classical
  have part (s : Finset I) :
      ∑ k, (∑ i∈s, ((if g i=k then 1 else 0 : R) - (if g r.anchor=k then 1 else 0)))*y k
      = ∑ i∈s,(y (g i)-y (g r.anchor)) := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp [sub_mul,Finset.sum_sub_distrib,ite_mul]
  simp only [Pair.gap,sub_mul]
  rw [Finset.sum_sub_distrib,part,part]

theorem direction_zero {I K : Type*} [Fintype K] [DecidableEq K] (r : Pair I) (g : I → K)
    (u wi wj : K → ZMod 7) (field : I → ZMod 7) (values : ∀ k, field k=u (g k))
    (t : ZMod 7) (dir : ∀ k, r.gap (fun i => if g i=k then 1 else 0)=t*(wi k-wj k))
    (same : (∑ k,wi k*u k)=(∑ k,wj k*u k)) : r.gap field=0 := by
  rw [funext values,←group_gap]
  simp only [dir,mul_assoc,sub_mul,←mul_sum,Finset.sum_sub_distrib,same,sub_self,mul_zero]

end FiniteModuli.PairClique420
end

section
open Finset FiniteModuli.CubeCRT FiniteModuli.BinaryLift FiniteModuli.Parity420
namespace FiniteModuli.ConstantChecker420

abbrev Point := Fin 9

def anchorOf (c : Nat) : Point := ⟨c%9,Nat.mod_lt _ (by decide)⟩

def digitAt (c : Nat) (j : Point) : Nat :=
  (c/9) / 3^(8-j.val-(if j.val<(anchorOf c).val then 1 else 0)) % 3

def physicalRow (c : Nat) : Pair Point :=
  { anchor := anchorOf c
    pos := univ.filter fun j => j≠anchorOf c ∧ digitAt c j=1
    neg := univ.filter fun j => j≠anchorOf c ∧ digitAt c j=2 }

def carry (r : Pair Point) (b : Point → ℤ) : ℤ := r.gap b / 30

def valid (r : Pair Point) (b : Point → ℤ) (g : Point → Point) : Prop :=
  r.proper ∧ r.gap b=30*carry r b ∧
  ∀ k : Point, r.gap (fun i => if g i=k then (1 : ZMod 7) else 0)=0

def check {n : Nat} (row : Fin n → Nat) (b : Point → ℤ) (g : Point → Point) : Prop :=
  (∀ j, valid (physicalRow (row j)) b g) ∧
  (∀ i : Point, (∑ j, coeff (physicalRow (row j)) i)=0) ∧
  (∑ j,(carry (physicalRow (row j)) b : ZMod 2))≠(n : ZMod 2)

instance (r : Pair Point) (b : Point → ℤ) (g : Point → Point) : Decidable (valid r b g) := by
  unfold valid Pair.proper
  infer_instance

instance {n : Nat} (rows : Fin n → Nat) (b : Point → ℤ) (g : Point → Point) :
    Decidable (check rows b g) := by unfold check; infer_instance

theorem no_lift {n : Nat} (rows : Fin n → Nat) (b : Point → ℤ) (g : Point → Point)
    (ok : check rows b g) {A : Finset (ZMod 420)} (cube : Cubes A)
    (P : Point → ZMod 420) (inj : Function.Injective P) (inside : ∀ i,P i∈A)
    (coord : ∀ i, ((P i).val%30 : ℕ)=b i) (u : Point → ZMod 7)
    (assignment : ∀ i, proj7 (P i)=u (g i)) : False := by
  let r (j : Fin n) := physicalRow (rows j)
  apply impossible cube P inj inside b coord univ r (fun j => carry (r j) b)
  · intro j _
    exact ⟨(ok.1 j).1, (ok.1 j).2.1⟩
  · intro j _
    apply PairClique420.direction_zero (r j) g u (fun _ => 0) (fun _ => 0) _ assignment 0
    · intro k
      simpa only [zero_mul] using (ok.1 j).2.2 k
    · rfl
  · exact ok.2.1
  · simpa only [Finset.card_univ,Fintype.card_fin] using ok.2.2

end FiniteModuli.ConstantChecker420
end

section
namespace FiniteModuli.LiftProfile420
def coords (B : Nat) (j : Fin 9) : Int := ((B >>> (5*j.val)) % 32 : Nat)
def groups (G : Nat) (j : Fin 9) : Fin 9 := Fin.ofNat 9 ((G >>> (4*j.val)) % 16)
end FiniteModuli.LiftProfile420
namespace FiniteModuli.ConstantReplay420
def coord (B : Nat) (j : Fin 9) : Int := ((B >>> (5*j.val)) % 32 : Nat)
def label (G : Nat) (j : Fin 9) : Fin 9 := Fin.ofNat 9 ((G >>> (4*j.val)) % 16)

end FiniteModuli.ConstantReplay420
end

section
open Finset
namespace FiniteModuli.ConstantReplay420
open BinaryLift

def signed (r : Pair (Fin 9)) (i : Fin 9) : ℤ :=
  ((if i∈r.pos then 1 else 0) - (if i∈r.neg then 1 else 0)) -
    (if i=r.anchor then (r.pos.card : ℤ) - (r.neg.card : ℤ) else 0)

theorem sum_signed {R : Type*} [CommRing R] (r : Pair (Fin 9)) (x : Fin 9 → R) :
    r.gap x = ∑ i, (signed r i : R)*x i := by
  classical
  simp only [signed,Int.cast_sub,Int.cast_ite,Int.cast_one,Int.cast_zero,Int.cast_natCast,
    sub_mul,Finset.sum_sub_distrib,ite_mul,one_mul,zero_mul]
  simp [Pair.gap,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
  ring

theorem signed_mod2 (r : Pair (Fin 9)) (i : Fin 9) : coeff r i = (signed r i : ZMod 2) := by
  simp [coeff,sum_signed,mul_ite]

def dot (a : Fin 9 → ℤ) (b : Fin 9 → ℤ) : ℤ := ∑ i,a i*b i

def groupDot (a : Fin 9 → ℤ) (g : Fin 9 → Fin 9) (k : Fin 9) : ℤ :=
  ∑ i, if g i=k then a i else 0

theorem mod7 {r : Pair (Fin 9)} {g : Fin 9 → Fin 9} {k : Fin 9}
    (h : groupDot (signed r) g k % 7=0) :
    r.gap (fun i => if g i=k then (1 : ZMod 7) else 0)=0 := by
  have z : ((groupDot (signed r) g k : ℤ) : ZMod 7)=0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.dvd_of_emod_eq_zero h)
  simpa [sum_signed,groupDot,Int.cast_sum,mul_ite] using z

open ConstantChecker420

def mark (c : Nat) (j : Fin 9) : ℤ :=
  (if j≠anchorOf c ∧ digitAt c j=1 then 1 else 0) - (if j≠anchorOf c ∧ digitAt c j=2 then 1 else 0)

def weight (c : Nat) (j : Fin 9) : ℤ :=
  mark c j - (if j=anchorOf c then ∑ i,mark c i else 0)

private theorem cards (c : Nat) : (∑ j,mark c j) =
    (((physicalRow c).pos.card : ℤ)- ((physicalRow c).neg.card : ℤ)) := by
  simp [mark, Finset.sum_sub_distrib, physicalRow, Finset.sum_boole]

theorem weight_eq (c : Nat) (i : Fin 9) : weight c i = signed (physicalRow c) i := by
  rw [weight,cards]
  simp [signed,mark,physicalRow]

def baseSum (B c : Nat) : ℤ := dot (weight c) (coord B)

theorem baseSum_eq (B c : Nat) :
    baseSum B c=(physicalRow c).gap (LiftProfile420.coords B) := by
  simp [baseSum,dot,sum_signed,weight_eq,coord,LiftProfile420.coords]

def groupSum (G c h : Nat) : ℤ := groupDot (weight c) (label G) (Fin.ofNat 9 h)

theorem groupSum_eq (G c : Nat) (h : Fin 9) :
    (groupSum G c h : ZMod 7) =
      (physicalRow c).gap (fun i => if LiftProfile420.groups G i=h then 1 else 0) := by
  simp [groupSum,groupDot,weight_eq,sum_signed,Int.cast_sum,label,LiftProfile420.groups]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp_all

private def pack : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n+1,f => Nat.bit (f 0) (pack n (fun j => f (j+1)))

private theorem pack_at (n i : Nat) (hi : i<n) (f : Nat → Bool) : (pack n f).testBit i = f i := by
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => exact Nat.testBit_bit_zero _ _
    | succ i => simpa only [pack,Nat.testBit_bit_succ] using ih i (by omega) (fun j => f (j+1))

def rowMask (c : Nat) : Nat :=
  pack 9 fun i => decide ((weight c (Fin.ofNat 9 i))%2=1)

theorem rowMask_eq (c : Nat) (i : Fin 9) :
    (rowMask c).testBit i = decide (coeff (physicalRow c) i=1) := by
  rw [rowMask,pack_at _ _ i.isLt]
  simp only [Fin.ofNat_val_eq_self,weight_eq,signed_mod2]
  congr 1
  let z := signed (physicalRow c) i
  change (z%2=1) = ((z : ZMod 2)=1)
  apply propext
  rw [show ((z : ZMod 2)=1) ↔ (z : ZMod 2)-1=0 from sub_eq_zero.symm,←show ((z-1 : ℤ) : ZMod 2)=(z : ZMod 2)-1 by push_cast; rfl,
    ZMod.intCast_zmod_eq_zero_iff_dvd]
  omega

end FiniteModuli.ConstantReplay420
end

section
open Finset
namespace FiniteModuli.Truth420

abbrev Point := Fin 9
abbrev Assignment := Fin 256
def bitField (b : Bool) : ZMod 2 := if b then 1 else 0

theorem bitField_xor (a b : Bool) : bitField (a ^^ b)=bitField a+bitField b := by
  cases a <;> cases b <;> decide

def full : Nat := 2^256-1

theorem full_true (i : Assignment) : full.testBit i.val=true := by
  exact (Nat.testBit_two_pow_sub_one 256 i.val).trans (decide_eq_true i.isLt)

def bitval (i : Assignment) (j : Point) : ZMod 2 := bitField ((2*i.val).testBit j.val)

private theorem pack {n : Nat} (f : Nat → Bool) : ∃ w, w<2^n ∧ ∀ j<n, Nat.testBit w j=f j := by
  induction n generalizing f with
  | zero => exact ⟨0,by decide,by omega⟩
  | succ n ih =>
    obtain ⟨w,hi,h⟩ := ih (fun j => f (j+1))
    refine ⟨Nat.bit (f 0) w,?_,?_⟩
    · cases f 0 <;> simp [Nat.bit,pow_succ] <;> omega
    · intro j hj
      cases j with
      | zero => rw [Nat.testBit_bit_zero]
      | succ j => exact (Nat.testBit_bit_succ j _ _).trans (h j (by omega))

theorem normalized (y : Point → ZMod 2) : ∃ i : Assignment, ∀ j, y j=y 0+bitval i j := by
  let f (j : Nat) := decide (y (Fin.ofNat 9 (j+1))-y 0=1)
  obtain ⟨w,hw,bits⟩ := pack (n:=8) f
  let i : Assignment := ⟨w,hw⟩
  refine ⟨i,fun j => ?_⟩
  have shift : 2*i.val=i.val <<< 1 := by simp [Nat.shiftLeft_eq,Nat.mul_comm]
  unfold bitval
  rw [shift,Nat.testBit_shiftLeft]
  rcases j with ⟨j,hj⟩
  cases j with
  | zero => simp [bitField]
  | succ j =>
    simp only [Nat.succ_sub_one,show decide (1≤j+1)=true by simp,Bool.true_and]
    rw [show i.val=w from rfl,bits j (by omega)]
    have index : Fin.ofNat 9 (j+1)=⟨j+1,hj⟩ := Fin.ext (Nat.mod_eq_of_lt hj)
    have q : ∀ a b : ZMod 2, a=b+bitField (decide (a-b=1)) := by decide
    unfold f
    rw [index]
    exact q (y ⟨j+1,hj⟩) (y 0)

def columns : Array Nat := #[0x0,0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]
def col (j : Point) := columns[j.val]?.getD 0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem col_correct (j : Point) (i : Assignment) :
    (col j).testBit i.val=(2*i.val).testBit j.val := by
  revert j i
  decide +kernel

def truth (m : Nat) := (List.finRange 9).foldr (fun j x =>
  if m.testBit j.val then col j ^^^ x else x) 0

theorem truth_eval (m : Nat) (x : Assignment) :
    bitField ((truth m).testBit x.val) = ∑ j, if m.testBit j.val then bitval x j else 0 := by
  let f (j : Point) := if m.testBit j.val then bitval x j else 0
  have go (L : List Point) : bitField ((L.foldr (fun j v =>
      if m.testBit j.val then col j ^^^ v else v) 0).testBit x.val)=(L.map f).sum := by
    induction L with
    | nil => simp [bitField]
    | cons j L ih =>
      by_cases b : m.testBit j.val=true
      · simp [b,Nat.testBit_xor,bitField_xor,col_correct,ih,f,bitval]
      · simp [b,ih,f]
  rw [truth,go]
  exact (Fin.sum_univ_def f).symm

end FiniteModuli.Truth420
end

section
open Finset FiniteModuli.BinaryLift FiniteModuli.Parity420 FiniteModuli.ConstantChecker420
open FiniteModuli.ConstantReplay420
namespace FiniteModuli.Truth420

theorem normalized_lift (B : Nat) (P : Point → ZMod 420)
    (coord : ∀ j, ((P j).val%30 : Nat)=LiftProfile420.coords B j) :
    ∃ (y : Point → Int) (x : Assignment),
      (∀ j, proj60 (P j)=((LiftProfile420.coords B j + 30*y j : Int) : ZMod 60)) ∧
      ∀ j, (y j : ZMod 2)=(y 0 : ZMod 2)+bitval x j := by
  let y (j : Point) : Int := (P j).val/30
  obtain ⟨x, hx⟩ := normalized (fun j => (y j : ZMod 2))
  refine ⟨y,x,fun j => ?_,hx⟩
  have eq : LiftProfile420.coords B j+30*y j=((P j).val : ℤ) := by
    rw [←coord j]
    dsimp [y]
    omega
  rw [eq,Int.cast_natCast]
  apply ZMod.val_injective
  rw [CubeCRT.left_val,ZMod.val_natCast]

def bias (z : Int) : Nat := if z%2=1 then full else 0

theorem bias_eval (z : Int) (x : Assignment) : bitField ((bias z).testBit x.val)=(z : ZMod 2) := by
  rw [←ZMod.intCast_mod z 2]
  rcases (show z%2=0 ∨ z%2=1 by omega) with h|h <;> simp [bias,h,bitField,full_true]

def tag (B c : Nat) := bias (baseSum B c/30) ^^^ truth (rowMask c)

theorem row_eval (c : Nat) (x : Assignment) :
    bitField ((truth (rowMask c)).testBit x.val)=(physicalRow c).gap (bitval x) := by
  rw [truth_eval,sum_signed]
  apply sum_congr rfl
  intro j _
  rw [rowMask_eq,←signed_mod2]
  simpa only [decide_eq_true_eq] using (by decide : ∀ a b : ZMod 2,(if a=1 then b else 0)=a*b) (coeff (physicalRow c) j) (bitval x j)

theorem gap_normalized (r : Pair Point) (y : Point → Int) (x : Assignment)
    (eq : ∀ j,(y j : ZMod 2)=(y 0 : ZMod 2)+bitval x j) :
    ((r.gap y : Int) : ZMod 2)=r.gap (bitval x) := by
  rw [gap_cast]
  rw [funext eq]
  simp only [Pair.gap,add_sub_add_left_eq_sub]

theorem tag_eval (B c : Nat) (y : Point → Int) (x : Assignment)
    (eq : ∀ j,(y j : ZMod 2)=(y 0 : ZMod 2)+bitval x j) :
    bitField ((tag B c).testBit x.val)=((baseSum B c/30+(physicalRow c).gap y : Int) : ZMod 2) := by
  rw [tag,Nat.testBit_xor,bitField_xor,bias_eval,row_eval,Int.cast_add,gap_normalized _ _ _ eq]

theorem eq_proj_of_tag (B c : Nat) (P : Point → ZMod 420) (y : Point → Int) (x : Assignment)
    (rep : ∀ j, proj60 (P j)=((LiftProfile420.coords B j + 30*y j : Int) : ZMod 60))
    (eq : ∀ j,(y j : ZMod 2)=(y 0 : ZMod 2)+bitval x j)
    (r : Int) (t : Bool) (base : baseSum B c%30=r) (hi : (tag B c).testBit x.val=t) :
    proj60 ((physicalRow c).gap P)=((r+30*(t.toNat:Nat) : Int) : ZMod 60) := by
  have he := (tag_eval B c y x eq).symm
  rw [hi] at he
  have bit_eq : bitField t=((t.toNat : ℤ) : ZMod 2) := by cases t <;> rfl
  rw [bit_eq,ZMod.intCast_eq_intCast_iff] at he
  change (baseSum B c/30+(physicalRow c).gap y)%2=(t.toNat:ℤ)%2 at he
  have hcomp : (baseSum B c+30*(physicalRow c).gap y)%60=(r+30*(t.toNat:ℤ))%60 := by omega
  have map_gap : proj60 ((physicalRow c).gap P)=(physicalRow c).gap (fun j => proj60 (P j)) := by
    simp only [Pair.gap,map_sub,map_sum]
  rw [map_gap,funext rep,←gap_cast,split_gap,←baseSum_eq,ZMod.intCast_eq_intCast_iff]
  exact hcomp

end FiniteModuli.Truth420
end

section
open Finset
namespace FiniteModuli.Triple420
private theorem coincident (x y z : ZMod 420) (h : x.val%210=y.val%210) (k : y.val%210=z.val%210) :
    x=y ∨ x=z ∨ y=z := by
  have hx := ZMod.val_lt x
  have hy := ZMod.val_lt y
  have hz := ZMod.val_lt z
  have eq : x.val=y.val ∨ x.val=z.val ∨ y.val=z.val := by omega
  rcases eq with h|h|h
  · exact Or.inl (ZMod.val_injective _ h)
  · exact Or.inr (Or.inl (ZMod.val_injective _ h))
  · exact Or.inr (Or.inr (ZMod.val_injective _ h))

def subsetValue {I : Type*} (P : I → ZMod 420) (a : I) (s : Finset I) : ZMod 420 :=
  ∑ i∈s,(P i-P a)

/-- Three different masks in one order-210 fiber cannot all lift to distinct sums. -/
theorem forbid {I : Type*} [DecidableEq I] {A : Finset (ZMod 420)}
    (cube : CubeCRT.Cubes A) (P : I → ZMod 420) (inj : Function.Injective P)
    (inside : ∀ i,P i∈A) (a : I) (S T U : Finset I)
    (hs : a∉S) (ht : a∉T) (hu : a∉U) (st : S≠T) (su : S≠U) (tu : T≠U)
    (h : (subsetValue P a S).val%210=(subsetValue P a T).val%210)
    (k : (subsetValue P a T).val%210=(subsetValue P a U).val%210) : False := by
  rcases coincident _ _ _ h k with eq | eq | eq
  · exact st (CubeCRT.indexed_cube cube P inj inside a hs ht eq)
  · exact su (CubeCRT.indexed_cube cube P inj inside a hs hu eq)
  · exact tu (CubeCRT.indexed_cube cube P inj inside a ht hu eq)


end FiniteModuli.Triple420
end

section
open Finset FiniteModuli.CubeCRT FiniteModuli.Triple420
namespace FiniteModuli.Moments420

theorem capacity_seven {I : Type*} [DecidableEq I] {A : Finset (ZMod 420)}
    (cube : Cubes A) (P : I → ZMod 420) (inj : Function.Injective P) (inside : ∀ i,P i∈A)
    (a : I) (F : Finset (Finset I)) (r : ℕ)
    (ex : ∀ S∈F, a∉S) (same : ∀ S∈F, (subsetValue P a S).val%60=r) : F.card ≤ 7 := by
  let field (S : Finset I) := right (M:=60) (Q:=7) (by decide) (subsetValue P a S)
  have one : Set.InjOn field F := by
    intro S hs T ht eq
    apply indexed_cube cube P inj inside a (ex S hs) (ex T ht)
    apply FiniteModuli.CubeCRT.ext (M:=60) (Q:=7) (h:=by decide) _ eq
    apply ZMod.val_injective
    exact (left_val (M:=60) (Q:=7) (by decide) (subsetValue P a S)).trans
      (((same S hs).trans (same T ht).symm).trans (left_val (M:=60) (Q:=7) (by decide) (subsetValue P a T)).symm)
  rw [←card_image_of_injOn one]
  simpa only [ZMod.card] using (F.image field).card_le_univ

end FiniteModuli.Moments420
end

section
namespace FiniteModuli.Truth420

structure Counts where
  one : Nat
  two : Nat
  four : Nat
  eight : Nat

def Counts.add (s : Counts) (x : Nat) : Counts :=
  let c1 := s.one &&& x
  let c2 := s.two &&& c1
  ⟨s.one ^^^ x,s.two ^^^ c1,s.four ^^^ c2,s.eight ||| (s.four &&& c2)⟩

def Counts.value (s : Counts) (i : Nat) := if s.eight.testBit i then 8 else
  (s.one.testBit i).toNat+2*(s.two.testBit i).toNat+4*(s.four.testBit i).toNat

private theorem bool_count (a b c d x : Bool) :
    (if d || (c && (b && (a && x))) then 8 else
       (a ^^ x).toNat+2*(b ^^ (a && x)).toNat+4*(c ^^ (b && (a && x))).toNat)
      =min 8 ((if d then 8 else a.toNat+2*b.toNat+4*c.toNat)+x.toNat) := by
  revert a b c d x
  decide

theorem Counts.add_value (s : Counts) (x i : Nat) :
    (s.add x).value i = min 8 (s.value i+(x.testBit i).toNat) := by
  simp only [Counts.value,Counts.add,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_or]
  apply bool_count

def countMasks : List Nat → Counts
  | [] => ⟨0,0,0,0⟩
  | h::t => (countMasks t).add h

theorem countMasks_value (l : List Nat) (i : Nat) :
    (countMasks l).value i=min 8 (l.countP (fun n => n.testBit i)) := by
  induction l with
  | nil => simp [countMasks,Counts.value]
  | cons h t ih =>
    rw [countMasks,Counts.add_value,ih,List.countP_cons]
    cases h.testBit i
    · simp
    · simp
      omega

theorem high_count (l : List Nat) (i : Nat) (h : (countMasks l).eight.testBit i=true) :
    8≤l.countP (fun n => n.testBit i) := by
  have ht := countMasks_value l i
  rw [Counts.value,if_pos h] at ht
  omega

end FiniteModuli.Truth420
end

section
open Finset
open FiniteModuli.BinaryLift FiniteModuli.Parity420 FiniteModuli.ConstantChecker420
open FiniteModuli.ConstantReplay420 FiniteModuli.CubeCRT FiniteModuli.Triple420
namespace FiniteModuli.Truth420

def capBit (B : Nat) (t : Bool) (c : Nat) :=
  if t then tag B c else tag B c ^^^ full

theorem capBit_iff (B c : Nat) (t : Bool) (i : Assignment) :
    (capBit B t c).testBit i.val=true ↔ (tag B c).testBit i.val=t := by
  cases t <;> simp [capBit,Nat.testBit_xor,full_true]

def capData (B : Nat) (e : Point) (r : Int) (cs : List Nat) : Prop :=
  (cs.map (fun c => (physicalRow c).pos)).Nodup ∧
  ∀ c∈cs,(physicalRow c).anchor=e ∧ (physicalRow c).neg=∅ ∧ e∉(physicalRow c).pos ∧ baseSum B c%30=r

instance (B : Nat) (e : Point) (r : Int) (cs : List Nat) : Decidable (capData B e r cs) := by
  unfold capData
  infer_instance

theorem cap_impossible {A : Finset (ZMod 420)} (cube : Cubes A)
    (P : Point → ZMod 420) (inj : Function.Injective P) (inside : ∀ j,P j∈A)
    (B : Nat) (y : Point → Int) (x : Assignment)
    (rep : ∀ j, proj60 (P j)=((LiftProfile420.coords B j + 30*y j : Int) : ZMod 60))
    (eq : ∀ j,(y j : ZMod 2)=(y 0 : ZMod 2)+bitval x j)
    (e : Point) (r : Int) (cs : List Nat) (valid : capData B e r cs) (t : Bool)
    (high : (countMasks (cs.map (capBit B t))).eight.testBit x.val=true) : False := by
  let chosen := cs.filter (fun c => (capBit B t c).testBit x.val)
  let pos (c : Nat) := (physicalRow c).pos
  let F := (chosen.map pos).toFinset
  have length : 8≤chosen.length := by
    have h := high_count _ _ high
    rw [List.countP_map] at h
    exact (List.countP_eq_length_filter ..) ▸ h
  have nd : (chosen.map pos).Nodup := valid.1.sublist ((List.filter_sublist).map pos)
  have size : 8≤F.card := by
    change 8≤(chosen.map pos).toFinset.card
    rw [List.toFinset_card_of_nodup nd,List.length_map]
    exact length
  have find (S) (hS : S∈F) : ∃ c∈cs,pos c=S ∧ (tag B c).testBit x.val=t := by
    obtain ⟨c,hc,cc⟩ := List.mem_map.mp (List.mem_toFinset.mp hS)
    obtain ⟨mem,b⟩ := List.mem_filter.mp hc
    exact ⟨c,mem,cc,(capBit_iff _ _ _ _).mp b⟩
  let v : ZMod 60 := ((r+30*(t.toNat:Nat) : Int) : ZMod 60)
  have bound := Moments420.capacity_seven cube P inj inside e F v.val
    (fun S h => by
      obtain ⟨c,m,cc,_⟩ := find S h
      exact cc ▸ (valid.2 c m).2.2.1)
    (fun S h => by
      obtain ⟨c,m,cc,b⟩ := find S h
      obtain ⟨a,neg,_,base⟩ := valid.2 c m
      have ident : (physicalRow c).gap P=subsetValue P e S := by
        simp only [Pair.gap,neg,Finset.sum_empty,sub_zero,subsetValue,a,←cc,pos]
      have eqv := eq_proj_of_tag B c P y x rep eq r t base b
      rw [ident] at eqv
      exact (left_val (M:=60) (Q:=7) (by decide) _).symm.trans (congrArg ZMod.val eqv))
  omega

end FiniteModuli.Truth420
end

section
open Finset FiniteModuli.BinaryLift FiniteModuli.Parity420 FiniteModuli.ConstantChecker420
open FiniteModuli.ConstantReplay420 FiniteModuli.CubeCRT
namespace FiniteModuli.Truth420

def capWord (B : Nat) (e : Point) (r : Int) (cs : List Nat) : Nat :=
  if capData B e r cs then
    (countMasks (cs.map (capBit B true))).eight ||| (countMasks (cs.map (capBit B false))).eight
  else 0

theorem capWord_safe {A : Finset (ZMod 420)} (cube : Cubes A)
    (P : Point → ZMod 420) (inj : Function.Injective P) (inside : ∀ j,P j∈A)
    (B : Nat) (y : Point → Int) (x : Assignment)
    (rep : ∀ j, proj60 (P j)=((LiftProfile420.coords B j + 30*y j : Int) : ZMod 60))
    (eq : ∀ j,(y j : ZMod 2)=(y 0 : ZMod 2)+bitval x j)
    (e : Point) (r : Int) (cs : List Nat) : (capWord B e r cs).testBit x.val=false := by
  unfold capWord
  split <;> rename_i h
  · rw [Nat.testBit_or]
    exact Bool.or_eq_false_iff.mpr ⟨Bool.eq_false_iff.mpr
      (cap_impossible cube P inj inside B y x rep eq e r cs h true),
      Bool.eq_false_iff.mpr (cap_impossible cube P inj inside B y x rep eq e r cs h false)⟩
  · simp

end FiniteModuli.Truth420
end

section
open Finset
open FiniteModuli.BinaryLift FiniteModuli.Parity420 FiniteModuli.ConstantChecker420
open FiniteModuli.ConstantReplay420 FiniteModuli.CubeCRT
namespace FiniteModuli.Truth420

def vfield (n : Nat) (i : Point) : ZMod 7 := ((n >>> (6*i.val)) % 64 : Nat)
def dot7 (n : Nat) (u : Point → ZMod 7) : ZMod 7 := ∑ i,vfield n i*u i

structure Realized (B G : Nat) where
  A : Finset (ZMod 420)
  cube : Cubes A
  P : Point → ZMod 420
  inj : Function.Injective P
  inside : ∀ j,P j∈A
  y : Point → Int
  x : Assignment
  rep : ∀ j,proj60 (P j)=((LiftProfile420.coords B j+30*y j : Int) : ZMod 60)
  eqb : ∀ j,(y j : ZMod 2)=(y 0 : ZMod 2)+bitval x j
  u : Point → ZMod 7
  groups : ∀ j,proj7 (P j)=u (LiftProfile420.groups G j)

def Realized.denies {B G : Nat} (a : Realized B G) (v word : Nat) :=
  word.testBit a.x.val=true → dot7 v a.u≠0

private instance (c : Nat) : Decidable (physicalRow c).proper := by unfold Pair.proper; infer_instance

def witness (B G line c scale : Nat) : Bool :=
  decide (physicalRow c).proper && decide (baseSum B c%30=0) &&
    (List.finRange 9).all fun h =>
      decide (groupSum G c h.val%7=(scale*((line >>> (6*h.val))%64):Nat)%7)

private theorem multiple {z t : ℤ} (h : z%7=t%7) : (z : ZMod 7)=(t : ZMod 7) :=
  (ZMod.intCast_eq_intCast_iff ..).mpr h

def rayWord (B G v c s : Nat) := if witness B G v c s then full ^^^ tag B c else 0

theorem ray_safe {B G : Nat} (a : Realized B G) (v c s : Nat) : a.denies v (rayWord B G v c s) := by
  intro bit same
  unfold rayWord at bit
  split at bit <;> rename_i hw
  · simp only [witness,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hw
    obtain ⟨⟨proper,base⟩,dirs⟩ := hw
    have right : (physicalRow c).gap (fun i => proj7 (a.P i))=0 := by
      apply PairClique420.direction_zero (physicalRow c) (LiftProfile420.groups G) a.u (vfield v) (fun _ => 0)
        _ a.groups (s : ZMod 7)
      · intro i
        rw [←groupSum_eq,sub_zero]
        have q := dirs i (List.mem_finRange i)
        have q' : (groupSum G c i.val)%7=((s : ℤ)*(((v >>> (6*i.val))%64 : Nat) : ℤ))%7 := by exact_mod_cast q
        simpa only [vfield,Int.cast_mul,Int.cast_natCast] using multiple q'
      · simpa [dot7] using same
    have required := Parity420.required a.cube a.P a.inj a.inside (LiftProfile420.coords B) a.y a.rep
      (physicalRow c) proper (baseSum B c/30) (by rw [←baseSum_eq];omega) right
    have tagfalse : (tag B c).testBit a.x.val=false := by
      simpa [Nat.testBit_xor,full_true] using bit
    have tagval := tag_eval B c a.y a.x a.eqb
    rw [tagfalse,Int.cast_add,gap_cast] at tagval
    rw [←tagval] at required
    exact (by decide : bitField false ≠ 1) required
  · simp at bit

end FiniteModuli.Truth420
end

section
open Finset
open FiniteModuli.BinaryLift FiniteModuli.Parity420 FiniteModuli.ConstantChecker420
open FiniteModuli.ConstantReplay420 FiniteModuli.CubeCRT
namespace FiniteModuli.Truth420

def merge : List Nat → Nat := List.foldr (· ||| ·) 0
def meet : List Nat → Nat := List.foldr (· &&& ·) full

theorem merge_hit (l : List Nat) (n : Nat) (hit : (merge l).testBit n=true) :
    ∃ w∈l,w.testBit n=true := by
  induction l with
  | nil => simp [merge] at hit
  | cons v l ih =>
    change (v ||| merge l).testBit n=true at hit
    rw [Nat.testBit_or,Bool.or_eq_true] at hit
    rcases hit with h|h
    · exact ⟨v,List.mem_cons_self,h⟩
    · obtain ⟨w,mem,bit⟩ := ih h
      exact ⟨w,List.mem_cons_of_mem _ mem,bit⟩

theorem meet_hit (l : List Nat) (n : Nat) (hit : (meet l).testBit n=true) :
    ∀ w∈l,w.testBit n=true := by
  induction l with
  | nil => simp
  | cons v l ih =>
    change (v &&& meet l).testBit n=true at hit
    rw [Nat.testBit_and,Bool.and_eq_true] at hit
    intro w hw
    rcases List.mem_cons.mp hw with rfl|m
    · exact hit.1
    · exact ih hit.2 w m

def lineEntry (B G : Nat) (entry : Nat × List Nat) : Nat × Nat :=
  (entry.1, merge (entry.2.map fun w => rayWord B G entry.1 (w%65536) (w/65536)))

theorem lineEntry_safe {B G : Nat} (a : Realized B G) (e : Nat × List Nat) :
    a.denies (lineEntry B G e).1 (lineEntry B G e).2 := by
  intro bit
  obtain ⟨v,mem,hit⟩ := merge_hit _ _ bit
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp mem
  exact ray_safe a _ _ _ hit

def vertex (v i : Nat) := (v >>> (54*i))%2^54

def digit7 (n h : Nat) := (n >>> (6*h))%64

def edgeWord (tab : Array (Nat×Nat)) (vv refs i j : Nat) : Nat :=
  let e := (refs >>> (13*(j*(j-1)/2+i)))%8192
  let z := tab[e%1024]?.getD (0,0)
  let s := e/1024
  let v := vertex vv i
  let w := vertex vv j
  if (List.finRange 9).all (fun x =>
      decide ((digit7 z.1 x.val : Int)%7=(s*((digit7 v x.val : Int) - digit7 w x.val))%7))
  then z.2 else 0

def cliqueWord (tab : Array (Nat×Nat)) (c : Nat×Nat) :=
  meet ((List.finRange 8).flatMap fun j => (List.range j.val).map fun i => edgeWord tab c.1 c.2 i j.val)

theorem clique_safe {B G : Nat} (a : Realized B G) (tab : Array (Nat×Nat))
    (safe : ∀ e∈tab,a.denies e.1 e.2) (c : Nat×Nat) :
    (cliqueWord tab c).testBit a.x.val=false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  let f (i : Fin 8) := dot7 (vertex c.1 i.val) a.u
  have sep (i j : Fin 8) (lt : i<j) : f i≠f j := by
    intro same
    have bit := meet_hit _ _ hit (edgeWord tab c.1 c.2 i.val j.val)
      (List.mem_flatMap.mpr ⟨j,List.mem_finRange _,List.mem_map.mpr ⟨i.val,List.mem_range.mpr lt,rfl⟩⟩)
    unfold edgeWord at bit
    dsimp only at bit
    split at bit <;> rename_i vectors
    · generalize he : ((c.2 >>> (13*(j.val*(j.val-1)/2+i.val)))%8192)=k at vectors bit
      cases idx : tab[k%1024]? with
      | none => simp [idx] at bit
      | some z =>
        simp only [idx,Option.getD_some,List.all_eq_true,decide_eq_true_eq] at bit vectors
        apply safe z (Array.mem_of_getElem? idx) bit
        have relation (h : Point) : vfield z.1 h=(↑(k/1024) : ZMod 7)*
            (vfield (vertex c.1 i.val) h-vfield (vertex c.1 j.val) h) := by
          have eq := vectors h (List.mem_finRange _)
          have hcast := (ZMod.intCast_eq_intCast_iff ..).mpr eq
          simpa only [vfield,digit7,Int.cast_natCast,Int.cast_mul,Int.cast_sub] using hcast
        unfold f dot7 at same
        unfold dot7
        simp_rw [relation,mul_assoc,sub_mul]
        rw [←mul_sum,Finset.sum_sub_distrib,same,sub_self,mul_zero]
    · simp at bit
  have inj : Function.Injective f := by
    intro i j eq
    rcases lt_trichotomy i j with h|h|h
    · exact (sep i j h eq).elim
    · exact h
    · exact (sep j i h eq.symm).elim
  have card := Fintype.card_le_of_injective f inj
  simp [ZMod.card] at card

end FiniteModuli.Truth420
end

section
open Finset
open FiniteModuli.ConstantChecker420
namespace FiniteModuli.Truth420

abbrev Fiber := Nat × Nat × List Nat
abbrev LineCode := Nat × List Nat

def capAt (B : Nat) (f : Fiber) := capWord B (Fin.ofNat 9 f.1) (f.2.1 : Nat) f.2.2

def tailCheck (B G : Nat) (fibers : List Fiber) (lines : List LineCode)
    (cliques : List (Nat×Nat)) : Bool :=
  let tab := (lines.map (lineEntry B G)).toArray
  let zero := (tab[0]?.getD (0,0))
  let zword := if zero.1=0 then zero.2 else 0
  let all := (merge (fibers.map (capAt B))) ||| zword ||| merge (cliques.map (cliqueWord tab))
  all==full

theorem tail_safe {B G : Nat} (a : Realized B G) {f : List Fiber} {l : List LineCode}
    {c : List (Nat×Nat)} (ok : tailCheck B G f l c=true) : False := by
  let arr := (l.map (lineEntry B G)).toArray
  have good (w) (m : w∈arr) : a.denies w.1 w.2 := by
    have h : w∈l.map (lineEntry B G) := by simpa [arr] using m
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp h
    exact lineEntry_safe a k
  let z := arr[0]?.getD (0,0)
  let t := if z.1=0 then z.2 else 0
  have h : ((merge (f.map (capAt B)) ||| t) ||| merge (c.map (cliqueWord arr)))=full := eq_of_beq ok
  have seen := full_true a.x
  rw [←h,Nat.testBit_or,Nat.testBit_or,Bool.or_eq_true,Bool.or_eq_true] at seen
  rcases seen with (cp|zero)|cl
  · obtain ⟨u,m,hit⟩ := merge_hit _ _ cp
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp m
    have no := capWord_safe a.cube a.P a.inj a.inside B a.y a.x a.rep a.eqb
      (Fin.ofNat 9 k.1) (k.2.1 : Nat) k.2.2
    exact Bool.noConfusion (hit.symm.trans no)
  · dsimp only [t,z] at zero
    cases eq : arr[0]? with
    | none => simp [eq] at zero
    | some entry =>
      by_cases p : entry.1=0
      · simp only [eq,Option.getD_some,p,if_true] at zero
        apply good entry (Array.mem_of_getElem? eq) zero
        simp [p,dot7,vfield]
      · simp [eq,p] at zero
  · obtain ⟨u,m,hit⟩ := merge_hit _ _ cl
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp m
    exact Bool.noConfusion (hit.symm.trans (clique_safe a arr good k))

theorem no_lift {B G : Nat} {fibres : List Fiber} {lines : List LineCode} {cliques : List (Nat×Nat)}
    (ok : tailCheck B G fibres lines cliques=true) {A : Finset (ZMod 420)} (cube : CubeCRT.Cubes A)
    (P : Point → ZMod 420) (inj : Function.Injective P) (inside : ∀ j,P j∈A)
    (coord : ∀ j,((P j).val%30 : Nat)=LiftProfile420.coords B j)
    (u : Point → ZMod 7) (assign : ∀ j,Parity420.proj7 (P j)=u (LiftProfile420.groups G j)) : False := by
  obtain ⟨y,x,rep,eq⟩ := normalized_lift B P coord
  exact tail_safe ⟨A,cube,P,inj,inside,y,x,rep,eq,u,assign⟩ ok

end FiniteModuli.Truth420
end

section
open Finset FiniteModuli.BinaryLift FiniteModuli.ConstantChecker420
open FiniteModuli.ConstantReplay420 FiniteModuli.Truth420
namespace FiniteModuli.RowEval420

structure Result where
  base : Int
  groups : Vector Int 9
  truth : Nat

def result0 : Result := ⟨0,Vector.replicate 9 0,0⟩

def addGroup (g : Vector Int 9) (j : Fin 9) (m : Int) : Vector Int 9 :=
  g.set j.val (g[j.val]+m)

theorem group_at (g : Vector Int 9) (j h : Fin 9) (m : Int) :
    (addGroup g j m)[h.val]=g[h.val]+(if j=h then m else 0) := by
  rw [addGroup,Vector.getElem_set]
  by_cases a : j=h
  · simp [a]
  · simp [a,show j.val≠h.val from fun e => a (Fin.ext e)]

def step (B G c : Nat) (j : Fin 9) (v : Result) : Result :=
  let m := mark c j
  if m=0 then v else
    let e := anchorOf c
    ⟨v.base + m*(coord B j-coord B e),
      addGroup (addGroup v.groups (label G j) m) (label G e) (-m),
      v.truth ^^^ (col j ^^^ col e)⟩

def scan (B G c : Nat) (js : List (Fin 9)) := js.foldr (step B G c) result0

def eval (B G c : Nat) := scan B G c (List.finRange 9)

theorem mark_range (c : Nat) (j : Fin 9) : mark c j = -1 ∨ mark c j = 0 ∨ mark c j = 1 := by
  unfold mark
  split <;> split <;> omega

theorem sumMark {R : Type*} [CommRing R] (c : Nat) (f : Fin 9 → R) :
    (∑ j,(mark c j : R)*(f j-f (anchorOf c)))=(physicalRow c).gap f := by
  rw [sum_signed]
  simp only [←weight_eq,weight,Int.cast_sub,Int.cast_ite,Int.cast_sum,Int.cast_zero,
    sub_mul,mul_sub,Finset.sum_sub_distrib,ite_mul,zero_mul,Finset.sum_ite_eq',
    Finset.mem_univ,if_true,←Finset.sum_mul]

theorem scan_base (B G c : Nat) (js : List (Fin 9)) : (scan B G c js).base =
    (js.map fun j => mark c j*(coord B j-coord B (anchorOf c))).sum := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    change (step B G c j (scan B G c js)).base=_
    by_cases a : mark c j=0 <;> simp [step,a,ih,add_comm]

theorem base_eq (B G c : Nat) : (eval B G c).base=baseSum B c := by
  rw [eval,scan_base,←Fin.sum_univ_def,baseSum_eq]
  rw [←show coord B=LiftProfile420.coords B from rfl]
  exact sumMark c (coord B)

theorem scan_group (B G c : Nat) (js : List (Fin 9)) (h : Fin 9) :
    (scan B G c js).groups[h.val] =
    (js.map fun j => mark c j*((if label G j=h then 1 else 0) - (if label G (anchorOf c)=h then 1 else 0))).sum := by
  induction js with
  | nil => simp [scan,result0]
  | cons j js ih =>
    change (step B G c j (scan B G c js)).groups[h.val]=_
    by_cases z : mark c j=0
    · simp [step,z,ih]
    · simp only [step,z,if_false,group_at,List.map_cons,List.sum_cons,ih]
      split <;> split <;> ring

theorem group_eq (B G c : Nat) (h : Fin 9) :
    ((eval B G c).groups[h.val] : ZMod 7) = (groupSum G c h.val : ZMod 7) := by
  rw [eval,scan_group,←Fin.sum_univ_def,groupSum_eq,Int.cast_sum]
  rw [←show label G=LiftProfile420.groups G from rfl]
  rw [←sumMark]
  apply sum_congr rfl
  intro j _
  split_ifs <;> simp

theorem scan_truth (B G c : Nat) (js : List (Fin 9)) (x : Assignment) :
    bitField ((scan B G c js).truth.testBit x.val)=
      (js.map fun j => (mark c j : ZMod 2)*(bitval x j-bitval x (anchorOf c))).sum := by
  induction js with
  | nil => simp [scan,result0,bitField]
  | cons j js ih =>
    change bitField ((step B G c j (scan B G c js)).truth.testBit x.val)=_
    have bc (j : Fin 9) : bitField ((col j).testBit x.val)=bitval x j := by rw [col_correct];rfl
    rcases mark_range c j with z|z|z
    · simp only [step,z,Int.reduceEq,if_false,Nat.testBit_xor,bitField_xor,bc,
        List.map_cons,List.sum_cons,ih,Int.cast_neg,Int.cast_one]
      exact (by decide : ∀ p q r : ZMod 2,p+(q+r)=(-1)*(q-r)+p) _ _ _
    · simp [step,z,ih]
    · simp only [step,z,Int.reduceEq,if_false,Nat.testBit_xor,bitField_xor,bc,
        List.map_cons,List.sum_cons,ih,Int.cast_one]
      exact (by decide : ∀ p q r : ZMod 2,p+(q+r)=1*(q-r)+p) _ _ _

theorem truth_eq (B G c : Nat) (x : Assignment) :
    bitField ((eval B G c).truth.testBit x.val)=(physicalRow c).gap (bitval x) := by
  rw [eval,scan_truth,←Fin.sum_univ_def,sumMark]

end FiniteModuli.RowEval420
end

section
open Finset FiniteModuli.ConstantChecker420 FiniteModuli.ConstantReplay420
open FiniteModuli.Truth420
namespace FiniteModuli.RowEval420

private theorem col_lt (j : Fin 9) : col j < 2^256 := by revert j; decide +kernel

theorem truth_word_eq (B G c : Nat) : (eval B G c).truth = truth (rowMask c) := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i<256
  · have x : bitField ((eval B G c).truth.testBit i)=bitField ((truth (rowMask c)).testBit i) :=
      (truth_eq B G c ⟨i,h⟩).trans (row_eval c ⟨i,h⟩).symm
    exact (by decide : ∀ p q : Bool,bitField p=bitField q → p=q) _ _ x
  · have high (j : Fin 9) : (col j).testBit i=false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (col_lt j) (Nat.pow_le_pow_right (by decide) (show 256 ≤ i by omega)))
    have a (L : List (Fin 9)) : (scan B G c L).truth.testBit i=false := by
      induction L with
      | nil => simp [scan,result0]
      | cons j l ih =>
        change (step B G c j (scan B G c l)).truth.testBit i=false
        by_cases e : mark c j=0 <;> simp [step,e,ih,Nat.testBit_xor,high]
    rw [eval,a]
    symm
    unfold truth
    generalize List.finRange 9=L
    induction L with
    | nil => simp
    | cons j l ih => cases e : (rowMask c).testBit j.val <;> simp [e,Nat.testBit_xor,ih,high]

private instance (c : Nat) : Decidable (physicalRow c).proper := by unfold BinaryLift.Pair.proper; infer_instance

def rayFast (B G v c s : Nat) : Nat :=
  let a := eval B G c
  if decide (physicalRow c).proper && a.base%30==0 &&
      (List.finRange 9).all (fun h => a.groups[h.val]%7==((s*digit7 v h.val : Nat) : Int)%7)
  then full ^^^ (bias (a.base/30) ^^^ a.truth) else 0

theorem rayFast_eq (B G v c s : Nat) : rayFast B G v c s=rayWord B G v c s := by
  have eq (h : Fin 9) : (eval B G c).groups[h.val]%7=groupSum G c h.val%7 :=
    (ZMod.intCast_eq_intCast_iff ..).mp (group_eq B G c h)
  simp only [rayFast,rayWord,witness,base_eq,truth_word_eq,tag,eq,beq_iff_eq,decide_eq_true_eq,
    Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,digit7]

def fastLine (B G : Nat) (l : LineCode) : Nat×Nat :=
  (l.1,merge (l.2.map fun w => rayFast B G l.1 (w%65536) (w/65536)))

theorem fastLine_eq (B G : Nat) (l : LineCode) : fastLine B G l=lineEntry B G l := by
  simp [fastLine,lineEntry,rayFast_eq]

def capFast (B : Nat) (e : Fin 9) (r : Int) (cs : List Nat) : Nat :=
  let tab := cs.map fun c => eval B 0 c
  let bits := tab.map fun a => bias (a.base/30) ^^^ a.truth
  let masks := cs.map fun c => (physicalRow c).pos
  if decide masks.Nodup && cs.all (fun c => decide ((physicalRow c).anchor=e ∧
      (physicalRow c).neg=∅ ∧ e∉(physicalRow c).pos)) && tab.all (fun a => a.base%30==r) then
    (countMasks bits).eight ||| (countMasks (bits.map fun v => v ^^^ full)).eight
  else 0

theorem capFast_eq (B : Nat) (e : Fin 9) (r : Int) (cs : List Nat) : capFast B e r cs=capWord B e r cs := by
  have yes : capBit B true=(fun c => bias (baseSum B c/30) ^^^ truth (rowMask c)) := rfl
  have no : capBit B false=(fun c => (bias (baseSum B c/30) ^^^ truth (rowMask c)) ^^^ full) := rfl
  simp [capFast,capWord,capData,yes,no,base_eq,truth_word_eq,List.map_map,Function.comp_def,List.all_eq_true]
  grind

def fastCheck (B G : Nat) (fibers : List Fiber) (lines : List LineCode) (cliques : List (Nat×Nat)) :=
  let tab := (lines.map (fastLine B G)).toArray
  let zero := tab[0]?.getD (0,0)
  let zword := if zero.1=0 then zero.2 else 0
  ((merge (fibers.map fun f => capFast B (Fin.ofNat 9 f.1) f.2.1 f.2.2)) ||| zword |||
      merge (cliques.map (cliqueWord tab)))==full

theorem fastCheck_eq (B G : Nat) (f : List Fiber) (l : List LineCode) (c : List (Nat×Nat)) :
    fastCheck B G f l c=tailCheck B G f l c := by
  rw [fastCheck,tailCheck,show fastLine B G=lineEntry B G from funext (fastLine_eq B G)]
  simp only [capFast_eq]
  rfl

end FiniteModuli.RowEval420
end

section
namespace FiniteModuli.TailCodec420
open Truth420

def ternary : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,k => k%2+3*ternary n (k/2)

def groups (G : Nat) : List Nat := (List.range 9).filter fun j =>
  (List.finRange 9).any fun k => (LiftProfile420.groups G k).val==j

def width (g : List Nat) := ((7^(g.length-1))-1).log2+1

def fieldVec : List Nat → Nat → Nat → Nat
  | [],_,_ => 0
  | [j],_,s => ((7-s%7)%7) <<< (6*j)
  | j::k::l,n,s => ((n%7) <<< (6*j)) ||| fieldVec (k::l) (n/7) (s+n%7)

def digits : Nat → Nat → Nat → List Nat
  | 0,_,_ => []
  | n+1,w,b => b%2^w :: digits n w (b>>>w)

def fibers : Nat → Nat → List Fiber
  | 0,_ => []
  | n+1,b =>
    let e := b%16
    let r := (b>>>4)%32
    let len := (b>>>9)%16
    (e,r,(digits len 8 (b>>>13)).map fun k => 9*ternary 8 k+e)::fibers n (b>>>(13+8*len))

def wMask (w : Nat) : Nat :=
  let f := w>>>19
  let t := truth (2*(f%256))
  if f/256==1 then t else full ^^^ t

def lineBlock (g : List Nat) : Nat → Nat → List (LineCode × (Nat×Nat))
  | 0,_ => []
  | n+1,b =>
    let w := width g
    let v := fieldVec g (b%2^w) 0
    let len := ((b>>>w)%8)+1
    let ww := digits len 28 (b>>>(w+3))
    ((v,ww.map (fun k => k%2^19)),(v,merge (ww.map wMask))) ::
      lineBlock g n (b>>>(w+3+28*len))

private def sumField (f : Nat → Nat) := ((List.range 9).map fun j => ((f j)%7) <<< (6*j)).sum

def difference (v w : Nat) := sumField fun j => digit7 v j+7-digit7 w j
def firstDigit (v : Nat) := ((List.range 9).map (digit7 v)).find? (·!=0) |>.getD 0
def inverse (k : Nat) := (#[0,1,4,5,2,3,6] : Array Nat)[k%7]?.getD 0

def lookup (t : Array (Nat×Nat)) (key : Nat) : Nat → Nat → Nat → Nat
  | 0,l,_ => l
  | n+1,l,h =>
    let m := (l+h)/2
    let v := (t[m]?.getD (0,0)).1
    if v=key then m else if v<key then lookup t key n (m+1) h else lookup t key n l m

def reference (t : Array (Nat×Nat)) (v w : Nat) : Nat :=
  let diff := difference v w
  let s := inverse (firstDigit diff)
  let key := sumField fun j => s*digit7 diff j
  lookup t key 11 0 t.size + 1024*s

def refs (t : Array (Nat×Nat)) (v : Nat) :=
  ((List.range 8).map fun j => ((List.range j).map fun i =>
    reference t (vertex v i) (vertex v j) <<< (13*(j*(j-1)/2+i))).sum).sum

def cliqueBlock (g : List Nat) (tab : Array (Nat×Nat)) : Nat → Nat → List (Nat×Nat)
  | 0,_ => []
  | n+1,b =>
    let w := width g
    let v := ((digits 7 w b).map (fun k => fieldVec g k 0)).foldr (fun z rest => (z ||| rest) <<< 54) 0
    (v,refs tab v)::cliqueBlock g tab n (b>>>(7*w))

end FiniteModuli.TailCodec420
end

section
namespace FiniteModuli.DistinctLift420
abbrev Point := Fin 9
abbrev Labels := Vector Point 9
def baseAt (B : Nat) (i : Point) : Nat := (B >>> (5*i.val))%32
def joinEdge (B : Nat) (g : Labels) (e : Point × Point) : Labels :=
  if (Nat.dist (baseAt B e.2) (baseAt B e.1)).Coprime 30 then
    let a := g[e.1.val]
    let b := g[e.2.val]
    g.map fun k => if k=a then b else k
  else g
def edges : List (Point×Point) := (List.finRange 9).flatMap fun i =>
  ((List.finRange 9).filter fun j => j < i).map fun j => (i,j)
def components (B : Nat) := edges.foldl (joinEdge B) (Vector.ofFn id)
def groupWord (B : Nat) := (components B).toList.foldr (fun j w => j.val + 16*w) 0
def agrees (B G : Nat) := (List.finRange 9).all fun i =>
  LiftProfile420.groups G i == (components B)[i.val]

private theorem join_sound (P : Point→ZMod 420) (B : Nat)
    (coord : ∀ j,(P j).val%30=baseAt B j)
    (non : ∀ j k,j≠k→¬IsUnit (P j-P k))
    (g : Labels) (ok : ∀ i : Point,Parity420.proj7 (P i)=Parity420.proj7 (P g[i.val]))
    (e : Point×Point) :
    ∀ i : Point,Parity420.proj7 (P i)=Parity420.proj7 (P (joinEdge B g e)[i.val]) := by
  intro i
  unfold joinEdge
  split <;> rename_i h
  · simp only [Vector.getElem_map]
    split <;> rename_i eq
    · by_cases ne : e.1=e.2
      · simpa [←ne,←eq] using ok i
      · have field := Coarse420.edge (non e.1 e.2 ne) (by simpa only [coord] using h)
        exact (ok i).trans ((congrArg (fun j => Parity420.proj7 (P j)) eq).trans
          ((ok e.1).symm.trans (field.trans (ok e.2))))
    · exact ok i
  · exact ok i

theorem assignment {B G : Nat} (P : Point→ZMod 420)
    (coord : ∀ j,(P j).val%30=baseAt B j)
    (non : ∀ j k,j≠k→¬IsUnit (P j-P k)) (verified : agrees B G=true) :
    ∀ j,Parity420.proj7 (P j)=Parity420.proj7 (P (LiftProfile420.groups G j)) := by
  let f (i) := Parity420.proj7 (P i)
  have fold (l : List (Point×Point)) (g : Labels) (ok : ∀ i : Point,f i=f g[i.val]) :
      ∀ i : Point,f i=f (l.foldl (joinEdge B) g)[i.val] := by
    induction l generalizing g with
    | nil => exact ok
    | cons e l ih => exact ih _ (join_sound P B coord non g ok e)
  intro j
  have fol := fold edges (Vector.ofFn id) (by simp) j
  have eq := beq_iff_eq.mp (List.all_eq_true.mp verified j (List.mem_finRange _))
  rw [eq]
  exact fol
end FiniteModuli.DistinctLift420
end

section
namespace FiniteModuli.Radius420
open DistinctLift420
private def adjacency : Array Nat := #[0xa08a2882,0x41145105,0x8228a20a,0x4514414,0x8a28828,0x11451050,0x228a20a0,0x45144141,0x8a288282,0x14510504,0x28a20a08,0x51441411,0xa2882822,0x45105045,0x8a20a08a,0x14414114,0x28828228,0x51050451,0xa20a08a2,0x44141145,0x8828228a,0x10504514,0x20a08a28,0x41411451,0x828228a2,0x5045144,0xa08a288,0x14114510,0x28228a20,0x50451441,0xa08a2882,0x41145105]
private def neighbors (a : Nat) := adjacency[a]?.getD 0
private theorem adjacent (a b : Fin 32) :
    (neighbors a).testBit b = decide ((Nat.dist b a).Coprime 30) := by
  revert a b
  decide +kernel
private def occupied (xs : List Nat) : Nat := xs.foldr (fun x m => 2^x ||| m) 0
private theorem occupant {xs : List Nat} {x : Nat} (h : (occupied xs).testBit x=true) : x∈xs := by
  induction xs with
  | nil => simp [occupied] at h
  | cons a xs ih =>
    change ((2^a ||| occupied xs).testBit x)=true at h
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at h
    exact List.mem_cons.mpr (h.elim (fun ha => Or.inl ha.symm) (fun ht => Or.inr (ih ht)))
private def boardMask (B : Nat) := occupied ((List.finRange 9).map (baseAt B))
private def near (mask a b : Nat) :=
  (neighbors a).testBit b || (neighbors a &&& neighbors b &&& mask != 0)
private theorem near_sound (P : Point→ZMod 420) (B : Nat)
    (coord : ∀ i,(P i).val%30=baseAt B i) (non : ∀ i j,i≠j→¬IsUnit (P i-P j))
    (i j : Point) (h : near (boardMask B) (baseAt B i) (baseAt B j)=true) :
    Parity420.proj7 (P i)=Parity420.proj7 (P j) := by
  have edge (x y : Point) (h : (neighbors (baseAt B x)).testBit (baseAt B y)=true) :
      Parity420.proj7 (P x)=Parity420.proj7 (P y) := by
    by_cases eq : x=y
    · rw [eq]
    · apply Coarse420.edge (non x y eq)
      simp only [coord]
      have lt (v : Point) : baseAt B v < 32 := Nat.mod_lt _ (by decide)
      have ok := adjacent ⟨baseAt B x,lt _⟩ ⟨baseAt B y,lt _⟩
      exact of_decide_eq_true (ok ▸ h)
  simp only [near,Bool.or_eq_true,bne_iff_ne] at h
  obtain first|later := h
  · exact edge i j first
  · obtain ⟨x,hx⟩ := Nat.exists_testBit_of_ne_zero later
    simp only [Nat.testBit_and,Bool.and_eq_true] at hx
    obtain ⟨k,_,e⟩ := List.mem_map.mp (occupant hx.2)
    subst x
    exact (edge i k hx.1.1).trans (edge j k hx.1.2).symm
def links (B G : Nat) : Bool :=
  let mask := boardMask B
  let step (i j : Point) := near mask (baseAt B i) (baseAt B j)
  (List.finRange 9).all fun i =>
    let j := LiftProfile420.groups G i
    i==j || step i j || (List.finRange 9).any fun k => step i k && step k j
theorem assignment {B G : Nat} (P : Point→ZMod 420)
    (coord : ∀ j,(P j).val%30=baseAt B j)
    (non : ∀ j k,j≠k→¬IsUnit (P j-P k)) (yes : links B G=true) :
    ∀ j,Parity420.proj7 (P j)=Parity420.proj7 (P (LiftProfile420.groups G j)) := by
  intro i
  have h := List.all_eq_true.mp yes i (List.mem_finRange _)
  simp only [Bool.or_eq_true,beq_iff_eq,List.any_eq_true,Bool.and_eq_true] at h
  obtain (eq|a)|⟨k,_,a,b⟩ := h
  · exact congrArg (fun j => Parity420.proj7 (P j)) eq
  · exact near_sound P B coord non _ _ a
  · exact (near_sound P B coord non _ _ a).trans (near_sound P B coord non _ _ b)
end FiniteModuli.Radius420

end

section
namespace FiniteModuli.SimpleTriple420
open Finset BinaryLift ConstantChecker420
private abbrev Pt := Fin 9
private def maskSet (m : Nat) : Finset Pt := univ.filter (fun i => m.testBit i.val)
private def first (w : Nat) : Pt := Fin.ofNat 9 (w%16)
private def mask (w j : Nat) := maskSet ((w >>> (4+9*j))%512)
private def row (w j : Nat) : Pair Pt := ⟨first w,mask w j,mask w (j+1)⟩
private def base (B : Nat) (i : Pt) : Int := (DistinctLift420.baseAt B i : Nat)
private def val (P : Pt → ZMod 420) (w j : Nat) := Triple420.subsetValue P (first w) (mask w j)
private def proj30 := ZMod.castHom (by decide : 30∣420) (ZMod 30)
private theorem val30 (x : ZMod 420) : (proj30 x).val=x.val%30 := by
  simp only [proj30,ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.val_natCast]

private theorem match_coordinate (B G w j : Nat) (P : Pt→ZMod 420)
    (co : ∀ i, (P i).val%30=DistinctLift420.baseAt B i)
    (u : Pt→ZMod 7) (ass : ∀ i, Parity420.proj7 (P i)=u (LiftProfile420.groups G i))
    (h : valid (row w j) (base B) (LiftProfile420.groups G)) :
    (val P w j).val%210=(val P w (j+1)).val%210 := by
  let r := row w j
  let x := val P w j
  let y := val P w (j+1)
  have gap : r.gap P=x-y := rfl
  have image (K : Nat) (f : ZMod 420 →+* ZMod K) :
      f (r.gap P)=r.gap (fun i => f (P i)) := by simp only [Pair.gap,map_sub,map_sum]
  have cast (i) : proj30 (P i)=(base B i : ZMod 30) := by
    apply ZMod.val_injective
    rw [val30,co]
    change DistinctLift420.baseAt B i=((DistinctLift420.baseAt B i : Nat) : ZMod 30).val
    rw [ZMod.val_natCast,←co i,Nat.mod_mod]
  have l : proj30 x=proj30 y := by
    apply sub_eq_zero.mp
    rw [←map_sub,←gap,image]
    simp_rw [cast]
    rw [←gap_cast,h.2.1]
    push_cast
    rw [show (30:ZMod 30)=0 by decide,zero_mul]
  have right : Parity420.proj7 x=Parity420.proj7 y := by
    apply sub_eq_zero.mp
    rw [←map_sub,←gap,image]
    apply PairClique420.direction_zero r (LiftProfile420.groups G) u (fun _ => 0) (fun _ => 0) _ ass 0
    · intro k
      simpa only [zero_mul] using h.2.2 k
    · rfl
  apply (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 30 7)).mp
  constructor
  · change x.val%30=y.val%30
    simpa only [val30] using congrArg ZMod.val l
  · change x.val%7=y.val%7
    simpa only [Parity420.proj7,CubeCRT.right_val] using congrArg ZMod.val right

def check (B G w : Nat) : Bool :=
  decide (valid (row w 0) (base B) (LiftProfile420.groups G)) &&
    decide (valid (row w 1) (base B) (LiftProfile420.groups G)) && decide (mask w 0≠mask w 2)

theorem reject (B G w : Nat) (ok : check B G w=true) {A : Finset (ZMod 420)} (cube : CubeCRT.Cubes A)
    (P : Pt→ZMod 420) (inj : Function.Injective P) (inside : ∀ i,P i∈A)
    (co : ∀ i,(P i).val%30=DistinctLift420.baseAt B i)
    (u : Pt→ZMod 7) (ass : ∀ i,Parity420.proj7 (P i)=u (LiftProfile420.groups G i)) : False := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  let h := ok.1.1
  let t := ok.1.2
  exact Triple420.forbid cube P inj inside (first w) (mask w 0) (mask w 1) (mask w 2)
    h.1.1 h.1.2.1 t.1.2.1 h.1.2.2 ok.2 t.1.2.2
    (match_coordinate B G w 0 P co u ass h) (match_coordinate B G w 1 P co u ass t)
end FiniteModuli.SimpleTriple420

namespace FiniteModuli.DistinctConstants420
open ConstantChecker420

private def entryPages : Array Nat := #[
0x481024080e0408020201018080e0406020281010080804020201810080802020001,0x8810400820040f02078103c081e0406020281028081c040d0206010280816040a02,0xa0105008280414020a010500828041402088103c081e040f02098103c0822041202,0x78103c081e040f02078105008280414020a01058082c0415020a81054082a041502,0xc8105008280414020a0105c081e041802078103c081e0411020b810440820041002,0xf0106808280419020a01074082c041c020a8106c082a0415020d010500832041402,
0x1201088083e042302100107c08400422021101084083e041f021001080083e041e02,0x16010ac0854042602148109c084c042602140109c084e04260212810880846042202,0x1701098084a0422020f8108c08400422021101084083e04200210010b4084c042802,0xa01064083a0415020b01070085c0415020d81054082a0415020a81054082c041602,0x18010bc085e0402020201018080e0405020201010080c0405020281074082a041a02,0xe81054082a041502,
0x0,0x0,0xc80c0000000000000c6c0000000000000000000000000000000000000000000,0xd81c00000000190300000680a000000000d6c80000000019d88d010676233b1,0x676833b419da000000000000000000c6cc00003707,0xe42400000000000000000000000000000000000000380800000000000000000,
0x190300000680a000000000d42800000000000000000000000001d0300000700a0000,0x190300000760a00000000000000000000000000000000000000,0x205b000007e0c00001e850000000003e0a000000000796a3d0a1e5a8f2d400000000,0x796e3cb71e5b800008a164206220300000860a0000205b10818816c4109,0x6a18000000000000000000000000000000817040b800000000000000000,0xc8188c0c00001d828000000000000000000000000000001b868c81800003405,
0x24871203895720000248700000901c00002383000000000420622030000000000000,0x270500000921c00002487000009a1c00000000132e8961c4cba000012c3800000000,0x12af0921a0000248613eec9c1e0000,0x0,0x0,0x205b144182620130a000000000a0140000000000000796a130a1e5a8f2d400000000,
0x1e5b8f2dc796e54102a0284c400000500b298315418a8205405000014c18816c5209,0x2b83084140000560c000000000000000000000000008170000000000000000000000,0x15c18b20c58102c028000000000000000000000421a21052b0680000637a0000,0x2e0316c40b60e0000240312430957c00002d0300000a8205405298315418a80a0000,0x2f0316818000054102a0294c18aa0c540500000000000004abf2d8717818ba0c4806,0xd8105408320419020a01064082e041802078105c08220410022f8117c081e040f02,
0xd81054083204230215810a4084c042402110108c083e04200230010640838041b02,0x338b19054cc28651231891904cc2266111310898c48c620620830888640838041b02,0x34069bc34dc1a6e0c37061b458d82c691635891a848d22e680d,0x0,0x38809c060e03000000000000000000000000000f2dc796e40b6000000000796a3cb5,0x3a809d004ec0274013a809d004e202710138809c004e002730138809cc04e4027201,
0x3c809e404f20279013b809dc04f00278013b809dc04f00278013b809c404e6027401,0x3d8d1fc68fc347d1a3e0d1e468f2367b1a3d0d1e464f23279013c809e060f0307901,0x439021c7d0c3e831e418ca08650a3a841d420ea0c710438821c408e1fc68fc34801a,0x46112288912448b224591228891244831c410e1fc7910427f1d3e8ea0064f6327b19,0x488c240611e448e2247912388914448c2246112348912448b2245912288914448c22,0x4812a5c912c469623498e24c712638941c498e254712838931f490c2406122309018,
0x4a8fa647d2a3e9b284d14268a132509b284d14264a12c4a93194a0ca609d204c911b,0x4812a48b1203695204a90270ad36329a194d0ca48a92052911b4812a647d323e951f,0x4797238b94652a22d500ca84651832a0194f93a789d164e8f18470c274611c309221,0x459822c6d164a8f234711a30ad18408a20460da2c6516328b19468ca24651632a42f,0x5418248cd2036991f4a8fa70a136509a284b99258952638a71c4a0e2607d4c3ea531,0x560e2ac71303e981f4c0fab07d563e981f550c2a4615230a918548c2a4611636a434,
0x558ca609d564eaa235491aa46d524ab035571aabcd55c6aae1b568e2ac713038981c,0x588fab07d583e9c1f4e0fab07d38509c285614270a158509c28580f2b86d5a329819,0x540dad0616630b2185492aa8796240ac205610270ad583aac1d551aaa4d55236a925,0x59172ec817440b61b5b12ae4656a32b819540caa0656e60b4355b0cad865504eb527,0x588fab07d3850be25570dab4717a38ab1c4c0faf47d563eb91e5e1aad0d5646ab42e,0x3c0c1f0610e4486224311218890e4486224311218890c4486224311218895036a91b,
0x3d8c9ec64f4327b193d8c9f4d8fa6c7d363c8c9e464f23279193d9b1e8d8f66c7c18,0x408fa087cfa6e7b1b3d929fcdcfa6e7d373e1b9f4dcf86ebf373c9b9e46cf24a8019,0x3d929ec94fa307d183e0c2187d0c508628411c210950438821c408e2087d043e821f,0x3c8d9e494f24a791b3b959dc68f03479193c8c9e464f03078183c0c208a0fa707b1b,0x5e8e2f47d7444b5225c111e46cf030862843141e494f23678363b9b1e0d97e6c7936,0x5614260e17c4aae1b5712a60713038ab1c4c0faf47d563eb734548da70a15850be25,
0x3e9b9ec6cf64ac0253d929f460fa307c184c142a06d504ab734541a2a46d583e9c28,0x4691234898644c3224691308058002c1013f00b00058002a82254111e46cf0308228,0x538e320618e30c6226291318898a44c422619130c891a44c3226191310891a448d22,0x6594298a14c50c9286412b206d9232a719538cb28ad4c4ec82b6391b206d9238c91c,0x670cb3c653e32c319670cb386d8a30c518628c334ad9056cc336415b247d4e3eca28,0x6594298a1943ea61f618db148d86568d20618db4cad9c36c62e6297348ada266d033,
0x5e8caf4657c56be356a0e350717a38be185f0c2f8617c30c31b670db206d4e3eca28,0x6b8c35861a856be2b5f12af8ad7c72d41f5e8fb50a1aa50d4285e94350a17c36d419,0x6111354a17a38d7356b1ab5cb9ac5cd9206c12ad465b032d8196b9ab6065b232d819,0x600cb00ad8034da183f0c1f860fc30c21f610fb04ad8256c019600cb00658444c222,0x5e8fb54a17a50d9226095b00ad106cc025600cb00658032da1a6095b00651032c019,0x61112f471ac6ab5196c0cb507d7c6ad41c5e8e2f8617c307e183f0c354a17a50bd1c,
0x708c38461c26ee0376f80b747dba3edc186d8c37005bc02dc016e8cb7005b602bd1c,0x55942ac7d5e30ae18729139089c844e422719b380d9c03280193d0c9e869c430e118,0x771e3b4f1d876eb3b751d3a461d230e719738cba061d030e719738cb98890244dc18,0x1f07ef53e7b9d3d8fdea7c00007a1ebccf5e47aee3c781ebc4f5e07aef3c,0x8021bfd09fc82fd407e1ebecf1f478f93f0000000000000000000000000000000000,0x82a24111202890344812240511dc88ed44,
0x2108b07c183e080000000000008360000000000000000000000000000000,0x42d180000000000000000000010a4600000000000000000000000002128a0000,0x891cc44e61e731039879cc38e61a730c48000000002128e000000000000000000000,0x8fa44792000011d488e2546d2634931939879cc4ce6307317398b1cc54e628731339,0x9321800000000000092a7c953c0000000000004913a4691224d87a4489324299204b,0x9328ca5464ca328510000000000000000093a8000000000000000000000000012643,
0x93aa4b1525ea92e5496878000252a7265393298000000012c529587cab0a55852951,0x26aacc6569a2b30d5988ad315593aa800024ca726539987ccb0e62a93054,0x9321c990c00011b499b2ccd56268b00000000046d5e36af094700000000000000000,0x20087004300000000000013b5f9d2f0000272bd385d9bae4d16e4eb40000,0xa03180000000000009fb14f988000000009eb08000000013c6000000000000000000,0x14464a1b250d9000000000000000002858942c400000000282c20000,
0x0,0xa43351f1400000000a332800028ac20000,0xa8b5d45a800015069a7e3d3b1a00a34d68a63452da294d00000a4b38000000000000,0x4d5ba68da00000000000000001276c000000000000000000000000024ca20000,0xad39565cab0ea0000abba559ceaa9d5472a9b8800000000fb700000549bc00000000,0x9abb80000000000008dabd45d80000000000004d5118c88c44400005732000015b4e,
0x51de8000134790000575e212ce0000,0xb21e58cf2c679627cae665732ec4f80000b0a957f2abf95607bafe4d7f2400015e4e,0x771ebb4f6d2796b3cb51e5a4f2d079673cb41e59cf2cc78fd3cb29e3e8f2c879643c,0xb83fdadfa18fd6e7eb12bd7332aafb6f7dae65db9f400016d3db61ed84f5da7aee3d,0xbac25d612e9093984ba424e612e70937849c424de127109725cb8c1c560a29037080,0xc0c360212febd7e84beafdf572f90d7b5ebd2f5e612f10b7784bb2e5d612e9093984,
0xc5c662a2f1315898ac4450000000000000c3c4e16270d138589c24400003070f8272,0x31d9c0000c3c0616030d018580c666e363f199b8ccd00006263b12c38b8d,0x65744000142d0a1686514728a39251c9a8e494722c390cfc4a0e3e2f0ec00000,0xd03767f5400019e64ceb26719337259a7ba16a6334f33239891cc48e5e4685a59690,0xbb30ea656712ba866d430e9d9b4f29a67500006958748ae0000d1a968b5b43260000,0xd94cec6636115af8ad74be1e030b01ac92d6cb6b25b572daa96d54b50b5c0001768e,
0xddcf6e9cb733bb896dbc966e4a9b39b69cdace52e3e95374c9aca28e49476931b398,0xdfec4613a3d331da28ed143e8606dd05a082b74127e07250192df296f6037b01bc7e,0x8c52c52962b4b17a5e152d736aa94906d9e0a440e8f8147c0a381c940e4a05250392,0xe3d4e1e030b01878000005daa2e50765a7e33c5736ed888ed44e2d34613b894dc3a6,0x73aaf9b57ccabe455f2aaf9757caabe4d5f22af015703a3cdd56d69f6153aea9,0x3a359d0dee86f743779fb800000000000000000000000000000000000000,
0xe9d6f4a00000000000000000000000000000000000000000000000073f7f9fbe0000,0xeff077910000000000000776b7b95bdb88ed4476623b111d788e9c475a23ab31d48a,0xf0540000000000000000000000000107e2000041b640000c39294c0000000001dfe1,0xe86f00003c55fe1ae00000000000000000000000000000000000000000000001cbab]
private def entry (i : Nat) : Nat := ((entryPages[i/16]?.getD 0) >>> (17*(i%16))) % 131072
private def signCodePages : Array Nat := #[
0x813482ae01448242010e006e8092005c80808c3977f680fe006c80da6685005a,0x19c46f27557d1a9a55c36fb589a71a981a9b558d6f49890519f60146816a0110,0xb13567d09b4046f01450403010f0361006d1a9c033d005b032c8350867a032a,0x6c8a644d6c5563e24fc36c5463e158990c0689aa50e61bbe78946e3768c121e0,0x19c15f08868119af5ef66c8e861201a74cf1013b6a044dd960816c8b644e4fc2,0x38d6b474fbf65916a06813655f5809455d180828356688808a66c8d867e8680,
0x58ea1c7d1c800a211c8109b508a76a0519f560826d2f867d032b835358e94cf0,0x4d0203b10c07]
private def signCode (i : Nat) : Nat := ((signCodePages[i/16]?.getD 0) >>> (16*(i%16))) % 65536
private def circuitPages : Array Nat := #[
0xa3028a840a09f3c7670d9a9930065cb159426064809190023e3808d8c022e2808988021c0430584020e08080,0xc790371e30bc5890e72141c07efa5debcbb74e405c37b66ad2cd929b160bc0572d9c58ae5d52997509e992a4,0xedd8afaf529d0a9a7a33e6e5c98f8b0dde0be837aedcdbb54f02cd8c0af5b56a53d2a2af427cecd992f2a4a9,0x3cb8a0ede18f937ee]
private def circuit (i : Nat) : Nat := ((circuitPages[i/16]?.getD 0) >>> (22*(i%16))) % 4194304
private def tripletPages : Array Nat := #[
0x8ac4132300158250401d0c09801a0813203410240168a06307d3c0d105a28162034102210e86060285400c815aa8144194c0281269204220d04088432122,0x6b344266822411804009033a20d2641401208c1098122088029120b00120224092484444168a05601d0c0a183a09642154a02d1068205800d040a109a481,0x91018026810c8599820901130812022420642cc100481a10c582b01043216840124882c80480888e0903242604802220a44d082349888822911125010060,0x1684415132088288801105410462223100501c0280a83a104502501184204484c11102401409808428130204cc613268240d0842c95048e0903390452268,0x218a80884615011202802208a43802721884088210a03604616023a04803118008c0c9100d8258843014c1c0d20382008828080210a005a11053ca970180,0x83998448451080904a16013904521a2128580503c110058541d01b080360961907406cb93d0688602e06b1805609421898088340e80de008228020084240,
0x1505c08f00420c020c5400a9004418020090300210c035892210421b0220d80c03c08a481800624b023224054c82422898048861a80e08a2c012549a0412,0x5220404c220a839c400f03311062281110501c080210c2080250321142006534970182220a0358481806b40504155912982803417025e008223040104320,0x40920622240c056262b010940440166300d0050400901e120200b32148c02413044086a5208892622109111842024100481c09032158108300b3210c2551,0x80140640500b81210c310bb1046a2271206026e240c04e04e1b063c05003011805802f046831d4983017008024078301500d06028841d904d072900481a0,0x100410a02008224044610022210c820620090301003208b0c04e06781a590ab806510810e40032180ac0603015008040110580601702398068068]
private def triplet (i : Nat) : Nat := ((tripletPages[i/16]?.getD 0) >>> (31*(i%16))) % 2147483648
private def groupCodePages : Array Nat := #[
0x306033000836333000336333000036333000006333000306333000000333000800333000830333000330333000030333000300333000070333000370333000800440000400440000,0x330533000300033000373033000833033000803033000370033000830033000806033000836033000333033000303033000330033000606066000666066000336033000036033000,0x303333000033033000373533000333533000833533000033533000803533000505555000003533000303533000370533000800533000830533000300533000500555000030533000,0x777047000676046000606046000806043000506545000777747000676646000606646000574545444774747444570545000500545000800543000770747000070543000373333000,0x876003000676006000676606000806503000606606000870503000570505000770707000770547000776747000676446444776047000306043000770047000370043000870043000,0x6033000770507000776007000776707000506505000770577000776777000506555000770777000570555000776077000406044000770077000470044000777077000676066000,
0x830343000030343000830043000833043000803043000303043000033043000830303000833003000833503000803503000830503000303503000530503000330503000800033000,0x822042200022002200222042200022042200202042200002042200242442244422442244222442244646442244646446644246442244226442244426442244666446644466446644,0x455545500055545500005505500545545544505545500445545544005545500802002200824442244224442244800042200200042200820042200220042200020042200802042200,0x2502200002542200455545544224242244224542244424542244554545544220242200500542200500545500454545544050545500550545500544542244544545544244542244,0x242200200242200820242200424242244020242200844242244244242244202242200050505500020502200545545500242542200422542200022542200442542244242542244,0x842442244200202200020202200822242200842242244442242244802242200002242200242242200242242244002202200422242200422242244022242200824242244800242200,
0x802502200202502200270502200800502200820502200220502200550505500200502200500505500855505500055505500805505500505505500220002200222002200202002200,0x840444400800444400040444400000444400400444400822002200802202200202202200822202200022202200820202200220202200272502200222502200822502200022502200,0x375533533535533533835533533303033300200033200030033300200222200022022200202022200220022200804444400004444400804044400844044400044044400004044400,0x326233200326233222236233233372233222536533533636633633676633600570533500850555500770733700370533200535533500555533500355533500375533500575533500,0x270203200070203200770707700273233233676606200606606200570505200500505200800503200070503200575503500075503500505503500005503500805503500866066600,0x276203200226203200206203200806203200866606600066606600370203200220203200820203200330303300200203200800203200830303300030303300770207200870203200,
0x303003300803003300676006200777007700606006200806003200666006600066006600873003300866006600830003300770007700272203200833303300803303300676206200,0x474044400874044400636363633676063600803333300846443400343443433373443433473443433370303300575505500875505500370003200870003200373003300833003300,0x826023200806023200232323233236323233226323233326323233470044200470444400870444400776773700536553533875555500805555500836343233436343433406043400,0x836533233443543433870303300873533233223533233220503200220003200226003200206003200776707700553533533550503500556503500506503500572525222676026200,0x853533533773733733555533533575533533823233233822233233222233233832233233232233233226233233636233233666633633366633633866633633777733733636633233,0x344443400434443433404443400436443400446443400346443400436443433606663600006440400406443400433443433443443433773773733440443400040443400866333633,
0x4043400006043200443343433873343233474043400074043400404043400804043400666063600866063600066063600843343433840043400770073700434443400040440400,0x70540200575553500375553500835553533505553500636363233474343433374343433834343433777373233376343233666363633866363633366363633400043400070043200,0x202023200606023200823323233223323233773323233273323233066663600400443400470443400556553500506553500866663600550553500800540200500553200570553500,0x876333233222003200666003600800220200820223200220223200355553500535553533005550500832323233636323233222023200820023200220023200822023200802023200,0x870040200806440400840440400800440400870440400470440400070440400400440400206023200773233233802003200802203200202203200020203200770703700555503500,0x870500200575500500272520200270520200822020200270020200276020200226020200826020200806020200820020200202020200206020200666060600606060200806040200,
0x336043200330543200406440400]
private def groupCode (i : Nat) : Nat := ((groupCodePages[i/16]?.getD 0) >>> (36*(i%16))) % 68719476736

def applies (i : Nat) : Bool := entry i != 0
def groupsAt (i : Nat) : Nat := groupCode ((entry i-1)/256)
def labelsAt (i : Nat) (k : Fin 9) : Fin 9 := Fin.ofNat 9 ((groupsAt i >>> (4*k.val))%16)
def coordsAt (i : Nat) (k : Fin 9) : Nat := (Base420.distinctRow i >>> (5*k.val))%32
private def recipe (i : Nat) := (entry i-1)%256
private def word (i : Nat) := circuit (recipe i-175)
private def rows (w : Nat) (k : Fin (w.log2 / 7)) := signCode ((w >>> (7*k.val))%128)
private def arithmetic (i : Nat) : Bool :=
  if recipe i < 175 then SimpleTriple420.check (Base420.distinctRow i) (groupsAt i) (triplet (recipe i))
  else decide (check (rows (word i)) (fun k => (coordsAt i k : Int)) (labelsAt i))
private def correct (i : Nat) : Bool :=
  !applies i || Radius420.links (Base420.distinctRow i) (groupsAt i) && arithmetic i

private def rangeOK (s n : Nat) : Prop := ∀ i, s ≤ i → i < s + n → correct i=true
private theorem checked {s n : Nat} (h : (List.range' s n).all correct=true) : rangeOK s n := by
  intro i lo hi
  exact List.all_eq_true.mp h i (List.mem_range'.mpr ⟨i-s,by omega,by omega⟩)
private theorem join {s n m : Nat} (a : rangeOK s n) (b : rangeOK (s+n) m) : rangeOK s (n+m) := by
  intro i hi hi'
  by_cases h : i < s + n
  · exact a i hi h
  · exact b i (by omega) (by omega)
private theorem split8 {s : Nat}
    (a : rangeOK s 4) (b : rangeOK (s+4) 4) : rangeOK s 8 := join a b
private theorem split16 {s : Nat}
    (a : rangeOK s 8) (b : rangeOK (s+8) 8) : rangeOK s 16 := join a b
private theorem split32 {s : Nat}
    (a : rangeOK s 16) (b : rangeOK (s+16) 16) : rangeOK s 32 := join a b

private def page (s : Nat) (h : rangeOK s 32 := by
    apply split32 <;> apply split16 <;> apply split8 <;> exact checked (by decide +kernel)) :
    PLift (rangeOK s 32) := ⟨h⟩
private def certificate0 := page 0
private def certificate32 := page 32
private def certificate64 := page 64
private def certificate96 := page 96
private def certificate128 := page 128
private def certificate160 := page 160
private def certificate192 := page 192
private def certificate224 := page 224
private def certificate256 := page 256
private def certificate288 := page 288
private def certificate320 := page 320
private def certificate352 := page 352
private def certificate384 := page 384
private def certificate416 := page 416
private def certificate448 := page 448
private def certificate480 := page 480
private def certificate512 := page 512
private def certificate544 := page 544
private def certificate576 := page 576
private def certificate608 := page 608
private def certificate640 := page 640
private def certificate672 := page 672
private def certificate704 := page 704
private def certificate736 := page 736
private def certificate768 := page 768
private def certificate800 := page 800
private def certificate832 := page 832
private def certificate864 := page 864
private def certificate896 := page 896
private def certificate928 := page 928
private def certificate960 := page 960
private def certificate992 := page 992
private def certificate1024 := page 1024
private def certificate1056 := page 1056
private def certificate1088 := page 1088
private def certificate1120 := page 1120
private def certificate1152 := page 1152
private def certificate1184 := page 1184
private def certificate1216 := page 1216
private def certificate1248 := page 1248
private def certificate1280 := page 1280
private def certificate1312 := page 1312
private def certificate1344 := page 1344
private def certificate1376 := page 1376
private def certificate1408 := page 1408
private def certificate1440 := page 1440
private def certificate1472 := page 1472
private def certificate1504 := page 1504
private def certificate1536 := page 1536
private def certificate1568 := page 1568
private def certificate1600 := page 1600
private def certificate1632 := page 1632
private def certificate1664 := page 1664
private def certificate1696 := page 1696
private def certificate1728 := page 1728
private def certificate1760 := page 1760
private def certificate1792 := page 1792
private def certificate1824 := page 1824
private def certificate1856 := page 1856
private def certificate1888 := page 1888
private def certificate1920 := page 1920
private def certificate1952 := page 1952
private theorem complete : rangeOK 0 1984 := (join (join (join (join (join certificate0.down (join certificate32.down certificate64.down)) (join (join certificate96.down certificate128.down) (join certificate160.down certificate192.down))) (join (join (join certificate224.down certificate256.down) (join certificate288.down certificate320.down)) (join (join certificate352.down certificate384.down) (join certificate416.down certificate448.down)))) (join (join (join (join certificate480.down certificate512.down) (join certificate544.down certificate576.down)) (join (join certificate608.down certificate640.down) (join certificate672.down certificate704.down))) (join (join (join certificate736.down certificate768.down) (join certificate800.down certificate832.down)) (join (join certificate864.down certificate896.down) (join certificate928.down certificate960.down))))) (join (join (join (join certificate992.down (join certificate1024.down certificate1056.down)) (join (join certificate1088.down certificate1120.down) (join certificate1152.down certificate1184.down))) (join (join (join certificate1216.down certificate1248.down) (join certificate1280.down certificate1312.down)) (join (join certificate1344.down certificate1376.down) (join certificate1408.down certificate1440.down)))) (join (join (join (join certificate1472.down certificate1504.down) (join certificate1536.down certificate1568.down)) (join (join certificate1600.down certificate1632.down) (join certificate1664.down certificate1696.down))) (join (join (join certificate1728.down certificate1760.down) (join certificate1792.down certificate1824.down)) (join (join certificate1856.down certificate1888.down) (join certificate1920.down certificate1952.down))))))

theorem links_at (i : Nat) (hi : i < 1984) (live : applies i=true) :
    Radius420.links (Base420.distinctRow i) (groupsAt i)=true := by
  have h := complete i (Nat.zero_le _) hi
  simp only [correct,live,Bool.not_true,Bool.false_or,Bool.and_eq_true] at h
  exact h.1

theorem no_lift_at (i : Nat) (hi : i < 1984) (live : applies i=true)
    {A : Finset (ZMod 420)} (cube : CubeCRT.Cubes A) (P : Fin 9 → ZMod 420)
    (inj : Function.Injective P) (inside : ∀ k,P k∈A)
    (coord : ∀ k,(P k).val%30=coordsAt i k) (u : Fin 9 → ZMod 7)
    (assignment : ∀ k,Parity420.proj7 (P k)=u (labelsAt i k)) : False := by
  have h := complete i (Nat.zero_le _) hi
  simp only [correct,live,Bool.not_true,Bool.false_or,Bool.and_eq_true] at h
  have t := h.2
  unfold arithmetic at t
  split at t
  · exact SimpleTriple420.reject _ _ _ t cube P inj inside coord u assignment
  · apply ConstantChecker420.no_lift _ _ _ (of_decide_eq_true t) cube P inj inside _ u assignment
    intro k
    exact congrArg (fun x : Nat => (x : Int)) (coord k)

theorem no_lift_nonunit (i : Nat) (hi : i < 1984) (live : applies i=true)
    {A : Finset (ZMod 420)} (cube : CubeCRT.Cubes A) (P : Fin 9 → ZMod 420)
    (inj : Function.Injective P) (inside : ∀ k,P k∈A)
    (coord : ∀ k,(P k).val%30=coordsAt i k)
    (non : ∀ j k,j≠k→¬IsUnit (P j-P k)) : False :=
  no_lift_at i hi live cube P inj inside coord (fun k => Parity420.proj7 (P k))
    (Radius420.assignment P coord non (links_at i hi live))
end FiniteModuli.DistinctConstants420

end

section
namespace FiniteModuli.Truth420
def lead7 (f : Nat → Nat) :=
  f (((List.range 9).find? fun i => f i%7≠0).getD 0)%7
def inv7 (v : Nat) := #[1,1,4,5,2,3,6][v%7]?.getD 1
def rawValue (x : RowEval420.Result) (i : Nat) : Nat :=
  (((x.groups.toArray[i]?.getD 0)%7).toNat)

def prodTag (bits i : Nat) : Nat :=
  let bit := (bits >>> (10*i))%1024
  (if bit≥512 then full else 0) ^^^ truth (bit%512)
end FiniteModuli.Truth420
end

section
open Finset
open FiniteModuli.ConstantChecker420 FiniteModuli.ConstantReplay420
namespace FiniteModuli.Truth420

def fieldBits : Nat → (Nat → Nat) → Nat
  | 0,_ => 0
  | n+1,f => f 0%64 + 64*fieldBits n (fun i => f (i+1))

private theorem bits_get (n i : Nat) (hi : i<n) (f : Nat → Nat) :
    (fieldBits n f / 64^i)%64=f i%64 := by
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [fieldBits]
    | succ i =>
      rw [pow_succ, Nat.mul_comm (64^i) 64, ← Nat.div_div_eq_div_mul]
      have h : (fieldBits (n+1) f)/64=fieldBits n (fun j => f (j+1)) := by
        simp [fieldBits,Nat.add_mul_div_left, Nat.div_eq_of_lt (Nat.mod_lt _ (by decide : 0 < 64))]
      rw [h,ih i (by omega)]

private theorem vfield_get (f : Nat → Nat) (j : Point) :
    vfield (fieldBits 9 f) j=((f j%64 : Nat) : ZMod 7) := by
  unfold vfield
  rw [Nat.shiftRight_eq_div_pow, pow_mul,show 2^6=64 by decide,bits_get _ _ j.isLt]

def canonical (f : Nat → Nat) :=
  let s := inv7 (lead7 f)
  fieldBits 9 fun k => (s*f k)%7
theorem canonical_get (f : Nat → Nat) (j : Point) :
    vfield (canonical f) j=(inv7 (lead7 f) : ZMod 7)*(f j : ZMod 7) := by
  rw [canonical,vfield_get,Nat.mod_eq_of_lt (show _%7 < 64 by omega),
      ZMod.natCast_mod,Nat.cast_mul]

private theorem inv_ne (k : Nat) : (inv7 k : ZMod 7)≠0 := by
  unfold inv7
  generalize hv : k%7=v
  have small : v<7 := hv ▸ Nat.mod_lt _ (by decide)
  interval_cases v <;> decide

private theorem proper_of_eval {B G c : Nat} (positive : (RowEval420.eval B G c).truth≠0) :
    (physicalRow c).proper := by
  have npos : anchorOf c ∉ (physicalRow c).pos := by simp [physicalRow]
  have nneg : anchorOf c ∉ (physicalRow c).neg := by simp [physicalRow]
  refine ⟨npos,nneg,fun same => ?_⟩
  have gap (i : Point) : BinaryLift.coeff (physicalRow c) i=0 := by
    simp [BinaryLift.coeff,BinaryLift.Pair.gap,same]
  have all (i : Point) : (rowMask c).testBit i=false := by rw [rowMask_eq,gap];decide
  apply positive
  rw [RowEval420.truth_word_eq]
  unfold truth
  have aux (l : List Point) :
      (l.foldr (fun (j : Point) w => if (rowMask c).testBit j.val then col j ^^^ w else w) 0)=0 := by
    induction l with
    | nil => rfl
    | cons j l ih => simp only [List.foldr_cons,all j,Bool.false_eq_true,if_false,ih]
  exact aux _

def derived (B G c : Nat) : Nat×Nat :=
  let r := RowEval420.eval B G c
  (canonical (rawValue r),
    if r.truth != 0 && r.base%30==0 then full ^^^ (bias (r.base/30) ^^^ r.truth) else 0)

theorem derived_safe {B G : Nat} (a : Realized B G) (c : Nat) :
    a.denies (derived B G c).1 (derived B G c).2 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  intro bit z
  let r := RowEval420.eval B G c
  change ((if r.truth != 0 && r.base%30==0 then _ else 0 : Nat).testBit a.x.val)=true at bit
  split at bit <;> rename_i cond
  · have rc : r.truth≠0 ∧ r.base%30=0 := by simpa using cond
    have proper := proper_of_eval rc.1
    have s (j : Point) : (rawValue r j : ZMod 7)=(r.groups[j.val] : ZMod 7) := by
      have nn : 0 ≤ r.groups[j.val]%7 := Int.emod_nonneg _ (by decide)
      simp only [rawValue,Vector.getElem?_toArray,Vector.getElem?_eq_getElem j.isLt,
        Option.getD_some]
      rw [←Int.cast_natCast,Int.toNat_of_nonneg nn]
      exact ZMod.intCast_mod _ 7
    change dot7 (canonical (rawValue r)) a.u=0 at z
    simp only [dot7,canonical_get,s,mul_assoc,←Finset.mul_sum] at z
    have zz := (mul_eq_zero.mp z).resolve_left (inv_ne _)
    have right : (physicalRow c).gap (fun i => Parity420.proj7 (a.P i))=0 := by
      apply PairClique420.direction_zero (physicalRow c) (LiftProfile420.groups G) a.u
        (fun h => (r.groups[h.val] : ZMod 7)) (fun _ => 0) _ a.groups (1 : ZMod 7)
      · intro h
        rw [←groupSum_eq,←RowEval420.group_eq B G c h]
        simp [r]
      · simpa using zz
    have beh : (physicalRow c).gap (LiftProfile420.coords B)=30*(r.base/30) := by
      rw [←baseSum_eq,←RowEval420.base_eq B G]
      change r.base=30*(r.base/30)
      omega
    have req := Parity420.required a.cube a.P a.inj a.inside _ a.y a.rep
      (physicalRow c) proper (r.base/30) beh right
    have htag : (tag B c).testBit a.x.val=false := by
      simpa [tag,←RowEval420.base_eq B G, ←RowEval420.truth_word_eq (G:=G) (B:=B),r,
        Nat.testBit_xor,full_true] using bit
    have tagval := tag_eval B c a.y a.x a.eqb
    rw [htag,Int.cast_add,BinaryLift.gap_cast] at tagval
    rw [←RowEval420.base_eq B G] at tagval
    rw [←tagval] at req
    exact (by decide : bitField false≠1) req
  · simp at bit

end FiniteModuli.Truth420
end

section
open Finset
namespace FiniteModuli.Truth420

def computed (B G : Nat) (rows : List Nat) : Nat×Nat :=
  let pairs := rows.map (derived B G)
  let v := (pairs.head?.getD (0,0)).1
  (v,merge (pairs.map fun p => if v=p.1 then p.2 else 0))

theorem computed_safe {B G : Nat} (a : Realized B G) (rows : List Nat) :
    a.denies (computed B G rows).1 (computed B G rows).2 := by
  intro bit
  obtain ⟨w,mem,good⟩ := merge_hit _ _ bit
  obtain ⟨z,m,rfl⟩ := List.mem_map.mp mem
  obtain ⟨row,_,rfl⟩ := List.mem_map.mp m
  split at good <;> rename_i eq
  · rw [show (computed B G rows).1= (derived B G row).1 from eq]
    exact derived_safe a row good
  · simp at good

def delta (a b j : Nat) := (digit7 a j+63-digit7 b j)%7
def searchRay (arr : Array (Nat×Nat)) (v : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel+1, a, b =>
    if a≥b then 0 else
      let j := (a+b)/2
      let z := (arr[j]?.getD (0,0)).1
      if z=v then j else if z<v then searchRay arr v fuel (j+1) b else searchRay arr v fuel a j
def rayAt (arr : Array (Nat×Nat)) (vv i j : Nat) :=
  let key := canonical (delta (vertex vv i) (vertex vv j))
  let slot := searchRay arr key 12 0 arr.size
  let z := arr[slot]?.getD (0,0)
  if z.1=key then z.2 else 0

private theorem delta_val (a b j : Nat) :
    ((delta a b j : Nat) : ZMod 7)=(digit7 a j : ZMod 7)-digit7 b j := by
  unfold delta
  rw [ZMod.natCast_mod,Nat.cast_sub (by unfold digit7;omega),Nat.cast_add]
  simp [show (63 : ZMod 7)=0 by decide]

private theorem at_safe {B G : Nat} (a : Realized B G) (arr : Array (Nat×Nat))
    (safe : ∀ z∈arr,a.denies z.1 z.2) (vv i j : Nat)
    (hit : (rayAt arr vv i j).testBit a.x.val=true) :
    dot7 (vertex vv i) a.u≠dot7 (vertex vv j) a.u := by
  intro same
  unfold rayAt at hit
  dsimp only at hit
  split at hit <;> rename_i eq
  · generalize hm : searchRay _ _ _ _ _=m at hit eq
    cases entry : arr[m]? with
    | none => simp [entry] at hit
    | some z =>
      simp only [entry,Option.getD_some] at hit eq
      apply safe z (Array.mem_of_getElem? entry) hit
      rw [eq]
      unfold dot7 at *
      simp only [canonical_get,delta_val,
        mul_assoc,←Finset.mul_sum,sub_mul,Finset.sum_sub_distrib]
      change _*((∑ h : Point,vfield (vertex vv i) h*a.u h)-(∑ h : Point,vfield (vertex vv j) h*a.u h))=0
      rw [same,sub_self,mul_zero]
  · simp at hit

def colorWord (arr : Array (Nat×Nat)) (vv bits : Nat) (prod : Bool) :=
  let n := if prod then 15 else 8
  meet ((List.range n).flatMap fun j => (List.range j).map fun i =>
    rayAt arr vv i j ||| (if prod then prodTag bits i ^^^ prodTag bits j else 0))

theorem color_safe {B G : Nat} (a : Realized B G) (arr : Array (Nat×Nat))
    (safe : ∀ z∈arr,a.denies z.1 z.2) (vv bits : Nat) (prod : Bool) :
    (colorWord arr vv bits prod).testBit a.x.val=false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  let field (i : Nat) := dot7 (vertex vv i) a.u
  let tagg (i : Nat) := (prodTag bits i).testBit a.x.val
  have sep {i j : Nat} (lo : i < j) (hi : j < (if prod then 15 else 8))
      (eq : field i=field j) (tags : prod=true → tagg i=tagg j) : False := by
    have h := meet_hit _ _ hit _ (List.mem_flatMap.mpr ⟨j,List.mem_range.mpr hi,
      List.mem_map.mpr ⟨i,List.mem_range.mpr lo,rfl⟩⟩)
    rw [Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with good|bad
    · exact at_safe a arr safe vv i j good eq
    · cases prod with
      | false => simp at bad
      | true =>
        have t := tags rfl
        change (prodTag bits i).testBit a.x.val=(prodTag bits j).testBit a.x.val at t
        simp [Nat.testBit_xor,t] at bad
  cases prod with
  | false =>
    have inject : Function.Injective (fun i : Fin 8 => field i.val) := by
      intro i j eq
      rcases lt_trichotomy i j with h|e|h
      · exact (sep h j.isLt eq (by simp)).elim
      · exact e
      · exact (sep h i.isLt eq.symm (by simp)).elim
    have card := Fintype.card_le_of_injective _ inject
    simp [ZMod.card] at card
  | true =>
    have inject : Function.Injective (fun i : Fin 15 => (field i.val,tagg i.val)) := by
      intro i j eq
      rcases lt_trichotomy i j with h|e|h
      · exact (sep h j.isLt (congrArg Prod.fst eq) (fun _ => congrArg Prod.snd eq)).elim
      · exact e
      · exact (sep h i.isLt (congrArg Prod.fst eq.symm) (fun _ => congrArg Prod.snd eq.symm)).elim
    have card := Fintype.card_le_of_injective _ inject
    simp [Fintype.card_prod,ZMod.card] at card

def directCheck (B G : Nat) (groups : List (List Nat)) (vv bits : Nat) (prod : Bool) :=
  let arr := (groups.map (computed B G)).toArray
  let z := arr[0]?.getD (0,0)
  ((if z.1=0 then z.2 else 0) ||| colorWord arr vv bits prod)==full

theorem direct_no_lift {B G : Nat} (groups : List (List Nat)) (vv bits : Nat) (prod : Bool)
    (ok : directCheck B G groups vv bits prod=true) {A : Finset (ZMod 420)} (cube : CubeCRT.Cubes A)
    (P : Point → ZMod 420) (inj : Function.Injective P) (inside : ∀j,P j∈A)
    (coord : ∀j,((P j).val%30 : Nat)=LiftProfile420.coords B j)
    (u : Point → ZMod 7) (assign : ∀j,Parity420.proj7 (P j)=u (LiftProfile420.groups G j)) : False := by
  obtain ⟨y,x,rep,eq⟩ := normalized_lift B P coord
  let a : Realized B G := ⟨A,cube,P,inj,inside,y,x,rep,eq,u,assign⟩
  let arr := (groups.map (computed B G)).toArray
  have safe (w) (m : w∈arr) : a.denies w.1 w.2 := by
    have h : w∈groups.map (computed B G) := by simpa [arr] using m
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp h
    exact computed_safe a r
  let z := arr[0]?.getD (0,0)
  have hx : ((if z.1=0 then z.2 else 0) ||| colorWord arr vv bits prod)=full := eq_of_beq ok
  have hit := full_true a.x
  rw [←hx,Nat.testBit_or,Bool.or_eq_true] at hit
  rcases hit with zero|right
  · dsimp only [z] at zero
    cases idx : arr[0]? with
    | none => simp [idx] at zero
    | some entry =>
      by_cases h : entry.1=0
      · simp only [idx,Option.getD_some,h,if_true] at zero
        apply safe entry (Array.mem_of_getElem? idx) zero
        simp [h,dot7,vfield]
      · simp [idx,h] at zero
  · rw [color_safe a arr safe] at right
    contradiction
end FiniteModuli.Truth420
end

section
namespace FiniteModuli.DistinctCliques420
open Truth420
private def maskBook : Array Nat := #[
0x5575013d6c010c065573017e1e60009901240404013e19cf222e19ce27df009b1f651be20123036308b80b671e61570404d301a9047003620308038f0d4a00831a281b360e4f0914030927de19aa047155740a850a2208ba0d4c2ac908956685,0x1a29558d26ec55f608e3914e235609b41b370913010f017d01221a680072015930a01bbd08ee02f523c2089401a75a2e009a08b9039008e0033c76f90a201f660aa7830804d1014968592d9a002b860e033e1f890b7a0aa9757f096502e4225a,0x3d0219c018453910a84089c2bc660821a8c515271350360094171b30158229003b389775ef6046a017c0a830a21040309858af103b404020c5e01564f12052c03d350441da419f60b6a0116211e55700c017501047809820d0f205022b425a8,0x4daa1be16b8350e61f8a08ef1d5c015a02f42355032424cf01141e10049d0c472cc197f31fae2241089904d20e5021dc005e644e01aa096363e2011008a602e3013f005d0306014c1c564eee091208ae0df9551e0ade5e660082009c559c1af8,0xf4c02f9105f03325045311409b10d3325b901021fc00d8c4fea00281cdd0e114f23254e67ad01a8211f03074ddc04f5702700ff720d01cb0a611ab9052d6a3f51531cde57d388b909640b422d40046e0eaf02e8055a729d0b8903b182420a62,0x323013b4d031e3d23ef19f9253f0c0729d023684da95b200405049c0aa8038e0c46289d71f571f31e2a09cf4d3b1bd003318134202208e10f03047781220b6b236702fc2dbd4dd908ab938522321a970d78033d03610b1356b4855125570984,
0x8e41d0230c34eef038d1bac96ca4e3a0c6a706f1c2a19c10dd266b1670b01571c7d0d4b01460b1523710d8b1f1e09520f4b1d0a517f55c65ef70bcc25a790eb1af70bc82316530210080eaa006f2b2429b22c8225211ecc6016304f1d010ca2,0x1eb460db765669ff2e87013c23d6032b0b4160dc288c0df801116abd04f72ed410c72a660e0a28a41dbf107d2e7b0d6c85ea307c2fe3006e03690b976aab25e7036a089a0074277366198abb2fac010e00291d5b8f5f00fe0abe20731c059799,0x53101831b990a085aeb02e700775303041d237009532e1783c501851dbe74684f242d6d51060acd4de12c5e29fa24ea0b4a5ed24df654b298ef0b0c0fb72c31326a215d20cd631331398d4c1d6432589171250c1bad09b529e11a9b25e02b29,0x502d058551c12b501da352f003a05c9b2f882bb45117557c03c41a9a5301558927ef200b0a4e1bbe0fe50ed71e1119c01d3a1f0d288b24be56680b14501125bb20230a3f25ba5a3a10c65b8e032f0cff71a1049b4d05105b0c5f00fd70a53165,0x3e3584c0bc94e6858634d06599530d522b35493006009d50d0e0e8c235d10ca55c70c8f52f16bef1f1d0113920b735a25e620614cf40f1b0ca91b75732d0a424dce2cd432224f2504301bf493072a1f27d50a29558e0b4b85bd996450841047,0xc000c71254d0d6a046b21e45307048e04b198dd0577619993cd0fc15948821e911863be289c22da2d9e0145569723d527861db7270022c855d1251d10cf2de51bf80ef5033f2dac566903de4fbf1f1f10482434272572390b805f3e2bfc090d,
0x5f0c2c3b24bd50200dd15ff755e50c95097610f324512e68723155dc01cd7444544f70b722bc2cf7284a0bf191720f5d65f553f650cf8e3628a5704b56f24e041ca85c80035b5c420f3b4feb04890eab567e014b4e0503e9012050cb67ed1b24,0x96310e6461ed72db0f5e1ea05854041e2a170061057a228f011d88451c688f7127a90d340c280b856fa904900070051f04911ae54fdd58ee57435bde21705a6d097723ee5671899b097504595d2b32b365bf1a672c0d585272715d580add1a17,0x5c418f3b202c5b78278404242d9959e60fe40d6d0c14536e88210b2901e10d6927198cb330452e5781970f3a08ec0acc1ff681691faf27d0272457031aa25ab46b4323fa1d03046f283603b2223303df754824d02540032a310c1b551b77831a,0x4e97507c03d210f45101501283e957c22dab5e6b0c4504b00f3f105a2d485e590176907f31f557d44dd38ecf650c2568219355fd86a758ef03714e6398565c6808eb2f525b7c4d592a4202ea0b930c9f1f3855db58600c8b0caf1db54dab30a8,0x557b6db04d38698108fe091b0c691c3c206220d660e00f82272b2fbf4cf1237904ea2aa54e9a4f364df30da251fe035e1e0f0caa1e9f0ca101c029340e090d9f647b853f705354734dfb5f0832d70db8619a26381d890acb0e6810c004350457,0x58d058f0864d4d5487eb5cdb0ed6663d56ef0e741d836591219d26f02a56608158e91c6930810bb604f6269f1e711b7666e71b2124522b0329e20559251b2ae252ef1b9a1c5728331bab0bb902f60e891b580e731d7f2a15595982ad5c194e2b,
0x2e2058d828b68d1f5867510428ff82db0c8e093f504009020b810aef65fc051b2b2301e40f160a4d098e4fdc5eb452bb1b1c597505870b37050c2b7d01e20e120c6e4d7b5b312bd7053f0410002700810b490a96845503d461e51fec091008d5,0x426036e1c2956b3588d10c558ac09ae0d5b03ff243123c1233b03cb0adf1f4b2f256b9f525f53920e3508ad0b400d0455a06493584d51142fd101bc0f8962295ed71dc7059d4e09569f63e90cf663c310ce090e69d3230d8bed587672c17726,0x1c5f2341536d914d0a97723c245309b603ec1bf358ea0c082935274e25f90c57032e0a091ea1289b270c2a162f2f296d0f9456b60fb251e28b8c27be88d85364264a1c600ca30df7327d2f2e04280bf64f7e73e12d51621830185e670c5b1dd9,0xa3158af4fa2277b09075855005b50bd03cd27eb224d8f701aa4573003e04f111b431e822db31fbf253b23352bb625af1cec2bb50e0826ff214f1af925ac09d01f7a2b6f2376551d6f366f3383192de80fb828321ad71dc425bc19c450c120fb,0x8ebd0e992b900cdb4d0c632556ed0d2701656a9904500e9859a260290b4d03fc0f170b6f567d052b6ff14f84009d847997ab5d7957745ff822c5972d097b0a980e8a05ae61270f530e102ee6562e09ec25d472f7014f642526e25e545a9462de,0x7ae1728a55a16ab56f6b5bf82a0c0e0b1e1801780ad304e61ac24cf2308d09e30d0004b803a599be82ae2019555d4fa799255b77015c52f50da00bc723b060af043151570cfa32a00b2c050e76965222614024015aec6a755fb31fd132f15013]
private def listBook : Array Nat := #[
1,8210,113,197042,230882,237778,
161,512098,381202,2032650,129,689,
753,3572138,222402,325426,76786,49,
561,141378,417,65,365954,320850,
257,145,11176042,18518410,431874,226,
81,51538,369,1577290,401,393922,
308242,242,22054026,5017130,177,642098,
43474,4333066,1576554,2018130,98386,785,
625,8563882,30189162,31237994,34513098,5177380179,
1665,97,209,305,417970,673,
193,577,118354,4727722,813362,2954378,
6357802,513,321,353,1090,14742803,
56666762,36741866,22723818,13931978,16953322,17602186,
1087338,52596362,31756650,6072202,71346282,1623594,
166690,3282,134946,7408202,1641,1385,
0,289,449,87462827,336514,294962,
450882,124050,489,593,1097,2249,
273,2377,26247210,6075946,27033738,60720042,
4635306,63477066,4625578,39495242,2923882,30332394,
11453354,2938378,5023786,494178,2805666,2836770,
6045866,3352394,4076394,315830603787,72626249323,1985,
33,465,1601,913,17,1137,
745,2761,1545,329,777,3849,
6121,657,1649,609,529,1393,
1377,1921,11356872459,3357546,1413106,5383466,
4078922,518658,4924618,4079530,7754762,3879306,
215778,625186,34642154,95464106,905,969,
1001,36101834,36217514,21421898,2057,2121,
6595626,13276202,8965386,1193,3305,4201,
47483530,47113578,40030634,828650,10524362,3337,
6588682,5961,8159754,17876778,52729738,111334794,
43049923,114602634,8169,2409,115912298,116846410,
73330602,33216842,25359018,402386,448322,433,
737,1105,1585,1873,614562554,958677562,
548065306,7350821306,799025626,1521,2133045114,293732816811,
225,801,545,337,833,1345,
1281,1905,1025,1121,6793,617,
1577,12233,1737,2281,9737,12329,
1257,2217,1769,4009,3593,1801,
13289,4553,10537,4905,2921,3817,
10729,13577,3881,10313,1321,1865,
47916302635,240802155962,176980797082,229024412058,213815411450,173726006554,
3804466,1985514,2428642,8273194,19778,5327682,
6654322,8284010,3263298,5915434,7311042,168898,
961,1089,977,1457,881,56423178,
5937514,121929834,36482026,124434506,60593226,27326570,
10150058,62054762,78444970,5934122,102424490,57978218,
79200490,36884042,132561002,21791402,85365002,23758378,
26514378,67537514,28478954,8972074,108562730,16039594,
69509546,29419786,23120906,71226986,73723914,24046826,
94296458,137,457,585,3209,9097,
5417,3369,1673,5673,12297,9705,
7241,5705,5737,12361,6889,9993,
10025,12393,10473,3785,8201,3753,
361,1833,2953,17833,10153,4649,
10441,13673,8297,4681,8361,0xcfc633efb54b,
1663838330,19235546,497,1169,2972402138,8214637434,
531213146,1825,1777,2443839098,60888826,337722938,
2241957978,2250931482,1520470362,4432023738,4659843050,2611247450,
3928382746,3436682090,220839834,3541535562,3098297178,3677039130,
379662778,1688943066,1370102234,296352634,3165330298,849,
1729,799227962,3567334234,782521306,3005245210,5966677882,
2780557930,2116316858,369826,102738,466167459,4878066,
4234,3880970,6044746,2964170,1971690,2353506,
6373770,6645738,7760042,5919914,4352138,6646058,
3239154,7157898,2185034,8745,2537,3145,
14281,11913,3273,11977,809,9353,
3529,16361,2313,7593,16649,1065,
7657,9385,13001,13065,17801,7977,
7817,13385,13737,4841,10409,3017,
1969,2033,1697,241,1937,457421082,
385949434,214286234,185638578,462012154,247685722,373387418,
249355570,292411442,236599650,654841,88633,99513,
91481,358841,228665,270809,328697,323769,
260153,381273,236537,34777706,75150922,121297802,
96774954,60990410,80280074,102300202,17472490,81431562,
315146,76057962,104891114,36229290,48152074,65470282,
45651722,22580586,5296874,49861418,23127882,24174730,
15868819,45129130,15001610,11581642,109499530,69128458,
20489930,110941546,41716266,1106250,131525322,54056650,
33091018,12231722,114993418,44212298,55767274,116437898,
78070765402,290982647834,277015608314,67789161419,73753464971,176377416538,
277921578042,193708299962,184597683994,84496668538,282518190746,289296538074,
223932077562,226323189530,291712470426,167082408378,226851735226,295503724890,
316793992090,170706289594,313245606266,705,1185,1009,
1041,1906]
private def tapeBook : Array Nat := #[
0x10a594575dfa2d2f5b7fd4d0f3155db38203d57a355e42d3f9752c95c3cbb51355041d53c5ab5d51708ea80463aa41441f50b000,0x6055d4c47595ced724f58671d5cb3529d6c40db52adcc234f5240c8471114d5af572a351a55f995413930154d7ce8696ad7545c23aa03aa41441f50b000,0x1cf1b5d82d61c8f1b6558ed4e9ed55763a561ff75693d4ec3298e5542d257ad53e3255ac2d41ab4e6958e10355d640736245d6487758cad6116a8351708ea80ea0b000,0x25b735ab0d47c1e958f7d4bc028a7a70dabd633cbe7151810463d7804315404d4f39b56db55a975008778f0b60d4d29586eda55777f53f9d6116a8355ab5d51708ea80ea0b000,0xb7503c5d62d2f5b7fd55f675176d5d86d6b5cc2802d42f3b0abbd555db30f51e84d5564f2b00d54d2b4e35d42ba309dad4523180e3f555843e735a8b82dc0345d7088a6351194ea3145d4a3e4ca175001ed5,0x21c970575d784b8501bbd47de31ca7d5787bb8152439f41c5433d70400d46957e65504e5c0f5f5566bcb2c35246cc283b5210cc7b7f56cde7956643d93135a8b82dc0345d5c957b7d511b528f93285d6de540535001ed5,
0x193ebe8d58721e622ed461356d1ce590d5711d7a1545335a41a1fd7a05874352178c0feb59361c2f54226f5c0062de426415577835abbd44f50d56a2e094ea3145d4a4040f56de540535001ed5,0x1460f33553bba45795751e958f7d61ff7439555d9ccc449c0d405a350088e570a10d442736d55a8b8211b528f93285d6de540535001ed5,0x26d0a46d4708301bad43d54ebb5060c40fe9d5764f40d4823b04e4d4115565359114e47d7a66e3565a535af8d4d48f17d71cb524c6c2c9b5041e9552008c615446548ed379356d95951d56de71f10b6cdc00,0x14154f1d62dbf5b91d49c559547d43de353490321d4055787b50e39db755374b3455260155d582e656445391f50bd5fa85561f30b0ad64644164542c9f580dad57375b951ebad4d05628f55d7ad616416f5c21d55d8b50b9d432c3b9155ff2d3f2b533d3,0x6ed3b6530ff8cd124c9f4eee4eed4c78f334d78ceec4e98c37fb30575cc31bf35309cd730f3506ccd59e3355100fcd4271734e89cfac4c7e4d40bad35b2fcc284f3ba935713ba5327935025cc341f31a55cd59af3ead30519cc943f3ba130753ea936e9309e1cd46c730c15cd685f3b9d3661ecf124413d215b4c9d4db94fa94d620f36e134e43cc0f9f31ce7ce5a632acc3d47302facd0f4c140f1a4843f6458220a07c4c00,0x181633bc93219bd4d0e4cc610f2cd646f34e1acccb4c034d5c47355d6ce494d574fd0db8596ccd554d5e4ef14fa44ca04d8c173c58cc4e484e474e424c3e4ea4e693bc13eb935ee8ccd34d4b8b3007eccb37333eaef4d685f3b9d34413d21bc4d5b4c9d4db84d484f3099ecd391f30bd5cee34e5a43d35753053140f1a4841914b3fdbad4e1203116310221b000,
0x4f17ccc0f336fd3979441fd355a3cd409f36555ccb6970708506ec615be33002ccd4bdb34d79ccae6335c7ecef54ef44fb14ef34fb04d42a98fc56cbcfaf4d67c7305a0cc270f3018acc3d03302e9ce4b4d4af3364fbcd412b3661ecf124413d21789d54325336e53ea535ca1cc2683392936e134d56ce5a632acc3d47302facd0f4c140f1a4843f6458220a07c4c00,0x8725d7f77514158552f3a064f54a7a75815be118d5018901a55f99540555deb5f3a1a6cde7959395c84d4a24a563524af7405875935285588046521463d800,0x2a887a515358b589d1c7f54816f9553e74b0d6bd757792cbc4f504a5042e4b524af740587593528551194851800,0x3b87a563df51a20c01fb5028d5595675841fe52540e1ac1c48018b7323dc3727570570157ced1569f7d40f35892ffb357b2565b359395c84d4a24a563558d57c5d492bdd0161d64d4a15620521463d800,0x16d2fbf153595795760fd5084a5242547e14304118f5bed4e5f3a1a6cde7956f50d77d4309b5915f43b84a457b7562d75ed958588af252a16,0xeed581bd5358f1c4dd6557d1698d7553e5519c9f335ee93e5261dc34275badee558bb7d660f52f0befd54309b5915f43b84a457b7562d75ed958588af252a16,
0xaa092fe5402170080d559eb7a5557edc35637bb58e1d4327704b2d5d8ab5afad54d4304594196154e98e5757d09592d5ad7b65616f252a16,0x1507730920cd64ab3980d24cfe715332d300d3209355d6ce494fd0db8034fccca6335561cd925f353093f33921391d30f93a93f80f27cd3ed732181cf004d1a4fbe4d6e8336e8d14c7262aef4c388b30599ceff4d41fb34653569cccd84d6a6b31a79cdc44fbd4fbc4c23e732953053140f1a4841914b3fd80c458221b000,0x468cd452b30c70cd4bdf34d69cc9f333f013a636555ccb6970701b91b4c26cf34ef5cc25673631acc3d0739693c09396534d44cd568b35026cc00ab350aa6178fcc0535c7dcd5b9b359f1ccbfd330c48cee84d358f30189cd87d3307535690cefb4d93ef35370cd7d6b30c93cd4c233b5d346531883d4b302fbcdc64d41273efd30b4ccc69e7371135ca0cc23e73584ecc14c503cfd9160a3407c54b4,0x1674e5e4dbc73537313181a833532da5c59931c1cb4e141b91b4497044c434d962b305abcc524e5d4ea6178fc9713f09398959df329d396d335930c1682f3141ca4c2a539a672533653fe8c859f8cdc84fc14d354736c371d085514532993c0d3053140f1a4fdbad4e1203116310221b0b4,0x52bac9f55f82e44fc456e554f9352b12f065490aa0c03f0ff7d4146b0153d4da58537535a2889a24248185029e4d5620e99b8d50f87e12000,0x1d256e6f5e1b085580f58869d5b2757e8bc04bf08a8752cdcc26b359395c84d62458d57c5d49206140a79355883a66e3550f707543e12000,
0x48159d9d7c655f3f59598d724f506968436ab56180e47d4d43d5d449d8350dc9fc555d348355c1579cf5008c956b0b59361d61e754fa2458d57c5d492062200f87e12000,0x55637757655f2d621a756c9d5fa32dffc855cdb3625ad6d39a55d75457f5201667b32fbd7b85d6544c18b83c75569562e35363b75671b50f87e12000,0x3095d855552f4e6bd5f80280e47d4d43d6a890d5711d6284fbb85d6544c18b83c75569562e35363b75671b50f87e12000,0x26156757523b9c285f502968436ab50391f5350f58fdf315e2f2d500884c70b61d4740993ef2953fad621eff2555a908fdd41c8a8db545c755b93d627f2a570f87e981c2934712000,0x52bac9f55af65b56f6f3df3958ba1e2417e134e89d4305f98d50a43c1c5406eb0168d70040f5f5566bcb2c3561f4ca7552698995d57695915060828b14f7b145542f4,0x2aa995f495eed77554d67c1b558c5361d0d6326cd77153792c3757c3942d5048c94bfd35841fc0fef58c26265755da564541831c8cdc554f7b1455438ae22f4,
0x5984d6d55df416a75583fd4c3f5c3d285dd78c090fd22540a35572d58869e6755de48e0b59995b112774b0f9c55d8abb6956d10f27d690685b500950338f558c12698995d5769591531c8cdc5550e22f4,0x8e5ae4b57104bc4f56cd77153792c375778159b5d562499db55bd4d5dd4120195454862ef55b9536150e2800,0x1a7df1fc8d55f635140d6f602a21a799d57792382d66656c449e6b47137500bd457c57534a6a5c855522a0625c171951457115ef55b956654e69554f7b1455438ae22f4,0x1cc4bd9355191c117354d78d1140a7792382d66656c449dcdb35a1dd5f1894d209887db0454d64f7f2d09d422b37850073dc1c8a89c1b0d14d7114963355438ae22f4,0x3bbd64291b51c20c06eb5be118d501890c4d65d7d5c15c0540555deb52209c110f58685278dc495130040e2f85c5621bd5942ff555521463d800,0x23c6d955234d655d93a7b5f1950ded627471fd5205be558980d405ab504ad39a55be177755f4d9b159410b92d4dabe804be1715886f5521463d800,
0x3f31454bc841fe52540e1ac1c48018b7e39f3b4540234bd96da55df7d857b2565b3566f5d5130040e1942ff555521463d800,0x5c59c3e4f51e4fd595716406ef56305dcc542129490c6f6955e48e4958b7f4ffed6fb53954b8b7955c555f66d61a00905150130815566e570cf58894a00b65,0x14d49555c9505955f45a635d5898e046054a3277995ee93e55a73f17544566f55244ab540241454a0059b588af252a16,0xd655e5564bf506cd5d83f5559eb7a50e66c26b75557edc35577dfc39501d0355f6d6255350c114d229d20d560c5d5143594196150090515010a0059b5c205555c559fed598779a559b95c33d622bc94a00b65,0x1674d5a218990796154e41cc2f3f3c713980fe562674d56c6d34e86ce454d574fd0c814d4579f4d754c14cf3d331a4d79b732718ccd07e257e07e157194d5e4c9363304aec8d0297f32018ab95f7d59c509e2d71cc6139c13bbd3d2952df3c49397bf65569cccd84c544fbd56e54dc3531a0e4d39d7de4c108f35c55cd5f71f755031162f800,0x25e0a9acd4afb352f7cd5cd735603ce669d536154cfc04df8f95323d3cd412f35cc3cd41b3302a1403810df3631acc3d07396937a13059fcc3c7735223ce6f4d92473f9134d67cc944ef1cc15e335e57cd7acb300b014d52e739d1314d35c9335a32e7939cd332928c4b488d95a7333613f291a159915c96b1d4fe34c3934e7551f7cc0c458c40a07c4c00,
0x313b30085cd74bf32bcecd48df3181e54da8f953506ccc708506e0c95b6f33303cc2fe70a0ed581f732d12ce6b4fcb4c341f35eb2ccfc2595cc6dfb309a7cf1e4c3bdb36c53540bcf164c500bffcdba4f9e4cca21a5cc073b34e98cc309b31b1bce774f1efe8c859c6c2faf56395cdb0f0b4c2d3b35372ccb56b32c2764c324b3f8d30e4d39d7de4c275349d549935cd3f7130311608800,0x9855b559e557ced4aa4f79958a07c8f4f52055eb3d4604370754a8127f806258a8c7108fd5fc18b9036016538b35f9d59e1d7e647c759c00,0x4816515d77e99556f6d41a038af448dd5d0b57756ac008d2898a8c7108fd5fc18b90363116df5416538b35f9d59e1d7e647c759c00,0x6421d638b569f7d4c3356bd5ca8d40a038af448dd5c55587bb55e126c7d4bdb71099d5d93b632fd78bcb552c581bd5f2f509a26624dd75d356b29d44e35219c7d58a816538b35f9d59e1d7e647c759c00,0x27c4373754d66c1b55955f622ad47887865005005fd5785683f54f83cf96d39a54c956b0b5260177d56edb365665d73d462099fd5154dcb0d15360b0571a7557aae7b540867a54238b3,0x5e558dcd7165225559e77a5557df914442b96558d5ef9c554d3f045349502f8f5557eac1d546a4342f51801ced462099fd514d825dddeb555eab9ed50caee7d540867a54238b3,
0x3ea412db50a6ac12556e8f7455c215603d4174147b55679de9555f7e450b2bd8954d3f04509a7c0fcb55c0fef4543783165fa54e59d46a4342f55c34d1155620f7e5f60071d7e85b162a8c11d684f52c15c69d55eab9ed50caee7d540867a54238b3,0x12e9598e7c540e15561eed7ec577d75e2f2d57c625751bc153855f4bd5207e16008a8c0fad55c4d4265441752f800,0x1f14c15d355a96c407355f1572ed5ed7ed546dfb01ded730a00b57b16e52a955db395f2e5e549b42fa755453c3cfb55efac06235619dd2a562458d5ed524872895821b5e95d5b929f9345d504a,0x2f9af095598fff0159277eec54ac1f78c729f52b12f065575418555083c8555f45c05e75616ac6c55624cb1358671fd257bb48bcb5584fd579b5e5138fffb95c150bcdd43c40f9f530502fd7a6565cb5d5b929f9345d504a,0x98c2d6d55df53d1757b92c1fd723647563c43d6f53bba368155b243e9755ff4f225523473bf578d2532d578830795845c86d472894c140bf54ad5173d58727a0159fdc85d5b929f9345d504a,0x15247a09520d7c82ef5431c655407c168b53097d46954ae63090ad69022db56642fc557f08a8759361c2f5444565bb55eb1c62562458d5ed51ca2530502fd52b545cf561c9e80567f721756e4943b3e65d504a,
0x3f14c9f4eed4d525332491f02545041357144d98ff3ab984bb5397d4b9133c193061379005cdd662b3bb93c8535f45cc6c4e834e594d56c3356f0cc243332bf2cd124ee94d2d4d838755cad4104f30ce9cd42eb3980fe71530753607fcdbb4d08c914e3fd56b6f3fc130576ce574d644c769a32222320fbd36f95dcb34b134fa4ce765391351b53e83b7d38410556b8c4f545c3300c5b74cc281b000,0x136c74b959390f15d56e7f0c48d4840615d174b154fa4f22553913a654592299d65042f4b550ebc35558743105632ccbf4355309e845498566cc295d75667f50da6c894cb751725403540134fffc97,0xfae81358130bd3631bd4ff64f264d3bd7327cccc3aef32b35cd358b0080d6141ba474f004d1a4e494cb65e55cc0e9f3fd5363c5cd95fb33753ec90b91d7f44d185035024cd7fd3304bf820938e2ea4cc8f70dc9d4040f38c9b34278754e86ce454d4295d359131da689390f15d72222320063ef4d620b34fa4cd40a793554592299d796e83701ef4f24051a49b03c0400c9a8281b000,0x28134393318cc4c0e8b3bc93ca53489338d3710409d19098aa61c17d4c3203f0cc8d0f3ca13c9d3c39362dfcd5aa1d321938fb39c90a178fca1930e3ace6b4d58db3971664d5f6339c18e5e56cdc21da68c8888c80683736f95dcb3f5539ba764d806f31b53e83701ef4f24051a49b147db3c503c3300c9a8281b000,0x29d2958d6f7405eb5f5d165132024b559ad5cdb359d9d6548f5c75d574b3fe1598907d58a2bd6337561d0c41498b95fdd5f3d5a50d4cb751725403540134fffc97,0x469cc7137358e1c2fff51d13cc31c33ee935221eeb549247c0956eb144c409d2a61c17d4c32965355b0cd6e07355d8cd45033f8530a1acc078f36426cd36b337c13178fc0abfcd4b8f3971664e603f9c54c1d4efe4d909f30ac0cd4b933bed3639795b39a53017acd4ea7353aaccda0913ca908acce45d987f30f88cd7d13321d3ed93b5d3661ece70ca54ff84d44e398955aedcdda4281f50bebcc1469147db3c503c3300c9a8281b000,
0x57816af7a59b10c5975165729245e60d556a3b55d4fff9551b48165e7aa55878b1055308df1549a9a95a4fd442404575c95645004d51d34137,0x9855d82d7d84b94c25f526501d08b6d4cbef0cdcd5e05688755c1edb754130457126297482b935269c742968848941ec95645004d51d34137,0x251d8816043080a0d23ea311ed6d4028f07c1d0261118a5808e54ab563a4a289499935072104145c04000,0x7287c3de35744ed77575ff5509dd7fc550f357acfd915b59229e236b550bad3ca7526dfce94779b09f4d5ec8bfed555fbf2d579a794ed9f9757258dbdf357c999155808c973,0x762ddc77f57959db02756147cb96357e9fdf04757199c7b66f9d64f678910d60bdf82a8d6633b8c55d625e35ee3d5f4546c75763ddcedf555fbf2d5418e696a6727aad5c9636f7cd5bedb37c99915581edb3ff9577efc008c977,0x758de5855e18b5e6ed7fd5427757e9fdf0475cb95526d5c67200c695be2366fad64f678910d57f7354c5d49b7f3a515d5962d5f4546c757675dd16756ad9d51835ffd6468d543334f3bd5ecd36f7dd5bedb37c99915581edb3ff9577efc8c975,
0x14aeb27d5c21345592e3df5562e3153cc40f55929c2fd352bf2ee654de81dfc71c756b9250fd454358c7272772d4184ad0db6d7966216204000,0x31c9c9dcb58737d5f475aaa40590187054e9ed55940d3b5e5988a3d592ad68e55c9b53b0985881039d5efbd464f4800,0x1604d608330bd36309243348930c48cfd24ddd4d358f31ba622bd92592535f5337931d91cc9a930cb1d4ca5f309adcc2e47360b4cf0e4cb81734d0ddf6551b4ea4fe0325b3203dcd5c424035fdd0153d7be4d6e93370d3998a87b3f7d39c539a135ed3590acddb4c6b4c781e006cd5972736f8ba7b3c7d39593a1530999cd434335ca0cfa0dc0cbd35709cd571732a49d549982559ded7354cc030317731b000,0x1f94a055794acd753303df855976b261dd4027dda195fc2ba1d4bac71062d7aa5685418e598858800,0x8e5ae4b573042bbb55a544159a95a59d5520fd0075d42e6f85d58db5c412f13d5552f5192d4c49b0becd68e55c9b53b098589305c559ded41039d5efbd464f4800,0x15ebd98603afcf210cd5d56f6515412b460e1d5d44c91b520006550385a54415548a80b8dc5893004000,
0x15c033ee53ecd7ed56dd33453359310274228700d59cff244950c0534cef44e785be8ce5c4c11f73178fc5478cff94fb14045f5c7930339ce6034933f9c54d711b30753d99816f39d9792339613ea936e9377109e1d53a1b391535602b8f36e53661dccbf8b34417c55d20e84dc84ca144255a64d5321d37e93632acb755344e70cb063e7ccc49b3cbd35709cd57173841914b32a49d54998253300c1b000,0x9855d82d40ebf1fc7b35407422db54293330d5e056bd75c412f13d4125502026962041c17c37507800,0x204a31526ad40a3a50d75d6794744f5ff5fc902974ca4371e54e04965758c963870bffd42026930705f0dd40bef02faca95c00,0x38e33296acc021730bfdcd094f269d135c935a60cda8710409d18c53322870fc912510d39213266dcd364dfe4d464b314d35218cc9223301e3cc5e3f28b4c2aff352e3cf1e482540ce731402a3a9309e1cd58720584dac59b314c6c6f151553a9cd284c22b3326b6cdb0d83cf0855f1d36489cca8c332d5acd925ed5cf2f4d5c27355c5cdaaff0cc4000c5b75cc317731b000,0x6640e80566952b557c55f4357b5cc9566f5d55e12691d548570dcfd5af577cb54e60c2793570570157b14e01d6f82209c110f560cbfe0549657257bd534f31aafc7b5e005694f54e19f217316d1b552badca57f16e4553ffb3450454fccd5a8,0x3ba077f5c953697955be118d558bdc2fd353103d77551a63854dec214fb5d5ae4943f54dda0514a6952b54043235c9dcb53816880556d504000,
0x9a54ad524fdc3aeb5ec590cd5d93a7b5b890a9cd54b030951d404c3159c9d4c8d70d25d7154b654484062f53810c2cd40555deb52620142783522047fd53777075189719161872015005d55,0x1684ea56fe561ca530d640e8757353e71861b9d84e98d49bb3561dcd4a3bcc1572012bb1be170901d508abb68c73184c0c0f361f4df94a05e504d788739a5a4552e0da8092c3878e4667a0b4fcd4dcf35a9acc8d75f05338328a413cd135753709805528dccd50410003000,0x1758760d5fcc515595fc325b56646c994f5009d749a9355e55ee5d4bb9fc5d561f3d74b35010e05a20155b5400,0x267ac99df555b4e195c85f588fd5beaf6cb7d4951f19c8d57dc720a9d434ffa0585c0de45b5ffd80952682c6c0f57224dad9352e51a14d628b78739d65b577bf0d61acb3144d60907cd55931225981bdee87587f8cca2b572fadc07b50a3fe,0x1e41371c5d57ee799d50cf7c2556266b25d8d593ff4c1589d2de69b59551a56f88d9beb581aada56355632c4854042e51a14d64c1b2992d64493763dd5be5f6f7dd60907cd5593122572fadc07b50a3fe,0x2d96d0f361932f64cc156334493b8930951cd524332bb3cd41bf363074099a8f81f8550a43cd731b3d98297f34693f6935096a0f39ccde5c46cdaf443cb59d9ae4943f54dda05149854dbd4c760e142033c894e2a004c753c7d361134b13300846654cce05a3344e36105361544d0c8dd4cc032b00a000,
0x8e5ac9ec75cc10aeed50c7194382a0043214d5fd4c04790bead4ae40fdf59084456603555d8e950f557b5d4985b90bc6d41018d4de6d464600b74d400,0x15e229580c3ab4d185038506e34933f8d69552259d50e61f0cc2b9735309cf4cc693c05355d9cf1850e3cd75a339d535e24cc124fcce514430f306908a4932b0fa3b130cf7cd441fd31da680e14203319510952a0c02117d7f3034ccf28cd13465328eccc894d855441f33300cac000,0x13e0b39fa674dde425542a73352c0dfb55453b3cd939993530d64c867104052f7cd970f37613bb137e0700c8dd4d390730104ce714278b55983e9454373b34d67ce934d912f358b0cef94c0238d37d130a2ecd5abc939cd332a524d791b39410b92d4769a0385080cd4e698049eb1d4f1f4d844cc0211995335a3344e7c105225275361950eacd134323750400cac000,0x987afab54bc5e16683d42e098dc6bd10f2d600481f85350d0380963b01039d02e2d400,0x24b4d5a21b1c4e706678ce744c8a562141b9920b3cdd35d530ae5cf4cc6930d26cd58773f8932a93cd2e4e6d4c06f73722a4fe1724d35e33181e54c72628126330d74cd34373422ae047ccf68f913c73184f4a54b7cc324b3590acca64e70ca54d0d4dae96b6a61d3657cce88c31e330127a611381133ad3ca3344e7c33100030b4,0xe37cd5e4dbf4e5e0c70ce660dcbcd3e0b39f95699931000a0f41ce5a4de84d56c339c5355d8cc1b4c949e10a00a8c47b5b50d3bcc30980fe359029613c5d39cd33294bcb33952ad5d296d0b354b7cc324b35c130f88cc874d6d0338ea640b8dcca9ae35288d470b30127a57a8ce044ce0ca03e1b39f0100a000,
0x229582b53c6535292ccbd9335a22cc2713394532718ce141ba954d5883351b3cc500a9a80ae5cd698b3d331a4c2f3f3561dcfe24e584f6603cacdc85abf94d38673a9043cb34f18cd085793ab811f336fd397b68f913c7278ed934413661dcdc2599642f315130eca959e86d4d806f361138113d2141f7328533ad33126cf289f192fe8b44d8223333100031cc5881cf98c00,0x13e0b39f956df96d2f3999357ebcd831730baace040f54e51c1ce1c806439e84cdd4f014d74b739c509e2d4255330e66cd75a339c0534c292f36427cf384d0a00952e735ba1cd5f6330ac0cc10df3bd13ee534f29ccca52f2cd390330bcecdc2599642f35714eab30eca959b95ea334e5efd9583d333126cf280f86ce7cc45ea5910202192d1089710cccccce630a000,0xec530469cc286b31d13cd51e73097ccc12bf3f590a5fd66f4da89f9565535cc4002969cb39c535c46cd5cd735d54cd575b342802f81f85575d26a4d42feb31413ffb30a8378734d7acd36b33c5d34f29ce734cca108fcde14c9777316136b02b9335308cc0457363e8cd6bb73edd0bebd414bb3071d942157f84ef7405eb56e136e532c18f9f30127a57a8cd844e044ce05a27c0400c0a000,0xb1c70b5dd7a2308aa447255896674d600545ef58671d4e0751e4fc117b53103c2f6f50bda61591a3af53a0f75a5954ad5a9bd79e621de53c04a,0x1df54fff57b90eb8d4d269354055644f55b1321561bdca1535359fc5fb54075f656b2e9988ab5d61d7c655b9758bb7d975b5e90ab69a563af53a02712b56a6f53cb9e3c04a,0x3095d85598fff015bb103a6d4ac6d16149d52a6250d02d52c7fbd440fc754fcdc2e1f5c815d62d7a4f53a0270f29f93453c04a,
0x187132bc5d7ca5727355a5210d62c0f0d154dafd2e563c43ca757f140077ed5ad1e049ec75ac91e42fab5c45b7d53a90579d482a7204fd53755ec3526028427cb52281d51491951658609d71916217d656293,0x120594575069860396c4c8557849b1f54a812bb261eb658ad480018965a5210d62c0f0d157f0840b8dce809c04000,0xc37b34253c99724dc41027458f8ceae0c95317309a3cd436733304cc31f7365d6cc3303356f3cd774d5aa1d321b2c9c137a96253f0045f35f16cc0c0f3501ccdf4440ef53f8243f35a72cc1d4d08f95323d3ccaf173598769a0544d284a1720558fcc10fb30d1acd344e70c725730b4fcd4dcf3295358d4cedf7a955eaf38193a5d32ed3a5933300c16535940cf58c00,0x1eafe556e932488d5d343ad354251a55ab0d556a3b54d7ad85554b9394515d6466d588ab5d61d4423fc7554355d95e409aad88a0a5450e855ec07b584d53,0x15cdf2e51f27c14db52c95c30c754d67c077755be7d6e5f5b75fa9582d5e70d5894340b5e203554c8118257d6428435620bc40ef5c815d62d58c9b5615e409aad8b4275d15228295143a157b01e4d53,0xc0f331b7ecfb94fb34caa4f34b935001cda810274047ccd63e33ab8700c8434d99d333304cd35e331deccc117b3bd53bd134d0dcc9bd339c13178fc5af5cc0bf732250cc87b7309d8cdf44e954d64b73141ca4c2a423244ff04f6cf89316136b3125724cd104f489dd32853666ace9b4db0f2e0438cf034d893b321a5cd5bab3ce9357abce06484555c2336128ce7b4cbb4e964ccc030594c955b31b000,
0x23b775ac6d499eb2677d556cf0755ff15163d5617f1a5671ed9bef5237dc7723570e4dc25357447dc3bf57d161956bb1f2d55f35647f550ccfe85498671c9bd7e64895ccc37054d5d0,0x210dc15635a7178553a50d76d6794b657a832cdc34e75901cd6b1750454fe6d583075385d4dcf1956f7d68f4965b55f157b4d4981250bd8d7e75663757b14de5d4640010b73d400,0x1205683f56180e2c95c30c758203c6c4b5b75577fd42644061507035007bd60615d6466d5695f1b50809a65010d681ec0000,0x1ee43ae359670d738350f5572dd40a0180a501c9f8e2a0dc3e4754c8e1583435ae1695f1b50809a65010d681ec0000,0x20b412541a810d002834512ec886f51f27d5e54028f0e14109f51d02625a02eaa00351669f3328d41c19a4804000,0x101cceda4dca8506e5620cc5072930a9a81de2cd5bcf359bacc11333ce5364c9cd0272d346d3bb23d4d895f3489399538d515d6466d69e4d6d4cb7cf3861409b35abbce9d4cb8d39669f555ad730cf531ad31e1440b309d1cc4e3653fe8b442255c74c0c700dd51b000,
0x1dfce834d5143346332503710409d06073872628325531cc276730cd7cd44bb36353561ccc163b333a9f4d789335c1ecd75433428524c5e3f03f0b363132153f0936c138ef33e97ed738635adfcd390330bcecf124e914d7b4d6aef3a75383532e15ddb3d38cca33cc33d4e7e4c6b4c785102cc274731c5361e2ccd94ffa2d10895105ccd8223371d33300c7318b4c281b000,0x210dc82ef5aa83d55bdf5795cf958b8ec877fc82a754dd246cd41393016ed649df619ed7d62491c2fa359b96510d5260620f43327550eae0e5456f790c5dd43a,0x3bb5dd55f8c8d0f90d7945b1643f58bdd58b775403d4ca4241b5a39c795b460e1d523480f753692343d4cc0f7e159b96510d5263a82c061c260154a3733545605913d510800,0x1911ffd15b6d5f82d6ba6d10f27d41a5357b5c0934c555855fc2ba1d551570f40d57bf3018ad5867f02e9d5826b011ed5260b0184fdec2ef3515947db3451083a,0x3c655f3f582d2b2cd695406235e1b2343e435e516c4f16c2d83515d09a3d4cc0f7e152711debd628551520821e8f4355009247ed456f790c5dd43a,0x5a5fe7c543d55bdf5ae9fa5929c2fd356305fae54aec09341f27c27e752653f285644548204d5b65009247ed45605913d51083a,
0x6bd96d5bdaba7e8345e15a0bd5d93b2febd7024d28c53ee751d2bc26d239dd4e543e8b5eb1d9583cf53327e89545610800,0xbb94b9508086557435e61c74214dc44d0c8dd4480109c1a9a5955156e295e81c54644f1d0556390c50046da857,0x6630cd704335688664eacd441fd306d3c7139c1583420498d3cdd35d53d331a4d549730c9ecd3ca73561dcfe24d532f326a4cca87b3641c8a9aa4fe3014fab4d3c5b315d09a3d5564734e2fcc2ef730c072628125b30d74cd343730354cd342f30b8ccf1cc6135535cd918f35491cd4dc7354b7cc769a07b4f48df14ca54e5ada9874e6e9d930c78cc323735773cc3eff00455c3cd821b34e2dcc2eef3031376b326ebcf414c00,0xe3acfea4e5e9453a51394932bcece754d8553364137313181e54ddc4e924c824fa14eae1c14e4f30c94c5a6ecf384d866f32b539ad35d50cd3bc3314932285e3f1294d5ec336dd3345342138fb35adbccb27f056734d7bef33298f4d884f4ad0931d94ea333653c7bfa1ed08957082fb73ea534e9399041733d23969874e764c323735773cf2f4daaff03a0655821b9ed52ed39b00c4ddacc281b000,0x10a5676b590a5140155ca4b94b34214ae781266dd4e9435d756149f194f80fcb5f0994558fac2ef7556c6c12553bc31595e93aa4a12a5122b6270c49ba5955156fa97ae820ba,0x90d20955744c2eab52b0065b9785676357e10ceed532c91ee558a07d63335c4963d5e91284a9448012b65156fa96beeb81e820ba,
0x5fd7c922350d1894cc135e1aa343627524d9ef45570e3a8959217e155a13a9500a421d3944e5efd954e933c555701c0fa7b4285400,0x1507f0faed6114248b55c1ec595ca4b94ae8fe6ca8e753e03f2d7c26515c177649cd6561b5c98d544bf6e509fee697b0f60f27c9547346144eafbae820ba,0x5c78f3956143856064d7ac05c75106dc6954e4f2650196ea790de1d411338652d7fc2fa75d1138521a5c825f527bd83c9f255f9d0cf9d6beeb81e820ba,0x9a5b04958c0ec73ff5859fcc0c757174dc2035c9d51e1d48f27371ffc695a32fbed5702ad9e735557fc8e035763ddd167555faf2d56242337b83d96b3551c4ccb7756bb6c31e7582eacb5f357240dc44f56669cc8db57c78dc07f57330dc15357891c008c937,0x4a23e2f2020690117d75c15d577ad61e8fd01535066842922d57c7f7545c010146bcfd51250bd8d4994f0da6d5d756b6b539d5efad46c52a4565c00,0xe3ace874d5a218248f3a994d957f9ca55c7139c1465734d65cd5859f4cf1b4c82a72095e8536c137573cdd35d53d331a4d8227358f1cc327b30d89ce6b4ca04ccc4dc8a92a565151a4c34fb362949bb30d74cd34373c73184d63e3363d3d2b424d5b45855ac0ae3cdb94e5ada9412361d557533b9305038700513703000,
0x16f9f6fd53819d5592a004325b56301d74b3500a8f4965b55b96ce957044a2a755b54d401000,0xb0eb26d55c77cf456c2d72c05b989555b35341622dd5f8433bb5c8d2eddd7068e109d8d644ab29d560c1e6c545c01194707bd53e000,0x91b1d6d2f51f24a342a2436af5852de525406c9da8502971810d1dd4f06bbb54c802a8d2637d7d94bc075fa5f6151985c0119436df555707bd53e000,0xc965e564a0d3ec5962b500ac4c1244ab29d51d24c0719601000,0x58931ecd550670590d5de4b013548d56a7d63b557cf5b016e2797c9a8f5d1d5b1504b062ab464982b52098e975570a71015fd4c667857dc7dd55c1ef541e3e000,0x6b05c82835818bca890dabd614b79495c9da8502975ad9c340b5636dd758b5aa1e6d5009795859f5a8d2637d4525983e94548263a5d55c29c4057f53199e1513bdc7dd55c1ef541e3e000,
0x1205683f520d7c2bb355f7dd4c435cc5a57d57d5ec5511c95366f85c8bcb59586e5e54b5544bf591b08278160f14e48d45826b5c999753cb9e621de53c04a,0x2e149e563c43ca7561bdca1535359fc5fb54075f654bfd30520d4aeacba65adfc44135c2210595f355c11615278160f14e48d4583cb9e621de53c04a,0x4315c78d7a26d16149d74b4444f5801517bd74a4a9e754b30a9389e058583c000,0x5bb8c4754163b01bfd4da563eb54da3c43ca757f140077ed5ad0c8d70d25d4a8370f92d6b2c45b7d5c23e46845416385fdd52797c369b51491951658609d71916217d65006295,0x3a04d604d5c0330bd36300f0f32b53272acf004d1a4c3e4d4357309a4cc320731113cd7ee33fb535b96cec5518504a55d313a93f8517bcca3db35292ce8b4d6161355e952555867be54f14dc222320558fce764d92053434c825f31d131c2f5513d61151cd0a5621ccc0c16535940cf4359400,0x7e52815a8d0d89d7b1ed550b57755d343ad35009f76865570e3a8951e96095d54e933c557f18805800,
0x5454c3ebb5a391f0bd5867b2c28d6114255f54251a5591b1ef256ac7e10cb3d5363e0ac0d54b9394550bfc104b526d09fed587e330ded7482b8f5058a0162c6ec850e855ec07b58004d55,0xec7b554dafc05c75b75fa9582d5e70d5568f029542959bad69e4385b5271044cd4b5ff0be9d4313bcd95c23482b8f56e57c55058a0ec850e855ec07b58004d55,0x5fb8d0e5719529646cb6faad621b370b8d72e549375890eda7035585fc6959c7b66fbd5c18367d2d62bcb78f2d64f5f570cd5f458656341f7cc5d604076743d5f35647f5059eee77c954c57055d428001c15,0x2c29c3ae3562ddf4d54389033170f759e52d95b8185ea23e5669758ed55ebd78490a8f4965b58fa7d6a875a395726d4160f9c177648bd746567af57b14de5d4640010b73d400,0x5813631094e5b4ca74c304e08cc2e5b34e1bce355646b30ba9cc9bf73570bcd90a994eaf3863585fe14551032dfcd64c3301e5cf374d754d406455cde84c342b35ac5cc047f363fbcd5d873aa535537cc2f1b309e6cf2c0100ce704ea4fe2634d5c4d7f4d489b3845304a0cc72628040730c13ccf14cb8d3b1ae8390137009777382530561ccbc4c166abfc0327d4cb4,0x3b164535cc5a57d6dd55dff54406150775d5996d74746bbf581a03427cf5a3d54c9d5f94a057b41c95725d5700583e319648ad707410fb57405d67f75d681ec0000,
0x1d27b5d81d6494f5b81d6fe0180a501c9ccb7ff2155ad9f4c56a879b5532ae0965c0160fb07410fb57405d67f75d681ec0000,0x1283360b3cddc4c8a26fdcfcc0a30cc500a9a85566c778f55451ce8c47b5b5541ace2d2f0b25d50204aec4e31ea856654e354168330b54ce189a34fb8ccc60101cd8f0b30f3cccc6b730563cd7cff35522cd6615132e34e661fcd77832a9dd4051f3e751b01d4781394e97356b65105ecd806b30407cd7c2b3031c037541e1b000,0x5532cc9eeb39fa674d565b136422ce834d18cc940d6e070abbd53a2330c16cc7073872628324fbacc240f36353561ccd59b735984cfb04c931b3a7d35e24cdfd5894fc4e69cd357f32153aa93106ecfdb4cc15f30b52cc05cf386303c6cd79c735d2ccd441fd35394cd622730563cd7cff3cc5315132e15ddb3d3833ef30fa3cc051f31b01ce7e4c6b4c786219cd7d7f360b9cc714f280cabcd43b3353e0ce1650cdcc2673356d3612acd0f4c101f35f0acc0c7318b799428d02247d400,0x2666b0cf0d614b70507d5386f0a14d72344367553abf215452aa10f955d50923d583d71b15609bc047f53290119d68e5442f58e109dad4da55a1f5f655ac2d49c42807513556e1d5996a7b50b07a8958067825531ade7d54c27a543a,0x2dd57f6f5b6d040bd50c58887524c6c2c9b53ce955d2d272ad4a7a70f56d6c87c5ff6d7b15af75fc614cd49e5f0cb6d5996a7b553a5c3c542c1ea257405d65cb5845c66d54f6b13d531ade7d54c27a543a,0x10a49eeb5c415c93d6494f0bd5b22b85185c10d353ce9553ef6d59aa61561f7cc603553dbc0657b6055ea155de5c7155376fe80112dc1e2253,
0x23f5396d505a0c06fb5819d9395b51a855586efd0e55d257c4b555d9c0a54a74ec561bf6572661454e5443f7553dbc065541fbb9d5ed8725447757471d677b514a6954ddbfa0044b707ade42da752253,0x39c765639d731695b586efd5ed754433d2797ae033c7044fd41236958f9d55b5f5386d5f75532357b16e52a8a2436f7558d22d523838b857d51383c515541ed7800,0x6d1ce51f0bc028800180a572165f13565bb57055eead53200bb1645351484d440553c2890dbdd45c23ae15f544e0f14555d7800,0xb2bfc550f357acfd915b582abcb4f7599badd78b58cbfdcc6b5449050bd64dbf69a6d5c03f6a5bd5572b506bd4549061c854b58d25c785b56a87fc179a9fd4e44d62ea37203d5cf3f2f956634f4f548c,0x1d25295a777d415cb95526d5d3530a552421c721750cd0c27d7540189593dbdad5b50d9db9f1063d4925b1d9cd5ec0f753fd4cc032982d5aa1ff05e68189fd4e44d62ea37203d6642f87a8d5cf3f2f956634f4f57ad725548c,0x744ed775752d72c8fd357502daa575b2b2e5549b574d4c295490871c85d477a31d95d57293dbdad5b50da3d838451d4546ad9d51835ffd6468d72a4dee789507dd5cf3f2f956d2bd9f3b56634f4f57ad725548c,
0x1cfffd49569edc395559df2c5724bd3d55c06b6c92d4987b1d95d5e73bab1554ded442750d8546b84da3bb575f9dd50756cd7715703cc5b5562076457b9c81364d58556d70bb57bb7e1755b4af681fd5307a75dad27500ab55,0x7da6c991f56b69f5455c85f5890d4908f38be6c735f57618dcd8358715cc69f5699fc22cb58ce2c774f58ebee1c675584fc94b357c4ee814c72b27aad7ff56f7756adac27b7586b2cc51354e60cc14759977dbbef5d4d37894c00892f7,0x1f01b0955744ed6b1f56a25d427b56a7fd43e3563eac399756accd729358375d413757063dad5b50d994dfd5555460d3e57ff56f7756d97f2d562f7b65155d3ce405632675971d5e2533,0x1a61a55623f085687bcf2675756142f2f9dd5342b2547d6338b1dd3d657e37ebbd5c03f6a5bd61942dbb58fb2c828f596e2e8141448e5539172682d60db72dffd61ce74b15d59861557565559889deefb5d4d39328d9a8f007,0x25a6b09555ac6c40543f4395543dfa6552bdca08357cd5dccdb5927dde2e35be50a950d9502bd6159fd16d50512395d5986158bded94555d5955662277bbed64ca33,0x238df27b3d656672f15d6ca8309dc3f71278cfad99cb57096dab8b50da5b275ca3d62ee32534d6115b1dd2d5c81364d5802ae5b00b56aa2e185665df32f3d7534bf5400,
0x7bf8d76135d416415ff15164d5915b0e9bd4987b1d95d5ac6709f6d5727062dad5b50d96f9b2e7cd63d838784d5aa3b0b87d5f1373a56bb1d498357cd5920d5ee752fe025655df8ce8d5613b2574d576a3a4158ccfd67775d4d37893c008a077,0x135974fd55163c01554bcf3d556492e1b5632ff731ad661ff7c32d570ef106cd5725eb3c2a5436a712e55591fc615ee5866d935547df2791d662237bbdd64c9f3,0x82d0495b2bfc5537b574d4c295490831c85d563037a555c8b027543672cac8f55b2db67fad5f0477617d5a7971d557b83d96b3585a4ffb6a36d5c755d563b438462d5cdff5da8d4048bded94558727639500c85,0x7c05d295b90323bed646c7bc95ec7b55cb9524ed5c3f7376ccdce9f55c8365be6cb9f355de7c377b57e5ac9b5b57cd5920d7347074dadeb57bb9d755f505a32038715d4d37893c008a077,0x9699d2951f47c33552f3cf556365b1e87d60ddb2e08d5912b65d57b8cdd77358673c25e355c938f326afd64ba378edd4369093c86135591fc615354b25c5d59261754168445cbb5f58c80e1c57534e4c9f005,0x200ac4bc19538b097cc57b45b9fd438b5b3a6e570cb53aa300616355b475459502cd4a2444075561513cd4be5d2cc11800,
0x1380680e4698e15b95a655b407c7055f65d63a410b358e1b35668758c018459502cd57411800,0xb6d56a4d78cd651086d45a5694de5d6d2c409ded4023556225d7b2561e353aa300616355b475459502cd4a2444075561513cd4be5d2cc11800,0x6bd5ca7d545032209d73165ff51415694d40e02ad093d5133d47c82a3e0184c0202e94edd62df536d5170d4be5d2cc11800,0x5983e9454aa4f7995200c2168e45bd4d5cd710277b5008540e04c0ba53b758b7d4beb3000,0x1cdd326e4d546130af0d5a7b71d5dd538ff30155397c2503570cadc1e355083d40c757060dbdbf59754ffb55acdf3a56bafd985543afac593acd9f9752520c6d55eedfd6955819df73,0x6aefd295702b1fccd5507b3dd5770cdd98f5724bd40559ed73735ddc9b35671ed9be75515bd44275ec95878d5c2e356c4d5aebf66150624eb367e5d494831b558fc2e004356fb6cd607d9fdca3b591e1d9df7007,
0x7cceca5af569edc757754e87c5c55c92f501567b5cce481b0ff5563d0b2033d5682b59b8d4727b0abfd5456f5109d5c91b71f7d5acdf3a5989017bd54ea712d57072dbe0759778dbdf757bb7f5a556091e1d9df7007,0x54f2d472356424d787f5590279fc015878afcbb9952c71cb07f5565034ed4de5851ce6545457d8d396b5103ce9f56ce5af1d4563520bbf4324f5061c2601562c5a16d41275158e6f688c,0x145330bd54e1b443c9f57b92490d71c485540ebf0d04cd56f0583fd50075c5558559b95c32d595df5212d482efd0c93d418158e6f688c,0x7494a56058ccc55702f530ed6fe551d8ab59b5d460436ff55292d6d54d36f1561e40e8b5a41a16d70277d05a9d482efd0c93d4188b05639930f688c,0x7c2f603bb11c56f0607ce6b555b034e2fd49c477af55762d3a1b50a0bc5154a80215f1745550bb0c6f16e15158e64c08c,0x764ecbfaf59f10d2cd564bf9543913c5ffa95c0802150282f14552a02ec30564c08c,
0x2c71c2c2b5e10da5e55640018e247909f5d7154b654decc5b46d7cf593b754dda05371a2150e04c012fabe236c3ad45c1ad994805c00,0x17ed313551415855038cc5d0562edf6f557ced158a07f2654ac6d15ba0d5d255a435940dc688543813004beaf88db0e5c1ad994805c00,0x77909552e21c3ca752491f0254bc8e05a1ca7c48041376c90fa7d57df75f63d56f535735f511dacd402a99cc15e3a500e04c012fa8db0eb5000,0x16f7712d50125f237f6eda8777836dcb7ff56f97dbdf757224f5b56643f97addd38b766536978c0137777,0x64103a1d43d41a54203554e2f815143d425f70179d72643e4f524fdde657ba52d554b87281dd434ffa05fa54e58d6506605154b1059ad53e974355c22a950cace9655346405598b59b2,0x9b15b557677d50c149553595050c85550157e5571543959551a526189575d515ed7d455ed758296956a775ee19814540458d5cab55346405598b5bfe,
0xcf7c25545043f5571fb52f7d4a207da65557ec1d55546329d558e3d35935644bcea54074df5552530450ef8c10b75d55bc15943b8660515011745fa5563572ad54d19015663bd50f57fe,0x1207e15d46f0552e9598e7c540e7c6255e16247d4062b0963002ec32009ed0a152f800,0x97a944e524d4af735beecd4e67355a3cd580b320156999350edcd41af358f1cc5a4fc7c49438633fd5396933753601dcd464f3761355b0ce714d5763350c8cd488f306d356884c73528fcc949e0ea4f6c0e9acd0a85002557fcc30430fe4090858aecfca468569d4d6d0b39fd3c88c053e0cd5d4ef0c874d6d0338ea6453943ab30ba78dae5974cdbc4e604daa0eab5553decd5ea3381130a139f0be459994c00,0x9040d75ff5253105895f542d5dd5039684ea5713467552cf590a10d460437075829fe6250d02d40677956c6d55c0202e0c9041fd6b1599759c00,0x7c9f0536d606a75c9593b8c288ac168e4ab0e17f754023a53b153556558d4548b03c3454840202e3c913565d35198324107f5ee800,0x176133dd581aada3ab5920ac9667555b3c995bfd724a7d5ceab3331d5acdb1d0fd6066f2c2dd5c3937094d5465b3a568feda12b57ceed970f5f99065ac92374d5eeef7054d6111f2ed9d5994da6bb001657,
0xba9c595375758756e09d5b497f5f521bd67956154e155ed35829610b0558d4e94b8554d3f55d5912ad725755b92deb556a9c5463a9408fa19c53bda415ef1d0,0x2d8641036bd4a2557de197d65b2557acf7a56190450ef7c10b350d3ece97e95396355b92deb556a9c5463a9408fa19c55371f5c5499970dbcd4ef69057bccf1f7153a1d0,0x1acc597ed43d55a4f51115c72d6485f8564355c43502b102633530a0a258c008008561513bd466013ba04000,0x801f05a5e16247d6d274d0d22d494e24dfed4e157d2b5008c008065427bf594866ee800,0x1abbb04956a8ff5d55a08737174dc20354de6c91cf598b3dc25351c9ecd356303b1cffd6315b1d47d62423350d1c9d7b584b5ce855b7ab6bced4955b60159325d9df3007,0x4b9d24af3b581a9d2256004325b5729a55543110d7d6c20ad2e0717e24dfed57f6f4fb8d55d1f512ed40664c9d53df536d5170d5688b5408c306d52f54ef433fb5012485a32d42d3500c85,
0x20b412557edb9455b02655580b57dd50f2d43d476b355dbbd4f9b5928279b0479d7464982b5570bd4e4f1274f16d0e542babbc557e50f54d5688b5602020e860a578010e35c30ef433fb5012485a32d42d3500c85,0x17dfb1355d292a79d713467552cfb126bed52ac2a3c7f806ec838020a03ca10595f3527816162b1599759c00,0xe33b1ed54c21686144b51d83075131d747538d350087a567a75271044cd6ce020a03ca10595f3527816162b1599759c00,0x5d57d4254169978dff676b97de11172ed7d5315c1575728fc9d075997ae649f7517dd994da6bb001657,0x765419d42ea71654d65c85574c51c547c2f9256e09d57dd50f2d747538d358296e930d89d5777f53f8d56956a775d79145518ea502163532ad5846495058e8001c15,0xc654a5b6d56a4d6d85f147d50e9bd8d5555f7865554eca755912b581542550559f1d38f35aa1ca56190450bc4e085565e34fdfd56956a775d79145518ea502163532ad584649505a5aa454e8001c15,
0x3315c33c7521afc2bb35aa81a1d80d9a54ec62933d54e89c27175628aee4558b775403d5815fba55a39c79548d203dd474af2574166350b018208668387e1083a,0x3bb5dd55f88b96cf210cd5d563670c98d6d18387559e7d8954c94bfd35f59b6588bb50b01820995df5559d4dc4339358387e1083a,0x5e52b35d638619fa8deec99db574b0f9c55340b96276d7801edfc280b534133550b01820995df5559d4dc4339358387e1083a,0x82d2b2cd64f4645564d652eddd4b34b2556c303cef356127721edd5f059e7d89562864c9e1555b6588bb5620204d5b65eb002491fb58387e1083a,0x15e7f1ecd5619fa0d0ae4d28c53ee751d2bc34133553950fa2d4204d5b65eb0cc9fa2558387e1083a,0x2ee52e558808086557435a75fd955b5110cd79871d0855210e6f56da4e17c94455655675c87d448011440b6e52718955554f46390c50046da857,
0x1cb2b23d58207db2db52959d1154248f8e5bb556a9d6094f6890d69d4b61756d02c4756314b1d43d6223f3321d5d4db73fad63e07762ed633071db2d5c76315b7db0fa3d63d3f2040d5d9f338584bdcbd3f5632ceb4542b97241501154832fd3d5440b1d9582c5cb55f56f24cddea36782c008a179,0x57af24c861fd39da3e06a4f46455697b30b94cccd4cb6970d0b695763a56740a10cd381b37f17ed5ec133098f033bb30e4e343850427d66235930c0a0773040fcd8abf9385533e94af33863cb3184db54d0a6579cf424f129a3a0c20b61ed0897ac184ab370ba94d6cff3369669901c2e0b0650dcdbecc04801163b730cfccc9cd7d3458221b000,0x25e94530fc8cff54d568f3ed3094de54d8e5f530eb1cf1b4cac60ddcd68d73850325186cf4c0ff9cd69cb3fa53da0965c46cc373b321530a02cf384ef54cad4d755339ad3e2355d5cc8a0c6dcc0b9730094a5336e85092d3185332b424f12080864dc24f93ea5336d359a64070b861d32c2764d55673120045b74cd63b7302130bbbce6ad7d3458221b0b4,0x9855d82d5460324525242439204fd4b34214aec4d596ed65d4127b59040d895f5924a554d29e43787556c6c125553d36d556d9aa5512004270a4820ba,0x8f4f1295a1d3d158450922d5cc5a94b34214ae8203d8c553f1f4e5838fd5a33509fee69572733a155a09ef607fd73e151cd1857ad0bb7d54f832dd52916193065820ba,0x9857cc74f57739d728f56b20c9254446295ad5b0a955124c14d750d200733248d494679cc04635682cd9f47500a38df662ad640ff632dd5f3676243d6353726c9d474712cc9155ce670d15d5ef4b768dd41c4c5f2573cfe1c5400,
0xe067557aa2f01a4045f559a7d55b754812691d689433bf5368e54bbbf5d7198e1404028f4ba25f8d46c52a4565c00,0x8bcfc730357644ca9575bb98e5872bcc6f756a8fe1a55e2c72369d59b1766b6d606775c158eb1c7e8b56e528aad5d4db73fad4e54bbbf567f5e2155c8476f3dd54fef299ed626cf6f37d598e15c2b75115011c18769c1d57e8356bbd54f870a559152d9b77007,0x4b9ee5fe54eed65a49516b12b5544d427f35e233156314d76ef58d00614a4c87d2eb9d4da071966638501000,0xc965e564a0d3ec5962b500ac4c1244ab29d51d24c0719601000,0x849dd5be35b0b5c3555a8ed712b5556eb130615565aad6561b5c98d45260c1e6c566a5693f51951095010f2548435653be292e897e353e000,0x42959dad6a649c55de4b0135c41294fd45ac4ad55b016e314be5457809670caabb5d1d5b152a93c0fa9c4057f51ff5cf854c667857be29000,
0x13a270a43d61c2a911c958833b91573c6d66fb54d0ac23a355fb5c5655364fecc2f2b5501cc2feb576b1c0f875fc50400d4a77f059ed543370cabd545530c90d4a0162c63c04a,0x835f0aecd43d55cb752e21c3d6b5cc5a57d4aee98b5544bf562dfc147355396c3f1755f14c054759193f270bf8d547eb0dbdd49e50cec32b35162c66286c0f5537771ccbe21c4a,0xd1963d53094e67eb151492a5f84c1c550a566eb5f2d08ead5382309e6d5fe1e96095d49c411335619dd2a54167550cadd5548b105ed458b1bb21384a,0x151530fc0d47257b54da563eb54d98c239dd59a9d715ad1b02b075e9a1255557526d09fed543030413d549c324d52a79c3e9353555a86d7a2f91a11505b0a161d5b797553d16217d65006295,0x4e17dfb13558118c535c77d45a5f57b152d7fdfe552ad6510d9d63c018760366951c95ed59a9d7159101c8495555d5db0f24d505800,0x2a9dc3e8f5af969484356e57c55058122b043ad458513ddfa55987f26ebd4f22918846d5758004d55,
0x7eb6d6b1f58a67eb755a0274eb7d75042a6f56f4cce081b2c98d6377f1ed0d5a05309c1d5d233743cd65bb374aad6299388957832d9f8f5702edc08f58927d7a4b57d27c93554b872e12d72e549375844dd537b5751dd6f2f58905ce6447723ad5a7130b71d5def7005,0x6988556cabd3f55be7f2317d5bd3332666c345758b75c719b599a1dcd8b528f5c373b51c9ec69562eab7a9fd65b8f24d570a3daba7586bceb8564dc36895d7917757abd465627eb7901d5315c15758d29dffb35ac551558905cd9ccb39179d9a4f007,0x2a3436275f291a1536958fad6404a2e0617a836d59a8d5e0598cb58ed55ebd41c0454fe6d5923754c9d5db0f24d56197050c2d38db55ad9f4c540a3d223431eb50010b73d400,0x4eb7cfa55d7372917d5b2af4fd57449dd0c351b00c248f57a9ddbcf755270c9355b6472054d5cf97279bd549370a9578e7cf9541678edda98f5821b155bcbc2955fd2b2315006295,0x781b34e246c77fd5058ecdd88143c3337750ba9d440748c2b699d4d617f85155566c778f51071cdbccd93040bcd774d7ee3362e2ce874e7046bbf54fcbe5163ce725c6193a5538450172d4a07730199a4d585f09cd66507fcd28d389adb3267fce0f4381f591177832a9dd41cc68934dc0ad1351f9ccbc4ffcd81359e2cc596245400,0x84c70a4bd7b1645358ed55f3d4e9435d759e51cf8d51018541ea34348f5d1d1aefd4df613560680d09f3d455596ab57738d6be751d80d9a56a745855700583c539235319648ad4a4c0000,
0xa6ef3979322a5b4d6edf3a1d3100916b35cc5cccc4eda5764cc2a6a0cc573c99358c6e5455473730f0ccd0285534d44cd6aa7363a9cf9b4cfa9a36693319704d642fcc5515133a13d3b434c6c0731ff5cc784fa8cc0d333050bae735a85cc584e1646ab64d436b95400,0x15463ae158ed3455d650f8fd5d5b75a8cd54e4f50c2d6a843e55791790553290119d4da55a1f55ad9d443b513556e1d7465653b54fc9c341b539510fdd6104a77f5a9d16155046c324351c9511dd5885fa57b01651d6df21cc27a543a,0x31eccc37b55419d46035e917f953057c3fef55a97da96494f0bd5b20f3a5553a230101d66a9857465653b58fa7eb4553ceb7255ed87fd70b50d4157a8554347829576c3d70c35290c5df105ed6de42da752253,0x1d27b5d80d77e9289d6e73516aa2436af5852dc766b509910cf49e5cc52f95155149d396752a997472626d54f6b0563d45c2387fd73e15b857d5ef8a4d7800,0x3ec566cf556f3f4856c47f1e915e233150b509ddd706a310441d434f3d255fd48703048ad7be225ee51180490d81500525,0x146032c519d0c37d47c620bcb83b5f32004ba554b7b1c9fd5c90f65e0d4d54980755a3ed33542f939a5594ed2954af302e5d69d5c954b78b0edfd5626b185041964bd855584bc2e7b5004fd9d340b7,
0x359762560df75695d43d4766b58eabdbd547e73bed55c77c32eb52166c103355149c119f52a9974773158b03d642f557184930c0ad4ac40d1755a1df4d5c9574e95664fd727352f8163250e5357780be302f7dc00,0x73c6d67635210dc2baf56206e4f545055bdb5d8d0f93d7cf5955f509e7ccb562d2f0b25d6a843e5583d71b15901ccaa2b53290119d6384276b53695687d44d55b87521f6c115350b07a8956945bb53710ce0d555cb390593cd4c27a543a,0x15c07245e917f9557d7c78d356205dcc56494f0bd5b214a4f0ef1d4f3a5543d543c352008c26a759aa6158fd0c86d56945bb5507eee757b69110454d4157a854dc43383553a8cb75555cb390593cd6de42da75002255,0x874f0a15d79c765639d4264433d27973810d22d5523b1d77d600431ef58c8aa78d596cd4bc2f0fa1d465442545c23bb855b535b857d54ada45561c6c353b55572cfa6598eb5d7800,0x153c74ea2d5787bb815200c6df0f90d64b8f5a8bd713584bb5388b1c70b0ad47de309a8d4def1103dbd7b40193c248ea9395b90d41858d56d1d62c0b211678b55d3657645400,0x4e01a3b0a2b95a655b407c7055f65d4d55889758e323647564e56e4350622c5d3657645400,
0x23f435df51415694d4ecb40e426dbf155840c93f751f002528dd393f51523e098c7270fa2d42e2a903edd6528459e2d7657645400,0xc213455590279fc0153890a4ccc35f652961d7ce7be5658375947d4062fd0f635572835a9ad48206126b502c39842c02556d48c,0x4e31c48556fcbc162499db5597af4b5460436ff500bf0ae8752653f28571a81548206126b502c39842c02556d48c,0x7c28f54143528afcbc38624d9c921f50096f9f0eb2d4994fca15150282f14552a161d50202e2fe2ca567539842c02556d48c,0x429e8d587a47575911d784901787f0455388c03f0ff7d4443f79953798b77731531c9c388b566f5d5012fa1230e5b90d95b5800,0x2fefcc5151415855288cc5d055e371255f3b455e079c54df40d43500ad8e38acc25761566f5d5010da9b95c32d70e5b90d95b5800,
0x1639f91d5563bd3654037da5435e7050bd43d41a555677fc553882483bc555e48ccb57ba52d579b6fe559753e8150ba6ee954dc41557b8010600fbb557546556623e4a3b355b3fd8b57fe,0x54f4ccb7f5a4d2c55c0cd646b55a73d41af5289c550e54986255546329d5644bcea56566331d1d7d455ed755494c117556f057b849109155cd7e0955d51955985b3fd8b55b2,0x15e4c861fd351148db31e3ccdce22941af318534f10d53d559df317940d7387535693d0b364eacd7887392133a933f2824c370f30301cd9e4d502b3430fe34930cf4cd08ab8982b32ad3d99369a7f4c885881cef037543463353a70c891f3f053acd3c810f4daa9aaad4eba4f0a4ffc458c403000,0x24e9955602d4a25b132159192c393c84335f580d56f3d57f5f521bd55e009df54fff53a53b153556558d454573426e14080ba52940324107f53a000,0x13597215559f4fd1538ef99d519d9a56e09d53927956154e155ed356190455842c156350d3ece955fa3512ed4233654374f059bd557df6215023e867160c4e165251f7cee57bcc312922d56dd75899d5d0,0x1205737b54b81a0f55693d64355c435b3b1026335b49d34348b500826d8d0cbfd4db545c35300081bdd9d5212482f800,
0x28764b552e0ad2e071761bdd40d75c3942d51810d1dd78937fb5009f943d535c11688b540821004842922d6e897e3500c85,0x4e1fc56e6759955602d576ef53e6d7a29192c4ab0a008e94ec547a567a7582edd5b8f580838020a0a250cc5d70805bb03a000,0x68c75583d0555d79145555f7d885408c7d1615831385b5d4d56d4c6588d755cd6ec1430932a55cbd1d1505828108f55b75d62675001c15,0x2c71cb07f593d191501558ddd58a4cf5540f70c87d43fdf0fa5d4be6f0fabd58cc30300d523480f75b990354d7d94a5875af2282c1ad158399657d7d5d950bb5d547db3450215705d43a,0x2666b32c4d62e5b0604111f54293330d4ca4241b54d380f593c5698f685418208c8d71101d76542ed750215705d400,0x1697f9f15593084d156ba0396c0d23f7cc55f7686558c17eb95849dc87b757c02e589db526d239dd4a858755356d97ac5a544152665c345b583b6542ed750215705d43a,
0xcc10aeed6ee52e561f4b75588581ed3e553e979055e63c94455543ab0d5519a5d44153cf720955e55c2940457b2c274f55102db944942f63513b285614f4f41b150046da857,0x1d252941a3b8d002834512ec886f51f27d5e54028d0e14109f51d0264f0a8eaa00621669f3328d41c19a4811800,0xa87738ca5875930a8370f92d409436569e444175071962121cb0804385a6558e109d8d44e118f490d815c1800,0x4b83d476b353bb4a763540ac4ad5560c1e6c5788cc54028d30409852932440250d959a97215071962100413a43605400,0x8e5ac38d35210dc16af57b90eb8d64b8fa115756de5d561c447254da47575ee5d643554c75939dce35af9d5db0f5c85d60d5f94162812b56a6f54dddc732f88788d2c5505155f7d44a,0x26156d557d5ec54075f65434770ccdd6345be8d52b9fea791105d4b5544bf578d596dd60d5f94162828943317588d2c5505155f7d44a,
0x9855b55591eda17297ed55364ef3ce357426e16b47738d89175e20172d5b02b0758495555d588331b559396b7b2a78d51a43a77505b0a6592f61548a0754f488d0c7ad53f0b9a0797006295,0x1df44556024a1fc5dd57a8d2d0cc2d63b557af51e07c285350b1e3565ff52a79c3e935ec01650c2d38db5171964bd855756dd708b53d1574b4fcbd400,0x2644c823b508d4c0c875509eee85538e7c5d56c90cac475807fca24b55f45cb7a758faeccf55d7fbaed5943ac009b5da53495d8072f707556b3bc29ab532c4cb25f553f4ee7554983a8567b3d43b3ac730549156b4acd5c2b25aed479ffe856e6dc294fb5497616153efb4652513,0x5456c69bf550dec8d3b5509eee8540b5e957bf72da1d63d9b0295612ec67f756152c688759512cd457694d257606a12c0354cd4adbb56233c6c0b51c62c388b585bed6455b9b70a52973eb953efb4652513,0x1dcaf735fd550f3a11571fec695b54fe2c894b550dec8d3b58456ff055b91b6a7ad650eb0026d5afc36554d5cb8f08e7d76023571f2d5b43b2b8fd6117fea156a6fd655b56392c7187572e2d921757206dc80f5af1250bd5a6c72515057,0x5ca4d6ab3573ffebd55d50372bad568db171554b9cdb9f36ab0d5ddcf73a7d5c09b2346d64dbf8bb0d63ed78fb2d65e936fbed479ffe856b4acddc5f7491d5b65b59fad5c81b7203d5b5fb6634d6334f7e40d6bc4942f52515055,
0x168db171586f3cd755b9f36ab0d7608a38c2fe75731ddcc6b570cdd9a0355c3dd6d1f55cc3c8b735566fc944f58fb5e3ecb5569ce255551837c557222c69eb54551c9ad5556b5120d5b5fb6634d5c2a76638d5d6db72e0d5a6c72515057,0x8df4dd8e7587c5cdc7fbb815c912384d5cf5b6983d583e319c7d5dd4b00552aa0e265588cf1b02d5f285bed64563f0f7befd5fb1b7eacd65bc37894d59a8f2515,0x1d9a32c521d6c2bc357435d1254956d95568db4a58225cdc85b6f55aa90901d615176d8ad5ed537b0ed5c173237cd64ba76d33d5d32b72ebd64f976af3d56a6b7ad56b49ce0247c3557c9768c98d0f5436733565bc37894d59a8f2515,0x96e2e34075594ccfa55c7fb4855018c8a235c912384d5ea6776b8f125e14cf841cd651c3005cd6142bdad572e3d6d1b527b1c01548d5c7cb5ff91a7ad6636758b5d5f2624ec6c775836cc23e755da5bc389aad49442dff5,0x26c7cb1562ab8e578bac965568db0121d5ad4f5875d71b4950f58195c0d5b5873ecdd5571fb2297d628ef0bfcd5473350dbd6167f8452d55aeb255ed537e71c9dd5944f6256d5ce2b7387d5969b6559d5ad273ff91a7ad49442dff5,0x6e94d9623526d4f496006f7361d5e5037160d565c34a587c4cdb9b36a7cd582bb1d00d5b027f65982bdcff357207dc81356b49cffe40355f28a17e218355d9a1e3375bec982b56689453f175,
0x4b44254836394c247d55bbaf2d6cd5b71324d8d5da3bd995d513a55c2ecd855bcab1c95d5dd93f651d3bc0455ba6b14d5586ec894f54e39f1754ea45c5604ef1f956b49cd5acb49d51eb5c485544331af1d5576be54fb54954a9f9452513,0x64e6e816284077752affd4554c37b0f5ad5645b1da1d619332bd4d46f5f32755c8ee350507c05bb55eadc59601b76e58598cb55f55673c335756846c8ac757f68c2976232dbd5751f4f08fd74f568089d2634d7c0db53,0x6850a95d553c31b60d63a1b2eadd578772b956cb4c8d4b592e2c36375053ec03f350e97c0f6f51f77c26a358d4bcbc2352420c270b57f68c2976230d10532dbd5751f4f09a046168027fccd1627498d35f03c4,0x7b7baf954eedd6b5625db2dbbd586632071d60c1f1a20d6bf46a8f52cdbc2a775209016fd43c7f945dc11ac1d4a1730c8ad5fda30a5d88c34415d47d3c23f5d3d5681185a009ff3345f03c4,0x372302d5849ccb09b55406c6c6351312e0fd4fe4242b5801a1fd49546733593ccf4d563f972f19d40c46bd356150c094925b09e7d65cb300d5d88c34414cb6f55d47d3c2681185a0227498d35f03c4,0x9b5b0e38d47aa7d3951dda85f0205239085ac1658049c80af50346c009755124c6cb3548285567cc335752eeecb44f524ddc7b54974294785f0b26d4c801577140f5b53110c356351d09c109756d8cc828757ad6cb7af568d08e6d5a25e85682,
0xca4ce2aeb308d4cc2bc33ba1316931f15cc9473368530519ccc1ef32b93807fcf72466c3e6571d2dcc908f31adbccb7a7333d3b913a4d3b01386d3603bad30ba7cebb4c708730026cd4ae73f7d3214dcc03f330e97cc8b6f31ef8cc2eaf30951cc35673da53a63559bcc757738593103cce9f4c9303304130b27cc96f73d3936b9be489d627fdcd20202bccb025aecc6c77388935ed1cc889b8c2973cab362db0cc7b4caa7b30f02205044840c4479c3d73261347024848b4,0x1124ca84736ed323bcccfa4d4a4c9f4ca6d7303fbcc242f3226fcc01ff3af9332fccc418730940ce5a4c878f337532cdbccb4573271ecc2f3730ef4cc31273dad30ff8cc953f36913ba5303a1ccc1f732421cc6d733b0932804cc262732454cc882b3d35321b0cc25eb32addcf704c40df3b053005cce846b9be489d6480b02226eca890c331ed30f02205044840c44333111e5e112761a04c984c2847024848b4,0x6853a54eedc146758976cc1ef58becca3f353091855dc919b0f995c92ab33d51cc1ee454c6df2fc2d5513b0442d5a74b2365d5657b2185d477fb1a9ed5bc632595d43de7a6152295fee5496f7b815b0d0a524d1c194785b45d532f657daae482cf57afacb7f75f7286,0x2be445546bf79055dcdae157860e495425030d55afd1aa3d470ff011bd6c442d563a4283f52369c442f56312c77cb5dc15c5b05ce5b0d0a524d1c194785b45d532f657d874239295ab920b3d5ebeb2dfdd7dc2541c325358a509a0d686,0x23f4e4255a64f15380f042fd6010149040413007fdca3fbf315695a0950bf5c09566531e04d5c83330b5d54b52945e40356c34294cbd95f61d08e4a54fd74f57dc2541c325358a509a0d686,0x28c9ccbb1b377830b15343050a2868d73a22424cf0dd0db4241353531cbccc0cdb30dcbcc924b32402cc270731a22cc72a7324fecda54c15db36e10429b3cdbc180a90f30d3bcc2a1e8aac7352d31038ccc993300d32b6ece0e4d4c4c154d014d7a9830f18cc85cb33953771344c058b3768c513339130f022050443111e5e112761a04c984c2847024848b4,
0x8a19dc63b56df5d6bd357287d715f8df755bd59bf355e3d60a9f4fb4d56a972760d5c09b2346d61b0b5b98d619fb3f453257056e8d55d6eb728bd5a58f3,0x16904d51afdc146b52bb9c4e561b4113b5271ec322b5263dc965b52134ee65495430f2bd49be305d5f110b6ed4929ba652420c28bb5f0545235be4d57de3286ca2547267385bb97cc42dc,0x9053e951fedc9f56be6425466c3241d477443c9ecb52787c41bf51f9fc0d4b5d490d2cd49a57d355b0500d5f0545f787267385bb97cc42dc,0x8ef35c55290d552c40c7b7f502d6d551b45d6b560091497633895260ef19597414e35691ae1569510dbd54e4096c24046f5b110904d7c15149ff7185f78726738520b3e8554a49b065bb97cc42dc,0x375481439499487970a2fd466c3241d47259bfe15566530d03d496d30d59d4a95f19158c735552da055b19e052bcbcce549b537695270aff8556e4aa8352a964d5bb97cc42dc,0x76dbbd551f7bc12548fd32209d45a413540b5b5546d175ad5745015802452a12dbf55a54436f553902524a6e996724388f5b19e05289ec3d4752bcbcce556e4aa8352a964d52926c196ee5f3764d16dc,
0x1bafc021751d14c2aff51dd9d1523d16502d6d551b45d6b55d14056009148ed71dfed54e4094925394a1cb085486415531f0552f46cbc2f521f7c2907519c2e2a4045771009dfa54995914a49b065bb97cc42dc,0xdffe81488932208d56a431e3ad4a4631855928c30af51a56db96004f2ab5d4689f5450e903efd6c74895f560aec27d352374ceb55a1631b5bd4a0df0656b70c8f4757d87ae703d50d9ccd5b150ca4d495430851cbccdd3bb26fbd472a7352b9c6a735,0x29345c56c04914396915a669945a46255aaab248ed486d76d55501a0d53031d56547297a7d5720cc9bef5529735586d4a51796050e23ea1622781469eb285ac03eed48dd33ad58ad065cd580551eb8c0f5497ff20154093,0x8eff2c51f7ee2963813540b615541f4048752820c399752adfdcf548a5ffd551d87e5a5494e7ce52590cc1d441fb03a6d4854b0252257c2a7352b72c277f5889e051a7aca14cc4f96527afe9056b00fbb58ad065cd580551eb8c0f5497ff20154093,0xbbcb2504d5ea9b1b5569a4c104f565c3e2555a7f37e958627d579356cb6ce4559e7b5685d5c5485c7571bbfd95a3bba25ff52cd9d5977f2526d5a88b81d52069c733f57296da84b565fac96b7570b8c33ef57200ffb5554d71cd1d5c577211576b4c433752d47c97ef56f24dbc7355577d4a9f5,0x72b584d06ebd32b04cd441b47cc897f314d3b2139bd31c8a9f73a30b6dbbdf4ebe4de01fc7cfac4c7e4c7a1f31e42cc7b87369d3c893cc8990b329eace62501350876133307dccfe460964fb04ef34c861b324c0cda14e454cca641dc5e82fb73a1a254f774ce44c85c7324d1cf486e1322ecce88c6d4c3c6330cfbcf3825adcc827332466ccb79b321130422cc22111120a11c090b4,
0x24feccfa0586cc8b1f321a944c947b3109fccb46730d2ccc924b31109ccb60f3965316937888a63a88bbd36d073973dc0b6873438950f3375386d360309e2ce781c40cdb8410900b30c10ca2b694e98eea4c89bb34086ebb321e5cc74ab31be7ccb67f337932b14ce0e4ddc5ea868953cd3784e16ac3774ce44d6e4c85c7324d1cf486e13a231b532cd9cc33ef3ce096b73209cce58c919b32de6cc844c108b3088444491c090b4,0x1a3f768e3d76472d5dcaef57c2fdba6b582d55efd5e33f78b5d4a4ef260ed5adabd5154ffed342f54e8735f1bd6d61a4b5686d484df20a3d5d553753ad5a88782952068c733f57678dd16758a12d9fff597c8db3d75688acddb1b10ccd4b51b25fbd5bd236f2ed55054b2f5,0x3694a057ab437035fd930158976cae8b58f12e12d586630f28d47fb7641538d84d523d2e157d97c15226ee1e562b4194c341555454786153051d2c55014616802dfec8a6b347a3bc6,0xaf50b62d41f4048756910c15c3d0f5ad54a5cd57e02550076d496433075b0920524c0c442f51e0dc2554b61704157230c98af58cb2cbbd758ad06530d05556bcac8f8b55151e18547ae303d556d09f0d501461680a3bc6,0xa5131db6cd181f7bce744c8f4e594c5a4e882b2bce454e7e68531e23cdb4d419909d7dc0b687343814cf3a4d3b0133185ce1b4f6c1be3cec84c139f3728c6a739e106f7d36e08b6f3da53a631a25ceea4cbadb399a834c6ebb324c0cd56200ccc6d133a403a6b30b4fce254c827b322f0ce2e4dae759208a9385ab014531b1dcc166b32171ce224c88cab36698a86330887857311067df3f8d33111247024790b4,0x2f54cb9f332317cdde04aecf164c50a20ac5f3bbd39f9a14db4d419909d70c17cc062f3b25371b6c260ecc9cc332500cdbf4da54db822dbcc06f731e8acc9deb3cb0929b31807bd730dcccc2a1cfcc72b751e89e7731a38cc271332132cd5653131090cc05ef31b50f19d592de5339526d7cf2a4c76a33fe130163e894c28731d3bcde14c71933768a86330887ad71e15d44419f7cfe34cc4cd12ed52281c7954b4,
0x161b01ded475974051ee2de6540b415e75f9530153d50e9bd4ac5713951f4efe148b1f0f5ad468974e52916c2152069554c42d3f524d1c34cb51e47fd947560954c15302552835c194919f0a155493,0x70b6c6dfb5744fdaf77568d5056b6af54553a86c4f50561a4b5686d5c6ef0055109fc32d755f9ac435188d5eb8b6cf3d59f9b56cdd562db2571d5db1b10ccd4b51b25fbd55054b2f5,0x87b9c377f58de8dc5ab57b40dc98b5647acc91b5551bca0eb58cd6df073599a4e121b59325ce24233,0x2644c29ab50cf0c235358508cb09752497c27a352f9ac3eaf5901bcbd3b552b9c6af751c04c055750a95c0d53569d2c750752b8fd035630477eb58736cb06f51c66cd80573853ed0a55e3764d15826020c,0x3de76ed56c90c97d6a64284f58af0cb7c356312c829b5299fc17299cd47e7f0352d4937b7d958bb6dee5571031d9fd5b2d323a2d46fa3018ad692432ff531c8c3e8758c11dfad61cdb2c1bd4719b36015ce1603f74c53ed0a55e3764d15826020c,0x2695f4d5560fb0d557818f4b5600af56de3b10d22d5e6932859d49540fc356228c096c442413531c8c3e8758c11dfad603f74c55e1826020c,
0x7230c93f758af0cb7c357da6ca4c356312c829b58307c1054a624d8c2f7f52718fcc55bfc32637d5e21328156859450f997d59384c356752914c405692432ff5ef1f1d55e1826020c,0x7467c9a5f52d17cd35591eb3a51694b951312ee7d600af56de2720dbe54a89b0fc8d5373707d56228c094caeb0e18d65e630c58ececbbd355e65f0756ae48eaf5ef1f1d59306c9ae7565561d55e1826020c,0x1bea32a0dd5aa6301d52953cba5582bb165dd52051312ee7d6de2948c31f7574eec98ab57134c966f52e7ac444b532b4dcb5588a30252208d214860f05abd65e630c5283afbe558c9320b8d7796f7548e4b1a0fd4c287721510e1c2154a5630ce3d5826020c,0x940dbb547648147613050bd467eb19afd325c95b70cf5d497b70c9dd4c0bb0eb6d5a9d323d1d42d46c9756f18c98df52701ee057c8e1618401b75be2a589d2684d497870bf2d6e0895fbd58a509d6d522,0xd03cb854c0413540b43554a6705cc974b52753d12548c3b05d55d2ac31f35b11c45a990a13d686488db51fedee157c8e1618401b75be2a589d2684d6e0895fbd58a509d6d522,0x25d8f194f76295a443ed75685ba15805c50a90121c041375418c16ab50c97c0977e42bab5720ccc2d752294c45545e431643abbfd5f2385861006dd6f8a9497870bf2d6e0895fbd58a509d6d522,
0xa0933e88ef33418c62adfce764793225fcf741c86052d32db6e30136953a20204de0eb131f931bfbccb1cf31038cec54f322d3acc399732813dfd31bd4cd085013ce942307dcf10da64c8f4c30220acdb64637232ac14db85e9ae0bedce86c1d31ab34add3ac284c23dab354e0d4dbc4f2a22eccf361b539b9954ebc4f50841aa3110ccfb4cbe4c2847024400b4,0xd61321806f7325931f7bcc947b3018bce544c9ee332297cc0d4cfe16936418e6d02a4f18438950f3f6d3885324a6cc2e9f30f04cd4422b1ccc6af3a31040ddfcc7e833431b74f524d02200ecc722b3dd86e5e9aea1b074c6acd2b74e9a4eb0c233148cf6a2527cf354e0d4c059b36f13cd9954ebc4f50841aa3110ccbe4d1c400b4,0xb2126502d8a5298ec4348b5d4938957695c9b7b569d0e65d5a66914710b72527b8c2dd351a874fbde56abcc8f8b56f2ac9ad7565564595338,0x8fe5ca54f523d3a5169205802c50a9301d4799bdc9edb52537c34af507d8e50d03c095c90b3121d6bd469553d431476a3059bd46a6abcc8f8b56f2ac9ad756556459538153854795845738,0x4792904d42983165517ec112f578f0cbb875802c50a9301d475dd2596d4340f0256e76c772354804afd5e7b39dd5245ea5ab923abd54e8f1ab4d575cb0cc4d4ae4fa9d52651a157c08cbb5759538153854795845738,0x978cc9b9b303c5cd060ca0cebd4d6a1421a4f754c8f5331fb1cf3e2069cc8aef36c2826d02a4c2f3f331a9cde0e7d37a13443164c6bff31ac4cc313f30e16cc69b739e0304f3e093f95372d3411d34c2a6732ee9cc803332a45cc2a1e918cf2941b8073b32b27cdd6220768cd3a4a60c4173389930eadcc34cb31fc2cc71933a9d31e47cd20768c8f753a7a7d4c919f3f8d32791ccfb4cbe4c2847024400b4,
0x2490188d61a49977049148b6f005519afc2a41c5cca130de2d6c9411ff52e12c405752434af58c03fdd6c14314755514af2bda526bac9adb540510ffd46f593548f1b0a151ccfc4150b41546a633,0xa32726e7d48ef34051f7bd2949dc395152a57c3f1751694e552d8a5802e599bdc9d875e0d025df909dcd4a54f0c1512d059bd4755514af2bda56595c151eb8f7949ddf0ce3d46f59355aaf31ecdd6bc42950b41546a633,0x1db6cd3547907799552d8a51afcf295d3845600b947b5b1de2d486cfeb95e0d0251ca2c139f5df909dcd4688f2052914c2152026bf516dfe5a25295dd4c46cb5c65c977f0fa0d480bf043cd49c2b6f15af10a523c6c28550b41546a633,0x8d10d3dd4362b1651d90e15802e5267bc961352753c32ff526a8c9a935e0d02504aee6f552026bf52b27de154b94a14c46cb5c65c42430349d49c2b6f15aca0152656852c00c3256a46cc550b41546a633,0x9b9f12952b18cb9586630f28d4e3613564e13237ad4c9f31113d4824109f57d97c151cdbc148352a57c427352995c2954c53150464a568089dd6d5a3bc6,0xf94430f51e55e814fa5395a443057e02550076d478f31decd4a6570a502540d55aeac36df55314c57510464a56e231cce0f550146168089dd6d5a3bc6,
0x3763e932adfcc3be3327bdcd4c3dd38853225ecf741c86b1f3102722c03cdd267933d5363825f731a39cde0c8531b13442702b14cc81a736dd3dad30e65cda44f7f4c0e8735113e113428c1f73df9301bdcc6bf33e0d30d8acd224db62272cd02d353dc134a93e1938d53a4a84e1536f922759208a93246aceb08cd3321c84c889b890c33d793105ecda60f0a3573050b5073479787602847024790b4,0x6f473510b9f3397abd4c30a8d3647acd8f4f3a6c0f0c4c4db4d419909d72136cc68e7310cdccb51f37194d4c990b329eacfb14dbf4c69a7354d3e0937a34cd040caa24c745735993b3536f06b173220dcc2a1e86f5b3cf2a94e94a58b2a40f14c2fc332c02cc760f19cca27b3648ce4d410f30f88cf2a4c81a3389932723cc6fe73cb8ae4f31b20cc85cf38cb2cd5b4f242bc7cd874f780f0148d936a932d41cc3e073479d847024790b4,0x69b707d51d65d0145c43854ac571395256ef195444342352151c09497470e16d4a33b1113d4728b10d5259c6554013c551d58255e1d4bd57254f5b54977bc253152a5f20423d497fbd655493,0xd91975b68957287c330352d85c997b568d5054e9c8e37a15712ac1857017885553271c89d61b13d4151d79c710b56900d8555a88782956999cf1f491a75f8999bf255cd664336e39d55054b2f5,0x978cc0f173419443387b933221fcde222b3ea098f4db41b46cc7a1f31db1cc72f332054cf320c4fcca7ab32051cece4c062330a87a2875cfda4ca2a731f2bcd18fb532593ec13d31325b5cdac4d854c14733a58b2e25301cccc8d733c688ae33758883c532800cc3e23321d326d5cf314c9c8f33cd3e1534809ebb35983d433c91e6ce091a739f532790ccbd4c919b39b0b513310c8cc317330a11c090b4,0x1cbfc594163f20552d0433d612732c09d59c26cdc4a549caba195b907c333c5f91ca732660d4e54bc3b56324c43f3516dd7957250164d785415576646c07525def0949e430a55e0fd49d0757614f675495,
0x1816f24156808c742f56d85d9f5b54e6bcb63354d58c16a7585cfce355babbbc5587f5daa1f577f2d468b5,0x7375cbdb75271efd255d170257a16c15476178657d52295d5b2c35634d64854fa359470c40df57413c995a9d3261fd5a45b2bb3d5ce5eb5495071e51ad1da5d549831059d62c1b08aad73344756333bad155dbe6,0xca630e3ad5cca727d555d5f8a55c19b469566fcd578f591d6f6b55b62358f2d615036255d7dca01354d3fc6a7f57721dd61f56328cb6bf57397ad51ad1da5d62c1b08aad73344756333bad155d9dfbb6fb6d7e6,0x23f2f92d57637dcadf5745c0955089c722b509a3c0f2756988d9c735a190fc6d6641f0d09d5681f2608d4a60b26f5d59d134d50d6299fee55683c8ddf55dbe6,0x3524c9b933fb93a68250331adbcd0cd5d356536c0300f79cf5d4c908f31407de336d8c24c67eb4c95d8931e83ccb85b32e8bcc261b31d2dcc6ec732b17cc004ca1db31afdcc897f3a2bc44f704ce64c853b302e2cf384cadcbaed50401cc30a73a1132152cf44861a34c70873c70255f3d09696b0436d6e04cac0b3d00284c141d878d4001b7326f1cc741f3202ecc719bef15678c34ecf4dc6cb0bf2d422a62724d1a1aecd48558f8731138b4d14099ac6e56c8e294cb4,0xa57fdcd56198c41492171fedd6bf55162bc318581a8c71cb51a6dce53b32717d6004f2f00d6d0473bb58820c8ebb57d70c1960c1f4c5dd5363e1c75fb553d236ad6e066a0907228ed53bb78595,
0x23d3528ccc93f735eac84ed14f774dbc6b82e533281ecdda1802a2bc5ccc46a94b26f3f6931fa2cdb21c42cf224c9ad331a35cc9b4f8c4c534c103f39630cc85cb373074b731e9d620dbde65488b0934633e4c8bb3382daccc8eb32c1c28393b0d30d53235af6946b13352d30a13cb3734c14afd3d40014f724c9bc73b353c030f86ce82b4130f930a43ce144e121c3fcc034c220f39cc204cc94f331d3110c95f374c1cd1427eccc6c4f6c4ebe4cb4,0x8cfbcc91b58209f8e55a6931a39d7546c955a5db36a9eec656189f55e4d5a613586bd5d61f2855184c3357fd44755ad9b1bfbd6d07c95a45be35592e8c9bc757200ffb55b6236a73d60b171d73d4b00f3e566ddd55dff47,0x109cccb45b30cf4cd06ae13b11331a76a691e4c897f34328ad753640904e814cc04db48e93a21e00ae5cc81a731f93500b1cf3b15303a2cef14d974cd34e9cf393ce9420c0506d9ca2e58cf4687933d530c13ccca241fcdb85eb774dae7686ae393de9b2a1308ddc391383537588822ecccb0b0d3da34d130a130535026f1cdd83110cda04e12088c94f311114090b4,0x28cacc93ff3218b10b3dc0377b3285ecf554e1b4cfe50132d9e82da1cd0e2543cf4cdca214d80c6f9f32b931a9fccb0b331ac3ce8ce2931790425e8cdba530a95f3dd072226eccfa0b5dcc74a732d9fccde4cac5331b8b2cb35e9daaa3a1082d338893770e44e78c85cb32cd5cdd62220e4cc14734d130535026f1cf00dd8dd9368138482211114090b4,0x230670ac0d5d142b9b5fa28f54e0b5767fdcc875982fdd12352fc5c958b593d5de76b59900df26355f9ad971bfad6d07c95a4a32db2d59ec732c02db14c44b2322d59b735417e7,0x1009d4a55b9932c0cd49e1f40555d2ace14925b2423d5513b05aad625db2ba2d42983ac56858c6c975fa983031cf7d5f65f05564a30bf5d4a647285fd4b4e72b92d5f69b06592585d5209cc3ce75e3d3919c652801cf956542466dac56b248a83517d6155,
0x281369d3259301d31e0dcc947b3dc08a5f34321b4cdf4cfe0c1e8dbb10d407f37888a30131d87cc86d732718ccb687343ac04d80c7f1f3a29a64d060432cd040c811ff3d6130d53cecd4f741c9566f3af53a4d3a0d37230ccf54d8e1b8b2cb3cdb342e0654d203053269aa5de9b21d3ece78c85cb37312c4cae57d9952175ce264ec34e305fa55a62b92cc2285d34ed36a86bafd85644dcc449a914e014e55963790b4,0x3185e9255bb432c26d47ecf8c53092c5e411a02d663732662d5f6532e93d4a8ff3d555a5ae29646c30c57db8c197794a96224d91371d8fd654ac9229fd53cd7a25,0x9b9b39f9534c8f5333dd3cf86fef322bbcca9133d5d304afcc782b36c290de8d75314310d446d866cb31dabcf8d4d102f36cc739731bb1cf8f4c004cab7f32a26cc688f31e23cd3f4dc8e293410ac13381d3200ccf18862c24d18035ccc255f309c1cc6ed0096af3a4131d8787853a789ebb3740a8c731c64cd9e30d3648324c80bf31ccfcc229833253cc79ff32632cc4428eddbc54b4,0x7a34c8f5356d8ce6d55a35414ba3f2a7fd40c435df5e24ef0d53a55fedc97e88376d413757587db94b4f72748d57e6ef5d8c9f55260f8e55a66738d90d1569ccd62cf57532dc82b52c02db15cc4b2706d4c44b2322d59b735417e7,0x106cd93090fcc60cf9b07a097733044fcc062f32e82cc25f731dabcf8d4d10c59377b8f4c95b732e14cc77c732900cc9cb332a0ece78e0931e23cdc8178722331bd7ce074e344cb84f31e41cc2a1e9a74dca007bcf44860722731ba8e0ed31e80ce922f44cc7b4b389930b4ecc2e1332e13e4c2d3f3831332096af3a78ba273740bb67309d4cf3008844090b4,0x1b0b7101fd5f0bf6eadd5421f8e56d50f5455c11367bfd5a38b4eb8d61fe30dd57490ca155b7bd0158bebdc4b755201c9055e3ab6916d611975da8d5e74b7054d5874f80572dee1c55a58b3,
0x1f764f549c7734958cd7dd9a356a07cd6a8f59afd65e5f700dd537930a558781d54c356b36c1355f267731bd649e78254d47a6281f57242c958b59704c495a2234df2d4b6c39c5b7112d587d8f95712dc7b56110f7cadd4084c17814715e74b7054d5e2435664d19da58b3,0x7394c916660f18556840d3adf561d1d7707568b2faf5599d3c9158417c944359797dc037592e4da3f358741ca0eb55537d38bf5f0958a9d56be31d15d5dc7f6eacd632237a3bd5e3f36928d665df6ad9d5986b13d5997bdc23f5818ac75cf5b8d0ed5acdc0d572dee1c5591535664d5a58ba290857,0x7c2fdba6f55087e395aa0350f7d5a2cbebd55715d5af356b6ad47875747edb95d83b744ad4c0bf2560d593ab5761d65c131256d98d4983570c2da13f58864e2456621b7180d62ff37199d61f073b8d0ed572dee1c55a58b0855,0x2787cd124e8801e5cc6d673d313208fcc0ff738d130171cec14c2b0732435cd9d4ebf40c8b50a9eab1d4850dd0cc7ae731c43ccba2f30401cc261b31be6cc10db3fb9323b8ccab7732294cc7c333204fcdb80c1904f7c02e2cc89cb3045bcc9b93329cfcf914c119b35673d4d54040733302cc26cb300d32b6ecee94c934c2b8b32dd30f0afef38d95315b49321decc769731b22cd044c5d6b9500cc0a3633e313b71d3076b550beecd7a2013092f8e454b4,0x1753b20a8d5bb432c1ed40c7bc5474fbb9958d9aed519fadaa68a16649dcb0d1ad4c9f31113d4824109f5e4909fdd6e26618c3313587eac8e2b571a0c91b758307f8c54e36135591371d90d618372330d4b1471549cc391957884cb6f3568d1ca5d59a309223cd535633,0x8d1369d372a92add322dece914c8dab3fb532402cc30281ecd4a4f3440532e0654c2a9d920fa89b8f38553200ecee14f7a6c8730330cf1cec8cbc6b31f79ccb94c6f4c127b3708b5ff332278cb84c7a2aa3cc116b31a14cd4d4f934c85d73a611ab19329eecc354da62b92cc33f336ed0cb07b56953c437483c6a9321dece284cb5073478279f31b8b2cb3103bcf44860904fce4d14509ac4c24790b4,
0x3e8fa4d18ae13b1130ef8cd4c3dd38853225ecd6a86930a939cb3c52d36d18d4e82097dcc68e73780827f344088733e4939c2814c8f4f72511372d3fe1bc2d7ecd224c506d8c24c89cb340a414f46d0b714c355f34a93e19350132da144f944e92a11da40532e1514d201eb8cf7a6c9d42e53c78c8a39cc045ace98469a94d7a4da6d6930f2364ed24cb5073478fb4d00cc2dc74c1cc24790b4,0x2a0ecc385735d2acc8da73630a32f37ed301d32900cd0c1033a6c0f0c5f4de813132c3fce9a1a00ce8a29e9cc6f3f361bccd06e093b4d3179040c89cb331803f173dd0722135cc0f2331e89cc79b73640c84f3a58b26394e4f944e92769014cb8195354537508ae332e531bd3c78c8a39cca611a5e93698ae4b3d6930f2364daa4ed24c877b3478fb4d00cc2dc74c1cd14090b4,0x623dccce756c14cbcdb57653dcc6f56ff4c9957506c955dd6f95accf2630d57ed30895be1721576cbd316352373fbd5c84b71f9d5e4f33ed56d86d49375682dcb7a756ab0daaa7598ded49551b427475534dcdeb436ce1d56293255fd5dfdb6f73d555df9a5,0x291f33e93b11327bdcc30225ecd6a234fcc89c730a9374b3a6d218dc93cc93780827f31b132a3ccc67fb3285fcff44da74d4a4c738b31afacc3a77342a344cce141b6109cce1e4c894f3d08355f34a936394e4dac4e92772804dda8a931e0a8d737e93e153d000fab346890c335e9325c5ce64050c54ed24f5028d4cd0010c8cebc4ca35f345358cb4,0x9ef73e113100976f322139c96a8d1322dece8c7a0e94c50a09b619b2e39c9f884d4098d371a9c2adfce544c897b386930c05e410803b3c602eab365d3249fd951e6dccc69883f1732c3fce962cb762338cd9e4c8c5f3050af2b38cd31009cea74c154cc54c9a4ed24c3d4339b0b513322b8cc514d22f2034cd4bd1f35c133ed3401ace39385983d28c95b3481064c24610b4,0x16e5bb6551fa3c6843509ebc0d7f569bad6287520ccc43f357701ca95d0c773a8d5bf9768c5d5cd07733ed5a7bb5695d5bd831a04d4ba872a80d5d03b7396d617bb389c8c2f5564eb66956790d3f1b575c4dd35751a155df3,
0x2a7acde222b3e2936cca83f3e1131016a7a0506d866cb31dabcf8d4d10e213500b1db32d17cc69b331d42cc004cc74e9cb213058fcd3f4c6a3b386931ca9cc5e4109e63374a18460c41736b130ffccf194c7ec33c98c6a58b2106dcf894f854de622efce2e4c782e89cdd0de0bd4e234d9e85d36a992b493ba31ab1cd2228d4cdac2cd6ce60cc2873090b4,0x3648673db2df580151c9d5d255a4754e9ac675a00d7e88376d413757dd54c6d56bcf0e15978ddc5af59279de2f755fa665f7399d63245457115641f56999cfe27713ca9653bf7b33d63e5878f58612ce326b6a87d5d95bd234675413,0x2824d061bd1cccecd930d8acc0ff732a7acde222b3e2936cf844c407a08fdb309fece634f374c76af3e353443884c34a332c29cc004f320abacdc8179041022ccb2733b393a682a1eb762798cdd2d12186b131fb0cf894c884f3c6a914cb94ecb4c3b4caa7730f4dccf34d9c4f034cb8480af1f379896af32e89cdd02f5388d36aae8ca35333ed340114090b4,0x1cfef2e5c9d2294d55f2b0b52d5631b0c4ed7ec5930f885606c3071598e4de8555c5323e4d5b2c7579cd42eff0412d566072600d541531cd3d5cf5fa555897bc2b5628432d09d56bbfb495593afa15d75774f9d550535ab5,0x7695c9e0357bffca59f58abacb39b5fb97dab1fced45d46a2f5e411a03d577433b357725c9edf52fe2cbbc3532d6c440350951c0d4f5aed14959306c8e33523b8c2feb52090152d5e8d32e04d559cf1cdad59ab9938c33,0xfe43ebb57b78cb9eb56300c7b0758af0cb54b579a4caf3f51cace9857f25dd0c81d5c8c3262bd74a43e3f556d6e51569b30c97d7f0648cc7687591b0c8cc75de52097d5c94059358679f6e57c8611390b3,
0xdc503c3d4c2470ef567261e726bfd5d19f2692d5f6532e93d6e467ecc49564a31d97d5c68323cbd433c3f1557e5acc42f5de52097d5c9405935b511dc5d49bafd855f2068611390b3,0x245bccc621831c331e43cc302798cde8b4d321b5cc6c9b32654cc6863333b494e9022c7ce9c1a91cc40ef3179d22936cf284c87cf32cb5cc2a1eb260119cd8f4ca9eb32510cc3b4dbe2212219c3ce163312cf78258ece914f034c85d732e532723cd923c530f1e62372cf58c24688b4,0x6419e4f7e4ed14c163f352930433cf7c14d3b21385536d2c94c2e5330c6bce284cb7a730a872b331e8fa4e464c0d7f333d33ea726f33a408a07b3fd130101cf6b4c803b337d33c32a8dcd9d4ca90f303a1cdeab8530a9bcd854f844c40c5b401009cc91a732790cc14cd078d41d02b95cdd888d314531c66cc741b05556788783364880bf3d7932f13105ece984686a63b2d98730a1ce9a4d148ad33cd32430cc242231ccb4,0x2379731dad4689bbf1558c6c313b5fb13a69d8d5a8350bbfc104b576cbf9155d92b72ffd64d3f58ddd4c6af283bd57e7392ad52032c6ba357162d1855a9bb5955d658cf7c77d5c00b1acad59ecf4fd8d75c59655d75774f9d7f45413,0x1489b3292d50045857d562e56301f7401d4670f39912dd76756d9bc4755e963661ad5b5bb0859084c215658cb0bc6d595f3e1d57267c0c0f599ade55df513d31552df3d4e5563ef85156a56f595650b46570fdcde24fc6d5,0x7286d0156a5f251ed557cf2353d565eb761572eed5755357f1abfd5480f1c8ad4436f3559f5356bbd5a6fb682ad553cf53fed60a1f72559f8d1155a2234df2d65def3a156d99d5f0355aa0c949f586b6d9fa752a35ca12f56962d468b5,
0x53538540d08540952198725d8c378b53952e7fd5e2132dbcd54a331c04d6c940cef5484c50ea9c10f7524e0c22df59630c9d3755150a5261a05ae6e5dc90167d4b7a77450f39c0f6b58033d58a13,0x38d3eb952492d8d543940154974214295297904680b521b1c1e5583031cffd6d35014ac4f9f151790c52cb2e1e550558948e4294986a16b8a14683f041fd6b248a7f52791d917ca958ba87460c75dc3b6d9522,0x16f9b1e38d489cb0a15d4c041356d56f354a6276ecb2565d43263ed4f544054421f04952293ef554965a94986a16b8a14670f0166d49e47645f2a561a03b6d9522,0xf762949742142952978a4d3549d4bce58d54895314bca1d750e99d15b1d1e06d45e4315055896174615e7b32de1d4c57f9524310df3156f8a94a13309d1d7ca958ba87460c75dc3b6d9522,0xf0dc25562b7b283fd6d56f354c26b554a6256cc33d35302fc3adf5fca080b22f9d5a3433c352596a585d185315fe54938e40d335be2a5969cc9d7b5f2a561a03b6d9522,0xd61369d3729061ce5ce763dd34fd3a6a6618290559c6675309e4cc28b736953b55350318cc930ac1cde01b47cf8d4e074d101bfbcf624f864c761b32296cca04f165113df0354f30c80777369930357cd224c2a779adc3485bf931d2ccc908b368d32151ccadc73b68c1fb3429927853048dcc2fbb3b5932359cca0033add3d032ecaa306b14c14c80c736b0b35b3ae5385d32de1ce0d3f3155491aa08824110b4,
0x1de472692d5908320c0d468df0358d62d2b283ed6d5415e3529a3aab28fbd6c246254a91308523d4da97944ba8f5b0d185b5901ced48d670b4ed53e871a13d4977b6851bf5eb954b79f2de2d43e070422d7f48dd08e2d738,0x5f7cc93548f8baf554eedd515a8fb1d0bd7ea96c9c9a5f59306c974f5648cc751356ed035fd61fab238ad5d4036458f5ec29576eb20bad6127321eed46f9b3b511dc6d5c683246dd4a007dcd59619a8679c8d0b5afd1995,0x26e7cd8c1a6dcf4601d33151cc947b31a6fcc8ce730af0cc10333141ba1087cf3a6c0b6a08b61b343b884c8f2f3c85330a7cf5d4d80f634c81a734182a4d0429b3cc046331f9fcecd4ed14cce85932692cc76033b6a9224d31d92040952198728edcf8e4ec8c718f32a932cd9ce9a4c78af3d01dc698be4daa4d1e3253f61567ab31d7d5c03790b4,0x5d2ae814901b22ded549a30535d4c24916e89999c99f7597f2c9aab561bcc76cb5e4909fdd60bb322b1d646c36a5e510a55ddec82e7584aec884b5752d447717571b2c91ff52800d0156581a219e7db955450cd5,0x7888aa6a900f0dcf3e7182ea73849cc455728da44d64a36755a4322132c03cf7153944c4db619b2ccb9633cc93443214e94001320deccaccb3a7068973b213df070ef30a9040bd5040caaa4ca07b30172cc940b361532fa0cc854730a9bcc72273c9b4231876033b69e60507825dfce0d3ffe54909b5b32fe4cc80c7331cece58c7b4b3760bd4d9e0da1ce32434575a611ab513701ac0903b4cb4,0x364849ce5b55a3541771560553a55fedc9565eb0f54d5c683845556d9c6c2755f9a887add5834ff5c57e27531dc82b56e38f7855c0e3b65541ad95,
0xfa41a76339bc4fd3998298339bd37888aa41c6e3d31afacd9d4dcb4cb00f32297cf1830e6cc2b073e7d3780cb7b32a38cd10a50004c761b3dcb3265d3c5b7c0a93411534ece4d6a86930a87a0c16cc964cd34d854c85473e2932cb894eda01cccd922f47cf1a2b95ccbd1330beecd22b5935c1321d34f93d02334cf34ea74c76483242bc7ceb94de6051242c00ccbd4c3e1b32f93090b4,0x7791cc76352939da4557dab675523cfece54954385481538c53092e5ba3f086b8c8d4f59252da97857c95b0031e2bd53e871a14d5d5fb2f158ad8cd55a2dc316351a21ef72377d54e8f5e95,0x1b327504dd5aa0354a8d5480f1c8ad6636f23155477d4e0b573bfdbbf756a90d715758287dc97b44adcb59907c2fef5945fe188358fb2def0756adad540b56c54d3f6352dafdb15ad935122d6118b5b8cd56a832527d61feb034cd65c97099bd62fe38b07d664336e37d5a07f325abc747356961d468bd817,0x1ce4f2c56678d5b2b57341dccfb55086e395ad2f38142c7227558fbd628b56a5fc0c1759927dc24356c8ad403b59888dc60b58a15c957358cd0de97f57e40dcb7356961d83bb0857,0xa957272ed4c349156065b2b32d4774f75551cb1b62d4b887085fb872ff23d50edbe50357e1354b0a30eb8d405cb4e51cf9d214c93f2a22d59141956a431e1ed4c8c5546f9b3274fc314b677dcd51ce0cee6afd3e15,0x10332052271c3954ac5fb4d53ce455dc924119971dcbc736b52560c88db52d7fc64563f44a542f8f8c5b55d5d50016a51bf7ec6543b6f94a783247fd4ba8b2aa0d485d71c9bd4c8c5543163f25c0d653e13,
0xf3915545231b18d473e7485ba1cf17267cd65fcb26aad472ff23d52560c88db565d0c775f50016a5324fca8d353231557503163f250d90bd6d4dc5a14741331a1845453e15,0xce2135cc407b323bfce8c2317cc3c3732d9de29cfcc74b33e4531802a0d531eb93466bb52530cc33d33a509d573049eccb4f732d19ccc4f732e24cd022422cc30c731a1dcc7a2f309a9cdeab5536312a4c6f533b69e68b9330d31e2374e2a4c9d7b3d6931d80fbbd7d5679993b1dddd6ab4ce84c2224d31109a4cc29332377c8d6756b0b6bf3b59341936c8b4,0x38df331baced14de222830df363ac04c31af38a13e5936d814db31a18cc69b33d5d334d3a70b66f36f0b0f331a8ece354c68d732a8dcdac4c9b9b3246eccc74f3c987433331b5d4e962cb894f46879302e5cde60b50cc33fb38b930cfccc788dd38a93d6932f531d9c84f5f4d9e0bb7cc2224d31109a4c6ac732359cdac2cd6cc76973dead64c24ee08aaeb95cb4,0x2494b321b2cc077730e85ce1933377805cf32035cc2c9730c6bce284c4c4e3c5be5957a8801f32900cc790330c37cf6c0c6dccc37b3dfd303130c805a330b53cc600186cc2a313bcc7a25932d17ccb9673cf156a52962cb894e900e9acc0b97330d3dbd3a611a1d99267bc48b6ecf944cf34f2ec79e14f242bc7cc2e7b3de0c93f3088141103e07387bdc8f1752f132d42cc3b83391ddcc2488032cd4b4,0x8b731f0cd40d632051d9bd216e823b8c2f9f5fc072fb0d8ad4980b2236d432ef0e952332da94bd071858ddae50453c0593521e0c734352772c3323531ccc9b5751da6cc68175224cd54e8fe5d5,0x3762b72ccbb1b327bccc414730590cc302035cc6b671a35d436c7363d32c08cac5f5e5937a86d1b353531ef6cc27073206ecf7f4c378730f8ecc81473e3d326ddcc8cb3327cfcc2a73531e879c3309c4cd02241ece900e9acc0b97310abccf14e0a4c786499e52133256cc14bb32723cc058fa254f9341130b9ecf780f084eb30562cc3e0f33111e2e89da0543b8332509cc241c188032cdcb4,
0x837ccaf5356204c3aa7552b9c114f5fb97dab1fced45d46a2f5e411a03d40fe7016ed425470353d6bb45255adc31d9bd4794f0437d48ee30bfad63af32e83d47adff11583f1c7eb751a9cf975e066656a430cbbd6ea76b0ca36f55673c736b5b9938c33,0x23d7b2e0ed479c38e9051ec13a79837cc813f51afdc0d6358af0cb54b5f93f297f2c980b5d89265cd5d5b3274ad63aab28e1d5f8032eaed554531b2bd55b5b9450f91aefd47c9b09f8d5fc172a3ed63b3b2e83d60fc7e315409e5d780cd9ba9e9632e03d7c8611390b3,0x21d2c2d8350fc0c14eb52422f102b430a9be40c40d5f5e491cfdd4c2470ef5673a74336b55349c6aff5b91c68323cbd5696b0c85d61ff32389d4c5470b96d4cc331101d5027975e03366304337f5bab8b431e3576c2ca3b757a58cb80f5f2068611390b3,0x1f9dccfa30e3c916f5318862c3fc859f5180302fd5da5540f87303131c3bcc5f4ca1c73778ce9093283ccc6a873a28d34c8b1f3288acc320586cc0daf30a94d4c7ad1a1e4c86c73c99f69b3f3932d9dcc11ef30898cc6f97332d9ceae4c3247332dacc32433c79514d57d7319c3ccbd1f3ac2162a37cc684731d05cc7413302f7cf2e3313cc8eab32fe6cc0be33099dccbf973700222e83cd848f38dd3840c947326131103c688b4,0x9438ccaa33331988133180a95730359ceaa4da16331a25cc3bc73a500f8732421cc0c4c4c4de27a88a2c3dccc6eb377a668d531aa1cd64a330b54cc119f31a6bce9c25531d81cd42e331d2bcc320f1fcc0db732404cc0db330a87ad198e2d9dcc226332d9cce4a2336282cc80af30c91cc7a0730c90cc114f31e2e74d9e01cccc166f329e0cc76cc53cb8309f325dfccc34f4a02f8ccb6b73700222e83ce0fc7354931e13cc449a8302b31e12cca0d738c90147d4aff73090b4,0x1cfef2e58ae1dc497576e8dd8e355b96c3c7b5fb137f31af0d6462f66fbd6f863556da4a3735292cc37875934fd637757162d185567e725fad6285787f4d5c00b1acad6184737222dc81754fd9c73375fd150535ab5,
0x8fe5ccc7f5554ac6cab5131ea95905aca4c755a90c7753503103d6d7a74336b57f05ca8fb53154cb9eb52551a1bd5efdb085e491cfdd5adc32350d7944ca1b57db8cb7f7554b1c6c1b559a6c21557668555ff532edad5a0672282d544033,0x1d56b4051fd1db6d5f72b090cd4ca47bb153616957668cb1412015342bdfd558fcc1e54853bf455cf4c8155a8f2913d633677336d4a645b54cc3f44150651d5583f8ce3eb7b65202ec245582eb332ad60a2c55570bdd957e3fc260752513,0x7e55454d49a475c5597ad5543576d7da3a358615cc106155a61f5e6ed5810b56bcd666a375f6d5c2bb6465d4957f12597b0dc0e7557c0fc160fe338d8edd6135990fdd37f56b48cde37b723fd5d30bac5566d8c9442ed77,0x8d00dfa0356318d71f356186c10cb519face0de75f34d5558750e2d5d2d72658fd0dd7fb58bb2ddeff597f7dcf77597a6dbf1755374cdbfab4b15889affa5658d775d5d5c083701ed61f073871345788fcda8171e12297,0x39270656349f0c158121d1155b6f2d959988e352754e66d3933550d3c0b8b5766acb81755979c31f357483fa755e74bbfd567c8c79567df585321c95d61c78b55b23b4fc3c785d37c73,0x262df3b151a39d415aebb165bb52369d48a3b4457631c3d7359131cc4e35718dca15d153ce51d00c19554eaf52d51b08e195a0b706152c03cf94509d1358681e5159b773,
0x5988cc867baece554e34bb3d995e5332d8707cbacda6fb3733cccb46731a1dce214c6caf323bfccb4f73a31f377369fccdba8d51cdce4093f33309a9cd652b38e5fcdc4233091369ebcd604b3269351c4cc8ddf36c965df3a12c64dcda735869ce31373768ecf222c1d29f37c93110b4,0x254afce57c99f0f5571db1a50318657e80c960f54dfad4159f4712575d8cec555b7f3657108e145570bb3858133c795446f0dd58992247d4c8732f57605c515389f3,0x33a4e143aa71054f3ad399352d3fc616ff42947069e754fa8d37e358191e50cc3c2ed756452c91fb50d14d6160443454c27f0655c1acbae757bd57acd548725755992d64ff528ecc5153f0fb053613,0x1e3cc91589d79b55039f495e45057611a5bb10455b2ec2f55796bc9d5920075d53c5b4de4d44a996aa40e9b550d8d42ff5aa50d552259c3143aa71054f3ad399352d3fc616ff42960647943453585309fc195ef55eb35521c95d5664b593fd53f0fb053613,0x2440f235bf1a85e84e59c5c556dbc27bf5781266dd6dc4815107b5543030b88d457561e75581fca17a360e5543ab0d557d50a51c00558678555d6c185589555556011f3581100d542106552098cd564ffbbd5f41b15a853,0x5c0ccd61073318377b34d935ba0cf554e6034933f99033532dbf04eae1c00d4334e4dccd14d1b4d7dbb3715350aa65677cc5e592acdba531ce1c98a0b5dcdbd4e1e4c6a4e5d4d795735761cdf44c6e5ff4cc244d620736fba0e70dd64d43333d23391354b4cc88c820e4d8e4f378935b3fcd344c266f30503c69314551fcff6eb5384a964c224580c1b0b4,
0x7885d64b75727bdc9e756ba5d8bbb5799ddc94f5789016ad59bf355e4d66c4e455db131f79d5df0358a8d5d61f2855a55915d5eec37481d5d48f712dd617bf37ae7dc66b5fed6465d5b6775da8d62fbb21ddd5c52319fdd6b248a835b4584fd555dff45,0x23467395d1cd5a219646b3a6992433629d9a732d9f41bb4d558aecc614cc04d966b0a958419cd55733506bcf666b74cd49a33c595aab3845acc5f4c7074b3cdba71c6cc7295f5cc241336e40cd8fdf37752cccd4cb5573241fce194c32cdb225811cd6207362eefc154c4e155b34fdbcc718f30913730888d3dccb0e313800ec920b5981acff647968cf35da8ce128cd1ceb25e747583f5cc0c73d2ce2f4cb4,0x29e7f955fb325589e3a4555fb8ea6549e4816d945953bcf38d5571085bb518555b3c6a2f55844c31553c670dd59d50d555861d9154f871057a0e154690e9dd67043e5540934a956690167d48a0754cd440ef52df3e4954f9b959b49153f0b9a07976293,0xfa5987cd604c2f4d8c4db1cd5ce336dd3530d14c854dc4102726c2a61c17c3f363538633f04433350c9cc386334dd5cd4e67360e3cd0e58f1cd40eb13c6d31f934d935606cd68fb31073cd80bf30d1ccd71b335015cd54df3f61350309e0cc2e4334e3ece5c0440cc5e0fc8ce634d397336455cd564731833e4dce1c98a4213642622c98efe8b85387855faccc846ac0da60503ccf536900c1b0b4,0x5987cd8c6a46cd43273058fce214d3f4dce1022fc736bd2cea54e94a32828321cdcf3738e3dce5b4731a93cd0e58f1ce11973501c68393cc8b1335a3eccb3b738d41ce2fbb37226ce54cf34feecd6b1f31a6ccd596331a8dcc278338bb5cdac2738af2cc70179650b360e3cd458b3958dcd40573181e5bb31c82f4cb2711dc8a9367bfa3211a768ecd7a4de15f331532d44cdf24dc66731b0b4,0x1dc4c940b36558cd864da16337b53755acd06711ae0b3699356a9cc701cd4cd98ab39183ce0bd7375a5cc9807320937b0ecdcb27372d4cdec0f36d26cd5e7330c88f2b32c04ce14b336a8fcd4b77374ace4e189a324a8cd854e5c833421377d9cc744dda33301cccd647f330536999cd47e736483cd872f37731cc825f3809389139486cd3e873227dcdaaff143973b2d3712bcdc0e33d8133303b4c0c5e2fccb4,
0x138230507d42f4216f94494cc57314ad55faf6e59aa61550c8d8f54ab4e1547131054f3adc954a6461558c3dbd54fa8e24547aab5543478295590bc2fc355884cbc54bae79dd56c4c550d3c556598e5354529a553f07b03cd72253,0x6514d6897559d27d55c10d639b56ba2d6f2f58681cda61b5f10d6106b6e6ad7f14119f55963cb6d3563f9d644b56558d68ef57572dc92356c8ecdc9d36fe7d6b65515548f50b4d5f67b7bbcd5ed9b72e0d5e37f7148d59deb1d15,0x153c31c02d48d8710158c4b9531b7ca36f564f8c7aff5a110339d5a9d3329ad4aa371f77d75740b8b52b11c2f0f51f9ec0d4758820e7356004f265e590c13d4c8d31101d42e6f0597d64a6b2e01d480cb30f15c10f7580fdf685508876f5209bcdc3d7255cd6d0467d75,0x7d43c9f5574ab1edbd4a33b44952a1ec36ab56228c775750b12bd5b787c9b09f9d5f5c32714d47e7f03c7d4954268b56814a40c0357242c96c750b9bc165f5929acb80752032ce03f7da156bcac8eb354221dbd4826f33f125f8d5c3d7255cd6d0467d75,0x1791f4ad6565f2f18d6312e5588a31dd5d42c4af55f47f26bfd537374a568093031258013c995942b1ed1d5e4532591d77743756ff42f5754221dbd4fc497e35b413,0xdcdfb9583c4ccacb56ff0c8bcf50e920552b9c3ce753092331d467eb19afd325deb5b2660d48bdb0d06d4394f456565f2aafd5c09b25b7d4a6cf6e5b350957d7964270752615458091cb4ff559a6c78c75424c5587dd93562942ef354113,
0x26e3c91495566553fa7aa550b15c502d9690121df0f433b3530a7c256752b30c436f57cd7c99df51f79dcb55ce8726e0d5f69b274ad53f71954e641557df30b5cd4be73625680f56eb56f8294a8d3885424c5587dd9355ee732633d62942ef354113,0x9fcc3a55b403e3d55638c341b574e9c8cb3554c7d4447573d7cc0c759352f965586ab1b22d5e15f72aad5577b0cacd5b29b1ae9d5ab73809597cade01b590eaccbdb55d76e215d3eb246ad4785b1d70d5d01f72f9d5c0f35957d537c7b05,0x6b1fc91548df5183d4b9772c07d588275a5fd4b3970b1566efce52279137d5a3f767efd5486b4e6bd5c71b716ad65017718ed5974f5693d586ab1b22d6040f36adce02565f2b7806d5d3eb246ad4785b1d70d5d01f72f9d5620b558cd537c7b05,0x3c133218b10b398d3dc0377f3517ecdfe4c68db36d56ceea4db62d8acaf391534e39cc433732420cea94c2c4e88d32824db74c6f9f318532496cc6c6330be8ce600586cc936736993c58c6a0535a136414e4e8ce2930d54cc326e88c3b31c8c6af3408854b33d53685337934053481954e9a4cb74dc01a9b29ba8488937693770154dcc41d3220b030a5cc8d6b327fdcc984da06739f096b730f08a0f38491c3104470f5ccb4,0x6ff0c8af758c205501fea9542c4b140b47e4c05dea83262ad43946455a079dac8deb5741e19d46b1ff1556550f18d5514b754c1436546a6324c33135706ec9723526b6c725b5422a5961f023b2951e50bbbd750,0x2691c5e5497b32361d427f38c56ba2d63f35d150b156713ccbaa30cd2d61b1b5e6ed5a08a00d9f47597a4e4e2756db9c995ab7380957ae4dbfa3582e6d604758460d446f57857dcaab59993dd29b57566c91a751e15c75c357473dccbf581155c2d5389f825,
0x1d35a7572263959743554ab7b5c52871c31554d73e5472f34e52361c21415db24153e500d52ee8d8d55ac401560040e3525d0d58d466bf02d1b17aca851da8c6f54b6c3b2530a1d3454a64728530a5c475498441449781550819512,0x3c13f8523bbd014b89726d5314ef55574b49c7758c3a52f33f6354738b0a2ad479bb31d50b10c51e51c1354f541756b2a1476a31bd52db0ec94a64728527fde405498441449781550819512,0xe949b9f50b38c12577f41f54967af549abf2451ce2c28ab51e6ecc7542c43154e5b554688b2051dd16548ce15059ae2a562e5917775b8548bb3f650ed105cd4c44914875c98441449781550819512,0x3587395d35a7572263943a681479bb31d50b10c5314be34549ef70d2bd4774594a5ff6e551d54523dfc6143b44173531124521d72de6e5950819512,0x5418c700b52b18c3143de74e5f80953f265691090cd6aa40c0f525a6c248f5934ecc56750e50c9dd4925bb54b45726d51f4cc3f0b52647c91630478c35531da152f0efc1546c8b105b8a58e2d0c78d48ad735e65c72075,0xc4273c53e93a54fd1072d625032dbad495401db552904d5230ee9170f43d6b57f9239ed4cca332d6d54c768547f1331b22c416e225fbf61562775b5658e2d0c78d48ad735e65c72075,
0x26e7cd974d8c23f6ccc6f73838eceaa63144017d3db9404d407f30b13f48815f343940a7d3b0132c3fcf3e4e9a1a00cc7b8331e51cd4c3e86f3f34186bf339cb3ce09363533f936b1125182c54c721ac7ce703217ce164f42a0532054ccb28cd3add383538550cdf1504557a2c1bcc0d2b322b8ccb94cc8a3947437547846ac64dda4d7a4cc29339b0be4e364c785330511e9e8c42f425b3d3790b4,0x2a24c6f4736fd30c0887f32d80cc8f4c401be7cf6e501fce1442c547e4465425f732a14cd4029eaceb54e6267938d53225bcc84db3ec531a69cc6bf339cb3ce093b4d3e0d3e1930a2acd8d4c5e0c96a0a4fcc05c738fd3dd53648cc5947a2e7ccf4224bfccb21393b2d37a58da17366b83b4e8688cbcc229f32db0cf68c2b8f30a3bccb030a5ce2e4f4a9b03e072f958d936a93b5110547900310bd096dcc03790b4,0x65d363346058ecd7b238c51002c4dfebb395d4cd789336cb2cd380738393cd364db32b3563bcddb4b38383cdda2b3934eccd64d8c033c5940d5a5738008cdf41336042cc32182c54c7285932152cd7bab328e1cc277f3d08b28cd3a7538c4dcd044d5ddb353b4e6c58cdf8af8ad575d6cdb24f3acdba33332f8cd57eb35ed3c79dcc7341d7857d5355b38413cd1a30a4cc9ff73635acbe56d45f255a4ab537d9fccb4,0x6990e16d469b74a50f04d53549acb2e5519c65171a058a1d952b14c005634431554d405cb51ac7c594bba75a154016858995a950ed1b5525dfca16b0a954ff6a454c54296237765472033,0x3a54155a33329ed633777302d5761720952875d7255e76b1bfcd4a60fa5553f902fdd5df671256399c38554461155d6976e525d43957505c2b57c854557cf7015fd60262454a0031e57731ca94be458560c7b3209efa1509b1578bf3,0x1aba717957dcadefef54e54e315aae358fcd5bde30b159020dc98356a28d79bb567d6d493b5b352513d56b0f2656bb4e0255c9d36fe8d485d71d8dd6284b67e3d5d59b324fd665eb7d9fd7d0539e35,
0xf04d5354f74816d34437752a1eca4b358a1d958a4ecb7bf56717f5b09f4d5444f174a43e3f51ac7c5977e4304f584aecb06f525dfca1428ef034ad4b94346b526d6cf154fd49d0755a2dc316352c50cadd48f0f35f3dc72035,0x7fcbd01630102f56270c787350b1ad55298c29f0eb1d5a3a32583d4b0eb0cebd79043554974494adbb09dbd692432ff5ac72557b9cc98cb5958a00383552bc5c31db5706ec91ff5ab923abd487873ac9d915b511e15,0x9b8f5c58c04d50b12450a51d91f97b01103cd5f0d726cbd5cdaf2781d435639589c310d8d4b2cb0f8dd486d78595411545305e2d54095219878ad0a0cd4683fc0d55f07c763357254f5b54685392950251e2bd45b5da56b8194794317752613,0x6ae9d715703758e3d4c4770b1567b5ce22a36b16d61b175e6ed5b75f6aadd570df1f50d5dc33760ed66607761bd4337b41157ae3dbfa3586b2d6f7755f07c763357857dcaa7593fce4eb35745bdcedb582b2ce65e778ded563b755c2d540373,0x26afcb143a59d56d54355350b16a5b391107d49db314d523d7355b4526d51ac4d395202e5355113d15052ec073352b26ff9497171852430d315486d6779fc8415a07014c94326efd514,0x2ce4293f53dd2053216f1149059d56293b2defd59c5113c5f93624997356b519558c10cdfd62e52c5428ef034ad76646c07531cbcdc563776454826f3ba88f0f35f3dc72035,
0x18c755bcd696bca559968cc6edc59253f99a56a11cd8c0309f3d5c9772250d5659fbf1572b7cc8cc7365d0ae6d46f3f372d5cd3f8350570bbcc2a40537569b7c495ec0f0857b9cca6572d4f794794c8eb23dcd5cfa70d152d75e335545b3358b3c2157247c938bdcf55635acda9431c542227dd540373,0x35dfca55d890c56699251a9a55efbd575755871d61bf50c84efc57a74e2556042b9b502fdd415e805375126e5c3d0852eb9ca655b0794c648f7352706c34553e974df5d4214e154f77f79552cf551d6dc7145089f758913,0x6324c43f35b251bd0530c13a791751a8bd7904680f59816c98535757ec9d7357bdbe7756bb45254763b18157eb4c2e73558e0c76cb57f44cbb735d290f8fd4fe43e0751a9cf975e06664354f0c61d65d432636d5dbe32923d6e4b9938c33,0x38d3327d3272fcc8bfb3cf93b6b440ad0cc0c49056967a870ef317d305adccbb1b30fc2cdde33a424c15db31aa1cc441b3b1530467cef04c7e6f31a6bccb97332553e95279ccc7607328e6cc225b36c032b45314097ab30a94d4cb9fb30898cc6f9732a9ccc870735f07c4b559ea232065ce0e4c8d67329e0ce774eb94c764b132357cf2e22efcc2e7331da8cc0be330f85ce0fc78dd58404323325a9cc78573110282bfbcd12688b4,0x1f9dcc781f31bb1cc862c3fcc600dcbcf384c30b6881531087d744cb1ab491e357a82927332b7ccb60f3274fcf864e8a1a22cc874f34d5a706a471a6cd73c28e6cc225b36c0161b30957cc304303dad6cd4c7a2fd2cc8ccb2c9559ad64e982e0899731e0741b4115328acc94f332b25ccc8eb30f50cc28f31b950d66ce264cc34dac8dd3e5d785110285e112688b4,0x7c9b0a48d63aab28e1d40c40f5b5257fc371b56a74c4957f5b1d47d6a642baf57500c951757c2cc23c3556fac73f758fa6ccbcb56123c28ef53f1dbd5db51ab6d5669b08dcd78c4739f59882c9af3588cbcba0f50d65c0faf59321c95775175224cd5432b3,
0x9b8f2c525d7d9e548b7b0d09d6284e9468630bc0d469b3047cd505435575903fca67b58d5091dd54d271abfd60fa3243dd4a7b70ad531cacbd55777b20b9d6fb6454a8dfaad532da1526992951ab1c316752265fb942e6f3,0x14448b735090ac815660b1d9fd579071c8ad6630726ced5c4d3252ed4a6cf2035d42ffbb09593ccc962b52641c9f558e431ed3d48b47ae50a05c0d2b50454ce148e9fbe52d44c9cf7525c3cb9550884eb52065ce5bb725ffd45d4893355f07c25ff5,0xa0932ff1cca90f329b3cc163f3338302310cc72ff31032c2b17cc908730b77ced14c74b339986f97367938d531b2acc2feb3dc886d331a6bcc36bf3e0d3e1931cdac6d0b5283ecc85e731407a1adacc2eab340b440898cecb4dac0b9cccb8678726f19bfd5704e88c9fff30a3ecc87df30d30cc2b873d2880bf32b25cc432f32415cde603cecc14479844d1c549325aacf58237f08dedcb4,0x261572aafd5f0d72954d5552b1b2ad4c84310dbd5d09fb70f3dc3a73903103d6d4ec43713574eec94cf57695c9b6b5903fca67752d36c3cb352551a1bd5684944f57b92915d65e632610d552c71b06d62e272bfbd472030b65c0f53965c3d725fcd5a0672282d544033,0x388ba0521dbc71c750daddf15558cf04afd7064e1469e76e555d2d3f9f5c552d95ee9b63757d0d609bb55724283354212cd3d4afcb0654d3cea1403f37960dd651f52412c329355c1ac214a02f0b6cd40c873,0x5237cddc4cb6018bcf680c1502734316e833503f43f6d30d53ce98dce60e3cd8aa907e4d3caf3cdd3c5133a9357e8cd42f01396535494cc32f613a7d3be530ba7cd7dbb3ab9124d464b31a9373539c139cd332990318d24eea4c40df36bb1d4f2f4deb4c33ef3d99379130913222ad4d7d0b3efd3a413ca816673d3bfcd2321130b4ccd6dd3343d30888949d4d85d620b35c15ccc42412cd52cf3309fcc2820134fbeccb4,
0xf49d15205cc151f56795368a53e641537d84d555d14d54e19c0547575d515ed5e3565b7543d2d3fd4a641948949d4d85d4dcf0423d7bc94ab14614e80214e,0x91dca55bad0055740bd55d4fd4ec350690117d6d85bd4d5cd6db55a9353c1aeed40548d7b55bebc6a544d427f355a22d5989310034ad65a77598fd700345552d330c92c8054080f15e95,0xe85fe553452e50e127951f56795368a53e641537d84d57a35d888f56157c3ff350cf1fc555e3565b753650a57e105cf54c54e2de8955a63502ed6b14614e80214e,0xdd5a0154818576d7d608b576cfd5f1357e80d7b556d7f9f952a43d3149ef7e7d54eb7ec15f9b75cd3d624cb5b3fd5bf87bb55108a150a981d5524dc894a603c858091955393165ab589172239eba55b3871455e0bd8a55ea,0x5842cdca5987cc2f4eb84d8b8b3b8539553058ecc304feecd6a21535001cdc474aa61c2189a30fb6cd59ef3cc935d535f45cc6c4d5f9f35e56cc102f39d53fd13dad31bcfcd5c4d373f37b53428320d28ccce141a85620ce834c38db3be1366936412a4d8e5eb1ccd94cab4e804d8f8f35776cc2fbb31e1686736397cdb255facd7b4f1a32158b7332d6cd1ab035e9362139901457abcc744e6c690cc400596ad6245e6a03358cb4,0x5f7dd4c435845e4553350859a0d552ec2cb0135359125c41d76d6345b5ce0d571df0cbad47449355ad135a9503ccc057f51bd0c72d5b6c71df4d65a772649d6b45a14f0d71d65ee08aaeb95d4e]
private def vertexBook : Array Nat := #[
0x2c42b800c2c601a2ba07a28,0x30e0c231836e0562ba30228,0x51451226624c24ec225062e,0x4fa018c222662b824e51432,0x3182c406c00c2ba07a31a2e,0x6e3282ae00207c31c06430,
0x127025a24d0144981fa24e2c,0x50624cd3654e4ee5502a422,0x37030206e31806c00c31a2a,0x1a3182c406c3262ba07a30,0x24f48bc0937102e45dc94f013a151a1f848a1101b25242044093cb876af8a4f9bfc029ca2325e910688d81a80097,0x2f8c4cb096715d02c5c55e09c1132206dc0150997031a060401bfa1ca103747f1f2f3bd46f394968280d81a80091,
0x75e603e002c03020aa00a90aab13082a348ca8ab223204a488b5d70e6e1a360b21e723d2761e417a629a2720008b,0x50601824e24c2662b851430,0x36e30e05406c30231a06e22,0x2b850626624c2c65144fa32,0x31807800c06c3262ba07a2a,0xc0782ba32631a07a01a28,
0x51250624c0184fa2c601a22,0x345760af31338063055e0af2000c00f001b0ac3157a265c4b6812e85f2de6e0f2bb3906398ad9962d69548007f,0xe1c1ccbc07c02f40094150b998050600a9cb6941860d00aa0093d115ebd3a0043bab31aa658c8a39348b21a8008d,0x25b001b0be315840a24141800602662af45f5096d12ce049c006b5b883e8e46bbaa64b9c58b6c5535006a0480083,0x51224c00c2c62ba24e01a2e,0x5505142504fa24c1ee24e2a,
0xc082a205654e24c4fa2a432,0x24c0184fa2c62ba24e01a2a,0x2a20544fa5502ba24e2a42a,0x3643700b80582f604a0aa32,0xe0622ae3102bc0040642e,0xc230205437030e00c06c2c,
0x54e302c0850605455024e32,0x54e2b82a20544fa2ba2a422,0x10cd06c0c205430204a0b630,0xc0544fa5502ba24e2a42a,0x24c2b82ba2a250655024e2e,0x2c400c24c0182c601a5142c,
0x7801800c2ba31a07a01a2a,0x1016d6b0830cb01506d02228,0x126295d2b90140552642a422,0x108301405406c06f06c0b632,0x21204cc01640566063801e8006157800d84b6899d0326064c0000faca2db02ae01e640e0e2b54d393ecf0028007d,0xacc0000abd17c82c600ae800c15ce27084b08998031c00a8030c0b005c36a5f820e1ae6d7ad2322bae598c80087,
0x2bb08d08ae7031827080030991132c05700308b181316063401bfabeabd8bad398235bca68b8cdbb548e81a80087,0x5654e2b80542ba4fa2a428,0x54e00c2ba4fa5500562a42a,0xc822c406c00c2c601a07a2e,0xc26624c2c62ba51424e28,0x1807800c3262ba31a07a28,
0x30e50624c2a23025502a432,0x5790966133806304b6815d032622,0x1077014e1edc8d74dcb01630,0x1a31c0582ae3643100b632,0x12712b82a224d06c1ef0162e,0x4a651424c1ec4b249a25a32,
0x20d4030805b8158017041a08361308217c40511901316468802aad1ae83ade6bb140d9c02eab094a649e00a00087,0x24f2ba2a72702a21ee5502a,0x4e9c26896d12da00300968a8e22e24a7840b812605062f9049c02864d93666100ebb3d2773b6ea998dea3c00093,0x2c5c015898b234425984dd818c157826440308ae8132e06e00aef780499278789e86ebd0f9b8c9584a8f03280091,0x542ba36e0c200c31a37022,0xc19dcccb99870d6e71dc23bac362c60545383b96d631ebb9c1542db4e330c2bd3603e8b86b1d6b233ec881c80099,
0x54e24c50630e24e05630222,0x54e00c2a25060562ba55022,0x4c88abc02a20a0c5438ae8055030,0x33c2f40a80483562f60aa22,0x3482e82f63020aa0560b62c,0x3482f433c0483562f60aa2e,
0x1e38477106e7500ae39a3031a28,0x107709101406c06f01600c28,0x340c9896d02b800f0579899612d82bc80c9003612ce2bb40c68133c59392e395ebaae4378bce2b605693880089,0x20bf4179708ee14c006093712641c,0x5064fa24e2c62ba26601a2c,0x607096602a20a0c5438abd05502e,
0x18416f39a3157a2c5c0dc0abc132206300030ae8132e063402de3226bcb52b783ef49e6aea80952480e80e80093,0x54e00c2a230e24e2ba55022,0x2a20b80562a60c204a30222,0x54813e8abc17ae2f90546899102a2061c1418a8715642ba01544b91ab42f6562eab91aee539a5a36c5581c8008b,0x2ba49a2a625005825c55030,0x1e3883102e212202bb847811028,
0x30e30254e00c2a22ba55028,0xe14c1418a94258e2f8c4b3800c12d825b001b018d02c62bb400079b98dbb02be262e10e6b918ad63564e80280061,0x16225c031ae1cdcea01b2708e1c,0x27401a28d28927d2640262c,0x30e50601a25a2743024fa28,0x5484c2098b12ba70748cbb87202a22028546898b12ba4658949431a05925ed7af4993cef49aa5985c0d83880077,
0xc2c64fa01a2c45065142a,0x144b68848108c00d8006099c12cc469c8b88841102e265c01ed08648735ee2b846baa2af9b236ad41a90c00075,0xe1c5c3e880a80f8e1dc432bf2b80a0bd0603e119570e50209773f9aeab48b45a2dcaa930238b6ed0649e10280087,0x1085c08e006e2121c23405280ae22,0x38703d0c0e66000b640513e4a19cb0f3e6306700c382ac4e3c67b14015449a662b00eac3feb83e2253966ba501a21c8008d,0x534708b814d1d16ba000c042414c79045c4b37242d0412c232a006129b9be832be292e1a1cddbf8b9bc06a3b46337c80083,
0xe7f9d8f3163733ce721833aee7612ee1c578b30685e2e9c35cea3fa24269b21da94c0bdcf90881584ace83880099,0x4b1c000116b12ce2ac80c08abd151a0a2813f000715880a0c00640b005c3225b1549c8ead7ad8312b6e698680085,0x7b3f40fc1e845777cbcba3d9f9c7a4f626316301419c838865c4c5801541ba70f8326ca06c749eaa639a153565ba1c80089,0x7800c31806c3262ba07a2a,0x101400c26726326e24f02232,0x1831800c0c23702ba05628,
0x102200d08f08207a06e01a30,0x60709660506054455e8a8705502e,0x2658405803c12cc26704b608171014259c8d411a2007a00dc006bab32e33e27b2e46dab0d8b7e1e00ec230600087,0x2c401831a06e01a2ba07a2a,0x2c42665060182ba51424e30,0x211c0b1899c03240630579899612d805880030aed12da057401ee7b36330be2ea7cb22c62d1821e1444cb2e00097,
0x3622f40a800c3562ba06e22,0x24c0185122c624e26601a28,0x2b82c40182c601a2ba07a28,0x31806c0782c601a2ba07a28,0x55e0991050605445740a87055030,0x19d65396e75a0eb0c0ae028972e6e5b40b1815d708ee5d0006b0a3e9a3fefe992e70aeaa954d40629b00480065,
0x588099813a7594eb0dc2982890506e5b40b1815d708ee5d0006b5ace8283efe3e467b9a2a354d40629b00480095,0x3182c406c0183262ba07a28,0x106c06c0c30150cd01605630,0xabedc8e1eb1cd74acad6a2a,0x30e50600c2a23024fa2a428,0x36e0c206c2ba3020560b628,
0xc7631800c0c237031a05628,0x6e05829830306c04a05422,0x40848b992371264204494f083b1adc45c43ed8126202a450894975b747f02a8d3ec8e8d478898e685297068800a1,0x4984c8917115d000d80ae8abc151a05880ae0bea17c80a28006e62d6f8364e2132b89daedbb25bb6a0fa048009d,0x5125144fa54e24c5501ee32,0x6c05431a3023702ba06e2c,
0x1cb7027d7352e674006028972e628,0x2c406c01831a2c606e3262a,0xc200c3702ba06e30231a2c,0xae3016ad501488adcad822c,0x570cc0592bb06c04a0542a,0x20d08cb1014208c202c949106f1d7c45c437210401316219802dc9b64f43c88ca68f78e0f8888153560f00e80073,
0x62a3b10162a4c94f081725241c,0x55c3640045a630404e04a28,0x2b830230e00c0545503702e,0x106d800c72dc205c405b97382fc1c,0x2b806c05430e2ba06e3022c,0x5062665120182c624e4fa30,
0x5062662ba01a25a24e2c62c,0x126f017023015265270d6a2e,0x32431807806c2c62ba01a1c,0x55024e30e00c05424c2a22c,0xac02d89c1006c2af05760b17132c2598574018d037005740c08120efb98ab42daf72e8782564e83c0cb3480065,0x6129e2524202c5498817150e1c,
0x101405706b0ca06d07706c32,0xc0542ba30231a37006e2a,0x50624c26605425a27401a28,0x2ba30e5502a24fa0560542e,0x46905628a8f007025884c9896915ec2b004b70031000406200af379745382e503e879bdc958c4aa3224611680089,0x3240183262ba06e31a07a2c,
0x2b807800c3262ba01a07a28,0x2bb001b803d133a46840ae82b315d8061c55e003616302af40007e3481392e3e91240bfa35ab0e2a7c9c8028006d,0x25980c60aed1586006401e8aec157826440c38036163006e00aea8a9a5ea76d1a4e3e3b0a99d6a2b7e47312000a9,0x2c84fc0623122b000401030,0x2c407806c2ba07a06e01a2c,0x32400c2b806c2c607a32622,
0xc200c3702ba06e31a3022c,0x2ba32400c0182c606e3262e,0x562a22ba0542b83020c22e,0x101436e06c05431a3020b628,0x3263242b801806c31a07a2e,0xc2b824c0543024fa2a42e,
0x3262b832406c0182c631a2e,0x262c402403c32633e04a28,0x6c3242b801831a2c607a22,0x12730232b926f26527c04a2a,0x6c3242b801831a2c607a22,0xd3607d125846a4c01392be004a22,
0x33032406c01831a2c607a2e,0x36e2b806c05431a3020b622,0x3263242b801831a2c607a2e,0x2b830e00c37006e0b605628,0x2a42dc2f405409e0b604a2a,0x7a00c31a2c62ba32601a28,
0x26624c1ea00a5062a21ee22,0x6c0783262ba07a01a06e2c,0x6c01800c2c62ba32601a2c,0x4fa2b854e05424c3022a422,0x3242b806c01831a2c607a22,0x30e0c205431a2ba05606e28,
0x2a02b854e05424c3022a428,0x1263022d7501526efc4d6a32,0x2b836e30e00c0c22ba06e28,0x24e2b849854e4fa2a425a2c,0xb706d12c2a43020b80c228,0xc082b824c0543024fa2a422,
0xc2662c42ba24e51401a2e,0x540c231a3702ba06e0b62a,0x6c9bd0170140540b70762e,0x59685d048572dc02eaad612,0x6e06c06301506d0220b62c,0x6c0c200c2ba30206e0b62a,
0x10cf08f0160b7014dd70762e,0x8e6117100c220d44cb916b00b622,0x1804de005b0370015056d8b1173f02b9c01b0abd132e27c80f405ad40723ee41603e27439b98da352d33268009f,0x6e07c0b80c20782ba31a2a,0x2c432406c0182ba31a07a30,0x120f1af20326e19a1ee25a24,
0x3182c407801831a2ba06e28,0x7801832631a2ba06e01a2c,0xc06c0182ba07a06e01a28,0x31a36e2b806c0543020b622,0x10182a4abd01487edd6d6a1e,0x4fc31c2ae55c3040b80042e,
0xb60c306c00c05507630232,0x32406c2c632607a06e01a2a,0x7801800c32607a06e01a28,0x25a27422c1e413a0f20aa12,0x182665142ba4fa01a25a28,0x55000c54e24c0542a404a30,
0xce31807a00a36e31a06c30,0x1807800c3262ba31a07a28,0xc24c2a22ba3025502a428,0x30236e5660c230e31831a2c,0x54e30e2b82a224c3022a428,0x5637004a05805436430228,
0x55c34caaa05836836400434,0x54813b8a8225782ac86071412181c2aac141802418042b6c093879b411bfc170fc430fef23aa6417ad801a80093,0x4af04ae1262256c4aec4981014232a1f6c09302a72080262c0a97faac1c9fa1f328743e426998eb0565521e00093,0x2a224cd36c0854e50624e2c,0xc22b830e31800c0542ba2c,0x4b32b8b15ce0a9c093098b02a430,
0x10852bd272d6ad6f01800422,0x2ae55c3680580043643022e,0x4058966024c45c44988a94253028,0x58cbad0238e469e0d2c17e15e41c,0x51426601824c4fa24e2ba2c,0xc2250600c2b824c2c625a2a,
0xac03e35603c2f404a33e2a,0x18e69e4381983e61ee4a628,0xabedd6dccabcd7487ed6a2a,0x31806c2c407801831a2c630,0x55e0bea12cc04981418a9402ba28,0x32631a07a06e2c62ba01a1c,
0x1eb2030152651af26e1ee2e,0x1ea1ec1f84fa24c5121ee2c,0x5606c9bc0540b70150762e,0x4fa0582a526424d06c30222,0x24e0948880a024e25b00060a9322e204cc4988967150e45e094c0fafa6c308f9b8433bd22b09898b6a5525c00071,0x24e4fa2a65524fc2501ee2c,
0x265c0308187162e2af04e08966036e00a857689670370057402dcab8e35afeec9eca809c3183898a5ec494c80063,0x2ae5144982b85503700562e,0x2b806c2c607a06e32601a2c,0x12b926526301706ad6b06c2a,0x36e3182b806c3020b605622,0x4a00c0c204830e3020b628,
0x6c00c32631a2c607a06e2c,0x50800e4fc2c825c00401030,0x1a3182b806c2ba32606e2e,0x2500023045522a64fc2a42e,0x127000c26726302224e25a32,0x3022a22a60560b80c204a22,
0xc7631800c0c237031a05628,0x7800c3262c62ba06e07a28,0x2c407800c3262ba07a06e28,0x50600c24c3025500562a428,0x101502f08e00c06d02309028,0x101701502f26326f022d6a2c,
0x542a40b654e04830e0562c,0x260cee500c5084e4600428,0x2af4006028305122b085f48be312d82a34099896702c6057413eda386ec9bcfb3f67e3cc7609e92a2e0823a00077,0xc8201832400c2ba06e01a32,0x7a32406c01832631a01a30,0x54e50600c2a25504fa05628,
0x3242b82c40782ba07a06e22,0xc24c2a45062ba24e25a2e,0x3022ba0b62a42f637005620,0xf234c03e34809204a0aa28,0x54e2b824c2a22ba3022a422,0x31806cc760540c230231a2e,
0x12ba0563020b82a255004a2c,0x4ce080a234200304cb9178109030,0x2c601a31806c2ba32607a28,0x576815d157825984cb8061131630,0x30e00c3182b806e3703022a,0x32400c2b801831a07a32622,
0x7800d02f01502206d0902e,0x2b831a01a00c3262c606e28,0x1773b9c975960aa1cb6bac401ee36,0x4c3001e02a205e85678c0200aa28,0x2d02b827224c2d22ba02628,0x9c33c2e80a80542f60b628,
0x2e809c1443aa4522060fe28,0x3204a02434a33231a0261e,0x9c0a833c2f43562f60aa2e,0x2722d02b82ea2d22ba02628,0x34832c2ba0623103000a828,0x2f404805434a3560aa0b628,
0x546824c70fa06e00ae396d055030,0x101401908207b02206f01632,0x1265271014d74d6b02307630,0x24c01a25a25d2652701fa2e,0x36e05430e2ba0b631a30230,0x126f271022d7501424c01830,
0xe13401f39a9007a00f040e896d812a0030420b883708d015dc3eda9af3e80f238b81a97d28cbd318c9348e4000a9,0x4a3081f8930257825708c7929115562644012116b024e20d849c7cde2475de659f97f1c5729a01642d0cc360009b,0x25c2c62ae0024fc2bc51434,0x2662b824c2ba01a24e51432,0x7831800c32601a31a07a2a,0x934541027704982e9c06300fc04440a0c5be8a2d150e2eb407e8456a669b83fdac68d9f655745bd655640a00093,
0x33c3482e82f40560b60aa1c,0x8d08847101446a035d116b10222a,0x4cb0b171322061c4cb818d030222,0x4b60abc151a0a0c5618a94051430,0xc600061630262c4cb818d030228,0x7e8a8d152804cc1418be405142e,
0x405384780b10145cb98932102230,0x31830e2ba0b636e06c05430,0x5f18152000c262c0a88991030230,0xc08997031a262c0ab805c005432,0xa811606cdc82f507661032,0x48b525811edd00302099100490e29c940a49b73d2090204f3da8253002af19d77e81b6a80a4b9dd761e42f4691dc0500099,
0x19f590540855bc02f594cc2595936b8156e1195054680a0c08084c3426daf79a345d901c9603d4276c9ac6558e5957e000a9,0x3482e82f40a834a2f60aa30,0x1801a00c26625a06e51428,0xd26f26225b02301601a30,0x21988ca9af6105e46408cb119722cc405036f893115641ad40a9079db449b15e07b3cdcf701aa6d1660840f000a3,0x2af013e828a1a74101055f156f15ce2ac40030283157a2a1c5747c11d0794d638d80fcf339da0655785b15300089,
0x1418a9317d42f8c0998967051428,0xaa0a833c2f40483562f622,0x33c648c832bc32495ef9812,0x10ce0b612507837005606e2a,0x12625062a24fa1ee0562a434,0x2c451250600c51401a24e22,
0xc0824c24e00c1582a22a428,0x54ec102a45500542a224e2e,0x4ac502e809c0a82ea35634,0x5062a200c5500562ba2a428,0x6c32400c07806e2ba32628,0x2c400c50601a5142c64fa2a,
0x4fb8543916b17bc29584c88187024e2a4c546896d0514058c13ec305c1a4ed725c36a81d719d414c270e835000a3,0xe665d77b87270900549d77303c5e22054401526dd7588e6745591386614dd803dff2809a6598b5e0741a55f00089,0x102f09071cd68b28d6adca22,0x2b82a20545502ba4fa2a42a,0x6c0c22ba30231a0b606e2c,0x2ba00938beb000e0f6813e8bad12d82a34141815c17d42f900b1d8c1d3fd8b4303c5a5d2775a56e1665d033000a1,
0xc089971630262c4cc0187000c28,0xa92b8b050600a9cce8be413162e,0x1450be315840a0c0998bea12ce30,0x15003615d02bb44b38181031a2a,0x3242b801831801a31a07a22,0xc2c62ba25a5144fa01a28,
0x61c4c8809210d62709c508061237e00904da916b106c20ec02ae69c30291e1bccf699d46a56c164330f005000a7,0x6cb457409c1232c26f04e10865137646fc8b88985106c20ec02ac795a7b85a319666dced775d85a4330f005000a9,0x58b8996132200d8015018d030228,0xd85014dc8ad4dca88ad8228,0x3d009d1e7eb162e4aad3cf9930cc936e129e035d00a0ca630443005f203c051a8c6749e13b5d86dc826717157d350009b,0x24c0184fa2c651401a25a2e,
0x86c8db1a67b0dce3d8ca412,0x6c2f450624c00c2ba2742a,0x4c051e5062b84fa27402628,0x9c5dcad4b1c88ad82dca1e,0x4018c0891018e1e0436003e12c2204c0190811233a267c8d1640c57fd8869599718f052d551692d4d83c000a3,0x31a37036e06c0c22ba30228,
0x471880a895c22e220d041ac051156224c4559002b25782a340036bdb117cf94294b7e4f6731a664d7e59550000a9,0x127f016fd0d69262ad624e28,0x8100dfc12c08a3cb9b5508b884688a62e52ee216981ae895bc101b0543c619c73df33e5a90f1e87d9d424c5f08835000a5,0x41fb20e6208708890005500bd1312c232a001e00a894cc0a8c64b2b041b554d17e55c015883d9aa64d965ed7e5801b00093,0x34833c2e809c3020560b622,0x1ee1f92621fb20e24d27032,
0x105fe02c41807090e1360bcb9447030c04c498c0576df0bb9c49c5387b7fde118c4d1c8bd299ac3292b4441e000a7,0xc24d26f26302327001a22,0x4a013f4059202c204835e1172252424e80010a8822da25a049c610cc7ace136d933e96c57d412d1394881e00093,0x560a82f433c0483562f62e,0x7b3d41110e1c08396017a22238e660f3e60151014185060e41c42cd21971ddfa48950620dd6dde16598d21c5a5554b0008b,0xa82f633c2f40483560aa22,
0x68a9b103c254800d0967002632,0xc328851e03c03e27402632,0x5420a82f433c0482f635628,0x45b40a9005c12c200b0003b8481812060c0938ab8131609f85711e106319f068cc33c1ff1a965165532b09a00095,0xc01a3183262ba2c407a32,0xeb15cceb878050800b1cbab96f02b204b9c27827e733ee5d00af570b85556f30df63d5c9319931b1390d90a0009f,
0x4ad920bc31314f13049b1405081ad49604083520bf10be103fc38721cba3b59c4f0695a5f0085cf6a89f5985a0cc36000b1,0x71b33c638bbb103fc2ee71b941c78cf42e6f6712c30bd04f13082531c39791ed2085a4010f121d2374b121c6917c33000a1,0x4c027427224c2b82d22ba2e,0x24d052b1f0e472d800fc416210908955a00c60498905f8853a7aea1cb7025907611428dff70dca695ac27d6014c350008d,0xc5a409d39aa7352eb29cd23c2772dae118141aeec7588c5a9821bb8054e8db57d9a05dd46c58d2097d1382b00095,0x1a0a80543702ba3480b628,
0x7a483c611e8651704c4ef412990bc470d6396d3d0b9275895b0405240ff5ddeb3cd0a3783f391d1751b25a56c1643a00093,0x1cd881b873a80051c420164002632,0x1b41b98ec81b2f51b38b0c50a0c9280ea8d9aae79aac0808ca8c8fd8eea80ee811aedb7fc567d87b488af345e47859a2a95c5646c00093,0x127c2742ba52201c25850628,0x2392b82341ea0461ee2a22a,0x1ef2662a72bc2501f20042a,
0x62262666c6700465a204a28,0xe195cf6001f034825e04bf019202dc06780bd0b050092009402afcc6f40dbe384d22f4b863588539354c00500071,0x25b0576944805662af05f2099812da00184e08187132e057458c6c82d46c117a17d29463745b762d745212e000a3,0xb60a833c0480aa3562f62e,0x128a27497603202626801a2a,0x348888dc800cb37076d8228,
0x6e3182c407806c2ba01a28,0x3022a254204804a2ea0aa30,0xc2a224c4fa3022ba55028,0x482f434a3023563700aa2e,0x2c400c32606e01a31a07a2c,0xe6aa02c3acb733ce135777387770b4c0f1cb6b9735dd8c5a809698d727fde154c93535482e0dd3198b49c1e000a3,
0x2a405654e2a25502f604a2c,0xc2a24fa24e3022ba5502c,0x2640156941802a22598607099115782ac4015015c15642f900ae92c1721d8e784ff388d173daa665665553000085,0x102f26201a24e25b0232702c,0xe1c1ccc39c2738ee649833a707607805458c782a870e4eb11773c88a60e5bb7b5db3cc906385f558630f10900095,0x4833c2f40a83562f60aa22,
0x4db0009410ca027d1934c2a1c82eb815104c34221890b5417ca0968013e9dd8436c8d784f52c4ac5b0de51d3f4881d000a5,0x54e00c05424c2a24fa55028,0x106a0b63030ca5f703cd8232,0x8425a2594ad434a88ad821e,0x54e05655024e5060543022e,0xc60187000c2c604cb818d03022a,
0x7800c3262ba01a31a07a28,0x469c4cb0af3157825b04ce0966000c2b0c4cb816302ba003401efd9ed0fdb16a8e7281c95c96c06d114284700081,0x26d402a8025105e00ac5fd8978155605444c2017505502b6c0c0db005521d1428ff384e473da954d564c01b00089,0x251007e0a93127029581451291126204cc4050a8712ce45e0006a71aa3b91e7241e7d5b421c995b0411682200095,0x7800c3262ba01a31a07a28,0xe6a5c23015c031a061c5f1828902c40a0c0998abd150e259c006b48e12c4146eddd6f893670875e16c1042200081,
0x5630e3020545502a204a2e,0x4f2bcdb81f2d6a04a00432,0x24d02f26201b26425b27032,0xfcc9f9606b50dbef6b082286b40d16157835d0ebf1d8a24c849c55965401b25ec442c4af264821a45a0b41e00097,0x47f44c5886600c2473038781b8130820bc0150841232c26d402a96863479873fc87079d16a5b22716a5d005000a7,0x5403d28827224d03d01628,
0x26696800d26326f01625a2a,0x178bc08280bce26dc23408100aa30,0x2f409c0a82f63020aa0b628,0x2e82a224c2f630225a05628,0x1cea38a270e40630015015c73fc22,0x20bf012710230148099b96d80ae22,
0x14072a01dcfc599cb0cfb4a8d200649070484de836733a3d8cab4845a4d09bbf91d7b16a8a077ed5b3bc489a1b4450a00065,0x4b32a6b1090202800611a2133a22,0x576896d032600dc55e899d02c628,0x4ae802a126246540a89292106c36,0x938ac2151a003055e8a9402c632,0x4448002a805e896304c4b258102aac232a001e00a894cc0a8c64b2b041b57004e20f2bd9cee93aa64b965eb7e5801a80095,
0x322d02b82722d22ba0262c,0x48f85be8a261698280852b021c024c02885d68a3303f209340819ff7ff3be2757c06ed9921b7113237888158008b,0x1cceb9fe708ce28978bb9c773a836,0x435a1ceb12c20860a41e0264b1319883bc41ae05750055c00640ab804cffb8be1c3ea999dc968c4d083c2a32446116800a3,0x26988d5084a1570264c4b80aea12c40658018800e031005940207bedcafe717ac67969420f6a9497182530e8008d,0x19387ca8392d080318006c218402bc800184b3d21b18019c860641e30576edafdfccc931eaa27b821c46dd172849b1c8008b,
0x60aed032600dc55e899d02c630,0x33c2f42e80480aa0b605628,0x5125062661f824c4fa1ee30,0x51250626649824c1ee25a30,0x2b832406c01831a2c607a22,0x12b92725531af26f2641ee2c,
0x29623855248e54e1ee2a432,0x2ae19a3263e643a4a61ee28,0x2a230e50654e24e4fa2a42a,0x24c04ae126212624a30948c178232a1f6c1539040227820d80a94a0aa1c4bd7d9ed3f1e2265aa14c5c0d81b000ab,0x1824c2ba2c64fa24e25a2e,0x2ba2b83240182c631a07a2e,
0x94f0a87151a0a0c003098b025a32,0x5ef0a8e17680a1052e8a8704fa2a,0xc08991181c00a8574096713842c,0x94f1171024c24dc4b39178025a22,0x5424fc2a25064f02a43022e,0x1800c2c62ba25a24e01a28,
0x1ae835a86e50dccfbedfab06e4232a157878d0ebf208a1c4041b209004b5a9390eb235d22c47b1d0480b8330009b,0x2f8c126012602640f640968163181c2ac4153802a02b82f904b3f75952a52b6a40f0ccde7b99a61db45654400099,0x9acd6cba6e23af87158ed9303c4b78e11936e9c5d5dcec10d78efbff2bcbb5ea39a241cf315708bf25c5d0a0008b,0x150181024c0a9dce40ae804fa2a,0x423899c032400304cb896d031a30,0x3242b806c01831a2c607a22,
0x10152bb0cd017271262d6a2c,0x6206e05805507706c3022c,0x1076dc0dc8dbf06cb1ed6a30,0x31830e30231a2ba05606e2a,0x153802a024c2ba05f20967030228,0x1800c2c62ba07a06e01a28,
0x46a0576099c12cc26700ae000c0018265c5798997000000f40b1d7df4fbec9318b0aaf821b65f51129c9b1b00049,0x4ce015c00182bcc4cb803d02c630,0xf59270d6b26326526e1ee2a,0x1ae8948929225301f888a0893212023f948ca86df10144af4543a08fc5344e0d9e7475b87f1ca6c9a95f96500095,0xd855e096c02c6004c561096605060a240930bea150e2a50006ad1f93481b4c0fa3848d2f8a513855199030007b,0x31800c3020b637031a0562c,
0x3e2962f42dc04a35609e2a,0x1800c32631a2c62ba07a2c,0x6e001b800d708c00ac607015c030e0a0c0a88abd12ce262c54387909419c5088ff65493270af1416518c6c00085,0x10e20a56623c0040ead6a2a,0x31806c3262ba2c401807a28,0x5481ff0bd80304ebb856d899105500a84141802a15582a1c0bdc1946dc8d27d9786a816e7194e2b6c59358800a3,
0x3182b83262c601a31a06e28,0x2c432401832607a2ba31a2a,0xc24d26e01b02225b27028,0x20a740827b561f8602bb96d0d6a2e,0x189f0ceec64d47294f9382cdaae533329398b6ba4b880a0ea8500a87a4d0d03c4bc1d8153f8969f67aaa66323ecd30a000a9,0x2c401831a06e32607a2ba28]
private def groupBook : Array Nat := #[
5517824,100938240,105918976,106180608,1879323136,1884303872,
1884565504,1884566016,1979724288,1979985920,1979986432,1985228800,
10474369536,13796389427,14769467904,14819799603,14868034099,14870065664,
14870065715,34360013312,34364994048,34365243904,34365255680,34365256192,
34460414464,34460664320,34460676096,34460676608,34464871424,34465645056,
34465656832,34465657344,34465907200,34465918976,34465919488,34999382528,
35220894259,35269128755,35271160371,35271225856,35271225907,35539661892,
36238799360,36239049216,36239060992,36239061504,36244029952,36244041728,
36244042240,36244238848,36244292096,36244303872,36244304384,36292538931,
36294570547,36294636083,36311413828,36339450368,36339462144,36339462656,
36339712512,36339724288,36339724800,36342805043,36342870579,36343919684,
36344693248,36344705024,36344705536,36344902195,36344967168,36344967680]
private def groupPages : Array Nat := #[
0x160b0582c160f47a3d0d068341a0d068582c160b0582c160b0582c160b07a3d1e868341a0d068343d1e8f412090d068341a0d068341a,0xb0582c46108848c46058844203108a452211080c4203198582c33198186633030cc70381c0cc2c16198186633030cc2c160b0587a2c,0xb0cc0c380b0586633030582c160d0687a1a0d0f47a0920868343d0d0687a3d048b0582c160b05821108cc2c16030e066160b0cc6606,0x178bc5e43218783c1e0f0783c1e178bc5e2f178bc5e2f178bc5e2f178bc5e3a178bc861e0f0783c2f178bc5e1a0d068342c160844216,0xf0e8341a160842c33030180c060b0cc0c160b058341a1e8f412091e868343d1e824122c160b0582c178bc5e2f178e8743a1d0e85e2f,0x285028140a0442426130984c361b0d86231030182c161e8247a09160b0582f178e8742f1790c3c1e0f0785e2f178bc5e2f0d068581e,
0xa050763b1d8ec762a150a8763b0c060302a150a8542a1508c4c30180c028141311088120f87c0430180c06030180d860140a0506030,0x1f830481b1684c26041211c50220685c680f1a0d00e000b8944a40080f84a1b098b408251f0f8200a0086c6a351a8705444130c06030,0x138dc6807200407c0a0d86c5a3e0506c6a36228a8482d1684c260418060601f0f8506005130fc30441307c2830028a876180c0603008,0xa0d01c140c0503e02150c8321d0c0b45a04180c05642170b8722b158806432190c82a151e0f0783c158ac78190c864322b158ac6a1b]
private def slotBook : Array Nat := #[
0,0,0,0x602c14090401c0c050200c0401000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x1d00072381b8006c351a0cc6431180bc5c2d160ac54291409c4c251208c44211007c3c1d0e06c34190c05c2c150a04c24110803c1c0d,0x2d000b2582b958aa5429948a2002813c9c4d2612c94492411c0000001188a4421800840020800803f000f8003d1e000003b000000000,
0x1e40078001dcec003a9d0000000000e672389c0de6e001b4006c359a8d200001a0ce6600194006431800c4613017cbc5d00170005b,0x4a00000930024922900023d1c8d00001180045a2800894421d0c854220c000041205007f3f1f40000001f00000001ec007a000000000,0x57ab95aac55aa952a85380000a60000000a50029000a30028800a15000000004f8013c9d00000009c0026c009a0026530000025d2c95,0x6b35400d469b48000000001a2d067b399acc65b2992c863b198ac461b0982c05faf97abc5dae972b85bad96ab459ac962b0,0x760000000003add4e97439c00000039800e500001c80071b89c2e06fb7800dd6e36db4d900000000000001b0000000000006b8000000,0x1e80000000000079bc9e2000000000000000000f00000000ef003b800000000000ed,
0x7c3ddecf5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x11087c3a1b0c8580000008542400008441e0d058240e0501803fdfcfd7e3edf4f9,0,0,0,0,
0,0,0,0,0,0,
0,0,0,0x48a43208fc7a3b1c0000000000000000000000000000000000008dc6a33188bc5a2b1489c480000000000111000000000000000000,0x4e801399c4dc01369a800013499cca6200984bc0000004b8012d964ac0000004aa53280049e4c00004964923,0xa55269147000028d45a250e840000506813f000027d3d9e0000000000000000000027600000000000000000000000000000,
0x2ac00000000155aa0000000a9d480151a853c0000000000000005380000000000000000000000005340000005329600000000000,0x5b6d80000002d76ab4da00000b3d98016500592c76200000016100002c000afd7aba00ae56c0000ad566b0000055c0000000000000,0x2fe0000000000000000017e000000000005f6f97bbd000017900002f177005d80175005d0017300002e571000000000b85bedc00,0x32b94000032792c88000000c80031e0000000018e000000000006371800c58031589c40000187c361708000060f0400006040180,0x1a0000000000000033e0000678019d00673379acc8033000cb8000196,0x34200000000000,
0xd600356000000000000000000000000001aad4ea001a7000000000000000000d300000000000000000069749a3000000000006880000,0x36200000000000000000000d800001af0000001ae000035a00000000000000000000000000000,0,0xdf6f400000000001bcddeeb73b8dbedb6bb4d98000000000000000000000000000000000000000000d90000000000000000000000000,0x757a800e9f4ba200e80039e000073b9a000000399cbe500000000000000000000000000000393c80071f8dc5e270f85c1e000001bf,0x7800000eff7bbbdcedf6801d9ec75fac00]
private def packed (p : Array Nat) (w i : Nat) := (p[i/48]?.getD 0 >>> (w*(i%48)))%2^w
def slot (i : Nat) := packed slotBook 9 i
def live (i : Nat) := slot i != 0
def groupAt (i : Nat) := groupBook[packed groupPages 9 ((slot i)-1)]?.getD 0
private def unpackMask (word : Nat) : Nat × Nat :=
  if word%2=0 then (packed maskBook 16 ((word>>>1)%128),8)
  else if word%4=1 then (packed maskBook 16 (128+(word>>>2)%1024),12) else ((word>>>2)%65536,18)
private def wordList : Nat → Nat → List Nat × Nat
  | 0,_ => ([],0)
  | k+1,w =>
    let (c,n) := unpackMask w
    let (s,b) := wordList k (w>>>n)
    (c::s,b+n)
private def lines : Nat → Nat → List (List Nat)
  | 0,_ => []
  | k+1,b =>
    if b%2=0 then
      let w := listBook[(b>>>1)%512]?.getD 0
      (wordList (w%8) (w>>>3)).1 :: lines k (b>>>10)
    else
      let (s,n) := wordList ((b>>>1)%8) (b>>>4)
      s :: lines k (b>>>(4+n))
def payload (i : Nat) :=
  let j := slot i-1
  let z := vertexBook[j]?.getD 0
  let prod := z%2==1
  let n := if prod then 15 else 8
  let bits := if prod then (z>>>9)%2^150 else 0
  let vec := z>>>(9+(if prod then 150 else 0))
  let g := TailCodec420.groups (groupAt i)
  let w := TailCodec420.width g
  let vs := (TailCodec420.digits (n-1) w vec).map fun k => TailCodec420.fieldVec g k 0
  let v := vs.foldr (fun x y => (x ||| y) <<< 54) 0
  (lines ((z>>>1)%256) (tapeBook[j]?.getD 0),v,bits,prod)
end FiniteModuli.DistinctCliques420
end

section
namespace FiniteModuli.DistinctCliques420
def quick (i : Nat) :=
  let (rows,vertices,bits,prod) := payload i
  Truth420.directCheck (Base420.distinctRow i) (groupAt i) rows vertices bits prod &&
    Radius420.links (Base420.distinctRow i) (groupAt i)
end FiniteModuli.DistinctCliques420
end

section
namespace FiniteModuli.DistinctCliques420
private def bounds : Array Nat := #[0x1c6388708e01be3786e8dc1b63686c8d81ae3586a8d41a6348688d019e338668cc196328648c818e318628c4186308608c017e2f85e8bc1762e85c8b816e2d85a800,0x24e498929242444808f91d23846c8d11923045c8b1152264488891021e4388690c2164288310520840c808ff1fa3f07d0f81ee3d0778ed1d83ac748e81ce398728e4,0x2f05d8ba9742e25bcb716c2d65a8b49682ce598b19622c2580af95e2b4558aa14e298528a494728c504a013f27c4f49e13a2704dc9b1352644c49812e2584ac94928,0x3806fcdf1bd3786ecdd1b93706dcdb1b53686ccd91b13606bcd71ad3586acd51a935069cd21a033c670cd19832e64cc8990318628c418630a608c09802fe5f0bd179,0x4388610b21041e82904a0840e819012003fa7ecfd1f93f07dcfb1f43e67c8f89f03d278ced9da3b075ceb1d13a073ce71cd39872ce51c939071ce31c538870ce11c1,0xa794ee9d539a7149e93525a4948e91521a4147e8f518518a2d45289510a1d41a824fe9f93ea7c4f69e93ca784ee9d93aa744e69c938a704de9b936a6c45a89d13225,0xb7f6fadb5aab4d696cdd9ab33662cad94b2764ac8d8eb1b632c4d88b0f5f6b3564ac758ab055fab956ead559aaf55aa9550a9f53aa5549a9151aa2d42a835029f53d,0xc618b71261ec3b8730de18c2b85309610c1d83304e08c0780b00dfebfb7e6fc5f7bed7cef95f0bdd7b6f65e8bcb78ef15e1bbf77aedddabb375ae6dc8b8f70ee15c0,0xe0fc13806fdddfbb7706dfdbdb7369ecad93b2361695cf19c73766ccd59a734667ccb98f3065dcb99672c657ca794726646c8b90f20e40c7f8f31de3ac738db1ae32,0xf7deefdd7b9f71edfdb7b4f67ecbd8faef5beafd57a9f4fe97d17a1f3be73cdf8df19e2bc4f88f0fe1bc2f84f07e03bff7eef1ddfbb775ee9dcfb9771ee1dbfadf11,0x7c0]
def edge (k : Nat) := (bounds[k/48]?.getD 0 >>> (11*(k%48)))%2048
def goodRange (a b : Nat) : Prop := ∀ i, a ≤ i → i < b → live i=true → quick i=true
def tested (a : Nat) : Nat → Bool
  | 0 => true
  | n+1 => tested a n && (!live (a+n) || quick (a+n))
def item (k : Nat) := tested (edge k) (edge (k+1)-edge k)=true
instance (k : Nat) : Decidable (item k) := by unfold item; infer_instance
theorem item_range {k : Nat} (ok : item k) : goodRange (edge k) (edge (k+1)) := by
  intro i lo hi h
  have go (a n : Nat) (q : tested a n=true) (lo : a ≤ i) (hi : i < a+n) : quick i=true := by
    induction n with
    | zero => omega
    | succ n ih =>
      have both : tested a n=true ∧ (!live (a+n) || quick (a+n))=true := by
        simpa only [tested,Bool.and_eq_true] using q
      by_cases e : i=a+n
      · subst i;simpa [h] using both.2
      · exact ih both.1 (by omega)
  exact go _ _ ok lo (by omega)
theorem gjoin {a b c : Nat} (x : goodRange a b) (y : goodRange b c) : goodRange a c := by
  intro i lo hi h
  by_cases m : i < b
  · exact x i lo m h
  · exact y i (by omega) hi h
theorem subgroup (s n : Nat) (hs : ∀ j : Fin n,item (s+j.val)) : goodRange (edge s) (edge (s+n)) := by
  induction n with
  | zero => intro i lo hi; simp only [Nat.add_zero] at hi;omega
  | succ n ih => exact gjoin (ih fun j => hs j.castSucc) (item_range (hs (Fin.last n)))
def tile (s : Nat)
    (h : ∀ j : Fin 2,item (s+j.val) := by
      set_option maxRecDepth 30000 in
        set_option maxHeartbeats 0 in
          (intro j; fin_cases j <;> decide +kernel)) :
    PLift (goodRange (edge s) (edge (s+2))) := ⟨subgroup s 2 h⟩
theorem physical_of_quick {i : Nat} (ok : quick i=true) {A : Finset (ZMod 420)} (cube : CubeCRT.Cubes A)
    (P : Fin 9 → ZMod 420) (inj : Function.Injective P) (inside : ∀ j,P j∈A)
    (coord : ∀ j,(P j).val%30=DistinctLift420.baseAt (Base420.distinctRow i) j)
    (non : ∀ j k,j≠k → ¬IsUnit (P j-P k)) : False := by
  unfold quick at ok
  generalize heq : payload i = d at ok
  obtain ⟨rows,vv,bs,p⟩ := d
  obtain ⟨h,groups⟩ := (show _ ∧ _ by simpa only [Bool.and_eq_true] using ok)
  exact Truth420.direct_no_lift rows vv bs p h cube P inj inside
    (fun j => congrArg Int.ofNat (coord j)) (fun j => Parity420.proj7 (P j))
    (Radius420.assignment P coord non groups)
end FiniteModuli.DistinctCliques420
end

section
namespace FiniteModuli.DistinctCliques420
private def oct (s : Nat)
    (h : ∀ j : Fin 8,item (s+j.val) := by
      set_option maxRecDepth 30000 in
        set_option maxHeartbeats 0 in
          (intro j; fin_cases j <;> decide +kernel)) :
    PLift (goodRange (edge s) (edge (s+8))) := ⟨subgroup s 8 h⟩
private def region0 := oct 0
private def region8 := oct 8
private def region16 := oct 16
private def region24 := oct 24
private def region32 := oct 32
private def region40 := oct 40
private def region48 := oct 48
private def region56 := oct 56
private def region64 := oct 64
private def region72 := oct 72
private def region80 := oct 80
private def region88 := oct 88
private def region96 := oct 96
private def region104 := oct 104
private def region112 := oct 112
private def region120 := oct 120
private def region128 := oct 128
private def region136 := oct 136
private def region144 := oct 144
private def region152 := oct 152
private def region160 := oct 160
private def region168 := oct 168
private def region176 := oct 176
private def region184 := oct 184
private def region192 := oct 192
private def region200 := oct 200
private def region208 := oct 208
private def region216 := oct 216
private def region224 := oct 224
private def region232 := oct 232
private def region240 := oct 240
private def region248 := oct 248
private def region256 := oct 256
private def region264 := oct 264
private def region272 := oct 272
private def region280 := oct 280
private def region288 := oct 288
private def region296 := oct 296
private def region304 := oct 304
private def region312 := oct 312
private def region320 := oct 320
private def region328 := oct 328
private def region336 := oct 336
private def region344 := oct 344
private def region352 := oct 352
private def region360 := oct 360
private def region368 := oct 368
private def region376 := oct 376
private def region384 := oct 384
private def region392 := oct 392
private def region400 := oct 400
private def region408 := oct 408
private def region416 := oct 416
private def region424 := oct 424
private def region432 := oct 432
private def region440 := oct 440
private def region448 := oct 448
private def region456 := oct 456
private def region464 := oct 464
private def region472 := oct 472
theorem complete_cliques : goodRange 0 1984 := (gjoin (gjoin (gjoin (gjoin (gjoin region0.down (gjoin region8.down region16.down)) (gjoin (gjoin region24.down region32.down) (gjoin region40.down region48.down))) (gjoin (gjoin (gjoin region56.down region64.down) (gjoin region72.down region80.down)) (gjoin (gjoin region88.down region96.down) (gjoin region104.down region112.down)))) (gjoin (gjoin (gjoin region120.down (gjoin region128.down region136.down)) (gjoin (gjoin region144.down region152.down) (gjoin region160.down region168.down))) (gjoin (gjoin (gjoin region176.down region184.down) (gjoin region192.down region200.down)) (gjoin (gjoin region208.down region216.down) (gjoin region224.down region232.down))))) (gjoin (gjoin (gjoin (gjoin region240.down (gjoin region248.down region256.down)) (gjoin (gjoin region264.down region272.down) (gjoin region280.down region288.down))) (gjoin (gjoin (gjoin region296.down region304.down) (gjoin region312.down region320.down)) (gjoin (gjoin region328.down region336.down) (gjoin region344.down region352.down)))) (gjoin (gjoin (gjoin region360.down (gjoin region368.down region376.down)) (gjoin (gjoin region384.down region392.down) (gjoin region400.down region408.down))) (gjoin (gjoin (gjoin region416.down region424.down) (gjoin region432.down region440.down)) (gjoin (gjoin region448.down region456.down) (gjoin region464.down region472.down))))))
end FiniteModuli.DistinctCliques420
end

section
namespace FiniteModuli.DistinctPartition420
open DistinctConstants420 DistinctCliques420
private def exceptional : List Nat := [245,307,308,375,1343,1347,1348,1363,1364,1365,1373,1377,1383,1430,1473,1488,1504,1510,1513,1535,1536,1540,1541,1542,1543,1546,1547,1549,1551,1561,1562,1567,1568,1569,1570,1587,1588,1591,1630,1643,1645,1647,1931,1964,1973]
private def accounted (i : Nat) := applies i || live i || exceptional.contains i
private def Covered (s n : Nat) := ∀ i, s ≤ i → i < s+n → accounted i=true
private theorem finiteCheck {s n : Nat} (h : (List.range' s n).all accounted=true) : Covered s n := by
  intro i lo hi
  exact List.all_eq_true.mp h i (List.mem_range'.mpr ⟨i-s,by omega,by omega⟩)
private theorem stitch {s n m : Nat} (h : Covered s n) (t : Covered (s+n) m) : Covered s (n+m) := by
  intro i lo hi
  by_cases c : i < s+n
  · exact h i lo c
  · exact t i (by omega) (by omega)
private theorem middle {s n : Nat} (a : Covered s n) (b : Covered (s+n) n) : Covered s (n+n) := stitch a b
private def page (s : Nat) (h : Covered s 64 := by
    apply middle (n:=32) <;> exact finiteCheck (by decide +kernel)) :
    PLift (Covered s 64) := ⟨h⟩
private def p0 := page 0
private def p1 := page 64
private def p2 := page 128
private def p3 := page 192
private def p4 := page 256
private def p5 := page 320
private def p6 := page 384
private def p7 := page 448
private def p8 := page 512
private def p9 := page 576
private def p10 := page 640
private def p11 := page 704
private def p12 := page 768
private def p13 := page 832
private def p14 := page 896
private def p15 := page 960
private def p16 := page 1024
private def p17 := page 1088
private def p18 := page 1152
private def p19 := page 1216
private def p20 := page 1280
private def p21 := page 1344
private def p22 := page 1408
private def p23 := page 1472
private def p24 := page 1536
private def p25 := page 1600
private def p26 := page 1664
private def p27 := page 1728
private def p28 := page 1792
private def p29 := page 1856
private def p30 := page 1920
private theorem total : Covered 0 1984 := (stitch (stitch (stitch (stitch p0.down (stitch p1.down p2.down)) (stitch (stitch p3.down p4.down) (stitch p5.down p6.down))) (stitch (stitch (stitch p7.down p8.down) (stitch p9.down p10.down)) (stitch (stitch p11.down p12.down) (stitch p13.down p14.down)))) (stitch (stitch (stitch (stitch p15.down p16.down) (stitch p17.down p18.down)) (stitch (stitch p19.down p20.down) (stitch p21.down p22.down))) (stitch (stitch (stitch p23.down p24.down) (stitch p25.down p26.down)) (stitch (stitch p27.down p28.down) (stitch p29.down p30.down)))))
theorem covers (i : Nat) (hi : i < 1984) :
    applies i=true ∨ live i=true ∨ i∈([245,307,308,375,1343,1347,1348,1363,1364,1365,1373,1377,1383,1430,1473,1488,1504,1510,1513,1535,1536,1540,1541,1542,1543,1546,1547,1549,1551,1561,1562,1567,1568,1569,1570,1587,1588,1591,1630,1643,1645,1647,1931,1964,1973] : List Nat) := by
  have h := total i (Nat.zero_le _) hi
  simp only [accounted,Bool.or_eq_true,List.contains_iff_mem] at h
  rcases h with (a|b)|c
  · exact Or.inl a
  · exact Or.inr (Or.inl b)
  · exact Or.inr (Or.inr c)
end FiniteModuli.DistinctPartition420

end

section
open Finset
namespace FiniteModuli.Monochrome420

def double : ZMod 210 →+ ZMod 420 where
  toFun x := ((2*x.val : Nat) : ZMod 420)
  map_zero' := by decide
  map_add' a b := by
    apply ZMod.val_injective
    simp only [ZMod.val_natCast,ZMod.val_add]
    omega

private def half (x y : Nat) : Nat := ((x+735-y)%420)/2
private def residue (x y : Nat) : Nat := ((x+(30-y)+15)/2)%15

private theorem half_info {x y : Nat} (bx : x < 420) (by' : y < 420)
    (odd : (x%30)%2≠(y%30)%2) :
    half x y < 210 ∧ (2*half x y+y+105)%420=x ∧ half x y%15=residue (x%30) (y%30) := by
  unfold half residue
  omega

private theorem unit_source (x y : Fin 30) (odd : x.val%2≠y.val%2)
    (ok : (residue x y).Coprime 15) : (Nat.dist y.val x.val).Coprime 30 := by
  revert x y
  decide +kernel

private theorem mod_seven {q x y : Nat} (h : (2*q+y+105)%420=x) (same : x%7=y%7) : q%7=0 := by
  have e : (2*q+y+105)%7=y%7 := by
    have := congrArg (fun n : Nat => n%7) h
    rw [Nat.mod_mod_of_dvd _ (by decide : 7∣420)] at this
    exact this.trans same
  have strip : ((2*q)%7)=0 := by omega
  have rem : ∀ a : Fin 7, (2*a.val)%7=0 → a.val=0 := by decide
  apply rem ⟨q%7,Nat.mod_lt _ (by decide)⟩
  simpa only [Nat.mul_mod_mod] using strip

theorem eight {A : Finset (ZMod 420)} (cube : CubeCRT.Cubes A)
    (P : Fin 9 → ZMod 420) (inj : Function.Injective P) (inside : ∀ i,P i∈A)
    (b : Fin 9 → Nat) (co : ∀ j,(P j).val%30=b j)
    (non : ∀ j k,j≠k→¬IsUnit (P j-P k))
    (h : Fin 9) (f : Fin 8 → Fin 9) (fi : Function.Injective f)
    (apart : ∀ j,f j≠h) (parity : ∀ j,(b (f j))%2≠(b h)%2) :
    ∃ Q : Fin 8 → ZMod 210,Function.Injective Q ∧
      (∀ (e : Fin 8) (S T : Finset (Fin 8)),e∉S → e∉T →
        (∑ i∈S,(Q i-Q e))=(∑ i∈T,(Q i-Q e)) → S=T) ∧
      (∀ j,(Q j).val%15=((b (f j)+(30-b h)+15)/2)%15) ∧
      (∀ j,((Q j).val%15).Coprime 15 → (Q j).val%7=0) := by
  let Q (j : Fin 8) : ZMod 210 := (half (P (f j)).val (P h).val : Nat)
  have facts (j : Fin 8) := half_info (ZMod.val_lt (P (f j))) (ZMod.val_lt (P h))
    (show ((P (f j)).val%30)%2≠((P h).val%30)%2 by simpa only [co] using parity j)
  have qval (j : Fin 8) : (Q j).val=half (P (f j)).val (P h).val := by
    exact (ZMod.val_natCast _ _).trans (Nat.mod_eq_of_lt (facts j).1)
  have point (j : Fin 8) : double (Q j)+P h+105=P (f j) := by
    apply ZMod.val_injective
    change ((((2*(Q j).val : Nat) : ZMod 420)+P h+105).val)=_
    simp only [ZMod.val_add,ZMod.val_natCast,qval]
    have a := (facts j).2.1
    rw [show (105 : ZMod 420).val=105 by decide]
    omega
  refine ⟨Q,?_,?_,?_,?_⟩
  · intro i j eq
    exact fi (inj (by rw [←point i,←point j,eq]))
  · intro e S T hs ht eq
    apply CubeCRT.indexed_cube cube (fun i => P (f i)) (inj.comp fi) (fun i => inside (f i)) e hs ht
    have diff (i : Fin 8) : double (Q i-Q e)=P (f i)-P (f e) := by
      rw [map_sub,←point i,←point e]
      abel
    have mapped := congrArg double eq
    simpa only [map_sum,diff] using mapped
  · intro j
    simpa only [qval,co,residue] using (facts j).2.2
  · intro j ok
    have one := (facts j).2.2
    rw [←qval] at one
    rw [one] at ok
    have law := unit_source ⟨(P (f j)).val%30,Nat.mod_lt _ (by decide)⟩
      ⟨(P h).val%30,Nat.mod_lt _ (by decide)⟩ (by simpa only [co] using parity j) ok
    have m := congrArg ZMod.val (Coarse420.edge (non (f j) h (apart j)) law)
    simp only [CubeCRT.right_val] at m
    rw [qval]
    exact mod_seven (facts j).2.1 m
end FiniteModuli.Monochrome420

namespace FiniteModuli.Monochrome420
open Finset

def Indexed {m : Nat} (Q : Fin m → ZMod 210) : Prop :=
  ∀ (e : Fin m) (S T : Finset (Fin m)),e∉S → e∉T →
    (∑ i∈S,(Q i-Q e))=(∑ i∈T,(Q i-Q e)) → S=T

def Chart {m n : Nat} (Q : Fin m → ZMod 210) (ord : Fin n → Fin m) : Prop :=
  (∀ k,(Q (ord k)).val%7=0) ∨
    ∃ k,(∀ t,t<k → (Q (ord t)).val%7=0) ∧ (Q (ord k)).val%7=1

private def scalar (r : Fin 7) : Nat := #[1,1,151,61,121,31,181][r.val]?.getD 1
private theorem scalar_ok (r : Fin 7) : (scalar r)%30=1 ∧ (scalar r).Coprime 210 := by
  revert r
  decide +kernel
private theorem scaled (r : Fin 7) (v : ZMod 210) :
    (((scalar r : Nat) : ZMod 210)*v).val%15=v.val%15 ∧
    ((((scalar r : Nat) : ZMod 210)*v).val%7=0 ↔ v.val%7=0) ∧
    (v.val%7=0 → ((scalar r : Nat) : ZMod 210)*v=v) ∧
    (v.val%7=r.val → r.val≠0 → (((scalar r : Nat) : ZMod 210)*v).val%7=1) := by
  fin_cases r <;> revert v <;> decide +kernel

private def shift (x : ZMod 210) : Nat := if x.val<105 then 0 else 105
private theorem shift_choice (x : ZMod 210) : shift x=0 ∨ shift x=105 := by
  unfold shift
  split <;> simp
private theorem selected_shift (x : ZMod 210) : (x+(shift x : Nat)).val=x.val%105 := by
  revert x
  decide +kernel
private theorem shift_keeps (x v : ZMod 210) :
    (v+(shift x : Nat)).val%15=v.val%15 ∧ (v+(shift x : Nat)).val%7=v.val%7 := by
  rcases shift_choice x with h|h
  · simp only [h,Nat.cast_zero,add_zero,and_self]
  · rw [h]
    revert v
    decide +kernel

private theorem first_value {m n : Nat} (q : Fin m → ZMod 210) (ord : Fin n → Fin m) :
    (∀ k,(q (ord k)).val%7=0) ∨
      ∃ k,(∀ t,t<k → (q (ord t)).val%7=0) ∧ (q (ord k)).val%7≠0 := by
  classical
  by_cases h : ∀ k,(q (ord k)).val%7=0
  · exact Or.inl h
  · push Not at h
    let s := univ.filter (fun k => (q (ord k)).val%7≠0)
    obtain ⟨w,h⟩ := h
    have ne : s.Nonempty := ⟨w,mem_filter.mpr ⟨mem_univ _,h⟩⟩
    let k := s.min' ne
    have member : k∈s := min'_mem s ne
    have good : (q (ord k)).val%7≠0 := (mem_filter.mp member).2
    refine Or.inr ⟨k,?_,good⟩
    intro t ht
    by_contra ht'
    have mem : t∈s := mem_filter.mpr ⟨mem_univ _,ht'⟩
    exact (not_le_of_gt ht) (min'_le _ _ mem)

theorem forced_lift (x : ZMod 210) (h : x.val%7=0) :
    x.val%105=7*((13*(x.val%15))%15) := by
  revert x
  decide +kernel

theorem normalize {m n : Nat} (Q : Fin m → ZMod 210) (inj : Function.Injective Q)
    (cube : Indexed Q) (j0 : Fin m) (forced : (Q j0).val%7=0) (ord : Fin n→Fin m) :
    ∃ (R : Fin m → ZMod 210) (a d : Nat),
      (d=0 ∨ d=105) ∧ a%30=1 ∧ a.Coprime 210 ∧
      (∀ i,R i=(a : ZMod 210)*(Q i+(d : ZMod 210))) ∧
      Function.Injective R ∧ Indexed R ∧
      (∀ i,(R i).val%15=(Q i).val%15) ∧
      (∀ i,(R i).val%7=0 ↔ (Q i).val%7=0) ∧
      (R j0).val=(Q j0).val%105 ∧ Chart R ord := by
  let d := shift (Q j0)
  let T (i : Fin m) := Q i+(d : ZMod 210)
  have t15 (i) : (T i).val%15=(Q i).val%15 := (shift_keeps (Q j0) (Q i)).1
  have t7 (i) : (T i).val%7=(Q i).val%7 := (shift_keeps (Q j0) (Q i)).2
  let R (r : Fin 7) (i : Fin m) := (scalar r : ZMod 210)*T i
  have zero (r : Fin 7) (i : Fin m) : (R r i).val%7=0 ↔ (Q i).val%7=0 := by
    exact (scaled r (T i)).2.1.trans (t7 i ▸ Iff.rfl)
  have choose : ∃ r,Chart (R r) ord := by
    rcases first_value Q ord with all|⟨k,prev,nz⟩
    · exact ⟨0,Or.inl (fun i => (zero 0 _).mpr (all i))⟩
    · let r : Fin 7 := ⟨(Q (ord k)).val%7,Nat.mod_lt _ (by decide)⟩
      exact ⟨r,Or.inr ⟨k,fun t ht => (zero r _).mpr (prev t ht),
        (scaled r (T (ord k))).2.2.2 (t7 _) nz⟩⟩
  obtain ⟨r,chart⟩ := choose
  have unit := (ZMod.isUnit_iff_coprime (scalar r) 210).mpr (scalar_ok r).2
  refine ⟨R r,scalar r,d,shift_choice _,(scalar_ok r).1,(scalar_ok r).2,fun _ => rfl,?_,?_,
    fun i => (scaled r (T i)).1.trans (t15 i),zero r,?_,chart⟩
  · intro i j h
    exact inj (add_right_cancel (unit.mul_right_inj.mp h))
  · intro e S U hs hu eq
    apply cube e S U hs hu
    apply unit.mul_right_inj.mp
    have any (s : Finset (Fin m)) : (∑ i∈s,(R r i-R r e)) =
        (scalar r : ZMod 210)*(∑ i∈s,(Q i-Q e)) := by
      simp only [R,T,←mul_sub,add_sub_add_right_eq_sub,Finset.mul_sum]
    exact (any S).symm.trans (eq.trans (any U))
  · have h := (scaled r (T j0)).2.2.1 ((t7 j0).trans forced)
    exact (congrArg ZMod.val h).trans (selected_shift _)
end FiniteModuli.Monochrome420

namespace FiniteModuli.Monochrome420
open Finset

def residues (b : Fin 9→Nat) (h : Fin 9) (f : Fin 8→Fin 9) (j : Fin 8) :=
  ((b (f j)+(30-b h)+15)/2)%15

theorem eight_chart {n : Nat} {A : Finset (ZMod 420)} (cube : CubeCRT.Cubes A)
    (P : Fin 9 → ZMod 420) (inj : Function.Injective P) (inside : ∀ i,P i∈A)
    (b : Fin 9 → Nat) (co : ∀ j,(P j).val%30=b j)
    (non : ∀ j k,j≠k→¬IsUnit (P j-P k))
    (h : Fin 9) (f : Fin 8 → Fin 9) (fi : Function.Injective f)
    (apart : ∀ j,f j≠h) (parity : ∀ j,(b (f j))%2≠(b h)%2)
    (j0 : Fin 8) (forced : (residues b h f j0).Coprime 15) (ord : Fin n→Fin 8) :
    ∃ R : Fin 8→ZMod 210, Function.Injective R ∧ Indexed R ∧
      (∀ j,(R j).val%15=residues b h f j) ∧
      (∀ j,(residues b h f j).Coprime 15 → (R j).val%7=0) ∧
      (R j0).val=7*(13*(residues b h f j0)%15) ∧ Chart R ord := by
  obtain ⟨Q,qi,cubes,bases,units⟩ := eight cube P inj inside b co non h f fi apart parity
  have bq (j) : (Q j).val%15=residues b h f j := bases j
  have at_zero := units j0 ((bq j0) ▸ forced)
  obtain ⟨R,_,_,_,_,_,_,ri,rc,rb,rz,root,chart⟩ := normalize Q qi cubes j0 at_zero ord
  refine ⟨R,ri,rc,fun j => (rb j).trans (bq j),?_,?_,chart⟩
  · intro j hj
    exact (rz j).mpr (units j ((bq j) ▸ hj))
  · rw [root,forced_lift (Q j0) at_zero,bq]
end FiniteModuli.Monochrome420
end

section
open Finset
namespace FiniteModuli.Halves210

abbrev I := Fin 8
abbrev R := ZMod 210
def total (Q : I→R) (a : I) (S : Finset I) := ∑ i∈S,(Q i-Q a)
def Cubes (Q : I→R) : Prop :=
  ∀ a S T,a∉S → a∉T → total Q a S=total Q a T → S=T
def rotn (d n : Nat) := ((n <<< d) ||| (n >>> (210-d))) &&& (2^210-1)
private theorem rotated {d b x : Nat} (hd : d ≤ 210) (h : (rotn d b).testBit x=true) :
    ∃ t,b.testBit t=true ∧ (x : R)=(t : R)+d := by
  simp only [rotn,Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,
    Bool.and_eq_true,Bool.or_eq_true] at h
  rcases h.1 with ⟨hle,hbit⟩|hbit
  · have le : d ≤ x := of_decide_eq_true hle
    exact ⟨x-d,hbit,by rw [←Nat.cast_add,Nat.sub_add_cancel le]⟩
  · exact ⟨210-d+x,hbit,by
      rw [←Nat.cast_add,show 210-d+x+d=210+x by omega,Nat.cast_add,ZMod.natCast_self,zero_add]⟩
def off (x a : Nat) := (x+210-a)%210
private theorem off_cast {x a : Nat} (ha : a < 210) : (off x a : R)=(x : R)-a := by
  rw [off,ZMod.natCast_mod,Nat.cast_sub (by omega : a ≤ x+210),Nat.cast_add,ZMod.natCast_self,add_zero]
def deltas (a : Nat) : List Nat → Nat
  | [] => 1
  | x::xs =>
    let w := deltas a xs
    let d := off x a
    w ||| rotn d w ||| rotn (210-d) w

private theorem represented (Q : I→R) (a : I) (l : List I) (nd : l.Nodup)
    {t : Nat} (hit : (deltas (Q a).val (l.map (fun i => (Q i).val))).testBit t=true) :
    ∃ S T : Finset I,S⊆l.toFinset ∧ T⊆l.toFinset ∧ a∉S ∧ a∉T ∧ (t : R)=total Q a S-total Q a T := by
  induction l generalizing t with
  | nil =>
    change (1 : Nat).testBit t=true at hit
    have eq : t=0 := by rw [show (1:Nat)=2^0 by decide,Nat.testBit_two_pow] at hit;simpa [eq_comm] using hit
    exact ⟨∅,∅,by simp,by simp,by simp,by simp,by simp [total,eq]⟩
  | cons i ls ih =>
    obtain ⟨outside,nd'⟩ := List.nodup_cons.mp nd
    let d := off (Q i).val (Q a).val
    let w := deltas (Q a).val (ls.map (fun i => (Q i).val))
    change ((w ||| rotn d w) ||| rotn (210-d) w).testBit t=true at hit
    have ds : d<210 := Nat.mod_lt _ (by decide)
    have dc : (d:R)=Q i-Q a := by
      rw [show d=off (Q i).val (Q a).val from rfl,off_cast (ZMod.val_lt _),ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
    have move (v : Nat) (hv : w.testBit v=true) (s : Bool)
        (eq : (t:R)=(v:R)+(if s then Q i-Q a else -(Q i-Q a))) :
        ∃ S T : Finset I,S⊆(i::ls).toFinset ∧ T⊆(i::ls).toFinset ∧ a∉S ∧ a∉T ∧
          (t : R)=total Q a S-total Q a T := by
      obtain ⟨S,T,hs,ht,as_,at_,rep⟩ := ih nd' hv
      have cS : i∉S := fun m => outside (List.mem_toFinset.mp (hs m))
      have cT : i∉T := fun m => outside (List.mem_toFinset.mp (ht m))
      have ssub : S⊆(i::ls).toFinset := by simpa using (hs.trans (Finset.subset_insert i _))
      have tsub : T⊆(i::ls).toFinset := by simpa using (ht.trans (Finset.subset_insert i _))
      by_cases same : i=a
      · exact ⟨S,T,ssub,tsub,as_,at_,by simpa [same,rep] using eq⟩
      · cases s with
        | true =>
          refine ⟨insert i S,T,Finset.insert_subset (by simp) ssub,tsub,by simp [Ne.symm same,as_],at_,?_⟩
          simp only [if_true,rep] at eq
          rw [total,Finset.sum_insert cS]
          change _=(Q i-Q a+total Q a S)-total Q a T
          rw [eq];abel
        | false =>
          refine ⟨S,insert i T,ssub,Finset.insert_subset (by simp) tsub,as_,by simp [Ne.symm same,at_],?_⟩
          simp only [Bool.false_eq_true,if_false,rep] at eq
          change _=total Q a S-∑ j∈insert i T,(Q j-Q a)
          rw [Finset.sum_insert cT]
          change _=total Q a S-((Q i-Q a)+total Q a T)
          rw [eq];abel
    simp only [Nat.testBit_or,Bool.or_eq_true] at hit
    rcases hit with (old|plus)|minus
    · obtain ⟨S,T,hs,ht,an,bn,eq⟩ := ih nd' old
      exact ⟨S,T,by simpa using (hs.trans (Finset.subset_insert i _)),by simpa using (ht.trans (Finset.subset_insert i _)),an,bn,eq⟩
    · obtain ⟨v,h,eq⟩ := rotated ds.le plus
      exact move v h true (by simpa [dc] using eq)
    · obtain ⟨v,h,eq⟩ := rotated (Nat.sub_le 210 d) minus
      apply move v h false
      rw [Nat.cast_sub ds.le,ZMod.natCast_self,zero_sub,dc] at eq
      simpa using eq

private theorem differ {Q : I→R} (cube : Cubes Q) {a : I} {l : List I} (a_in : a∈l)
    {S T : Finset I} (hs : S⊆l.toFinset) (ht : T⊆l.toFinset) (as_ : a∉S) (at_ : a∉T)
    {u v : I} (un : u∉l) (vn : v∉l) (ne : u≠v) :
    total Q a S-total Q a T ≠ Q v-Q u ∧
    total Q a S-total Q a T ≠ Q u+Q v-2*Q a := by
  have us : u∉S := fun m => un (List.mem_toFinset.mp (hs m))
  have ut : u∉T := fun m => un (List.mem_toFinset.mp (ht m))
  have vt : v∉T := fun m => vn (List.mem_toFinset.mp (ht m))
  have au : a≠u := fun h => un (h ▸ a_in)
  have av : a≠v := fun h => vn (h ▸ a_in)
  constructor
  · intro e
    have h : total Q a (insert u S)=total Q a (insert v T) := by
      simp only [total,Finset.sum_insert us,Finset.sum_insert vt]
      change _+total Q a S=_+total Q a T
      linear_combination e
    have eq := cube _ _ _ (by simpa [au] using as_) (by simpa [av] using at_) h
    have bad : u∈insert v T := eq ▸ Finset.mem_insert_self u S
    simp [ne,ut] at bad
  · intro e
    have h : total Q a S=total Q a (insert u (insert v T)) := by
      simp only [total,Finset.sum_insert (show u∉insert v T by simp [ne,ut]),Finset.sum_insert vt]
      change total Q a S=_+(_+total Q a T)
      linear_combination e
    have eq := cube _ _ _ as_ (by simp [au,av,at_]) h
    exact us (eq.symm ▸ Finset.mem_insert_self u (insert v T))


abbrev Words := Nat×Nat×Nat
def liftMask (a : Nat) (ps : List Nat) : Words :=
  let d := deltas a ps
  (d,rotn ((2*a)%210) d,rotn a d)
def mergeMask (w z : Words) : Words := (w.1 ||| z.1,w.2.1 ||| z.2.1,w.2.2 ||| z.2.2)
def allMasks (ps : List Nat) := ps.foldr (fun a z => mergeMask (liftMask a ps) z) (0,0,0)

def Admits (w : Words) (Q : I→R) (l : List I) : Prop :=
   (∀ e,e∉l → w.2.2.testBit (Q e).val=false) ∧
    ∀ e f,e∉l → f∉l → e≠f →
       w.1.testBit (Q f-Q e).val=false ∧ w.2.1.testBit (Q e+Q f).val=false

private theorem one_admits {Q : I→R} (cube : Cubes Q) {l : List I} (nd : l.Nodup)
    {a : I} (mem : a∈l) :
    Admits (liftMask (Q a).val (l.map (fun i => (Q i).val))) Q l := by
  let w := deltas (Q a).val (l.map (fun i => (Q i).val))
  constructor
  · intro e out
    apply Bool.eq_false_iff.mpr
    intro hit
    obtain ⟨t,dt,eq⟩ := rotated (ZMod.val_lt (Q a)).le hit
    obtain ⟨S,T,hs,ht,as_,at_,rep⟩ := represented Q a l nd dt
    rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,rep] at eq
    have et : e∉T := fun m => out (List.mem_toFinset.mp (ht m))
    have ae : a≠e := fun v => out (v ▸ mem)
    have same : total Q a S=total Q a (insert e T) := by
      change total Q a S = ∑ j∈insert e T,(Q j-Q a)
      rw [Finset.sum_insert et];change total Q a S=_+total Q a T
      linear_combination -eq
    have bad := cube _ _ _ as_ (by simp [ae,at_]) same
    exact out (List.mem_toFinset.mp (hs (bad.symm ▸ Finset.mem_insert_self e T)))
  · intro e f eo fo ne
    constructor
    · apply Bool.eq_false_iff.mpr;intro hit
      obtain ⟨S,T,hs,ht,as_,at_,rep⟩ := represented Q a l nd hit
      rw [ZMod.natCast_zmod_val] at rep
      exact (differ cube mem hs ht as_ at_ eo fo ne).1 rep.symm
    · apply Bool.eq_false_iff.mpr;intro hit
      obtain ⟨t,dt,eq⟩ := rotated (Nat.mod_lt (2*(Q a).val) (by decide : 0 < 210)).le hit
      obtain ⟨S,T,hs,ht,as_,at_,rep⟩ := represented Q a l nd dt
      simp only [ZMod.natCast_zmod_val,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_ofNat,rep] at eq
      apply (differ cube mem hs ht as_ at_ eo fo ne).2
      linear_combination -eq

theorem all_admit {Q : I→R} (cube : Cubes Q) (l : List I) (nd : l.Nodup) :
    Admits (allMasks (l.map (fun i => (Q i).val))) Q l := by
  have go (t : List I) (sub : t.Sublist l) : Admits
      ((t.map (fun i => (Q i).val)).foldr
        (fun a z => mergeMask (liftMask a (l.map (fun i => (Q i).val))) z) (0,0,0)) Q l := by
    induction t with
    | nil => simp [Admits]
    | cons j t ih =>
      obtain ⟨h1,h2⟩ := one_admits cube nd (sub.subset List.mem_cons_self)
      obtain ⟨k1,k2⟩ := ih ((List.sublist_cons_self _ _).trans sub)
      constructor
      · intro e eo
        simp only [List.map_cons,List.foldr_cons,mergeMask,Nat.testBit_or,h1 e eo,Bool.false_or]
        exact k1 e eo
      · intro e f eo fo ne
        obtain ⟨a,b⟩ := h2 e f eo fo ne
        obtain ⟨c,d⟩ := k2 e f eo fo ne
        simp only [List.map_cons,List.foldr_cons,mergeMask,Nat.testBit_or,a,b,Bool.false_or]
        exact ⟨c,d⟩
  exact go l (.refl _)

end FiniteModuli.Halves210
end

section
namespace FiniteModuli.Halves210

def dom (r : Nat) : List Nat :=
  ((List.range 14).map (fun j => r+15*j)).filter (fun z => !r.Coprime 15 || z%7==0)

def unary (w : Words) (v : Nat) : Bool := !w.2.2.testBit v
def pairOK (w : Words) (y z : Nat) : Bool :=
  !w.1.testBit (off z y) && !w.2.1.testBit ((y+z)%210)

def walk : Nat → Bool → List Nat → List (List Nat) → Bool
  | 0,_,_,_ => false
  | _+1,_,_,[] => false
  | n+1,fixed,ps,head::tail =>
    let w := allMasks ps
    let cands := (head.filter (unary w)).filter (fun y => fixed || y%7≤1)
    let rest := tail.map (List.filter (unary w))
    rest.any List.isEmpty || cands.all (fun y =>
      let next := rest.map (List.filter (pairOK w y))
      next.any List.isEmpty || walk n (fixed || y%7!=0) (y::ps) next)

end FiniteModuli.Halves210
end

section
namespace FiniteModuli.Halves210

private def Fits (Q : I → R) : List I → List (List Nat) → Prop
  | [],[] => True
  | j::is, ys::ds => (Q j).val∈ys ∧ Fits Q is ds
  | _,_ => False

private theorem filtered {Q : I → R} {ls : List I} {ds : List (List Nat)} (h : Fits Q ls ds)
    {f : Nat→Bool} (keep : ∀ j∈ls,f (Q j).val=true) :
    Fits Q ls (ds.map (List.filter f)) := by
  induction ls generalizing ds with
  | nil => cases ds <;> exact h
  | cons j is ih =>
    cases ds with
    | nil => exact h
    | cons ys ds =>
      exact ⟨List.mem_filter.mpr ⟨h.1,keep j (.head _)⟩,ih h.2 (fun i m => keep i (.tail _ m))⟩

private theorem nonempty {Q : I → R} {ls : List I} {ds : List (List Nat)} (h : Fits Q ls ds) :
    ds.any List.isEmpty=false := by
  induction ls generalizing ds with
  | nil => cases ds <;> simp_all [Fits]
  | cons j is ih =>
    cases ds with
    | nil => rfl
    | cons ys ds =>
      have m := h.1
      cases ys with
      | nil => simp at m
      | cons v vs => simpa using ih h.2

private def Flow (fixed : Bool) : List Nat → Prop
  | [] => True
  | y::ys => (fixed=true ∨ y%7≤1) ∧ Flow (fixed || y%7!=0) ys

private theorem pair_ok {Q : I→R} {w : Words} {l : List I} (h : Admits w Q l)
    {e f : I} (en : e∉l) (fn_ : f∉l) (ne : e≠f) : pairOK w (Q e).val (Q f).val=true := by
  obtain ⟨a,b⟩:=h.2 _ _ en fn_ ne
  have s : ((Q e).val+(Q f).val)%210=(Q e+Q f).val := (ZMod.val_add _ _).symm
  have d : off (Q f).val (Q e).val=(Q f-Q e).val := by
    have h := off_cast_local (Q f) (Q e)
    exact h
  simp [pairOK,d,s,a,b]
where
  off_cast_local (x y : R) : off x.val y.val=(x-y).val := by
    have h : ((off x.val y.val : Nat) : R)=x-y := by
      rw [off,ZMod.natCast_mod,Nat.cast_sub (by have := ZMod.val_lt y;omega),Nat.cast_add,
        ZMod.natCast_self,add_zero,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
    have v := congrArg ZMod.val h
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt (show off x.val y.val<210 from Nat.mod_lt _ (by decide))] at v
    exact v

private theorem walk_sound {Q : I→R} (cube : Cubes Q) (n : Nat)
    (l left : List I) (ds : List (List Nat)) (fixed : Bool)
    (nd : l.Nodup) (nr : left.Nodup) (sep : ∀ i∈left,i∉l) (fit : Fits Q left ds)
    (flow : Flow fixed (left.map (fun i => (Q i).val))) :
    walk n fixed (l.map (fun i => (Q i).val)) ds=false := by
  induction n generalizing fixed l left ds with
  | zero => rfl
  | succ n ih =>
    cases left with
    | nil =>
      cases ds with
      | nil => rfl
      | cons vs ds => exact fit.elim
    | cons j is =>
      cases ds with
      | nil => rfl
      | cons vs ds =>
        let ps := l.map (fun i => (Q i).val)
        let w := allMasks ps
        let y := (Q j).val
        let rest := ds.map (List.filter (unary w))
        have a : Admits w Q l := all_admit cube l nd
        have out := sep j (.head _)
        have tailout (i) (m : i∈is) := sep i (.tail _ m)
        have stay (i) (m : i∈is) : unary w (Q i).val=true := by
          simp [unary,a.1 i (tailout i m)]
        have fr : Fits Q is rest := filtered fit.2 stay
        have sub : Fits Q is (rest.map (List.filter (pairOK w y))) := by
          apply filtered fr
          intro i m
          exact pair_ok a out (tailout i m) (fun e => (List.nodup_cons.mp nr).1 (e ▸ m))
        have select : y∈(vs.filter (unary w)).filter (fun u => fixed || decide (u%7≤1)) := by
          apply List.mem_filter.mpr
          refine ⟨List.mem_filter.mpr ⟨fit.1,by simp [y,unary,a.1 j out]⟩,?_⟩
          simp only [Bool.or_eq_true,decide_eq_true_eq]
          exact flow.1
        have succout (i) (m : i∈is) : i∉j::l := by
          simp only [List.mem_cons]
          exact fun h => h.elim (fun eq => (List.nodup_cons.mp nr).1 (eq ▸ m)) (tailout i m)
        have next := ih (j::l) is _ (fixed || y%7!=0) (List.nodup_cons.mpr ⟨out,nd⟩)
          (List.nodup_cons.mp nr).2 succout sub flow.2
        change (rest.any List.isEmpty || _) = false
        rw [nonempty fr,Bool.false_or]
        apply Bool.eq_false_iff.mpr
        intro all
        have v := List.all_eq_true.mp all y select
        change ((rest.map (List.filter (pairOK w y))).any List.isEmpty ||
          walk n (fixed || y%7!=0) (y::ps) (rest.map (List.filter (pairOK w y)))) = true at v
        rw [nonempty sub,Bool.false_or] at v
        exact Bool.noConfusion (next.symm.trans v)


private theorem flow_true (xs : List Nat) : Flow true xs := by
  induction xs with
  | nil => trivial
  | cons v xs ih => exact ⟨Or.inl rfl,ih⟩

private theorem initialFlow {Q : I→R} (chart : Monochrome420.Chart Q (fun j : Fin 7 => j.succ)) :
    Flow false (((List.finRange 7).map Fin.succ).map (fun i => (Q i).val)) := by
  have e : List.finRange 7 = [0,1,2,3,4,5,6] := by decide
  rw [e]
  rcases chart with h|⟨k,before,unit⟩
  · have h0 : (Q 1).val%7=0 := h 0
    have h1 : (Q 2).val%7=0 := h 1
    have h2 : (Q 3).val%7=0 := h 2
    have h3 : (Q 4).val%7=0 := h 3
    have h4 : (Q 5).val%7=0 := h 4
    have h5 : (Q 6).val%7=0 := h 5
    have h6 : (Q 7).val%7=0 := h 6
    simp [List.map,Flow,h0,h1,h2,h3,h4,h5,h6]
  · fin_cases k
    · have h0 : (Q 1).val%7=1 := unit
      simp [List.map,Flow,h0]
    · have h0 : (Q 1).val%7=0 := before 0 (by decide)
      have h1 : (Q 2).val%7=1 := unit
      simp [List.map,Flow,h0,h1]
    · have h0 : (Q 1).val%7=0 := before 0 (by decide)
      have h1 : (Q 2).val%7=0 := before 1 (by decide)
      have h2 : (Q 3).val%7=1 := unit
      simp [List.map,Flow,h0,h1,h2]
    · have h0 : (Q 1).val%7=0 := before 0 (by decide)
      have h1 : (Q 2).val%7=0 := before 1 (by decide)
      have h2 : (Q 3).val%7=0 := before 2 (by decide)
      have h3 : (Q 4).val%7=1 := unit
      simp [List.map,Flow,h0,h1,h2,h3]
    · have h0 : (Q 1).val%7=0 := before 0 (by decide)
      have h1 : (Q 2).val%7=0 := before 1 (by decide)
      have h2 : (Q 3).val%7=0 := before 2 (by decide)
      have h3 : (Q 4).val%7=0 := before 3 (by decide)
      have h4 : (Q 5).val%7=1 := unit
      simp [List.map,Flow,h0,h1,h2,h3,h4]
    · have h0 : (Q 1).val%7=0 := before 0 (by decide)
      have h1 : (Q 2).val%7=0 := before 1 (by decide)
      have h2 : (Q 3).val%7=0 := before 2 (by decide)
      have h3 : (Q 4).val%7=0 := before 3 (by decide)
      have h4 : (Q 5).val%7=0 := before 4 (by decide)
      have h5 : (Q 6).val%7=1 := unit
      simp [List.map,Flow,h0,h1,h2,h3,h4,h5]
    · have h0 : (Q 1).val%7=0 := before 0 (by decide)
      have h1 : (Q 2).val%7=0 := before 1 (by decide)
      have h2 : (Q 3).val%7=0 := before 2 (by decide)
      have h3 : (Q 4).val%7=0 := before 3 (by decide)
      have h4 : (Q 5).val%7=0 := before 4 (by decide)
      have h5 : (Q 6).val%7=0 := before 5 (by decide)
      have h6 : (Q 7).val%7=1 := unit
      simp [List.map,Flow,h0,h1,h2,h3,h4,h5,h6]

theorem noWalk {Q : Fin 8 → ZMod 210} (cube : Cubes Q) (r : Fin 7 → Nat) (S : Nat)
    (seed : (Q 0).val=S) (chart : Monochrome420.Chart Q (fun j : Fin 7 => j.succ))
    (membership : ∀ j : Fin 7, (Q j.succ).val ∈ dom (r j)) :
    walk 7 false [S] ((List.finRange 7).map (fun j => dom (r j))) = false := by
  have fit (js : List (Fin 7)) : Fits Q (js.map Fin.succ) (js.map (fun j => dom (r j))) := by
    induction js with
    | nil => trivial
    | cons j js ih => exact ⟨membership j,ih⟩
  have h := walk_sound cube 7 [0] ((List.finRange 7).map Fin.succ)
    ((List.finRange 7).map (fun j => dom (r j))) false (by decide) (by decide)
    (by decide) (fit _) (initialFlow chart)
  simpa [seed] using h

end FiniteModuli.Halves210
end

section
namespace FiniteModuli.Profile210
open Finset

def minority (w : Nat) : Fin 9 := Fin.ofNat 9 (w%16)
def point (w : Nat) (i : Fin 8) : Fin 9 := Fin.ofNat 9 ((w >>> (4*(i.val+1)))%16)
def coord (v : Nat) (i : Fin 8) := (v >>> (4*i.val))%16
def seed (v : Nat) := 7*((13*coord v 0)%15)
def domains (v : Nat) := (List.finRange 7).map (fun j => Halves210.dom (coord v j.succ))
def search (v : Nat) := Halves210.walk 7 false [seed v] (domains v)
private def priority (r : Nat) := if r.Coprime 15 then r else 15+r

def Layout (B w v : Nat) : Prop :=
  Function.Injective (point w) ∧
  (∀ j,point w j≠minority w) ∧
  (∀ j,(DistinctLift420.baseAt B (point w j))%2 ≠ (DistinctLift420.baseAt B (minority w))%2) ∧
  (∀ j,Monochrome420.residues (DistinctLift420.baseAt B) (minority w) (point w) j=coord v j) ∧
  (coord v 0).Coprime 15 ∧ (∀ i j : Fin 8,i<j → priority (coord v i)<priority (coord v j))

instance (B w v : Nat) : Decidable (Layout B w v) := by
  unfold Layout Function.Injective
  infer_instance

private theorem dom_mem {r : Nat} (x : ZMod 210) (hc : x.val%15=r)
    (forced : r.Coprime 15 → x.val%7=0) : x.val∈Halves210.dom r := by
  apply List.mem_filter.mpr
  constructor
  · apply List.mem_map.mpr
    refine ⟨x.val/15,List.mem_range.mpr (by have := ZMod.val_lt x; omega),?_⟩
    omega
  · by_cases h : r.Coprime 15
    · simp [forced h]
    · simp [h]

def WalkSound : Prop :=
  ∀ {Q : Fin 8 → ZMod 210}, Halves210.Cubes Q → ∀ (r : Fin 7→Nat) (S : Nat),
    (Q 0).val=S → Monochrome420.Chart Q (fun j : Fin 7 => j.succ) →
    (∀ j : Fin 7,(Q j.succ).val∈Halves210.dom (r j)) →
    Halves210.walk 7 false [S] ((List.finRange 7).map (fun j => Halves210.dom (r j)))=false

def Blocked (i : Nat) : Prop :=
  ∀ {A : Finset (ZMod 420)},CubeCRT.Cubes A → ∀ P : Fin 9 → ZMod 420, Function.Injective P →
    (∀ j,P j∈A) → (∀ j,(P j).val%30=DistinctLift420.baseAt (Base420.distinctRow i) j) →
    (∀ j k,j≠k → ¬IsUnit (P j-P k)) → False

theorem row (sound : WalkSound) (i w v : Nat) (lay : Layout (Base420.distinctRow i) w v)
    (checked : search v=true) : Blocked i := by
  intro A cube P inj inside co non
  obtain ⟨fi,apart,parity,positions,unit,_⟩ := lay
  obtain ⟨Q,qi,all,rs,zero,seeded,chart⟩ :=
    Monochrome420.eight_chart cube P inj inside _ co non (minority w) (point w) fi apart parity 0
      (show (Monochrome420.residues _ _ _ 0).Coprime 15 by rwa [positions]) (fun j : Fin 7 => j.succ)
  have first : (Q 0).val=seed v := by simpa only [seed,positions] using seeded
  have membership (j : Fin 7) : (Q j.succ).val∈Halves210.dom (coord v j.succ) := by
    apply dom_mem _ ((rs _).trans (positions _))
    intro h
    exact zero _ ((positions _) ▸ h)
  have impossible := sound all (fun j => coord v j.succ) (seed v) first chart membership
  exact Bool.noConfusion (checked.symm.trans impossible)
end FiniteModuli.Profile210

namespace FiniteModuli.Profile210

theorem sound : WalkSound := @Halves210.noWalk

theorem reject (i w v : Nat) (ok : Layout (Base420.distinctRow i) w v)
    (yes : search v=true) : Blocked i := row sound i w v ok yes
end FiniteModuli.Profile210

namespace FiniteModuli.Profile210
private def tailWords : Array Nat := #[
0xca953d87,0xca953872,0xca963872,0xa9630872,0xca960db8,0xca953db8,0xca963db8,0xca930b81,0xca950b81,0xca960b81,
0xca9650b8,0xca953b81,0xca9653b8,0xa9650db8,0xa9630b81,0xa9653b81,0xca960d81,0xca960d84,0xca9650d8,0xca950821,
0xca960821,0xca950841,0xca960841,0xca965081,0xca930842,0xca963082,0xca950842,0xca965082,0xca953084,0xca953821,
0xca963821,0xca963841,0xca965381,0xca953842,0xca965382,0xa9530ed8,0xa9630ed8,0xa9650ed8,0xa96530e8,0xa9630841,
0xa9530842,0xa9653084,0xc96530b8,0xc9653082,0xca950b71]
def tailVector (j : Nat) := tailWords[j]?.getD 0
end FiniteModuli.Profile210

namespace FiniteModuli.Profile210
namespace Tail
private def records : Array Nat := #[
0x2a1c3b1008f5,0x2a1c39030933,0x2a1c39030934,0x21c3a9030977,0x29943b20853f,0x29943b208543,0x29943b208544,0x2994320b8553,0x2994320b8554,0x2994320b8555,
0x29943b20855d,0x29943a0b0561,0x29943b208567,0x1943b2a08596,0x1943aa0b05c1,0x1943b20a85d0,0x2194328b85e0,0x2194328b85e6,0x21943b2885e9,0x219428bb05ff,
0x219428bb0600,0x219428bb0604,0x219428bb0605,0x21943a8b0606,0x2193a8c30607,0x21943a8b060a,0x219428bb060b,0x21943a8b060d,0x2194328b860f,0x219438b28619,
0x219438b2861a,0x219430ba861f,0x21943b0a8620,0x219430ba8621,0x21943b0a8622,0x1943b2a08633,0x1943b2a08634,0x1943b2a08637,0x1943b2a0865e,0x194320ba866b,
0x194320ba866d,0x1943aa0b066f,0x2143b298878b,0x1943b20a87ac,0x299432038fb5]
def rank (j : Nat) := (records[j]?.getD 0)%2048
def permutation (j : Nat) := (records[j]?.getD 0) >>> 11
def ranks : List Nat := [245,307,308,375,1343,1347,1348,1363,1364,1365,1373,1377,1383,1430,1473,1488,1504,1510,1513,1535,1536,1540,1541,1542,1543,1546,1547,1549,1551,1561,1562,1567,1568,1569,1570,1587,1588,1591,1630,1643,1645,1647,1931,1964,1973]
private theorem ranks_match : (List.finRange 45).map (fun j => rank j.val)=ranks := by decide +kernel
private def validCase (j : Nat) := decide (Layout (Base420.distinctRow (rank j)) (permutation j) (tailVector j))
private def Scope (a n : Nat) := ∀ j, a ≤ j → j < a+n → validCase j=true
private theorem fromCheck {a n : Nat} (h : (List.range' a n).all validCase=true) : Scope a n := by
  intro j lo hi
  exact List.all_eq_true.mp h _ (List.mem_range'.mpr ⟨j-a,by omega,by omega⟩)
private theorem join {s n m : Nat} (a : Scope s n) (b : Scope (s+n) m) : Scope s (n+m) := by
  intro i lo hi
  by_cases h : i < s+n
  · exact a i lo h
  · exact b i (by omega) (by omega)
private def page (s : Nat) (h : Scope s 4 := by exact fromCheck (by decide +kernel)) : PLift (Scope s 4) := ⟨h⟩
private def p0 := page 0
private def p4 := page 4
private def p8 := page 8
private def p12 := page 12
private def p16 := page 16
private def p20 := page 20
private def p24 := page 24
private def p28 := page 28
private def p32 := page 32
private def p36 := page 36
private def p40 := page 40
private def p44 : PLift (Scope 44 1) := ⟨fromCheck (by decide +kernel)⟩
private theorem verified : Scope 0 45 := (join (join (join p0.down (join p4.down p8.down)) (join p12.down (join p16.down p20.down))) (join (join p24.down (join p28.down p32.down)) (join p36.down (join p40.down p44.down))))
theorem geometry (j : Fin 45) : Layout (Base420.distinctRow (rank j.val)) (permutation j.val) (tailVector j.val) :=
  of_decide_eq_true (verified j.val (Nat.zero_le _) (by omega))
theorem blocked (sound : WalkSound) (sweep : ∀ j : Fin 45,search (tailVector j.val)=true) :
    ∀ i∈ranks,Blocked i := by
  intro i mem
  rw [←ranks_match] at mem
  obtain ⟨j,_,e⟩ := List.mem_map.mp mem
  subst i
  exact row sound _ _ _ (geometry j) (sweep j)
end Tail
end FiniteModuli.Profile210

namespace FiniteModuli.Profile210

theorem tail_terminal (sweep : ∀ j : Fin 45,search (tailVector j.val)=true) :
    ∀ i∈Tail.ranks,Blocked i := Tail.blocked sound sweep
end FiniteModuli.Profile210
end

section
namespace FiniteModuli.Profile210
open Halves210

structure Node where
  fixed : Bool
  ps : List Nat
  ds : List (List Nat)
deriving Inhabited

def Node.go (s : Node) (n : Nat) := walk n s.fixed s.ps s.ds
def Node.next (s : Node) : List Node :=
  match s.ds with
  | [] => [s]
  | head::tail =>
    let w := allMasks s.ps
    let cands := (head.filter (unary w)).filter (fun y => s.fixed || y%7≤1)
    let rest := tail.map (List.filter (unary w))
    if rest.any List.isEmpty then [] else
    (cands.map (fun y => Node.mk (s.fixed || y%7!=0) (y::s.ps) (rest.map (List.filter (pairOK w y))))).filter
      (fun t => !t.ds.any List.isEmpty)

theorem Node.next_ok (s : Node) (n : Nat)
    (h : ∀t∈s.next,t.go n=true) : s.go (n+1)=true := by
  rcases s with ⟨fixed,ps,ds⟩
  cases ds with
  | nil =>
    have w := h ⟨fixed,ps,[]⟩ (by simp [Node.next])
    cases n <;> exact w
  | cons ys ds =>
    let w := allMasks ps
    let rest := ds.map (List.filter (unary w))
    let cands := (ys.filter (unary w)).filter (fun y => fixed || y%7≤1)
    change (rest.any List.isEmpty || cands.all _) = true
    by_cases full : rest.any List.isEmpty=true
    · simp [full]
    · rw [Bool.eq_false_iff.mpr full,Bool.false_or]
      apply List.all_eq_true.mpr
      intro y mem
      let t := Node.mk (fixed || y%7!=0) (y::ps) (rest.map (List.filter (pairOK w y)))
      change (t.ds.any List.isEmpty || t.go n)=true
      by_cases fail : t.ds.any List.isEmpty=true
      · simp [fail]
      · rw [Bool.eq_false_iff.mpr fail,Bool.false_or]
        apply h t
        change t∈(if rest.any List.isEmpty then [] else _)
        rw [if_neg full]
        apply List.mem_filter.mpr
        exact ⟨List.mem_map.mpr ⟨y,mem,rfl⟩,by simp [Bool.eq_false_iff.mpr fail]⟩

def startNode (v : Nat) : Node := ⟨false,[seed v],domains v⟩
def cuts (v : Nat) := (startNode v).next.flatMap Node.next
def testCut (v j : Nat) : Bool := ((cuts v)[j]?.map (fun t => t.go 5)).getD true

theorem of_cuts (v : Nat) (m : Nat) (len : (cuts v).length=m)
    (h : ∀ j : Fin m,testCut v j.val=true) : search v=true := by
  change (startNode v).go (5+1+1)=true
  apply Node.next_ok
  intro s hs
  apply Node.next_ok
  intro t ht
  have member : t∈cuts v := List.mem_flatMap.mpr ⟨s,hs,ht⟩
  obtain ⟨i,hi,eq⟩ := List.getElem_of_mem member
  have checked := h ⟨i,len ▸ hi⟩
  simpa only [testCut,List.getElem?_eq_getElem hi,eq,Option.map_some,Option.getD_some] using checked
end FiniteModuli.Profile210
end

section
namespace FiniteModuli.Profile210
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem source0 : search (tailVector 0)=true := by decide +kernel
end FiniteModuli.Profile210
namespace FiniteModuli.Profile210
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem source1 : search (tailVector 1)=true := by decide +kernel
end FiniteModuli.Profile210
namespace FiniteModuli.Profile210
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem source2 : search (tailVector 2)=true := by decide +kernel
end FiniteModuli.Profile210
namespace FiniteModuli.Profile210
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem source3 : search (tailVector 3)=true := by decide +kernel
end FiniteModuli.Profile210
namespace FiniteModuli.Profile210
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem source4 : search (tailVector 4)=true := by decide +kernel
end FiniteModuli.Profile210
namespace FiniteModuli.Profile210
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem source5 : search (tailVector 5)=true := by decide +kernel
end FiniteModuli.Profile210
namespace FiniteModuli.Profile210
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem source6 : search (tailVector 6)=true := by decide +kernel
end FiniteModuli.Profile210
namespace FiniteModuli.Profile210
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem source7 : search (tailVector 7)=true := by decide +kernel
end FiniteModuli.Profile210
namespace FiniteModuli.Profile210
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem source8 : search (tailVector 8)=true := by decide +kernel
end FiniteModuli.Profile210
namespace FiniteModuli.Profile210
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem source9 : search (tailVector 9)=true := by decide +kernel
end FiniteModuli.Profile210
namespace FiniteModuli.Profile210
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_10_0 : testCut (tailVector 10) 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_10_1 : testCut (tailVector 10) 1=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_10_2 : testCut (tailVector 10) 2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_10_3 : testCut (tailVector 10) 3=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_10_4 : testCut (tailVector 10) 4=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_10_5 : testCut (tailVector 10) 5=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_10_6 : testCut (tailVector 10) 6=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_10_7 : testCut (tailVector 10) 7=true := by decide +kernel
theorem source10 : search (tailVector 10)=true := by
  apply of_cuts _ 8 (by decide +kernel)
  intro k
  fin_cases k
  · exact cut_10_0
  · exact cut_10_1
  · exact cut_10_2
  · exact cut_10_3
  · exact cut_10_4
  · exact cut_10_5
  · exact cut_10_6
  · exact cut_10_7
end FiniteModuli.Profile210
namespace FiniteModuli.Profile210
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem source11 : search (tailVector 11)=true := by decide +kernel
end FiniteModuli.Profile210
namespace FiniteModuli.Profile210
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_12_0 : testCut (tailVector 12) 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_12_1 : testCut (tailVector 12) 1=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_12_2 : testCut (tailVector 12) 2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_12_3 : testCut (tailVector 12) 3=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_12_4 : testCut (tailVector 12) 4=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_12_5 : testCut (tailVector 12) 5=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_12_6 : testCut (tailVector 12) 6=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_12_7 : testCut (tailVector 12) 7=true := by decide +kernel
theorem source12 : search (tailVector 12)=true := by
  apply of_cuts _ 8 (by decide +kernel)
  intro k
  fin_cases k
  · exact cut_12_0
  · exact cut_12_1
  · exact cut_12_2
  · exact cut_12_3
  · exact cut_12_4
  · exact cut_12_5
  · exact cut_12_6
  · exact cut_12_7
end FiniteModuli.Profile210
namespace FiniteModuli.Profile210
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem source13 : search (tailVector 13)=true := by decide +kernel
end FiniteModuli.Profile210
namespace FiniteModuli.Profile210
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem source14 : search (tailVector 14)=true := by decide +kernel
end FiniteModuli.Profile210
namespace FiniteModuli.Profile210
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem source15 : search (tailVector 15)=true := by decide +kernel
end FiniteModuli.Profile210
namespace FiniteModuli.Profile210
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem source16 : search (tailVector 16)=true := by decide +kernel
end FiniteModuli.Profile210
namespace FiniteModuli.Profile210
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem source17 : search (tailVector 17)=true := by decide +kernel
end FiniteModuli.Profile210
namespace FiniteModuli.Profile210
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_18_0 : testCut (tailVector 18) 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_18_1 : testCut (tailVector 18) 1=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_18_2 : testCut (tailVector 18) 2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_18_3 : testCut (tailVector 18) 3=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_18_4 : testCut (tailVector 18) 4=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_18_5 : testCut (tailVector 18) 5=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_18_6 : testCut (tailVector 18) 6=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_18_7 : testCut (tailVector 18) 7=true := by decide +kernel
theorem source18 : search (tailVector 18)=true := by
  apply of_cuts _ 8 (by decide +kernel)
  intro k
  fin_cases k
  · exact cut_18_0
  · exact cut_18_1
  · exact cut_18_2
  · exact cut_18_3
  · exact cut_18_4
  · exact cut_18_5
  · exact cut_18_6
  · exact cut_18_7
end FiniteModuli.Profile210
namespace FiniteModuli.Profile210
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem source19 : search (tailVector 19)=true := by decide +kernel
end FiniteModuli.Profile210
namespace FiniteModuli.Profile210
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem source20 : search (tailVector 20)=true := by decide +kernel
end FiniteModuli.Profile210
namespace FiniteModuli.Profile210
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem source21 : search (tailVector 21)=true := by decide +kernel
end FiniteModuli.Profile210
namespace FiniteModuli.Profile210
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem source22 : search (tailVector 22)=true := by decide +kernel
end FiniteModuli.Profile210
namespace FiniteModuli.Profile210
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_23_0 : testCut (tailVector 23) 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_23_1 : testCut (tailVector 23) 1=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_23_2 : testCut (tailVector 23) 2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_23_3 : testCut (tailVector 23) 3=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_23_4 : testCut (tailVector 23) 4=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_23_5 : testCut (tailVector 23) 5=true := by decide +kernel
theorem source23 : search (tailVector 23)=true := by
  apply of_cuts _ 6 (by decide +kernel)
  intro k
  fin_cases k
  · exact cut_23_0
  · exact cut_23_1
  · exact cut_23_2
  · exact cut_23_3
  · exact cut_23_4
  · exact cut_23_5
end FiniteModuli.Profile210
namespace FiniteModuli.Profile210
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem source24 : search (tailVector 24)=true := by decide +kernel
end FiniteModuli.Profile210
namespace FiniteModuli.Profile210
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_25_0 : testCut (tailVector 25) 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_25_1 : testCut (tailVector 25) 1=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_25_2 : testCut (tailVector 25) 2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_25_3 : testCut (tailVector 25) 3=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_25_4 : testCut (tailVector 25) 4=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_25_5 : testCut (tailVector 25) 5=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_25_6 : testCut (tailVector 25) 6=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_25_7 : testCut (tailVector 25) 7=true := by decide +kernel
theorem source25 : search (tailVector 25)=true := by
  apply of_cuts _ 8 (by decide +kernel)
  intro k
  fin_cases k
  · exact cut_25_0
  · exact cut_25_1
  · exact cut_25_2
  · exact cut_25_3
  · exact cut_25_4
  · exact cut_25_5
  · exact cut_25_6
  · exact cut_25_7
end FiniteModuli.Profile210
namespace FiniteModuli.Profile210
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem source26 : search (tailVector 26)=true := by decide +kernel
end FiniteModuli.Profile210
namespace FiniteModuli.Profile210
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_27_0 : testCut (tailVector 27) 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_27_1 : testCut (tailVector 27) 1=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_27_2 : testCut (tailVector 27) 2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_27_3 : testCut (tailVector 27) 3=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_27_4 : testCut (tailVector 27) 4=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_27_5 : testCut (tailVector 27) 5=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_27_6 : testCut (tailVector 27) 6=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_27_7 : testCut (tailVector 27) 7=true := by decide +kernel
theorem source27 : search (tailVector 27)=true := by
  apply of_cuts _ 8 (by decide +kernel)
  intro k
  fin_cases k
  · exact cut_27_0
  · exact cut_27_1
  · exact cut_27_2
  · exact cut_27_3
  · exact cut_27_4
  · exact cut_27_5
  · exact cut_27_6
  · exact cut_27_7
end FiniteModuli.Profile210
namespace FiniteModuli.Profile210
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_28_0 : testCut (tailVector 28) 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_28_1 : testCut (tailVector 28) 1=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_28_2 : testCut (tailVector 28) 2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_28_3 : testCut (tailVector 28) 3=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_28_4 : testCut (tailVector 28) 4=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_28_5 : testCut (tailVector 28) 5=true := by decide +kernel
theorem source28 : search (tailVector 28)=true := by
  apply of_cuts _ 6 (by decide +kernel)
  intro k
  fin_cases k
  · exact cut_28_0
  · exact cut_28_1
  · exact cut_28_2
  · exact cut_28_3
  · exact cut_28_4
  · exact cut_28_5
end FiniteModuli.Profile210
namespace FiniteModuli.Profile210
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem source29 : search (tailVector 29)=true := by decide +kernel
end FiniteModuli.Profile210
namespace FiniteModuli.Profile210
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem source30 : search (tailVector 30)=true := by decide +kernel
end FiniteModuli.Profile210
namespace FiniteModuli.Profile210
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem source31 : search (tailVector 31)=true := by decide +kernel
end FiniteModuli.Profile210
namespace FiniteModuli.Profile210
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_32_0 : testCut (tailVector 32) 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_32_1 : testCut (tailVector 32) 1=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_32_2 : testCut (tailVector 32) 2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_32_3 : testCut (tailVector 32) 3=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_32_4 : testCut (tailVector 32) 4=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_32_5 : testCut (tailVector 32) 5=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_32_6 : testCut (tailVector 32) 6=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_32_7 : testCut (tailVector 32) 7=true := by decide +kernel
theorem source32 : search (tailVector 32)=true := by
  apply of_cuts _ 8 (by decide +kernel)
  intro k
  fin_cases k
  · exact cut_32_0
  · exact cut_32_1
  · exact cut_32_2
  · exact cut_32_3
  · exact cut_32_4
  · exact cut_32_5
  · exact cut_32_6
  · exact cut_32_7
end FiniteModuli.Profile210
namespace FiniteModuli.Profile210
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem source33 : search (tailVector 33)=true := by decide +kernel
end FiniteModuli.Profile210
namespace FiniteModuli.Profile210
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_34_0 : testCut (tailVector 34) 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_34_1 : testCut (tailVector 34) 1=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_34_2 : testCut (tailVector 34) 2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_34_3 : testCut (tailVector 34) 3=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_34_4 : testCut (tailVector 34) 4=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_34_5 : testCut (tailVector 34) 5=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_34_6 : testCut (tailVector 34) 6=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_34_7 : testCut (tailVector 34) 7=true := by decide +kernel
theorem source34 : search (tailVector 34)=true := by
  apply of_cuts _ 8 (by decide +kernel)
  intro k
  fin_cases k
  · exact cut_34_0
  · exact cut_34_1
  · exact cut_34_2
  · exact cut_34_3
  · exact cut_34_4
  · exact cut_34_5
  · exact cut_34_6
  · exact cut_34_7
end FiniteModuli.Profile210
namespace FiniteModuli.Profile210
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem source35 : search (tailVector 35)=true := by decide +kernel
end FiniteModuli.Profile210
namespace FiniteModuli.Profile210
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem source36 : search (tailVector 36)=true := by decide +kernel
end FiniteModuli.Profile210
namespace FiniteModuli.Profile210
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem source37 : search (tailVector 37)=true := by decide +kernel
end FiniteModuli.Profile210
namespace FiniteModuli.Profile210
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_38_0 : testCut (tailVector 38) 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_38_1 : testCut (tailVector 38) 1=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_38_2 : testCut (tailVector 38) 2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_38_3 : testCut (tailVector 38) 3=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_38_4 : testCut (tailVector 38) 4=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_38_5 : testCut (tailVector 38) 5=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_38_6 : testCut (tailVector 38) 6=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_38_7 : testCut (tailVector 38) 7=true := by decide +kernel
theorem source38 : search (tailVector 38)=true := by
  apply of_cuts _ 8 (by decide +kernel)
  intro k
  fin_cases k
  · exact cut_38_0
  · exact cut_38_1
  · exact cut_38_2
  · exact cut_38_3
  · exact cut_38_4
  · exact cut_38_5
  · exact cut_38_6
  · exact cut_38_7
end FiniteModuli.Profile210
namespace FiniteModuli.Profile210
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem source39 : search (tailVector 39)=true := by decide +kernel
end FiniteModuli.Profile210
namespace FiniteModuli.Profile210
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem source40 : search (tailVector 40)=true := by decide +kernel
end FiniteModuli.Profile210
namespace FiniteModuli.Profile210
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_41_0 : testCut (tailVector 41) 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_41_1 : testCut (tailVector 41) 1=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_41_2 : testCut (tailVector 41) 2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_41_3 : testCut (tailVector 41) 3=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_41_4 : testCut (tailVector 41) 4=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_41_5 : testCut (tailVector 41) 5=true := by decide +kernel
theorem source41 : search (tailVector 41)=true := by
  apply of_cuts _ 6 (by decide +kernel)
  intro k
  fin_cases k
  · exact cut_41_0
  · exact cut_41_1
  · exact cut_41_2
  · exact cut_41_3
  · exact cut_41_4
  · exact cut_41_5
end FiniteModuli.Profile210
namespace FiniteModuli.Profile210
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_42_0 : testCut (tailVector 42) 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_42_1 : testCut (tailVector 42) 1=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_42_2 : testCut (tailVector 42) 2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_42_3 : testCut (tailVector 42) 3=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_42_4 : testCut (tailVector 42) 4=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_42_5 : testCut (tailVector 42) 5=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_42_6 : testCut (tailVector 42) 6=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_42_7 : testCut (tailVector 42) 7=true := by decide +kernel
theorem source42 : search (tailVector 42)=true := by
  apply of_cuts _ 8 (by decide +kernel)
  intro k
  fin_cases k
  · exact cut_42_0
  · exact cut_42_1
  · exact cut_42_2
  · exact cut_42_3
  · exact cut_42_4
  · exact cut_42_5
  · exact cut_42_6
  · exact cut_42_7
end FiniteModuli.Profile210
namespace FiniteModuli.Profile210
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_43_0 : testCut (tailVector 43) 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_43_1 : testCut (tailVector 43) 1=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_43_2 : testCut (tailVector 43) 2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_43_3 : testCut (tailVector 43) 3=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_43_4 : testCut (tailVector 43) 4=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_43_5 : testCut (tailVector 43) 5=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_43_6 : testCut (tailVector 43) 6=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut_43_7 : testCut (tailVector 43) 7=true := by decide +kernel
theorem source43 : search (tailVector 43)=true := by
  apply of_cuts _ 8 (by decide +kernel)
  intro k
  fin_cases k
  · exact cut_43_0
  · exact cut_43_1
  · exact cut_43_2
  · exact cut_43_3
  · exact cut_43_4
  · exact cut_43_5
  · exact cut_43_6
  · exact cut_43_7
end FiniteModuli.Profile210
namespace FiniteModuli.Profile210
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem source44 : search (tailVector 44)=true := by decide +kernel
end FiniteModuli.Profile210
namespace FiniteModuli.Profile210
theorem exhaust (j : Fin 45) : search (tailVector j.val)=true := by
  fin_cases j
  · exact source0
  · exact source1
  · exact source2
  · exact source3
  · exact source4
  · exact source5
  · exact source6
  · exact source7
  · exact source8
  · exact source9
  · exact source10
  · exact source11
  · exact source12
  · exact source13
  · exact source14
  · exact source15
  · exact source16
  · exact source17
  · exact source18
  · exact source19
  · exact source20
  · exact source21
  · exact source22
  · exact source23
  · exact source24
  · exact source25
  · exact source26
  · exact source27
  · exact source28
  · exact source29
  · exact source30
  · exact source31
  · exact source32
  · exact source33
  · exact source34
  · exact source35
  · exact source36
  · exact source37
  · exact source38
  · exact source39
  · exact source40
  · exact source41
  · exact source42
  · exact source43
  · exact source44
end FiniteModuli.Profile210
end

section
namespace FiniteModuli.DistinctLift420
theorem no_lift (i : Fin 1984) {A : Finset (ZMod 420)} (cube : CubeCRT.Cubes A)
    (P : Fin 9 → ZMod 420) (inj : Function.Injective P) (inside : ∀ j,P j∈A)
    (coord : ∀ j,(P j).val%30=baseAt (Base420.distinctRow i.val) j)
    (non : ∀ j k,j≠k → ¬IsUnit (P j-P k)) : False := by
  rcases DistinctPartition420.covers i.val i.isLt with c|c|c
  · exact DistinctConstants420.no_lift_nonunit i.val i.isLt c cube P inj inside coord non
  · exact DistinctCliques420.physical_of_quick
      (DistinctCliques420.complete_cliques i.val (Nat.zero_le _) i.isLt c) cube P inj inside coord non
  · exact Profile210.tail_terminal Profile210.exhaust i.val c cube P inj inside coord non
end FiniteModuli.DistinctLift420
end
end

section
open Finset
theorem OMA.solution : OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H3_R1.H1 := by
  intro A size zero gen non distinct
  classical
  by_contra collision
  have cube : FiniteModuli.CubeCRT.Cubes A := by
    intro z hz S hs T ht same
    by_contra diff
    exact collision ⟨z,hz,S,hs,T,ht,diff,same⟩
  obtain ⟨i,B,P,ok,inj,inside,coordinate,nonunit⟩ :=
    FiniteModuli.Base420.Distinct.distinct_profile size zero gen non cube distinct
  exact FiniteModuli.DistinctLift420.no_lift i ok P inj inside coordinate nonunit
end
