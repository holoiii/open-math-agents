import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H3_R1_H4_R1_H2_R1
import Mathlib

/-!
# Anchored collisions with both parity classes represented at least twice

Suppose all eight-generator subset sums at each anchor are distinct. Reduce
the nine entries modulo 30 and normalize by translation, a unit, and a
permutation. The two equal residues can be placed first. The canonical
prefix census leaves 4,687 rows. Distinct companions of the same parity
rule out the rows with exactly one odd entry, leaving 1,504 cases.

Two nonantipodal points of equal residue modulo 30 have different residues
modulo 7. Normalize these to zero and one. A signed difference of two
anchored subset sums gives a linear form in the remaining field
coordinates. When that form vanishes it imposes a parity equation modulo
60. The verified seven-way splits cover the affine space, and at every
leaf the parity constraints exclude each of the 256 normalized binary
assignments. The Chinese remainder theorem then gives the contradiction.
-/


section
namespace FiniteModuli
theorem gcd_unit_mul {N : ℕ} [NeZero N] (u : (ZMod N)ˣ) (x : ZMod N) :
    ((u : ZMod N)*x).val.gcd N=x.val.gcd N := by
  have hu : ((u : ZMod N).val).Coprime N := (ZMod.isUnit_iff_coprime _ _).mp (by simp)
  rw [ZMod.val_mul,Nat.gcd_rec N ((u : ZMod N).val*x.val) |>.symm,Nat.gcd_comm N]
  exact hu.gcd_mul_left_cancel _

theorem gcd_val_diff {N : ℕ} [NeZero N] (x y : ZMod N) :
    (y-x).val.gcd N = (Nat.dist x.val y.val).gcd N := by
  have nat_d (a b : ZMod N) (hle : a.val ≤ b.val) :
      (b-a).val.gcd N=(b.val-a.val).gcd N := by
    have eq : b-a=((b.val-a.val:ℕ):ZMod N) := by simp [Nat.cast_sub hle]
    rw [eq,ZMod.val_natCast,←Nat.gcd_rec,Nat.gcd_comm]
  by_cases hle : x.val≤y.val
  · simpa [Nat.dist,Nat.sub_eq_zero_of_le hle] using nat_d x y hle
  · have other := gcd_unit_mul (N:=N) (-1) (x-y)
    simp at other
    rw [other,nat_d y x (by omega)]
    simp [Nat.dist,Nat.sub_eq_zero_of_le (by omega : y.val≤x.val)]

end FiniteModuli
end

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
open Finset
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
end

section
open Finset

namespace FiniteModuli.CubeCRT420.Isolated

def properties (L : List (ZMod 420)) : Prop :=
  (∃ a ∈ L, ∃ b ∈ L, a ≠ b ∧ coordinate30 a = coordinate30 b) ∧
  (∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, a ≠ b → a ≠ c → b ≠ c →
    coordinate30 a = coordinate30 b →
    coordinate30 a ≠ coordinate30 c ∧ ¬(Nat.dist (coordinate30 c) (coordinate30 a)).Coprime 30)

theorem initial {A : Finset (ZMod 420)}
    (ht3 : ¬ ∃ r : Nat, 3 ≤ (A.filter fun x => x.val%30=r).card)
    (ht2 : ∃ r : Nat, 2 ≤ (A.filter fun x => x.val%30=r).card)
    (hn : ¬ ∃ r : Nat, 2 ≤ (A.filter fun x => x.val%30=r).card ∧
      ∃ x ∈ A, (Nat.dist (x.val%30) r).Coprime 30) : properties A.toList := by
  classical
  constructor
  · obtain ⟨r,hr⟩ := ht2
    obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp hr
    obtain ⟨ha,ar⟩ := mem_filter.mp ha
    obtain ⟨hb,br⟩ := mem_filter.mp hb
    exact ⟨a,mem_toList.mpr ha,b,mem_toList.mpr hb,ne,ar.trans br.symm⟩
  intro a ha b hb c hc ab ac bc eq
  let B := A.filter fun x => x.val%30=coordinate30 a
  have ma : a ∈ B := mem_filter.mpr ⟨mem_toList.mp ha,rfl⟩
  have mb : b ∈ B := mem_filter.mpr ⟨mem_toList.mp hb,eq.symm⟩
  have pair : 2 ≤ B.card := one_lt_card.mpr ⟨a,ma,b,mb,ab⟩
  refine ⟨?_, fun u => hn ⟨_,pair,c,mem_toList.mp hc,u⟩⟩
  intro same
  have mc : c ∈ B := mem_filter.mpr ⟨mem_toList.mp hc,same.symm⟩
  have sub : ({a,b,c} : Finset (ZMod 420)) ⊆ B :=
    insert_subset ma (insert_subset mb (singleton_subset_iff.mpr mc))
  have le := card_le_card sub
  have sz : ({a,b,c} : Finset (ZMod 420)).card=3 := by simp [ab,ac,bc]
  exact ht3 ⟨_,sz ▸ le⟩

theorem permuted {L T : List (ZMod 420)} (h : properties L) (perm : T.Perm L) : properties T := by
  obtain ⟨⟨a,ha,b,hb,ab,eq⟩,rest⟩ := h
  exact ⟨⟨a,perm.mem_iff.mpr ha,b,perm.mem_iff.mpr hb,ab,eq⟩,
    fun a ha b hb c hc => rest a (perm.mem_iff.mp ha) b (perm.mem_iff.mp hb) c (perm.mem_iff.mp hc)⟩

private def reduce30 : ZMod 420 →+* ZMod 30 := ZMod.castHom (by decide : 30 ∣ 420) _

private theorem value30 (x : ZMod 420) : (reduce30 x).val=coordinate30 x := by
  simp only [reduce30,ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.val_natCast,coordinate30_eq]

private theorem distance_unit (x y : ZMod 420) :
    (Nat.dist (coordinate30 x) (coordinate30 y)).Coprime 30 ↔ IsUnit (reduce30 y-reduce30 x) := by
  have h := ZMod.isUnit_iff_coprime (reduce30 y-reduce30 x).val 30
  rw [ZMod.natCast_zmod_val] at h
  rw [h]
  change _=1 ↔ _=1
  rw [gcd_val_diff,value30,value30]

theorem remapped {L : List (ZMod 420)} (h : properties L) (u : (ZMod 420)ˣ) (t : ZMod 420) :
    properties (L.map fun x => (u:ZMod 420)*(x-t)) := by
  let f (x : ZMod 420) := (u:ZMod 420)*(x-t)
  have inj : Function.Injective f := fun _ _ eq => sub_left_inj.mp ((Units.mulLeft u).injective eq)
  have unit : IsUnit (reduce30 (u:ZMod 420)) := u.isUnit.map reduce30.toMonoidHom
  have coord (x y : ZMod 420) : coordinate30 (f x)=coordinate30 (f y) ↔ coordinate30 x=coordinate30 y := by
    simp only [← value30,(ZMod.val_injective 30).eq_iff,f,map_mul,map_sub,unit.mul_right_inj,sub_left_inj]
  have dist (x y : ZMod 420) : (Nat.dist (coordinate30 (f x)) (coordinate30 (f y))).Coprime 30 ↔
      (Nat.dist (coordinate30 x) (coordinate30 y)).Coprime 30 := by
    rw [distance_unit,distance_unit]
    have diff : reduce30 (f y)-reduce30 (f x) =
        reduce30 (u:ZMod 420)*(reduce30 y-reduce30 x) := by simp only [f,map_mul,map_sub];ring
    rw [diff]
    exact ⟨isUnit_of_mul_isUnit_right, unit.mul⟩
  obtain ⟨⟨a,ha,b,hb,ab,eq⟩,rest⟩ := h
  refine ⟨⟨f a,List.mem_map.mpr ⟨a,ha,rfl⟩,f b,List.mem_map.mpr ⟨b,hb,rfl⟩,
    inj.ne ab,(coord a b).mpr eq⟩,?_⟩
  intro x hx y hy z hz xy xz yz cxy
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hz
  obtain ⟨diff,non⟩ := rest a ha b hb c hc (fun e=>xy (congrArg f e)) (fun e=>xz (congrArg f e))
    (fun e=>yz (congrArg f e)) ((coord _ _).mp cxy)
  exact ⟨fun e => diff ((coord _ _).mp e), fun co => non ((dist _ _).mp co)⟩

end FiniteModuli.CubeCRT420.Isolated
end

section
namespace FiniteModuli.CubeCRT420.Isolated
private theorem strip_le {a b : Nat} {L M : List Nat} (h : a::L≤b::M) :
    a≤b ∧ (a=b → L≤M) := by
  rcases lt_or_eq_of_le h with h|h
  · rcases List.cons_lt_cons_iff.mp h with before|⟨rfl,rest⟩
    · exact ⟨before.le,fun e=>False.elim (before.ne e)⟩
    · exact ⟨le_rfl,fun _=>rest.le⟩
  · cases h; exact ⟨le_rfl,fun _=>le_rfl⟩

theorem isolated_prefix (X : List (ZMod 420)) (ad : Admitted420 X)
    (dup : ∃ a∈X,∃ b∈X,a≠b ∧ coordinate30 a=coordinate30 b)
    (forbid : ∀ a∈X,∀ b∈X,∀ c∈X,a≠b → a≠c → b≠c → coordinate30 a=coordinate30 b →
      coordinate30 a ≠ coordinate30 c ∧ ¬(Nat.dist (coordinate30 c) (coordinate30 a)).Coprime 30)
    (least : ∀ k t,t∈(X.map coordinate30).take k → ∀u : Nat,u.Coprime 30 → ∀W : List Nat,
      W.Perm (((X.map coordinate30).take k).map (affine30 u t)) → (X.map coordinate30).take k≤W) :
    ∃ z T, X.map coordinate30=0::0::z::T ∧ 2≤z ∧ z<30 := by
  obtain ⟨a,ha,b,hb,ab,coord⟩ := dup
  have hb' : b∈X.erase a := (List.mem_erase_of_ne ab.symm).mpr hb
  let Y := a::b::((X.erase a).erase b)
  have perm : Y.Perm X := ((List.perm_cons_erase hb').symm.cons a).trans (List.perm_cons_erase ha).symm
  let r := coordinate30 a
  let f := affine30 1 r
  have zero (v : Nat) (h : v=r) : f v=0 := by
    subst v; simp [f,affine30]
  have front := least (X.map coordinate30).length r (by rw [List.take_length]; exact List.mem_map.mpr ⟨a,ha,rfl⟩)
    1 (by decide) ((Y.map coordinate30).map f) (by rw [List.take_length]; exact (perm.map coordinate30).map f)
  rw [List.take_length] at front
  change X.map coordinate30 ≤ f (coordinate30 a)::f (coordinate30 b)::_ at front
  rw [zero _ rfl,zero _ coord.symm] at front
  have n := ad.length
  obtain _|⟨x,X⟩ := X; · simp at n
  obtain _|⟨y,X⟩ := X; · simp at n
  obtain _|⟨z,T⟩ := X; · simp at n
  simp only [List.map_cons] at front ⊢
  have x0 := Nat.eq_zero_of_le_zero (strip_le front).1
  have y0 := Nat.eq_zero_of_le_zero (strip_le ((strip_le front).2 x0)).1
  have xy : x≠y := fun e => (List.nodup_cons.mp ad.nodup).1 (by simp [e])
  have xz : x≠z := fun e => (List.nodup_cons.mp ad.nodup).1 (by simp [e])
  have yz : y≠z := fun e => (List.nodup_cons.mp (List.nodup_cons.mp ad.nodup).2).1 (by simp [e])
  have h := forbid x (by simp) y (by simp) z (by simp) xy xz yz (x0.trans y0.symm)
  have ne0 : coordinate30 z≠0 := fun e => h.1 (x0.trans e.symm)
  have ne1 : coordinate30 z≠1 := by
    intro e; exact h.2 (by rw [x0,e]; decide)
  exact ⟨coordinate30 z,T.map coordinate30,by rw [x0,y0],by omega,Nat.mod_lt _ (by decide)⟩
end FiniteModuli.CubeCRT420.Isolated
end

section
namespace FiniteModuli.Base420.Priority16
open CubeCRT420
def weight (x : Nat) := 1 <<< (4*(29-x))
def score (xs : List Nat) := (xs.map weight).sum

def compareAff (u a : Nat) : List Nat → Nat → Nat → Bool
  | [],x,y => x<y
  | t::ts,x,y => compareAff u a ts (x+weight t) (y+weight (affine30 u a t))

private theorem weight_pow (x : Nat) : weight x=16^(29-x) := by
  simp only [weight,Nat.one_shiftLeft,pow_mul]
  rfl

private theorem bound_score (xs : List Nat) (a : Nat) (bound : ∀z∈xs,a≤z) :
    score xs ≤ xs.length*weight a := by
  induction xs with
  | nil => simp [score]
  | cons x xs ih =>
    have small : weight x≤weight a := by
      simp only [weight_pow]
      have h := bound x List.mem_cons_self
      exact Nat.pow_le_pow_right (by decide) (by omega)
    simpa only [score,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm (xs.length*weight a)]
      using Nat.add_le_add small (ih (fun z hz=>bound z (List.mem_cons_of_mem x hz)))

private theorem lex_head {a b : Nat} {L M : List Nat} (h : a::L≤b::M) :
    a≤b ∧ (a=b → L≤M) := by
  rcases lt_or_eq_of_le h with h|h
  · rcases List.cons_lt_cons_iff.mp h with t|⟨rfl,q⟩
    · exact ⟨t.le,fun e=>False.elim (t.ne e)⟩
    · exact ⟨le_rfl,fun _=>q.le⟩
  · cases h; exact ⟨le_rfl,fun _=>le_rfl⟩

private theorem score_le {xs ys : List Nat} (len : xs.length=ys.length) (short : ys.length≤9)
    (sorted : ys.Pairwise (·≤·)) (digits : ∀z∈ys,z<30) (lex : xs≤ys) : score ys ≤ score xs := by
  induction xs generalizing ys with
  | nil =>
    obtain rfl : ys=[] := List.length_eq_zero_iff.mp len.symm
    rfl
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      obtain ⟨xy,rest⟩ := lex_head lex
      obtain ⟨first,tail⟩ := List.pairwise_cons.mp sorted
      rcases Nat.eq_or_lt_of_le xy with rfl|lt
      · apply Nat.add_le_add_left (ih (by simpa using len) (by simpa using Nat.le_trans (Nat.le_succ _) short)
          tail (fun z hz=>digits z (List.mem_cons_of_mem _ hz)) (rest rfl))
      · have h := bound_score (y::ys) y (fun z hz=>by
          rcases List.mem_cons.mp hz with rfl|hm
          · exact le_rfl
          · exact first z hm)
        have growth : 16*weight y≤weight x := by
          rw [weight_pow,weight_pow,Nat.mul_comm,←pow_succ]
          have ysmall := digits y List.mem_cons_self
          exact Nat.pow_le_pow_right (by decide) (by omega)
        exact (h.trans ((Nat.mul_le_mul_right (weight y) (le_trans short (by decide : 9≤16))).trans growth)).trans
          (by simp [score])

private theorem compare_eq (u a : Nat) (r : List Nat) (x y : Nat) :
    compareAff u a r x y=decide (x+score r<y+score (r.map (affine30 u a))) := by
  induction r generalizing x y with
  | nil => simp [score,compareAff]
  | cons v vs ih => simp only [compareAff,ih,score,List.map_cons,List.sum_cons,Nat.add_assoc]

theorem canonical_false (r : List Nat) (a u : Nat) (short : r.length≤9)
    (least : ∀ W : List Nat,W.Perm (r.map (affine30 u a)) → r≤W) : compareAff u a r 0 0=false := by
  let T := r.map (affine30 u a)
  let W := T.mergeSort (fun a b=>decide (a≤b))
  have perm : W.Perm T := List.mergeSort_perm ..
  have len : r.length=W.length := by simpa [T] using perm.length_eq.symm
  have digits (z) (hz : z∈W) : z<30 := by
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp (perm.subset hz)
    exact Nat.mod_lt _ (by decide)
  have hs := score_le len (len ▸ short) (List.pairwise_mergeSort' _ _) digits (least W perm)
  rw [show score W=score T from (perm.map weight).sum_eq] at hs
  simpa [compare_eq] using hs
end FiniteModuli.Base420.Priority16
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

def reject (r : List Nat) (_z reason : Nat) : Bool :=
  if reason≤72 then
    let a := r[(reason-1)/8]?.getD 0
    let u := units[(reason-1)%8]?.getD 0
    Priority16.compareAff u a r 0 0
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

theorem reject_affine_false (r : List Nat) (z c : Nat) (short : r.length≤9) (hc : c≤72) (zero : 0∈r)
    (canon : ∀a∈r,∀u:Nat,u.Coprime 30 → ∀W:List Nat,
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
  simp only [reject,if_pos hc]
  exact Priority16.canonical_false r a u short (canon a ha u hu)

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
  · exact reject_affine_false r z c (by simp [r,ad.length]) aff zero canon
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

def AllowedPath (r : List ℕ) (low : ℕ) : List ℕ → Prop
  | [] => True
  | z::zs => low≤z ∧ z<30 ∧ (∀ c,reject (r++[z]) z c=false) ∧ AllowedPath (r++[z]) z zs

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
namespace FiniteModuli.Base420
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

end FiniteModuli.Base420
end

section
namespace FiniteModuli.Base420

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

end FiniteModuli.Base420
end

section
namespace FiniteModuli.Base420
private def isolatedLookup (pages : Array Nat) (w mask i : Nat) := ((pages[i/32]?.getD 0) >>> (w*(i%32))) &&& mask
private def isolated3DB : Array Nat := #[
0x1e002800300050006000800]
private def isolated3D := isolatedLookup isolated3DB 15 32767
def isolated3 (i : Nat) := isolated3D i
private def isolated6IB : Array Nat := #[
0x3011408604202880c005c02d01580a8052027013009404602201080c8022010007003401600a004801c00c005001800800200000,
0x103841d40c906582a81520a705302b411608a044821c10c08504701b40d606a034819c0cc06503181c009c04d025812809204702,
0x8043c21c10d086042c214109084041c20c105082040c20410108903c41e00ef07703b41d80eb07503a41d00e707303941c80e307,
0x8053c29c14d0a6052c2941490a4051c28c1450a2054826213009784b825a12c09584a8252128093849824a124091848826411108,
0x486a034e1a60d9064432018f0c7063431818b0c506243101870c306482e21700b785b82da16c0b585a82d01670b305942e41510a,
0x6883041620a10907c43e01ef0f707b43d81eb0f507a43e41d10e8073c39c1cb0e507243901d20d886c035e1ae0d686b03561aa0d,
0x88ac055e2ae1588a3852427113809bc4dc26d13909444a024f12709304a423111808bc45c22d11608ac454232108884041e20e10,
0x48d2068e3461a28d106863421a90cc466032f1970cb465632a1948ca064e3261928c906463221990c446242f11790b445a02d215,
0x30e947643911c78e3871a38b1c50e2070e3861c28e486e036e1b68dac6d43691b40d9c6ca3641b90d446a034f1a70d3469634a1a,
0x590288243f11f80fbc7dc3ed1f58fa87d03f21e88f4079e3ce1e68f2c7943c81e38f187a43b11d80ebc75c3ad1d58ea87503a71d,
0x892c0964491248123c91c49223891bc8dc472228914089e44e226912c8a443121810bc85c42d21590a8864411208103c81c40d20,
0x594a0a4e5262929490a64511288143ca1c50d286142ca145082839418a0a50428194449de4eb274139c9ca4e427193c89a24d225,
0x71634b1858b2c51620b245712b795b8ada56c2b595a8ad05672b31594ae45512a79538a9a54c2a59528a905472a31514a9e52d29,
0x698c8c2260f3071834c1860b30917c4bde5ee2f697b0bd65f22e8973cb9c5cd2e6172cb945d12d796acb545a82d91644b2058f2c,
0x51ba0dce6e63729b90de26d03671b34d986cb3651b1cd8c6c53621b0cda26b23489a48ce266f3391944c9e64e32918c4c5e62e31,
0x31d48e627303979cb8e5a72c3959ca8e507273931cc8e2270f3871c34e1870b3851c20e0e7063829c48de06ef3771bb4dd86eb37,
0x79eb8f5a7ac3d59ec8f227903c79e38f1a78c3c59e28f227703b79db8ed676a3b41dc8ea27503a79d38e9a74c3a59d28e907473a,
0x5a2a91508a74532295162891438a1410a483141820bd05c8314072048fe27f03f79fb8fda7f23e89f40f9e7ce3e61f2cfa47b13d,
0x4261d30c9924b7a53529694f496a4ad26090f485a4212248f0477a3b51d68ea47423bd19a8cb464231d18c8c546922bd15a8ac45,
0x927c53de9ee4f6a7b13d69ea4f8a73d39c9cb4e527213a49b14d7a6b935a9ac4d5a6a93509a64d9264531e98e4c6a63131698a4c,
0x52c2160cb0b5752ba15ceae6578ab45562a8f5472a454dca72528a93d49ca4d52928c545ea2e51628c9422a0f5072835418a0b50,
0x72e35718b8b5c92dc56deb6e5b6adb16d6b725a8ad3d69cb4d5a62d2d694b51597acad654b285992c45620b0f5872c35618b0b58,
0x6b1b18d6c72628b14189ec4e626b131896c4a628b0c185cc2d61630ad854c28618b0457debf15e72f4575ebae5d6aec9722b8f5c,
0x5b645aded6b6b8b53da96d4a6a8b4c5a20d1167833bd9dccf16673345960caf65732b5962c90647b239918c8b64931c58dec6e63,
0x7bb39d9aed1757bab9d58eab758ba45ce2e4f728b8b9c62e0f7073835c22def6f737b1bd6df16e7b739b9adcc6e5b745b62d8f6c,
0x544a224d12489144c62230f1868c2c612306e838c14606300f808bfb9fe2fd17d7bec5f1ef8e7c7bdc5ea2f31787bc45ddcef176,
0x347be39d1cc8e5c72238d1c58e8c6be35d1ac8d5c6aa3511a68d2c6923551888c645aa2d116e8a6452a2911468a2454625d12c89,
0x44b9a5cb2ea9644b1a5892d1957ca464dd26f927492e4a322f91748ae455228918c83e41d20b90548224231ef8f747ae3d51e88f,
0x5cf2278d3d19d74ec671d3919b74db26d53719a74d326953489a8ccba6553289934cc661d30c985cc2a611306988cbba5d92ea97,
0x554c6a1d50aa8454469d54f1a67533a9574b1a47522e915488a48d1ba8d746aa3451ba8a342ea0650228233ee9f44f9a7dd3cc9e,
0x7daaed516abb445a3ecdd64fb1758aec5f60bb055822c1f5eeaf5d7a2bcd5ebae4573eb575a8ad2d6bab1d56aab8d52aaa352ea9,
0xbbf75f2af5d78ebb5ddaee95748ba75caae4d72bb87dbaeddf6cbb6]
private def isolated6I := isolatedLookup isolated6IB 13 8191
private def isolated6PB : Array Nat := #[
0x7104c209441248241046208a416c62d0c5918b0315862a8c5418a431406278c4e189831286248c48188c31146220c4e109821284240846108a211042,
0xa985430a4613cc27184c30946124c24184630b65164a2c145628aa5150a29144f289c5130a25144928905118a22945a20b2416082b105420a4413c82,
0xc285650aaa151429284f509ca131425285b48b2916122b245548a89149227a44e4898912922b2054409e8139026204a4092816cc2d185930b06158c2,
0xb5459a0b1415682a505b90b3216242b485590a9216de2cbc5878acf155e2a3c5278b2e151c29384f70b6c16582c305660aac151829304f6098c16542,
0x6246a48f061d4c39186f30d861a8c34986630f251e0a3a147228de51b0a35146928cc51bc6360c6918cc31ef22de059c0b1816ec2c585ba8b35162a2,
0xa2952619ec351467a8cc51986351e57bcb4515ea2a945c18b4315e62b0c5518af295452ca4393c6f78e4c1bd836307450e4a1bd436287848ea91bd23]
private def isolated6P := isolatedLookup isolated6PB 15 32767
private def isolated6SB : Array Nat := #[
0x737ace2d5a4a0f73149418a4]
private def isolated6S := isolatedLookup isolated6SB 5 31
def isolated6 (i : Nat) : Nat :=
  let s := isolated6I i
  (((isolated6P (s &&& 255)) <<< 10) ||| ((isolated6S (s >>> 8)) <<< 25)) &&& 1073741823
private def isolatedRowIB : Array Nat := #[
0x15800a8005200270013000940048002200100007c00320018000b80058002a001400098004800220010000780038001a000b000500024000e00060002800100004000100,
0x508026001280092004880240011a008900440021c010c00820040801440098004b00250012400900047002300114008800420020000f00076003a001a800c4005e002e00,
0x9a804c0025c01250092004580228010e00850040001ec00f50079803bc01dc00ed006f0037001b000c1005b002d4016600b00057002b4015600a9005380294014800a200,
0xe580718038801bb00dc006cc036401b100d7006b0035401a100cf806500324019000c7806380318018a00c4806080302018000be005ec0292014500a1804f80278013700,
0x878142c0a0204f902780137c09a604c2025c812c40950049702e900edc0726038f01c580d20068802f9017800ae4056202a8014b8094c049a0247011f808d0041803d100,
0xc781e2c0f06077d03a401d100e620728038a81c040df206f0036f81f900ba405cc02e3816dc0b6405ad02d10164c0b1e058b02be815200a88053f029c014c40a50051502,
0xe60371c1b6e0db206f982fa417a40bcc05db82ec8171e0b8b05f9827a413a409b204d6826881326098f04c58252012880931047c827a40f9807b703d901eb40f44079303,
0x41041482098104b082484118208a10440821040ec207410310817840b82056102a08148409c204c1025081204080203e101708f983fa41fa40ff306f4837901bc00dd206,
0x79843b821da10de086e0436c21b210d8086a84318218210bf085c842e0216a10b30858042b8215a10ab085284288212810930849042442118108b084484220210c108308,
0xd8846b0235411a108cf84678231c118908c08460022f61143089f044f0226e1135089a044cc2260112e089584460221c110a08840440021fc10fd087d843e421f010f508,
0x9584c8c2644130e098404c0025fc12fd097c04bd825e612f0097784bb825da12eb097504b7c25b812db096c84b6025ae12b8095b04a882524128709e60472c238811ba08,
0x850540029fc14f80a7b053bc29dc14ed0a758537c29b214d70a5c0578c279613c609dd84ec4274413a109cf84e282706138209c084e0026fe1378099c04cd42668132e09,
0xc485e042f00177b0ba185cf82e6e17350b9805cb82e5a17250b9205f2c2b8c15c40ade856c42b42159f0ac1056042b00157f0abc054f02a6e15340a99854b82a5615220a,
0xe2076f43b761dcb0de206e7c373c1be30ce586718337619b10cd506684333e19810cbd865e833e417e30be885f2c2f8c17bd0bd885eb02f5417a10bcf85e782f1c178a0b,
0x1c080d8406620321017880b8405a202910140809c404c20251012080884040201f100f0807440102006100188008400220001025879203c4c1e250f10078743f961dc60e,
0x438821840fa20781039881c440e0206710320818440be205d102d8814840a2204f1027081304096204a102408118408a204410218810840822040101f080f44078203a10,
0x75083a441d020e0106f8837841b220d8106b8830c417e20bb105d082d8416420ae1056882b0415620aa1054882944142209e104d08260412820911045882284112208810,
0xad08524428a214410a1884e4426a21321098884c0425c212b1094884944218210b10850841c420a210210808840041fa20fa107c083d841ea20f31078883c041de20ed10,
0xe2086e0436c21b310d8886b8435a21ac10d5086a4434e21a310d108684433e219e10cd886684328219010c7886384318218910bf085f442f8217b10bd085cc42e2215c10,
0x6708b34459822cb116408b0c457e22ba115b08ac8455c22ad115588aa8455222a5115088a6045282291114708a3045162289114408a1c450c228511f18874c439a21c810,
0x9288c88462c230e118608c2846102302118008bf845fa22fa117c08bd845ea22f3117908bc445de22ee117688ba845cc22e2117008b7845b822d9116c08b5c45a422d011,
0xcf88e784734239911cc08e5c472c239411c808e38471a238c11c488df846f8237b11bd08ddc46b0235411a488d1446862341119c88cd446642330119708cac4654232911,
0xcf896604b2c25411297094a849ea24f312710937049b024cb12f288f8c47c223d811e988f34479623c911e408f10477023b311d888ebc475c23ac11d508e94474623a111,
0xa289d044e64272e139509c404e182702137f09be84dec26f5137a09bcc4de426f1137709ba84dcc26e2137009b704db026d4136789b384d9a26cc136589f244b5425a512,
0x7a8a3cc51de28ed14750a3a451c028de146c0a7b84fca27cd13e489ecc4f5e27ae13d509e944f46279f13cd89e644f30279713cb09e404f1a277e13bd89ddc4eb0275413,
0xc78a6385318298914be0a5ec52f4297314b88a57052b4294914a28a51052862939149a8a4c85260292e14958a4a8524a290c14858a428520a290214808a40051f428f814,
0xfa0a7a853ca29e414f18a77053b429d314e68a730539629c814d98a6c4535c29ad14d60a6a8535229a814d38a68c534429a114cf8a6785336299a14cc0a6585328299014,
0xf08bee05f662fb217d88bebc5f5c2faa17cd0be645f662db216d88b6685be82bee15f68afb057a02bcd15e48aee057662bb215d88aebc57462b9f15cd0ae6457202b7b15,
0xfa0c7b863d831ea18f40c79463c831e318f08c77063b431d318e68c730639631c918e40c710636631b118d70c6b4635831aa18d38c684633e31f417f70bfb45fd82fe517,
0x230d9146c8636421b1c8d8e06c6e36361b180d8bc6c5c362c1b140d89c6c4c36211b100d87c6c38361b1b0d0da4868de346d1a2b8d1306872342f1a160d06c6bca33e119,
0x4e0da686d3036971b4b0da506d2436911b478da286d1236881b430d9e86cf036751b388d9b06cd236671b328d9906cc6365f1b2d8d95c6cac36501b260d92c6c9036471b,
0x960dcac6e3a371a1b828dc086e0237001b7f0dbf06df436f81b798dba06dc636df1b6f0db646db036d61b5f0daf46d7636ba1b5c0dac86d6236b01b570dab06d56369e1b,
0xe60df2c6f8437c11be00dedc6f6637b11bd38de8c6f4437a11bcf8ddd46ee237681bb10dd806eb437491ba40dd0c6e76373a1b9c8dce06e6e37351b990dcc46e60372e1b,
0x7f0e3e071ec38f41c798e3ac71d038e61c720e38871b838d91c6c0e358718238b81c5b0e2c0714438921c488e2307114387c1c3c0e1d070e438711c310e18070be385e1c,
0x440ef2c736639b11cd38e68c7342399f1cc08e5f072e239661cad0e56072ac39451c9c8e4dc726a39321c980e4b87258392b1c8e8e468721c39051c820e408720239001c,
0x7b0f39879be3cd91ee60ee88773e3b741db30ed8076aa3b441d9a8ecb876563b1d1d8d0ec3876023afe1d7b0ebcc75c63adc1d6c8eb58756c3aae1d558ea5075223a891d,
0x980fcb87e3a3f1a1ffa0f7347b963db31ed88f69c7b423d9f1eb88f5687ab03d561ea28f4e47a6a3d321e988f4c07a5c3d2b1e8e8f4687a203d0f1e830f40079fc3cf81e,
0xac107d47fe83ff31fed0ff347f983fcb1fe10ff047f803fb71fd98fec47f4e3fa11fcf8fe747eea3f711fb40fd887ec03f5a1fa40fd147e883f431f9c8fce07e6e3f351f,
0xed91f688fb445cd22e61172c8b8445c122e0117cc87ba43da21e590edc874e43a121cf90fd083e641d320e810734839841cb20db906cc836441b120d1906888342419f20,
0x509227491284892244892240911e488b24431214890a0484e24261212c9094484824231211090844840241f120f4907448392417920b8904e4825241112080903e481b24,
0xe192704937049a324d0926509320498924c41261c930a497e24be125e8927249372499124ac920448f62478923b491bc48d9245f922f4916448b02456922ac915248a324,
0x5592aa895524aa7255292a9095444aa1254f12a6895304a96254a12a4895224a8e254692a3095164a8a254492a20950e4a86253c129cc94e44a7125309297c97a649cd24,
0x7492ba095ca4ae1256f12b7095b44ad9256c12b5c95ac4ad2256812b3c959a4acb256412b1895884ac1255f92aec95744ab8255b12ad495644ab1255812ab8955a4aac25,
0x9392c8c96444b1d258d12c58961c4b0b258512c20960e4b05258192c0896024b00257f12bf495f44af8257b12bd495e84af3257912bc495de4aee257692bb095d64aea25,
0xc112e0497004b7e25be12dec96f44b7925bc12ddc96e64b7125b592d7096b64b5a25ab92d40969a4b4925a192d0496724b37259a92cc896604b2e259612cac96544b2925,
0xe992f3497964bc925e312f1097724bb825db12ecc97624bae25d612ea897524ba725d212e8c97444ba125cf92e7897364b9a25cc12e5897284b9025c712e3097144b8425,
0xcf935809ab64d4526a1934d49a644d2e2695934749a2c4d02267b1339099c04cde266c93320997e4cb62659132b499564c9426489323899164c892643137b097c64bda25,
0x8093bf89dfa4efa277c13bd89dea4ef3277893bb89dda4eec277593ba89dca4ee0276f93b789db84ed9276c13b5c9dac4ed4276813b3c9d964fcd26dc1369c9b4a4da326,
0xb593d989eb44f5727a813d249e8a4f4427a193d049e724f35279913cc49e604f2e279593ca89e524f25279113c749e344f17278b13c4c9e204f0b278513c209e0a4f0227,
0xd893eb49f584faa27d413e9c9f464fa227d093e7c9f3c4f9b27cd13e609f2c4f9427c813e3c9f1a4f8927c313e109f024f7e27be93df09ef64f7a27bc93de09eee4f7127,
0x9a944c8a260512e2895944a4a250512728929448ca2445116288114400a1ec50f1287694380a1bc50d9286b947d09fdc4fe327f093f689fa64fc927e213ee49f704fb327,
0xcf94668a332519528ca14640a31c518a28c494620a30e518528c21460ca2fc517c28bd945e8a2f0517628b694588a2b0514f28a514524a290514528a1944e4a270513728,
0xca14e44a71c538d29c314e10a702537e29be94df0a6f6537929bc14fd0a3be51d428e994740a39a51cb28e194708a38251b828d8946bca35451a828d394694a34651a128,
0xd095e7caf3457982be5956e0ab6e55a12ac715624abe853f329f714fb0a7a653cd29e614f2ca79253b929dc14edca76653b129d794e8ca74453a129cf94e6ca734539629,
0xe49670cb38259b82cd196684b3e857f32bf715fb0afc657e12bee15f68afaa57d32be695f30af9657b92bdc15edcaf6c57b32bd895eb0af5457a92bd395e90af4657a22b,
0x7697bacbdd45ee62f7017b78bdb85ed92f6c17b5cbda85ed12f6817b34bd965fc92ed51767cba105cfe2e7a973ccb9a05ccf2ef716fb0b7b45bf42cea1674cb39a59cb2c,
0xbd17de0beee5f492fa297d0cbe725f352f9917cc0be5c5f2b2f9517ca4be445f162f8817c38be185f0a2f8417c10be005efe2f7d17be0bdec5ef52f7a17bc4bdde5eee2f,
0x6c98360c1ae60d630fa17fb8bfd45fe32fe997f34bf965fc92fe217ee0bf665fb12fd717eb0bf545fa12fcf97e6cbf345f982fca17e40bf1c5f8c2fc217e04befc5f7c2f,
0x9b984d4c26461303097184acc2546129309398494c2466122308e98468c22c61083080183f8c1fa60fa307c183d8c1ea60f33077983a8c1d260e5307098380c1bc60dc30,
0xc718634c318618a30c498618c308618230c098600c2fc617c30bd985e8c2f2617830bb985ccc2e2616b30ae18568c2ae615630a818534c292614730a29850cc282613930,
0xaa18fd0c3d861e530f198784c3b861da30ea9874cc39a61cb30e318710c37061b330d8986b0c35461a930d398690c34661a130cf98678c336619a30cc18658c328619030,
0xbb997d0c7dc63ec31e998f34c79663b831db18eccc76263af31d298e8cc742639f31cd98e68c732639731cb18e50c720638e31c218e04c6fc637c31bd98de0c6ee635831,
0xd21a68cd342699f34fa19fb8cfd467e533f199f4ccf9a67cb33e219ee0cf6667b133d719eb0cf4667a133cf99e78cf36679a33cc19e5ccf6665b132d51966ccb34659832,
0xcf9c504e25c7110387f1c3d4e1b071ec37f61b7d0d7c66bf434f71a7b0d3ca69e334f09a770d3b469d534e99a734d39669c634e21a6e0d36669b134d61a6a8d35269a734,
0x9c9e4d4f260792e3c959e4a8f24a79223c8d1e440f1fc78f53c769e3a8f1b278d83ce69df30efdc75c93ad99d6c8eb3e75f439e69cec8e75a733539959cf24e36671aa38,
0xdc1e6ccf36279ac3cd51e69cf342799f3ccd1e660f32879903cc79e638f31279863cc21e604f2f8797b3cbd1e5e4f2f079773cb89e568f2ae79503ca69e514f28879433c,
0xd51fe8cff3e7f9a3fcc1fe58ff627daa3ecd1f7d0f79a7bb33dd91eec4f7467b9f3dcc9ee58f7207b7e3dbd9eddcf6b07bf43cf21e78cf3b479d33ce69e730f39679c43c,
0xe0a16e10b428537429aa14c10a5685f441f0a0fd103c881e340f0a076903a681cd40e62072d039281c440dc206cd036281ac40d520685033e81f43fe69fee0ff667fb13f,
0xf9a276d139689b844d3a2685131c898944bd227d10fe687ee43f621f4d0f9a87cc43e5a1ecd0f6287a143cfa1e690f2c879043c7a1e390f1a878443c0a1ded0fa685cd42,
0xefa374d1b9a8dcb46e0a36e11b428df445f9a2fb917d88be345f0a2f7117b48bd545e9a2f3517988bcb45dc22ecd17628bac45d522e9d17488ba145cfa2e6917308bf444,
0xcc277d137e899f44bf9a5fb92fd897d34be825f352f9897cb4bd9a5ec52f42979f4bfa257b12ba095cd4ad9a56c92b6295af4acfa56652be893f448fa23f711fb48ff446,
0x112b081583eac1e560dab0695be8abdc55ed2afd153a6a9cd54e5aa7d14fdca5f451fa287b943b8a1d350e8287354398a1cb50dc286cd4358a1a750d228685433ea1cb4f,
0x2bab15958a8ac525628ab1395898ac4b56252b121588cac4556212b101587cac3c561dab0e9586aac325618ab0bd585cac2d5615ab0a95852ac2756132b0955848ac2356,
0x582b2b95956aca956542b29d5948aca25650ab26d5930ac945649ab2495922ac905646ab2315916ac8956442b21d590cac8456412b20158e8ac715633ab19558c4ac5f56,
0x982b4b95a56ad295693ab4915a46ad0e56852b40159fcacfd567dab3e159e6acef5675ab37959b8acdb566cab36159aeacc35660ab2fd5974acb8565b2b2d55966acb256,
0xe32b7115b7cadbd56ddab6e95b70adb156d1ab6855b3ead9456c5ab6295b08ad8256c02b5fd5af8ad5d56a4ab5155a86ad40569f2b4f15a72ad37569aab4d15a66ad3256,
0x48aba415d1aae8c5745aba255d10ae8757432ba0d5d04ae81573cab9e15ce8ae7157342b99d5ccaae6457312b97d5cbcae5b572d2b95d5cacafe356e9ab7355b98adc856,
0x752bb795db8aedb576cabb615daeaec85761abb055d80aebf575d2bae15d6eaeb6575aabacd5d64aeb057572bab55d56aea657522ba895d36ae98574aaba515d26ae9257,
0x9a2bccd5e64af3057972bcb55e56af295793abc995e48af23578b2bc415e1caf0c57852bc215e04af00577f2bbf55df6aefa577c2bbd95deaaef35778abbbd5ddaaeeb57,
0xe22bef95f7aafbc57ddabee95f70afb357d8abeb95f54afa357d0abe7d5f3caf9c57c62be015efeaf5d57a3abd195e8aaf4357a02bcf95e7aaf3c579cabcdd5e6caf3557,
0x482ca356512b2885943aca196764b19f58a22c4d5625cb0f65879ac371616eb0b658572c2ad6128b0925848ac2256110b08658f2abf8d5fa6afcd57e5abf215f8cafc557,
0x772cbb565d6b2ea5971acb7965b8b2d9596c2cb5d6586b2ba595c2cadd656cb2b55959acac96560b2af59572cab56556b2a95953aca916544b29f594daca616528b29259,
0x99accc96660b32e5996accad6652b3285993acc956648b32359912cc6d662cb31059872cc316614b30259802cbfd65fcb2fd597dacbe965f0b2f6597aacbcd65e2b2ef59,
0xca2ce41671cb38c59c4ace116706b38259c0ace0166feb37e59be2cded66f4b37859b22cd8966c2b36059afacd75669cb34659a1acd016678b339599baccd9666ab33459,
0x982d4b96a5ab52b5a93ad4956a48b5235afa2cf95679eb3cd59e5acf21678ab3c459df2cef56778b3bb59dd2cee16766b3b159d72cea96746b3a159d02ce7d673cb39c59,
0xc02ddf16ef6b77a5bfa2d7a96bc6b5d35ae6ad72d6b90b5c65adf2d6f56b62b5a35ad0ad67d6b3cb59c5aca2d6396b14b5825ac0ad6016af8b5785aa1ad4f16a6eb5355a,
0xddaeee97770bbb25dd8aeeb57742bb9f5dcf2eef9737ab9bc5cddae7396f96b7c85be22def96f7ab7bb5bd8adeb96f54b7a35bd0ade7d6f3cb78e5bc62de256f04b7815b,
0x32b018580bec059602bb015980aac1e55fe6aff2d7f90bfc45ffa2f7917ba6bdcd5ee5af7217b8ebdc45edf2f6f57b76bdba5efa2ef4d779abbcb5de42ef1d7788bbbd5d,
0x47b09fd84fcc27d613db09e184eec276613a309cd84e2c26b61353099d84ccc26561323098984c2c25f612f3096d84b4c259612bb095984aac27d603c301dd80cec06660,
0x45b12258910c48662b5b0d9186c4c36061afb0d7186b4c35861abb0d5586a8c35061a730c758636c31a617430b9985cac2e3617130b8585acc29e614eb0a6d8534c29961,
0x7b313d589e6c4e56271b138189b8c4db626cb135989a8c4d062623130d897ec4ba625b312d58964c4b16257312b58956c49e624d312618928c493624931245891cc48c62,
0x57b1a558fc2c5cd62e4b17218b88c5b362d7316a98b46c59f62cf315ad8ac0c54562a2315058a78c539629ab14c98a5cc52b628eb14418a18c5086281313f989fac4fa62,
0x8fb1c758e38c71b638d31c658e2ac7136388b1c3d8e1ac70b6384b1c058dfec6f9637bb1bc18dd2c6e8637331b958dc6c6e26370b1b7d8dbac6d66364b1b158d80c6b763,
0xb931dbd8edcc76c63b5b1d918ec4c76063afb1d758eb8c75b63ad31d618eaec75563aa31d4d8ea2c75063a7b1d398e90c74763a331d118e84c73f639b31cc58e50c72163,
0x80b23c191bec9ed63f4b1fa18fccc7e463f131f498fa0c7cf63e731f318f94c7c763e2b1ef18f6ec7b663dab1ed18f64c7b063d6b1ead8f44c7a063c9b1e3d8f16c78363,
0xb13258192bec95c64ad3256192aec95564a9b254992a2c95064a7b25399290c94764a2324fd9270c9366498b24a19242c920648fb24759238c91b648d32465922ac90b64,
0xf4b27a193ccc9e464f13274993a0c9ce64e632729938ec9c564de326dd936cc9b564d9326b59356c9a264d03264d931ec98b64c1b25d592e6c97164b7325b192d6c96464,
0xf8b2fb597c8cbd265e832f399798cbca65dbb2ec99744cb9365c7b2e2d9706cb7365b932dc596decb6b65b232d8996c0cb5d65ae32d6996b0cb5565a832d3997e6c9f164,
0xf9b378d9bc2cdcd66e4b37219b8ccdc466df336f59b76cdb766d9b36c59b5ccdaa66d1b36859b3ecd9e66cdb36419b1ecd8e66c6b36259b08cd8266c0b36019afecdf365,
0x56b5aadad30d6946b49b5a49ad22d7f36af7b57c5a7d2d3e869f334f89a79cd3ca69e2b4fcda3e2d1e868f134749a3a0d1ce68e534715a3e6cfe967f233f499f98cfc767,
0x4d36265b11ed9e56bf0b5f35af92d7c46bd9b5ebdaf5cd7aa6bd1b5e7daf3cd7586ba2b5d05ae80d73c6b9cb5cd5ae68d7326b9735cb5ae56d6c86b5fb5ad9ad64d6ae6b,
0xd53768dbb42dd9f6ecf37665bb30dd966eb036d75b6b0db556daa36dcdb2d6d9646cb136581b2bed95d6cae36569b2b0d9576caab6551b29cd91d6c8db6469b13ad89b6c,
0xa0b7cf1be72df356f9a37cc9be5cdf2d6f95b7c41be18df026f7f37bf5bdf4def96f7b37bd5bde6dee26f6e37b65bdb0dfcd6ee5b7711bb7cddbd6eddb76e9bb66ddb16e,
0xcfb8679c2aee15570a238505c278e1357097384adc23ae11a708838431c1f4e0f5706e38795bf9adfc96fe237ed9bf66dfb26fd737ea9bf46dfa06fcfb7e79beb0df456f,
0xf0b9f35cf94e7c973e439f11cf92e5aa72cfb97b9c7dae3e471f0b8f35c792e3b371d938ec1c75ee3aa71cfb8dbdc6b0e3ee70f2b8735c390e1b370d7386b5c354e1a370,
0xb0bad81d6beeb5d75ae3ad65d6b0eb5775aabad1dd68ceb367590bac7dd63ceb1d758dbac4dd622eaff757bbaba5d5d0eae375713ab75d7cae9e174f839fb9cfcae7e273,
0xadbb569dab0ed5776aabb551da90ed4676a23b509da6ced317697bb47dda3aed1b768d3b405d9f2ecdf76f43af41d79cebc575de3aed9d756eba075b9badb9d6c8eb6275,
0xf7bb7a1dbccedd276e83b73ddb9cedcc76e53b71ddb8aedbc76dbbb6d9db6aedb476d93b6c1db5aedab76d13b681dae6ed7176b73b5b1dac8ed6276b0bb581dabeed5c76,
0xcdbc661e3e6efef77f6bbf91dfa0efce77e53bef1df6eefb677da3bec9df60efad77d03bdc5ded6ef6477b13bd85dec0ef5f77aebbd71deb4ef5877abbbd55dfe6edf176,
0xe93cf41e79ef3ce79e63cf29e78ef3c579f2bc741e39cf1cd78e5bc729e390f1c578e23c6f9e37af1bc78ddbc6e9e366f1b278d8bc6b9e354f1a378d0bc681e33ef19e78,
0xb13ed81f6b6fb5a7dac3ed5df6aafb547dd6be689f288f9317cf8bdfcdebe2f5f07af7bd7a1ebcef5e47af13d741eb9cf5ca7ae2bd7cde7e2f3f079f43cf9de7c8f3e279,
0xf1bf735fb96fdc87ee33f6ddfb66fdb17ed73f6a9fb46fda17ecfbf679fb36fd987ef9befb5f7c8fbd27de73ef31f794fbb77dd93eeb5f744fba07db93edc5f6defb6b7d,
0xd54168e0b43059f82ccc17c607df03f380f8c07c203df01e880f34074203e6fff17ff83ffa1ffceffe47ff13ff49ffa0ffcf7fe73ff31ff94ffc77fe2bffcdfbd8fde57e,
0xe5c2f2617910bc485d9c2eba17550bf384f7c27b613a109ce84e5427ce0fdb07e483e941f420f9d07cc83e541fb60bd905e182e5c17260b7d05bd82ddc16ca0b6305af82,
0x8dc6dd232c3191e8c8dc62e6316f189f8c4dc624a326d171b8b49459e62cd916658b2bc5fc62bdf13f188f9c3fc61fc50fe586e74372e1b910df385f642f9617c30bcd85,
0x46c7a323d171e8a8f44c7a223d0d1e7c8f3c479d23ce51e718f37479b23cd71e678f32c79923cc51e608f2fc797a3cb91e5b8f2d479623caf1e568fb0c74da36671b1e8d,
0x79c7ba23dcd1ee48f71c7b8a3dbd1edc8f6cc7b623dad1ebf8f5ec7aea3d711eb68f5ac7ad23d671eb28f5847ab63d591eab8f5047a7a3d371e9a8f4a47a4a3d231e8f8f,
0xb147d823ebd1f5d8fad47d5a3eab1f438f9bc7cd63e671f2b8f8fc7c763e371f1a8f8847c3a3e191f088f82c7c0a3e011efe8f7ec7bf23df71efa8f7c47bda3deb1ef48f,
0x63c82fa417720b9905b482c6415d20ac9055c827a4139209b904d482524125209190464822a411320889043487123f831fbd8fddc7eba3f4f1fa38fd0c7e7a3f3b1f9c8f,
0x6cc8b6245ad23cc90e0486964345219f90cec85a642c1215e90ac48556428921359097484ae423b211b908d48412420320fe907e483da41e720e3906fc837241b320d690,
0x8ec8c6e462523109187c8c3a4619230b918448c1a460b2304918148c06460122ff917f48bf645f922fb917d48be645ed22f5917a48bce45cd22e49171c8b8a45bf22dc91,
0xd148e82473f239e91cec8e7246e9237291b8c8db646cd236491b1c8d8a46c3236091afc8d7a46bb235b91ac48d5a46ab2343919c48cde466d23359199c8cba4657231f91,
0x9c494d64a6725319297494ae4a41251d928dc946a4be723e591edc8f4a479f23cb91e448f1e478923c291e0c8f02477b23bc91ddc8ed6476723ae91d548ea2474b23a391,
0xe7c97364b9925cb92e44971e4b8925c292e0c97024b7b25bb92d6c96a24b4b25a392d14967e4b3d259d92ce495c64ad1256692b1c958a4ac1255e92aec95624aab254492,
0xe7ca732539729c794e14a702537929a294cfca7ce4fa527cc93e5c9ef64f7727a293cfc9e724ee5277193b149d824ebb275b93ac49d564fe725eb92f24977a4bb525d292,
0x744c24a62ab2f2b977a4bbce5dc72ee2975bcbaae5d252e9197454ba265d112ff396f2cb7925bb72dcb96e6caf3257912bc795e24af0a57812bbb95fb4a7ce53b529d294,
0xb3cdd9a6ec137589bab4dd566e6b372e9b95cdc766e3537069b80cdbfa6df336f69b79cdb926dc736e29be74d58a6abb35c899decce7a66c53337989b4c4ce6237310098,
0xb8d0d8a86c1435ea1ac50cce823d411ba0e64ff027fbb3dc09ecfcf6767b653b9f9db04ed6276ab3bc09cd14e67e733b395e9caace76e6f9937b29bd44de966f45379f9b,
0xf851f368f9947caa3e251f028f4b479fa3ced1ef28b45459ca2b0d15768aab45e5a1e750f36879943cba1e550f12878543c1a1e050ef6877743b3a1d950eaa873f439da1,
0xde54fc2a3cb51dba8ed5472ea3c94fcda7e653f1e9f894fc2a7e053eee9fb54dcba6e1537029b3f4d9da6f852f9697b74bcaa5f2d2736939949caa4e25270a938149bba4,
0xd257e76be075efcaf9ad74aeb9fd5cf6ae6e57366b97f5cb6ae56d72aeb9175c89aeed56f06b7815ba7adced6c16b5f95bf0acf2d6792b3b759f0abedd5f32ab8555c0aa,
0x71d9b72cdb366d8b36459afecd6d66b2b35759ab6cd5966abb34a59a4acd23668eb34659a2ecd156689b34359f6acb8363c1b0e0586cac34b61daafead7f06bf815fa7af,
0x745a39ad1cb68e3b4715a35ad39b67c4b3d9d9ebacf5567a9b3d259e7ecf3d6760b3aad9cd6ce5d672bb38859c32ce116707b381d9c0acdfd66fdb37d59bdacdeb66f3b3,
0x8d5af3ad39569c1b4de5a6a6d34f69a4b4d05a676d2d76964b4b15a586d2c1695fb4ae5a56ad2af6955b49b5a47ed23b691bb48d5a41ed20b6903b47fda3f2d1e968e9b4,
0xd1dbe86df3d6f9db7b8db58adac16d55b6ebdaf0ed7836bbfb5d4dae9ed7496b9db5b9dadc6d6d76b64b5b15ad82d6bf6b5eb5ae5ad6ad6b16b57b5aadac7ed63b6b1bb5,
0xabdd55aeaab7535ba975d4aeea3b751aba885d422ea057501ba7f5d3f6e9f574f6ba7add3cee9d374e5ba71dd372e9b374d8ba6b5d73ae79573d7b8e1dc706e37f71c4b7,
0xe4de6bef33f7960bcaade76eefad77cdbbd95debeef55779fbbb25dd7aeeb17735bb975dcaeee3776f6bbeddd732eb8975b3bad55d68aeb3f759ebab9dd5aeeac1755cba,
0xd05fe76fee77f71bfb6dfdaefed57f65bfb25fd8efec57f61bfb05fd7efebd7f5cbfac5fd5efeab7f44bf9c5fcdafe637f1dbf8ddfc6afdf97ee5bf71dff36fb937da3bd,
0xde6068b02e38162c0b0e058302b18155c0f9dffc2ffc97fdabfeb5ff56ffa57fcfbfe75ff32ff957fc7bfe1dff0aff837fc0bfde5fed6ff657fadbfd4dfe96ff497fa2bf,
0xe56171f0b8785c2c2e0616f30be783f0c1eae0f3f079d83ccc1e5e0f2b078983c0c1dae0ecf075583a9c1d260e8f074583a0c1cfe0e7b073b83f3c0e96073b039981cac0,
0xe963f3f1f978fc3c7d963eab1f4b8fa3c7cfe3f331b658da2c6b0635631aab8dc1c5d962e9716c58b58c5f2627cf0fdf87e4c3ede1f6b0f9d87f0c2eb617570b9f85ccc2,
0xe76958b4aafa51fd18de8e7b42aba12bcf7d67bd73fe79df0ceede770f37e799edcce665f2f2b93959fcaf9e4fc327b793dac9e764fb723c991dbc8eae4733238791c0c8,
0xd26f67f7b3bbd60ddaf6ed5f76c3b95ddcededf036f93b59fdad1ecf336389b1aad7cfebe7f5ab1adccd5e26aeab573fab60d5ae6ad5f56abab9ed4e769ef34ec5a75dd3,
0xf872f9397b7cbf0e4f2727c38fabc7cce3e571f138f81c7bce2d07179387e1c1efe0f27076f83b5c1f0dff26ff5b7f99bfcadfe76f7337b97bdcadee26f7037b5bbdaade,
0xa5f644bb203d8ffec7f763dbb1e7d8e7ec71f6733af85d7a5eb80f5bfbadf9d6f6eb79f5b93ad95d6c5eb5e75adbad5fd6abeb4ff5a6fad13d7f0eaf874fc3a3adcfe4e6,
0xb3f7587bac1dd4ceea5f744bba1bdcfeee73f738fbb99db9fedac76f77b3b3d9c0ecdaf669bb345d9a0eccff6677b2e9d970ecb3f658fb2c3d960ecaf76567b2abd94cec,
0x587d2abe958f3d2f93dbc9c9e5caf1e5786c3c33fe1caefcff7dc3bec1df70ee]
private def isolatedRowI := isolatedLookup isolatedRowIB 17 131071
private def isolatedRowPB : Array Nat := #[
0x614625146249462414623146229462a106291062810627906271062610625106249062410623106229062914428144271442614425144241442314429104281042710426104251042410423104229042,
0x828627a862728626286292462724626246252462b2062aa062a206292062820627a0627206262062520624a062a1862918628186279862718626186251862498624186231862a1462914627946271462,
0xa1482914828148279482714826148251482494824148231482a486294862c4062ac062a40629406293c6283c62c3862a38629386283862c3062ab062a306293062830627b0627306263062a286292862,
0x930827b0827308263082b2882a2882928827a882728826288252882a2482924827a4827248262482524827a08272082520824a082b1882a1882918828188279882718826188251882498824188231882,
0x924a27a4a2724a2624a2524a2720a2620a2520a24a0a2a18a2918a2798a2718a2618a2518a2498a2418a2714a2514a2494a2414a2b5082a5082b4882a4882a3c8293c82a3882938827b882b3082a3082,
0x628c2924c27a4c2724c2624c2524c2a20c2920c27a0c2720c2620c2520c24a0c2a18c2918c2618c2518c2498c2418c2a48a2a3ca293ca27b8a2a30a2930a27b0a2a28a2928a27a8a2728a2628a2528a2,
0x931427b142631427294293d227b9227b122929227a92272922629227b1027290262902529026250252502a3cc293cc2a38c2938c27b8c2a30c2930c27b0c2730c2630c2aa8c2a28c2928c27a8c2728c2,
0x628c5628c3524c3928a37a8a3628a3524a3618a3518a3498a3a49e2a4982a3d8293d82ac942a4942a3d4293d427b942ab142a3142]
private def isolatedRowP := isolatedLookup isolatedRowPB 20 1048575
private def isolatedRowSB : Array Nat := #[
0x92910521ca45528a25124a2c8451089211ca1b5436286e48da91b1237206d40d681b8e36dc6c38d261a0c35546a28d251a0a35906aa0d441a4834106,
0xdc11a8231045a08a41128234f461e8abd127a38e46dc8d3918722ce455c8a39127220e43dc8d3118622cc45588a31126220c43988c2916522aa45148,
0xa31326260c4bd8973138526ca4d549a2932525ca4f2c8dd91ab231646aa8c551ca237446a88c5116a229447248dc91a9231245a48ac9149225247208,
0xc613cb27164e2a9e513ba27344e289b513c927524e249b4935926924e209cbd387a6af4d1e993d3c7274e4e5c9c39367268e4c9c97b938626cc4d589,
0xcbd587aacf555eaa3d527aa0f571cadb95a72b2e561cab395472a4e541ca7b95c62b4c5618ab315562a8c5498a8314e6298c5614ab295452a4a5414a,
0xc595baab55566aac555ca2b7456a8acd158a2ad45568aa515c92b7256a4acc95892ad25564aa495292b9056e0ad415982b1055a0aac15482a50569ea,
0xdb99a7332e661ccb39957328e649cc8398f731ce6718cdb19a6330c6598ca31926320c63d8c7319bcab595730ade15ac2b385630ae595bb2b56566ca,
0xcd198a32d46568ca519c9337266a4ccc998932d26564ca49929339066e0cd4198832d06560ca41928338f669eccbd987b2cf655eca3d927b20f671cc,
0xd3dd97bb0f759eea3dd27ba0f751cee6d9cd337a66b4ce659bcb3596730cde19ac3338672ccdd99ab3336662cce559bab355662acb559ca337466a8c,
0xdd9dab3b36762cedd5d8abb9476e8ed51d9a3b1475a8ea51dc93b7276a4ecc9d893ad27564ea49d293b9076e0ed41d983b1075a0ea41d283b8f76dee,
0xb51f5a3e947f24fdc9fa93f327e24fb49f593e927ca4fe41fb83f507e20fb41f483e507e5efa3dfcdbb9a76f4ee65dacbb9876f0ed61d9c3b18772ce,
0xa521c9437286a50c4a16942b28525094a1cd3f7a7ef2fe61fbc3f587e70fc61fcb3f767eacfc59fcabf757eaafcd5f8abed57f28fdd1faa3f347e28f,
0xc5256a4ab495292e4a5a94b1295a52aca5494b9b87350dea1ad439987310de21ac4318872d0dda1ab4316872b0d5618ac2d587290dd21aa431485a90,
0xb569ca5354a6694c5296a539b97352dea5cccb7996b32e625bc4b5896712c625cb4b7696ad2cda58b4b9596eb2d5659acb1595ab2e525ba4b5496692,
0xe6abbd5779af315de2bac5738ae315e5abbb5716af374e6a9bd535aa7334de69acd398a6f14d6299c5318a72d4dda9ab5336a62d4e569bad355a62b4,
0x1bde79bc7358deb1ad6399c6f38d671cc6378c6b18deedcd5b7ab7336de6dacdb98b6f16d62d9c5b18b6ed6]
private def isolatedRowS := isolatedLookup isolatedRowSB 15 32767
def isolatedRow (i : Nat) : Nat :=
  let s := isolatedRowI i
  (((isolatedRowP (s &&& 255)) <<< 10) ||| ((isolatedRowS (s >>> 8)) <<< 30)) &&& 35184372088831
end FiniteModuli.Base420
end

section
namespace FiniteModuli.Base420.Isolated

def frontRow (k i : Nat) : Nat :=
  (if k=3 then isolated3 i else if k=6 then isolated6 i else if k=9 then isolatedRow i else 0)%2^(5*k)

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
  | 3 => 6
  | 6 => 1009
  | 9 => 4687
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

end FiniteModuli.Base420.Isolated
end

section
namespace FiniteModuli.Base420.Isolated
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
      let t := lzTag 6 0x307000065004b60080302e1000824008350000302a20000350085500803028100081400495000030203000055008650080301e1000824005450000301a2000025008450080300556008140008500003012300006500046008030101000824008350000300c2000035008550080300a10008140049500003006200005500865008030041000824005450000300020000250084500803004c6008140008500003 0x5cd1ea38a1aa13b1ca28a8991fb1da30a14a8aa1ba27a8998bc1ea38a1aa11b1ca28a89919b1da30a14a8aa1ba27a8998cc1ea38a1aa13b1ca28a8991fb1da30a14a8aa1ba27a89917c1ea38a1aa11b1ca28a89919b1da30a14a8aa1ba27a89920d1ea38a1aa13b1ca28a8991fb1da30a14a8aa1ba27a8998bc1ea38a1aa11b1ca28a89919b1da30a14a8aa1ba27a8998cc1ea38a1aa13b1ca28a8991fb1da30a14a8aa1ba27a89917c1ea38a1aa11b1ca28a89919b1da30a14a8aa1ba27a8998775b73b83783a83684d73471895a81595181695a81295185775672f82c82d82b84092592e92393f92492692295975873583283383182970775083d83e83c84f74e72a8887218887 x
      let c := t >>> 4
      let y := x >>> (t &&& 15)
      if c<128 then lzTape n y ((out <<< 7) ||| c) else
        let (run,z) := lzDistance (c-128) y
        let d := lzTag 5 0x5000094000f4000c30011400074000d4000a30005500084000e4000c30010400064000b4000a30012500094000f4000c30011400074000d4000a30004500084000e4000c30010400064000b4000a3 0x15a03713700714803713700702903713700714803713700701a037137007148037137007029037137007148037137007 z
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
  | 0 => 0x227192ffb001b25a828a29bef2510d2569df239f1867e3992422c44944c748fb55d8af542107ca315a0e8720ca4862a7da87b51183f05b5a51627535252bf6c43c63f57c3d0e3a0bfe713e5017bf7b945ff6a1cf101dade1ad6d76f2c34d5263fc7169d5da1d5fdb5483079b92dffb920fff04c3d7caa26e93e82f1d2c4e96a8f627daaa8854554eb3e1136c99c3c129e17e61b3cea838a849a9b2a5f80ea2343811fdd8472d576a9dab081dd3c5a7029a953a9158f8a60bfc9aff0334ed7b2d2309b48c3446a4fec0df96aa5a53672b5abaceff5a78efb19df6b130fff13fe68306a304af2ca68d0f1e634304224e9b3eec33e1a16dac90352a94075afe2e455abc03e84c5084c1947c18a20ce47bde673fd6697ffb6b3cefec6effd22c6965594523a6d2801ecb1a06854f683354033da3297d0b78167d2875babbe06756369628e514ba90685a9d2d428100d6734ed4e6c20e99b25e651eac6360c6fec13e1a16db392d428b04c647fc23156af08156f470cfa610530a0605508d6afcb4b5f96a412519428dec28b0e65126a554f9010c98c1d072eb007fe2c861a1f1eb2af59daa67f634e461e3f2c17faff07a8701039871ef036bb5ec768e809fd6da2b527ff94da50d855768b502ca9867cdf827434de1c54d27eff7bddfef77bedfeff7fbc21ffe543dc38ea1c21ede36838ac7b876438cfd9b7ec21e471bbdf54ec0aa3f8aa6e933dedb436dd43f76fa1ec2d6b748702dda6a4fe3a8702cd97b4b66cd275a0ad2b59cfc6db66fedb6625ed2712ff7d4a0bed4a869660f65ae642789293d7753f51101caadce3aae1b9afc7567fe0dfdff777f946fc227f5f65b4dabecd5f6b57d81c76b41f3f0ef3bff1fe1df07ebe948b943d93ced743b5cd7476ce7fd95efc0cfc1daacfb6a06c5db99280fd9b7eeda34beff7d53b432e846dec7faeaeb278f68067415180dbf574424032cdf01cc08119a51db601f8cca2281e919cfa334389df0cfb5552ae2794a10342d5399eb1bc3cef00f9f17c1bf13fa0b4db6a0afb320b2934172105a1fcdda5f16414f63cdda1ac0745658509b517e5fb8bf2fcc5f97fa92dcc3576b502fbb572b4cb9cc7d73b7f25d766b97341d75f61f7ce6cb4e068595cfc06fc26dc8d4ab27a8959a0955412aa8257680095a0a8c6bf05516a807f5e5437781f7721a0054913b673a484e9241fdd0ba117fc9227e295a591f3fd849c4c57e63070ca23e104564fdd256fbd0acebfe0d5fa691fde055fa07c1e2dcffea2fe79bb2e05f0e283ee06af001e4f2b43f2cedd0ffce413e61d506aafd79b91803fe7e040421
  | 1 => 0x11e4f7ed319630bdeca3bd6f3f3d1837d1837d1844f7a568132bfcd248dffdfde2c436005cc59f736c8fffa97be70d7fcebf44ef552fc8d2ffc3bc1fda83a01ed4c87afa124fa1577fc0aa1da4c0b7fadf95253addb838780bfea95333766ee9437c745d97781671bdbdd9be8314848a5707555b78b7514afc57567907feec50607164f3dd152f7491c27a80b96926ffc009451d7b8a324fc215fe5ea6d0c1f801a8d3c877f784519211ff5695261df9dbbfc65c365dc5cedddac0877b5576edf33a84ecbb9ca9314a94b5cc3f0a2d63f85eed4476bc417fafae89570e102cc6b3c5e510867d6fcafe37f747adaed7cd36b488e9b1ea12e36b5eb6b45a46673d7adb592afe7552085eb6d73edebad6d55ebcebc85bd7a86d6a2dabef5c43ebca4e81e4feb3ee3e88ab3db731955032cf6232edf15ef319685f53465d45dbc58cbb401972bae6ee5d2f57490f784794ff525bd30b378b6cac6de2f991e60585f4b0bc430166f1d517f505fa3d283528b1e8347a54a6be82db8fa54e51921207757e9561ae4afc8f482eab92b3fd9ed50e4143a2bc944301b2373ef20df792057c85af928c03a6f8f44efae976f8cbc532a3eb4a776b07f7ee09efd6145c1217af0499dad76837fdebbf3e845e0412af7820e25f0236e2e45bf87aef96c39c12fa30640c133ed8c0af801777fa948f247787770612e19f4bdc4abcbc72aef12f58b34dd0c186b86ffb788c6ad6de0185f281fefde8338847bc2126bffd74453ff5320766f77d4d915aee446e59f0fc362e8dbe39a27e236f744748edaa76e9909ff3b26ef70be8b69eb6ab089bd37fa4e25a7a5853089be3d4f7a54de1c4fd286939ffd3f939fdd3fdbe7fcfcfe1
  | 2 => 0x51d1dd114ff9da6d1d599363e266af7344fc4586b56629a76aa0379fbc364f9844b57a9ab988fe6237c7c987fc23d0b9a159778fee2ffa54e422f89c4c338f7d00fdb26945f0e49a16137b7936f64c5687facf36fb7c6dfef23759b3636ae416b8342e10e17287a65e8a3cb7c69eb5bee32ae05e94f2658eee70a0e2c0995c5288ed4c39686b23a6fed79ce198e54e5690a66f4df9e0007f44594c226f8b8b3d83341ee5ccbf4bb97f678b4a5f43a52b2b4c516282ad161b58acb554d70f5c5db6f02ed40719fa277d70bb7c71e29ed4774677af83962bb24c7bef5df2d21ed1d0e5d7aefcd99e285aaac80fba5d0d52ae12d2514aab7806179e079cba6696e43beda3354eb5378b26ef3c579cf058f3c4361e983b37bbea6b221fe192023a6f95aa98074dfafd13bd54bbb0ca696930ed0487af4199ee1ba60decde1c4c07fb2968587774337fd0ed31689816ff5bddf6fca2524477432282a280d0809867c00bbbd2a66ecf476e776f765fef0113edeec18910d9778f5dedbc180488a2170f6de10b6f1e877f786fc97f7847bc21
  | 3 => 0xb3d53ac8654998c721ca322a1cf0a7f72a4bb5fdfec7d9ee451af7facb37818796fedf612ad5747efec5169523b5bd66d4753fe1f61ca215ca0c65e42b2877c0ba2d4d985a7a5a1846aaf7aae7d437939377ae1054547793b89f45c93953f5eabd74b2a7ab1f5ea2e7d0bd72c85afb84c84394a9ffb779bb1779b9db7ba54f562efcf2d4b3ca9ffba12f59cfe379f3a1fd953f68e64b49bfad97825966f0679e0da54fc8d3dacecde153f8799602a78a37aff7b4a9f37d2a7fec2cd0b3d8f27e1992d23ee65ab9968611aabdea885f3c24f9edc812be2777ade7e7821e423f8dc05a782f6dfcfd1b7cbd2dcc2e7e0d4b9951bf6b45cc46dfb74557d8c73979d1bf3a9074af3ea6a4a7a86a4b36e50b605b9555a84816cbeaabb68de2f377d7601d51bf2c0e531598ea735ce86bda1af686ace176fe7432f33ceda378a2064fb39b0b9702dbc979abc118d946f9b177f3a100a1456d505b46fda9ed7acd3ddb9a5f68defb4a51bf0fd78eacabfba0793f8d6af569177abbe67be0d4b988b96d51513d888b28cf75e622e79f543ac88b41a92ddce93422fee272e445a888b59af58c445953fd496e66e66fe64ddeda95edfceddb251e606f1659516d90c39f20de74b9322ee45f3e4d42bb5e109af20b1e45befbc92d86be643797931e91aea167ea43c4225a95ced01a8fb77d45beaab42f525300e9bf5c997f83b2fa9ce5dd3caf7d9ed48dbf3da84c37fc1df9f90be00f236dd94795bcf9d0ca6f0e2603fdebbe5e42e0965e0565e0965e0217af04a4c5bf84ba1129ed0944ba0297866df002eef0e8dbcbd9de27770b797c680a33167e655de25db1462b89f6ae1bfede2252b6f00d7e4f91eff787de1
  | 4 => 0x21deece73518ef0ca4a8329781944e79339d0fcd448fff451dbcfc98b9fe4f8fd335f27365de9b2d4dabcc1ded71b546f60ef684c96e4b900dea9989e1b3ecf537787b4793f888af08a8a7adeee29e8bbc9e19cf7dd2e0e722e0b1d50fe358afb1a5873308f896b7d22bb686c891fa7c8d0e61ae6f16e207e2d39a9ea912833e5cb57d345b85c85659f4edc6a13ef0bfaf62efae1693147714f376aef06ee8864d8ceaf7cec8a674f2cfde9b6d627ea5f6efc3fc7a17a0eeaf527629ffd1b284e6697630585be26aeb2a7e7ff61130766f764ddfbad4dfcc9c7c1dbbddbe144d9191a3089be24f3e652b3b7cb83b3d90d88340d4bd6d50ac315cea84c47d2ddf2ff41efc14c9ae7989de62cf4a3bc45d1de9c03f6f9cade22ff87ffef0874decee8e777dcaa74ca45df5215dd1179ef742e76deee3ba1378d9607fb75cc4dce14645252454bb7cb902f390acbf78498b705650a0592dbf9d0bd8e2f4cb693d5c2e7a7b43d8357a44ff7130cfc3d7787070aabbd5637ba4af5dcede2e9152fa47bff0e083cfe005ddf14b2ba3bb86f4829b2d778970c59f196b86ff095b7833fe7bfde1
  | 5 => 0x114ebd80e2c44f79eaa9ecc1d6777b31e1cfd61c3581ef397181eb2fb8f64f6c4eb36d1748ff3dfd153fdf6962f4f58caa0c7fe1e86a6cdb69d159b0e1dd6d45955daf9434a5eea953bb5ef117f61df689b99bc9c9bbc4613b89edeef8d2c05f1bdba92bb703498b2cd7897d4d5b6cb9edbd72271347561f8dd06be6f3773aabc4a366cbde4339fa22c5df12cbdc787edcd6cbd778b3d36c76f4b5de0dca9751ed9072d3f80b511a13fa57c417e36ae4da79e8d8e7be3fac2dad18c62c631eb02d6ce4bc9f88da5a01546b612e1aa3ecf2d5eff7bfc68f9bfc4db4884afa3eef5bcfcf0a660e9bdd93766234dfcc9c7c6dbceb79461ae6fcf2603fd96a792bb4cb1fa6a52d35813cf15dfe799e62a80e3b4ae886ac7fc095de05aceed6f7daf2fb8f676b39bc389fbe97da46df2ea84c33f077fb596e150654cf801777bb4b39ab7cf535de2ce0ec7a6a9c06ffb7fbf7f8f272b78f7bfe7bfde1
  | 6 => 0x114cb52f6b518b55a83190639ecda0b0ed30301bbdaff0cb4d06196a886e896ab4907d40ed33a171fedcd52875fa4d4bf6d45afa78e5febebfafebf85d0c823ecda2815b1469f4220df61c62af6ae644788341daa107340831426a03ad0263aaa230c41d7b1c609fd44210e86bc602d06011ce1d4057dc608c6c40595c19cb9a20472d6c80bac608f202ad8c11d0e4e39d7b00cc05827c392c902b9e9682b9ab58c15957dd6920196415af56504d2154614673638fd098c214ac00b9a784c5f830d21c972c94e6b741d540d27c64c39d7507682da3d92603f00f45a97550e5dfd872eaa1c4324a0c915307635ccf555d1eca0908c55a95597a4b40b933191bb4de3915140f2add365a018d95f6e263d8a60cbe8d73b6012b449a4c017f7be86e0d9889a3a8c26cc2506cb8a000410838828c80484d997237124c6d40183a009be4a1ca938dc229e12c7c35b3806919af6e005c5e3188638d23d8e66c97b25e8d1ee419c728e97f8ddfd047c6a49b64edf87aa363fd52261f22f517dda96a48936aa9d6d8e78e66d9940124e426bd310eb0c751de35b9af0f3b94b7b5ae9010d80ce4da6edd6946bd9388b7ac9b364cdf83bde5630b186c35dc58994d6a4c37e2cee516a4a7a811b627a56a208374d45a246d10775896a46e56af5eb37bacb7f252addaf5db8d1f2bc25d2970f74ce41ab7461204d2e480fdc46ca82ce4a6b55bb6170575e5b88872326fc6690808434e1941c536cfda6951f99947a9a639898e0f131fdbb5cf3eb55a4f53087f76ea44688dad88d4b5ab5847332dc86fbfdef8a6ad3c64a5bea1c537f469bd8bb6bf882eff9ce6c226965aab5a2d4612f557bd2a6f8f937792a414aef8fa68ef4d053344df1fd232153075813bec8d3c7bf430b5851f0acd6b5edf0a33af7e1177c635a1d9cde01303fceddeee84b177cba853ccb0e1fc687b78ed7130cfc1dd6fdf80170b54a5778f7ae2bbdf6ff7fbfde1
  | 7 => 0x229ce4a3ba7bd50e889e3273ad5509e2355e79e3078a39e1547f28bc7accd7e3f5c1a6a9748281e7eabac79773ee3d032c79766c3dfc58f9298cf5461efeb4f5ca7d25a19e4fdc4ba8c540ae539e446078aded41c9714c1a8cbec6439469e1fe9e344421e426cae506806a550a701762ac484b027f945c3a286035180cde078a22306a3eca8dbc80336d0d790e21852d500feb318314b5f6c084a4ce60fc68f7b9e43273ba684f8ea1a92d3a2d042006553afefd9d65df2e6ed147519261f8374c7e87fe857d1c26d587fb7229a7a851c83b2ef96db659ad0e328269ba72c738d6f52cc3947262f47a3ab2678dc5e437138fa5c7d77b2fc9af62d09ed46ca419e1912d6b2c96b9965aaa196b293b95495355b327043c870c0f60dd040e2a1786f514dedc14fcc7bd8cec65de34950e7af0a4614a896d441e5d403ac6ae4a2c321ec25160969a9491f4395ab96694a431a97a31af600c3722f895331399a90371390b768cb216d50b2f135be8f48ad0436005cc016296030397e423cd750755b8847c7553ab2a6546d2a99592a990984856356876207c6ad307632497934a91ea612118ab57a315e0a209bdd430e2a375d4411672af2f1c33d2391f91843b04889cdb3e048099b3d1bc08293005fc0651988c3118ef184c29652e2bbd7e96dfed7c25e3b0498da88258df2a450f2a83d138e38c98b76890d40ee91e36d5c00b8bfb1c4292d22db225d2bd0324728c0421
  | 8 => 0xafeee523edc686edba0668627358f2d4be7adb56b6d3d8c5e5a0c81d0e2c29399b0c223eed2af9d9e670f5a957e48411deedc65925d105cf88fef141210b9890a49bf3d1eb686b88fb066e66d46544a34cc8cd06e262c0450c064649d19d7a9e4f20d2d14d84b8e8cd468d9633909af094b721559b5b1df3575ec23cc3996a012907b2c04ab5ed6ab7ad5baa85db412f5ca6f5d6be9259c7aeb04d07e824a3f425ac04d586bf617a106a5d40391d246aa6d72e990eb65d2813b0386e9120c18611156e948efa6a7931a0ab690e8d0194ba3136d4caeef126c3a1b6a721863d18065c7945b74930dff061d6a81306478346d383418558390d38359955c4d3e4a52e3f15a424c5bc9b03d19013051dcc98ae4c560d7a08db077cb94700a24318e200bc3ac1ad9790b12632b87ba62910357cf1466ce8d278577446be518a6caba44521b5643be96446fc25748e8ee8f01fedb686ed966a25924c64ecab737ab9924b9ee28f68abc39c908b7b2db4a5b09a126a5f3f1272ee98f924bd9f0c6841fc47a6913623442498db47ccf451cfbe11b7137da2960011baa381158822b11fc13203f4518d898a26ba8d559612115cd4735e94a33e592e8c8c62b27cc1d0df689352a7a9dc255db3896dfb10cdab4ac7c987fd3fcfe3fb8bf3fcff3fe7c229f8538c34c4cfeae50681fbf954e01020e9ec4a9c81e59dcdaad4ffd9b8cdb429452233b290c8bb6d6cd680e69a0942286f43ff1c09e375eecf81495e4bc09f47e4e3a151a1311deede233dd9ada2f8c4296136a96dad01c53a6d4882aac7d2edea06693cd44b9a78d047631dec8c59ca443e4a645a3e63425af63104b90ef00a4528d626bf14429eed12e94f659d1290d1c538c33707566680f5f8ef33140ef253d33ff158ff16c6f9a96197be6a37cadd71c64a39caae26492281b83311f444a42971502b7426fb796aa247257bb2e005c5c0018e3500fcd9aa2f9347b90671840421
  | 9 => 0x2ce9ecf66ec1c36835966c1e4224a9db56b2c63ae5beb2e54a33a8a5d1ad5c24682e54c20d316a7859019557134a4b5a6ee5bd7ac27ae89ac50cead165998372dbbc97e4629ae5ca5db5aae65dad60d6e2111e8ae6a540d5ef8fe6a47af8ff517e4426cbd3fd477c2140bdfa0cd33f5bcf3ea3669048958e923eb72ea2e76d21216a25f94a66bee5a798eb6287e224cd9bcee9358c970b49244865400ae6411573802edbf5a2f85723c347ce15d6df59d39147ca8d3c6db2a38e36c94dcf0452cb46d58c3fcedb47e254e5642fcab576c366c688c52eff28645d9e602aff4db564ac69e45e24c6f146475a979e7cd999475e3cb4c7d552c51684af5d3baed512ace3849556cb37212f98f2ce3af140108af5c6bc625c5dbadb5160dbee36d4af28724fcb8b2f97aa75732b2147c25a5c1a75c5905411935c16abf05573c221c24a81a3a765fb64df6a792b9531cd7e546228513d15bb32683268c4306fa42ac22df1dc86970b2c98ea0e1f817586b940781f105d7afcd7eab401dcc42a7d4631a30f072933997b7afb1578ed462cb65ec0eb0c086a946720f485172db348d565c15d2db21659a44539118cbc02e10c8c736786b9b5c20d45b2a346d66dda6ea68e7de52974da2ca7d3dc35d2531b8cd7b08f37389b27cfd1756b9f3e77e946af7251d9dd991ee731f47190c836557b98ae0daafdcd479ab3175cf7251a839188e20af31c7b99424dee6bd8898d83c3b6b6c35e7256fa93acea73d79909340e8bcc9228a3657fdb449ce5518924ada54031e40639644e618e50c290cd0f0676d183a23d24c5540fc484a4198965495b64f12032af0acd1689094d1db42b1df3a1b45b90a341a8c4f30eb1f6b5d5a89578c8946ade51462544a739b169362e4e5a5610e261bfe4a535a0ca58898ec4af4a2b41a36822ab1d6208d262dfc1dedca45d4da3b98689cc257a913f85011c917e8e7c25cdc8cb69af4c423884f0d8e55e4a630f1739c9dd23c8d4a33670f74dbf578521a25044b54e0aeacb4886accba62bd1b7a1ef780421
  | 10 => 0x7c35cdd8061a9cd819694dacdce60786530adc75792adb953caf268df1f43d40c719af61ccd94e575e608528c5eeab40cb1e9aa40cb77690a038e26363214a32c91c6b0c511c6d5ab190b03586aff3fad104412e224b8757eb51517b247a63cabf987073ed126b6dd68dd549d1f80e35cc430a5718a1ff3f563e3aa26054669108466222b41ae72ad61ad24b4481d03b60d492e86da6d6b0cd28122656b9e4c1894b87a540b2afdc90eb5eb648516361250b43321568324a4c76aebe0e6f06528248c12bc084970b4a43584ad6e4e02c12b5eab1b1743f94061c5ece21e5de21924088641c1a57868e28bc225554ee12910140b7ff94de095846b949d748d866878cd8aafded25a91a27712634486df0ac664f6d5ac4b4db9b57b202e2e27918327a5ef46ccba57c9933d7afcd9691dd0111d1ed131bb6e271813b2498e3326419a5f3e6a0a59a3cfa129720a5822188818c5965fdd04df294a52f532be39f9c41863965c4f178318b1158831e6d870a378d15f9a70cb0de063cf26937e7a3c9cebf3dc9065a7301d421d75542933373099d44dd50d8438e2479507292a564a57c63e4ae434b648f26247b6344c8c64ad01fec0330216b95943f3686e82bd7217da842ce78996d75ae76c85a1e0c67e66885c8d4ce760e5afe7a228f7b642cf9747acb071b0728642947e840fe42e6c00b9a784f9d231b3981d24840d02f86d2c0eaaa5653163440f0b690c5a05fe64cc6864cf8fc3f178d76930987e4c7511b2fae61301f84655460540285fb38fc2ffdb41f7c9efa38f3da9ccf414c8cb55a0a4a5e6d29ef18a40c432e4319483e5f8cf050a78187c21f9c790f47207c1472463842307207c95789d6adcebec13c8d0c844f1cc93005fc1861e503ad106076706a343de2e0d92421e346ccbe09f1ef6744be0280283880056c0427e2228a1ff517051812d7c02b66390b33d089f9670085f8cf1a97ca35b25fb49ee282b9e25cca385a695a0b94c65b8a2baa23c54a1bc1731cc155ab3696f5a5f7e27e7f60b9ac8d68c3be16525a4365c7dc7191e679b853c5ba31be8ddaddbac58317193e567ae395465b11fd9c90b2ebea4b67253afa9e7010357b5bca5adeb639b7ac42d734926d5195b08b5a36b035b496bcd3b9270ce3dca21904f202c72ade53831b0d51885461bfef914e25c842e8b74930df8b39546ac1072d7acd88c196aa83ac19550892a5dadb21912154d59388d5800f3a10a92691e9b2edab591f680312acf586f86a29837c3bd0b73719ae70e269ad72e6d3aa41de8158aca3834a6a1c59e9474a11a056a36d90a1b1d5ac55c8f748cf6cd089225a1a8cc8d5eb1cf723a6bb42a27a43acf320508a77230efaf405c2157c94e262dfd5a00c06ea609e12e98dc1dcfc2a07a5290db11e90a515d2e566d5eb48459cad5eb5690b82bab57393336aed84195ee40df5840421
  | 11 => 0x2e8b7364c462acb386ff2b983c8f5921fc5f7c0653f21e89e634822b1687f353d200fd446b46625e25feba08013ad619264a9d2b56737c25d2cafd6c0c30fff2a9b514eb8ba14eb0df742e84d5f9d124cba29d1fdf61be90b6f7eab30539cc88ea0760556fc4989b91ccceb5cfd6ce76a1272d47fac79d735f8d928c0e50d03679d458ceb58e1a531d81cd547d5b8c89757246f55aa7a514a196475cb1b55db30b2ce44374151fac7d1c60c11e848510de52e718922acafcc7d0cb990b418ab49ee83ef6832148d92507623bdc79929607083e4abc0e6457e23a8143939df89e129fac635a3360478e44f4e11436f6a289a4c142522d7299be12e3ded969001511dd23ad1b6efc8f098287fd2cbfdb5f00adc0c8599e880fe7b8c1bc608c480feb52a30ef859aa5fa39699e49f4222270d072ece231343713ab2ca1bfcc9c7d6f98219ceddb4ce403d5cc58b53cca2b35a18847ca0356735cde4225a014c735fdf51d513565292968521ea913b355f6ecea4ec50e2fa3cd6bafbb73c99fefd0b5e29311f1b0fd327578d9220e1a4345ee2ef2f181ec0b638527807c97d622591c28c5992cb072a38d61a680e5247e687089802fe0ae1c5ecd84b0741c12960f25e902de255802c9679eba56405022f55ff05ad1db81243911c5415e353d2226e85475a460afa6d07225234b46960fa480b8bebc463b2bbc60d8b1a57a31e684bdf2ec2671af6113001222283115b913540b72fab583a28773bd40e927d2460e90d4cb1a3b067307a4c66aeac00b99785a4621b83970c442cce6e271f0a142815a4e7ee635ae9ca95a54622cf273e710f0b494af0f85c8690f85fd8f3cf0ba983a1bee261f92f8aa0d06cd19b31075484d5c8888969046f92a2dbb8c0ff061eb70b4eb110e089c0494c78225d14a6a9ad04b58710ebd60381cb89867e0ef5f64a578b013dedb87265b6426ccf8cc42ac18c2d15f097b768c55f1014db11e9f114db8a9189b60497191484d845ac1434e46113f2ce5105e3188535a44222bb215d22210a420d1c4400b8431840421
  | 12 => 0x167c57405811238ae097671139cee27425a5c8c909c8b91aaabb2d0e723a9440c8a3068d8e0dc88346d64708fe15ac92aa8e2d183b1fe17a33d39b26a533914a4b6942e8acdacaac193dacbae92605c545f957a38e39c90dbd461cde461d2ef50c3952204973b46095cc11f6e2ff2ae1c5ecc60a778e2ea128b8bfa2f34afd5b979389189b45591e8b51a62e24913d20c80ba11627a4728e3f4642d73b0f44366d518b06ddcebcf125aaaaa5665b177cfbdedc853e4790859f5d80170d51db49c1cbe8ea1fe1108856210ca9211659f843b6d3a995eb7130cfc1dec125e1d7ba5c2c3471ce8e444316230e4d4c4c76208e4066d3251493543f3ed82a958de486c68d2181687cfa30a531c6114fc29c6c94cd7e70dca7ef7a92567d3e7a529db22c7bdca3de0dd061c5a15600056c0ab0573f5fd449a802d7f2646dc0cacbc3ab066c8f6f1faa4b8e15f348be617f624c650f5453222050ad9784478a4aad2bd18dcf5afa2915a0a8716ca3c97b120d5e78b5382494c96d91537828b0b3d08859d10fd5853a60d4e3e250472a5400f6c7aa27d19b90885930dfdcdcf3897646292dc64b6d3d1c6e8f31d83992ebcc97a5a8861f4b038c7a5154723de3e96061c421ff5493a52cfe135feb98ebfd569cb0286db56bd61923334a25f18049bf038e064291b58be72019f963f6a21db863060cbc203bd90ae6c44351877c31515021d6994e2600bfbd8d68cc47d918ef225424ba070719409429270cf48882647879c85d5e12f1d9c1dd2000ab068d748f4b20a00ac94d028a457808f74a5218d23088e6d602c2bec1b0326d6b760b8017170ae026e34012caababb6951827a5906f7c80421
  | 13 => 0x49f0dd0f563c524e9012beb5f18c4f9a5e90bda348856aadd40ffffa8a74cb48adbc0fd20a93912b17de0859ec00b9a580911137f76ff2ecf7fdfcd252abfd4bc495c646bc3a2b9910b64b1b60beb60b1e3d7e45307520207c59ca841f9ad90d4ac3319b6620249944b7408045f47a49a3d48a961601caf44a4230ebd1eac68e898baf1ebaf2a638c309da2e83132fa133ffef85fea2d929c05fea4c0b363016a38146c702ad287ab1a1be58e6b2b6ab05adf2e6b87e29f853b79ee0967dc38367f0b1dd654ff8a9ff6725fed2c8f0e536b9598fff69e04e51e63bf81e06653f5b86c2a7357af0290ac7d605d2b09e5b296fc8170978c73aeb06de81dcae8d78c014550ee5220b3e1dce0b97791893e16c6948d735a9db82e40ca3f3e5e049aa86ac69a5ad1e60ebeb195a3ba2b2bfe60a8f6b98f4977ce86d0ad09e2bb47cd4da3c6e33a670f484552f2ab079e689acdbaaf0e6dab44e8bf42bc2abdad4117c6c2ba5c223d233543edfe91d3140b8bcbf5b853d526ccb98b466f612b94535490d4cb8e42908f04fd593a50c88dc2de638b773e38f73c0b4321770abf8e1c31c473cb47d4a9d29d078f4e56e63c83162fad183a23e3aa26aa488b0929aa315f9acb2aff341124751db20b2dbb0797ed2b4cad73c98313e929311f578dcc1d6bd6c9085926a98e32481924a98e85d5c4c6f06528248c12bc08496189f46082ef1c0020d1ca2600bf8b4717b3d1683bdb0e09114a7b8706c90cc6242678e2a40855cf84b9b014235c2770151fa50f477b2aef8ac96a3845318936226c0b6ad2c8256812d4247c2d60b8017171e0c3183762dea5d31af464a442fcf780421
  | 14 => 0x2299a60bcfdd01e4b0506ff3938fadc7d9c56edde679cbc3b9da9ced2d45a52cabc2be50c8b48873d959eda9ce9e71e9e2038f4e84e509bfd47544d517313830528f6644c4d655891429898cac74f9961aacbc375b7142f46f9490184c47c6e39993abc6fc485f8ca2fc750a2472323616c70a4f00328382c69640e48e4646b2c1ca8e31c140e52470a31ca2600bfa2ae1d1679130395f1704a533f9446de2559f581b1a880c640589b396dbfe0b5a3ff70a8000e8cb12c6c7a44b3614051d6902f2e11f6312954b552c1b05c35d31a83bc3b2c6be4d1cf52e3c455d0b4016b6c6010fd5853a6d4884e1ca917852b5a74883ac6629ab354f8d2085d5d7e62acb3e4b2b43d2a6b5350192f75d6c22472b40f495c46dcd9470ba73551270c2dd55cf38d3c581129b6c5089c68f339913cf6984a1c9f5e55d2e114a4be30a5233d2c22b34d2be76ed2c834d55dc9559a46d3d1bcbaba11a51b9a9e80e1b09b21556f071d49314b8272321b45bb7ae39bb18aaf897ec3a596a99b0d8d75f724fac25d1bc75852db214d61ad699222f290eb08a65991e8abf592dd569988b56e0f1d5d5075cc635a5a66bfa2cafe3d7d7ebfa2e71e3167d14bdb185e8a5ee3d38710e383465e1dcca60e86fb89c7c975708cb9006865220328449a949db48918597ba49be2a8b6ee303fd12f56ee70358226c91263c112e1694e7c6156092562d062b4195c4c33f077afb255108f7b6e8a4d1b6885cdd2461731e4a40c919cf84bdba18ee9af16029b623d3e395736e01a45c4db024b8c8a426c22d60a1a723089f9672882f18c429ad511754cd22210a420d1c4400b8431840421
  | 15 => 0xba2dcd80915472af26b1063d275f2327213297954624a7ffd894ad6fac2189e9085dfe6c5980bbf8dbb65e6911e67f90a1a22e9d9424ff2bba401d49f27aba6342e222b080096559ebd6951837c31a8b7e58d6c3ab6bc691fb661f5da4c3c853a6cfdec99c291db294b4f1897fb731afce383e4147307423a39347f23baf956ed850683a0aca83022acd3a582978cb52c21be32e45bf8c88266b404a8c1093e6cdf7b418812bd041439155364943ff4b53cad514128a8e63d2c8d8918e6573d4a70e639c835e82324e52f8f7b3a21f11cf87863bf8c038ad8088f9072f3ecc0fa7c3cf80957cf084cf84053db5a7a113f035d07d3fe207d3e231643e0c3be18a8a810a7b9777bcab8717b311ef74824a3500f21700f01f3c262b19cb2c65a3b9680b4d1a69790e2da5efb57ad6932ead4c6bd19322e6384cd3f0a64f1702d22127e37423c6ea9c44069c80b1ae72db7fc1c995a1e7b3b55cd9b3a966e068e5c9b317434625234b468eae0646075608adf8e2b1cddf800f56b476b03bcc75c2ee91fe4faf35a0d4ee18b5596f4437da52e10eb0ba2de32605c59cabc90143d0a4b48cac11672af46b82a5007a522c31a26925a19133172f1311dc22414bb2000ab6105b09a39f0970c51e3d25765d34cd74c6a0ee1cd419c695e8d1ee425d21010879c3898efc552f2af3080307a4b6489d64f6b57e6e8b30a33ef1bb3d36251117d480a10abed615e3708f48e47e309670cf1ead1c760b801717d7d7ae14b5286691e032630ebd61
  | 16 => 0x3aaf31465737fdff7f9c2decb80b4e7852f4aee7f9458f4e87f1659daac2b15dba2b53edfad7f84bde37074e18692903fb7beebf5f31a763fed0a2b9ccaec7f173f3e37cca290b9dfef6ff99e18fdf72c09c06979e18fdf6ac222a0f8f1dab942ad6d15cb024f1b81bc75b32f0df3479187b2c2cf425a93f41f9c205c8c0eb547f43a63567f83ab8cce7d6e3511459ab970d2e7e6d7c9348aaf5db852392b57af581dfc5f722671974c7f4114882d4725aab1342888d2e66a44b9cc6994ad57f4751a04f94aaaeb398f7a374844fb2844948a0971b00538d98fcc38fde8aed3bf5407f21264d7581e66d145e4d4a5a4fde3bb2cc54cb35a9602a659ad5b6a96959ab4b7a2b7f7ca52d3ab0a530b7d1cf383e4114fd98e592956fcc5d1a78f0bc97f0b173e9f85953b666f0b83ddd5d4a40d72f92daabb55d5de65b824f4cb9710abd576853998bfb9718c5a51316f69515bb627ab1c2be33ccb1dce52c2d0c974da508f04963d6bd18dee435e4649c0598cd33d9bc4df652af9a77b4841ad8a1ecb0b3d08859310fd5853a60d4c29eb18d3da985a7be75d68a164c37fdf229c4b90879c4bb3bf1138c96da7a38da9e636a7599b7a5a8c63d2c37e9558a8d0f78ddcf05cc6546d0b9a73e31e9658ebe94f6146d9d6a915e3704f4f30a247da80a8503b5b9ce4227e585da0c3b714c176a22eaa221a8c3bef992a043ac929c4c017f0b8d68cf22f0774125d129ee1d16491bcac4a70cf489e241a229d7c25e3b383ba4001518088f3c155df159295041a457b0a4c61b722ad602c2bec1b0326d6b760b8017170ae031c680259566936951827a5906f7c80421
  | 17 => 0x57f77291feb0b37d49bd66c0c35256d950ccb7452d9b11558701ede7d457e6ead579aae55e1cc98485f36920346c97b3c4837a3193f9fd0efd833736d036a0ca4cd4b2d4228b539a4e272e118a65690abccc0ff0ca049a5a46589e4d2e8a4cf2c5d79345214985d9353eadccdcf9df8da73f49cedfd0d6479816cdcb98c9d16532c7cf0409e04e811aa1d38460f200e550aeb41ccb115f30d55730c5f7d986ac7e843b8bb146bda44e897942c727915b434f28fd95b2d2d1e52b6968c40d0f32acf29584730c1d8ff27ad464c6aa5083aaeb0ba23a2a524a3b290246a49cd4f0fd20d98eae4378c9c68082a4ab0f5238e356ac21c4c37fde938dc433863246c81a7ad998d202b0b95c7887bb7f00c22562bd0456a95ad585588cdf466130e110cc20cc60b597a4710039a60ca3a52638d9ee906d58434561b570578c1a388407cfb29ebf2af31e7872d2ff729ad3af9e4abee8e6be3493d4c07a7ff6262d5a63608b6a2cf9ea5e43c98a48e8e0c8ebaa5f33563d8e0736bd06b57f1eaf248fe08e8f9924f8880056f65ed7f906e093d3f2e5c0aaf2f80a80a6784bb4044fcb8c5a288e4aa9f13507c70afb4f39e026dbd9a4e95b84a277537adddfddbbca7e8cd7037d60d5e79a8666f04b596b2d8a1ecb0b3d08859310fd5a7de73c223164d830efc59286d3eb005d316250dfd70b4cfd049c8992535113d69557b4b8feec4af4637eeada7379eca6d62fc673f0229f9a9c4194e2294f70e8d38af88648bec2bc10b3e9f3e78bce4593af84b88a4ee9014640753b55c04e6b28a9e9cfaf0101e94a42928d7cce76cfaf8946ae6a5ae6241a58096559a6134d2fef1e3b384bc71a847e6cd0c5ebf32eb9e6af208cef8f564a6c172082e6eae031f556c7299c76e30c69184dc02b58017b4b570a5b760d81936b1bb0453a60d4c049e22d60c13f7cf52d38347b9052981b8422fcaf9f81
  | 18 => 0x2cf0ec81322d65d62213f5cab8477d4a056fa4e40968825a9e37a53c0f742e841bab266fc3d09501735bf567fcb84b57a925f33165f0a8f7ae11d69270eb35c1fa9bbc72ab4995abc1936ac26c464584757eb6982fd757ca2f7a5d5ad89cdd6f0f1a235610d0c1b5dc7e49a807c6a2a6fb2ee4cf5dc8a7614cc3d418233e8111f339827cef9cf3e7ba04f164ebea9ebbd1cf9f9be485b544ee3d9affb2d5f2aa51f244fe9ab4702727f49c9df3223c06e78879caaff7b2f7048375ac4f5666976b8904eb86eb16ab6f22226fbf52013948f448b51913da6cd13d3e8482e47e9c98bcb6ba82b3223b68723b82cae8e419f828b188e281e131692b779390c7d70c4f8c8dd1b8dfe84edb2554e8e5319b53346473d17a28db1276d3809fab7ab8670570cb830b84709e39259bdeff50588469599588d2b11cab49b112f4cf3bfdacc20c835b01bd2223bc5103c34763af23f15224561b884c6fa1f8a03e34ab7d358ab567e92214953077df225e59e59c6ff80f6fa22b01ebd4e7e0b5922d4e031a942f7f71f7b95d82e7ac99f5d367b459b3965c67232e7d485d5cc6de955b916d6cca7be849ee8252663a9916bc303956d929890fbe8ddc64e6b32746b6ac2998ce95177552a280d658ad7a30dd3094593c01e648889d624e929326dc13c921517b199807842824cc210865e1ae3bf60cdcdb6beb625cd16a114194de939734adf0aadcd81fe19156af04f2697c8915a476712abe44cde484017b73373e7cdb0bef3f7c180b23cc0b53eb2f32372f994735428f0a743cf682681f809d5582658a6c3fb14d6fbb99b0d7c489514edecba14c9bd070f1325c95e9452c2a64de9323e1069d1a60eab24e5a9f95b98dff6557a8863a1215d6956eaa28f1fb4eae63a108d7564d58e812a4d5b95ab57e5610e2794a112a6d1041e7879de07c9c7e7898b7812412b90aa5a224955f0d7c00b93090a2286e4ba2b5d342ec931670f7486a0271dd1ad5c15d5e45db21228935e13260c3d780421
  | 19 => 0x7c35c77fd2496cb4fd1432d4022a43ad7d107774a23da9e37b0e7b54487a1f43257c13f868dace52a9c00f359c36f3c8760c937b09256f890b3f87d07c7fefbd0d8166b7a7704a23f72ed650f3595a136a1371ecee594a5ee4b4b6937ab4149da513f064cc1d11f6d924edb24cb7ed66ad352d1cd76c51aec0b2bb492b58a43ba7935cb29c47071887a6f3257c33c984a0f0c14099bf1bc103f3555383266c7388ae7155ce39f38fcf3af16817b566c2bafe43ff09738b7cd6fdb5b9ccc8e8d41d4e005cb2bb289835e4f0446597ea9f814774791fd149cc29ad68b5595d5ad5654ab55a1d66aa44fdf44235e1396d0362796187f8fbcb52cb4f16688232b92a92fc1d7d52e3e10fa0381fecf279eebd231f5ca09127e3eb9437a70897cd3fc7c25f309fc218f840ff60cdbd507f993019594775a0e52507257d178ef4bf11fe7f0d806084da064ea38a1115a994112e7384ec4722ad2e45888d183bc09df9dba5f8194413a1a844743fe8bf6b38143e1c4f3fc13e1653e147fe39a9024b886fa7f273fba7f2fcff3fcfe170a3f3833efb8295e09b96080b27cb34d329260bfd9511c58bac18957ae5f65ee2b0b972b5c5935c68ff7ce7afa0e7fe33083342513a5622a5698128d46be92856156395b54e6b0891aaf5eb810dc6568a622bd36f1c39e229d7144780d4f13565bbcce3a3627437b10862a83175cb6cbead63995f93a535ba15a0ac574a01a79530e949c33a1a9f73bc6a5a7b491d26aba0dd3c6d04aba974664e9fd81bfec853710f017324be1971a3e14ee04e2d6b84a4c5bc8b1d0e0ac478054995e0a4e02562334f5274f59ec64415625783d6828d04c43327a5745a3313daac64dac601ee2b9340d1cf03dd0862bc8ede42a032b75f397421af87134f87a16b1ba376b01099bf002e4fd7001981137dc4643df51b344a02262ce4c664eb0b82bc71a6228d58f0dad584330840421
  | 20 => 0x1762dcaec6e0ed693699cbb9ee6a678094bc411f53c56089a5692045bad66fc4b16e5e04e8a7abb168b7fb6144c7b16e2021474ecb4115a02b7226fb0663a45eed99b85df16b783edd5e04f687803cfcb16dfc6eb4f935aedfb5634a8da2aacec5c8a69929e4b56f47424ea4f7df3f0afaba4952bb58eaed73c76f66b4bf6a4069780eeda5e7bab657678eed616fb4addcb9b69b969d54a697fec1e2cf3779bd5e1ee3ef2457f54578274923980c7e21bf11a5f87f965596eafc1ebc473ac08ed757f1fdedaeafe1eb0ae111ef6f3d96a95d5f2a529a9ff56696e453b7a163fa0dea63b6569eaaffb2d5b32a51b32a68e04e1df3e3b64b780dceec3cfe86c39be4884fce7050268dd94304cbd68d77ecb504c367b77ad6607f10fa0dae58c5b0c2d354cacaefecaabef17e63a0ad57bb0bbf92b3b16e956a7a55aecfa44a6a9c015d0f642e83a04c2446c78a118d0798e23d0c726c37e150e26ef0e14ea1977958510c8ced02fe7794f19aeec060788e408ca61163ff3e426ed2266ed056f9bc345edb32e5ff9117b8c48231da0542df4ec5ba2b225ac8e6155c1937e08a28d4d3664bd272ce37fb0ef98732d4025eca45d7d107684b2921ed668c58e53ad682532969ac06519efdf41d55de539b002e616ae208dc44e72e588cb91316d99ba7a824e85ceaa6d4adba0bfae79ba566a5af351bee6b5ee6a03983a13dc4cbfc977125d1a0e8bc8bd1a24e9e6405d16b0b1bdb5885a042aa49a74130dc4607f83279eebd9f04f2694b2c254eb6051a1b0a4d6cd85c4c33f00f261ca39305624b305156688a17df81bde2dd1234124d5e3312734b678898b668acdef6af7b0d7002e2e68c423dcd12d2285a82b98078429098330840421
  | 21 => 0x114fb33bd6e5511fdad6f29e469d2bf45955de6555f74cdfb349cc9e61990672f223edd23ab64996fcacd5cb50f2250f26f3257c1dbb02caec0a562b5f6e93f6629667c6ef35f65af863b900ad537e378903eb52c4a4e26529fe4a87f2ef0b2f4edffa77bcb2feba8e57ca949948da69149f21f78efe52d99d37cd601fd9e49bb9e462771aa32bddf4531f38b94ce37f44aa89306a64724e4468e72948156fa22adb1330755a8d0c95f04f755257550aca8fb74866bfe81f1672a1c9adc1a0e5d44937130ccbde2a54fa50f9f7e06e3ab79ac9963d8e680e5d4b2690f22bca4cde01264c53f7a4c5b85d38333bb0b3debcb3404a3292f0f4994d49a30b013627588f7b7e99c2d6a58ff14c411089a38738774fceb8a9ebeba53bb0d3d9bd43b2f77585e80d4bdb23ac4bc06352b63fb8b7b6ca4e9d97db847b88c4f11598c0a3f14e9c4a2e70857bd5c92dfb98b4a938326a1ea66365a73f035f08ee684852508aed71ebde3080861e692dd40bfb5c9cb74b666fae2c40f263012530524d5f80a2912c5a1ed535ae913313b31be900a38d78acb5b34122be2d8b5eb0db84ca2f18dbb55ac1158e139d72955c4dde2c84dda44cddfeadf23987262ce0edcec66cbbcc340bb9dabbb6897914ae0601fbe4330840421
  | 22 => 0x114fc653713e7eafbbeb83e8e849fc4a29b998e38cbd5f156b7a9f663cfa58e28c6ba98f29752b85b1cbbcf121b9bb98e9935da3a2d61637b6dc9a84e8cb4e8a49d0bb94e50433297a3024d252bab653d7515486c332d9ba662fbeea4ad44bb98a0c51b30b6cca5b2a99adde3eb42d26af91514e1add335a42c4f6aaa7ac6b35ed66452d03803d532b30ce57fb0dffb05f485f429d084f6a12b4aae7534322b661e344fc68f5152dca26bdf1cd79eba983aae863bf86446ef17827ba38500baf856326d39fdbae90dff40f8b39538b890cd0f3464617130ce49e28512314ada2704fa4863202a8af81bdeadd15d024a533524265798835af529100f327d0aecfa485cdedb85260ee1856664844612f7e042114fd898cf9916f60e2d7467199847b6336bb1e750d5867f8a7389adcb873d69cf86e60dcd6c7b11438e51aadc6ea4ef6c4b645327efa24fb18d3283a093746b9b1c9ecb5f0011254e9bcf60f44cdf9593c973e09d677141e0344a44e65cbbc95996483db5244d7722a65a75db8b54ea77677e804ee43eddfc27763369606319b4b5a721a63bf3b8969e13a623a4c9b38617693718da6446fe96625692269a430fe005c984a16cce84335a0f080b498b38078f44f5fb593706711062c9306f249f8049937137fe78f8ae
  | 23 => 0x1741bf1baca8d8360524ed7b4902342c6488d460d8894693617168da095ab25f958fec511a75264e1f911d7b2af35cad3a84fa66ec415884afb2e2f675caca6e04574b24ec793cd12c1b05e1f5af64d07e549d0dbe881a298b2e9d7fd7f1cd7ca7e3200303c473ac4458c445d600896bdccebfc7b42525208c8204ba00d42f480a67581b970d89100fc046114e06e03d37a55015ded255193ac55aa29d8ca6e27d477aa5c84fa23bd16b2cf857f4520a77bce39394b5f6f51f6f2916ddbc93bfb2aad5c6d5af778dd3a4b8dd2478613c77742ef0bc8e174d40012b85d1b0bae52120109282d07c698c1224d94ba93f1908e95d99be8cf0f78479023298458fed58aae15d5d7de5def4e09e1dc53b41a29df696c1d5654d5b570534bd0f8aa1b0ae26fc4a53077df225c764c5f99e703ea21fc87e29d3d87a1fd3e73d5a73f028f608f0911dc4d1fc09ce7eb3030878182f501326b2aa9694613bafaef6c55cfea7260e84f6a9d2f2cc9e60ffe0edd4d65773db5cbadaeaef0cba646f839caab0b721318e925046bdfc908cf7d8f8119e8fe1f211be4c9cb0bf72ca145fa17b2fc7ddd097c8bfc2bc00b9376e761da504526a804ee01078de208ed0547b51f74cbf0cda9c23f1ff63f1fa162502964187f8847f4e64e837fd03e2ce55e4bbd2ed0545c05a27341a519cf46870feef24e983552439757800f2795a1f9694e42eb2dcb5bc44d0444ee5d276389867e01e40a06bc058a4d5fac31f82f0372699d3ad6c57a3d16b15aeb2db8526b7afb27ea37ac34fe0cef51b2c966aaf1299a699062fed5ea7b6a3998f0a1ac312a090078593066033b4af93166d12948d5e86765c00b8b9abcbc203cc9484d6f720ccc99c8c6c0421
  | 24 => 0x3fad74bff7608d6169b86a29d306a7a6f63fc5d91df810a68b72d39f86cd5765b83c3f90a907e02d7d43e7e03eb6c17d33e618117bcac0ae484613c090733acae9a03d78bea3342f48c355a658d3ad862bfcea90e7ae8bad29ddcf29c1b1dd0e3fb998cc15fed1c2544a037f07f6c0dfb0fd100bfd7063a10d7d71f9d7ca4b666fae2c4f7261c3584a12524d5e405e603ae326b8c9485977891ea92ea01f839d75b30943d48af0d8abd96f312abe87b6e149ca7b8d31aea2eb5d46f94594d295f4a56aa7333d682e9ebece90f2aeb4f5aed69f7b1a6343b5a7cdf45bafd08ff8fa2a29dcb09c07df22727b165ac5ed62356d5c39cbb5a1feef6fa6729d07782aca8faec47311dfab9cabdebbeb80e27770995a8ffe48882616068e0f2ec3f38e830df02f93f5dcead48991435c3d4a07a590fc7c334c79741bc09783a32212329689d48b632435a4871120daf86571374cf3b75db9db33797e05efc278a04a0ccde95f7b36ef6df0f5db10d59150c1b5d5e0763c9e5887e7660171777156b8d99e161419ff13bc300f9e99ba174229f9658ce94afa52b45e189eb427a7164ee0bc19a0276a2af13bbd43c6da4e1fdba491ffbd32aa882a69a3b119ce1dd3f3ae83780d4f1a91e84c3244f9d1d84f203c1ae06e03c00f8aad5f1078be2b670f4079bd018a5bd2c578cd14e9d7ca2af8433bd494ea8183b9f8d2b4e0c9bf0214c25c2117e639f81
  | 25 => 0x6ff8dfc7d14925892120d781655b45a021cdb4ac1656aaa2018e8613a13c224e0b9115829024cb5554f0a8d5f6aaa332a1946eb28a9d15f6bd62bae0a0f417ba089f4106b9a8542844e627846286fb5552ae7599c015244a4e3bba5f862fdd08b79d51bd98de97850654c502e1144ccc30a1e62fc32bd6ceff324461c05f842df84524452925f47f390dce30f8ce055ce7cf41e9e050612a3a38323e591fe69edca69fbd6bc3af0bfe3be9a066cc544c4f4c12e56bea2e6626f3a111ed55baa26a2713cffc13dbf2c59abcdfbbcdf98c721def91bcdf84078283d0a86694b943dabf307447b55516b1c5ba3a3d0abd4a3b6d057e0e8ef86bf6a884519d287d1389de81b54ee7e5f5ff7784b9f17dc6bed2957ee90e9f74f6afdd17c11c9a3bb3e9fcfe7fd0d8a763c7614f99aa70e710d4f8367c21cfd6b4fafc8317bb9c2e79f39aae3cd8d5bb18fa5435ddf9aca1e85c3fcb1915029ce9a1bdccabaf6c6990e82889d424ce1688e58c91f0627f3c269d4e03ff24dc92a1ff844b5064f8429f8b634bcad918bc06295725a40b265c728a678b9c3b8a36320d8cb924e23becf2ee2a05a668387b4f4419ab667b402f6317ef41f65ca861f9614e983539e16a0c74e85b130b2728c28346e98b974213066e8f2158e80b3ccefaa9cdbc70163d53d7d9d01783311518aa4ba2b15fd925692cd14d049abc0639d7279a12edc2ad34bf3a81aa571e6100f0ee55f93854c4153f4d5a38738b14fceba0a7cff129c21a7cc44c0e4efa5291a2e520af151f1007a58656a6028324214aea32b0867559c00b8b9abedc2935bc8833325584c6c0421
  | 26 => 0xe3a43e57fe2e72e8db7b79f3db6a8dc2a6bfb08eaa026a284d4873578a2eacc60d5f977e472d698204400357ca0bddd12348f0c1cf1dcb1ead93dba391a2adbb7a351a0d689011902a4d73a4eb06c575b7e284c2367a8776b78a957deed8a9d4d8ff280ccde4d140a1cc4c02a45e4624ec882cbdfcb51f94818dd8ab0cca3317808b1a369495857469ef6e27aaaa9d415c192d4f4d0b4d5f92e1080842ce7ef179881a1e4b41e6bb63516dd94fdf2e52ea4afd43d8367b5df5227bf516ee25766910b98cb5ceaa44cc72ae690c4a87f98c0df40636bdd0f0ce5916ef020a794f52ce341d7126fba1cf65b813c8bca85c64a12d7d0cc5a94252fa15ccf344c335b604a82db285402fbf037e145d690ab4d413547a62fd1ccac34775655fec57148c44e0afbc4f8892820b9f81487c35c3bd833066db6d54d02d402aaa66b54cbd454eab95a181f233297c13eda52aa4805994c1e8b33924bd84798065a9b51433768ed5630d53ad7aa46fbf931eaa916279239c9ff61ae292ea3a39d6732f2eb39596b7ad40d0737f602299d194aea60e88f6a55410107c5653c47d40045b93eda0789d3493fe79d08d7618df8a064b608b451cd8a7c924a523f2f4d047a3898b7b1003c49a609a39c9e4d03485f5dc223c6e11ee97792e3006844a0757781da15e377a381a8b550791f24dda9c3d19f9e12e9f2420de087c0210ba2de757a155efdb9dcfddc1022f5a543da95db39df04e8a4743cee279ff801708a29118d435009a1c46fc229b541ed4adfdff777e19df21ca9cc5fb7e12fc21
  | 27 => 0x59c6ff611e674014268e59a7ae433d4b5824f7a976eb4a07456356ed1b46d86b99d11ed4f05caee646e0db65a51bcba2a983aae813a32d427bb999337d5e53b791dd870c40ff040a8e890a537d4ae2619f827859ad3c928874f03736616d50c647a38d1def91bdef609e4ee4ef097378867a30f3ca3f54cb2f54d28fdf6f90730d9e58530ff69a292c44ee4258a6cfe859594b76aba1bc54b568a74d9dc39e2272f78ee46a70869ebfeae588ae7d5b61577d21e00d8d5a5f183dedf8939bda0c96a6f106a3d06b5f52565798d4414f31cd02ccbabf1da406b3a51c0a8c417913f2c6a147a55737b92a3a4fbd46e9cf24ec8f390f290986ff390a67e82e97b94455502c61248b6cd9af8608a7ce5b18ddd462f77130d2b1341133b8ba9b2088bdc4506a8f0c526974b31d209ed16a627786ef65d74b9d81e65cb746ab892d269604c5336470794ba396dc17ba356bc418b6ff49d1e63746c3c79a91cb02ba1b5d9d66ecb9fda423db1c43a110e0767302d1a9565053901645c2644004554ea32b1d4ba1d0c6e86fba17422de4637fc33c92a559c0952af0a1cc2832d0b196b98cb2b898b701802540445308e636cd166a259a8d0e7c00b8bebb8178666eb89c12050e6c0857a46000e628cabf23ec55ac42290a48663a2ace1ee3c8c293001b2e0af1d697e27bec85748f4214841877d7a02e7e040421
  | 28 => 0xb39ab517c39e5409285250f1ca2c2aa17bcf668cf7319197b6c73ddaad5d945a6a8fdc51a1a5442dd53d9162248239632d08d907e0383fdd09e180e23106fee2741ba73a1e8c1aaaf0245106654e85be9b03ce5ac6722c2472c8b2f30a10ca971aec91be536d155803fd9e919a2f8a74c93214dcd39198278264d3acf9a7902e7e4a3a5fd5df489442d4b216b3392fca5995f79ee2d76b9f521b3731f2b1d0df6a3a95ca80c7774659ad1d09e1127a267648d3b234ec8c7422ddc67bf80cab74c115e0a4e014195e096bc315b6ac2e2615fc13ebd29728e0156b8d29b3d5ac3e06f6fb6a1e64f6544470f7bd0a8ee689826d9b3929327585c15d210a19983b84290984b8420210ecba7c416670aac44a3ed017088bc38e6a8ac3561d4bef2b13959e79cac4d87f4682b45362707f6626039633de3b890a7614ccec7c6b5299f5d20e8729549e5241a8a2852f89dde2740561ae624a9d27d54cd14333750e77b0c39ed307447b55512b1c4423a0054128ed88107b91f86f3be249426a3bd2c6a06be61aaac6b2b1cc554773f2e650b1af494912a425cf8be6733a35dc565981988592a792da0a653e7131948f80656f663f66a30405fd10c5e8e6d476df0b3bc93154ef460debf007de
  | 29 => 0x1e7cb72c7439b1656d7238373f9a88a2db88badb36b1155d622cd8e875bf65377eaa6cc500b9f7580a2ebdf7878c25d49f51aa6d46a9844b98f51ca601b251815aaf1aa683484df015f351983018e927b0e93fb3749d453a68329d8d4fe69738353f387c653e694e0cc698151dcc6e06719f2c4c5e0b5868dadeeed36f0c04f5d4d44261272b398399131efe897e51b5f5c08b48c15ae13d4dbb67ac61918f630c6d956f9d2bf84408caf2482359e936788ca1c62246cc006d966589742f170886710dabc809a1adb7221bd0000203c46304db1ec5972da5c70a9b8772fa0f5cad2c1b803e3f47954a788338b2ee10c610635f92ec6f2ee3b1d0c995466afa1a0a929796dbb949525ab98985e21c0170172cc30a1e64b622a8d34b4e3bae4612ec98147b04733a11dc4d1ea89747e3c05e9acaabff0a70a33933f3842c0a8ab903f3f1f8c39f5ca307437daaa88544e747f74009576ce75747422ddc4f9fe163fa51a29765c4c17fc2210b1ed284a5eb4c0bf71f8fba3f1f347e3e1a7f037ca3806695a6a09a9334592c4b528a1631a2f31201fa0baf522c8cf49653ad7cf470f71cb322b6d044b192ad00b1e789d225c16b842ac1259c98a57d28504ba6a4c896ce0ae9cd56c29bd280a13866609fd1181b8426c34e6005f72484533f41
  | 30 => 0x449f83efb2a3a088f61d9701fc07a591fc2d913ea227c75ab636b9c57a01bd597a1b5c73def5b4d3d5d1fed7335c72670edbe6db080fec9d31ed361c7f0b71d899818841ea6113f2c299fa3e791e534748e10969ff31bade3333dfcb4fe3634d078c29934647f1a52cb1cebfb1f46c8ce7a19a8e11b29b23650ee64985a0ee65ab0745561ef1ffb396296f2b1f0a47fbce972ac55922afba71d6a30d7c2e2fecbcce2ccf34aa2c65a0f25585a935aca2b5bd981697aea72d6e2dd658ef2aaf45d0db462b56c656ab19b259453a72329d8d4f1249cfcc53f38407e7d3f88b4f68f1a0242991b6b9e5637301b1ab4b83007c794aa53d419fbb54465d7649531d35bca82d36344b8890f6ff68742ab5d8e2939cb184f3c4d64dd198ac6f6f13aa67e8b9c75b583be1530963702f894783da485509ebcf1589400b84513330d931046a3c31001630046e008536a83ef91a9ea9673a698974466bee4b996ee85d0f3ba12716725268e715e890a93325dc5f76d5655225a5e85a85934b06c9b5270ccc1dfb124ad3984b8bb9c73f03cee262dfc3dc168953829616675a8ceba8a692e578d5d5e3148b5e29998a31cc8558fcd11328e690f4b78457c8534d460c6086287e5e4e7f002e2f170af3338860470a13466dc0a34618036cc23c47215d25aa5a4b0a908b387b8f230a62a8c2e0afacc13d2c9b30370840421
  | 31 => 0x114fd5fd38bea6abfdbbc44d0b207b9ffebf0ae5b3596b8a0aa7d5a4e04733c8b6b5558d61fbb5867e62e5b184b3f2d9f9abfd986ff390a67e061dc0ec50783f61e03d86a2d557904eee5a67643a274cbb41c8742a8bb56c5d14317507fc634189b591bf1eaf18a6e12a492ff84300ca9d831431efbd0649e6419db5b9f6ae5ddab283f27208eea99f2cb1efbcefc32a725dea17a06eae68efc3ab95d85252410b6bdbfaa242afccd9fb69c5cbf8e45f58a0c3beb937b570da978d2bb1cb76dca25d28b727e47b19c5ffb0ef86a0cb0d6a0a67bf8440215682995e18a55b6e886a0632c6bff60fba43c14cbfebec005ca900c8de21b832d212517195d13e721fe171179156849c824ad0c93c386395dfc3299f03031ca084ea18e678633bf743eee59f091b3a5e8e7de2a085ba528cb1519b86d59d10abb4cfc72ed2bfd348743d9704f21345ac1434e41a1f9670d561a3bd4622efcc00b9f81cfc3e3fe7fec0371cc0d754d941ba71f983a809df9dc654f40a9d851db3bbfeffbff3a1cfdc4c4b104dfb9dd8a1c511c2f8ebe15f8f7de4ea6d33fefddb65a15cb4f77e2b2d6fdc2212bdf837821f67e1
  | 32 => 0x2ec3ba77f0e04971cc7844ac40ca904ed6ea6425fab5a2e608a005c296e5ffef23f8475831ff3ceebb5c6fd59fd9e63c71be52135d2a95dbe1ae3de82d4cd00ca2eff7af7dad666e54a5bbf9759f886ef74e84c5f213fdce241a77b69cf87b69ce6ad355c9c3796cdc7497498ff5154f04ee549ca8203d525d25d49715a9b9a1fe01e52f8120039435f9485105ad4042aad877f9676b5cbbc3a4fcf6b497fb2f497325fddb25c1d25aa03f9892e076e7e2dbe8afc0a1b25cedc7107e4389bb7435a561a962538b41051ab5951bc8bf5cbbfd76e3b34f23b116f660e88f9e6aab154418efeca20c0141d850533c5cb5eefcec66b7867fce9729b395e792bf22e970d87016256e8603d73e919394a0cd3f62bcf03b3d1da6986f2074a4a11a7196dc66f801717d773b0efc6fbac36bee0b108477225c34394ee0f26c7bacc5a4e7a371526e6bb897997747c5f097de8781524b9a6712f6dc800416206de0bba8dd6893dfc01a46eb63651efac32b59a65d7bea0f612fe82bbf9a88f7130fc2ddb4156c20998e52a0ba8416a282b0e5e8a60eab01ce4abe40892a76c03974134e8263a11af2207f84691ad5e11e9d7bab584d9bf143cea1b0b89867e09f6c382505847b8706140640056b16f81b9b1123d246b751b3c2abf6911d13f8879ef27f0b6aa0f221b552d60b8783be5a897378213780421
  | 33 => 0x5d16f26fd5cfad5399ba6c65dd5b35b8d752ee8ff6c6a968354b65543d2db5555a741098de55d25e6dd25973e5bcc7f3b3a5b0b175b82e6a94b925dbf665e5bdbaea9152a9a0ccaf2f09b35b71cebacd475fe3175de76e7de66eb30cfbcea1de5f74fe8df63d1d27d1def9fa314587d199ff1ff363f14cc6941fabe186e0ec56a6abf1d4ccabd5fe56b1cd16711485d8c1dbc4b1cc1b3871c45a674572f3aa9d0915e559cb1ca22bdacad3b227732306fba1356287fb9f3e6085ce2599ee2ce16d6c53682419b0c6722d04a3491068341cf0b19c3b23b2d44e59461da885dde79826b065e672d51ef67a62ce82d261602acc23cd259e3e83f1cd912dac1434e55a1f96300b8bce5f983c8a81d8a23b9224173f15358f61bf9a4af476d3ade107e01870692d06b98e55101e9751d2e0e186aaeab2983a1bed4f2572b623bf8659ad053022b11d0bb6c1cba92cb6e845b864f7f001dcd857847ab4b09255ae8ad8495ab61152c22d787d0e5ab6824e2615fc13ebc3848ce611ef6dd149a36d929b2b751780c7b95f037b616c16326d68d988782d365a0f0d84f64df2527d8d5f60d8d6f908dd260ef50aae64d8b04bdf823053a6cf824194ee0b15af842b9a0a885afc6a1905b502c10783b9f1444deaf4d271670895c022478a32204b380e51f58de16b07c25cf8bec70b95f86f1f81
  | 34 => 0x93f5bf54dd6fd5375bf7dce4097b547eb526cf47618a537f0f92e6a890914cc4fd69d9dcf630780d4e10d3d7f861bdc890544c83f3dd872a79021f8b0f223da8acc421983f4c7e43a72cf8a8c45823a95a40ee5b00cf6655f21687e4e0d1842be4c25c72c73f02ef1ba77f0c8b59ab4816044025c0bac57cf3905d73a3a1c4c97f0137aeea8cc5ee86dbe0be005dd1f7e575183e9d7c2adb5db07b98d99e16c8bb1ff13bce19390978865ce3af31f40e8d40c52f49a81aa5f295acc181d7fbd7e48e09d7af5e8cb288198bc811316aeb317fbd7eed24d9b0863366cfd8d2f3f67bd67ee8ff14cc631aab4c0f1e9e2cf82c8f857c3b4b29937957f72ff8f4ebfb386f40df6a088625b76bdd0ba41654c2c7c4ec28ec244ee8c76dba1d911d48f03bba17422dd127bf807392fa281c7c868d069b76f46868ca6c0608448e460e93ab89857f5e139d85d90c30d11b9261a0b0caf330d5891a865f64a5675b876ccdd74b6e0915a4f1da82d120ec3b08f7089fbdc5fa9c23d20308630636e069a10f2794258360e660f7b60f55590cc8042dc5307714d4ba0cd7c2bb513c79512b56141805c5cc833848fab209891c96b9a4510227c89ae06e931a885362b5742d0d1dea2154e23f5614e99844352b9877f722a51bc273002fbe4533f41
  | 35 => 0x69fc35e51f90b498580882566162e7f61e2faa01d67843ba84680514580bb4c22d0d1fd8767e345af0a6bb7c68de7741b5644a7f83fe3dda1c7a2ab6d90e3d97c45d736becb4a5450e0d21c37ce55c1a97fe94fe53539089cfe58367308529a8812090f7317f44150574e7125cebe8e49c58c4fb1a392f5a6e6c1afc085973f7f0feef2221518c43f56587510a95cdef009ec3a4391f1b967861bfce4299fa3e752feccc0a2b360a60752f44ac8be1afda95849ebab8b9b4ca791586cbab2eb8c25702cb8fe817e2d799996cbb8d90adf26784a62f74319e4537b914537645d678f019ff29cf4eb4588bdc8459e16cdfb8ff97b31f3d6ba554e9d368557569de55349c6c3c55f26097f9e7743cfceea285e8b432583a41c42dee659650f4b6c8c0cf9c4656734d786cae758e6ca92599caaacd8cfb95314a2418dc01b6991b1b9a2b41a2aa8bf30875a6b5573292d72cef6f8aa7f761013c8cccdd34577901094abc410f7367c64196572742c616e4e928092601b8e5781d8f278d4e53d05fb0ad8551810c23b91971e446853a767738f714e3889c21a7af90cb39782713ba5398ade6a11a1cc971ef6c76a29557064cf37c98478fb5ae493e588e61b48980ff4431496720767730f86183dc370699959943c4e53e1a09899014e2619fa23df781f0e39f0f370761f762d23a0be05f1efbd652ce2fbe85f084bfba2bcec87f893c3e1cf084bf0079885adcec6113f1c4e61f0c44b107c1877d72dc87e073e429608eee8c89268e52b2050def040aef3743292b9d12ee8ef851dd7a45ba926dd2d98072e802e14b72f759e616dba0f4f775278a3ca276ce1140df2882bba6c782ddd0ba1
  | 36 => 0x5d1aefb21644dbef618d0ecb4aee2b0d76c485bcb78c69500bb0946b5ed45ef5a89b6aca7f262ed12e7f3baea22f87e59b436fa01aa86d496655c466e6d574baec1566ada44456db0d004b9a6eb41a533a7927cd09d1d8db68b81cb557d8f2ee5fc641a0546c02e154b29f686d51b2b3cbbe851eb634b5a34bd5d7ac21d6b0d3f81bfb40d367b358fe1ebfafb0b26f7db3bd68979372b2bf5c7866410a3d82399d477137fe09b9cfb6b33f830c1d11ed554518aa5e8e876153b2a3b61180fc2273d2253a58ce9426cf9d0853414be8fbbd1f8c53ce511afc62cf392255e05069b9c4d9ad2441144aedc4b736c8d23e89a487e563bcc6fbc9696f9010327bb1797fb78b1d4c97bfa311b917d22bf494524b59aefbb4c111d3bba32d4b9ed41a587957e915c259e4cca22b4b5d55d5462bb41e5622d5f999ae88e2edc733a35cc40ff08caf87ba55854ac26cdf546c3592f04fb612ae6c323d5022b10f0cae9e06e6c70b829df06a0b4a9f60a01f7808966a5ac161c85867e13b1b89866e84f8d363ca81b8449489db3bc25ef91bce849c4089f634f0c4b4991d014d90ca3b5cc7b51b2c61e69d2b1539f5458b527362b43ead4747b387ff19bd6e24f8429f2f849ece06e906b7215978ef118db0c8116a9d3285571ce77c98479f9951cb5190c5e8c35c72670042986ed803d7c4b9bdc5b496a971c193d451a24fdc686110a8c5a1fab0a67e591d1d1c017bd927061df2a97956d9e186ff390a67e057f0851c21
  | 37 => 0xd7c2bb51dc7af97cb2f8247abdfd6eb90e49c2dfcd8e23d6c732f88c075d0b43477a8855388fd583da8a6341c3eac2c9be4533f41e7e07f0eac41601460dac855f3a6d3f6e3d9be0701e56707eebeeb1b147953d10a74cc1be547e7ca2ddd0ef081e5cee9db23778641e1cb10fc9b7872abdd7caacb43f145ca1a8b9b6ec16a2e5efa8b7da39935e43fc5f0c3c8b040046ddcc3e6e79f0f370f5132c0aa49209ef17443451ae73907f17ffdda1f3448547412240a26afb0fa6a5bc4d683e9acb9fd674cfc3dc311aaf1ace6b767a4c1aa507bad088d8fe64122f34b60265967a857d6b9ae642830875ae6a324e41a2e68b41737bbd7a1125b2b69fdba7bd9d12e753a3bcea8cc23eb1ca3a46c68b431678951510f93179cf0c033f2b25acc39cb31447723002e7e093a427e5de2c80ca404f65925dd09e110096d29d0eb7c4e837a893c7a4f44edb53977534eea63a1e7197e53f3dcd0d3c32f8d36acf7aaa48d3d5568cef2af18a546023b80a8e3d4947820b5336c8554d96b546f69e26a00f34d4cb9a9e62c6ccbca7ccbd686dd7406d7cdf3324f1eb698a6e86e0727d6fa05b565fe18b9ab586ce06f84eac63760d7d3b8b4f8ccafcc73f0229b54ef7c85b51db6896f2852e385cbcef8fc30a61968b2d4600fd598ca3f83695de12e7f25477ac6f5bd8e7e7ad65fcce8b7c19efe05e1c1b0803e8a244493188c8dc2d268e3112f61084735f0856d049c4c2bf87bd7c5c129108f7b6e88696d929b28c6537b95f037b62d616326cc23b8f234a3012b9b2d12688427b26c22ce11f6357d83635bb05c35d260ee7e04333242130970840421
  | 38 => 0x93c83d07490ad97d7af04dd366bad396cf2c4a64cfaed078a53dfb9779f4cb1c264e9d3cc1df5d94ae9b6ca800b854666d57e9526934dc610dfd865068aa3128775e0094536a83ef91a9e3df909625d0ee2d3f663a17438eebb32dfc7babc56195e2b353d99bef75a4cd2bdd7295333ce4a2a7d8c5f92ad376c707fcf8afa8a07b1748847b87730c7f9e109d975c0a5acc03292b5adc13af59a3c88bfa054802b423e3ade5664447d6bdce472366cd86aafa1a9ef5faf6a1fe4fe11099f33e05477301e10648fe1623997a4bdd59a24d10c919223554c8fd420ea5041d835c0798753d25378c98d328a74ece2701f7c89c9c3457371ec9812540d5e050c3add3bb8bf32e03c18852d67165de3518d7e4be51794ff4f9ba6f28e109ff33a7fdc4cffb8a51ad03eb65531fd85fd8c5fd82298cdbf14c6fc5350293bdfce8155e9436ae89cedff74840bf6ed9ceae8e879dc4f4402e1147067adad8826810f6cf7fe110858d694253a0952fcbf717e5f98bf2fc28e6745be8cf7f462384a2e998b807d3f1bc9efebbd0fa7edc0af606447a0d07d3e0b4cf85c4c2bfa23df3faa849674ff634ff60ba21f3469e05f1ef6cb0b12c2857df210cfee9fc3e9f9ff3e13d551e26a87ad24d6d7554db4b4aeb5ce7d6a83ab0f69bac3477af655165ce49edaf4227d4cffaf8576a3bbaba88900f2a965bd87490e113ec6e73c902b81babdd022617f6d9e1d9b66f74e29d553293d9c25c7a49a39c2a6611e994cf2230d748a9cc90859c01364378101ebe25cc3bfb930eb8e61bfef96198d0c22151623f5614cfcb23a3980173f41
  | 39 => 0x1a7346b53ad1e7ff963e19df28fc7c2127f6649dcb65edab1d371c1df4384a2eb964acfc4f03f978abd590f8f8283c6936ffd8a67e591d1d1f65bef7f4b6e5bd51c21c7746fe033c25002ab4d1464536a83ef91a9db43daa674d5fe70aa27a4de1e82ddd09ea4776ce77865f864fba1a7325d0b3ba1e7742bfe13973f09e9ff4fe9d0e9e4908b10959a3e3589526f940824f49a58431ce1573362a0f58844ad81ca03d1b5f49136c8d5aac76944d162cc7a8ebe2c657d0f1b6c87c2e53c36e8b37dd17f6ac95cd5b69c15488ffdc892b9d324c9b53afc86c90c975a7ca1562147e8ceb9f8a2d516a2e6ab3016114a4a17bb037497ab687e97dfe7bee33e4e564cd7277bed9eddfb7799b5af813e5c7b083d6e3843cee2619f091456922f70d440c48ab0e09819143cfebf9117477cfebf9e2e92931056f607899aff9593a55945f67929a87bb652a9fc3bf1efbd4e5473f32e40ae3b317c49f9f9a799a5d181a6651c9bc84e4c782b7e1efc2be4b6ceefd867bfcd6bd341e8d7d33040f05051a812969eef22f6c50e10853de4422cfebf005cf956869c830ac5fdabb168786ccaef5f3fc5aba8f1c45782d0773252a1872ebd146ffc53a7677388cbf0d4e9a2b9b70774902362055e04f1e4f34515d200f30e882a947d938b123c79c2985386bebecd504db3b505de6a506c1d463f4747b387f8197e193e1093eb70974d0144b9b5a056d606f62d2cb90687e5abe19983bae5b8b4e612e39639f81
  | 40 => 0x2612f601e6b06687a1981f893e663e9510eaaa0599dcc3aa2d7afb4975450eaca1d514582f82d86ba9ba27cfd15d3ddcd3650e180d9b9b6502d2746ccbb023666dfe8d9b4d6005dc4e3ebf101468458d8947132ef1cca8f8cc429e33137be2a73ab8983783bfa670b9d543406cfd5eead2217e7ca410f84bae2b482053b8f02180abb5a7bc4d1742195742e84ce0ae548f5aae4208c3c7e07ed2f7297d94ed038cbaaa4dcd56d6293746f4b4a0326308b52b094deb27ea2b1d4de94f545f9b90aed815b18197c0a89db1448db4739b0da9afdbe28320fc0552195d6a969266203510152a514cc30eef52a3f6b516b90d77fad3c77e13ac7857232a7eb14a60f9ace10d7c86dc769790e1af9519f9479c896f5a10aff77deda40cd6d28bf69b6aa9d6a2d6d24f0bf6317f32193f0a4699ad1a30a9fb086b7aeb73012136fb092fb095ef646fb2284d575426a6f358b64de0253169634a9563363632ba025aa4bd8cd14dd6aa4f23553ac23eb659f273d61edade8549a27f634f13477a62271c227d8d9f3c902b81bc6602c22a17f7d9979f66f6cfb37b7576c6a43ab8d52ffe5c6b47ff4747b387f412fc327c2127b384bebcc2824486571c33308f5cb716b26b98267084521bef221568d6be25cc3bfb91e23f41c7fd36bf63002e7eac299f96a730dfe7214cfc0afe10a38434e6afc21
  | 41 => 0x1147f7b27107ea0efaa757bfe47bf39fc6b0bd826bf92fa66c7d229b3cae8b5b9c1c3b963f0f83df98dece03f31a33d091891463faa1144932abb2c096476b256b0fecf396c9644ff2848a06a7895d2d5c6b8efef297847362dfa938e4ca53be5b7ac1f7bccf60cdc677daaaa4478b35444f8a28bf7eb7c5a0d5518ecd7161577af2d030eb168bee0736f6736fb2446ed9b46bb36bec2f2aa105499cc6005da237a8bfdaf4c8523d4e15ace829ebda89396cd66add280cd97af5172aa794d115c98dd233b1e875890a7568f26b8998dda14a8fea772cd6854265512aba5a8bf2d9ab1c451d5486319d74cd4e8c3a9182114e8653f4635b3b854fe334fe3318ca0b8f19d279e83c7067473ec7539356b7d9eef058852f258de3ee37883e8b35f1f7cfd0c5f6c6f6051249e793daaf929b32f939541c1b7fef1c6ab1678432c692e832d6b9a2fc2a3504e94c98a4f9eabe8a37b94b263d8331c9124a4c8a492e446cf9ea4947cf6b66ad6cb54b6f435efe11ad5ba787dc429e3225278dafac57a9602d0180a64bc18bc857bab34528650f65fd51357e8a77ccaf4cd069a068a5e20d4e85d0bca5595d1799554360960ace6b002ee271aaa31a884637fd18c5af226198b0d6d9bd84a8ce2ae262dfc1dc22b24518bde334421d7185f0972c4ee3c08674aed9c15cdf44d40b91f9630f1f81
  | 42 => 0x45320734d329fc58befe8c6271a11fb017ed64a7592519458d64d77d2f6ec2487e77582bb091715181caa3c80decb00789671fee422349fc3c6a1d95f5538ca59904851e1b698beec2d09dff1352dd4425f316b88acebc9aeacfc34ff82ac47e188eeb559019e1910caa5399512be827e31cdc7b066791bfae94419df6d064731d4d0723fbeb6898cbfbb0b751a8fa6773749685524b10aa867d64d4e5a16af0368d2050a8464796920f85ad9e4771cb4626c290348f54c6da99c35f797f28360a23ae4a4d2bf6357ec73fad4017fff00bde4a0ccc572343b195d0a9d37ba472d1196588cb462cd73a157b2164c67d211a89c8fffb5ad5935446b59d9ccc673531ff612125012c26b1aabd84572a8da64d6898962ba841ca299adebac1face9694d61a32acfbd57894f4d91b446cf559fbac3df5bdc850103bbcbdb58a5afd0d94f3bfb1bbfb58532129c551898227738e4e8b639c565bf83b852216abee6c137b41bd845d41f333e349afef36505ad669da92fec292c0e1f23b89847f45750f515c50321f8d38643fc26c6dc32f3f84bd44ef19a9e2574b5bdac09a3b4507b1e3f2d0263bb670971ea2a27015444d563ef021f7bd633fe7ad6
  | 43 => 0x174d60ce06646b78829a3fb5d46eb5d76eb5d46b5492ed5e3b89099bc35f410e7aa46a2054623d7318c51514a37c52ca1a7c11a8ee148d890eeae92328092e2a11e4bd54393cb41542325d0959640e3d51d8d5d2e4c9e4b95743e01544a8e4ef9d347ff51ed2cdb8050aba22ff79ea8ea4f240f68456f365163e29ab3fb1c2fad79bdb3ce41b454538a5012d7e58fff6ef09aafd43e0af3e497d0f208ffd3caa8ffc63f57c02f9b3aae8f2bfec3cf5c6a157451fc1968aad587588e94555639bdfbea91dc3c110954851e3b7e6ff3f0c2980cd79a25261ac64163f53cdf2dba11de86a242d3653a1e08ab1b3cc8f1722b9732bacf98414731823b43786552a7ec62fdad5f0142207ba983d9534da74c9006cc5f4ed4b28e99443032e4298f4110f0ce6e1ad65fd7d8af7b315c963530d5c6d4ca41fbe4fde8e53642e32fe65f4cb37743d29591f1d9f973ba07f52a7427f0d45a94ad1c35c7aaa7429bad5671e357248b057ffec1f7eb0ab436531cb94f466a5e0682971ef2b5d61398ba472a6190a353281fb1a2c093f625e7fcc8b1f460657b637a0299969bc207fe2952bd60e8e5352a92ea143ec92a91a85014aaf6298f414a8f034a329cc606e0158b097b530d5c94154b077a8ad6326d674ce12f637a78606b06c1
  | 44 => 0xdeda964ffd4aa548e16aa145feeb7aee445f2a8290928b33d1bec513bac0048fdd1c152a3945136a04514a38bec9a44ec557a5806ce553d7bd637ad6ad9110b95255676fcb1f86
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
def t0 := verifiedTree 3 3 0 1 0 827 2050 0 437
set_option maxRecDepth 14000 in
def t1 := verifiedTree 3 3 1 1 827 140 778 0 660
set_option maxRecDepth 14000 in
def t2 := verifiedTree 3 3 2 1 967 30 323 0 730
set_option maxRecDepth 14000 in
def t3 := verifiedTree 3 3 3 3 997 12 334 0 805
set_option maxRecDepth 14000 in
def t4 := verifiedTree 6 3 0 1 0 0 194 1 89
set_option maxRecDepth 14000 in
def t5 := verifiedTree 6 3 1 1 0 129 858 1 377
set_option maxRecDepth 14000 in
def t6 := verifiedTree 6 3 2 1 129 19 436 1 460
set_option maxRecDepth 14000 in
def t7 := verifiedTree 6 3 3 1 148 31 590 1 558
set_option maxRecDepth 14000 in
def t8 := verifiedTree 6 3 4 1 179 20 413 2 146
set_option maxRecDepth 14000 in
def t9 := verifiedTree 6 3 5 2 199 21 396 2 239
set_option maxRecDepth 14000 in
def t10 := verifiedTree 6 3 7 8 220 12 372 2 303
set_option maxRecDepth 14000 in
def t11 := verifiedTree 6 3 15 1 232 0 159 2 361
set_option maxRecDepth 14000 in
def t12 := verifiedTree 6 3 16 1 232 92 679 3 250
set_option maxRecDepth 14000 in
def t13 := verifiedTree 6 3 17 1 324 47 562 3 386
set_option maxRecDepth 14000 in
def t14 := verifiedTree 6 3 18 1 371 32 447 3 481
set_option maxRecDepth 14000 in
def t15 := verifiedTree 6 3 19 1 403 27 271 3 524
set_option maxRecDepth 14000 in
def t16 := verifiedTree 6 3 20 3 430 20 441 4 130
set_option maxRecDepth 14000 in
def t17 := verifiedTree 6 3 23 6 450 0 325 4 242
set_option maxRecDepth 14000 in
def t18 := verifiedTree 6 3 29 1 450 0 380 4 326
set_option maxRecDepth 14000 in
def t19 := verifiedTree 6 3 30 1 450 0 314 4 370
set_option maxRecDepth 14000 in
def t20 := verifiedTree 6 3 31 2 450 0 384 5 118
set_option maxRecDepth 14000 in
def t21 := verifiedTree 6 3 33 7 450 0 298 5 192
set_option maxRecDepth 14000 in
def t22 := verifiedTree 6 3 40 1 450 0 222 5 247
set_option maxRecDepth 14000 in
def t23 := verifiedTree 6 3 41 3 450 0 450 5 296
set_option maxRecDepth 14000 in
def t24 := verifiedTree 6 3 44 8 450 0 446 6 115
set_option maxRecDepth 14000 in
def t25 := verifiedTree 6 3 52 10 450 0 268 6 150
set_option maxRecDepth 14000 in
def t26 := verifiedTree 6 3 62 1 450 6 411 6 326
set_option maxRecDepth 14000 in
def t27 := verifiedTree 6 3 63 1 456 156 1063 6 658
set_option maxRecDepth 14000 in
def t28 := verifiedTree 6 3 64 1 612 112 565 7 193
set_option maxRecDepth 14000 in
def t29 := verifiedTree 6 3 65 1 724 15 334 7 276
set_option maxRecDepth 14000 in
def t30 := verifiedTree 6 3 66 1 739 52 375 7 334
set_option maxRecDepth 14000 in
def t31 := verifiedTree 6 3 67 1 791 73 471 7 466
set_option maxRecDepth 14000 in
def t32 := verifiedTree 6 3 68 3 864 37 371 8 117
set_option maxRecDepth 14000 in
def t33 := verifiedTree 6 3 71 9 901 29 404 8 208
set_option maxRecDepth 14000 in
def t34 := verifiedTree 6 3 80 1 930 9 348 8 347
set_option maxRecDepth 14000 in
def t35 := verifiedTree 6 3 81 1 939 117 850 8 668
set_option maxRecDepth 14000 in
def t36 := verifiedTree 6 3 82 1 1056 63 723 9 309
set_option maxRecDepth 14000 in
def t37 := verifiedTree 6 3 83 1 1119 29 465 9 461
set_option maxRecDepth 14000 in
def t38 := verifiedTree 6 3 84 1 1148 32 419 9 596
set_option maxRecDepth 14000 in
def t39 := verifiedTree 6 3 85 1 1180 35 327 9 688
set_option maxRecDepth 14000 in
def t40 := verifiedTree 6 3 86 3 1215 24 435 10 202
set_option maxRecDepth 14000 in
def t41 := verifiedTree 6 3 89 9 1239 9 365 10 327
set_option maxRecDepth 14000 in
def t42 := verifiedTree 6 3 98 1 1248 66 991 10 700
set_option maxRecDepth 14000 in
def t43 := verifiedTree 6 3 99 1 1314 161 801 10 969
set_option maxRecDepth 14000 in
def t44 := verifiedTree 6 3 100 1 1475 34 516 11 268
set_option maxRecDepth 14000 in
def t45 := verifiedTree 6 3 101 1 1509 102 566 11 471
set_option maxRecDepth 14000 in
def t46 := verifiedTree 6 3 102 1 1611 72 572 11 648
set_option maxRecDepth 14000 in
def t47 := verifiedTree 6 3 103 1 1683 35 259 11 726
set_option maxRecDepth 14000 in
def t48 := verifiedTree 6 3 104 2 1718 36 438 12 230
set_option maxRecDepth 14000 in
def t49 := verifiedTree 6 3 106 7 1754 14 445 12 359
set_option maxRecDepth 14000 in
def t50 := verifiedTree 6 3 113 3 1768 9 214 12 449
set_option maxRecDepth 14000 in
def t51 := verifiedTree 6 3 116 1 1777 75 472 12 616
set_option maxRecDepth 14000 in
def t52 := verifiedTree 6 3 117 1 1852 99 537 13 236
set_option maxRecDepth 14000 in
def t53 := verifiedTree 6 3 118 2 1951 39 388 13 341
set_option maxRecDepth 14000 in
def t54 := verifiedTree 6 3 120 3 1990 49 406 13 432
set_option maxRecDepth 14000 in
def t55 := verifiedTree 6 3 123 8 2039 12 369 13 556
set_option maxRecDepth 14000 in
def t56 := verifiedTree 6 3 131 1 2051 6 395 14 225
set_option maxRecDepth 14000 in
def t57 := verifiedTree 6 3 132 5 2057 7 437 14 349
set_option maxRecDepth 14000 in
def t58 := verifiedTree 6 3 137 6 2064 0 91 14 378
set_option maxRecDepth 14000 in
def t59 := verifiedTree 6 3 143 1 2064 57 517 14 594
set_option maxRecDepth 14000 in
def t60 := verifiedTree 6 3 144 2 2121 17 340 15 168
set_option maxRecDepth 14000 in
def t61 := verifiedTree 6 3 146 4 2138 31 430 15 295
set_option maxRecDepth 14000 in
def t62 := verifiedTree 6 3 150 7 2169 9 407 15 467
set_option maxRecDepth 14000 in
def t63 := verifiedTree 6 3 157 1 2178 21 223 15 544
set_option maxRecDepth 14000 in
def t64 := verifiedTree 6 3 158 2 2199 34 428 16 204
set_option maxRecDepth 14000 in
def t65 := verifiedTree 6 3 160 9 2233 13 438 16 330
set_option maxRecDepth 14000 in
def t66 := verifiedTree 6 3 169 9 2246 25 419 16 446
set_option maxRecDepth 14000 in
def t67 := verifiedTree 6 3 178 10 2271 2 434 16 550
set_option maxRecDepth 14000 in
def t68 := verifiedTree 6 3 188 9 2273 18 375 17 179
set_option maxRecDepth 14000 in
def t69 := verifiedTree 6 3 197 15 2291 7 434 17 311
set_option maxRecDepth 14000 in
def t70 := verifiedTree 6 3 212 20 2298 0 183 17 351
set_option maxRecDepth 14000 in
def t71 := verifiedTree 6 3 232 1 2298 139 813 17 675
set_option maxRecDepth 14000 in
def t72 := verifiedTree 6 3 233 1 2437 131 652 18 234
set_option maxRecDepth 14000 in
def t73 := verifiedTree 6 3 234 1 2568 18 332 18 340
set_option maxRecDepth 14000 in
def t74 := verifiedTree 6 3 235 1 2586 126 648 18 574
set_option maxRecDepth 14000 in
def t75 := verifiedTree 6 3 236 1 2712 36 319 18 676
set_option maxRecDepth 14000 in
def t76 := verifiedTree 6 3 237 2 2748 27 362 19 175
set_option maxRecDepth 14000 in
def t77 := verifiedTree 6 3 239 6 2775 34 447 19 301
set_option maxRecDepth 14000 in
def t78 := verifiedTree 6 3 245 4 2809 12 434 19 482
set_option maxRecDepth 14000 in
def t79 := verifiedTree 6 3 249 1 2821 55 678 19 668
set_option maxRecDepth 14000 in
def t80 := verifiedTree 6 3 250 1 2876 66 513 20 224
set_option maxRecDepth 14000 in
def t81 := verifiedTree 6 3 251 1 2942 95 628 20 406
set_option maxRecDepth 14000 in
def t82 := verifiedTree 6 3 252 1 3037 69 483 20 501
set_option maxRecDepth 14000 in
def t83 := verifiedTree 6 3 253 1 3106 31 282 20 588
set_option maxRecDepth 14000 in
def t84 := verifiedTree 6 3 254 2 3137 37 327 21 130
set_option maxRecDepth 14000 in
def t85 := verifiedTree 6 3 256 8 3174 19 390 21 244
set_option maxRecDepth 14000 in
def t86 := verifiedTree 6 3 264 1 3193 36 278 21 324
set_option maxRecDepth 14000 in
def t87 := verifiedTree 6 3 265 1 3229 22 433 21 438
set_option maxRecDepth 14000 in
def t88 := verifiedTree 6 3 266 3 3251 22 392 22 145
set_option maxRecDepth 14000 in
def t89 := verifiedTree 6 3 269 6 3273 0 268 22 195
set_option maxRecDepth 14000 in
def t90 := verifiedTree 6 3 275 1 3273 38 334 22 332
set_option maxRecDepth 14000 in
def t91 := verifiedTree 6 3 276 1 3311 26 342 22 455
set_option maxRecDepth 14000 in
def t92 := verifiedTree 6 3 277 4 3337 29 425 23 162
set_option maxRecDepth 14000 in
def t93 := verifiedTree 6 3 281 6 3366 38 440 23 315
set_option maxRecDepth 14000 in
def t94 := verifiedTree 6 3 287 1 3404 54 395 23 448
set_option maxRecDepth 14000 in
def t95 := verifiedTree 6 3 288 2 3458 54 420 23 585
set_option maxRecDepth 14000 in
def t96 := verifiedTree 6 3 290 8 3512 28 377 24 123
set_option maxRecDepth 14000 in
def t97 := verifiedTree 6 3 298 2 3540 28 356 24 262
set_option maxRecDepth 14000 in
def t98 := verifiedTree 6 3 300 3 3568 41 412 24 382
set_option maxRecDepth 14000 in
def t99 := verifiedTree 6 3 303 8 3609 26 410 24 480
set_option maxRecDepth 14000 in
def t100 := verifiedTree 6 3 311 10 3635 22 438 25 203
set_option maxRecDepth 14000 in
def t101 := verifiedTree 6 3 321 15 3657 6 418 25 314
set_option maxRecDepth 14000 in
def t102 := verifiedTree 6 3 336 20 3663 7 423 25 449
set_option maxRecDepth 14000 in
def t103 := verifiedTree 6 3 356 2 3670 13 379 25 560
set_option maxRecDepth 14000 in
def t104 := verifiedTree 6 3 358 5 3683 1 165 26 65
set_option maxRecDepth 14000 in
def t105 := verifiedTree 6 3 363 1 3684 103 640 26 262
set_option maxRecDepth 14000 in
def t106 := verifiedTree 6 3 364 1 3787 50 448 26 386
set_option maxRecDepth 14000 in
def t107 := verifiedTree 6 3 365 1 3837 89 475 26 529
set_option maxRecDepth 14000 in
def t108 := verifiedTree 6 3 366 1 3926 48 325 27 154
set_option maxRecDepth 14000 in
def t109 := verifiedTree 6 3 367 2 3974 30 344 27 241
set_option maxRecDepth 14000 in
def t110 := verifiedTree 6 3 369 9 4004 13 396 27 358
set_option maxRecDepth 14000 in
def t111 := verifiedTree 6 3 378 1 4017 13 335 27 474
set_option maxRecDepth 14000 in
def t112 := verifiedTree 6 3 379 2 4030 11 425 28 150
set_option maxRecDepth 14000 in
def t113 := verifiedTree 6 3 381 5 4041 3 205 28 183
set_option maxRecDepth 14000 in
def t114 := verifiedTree 6 3 386 1 4044 27 331 28 322
set_option maxRecDepth 14000 in
def t115 := verifiedTree 6 3 387 3 4071 15 435 28 424
set_option maxRecDepth 14000 in
def t116 := verifiedTree 6 3 390 8 4086 2 251 29 104
set_option maxRecDepth 14000 in
def t117 := verifiedTree 6 3 398 1 4088 3 207 29 198
set_option maxRecDepth 14000 in
def t118 := verifiedTree 6 3 399 2 4091 28 393 29 355
set_option maxRecDepth 14000 in
def t119 := verifiedTree 6 3 401 3 4119 21 424 29 470
set_option maxRecDepth 14000 in
def t120 := verifiedTree 6 3 404 8 4140 14 365 30 168
set_option maxRecDepth 14000 in
def t121 := verifiedTree 6 3 412 13 4154 6 424 30 306
set_option maxRecDepth 14000 in
def t122 := verifiedTree 6 3 425 11 4160 9 437 30 394
set_option maxRecDepth 14000 in
def t123 := verifiedTree 6 3 436 26 4169 0 283 30 460
set_option maxRecDepth 14000 in
def t124 := verifiedTree 6 3 462 1 4169 7 214 31 80
set_option maxRecDepth 14000 in
def t125 := verifiedTree 6 3 463 1 4176 12 388 31 222
set_option maxRecDepth 14000 in
def t126 := verifiedTree 6 3 464 3 4188 13 450 31 332
set_option maxRecDepth 14000 in
def t127 := verifiedTree 6 3 467 7 4201 2 260 31 380
set_option maxRecDepth 14000 in
def t128 := verifiedTree 6 3 474 1 4203 47 454 32 169
set_option maxRecDepth 14000 in
def t129 := verifiedTree 6 3 475 1 4250 37 422 32 303
set_option maxRecDepth 14000 in
def t130 := verifiedTree 6 3 476 1 4287 25 314 32 361
set_option maxRecDepth 14000 in
def t131 := verifiedTree 6 3 477 3 4312 13 387 32 437
set_option maxRecDepth 14000 in
def t132 := verifiedTree 6 3 480 7 4325 2 170 33 68
set_option maxRecDepth 14000 in
def t133 := verifiedTree 6 3 487 1 4327 37 382 33 236
set_option maxRecDepth 14000 in
def t134 := verifiedTree 6 3 488 1 4364 15 384 33 383
set_option maxRecDepth 14000 in
def t135 := verifiedTree 6 3 489 3 4379 8 409 33 473
set_option maxRecDepth 14000 in
def t136 := verifiedTree 6 3 492 7 4387 0 174 34 72
set_option maxRecDepth 14000 in
def t137 := verifiedTree 6 3 499 1 4387 53 416 34 265
set_option maxRecDepth 14000 in
def t138 := verifiedTree 6 3 500 2 4440 34 377 34 379
set_option maxRecDepth 14000 in
def t139 := verifiedTree 6 3 502 9 4474 18 373 34 461
set_option maxRecDepth 14000 in
def t140 := verifiedTree 6 3 511 2 4492 11 345 35 187
set_option maxRecDepth 14000 in
def t141 := verifiedTree 6 3 513 3 4503 21 430 35 351
set_option maxRecDepth 14000 in
def t142 := verifiedTree 6 3 516 14 4524 6 441 35 486
set_option maxRecDepth 14000 in
def t143 := verifiedTree 6 3 530 10 4530 4 423 35 570
set_option maxRecDepth 14000 in
def t144 := verifiedTree 6 3 540 30 4534 0 399 36 141
set_option maxRecDepth 14000 in
def t145 := verifiedTree 6 3 570 3 4534 5 413 36 284
set_option maxRecDepth 14000 in
def t146 := verifiedTree 6 3 573 9 4539 5 421 36 408
set_option maxRecDepth 14000 in
def t147 := verifiedTree 6 3 582 13 4544 5 438 36 490
set_option maxRecDepth 14000 in
def t148 := verifiedTree 6 3 595 11 4549 8 353 37 182
set_option maxRecDepth 14000 in
def t149 := verifiedTree 6 3 606 10 4557 6 434 37 301
set_option maxRecDepth 14000 in
def t150 := verifiedTree 6 3 616 3 4563 1 425 37 455
set_option maxRecDepth 14000 in
def t151 := verifiedTree 6 3 619 14 4564 4 450 37 556
set_option maxRecDepth 14000 in
def t152 := verifiedTree 6 3 633 27 4568 0 450 38 129
set_option maxRecDepth 14000 in
def t153 := verifiedTree 6 3 660 10 4568 5 368 38 304
set_option maxRecDepth 14000 in
def t154 := verifiedTree 6 3 670 3 4573 21 414 38 440
set_option maxRecDepth 14000 in
def t155 := verifiedTree 6 3 673 13 4594 9 399 38 541
set_option maxRecDepth 14000 in
def t156 := verifiedTree 6 3 686 21 4603 6 445 39 128
set_option maxRecDepth 14000 in
def t157 := verifiedTree 6 3 707 17 4609 0 429 39 257
set_option maxRecDepth 14000 in
def t158 := verifiedTree 6 3 724 13 4609 3 446 39 355
set_option maxRecDepth 14000 in
def t159 := verifiedTree 6 3 737 35 4612 1 445 39 462
set_option maxRecDepth 14000 in
def t160 := verifiedTree 6 3 772 36 4613 0 439 40 114
set_option maxRecDepth 14000 in
def t161 := verifiedTree 6 3 808 23 4613 0 422 40 231
set_option maxRecDepth 14000 in
def t162 := verifiedTree 6 3 831 15 4613 0 426 40 302
set_option maxRecDepth 14000 in
def t163 := verifiedTree 6 3 846 1 4613 18 390 40 462
set_option maxRecDepth 14000 in
def t164 := verifiedTree 6 3 847 2 4631 31 444 41 154
set_option maxRecDepth 14000 in
def t165 := verifiedTree 6 3 849 7 4662 0 372 41 230
set_option maxRecDepth 14000 in
def t166 := verifiedTree 6 3 856 4 4662 11 450 41 347
set_option maxRecDepth 14000 in
def t167 := verifiedTree 6 3 860 10 4673 8 408 41 414
set_option maxRecDepth 14000 in
def t168 := verifiedTree 6 3 870 19 4681 0 410 42 104
set_option maxRecDepth 14000 in
def t169 := verifiedTree 6 3 889 4 4681 0 228 42 173
set_option maxRecDepth 14000 in
def t170 := verifiedTree 6 3 893 5 4681 3 438 42 298
set_option maxRecDepth 14000 in
def t171 := verifiedTree 6 3 898 10 4684 1 448 42 387
set_option maxRecDepth 14000 in
def t172 := verifiedTree 6 3 908 18 4685 0 389 43 122
set_option maxRecDepth 14000 in
def t173 := verifiedTree 6 3 926 20 4685 0 441 43 241
set_option maxRecDepth 14000 in
def t174 := verifiedTree 6 3 946 27 4685 0 353 43 305
set_option maxRecDepth 14000 in
def t175 := verifiedTree 6 3 973 18 4685 2 447 43 405
set_option maxRecDepth 14000 in
def t176 := verifiedTree 6 3 991 18 4687 0 240 44 67
def sizes3 : List Nat := [1,1,1,3]
set_option maxRecDepth 22000 in
theorem full3 : Covers 3 3 sizes3 0 := ⟨t0.down,t1.down,t2.down,t3.down,Nat.le_refl 6⟩
def sizes6 : List Nat := [1,1,1,1,1,2,8,1,1,1,1,1,3,6,1,1,2,7,1,3,8,10,1,1,1,1,1,1,3,9,1,1,1,1,1,1,3,9,1,1,1,1,1,1,2,7,3,1,1,2,3,8,1,5,6,1,2,4,7,1,2,9,9,10,9,15,20,1,1,1,1,1,2,6,4,1,1,1,1,1,2,8,1,1,3,6,1,1,4,6,1,2,8,2,3,8,10,15,20,2,5,1,1,1,1,2,9,1,2,5,1,3,8,1,2,3,8,13,11,26,1,1,3,7,1,1,1,3,7,1,1,3,7,1,2,9,2,3,14,10,30,3,9,13,11,10,3,14,27,10,3,13,21,17,13,35,36,23,15,1,2,7,4,10,19,4,5,10,18,20,27,18,18]
set_option maxRecDepth 22000 in
theorem full6 : Covers 6 3 sizes6 0 := ⟨t4.down,t5.down,t6.down,t7.down,t8.down,t9.down,t10.down,t11.down,t12.down,t13.down,t14.down,t15.down,t16.down,t17.down,t18.down,t19.down,t20.down,t21.down,t22.down,t23.down,t24.down,t25.down,t26.down,t27.down,t28.down,t29.down,t30.down,t31.down,t32.down,t33.down,t34.down,t35.down,t36.down,t37.down,t38.down,t39.down,t40.down,t41.down,t42.down,t43.down,t44.down,t45.down,t46.down,t47.down,t48.down,t49.down,t50.down,t51.down,t52.down,t53.down,t54.down,t55.down,t56.down,t57.down,t58.down,t59.down,t60.down,t61.down,t62.down,t63.down,t64.down,t65.down,t66.down,t67.down,t68.down,t69.down,t70.down,t71.down,t72.down,t73.down,t74.down,t75.down,t76.down,t77.down,t78.down,t79.down,t80.down,t81.down,t82.down,t83.down,t84.down,t85.down,t86.down,t87.down,t88.down,t89.down,t90.down,t91.down,t92.down,t93.down,t94.down,t95.down,t96.down,t97.down,t98.down,t99.down,t100.down,t101.down,t102.down,t103.down,t104.down,t105.down,t106.down,t107.down,t108.down,t109.down,t110.down,t111.down,t112.down,t113.down,t114.down,t115.down,t116.down,t117.down,t118.down,t119.down,t120.down,t121.down,t122.down,t123.down,t124.down,t125.down,t126.down,t127.down,t128.down,t129.down,t130.down,t131.down,t132.down,t133.down,t134.down,t135.down,t136.down,t137.down,t138.down,t139.down,t140.down,t141.down,t142.down,t143.down,t144.down,t145.down,t146.down,t147.down,t148.down,t149.down,t150.down,t151.down,t152.down,t153.down,t154.down,t155.down,t156.down,t157.down,t158.down,t159.down,t160.down,t161.down,t162.down,t163.down,t164.down,t165.down,t166.down,t167.down,t168.down,t169.down,t170.down,t171.down,t172.down,t173.down,t174.down,t175.down,t176.down,Nat.le_refl 1009⟩
end FiniteModuli.Base420.Isolated
end

namespace FiniteModuli.TwinCell420
def digit (B : Nat) (j : Fin 9) := (B >>> (5*j.val))%32
end FiniteModuli.TwinCell420
namespace FiniteModuli.IsolatedResidual420
def oddCount (B : Nat) := ((List.finRange 9).map fun j => TwinCell420.digit B j%2).sum
end FiniteModuli.IsolatedResidual420

open Finset
namespace FiniteModuli.IsolatedResidual420
open TwinCell420

theorem unique_physical_parity {B : Nat} (P : Fin 9→ZMod 420)
    (rep : ∀j,(P j).val%30=digit B j) (one : oddCount B=1) :
    ∃ e : Fin 9, ∀i,i≠e → (P i-P e).val%2=1 := by
  let odd (i : Fin 9) := digit B i%2=1
  have cnt : (univ.filter odd).card=1 := by
    have eq (i : Fin 9) : (if odd i then 1 else 0 : Nat)=digit B i%2 := by
      simp only [odd]; split <;> omega
    calc
      _ = ∑i : Fin 9,(if odd i then 1 else 0 : Nat) := (Finset.sum_boole (R := Nat) odd univ).symm
      _ = ∑i : Fin 9,digit B i%2 := sum_congr rfl fun i _=>eq i
      _ = 1 := by
        change (List.map (fun i=>digit B i%2) (List.ofFn fun i : Fin 9=>i)).sum=1 at one
        rw [List.map_ofFn,List.sum_ofFn] at one
        exact one
  obtain ⟨e,he,unq⟩ := Finset.card_eq_one_iff_existsUnique.mp cnt
  refine ⟨e,fun i ne=>?_⟩
  have oe : digit B e%2=1 := (mem_filter.mp he).2
  have oi : digit B i%2≠1 := fun h=>ne (unq i (mem_filter.mpr ⟨mem_univ _,h⟩))
  have hi:=rep i; have he:=rep e
  have val:=ZMod.val_add (P i-P e) (P e)
  rw [sub_add_cancel] at val
  omega
end FiniteModuli.IsolatedResidual420


namespace FiniteModuli.CubeCRT420.Isolated
open CubeCRT

def separated (L : List (ZMod 420)) : Prop := ∀ a∈L, a+210 ∉ L

theorem separated_remap {L : List (ZMod 420)} (sep : separated L)
    (u : (ZMod 420)ˣ) (t : ZMod 420) : separated (L.map fun x=>(u:ZMod 420)*(x-t)) := by
  intro X hx hy
  obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hx
  obtain ⟨b,hb,eq⟩:=List.mem_map.mp hy
  have fixed : ∀v : ZMod 420, v.val.Coprime 420 → v*210=210 := by decide +kernel
  have fixU:=fixed u ((ZMod.isUnit_iff_coprime _ _).mp (by simp))
  have eq' : (u:ZMod 420)*(b-t)=(u:ZMod 420)*(a+210-t) := by
    calc _=(u:ZMod 420)*(a-t)+210 :=eq
         _=(u:ZMod 420)*(a-t)+(u:ZMod 420)*210 := congrArg ((u:ZMod 420)*(a-t)+·) fixU.symm
         _=(u:ZMod 420)*(a+210-t) := by ring
  have same : b=a+210 := sub_left_inj.mp ((Units.mulLeft u).injective eq')
  exact sep a ha (same ▸ hb)
end FiniteModuli.CubeCRT420.Isolated
namespace FiniteModuli.CubeCRT420.Isolated
open CubeCRT
def companions (L : List (ZMod 420)) : Prop := ∀a∈L,∃b∈L,b≠a ∧ (b-a).val%2=0

theorem companions_remap {L : List (ZMod 420)} (h : companions L) (u : (ZMod 420)ˣ) (t : ZMod 420) :
    companions (L.map fun x=>(u:ZMod 420)*(x-t)) := by
  intro X hx
  obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hx
  obtain ⟨b,hb,ne,even⟩:=h a ha
  refine ⟨(u:ZMod 420)*(b-t),List.mem_map.mpr ⟨b,hb,rfl⟩,fun eq=>ne (sub_left_inj.mp ((Units.mulLeft u).injective eq)),?_⟩
  have eq : (u:ZMod 420)*(b-t)-(u:ZMod 420)*(a-t)=(u:ZMod 420)*(b-a) := by ring
  rw [eq,ZMod.val_mul,Nat.mod_mod_of_dvd _ (by decide : 2∣420),Nat.mul_mod,even,Nat.mul_zero,Nat.zero_mod]
theorem canonical_balanced {A : Finset (ZMod 420)} (size : A.card=9) (zero : 0∈A)
    (gen : AddSubgroup.closure (A : Set (ZMod 420))=⊤)
    (non : ∀a∈A,∀b∈A,¬IsUnit (b-a)) (cube : Cubes A)
    (ht3 : ¬∃ r : Nat,3≤(A.filter fun x=>x.val%30=r).card)
    (ht2 : ∃ r : Nat,2≤(A.filter fun x=>x.val%30=r).card)
    (hn : ¬∃ r : Nat,2≤(A.filter fun x=>x.val%30=r).card ∧ ∃x∈A,(Nat.dist (x.val%30) r).Coprime 30) (sep : ¬∃a∈A, a+210∈A)
    (comp : ∀a∈A,∃b∈A,b≠a ∧ (b-a).val%2=0) :
    ∃ (X : List (ZMod 420)), Admitted420 X ∧ separated X ∧ companions X ∧ (∃ j T,X.map coordinate30=0::0::j::T ∧ 2≤j ∧ j<30) ∧
      (X.map coordinate30).Pairwise (·≤·) ∧
      ∀ k t,t∈(X.map coordinate30).take k → ∀u : Nat,u.Coprime 30 → ∀W : List Nat,
        W.Perm (((X.map coordinate30).take k).map (affine30 u t)) → (X.map coordinate30).take k≤W := by
  have initialSep : separated A.toList := fun a ha h=>sep ⟨a,Finset.mem_toList.mp ha,Finset.mem_toList.mp h⟩
  obtain ⟨X,ad,⟨prop,hs,hc⟩,sorted,least⟩ := canonical_admitted_with (fun L=>properties L ∧ separated L ∧ companions L)
    ⟨A.toList,admitted_of_set A size zero gen cube (fun x hx y hy _=>non y hy x hx),initial ht3 ht2 hn,initialSep,fun a ha=>by
      obtain ⟨b,hb,ne,h⟩:=comp a (Finset.mem_toList.mp ha);exact ⟨b,Finset.mem_toList.mpr hb,ne,h⟩⟩
    (fun h p => ⟨permuted h.1 p,fun a ha mem=>h.2.1 a (p.mem_iff.mp ha) (p.mem_iff.mp mem),fun a ha=>by
      obtain ⟨b,hb,ne,eq⟩:=h.2.2 a (p.mem_iff.mp ha);exact ⟨b,p.mem_iff.mpr hb,ne,eq⟩⟩)
    (fun h u a=>⟨remapped h.1 u a,separated_remap h.2.1 u a,companions_remap h.2.2 u a⟩)
  exact ⟨X,ad,hs,hc,isolated_prefix X ad prop.1 prop.2 least,sorted,least⟩
end FiniteModuli.CubeCRT420.Isolated
namespace FiniteModuli.Base420.Isolated
open CubeCRT CubeCRT420

theorem balanced_of_cover (h3 : ∃ s,Covers 3 3 s 0) (h6 : ∃ s,Covers 6 3 s 0)
    {A : Finset (ZMod 420)} (size : A.card=9) (zero : 0∈A)
    (gen : AddSubgroup.closure (A : Set (ZMod 420))=⊤)
    (non : ∀a∈A,∀b∈A,¬IsUnit (b-a)) (cube : Cubes A)
    (ht3 : ¬∃ r : Nat,3≤(A.filter fun x=>x.val%30=r).card)
    (ht2 : ∃ r : Nat,2≤(A.filter fun x=>x.val%30=r).card)
    (hn : ¬∃ r : Nat,2≤(A.filter fun x=>x.val%30=r).card ∧ ∃x∈A,(Nat.dist (x.val%30) r).Coprime 30) (sep : ¬∃a∈A, a+210∈A)
    (comp : ∀a∈A,∃b∈A,b≠a ∧ (b-a).val%2=0) :
    ∃ (i : Fin 4687) (B : Finset (ZMod 420)) (P : Fin 9→ZMod 420),
      Cubes B ∧ Function.Injective P ∧ (∀j,P j∈B) ∧
      (∀j,(P j).val%30 = ((isolatedRow i.val >>> (5*j.val))%32)) ∧
      (∀j l,j≠l → ¬IsUnit (P j-P l)) ∧ (∀j l,P j-P l≠210) ∧ IsolatedResidual420.oddCount (isolatedRow i.val)≠1 := by
  obtain ⟨X,ad,noTwin,sameParity,⟨j,T,pre,hj,hb⟩,sorted,least⟩ := CubeCRT420.Isolated.canonical_balanced size zero gen non cube ht3 ht2 hn sep comp
  let Reach (r : List ℕ) := ∃ zs,r=[0]++zs ∧ AllowedPath [0] 0 zs
  have seed : Reach [0] := ⟨[],rfl,trivial⟩
  have grow (r : List ℕ) (z : ℕ) (_ : 1≤r.length) (_ : r.length<9) (h : Reach r)
      (lo : r.getLast?.getD 0≤z) (hi : z<30) (ok : ∀c,reject (r++[z]) z c=false) :
      Reach (r++[z]) := by
    obtain ⟨zs,e,path⟩ := h
    subst r
    refine ⟨zs++[z],List.append_assoc _ _ _,(path_append_iff [0] zs [z]).mpr ⟨path,?_⟩⟩
    exact ⟨lo,hi,ok,trivial⟩
  obtain ⟨zs,e,path⟩ := census_mem Reach seed grow X ad sorted least
  have eq : zs=[0,j]++T := (List.cons.inj (e.symm.trans pre)).2
  rw [eq] at path
  have tPath := ((path_append_iff [0] [0,j] T).mp path).2
  change AllowedPath [0,0,j] j T at tPath
  have lenT : T.length=6 := by
    have h := congrArg List.length pre
    simp [ad.length] at h
    omega
  let p := T.take 3
  let q := T.drop 3
  have lens : p.length=3 ∧ q.length=3 := by simp [p,q,lenT]
  have split : p++q=T := List.take_append_drop _ _
  have routes := (path_append_iff [0,0,j] p q).mp (split ▸ tPath)
  have choices : ∀ j : Fin 30, 2≤j.val → (∀ c : Fin 94,reject [0,0,j.val] j.val c.val=false) →
      ∃ i : Fin 6, frontRow 3 i.val=encode [0,0,j.val] := by decide +kernel
  have good : ∀ c,reject [0,0,j] j c=false := path.2.2.2.2.2.1
  obtain ⟨i,hi⟩ := choices ⟨j,hb⟩ hj (fun c=>good c.val)
  have base : RowMember 3 [0,0,j] := by
    refine ⟨⟨i.val,i.isLt,hi⟩,?_⟩
    intro x hx
    simp at hx
    rcases hx with rfl|rfl
    · decide
    · omega
  obtain ⟨s3,hs3⟩ := h3
  obtain ⟨s6,hs6⟩ := h6
  have m6 := advance_by_forest 3 3 (by decide) s3 hs3 [0,0,j] p rfl lens.1 base routes.1
  have m9 := advance_by_forest 6 3 (by decide) s6 hs6 ([0,0,j]++p) q (by simp [lens.1]) lens.2 m6 routes.2
  change RowMember 9 (([0,0,j]++p)++q) at m9
  rw [List.append_assoc,split] at m9
  change RowMember 9 (0::0::j::T) at m9
  rw [←pre] at m9
  obtain ⟨⟨i,hi,he⟩,digits⟩ := m9
  have bound (i : Nat) : isolatedRow i<2^45 := by
    change (_ &&& (2^45-1))<2^45
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)
  change isolatedRow i%2^45=encode (X.map coordinate30) at he
  rw [Nat.mod_eq_of_lt (bound i)] at he
  have row : readRow 9 (isolatedRow i)=X.map (fun x=>x.val%30) := by
    rw [he,← ad.length,← List.length_map (f:=coordinate30),readRow_encode _ digits]
    exact List.map_congr_left fun x _ => coordinate30_eq x
  obtain ⟨P,inj,inside,pos⟩ := ordered_admitted ad _ row
  have coord (j : Fin 9) : (P j).val%30=TwinCell420.digit (isolatedRow i) j := by
    rw [pos];exact Nat.and_two_pow_sub_one_eq_mod _ 5
  refine ⟨⟨i,hi⟩,X.toFinset,P,ad.cube,inj,inside,coord,?_,?_,?_⟩
  · exact fun j l ne => ad.non _ (inside j) _ (inside l) (inj.ne ne)

  · intro j l same
    apply noTwin (P l) (List.mem_toFinset.mp (inside l))
    have eq : P l+210=P j := (add_comm (P l) 210).trans (sub_eq_iff_eq_add.mp same).symm
    exact eq.symm ▸ List.mem_toFinset.mp (inside j)
  · intro one
    obtain ⟨e,alone⟩:=IsolatedResidual420.unique_physical_parity P coord one
    obtain ⟨b,mb,ne,even⟩:=sameParity (P e) (List.mem_toFinset.mp (inside e))
    have onto : Finset.univ.image P=X.toFinset := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx;obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hx;exact inside j
      · rw [Finset.card_image_of_injective _ inj,List.card_toFinset, List.dedup_eq_self.mpr ad.nodup,ad.length]
        decide
    have mem : b∈Finset.univ.image P := onto ▸ List.mem_toFinset.mpr mb
    obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp mem
    exact (by decide : (0:Nat)≠1) (even.symm.trans (alone j (fun eq=>ne (congrArg P eq))))

end FiniteModuli.Base420.Isolated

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

def coeff {I : Type*} [DecidableEq I] (r : Pair I) (i : I) : ZMod 2 :=
  r.gap (fun j => if j=i then 1 else 0)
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

/-- Each field-direction collision imposes a parity equation on the same nine binary lift variables,
even when the witness has a different anchor from the other rows in the system. -/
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
  (c/9) / 3^(8-j.val-(if j.val < (anchorOf c).val then 1 else 0)) % 3

def physicalRow (c : Nat) : Pair Point :=
  { anchor := anchorOf c
    pos := univ.filter fun j => j≠anchorOf c ∧ digitAt c j=1
    neg := univ.filter fun j => j≠anchorOf c ∧ digitAt c j=2 }

end FiniteModuli.ConstantChecker420
end

section
namespace FiniteModuli.LiftProfile420
def coords (B : Nat) (j : Fin 9) : Int := ((B >>> (5*j.val)) % 32 : Nat)
def groups (G : Nat) (j : Fin 9) : Fin 9 := Fin.ofNat 9 ((G >>> (4*j.val)) % 16)
end FiniteModuli.LiftProfile420
end

section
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

private theorem pack_at (n i : Nat) (hi : i < n) (f : Nat → Bool) : (pack n f).testBit i = f i := by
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

private theorem pack {n : Nat} (f : Nat → Bool) : ∃ w, w < 2^n ∧ ∀ j < n, Nat.testBit w j=f j := by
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
    simp only [Nat.succ_sub_one,show decide (1 ≤ j+1)=true by simp,Bool.true_and]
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

end FiniteModuli.Truth420
end

section
open FiniteModuli.CubeCRT FiniteModuli.Parity420
namespace FiniteModuli.Truth420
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

namespace FiniteModuli.IsolatedField420.MaskTree
inductive Trace where
  | stop
  | split (axis : Nat) (below : List Trace)
  deriving Inhabited

def pivot (a : Nat) : Nat :=
  if a % 64 != 0 then 0 else if (a >>> 6) % 64 != 0 then 6 else if (a >>> 12) % 64 != 0 then 12 else
  if (a >>> 18) % 64 != 0 then 18 else if (a >>> 24) % 64 != 0 then 24 else if (a >>> 30) % 64 != 0 then 30 else 36
end FiniteModuli.IsolatedField420.MaskTree

section
namespace FiniteModuli.IsolatedField420.MaskTree

def small := 1+2^10+2^20+2^30+2^40+2^50+2^60+2^70+2^80
def wsmall (w : Nat) := w-((((w+25*small) &&& (32*small)) >>> 5)*7)
def ms (a : Nat) : Array Nat :=
  let a2 := wsmall (a+a)
  let a3 := wsmall (a+a2)
  let a4 := wsmall (a2+a2)
  #[0,a,a2,a3,a4,wsmall (a4+a),wsmall (a3+a3)]

def zeroDots (base ones v : Nat) :=
  let w := ((base*v) >>> 80) &&& (511*ones)
  let d := (w &&& (7*ones))+((w >>> 3) &&& (7*ones))+((w >>> 6) &&& (7*ones))
  let s := (d &&& (7*ones))+((d >>> 3) &&& (7*ones))
  let r := s - (7*((((s+25*ones) &&& (32*ones)) >>> 5) &&& ones))
  ones ^^^ ((((r+7*ones) &&& (8*ones)) >>> 3) &&& ones)

def fullness : Nat := 2^256-1
def squash (n : Nat) : Nat :=
  let a := n ||| (n >>> 256)
  let b := a ||| (a >>> 512)
  let c := b ||| (b >>> 1024)
  let d := c ||| (c >>> 2048)
  let e := d ||| (d >>> 4096)
  let f := e ||| (e >>> 8192)
  let g := f ||| (f >>> 16384)
  let h := g ||| (g >>> 32768)
  h ||| (h >>> 65536)
def intersectPoly (ys ones hit allow : Nat) :=
  let selected := (ones &&& hit) * fullness
  let bad := selected ^^^ (ys &&& selected)
  let union := squash bad % (2^256)
  allow &&& (fullness ^^^ union)

def unitBasis : List Nat := [2^80,2^70,2^60,2^50,2^40,2^30,2^20,2^10]
def polyGo (bank ones ys count prior : Nat) :
    Nat → Trace → List Nat → Nat → Bool
  | 0,_,_,_ => false
  | _+1,.stop,bs,orig =>
    let hit := bs.foldl (fun w b => if b==0 then w else w &&& zeroDots bank ones b) (zeroDots bank ones orig)
    intersectPoly ys ones hit prior == 0
  | n+1,.split axis kids,bs,orig =>
    let p := pivot axis
    let pivotVec := bs[p/6]?.getD 0
    let mult := ms pivotVec
    let next := bs.zipIdx.map fun (v,i) =>
      let a := (axis >>> (6*i)) % 64
      if a==0 then v else wsmall (v+7*small-(mult[a]?.getD 0))
    let linear := next.foldl (fun w v => if v==0 then w else w &&& zeroDots bank ones v) ones
    kids.length==7 && kids.zipIdx.all fun (kid,i) =>
      let off := wsmall (orig+(mult[i]?.getD 0))
      match kid with
      | .stop => intersectPoly ys ones (linear &&& zeroDots bank ones off) prior == 0
      | .split _ _ => polyGo bank ones ys count prior n kid next off

end FiniteModuli.IsolatedField420.MaskTree
end

section
namespace FiniteModuli.IsolatedField420.MaskTree.Packed

/-- The natural number in the ith packed w-bit lane, counting from the low end. -/
def digit (w v i : ℕ) : ℕ := (v >>> (w*i)) % (1 <<< w)

private theorem digit_div (w v i : ℕ) : digit w v i = v / (2^w)^i % (2^w) := by
  simp [digit,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,pow_mul]

theorem digit_lt (w v i : ℕ) : digit w v i < 2^w := by
  rw [digit_div]; exact Nat.mod_lt _ (by positivity)

theorem digit_bit (w v i j : ℕ) : (digit w v i).testBit j =
    (decide (j < w) && v.testBit (w*i+j)) := by
  simp [digit,Nat.shiftLeft_eq,Nat.testBit_shiftRight]

theorem digit_and (w a b i : ℕ) : digit w (a &&& b) i=digit w a i &&& digit w b i := by
  apply Nat.eq_of_testBit_eq; intro j
  simp only [digit_bit,Nat.testBit_and]; by_cases h : j < w <;> simp [h]

theorem digit_or (w a b i : ℕ) : digit w (a ||| b) i=digit w a i ||| digit w b i := by
  apply Nat.eq_of_testBit_eq; intro j
  simp only [digit_bit,Nat.testBit_or]; by_cases h : j < w <;> simp [h]

theorem digit_xor (w a b i : ℕ) : digit w (a ^^^ b) i=digit w a i ^^^ digit w b i := by
  apply Nat.eq_of_testBit_eq; intro j
  simp only [digit_bit,Nat.testBit_xor]; by_cases h : j < w <;> simp [h]

theorem digit_rshift (w x d i : ℕ) : digit w (x >>> (w*d)) i = digit w x (i+d) := by
  simp [digit,Nat.shiftRight_add,Nat.mul_add,Nat.add_comm]

theorem digit_lshift (w x d i : ℕ) : digit w (x <<< (w*d)) i = if d ≤ i then digit w x (i-d) else 0 := by
  by_cases h : d ≤ i
  · rw [if_pos h]
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
    simp [digit,Nat.mul_add,Nat.shiftRight_add]
  · rw [if_neg h]
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [digit_bit,Nat.testBit_shiftLeft]
    by_cases bj : j < w
    · have hi : i+1 ≤ d := by omega
      have le := Nat.mul_le_mul_left w hi
      rw [Nat.mul_succ] at le
      have no : ¬w*d ≤ w*i+j := by omega
      simp [no]
    · simp [bj]

private theorem split_sub (m x y : ℕ) (hm : 0 < m) (hy : y ≤ x) (hb : y%m ≤ x%m) :
    (x-y)/m=x/m-y/m ∧ (x-y)%m=x%m-y%m := by
  have hq : y/m ≤ x/m := Nat.div_le_div_right hy
  have e : x-y=(x%m-y%m)+m*(x/m-y/m) := by
    rw [Nat.mul_sub]
    have e₁ := Nat.div_add_mod x m
    have e₂ := Nat.div_add_mod y m
    have le := Nat.mul_le_mul_left m hq
    omega
  have low : x%m-y%m < m := by have := Nat.mod_lt x hm; omega
  rw [e,Nat.add_mul_div_left _ _ hm,Nat.add_mul_mod_self_left,Nat.div_eq_of_lt low,
    Nat.mod_eq_of_lt low,zero_add]
  exact ⟨rfl,rfl⟩

theorem digit_add (w x y : ℕ) (noCarry : ∀ i,digit w x i+digit w y i < 2^w) (i : ℕ) :
    digit w (x+y) i = digit w x i+digit w y i := by
  let B : ℕ := 2^w
  have hb : 0 < B := Nat.two_pow_pos _
  have fits : ∀ j,x%B^j+y%B^j < B^j := by
    intro j
    induction j with
    | zero => simp [Nat.mod_one]
    | succ j ih =>
      rw [pow_succ,Nat.mod_mul,Nat.mod_mul (x:=y)]
      have last : x/B^j%B+y/B^j%B < B := by simpa only [B,digit_div] using noCarry j
      calc
        _ = (x%B^j+y%B^j)+B^j*(x/B^j%B+y/B^j%B) := by ring
        _ < B^j+B^j*(x/B^j%B+y/B^j%B) := by omega
        _ = B^j*(x/B^j%B+y/B^j%B+1) := by ring
        _  ≤  B^j*B := Nat.mul_le_mul_left _ last
  simp only [digit_div]
  change (x+y)/B^i%B=x/B^i%B+y/B^i%B
  rw [Nat.add_div (by positivity),if_neg (Nat.not_le_of_gt (fits i)),Nat.add_zero,Nat.add_mod,
    Nat.mod_eq_of_lt (by simpa only [digit_div,B] using noCarry i : x/B^i%B+y/B^i%B < B)]

theorem digit_sub (w x y : ℕ) (hy : y ≤ x) (noBorrow : ∀ i,digit w y i ≤ digit w x i) (i : ℕ) :
    digit w (x-y) i = digit w x i-digit w y i := by
  let B : ℕ := 2^w
  have hb : 0 < B := Nat.two_pow_pos _
  have fits : ∀ j,y%B^j ≤ x%B^j := by
    intro j
    induction j with
    | zero => simp [Nat.mod_one]
    | succ j ih =>
      rw [pow_succ,Nat.mod_mul,Nat.mod_mul (x:=x)]
      exact Nat.add_le_add ih (Nat.mul_le_mul_left _ (by simpa only [B,digit_div] using noBorrow j))
  simp only [digit_div]
  change (x-y)/B^i%B=x/B^i%B-y/B^i%B
  rw [(split_sub (B^i) x y (by positivity) hy (fits i)).1]
  exact (split_sub B _ _ hb (Nat.div_le_div_right hy) (by simpa only [B,digit_div] using noBorrow i)).2


theorem word_le_of_digits {x y : ℕ} (h : ∀ i, digit 256 x i  ≤  digit 256 y i) : x  ≤  y := by
  have hm : ∀ j, x % (2^256)^j  ≤  y % (2^256)^j := by
    intro j
    induction j with
    | zero => simp only [pow_zero,Nat.mod_one,le_refl]
    | succ j ih =>
      rw [pow_succ,Nat.mod_mul,Nat.mod_mul (x:=y)]
      apply Nat.add_le_add ih
      apply Nat.mul_le_mul_left
      simpa [digit,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,pow_mul] using h j
  have hx : x < (2^256)^(x+1) := by
    calc x < 2^(x+1) := (Nat.lt_two_pow_self (n:=x)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
         _  ≤  (2^256)^(x+1) := Nat.pow_le_pow_left (by decide) _
  calc x = x % (2^256)^(x+1) := (Nat.mod_eq_of_lt hx).symm
       _  ≤  y % (2^256)^(x+1) := hm _
       _  ≤  y := Nat.mod_le _ _


def View (v : Nat) (f : Nat → Nat) := ∀ i, digit 256 v i = f i

theorem addV {a b : Nat} {f g : Nat → Nat} (ha : View a f) (hb : View b g)
    (h : ∀ i, f i + g i < 2^256) : View (a+b) (fun i => f i+g i) := by
  intro i
  rw [digit_add _ _ _ (fun j => by simpa only [ha j,hb j] using h j),ha,hb]

theorem scaleV {a : Nat} {f : Nat → Nat} (ha : View a f) (k : Nat)
    (h : ∀ i, f i*k < 2^256) : View (a*k) (fun i => f i*k) := by
  induction k with
  | zero => intro i; simp [digit]
  | succ k ih =>
    have prev := ih (fun i => (Nat.mul_le_mul_left (f i) (Nat.le_succ k)).trans_lt (h i))
    simpa only [Nat.mul_succ] using addV prev ha (fun i => by simpa only [Nat.mul_succ] using h i)

theorem subV {a b : Nat} {f g : Nat → Nat} (ha : View a f) (hb : View b g)
    (h : ∀ i, g i  ≤  f i) : View (a-b) (fun i => f i-g i) := by
  have le j : digit 256 b j  ≤  digit 256 a j := by rw [hb,ha]; exact h j
  intro i
  rw [digit_sub _ _ _ (word_le_of_digits le) le,ha,hb]

theorem andV {a b : Nat} {f g : Nat → Nat} (ha : View a f) (hb : View b g) :
    View (a &&& b) (fun i => f i &&& g i) := by intro i; rw [digit_and,ha,hb]

theorem xorV {a b : Nat} {f g : Nat → Nat} (ha : View a f) (hb : View b g) :
    View (a ^^^ b) (fun i => f i ^^^ g i) := by intro i; rw [digit_xor,ha,hb]

theorem masked_drop {w k z m : Nat} (hk : k  ≤  w) (i : Nat) (hm : digit w m i < 2^(w-k)) :
    digit w ((z >>> k) &&& m) i = ((digit w z i) >>> k) &&& digit w m i := by
  rw [digit_and]
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_and]
  by_cases e : (digit w m i).testBit j=true
  · have hj : j < w-k := by
      by_contra! bad
      have u := Nat.testBit_lt_two_pow (hm.trans_le (Nat.pow_le_pow_right (by decide) bad))
      simp [e] at u
    have h1 : j < w := by omega
    have h2 : k+j < w := by omega
    simp [digit_bit,Nat.testBit_shiftRight,h1,h2,Nat.add_assoc,Nat.add_comm]
  · simp [e]

end FiniteModuli.IsolatedField420.MaskTree.Packed
end

section
namespace FiniteModuli.IsolatedField420.MaskTree.Packed

def pack (w : Nat) (xs : List Nat) :=
  xs.foldr (fun x acc => x+(acc <<< w)) 0

theorem digit_pack (w : Nat) (xs : List Nat) (h : ∀ x∈xs,x < 2^w) (i : Nat) :
    digit w (pack w xs) i = xs[i]?.getD 0 := by
  induction xs generalizing i with
  | nil => simp [pack,digit]
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self)
    have hh := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    change digit w (x+(pack w xs <<< w)) i = _
    cases i with
    | zero =>
      simp [digit,Nat.shiftLeft_eq,Nat.add_mod,Nat.mod_eq_of_lt hx]
    | succ i =>
      change digit w (x+(pack w xs <<< w)) (i+1) = xs[i]?.getD 0
      rw [←hh i]
      simp only [digit,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,Nat.one_mul,Nat.mul_succ,pow_add]
      rw [Nat.mul_comm (2^(w*i)) (2^w),←Nat.div_div_eq_div_mul]
      rw [Nat.mul_comm (pack w xs) (2^w),Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
        Nat.div_eq_of_lt hx,Nat.zero_add]

end FiniteModuli.IsolatedField420.MaskTree.Packed
end

section
open Finset
namespace FiniteModuli.IsolatedField420.MaskTree
def encCoeffs (f : Fin 9 → Nat) :=
  f 0 + 1024 * f 1 + 1048576 * f 2 + 1073741824 * f 3 + 1099511627776 * f 4 + 1125899906842624 * f 5 + 1152921504606846976 * f 6 + 1180591620717411303424 * f 7 + 1208925819614629174706176 * f 8

theorem encCoeffs_lt {f : Fin 9 → Nat} (h : ∀ j,f j < 7) : encCoeffs f < 2^84 := by
  unfold encCoeffs
  have b (j : Fin 9) : f j  ≤  6 := by have := h j;omega
  calc
    _  ≤  7260645391703110116710406 := by
      change _  ≤  6 + 1024*6 + 1048576*6 + 1073741824*6 + 1099511627776*6 + 1125899906842624*6 + 1152921504606846976*6 + 1180591620717411303424*6 + 1208925819614629174706176*6
      gcongr <;> apply b
    _ < _ := by decide

def encPoint (f : Fin 9 → Nat) :=
  f 8 + 1024 * f 7 + 1048576 * f 6 + 1073741824 * f 5 + 1099511627776 * f 4 + 1125899906842624 * f 3 + 1152921504606846976 * f 2 + 1180591620717411303424 * f 1 + 1208925819614629174706176 * f 0

theorem encPoint_lt {f : Fin 9 → Nat} (h : ∀ j,f j < 7) : encPoint f < 2^84 := by
  unfold encPoint
  have b (j : Fin 9) : f j  ≤  6 := by have := h j;omega
  calc
    _  ≤  7260645391703110116710406 := by
      change _  ≤  6 + 1024*6 + 1048576*6 + 1073741824*6 + 1099511627776*6 + 1125899906842624*6 + 1152921504606846976*6 + 1180591620717411303424*6 + 1208925819614629174706176*6
      gcongr <;> apply b
    _ < _ := by decide

def natDot (c p : Fin 9 → Nat) := (c 0 * p 0) + (c 1 * p 1) + (c 2 * p 2) + (c 3 * p 3) + (c 4 * p 4) + (c 5 * p 5) + (c 6 * p 6) + (c 7 * p 7) + (c 8 * p 8)

theorem natDot_eq (c p : Fin 9 → Nat) : natDot c p = ∑ i, c i * p i := by
  simp [natDot,Fin.sum_univ_succ,add_assoc]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3500000 in
theorem convolution9 {c p : Fin 9 → Nat} (hc : ∀ j,c j < 7) (hp : ∀ j,p j < 7) :
    ((encCoeffs c * encPoint p) >>> 80) % 512 = natDot c p := by
  let lo := 1180591620717411303424 * (c 0 * p 1) + 1152921504606846976 * (c 0 * p 2) + 1125899906842624 * (c 0 * p 3) + 1099511627776 * (c 0 * p 4) + 1073741824 * (c 0 * p 5) + 1048576 * (c 0 * p 6) + 1024 * (c 0 * p 7) + (c 0 * p 8) + 1180591620717411303424 * (c 1 * p 2) + 1152921504606846976 * (c 1 * p 3) + 1125899906842624 * (c 1 * p 4) + 1099511627776 * (c 1 * p 5) + 1073741824 * (c 1 * p 6) + 1048576 * (c 1 * p 7) + 1024 * (c 1 * p 8) + 1180591620717411303424 * (c 2 * p 3) + 1152921504606846976 * (c 2 * p 4) + 1125899906842624 * (c 2 * p 5) + 1099511627776 * (c 2 * p 6) + 1073741824 * (c 2 * p 7) + 1048576 * (c 2 * p 8) + 1180591620717411303424 * (c 3 * p 4) + 1152921504606846976 * (c 3 * p 5) + 1125899906842624 * (c 3 * p 6) + 1099511627776 * (c 3 * p 7) + 1073741824 * (c 3 * p 8) + 1180591620717411303424 * (c 4 * p 5) + 1152921504606846976 * (c 4 * p 6) + 1125899906842624 * (c 4 * p 7) + 1099511627776 * (c 4 * p 8) + 1180591620717411303424 * (c 5 * p 6) + 1152921504606846976 * (c 5 * p 7) + 1125899906842624 * (c 5 * p 8) + 1180591620717411303424 * (c 6 * p 7) + 1152921504606846976 * (c 6 * p 8) + 1180591620717411303424 * (c 7 * p 8)
  let hi := (c 1 * p 0) + 1024 * (c 2 * p 0) + (c 2 * p 1) + 1048576 * (c 3 * p 0) + 1024 * (c 3 * p 1) + (c 3 * p 2) + 1073741824 * (c 4 * p 0) + 1048576 * (c 4 * p 1) + 1024 * (c 4 * p 2) + (c 4 * p 3) + 1099511627776 * (c 5 * p 0) + 1073741824 * (c 5 * p 1) + 1048576 * (c 5 * p 2) + 1024 * (c 5 * p 3) + (c 5 * p 4) + 1125899906842624 * (c 6 * p 0) + 1099511627776 * (c 6 * p 1) + 1073741824 * (c 6 * p 2) + 1048576 * (c 6 * p 3) + 1024 * (c 6 * p 4) + (c 6 * p 5) + 1152921504606846976 * (c 7 * p 0) + 1125899906842624 * (c 7 * p 1) + 1099511627776 * (c 7 * p 2) + 1073741824 * (c 7 * p 3) + 1048576 * (c 7 * p 4) + 1024 * (c 7 * p 5) + (c 7 * p 6) + 1180591620717411303424 * (c 8 * p 0) + 1152921504606846976 * (c 8 * p 1) + 1125899906842624 * (c 8 * p 2) + 1099511627776 * (c 8 * p 3) + 1073741824 * (c 8 * p 4) + 1048576 * (c 8 * p 5) + 1024 * (c 8 * p 6) + (c 8 * p 7)
  have parts : encCoeffs c * encPoint p = lo + 2^80*(natDot c p + 1024*hi) := by
    dsimp [encCoeffs,encPoint,lo,hi,natDot]
    ring
  have b (i j : Fin 9) : c i*p j  ≤  36 := Nat.mul_le_mul (by have := hc i;omega : c i ≤ 6) (by have := hp j;omega : p j ≤ 6)
  have low : lo < 2^80 := by
    calc
      _  ≤  1180591620717411303424*36 + 1152921504606846976*36 + 1125899906842624*36 + 1099511627776*36 + 1073741824*36 + 1048576*36 + 1024*36 + 36 + 1180591620717411303424*36 + 1152921504606846976*36 + 1125899906842624*36 + 1099511627776*36 + 1073741824*36 + 1048576*36 + 1024*36 + 1180591620717411303424*36 + 1152921504606846976*36 + 1125899906842624*36 + 1099511627776*36 + 1073741824*36 + 1048576*36 + 1180591620717411303424*36 + 1152921504606846976*36 + 1125899906842624*36 + 1099511627776*36 + 1073741824*36 + 1180591620717411303424*36 + 1152921504606846976*36 + 1125899906842624*36 + 1099511627776*36 + 1180591620717411303424*36 + 1152921504606846976*36 + 1125899906842624*36 + 1180591620717411303424*36 + 1152921504606846976*36 + 1180591620717411303424*36 := by
        dsimp only [lo]
        gcongr <;> apply b
      _ < _ := by decide
  have middle : natDot c p < 512 := by
    calc
      _  ≤  36 + 36 + 36 + 36 + 36 + 36 + 36 + 36 + 36 := by unfold natDot; gcongr <;> apply b
      _ < _ := by decide
  rw [parts,Nat.shiftRight_eq_div_pow,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt low,Nat.zero_add]
  omega
end FiniteModuli.IsolatedField420.MaskTree
end

section
namespace FiniteModuli.IsolatedField420.MaskTree.Packed

inductive Expr where
  | input | ones
  | plus (x y : Expr)
  | sub (x y : Expr)
  | times (k : Nat) (x : Expr)
  | band (x y : Expr)
  | bxor (x y : Expr)
  | drop (k : Nat) (x mask : Expr)

def Expr.run (a o : Nat) : Expr → Nat
  | .input => a
  | .ones => o
  | .plus x y => x.run a o + y.run a o
  | .sub x y => x.run a o - y.run a o
  | .times k x => k*x.run a o
  | .band x y => x.run a o &&& y.run a o
  | .bxor x y => x.run a o ^^^ y.run a o
  | .drop k x y => ((x.run a o) >>> k) &&& y.run a o

def Expr.valid (a o : Nat) : Expr → Bool
  | .input | .ones => true
  | .plus x y => x.valid a o && y.valid a o && decide (x.run a o+y.run a o < 2^256)
  | .sub x y => x.valid a o && y.valid a o && decide (y.run a o  ≤  x.run a o)
  | .times k x => x.valid a o && decide (k*x.run a o < 2^256)
  | .band x y | .bxor x y => x.valid a o && y.valid a o
  | .drop k x y => x.valid a o && y.valid a o && decide (k  ≤  256 ∧ y.run a o < 2^(256-k))

theorem Expr.view (e : Expr) {a o : Nat} {f g : Nat → Nat} (ha : View a f) (ho : View o g)
    (ok : ∀i,e.valid (f i) (g i)=true) : View (e.run a o) (fun i => e.run (f i) (g i)) := by
  induction e with
  | input => exact ha
  | ones => exact ho
  | plus x y hx hy =>
    simp only [Expr.valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact addV (hx fun i => (ok i).1.1) (hy fun i => (ok i).1.2) fun i => (ok i).2
  | sub x y hx hy =>
    simp only [Expr.valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact subV (hx fun i => (ok i).1.1) (hy fun i => (ok i).1.2) fun i => (ok i).2
  | times k x hx =>
    simp only [Expr.valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    simpa only [Expr.run,Nat.mul_comm k] using scaleV (hx fun i => (ok i).1) k
      (fun i => (Nat.mul_comm ..) ▸ (ok i).2)
  | band x y hx hy =>
    simp only [Expr.valid,Bool.and_eq_true] at ok
    exact andV (hx fun i => (ok i).1) (hy fun i => (ok i).2)
  | bxor x y hx hy =>
    simp only [Expr.valid,Bool.and_eq_true] at ok
    exact xorV (hx fun i => (ok i).1) (hy fun i => (ok i).2)
  | drop k x y hx hy =>
    simp only [Expr.valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    intro i
    have xx := (hx fun i => (ok i).1.1) i
    have yy := (hy fun i => (ok i).1.2) i
    exact (masked_drop (z:=x.run a o) (m:=y.run a o) (ok i).2.1 i (yy ▸ (ok i).2.2)).trans
      (by rw [xx,yy]; rfl)

def filterExpr : Expr :=
  let o := Expr.ones
  let w := Expr.input
  let d := (w.band (o.times 7)).plus ((w.drop 3 (o.times 7))) |>.plus (w.drop 6 (o.times 7))
  let s := (d.band (o.times 7)).plus (d.drop 3 (o.times 7))
  let r := s.sub ((((s.plus (o.times 25)).band (o.times 32)).drop 5 o).times 7)
  o.bxor (((r.plus (o.times 7)).band (o.times 8)).drop 3 o)

private def filterCheck (q : Nat) (use : Bool) : Bool :=
  filterExpr.valid q use.toNat && (filterExpr.run q use.toNat ==
    (if use=true ∧ q%7=0 then 1 else 0))

private def batch (n : Nat) := (List.range 16).all fun i =>
  filterCheck (n*16+i) false && filterCheck (n*16+i) true
private def c0 : PLift (batch 0=true) := ⟨by decide +kernel⟩
private def c1 : PLift (batch 1=true) := ⟨by decide +kernel⟩
private def c2 : PLift (batch 2=true) := ⟨by decide +kernel⟩
private def c3 : PLift (batch 3=true) := ⟨by decide +kernel⟩
private def c4 : PLift (batch 4=true) := ⟨by decide +kernel⟩
private def c5 : PLift (batch 5=true) := ⟨by decide +kernel⟩
private def c6 : PLift (batch 6=true) := ⟨by decide +kernel⟩
private def c7 : PLift (batch 7=true) := ⟨by decide +kernel⟩
private def c8 : PLift (batch 8=true) := ⟨by decide +kernel⟩
private def c9 : PLift (batch 9=true) := ⟨by decide +kernel⟩
private def c10 : PLift (batch 10=true) := ⟨by decide +kernel⟩
private def c11 : PLift (batch 11=true) := ⟨by decide +kernel⟩
private def c12 : PLift (batch 12=true) := ⟨by decide +kernel⟩
private def c13 : PLift (batch 13=true) := ⟨by decide +kernel⟩
private def c14 : PLift (batch 14=true) := ⟨by decide +kernel⟩
private def c15 : PLift (batch 15=true) := ⟨by decide +kernel⟩
private def c16 : PLift (batch 16=true) := ⟨by decide +kernel⟩
private def c17 : PLift (batch 17=true) := ⟨by decide +kernel⟩
private def c18 : PLift (batch 18=true) := ⟨by decide +kernel⟩
private def c19 : PLift (batch 19=true) := ⟨by decide +kernel⟩
private def c20 : PLift (batch 20=true) := ⟨by decide +kernel⟩
private def c21 : PLift (batch 21=true) := ⟨by decide +kernel⟩
private def c22 : PLift (batch 22=true) := ⟨by decide +kernel⟩
private def c23 : PLift (batch 23=true) := ⟨by decide +kernel⟩
private def c24 : PLift (batch 24=true) := ⟨by decide +kernel⟩
private def c25 : PLift (batch 25=true) := ⟨by decide +kernel⟩
private def c26 : PLift (batch 26=true) := ⟨by decide +kernel⟩
private def c27 : PLift (batch 27=true) := ⟨by decide +kernel⟩
private def c28 : PLift (batch 28=true) := ⟨by decide +kernel⟩
private def c29 : PLift (batch 29=true) := ⟨by decide +kernel⟩
private def c30 : PLift (batch 30=true) := ⟨by decide +kernel⟩
private def c31 : PLift (batch 31=true) := ⟨by decide +kernel⟩
private theorem batches : ∀n,n < 32 → batch n=true
  | 0,_ => c0.down
  | 1,_ => c1.down
  | 2,_ => c2.down
  | 3,_ => c3.down
  | 4,_ => c4.down
  | 5,_ => c5.down
  | 6,_ => c6.down
  | 7,_ => c7.down
  | 8,_ => c8.down
  | 9,_ => c9.down
  | 10,_ => c10.down
  | 11,_ => c11.down
  | 12,_ => c12.down
  | 13,_ => c13.down
  | 14,_ => c14.down
  | 15,_ => c15.down
  | 16,_ => c16.down
  | 17,_ => c17.down
  | 18,_ => c18.down
  | 19,_ => c19.down
  | 20,_ => c20.down
  | 21,_ => c21.down
  | 22,_ => c22.down
  | 23,_ => c23.down
  | 24,_ => c24.down
  | 25,_ => c25.down
  | 26,_ => c26.down
  | 27,_ => c27.down
  | 28,_ => c28.down
  | 29,_ => c29.down
  | 30,_ => c30.down
  | 31,_ => c31.down
  | n+32,h => by omega

theorem filter_checked (q : Fin 512) (use : Bool) :
    filterExpr.valid q.val use.toNat=true ∧
    filterExpr.run q.val use.toNat=(if use=true ∧ q.val%7=0 then 1 else 0) := by
  have h := List.all_eq_true.mp (show (List.range 16).all (fun i =>
    filterCheck (q.val/16*16+i) false && filterCheck (q.val/16*16+i) true) = true
    from batches (q.val/16) (by omega)) (q.val%16) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have e : q.val/16*16+q.val%16=q.val := by omega
  rw [e,Bool.and_eq_true] at h
  have z : filterCheck q.val use=true := by cases use; exact h.1; exact h.2
  simpa [filterCheck] using z

end FiniteModuli.IsolatedField420.MaskTree.Packed
end

section
open Finset
namespace FiniteModuli.IsolatedField420.MaskTree
open Packed

theorem zeroDots_at {bank ones count : Nat} {c : Nat → Fin 9 → Nat} {p : Fin 9 → Nat}
    (hc : ∀ r j,c r j < 7) (hp : ∀ j,p j < 7)
    (hbank : ∀ r, digit 256 bank r = encCoeffs (c r))
    (hones : ∀ r, digit 256 ones r = if r < count then 1 else 0) (r : Nat) :
    (zeroDots bank ones (encPoint p)).testBit (256*r) =
      decide (r < count ∧ (∑ j, (c r j : ZMod 7)*(p j : ZMod 7))=0) := by
  let o (i : Nat) := (decide (i < count)).toNat
  have ho : View ones o := by intro i; rw [hones]; by_cases h : i < count <;> simp [o,h]
  have h511 : View (511*ones) (fun i => o i * 511) := by
    rw [Nat.mul_comm 511]
    exact scaleV ho 511 fun i => by
      by_cases h : i < count <;> simp [o,h]
  have prod : View (bank * encPoint p) (fun i => encCoeffs (c i)*encPoint p) :=
    scaleV hbank (encPoint p) fun i => by
      exact (Nat.mul_lt_mul_of_lt_of_le (encCoeffs_lt (hc i)) (Nat.le_of_lt (encPoint_lt hp)) (by positivity)).trans_le (by decide)
  let wi (i : Nat) := if i < count then natDot (c i) p else 0
  have hw : View (((bank*encPoint p) >>> 80) &&& (511*ones)) wi := by
    intro i
    have bound : digit 256 (511*ones) i < 2^(256-80) := by
      rw [h511];by_cases h : i < count <;> simp [o,h]
    rw [masked_drop (by decide : 80 ≤ 256) _ bound,prod,h511]
    by_cases h : i < count
    · simp only [wi,h,if_true,o,decide_true,Bool.toNat_true,Nat.one_mul]
      change ((encCoeffs (c i)*encPoint p) >>> 80) &&& (2^9-1) = _
      rw [Nat.and_two_pow_sub_one_eq_mod]
      exact convolution9 (hc i) hp
    · simp [wi,o,h]
  have wiLt (i : Nat) : wi i < 512 := by
    by_cases h : i < count
    · simp only [wi,h,if_true,←convolution9 (hc i) hp]; exact Nat.mod_lt _ (by decide)
    · simp [wi,h]
  have sc i := filter_checked (⟨wi i,wiLt i⟩ : Fin 512) (decide (i < count))
  have result := Expr.view filterExpr hw ho (fun i => (sc i).1)
  have z := result r
  change digit 256 (zeroDots bank ones (encPoint p)) r = _ at z
  have zz := z.trans (sc r).2
  have zb := congrArg (fun n : Nat => n.testBit 0) zz
  simp only [digit_bit,show decide (0 < 256)=true by decide,Bool.true_and,Nat.add_zero] at zb
  have csum : (∑ j, (c r j : ZMod 7)*(p j : ZMod 7))=((natDot (c r) p : Nat) : ZMod 7) := by
    simp only [natDot_eq,Nat.cast_sum,Nat.cast_mul]
  simp only [csum,ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero]
  by_cases h : r < count <;> by_cases k : natDot (c r) p%7=0 <;> simpa [h,k,wi] using zb

end FiniteModuli.IsolatedField420.MaskTree
end

section
namespace FiniteModuli.IsolatedField420.MaskTree
open Packed

theorem intersectPoly_keeps (ys ones hit allow x : Nat) {count : Nat}
    (ho : ∀ r,Packed.digit 256 ones r=if r < count then 1 else 0)
    (hx : x < 256) (alive : allow.testBit x=true)
    (good : ∀ r,hit.testBit (256*r)=true → ys.testBit (256*r+x)=true) :
    (intersectPoly ys ones hit allow).testBit x=true := by
  let f i := digit 256 (ones &&& hit) i
  have small i : f i  ≤  1 := by
    unfold f
    rw [digit_and,ho]
    exact Nat.and_le_left.trans (by split <;> omega)
  have hs : View ((ones &&& hit) * fullness) (fun i => f i * fullness) :=
    scaleV (a:=ones &&& hit) (f:=f) (fun _ => rfl) fullness (fun i =>
      calc
        _  ≤  1*fullness := Nat.mul_le_mul_right _ (small i)
        _ < _ := by decide)
  let selected := (ones &&& hit)*fullness
  have edge r (h : selected.testBit (256*r+x)=true) : hit.testBit (256*r)=true := by
    have q : (digit 256 selected r).testBit x=true := by
      rw [digit_bit,decide_eq_true hx,Bool.true_and]
      exact h
    have nz : f r≠0 := by
      intro eq
      change (digit 256 ((ones &&& hit)*fullness) r).testBit x = true at q
      rw [hs] at q
      change (f r*fullness).testBit x=true at q
      simp [eq] at q
    have one : f r=1 := by have := small r;omega
    have bit := congrArg (fun t : Nat => t.testBit 0) one
    simp only [f,digit_bit,show decide (0 < 256)=true by decide,Bool.true_and,Nat.add_zero,
      Nat.testBit_and,show Nat.testBit 1 0=true by decide,Bool.and_eq_true] at bit
    exact bit.2
  let clear (n : Nat) := ∀r,n.testBit (256*r+x)=false
  have hzer : clear (selected ^^^ (ys &&& selected)) := by
    intro r
    rw [Nat.testBit_xor,Nat.testBit_and]
    by_cases m : selected.testBit (256*r+x)=true
    · simp [m,good r (edge r m)]
    · simp [m]
  have extend (n k : Nat) (h : clear n) : clear (n ||| (n >>> (256*k))) := by
    intro r
    rw [Nat.testBit_or,Nat.testBit_shiftRight,h r,show 256*k+(256*r+x)=256*(k+r)+x by omega,h (k+r)]
    rfl
  have all : clear (squash (selected ^^^ (ys &&& selected))) := by
    exact extend _ 256 (extend _ 128 (extend _ 64 (extend _ 32 (extend _ 16 (extend _ 8
      (extend _ 4 (extend _ 2 (extend _ 1 hzer))))))))
  have trueMask := all 0
  simp only [Nat.mul_zero,Nat.zero_add] at trueMask
  change (allow &&& (fullness ^^^ (squash (selected ^^^ (ys &&& selected))%2^256))).testBit x=true
  rw [Nat.testBit_and,alive,Bool.true_and,Nat.testBit_xor,Nat.testBit_mod_two_pow,decide_eq_true hx,
      Bool.true_and,trueMask]
  rw [Bool.xor_false]
  change (2^256-1).testBit x = true
  exact (Nat.testBit_two_pow_sub_one 256 x).trans (decide_eq_true hx)

end FiniteModuli.IsolatedField420.MaskTree
end

section
namespace FiniteModuli.IsolatedField420.MaskTree.AffineAxes

abbrev V := Fin 9 → ZMod 7

def pack : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => f n + 1024 * pack n f

private theorem pack_congr {n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) :
    pack n f = pack n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pack,pack,h n (by omega),ih (fun i hi => h i (by omega))]

private theorem pack_add (n : ℕ) (f g : ℕ → ℕ) :
    pack n f + pack n g = pack n (fun i => f i + g i) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pack]; omega

private theorem pack_scale (n a : ℕ) (f : ℕ → ℕ) :
    a * pack n f = pack n (fun i => a * f i) := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    simp only [pack]; rw [← ih]; ring

private theorem pack_const_mul (n a : ℕ) :
    a * pack n (fun _ => 1) = pack n (fun _ => a) := by simpa using pack_scale n a (fun _ => 1)

private theorem pack_sub (n : ℕ) (f g : ℕ → ℕ) (hle : ∀ i < n, g i  ≤  f i) :
    pack n f - pack n g = pack n (fun i => f i - g i) := by
  have h := (pack_add n (fun i => f i - g i) g).trans
    (pack_congr (fun i hi => Nat.sub_add_cancel (hle i hi)))
  omega

private theorem pack_and (n : ℕ) (f g : ℕ → ℕ) (hf : ∀ i < n, f i < 1024)
    (hg : ∀ i < n, g i < 1024) :
    pack n f &&& pack n g = pack n (fun i => f i &&& g i) := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    have F := hf n (by omega)
    have G := hg n (by omega)
    have hmod : (pack (n+1) f &&& pack (n+1) g)%1024 =
        pack (n+1) f%1024 &&& (pack (n+1) g%1024) :=
      Nat.bitwise_mod_two_pow (f:=Bool.and) (n:=10)
    have hdiv : (pack (n+1) f &&& pack (n+1) g)/1024 =
        pack (n+1) f/1024 &&& (pack (n+1) g/1024) :=
      Nat.bitwise_div_two_pow (f:=Bool.and) (n:=10)
    have H := ih (fun i hi => hf i (by omega)) (fun i hi => hg i (by omega))
    have aux (t : ℕ → ℕ) (ht : t n < 1024) :
        pack (n+1) t%1024=t n ∧ pack (n+1) t/1024=pack n t := by
      simp only [pack]; omega
    rw [(aux f F).1,(aux g G).1] at hmod
    rw [(aux f F).2,(aux g G).2,H] at hdiv
    change _ = (f n &&& g n)+1024*_
    omega

private theorem small_eq : small = pack 9 (fun _ => 1) := by decide

private theorem wrap_word (f : ℕ → ℕ) (hf : ∀ i < 9, f i < 14) :
    wsmall (pack 9 f) = pack 9 (fun i => f i % 7) := by
  unfold wsmall
  rw [small_eq,pack_const_mul,pack_const_mul,pack_add,pack_and]
  · have bits : ∀ t : Fin 14, (t.val+25 &&& 32) = 32*(t.val/7) := by decide
    have hh : pack 9 (fun i => (f i+25) &&& 32) =
        pack 9 (fun i => 32*(f i/7)) := pack_congr (fun i hi => bits ⟨f i,hf i hi⟩)
    rw [hh,← pack_scale,Nat.shiftRight_eq_div_pow]
    change pack 9 f - (32 * pack 9 (fun i => f i/7) / 32) * 7 = _
    rw [Nat.mul_div_cancel_left _ (by decide),Nat.mul_comm,pack_scale,pack_sub]
    · apply pack_congr; intro i hi; omega
    · intro i hi; omega
  · intro i hi; have := hf i hi; omega
  · intro i hi; decide

def word (x : V) : ℕ := pack 9 (fun i => (x (Fin.ofNat 9 i)).val)

theorem word_zero : word 0 = 0 := by decide

theorem word_add (x y : V) : wsmall (word x+word y) = word (x+y) := by
  unfold word
  rw [pack_add,wrap_word]
  · rfl
  · intro i _
    have := (x (Fin.ofNat 9 i)).val_lt
    have := (y (Fin.ofNat 9 i)).val_lt
    omega

theorem word_sub (x y : V) : wsmall (word x+7*small-word y) = word (x-y) := by
  unfold word
  rw [small_eq,pack_const_mul,pack_add,pack_sub,wrap_word]
  · have ht : ∀ u v : ZMod 7, (u.val+7-v.val)%7=(u-v).val := by decide
    exact pack_congr (fun i _ => ht _ _)
  · intro i _
    have := (x (Fin.ofNat 9 i)).val_lt
    omega
  · intro i _
    have := (y (Fin.ofNat 9 i)).val_lt
    omega

end FiniteModuli.IsolatedField420.MaskTree.AffineAxes
end

section
namespace FiniteModuli.IsolatedField420.MaskTree.AffineAxes

def scaled (a : ZMod 7) (p : V) : V := fun i => a*p i

def coeff (c : ℕ) : ZMod 7 := if c < 7 then (c:ZMod 7) else 0

@[simp] theorem scaled_zero (p : V) : scaled 0 p=0 := by funext i; exact zero_mul _
@[simp] theorem scaled_one (p : V) : scaled 1 p=p := by funext i; exact one_mul _

theorem word_scaled (c : ℕ) (p : V) : ((ms (word p))[c]?).getD 0 = word (scaled (coeff c) p) := by
  have k (a b : ZMod 7) : wsmall (word (scaled a p)+word (scaled b p)) =
      word (scaled (a+b) p) := by
    rw [word_add]; congr 1; funext i; exact (add_mul _ _ _).symm
  have eq : ms (word p) = #[word (scaled 0 p), word (scaled 1 p),word (scaled 2 p),
      word (scaled 3 p),word (scaled 4 p),word (scaled 5 p),word (scaled 6 p)] := by
    unfold ms
    conv_lhs => rw [← scaled_one p]
    simp only [k]
    norm_num [word_zero]
  rw [eq]
  by_cases hc : c < 7
  · rcases (show c=0 ∨ c=1 ∨ c=2 ∨ c=3 ∨ c=4 ∨ c=5 ∨ c=6 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals rfl
  · rw [Array.getElem?_eq_none (by change 7  ≤  c; omega)]
    simp [coeff,hc,word_zero]

abbrev Dirs := Fin 8 → V

def listWords (B : Dirs) := List.ofFn (fun i => word (B i))

def pivotI (axis : ℕ) : Fin 8 := ⟨pivot axis / 6, by
  unfold pivot; split_ifs <;> decide⟩

def ac (axis i : ℕ) := coeff ((axis >>> (6*i)) % 64)

def after (axis : ℕ) (B : Dirs) : Dirs :=
  fun i => B i - scaled (ac axis i.val) (B (pivotI axis))

def nextWords (axis : ℕ) (bs : List ℕ) : List ℕ :=
  let pivotVec := bs[pivot axis/6]?.getD 0
  let mult := ms pivotVec
  bs.zipIdx.map fun (v,i) =>
    let a := (axis >>> (6*i))%64
    if a==0 then v else wsmall (v+7*small-(mult[a]?.getD 0))

def moved (axis t : ℕ) (B : Dirs) (o : V) := o+scaled (coeff t) (B (pivotI axis))

def offWord (axis t : ℕ) (bs : List ℕ) (orig : ℕ) :=
  wsmall (orig+(ms (bs[pivot axis/6]?.getD 0))[t]?.getD 0)

private theorem pivotWord (axis : ℕ) (B : Dirs) :
    (listWords B)[pivot axis/6]?.getD 0 = word (B (pivotI axis)) := by
  have h : pivot axis / 6 < (listWords B).length := by
    rw [listWords,List.length_ofFn]
    exact (pivotI axis).isLt
  rw [List.getElem?_eq_getElem h]
  simp only [Option.getD_some,listWords,List.getElem_ofFn,pivotI]

theorem nextWords_eq (axis : ℕ) (B : Dirs) : nextWords axis (listWords B) = listWords (after axis B) := by
  unfold nextWords
  rw [pivotWord]
  apply List.ext_getElem
  · simp [listWords]
  · intro i h h'
    have hi : i < 8 := by simpa [listWords] using h'
    simp only [listWords,List.getElem_map,List.getElem_zipIdx, List.getElem_ofFn,Nat.zero_add]
    split
    · rename_i hc
      have hz := beq_iff_eq.mp hc
      simp [after,ac,hz,coeff]
    · simp only [word_scaled, word_sub, after, ac]

theorem offWord_eq (axis t : ℕ) (B : Dirs) (o : V) :
    offWord axis t (listWords B) (word o) = word (moved axis t B o) := by
  simp only [offWord,pivotWord,word_scaled,word_add,moved]

def atPoint (B : Dirs) (o : V) (u : Fin 8 → ZMod 7) : V :=
  fun j => o j + ∑ i, u i * B i j

theorem covered (axis : ℕ) (B : Dirs) (o : V) (u : Fin 8 → ZMod 7) :
    ∃ t : Fin 7, atPoint B o u =
      atPoint (after axis B) (moved axis t.val B o) u := by
  let a : ZMod 7 := ∑ i, u i * ac axis i.val
  refine ⟨⟨a.val,a.val_lt⟩,?_⟩
  funext j
  change o j + ∑ i, u i * B i j =
    (o j + coeff a.val * B (pivotI axis) j) +
      ∑ i, u i * (B i j - ac axis i.val * B (pivotI axis) j)
  rw [show coeff a.val=a by simp [coeff,a.val_lt]]
  simp only [mul_sub, Finset.sum_sub_distrib, ← mul_assoc]
  rw [← Finset.sum_mul]
  change _ = (o j + a * B (pivotI axis) j) + (_ - a * B (pivotI axis) j)
  ring

end FiniteModuli.IsolatedField420.MaskTree.AffineAxes
end

section
namespace FiniteModuli.IsolatedField420.MaskTree.AffineAxes

def linearForm (c v : V) : ZMod 7 := ∑ j, c j*v j

theorem form_atPoint (c : V) (B : Dirs) (o : V) (u : Fin 8 → ZMod 7) :
    linearForm c (atPoint B o u) = linearForm c o + ∑ i, u i * linearForm c (B i) := by
  simp only [linearForm,atPoint,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  apply congrArg (fun s : ZMod 7 => (∑ j, c j*o j) + s)
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem pack_zero {n : ℕ} {f : ℕ → ℕ} (h : pack n f=0) (i : ℕ) (hi : i < n) :
    f i=0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [pack] at h
    by_cases hh : i=n
    · subst i; omega
    · exact ih (by omega) (by omega)

theorem vec_zero {q : V} (h : word q=0) : q=0 := by
  funext j
  have a := pack_zero h j.val j.isLt
  have b : Fin.ofNat 9 j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  rw [b] at a
  exact (ZMod.val_eq_zero _).mp a

def acc (Z : ℕ → ℕ) (w b : ℕ) := if b==0 then w else w &&& Z b

private theorem acc_bit {Z : ℕ → ℕ} {s : ℕ} {l : List ℕ} {k : ℕ}
    (h : (l.foldl (acc Z) s).testBit k = true) :
    s.testBit k=true ∧ ∀ b ∈ l, b≠0 → (Z b).testBit k=true := by
  induction l generalizing s with
  | nil => simpa using h
  | cons b l ih =>
    obtain ⟨hs,ht⟩ := ih (s:=acc Z s b) h
    by_cases bz : b=0
    · subst b
      exact ⟨by simpa [acc] using hs,fun y hy hn => ht y (by simpa [hn] using hy) hn⟩
    · have p : s.testBit k=true ∧ (Z b).testBit k=true := by simpa [acc,bz] using hs
      exact ⟨p.1,fun y hy hn => (List.mem_cons.mp hy).elim (fun he => he ▸ p.2) (fun hh => ht y hh hn)⟩

def relevant (bank ones init : ℕ) (B : Dirs) :=
  (listWords B).foldl (acc (zeroDots bank ones)) init

structure Interpretation (bank ones ys count : ℕ) (c : ℕ → V) : Prop where
  zeroDot : ∀ r q, (zeroDots bank ones (word q)).testBit (256*r)=true ↔
    r < count ∧ linearForm (c r) q=0
  retains : ∀ (x : Fin 256) (w prior : ℕ), prior.testBit x.val=true →
    (∀ r, w.testBit (256*r)=true → ys.testBit (256*r+x.val)=true) →
    (intersectPoly ys ones w prior).testBit x.val=true

private theorem relevant_dirs {bank ones ys count : ℕ} {c : ℕ → V}
    (sem : Interpretation bank ones ys count c) {r init : ℕ} {B : Dirs}
    (h : (relevant bank ones init B).testBit (256*r)=true) :
    init.testBit (256*r)=true ∧ ∀ i, linearForm (c r) (B i)=0 := by
  obtain ⟨base,ds⟩ := acc_bit h
  refine ⟨base,fun i => ?_⟩
  by_cases z : word (B i)=0
  · rw [vec_zero z]; simp [linearForm]
  · have mem : word (B i) ∈ listWords B := List.mem_ofFn.mpr ⟨i,rfl⟩
    exact ((sem.zeroDot r _).mp (ds _ mem z)).2

private theorem vanishes {c o : V} {B : Dirs} {u : Fin 8 → ZMod 7}
    (h0 : linearForm c o=0) (hB : ∀ i, linearForm c (B i)=0) :
    linearForm c (atPoint B o u)=0 := by simp [form_atPoint,h0,hB]

private theorem contradiction_stop {bank ones ys count prior : ℕ} {c : ℕ → V}
    (sem : Interpretation bank ones ys count c) (B : Dirs) (o : V) (u : Fin 8 → ZMod 7)
    (x : Fin 256) (hp : prior.testBit x.val = true)
    (keep : ∀ r < count, linearForm (c r) (atPoint B o u)=0 →
      ys.testBit (256*r+x.val)=true)
    (h : intersectPoly ys ones (relevant bank ones (zeroDots bank ones (word o)) B) prior=0) : False := by
  have bit := sem.retains x _ _ hp (fun r hr => by
    obtain ⟨oHit,bHit⟩ := relevant_dirs sem hr
    obtain ⟨small,oz⟩ := (sem.zeroDot r o).mp oHit
    exact keep r small (vanishes oz bHit))
  simp [h] at bit

private theorem contradiction_fast_stop {bank ones ys count prior : ℕ} {c : ℕ → V}
    (sem : Interpretation bank ones ys count c) (B : Dirs) (o : V) (u : Fin 8 → ZMod 7)
    (x : Fin 256) (hp : prior.testBit x.val=true)
    (keep : ∀ r < count, linearForm (c r) (atPoint B o u)=0 →
      ys.testBit (256*r+x.val)=true)
    (h : intersectPoly ys ones (relevant bank ones ones B &&& zeroDots bank ones (word o)) prior=0) : False := by
  have bit := sem.retains x (relevant bank ones ones B &&& zeroDots bank ones (word o)) prior hp (fun r hr => by
    rw [Nat.testBit_and,Bool.and_eq_true] at hr
    obtain ⟨bh,oh⟩ := hr
    obtain ⟨small,oz⟩ := (sem.zeroDot r o).mp oh
    exact keep r small (vanishes oz (relevant_dirs sem bh).2))
  simp [h] at bit

theorem no_assignment {bank ones ys count prior : ℕ} {c : ℕ → V}
    (sem : Interpretation bank ones ys count c) (x : Fin 256) (hp : prior.testBit x.val=true)
    (fuel : ℕ) (trace : Trace) (B : Dirs) (o : V) (u : Fin 8 → ZMod 7)
    (keep : ∀ r < count, linearForm (c r) (atPoint B o u)=0 → ys.testBit (256*r+x.val)=true)
    (check : polyGo bank ones ys count prior fuel trace (listWords B) (word o)=true) : False := by
  induction fuel generalizing trace B o with
  | zero => simp [polyGo] at check
  | succ n ih =>
    cases trace with
    | stop =>
      apply contradiction_stop sem B o u x hp keep
      exact beq_iff_eq.mp check
    | split axis kids =>
      change (kids.length==7 && kids.zipIdx.all (fun z => match z.1 with
        | .stop => (intersectPoly ys ones
            (((nextWords axis (listWords B)).foldl (acc (zeroDots bank ones)) ones) &&&
              zeroDots bank ones (offWord axis z.2 (listWords B) (word o))) prior)==0
        | .split _ _ => polyGo bank ones ys count prior n z.1
            (nextWords axis (listWords B)) (offWord axis z.2 (listWords B) (word o))))=true at check
      rw [Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at check
      obtain ⟨t,eq⟩ := covered axis B o u
      have ht : t.val < kids.length := by rw [check.1]; exact t.isLt
      have hx := check.2 (kids[t.val],t.val)
        (List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem ht))
      have reach : ∀ r < count, linearForm (c r) (atPoint (after axis B) (moved axis t.val B o) u)=0 →
          ys.testBit (256*r+x.val)=true := by simpa only [←eq] using keep
      rw [nextWords_eq,offWord_eq] at hx
      cases hk : kids[t.val] with
      | stop =>
        rw [hk] at hx
        apply contradiction_fast_stop sem _ _ u x hp reach
        exact beq_iff_eq.mp hx
      | split a cs =>
        rw [hk] at hx
        exact ih (.split a cs) _ _ reach hx

def rootDirs (i : Fin 8) (j : Fin 9) : ZMod 7 := if i.val=j.val then 1 else 0
def rootOrigin (i : Fin 9) : ZMod 7 := if i.val=8 then 1 else 0

private theorem root_basis : listWords rootDirs = unitBasis := by decide +kernel
private theorem root_origin : word rootOrigin = 1 := by decide +kernel

private theorem root_point (q : V) (hq : q 8=1) :
    atPoint rootDirs rootOrigin (fun i => q i.castSucc) = q := by
  funext j
  by_cases small : j.val < 8
  · let k : Fin 8 := ⟨j.val,small⟩
    have eq (i : Fin 8) : i.val=j.val ↔ i=k := ⟨fun h => Fin.ext (show i.val=k.val from h),fun h => by subst i; rfl⟩
    have t : k.castSucc = j := Fin.ext rfl
    simp only [atPoint,rootDirs,rootOrigin,show j.val≠8 by omega,↓reduceIte,zero_add,
      eq,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,t]
  · have j8 : j=8 := Fin.ext (by change j.val=8; omega)
    subst j
    have neq (i : Fin 8) : i.val≠8 := by omega
    simpa [atPoint,rootDirs,rootOrigin,neq] using hq.symm

theorem checked_excludes {bank ones ys count prior : ℕ} {c : ℕ → V}
    (sem : Interpretation bank ones ys count c) (x : Fin 256) (hp : prior.testBit x.val=true)
    (fuel : ℕ) (trace : Trace) (check : polyGo bank ones ys count prior fuel trace unitBasis 1=true)
    (q : V) (hq : q 8=1)
    (keep : ∀ r < count, linearForm (c r) q=0 → ys.testBit (256*r+x.val)=true) : False := by
  apply no_assignment sem x hp fuel trace rootDirs rootOrigin (fun i => q i.castSucc)
  · simpa only [root_point q hq] using keep
  · simpa only [root_basis,root_origin] using check


end FiniteModuli.IsolatedField420.MaskTree.AffineAxes
end

section
namespace FiniteModuli.IsolatedField420.MaskTree.AffineAxes

theorem word_encoding (q : V) : word q = encPoint (fun i => (q i).val) := by
  unfold word encPoint
  let f (i : Fin 9) := (q i).val
  change f 8 + 1024*(f 7 + 1024*(f 6 + 1024*(f 5 + 1024*(f 4 +
      1024*(f 3 + 1024*(f 2 + 1024*(f 1 + 1024*(f 0 + 1024*0)))))))) = _
  dsimp only [f]
  ring

end FiniteModuli.IsolatedField420.MaskTree.AffineAxes
end

section
open FiniteModuli.CubeCRT
namespace FiniteModuli.IsolatedField420
theorem field_separation {x y : ZMod 420} (same : x.val % 30 = y.val % 30)
    (ne : x ≠ y) (separate : y ≠ x+210) :
    right (M:=60) (Q:=7) (by decide) x ≠ right (M:=60) (Q:=7) (by decide) y := by
  intro eq
  have e7 := congrArg ZMod.val eq
  simp only [right_val] at e7
  have e210 : x.val % 210 = y.val % 210 := Nat.mod_lcm (n:=30) (m:=7) same e7
  have hx := x.val_lt
  have hy := y.val_lt
  by_cases e : x.val = y.val
  · exact ne (ZMod.val_injective _ e)
  · apply separate
    apply ZMod.val_injective
    rw [ZMod.val_add,show (210:ZMod 420).val = 210 by decide]
    omega

end FiniteModuli.IsolatedField420
end

section
open Finset
namespace FiniteModuli.IsolatedField420
open BinaryLift Parity420 ConstantChecker420 ConstantReplay420 Truth420

/-- Nibbles in H label physical points by affine field coordinate. Slot 7 is
the zero twin, slot 8 the one twin. Every free slot refines a physical group. -/
def AxisLayout (G H : ℕ) (ta tb : Fin 9) : Prop :=
  LiftProfile420.groups H ta = 7 ∧ LiftProfile420.groups H tb = 8 ∧
    ∀ i j, LiftProfile420.groups H i = LiftProfile420.groups H j →
      LiftProfile420.groups G i = LiftProfile420.groups G j

instance (G H : ℕ) (ta tb : Fin 9) : Decidable (AxisLayout G H ta tb) := by
  unfold AxisLayout
  infer_instance

/-- A realized pair of separated twins gives the simultaneous unit and zero
coordinates used in every ternary collision equation. -/
theorem normalized_axes {B G : ℕ} (a : Realized B G) (H : ℕ) (ta tb : Fin 9)
    (layout : AxisLayout G H ta tb) (separated : proj7 (a.P ta) ≠ proj7 (a.P tb)) :
    ∃ (u : Fin 9 → ZMod 7) (z d : ZMod 7), u 7=0 ∧ u 8=1 ∧
      ∀ j, proj7 (a.P j)=z+d*u (LiftProfile420.groups H j) := by
  classical
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let g := LiftProfile420.groups H
  let pick (h : Fin 9) : Fin 9 := if e : ∃ j, g j=h then e.choose else ta
  have fibre (i : Fin 9) : g (pick (g i))=g i := by
    dsimp [pick]
    rw [dif_pos ⟨i,rfl⟩]
    exact Classical.choose_spec (show ∃ j, g j=g i from ⟨i,rfl⟩)
  have field (i : Fin 9) : proj7 (a.P (pick (g i)))=proj7 (a.P i) := by
    rw [a.groups,a.groups,layout.2.2 _ _ (fibre i)]
  let z := proj7 (a.P ta)
  let d := proj7 (a.P tb)-z
  have hd : d≠0 := sub_ne_zero.mpr separated.symm
  let u := fun h => (proj7 (a.P (pick h))-z)/d
  have ua (i : Fin 9) : u (g i)=(proj7 (a.P i)-z)/d := by
    simp only [u,field i]
  refine ⟨u,z,d,?_,?_,fun j => ?_⟩
  · have h := ua ta
    rw [show g ta=7 from layout.1] at h
    rw [h]
    simp [z]
  · have h := ua tb
    rw [show g tb=8 from layout.2.1] at h
    rw [h]
    exact div_self hd
  · change _=z+d*u (g j)
    rw [ua,mul_div_cancel₀ _ hd]
    ring

/-- Coordinates 0 through 6 give free variables, slot 7 is zero and is
discarded from the representation, while slot 8 contributes a constant. -/
def axisCoeff (B H c : ℕ) (i : Fin 9) : ℕ :=
  if i=7 then 0 else ((RowEval420.eval B H c).groups[i.val]%7).toNat

theorem axisCoeff_lt (B H c : ℕ) (i : Fin 9) : axisCoeff B H c i < 7 := by
  unfold axisCoeff
  split <;> omega

private instance rowProper (c : ℕ) : Decidable (physicalRow c).proper := by
  unfold Pair.proper
  infer_instance

def axisRowOK (B H c : ℕ) : Bool :=
  decide (physicalRow c).proper && ((RowEval420.eval B H c).base%30 == 0)

def axisMask (B H c : ℕ) : ℕ :=
  let r := RowEval420.eval B H c
  bias (r.base/30) ^^^ r.truth

theorem axisMask_bit (B H c : ℕ) (x : Assignment) :
    (axisMask B H c).testBit x.val=(tag B c).testBit x.val := by
  have a := RowEval420.truth_eq B H c x
  have b := row_eval c x
  have e : (RowEval420.eval B H c).truth.testBit x.val = (truth (rowMask c)).testBit x.val :=
    (by decide : ∀ p q : Bool,bitField p=bitField q → p=q) _ _ (a.trans b.symm)
  simp only [axisMask,tag,Nat.testBit_xor,RowEval420.base_eq,e]

private theorem axisCoeff_cast {B H c : ℕ} (i : Fin 9) (hi : i≠7) :
    (axisCoeff B H c i : ZMod 7) = (groupSum H c i.val : ZMod 7) := by
  rw [axisCoeff,if_neg hi,←RowEval420.group_eq B H c i,←Int.cast_natCast,
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
  exact ZMod.intCast_mod _ 7

theorem zero_forces_tag {B G : ℕ} (a : Realized B G) (H c : ℕ)
    (ok : axisRowOK B H c = true) (u : Fin 9 → ZMod 7) (z d : ZMod 7)
    (uz : u 7=0) (coords : ∀ j, proj7 (a.P j)=z+d*u (LiftProfile420.groups H j))
    (hit : (∑ i : Fin 9,(axisCoeff B H c i : ZMod 7)*u i)=0) :
    (tag B c).testBit a.x.val = true := by
  simp only [axisRowOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,RowEval420.base_eq] at ok
  obtain ⟨proper,base⟩ := ok
  let g := LiftProfile420.groups H
  have dot : (∑ i : Fin 9,(groupSum H c i.val : ZMod 7)*u i)=0 := by
    rw [←hit]
    apply sum_congr rfl
    intro i _
    by_cases h : i=7
    · subst i; simp [uz]
    · rw [axisCoeff_cast _ h]
  have raw : (physicalRow c).gap (fun i => u (g i))=0 := by
    apply PairClique420.direction_zero (physicalRow c) g u (fun i => (groupSum H c i.val : ZMod 7))
      (fun _ => 0) _ (fun _ => rfl) 1
    · intro i
      simpa only [g,sub_zero,one_mul] using (groupSum_eq H c i).symm
    · simpa using dot
  have physical : (physicalRow c).gap (fun i => proj7 (a.P i))=0 := by
    rw [funext coords]
    change (physicalRow c).gap (fun i=> z+d*u (g i))=0
    simpa only [Pair.gap,add_sub_add_left_eq_sub,←mul_sub,←Finset.mul_sum,mul_zero] using
      congrArg (d*·) raw
  have required := Parity420.required a.cube a.P a.inj a.inside (LiftProfile420.coords B) a.y a.rep
    (physicalRow c) proper (baseSum B c/30) (by rw [←baseSum_eq];omega) physical
  have val := tag_eval B c a.y a.x a.eqb
  rw [Int.cast_add,gap_cast,required] at val
  cases h : (tag B c).testBit a.x.val
  · rw [h] at val; exact False.elim ((by decide : bitField false ≠ 1) val)
  · rfl

/-- All rows of a valid physical data packet use the same affine coordinates
and the same realized parity, including rows with different anchors. -/
theorem bank_phase {B G n : ℕ} (a : Realized B G) (H : ℕ) (ta tb : Fin 9)
    (layout : AxisLayout G H ta tb) (same : (a.P ta).val%30=(a.P tb).val%30)
    (antipodal : a.P tb≠a.P ta+210) (rows : Fin n → ℕ)
    (verified : ∀ r, axisRowOK B H (rows r) = true) :
    ∃ u : Fin 9 → ZMod 7, u 7=0 ∧ u 8=1 ∧ ∀ r,
      (∑ i : Fin 9,(axisCoeff B H (rows r) i : ZMod 7)*u i)=0 →
      (axisMask B H (rows r)).testBit a.x.val=true := by
  have twins : ta≠tb := by
    rintro rfl
    have he := layout.1.symm.trans layout.2.1
    exact (by decide : (7 : Fin 9)≠8) he
  have sep := field_separation same (fun eq => twins (a.inj eq)) antipodal
  obtain ⟨u,z,d,hzero,hone,hcoord⟩ := normalized_axes a H ta tb layout sep
  refine ⟨u,hzero,hone,fun r collision => ?_⟩
  rw [axisMask_bit]
  exact zero_forces_tag a H _ (verified r) u z d hzero hcoord collision

/-- Physical interpretation of every zero test in a packed parity table. -/
theorem bank_keep {B G count : ℕ} (a : Realized B G) (H : ℕ) (ta tb : Fin 9)
    (layout : AxisLayout G H ta tb) (same : (a.P ta).val%30=(a.P tb).val%30)
    (antipodal : a.P tb≠a.P ta+210) (rows : ℕ → ℕ)
    (C : ℕ → Fin 9 → ZMod 7) (ys : ℕ)
    (verified : ∀ r < count, axisRowOK B H (rows r) = true)
    (coeff : ∀ r < count, ∀ i, C r i = (axisCoeff B H (rows r) i : ZMod 7))
    (masks : ∀ r < count, ys.testBit (256*r+a.x.val)=(axisMask B H (rows r)).testBit a.x.val) :
    ∃ u : Fin 9 → ZMod 7, u 8=1 ∧ ∀ r < count,
      (∑ i : Fin 9, C r i * u i)=0 → ys.testBit (256*r+a.x.val)=true := by
  obtain ⟨u,_,unit,tagged⟩ := bank_phase (n:=count) a H ta tb layout same antipodal
    (fun r => rows r.val) (fun r => verified r.val r.isLt)
  refine ⟨u,unit,fun r hr collision => ?_⟩
  rw [masks r hr]
  apply tagged ⟨r,hr⟩
  simpa only [coeff r hr] using collision

end FiniteModuli.IsolatedField420
end

section
namespace FiniteModuli.IsolatedField420.MaskTree.AffineAxes

theorem interpretation_of_words (bank ones ys count : ℕ) (c : ℕ → Fin 9 → ℕ)
    (hc : ∀ r i,c r i < 7)
    (hb : ∀ r,Packed.digit 256 bank r=encCoeffs (c r))
    (ho : ∀ r,Packed.digit 256 ones r=if r < count then 1 else 0) :
    Interpretation bank ones ys count (fun r i => (c r i : ZMod 7)) := by
  constructor
  · intro r q
    rw [word_encoding q,zeroDots_at hc (fun i => (q i).val_lt) hb ho r,decide_eq_true_eq]
    simp only [ZMod.natCast_zmod_val,linearForm]
  · intro x w prior live good
    exact intersectPoly_keeps ys ones w prior x.val ho x.isLt live good

/-- A verified affine tree discards any physically realized parity assignment
whose bit is initially present. The two equal projected entries are normalized
to field values zero and one before following the tree. -/
theorem exclude_physical {B G H bank ones ys count prior : ℕ}
    (a : Truth420.Realized B G) (ta tb : Fin 9)
    (layout : AxisLayout G H ta tb)
    (same : (a.P ta).val%30=(a.P tb).val%30) (antipodal : a.P tb≠a.P ta+210)
    (rows : ℕ → ℕ) (c : ℕ → Fin 9 → ℕ)
    (valid : ∀ r < count, axisRowOK B H (rows r)=true)
    (aligned : ∀ r < count, ∀ i,(c r i : ZMod 7)=(axisCoeff B H (rows r) i : ZMod 7))
    (masks : ∀ r < count, ys.testBit (256*r+a.x.val)=(axisMask B H (rows r)).testBit a.x.val)
    (hc : ∀ r i,c r i < 7)
    (hb : ∀ r,Packed.digit 256 bank r=encCoeffs (c r))
    (ho : ∀ r,Packed.digit 256 ones r=if r < count then 1 else 0)
    (hp : prior.testBit a.x.val=true) (fuel : ℕ) (trace : Trace)
    (check : polyGo bank ones ys count prior fuel trace unitBasis 1=true) : False := by
  obtain ⟨q,one,keep⟩ := bank_keep a H ta tb layout same antipodal rows
    (fun r i => (c r i : ZMod 7)) ys valid aligned masks
  exact checked_excludes (interpretation_of_words bank ones ys count c hc hb ho)
    a.x hp fuel trace check q one keep


end FiniteModuli.IsolatedField420.MaskTree.AffineAxes
end

section
namespace FiniteModuli.IsolatedField420.MaskTree.AffineAxes

open ConstantChecker420 Truth420

structure Entry where
  linear : ℕ
  mask : ℕ
  valid : Bool

private instance (c : ℕ) : Decidable (physicalRow c).proper := by
  unfold BinaryLift.Pair.proper
  infer_instance

def entry (B H c : ℕ) : Entry :=
  let e := RowEval420.eval B H c
  let f (j : Fin 9) := if j=7 then 0 else (e.groups[j.val]%7).toNat
  ⟨encCoeffs f, (bias (e.base/30) ^^^ e.truth)%2^256,
    decide (physicalRow c).proper && (e.base%30==0)⟩

structure Bank where
  linear : ℕ
  ones : ℕ
  masks : ℕ
  valid : Bool

def initial : Bank := ⟨0,0,0,true⟩

def addEntry (h : Entry) (r : Bank) : Bank :=
  ⟨h.linear + (r.linear <<< 256),1+(r.ones <<< 256), h.mask+(r.masks <<< 256),
    h.valid && r.valid⟩

def makeBank (B H : ℕ) (codes : List ℕ) : Bank :=
  codes.foldr (fun c r => addEntry (entry B H c) r) initial

private theorem column_forms (B H : ℕ) (codes : List ℕ) :
    (makeBank B H codes).linear = Packed.pack 256 (codes.map fun c => encCoeffs (axisCoeff B H c)) ∧
    (makeBank B H codes).ones = Packed.pack 256 (codes.map fun _ => 1) ∧
    (makeBank B H codes).masks = Packed.pack 256 (codes.map fun c => axisMask B H c % 2^256) ∧
    (makeBank B H codes).valid = codes.all (axisRowOK B H) := by
  induction codes with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons c cs ih =>
    rcases ih with ⟨l,o,m,v⟩
    change (entry B H c).linear + ((makeBank B H cs).linear <<< 256) = _ ∧
      1 + ((makeBank B H cs).ones <<< 256) = _ ∧ (entry B H c).mask + ((makeBank B H cs).masks <<< 256) = _ ∧
      ((entry B H c).valid && (makeBank B H cs).valid) = _
    rw [l,o,m,v]
    exact ⟨rfl,rfl,rfl,rfl⟩

def rowFn (B H : ℕ) (codes : List ℕ) (r : ℕ) (j : Fin 9) :=
  if h : r < codes.length then axisCoeff B H codes[r] j else 0

def passes (B H : ℕ) (codes : List ℕ) (prior fuel : ℕ) (trace : Trace) : Bool :=
  let a := makeBank B H codes
  a.valid && polyGo a.linear a.ones a.masks codes.length prior fuel trace unitBasis 1

/-- A passing bank constructed from physical row codes rejects every genuinely
realized parity phase whose initial bit is set. -/
theorem makeBank_sound {B G H prior fuel : ℕ} {trace : Trace} (codes : List ℕ)
    (ok : passes B H codes prior fuel trace=true)
    (a : Realized B G) (ta tb : Fin 9) (layout : AxisLayout G H ta tb)
    (same : (a.P ta).val%30=(a.P tb).val%30) (anti : a.P tb≠a.P ta+210)
    (hp : prior.testBit a.x.val=true) : False := by
  let z := makeBank B H codes
  change (z.valid && polyGo z.linear z.ones z.masks codes.length prior fuel trace unitBasis 1)=true at ok
  rw [Bool.and_eq_true] at ok
  obtain ⟨field,ones,masks,valid⟩ := column_forms B H codes
  apply exclude_physical (count:=codes.length) a ta tb layout same anti
    (fun r => codes[r]?.getD 0) (rowFn B H codes) (bank:=z.linear) (ones:=z.ones)
    (ys:=z.masks) (prior:=prior) _ _ _ _ _ _ hp fuel trace ok.2
  · intro r hr
    have h := ok.1
    rw [show z.valid=codes.all (axisRowOK B H) from valid,List.all_eq_true] at h
    simpa only [List.getElem?_eq_getElem hr,Option.getD_some] using h _ (List.getElem_mem hr)
  · intro r hr i
    simp only [rowFn,dif_pos hr,List.getElem?_eq_getElem hr,Option.getD_some]
  · intro r hr
    have hav : ∀ x ∈ (codes.map fun c => axisMask B H c%2^256), x < 2^256 := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨c,_,rfl⟩
      exact Nat.mod_lt _ (by decide)
    have h := Packed.digit_pack 256 _ hav r
    rw [← masks] at h
    have e := congrArg (fun t : ℕ => t.testBit a.x.val) h
    simp only [Packed.digit_bit,decide_eq_true a.x.isLt,Bool.true_and,
      List.getElem?_map,List.getElem?_eq_getElem hr,Option.map_some,Option.getD_some,
      Nat.testBit_mod_two_pow] at e ⊢
    simpa [a.x.isLt] using e
  · intro r j
    unfold rowFn
    split
    · exact axisCoeff_lt _ _ _ _
    · decide
  · intro r
    have hav : ∀ x ∈ (codes.map fun c => encCoeffs (axisCoeff B H c)), x < 2^256 := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨c,_,rfl⟩
      exact (encCoeffs_lt (axisCoeff_lt B H c)).trans (by decide)
    rw [show z.linear=_ from field,Packed.digit_pack 256 _ hav r,List.getElem?_map]
    by_cases hr : r < codes.length
    · simp only [List.getElem?_eq_getElem hr,Option.map_some,Option.getD_some]
      congr 1; funext i; simp [rowFn,hr]
    · simp [rowFn,hr,encCoeffs]
  · intro r
    have hav : ∀ x ∈ (codes.map fun _ => 1), x < 2^256 := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨_,_,rfl⟩; decide
    rw [show z.ones=_ from ones,Packed.digit_pack 256 _ hav r,List.getElem?_map]
    by_cases hr : r < codes.length
    · simp [hr]
    · simp [hr]


end FiniteModuli.IsolatedField420.MaskTree.AffineAxes
end

section
namespace FiniteModuli.IsolatedField420.MaskTree.FastEntry
open AffineAxes ConstantChecker420 ConstantReplay420

def basis (h : Fin 9) := if h=7 then 0 else 1 <<< (10*h.val)

def plus (a b : ℕ) := wsmall (a+b)
def minus (a b : ℕ) := wsmall (a+7*small-b)

def term (H c : ℕ) (e : Fin 9) (j : Fin 9) (w : ℕ) : ℕ :=
  if j=e then w else
    let d := digitAt c j
    if d=0 then w else
      let a := basis (label H j)
      let b := basis (label H e)
      if d=1 then plus w (minus a b) else plus w (minus b a)

def field (H c : ℕ) := (List.finRange 9).foldr (term H c (anchorOf c)) 0

def quick (B H c : ℕ) : Entry :=
  let e := RowEval420.eval B H c
  ⟨field H c, (Truth420.bias (e.base/30) ^^^ e.truth)%2^256,
    (c/9%6561 != 0) && (e.base%30==0)⟩

def build (B H : ℕ) (cs : List ℕ) := cs.foldr (fun c a=>addEntry (quick B H c) a) initial

def passes (B H : ℕ) (cs : List ℕ) (prior fuel : ℕ) (t : Trace) : Bool :=
  let a := build B H cs
  a.valid && polyGo a.linear a.ones a.masks cs.length prior fuel t unitBasis 1

end FiniteModuli.IsolatedField420.MaskTree.FastEntry
end

section
namespace FiniteModuli.ConstantChecker420

/-- The two subsets signed by a ternary encoding are disjoint, so they
coincide exactly when every off-anchor digit is zero. -/
theorem proper_iff_code (c : Nat) :
    (physicalRow c).proper ↔ c/9%6561 ≠ 0 := by
  have equal : (physicalRow c).pos = (physicalRow c).neg ↔
      ∀ j, j≠anchorOf c → digitAt c j=0 := by
    constructor
    · intro same j ne
      have h := Finset.ext_iff.mp same j
      simp [physicalRow,ne] at h
      have small : digitAt c j < 3 := Nat.mod_lt _ (by decide)
      omega
    · intro all
      ext j
      by_cases hj : j=anchorOf c
      · simp [physicalRow,hj]
      · simp [physicalRow,hj,all j hj]
  have positions : ∀ (e : Fin 9) (k : Fin 8), ∃ j : Fin 9,
      j≠e ∧ 8-j.val-(if j.val < e.val then 1 else 0)=k.val := by decide +kernel
  have bound : ∀ (e j : Fin 9), j≠e → 8-j.val-(if j.val < e.val then 1 else 0) < 8 := by decide +kernel
  have zero : c/9%6561=0 ↔ ∀ k : Fin 8, c/9 / 3^k.val %3=0 := by
    constructor
    · intro h k
      fin_cases k <;> norm_num <;> omega
    · intro h
      have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
      have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7
      norm_num at h0 h1 h2 h3 h4 h5 h6 h7
      omega
  have exactDigits : (∀ j, j≠anchorOf c → digitAt c j=0) ↔ c/9%6561=0 := by
    rw [zero]
    constructor
    · intro all k
      obtain ⟨j,ne,idx⟩ := positions (anchorOf c) k
      simpa only [digitAt,idx] using all j ne
    · intro h j ne
      exact h ⟨_,bound (anchorOf c) j ne⟩
  have proper : (physicalRow c).proper ↔ (physicalRow c).pos ≠ (physicalRow c).neg := by
    simp [BinaryLift.Pair.proper,physicalRow]
  rw [proper,ne_eq,equal,exactDigits]

end FiniteModuli.ConstantChecker420
end

section
namespace FiniteModuli.IsolatedField420.MaskTree.FastEntry
open AffineAxes ConstantChecker420 ConstantReplay420
abbrev F := Fin 9 → ZMod 7
def forward (f : F) := word (fun i=> f i.rev)

private theorem forward_eq (f : F) : forward f=encCoeffs fun j=>(f j).val := by
  rw [forward,word_encoding]
  rfl

private theorem forward_zero : forward 0=0 := by decide
private theorem forward_add (f g : F) : plus (forward f) (forward g)=forward (f+g) :=
  word_add _ _
private theorem forward_sub (f g : F) : minus (forward f) (forward g)=forward (f-g) :=
  word_sub _ _

def indicator (h : Fin 9) : F := fun i => if i=7 then 0 else if h=i then 1 else 0
private theorem basis_eq : ∀ h : Fin 9, basis h = forward (indicator h) := by decide +kernel

def addend (H c : ℕ) (j : Fin 9) : F :=
  fun i => (mark c j : ZMod 7) * (indicator (label H j) i - indicator (label H (anchorOf c)) i)

private theorem term_eq (H c : ℕ) (j : Fin 9) (f : F) :
    term H c (anchorOf c) j (forward f)=forward (f+addend H c j) := by
  let e := anchorOf c
  let d := digitAt c j
  have bound : d < 3 := Nat.mod_lt _ (by decide)
  by_cases atE : j=e
  · have mark0 : mark c j=0 := by simp [mark,show j=anchorOf c from atE]
    have az : addend H c j=0 := by ext i; simp [addend,mark0]
    rw [term,if_pos (show j=anchorOf c from atE),az,add_zero]
  have off : j≠anchorOf c := atE
  have which : d=0 ∨ d=1 ∨ d=2 := by omega
  rcases which with hd|hd|hd
  · have mark0 : mark c j=0 := by simp [mark,off,show digitAt c j=0 from hd]
    have az : addend H c j=0 := by ext i; simp [addend,mark0]
    simp only [term,if_neg off,show digitAt c j=0 from hd,if_pos,az,add_zero]
  · have mark1 : mark c j=1 := by simp [mark,off,show digitAt c j=1 from hd]
    rw [term,if_neg off,show digitAt c j=1 from hd]
    simp only [one_ne_zero,if_false,if_pos,basis_eq,forward_sub,forward_add]
    congr 2
    ext i; simp [addend,mark1]
  · have mark2 : mark c j= -1 := by simp [mark,off,show digitAt c j=2 from hd]
    rw [term,if_neg off,show digitAt c j=2 from hd]
    simp only [show ¬(2:ℕ)=0 by decide,show ¬(2:ℕ)=1 by decide,if_false,basis_eq,forward_sub,forward_add]
    congr 2
    ext i; simp [addend,mark2]

private theorem groupScan (B H c : ℕ) (js : List (Fin 9)) :
    js.foldr (term H c (anchorOf c)) 0 = forward fun i =>
      if i=7 then 0 else ((RowEval420.scan B H c js).groups[i.val] : ZMod 7) := by
  induction js with
  | nil =>
    rw [List.foldr_nil,←forward_zero]
    congr 1
    ext i; simp [RowEval420.scan,RowEval420.result0]
  | cons j js ih =>
    simp only [List.foldr_cons,ih,term_eq]
    congr 1
    ext i
    by_cases h : i=7
    · simp [h,addend,indicator]
    simp only [h,if_false,Pi.add_apply,addend,indicator,RowEval420.scan_group,List.map_cons,
      List.sum_cons,Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_ite,Int.cast_one,Int.cast_zero]
    ring

theorem field_eq (B H c : ℕ) : field H c=encCoeffs (axisCoeff B H c) := by
  unfold field
  rw [groupScan B H c,forward_eq]
  congr 1
  ext i
  simp only [axisCoeff,RowEval420.eval]
  split
  · rfl
  · exact congrArg Int.toNat (ZMod.val_intCast (n:=7) _)

private theorem quick_eq (B H c : ℕ) : quick B H c=entry B H c := by
  unfold quick entry
  rw [field_eq B H c]
  simp only [proper_iff_code,ne_eq,decide_not]
  rfl

theorem build_eq (B H : ℕ) (cs : List ℕ) : build B H cs=makeBank B H cs := by
  simp only [build,makeBank,quick_eq]

theorem passes_eq (B H : ℕ) (cs : List ℕ) (prior fuel : ℕ) (tr : Trace) :
    passes B H cs prior fuel tr=AffineAxes.passes B H cs prior fuel tr := by
  simp only [passes,AffineAxes.passes,build_eq]

end FiniteModuli.IsolatedField420.MaskTree.FastEntry
end

section
open Finset
namespace FiniteModuli.IsolatedField420.MaskTree.AffineAxes

abbrev Pnt := Fin 9

def originalGroup (B : ℕ) (j : Pnt) : Pnt := (DistinctLift420.components B)[j.val]

def groupCode (f : Pnt → Pnt) : ℕ := Packed.pack 4 (List.ofFn fun j => (f j).val)

theorem code_at (f : Pnt → Pnt) (j : Pnt) : LiftProfile420.groups (groupCode f) j = f j := by
  have small : ∀ a ∈ (List.ofFn fun k => (f k).val), a < 2^4 := by
    intro a ha
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp ha
    have := (f k).isLt
    omega
  have h := Packed.digit_pack 4 (List.ofFn fun k => (f k).val) small j.val
  have within : j.val < (List.ofFn fun k => (f k).val).length := by simpa only [List.length_ofFn] using j.isLt
  rw [List.getElem?_eq_getElem within,Option.getD_some,List.getElem_ofFn] at h
  apply Fin.ext
  change Packed.digit 4 (groupCode f) j.val % 9 = _
  rw [show Packed.digit 4 (groupCode f) j.val = (f j).val from h,Nat.mod_eq_of_lt (f j).isLt]

def freeKeys (B : ℕ) : List Pnt :=
  (List.ofFn (fun j : Fin 7 => originalGroup B ⟨j.val+2,by omega⟩)).eraseDups

def axisProfile (B : ℕ) : ℕ :=
  let keys := freeKeys B
  groupCode fun j => if j=0 then 7 else if j=1 then 8 else Fin.ofNat 9 (keys.idxOf (originalGroup B j))

def axesOK (B : ℕ) : Bool :=
  decide (AxisLayout (groupCode (originalGroup B)) (axisProfile B) 0 1) &&
    (DistinctLift420.baseAt B 0 == DistinctLift420.baseAt B 1)

end FiniteModuli.IsolatedField420.MaskTree.AffineAxes
end

section
namespace FiniteModuli.IsolatedField420.MaskTree.AffineAxes

private theorem keyLength (B : ℕ) : (freeKeys B).length ≤ 7 := by
  have go (xs acc : List Pnt) : (List.eraseDupsBy.loop (· == ·) xs acc).length  ≤  xs.length+acc.length := by
    induction xs generalizing acc with
    | nil => simp [List.eraseDupsBy.loop]
    | cons x xs ih =>
      rw [List.eraseDupsBy.loop]
      split
      · have h := ih acc
        simp only [List.length_cons]
        omega
      · simpa only [List.length_cons] using (show (List.eraseDupsBy.loop (· == ·) xs (x::acc)).length  ≤  xs.length + 1 + acc.length from by
          have h := ih (x::acc)
          simp only [List.length_cons] at h
          omega)
  exact (go _ []).trans_eq (by simp)

private theorem keyMem (B : ℕ) (j : Pnt) (hj0 : j≠0) (hj1 : j≠1) : originalGroup B j∈freeKeys B := by
  rw [freeKeys,List.mem_eraseDups,List.mem_ofFn]
  have q0 : j.val≠0 := fun h => hj0 (Fin.ext h)
  have q1 : j.val≠1 := fun h => hj1 (Fin.ext h)
  refine ⟨⟨j.val-2,by omega⟩,?_⟩
  congr 1
  apply Fin.ext
  dsimp
  omega

theorem axisProfile_layout (B : ℕ) : AxisLayout (groupCode (originalGroup B)) (axisProfile B) 0 1 := by
  let keys := freeKeys B
  let label (j : Pnt) : Pnt := if j=0 then 7 else if j=1 then 8 else Fin.ofNat 9 (keys.idxOf (originalGroup B j))
  let undo (h : Pnt) : Pnt := if h=7 then originalGroup B 0 else if h=8 then originalGroup B 1 else keys[h.val]?.getD 0
  have right (j : Pnt) : undo (label j)=originalGroup B j := by
    by_cases j0 : j=0
    · subst j; simp [label,undo]
    by_cases j1 : j=1
    · subst j; simp [label,undo]
    have mem : originalGroup B j∈keys := keyMem B j j0 j1
    have small : keys.idxOf (originalGroup B j) < 7 := lt_of_lt_of_le (List.idxOf_lt_length_iff.mpr mem) (keyLength B)
    let d := keys.idxOf (originalGroup B j)
    have lt : d < 9 := by omega
    have val : (Fin.ofNat 9 d).val=d := Nat.mod_eq_of_lt lt
    have d7 : Fin.ofNat 9 d≠7 := fun e => by have h := congrArg Fin.val e; change (Fin.ofNat 9 d).val=7 at h; rw [val] at h; omega
    have d8 : Fin.ofNat 9 d≠8 := fun e => by have h := congrArg Fin.val e; change (Fin.ofNat 9 d).val=8 at h; rw [val] at h; omega
    change undo (if j=0 then 7 else if j=1 then 8 else Fin.ofNat 9 d)=_
    rw [if_neg j0,if_neg j1]
    simp only [undo,if_neg d7,if_neg d8,val,d,List.getElem?_idxOf mem,Option.getD_some]
  have dig (j) : LiftProfile420.groups (axisProfile B) j=label j := code_at _ _
  refine ⟨(dig 0).trans (by simp [label]),(dig 1).trans (by simp [label]),?_⟩
  intro i j h
  rw [dig,dig] at h
  rw [code_at,code_at,←right i,←right j,h]

theorem axesOK_of_twin (B : ℕ) (h : DistinctLift420.baseAt B 0=DistinctLift420.baseAt B 1) : axesOK B=true := by
  simp only [axesOK,axisProfile_layout,decide_true,Bool.true_and,beq_iff_eq,h]

end FiniteModuli.IsolatedField420.MaskTree.AffineAxes
end

section
namespace FiniteModuli.IsolatedField420.MaskTree.AffineAxes
private theorem packedLow (a b : ℕ) :
    let z := ((a <<< 10) ||| (b <<< 30)) &&& 35184372088831
    (z >>> 0)%32 = (z >>> 5)%32 := by
  intro z
  have ha : (a <<< 10)%2^10=0 := by rw [Nat.shiftLeft_eq]; omega
  have hb : (b <<< 30)%2^10=0 := by rw [Nat.shiftLeft_eq]; omega
  have hr : z % 1024=0 := by
    change (((a <<< 10) ||| (b <<< 30)) &&& 35184372088831)%2^10=0
    rw [Nat.and_mod_two_pow,Nat.or_mod_two_pow,ha,hb]
    decide
  simp only [Nat.shiftRight_eq_div_pow,show 2^5=32 by decide,show 2^0=1 by decide,Nat.div_one]
  omega
theorem twinsOfEncoding (i : Fin 4687) :
    (Base420.isolatedRow i.val >>> 0)%32=(Base420.isolatedRow i.val >>> 5)%32 := by
  apply packedLow
theorem allLayouts (i : Fin 4687) : axesOK (Base420.isolatedRow i.val) = true :=
  axesOK_of_twin _ (twinsOfEncoding i)
end FiniteModuli.IsolatedField420.MaskTree.AffineAxes
end

section
open Finset
namespace FiniteModuli.IsolatedField420.MaskTree.AffineAxes

theorem exclude_without_fibers (i : Fin 4687) {A : Finset (ZMod 420)} (cube : CubeCRT.Cubes A)
    (P : Pnt → ZMod 420) (inj : Function.Injective P) (inside : ∀ j,P j∈A)
    (coord : ∀ j,(P j).val%30=DistinctLift420.baseAt (Base420.isolatedRow i.val) j)
    (non : ∀ j k,j≠k → ¬IsUnit (P j-P k)) (sep : ∀ j k,P j-P k≠210)
    (codes : List ℕ) (fuel : ℕ) (trace : Trace)
    (check : FastEntry.passes (Base420.isolatedRow i.val) (axisProfile (Base420.isolatedRow i.val))
      codes (2^256-1) fuel trace=true) : False := by
  let B := Base420.isolatedRow i.val
  let G := groupCode (originalGroup B)
  have agree : DistinctLift420.agrees B G=true := by
    apply List.all_eq_true.mpr
    intro j _
    exact beq_iff_eq.mpr (code_at _ _)
  let u (j) := Parity420.proj7 (P j)
  have assignment := DistinctLift420.assignment P coord non agree
  have cg : ∀ j, ((P j).val%30 : ℕ)=LiftProfile420.coords B j := by
    intro j
    exact congrArg (fun v : ℕ => (v : ℤ)) (coord j)
  obtain ⟨y,x,rep,eq⟩ := Truth420.normalized_lift B P cg
  let a : Truth420.Realized B G := ⟨A,cube,P,inj,inside,y,x,rep,eq,u,assignment⟩
  obtain ⟨layout,twin⟩ := (show AxisLayout G (axisProfile B) 0 1 ∧
      DistinctLift420.baseAt B 0=DistinctLift420.baseAt B 1 by
    simpa only [axesOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] using (allLayouts i))
  apply makeBank_sound codes ((FastEntry.passes_eq ..).symm.trans check) a 0 1 layout
    ((coord 0).trans (twin.trans (coord 1).symm)) _ (Truth420.full_true a.x)
  have n := sep 1 0
  intro eq
  apply n
  change P 1=P 0+210 at eq
  rw [eq]; ring

end FiniteModuli.IsolatedField420.MaskTree.AffineAxes
end

section
namespace FiniteModuli.IsolatedField420.RankedRows
/-- The lower k-bit remainders and positions of the upper unary bits recover
the monotone list of selected row ranks. -/
def unpackRanks (k : ℕ) : ℕ → ℕ → ℕ → ℕ → List ℕ
  | 0,_,_,_ => []
  | n+1,i,low,high =>
    let tail := high &&& (high-1)
    let pos := (high ^^^ tail).log2
    (((pos-i) <<< k) + (low%2^k)) :: unpackRanks k n (i+1) (low >>> k) tail

def ranks (packet : ℕ) : List ℕ :=
  let n := (packet >>> 1)%512
  let k := (packet >>> 10)%16
  let data := packet >>> 14
  unpackRanks k n 0 data (data >>> (n*k))

def deltas (B e i : ℕ) : ℕ :=
  let j := if i < e then i else i+1
  ((B >>> (5*j))%32 + 30 - (B >>> (5*e))%32)%30
end FiniteModuli.IsolatedField420.RankedRows
end

section
namespace FiniteModuli.IsolatedField420.RankedRows.FastGrouped
private def flags : Nat := 0x10101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101
private def headroom : Nat := 0x808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080
private def stopper : Nat := 0x7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f
private def bound : Nat := 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def orient : Nat := 0x10101010101010101010101010101010101010101010101010101000000000000000000010101010101010101000000010101000100
private def v01 : Nat := 0x10101010101010101010101010101010101010101010101010101000000000000000000000000000000000000000000000000000000
private def v02 : Nat := 0x10101010101010101010101010101010101010101010101010101000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def v11 : Nat := 0x10101010101010101000000000000000000000000000000000000010101010101010101000000000000000000000000000000000000010101010101010101000000000000000000
private def v12 : Nat := 0x10101010101010101000000000000000000000000000000000000010101010101010101000000000000000000000000000000000000010101010101010101000000000000000000000000000000000000
private def v21 : Nat := 0x10101000000000000010101000000000000010101000000000000010101000000000000010101000000000000010101000000000000010101000000000000010101000000000000010101000000
private def v22 : Nat := 0x10101000000000000010101000000000000010101000000000000010101000000000000010101000000000000010101000000000000010101000000000000010101000000000000010101000000000000
private def v31 : Nat := 0x100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100000100
private def v32 : Nat := 0x10000010000010000010000010000010000010000010000010000010000010000010000010000010000010000010000010000010000010000010000010000010000010000010000010000010000010000
private def res (a b c d : Nat) : Nat :=
  let x := 549103147241831434077000453225993340803275915449410600524649037597213122775959319812123994875284972497759322425989651616941767080851762062292772325907081033995658766714485625622492797856814858240 + a*v01 + b*v11+c*v21+d*v31 - (a*v02+b*v12+c*v22+d*v32)
  let y := x-60*(((x+0x444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444) &&& headroom) >>> 7)
  y-30*(((y+0x626262626262626262626262626262626262626262626262626262626262626262626262626262626262626262626262626262626262626262626262626262626262626262626262626262626262626262) &&& headroom) >>> 7)
private def fields (B e : Nat) : Nat × Nat :=
  let d := deltas B e
  (res (d 0) (d 1) (d 2) (d 3),res (d 4) (d 5) (d 6) (d 7))
def decode (B packet : Nat) : List Nat :=
  if packet==0 then [] else
    let tab := #[fields B 0,fields B 1,fields B 2,fields B 3,fields B 4,fields B 5,fields B 6,fields B 7,fields B 8]
    (ranks packet).map fun i =>
      let k := i%369
      let e := k/41
      let ord := k%41
      let l := if ord < 2 then ord else if ord < 5 then ord+1 else if ord < 14 then ord+4 else ord+13
      let t := i/369
      let pair := tab[e]?.getD (0,0)
      let neg := (30-(pair.1 >>> (8*l))%256)%30
      let matchbits := flags ^^^ ((((pair.2 ^^^ (neg*flags))+stopper) &&& headroom) >>> 7)
      let m := if l==0 then matchbits &&& orient else matchbits
      let scan := (m*flags)%bound
      let hit := ((scan+(127-t)*flags) &&& headroom)
      let r := ((hit ^^^ (hit &&& (hit-1))).log2)/8
      9*(81*l+r)+e
end FiniteModuli.IsolatedField420.RankedRows.FastGrouped
end

section
namespace FiniteModuli.IsolatedField420.RankedRows.ActualData420
private def p0 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x1ab121a96bb143d660c17bbab2dcb6c1c920dce525fecb5245810143d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def p1 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x31d8d01807,0,0,0,0,0,0,0,0,0,0x316e019da12f36ecd8f116991eea344b266c4734a489248da5439,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def p2 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def p3 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x24000014a15b01d354d0004564ad94e8025963bbe6810b5afd9936ce8c687241f52d4f229c71d4c28c6852edcbb120afe6dcd50b725090ad53cc65aa01093,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x500103a003605c629e9e0a85ba9806fb12588a574cecca763d688cceb68db49839,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def p4 : Array ℕ := #[0,0,0,0x1c0056820003b770237800eef6d997c35261553f83f0bc82e5ca54ff42c1047,0,0,0,0,0,0,0,0,0,0,0x110c18c2024360d88576b30a8a30d552e8687da1e657030c43894c864b2a70c63df70fcc5aa105b,0,0,0,0,0,0x24cfc9c05,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x1206c5781005b71b64db95c99a9d8ac7d26ec81ff5189248da5437,0,0,0,0,0,0x2a41ca005,0,0,0,0x70014114560dd36aacf6851df7fa8a0173f6987f69bcca0927ab56787a2249fd8417941a698419c4149bc1e7081467,0,0,0,0,0,0,0,0,0x5420000a77a8077b9c817145ec277578248734f8a289e785433,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def p5 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x48548a005,0x9cf8da405,0x27b156005,0x118f55c05,0x862d9805,0x9bb0da405,0,0,0,0x14003abea85f8c0f87ed65c2b4c3c17dd7f9c1f,0,0x56b40007836b8804124417cdf1ab6906c32c9ccabf952d035,0,0,0,0,0,0,0,0,0,0x200ee9f49d9b05c303e1fb385698782fbf9c1f,0,0,0,0,0,0,0x44769330e93bd4c8d91fac25fb32b84758ccea9f8c1637182f,0x2bdd610ed140021041e6e72ea0ee24be9b8ea2fa2a4f942f]
private def p6 : Array ℕ := #[0,0,0,0,0,0,0,0x285a083b42101c43e7b670b33c5d5f941f,0,0,0,0,0,0,0,0,0x285a083b42101c43e7b670b33c5d5f941f,0,0,0x5dde0002c4002db1e5e0d40debb867d10de617c3e5542d,0x4004da8400c201db2ddfcdfc6c805dc300b1577ed777a26e50fd9ad439,0x1009500028cdb04577f4595b518d4540f06f58f8788ab4f405433,0x65400c17ffbb4a9bba440eeeb174850d81f,0x42eec800880086dbe0f2f06a06f5f5425bd5617c3e5542d,0x221776807582201085f0797835037ae571c05f5c86b7942d,0x40126c602ee10807b653df6fe3645dc8f593fab462c55eefdaeef45439,0x20000803bfffeef8e1fdeb5ae579444c0981f,0x10a408c17f7d2a4a73a440eeeb174850d81f,0x1252856019dda2128b23226659f15a8a920d8417902fe691433,0x200a46c8fa09d2a4a74ed2573ac5f448d981f,0,0,0,0,0x4a80007835620104ad5c3ddb6906c309cebf94d06aae05035,0,0,0,0,0x16b5050203283909d6e493f4d2901f,0x81774846a507a82bd57917da326941f,0,0,0,0,0,0x1e5a00b6d08aef72ca287cf632c1c15e6a7f8748ab4b405435,0,0,0,0,0,0x56b4000789b5c102084417cdf1ab6905ac32c9cc87f92d035,0,0,0,0,0,0,0x101b0035802d802df7eb97c0ce01717f7dd62f9e3ce22a36a0f405439,0,0x17b6016800d8035defcbce081bd77b808fbac5f38faaafd1609437,0x148c4750f4a92b329cd6333a87bb120d81f,0,0,0,0x16d181bdf860c00a58f06d3fad248f54841e9bdcc276966e7d0c9d43b,0,0,0,0,0,0,0,0,0x2830077c67ec3c0b07830381b277cb081e60fbea609181becff68a1fb01d83b,0,0x35a4341501a08b7dda8f7ead56aa90dc8e26abe61bdca347dacd439,0x80000dd041ef6484bf82be70d838b2cdc7b45d9899e71542f,0]
private def p7 : Array ℕ := #[0x180060c877405bf7f69a14e423984e6aaaf30dee51a3076b3591439,0,0,0,0,0,0,0x400001e20a0077ee1a2b7169b5539aaed2fb767149cacb2f7799e1d5439,0,0,0,0,0x35000c20dfbc1818023e414e3f5dc13fe5da705a6e2519437bb3591439,0,0,0x1807761256b957697ce272b63f99e1d5423,0x4a460748fed2a4dccad6333ae3bb120d81f,0x5b41336c2195812515cb97720c1ccb357147d441fbd8fe505435,0x4ee47b008ed7485ba970dcdd38ad25e181f,0,0,0,0x4004002837801ba1a2bbf0da4dc09b8a4ebff4359ee778dca37b3591439,0,0,0,0,0xd40032037ef201b601120a71faf209ff2ed382d3711f76b89caf9437,0,0,0,0,0,0,0,0x60000183dd1a33dfdc4f07ae8163f5b66e5e017caef91103cb1a1b68921839,0,0x402832d003df7c0250b44b143e7b616607fdc78bb7b567e505435,0x800106e820f7b204bf7415f386c1c5966e3da2ecc5e71542f,0,0,0x18017bc00ad01b7bec847acf2fead340fcaabcc893726237248d439,0,0,0,0xc3eaa2005,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x411dc1f7a1b9252385b438ca7a5c5cd033baa93f75bd32277f9833,0,0]
private def p8 : Array ℕ := #[0,0,0,0,0,0,0,0,0x20b7002f78c81b204283b862474f2ed04dca25821eee92079433,0x158540880bb2057786183cb325473ddc2922f8faaafd1609433,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xa226800090efbc944371917f3665a8a4f36b083b99c837879433,0x809502d3dc9bff998b91d2a01daa75c07dd33efe0f8a9a3c805833,0,0,0,0,0,0,0,0,0,0,0,0,0x400c3523fefa1e0819d90817f6bb0a687dc5cd1c0ff6cee939ff858ff9839,0,0,0,0,0,0,0,0x8103b85e4cffa4abfa26c9e7281ccf22894344bedb5d2454d30beecf9839,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def p9 : Array ℕ := #[0x4181b04080916e328b6fdab083b90387e0a4bca45dd02fe617c3e55439,0,0,0,0x231000650b5b92552af5162c9bb20f928f53fdb9e4000efe1ed435,0x2554011a01f6062dddf5d14b69f45ffddc5178bf6f987f6ab6889439,0x3db1c03095361e4a32f38206f5fee2f14e3f85d7d0d860c4dc79439,0x3111779407,0x4087837f76efee585f87eb5ade44c0981f,0xd400000008fdf8095df011f26ff6ef736d4718a4ff8faaafd1609437,0x6c03000360d0df7204bf858feafe965b07e82ffcd9c569c83e60d437,0xa0028066fb91c4ef03d17c9c19feece3b5241dc9bed3171189437,0x10000000408097ef9c7fd340bc5d7b04a7c40701db9eec858c960bfa3ba6aacf111809c39,0x100074fdcb8607c3f670ad31c1e0bef329f9c1f,0x1025dc183dec54438b0fd0f65a983c5966e3da2ece78879433,0x1b208037f850e27d05f87eb5ade44c0981f,0x588103d807,0x803705431eb7f9e14389db52b1363786d2403f87eb5ade44c09833,0x4080087ef43c4dfe1906c2e81f1c0db3ba4ebfb96179f87eb5ade44c09839,0,0x16b5102203283909d6e6eff4d2901f,0,0,0,0,0,0,0,0x21774846bc07a82bd57917da326941f,0x20001774846ad07a82bd57917da326941f,0,0,0,0,0,0x4801ae00b7ddc42526f86a75ab3419fef0e3b52766ab3ea2d435,0,0,0,0,0,0,0,0,0,0,0,0,0x1ef00815b8a0584e77b5b739fcd0e46981f,0x20001774246ad07a82bd579cfda326941f,0,0,0,0,0,0,0x81b040ffbe1bd0a52808577eea607dc5cd140df6cee91703f5d614af9839,0,0,0,0,0,0x57003ba20aeecb82032c24f38a78a04d00bd583eb07aa07bbc79439,0,0,0,0,0,0,0,0,0,0,0,0x4577b801de00822251d836813d869fdbaf1ed9b4c4585de715435,0,0,0,0,0]
private def p10 : Array ℕ := #[0,0,0,0x4120a23bdea3c8e032f99cceb236287963ffd6d99a5fdbd41a5fa839837,0,0x402545b4aff12d3b93bb53994f6b47d07ddf695850e35ff982f,0,0x14126b005dda289bfd945700b7586ed2f9c4e55487fa2b409435,0,0,0,0,0,0,0,0,0,0,0x10011d13ed8bfb5bc6723eff4aa22c1e49617fb8d6a3cc0582f,0,0,0xc00103bb0256ff67bb4be713953f99e1d5423,0x42ef7005de0480425186d027b0d3fb75e71ed9b4c4fd31e715435,0xa08330525a124ef03ace1f6039333a3a58fed2d5110542f,0xab40158286d84277b06183fb8f6983fa0b8bccf1ed3971289435,0,0,0,0,0,0,0x402ba28375015df905f85982b0e99d88e8bf02ae55d8b285435,0,0,0,0,0,0,0,0,0,0x42b0f400025a30bbbf61860ed5905105fb34511e890728a37a4a1439,0,0x2404834558817bc0103f136a0ba66a75710f6f62e28e6f942f,0xb026285807,0x42b204efbce0a599a9d5f69d7b7dca189dcd66d2087e715435,0,0,0x14226b022eed089bfd945700b75e437697ce272aa7fa2b409435,0,0,0,0,0,0x27000777e10adc80abcd20d062facfff795698ab175f9a191e799439,0,0,0x1095dc188fe92b1e7c48d91fac12ccaa3ddb58d434ce9ff982f,0x9bb808100eec5a25b7e3eb23fba97b568fcc26aa4de63e715435,0,0x89b7022eed089b515c0716eb2e437697ce272aa7fa2b409435,0,0,0,0,0,0,0,0,0,0,0,0x20000002f7e401b442bde88f59eefd5aa3175fdda4ec799eab475611439,0,0,0,0,0x462bea005,0,0x8140801860683a1fb0ddeffedaf6a25789c0dae90bded95e384f35f8cfa355839]
private def p11 : Array ℕ := #[0,0,0x31ef004f0a9e364f1c0c26797fbdbd41a7f9823,0x7bcc002b764f1c0c26797db2367f8cfa355823,0x3111779407,0xeec0042094115effe24f591bab52be4dfe3728e6f66b291433,0,0,0,0,0,0,0x10000ed101aa215de47b8062dcb51b34bc78bcab79361142f,0,0,0,0,0,0x2200006b563010256ebd2cc5952372ee478154f69f32905037,0,0,0,0,0x1009404ffbc1ed65207792e70a5f71a5cd1c0db3ba4e2b585f7382b9beb183b,0,0,0xd5002f7801b68a26ff66c933ebdcaa34c5a8f6cd494a7fa2b409439,0,0,0,0,0,0,0,0x85f76205aa02ad5c9c5c702905f5de1a8d9a47871d21431,0,0,0x3dec305a460db0c232f3831039bd77a13c04f9ee75f4376758f9439,0x36082de4a17761c23f1b20e9e026e293a0d56ed2f9c4e5670779439,0,0,0xa00b11a812dab209ed538e9c498558525e7a8d9a8ab7edc58b90d439,0,0xa2a0e2005,0,0,0,0,0,0,0x154595e5c07,0x154545e1c07,0x2000c40c0ee1de537b27bfc585e86c8de543d6c6bbe2cd6e143a19ec4d1340bfb9ad230a07ebe685d60b19855,0x9233949807,0xd80400300282c1fde0fa25ffc52f39fd9cce4fd63ce18503df322bc4d011837,0x458a054c0003b1522937b66864fe983b3d430fb587f460d8b0a785437,0xa8cdfdd807,0x26dd449807,0x1ba043b41093561417c3d51d59a14941f,0x41e31a2dc07,0x11551f036007,0x29ea435807,0x17128116f3bf9567a1e3ef8902e8171581f,0x103c1de408d86fcbff0587a123bfa655b3fe77fed8902ea605c501835,0xa00d86005,0x4614fc7dc07,0x60506d0237a1f7038a1e78f67240ee04981f,0x85d9535807,0x83f8b05807,0x12563bd56007,0x12573bd4a007,0x21b2b15fa007,0x11555e036007,0x22b1fbdda007,0xc2fb94d807,0x11569cc36007,0x44e7fc0dc07,0x41ed1a05c07,0x12583bf36007,0xf700143bfb7133aaa659cbc4903b81749821]
private def p12 : Array ℕ := #[0x42ed9a35c07,0xb40103d06e180ed00533639070d313b07e0e6397f945a1f691433,0x22727bd56007,0x466f9525c07,0x83e0d09807,0x11551f036007,0x498486005,0x10d54341e007,0x10d54341e007,0x44bd91f5c07,0x85d9535807,0xc1fb809807,0x83f850d807,0x14c4f235c07,0x4a6f89e5c07,0x83d8d0d807,0x83f0d05807,0xc1fbc05807,0x44e5fc15c07,0x4a6fddd5c07,0x865ffdd5c07,0x48e6dc35c07,0x11ee1a11c07,0x5185a6005,0x22727bd56007,0x286c2f6405,0x4457e6005,0xafb9aa405,0x21729f952007,0x12963bdd2007,0x11555e036007,0xaa6456405,0x1a6edbf9c07,0x10d60340e007,0x41e4fe35c07,0x1255fbdf6007,0x5055aa005,0x44ede435c07,0x11961f9d2007,0x12b476e405,0x4b3a72836407,0x44e4fc1dc07,0x4b6e92005,0x4611fc85c07,0x41e31a2dc07,0x228ffd5407,0x466ffdc5c07,0x11961f9d2007,0x48ea8835c07,0x84b5f235c07,0x215c407,0x4967daa1c07,0x4667fdd1c07,0xacfc5e405,0x41e31a2dc07,0x2271fbc16007,0x466ffdc5c07,0x44ede435c07,0x2440a22405,0x215c407,0x41e31a2dc07,0x44e3fc2dc07,0x533ae680e407,0x44e4ec21c07,0x60efce0dc07,0xc1fb135807,0x41ed1a05c07,0x21b2719fa007,0x8aaf7380e407,0x1255bbc16007,0x11969f9ce007,0x22737bd4a007,0x44e4fc1dc07,0x84b5fc21c07,0x44efec0dc07,0x83c8d2d807,0x166efdd5c07,0x11555e036007,0xc1e7315807,0x8635fde5c07]
private def p13 : Array ℕ := #[0x41ef0a0dc07,0x83f8b05807,0x41e31a2dc07,0x12963bdd2007,0x12963bdd2007,0x83d8d0d807,0x11961f9d2007,0x48ea8835c07,0x4b3877dda407,0x9226f6005,0x10d50342e007,0x11551f82e007,0x11551f82e007,0x114afbbe6007,0x12563bd56007,0x85f9515807,0x41e41615c07,0x10d79541e007,0x2541933dc07,0x41e9aa2dc07,0x11579dc0e007,0x41ed1a05c07,0x11555d82e007,0x44edfc05c07,0x1155df01e007,0x10f3dec12007,0x58285a57b197cbda3fa26346cfb20f701c56239cdd9a960d437,0xe6819450292a4442395b4b975101f,0x1ba043b41093561417c3d51d59a14941f,0xcb55405,0xc2f4bed807,0x680125799a6973faca54da05f2fae68beb0f1bbc48f4798903cdad4cd1183b,0x862bded807,0x99359c05,0x41e31a2dc07,0x30015a282b8d81d62057e327373b0f82866079af16aa06cd2e95481439,0xa2fa249807,0xa1da20d807,0x44e3f015c07,0x4a6f8dd9c07,0x115571156007,0x10d540c06007,0xcb55405,0x20eed025d5d311140ff6d51b661141f,0x48ea8dfdc07,0x28935807e007,0x24ebe815c07,0x41bdaa15c07,0xe0fb429807,0x1296fadca007,0x5100d40ab6e495d88dd927d89248da5421,0x85f151d807,0x11c6a40dc07,0x100017e477e86fbae554504cd2409205d81f,0x8636f5e1c07,0x1169f100e007,0x11c6a40dc07,0x11551e822007,0x100005ee007b6e6f6b31ac1156a40405d421,0x25e1535807,0x28ea8df5c07,0x30548d007,0x25e1215807,0x21eaa431c07,0x5165d499c07,0x60e9ce05c07,0x4a6989d9c07,0x11555e036007,0x449095fdc07,0x11c4a405c07,0x9ebf1c05,0x118d59c05,0x4003ba017b6fed66b1816356a40405d421,0xe0d0b29807,0x2bfb04650b3e22413be75c278d033ee9965093bf6b0a79a575c460bd837,0x21717114a007,0xc8d8bdd807,0x140050748b230da2a1a5702e6a8ffd9290181f,0x456b95ddc07,0x626dd3d5c07]
private def p14 : Array ℕ := #[0x2273f981e007,0x44edf155c07,0x636c56005,0x2173ddc0e007,0x12557b5f6007,0xc1f7c05807,0x60e9cc2dc07,0x6269c9f9c07,0x44e9f20dc07,0x6269cbe5c07,0x44e9f20dc07,0x1498f54182407,0x41e90a05c07,0x4667f1c9c07,0x626ad3d1c07,0x1227624d807,0x2173b102e007,0x11c6a40dc07,0x10d55554e007,0x41e40605c07,0x41ef0a0dc07,0xc1e780d807,0x22b3b8de6007,0x259d33701e807,0x82b69d49c07,0x11555d006007,0x44e7fc0dc07,0x44efed55c07,0x120d0fe405,0x14c4eb51c07,0x11557b412007,0x1258399f6007,0x287217c16007,0x22723b816007,0x21b23b9fa007,0x8aa31e005,0x523b2d2dc07,0x2871d5e92007,0x85e152d807,0x62c856005,0x63945805,0x861b42005,0x478b3d956407,0x62c586005,0x4c658d0dc07,0x27bb906805,0x92fbe394a407,0xcfb8ba405,0x41e9ffedc07,0x48e9dbf5c07,0x8636fbe1c07,0x10f3dec06007,0x44eee9f5c07,0x1157dd1f6007,0x10d69fdee007,0x84dfededc07,0x14c5672405,0x124a452405,0x2a31e94de007,0xaa69ae405,0x85e152d807,0x11555d82e007,0x185816156007,0x424679d56007,0x11581d80e007,0x40c67dcba007,0x1269b8d4a007,0x42ef4831c07,0x2171dc40e007,0x14f0f80dc07,0x6166ca91c07,0x88b58c2dc07,0xe0e78d1807,0x11555e416007,0xe0e78d1807,0x60efca15c07,0x11555d006007,0x48ec882dc07,0x47f58d407,0x129839dd2007]
private def p15 : Array ℕ := #[0x11959d1c6007,0x44ede9fdc07,0x28b1d81da007,0x11581f692007,0x41e41615c07,0x41e41615c07,0x11565d02e007,0xc1fb22d807,0x2331faf9e007,0x1156fc156007,0xa0ace2005,0x44eae81dc07,0x14f0e82dc07,0x11559d692007,0x451d1805,0x1256fa40e007,0x21b1dd1c6007,0x92182e81c07,0x11551cc0e007,0x11aa30dd2007,0x22b1fbdda007,0x60e4c60dc07,0x24b1d7df6007,0x10d50342e007,0x706bcf95c07,0x30548d007,0x2631cdcd2007,0x10d65481e007,0x289d40bba007,0x20f282c0e007,0x4738ba9ee407,0x4669f3d1c07,0x4669f3d1c07,0x688e235807,0x44e9ea2dc07,0x4b3d75806407,0xc1db21d807,0x800341e93b5ae16dde550ef24ecf0e66981f,0x44efe42dc07,0x1156dd01e007,0x11c4aa2dc07,0x14c4f62dc07,0x4b3875dda407,0xa0b5c955c07,0x2331fb85e007,0x4145dd81e007,0x10d79541e007,0x4264da3e6007,0x154595e5c07,0,0,0,0,0,0,0,0x9233949807,0,0,0,0,0,0,0,0,0,0,0,0,0x922fa49807,0,0,0,0x20000800555901b7be311fc217f365ef2726715a7b707b142f,0,0,0,0,0x92002d03ab7d8cbdb6dc54ba3101f,0]
private def p16 : Array ℕ := #[0x1000e00000284b7fbfe3c49ea19bb127f728c18a46ed26b128185437,0,0,0,0,0,0x400a0134200082a5adefecb38de9e8c014763656e24fee4cdda7248d439,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x10008df7f3fac3fdbd82c5a4b30d41f,0x3c000eee88377bf7793aee3520ce9c74f9c96a0ffb60ed258d439,0x9a09405,0,0,0,0,0,0,0x154595e5c07,0xc000030085867d86ffd6cef2a0fc078dab6a64407ce870b8d6a7993cc05837,0,0,0x1169d2b42007,0x28505c034c57bf8780da3bf956d6cbf83f997b50b074be260b19833,0x12a9d052a007,0x156e93e5c07,0x28505cc4262bbf8780da3bf95699ddafe0fe65ecb074be260b19833,0x85364341c07,0,0,0,0,0x4911148201016fbf626c0299ba156e24fee4c46ed248d42f,0,0,0,0,0,0,0,0,0,0xac012040bc01b011bde7af982c848e5945893d3e481cd502e5205437,0x8449229daddafb1acfa80012df716d0b737da238d2810e269831,0,0,0,0,0,0,0,0,0x1202520009316fbe4d9666eabd006e24fee4c46ed248d42f,0,0,0,0x856fe6005,0,0,0,0,0,0x4001500145316fbf69cd55607d006e24fee4c46ed248d42f,0,0,0,0,0]
private def p17 : Array ℕ := #[0,0,0,0,0,0x8536453dc07,0,0,0,0x8536473dc07,0,0,0xad006c00dec01bde88fc17e868f93b69283924834e582f1289437,0x1016c18a11f7fcf86c9ca0bc67ef7fd50b141be989c6060182f,0x9231049807,0x40197d59e0725bc14c13fe9a45d5442e18c207c7b8b161dfb3faad109839,0,0,0x35042a002c0b5bf7ec46ec314137797962ea41ccb9a205e70291439,0,0,0,0,0,0,0xa0584b02ab22c84355bb03caed3b6d54e4375127fb791712fbfb3a410f7b29914e1d41c720c432152861769310ee9079,0,0,0,0,0,0,0,0x5285151807,0,0x80014450106bbf7f6d9b77d80a0da8b0ff6f62458b4946181435,0x922d149807,0x201b012db20d3df379f5360af06cd790941dff6e65a4d28d435,0,0,0x53600004b300001afbbd9342d0a24fdec6bee54a1071881037,0,0,0x8336f33dc07,0x10e9fe73e007,0,0,0,0,0,0,0x1345f53dc07,0,0,0,0,0,0,0,0,0,0xdd0214016a0357bed3f902c7714aa006ea0edb8a288f585433,0x3c403031abec57f6b5020774af1b81422aaa5b040f3249bd272d833,0x206c0450110185dde2da6403bccf2d9dd5942f48b9830142f,0x9231049807,0x156e99ddc07,0x2b0292030ac10d424adcf5f30fe167300bd628f494de3bb351bd591439,0xf00809d2a13bff6b502087be71be7ef176f4b06fa626060182f,0x24c19949c07,0x303bd006a022b446ab776dc9fc8a0b3c26c581bbc93850773715437,0,0,0x10000081b603b3f7fc2940f06f55083ddff788b15693d88185435,0,0,0,0,0,0,0]
private def p18 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0x15454345c07,0,0x1400251100833bf7fc37166dde05068b0ff6f62458b4946181435,0x42bca349c07,0x202d808db20d3df35bcfa9b0f06cd790941dff6e65a4d28d435,0,0,0,0,0,0x5183ba005,0,0xd800700cef002effb4c81ea98a4f3d58a982ac28397ace5105437,0,0,0,0,0,0,0x922d149807,0,0,0x1410bb8325414cbbf56cac382f61583c1541b39416e144785435,0x8605d0228a2c750326dffb4b4f4f60d25046eea4d026f356f6c90d439,0x241808014182d058f771ea28eb8ac1b3a3a40c5c5161a3c58599435,0x29422811aa03eabbe492e9a774b812f2759bd8a4743b7b31230d439,0x1408bb8385414cbbf552ac382f6158519541b39416e144785435,0x685802f7dc2ccaed12d610b9524fddc020f5256a3941691435,0x4130d33c33a53f2cf7d6bdd96b9b3aca0b5bf17c8d8bf3deab51109837,0x850400b202dc066ddfa3fbc6a9a82d3b312e1ed2f01a72ef1289437,0x40053885fe9b9f2de9689c7942eb1b9f651205d8a1e6385eab59109837,0x220014a04376078ddffdc19b93a69da818966504b51cb13f3691437,0x60000b0136e83a3778a1cc2dd25833a71d37281561a3c58599435,0xa000036dd000d90d775f4c3074a9cd14f296c73f4a18d9037,0x44bc4749c07,0x11a9d3086007,0x28000a480a99d8dbfc0dc36ab0074488dab1d0fdd33abd179e2a7103c205839,0x106198fb3a407,0x80040120200a15c18084158065b082ef0bc7d8621e7bc11fbdb5863ddef2511f6dac3a734b924d50cb09fd9c62b8a91ffd0d5aa71670e2faad20b0fc3cda920bed3d9589875e290728b3039928083f7772759a817a4fbc6a6932014c5,0x100a0c252db0d7bb32b37b5373a911286d81f,0x9042ef042015abde5fd8d4737ab2906571541ec7385220f385437,0x156e4539c07,0x922fa49807,0x10040098980d6ac048172a6f70c9b41d6bbdbee4e29f353db58523632cba5570e4ea6121db5cb25d8b713371690ee88707288420d085,0xa006b300ef983905fcfbbd2d3110141f,0x528ba49807,0x853699e1c07,0x180006977b82c6efc9c8fe15543cd981eea62ab161e3c58999437,0x10006c160fec4c141b00858f06661fef6d308a12c81f9e205d446868cc6339837,0x136ef539c07,0x1008002228455c0956b1020736ea1554b0a56dfbbe9cc1c7f7c35d1b859863b5c7f669712ea5ccc92c627499dfb06a7f2e94e0858c85085,0x144c252db5ee8732b37b5373a911286d81f,0xd8087e010c1b83ed03c19980aeb6c1440e19e1860e378acadd0c2d3381837,0x52811f5807,0x9005de0c2015abde5f9a8e6f5652146571541ec7385220f385437,0x144c262db0178732b3d4c373a911286d81f,0,0,0,0,0x1282348146c80aee4dc85b99ba7f7d560af67c569e7b142f,0,0,0,0,0,0x124000087750d1fbbfc2cc79414d66ca2c15d1ed40c3141bfaaa1439]
private def p19 : Array ℕ := #[0,0x14011074701b0da495a5702ece778b0626181f,0,0,0x2802c880dda02f7be073c817a2c9c20b73541c9381cd283d7291439,0,0,0,0,0,0,0,0,0,0,0x80b01b4d507ab6fd6b4861f75c901376da8d5d8b12491b9a5437,0,0x141b6c11b42770dce4143dad84c1a37581f,0,0,0x14002b9df5ad2acaa645d243ea06912181f,0,0x86a156005,0,0x158019024fbd14fa489b9258388bb947305359cb947f78a3d650ad43b,0x10154d50791bf10493ba583db9bdfea5818bb1f8d7478f3182f,0x144220d7b0be450da11a1183dba665c0f6e0aaa590408bbd182f,0,0,0,0,0,0,0,0x1400048181201efb4315b8f47c204c96af12fe2e41b964183d6207552543b,0,0,0,0,0,0x6800a36f0281086f7e49209960f5d8bd0a2da02e17f6c45ab248d439,0,0,0x36a0140290e863ec429e62c44de6c7f6393106cde396a4f27547d437,0x14002274701b0da564a5702ec2778b0626181f,0x183a0d25f6c2ea05ff42f9a0399a2181d,0x32eb9ed807,0x881cc1df564c277bf58b1c1d627983181f,0x41706e0896a5b0b5ba25ffca94a0c8d81d,0,0,0x1a08015aa500221db7dc7ac94c672829b7ec7298b720c5037,0,0,0,0x20000002a1593bd102f7f67ab11d18addd47f48a2d337314876af59d439,0,0,0,0x12000380ed9924f7e4dfb15a8c3b66a470e8ddfee2cb49ac40d437,0,0,0x805202773bb7f301743bd9b3727cb2c91e8281f7bb6b50409831,0,0,0,0,0,0,0,0,0,0x805600abb621af7f655c051047f7472ce6dfbb1c5cb4e905101439,0,0x300d810ddc85a7bde6f3ea67bcbcd9b93904ca0effb832d238d439,0x14ee93f5c07,0,0,0x14002577f5ad29157d243eb181a5112181f,0]
private def p20 : Array ℕ := #[0,0,0xa041604af7ee0f30c0e2798ac71751593fc8a0e2dda6a398ae2ad43b,0,0,0,0x1a81d5b008254e9df76d99881ecdea7576ed7145143bfed9690d439,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xb6e0a66ea069bbc4b3471aacff51d47f14597e06d69101435,0,0,0,0,0,0,0,0x528f949807,0,0,0,0x154545e1c07,0,0x50055013ef6026f66ec0efefbd9c1cd583d5eefda0d61cb585437,0x29201003b022defdc81d0fa05a9c7d5876f60b1230d42d,0x9000150a68006508c00002301000528001614c00002ebb024359e94e15001ee9b7b10dc257a39d28e9b28efd9ddde418a59b6b70ce9fb06e1405e2394be58bf83e595d885d7bfb6e61829d0441ea443a1732b718c410c1977033329941ee60843db7e1f5970ceacc6a590c2df6eb2e5084c81111,0xa22a351807,0x5205b0c29ecda13b36e364ab59916af7b64ed362e41788e6261eea8f741d1420bf72f17b983d481459,0x1122217bf0164422671256e0f48541f,0,0,0,0,0,0x109122da071ec04dafb8d39a8b2bed27fc7ee8c3a45db2d00eb95439,0,0x10008df7f3fac3fdbd82c5a4b30d41f,0xa0220508afae2ff037d30fe41423b0b1d1c3d307c743fef6b285920d837,0x9a09405,0,0,0,0,0,0x36006a0837b2416ff0b1d65170315ff8815a62651cb289431,0,0,0,0,0,0x2c00540200a7b50126431e8800a00100018f62012829dad0028367b6ca01ae09b100540345206a6e35da4802f38e7dd2b410d46dde3950a79dffb6fb0617d9561ffb7340eb4c72ea2e56ca506e5ea3b538a0878aa1965f16c8e841f5000c9d49fb9d9c603d2d29fe42eb10854e4032e887e42e61d8843cc861f53f686eaeb25084c81137,0x5296010626d5a54816a6b6a540151cba634684952c8e6b7537963a3c55a1696e64b9ab950986de568a6f06dd4bb173b1516ea9a78c6a19089,0x41ca30da449aff0200447bfb501681be5efc32a6ee031f7fc77b249b482d26a75c0e8629f37acdd493c7f8ef370d569391cca0870f39af5675ac20c1fe3577b4e44159ad1b169288159c541ffb7865ab3941e41854c1,0,0,0,0,0x154595e5c07,0x166e9289c07,0x280000291f713757cc4edfd97aa865607fc2db6867ff3a8b1fb8d2fae901839,0,0,0x922506005,0]
private def p21 : Array ℕ := #[0xd401b6049ddb4692bc06bcd1957e0de7503a30dfd3160fdbc848143b,0x8000a5080412dedde09672c293e7ee6329883cc502f,0,0,0x145002432659209b543bd5d305249440e6047ff10f5438e9431,0,0,0x8302a2ddb56ab4e60516d31e36eda01b1c7dea3f3c380aaba45833,0,0,0,0x584240282d175071b7ae6c6c46e58393c9d90125e24989248da5437,0,0,0xce82a2405,0,0,0,0,0,0,0x528d049807,0,0,0,0,0x8536453dc07,0,0x2d002800a103b4415dd580bff6cc11da228bfc77472d25101431,0,0,0x22c1f549c07,0,0,0,0,0x8536453dc07,0,0x188914049f43bfd536e284a9e34fac7550f4f4b06f8981982d,0x600283dc118f83d09f695c37cce41643ba45821,0x1645948dc07,0x156e9739c07,0x40014a5ff482662084e78caa6d03c90581f,0x853695e9c07,0,0,0,0,0x1802800018ddb42976fbcdfb5e2505cc5bbbbc597fb70c5186a6839143b,0,0x4080037ff5612c1ffbbec8985922c60d81f,0x30280291ef409afdc26bd12a64f5d4ced2a94195f40ef7feec5920d835,0x48d9ce005,0,0,0,0,0xa34582005,0x10054105003f6f09536afd863cc2f36a0a1f3bfcc57ca77521a81437,0,0x800a028c148177bfe5a838833b41268f069cb35e9128942f,0,0x3580028864251440afbf008dd198e540bc01f60fbb2ffdb61ed590d439,0,0,0x4080037ff5612c1ffbbec8985922c60d81f,0x110208154a7b5d3f4b1d2cef2878f2af6c743d1d3bed9523feec5920d837,0x148bcdc05,0,0,0,0,0x808cb8ca2a6433ca87d78ac1fd5a87a7695149f358799c5e2a8e5439,0,0,0,0,0x154595e5c07,0x4004a00255202bd6fbe203d9f4ce5558ded25206606a4e582f1495439,0]
private def p22 : Array ℕ := #[0,0,0,0x200222dd802a0614a2cadc3591351ec93f52cf966b8ab07fd7ef32a80543b,0,0x12a9d052a007,0,0,0x12aa4612a007,0x300004834c6c295dbfc9870c1bb72f72b3bc25ca9898a77707ad437,0x92383129c07,0xa400008dc00eee3a24f03db7ddd245ba4bb7039592480dbc17695437,0xa8382461c07,0x16f7000013ddc11aa1d23fec47f6ab7f8307f67f71687375a2d437,0x2a188e85c07,0x20580540d80821beffaa493d3d7b3583d40c4c51ac5f77283d6418943b,0x29188fe1c07,0,0,0,0,0,0,0,0,0,0,0,0xa001180bb9c84f7c0ecf555ee06d599482d73585aa2f105433,0,0,0,0,0,0,0x208057bfbdc4254b641b2924ff3786841bb4e566ab3c60d435,0,0,0,0,0,0,0xa6800088eee70277a0fdaaab16513ed0f3766903cc314f185435,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def p23 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0x4a8a659807,0,0,0,0,0,0,0x4180507707d26f240c42799c37dce4eb17d1236a7c5342d82d,0x14ade802f702023846fed1c1dfd1cb60f1a946264a2eb48f5433,0x12276802dfa40040973e4c1e039ae0e36f36b0809583c715431,0,0,0,0,0,0,0,0,0,0,0,0,0x22ea4d59c07,0x296a8e99c07,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x505506005,0,0x2140c2dc10b74025840ee51b8decc9a2ea3f8a2dca2d42d,0x4004a2523077ff27d09ea9bd6ba47c500eb4bab5d12c50982d,0x922faed807,0x115bd0a17b93200046da383bfa396d77078d4a313270a2a75433,0x8a3274d807,0xa0ed00adf080610961e83c0735f00e36f36b08d7871c715431,0x2428109168aba013da2d03b838994595859dc0e9dd2ce6889433,0x50bd314dc07,0x3b420384210c27be0f01cd76b58071c3cc73da72eb1289431,0,0,0x210086f7ec11cbbc6441d5a24fe7116a3766f7958a142f,0,0,0,0,0,0,0,0,0x10cc010103b411d6fb20f7ac2b56245bb6f795045d741542f,0,0,0,0,0]
private def p24 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0xb4012081b0729760c26cd0e20b9f9b9cb13502e9d881396e40bad437,0x10cb6a14e007,0x28106c10af79c1559261d750a40dbdcc3779acda410f95715435,0,0,0,0,0,0,0,0,0,0,0x4a5a0090a177dc1e0542cc0e4a82a81fb515ff9140ad367b959ad439,0x42bc514dc07,0x200026c124801bdc585590fdadd6a50e2ccf75a3dd684de795715435,0,0,0,0,0,0x22c14d59c07,0x132a5045e007,0,0,0,0,0,0,0,0,0,0,0,0x22c24d55c07,0,0,0,0,0,0,0x34422f19c07,0,0,0,0x11dff9c05,0,0,0,0,0,0,0,0x80019bc0f87a17f55d51e75544c23a95e715e67610f8de78aa440f05837,0x5bdc00010ef708551bc1ff68d7b57d6793dc69b759ebb5505435,0x8a3274d807,0x102da000219eee0894a3f8356b9ce6bd8a4e39bcdcdfc715431,0x5bdc00000d8516ef1bc1ff68d7b57dcacf4ded4be9ab95505435,0xa626f54e007,0x5610140050a3b77c7fd5a8f372767f2d5316937778b515431,0xc80521907bc3c000277c4ecefc051cbfc6a2d3792d56b3b9c2a0f20543b,0,0,0,0,0,0,0,0,0]
private def p25 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x202008800ef85e288036e647c1fe36d3890717b4c40fe6903817595437,0x10cb6a14e007,0x28008106fbf880ee805228db040ffb8f6e6f6accc4b3dab31453e55439,0,0,0,0,0,0,0,0,0,0,0x4006401b03b8ac3bdf620feab361f7795a4dd7bda8d262ca26e0f68543d,0x42bc514dc07,0xc0021b23b43f753532908dfeb6520706df3ab7da590e37ef3bbb3f1505839,0,0,0,0,0,0,0,0,0x8a2e84d807,0,0x30c4a0dc4e8cff9c1fd6c1cce24399d0231688c4f1bfef6b1648d0d837,0x10685800707d83ffd211f837b938be2fb17d023edbfeeeb205d64850d837,0x32a08a95435dab7d11c7c84faf08ffd449664ebbbedf91433,0x1aac00250842315854cd62bfda287092284a92a9ba99531605d433,0x3a0c1a9360e8cffa1578c48a005c41e24399f07c7db2a7bb120d833,0xc0143560bc3d83f9dec578997333c6be17d85b17c8136d7feec5920d837,0xc0c148f68768bff95fc7c697a240e0799c1c111fff8e03bb244850d837,0xf700c6c184fd934c2248dfd9b890e67c079fbd6c48c0d82d,0x366029400d022de8056dab20a2820712c243a1461fca0f6f276c90d439,0xc180c1e7a3b83fb03cb1813beb18285f6164317c8fbbdbfeec5920d837,0x10cb7e94a007,0x4293f549c07,0x300000c663bdadfbfa0524b9703ad23f6d07ef3830f7558bd7ac4588309443,0x474001029d92606a067b0041a11215ad4c01a06ce9a059fdcc90608bbbfd810cb5a1b7b032642ed73ef285a568f67bbfbdb6628c8e61ea43bf6852bcae1da62e060e9572872c6044195cca866063db4ff6a5d90ca1d686e641c3b6bfb661d95085523d9b59b0f7b7fa150195c1f53935532c2ea1d4c87d0c5f971914a54f5d07a3aea72e5950c8410c81165,0xa0b06cf4df321d06754ae95c5b9c4501c2e6757ebac2c28161ae85891839,0x506177ba18243c0a003b94923c28da8bc3fe82feaaab26247a8a9437,0x4293a349c07,0x10cba9df2007,0x380030e83fed21c50f0a07ffbb294830181f,0x296a8745c07,0x3a0030583b3c683fa9806fed22a15a240ae67db5b6c691c7feec5920d837,0x42bc51f1c07,0x305001fbc2a6ebcca0daa9e74f381d749a519ac67472a64fae15833,0,0,0,0,0,0,0,0x90010037b006fbfedada2ceda23b5161fd5ea17b1683d8b305437,0,0,0,0,0,0,0,0]
private def p26 : Array ℕ := #[0,0x24001b040ed46876fe49c54837e82b2f2889d9661243da5431,0,0x2110ad6806fdfd28a196033e8ab5876f73162c48c5189433,0x201400a0b135006efb40ef32ba246871d501a72ef128942d,0x200030b4d0a2c047d76d881fd0ac64627fb7ee441798a1f1503b,0x4d4002039b55432bf61213ee501d,0x4d4002039b55432bf61213ee501d,0,0,0x1000854fff64bfb2edcdfae71c2c7dd4502070f6d05f712182f,0,0,0,0,0,0x206c1401286e8056eddca496a241b699d88e9d045d741542f,0,0,0x505441954236efe553535328ea375bbdc2024e5eee9289433,0,0,0,0,0,0,0x148dae3c04a92dd3b495270d13ddd43981f,0,0,0,0,0,0,0,0x1201241505315684dce1020407061c9aadec347b3eb11791431,0,0,0x4a5948fa0f19c0dfb5878a7db1d503d181f,0,0x20224f7fad928140a143f7ac6171a4581f,0,0xe000486c909b2c0b5eacdb93aea170a1721338e28e1034de1433,0,0,0,0,0,0,0,0,0,0x14b0240066a30004b3ae1bf696f1b8f57a39b07f0e18d033,0,0,0,0x2f000177d7df2b9cfcd204a247db2581d,0x1401583857b086b7f54b3e29830839cdde7395fbc0bdb8311435,0x4d4002039b55432bf61213ee501d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x11a0020593000029bb6fc61bb89970c3b4c6a07dea2619085039]
private def p27 : Array ℕ := #[0,0,0x2020bba1dc8ffa08e10995c7c2e794ce1738cc9a7ff6cadd5d4183d1837,0,0,0x81095ddf950e475147a8879a8a941f,0,0,0,0,0,0,0,0,0,0x154595e5c07,0,0,0,0,0,0,0,0x10401b60560816defc7e66a2bab8437258777585eb48b06101435,0,0,0,0,0,0,0,0,0x22c1f549c07,0,0,0,0,0x8536453dc07,0,0x200204d583bffe431a3c6c85c07f4b07bd2fb6c89848b1840d831,0x20144051185db8226e924e5a48bcc59141e4f2f50f76c90d431,0x600283dc118f83d09f695c37cce41643ba45821,0x1645948dc07,0x528d0ed807,0x400216f002d914af7354d47f5eb343a7ed04f26e3b7311228d435,0x853695e9c07,0x183bc0040058000dbff5c94830a9a1a6454299dd73cefeeadad551344409837,0x156e9739c07,0x3dd308012a14457bdde458b93cea325ff05873cd1db98890d435,0,0,0,0,0x320094949200f7bd256071aada4e167745876f60b1230d431,0x240000977b9a0b7705ec5e481cdcd379c9a4ff5a8b349f691435,0,0,0,0,0,0,0x12426c510fb0efd0c61f920ef781b1bcca04c9dcbecd23691f35833,0,0,0x29105f610aeb42124919dbdc51c4a158e648404e6e00d1431,0x10a005002d1617bdfc7aaf3737391376ed1a80d9ed27f0d311435,0x148bcdc05,0,0,0,0,0x450033002908b7bfac3c81de393583740edec5e24618942f,0,0,0,0x154595e5c07,0,0,0,0x1400602a24bdfbf376aced17926dcd41ed5734a4ff9ac291435]
private def p28 : Array ℕ := #[0,0x12a9d052a007,0x120455c00a085bde4d8666b74205073b71f15517cf60542f,0,0x61760c16a14b77ed158705e560ffeb557026da7ab89e615435,0,0,0,0,0,0x124b001710ed760cace3d2e6a07af586ac48b7707ae075240eb95439,0,0,0x8a188a005,0,0,0,0,0,0,0,0x30eb314dc07,0,0xa17d82005,0,0,0,0x4a8a659807,0,0,0,0x10000000f8361b57843bcfff06561fc6b15f41bd878d38dafb7ef8902e81715839,0x922ba59807,0,0,0x100003004521775e40ef99649f99b1487dc376ce490f34611bf4902e81715837,0x49ac451df51c0f9172077e209c01f7dc376d73911404c070bbb120d837,0,0,0,0,0x1a910bbba115bc428c7387b301d68f97a39bc1c5ba411433,0,0x12db35c05,0,0x9a8d405,0,0,0,0x9e955c05,0,0,0,0,0,0x12a9d052a007,0x4204a11b0562fbfc686c636faac1ca9c93f31550bd69bd86185439,0,0x50e32c11c07,0x1295059d6007,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def p29 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x8aa31a005,0x114b52e92007,0x48e3b6005,0xc34816005,0x124b6ee96007,0x2520180256811befca49676bad33a3a15e38c18936907181433,0x2519ec95c07,0x2a1e346805,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x2f82001fbec0906cee74a17e99e68f309f75c668ef4519582d,0,0,0,0,0x50deea005,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def p30 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0x1ac015b02b000aa38266085d223f222df6ac40bd17352a1982038bea259a943d,0,0,0,0,0,0,0x9008fe005,0,0,0,0,0,0,0,0,0,0,0,0,0,0xa33d7a005,0,0,0,0x86d544d807,0x2a531e005,0x42e6ec11c07,0x50e6301dc07,0x41ee0a11c07,0x187e95c1e007,0x497b1e005,0x4807b6406c66524202d39be5eb30941f,0x62667929c07,0x160d9026f7b55e347aa1790f0f199a2181f,0x41eea429c07,0x1295c65de007,0x1157dd812007,0x6869cc61c07,0x90b6f6005,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xa138d93dc07,0,0x8ecb3a9a007,0,0,0x108428104f0636ba44a9a802cb1493179399f1e83d42b,0,0,0,0,0,0,0]
private def p31 : Array ℕ := #[0,0x400a001633dad64df87889b7d5be4e2b772ba2f472e4966050c9fc91720d3903ee6602828fe35a2c40de282b30385469,0,0,0,0x208804cfae9f7f8b290ea87bce148ae1e71a0bce8f383c6695a21835,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xa438c715c07,0,0,0,0,0,0,0,0,0,0,0x126a7b33e007,0,0,0,0x11551ec22007,0,0,0,0,0x41ec0a11c07,0x83ec709807,0x23419c99c07,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x80001328876211a110bdb5aeb4774c4c2f37b13be185ef0a306a8fe3592850959385447,0,0,0]
private def p32 : Array ℕ := #[0x410882a101deb31159d86f792057351fce28b6e5cc8c2fc19433,0,0,0,0,0,0,0,0x6269cdf1c07,0xa34a2a005,0x22723b41e007,0x10a801ba0456281cda8fe28b78f5f3141f,0x1112808dac1d7aedb77e8a2d35504bcd7f636fb98a0dd585e2c1943b,0x15042d401b6d21b1b9013778e26d2141f,0x22b2065de007,0x1257f9b3e007,0xc1d7305807,0x9ce71e405,0x21100374186a79260ce9c74e4de336941f,0x12da3ba405,0x490534a805,0x108801241eedcb1a97b24d9268c30bab1e69669d4c365a3b1d435,0x124106006007,0x44edf3edc07,0x1457e2806007,0x14eedd6405,0,0,0,0,0,0,0,0,0,0xa00022000094030543854fb86fec3bfc1611b71f30163328b899eb1a14037b1e34a13ac69141ca981848617df0b284f2baa789e489ee369867,0x184a80692007,0,0,0,0,0,0,0,0x17f01877208cb360fcdaa6964c134985a238c5f48ddb50698b913821837,0,0,0,0,0,0x1e0000b19d40141b80a5020d83122ad759b52d4dbfe6b40263ebef9b69cd0a24ea894e6b87e8c1627790d67b9f2382601a62a1e2f63850b6ccca31fe6a86b135406a4b8aa93c101887,0,0,0,0,0,0,0,0,0x10172a9ad8b95546189e14b8801aa3f7fedb884717c83a7e5a31833,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x101b0d0a3a82876195d06ecbb4d6e5c91a808a1460f4fc2e5433,0,0,0,0,0]
private def p33 : Array ℕ := #[0,0,0x118c11c05,0,0,0,0,0,0x50dda2005,0,0,0,0,0,0,0,0,0,0x600336c0232a80a098a00db48ad016c12110505764e4ac25f8e2ca81dcbb70f93a5971773aacbd28f10f8a19ca9880506d,0,0,0,0,0,0x31eb811807,0x14f4d405,0x408000341044008340b86055f11e15ffda97fff751fee5fd4c2dc4cee9858d73ca8ad27d9afe46d53034b3a8405813a9564d240f30a1c1f9ac5e2bed6baa89e285b6163cd1c6a9a071373c6692375a4d89b,0x2fc90a44bf5006c2f6b919502dbd4ea26f37ebea60606f4a896fa5835,0x60db0985480b2546592560e8af43516d2404e3958d337dc60d435,0x144ab6292007,0x92337fd807,0x453c93e1c07,0,0,0,0,0,0,0,0,0,0x222c95c05,0,0,0,0,0,0,0,0,0,0xb8c0cdb95f782800b9715f5b4ad40ab65b30680391b69033bcb18fb29839,0,0,0,0,0,0,0,0,0,0x305c0001400000fa17c4465a884f61be0b15ef8cffa44981f44cfb2c63248e80c985d627b9d83d0d2752b161eee485a602caf638a150bc2236da5a040ff2c563534b8a903c101885,0,0,0,0x3e14c1c409c720aeb6a929447bb7e6931051fed26513c179022812607cc8feee22a4f387d44654eb37376d5187b959d46b,0,0,0,0x282e7dc05,0,0,0,0,0,0,0,0,0,0]
private def p34 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x3031791407,0x80b613185f5dd5c64a20ec519653ddb4aea34205380e1b991af4f0d837,0x2626ebe1a007,0x42bd9dfdc07,0xc82c93d807,0,0,0,0x12c52ea405,0,0xa15d7a005,0,0,0,0,0,0x279a96005,0,0,0,0,0,0,0,0,0,0,0x53691805,0,0]
private def p35 : Array ℕ := #[0,0,0x895fb6005,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x16009f51b8b9a86df488e2f98860dd6981f,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def p36 : Array ℕ := #[0,0,0,0,0,0,0,0x279152005,0x148bcdc05,0,0,0,0xdc800406efc6cd4467520eb817a1541f,0,0,0,0,0,0,0,0,0,0xa0a16c046ac216ec1d056eba85b4047cac4e4615f78542f,0,0,0,0,0xd8085100188cfbfe9911a5a4b1040eeffbc315693d47185433,0x6d8020c0b370a05c9c76124c3ee941d,0,0,0,0,0,0,0,0,0,0,0x80077277e7c5f2369a438f243c6681a21821,0,0,0,0,0,0,0,0x59a000015700001b7b7da5342e243e4bce06a5da83ea041037,0,0x20b4222ee14677f53b049b84f360c4e590777fdb2d250d433,0x5a007743802d8bcede9472ed841541d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def p37 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x58000106211ac08ef7fbd491d3cb6c40ff46a48072500dde49281437,0,0,0,0,0,0,0,0,0,0,0x48117808dd00777f53e3f659c6a5ab820cde314506d66c838d437,0,0,0,0,0,0,0,0,0,0,0,0x4384b09807,0,0,0,0,0,0,0,0,0xaac8fdda007,0,0,0,0,0,0,0,0,0,0,0]
private def p38 : Array ℕ := #[0,0,0,0,0,0,0,0,0x800156883b79a2c430531a61b43ec541f,0,0,0,0,0,0,0,0,0,0,0,0,0,0xe768040132b687d0615a3300dd01f,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x2000801c3de854777f53eeddaa285158c39ba374783ee35ecf315439,0,0,0,0,0,0,0,0,0,0x11c4aa2dc07,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x4380006876f4f9c974e5860687dbc541f]
private def p39 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x1ddc000116ae58a05166c77b1801dd41f,0,0,0,0,0,0,0,0,0,0,0x2b014ba045a0615828acdb92c9b6f9e4af6df259c942bf775a29481439,0,0,0,0,0,0,0,0,0,0,0x3000ecbde0454086dd62ef27350a0f6132730dc5d45cf1c4da419439,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def p40 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x3800ee7a8667ac0d1609c76dbf0a5280f9a9c1f,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x118c11c05,0,0,0]
private def p41 : Array ℕ := #[0x100b480ddec6f895ea41e702f551541f,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x44dc12005,0,0,0x46c41e005,0,0,0,0xd880a102dfe7d4c3d4680f3af551541f,0,0x4ac5e2005,0,0,0,0,0,0,0,0,0,0x8c00040815d78a8eef86287cc3cc4cd6eef511e8b62866d5730a20543b,0x2a5600103ad5cc6a1917e8c586a1021,0,0,0,0,0,0x200006dc57bc6ef4890244bba6036deee485b5c4cc9c88e16baad109837,0x5000142bb3216fdfbfaad8678522d58a11e517589ad41e45ea10543b,0x2000088af7d3a8c0fd387102c2579b1d81d,0,0,0,0,0x80c01b5805ad2770e4348d07a21f691d16e28a619c1f693f58929439,0,0,0,0,0,0,0x81b81177e9912ee95e494f283c6685a21821,0xd820bf59150ec6b803bd225d22f9f7b95821,0,0,0,0x6383d805,0xa802800bb006fdfe035d835c542c4de3ce22e51b5483d48285437,0,0,0,0,0xc1e7229807,0x2b40000aeeee0000a9afbdd5812a4adcec425c9b6781e95037,0,0x1b740014900436ee30d47ac3351185b9f71459b43c51142f,0x8040041f6f6049371c82817dbc9d41d,0x183085002002eeb7114fab9a7bd5c029215d69c901b8a21e26d433,0,0,0,0x484886005,0,0]
private def p42 : Array ℕ := #[0x1472a0a405,0,0,0x479cd805,0,0,0,0,0,0,0,0,0,0,0,0,0,0x361a24210930ddbf1f9b8a6c9a30f6ee32ea8bcc85035,0,0,0,0,0,0,0,0,0x548a8b8f5809,0,0,0,0,0x3000202fcbcfbfe75c503e7c72d382914ad566cc2a447880df78efc769c33,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x50000001304985cad66fc46cded2be9ff6d38bd5128fcb46368b06fa6260601839,0,0,0,0xde800d802f4015406d5266a891c6d0f61373840e3fabcf9fd9c29437,0,0,0,0,0,0,0,0,0,0,0,0]
private def p43 : Array ℕ := #[0,0x41e91611c07,0,0,0,0,0,0,0,0,0x41e91611c07,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x12000514e0002f62559b4c7b43fbb87a79b582726bf93eef6c90d435,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x1262e2b93d809,0,0,0,0,0,0xa002000758c3ac5f3a593deb6bbc64e23ca13fde681be96060182f,0,0,0,0x60020bea3bfc16b0ba85c276cf0fac90040e37bee86065056369833,0,0,0,0x1010cd82deaeb5f96349d235417aa7f69940cb664206c8ca85831,0,0x9e751c05,0,0,0x11dd49c05,0x997f5c05,0,0,0,0,0,0,0x44ede22dc07,0,0]
private def p44 : Array ℕ := #[0,0,0x4384b09807,0,0x44e9ea2dc07,0,0,0,0,0,0,0,0,0x44baec2dc07,0,0,0x48e6de2dc07,0,0,0,0,0,0,0,0,0,0,0,0,0x4047bd4a804376f15d1c810280bbd41f,0,0,0,0,0,0x800501b37de733a4de2a306ea37511581d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x81046f7600dba8607a22dced369a8a275781481949aeb725433,0,0,0,0,0,0,0,0x21045dd818c210db922ddcda6a289d5ea382add10bd18a99433,0,0,0,0,0,0x44ede22dc07,0,0,0,0,0x4384b09807,0,0x11559cf36007]
private def p45 : Array ℕ := #[0,0,0,0,0,0,0x14f0402dc07,0,0,0,0,0,0,0,0,0,0,0,0xc0b7e86e11e3edd6c149d241c074c93dc1d,0,0,0,0,0,0,0,0x7e0007f9ba70db5a5c47ee19ac2c3c5039d01c21,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x156c4000240051826ebc2f9ca172424255b236e8fd085033,0,0,0x14fcd405,0,0,0,0,0,0,0,0x50360815a41bf7e8fe1cf287b452436893fb93128dda49181437,0x1800005b0057a805efef31668e284be64419a89fdc99bb5249185437,0x1543953dc07,0x5884f35807,0x2300000536a04008a9800015a818d00daeec874005ddddb561bef646352fb35369017f0f0fd460ff21fe9acaa94713ecb262d8a4c1079,0x102800ec0169a341635754ad6719b612736f14313f68bf37b1d433,0x102800ec00d34685635754ad6719b24e6de28627fd68bf37b1d433,0x4020164460028d742f5ca9523194e649b7cd2753ddf5e6ae0e3d0faddb5cc1d8992a5d2a187610e7d9db5cbba9150aff68a5d90cc2aba97eff9c7ad76a1941d50aa287c50b1,0x1540119da48a6632cda4ae628b2517717714dfeeabb78d45433,0x22c09f49c07,0x9200614e443b6f411910baf68fddc5d5ec9c11e4ef3779a5433,0x400329204225adfbe4927d707f98045415c49fdc9cc46ed248d437,0x922b849807,0xc01706f0b602cbf91b0f068748efe995679d3b4961e784b2bac2450d837,0x240228056e0f028817bc7a696d8bf5d48167051cf1fcbfb626d2181439,0xb5ac000226d850005ad4fd929b6dc94431fa81cb61a13f5037,0xa6000003000558258a4000ddf72d7a0006bdc2702983af7cba5611b5753515066f2bf71d4c4190e3c27f9973e399487d4dbf70ea876a2550c7d084108f]
private def p46 : Array ℕ := #[0x64418c00c891b5c8067973047ed82887e1bf6483ed97b5b7136a660403faa612ea5d87719505b,0x27002a00af001001b81b79ef4185740177060df9fd65c93a0cf145257b86a47317bcef2938bd404a0c1bfaa15e202833ba1fe91e4fecb566418147b,0x53000a9019b00040000cd40f5ea004a98f5fb00025e9ef77cba56bc014f7287797d2dbf72f590c9059bb2d36e639d50843d503e192feea32ea5887cc841095,0x21d01a00763a036361d8a2a6d3918611014819eb38bf37b49433,0x1155dd7da007,0x2a531e005,0x246721fda007,0x42e6ec11c07,0x60e9cc2dc07,0x41ed0e11c07,0x44edf011c07,0x10d5c2c1e007,0x44e6f81dc07,0x41ed0e11c07,0x80105fa1df9e05ef9c9240994d30b92389821,0x128b7992a007,0x154015007778e4ed1419c93e0a0f3d41f,0x44e9f811c07,0x84b8ed59c07,0x6168cca1c07,0x1155de41a007,0x41e60405c07,0x1157dd812007,0x60edcc1dc07,0x83d4b1d807,0,0,0,0x2417012405,0,0,0,0x8ecb3c12007,0,0,0,0x1841407e85fe544c8af3295324794aee149821,0x4028040d86cd0a8402734ad421a02aead5a8d04ab2db56f9f9d8f6ad70e5b63e787e5b63cb25fa1f0623cba55f9810a5ee5cda5c879b4421d048ae259095,0x808608ada2c99fbd4712087e5e575b301722764d2e2a40f0582f,0x2148df54a007,0,0x145edda405,0,0,0,0,0x285300be2007,0,0,0,0,0x14141fb6893b878d6c8dd303eb4854ad81f,0,0x44e4e411c07,0,0,0,0,0x44e4f815c07,0x307188c1e007,0x11551d81e007,0x1157f141e007,0x10d7c180a007,0,0x44eff009c07,0,0,0,0,0,0x41ed0e11c07,0,0,0,0,0x5869d105c07,0,0,0,0]
private def p47 : Array ℕ := #[0x83f0711807,0x8ecb3c12007,0x88b88a19c07,0xab66f52a007,0,0,0,0,0,0x1841017e45fe544c99f32953247f0aee149821,0x60edce09c07,0x1157df006007,0x408afa2ed43235bfe123d3140d2685f20c07d8df09c6fe17bd01833,0x60eece11c07,0x8082016d8b539f194a79795d6ce871722603654d2e2a40f0582f,0x96c9f54a007,0,0x83cc405807,0,0,0,0x400283ca77623ebced3493b0e3479647981f,0,0,0,0x91f7811807,0,0x646dcdbdc07,0x60edcdf9c07,0x536e4e005,0x1155df1fa007,0x60edcdf9c07,0x4a810dd0057881cd0d47f1458f5f3141f,0x4612c00d4017bf6ef3e740af41be5f6d89e567218142d,0x1a4959880df5f20d2d3b1c63daf8d95a181f,0x11969f1d6007,0x86d5649807,0x98d513d807,0xa20f248dc07,0x21721e41a007,0x1255c5806007,0x6166ca91c07,0x4666e7c9c07,0x44edea1dc07,0x44eeea15c07,0x11569d42e007,0x8aa5d6005,0x4563ea95c07,0x44edf011c07,0x2000143706fcf5b7898f3120907cee061349821,0x22a7fb522007,0x4568f9ddc07,0x60edd159c07,0x60edca19c07,0x15193594da407,0x83f0711807,0x44edea1dc07,0x4667f9cdc07,0x8ab17102e407,0x83f0711807,0x305891007,0x1068311407,0x20e7a941a007,0x2867d7e92007,0x10c101c0a007,0x49108145a007,0x85f1619807,0x516d3291c07,0x14c7fa15c07,0x1128b1d407,0x10b94213da407,0x83d8605807,0x1157ddc0a007,0x44e7e419c07,0x282fa1182e407,0x1298407,0x44e3ec1dc07,0x100a043f7afc3c36731490146105d41f,0,0]
private def p48 : Array ℕ := #[0,0x2152923de007,0x416f9f3da007,0x918144434ec5b05c26c2eece702487db313bb9393db1e49315435,0xc7718296007,0x1157d22a2007,0,0x546f2dbdc07,0,0,0x21529cfda007,0,0,0x41edfc11c07,0,0,0x28063195154b5230d281d1b99a04bfdade694524451739ba5e51437,0,0x2292ae5ce007,0,0xa0e0cc2dc07,0x32c0008177734faf50c5cd3eca4f4941f,0x8f66a1fa007,0,0x1b801a0ef5c5b9c561099a8b06f8981981f,0,0,0xa4d5f95807,0,0x11c6aa01c07,0x3014983bbc5ec2c89037ebe55c6cdcf291f796544a5e6c0d72f1833,0x1068311407,0x91f7811807,0,0,0,0,0x4ba55805,0,0x3a1700192bee1be263fd2367cdcca47f0b58dd64ceb422a57121833,0,0xc0005df633dde8c89a10281adc3440b393be317cf23df36c2d9e415837,0xa860dba1c07,0x516d3291c07,0x626dcfcdc07,0x3050504082f0a800c1706c8d83d6cba89bf7adabddd5d3e54d91ccc2446de074eb55b33282cd92910a867c811de8c8918315a473aaaed8481e39899e2f9de610baa94921c2f3887fac99d6205d4b9c1733766d2c98a5,0x40eefd812007,0x224c6334416c1dcd64f0d181e941beb9b4fa15e2b527ddac5aaa8d43b,0x6e00001001a560f556b0a2dd24b5242c1e866693787b6e62ce0af768243544805443,0x92277ed807,0x6c00502401557be89f4558d1dbbf6544ac7feb49983f9569a716101d06f58506ea08bd57285ab4542db03990d463,0x9000102d8815b5a06d93785c05039c68fa3f6fc0ed48120b81433,0x125305ecd409,0x2452a2be2007,0x11955e5da007,0x2025537fbee41ecf734aef89216523d81f,0x51673295c07,0x14c4f955c07,0,0x127e3b01a007,0,0,0x128c95c05,0x820050044152d856b99a61b2df75f6f79c4aa5a930325e92b5756ad9439,0,0x117e1ce92007,0x346b2dbdc07,0,0,0,0x128c95c05,0,0x34034e9035d88344b1496251cde710de2ea41ce6fa8e6a81433,0,0x1298407,0xa1ee111807,0x42eef011c07,0,0x2101b0a0ef183994f6b099a8b06f8981981f,0]
private def p49 : Array ℕ := #[0,0xa8da0e9807,0xf02003dc19aef7ee94808ae91217cee9ed2e717f3a9e960717b6a05837,0x456de7e1c07,0,0x961d2012007,0x18c74bfdc07,0x2305f89bdf01c7efae1244f04c0235d81f,0x1157dd812007,0x1068311407,0,0,0x8ec3340a007,0,0,0xaac391ca007,0x2616ea7dc07,0x41655f336007,0x125949b3b6407,0x50208142ec2f074dac4b7c20e30487c1741fe7e666725a497fab986a7111147c49e931544d,0x119531f16007,0x1157d22a2007,0x41a5715de007,0x1295509e2007,0x182230c02e407,0x12553a016007,0x1157ddc0a007,0,0xa0b6de19c07,0,0,0x11555d736007,0,0x5336e882e407,0x522474772007,0x4200100bb802f7a24bb2b6c83fc6ded30f9a61f9ec2554d8ece4f6d439,0,0,0x1298407,0xa0917c1ddac76187ffcc5620d24192061821,0x44e3e611c07,0,0x16101d0ef878552e263fda8b06f8981981f,0,0,0x1280b907e007,0,0x11955e5da007,0x11555c812007,0x44ee3e2dc07,0x829524c77a45e4b2ea73051d2c33da8f1880fc73492d3c4fd437,0x80194142fdae77e4d6c6f24eab77d226ce2f9c9fe5b4ae505cea70a05839,0x2000000000036f5005fef7ffddf3504c07872f999638e7cf7adf6b646d6f33040f79bedade7594061440b5d05df6d2e972a4b89863,0x31df611807,0x4666f9e1c07,0x41ed0e11c07,0x60edcc1dc07,0x300141b23f6ddac890176d2ca99eba5c6c2033c8a077899dadf1833,0x42e65019c07,0x4566fb3dc07,0x10d7c180a007,0x44e7e419c07,0,0,0x1000285705fe4b76160a41028efae164913d821,0,0,0,0xa028d40c01210961bdf563f172bb9c9a0e98070e4838e502f0285437,0x20d2bd812007,0x415a5c812007,0x516d3291c07,0x10009a88ae50a55bbdddc0eda1762b383939d4594287bd0756945439,0xa15d7539c07,0x1298407,0xc1f7611807,0x2508cda42007,0xa808877f0fd01f41434aef89214903d81f,0x2a19de81c07,0xa21e26005]
private def p50 : Array ℕ := #[0xc1ef611807,0xc1db32d807,0xc1cf211807,0x136cef39c07,0,0x1298407,0xa62ba012007,0,0xc0046a8039b242ac01adc1985a89fdf313ef2936195661c7b42fc2acd43b,0,0x45664091c07,0,0,0x44edea1dc07,0xd00998132ec51160ab33fafeaeb0a79a4941fb405ec0b8b80015437,0,0x46e020902b6df66f5817ef7db588bd41f,0x41edaa1dc07,0x44e3de005,0x456ff935c07,0xc001a33d0d3c6a814a46fac5122054d9181f,0xb804da224bfbab06c9d25b8175cdb8cf3c375beb8dc302eb328f34c0d839,0x91e4d29807,0xccea0e405,0xa4b19e39a407,0x60edd211c07,0x41edaa1dc07,0x5340e5812407,0x892a529807,0x4a698df1c07,0,0x11c5a611c07,0,0x20083ab9cdc2ed9dee7866d67860a3c91fd4eb985da89a0e78c1833,0,0x42944182a116a113395d4af591ac5ec93f733398f630359c41433,0,0x48e68b4dc07,0,0,0,0x40a0d09d1649ea294e2ff13a3039d469b8bc2447f97513961da0c1833,0x50e82f4dc07,0x50e82f4dc07,0xe0fbcc9807,0x861342005,0x52caf6005,0x4a6cd9f9c07,0x4b3977a9a407,0x4669fdcdc07,0x215c407,0x83ccd1d807,0x4566fc99c07,0x453d3ea1c07,0x1888355407,0x148a525436bb4876ea1b8d3d5edcbbd32234f33359f77fc81645d43b,0xc1a021b3046f95d4368589de74344fa46d81f,0x80008e010b76d02aede12bb8a287ed668aa3cb341f23e90381728d439,0x8635f9edc07,0x85595a005,0x14552229a007,0x8e26980e007,0x22ebf1edc07,0x860b3e005,0x10d76980e007,0x11555ec1e007,0xc6221c2e007,0x4a3b8c8dc07,0xa62392a2007,0x127e3b81e007,0xa0baca005,0xe0fbcc9807,0x23136eeea007,0x84b6fc19c07,0x451441e1c07,0x11555f81e007,0x41e31a2dc07,0x11951f9f2007,0x44edf155c07,0x11c6a40dc07]
private def p51 : Array ℕ := #[0x100da00fb6ff6ab12d5a940080fdd41f,0x6869c9adc07,0x44ede819c07,0x12567b40e007,0x196fdaa1c07,0x1b00005fb8bbea9840fbe88fec8900c0e6e9c1f78d3ace144ae0e36c4d839,0x1254407,0x106838d407,0x1406eb00ae50175601beb1077b280fdff26e925a4f8dc87fd58e1c3be92d8303b9b18148347e158310728c3fa5bfbd618a4da5183c6208147d,0x1504000241f3025e0c077ec0105a0eb8077b80d4da4bb6dcf292aa4408390b72190ff6c08436c5faa2996ea5f95106d,0,0x10a2276c7e407,0x33ac62005,0x284c5408000806481157b81de80376dedd521ca7f7a2865e508ee192597a87b68658b6424f07f5c296191067,0x1800e0b47b7e1dc50450285719eeb9c614e2bce2eaca23ad9585833,0x6800d8307b6ce2eaf172d546240305d421,0x22829dc05,0,0,0x20afc72bda407,0,0,0,0xc1fb415807,0x8636fc85c07,0x2669fdcdc07,0,0x401153c5086a136cbffea4462f18238f9012d474111b87ea89435,0,0x10014c12b4b21455c2b02089c1da4da64405e9909bc4586c3d433,0,0x2ba92e005,0,0x181190a0216ecc06f7c93ba2e28fff9a84507e59a45876f60b1230d43b,0x80000000074f711831053a14000a7d954d8901afde810103b7b8082887bbf7f1084ae61a61d68687cfea19c60ba61d51944a63dfa1df73a10c841950c3b3b276dd4c3d0b4a6f72eb72990c8410c8410bf,0x1004a90fe70f9eb852eb5dc9a38a10810278c6d33c503fad9549833,0,0x11955d122007,0x94a15e005d4017900df7003dfd2426c037eae8337c72546ebca053c13b39880fd65a62d548c062081459,0x22829dc05,0x50050080651f400196b6c2e3e300df6590375dac6ff2098d037,0x92b12982e407,0x8ecf342e007,0x44011a0d050a82cd744874d529841c6b0740d59a32a28095431,0x9224eed807,0x288d0ccc53b06dbf0841d3e0fb166ec5c68767f2700785433,0x1580140dc5a6a75703bc7fb363b44941f,0x41e8fdedc07,0,0x154642a1c07,0x32f462005,0,0x9829039807,0x45659139c07,0,0,0x4013223b880bed75d125a72dcf37c83d5b596ad1a89c35d62e905ecec48a7f51b31893b04bba39772ecd538b59a5d671209471,0x90b862005,0,0x2499e9f9c07,0x44edef59c07,0x1257fb7da007,0x20dad9007,0x44eeed59c07,0xa800010fef669006d4735490148105d421,0xc1db32d807,0,0x976fbdf2007,0x48e38b59c07,0,0x10d59ec12007,0x302e691407,0,0x12ed9bedc07,0,0x85dd62d807,0x60edd211c07,0,0x41e71411c07,0xe0e854281ee1aeffc6ce2c8a805f93ecfbb5d596410a1e6d334d833]
private def p52 : Array ℕ := #[0x10d50342e007,0x516681e5c07,0x42e99c35c07,0x44ede819c07,0x48e7dff1c07,0x4a6d8fddc07,0x10fe1f00e007,0,0x91102c9dc07,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x83647b2585a3318e9f284c1fca3416181f,0,0,0,0,0,0,0,0x83647b2585a3318e9f284c1fca3416181f,0,0,0,0,0,0,0,0,0,0x15449499c07,0,0,0,0,0,0,0,0x128040306a456dbde3d77cd2588dd8664b071578e2a49b48081437,0x51121e8e2e092289960f60ff138378a2a99ab51f93540ba9433,0,0,0,0,0,0,0xa835765dc07]
private def p53 : Array ℕ := #[0xa835245dc07,0,0,0x12804031cd48a9bde3d774d249a6b11bb0cc9678e2a49b48081437,0x8066e8e0544208929ef4fabb4c900c7da479aac0d4ed53bfb61ed250d43d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x14e55405,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x49128899c07,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x15444299c07,0,0,0]
private def p54 : Array ℕ := #[0,0,0,0,0,0,0,0x5010208ef2164f7f684faaf0738e51b9e62777a62e51189433,0,0,0,0x6c2de00352bf2c389aaa63bf9563301e97e6f7bb294830182f,0x2400008b4c6c77df05ef0e9e91441d774de3dc60c36a4838d435,0x9808020f748657b83f7c02b480d8b3e82d3763b7311228d433,0,0,0,0,0,0,0xc00c16f68fdda2d0b8da73607174e234968f7beb4cb1d222f93ef4d837,0,0,0,0x200028001253bc430f79bb4b014ebc1ce394653137a62e51189433,0x200028001253dfa430d9bb4b014ebc1cbe38e518a653136c90d433,0,0,0,0x6c178215a53f2c389a3bf95633522ec07a769bbb294830182f,0x2317ec99c07,0x4087a17f6edeaa441e00e2ea973c50581f,0x20004c100027ba1317be81fbc5d5a406c59f5869a3b7311228d433,0x2836042d25cf9940ab65613c4e2d81bd819821,0x4a02480aab0077df05f9f3764eac0fdc59e3dc60c36a4838d435,0x20082400004f761317be840bbab480d8b3f75869a3b7311228d433,0,0,0x23a87ec1cab6c2c84c697db200db21d81f,0,0,0,0x400a1bb13fdc79e51a309f27c9da6af7dab91c38d0bcef35532401d837,0x2ce2691807,0,0x922b849807,0,0,0,0x6b421204962886e181ba5845081bd6415dc305dd8a07eff057ea40d0f40cc9a99f97f962c9dea92fad3656e56fd9ee57d250db51ce03dcbb142d5998311a38fea69b7ac3169945e31014a1,0x513b2fd9c07,0x800000072f7a10d771a40e2f5603cd587d63378ed8890d42f,0,0,0,0x67014ee800880040bbe202d004e300800d8409018fdff18b5959378a99ee6770df07d2862d549c5249ae0bc90a49f8d990e8fa83ed670b4d6938c1e410147d,0,0x1e50a075143ad45b69d960f6186b668ffee72626ef2229491d4ca4840e5838a0e2e4f2944f,0x800181b40c57d803681a3785cdcfbec53075329ede81af6efbf2769353ad4453cdeca434938a919bbaff86b363bf0f35cdeaae307b57e41cc2ad11fab2f5323f5613738a9104ece104b64a55840ef1a62e911894bd,0x9228f49807,0x50928149c07,0,0,0,0x88a83f6284df691d92a73be650a1bdad0a0fe51eeca120d82f,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def p55 : Array ℕ := #[0,0x10981ab4a00aa8ad45acdc15b9f2a8c1c3b2f0c8d031,0,0,0x8963ba005,0,0xc61edc813b2c036f33953898b45778b90a0e01ca09ab4b889437,0,0xa4772072dccc989a439c676f87954f941821,0x8000050778332ed2446fe1c6ecea49a59aa4cf72409a6e1c7b0a785439,0,0x54a03ee0036edff3d977214ff23cf07f5a8e191033,0,0,0,0,0,0,0,0,0,0,0x2292c5486007,0,0,0,0x411d31ed0e8cb591303c6ca8809ff78581f,0,0,0,0,0,0x4669edc9c07,0,0,0x836c00f7b450562c9916e1b9c51f9291fb2b0f48142d,0,0,0x8b3f1e005,0,0,0,0,0x982503d807,0,0,0,0,0,0,0,0,0,0x49b7800218afbcf9406cdfe1a4534de66dac50e44185431,0,0,0x154595e9c07,0x68000011713320d4eefddca24f6eb229148fa8f5a2c207a458301437,0,0x82016f000045efbfbb0306e1c723fdb9bc7b8b166d4988189435,0x1bbc0104457dfc4136a2ed511617f87c8b9abd4d05209433,0,0,0x518252005,0x49b7810dec8894f9406cdfe1a4bf59eed075a05be505431,0,0x688a139807,0,0x59400602cc01d00d1d76187f770bf592906e5ffeeb1884d037,0x1e8128022ee0555fd8bcabd3f96983c1eecfb354bd5991431,0x28b1565da007,0x1040016f00577045dba5c306e1c72119de0fb49bfdb78e26d21435,0x31418139c07,0x4405ee42164037bfb00bb183b272227a8977d67f3857a0f605437,0,0,0x10541dd0ca3b551851137f792b090bf29e6fd6255bb02cf2329437,0,0,0]
private def p56 : Array ℕ := #[0,0x14c7ed59c07,0,0x452c800486ebd8a0090a3cc6a0df29d7b0f7b14e928bab29037,0x9a671e405,0,0,0x20143aaa1ab5844b7f1518b444ca438b8bbe9013cbe149f835240d43b,0,0,0,0xe000db286e6ea106ff69b4bb27241c1c9ccce406245753f989bd439,0,0,0,0,0,0,0,0,0,0,0,0,0,0x6050401303dd0233299462bb000937b31679b15800d67b77fb61f52f2749c88b52771203771ea28ff966d6a21062ee6b9bff1496abccfa2f1062bfcb4ce0fdac4e2cbab449baff0a78549f,0,0x5a18005850419c0050f312002041b081bd8683efecd56eeee2c4e2cc81de124b4a2a459a1c25fb7c8c0820e6207f5715dac316aa45e3105471,0x2000776005804d8b682e72d3fa04f55ad233aea14bfde22f715433,0,0x1197f1dda007,0x24e94349c07,0,0,0,0,0x100a77e63d0417e0df0607f701e25751f39db4aa8489caf246dd22fff68896521838df59a2a81eb8ad444f09857,0,0,0,0,0x10000003000a0d100c7b020ac2aaa6164b037ddfbf7ea841f63ed87f6175bf1fad73e845fe52ca0ae1976a0c2e9bb2e907f25d0b5d4c5083,0xd038204dc07,0,0,0,0,0,0,0,0x40000027df65aa1ba5becbda7f560627aa5fef08339ad291433,0x513b2fd9c07,0xabb582405,0x2a408885c07,0,0,0,0x14ef9759c07,0,0,0,0,0,0,0,0,0,0,0,0x240a004a206d9487bdcf1d451fa1ee5ebb94a46b662c2f58c58309439,0x10200686ff35fc07f0b07bbec8984860d81f,0x40016006a0135091df7d3a89a003dc0f11b3843d61e3dab16266209439,0x2aab0100355414df2989984c62a1021,0,0,0,0x1000d0effb8b01f2a88faca913ceefaa7615181fafb1c65091e3cd2d837,0x30304dbca153b8036fab560106b53fd6acddc0bdcda2d39458819143b,0,0x60f6013bc813199423dacd5910f1a1a21821]
private def p57 : Array ℕ := #[0xc5001a17f9e44a9f13f01eefb184860d81f,0,0x209041ba00aea0e39c67663a05f859941f,0x10001b408000efdc1a6ae993e21ef7564f728d20b759bc51d979da31439,0x10c12a14e007,0x8f6ea14e007,0x42944bf9c07,0x2f001d140d83b068c56ca9b6ae144db608f0265db68cc63705cfb95833,0,0x28e80c007b1d01636106c51537b18a30880a40cf38bf37b49433,0,0x20081d6a2088259b7d3f14d8f2adc245c7e3a1902d,0,0x8011dd8101443b76160d350e4eae2bf3a270bd1ec1942d,0,0x42d00006c6dc8df12af055940f9f8a99421,0,0x500b0012003502d77bfb90a6ad4e2847c3ec55e61f62937754401437,0x8088eec08bba44065cb069a872757116240cbd3713942d,0,0x200056050005b75c896e347bf5f508b0f05898ff1404972ce5c525437,0,0x4101403bf0bbdd33da5450f1ee5148f624da88c1d8a1431,0x8000a0200436c99dceb1fab46ac3c162764126a25da49c8b3e29435,0,0,0x40080840076cdbab456ac7247517c07c4c2d,0,0x42ed9a35c07,0,0x117742b0b115543cb03ac8acdc3d41f,0,0,0x41e71a0dc07,0x40003ef50a3772733250270486ea819a7c289e78542d,0x53899805,0xe0e854281ee1aeffc6ce2c8a805f93ecfbb5d596410a1e6d334d833,0x12ba022801764237bc03f6aa5d547853521ddc45893125236f485439,0,0x248085c05,0x609406a428adf7ec1e37292960b979e78c1ec4e2ad5eaf405437,0x505451245ec08ef79af7e6094a156a4a0c1bd0d5893125236f48543b,0x30d301c05,0x44e3f229c07,0x44e7ea29c07,0x8d17b90d1684c5b9fdee2e520dccd6269fcee97399252a005437,0,0xa62b8c36007,0x4050dd28e2da86876473c4dfda2c2cef071504b3e55034b580c5439,0x10d80877c0b8dba27252638b56b07b585e6cc20c039c1d433,0x48e78c35c07,0x6166c695c07,0x636c62005,0x22723b41e007,0x600503b16cb5dff2243a5c6cdce4a2b9ea05e8dad7048bf78aa888f05839,0x30103410cfa76bf6143d02e7e142eba9c081cf58dadf52fae2a88f05837,0x22723a022007,0xe0ef6d5807,0x85d7c09807,0x2618f1d5c07,0x44e6e211c07,0x41e6ad49c07,0x1000000a688828036c2aa0120001b056b7b88618027b81652805018140b6dc0e26504ddc0ac56154884a1e41c99c1dba1b41cc018e8781975db7152e982cba33710ee942852d714e092cc8712ea60e9d3a15dc486a0218812d857106025d0d7,0x60e9ca21c07,0x47368fbda407,0x11579e012007,0x41e91409c07,0x466cf1cdc07,0x1001c0b8a4067a377c2a5d52c99739dd3b4d1ce1281e242cb040e2f89819839,0xb2c39c62007,0x11c5a409c07,0x1269bb7e6007,0x2273da7de007,0x41eea621c07,0x4b3676df6407,0x20f3df02a007,0x12957b5da007,0x626dcfcdc07,0x48ed8e19c07,0x141b88002c36c1826ab65cefd9c36c62f915ef8b0b0ab66f9a0477a2c0ffaa10b83b5b3e550fb5c1c34bce4892447fbaaa10ce35b4b6b586b]
private def p58 : Array ℕ := #[0x18000003a0c1703050dc015663ee330ccc9dd5cfeed6281de83bf81a62fb1dfb82bb142719281e23ea8ef2bec8060f7691344184b8a84ce88f7089ae91228331b2ac6aa58241020617de5c7b55893,0xfa00c13f61d06fd728cc27accd12ba9c3420739274caef003dc5751837,0x804d1880602bb494ade3080cffce7c002f9717e6f0edc01c57aba1439,0x114b52812007,0x1273ef69e007,0x28010f9261a6b7d98de8305da2dd43ee3ee959167d52151febbc76e17aa5201c37,0xb038cef5c07,0x130138c62007,0xa6225012007,0x9229159807,0x83dc811807,0x4741f6de6407,0x287255422007,0x125579c22007,0x44e7ee05c07,0xa0b8ce31c07,0x145557812007,0x44e4e411c07,0x2198ad4dc07,0x47368fb36407,0x4b36765e6407,0x48e88a29c07,0x48ed8f4dc07,0x3073d314e007,0x3073f280e007,0x44e3fc2dc07,0x41eda629c07,0xb00001806c82a7435d3efc6c95facf33a08b03cdca78fb7b9558b2e2487fbbe2f6d785e7183c43cd6d2a9851,0x30305020c160ee0ba8d25f22ed8663eef47fe9181a62ffb01c264a44e0a8959837d2893b806dea05855218404d9214d01e77b6c3f82ba1c142ff3c76b8d17ceaba5444201887,0x17d04306bb84f0b172b5f244d838da713edc6cdcf292bbab75c57de1837,0xa040002800c80aa2f75e58bdbf98bfe468b036b802792054d206f752e2a5e547b2180d6d2287fa6d2baa78de4d855,0x9068eaa18f1dc8a97ad3b7b58660882b52518bd6d494d433,0x15001400deda10fbe681de682fdc38ab3c3c24db16a4c862081437,0xa80ca0815085dfbfc9b33860c903b9e1c3c1ddd9cc35e9228d437,0x541402a0509eb2f7f7c9b325a4a0717bb59a65006dcc5de45185439,0xa235dfe5c07,0xc1db435807,0x2a6b89e5c07,0x21535e3de007,0x5201400773a05ab700bb96a49ff5d6a16ae0e0c9403e517228481437,0x4669f3d1c07,0x141c02b76859ada939b9d07a0aeb0e64a65dd947f8d991433,0x2041480004000008dab001142800019656e026c548a8502889d9a828acdd882a050d0db2c08543a77a4015b6cab6b791dfd21083231a282d4fe7d85a456bfe6bc6e546163c03e669d055a585a208d79bcb5ff2078f341fb6b8a241268f269e8d03,0xdc206d880fbee401174d05845c82c462a45aa1796820736a85437,0x50014024c00a002804a801ef401bbca2445c9545f7647b74f64af75073040b998bb5162531dd52693120ea895907db6247af2f20c5dd9409c53f18b38bd87c8bd8ad0240bf99cb0d497962bd3a5a4111014ad,0x21642080851b232ab2ea3d9adaae0317ab24d9c52b87ff3534101437,0x1b301dc340800dc2d0100ddc31464ca5396e07a17c611cf6936874909d4e8428c63815053]
private def pages : Array (Array ℕ) := #[p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28,p29,p30,p31,p32,p33,p34,p35,p36,p37,p38,p39,p40,p41,p42,p43,p44,p45,p46,p47,p48,p49,p50,p51,p52,p53,p54,p55,p56,p57,p58]
def packet (i : ℕ) : ℕ := ((pages[i/80]?.getD #[])[i%80]?).getD 0
end FiniteModuli.IsolatedField420.RankedRows.ActualData420
end

section
namespace FiniteModuli.IsolatedField420.Unphased
open MaskTree

private structure Alphabet where
  values : Array Nat
  entries : Array Nat

private def read (a : Alphabet) (word : Nat) : Nat × Nat := Id.run do
  let mut code := 0
  let mut rest := word
  for d in [:a.entries.size] do
    let entry := a.entries[d]?.getD 0
    let start := entry%16777216
    let count := (entry/16777216)%16777216
    if start  ≤  code && code < start+count then
      return (a.values[entry/2^48+code-start]?.getD 0,rest)
    code := 2*code+rest%2
    rest := rest/2
  return (0,rest)
private def axes : Alphabet := ⟨#[64,4096,1,257,266240,4160,16385,24640,262144,17039360,4161,16641,266304,1576960,100925440,385,4097,1572928,16777216,16781312,1074003969,1075314689,1090519041,68736253952,413390602240,129,24577,262208,786496,790528,1314816,1314880,1572865,17043456,50331712,67108928,83890176,12352,12481,16448,20544,262209,266241,266305,282688,528384,1331521,17043520,17059904,18354176,67371008,83886144,84152384,102240256,1073741888,1075052545,4294971392,4295229440,6459228224,68719480896,68719738880,270400,286721,524352,528448,532544,786625,798784,1052672,17043521,18092032,33558528,34082816,51118144,51122176,51130432,67375168,84148224,84414464,100667392,100925504,65,321,4289,8193,8257,8513,12289,12353,16769,20801,24961,262145,262529,1052736,16777280,16781376,16781377,17825856,17829888,85197121,85217281,85217601,1073745984,1074003968],#[0,0,16777216,281474993487874,562950003752966,0x5000005000012,0xa00000500002e,0xf00000a000066,7036874619093216,0x250000180001d8,0x3d0000140003e0,0x510000180007e8]⟩
private def masks : Alphabet := ⟨#[0,64,2,32,60,4,40,48,56,68,127,1,8,16,36,55,102,108,112,113,122,125,126,35,44,51,54,124,5,6,9,12,24,28,30,38,53,62,63,72,96,97,106,111,115,120,123,14,15,19,20,22,23,25,27,33,34,42,45,47,49,57,59,61,65,66,69,70,71,82,85,90,93,94,95,99,100,103,104,105,107,116,117,118,119],#[0,16777216,281474976710658,281474993487876,562949953421322,562950003752980,0x500000600002e,0xb00000c000068,6473924548231400,7881299666665946,0x2f0000260003da]⟩
private def tree : Nat → Nat → Trace × Nat
  | 0,w => (.stop,w)
  | n+1,w =>
    let (axis,u) := read axes w
    let (children,v) := read masks u
    let (parts,last) := (List.range 7).foldl (fun (st : List Trace × Nat) i =>
      if children.testBit i then
        let (t,r) := tree n st.2
        (t::st.1,r)
      else (.stop::st.1,st.2)) ([],v)
    (.split axis parts.reverse,last)
private def pg0 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,207821275,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def pg1 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1374,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def pg2 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def pg3 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xefb1d31d005bec6f6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,80632,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def pg4 : Array Nat := #[0,0,0,879609302491,0,0,0,0,0,0,0,0,0,0,16071416,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5487352,0,0,0,0,0,0,0,0,0,0xc5a98d5533b530ba9bb,0,0,0,0,0,0,0,0,6710939,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def pg5 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,15,0,31,0,0,0,0,0,0,0,0,0,15,0,0,0,0,0,0,31,31]
private def pg6 : Array Nat := #[0,0,0,0,0,0,0,15,0,0,0,0,0,0,0,0,15,0,0,31,31,31,15,31,31,31,26,15,31,15,0,0,0,0,31,0,0,0,0,7,7,0,0,0,0,0,31,0,0,0,0,0,31,0,0,0,0,0,0,58,0,58,15,0,0,0,1374,0,0,0,0,0,0,0,0,1374,0,58,31,0]
private def pg7 : Array Nat := #[58,0,0,0,0,0,0,58,0,0,0,0,382,0,0,26,15,31,15,0,0,0,58,0,0,0,0,382,0,0,0,0,0,0,0,58,0,31,31,0,0,58,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,31,0,0]
private def pg8 : Array Nat := #[0,0,0,0,0,0,0,0,31,31,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,31,31,0,0,0,0,0,0,0,0,0,0,0,0,382,0,0,0,0,0,0,0,19806,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def pg9 : Array Nat := #[311,0,0,0,311,58,382,0,26,58,31,31,382,15,31,15,0,31,382,0,7,0,0,0,0,0,0,0,7,7,0,0,0,0,0,31,0,0,0,0,0,0,0,0,0,0,0,0,7,7,0,0,0,0,0,0,382,0,0,0,0,0,382,0,0,0,0,0,0,0,0,0,0,0,31,0,0,0,0,0]
private def pg10 : Array Nat := #[0,0,0,31,0,31,0,31,0,0,0,0,0,0,0,0,0,0,31,0,0,26,31,31,31,0,0,0,0,0,0,31,0,0,0,0,0,0,0,0,0,58,0,31,0,31,0,0,31,0,0,0,0,0,31,0,0,31,31,0,31,0,0,0,0,0,0,0,0,0,0,0,31,0,0,0,0,0,0,382]
private def pg11 : Array Nat := #[0,0,15,15,0,31,0,0,0,0,0,0,31,0,0,0,0,0,19806,0,0,0,0,382,0,0,31,0,0,0,0,0,0,0,31,0,0,382,382,0,0,31,0,0,0,0,0,0,0,0,0,0,73884630340,0,2727025024,1374,0,0,15,0,0,0,15,570,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1]
private def pg12 : Array Nat := #[0,169912,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def pg13 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13748,15,15,0,0,500,0,0,0,58,0,0,0,0,0,0,0,1,0,0,0,0,0,0,1216,0,0,1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,4032,0,0,184,0,0]
private def pg14 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def pg15 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,31,0,0,0,0,15,0]
private def pg16 : Array Nat := #[31,0,0,0,0,0,31,0,0,0,0,0,0,0,0,0,0,0,0,0,0,15,31,0,0,0,0,0,0,0,0,382,0,0,0,31,0,0,31,0,0,0,0,0,31,0,0,0,0,0,0,0,0,0,58,311,0,0,0,0,0,0,0,0,31,0,0,0,0,0,0,0,0,0,31,0,0,0,0,0]
private def pg17 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,58,31,0,58,0,0,58,0,0,0,0,0,0,0x444457fa4888895f49111147491115b4911143e9222228e937c80,0,0,0,0,0,0,0,0,0,31,0,31,0,0,56223,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,31,31,31,0,0,58,31,0,31,0,0,31,0,0,0,0,0,0,0]
private def pg18 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,31,0,31,0,0,0,0,0,0,0,7566368,0,0,0,0,0,0,0,0,0,31,382,31,382,31,31,58,58,58,382,31,382,0,0,382,0,0x296d74b4b6ba7f7daed74b2acb0a59bfdf094b9696d76ba5d7fefa5a5b5d2c2d727fbe9fe00,15,31,0,0,0x4442e1911123c3222217864452e1911dc38f10,26,0,0,382,310008,0,0x4442e1911123c3222217864452e1911dc38f10,15,5444,0,31,15,0,0,0,0,31,0,0,0,0,0,58]
private def pg19 : Array Nat := #[0,15,0,0,58,0,0,0,0,0,0,0,0,0,0,382,0,26,0,0,7,0,0,0,58,31,31,0,0,0,0,0,0,0,58,0,0,0,0,0,382,0,0,27528,15,7,0,15,7,0,0,31,0,0,0,58,0,0,0,31,0,0,13748,0,0,0,0,0,0,0,0,0,570,0,31,0,0,0,7,0]
private def pg20 : Array Nat := #[0,0,58,0,0,0,31,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,570,0,0,0,0,0,0,0,0,0,0,0,0,0,19806,31,0x1554b9f91f0aeaaaa9c9e6814f69a69a3fdbe69a053da69a3fdbea857523ea8bcfd557393c1faaaaa0ff1ebfe3a00,0,0x42ca4442cade8,15,0,0,0,0,0,58,0,15,31,0,0,0,0,0,0,570,0,0,0,0,0,0xaabb71756a2e175458b89e27ffeef90b96aa5916de5aaac5ffe793f4b4b0a5ab9f9e9614b4b27eaa7e7916bf2d2d522cb56a39ff3c2ead45d5576e2e2789eacb17ceef93c60,0x1110b86445cf864453f864452e1911dc38f10,0x5558baaaadc5522ea915658bfeefa5ccf33d2e1c52e970c4cf4ba5e314ba5ccff62974b8626799e974bb473f,0,0,0,0,0,0,58,0,0,0,0]
private def pg21 : Array Nat := #[58,31,0,0,311,0,0,311,0,0,0,382,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,570,0,0,0,0,0,0,0,0,0,31,7,0,0,15,0,0,0,0,0,58,0,15,31,0,0,0,0,0,0,58,0,311,0,382,0,0,15,31,0,0,0,0,0,27528,0,0,0,0,0,311,0]
private def pg22 : Array Nat := #[0,0,0,58,0,0,0,0,0,311,0,382,0,19806,0,311,0,0,0,0,0,0,0,0,0,0,0,0,31,0,0,0,0,0,0,31,0,0,0,0,0,0,31,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def pg23 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,31,31,31,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,31,31,0,31,0,31,31,0,31,0,0,31,0,0,0,0,0,0,0,0,31,0,0,0,0,0]
private def pg24 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,382,0,31,0,0,0,0,0,0,0,0,0,0,382,0,31,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,382,31,0,31,31,0,31,382,0,0,0,0,0,0,0,0,0]
private def pg25 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,382,0,382,0,0,0,0,0,0,0,0,0,0,311,0,382,0,0,0,0,0,0,0,0,0,0,58,58,311,311,31,382,31,31,31,382,0,0,45812985320,0x1afa3f2beaaa6fa2549e525555ba2be8fdafaa9ca44f76ab556acb56ad52ae83cae5e3754a952ad59680f56a9cfcbc6eacb56a8b4e7d59680f56ab38dd556ac899ed2b54a0f565a54abce3737c80,382,382,0,0,15,0,382,0,31,0,0,0,0,0,0,0,58,0,0,0,0,0,0,0,0]
private def pg26 : Array Nat := #[0,31,0,570,31,58,7,7,0,0,31,0,0,0,0,0,31,0,0,31,0,0,0,0,0,0,15,0,0,0,0,0,0,0,311,0,0,15,0,7,0,31,0,0,0,0,0,0,0,0,0,31,0,0,0,7,31,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,31]
private def pg27 : Array Nat := #[0,0,382,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,31,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,31,31,7,0,0,31,0,214584663680,0,31,0,0,0,0,31,31,0,0,0,0,0,0,31,0,0,31,31,0,0,0,0,0,31,0,0,0,0,0,0,0,31]
private def pg28 : Array Nat := #[0,0,31,0,31,0,0,0,0,0,4478,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,382,0,0,0,382,382,0,0,0,0,31,0,0,0,0,0,0,0,0,0,0,0,0,0,0,382,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def pg29 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5384,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,31,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def pg30 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,1374,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,184,0,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13748,0,0,0,0,0,0,0]
private def pg31 : Array Nat := #[0,0x8b1f1b9153c6e2db4,0,0,0,8888,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,591801780,0,0,0]
private def pg32 : Array Nat := #[570,0,0,0,0,0,0,0,0,0,0,15,382,8,0,0,0,0,8,0,0,6336,0,0,0,0,0,0,0,0,0,0,0,0,0,0x88bee92220fd24444fa488b9e9b738,0,0,0,0,0,0,0,0,19806,0,0,0,0,0,0xd358ec7d75669ac763abab34d358e1d59a69bed59a69a6b1d8e9d59a69b1ab34d358ed579900,0,0,0,0,0,0,0,0,50933,0,0,0,0,0,0,0,0,0,0,0,0,0,0,50933,0,0,0,0,0]
private def pg33 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x22d65297b7297b722d65b738,0,0,0,0,0,0,0,0x16f44445b7fdc88883fdc01cf4d88,19806,50933,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,382,0,0,0,0,0,0,0,0,0,0x1326572beb89326572bab893264cae1c499327ec4993264cae574e24c9938c4993265768e6f8,0,0,0,0x4453f8b22225fc591117de2c889ef176ea0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def pg34 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,50933,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def pg35 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def pg36 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,26,0,0,0,0,0,0,0,0,0,31,0,0,0,0,31,7,0,0,0,0,0,0,0,0,0,0,26,0,0,0,0,0,0,0,27256,0,31,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def pg37 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,58,0,0,0,0,0,0,0,0,0,0,58,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def pg38 : Array Nat := #[0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,58,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7]
private def pg39 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,58,0,0,0,0,0,0,0,0,0,0,58,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def pg40 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def pg41 : Array Nat := #[26,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,15,0,0,0,0,0,0,0,0,0,0,0,58,26,0,0,0,0,0,7074488,58,7,0,0,0,0,14744808328,0,0,0,0,0,0,26,15,0,0,0,0,911992,0,0,0,0,0,2882910,0,31,7,31,0,0,0,0,0,0]
private def pg42 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,50933,0,0,0,0,0,0,0,0,0,0,0,0,0,2726964151,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,58,0,0,0,19806,0,0,0,0,0,0,0,0,0,0,0,0]
private def pg43 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,50933,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,31,0,0,0,4908534711,0,0,0,50933,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def pg44 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,31,0,0,0,0,0,0,0,31,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def pg45 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,31,0,0,0,0,0,0,0,0,0,0,19806,146782,0,0,0x1d9d9dc3dde7676762eef3b3b3be7bbc6f75d8deebb3b3b1bd5bb3b37bbcec6f16ec6f16ecec6fabb3b4eef3b3b3b8dde7676772eefcc60,10907856360,10907856360,0x44b7164577b3e45eb3e448f8b6b4,1623693,0,951,1374,0,19806,19806,44356,0x5145145c7b4514514536d145145155ed084d08be8e28a2fb68a28b1b4d08427fa3e678]
private def pg46 : Array Nat := #[0x227b9451489ee5b738,0x1ededaf8fdef6f6f6f6f66fffb5ef6f7efded7bdbdb5e1fdef6f61fbdedec3f7bdbdb5ed7b7df9c00,0x1a689c4faf87c4e271389c4e6f989c4e69ad87c4e69a270fccd34df7ccd34d8f99a689c4ede79f80,10907856360,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0x9593e45e845e84527edb4,50933,0,0,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def pg47 : Array Nat := #[0,0,0,0,0,0,0,0,0,1,0,0,1212060069300,0,50933,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,15,311,52,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0]
private def pg48 : Array Nat := #[0,0,0,991716370157,0,0,0,0,0,0,0,0,0,0,0,0,50933,0,0,0,0,1,0,0,8,0,0,0,0,0,19806,0,0,0,0,0,0,0,0,5384,0,1374,0,0,0,0x2492496a61616a785a9e6c4924925a9924924b530b0b0bf6216161718924924b53cde,0,50933,991716370157,0,0x12be642f9b993bccabccdd,101531,0,0,0,1,0,0,0,0,0,0,0,13748,0,0,0,0,0,0,0,0,303015016116,0,0,0,0,0,8,0]
private def pg49 : Array Nat := #[0,0,59520,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,37209279106797,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,25272,0,0,0,1,0,0,8,0,0,0,0,0,0,0,1374,500,1774966942118,0,0,0,0,113400,0,0,0,0,0,0,1,0,0,0,59840,0,0,0,50933,0,0,0,0,1,0,0]
private def pg50 : Array Nat := #[0,0,0,0,0,0,0,0,50933,0,0,0,0,0,814438,0,1,0,0,0,15,2448832,0,0,0,0,0,0,0,0,0,0,0,10907856360,0,10907856360,0,0,0,0,0,606030032264,0,0,0,0,0,0,0,0,0,0,0,0,0,1030784,15,382,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def pg51 : Array Nat := #[1,0,0,0,0,58,0,0,0x124931b4d34d34d36ac9249f6d2492490ed2490da4921b4924925adcde,0x6380e363bb1b1eb1863dde3b738,0,0,0,0x2223bd1c8881f47222efd1c88a1e8f6ea0,0x673399ccede8,1,0,0,0,0,0,0,0,0,0,0,0,50933,0,101531,0,0,0,1374,0x2492496a61616a785a9e6c4924925a9924924b531be164fd8930b1bf18924924b53cde,0x673399ccede8,0,0,0x13264c9eb893264c9ab893264c9871264c9fb1264c993264d3893264e31264c99368e6f8,0,1374,0,0,50933,0,101531,15,0,0,0,0,0,0,0,0,0,0x111147e9222207a48889bf4911153e9b738,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,606030032264]
private def pg52 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,31,311,0,0,0,0,0,0,0]
private def pg53 : Array Nat := #[0,0,0,31,382,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def pg54 : Array Nat := #[0,0,0,0,0,0,0,31,0,0,0,31,31,31,0,0,0,0,0,0,382,0,0,0,31,31,0,0,0,31,0,26,31,26,31,31,0,0,26,0,0,0,382,0,0,0,0,0,0,0x421084db7f000078bc00c401f717803ee2f003100068bf3f,0,31,0,0,0,0x2d95eb6b7ae257adadadab8ad95eb6b61c56d6d6fd8adadadadadada715b5b5b8c56caf5b5b68e690,0,110738861544,0x244122ffc324b4b092be1a591052f7f0c882441ce1842aab156a212fc9f8f10,0,0,0,0,0,31,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def pg55 : Array Nat := #[0,31,0,0,0,0,80632,0,26,58,0,31,0,0,0,0,0,0,0,0,0,0,0,0,0,0,26,0,0,0,0,0,0,0,0,570,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,31,0,0,0,43896,0,31,31,0,0,0,31,0,0,0,160800,50933,0,31,0,58,0,0,19806,0,0,0]
private def pg56 : Array Nat := #[0,0,0,382,0,0,0,58,0,0,0,58,0,0,0,0,0,0,0,0,0,0,0,0,0,0x84241370c2108437f861084218e18421092bc354244167c38f10,0,0xd6d6d6d7ae2d6d6d6d6ae2d6d6d6d61c5adadafd8b5b5b5b598c9c5adadae316b6b6b6b68e690,31,0,0,0,0,0,0,0,0xd8d8d8deb88d8d8d8dab88d8d8d8d8711b1b1bf623636363636369c46c6c6e311b1b1b1b68e690,0,0,0,0,0x4442e1911123c3222217864452e1911dc38f10,0,0,0,0,0,0,0,0,31,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,58,26,58,26,0,0,0,19806,58,0,26]
private def pg57 : Array Nat := #[15,0,15,58,0,0,0,1174136,0,10907856360,0,31,0,31,0,15,0,10872,31,0,50933,0,50765,50933,0,0,31,0,0,0,15,0,0,0,31,0,606030032264,58,0,0,1374,58,0,0,0,58,0,0,58,599351,0,0,0,0,1374,1374,0,0,0,0,0,0,0xa30a33429c09a1220a70248c210cbc0a3208432f088268439c3518518439c27ac0,0,0,0,0,0,10872,0,0,0,0,0,0,0,0,0,0,0x222222ce124924444449c377]
private def pg58 : Array Nat := #[0x899f77318c634bf198c1c6635de3318c6367f1910777ce6,1374,1374,0,0,1374,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,293745984220087,0x44416a3d55555553624122f7d1eaaaaaa1c55555f62aaaac62aaaaaad1cde,1374,293745984220087,0xfbbeefbbeed88,1374,1374,1374,0,0,0,0,1374,0,69738,0x14e449617927c7909c895576e94e9f1eaabafa2213929f3e3c2f4b2253967c7ab2e9d2fa9d2fab2e9f1f3fe3f00,5444,0x2aaab1dbd5552f552f36ad55558edeaaaaabafb7aaa872f5550e5eaaaaaadb7e778,4908534711,304721793731511]
private def pages : Array (Array Nat) := #[pg0,pg1,pg2,pg3,pg4,pg5,pg6,pg7,pg8,pg9,pg10,pg11,pg12,pg13,pg14,pg15,pg16,pg17,pg18,pg19,pg20,pg21,pg22,pg23,pg24,pg25,pg26,pg27,pg28,pg29,pg30,pg31,pg32,pg33,pg34,pg35,pg36,pg37,pg38,pg39,pg40,pg41,pg42,pg43,pg44,pg45,pg46,pg47,pg48,pg49,pg50,pg51,pg52,pg53,pg54,pg55,pg56,pg57,pg58]
def treeAt (i : Nat) : Trace :=
  let w := (pages[i/80]?.getD #[])[i%80]?.getD 0
  if w==0 then .stop else (tree 8 (w-1)).1

end FiniteModuli.IsolatedField420.Unphased
end

section
namespace FiniteModuli.IsolatedField420.Unphased
open MaskTree.AffineAxes

def codes (i : Nat) :=
  RankedRows.FastGrouped.decode (Base420.isolatedRow i) (RankedRows.ActualData420.packet i)

def closed (i : Nat) : Bool :=
  let B := Base420.isolatedRow i
  IsolatedResidual420.oddCount B == 1 || MaskTree.FastEntry.passes B (axisProfile B) (codes i) (2^256-1) 10 (treeAt i)

theorem result {i : Nat} (h : closed i=true) (ne : IsolatedResidual420.oddCount (Base420.isolatedRow i) ≠ 1) :
    MaskTree.FastEntry.passes (Base420.isolatedRow i) (axisProfile (Base420.isolatedRow i)) (codes i)
      (2^256-1) 10 (treeAt i)=true := by
  simpa only [closed,beq_eq_false_iff_ne.mpr ne,Bool.false_or] using h

def audit (start : Nat) : Nat → Bool
  | 0 => true
  | n+1 => closed (start+n) && audit start n

structure Verified (start size : Nat) : Prop where
  get : ∀ i,start  ≤  i → i < start+size → closed i=true

theorem fromCheck (start size : Nat) (h : audit start size=true := by decide +kernel) : Verified start size := by
  constructor
  intro i il ih
  induction size with
  | zero => omega
  | succ n hprev =>
    simp only [audit, Bool.and_eq_true] at h
    obtain ⟨last,earlier⟩ := h
    by_cases e : i=start+n
    · simpa [e] using last
    · exact hprev earlier (by omega)

theorem combine {a n m : Nat} (l : Verified a n) (r : Verified (a+n) m) : Verified a (n+m) := by
  constructor
  intro i lo hi
  by_cases side : i < a+n
  · exact l.get i lo side
  · exact r.get i (by omega) (by omega)

end FiniteModuli.IsolatedField420.Unphased
end

namespace FiniteModuli.IsolatedField420.Unphased

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def f0 : PLift (Verified 0 128) := ⟨fromCheck _ _⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def f1 : PLift (Verified 128 128) := ⟨fromCheck _ _⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def f2 : PLift (Verified 256 128) := ⟨fromCheck _ _⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def f3 : PLift (Verified 384 121) := ⟨fromCheck _ _⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def f4 : PLift (Verified 505 50) := ⟨fromCheck _ _⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def f5 : PLift (Verified 555 40) := ⟨fromCheck _ _⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def f6 : PLift (Verified 595 125) := ⟨fromCheck _ _⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def f7 : PLift (Verified 720 17) := ⟨fromCheck _ _⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def f8 : PLift (Verified 737 70) := ⟨fromCheck _ _⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def f9 : PLift (Verified 807 50) := ⟨fromCheck _ _⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def f10 : PLift (Verified 857 57) := ⟨fromCheck _ _⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def f11 : PLift (Verified 914 35) := ⟨fromCheck _ _⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def f12 : PLift (Verified 949 95) := ⟨fromCheck _ _⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def f13 : PLift (Verified 1044 55) := ⟨fromCheck _ _⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def f14 : PLift (Verified 1099 91) := ⟨fromCheck _ _⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def f15 : PLift (Verified 1190 112) := ⟨fromCheck _ _⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def f16 : PLift (Verified 1302 73) := ⟨fromCheck _ _⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def f17 : PLift (Verified 1375 51) := ⟨fromCheck _ _⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def f18 : PLift (Verified 1426 53) := ⟨fromCheck _ _⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def f19 : PLift (Verified 1479 12) := ⟨fromCheck _ _⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def f20 : PLift (Verified 1491 12) := ⟨fromCheck _ _⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def f21 : PLift (Verified 1503 41) := ⟨fromCheck _ _⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def f22 : PLift (Verified 1544 38) := ⟨fromCheck _ _⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def f23 : PLift (Verified 1582 59) := ⟨fromCheck _ _⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def f24 : PLift (Verified 1641 25) := ⟨fromCheck _ _⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def f25 : PLift (Verified 1666 2) := ⟨fromCheck _ _⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def f26 : PLift (Verified 1668 50) := ⟨fromCheck _ _⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def f27 : PLift (Verified 1718 40) := ⟨fromCheck _ _⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def f28 : PLift (Verified 1758 102) := ⟨fromCheck _ _⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def f29 : PLift (Verified 1860 75) := ⟨fromCheck _ _⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def f30 : PLift (Verified 1935 93) := ⟨fromCheck _ _⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def f31 : PLift (Verified 2028 22) := ⟨fromCheck _ _⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def f32 : PLift (Verified 2050 6) := ⟨fromCheck _ _⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def f33 : PLift (Verified 2056 43) := ⟨fromCheck _ _⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def f34 : PLift (Verified 2099 100) := ⟨fromCheck _ _⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def f35 : PLift (Verified 2199 40) := ⟨fromCheck _ _⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def f36 : PLift (Verified 2239 101) := ⟨fromCheck _ _⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def f37 : PLift (Verified 2340 128) := ⟨fromCheck _ _⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def f38 : PLift (Verified 2468 114) := ⟨fromCheck _ _⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def f39 : PLift (Verified 2582 84) := ⟨fromCheck _ _⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def f40 : PLift (Verified 2666 105) := ⟨fromCheck _ _⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def f41 : PLift (Verified 2771 128) := ⟨fromCheck _ _⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def f42 : PLift (Verified 2899 128) := ⟨fromCheck _ _⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def f43 : PLift (Verified 3027 128) := ⟨fromCheck _ _⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def f44 : PLift (Verified 3155 128) := ⟨fromCheck _ _⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def f45 : PLift (Verified 3283 70) := ⟨fromCheck _ _⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def f46 : PLift (Verified 3353 128) := ⟨fromCheck _ _⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def f47 : PLift (Verified 3481 128) := ⟨fromCheck _ _⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def f48 : PLift (Verified 3609 61) := ⟨fromCheck _ _⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def f49 : PLift (Verified 3670 9) := ⟨fromCheck _ _⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def f50 : PLift (Verified 3679 13) := ⟨fromCheck _ _⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def f51 : PLift (Verified 3692 82) := ⟨fromCheck _ _⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def f52 : PLift (Verified 3774 79) := ⟨fromCheck _ _⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def f53 : PLift (Verified 3853 35) := ⟨fromCheck _ _⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def f54 : PLift (Verified 3888 51) := ⟨fromCheck _ _⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def f55 : PLift (Verified 3939 45) := ⟨fromCheck _ _⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def f56 : PLift (Verified 3984 51) := ⟨fromCheck _ _⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def f57 : PLift (Verified 4035 53) := ⟨fromCheck _ _⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def f58 : PLift (Verified 4088 25) := ⟨fromCheck _ _⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def f59 : PLift (Verified 4113 17) := ⟨fromCheck _ _⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def f60 : PLift (Verified 4130 114) := ⟨fromCheck _ _⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def f61 : PLift (Verified 4244 110) := ⟨fromCheck _ _⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def f62 : PLift (Verified 4354 23) := ⟨fromCheck _ _⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def f63 : PLift (Verified 4377 55) := ⟨fromCheck _ _⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def f64 : PLift (Verified 4432 51) := ⟨fromCheck _ _⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def f65 : PLift (Verified 4483 38) := ⟨fromCheck _ _⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def f66 : PLift (Verified 4521 42) := ⟨fromCheck _ _⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def f67 : PLift (Verified 4563 30) := ⟨fromCheck _ _⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def f68 : PLift (Verified 4593 29) := ⟨fromCheck _ _⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def f69 : PLift (Verified 4622 18) := ⟨fromCheck _ _⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def f70 : PLift (Verified 4640 28) := ⟨fromCheck _ _⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def f71 : PLift (Verified 4668 13) := ⟨fromCheck _ _⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def f72 : PLift (Verified 4681 5) := ⟨fromCheck _ _⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def f73 : PLift (Verified 4686 1) := ⟨fromCheck _ _⟩

theorem all_checked : Verified 0 4687 := (combine (combine (combine (combine (combine (combine (combine f0.down f1.down) (combine f2.down f3.down)) (combine (combine f4.down f5.down) (combine f6.down f7.down))) (combine (combine (combine f8.down f9.down) (combine f10.down f11.down)) (combine (combine f12.down f13.down) (combine f14.down f15.down)))) (combine (combine (combine (combine f16.down f17.down) (combine f18.down f19.down)) (combine (combine f20.down f21.down) (combine f22.down f23.down))) (combine (combine (combine f24.down f25.down) (combine f26.down f27.down)) (combine (combine f28.down f29.down) (combine f30.down f31.down))))) (combine (combine (combine (combine (combine f32.down f33.down) (combine f34.down f35.down)) (combine (combine f36.down f37.down) (combine f38.down f39.down))) (combine (combine (combine f40.down f41.down) (combine f42.down f43.down)) (combine (combine f44.down f45.down) (combine f46.down f47.down)))) (combine (combine (combine (combine f48.down f49.down) (combine f50.down f51.down)) (combine (combine f52.down f53.down) (combine f54.down f55.down))) (combine (combine (combine f56.down f57.down) (combine f58.down f59.down)) (combine (combine f60.down f61.down) (combine f62.down f63.down)))))) (combine (combine (combine (combine f64.down f65.down) (combine f66.down f67.down)) (combine (combine f68.down f69.down) (combine f70.down f71.down))) (combine f72.down f73.down)))

end FiniteModuli.IsolatedField420.Unphased

namespace FiniteModuli.IsolatedField420.Unphased

theorem balanced_of_field_checks (verified : Verified 0 4687) : _root_.OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H3_R1_H4_R1_H2_R1.H2 := by
  classical
  intro A size zero gen non triple twin isolated sep comp
  by_contra h
  have cube : CubeCRT.Cubes A := by
    intro a ha S hs T ht eq
    by_contra ne
    exact h ⟨a,ha,S,hs,T,ht,ne,eq⟩
  obtain ⟨i,B,P,cube',inj,inside,coord,non',sep',ne⟩ :=
    Base420.Isolated.balanced_of_cover ⟨_,Base420.Isolated.full3⟩ ⟨_,Base420.Isolated.full6⟩
      size zero gen non cube triple twin isolated sep comp
  exact MaskTree.AffineAxes.exclude_without_fibers i cube' P inj inside coord non' sep'
    (codes i.val) 10 (treeAt i.val) (result (verified.get _ (Nat.zero_le _) i.isLt) ne)

end FiniteModuli.IsolatedField420.Unphased

theorem OMA.solution : OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H3_R1_H4_R1_H2_R1.H2 :=
  FiniteModuli.IsolatedField420.Unphased.balanced_of_field_checks FiniteModuli.IsolatedField420.Unphased.all_checked
