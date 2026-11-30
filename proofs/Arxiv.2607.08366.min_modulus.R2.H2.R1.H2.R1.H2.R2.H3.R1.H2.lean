import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H3_R1
import Mathlib

/-!
# Three equal residues in the order-420 case

Suppose nine residues have no anchored subset-sum collision and three share a
residue modulo 30. Translating from that triple and minimizing the ordered
projection gives the prefix 0, 0, 0. A checked census extends this prefix to
1,070 possible profiles. It uses capacities fourteen modulo 30 and two on
connected components with constant coordinate modulo seven.

At each of the three possible anchors, the other six points have 64 subset sums
and only 30 first coordinates. Three of these sums in the same class must
remain distinct under the four shifts from the other two triple members.
Testing these simultaneous packing conditions modulo 14 forces an antipodal
pair in the triple. Its two points differ by 210, and its remaining point
has a different coordinate modulo seven. After normalizing the first two
field marks to zero and the third to one, the finite field case analysis finds
three different subsets with the same translated sum modulo 210. At least
two have the same value modulo 420.

This follows the order-420 branch of the minimum-modulus reduction originating
with @oglesbyn's nine-residue step.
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
private theorem choose_row (ex : ∃ L,Admitted420 L) :
    ∃ L,Admitted420 L ∧ ∀T,Admitted420 T → L.map coordinate30≤T.map coordinate30 := by
  classical
  let F : Set (Fin 9→ZMod 420) := { f | Admitted420 (List.ofFn f) }
  have non : F.Nonempty := by
    obtain ⟨L,hL⟩ := ex
    obtain ⟨f,rfl⟩ := fn_rep hL.length
    exact ⟨f,hL⟩
  obtain ⟨f,hf,best⟩ := Set.exists_min_image F (fun f => (List.ofFn f).map coordinate30) (Set.toFinite _) non
  refine ⟨List.ofFn f,hf,?_⟩
  intro T hT
  obtain ⟨g,rfl⟩ := fn_rep hT.length
  exact best g hT

/-- Every sorted-search prefix of this row is least against every ordering of every transformed prefix.
The companion coordinates and the physical zero anchor are selected simultaneously. -/
theorem canonical_minimum420 (ex : ∃ L,Admitted420 L) :
    ∃ L,Admitted420 L ∧ (∀ T, Admitted420 T → L.map coordinate30≤T.map coordinate30) ∧ (L.map coordinate30).Pairwise (·≤·) ∧
    ∀ k t,t∈(L.map coordinate30).take k → ∀u : ℕ,u.Coprime 30 → ∀W : List ℕ,
      W.Perm (((L.map coordinate30).take k).map (affine30 u t)) → (L.map coordinate30).take k≤W := by
  obtain ⟨L,hL,min⟩ := choose_row ex
  refine ⟨L,hL,min,sorted_of_minimal _ _ (fun T p => min T (hL.permute p)),?_⟩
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
  have minimal := min _ ((hL.remap U a (List.mem_of_mem_take ha)).permute full)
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
open FiniteModuli.CubeCRT
open scoped List
private theorem lex_head {a b : ℕ} {S T : List ℕ} (h : a::S≤b::T) :
    a≤b ∧ (a=b → S≤T) := by
  rcases lt_or_eq_of_le h with h|h
  · rcases List.cons_lt_cons_iff.mp h with ab|⟨rfl,s⟩
    · exact ⟨ab.le,fun e => False.elim (ab.ne e)⟩
    · exact ⟨le_rfl,fun _ => s.le⟩
  · cases h
    exact ⟨le_rfl,fun _=>le_rfl⟩

theorem canonical_triple {A : Finset (ZMod 420)} (size : A.card=9) (zero : 0∈A)
    (gen : AddSubgroup.closure (A : Set (ZMod 420))=⊤)
    (non : ∀a∈A,∀b∈A,¬IsUnit (b-a)) (cube : Cubes A)
    (ht : ∃ r : ℕ,3≤(A.filter fun x=>x.val%30=r).card) :
    ∃ (X : List (ZMod 420)), Admitted420 X ∧ (∃ tail,X.map coordinate30=0::0::0::tail) ∧
      (X.map coordinate30).Pairwise (·≤·) ∧
      ∀ k t,t∈(X.map coordinate30).take k → ∀u : ℕ,u.Coprime 30 → ∀W : List ℕ,
        W.Perm (((X.map coordinate30).take k).map (affine30 u t)) → (X.map coordinate30).take k≤W := by
  classical
  obtain ⟨r,hc⟩ := ht
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := Finset.two_lt_card.mp hc
  obtain ⟨ha,ar⟩ := Finset.mem_filter.mp ha
  obtain ⟨hb,br⟩ := Finset.mem_filter.mp hb
  obtain ⟨hc,cr⟩ := Finset.mem_filter.mp hc
  let L := A.toList
  have ha' : a∈L := by simpa [L] using ha
  have hb' : b∈L.erase a := List.mem_erase_of_ne ab.symm |>.mpr (by simpa [L] using hb)
  have hc' : c∈(L.erase a).erase b := (List.mem_erase_of_ne bc.symm).mpr
    ((List.mem_erase_of_ne ac.symm).mpr (by simpa [L] using hc))
  let S := ((L.erase a).erase b).erase c
  have p : (a::b::c::S).Perm L := by
    exact (((List.perm_cons_erase hc').symm.cons b).cons a).trans
      (((List.perm_cons_erase hb').symm.cons a).trans (List.perm_cons_erase ha').symm)
  have ad : Admitted420 L := admitted_of_set A size zero gen cube (fun x hx y hy _=>non y hy x hx)
  obtain ⟨u,hu⟩ := coordinate30_remap 1 (by decide) a
  let f (x : ZMod 420) := (u:ZMod 420)*(x-a)
  have same (x : ZMod 420) (h : x.val%30=r) : coordinate30 (f x)=0 := by
    rw [show f x=(u:ZMod 420)*(x-a) from rfl,hu]
    change (1*((x.val%30)+30-(a.val%30)))%30=0
    simp [ar,h]
  have adm := (ad.remap u a ha').permute (p.map f)
  obtain ⟨X,xad,min,sorted,canon⟩ := canonical_minimum420 ⟨L,ad⟩
  refine ⟨X,xad,?_,sorted,canon⟩
  have bound := min _ adm
  simp only [List.map_cons,same a ar,same b br,same c cr] at bound
  obtain ⟨x,y,z,T,h⟩ : ∃x y z T,X.map coordinate30=x::y::z::T := by
    have hlen : (X.map coordinate30).length=9 := by simp [xad.length]
    revert hlen
    generalize X.map coordinate30 = xs
    intro hl
    rcases xs with _|⟨x,_|⟨y,_|⟨z,T⟩⟩⟩ <;> simp_all
  rw [h] at bound
  have hx : x=0 := Nat.eq_zero_of_le_zero (lex_head bound).1
  subst x
  have b₂ := (lex_head bound).2 rfl
  have hy : y=0 := Nat.eq_zero_of_le_zero (lex_head b₂).1
  subst y
  have b₃ := (lex_head b₂).2 rfl
  have hz : z=0 := Nat.eq_zero_of_le_zero (lex_head b₃).1
  exact ⟨T,by simpa [hz] using h⟩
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
def triple3Pages : Array Nat := #[
0x0]
def triple3 (i : Nat) : Nat := ((triple3Pages[i/32]?.getD 0) >>> (15*(i%32))) &&& 32767
def triple6Pages : Array Nat := #[
0x79800001860000051800002850000079400001450000031400003030000090c00001e30000060c00001430000048c00000c30000028c000036200000c88000030200000b0800002a200000a0800002420000078800001c20000060800001420000048800001020000030800000a200000208000006200000,
0x78c40001c31000060c40001431000048c40001031000030c40000a31000020c400006310000e08400036210000d08400032210000c0840002c210000a8840002821000090840002021000078840001c21000060840001421000048840001021000030840000a21000020840000621000010840001ea00000,
0x61440001451000049440001051000031440000a510000e10400036410000d10400032410000c1040002c410000a1040002441000079040001c41000061040001441000049040001041000031040000a410000e0c400036310000d0c400032310000c0c40002c310000a8c40002831000090c400020310000,
0xa2040001e810000720400018810000520400012810000e18400036610000d18400032610000c1840002c610000a9840002861000091840001e61000071840001861000051840001261000041840000c610000e14400036510000c94400030510000b1440002a510000a1440002451000079440001c510000,
0xab0400028c1000093040001ec10000630400038a10000da8400032a10000c2840002ca10000aa8400028a1000092840001ea10000728400018a10000528400038910000da4400032910000c2440002c910000aa440002891000092440001e910000724400018910000524400012910000ca040002c810000,
0xdd0400033410000c5040002b410000a50400037210000cc8400031210000b4840002b210000a48400025210000e3c400036f10000cbc400030f10000b3c40002af10000a3c400024f100007bc400036e10000cb8400028e1000093840001ee10000e30400036c10000d30400032c10000c3040002cc10000,
0xa1460002451800079460001851800051460001251800031460000a518000d8c600030318000a8c60002431800078c60001831800050c60001231800030c60000a31800018c600037b10000de4400033910000de0400033810000c60400037610000c58400037510000cd4400031510000b5440002b510000,
0xc3c600024f180007bc600036c18000c30600024c180007b0600018c18000da8600030a18000a28600024a180007a8600018a18000528600030918000aa460001e918000624600014918000d98600030618000a98600024618000798600018618000518600012618000318600036518000c94600030518000,
0x528c00030630000918c0001e630000618c00014630000318c00029428000cbca00028f280007bca00032a28000a28a0001ea28000528a00032628000c18a00028628000798a00018628000518a0000c628000c94a00028528000794a00014528000314a0000a528000c60600031218000948600036f18000,
0x28f500007bd400028a500007a9400014a50000c3cc0001ef30000930c0001ec30000c28c00028a300007a8c00018a30000]
def triple6 (i : Nat) : Nat := ((triple6Pages[i/32]?.getD 0) >>> (30*(i%32))) &&& 1073741823
def tripleRowPages : Array Nat := #[
0x8310510800072462884000352314420001c718a210000928c5108000490628840003788104200019c408210000c5604108000624f208400031079042000189248210000dc1041080006608208400036e410420000e4a08210000c48a41080006205208400039890c4200018a486210000e620310800072d0188400039870c42000189386210000e410310800049c8188400020c40c420000e6206210000e48c31080006a46188400024a30c42000124186210000,
0x83d881080006dcc408400038e4a042000127250210000c312810800039894084000395918420001aac8c210000d49e6108000736e308400037a718420001aab8c210000e6d86108000732c308400039561842000127a8c210000d39261080005648308400024f418420001cc48a210000c524510800073102884000396814420001cc38a210000c49c51080006b0c28840003106144200018924a210000e41051080005208288400028e4144200018620a210000,
0xe5ab01080006292788400039bc38420001bd61c210000e670e1080006f567084000358ab8420001ab55c210000c49ee1080006f5860840003788304200019c418210000d61ec108000620f60840003989244200018a492210000e61c91080006b0e4884000312724420001ac312210000e660810800072b040840003748204200019a410210000a41e8108000736e408400037a720420001ba390210000dc9c81080006f0c408400037062042000187b10210000,
0xc41041880005a0820c400025041062000187a0831000093d0418800069c820c400030e410620001472083100009390418800041c820c40002cc4106200014620831000093104188000418820c40001ec410620000e6208310000b2904188000514820c400024a4106200010520831000072904188000724620c400035231062000199188310000e40c418800071e620c400024a31062000144188310000920c4188000410620c4000399c40420001cc560210000,
0xa49841880005a0c20c400031251062000169288310000ac944188000524a20c4000252510620001882883100009414418800061ea20c400024f5106200018728831000093944188000518a20c400024c510620001062883100007b144188000398a20c40002d249062000149248310000cbd2418800061c920c40003144106200016a208310000d4904188000624820c40002d241062000159208310000a49041880004a4820c4000390410620001a8208310000,
0xc512518800065e928c400028f494620001a7a0a310000abd051880003dc828c4000289414620001a918a310000d3cc518800069c628c40002aa3146200012518a310000920c518800062d420c4000398910620001ac488310000d5a4418800062d220c40003149106200016a488310000e62041880006b1020c40003968106200018b408310000c4a041880005a5020c4000398710620001ac388310000c51c4188000624e20c400035661062000169308310000,
0xb3146188000398a30c400024a518620001aa20c310000e49061880006a4830c40003324186200016920c310000a49061880006a0830c4000250418620001c7a0c310000d3d0618800059e830c400034e4186200014720c31000093906188000518830c400020c4186200012520c310000c5685188000731228c4000314914620001bd3ca310000d65e518800066af28c4000314794620001a93ca310000de9c5188000624e28c400030f7146200018a30a310000,
0x83148188000398a40c4000394918620001aa48c310000e6a061880006ab030c4000392818620001cd38c310000d61c61880006a8e30c4000314718620001c938c310000d49c6188000524e30c40003946186200019a30c310000e41861880005a0c30c400034e6186200014730c310000e49461880006a4a30c40002d25186200014928c310000ac14618800065ea30c40002cf5186200018728c310000a394618800049ca30c40001ee5186200019628c310000,
0xd5188188000628c40c4000352620620001c8310310000d4188188000620c40c40002b0620620001483103100009418818800069ec40c400020f620620001a7310310000c398818800051cc40c400024e620620001073103100007b988188000698c40c400020c620620000e6310310000d59481880006a8a40c4000352520620001c8290310000d4148188000520a40c400038e520620001a7290310000a394818800049ca40c400034c52062000186290310000,
0xc52481880006a5240c4000358820620001ab410310000e52081880006a9040c4000314820620001c9410310000d4a08188000525040c4000252820620001cc3d0310000d61e81880006a4f40c400039a720620001ac390310000e51c81880006a8e40c4000314720620001c9390310000d49c8188000624e40c40002b272062000149390310000949c81880006a0e40c400025072062000127b90310000d61881880006acc40c4000316620620001aab10310000,
0xc5a4a1880006ab250c40003549286200018a494310000d4a4a188000629050c40003587a86200018b3d4310000d49ea1880006b0e50c40003187286200018a394310000c49ca18800061ee50c4000398628620001ab314310000c518a1880006a4c50c400031062862000168314310000d3d8a18800061ca50c400031472462000187292310000d62881880006ad440c4000398920620001ac490310000d5a4818800062d240c4000355920620001aa490310000,
0xd630e1880006b1470c4000318a38620001cc49c310000d624e1880006a9270c40003149386200018941c310000e6b0c188000731460c4000358a30620001aad18310000d524c188000731060c4000358830620001ab418310000c5a0c1880005ab060c40002d2830620001aa3d8310000e61cc1880006b0e60c40003547306200018a398310000c41cc1880006a8c60c40002d0630620001ac594310000c528a188000731250c4000358928620001ab494310000,
0xa31052080004988290400020c414820000e620a410000b29052080005148290400024a41482000124a0a410000e48c52080006a462904000390314820001a818a410000b40c520800071c6290400030e314820001a618a410000830c5208000414629040002883148200012418a410000820c5208000731490c4000358a48620001aad24310000c52921880006a9290c400039ac40620001ac520310000e6250188000629280c40002d2940620001cd61c310000,
0x9414520800065ea290400028f51482000107a8a410000c394520800051ca290400024e5148200014628a41000093145208000418a29040001cc5148200014528a410000c4925208000628829040002d44148200014a20a410000d4905208000624829040002d24148200014920a410000949052080005a08290400029041482000147a0a410000e390520800061c8290400028e4148200012720a410000839052080006988290400030c4148200016620a410000,
0xe5a0520800062d029040003548148200018a40a410000b5205208000625029040002d28148200019a3ca410000d61c5208000630e2904000316714820001aa38a410000c51c5208000624e29040002d0714820001ac30a410000d59852080005a4c29040002926148200018830a410000b418520800061cc29040002d45148200014a28a410000c49452080005a4a29040002925148200012928a410000d4145208000620a29040002d05148200014828a410000,
0xcc9462080006e0a310400024f51882000107a8c410000db94620800065ca31040001ee518820001c724c410000c3926208000494931040001ca49882000147a0c41000093d0620800041e831040001ee41882000144a0c41000092506208000392831040003703188200010798c410000db8c62080003dc63104000316a14820001cc48a410000de2452080006b1229040003169148200018a48a410000b524520800073102904000378814820001ac40a410000,
0xc392820800051c9410400024e4a082000165250410000a29282080003949410400037a918820001ccc8c410000d66462080006f503104000378818820001bb40c410000e49e62080006a4f3104000390798820001a83cc410000c41e62080005a0f310400037a718820001ccb8c410000d65c62080006f0e3104000338718820001c7b8c410000d3dc620800061ee310400037a618820001acb0c410000dc18620800069ec310400020f618820001b928c410000,
0x93d4920800061ca490400028e52482000127292410000a3149208000498a49040001cc5248200014529241000072949208000628f41040002d47a08200014a3d0410000d49e8208000624f41040002d27a0820001493d0410000949e820800061ee410400028f72082000127b90410000b3d4820800051ea410400024f52082000107a904100007b948208000628941040002d44a082000189250410000b49282080005249410400024f4a0820001c7250410000,
0xcc98a20800051ec510400024f628820001b7314410000cb98a2080003dcc5104000334528820001b9294410000cc94a20800051ea510400024f528820001972944100007b94a20800062d449040003989248200019c492410000c5a49208000629249040002d4924820001cc392410000c61c920800062ce490400031472482000189392410000c3dc920800061cc49040002d45248200014a292410000dc949208000624a49040002d252482000149292410000,
0xcd28a2080006f125104000338928820001bb494410000cda4a2080006e925104000334928820001b9494410000cd1ea2080005a8f51040002947a8820001b93d4410000cc9ea208000624f51040002d27a8820001493d4410000949ea2080006f4e5104000359728820001bc394410000ce1ca208000668e510400037272882000199394410000d3dca20800065ee510400030f72882000147b9441000093dca2080006e8c5104000334628820001b9314410000,
0xdeb0e2080006b387104000338c38820001bd51c410000d668e2080006f147104000338a38820001bc49c410000ce24e2080006f0f71040003587b88200018c3dc410000c59ee2080006a8f71040003147b8820001893dc410000deb0c2080006b386104000359b30820001bb498410000cda4c2080006e926104000334930820001ac3d8410000d59ec2080005a4f61040002927b0820001bc398410000ce1cc20800061ee6104000376a288200019b514410000,
0xd3d0628800049e8314400028e418a200012720c5100007b906288000698831440002cc418a200015620c510000a3106288000398831440002aa418a200012520c510000a25062880004928314400028e318a200019abca510000c51e528800065ee2944000312494a2000197a4a510000a3d2528800051e629440002ac314a200019c5a8410000e671220800067169104000316a3c820001cc49e410000d624f20800062d2790400031493c8200016a49e410000,
0xb5186288000568c3144000294618a2000147b0c510000a39862880003dcc3144000375518a200014a28c510000e49462880005a4a31440002b2518a200014928c510000cbd4628800051ea314400024f518a200018728c510000a394628800049ca31440002cc518a200015628c510000a3146288000398a314400028a518a200014924c510000a31262880006a8831440002b4418a20001c920c510000d49062880005a4831440002b2418a200014920c510000,
0xd3d8828800051ca41440002924a0a2000127a50510000939282880005589414400028c4a0a2000126250510000a292828800049494144000375a18a200014a50c510000e5a46288000729231440002d4918a20001bcbcc510000dd1e6288000668f3144000294798a20001ac38c510000d51c6288000628e3144000294718a200014938c510000dbdc628800069ee314400030f718a2000147b8c510000e59862880006aac3144000394618a20001aa30c510000,
0xc51ea288000568f5144000294728a2000197b94510000a3dca288000730c5144000358628a20001aa314510000c518a288000628a514400028e528a200018b492510000c52492880006f2f49440003347a4a200014a3d2510000a49e9288000624e494400032f724a2000187b92510000a3dc928800049ee4944000294524a2000189292510000cbd4928800051ea494400024f524a2000145292510000d51c8288000528e414400028f720a20001aa310510000,
0xa392630800039493184000314a50a20001cc5a4510000e62922880006f149144000316a48a200018ad24510000c52922880006f387944000379abca200019cd5e510000ce28f2880006eb47944000335a3ca200018a51e510000c524f288000668f7144000398b30a20001cc518510000d628c28800062b46144000354a30a20001ac3d8510000d51ec288000568f6144000354630a200018a514510000e624a288000629251440003387a8a200019abd4510000,
0xd51e8308000724f41840003527a0c20001693d0610000a49e830800069ee418400028f720c2000127b90610000e55883080006aac41840002d5620c200015a310610000e3d8830800069ec41840002cf620c2000147b106100007b988308000664a41840002b2520c2000127a90610000b492830800051c9418400024e4a0c20001c6250610000b3128308000518941840001cc4a0c20001bd38c610000dd1c630800069ee318400028f718c20000f728c610000,
0xa3d8a3080006dcc518400032e628c20000f7314610000dd14a308000668a5184000332528c2000147a9461000093d4a30800065ca51840001ee528c200018a392610000a51c930800051ee498400028e624c2000169292610000c394930800051ca498400024e524c20000f7292610000e3149308000598a498400028c524c20000e6292610000a2949308000394a4984000359a20c20001aad10610000e56483080006ab241840002d5920c200015a490610000,
0xcd28a3080006f325184000395928c200016ac94610000dd24a308000669251840002b4928c20001ba3d4610000cd1ea308000528f51840003927a8c20001993d4610000b49ea308000524f518400037a728c20001acb94610000ce1ca3080006e8e5184000334728c20001a7b94610000cbdca30800061ee518400028f728c2000127b94610000dd98a30800072ac51840002d5628c20001ba314610000cd18a308000568c518400038f628c2000167b14610000,
0xa49c9408000668c4a0400028f6250200019a292810000a3949408000658a4a04000395a48c20001ca49e610000deb2e3080006f58718400037aa38c20001bc51c610000dd28e3080006e9271840003587b8c20001aa3dc610000c51ee308000528f71840002927b8c20001bd518610000d668c30800072b46184000355a30c200019ad18610000dd28c308000569461840003947b0c20001aa3d8610000a51ec3080006e8e618400028f730c20001ba514610000,
0xce24e488000629272440003147b9220001493dc910000e51ec488000629452440003169292200018a494910000b49ea488000524f52440003187292200018a394910000a51ca488000624e524400030f7292200018a314910000a3d8a488000628a524400030e52922000147294910000d668e4080006a8f72040002947b9020001aa3d8810000d3d8c4080006b2e5204000334729020001a7b94810000a3dca4080006b2c520400034f629020001493d2810000,
0xc528f50800062d27a8400033593d4200016ac9ea10000c524f50800056927a84000334a394200019a3dca10000a51ee5080006b386284000359a31420001bc518a10000ce28c5080006ab462840003597b1420001ac3d8a10000d51ec508000628f62840002b47b1420001acb18a10000d3d8c5080006f145284000338a294200018a3d4a10000cd1ca50800051ee5284000359629420001a7b14a10000ce29248800062949244000318a392200018a51c910000,
0xc518a28c000628a514600032f524a3000147a92518000a518628c000528a3146000332518a300014928c518000cbd4628c00051ea314600028c518a300014528c518000ce1e528c000628c294600032f494a300019798a518000a30c528c000629493c4000359c55820001bce28c10000d62b46080006ab4a304000358a3d820001aa51ec10000d51ec6080006f14a284000338a51420001bce24a10000de29250800067149284000378a3d4200019c51ea10000,
0x28f6294600014a314628000cbd8a31400051ec518a00028c528c500018a494a18000c51ea50c000524a518600028f528c300018a518518000c528a28c000629251460003387a8a300018a3d4518000]
def tripleRow (i : Nat) : Nat := ((tripleRowPages[i/32]?.getD 0) >>> (45*(i%32))) &&& 35184372088831
end FiniteModuli.Base420
end

section
namespace FiniteModuli.Base420.Triple

def frontRow (k i : Nat) : Nat :=
  (if k=3 then triple3 i else if k=6 then triple6 i else if k=9 then tripleRow i else 0)%2^(5*k)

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
  | 3 => 1
  | 6 => 301
  | 9 => 1070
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

end FiniteModuli.Base420.Triple
end

section
namespace FiniteModuli.Base420.Triple
open CubeCRT CubeCRT420

theorem triple_of_cover (h3 : ∃ s,Covers 3 3 s 0) (h6 : ∃ s,Covers 6 3 s 0)
    {A : Finset (ZMod 420)} (size : A.card=9) (zero : 0∈A)
    (gen : AddSubgroup.closure (A : Set (ZMod 420))=⊤)
    (non : ∀a∈A,∀b∈A,¬IsUnit (b-a)) (cube : Cubes A)
    (ht : ∃r : Nat,3≤(A.filter (fun x => x.val%30=r)).card) :
    ∃ (i : Fin 1070) (B : Finset (ZMod 420)) (P : Fin 9→ZMod 420),
      Cubes B ∧ Function.Injective P ∧ (∀j,P j∈B) ∧
      (∀j,(P j).val%30 = ((tripleRow i.val >>> (5*j.val))%32)) ∧
      ∀j l,j≠l → ¬IsUnit (P j-P l) := by
  obtain ⟨X,ad,⟨T,pre⟩,sorted,least⟩ := canonical_triple size zero gen non cube ht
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
  have eq : zs=[0,0]++T := (List.cons.inj (e.symm.trans pre)).2
  rw [eq] at path
  have tPath := ((path_append_iff [0] [0,0] T).mp path).2
  change AllowedPath [0,0,0] 0 T at tPath
  have lenT : T.length=6 := by
    have h := congrArg List.length pre
    simp [ad.length] at h
    omega
  let p := T.take 3
  let q := T.drop 3
  have lens : p.length=3 ∧ q.length=3 := by simp [p,q,lenT]
  have split : p++q=T := List.take_append_drop _ _
  have routes := (path_append_iff [0,0,0] p q).mp (split ▸ tPath)
  have base : RowMember 3 [0,0,0] := ⟨⟨0,by decide,by decide +kernel⟩,by simp⟩
  obtain ⟨s3,hs3⟩ := h3
  obtain ⟨s6,hs6⟩ := h6
  have m6 := advance_by_forest 3 3 (by decide) s3 hs3 [0,0,0] p rfl lens.1 base routes.1
  have m9 := advance_by_forest 6 3 (by decide) s6 hs6 ([0,0,0]++p) q (by simp [lens.1]) lens.2 m6 routes.2
  change RowMember 9 (([0,0,0]++p)++q) at m9
  rw [List.append_assoc,split] at m9
  change RowMember 9 (0::0::0::T) at m9
  rw [←pre] at m9
  obtain ⟨⟨i,hi,he⟩,digits⟩ := m9
  have bound (i : Nat) : tripleRow i<2^45 := by
    change (_ &&& (2^45-1))<2^45
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)
  change tripleRow i%2^45=encode (X.map coordinate30) at he
  rw [Nat.mod_eq_of_lt (bound i)] at he
  have row : readRow 9 (tripleRow i)=X.map (fun x=>x.val%30) := by
    rw [he,← ad.length,← List.length_map (f:=coordinate30),readRow_encode _ digits]
    exact List.map_congr_left fun x _ => coordinate30_eq x
  obtain ⟨P,inj,inside,pos⟩ := ordered_admitted ad _ row
  refine ⟨⟨i,hi⟩,X.toFinset,P,ad.cube,inj,inside,?_,?_⟩
  · intro j; rw [pos]; exact Nat.and_two_pow_sub_one_eq_mod _ 5
  · exact fun j l ne => ad.non _ (inside j) _ (inside l) (inj.ne ne)

end FiniteModuli.Base420.Triple
end

section
namespace FiniteModuli.Base420.Triple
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
      let t := lzTag 7 0x127000814008550082300576004940084400803000870052400555008230004600004008340080300507008140058500823004c6004940084400803005a60052400025008230086500004008340080301010008140085500823005660049400844008030087600524005550082300036000040083400803004e700814005850082300066004940084400803005960052400025008230086500004008340080300040008140085500823005760049400844008030005700524005550082300046000040083400803004f7008140058500823004c6004940084400803005a60052400025008230086500004008340080300887008140085500823005660049400844008030087600524005550082300036000040083400803004d7008140058500823000660049400844008030059600524000250082300865000040083400803 0x37e34b25c2ab2fc32b36b24b8bc33b8ab29b2dc2cb35b23b27d34b1ec2ab2ec32b36b24b38c33b8ab29b2bc2cb35b23b26e34b25c2ab2fc32b36b24b8bc33b8ab29b2dc2cb35b23b1bd34b1ec2ab2ec32b36b24b38c33b8ab29b2bc2cb35b23b28e34b25c2ab2fc32b36b24b8bc33b8ab29b2dc2cb35b23b27d34b1ec2ab2ec32b36b24b38c33b8ab29b2bc2cb35b23b1ae34b25c2ab2fc32b36b24b8bc33b8ab29b2dc2cb35b23b1bd34b1ec2ab2ec32b36b24b38c33b8ab29b2bc2cb35b23b51807822b5b88995b820b5b88995b821b5b88995b819b5b88995b8 x
      let c := t >>> 4
      let y := x >>> (t &&& 15)
      if c<128 then lzTape n y ((out <<< 7) ||| c) else
        let (run,z) := lzDistance (c-128) y
        let d := lzTag 5 0x26000074000e4000a300104000c3000b4000830011500064000d4000a3000f4000c300094000830001000074000e4000a300104000c3000b4000830004500064000d4000a3000f4000c30009400083 0x17b13714703701913714703715913714703700913714703702a13714703701913714703715913714703700913714703716b13714703701913714703715913714703700913714703702a137147037019137147037159137147037009137147037126056 z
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
  | 0 => 0x23cff75d819f86638cd19fc52bf50badd8b4b0ca78ee7f2e54c50da0297d8c33df42776879ea25bd7ae145bd616dc2f8ba2cb2cb6f1724dd1fc4754cfc52668cda96b3d6502fc659d90b94121deacfc03a04914b1b52e4238452f76bcc5e0ddeb769067734db30066d06e2f38fb743614cec4a5c8f4fc30bc86554ae5e7d74a878d6c5f21c117544bbfbd40609f5a04e6dafc79fceec27820c889d6ef4916cfd35a2f45211654c499f57cb045f6b63d0eb08842faba80c13eb7217b7216656fa463c0beddc96ddf478a0566324a8ebfc0c7862435f898f13854f3b74f1733a07719f073e9fc5ce580b01a9459d6a77501b7eac620e920d8a97e827a391cbe49ddc5b816e11e29dcf738512fcc08b23a0dc7f38864310fa7aca2fdd952939abef67eb8776546445961fefba01d39c95723e4f6282ffa37d62e37a1ec867234403e963c14f18dc765cd59636e733c17add9e86472eec22248a5dbb0daf0b560d9e166321e3cb35f4ed137392f42dc09536b13dc3be9c8dee3ef6a2f99c84d8c161cd3bf75ce0c44402683f5319376da1df69e92788d4fc60fc55c0899473ccc31f93380c7389c00109303426c4188ffd3822bfe2a9a0c2e4e9fa69146f2e6578d51bf53e5e0fd04f153e5f0ee756fdeed2118ea32bf8d7efa5fcf0c52fc9251935430011175f9e1f132e7f66bd909743ab02f2de2cb2d8a047f6e59971831033d63c3c19aee7f0cda831bb25418d1ecdc15f4aeb2a6839e01094ae7bbf97897ce71f5f2038ca8788ef56cc9ef0323a5925b32b2e1a9c2dc203f498f5a7118f834dce9707c4530ae69cd3622b0d2531f32f96d7213ae2587c09114bcc4a3aee32d741f2d75d2d761911b04de222c398ae0328af48f493a4c0966006ec444cd60a644f3b74fac9163c4ca5a6cc5910484631dc17a6486547d81d6cd8a454f15fb762b279958a994a56
  | 1 => 0x1aae7cdcd79b8c0c35b74952f8228c59930e5c9affdbba7c18114bdd84318820fb46313b492905fd023603a877a3acdb12f76a60120acfbc3e70c29d5633cfa2031ad76dd59f3578469a3ec46fb0e769b0873946d39c69bdbc6b72696e17fdda89058b145cbb7b2be8f1c9610f9fb706174738d9062e6d79fd361d69ae950c298a39d1c423897617ebe3f3feb8c9430163b35e25c1b1f5b0f7a0b936a4cb49b1d5d6c2d0651c021e768b384dfee6566e148709bf22ee9180e30833f0dd796a1cc426bd18c2a381f720005e0f0d0643eee4664b3ed13cfdc89bae59f721b0b26cb1017e0a1ccca9e7679fc7588507a2fbfc96505dbcedd20875059767c2c0cdc7b3746ed702e98b2a3fc5965b1d6501827e7040198f3837df866dbed3e3745b9598734f8f38ece59f823d2e74e4b779f62cca9e76aee6f15d9a6d5d43868336ccf8b8244c9d446cbb564aedd88ee9fa72b4a4728e0b04588e13c1189911729faa78780f143f15776a6
  | 2 => 0x137f5a2aac8b0a6a8c88333f0adab2995dff595f47ab27e49f1e947aaadfb561595ea43e4dc894f97a31eb103443ac555a82e0755ec7e35bfadbfb7f6fda98b2953a2b31ec8e9171355e626a60e733399134b0f8947896a9186722e179e419ac2ec666fb4b00b6190147b1e144a72123d0fa73f073ba8f4379174ceef53b86262e68e6562b9a0acb2e239e3f9c75f38e607493e93a68e8dd8777a9ec9bd89171e67033da190e98cfdbcbd0eddf27fad384373c7c23c4f2b15eb317a176ac9af033edc8c6320140ab83c9e2c0b4da8a0ca20789e01874585905405b4290f039a5081f8ba8f72b21d3b8eafdc774d77d83d2a1b813949c03ea1640421cc0bec05f2e3f384b762b006e4c61843500bdd8f11c7ca427c23ec995376831b4e6e3c350446701c5d13bb93bbb34d8aa8a5f76a2d776
  | 3 => 0x1a6d6960211bda79c403664fc35da1795c35d2c37d2628651e8ff27eb8cf9978ab4a179e0b51df464ab805063096e6fc9383cbf97bd1ff0e2316ddb496edfbf5c937a3ae852f11f8de17f8ba1ff0fc01e95741213dbbd93c1ebcaf0a24e6f175a8fcda5adbb790be954abc1c8fc782a21f6154a867328d6d90a945d75012d1a5bab4a270c3aab2fab5ce29acd4362709e06993278e27952f006bb0ab3c7c8203be1177cfd8b43047eaafd1a4457a9da9e39fcce57f83f5e6f9679e12803dc5dd4a3514c115ca992741c1270b515d5077049658f2c910af6e9eac27ab9fd29c39d288997714cad8d95b1115f5537fa6bdeb3ab28579426c5f8ea6400b27576b7ba3e4e5a7a69cccf364f748974e670b068d7a7d4027e3e03d8eac67cc16e637e8f72657ba391701b75b55ecbdcee719d7c9502231ad42c59d53b01a74f4379af6d835fd5087abbf566ec1805118ab3c9e6de73be6b445e8c361509123df561f43a028cf3c8fad53f11dc908fe2e1f9e5eddcf6187abc80e4d8d32dd2a6fc2cc8695e84b8069058c2fe9575b54a9ab3dc87edc270d6c573c08f3178b76b0aba99489f55e2b815108f1bfa359972c36ce20303a557dec95aae65343765ec4f0ab70d7cf084773e880a95ef29529f0c0f2375c1db4f2cf3def9e4dddc86957e664d0d1b560d632af640ada3003b0eff824f2f4c98d5d30ef784a7e7eb8cc42d4670bdabfe145c6b46792450fade7a41de638614fdd5cf17fab9af9cf71785b6e26d195b344f0a47e9fc36bca9c520cf3f0542293c3e1086e1e2d746fde3f8ae7be3e273f6e362defb50370d1316276a58057ee910602045dc429e68fa0edf91b101edf176b353319e0fafbb55d649511d763f164678d367f61741e7197678e3535fe7af5dbae9de7a22ec6b93656d595c874c1fc8d7b7b8e0b6dc5dd1144183b5bb4a2dae9655b3b5bb68ed626ef433c5569b97fe23f0b71cd65b7d6ae09fce7fbe7ec39523432a6591323c48dab1edb47bb1faa9b4c520c36208073bd29f535706af65f6f64884883a72d79f3cd39091aea120daa08f532dd9869e926f09e63cbdbd9e5603cfc68dd1d583a63895d8b6c0be8954756abe678542c6b589167a456409e40e91ad3dcb41c6eee505f43d10caee1cb9b3e7dee52ba9ed4d2a24f7daf79e91a9fa994ef576af90bd8e20c28708a1513748cfe9064c75951eb3e247aa2f291659bdbb2337edb169f885f386567020aa3b4f6f9977c63c01435b9bf062091a9c3b5e0b4c5673f06bb94cd06a9326071a87b34e118c55dbfb0d6c6025fa380b679b0daa7c07a29af28def0a9f8056a67d58dcd6c6bb3eab6ed8dc7440984004099dc01c335a76fad451642db93be302d4af6efb24a88282098be729fbb7923dc1faa4879ea85b7d6a71edf44c38d03420936aaf7dd34c9ce068eb390235a9d56a694080e2270f7ac555fbd9fa98ab5a6a2a66
  | 4 => 0x212332d86bbba75ba559e0b5cada7c5bcd45b473ef6f9cdba1aeb0a2dd04570e02a5a058538720ff8a83792aaf6df5772f7ac6a892c758ea678c2d3ce619d74d644955f493de2c315d0e60159fae60a77e556d5d543500160e805abd379a9037ed44ce6623dd7da36a30d6de5fd550082ab6a3821cad4e4caef6f90f00a79df6ed0534d08bcc82b6c00a777c512f8d1cbd26b97a18afa3a694472bef593838fd82445e760f715cafabd4aaf2040306b183b00d0efb10303768e8ce27b11ab8e297ed4f505d440f04962cebf8302bc23ab890f356395a23f488f52be3d76b8f5d21211ec3a2d82f6baf7266940f1555932b62b53851aaf0a1610d4f56669ab49be01a69141a55603af32b9ad5407d162199c74f799c7a7d1364e5a8797126dc09e3ee9c7151ebd9cf11ddb97bbc31e140983c192f2a45aae4578f5289e091006090c12abb9a782eb90402c5a79c2fda30e3c17115571ca91004c5a7955e938ab42489f93873578e4a31673882464098d671d503b7bc7c6fec1846e7735e76402743d9e836208fcd920457c877e5ddfd7114782a242f0f15237edbc45375361bf150d4ae9c2c2ab0b8556b5b5ab151db3589bb2f28073f6bf84209a776bea4df07b265e43ef623f62218c9e264a6de3b09c0347f34c6c7773f765570a955b0c385471f26b5ede12aa6a9c177662a66
  | 5 => 0xb6d9569797913bd334bed74b91f4a8ca797e034a2b09c3f86d74a9ae941ac07d2ba84548c98dd1e078faa82ff6827d836ca78c5a5e93d541b688e48ce40577edd00c2d274e3d30d3dfbf01c0864d31062845a357a141124e1c31ff7293c3c54d39559bb4100cc6348d8f35a4593b5a8162782d21876dcf7fa18011f55a3a7aaa281559441e7d5e8bc8868669c39970f3e17ea3bacdc299adcd5ad47db6b61e75a4029a96a9bcd5351cd3616ab6d85a8db89cd85b96ec41b6f643aed927728ded523d647959116e076ad71e481b1c9a1d3a4868f3f648305a32546757e13d7e534e9367b792ae506716204417dbef5d3e569f030dbbaa9a0b45bbc3ca37f1588343c7f51a9e7f102a7b415f58122d6f278e08c86792f84d44139dd34f6570fa5a3cae5d395e3287797a942076be97b5a9917cef9160c75e55bd08d24f1fe27c12add0c1b1afbd9afac482cccc2f82b3f5cd74ce07a251e43b246d21d45298227f5664aad1b7051383d1dbd0d851e60b1ebf9bd4470a9eaf7b16d1893c61fbca564f9b20e0b30d40a444e6746f6cc0e66f1fce7fbe7ec3b038657f0471949aa470bb6cd61537a3eace31d0dd7631d5b19adaba9c84838ff8e69f3e07a14aa9ba78bbacc6a93765f446aaa82072aa8f079e5ef0242156ca9d8c984574c5dd2d20f56aaa6fb4cd77897115ff140dc030ae1c9b7c157307adffb8ab042089db50c8aeadb327756a01522f75b933c348b5e192ad5e1229567e2aedbb6
  | 6 => 0x12caade00108cecf376d6e7efd2dc0c5387b7cb3ba6aa6895ba94e6378c41681359cba7b03ca5d1fc62b61934ad491761012c764dcaba59b291bf46fde3d3cad87bf5ef99c4ba10058afff123775b2371aec306037e6a60c9d30f3226b34671dcd0a268cddc025612c08a58ccbf6a65bad905ff665fb55eed23d88200ac3e0b7bbf07b0689d3f8b2421838324736151e22deefc1d1059a730665bddf8f645df5e0c9bb7d3f47127cc6edbd9b22279185034e2efa3a54aa5267a772e0fd4751c176723bcb762a04fa65ec58388ebf00a97362a5b6dec2af47347be54ece79c291e703ad0b3ea18596269ae9a91640ecbc491ef4f5203484dee71b29c36e0537878440e3dc44777335b9d5b894c65f11c9e01363a85d2271f02fe94c70d5e0622973e165b177662d1703c7b41df0fd6198af3077c3ef74cca96ae042d20ef87ebc4628e0bfc6f1e49314465f3d7b11262dd71519d630ac6b22d2bf60b04fee694e5e4513ce2e18026e0ef8e7348b9160c8a8b5afdd3fc4051eabf328bff27ebb03bbc1d4096c00a7e82adce5914b61d11105e37f72a44b635bb5dcd6a6b460dda2ef17a9f1af906eb97b6fd7836537c4113587ce3fd0de42db64591ff6e4b1afa7a7314ec2f87c4c9eb503c1e29fb989f05bddde6e792dcdd1f389648a30070e6e88f4cbe1de627f9b437c6333450786962cd4b65e498291a849c9c3c08824e5ee5c21f72f3524d1f1a03f1687cc9fe31fea5c1b68e3fd0afbf34d51a07c6e8e2a404073477cdacd6d8ddc142b8ee56dc36a94a5aed3ffcef784f22192dcb52d1aa50a1f7dade9e60225b0dbae9071b92d16a5426f7ee2bda97afb33fd29b0fed0c6fa716010a2f9d0a0e3d0a777ef14a70e84e9f143ac43c08657e25900815864ee17638fc5adf29c8cc5a4e84f80689f4f6d31d00f4d5f5a8301cd19c505a2279de679c57bbe24d640f134ff3000a7745c9a7416158207c2d4f1083bb317ba28a558e8b8c1439e1cdfef68ef2cc39bf1c1b8fb6201cdfece0fe12a17652563b2aa311647502a8e9c5023e8e638c3169be42ca22f460d682fd358fb0ee8b65139839c04ede0fbeea31ae76f4efb4c2b6dabcdf5db9f361fefed1dfe4aa3ce1a39062a6f12d13c8b3d223c4de7a71f08ef4f6c4a5a722f62b271317048b17cf0b44730c623e242f9b4800d3e1dd4fc452e8f700ab3f356097bcdc461a44887addba89ff754e9e19db135be270273460dc09da137c3f34013f4eaac2aede8e03494f8602bb15916fd535b14eaeefaa4c799ec51db0e1bba077e0963db4f2f78c44fa2ba52bb5bec4ce8d74b7569cbb6ee76e8e288f6f2674dccfb82fb29084ed10e4c3e8d556ed555a6af4b8bfcd02aaaad5f32aedc87aa01e081d483a7db8e80c0d58e69901b9f3f35bbac45dc36ed759b28d650a076586556043efcd73636829f55a5737db46d7633e1a148f8b21427f97d7308ac324df22b832e316380dc94b7bc9e3f89c648ee7c91dd001b93909eec20a59323e094f6f08a9defa262ec7491a588ee48a2f394d874d0df3c9453482cf689dc6cf03c567955124ed6207f9849e170f53b411b41e040a82aac0a4374951147822782957bb0253e2eeccbe41408b2293dabd8f869670a44108f00a61e7806b443f60761da98840224a5a08e787c36defbdbbb675d2acdbddb6f3dcdb77db5a3bdc5076cd6cea9c69180bd78d68718126c3189e761e33b0f03f16dfa47efbdc0a071b34a1958b262e01ebc6435311dde1164a6f12245bdd014de91ed014de8f7ee04ddab4f40f61fd8f7a0f5f4915114de9a1ca6f979f11affb16c98bfeb117541980b12462faac70c04445f6f7e1e12d24c4b08f26c784b87d7c8f130025bb3ac166104843bcb17fcb9a9e3cb2058f2c3a05a9c13ae0ea88edf55bd3b9fce953d0b7e4f3046e1efd9f85df561f2f05d4cf82ec5a1fc5462460442c55d7d4ee7f430746ef460dd8a4b1ec9f0443e61ec2143897eae42000e8d5a9af9a2db9b776e202d43dbc9aca60b644e67eb814e6aa187c465542a2d0c1d6c3d69a1c6f434d75d0d351f55b37868be6dd545356a743bccd2d594c99855aa713d00a0197ded7357224d2ba64539bf5bf373453576fb4182a4eb320a3dfce621e85cf9535743d9c8666310f3c5543ff52544a9e09513c27d8e0ae6bdd4418e2a6192f9c29b83d309c7053e20e49366292ab73cc17622aad5533684aa39e055ab0e0add3136db17766
  | 7 => 0x1ccaad09d920119e86a3f77da75ffb04d8ed01baec4f7217f0d896de57d4ac94b6dd9ca89abaa5df1d60ca29ad180444ce90224744abdd69926fc7df6b0a6df8da9b7e4893fce37fc667bab7bf1fd99c414764313c6a6c1fb29be4d976d95fb99547d1719a0d60bdd23cd786a0d81ffafaff4a0198cb06d6bba8ca925d3bdee2218dd17a9d0b5bc7240ca59347da74254d6ab4bdd22a7765f0f6d7957364d64272a84994e542e51acd4010dbde2f474dc809cff161dd81cb48dbe1bd2ff8385cde25989d661c0eaf1329c56ec5b4500f6ed24bc6029038fe5f8821253618273f27207e2f70a2bbd6ec58d2c92ce5ee9577f8547c5dace7e0d7f139aa70e671cbc8f805952168dfa31c5c61f4ee0dbe6bf1c1c459d169091ce8e2b62faefc57270c384635ac754a19e6c8f329bcb6a6c1f6737926d5b2b747d141e1c2db479ac2e1132140ea3c280a1ee5a1b776168d46efa66740b5d9718ae71eeffa58afb8f6f09953cd0210459a538a22c91124ca1eeadbc4a8436def374af65f55e853e8b042270bcfe1b42e5e9b7258bea3fcdc508116a83d06024ffbc930ba670b06174f64c2e24059338a89bb9825dda02fcdc15a25694f243033802954fd7a3a913f2b8dbc8ed7e48609902c83adf8e8f37326ad957bdc256e7c6a8c378bb928633d92f6a4a1f6d40b178799215ae0fc1e87d7cf2040333f3db4053901fbd1a6752c6c4393820087d3516e6b0706e86db10f989a60c1a3288595f4cd3c22eec7b73ee8ca869ebd6734f20034c5e87d4b502b74c49e732ab76a68212c10599f58d59f7e1a3609b91c168d77bc90142bbd976b254b687217981d95776951adf6eca81316ec45dfdaa70d07089d35a21038ed439687baec2139c5390b442d06da96b9b54dabe1c9d59e92a0e07120542df81c030a382ad4d624d86059f8a549b26b256aa9ab409c0c298ab5fb87c2966e22aeecdb17766
  | 8 => 0x12ef9d940d4f79dc885f0e842ff6b6332d7e4881114a0ddf8759c4f540c559c0ddf57ab7ae038ef06e287b328d7c0809f1de4a3cecd44852aba2aeecc2872834d5022dca8056b9be9d1ad79b97144d3dbcbd228d930df96c86062cdbac3d9d7389e5ef3738f20de15fddd3b2b781376dbc3dc8df4956522e5772e0ea7c1a0dfcdf4f74d5e4b89655d4007d9a0835c04c175917c3da7cff8312b42a67b1113a62ff4cb34132bf4b69d3862b36765b7bc2d88b262e8b2cb657ef6544317168f6f554fed83b9e2fd0e08a5d3169b7f2d111d75650270d63305cc74e081c915b906c5def86119fd73673b6eddb36e1df659fb66ef06a5fed7af8da3af31555afd32f2a5ace9ef4e2bdf8b5562badfcf10d3eb9ed3d89006d738c559310c95f4a739fb0ea8dfdcbf9a269d8b0de460cf25b93c2db71c162c2c2209b28a3e6bebd09a8c9ab02229014c37dbd7bdd06ef4175566c5b01dabff51d36f781015d2d0c50fa1e6b65f54dcf46ba9648d4b0879bf374b7f1ed02af90822acdf9669ab326a87627b33dec471e73ad61406cc058d7591e6cab98554f117bcc1d12433376370a5fab744b76a8906d9b6ede21876b745b3004356cb56b101b6eb386dbec7056f6a2f2b06a0db0d4836e55396e5ac923e6f53cdcb2717a8dab5fef1afc8c824a48ccec653d91121a3b6b493c6c455afd71ae9492e41f28cf9db188e4457c98a511e38a4dc059318221865c937e756ba3c9c2afa0977f0ce38ec79a297a089fc1bb1b203bbed7ff24b752ebd3fefa3a06e95b3426c25e8e2af0756aec9ef2bfe2eafbbc326d6abf9f55cbd28fbc82f470750f295e19127f5772b4af25568f12d1cce1ba6b4b9b4041b993f7b5ceecdfe5d25f2eeb4ca9ef327fbbd3ae727a73e75cc77d13c151f0091ce3db77c81ed952c805754b96d4d95780886f7ce55cdcfd6d23eebfbbe7a8c1144d03d2695fb6e92621f6dfd1f8ad9c86e03976b0794fe92c7ba3a6ea9c941e1d25a3e06f5a7dd0480d9c75cc807249065d39515ce6d5c03ffa2cde580e69e70db7389a3d37a44e79e41d85f8e0ef1b5a32e1feb44bbab5356881178614b20579bb2f66db1a0bd3a806a2f780d0eeaa9421888f89c341791aef7c2927feaaaeb21a3c339080ad386453710d84f577c60d033b5a86c8e6f67157275d3618273f26549b26732b554cd22d6f63d26d68705ab6c872d0a55ef3422aeeddb17766
  | 9 => 0x32420b1d4905ec90ac173f3c14a82cb70435b57376eaf66bddeeed755f4e76c8c78eb6ace5c39e0aa55dd2e341971f1b08fa39e7b9cf79fa330a29dcb8b31342669016eb6d791f3cdb711513bfa54d17535b669aaae70dd556d8d61f7cb799e6dba64503704ae438bbfdd3a06c448b7fa67b3be94a07ed987f83f5b8b89730ff87c9b55470f0f961907fc326f7694c4bb2ab2dcc03e29389c88304f316907c675eea47792abf5def18f1474c044d6ad661170db34a56c559124a0c873a092f8752027c4dd9ab4b6dad2dec48aafe4ca3b92a6cde4e404f35e17ed48180c26675fd33adab334abf4a10957e8e7afcf6a72ccc617f1aed75e353596abe375f37d7dbed5ceac585366579c1418712a334f84e695e4cb5a629c2d65b3153ce6406b48a6df147f28f410bf5ca06f42c474276e54ae506da7d3ee161f7ccd92bcaf34045a22207dabf5b5703ba297bb093e12b801c88b36155700fb1154f2e157755c2552d74c52afbb09bc591360ea80534ef17ba4d438e0291aca6654efee2cf7f0c262abc19bb9c717cdd897b16ceb10fc9c221d44f138071998289b1afa8055f8f94ca5ca31d7f0dcb6690e2fe265672c57e782ee70c598e750397db925e05b73f6ebef736deb102bfb9ef7751e7643309cd9c34f148a8102ad76d849aa2be4c42e83696d1761d45d4b763e0b6ec7fe6f704b7cfbc85788c8bf0d93d347809cc1d670889b4f162af457c80de2cbbb3161423b7d05b069001015873babcb14c184351fef18870ab1ae19654c46ac48252f6b87b070f2460c48672c1c3785b6f588f8eb78b3f65f4285d0f1e51601fa3a599c53700f21228395b7a4f34143830dd8f85f23454b38fc435de6b2d2f1769580bbccf8f0a2d2c0b5977b2162cf607c6793245c4c61a6ba22975834c269189892f18f0d031ced4411e5c7ebe7f46e60864c4ab1e53e8f6f80a9ece00a42486af3adaffd370e4d99a8f32390b3f21cbdf43bf60544d5cad1674f13f5637c5cd916b6b5d05909bb37481e84f1623f6e7f386ec55dab5f5e138ab272e3f8a75605fac8f472397c936fb1ddc7f14d4c648b5eed5fdc459fa98abbb17766
  | 10 => 0xc9b12b57287d57c6449fa24c857f408ffd3e161a591c263420a753a92dc1800bddd621837f6e151ef6ff4a88dc21797e379ed5d1d54d7d5183633c5ffbbb17606f364cf402a5fa0396193a87d9f0ec7eeadf7db17b5371b7e781be35c331ba2e191d9510c8edb0af5057d622d5795f1c3256578310c843cdbc0deecc2117a0059e0e2c00a3b1e62251712ad6a7016b3e07b92d914ff57caeb263b3a8fa4e9be9ed43c07ee1e3fdfe3cc57f1c417bc5c8fd083f9b417e81456ff471f7c988dfb81b48a062f57ee317a3cdc5e73ab514cf94ef6af78d59acabf494cb542c6c880e2f9b923bdafbc1caf35e45d1eab12d1e69e1befd4644bab99926a684cbbf385909b279007bdbf37161c50218bbdd5bdcf85504946aeb7b99b31718f3b744304a28ab46c3cca9e76b44461eaf38a0d5e3855573caf66d9efbcdd8f85f3a8ab676fca57c9a9ed9949ae960159529dab2a54e5156eadd10a6b748d2c6ea4188fd7cfdafe161938fcc81fb21e624ccd6bf5b4f60102887a397c936ac80b21581a638151575e1e206b63d554706cf8a4048a55dda9889bddbbb17766
  | 11 => 0x97655f2bb5e5c7d1e3f2e3d169e283d478fd75df1d460c703ec22691eed8e82952a9069e7b9ffe3489ff8bd087c5de9b2e04ae2d72d2016b0f14eb3a3a48a2b7f6ad61acaead6dd1c4eff17090d0a532fa2f619270d60bd0955f7dd816f54af9bff864c577750cc4876e2a23c0615f4cd3c4c7320e66c5273ff1b542ff1f2d914459de435b3806e1e46ff16d2711542d3ff198dfe3404abe8197d65ae5e242895c6b4aa1e893b882996bdc41df5295d2eaf76ed66300340a80dfc3a2d4c09910809daa6e7fc39c54ee1c0d0762d3bf9291a9fe9eecc591360e1ea417b4f5c4c93587b53589505972f07bc4c44333151dfd332f47362abc1a87b869d8bd89ad9b7310e3d97619d9c4f79aba7c120057c2f5021f301d236c7b103c5c2dec1ebd7fe4c32bf76beed0448f0b4531feece0bb37c96db4a016cd9580058656572a2de8bfb3c176f4bbbb1f70f911ba896198502eea7f14a56c7720ca1ba88b68455a72dd8a4119701ae40926c5d57b83183fd4ef8bb622e887521eb916e1fa8b6339fcb8c03a7df8d0d18b727dc7caf976cf2f8ec19cfe9f8b4408dd68615a97948ec2aaf7d4916792e2d48f591829596b2e5c605970bee59711e5acbcdd091716e48a80459757114f12ddaec16dd0c088b0ba2016d96596d4452fbb17b17a6a78a58caa784ef417ad3cbc6009c64ef2f6a0971275375d7649d947af5eed6eaebdaf8fb9f1882dc6a487f92aff381ec01ec53c165a61002733eb1ffd7a4beb00efa8933db48fa6cd24587b7c9991dd18fda3b83a4778bf477331802467af47c3c17d34bcde7a51b5d49133e2d961caa058624561f1586e9586ed64840eda3b1ad716e3a8bf9aee84db00c876e3215e665c340313377aee2ab751c147ce24af89352dc543cb76a057f4eb01a254406a400dbf53bf7ec6e0f156a406f4f037d6fe5ef836ddd6a857ce2a8b593121bf70af8bcb01d85b0b258ab755194e108fd0e9c5d252735cc47fe3ace92e341801381bb17cd655c7bab9eae90699c86c16f1a9962269fb288ab0fa05198a14167e18bc4bbb313bf1e0affec751c17a1e0b3aee99dd03fb6c3e70d5dfedb11bf37f210415a7b07c063a1c2ce1c165a610076af7a7117859c3a80b31df4992cdddedb36a5de13a70b4f8073947be15aa17c965553c624b4052cc82d4a0e0495a2ca5cba2d0b85171ec2da8ba62e8b2cb05793f3120bd69e2135ec09975ed49498af01791f5276962e8c09afdab5b76ad6ddfb78782cee806fa3c6447a4d9fb2f74a5ea2e03c6013ccecaeb55574e5d0607fa28abc452f7823bf9431140f757c4bb9bb23bc372d334db338071a4336cc80f235c4e4715a5450e02043754a4adb82c8f6d9bfc1a8c1ed33673651f4cdd5248829fb0caf80f0242a6e88c30a754a08ec49b521189b2a96aac5df4c545aa6295776a6
  | 12 => 0x24851df7fe9529036c78df11e33f475b029b92537d226a29e9fbe92df95f49f6c08266d7d86d8975c07ad51b7518c0df8c93ff6d59df115080c286c6ff193406f83aa656d35d4dff2e735e1d2687275a7e4bffbe87365fd6b7cd239a073171e04ec522c27fefd23af38559a6f1cb5e1f7f90bead88dbcddae4f687ae6ffade412a84f5c553bc05d640d1da576e62a030ea8a588ab73beae44a23136cf73ea8feacfe2cc17fecf931e9c2a89b9a99b91a1aef2c2e1d640425a702b1bc218ac3aac20a1e1d8005429ce1622ba88bbf917e1d71b4d011360807f564c12998d3bf7c5afb66e89de11b5ae26ca5f248c39bf9736148a7ffebc9770431591f8437c83ab07eaa3a893a00eac36c25c3163d6dd252104ecc0aad3d09531bde30ab3fe0a80dba60c3aff5b852f2fdc80696536a3c83135ae1ce225f74f3763f3a60a99d3d3f0f253cdde31a1eb450c006f1aab41e5ff06be2ba792e24d5fb787868e22add638f351956dd75b68b461de7f4487d1d98f735da73787b767848bf471f66e1d8733220495239ac935be90363c03164338a9c534642688c28531aeb36e4ab26af14f804ddcee79881c859f36d83b3ac44372d334db339d9b1487cdb33e1bbc1a87d90c2ec96191470026323467116be31e051f4cde2de5a0db5617467d6d878e5a1c6787b632e8f212e3a9e71c447a8d2af3d3c427de9e6f115a95ba0aea96bab136e0b6e253221095c3ac44d825dddee15709516a98a43fbb17766
  | 13 => 0x25d931663a3b5875b9c3f5badddcbf35834773d7afeb831c86f07d82f8b3cb188219d82f9737414472886f8d31982ef29da2c01331a26e57d3f6bd3f4e48eef1a1f6a99d36f56ae3ed72d23353bf2bfad4effafcf3cf679f3f479a3f107e8e72cf9b1cc9fb0a058886efa67bea73df666c57ebfd70dbf463967a67772d1a86d1a17c970bbfc95f873c085ba7b002b172fc5dbe91cbef41b22c35ed00994eefbd91f318a0e0a55921226b67f55461443c4a6c302ce18effd2a9e1c070343f64f129309fa7bb31610343de6b765ed8ae57a435eec3c20c3c647ee48cf24376c3c3b51481ebd8af337b7ca5afa00ee42875ba95dd1d17f38bef156d9d207b4f40e354ee9f21e4f609b84c5d857896dd6bef35c90aecdc81bf1f67e1ea44d1a0339ef112ef37daf9a93ff34687d579e0bb78311ceecae0dde0db0e810f4a5e94a894bc4bb1e7f15ff05c95eec17ac5c2e2c5e2ab58bc0350dcb50de6abb1eb8f55891f91fb17be7e805818b9c8b26a949fd4f0e3d4c383cda62da471a6890baf17a4b4225e7a26632d70bad2839fe2cb2d8aa7c1c1144d0597766277e1231ec10b049c7bf3a7678af7e473642e7bf6622fe4dac6726e6ae5ee78cbdcf2587a0b1fdf51625e7e198c7840fdf86943ba4260cb09fa448d78caf0564ddde2c26ec7ec26a77f363907473e8e730e8e51c11e973a739adc7651575dcca9e9c7360f376f78fc607f39f93c0e01c8a53f66d99f064343b3720296832eed23684e2ad47eb2f5b91173ab811850f052c7820282802222a7da8235c656928441473924da931813980202a8e3f7025522d6e13c54a5485349d583d45df744cb49d14745a3809b43b724bbb317651c167ea62abff776
  | 14 => 0x12efa2f87dad764e620ed0f17e3ed9bb1177fbbbe1af6985bbbf200aeac73f10e628306c443fd617f1bf4dfec6cf0e84aeae937d0fc5dfb37c3edab01debb0fbd9bd1b6e3a9b125a346fbd98a9c7660c6fce5df2bfcbf885e2e2435444f3a106137eb85ac6a11df0ca9ee2f862da0b2f87db6977400d2cf129e5e0f34979ba09bcb23f3dd9684a0ddbe0679777538bbeda35dd997371c0233ece93649258a3d8b44318df4e07df4638282a21dd00e1805b309c567c2b95dbff66c55b5cf4b9da2985f6cd95497ecf054f4e387ce8829dfee3bf9ffb8d10f98e382a09bd1a44b509294eb11166f9513036a4fb54b36baedd88ee9f8608978d74b8b7516258c4ba37cadca9fc3c30c0545e50ba0326d7cba43af463d4fd5a8fc53fd4137b3ed1c26f875ac26f87e0853a259fd87c143482084989d3e336296d4ed0bbe7eb6f4e4591ead83efba10c0a2e6ec454a10cd8ab9bd48f03de5e9e4572c791eb1ba4b1ca1f5f761eb1fb9953c188e7114f9b377836d272d01e0305810109d966fcdc551c14a703e6d9e27cdd8f89d08490d424ce28a6b988a80d84b09c53638f4fe8ecc23ff7007d0fc51e7c1ca5bb15334c3f2284c26a6cb44c544265df1214439678aa0742c447f3a6d7f047ec438ec53a9e1922edc2343254a736453fcd02124da93981364d988787ba88ea23d553737389e252a1f09bddbbb17766
  | 15 => 0x1597921860a7e3a74276e6f9db67c5d8cf81ed1f626c5905d44dc97060fa7443099ee23865b3378268d3ace1ae792ee26482430f2a79da6772d68bf90bf61cf7ec321c89d839e09b7a5dc061487e343f3cbf2d94fe294ac5e73849eac89ea32ab196ec5b96508e4d8747f8b3a059fce0a79da94f180d093b1ae135838fef2a900cfb519073954836b4006bd6a82da97dd25b3c8ba0fbe8e4d5d5db3e0e0a7dea36176b508831196770f801b74858ce26fa3956b3e559e725dbcecfbd274864a3653a9aa77bbca949a3efb10c12dd4254f625972afed9d100223cf0bd447ae83b296551fa0c75812d32ae8db8fe6dd413d8b6e6f6e7a0372d334ee873ba19900e0a6a8832c55af634ed9adfa359bb1177f6adbab4421e7e1d6e2c0a1f626b5625358aec08217002e6de2d32974cc5954a5f76296c5c449ffb4db7ff7cffb5ffd810faf2ef69584d4d86ea6320a96ea9387490edc8f0f75117696a3785aedc2ca7a1aab436a54869abd6229ff5a9f8ca3d4393522d5a87e41b44f76224fca61026c9ddd51dee23245bba78380e98bba81252a9de96712abff776
  | 16 => 0x1ef71afbfc654c5b064c50070731e35f176281ef0390e88e65f2de1baef478df7fdd9c77b5f461be244dbff664409d8c035db99fc3eea8713a3d2f5d7d200798bc554b21637e7db6fc35b9b4055b2e09825f27cbb60750798fbd7777fe449fe3dd2bfe47765a9ff32e6b7c675ae46cb98cf7c2ff3226b7699be8d35c024758177060a3ef8073585afc3e037e7bf80df8fe14dbeb8548da552e077a6792bc0802efd7e29317ebbc074037e670657fdb37c630b489e2522d347ba25dbcecc2018358c996f90cfd60c48bc3e8829d59c49bd78f78647fed9d1023347991abc2aaced4b9091c38460ea11e6b08d5ea11c3cd717b550ba132b6e6d1cf01b865dd242330a99850ce080a125c4cd3b7d9606ea2ae929c5515b6d8eb8e73aba3e4f376226fed44751071c9e8005a8f46c04451b21e941565579889bf0e3aac3dda226c700c70051e835ddba586149bd0fb0a0aea276d60a3c978a7fc57238dc4851b98eec526f762eeccd9348d2130769d6d08d04c9c2787a39cc329a1c6a238c80b61f0cc58b32abdd77addaa08cfa0fc00a338e9d9b6640c8300a39b529a028da85636b37b8355548dc819e8fa600553fa57eeab6c556b1958735624da939826c9b3154f1eed5295776a6
  | 17 => 0x976df93833825c623b66ec44dff6d8f66ae8d0c1c98e81ab8934e77b1169ca7b188aa240412efb4b7bba995d6e61efc3617f588edad94b469fe2b7c2fbb5f85fc6c47856f3b703a0652fa13f60ff8cb4b7c0d0e46c5ee9d97fb71fa15d442fa372d9f89b38c4cde48fd32efa95f4766f17c9c4f87c73474b26dfdc92b36eeef421485d019fbbe6714d2ec078959c407ada871c7003141d73c99926c3db61c278a2bd2b1df37483871db7d7849f91f9514a1a075440c8077e5799755ade396f189b57997a3a2af8063fa675d3cd63bc92c6ed7252489ed6cf3110d16e627681e5231820cb145d627b59f27741ba92699b0aa3f8a4db286277ec11f1417ffbc3456ca26701fc3f95b0fef5e6c83a52bb80bbc368d7def0e0a5eec16e4a07a5dcbc0f3768af0d0b3e6d9a6d98415cd8a3e67c4c8cf4dbfb41c36b894c3f551d65ac245dbd0198ede439107b01f641f914a60bb764f818bc9def76203d1cf453117f61fb30d1348fa92e6e17bcb020a00c0decbd0104448149c1e9efbe68bb114ff9e0faae3c43f4c87e892710d910f0a1f96437dc2b1a4391ecc1c14ab80efc477db115aa869b574cb151c0e660e324af811c5a9f06129d7fe4d8893ff659c0d92204f8522af86a59c4abbff776
  | 18 => 0x623e9e08c4d87ef62280a388f6946b3f7043a7656f2e31d4deb187dcf2057cdfd7f920bcbd68ab9ff3beaeaae2992df9726b6b1c21a7cbb27787fbb06b8a7feeff3bd55240452646a0dbd5fdb68e6883d43755107df47588ab1bab7819f059b936cc9b1e9295736cd8bb2778555364cbe3e04337622efe32eef7197ca1854ae01db9cbf6aeee937fad361f484a5727181d70fbb895f5c9bdb56122d46d81bd3e5f51637d29ff56d3db9b17e4fd437999491e2ff59a3fdd0a54f143720087e28e94d463249be388c5fb8968db12c193bf282712dc7faeffb207c6f203786ceff66cca8284492d52901549d920116a2c50959afd41b7223cba78a946943fda9006f09055dec45e97957a8ab2a128c2baf51c8f055359f3a714a40ca8543e103f229017bc0b5a104565ac79b631360abb70381f7006d3b4dd9348bcf5006798887fc4c291bff3aa4078960848153f29dc1364d897fcaaf03b860240fb196bbb1489b3c4bbbff776
  | 19 => 0x13b69a0bbf338c7b12421c16f8fbef7e7a1b625cd3869b206fea6fe98baeac53890288cb54730d4f039c355bfeacdfe9d5bfd362efc6fd728bf57f9cebc5719de8f8e3249be6f2fdeba0eef864efdb4dafffbe6b8aa124fd1d8e9685b1a880288953568de43836954655682f9fceb193667dc0e19419e45183cdbdb8b9d0cb3862ed1ef9c51046c4ab364898b1cb3e1e9e35ed3885f26dbff45efa7314792f1934eaf47ddbb475f2e6bfb5e46d5b46bead89351dcb669e4ab577e5fc1dfaf86fab1e2655d0829fed77c3d28ca8a6c4bfe3442365f2e92c4f57788ffe61224ffddfe7768ff8754f10491974aaede5c7796cf8f3d2d2ddc4e6f7ce200ff7cbbff6e7712551cd6d74d40c9070246f39d490bca374b3fb5d07612c54041da0d3475bf2280ab92b025502de1136cf607e7d09b9b1c251c14ab3f1779b66cdb7e07cf37e5e7e80c50444152d4bd11c7e9a8d4fd0701dce6bdcd34e94ec36d88bfcdc9ad9aa5a07e6b01dcb111ffd6472c9500c353dbe876f89926b6c00d11847013c26de234d86059fa809b26cc453fe785528e06493659e2522abff776
  | 20 => 0x5fff420ba2d8193adbcfa00a7fb0c7626b44e39e68eb3924376bd835a461505ff52df137dee58b20210e1ec714f7c814a9ee5fc4bb9bb14081b96ef81a8a8ff14a75e61ec98f52c9b87ed180d575ae4c67a433d1c670f43b2b93994a75cb1b700711df09308d9f827bc45d2bee8224826c9b3fc52fbec0ff16bbb47b1b17af5f12fe8b1a5e3094f8d4bac8328c8375da89dd4cef70e538ebf59e8e5eb235fb27af451fba0102ce264897cd95a32e2bd602bb17d78d0b1d2163a79eed09f2742ca3ad7fe553f3c59a2a950918cab377a55203800d472a1a9575580d2118c6b9bbd1ac9bb61a2225d3382960136a420bad6b18c6b57bff50fd497723a5951d4319029405c2ec205e8a4f9ce32ace8595584565caad3d9372e3f3f4e3df6741723928dbb6975ffc164caae71f1b65aaa33ec58dc886829e4a891184265d8aa8786139c14d0e4ca55438b3011960726c55459c514abbb776
  | 21 => 0x977437e8fb7b20edec22a5db1e2bd4c895e5c4d869420efad6e8e48f2c73d2594bae4aeb2e3068a2da2c3ec2f995c098e0d93f431a3d2875a58e8592ffba047ec62eb77256a60f7ee7687800d4f3dad8fadf4bb6f807fc74789a9afc19775d887845f09cefa3492f450794b08fb7f7e66be2494a0fd38c59b06911c0d16e090784e3a3c30e22b743cf201c4e158ac25ac1f2fa32dbbb150bcc01ec724fa844963e557021b5dace3306dabf7178523194f1ccba54697b861b18e79225f1b900eecc52db79bda3b927d6486d2fd52c6dfe0ce318e3d4f84d0f308bcc73bcf24d1e52d132953600f8bb62eb8ac3599683aa0e449c78ae38b60db8d78742aecfb6d8fc044b22d018d78ac231c5737662a27e51c5eed84316e962a92c5735651bacad93adbb0f602f5a726446983c2a8eef66d9b420aa4bdccdb97f3ec4c8010670829912732206068db9a442599164a810e3b54bb26454ddae475228f8a25c95fd25baedea79ab61846c18abc98eb227bee285963b9ea585088dc725273393e892cc015459c53119b66c9b1135b2fc28b5dd8932d26c522fbb776
  | 22 => 0x1b0bd1b676f067b58c27c6b9c39f9d79a884569e9cbd6e4754d8e45c8bf93dfebf3a974ca80efe3398d4a016afe80b8fd7f02d3e121e90937f9a6c2d44232db6f16f71e62f7fd2ac3063f3bff9938afd5f900e22fd70abb720b7572927359fc91d46d7715c2918e2d76a2d87516ebe5461469fd8649ced11f6070ae9263a572e58643fc7f56a1531481762953d9a2e408782adfb3399ab8cefa36e704cb074bc01e625f332b67442ee95fb5a94b915b8ca00759c6957fc2cfa5dfcc5f21ee5ee1f30f3f90694efa7aec9917fff62f9f698bf62836ec44dfc05fad25e08e19762397e9497387b0021fe56c3ac738231be7ee6f9e3cdebeb11d5c32eeeeaf935dd9ca089a3a40c242078ee96e24ca5dfa0bef742596d5b175c1b8dc95e9cb1d6cf69ca9f6824638acddeb7a83b663de4d864c57a35c5515ed454bd4563a8af6a282fd8a7e2318414ddaaeca10dd88ac9d6d0a9b32659958612b15265a9c148b4d936
  | 23 => 0x825fa3f74780fd3c76b0efe32a1b207d6213bf6c68df65e27f7c37ec594dfcfc7ffe972dff53a89115da22c343d229c62fcddfa1434158c7f153d8d086446c9c83e91080178c5933274087dfa3aaf749a87e33a95c843ace21f09f468f394b0b3ff495fc769d5f395aec2f8e990c22b71b7dd4bd615b8cfdcaff24db69fadb69f24c1177f6ed5f98d44768a418fc987c86ff58847a35db5bcc455fc687b339e4832fed6e3ba843fc6f70c3990a249b8a7fc4bd1eee96e2fe96d5255e579e8847af4ecaac69cc08b18e6b1a7cb3e7d62ce83ccfba5070c61406741fb04afc65daabf5345c59858d9b16bb83c46ddb0871eddc4f45a61051e514ab031652a980083bc88ef430597e34264785d1b722dc919f2723b50849ce22a67b5338f7de2c02da1cb6d9dcd05d0789add9958ab51fa8a5e6c43fed440bb1786af4710ff1fd9a2bb2f3feb9cbc7f2331fdb0825d05c8c225fd41409ed04572b80525fd054bd376aa38e88ec829e4cbfa3cefe694dedcc9e7b0adbd2cfe3c9e7bf4ca5a6c6feac596a705ae70c7ffcead53ff94b56
  | 24 => 0x39b2644dfd5dea394bfe2b2a2be9597ad4e90fffdb9b84dd807df81402b4525722fedda88836ec5823da66865cec488fe44554a9e16994b4d8dfb66c537e332bf4a81053890f5676ef43fb762b52cea79958a994a56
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
def t0 := verifiedTree 3 3 0 1 0 301 1048 0 214
set_option maxRecDepth 14000 in
def t1 := verifiedTree 6 3 0 1 0 0 727 0 362
set_option maxRecDepth 14000 in
def t2 := verifiedTree 6 3 1 1 0 0 575 0 477
set_option maxRecDepth 14000 in
def t3 := verifiedTree 6 3 2 1 0 0 531 0 584
set_option maxRecDepth 14000 in
def t4 := verifiedTree 6 3 3 1 0 0 380 1 86
set_option maxRecDepth 14000 in
def t5 := verifiedTree 6 3 4 1 0 0 188 1 149
set_option maxRecDepth 14000 in
def t6 := verifiedTree 6 3 5 2 0 0 422 1 236
set_option maxRecDepth 14000 in
def t7 := verifiedTree 6 3 7 5 0 0 437 1 307
set_option maxRecDepth 14000 in
def t8 := verifiedTree 6 3 12 6 0 0 365 2 99
set_option maxRecDepth 14000 in
def t9 := verifiedTree 6 3 18 7 0 0 363 2 149
set_option maxRecDepth 14000 in
def t10 := verifiedTree 6 3 25 8 0 0 306 2 211
set_option maxRecDepth 14000 in
def t11 := verifiedTree 6 3 33 1 0 0 199 2 272
set_option maxRecDepth 14000 in
def t12 := verifiedTree 6 3 34 1 0 14 932 3 293
set_option maxRecDepth 14000 in
def t13 := verifiedTree 6 3 35 1 14 12 760 3 494
set_option maxRecDepth 14000 in
def t14 := verifiedTree 6 3 36 1 26 19 1003 3 766
set_option maxRecDepth 14000 in
def t15 := verifiedTree 6 3 37 1 45 13 601 3 930
set_option maxRecDepth 14000 in
def t16 := verifiedTree 6 3 38 1 58 18 472 4 192
set_option maxRecDepth 14000 in
def t17 := verifiedTree 6 3 39 1 76 6 411 4 331
set_option maxRecDepth 14000 in
def t18 := verifiedTree 6 3 40 1 82 0 257 4 395
set_option maxRecDepth 14000 in
def t19 := verifiedTree 6 3 41 1 82 5 292 4 477
set_option maxRecDepth 14000 in
def t20 := verifiedTree 6 3 42 2 87 8 435 5 180
set_option maxRecDepth 14000 in
def t21 := verifiedTree 6 3 44 5 95 3 436 5 282
set_option maxRecDepth 14000 in
def t22 := verifiedTree 6 3 49 5 98 0 55 5 293
set_option maxRecDepth 14000 in
def t23 := verifiedTree 6 3 54 1 98 0 804 5 488
set_option maxRecDepth 14000 in
def t24 := verifiedTree 6 3 55 1 98 81 1335 6 416
set_option maxRecDepth 14000 in
def t25 := verifiedTree 6 3 56 1 179 25 1266 6 815
set_option maxRecDepth 14000 in
def t26 := verifiedTree 6 3 57 1 204 50 1301 6 1165
set_option maxRecDepth 14000 in
def t27 := verifiedTree 6 3 58 1 254 74 869 6 1425
set_option maxRecDepth 14000 in
def t28 := verifiedTree 6 3 59 1 328 2 631 7 217
set_option maxRecDepth 14000 in
def t29 := verifiedTree 6 3 60 1 330 27 673 7 414
set_option maxRecDepth 14000 in
def t30 := verifiedTree 6 3 61 1 357 19 590 7 559
set_option maxRecDepth 14000 in
def t31 := verifiedTree 6 3 62 1 376 9 229 7 619
set_option maxRecDepth 14000 in
def t32 := verifiedTree 6 3 63 1 385 0 269 8 120
set_option maxRecDepth 14000 in
def t33 := verifiedTree 6 3 64 2 385 10 446 8 246
set_option maxRecDepth 14000 in
def t34 := verifiedTree 6 3 66 8 395 0 304 8 324
set_option maxRecDepth 14000 in
def t35 := verifiedTree 6 3 74 1 395 95 1428 8 847
set_option maxRecDepth 14000 in
def t36 := verifiedTree 6 3 75 1 490 48 763 9 242
set_option maxRecDepth 14000 in
def t37 := verifiedTree 6 3 76 1 538 29 533 9 402
set_option maxRecDepth 14000 in
def t38 := verifiedTree 6 3 77 1 567 28 638 9 607
set_option maxRecDepth 14000 in
def t39 := verifiedTree 6 3 78 1 595 47 487 9 728
set_option maxRecDepth 14000 in
def t40 := verifiedTree 6 3 79 1 642 14 312 10 147
set_option maxRecDepth 14000 in
def t41 := verifiedTree 6 3 80 1 656 16 225 10 223
set_option maxRecDepth 14000 in
def t42 := verifiedTree 6 3 81 2 672 8 370 10 355
set_option maxRecDepth 14000 in
def t43 := verifiedTree 6 3 83 7 680 1 217 10 400
set_option maxRecDepth 14000 in
def t44 := verifiedTree 6 3 90 1 681 8 763 11 265
set_option maxRecDepth 14000 in
def t45 := verifiedTree 6 3 91 1 689 69 1190 11 610
set_option maxRecDepth 14000 in
def t46 := verifiedTree 6 3 92 1 758 14 457 11 758
set_option maxRecDepth 14000 in
def t47 := verifiedTree 6 3 93 1 772 17 732 11 941
set_option maxRecDepth 14000 in
def t48 := verifiedTree 6 3 94 1 789 16 492 12 186
set_option maxRecDepth 14000 in
def t49 := verifiedTree 6 3 95 1 805 9 383 12 288
set_option maxRecDepth 14000 in
def t50 := verifiedTree 6 3 96 2 814 9 410 12 406
set_option maxRecDepth 14000 in
def t51 := verifiedTree 6 3 98 3 823 7 420 12 499
set_option maxRecDepth 14000 in
def t52 := verifiedTree 6 3 101 5 830 0 83 13 38
set_option maxRecDepth 14000 in
def t53 := verifiedTree 6 3 106 1 830 7 645 13 203
set_option maxRecDepth 14000 in
def t54 := verifiedTree 6 3 107 1 837 33 576 13 400
set_option maxRecDepth 14000 in
def t55 := verifiedTree 6 3 108 1 870 15 732 13 563
set_option maxRecDepth 14000 in
def t56 := verifiedTree 6 3 109 1 885 44 522 14 229
set_option maxRecDepth 14000 in
def t57 := verifiedTree 6 3 110 1 929 12 381 14 328
set_option maxRecDepth 14000 in
def t58 := verifiedTree 6 3 111 1 941 11 192 14 384
set_option maxRecDepth 14000 in
def t59 := verifiedTree 6 3 112 2 952 2 436 14 483
set_option maxRecDepth 14000 in
def t60 := verifiedTree 6 3 114 8 954 0 317 15 102
set_option maxRecDepth 14000 in
def t61 := verifiedTree 6 3 122 1 954 7 468 15 254
set_option maxRecDepth 14000 in
def t62 := verifiedTree 6 3 123 2 961 8 393 15 356
set_option maxRecDepth 14000 in
def t63 := verifiedTree 6 3 125 5 969 3 214 15 391
set_option maxRecDepth 14000 in
def t64 := verifiedTree 6 3 130 1 972 0 292 16 109
set_option maxRecDepth 14000 in
def t65 := verifiedTree 6 3 131 1 972 15 503 16 270
set_option maxRecDepth 14000 in
def t66 := verifiedTree 6 3 132 1 987 1 364 16 335
set_option maxRecDepth 14000 in
def t67 := verifiedTree 6 3 133 2 988 6 412 16 403
set_option maxRecDepth 14000 in
def t68 := verifiedTree 6 3 135 8 994 2 361 17 105
set_option maxRecDepth 14000 in
def t69 := verifiedTree 6 3 143 1 996 7 282 17 208
set_option maxRecDepth 14000 in
def t70 := verifiedTree 6 3 144 2 1003 15 425 17 324
set_option maxRecDepth 14000 in
def t71 := verifiedTree 6 3 146 2 1018 11 384 17 424
set_option maxRecDepth 14000 in
def t72 := verifiedTree 6 3 148 7 1029 2 230 18 78
set_option maxRecDepth 14000 in
def t73 := verifiedTree 6 3 155 1 1031 1 235 18 148
set_option maxRecDepth 14000 in
def t74 := verifiedTree 6 3 156 2 1032 2 400 18 229
set_option maxRecDepth 14000 in
def t75 := verifiedTree 6 3 158 9 1034 4 434 18 323
set_option maxRecDepth 14000 in
def t76 := verifiedTree 6 3 167 6 1038 1 428 19 144
set_option maxRecDepth 14000 in
def t77 := verifiedTree 6 3 173 9 1039 0 450 19 245
set_option maxRecDepth 14000 in
def t78 := verifiedTree 6 3 182 14 1039 0 445 19 319
set_option maxRecDepth 14000 in
def t79 := verifiedTree 6 3 196 10 1039 0 146 19 367
set_option maxRecDepth 14000 in
def t80 := verifiedTree 6 3 206 1 1039 0 489 20 100
set_option maxRecDepth 14000 in
def t81 := verifiedTree 6 3 207 2 1039 0 298 20 148
set_option maxRecDepth 14000 in
def t82 := verifiedTree 6 3 209 7 1039 0 323 20 186
set_option maxRecDepth 14000 in
def t83 := verifiedTree 6 3 216 1 1039 5 373 20 304
set_option maxRecDepth 14000 in
def t84 := verifiedTree 6 3 217 1 1044 8 665 21 173
set_option maxRecDepth 14000 in
def t85 := verifiedTree 6 3 218 1 1052 2 315 21 242
set_option maxRecDepth 14000 in
def t86 := verifiedTree 6 3 219 1 1054 6 249 21 298
set_option maxRecDepth 14000 in
def t87 := verifiedTree 6 3 220 3 1060 1 414 21 357
set_option maxRecDepth 14000 in
def t88 := verifiedTree 6 3 223 6 1061 0 397 22 111
set_option maxRecDepth 14000 in
def t89 := verifiedTree 6 3 229 2 1061 2 414 22 173
set_option maxRecDepth 14000 in
def t90 := verifiedTree 6 3 231 9 1063 0 450 22 248
set_option maxRecDepth 14000 in
def t91 := verifiedTree 6 3 240 4 1063 2 410 22 297
set_option maxRecDepth 14000 in
def t92 := verifiedTree 6 3 244 17 1065 0 378 23 88
set_option maxRecDepth 14000 in
def t93 := verifiedTree 6 3 261 6 1065 0 415 23 195
set_option maxRecDepth 14000 in
def t94 := verifiedTree 6 3 267 7 1065 4 439 23 270
set_option maxRecDepth 14000 in
def t95 := verifiedTree 6 3 274 14 1069 1 425 23 341
set_option maxRecDepth 14000 in
def t96 := verifiedTree 6 3 288 13 1070 0 309 24 85
def sizes3 : List Nat := [1]
set_option maxRecDepth 22000 in
theorem full3 : Covers 3 3 sizes3 0 := ⟨t0.down,Nat.le_refl 1⟩
def sizes6 : List Nat := [1,1,1,1,1,2,5,6,7,8,1,1,1,1,1,1,1,1,1,2,5,5,1,1,1,1,1,1,1,1,1,1,2,8,1,1,1,1,1,1,1,2,7,1,1,1,1,1,1,2,3,5,1,1,1,1,1,1,2,8,1,2,5,1,1,1,2,8,1,2,2,7,1,2,9,6,9,14,10,1,2,7,1,1,1,1,3,6,2,9,4,17,6,7,14,13]
set_option maxRecDepth 22000 in
theorem full6 : Covers 6 3 sizes6 0 := ⟨t1.down,t2.down,t3.down,t4.down,t5.down,t6.down,t7.down,t8.down,t9.down,t10.down,t11.down,t12.down,t13.down,t14.down,t15.down,t16.down,t17.down,t18.down,t19.down,t20.down,t21.down,t22.down,t23.down,t24.down,t25.down,t26.down,t27.down,t28.down,t29.down,t30.down,t31.down,t32.down,t33.down,t34.down,t35.down,t36.down,t37.down,t38.down,t39.down,t40.down,t41.down,t42.down,t43.down,t44.down,t45.down,t46.down,t47.down,t48.down,t49.down,t50.down,t51.down,t52.down,t53.down,t54.down,t55.down,t56.down,t57.down,t58.down,t59.down,t60.down,t61.down,t62.down,t63.down,t64.down,t65.down,t66.down,t67.down,t68.down,t69.down,t70.down,t71.down,t72.down,t73.down,t74.down,t75.down,t76.down,t77.down,t78.down,t79.down,t80.down,t81.down,t82.down,t83.down,t84.down,t85.down,t86.down,t87.down,t88.down,t89.down,t90.down,t91.down,t92.down,t93.down,t94.down,t95.down,t96.down,Nat.le_refl 301⟩
end FiniteModuli.Base420.Triple
end

section
namespace FiniteModuli.Base420.Triple
open CubeCRT CubeCRT420
theorem triple_profile
    {A : Finset (ZMod 420)} (size : A.card=9) (zero : 0∈A)
    (gen : AddSubgroup.closure (A : Set (ZMod 420))=⊤)
    (non : ∀a∈A,∀b∈A,¬IsUnit (b-a)) (cube : Cubes A)
    (ht : ∃r : Nat,3≤(A.filter (fun x => x.val%30=r)).card) :
    ∃ (i : Fin 1070) (B : Finset (ZMod 420)) (P : Fin 9→ZMod 420),
      Cubes B ∧ Function.Injective P ∧ (∀j,P j∈B) ∧
      (∀j,(P j).val%30 = ((tripleRow i.val >>> (5*j.val))%32)) ∧
      ∀j l,j≠l → ¬IsUnit (P j-P l) :=
  triple_of_cover ⟨_,full3⟩ ⟨_,full6⟩ size zero gen non cube ht
end FiniteModuli.Base420.Triple
end

section
namespace FiniteModuli.Parity420
abbrev proj7 := CubeCRT.right (M:=60) (Q:=7) (by decide)
end FiniteModuli.Parity420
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
namespace FiniteModuli.FourteenPacking420

def residue (t : ZMod 14) : ZMod 7 := t.val
def differences (a b : ZMod 14) : List (ZMod 14) :=
  [0,a,-a,b,-b,a+b,-(a+b),a-b,b-a]

def fit (a b : ZMod 14) : Prop :=
  a+b≠0 ∧ ∃ x : ZMod 14, x∉differences a b ∧
              ∃ y : ZMod 14, y∉differences a b ∧ x-y∉differences a b
instance (a b : ZMod 14) : Decidable (fit a b) := by unfold fit; infer_instance

def law (a b : ZMod 14) : Prop :=
  fit a b → fit (-a) (b-a) → fit (-b) (a-b) →
    residue a=0 ∨ residue b=0 ∨ residue a=residue b
instance (a b : ZMod 14) : Decidable (law a b) := by unfold law; infer_instance
private def r0 : PLift (∀ b,law 0 b) := ⟨by decide +kernel⟩
private def r1 : PLift (∀ b,law 1 b) := ⟨by decide +kernel⟩
private def r2 : PLift (∀ b,law 2 b) := ⟨by decide +kernel⟩
private def r3 : PLift (∀ b,law 3 b) := ⟨by decide +kernel⟩
private def r4 : PLift (∀ b,law 4 b) := ⟨by decide +kernel⟩
private def r5 : PLift (∀ b,law 5 b) := ⟨by decide +kernel⟩
private def r6 : PLift (∀ b,law 6 b) := ⟨by decide +kernel⟩
private def r7 : PLift (∀ b,law 7 b) := ⟨by decide +kernel⟩
private def r8 : PLift (∀ b,law 8 b) := ⟨by decide +kernel⟩
private def r9 : PLift (∀ b,law 9 b) := ⟨by decide +kernel⟩
private def r10 : PLift (∀ b,law 10 b) := ⟨by decide +kernel⟩
private def r11 : PLift (∀ b,law 11 b) := ⟨by decide +kernel⟩
private def r12 : PLift (∀ b,law 12 b) := ⟨by decide +kernel⟩
private def r13 : PLift (∀ b,law 13 b) := ⟨by decide +kernel⟩
theorem classify (a b : ZMod 14) : law a b := by
  have rows : ∀ x : ZMod 14, ∃ i : Fin 14, x=i.val := by decide +kernel
  obtain ⟨i,rfl⟩ := rows a
  fin_cases i 
  · exact r0.down b
  · exact r1.down b
  · exact r2.down b
  · exact r3.down b
  · exact r4.down b
  · exact r5.down b
  · exact r6.down b
  · exact r7.down b
  · exact r8.down b
  · exact r9.down b
  · exact r10.down b
  · exact r11.down b
  · exact r12.down b
  · exact r13.down b
end FiniteModuli.FourteenPacking420
end

section
open Finset FiniteModuli.CubeCRT FiniteModuli.Triple420
namespace FiniteModuli.Antipodal420

def embed (x : ZMod 14) : ZMod 420 := 30*(x.val : ZMod 420)
private theorem emb_add : ∀ x y : ZMod 14, embed (x+y)=embed x+embed y := by decide +kernel
private def hom : ZMod 14 →+ ZMod 420 where
  toFun := embed
  map_zero' := rfl
  map_add' := emb_add
private theorem emb_sub : ∀ x y : ZMod 14, embed (x-y)=embed x-embed y := by decide +kernel
private theorem decomposition : ∀ x : ZMod 420, (x.val%30 : ℕ)+(embed ((x.val/30 : Nat) : ZMod 14))=x := by decide +kernel
private def high (x : ZMod 420) : ZMod 14 := (x.val/30 : Nat)
private def low (x : ZMod 420) : Fin 30 := ⟨x.val%30,Nat.mod_lt _ (by decide)⟩

private theorem common_sub {x y : ZMod 420} (h : low x=low y) :
    embed (high x-high y)=x-y := by
  rw [emb_sub]
  have e := decomposition x
  have f := decomposition y
  have same : x.val%30=y.val%30 := congrArg Fin.val h
  rw [same] at e
  change (y.val%30 : Nat)+embed (high x)=x at e
  change (y.val%30 : Nat)+embed (high y)=y at f
  linear_combination e-f

private theorem three {α : Type} [Fintype α] (f : α → Fin 30) (big : 60<Fintype.card α) :
    ∃ t : Fin 3 ↪ α, ∀ i, f (t i)=f (t 0) := by
  classical
  obtain ⟨z,h⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card f (by simpa using big : Fintype.card (Fin 30)*2<Fintype.card α)
  have hsize : Fintype.card (Fin 3) ≤ Fintype.card {i // f i=z} := by
    simp [Fintype.card_subtype]
    exact h
  obtain ⟨p⟩ := (Function.Embedding.nonempty_iff_card_le).mpr hsize
  exact ⟨p.trans (Function.Embedding.subtype _),fun i => (p i).property.trans (p 0).property.symm⟩

private def out : Fin 6 ↪ Fin 9 :=
  ⟨fun i => ⟨i.val+3,by omega⟩,fun a b h => Fin.ext (by have e := congrArg Fin.val h; simpa using e)⟩

private def heads (v w : Fin 9) (ne : v≠w) : Fin 2 ↪ Fin 9 :=
  ⟨fun i => if i=0 then v else w, by intro a b h; fin_cases a <;> fin_cases b <;> simp_all⟩

private def first (i : Fin 3) : Fin 9 := ⟨i.val,by omega⟩
private def value₂ {G : Type*} [AddCommGroup G] (a b : G) (s : Finset (Fin 2)) :=
  ∑ k∈s,if k=0 then a else b

private theorem combine {g h : Type*} [DecidableEq g] [DecidableEq h]
    {I : Type*} [DecidableEq I] (l : g ↪ I) (r : h ↪ I) (dis : ∀ i j,l i≠r j)
    {s t : Finset g} {u v : Finset h} (eq : s.map l ∪ u.map r=t.map l ∪ v.map r) :
    s=t ∧ u=v := by
  constructor
  · ext i
    have e := Finset.ext_iff.mp eq (l i)
    simpa [Finset.mem_map,Function.Embedding.apply_eq_iff_eq,fun j => (dis i j).symm] using e
  · ext j
    have e := Finset.ext_iff.mp eq (r j)
    simpa [Finset.mem_map,Function.Embedding.apply_eq_iff_eq,fun i => dis i j] using e

private def packed (a b : ZMod 14) : Prop :=
  ∃ shifts : Fin 3 → ZMod 14, Function.Injective
    (fun p : Fin 3 × Finset (Fin 2) => shifts p.1+value₂ a b p.2)

private theorem at_anchor {A : Finset (ZMod 420)} (cube : Cubes A) (P : Fin 9 → ZMod 420)
    (inj : Function.Injective P) (inside : ∀ i,P i∈A) (e v w : Fin 9)
    (se : e.val<3) (sv : v.val<3) (sw : w.val<3) (ev : e≠v) (ew : e≠w) (vw : v≠w)
    (hv : low (P v)=low (P e)) (hw : low (P w)=low (P e)) :
    packed (high (P v)-high (P e)) (high (P w)-high (P e)) := by
  classical
  let H := heads v w vw
  have hr (i : Fin 6) (j : Fin 2) : out i ≠ H j := by
    have h : (H j).val<3 := by change (if j=0 then v else w).val<3; split <;> assumption
    intro eq
    have h' := congrArg Fin.val eq
    change i.val+3=(H j).val at h'
    omega
  let val (s : Finset (Fin 6)) := subsetValue P e (s.map out)
  obtain ⟨t,same⟩ := three (fun s => low (val s)) (by simp [Fintype.card_finset])
  let shifts (i : Fin 3) := high (val (t i))
  refine ⟨shifts,?_⟩
  have svalue (q : Fin 3 × Finset (Fin 2)) :
      ((low (val (t 0))).val : ZMod 420) +
        embed (shifts q.1+value₂ (high (P v)-high (P e)) (high (P w)-high (P e)) q.2) =
      subsetValue P e ((t q.1).map out ∪ q.2.map H) := by
    have d : Disjoint ((t q.1).map out) (q.2.map H) := by
      rw [Finset.disjoint_left]
      intro k h₁ h₂
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp h₁
      obtain ⟨j,_,he⟩ := Finset.mem_map.mp h₂
      exact hr i j he.symm
    have hbox : embed (value₂ (high (P v)-high (P e)) (high (P w)-high (P e)) q.2) =
        ∑ k∈q.2.map H,(P k-P e) := by
      change hom (∑ i∈q.2,_) = _
      rw [map_sum,Finset.sum_map]
      apply Finset.sum_congr rfl
      intro i _
      change embed (if i=0 then high (P v)-high (P e) else high (P w)-high (P e)) =
        P (if i=0 then v else w)-P e
      by_cases h : i=0
      · simpa only [if_pos h] using common_sub hv
      · simpa only [if_neg h] using common_sub hw
    rw [emb_add,←add_assoc,←same q.1]
    have decomp := decomposition (val (t q.1))
    change ((low (val (t q.1))).val : ZMod 420)+embed (shifts q.1)=_ at decomp
    rw [decomp,hbox]
    exact (Finset.sum_union d).symm
  have avoid (q : Fin 3 × Finset (Fin 2)) : e∉(t q.1).map out ∪ q.2.map H := by
    rw [Finset.mem_union]
    rintro (h|h)
    · obtain ⟨i,_,hi⟩ := Finset.mem_map.mp h
      have valEq := congrArg Fin.val hi
      change i.val+3=e.val at valEq
      omega
    · obtain ⟨i,_,hi⟩ := Finset.mem_map.mp h
      change (if i=0 then v else w)=e at hi
      by_cases z : i=0
      · exact ev ((by simpa only [if_pos z] using hi) : v=e).symm
      · exact ew ((by simpa only [if_neg z] using hi) : w=e).symm
  intro p q eq
  have sameSum := (svalue p).symm.trans ((congrArg (fun x => ((low (val (t 0))).val : ZMod 420)+embed x) eq).trans (svalue q))
  have sets := indexed_cube cube P inj inside e (avoid p) (avoid q) sameSum
  obtain ⟨a,b⟩ := combine out H hr sets
  exact Prod.ext (t.injective a) b


open FourteenPacking420

private theorem express {a b z : ZMod 14} (hz : z∈differences a b) :
    ∃ u v : Finset (Fin 2), z=value₂ a b u-value₂ a b v := by
  simp only [differences,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with h|h|h|h|h|h|h|h|h <;> subst z
  · exact ⟨∅,∅,by simp [value₂]⟩
  · exact ⟨{0},∅,by simp [value₂]⟩
  · exact ⟨∅,{0},by simp [value₂]⟩
  · exact ⟨{1},∅,by simp [value₂]⟩
  · exact ⟨∅,{1},by simp [value₂]⟩
  · exact ⟨{0,1},∅,by simp [value₂]⟩
  · exact ⟨∅,{0,1},by simp [value₂]⟩
  · exact ⟨{0},{1},by simp [value₂]⟩
  · exact ⟨{1},{0},by simp [value₂]⟩

private theorem fit_of_packed {a b : ZMod 14} (h : packed a b) : fit a b := by
  obtain ⟨sh,inj⟩ := h
  have away {i j : Fin 3} (ne : i≠j) : sh i-sh j ∉ differences a b := by
    intro bad
    obtain ⟨u,v,eq⟩ := express bad
    have collision : sh i+value₂ a b v=sh j+value₂ a b u := by linear_combination eq
    exact ne (congrArg Prod.fst (inj (a₁:=(i,v)) (a₂:=(j,u)) collision))
  refine ⟨?_,sh 1-sh 0,away (by decide),sh 2-sh 0,away (by decide),?_⟩
  · intro zero
    have collision : sh 0+value₂ a b {0,1}=sh 0+value₂ a b ∅ := by simp [value₂,zero]
    have eq := congrArg Prod.snd (inj (a₁:=(0,{0,1})) (a₂:=(0,∅)) collision)
    simp at eq
  · rw [show (sh 1-sh 0)-(sh 2-sh 0)=sh 1-sh 2 by abel]
    exact away (by decide)

private theorem embed_field : ∀ d : ZMod 14, Parity420.proj7 (embed d)=2 * residue d := by decide +kernel
private theorem residue_sub : ∀ a b : ZMod 14,residue (a-b)=residue a-residue b := by decide +kernel

private theorem proj_eq {x y : ZMod 420} (l : low x=low y) (h : residue (high x-high y)=0) :
    Parity420.proj7 x=Parity420.proj7 y := by
  apply sub_eq_zero.mp
  rw [←map_sub,←common_sub l,embed_field,h,mul_zero]

/-- Three points in a single residue class modulo 30 contain a pair in the same residue
class modulo 7 when they are part of an all-anchor nine-point cube modulo 420. -/
theorem required {A : Finset (ZMod 420)} (cube : Cubes A) (P : Fin 9 → ZMod 420)
    (inj : Function.Injective P) (inside : ∀ i,P i∈A)
    (base : ∀ i : Fin 3, (P ⟨i.val,by omega⟩).val%30 = (P 0).val%30) :
    ∃ i j : Fin 3, i ≠ j ∧
      Parity420.proj7 (P ⟨i.val,by omega⟩)=Parity420.proj7 (P ⟨j.val,by omega⟩) := by
  have q (i j : Fin 3) : low (P (first i))=low (P (first j)) := Fin.ext ((base i).trans (base j).symm)
  let x := high (P (first 1))-high (P (first 0))
  let y := high (P (first 2))-high (P (first 0))
  have w (e i j : Fin 3) (ei : first e≠first i) (ej : first e≠first j) (ij : first i≠first j) :=
    fit_of_packed (at_anchor cube P inj inside (first e) (first i) (first j) e.isLt i.isLt j.isLt
      ei ej ij (q i e) (q j e))
  have h₀ : fit x y := w 0 1 2 (by decide) (by decide) (by decide)
  have h₁ := w 1 0 2 (by decide) (by decide) (by decide)
  have h₂ := w 2 0 1 (by decide) (by decide) (by decide)
  have g₁ : fit (-x) (y-x) := by convert h₁ using 1 <;> dsimp [x,y] <;> abel
  have g₂ : fit (-y) (x-y) := by convert h₂ using 1 <;> dsimp [x,y] <;> abel
  rcases classify x y h₀ g₁ g₂ with z|z|z
  · exact ⟨1,0,by decide,proj_eq (q 1 0) z⟩
  · exact ⟨2,0,by decide,proj_eq (q 2 0) z⟩
  · refine ⟨1,2,by decide,proj_eq (q 1 2) ?_⟩
    have e : high (P (first 1))-high (P (first 2))=x-y := by dsimp [x,y]; abel
    change residue (high (P (first 1))-high (P (first 2)))=0
    rw [e,residue_sub,z,sub_self]

theorem subtract_eq {x y : ZMod 420} (base : x.val%30=y.val%30)
    (same : Parity420.proj7 x=Parity420.proj7 y) (ne : x≠y) : x-y=210 := by
  have d := common_sub (show low x=low y from Fin.ext base)
  have zero : Parity420.proj7 (embed (high x-high y))=0 := by rw [d,map_sub,same,sub_self]
  have nz : embed (high x-high y)≠0 := by rw [d]; exact sub_ne_zero.mpr ne
  have small : ∀ z : ZMod 14, Parity420.proj7 (embed z)=0 → embed z≠0 → embed z=210 := by decide +kernel
  exact d.symm.trans (small _ zero nz)

end FiniteModuli.Antipodal420
end

section
namespace FiniteModuli.TripleNormalize420
open Parity420
open CubeCRT

private theorem pair_choice {A : Finset (ZMod 420)} (cube : Cubes A) (P : Fin 9 → ZMod 420)
    (inj : Function.Injective P) (inside : ∀i,P i∈A)
    (bs : ∀ i : Fin 3,(P ⟨i.val,by omega⟩).val%30=(P 0).val%30) :
    proj7 (P 0)=proj7 (P 1) ∨ proj7 (P 0)=proj7 (P 2) ∨ proj7 (P 1)=proj7 (P 2) := by
  obtain ⟨i,j,ne,eq⟩ := Antipodal420.required cube P inj inside bs
  fin_cases i <;> fin_cases j <;> simp_all

theorem reorder {A : Finset (ZMod 420)} (cube : Cubes A) (P : Fin 9 → ZMod 420)
    (inj : Function.Injective P) (inside : ∀i,P i∈A)
    (b : Fin 9→ℕ) (coord : ∀i,(P i).val%30=b i)
    (non : ∀ i j,i≠j→¬IsUnit (P i-P j)) (b1 : b 1=b 0) (b2 : b 2=b 0) :
    ∃ Q : Fin 9→ZMod 420, Function.Injective Q ∧ (∀i,Q i∈A) ∧ (∀i,(Q i).val%30=b i) ∧
      (∀i j,i≠j→¬IsUnit (Q i-Q j)) ∧ proj7 (Q 1)=proj7 (Q 0) ∧ proj7 (Q 2)≠proj7 (Q 0) := by
  have bs (i : Fin 3) : (P ⟨i.val,by omega⟩).val%30=(P 0).val%30 := by
    fin_cases i <;> simp [coord,b1,b2]
  have ex : ∃ e : Equiv.Perm (Fin 9), (∀i,b (e i)=b i) ∧ proj7 (P (e 1))=proj7 (P (e 0)) := by
    rcases pair_choice cube P inj inside bs with p|p|p
    · exact ⟨Equiv.refl _,fun _=>rfl,p.symm⟩
    · refine ⟨Equiv.swap 1 2,?_,?_⟩
      · intro i; fin_cases i <;> simp [Equiv.swap_apply_def,b1,b2]
      · simpa [Equiv.swap_apply_def] using p.symm
    · refine ⟨Equiv.swap 0 2,?_,?_⟩
      · intro i; fin_cases i <;> simp [Equiv.swap_apply_def,b1,b2]
      · simpa [Equiv.swap_apply_def] using p
  obtain ⟨e,be,p⟩ := ex
  let Q := P ∘ e
  have qi : Function.Injective Q := inj.comp e.injective
  have qc (i) : (Q i).val%30=b i := (coord (e i)).trans (be i)
  refine ⟨Q,qi,fun i=>inside (e i),qc,fun i j ne => non _ _ (e.injective.ne ne),p,?_⟩
  intro y
  have n1 : Q 1≠Q 0 := qi.ne (by decide)
  have n2 : Q 2≠Q 0 := qi.ne (by decide)
  have v1 := Antipodal420.subtract_eq ((qc 1).trans (b1.trans (qc 0).symm)) p n1
  have v2 := Antipodal420.subtract_eq ((qc 2).trans (b2.trans (qc 0).symm)) y n2
  exact qi.ne (show (1:Fin 9)≠2 by decide) (sub_left_inj.mp (v1.trans v2.symm))

end FiniteModuli.TripleNormalize420

namespace FiniteModuli.TripleNormalize420
open Parity420 CubeCRT

theorem tagged (Q : Fin 9→ZMod 420) (tag : Fin 9→Nat)
    (same : proj7 (Q 1)=proj7 (Q 0)) (diff : proj7 (Q 2)≠proj7 (Q 0))
    (h0 : tag 0=10) (h1 : tag 1=10) (h2 : tag 2=9)
    (rest : ∀ j : Fin 9,3≤j.val→tag j<9)
    (connected : ∀ j : Fin 9, (h : 3≤j.val) →
      proj7 (Q j)=proj7 (Q ⟨tag j,rest j h⟩)) :
    ∃ (a d : ZMod 7) (u : Fin 10→ZMod 7), u 9=1 ∧
      ∀j,proj7 (Q j)=a+d*(if h : tag j<10 then u ⟨tag j,h⟩ else 0) := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let a := proj7 (Q 0)
  let d := proj7 (Q 2)-a
  have dn : d≠0 := sub_ne_zero.mpr diff
  let u (k : Fin 10) : ZMod 7 :=
    if h : k.val<9 then (proj7 (Q ⟨k.val,h⟩)-a)/d else 1
  have u9 : u 9=1 := rfl
  refine ⟨a,d,u,u9,?_⟩
  intro j
  by_cases hj : 3≤j.val
  · have small := rest j hj
    rw [dif_pos (by omega : tag j<10)]
    change _=a+d*(if h : tag j<9 then (proj7 (Q ⟨tag j,h⟩)-a)/d else 1)
    rw [dif_pos small,←connected j hj]
    field_simp [dn]
    ring
  · have first : j=0 ∨ j=1 ∨ j=2 := by
      rcases j with ⟨j,jle⟩
      change ¬3≤j at hj
      interval_cases j <;> simp_all
    rcases first with rfl|rfl|rfl
    · simp [h0,a]
    · simp [h1,a,same]
    · simp [h2,u,a,d]

end FiniteModuli.TripleNormalize420

namespace FiniteModuli.TripleNormalize420
open Parity420 CubeCRT

theorem equal_of_path (Q : Fin 9→ZMod 420) (b : Fin 9→Nat)
    (coord : ∀i,(Q i).val%30=b i) (non : ∀i j,i≠j→¬IsUnit (Q i-Q j))
    (r : Nat) (i j : Fin 9) (p : paths 30 b r i j=true) : proj7 (Q i)=proj7 (Q j) := by
  induction r generalizing i j with
  | zero =>
    obtain rfl : i=j := by simpa [paths] using p
    rfl
  | succ r ih =>
    simp only [paths,Bool.or_eq_true,beq_iff_eq,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at p
    rcases p with rfl|⟨v,_,⟨ne,h⟩,walk⟩
    · rfl
    exact (Coarse420.edge (non i v ne) (by simpa only [coord] using h)).trans (ih _ _ walk)

theorem reorder_and_tag {A : Finset (ZMod 420)} (cube : Cubes A) (P : Fin 9→ZMod 420)
    (inj : Function.Injective P) (inside : ∀i,P i∈A) (b : Fin 9→Nat)
    (coord : ∀i,(P i).val%30=b i) (non : ∀i j,i≠j→¬IsUnit (P i-P j))
    (b1 : b 1=b 0) (b2 : b 2=b 0) (tag : Fin 9→Nat)
    (h0 : tag 0=10) (h1 : tag 1=10) (h2 : tag 2=9)
    (rest : ∀j : Fin 9,3≤j.val→tag j<9)
    (r : Nat) (conn : ∀j : Fin 9,(h : 3≤j.val)→paths 30 b r j ⟨tag j,rest j h⟩=true) :
    ∃ (Q : Fin 9→ZMod 420) (a d : ZMod 7) (u : Fin 10→ZMod 7),
      Function.Injective Q ∧ (∀i,Q i∈A) ∧ (∀i,(Q i).val%30=b i) ∧
      (∀i j,i≠j→¬IsUnit (Q i-Q j)) ∧ u 9=1 ∧
      ∀j,proj7 (Q j)=a+d*(if h : tag j<10 then u ⟨tag j,h⟩ else 0) := by
  obtain ⟨Q,qi,ins,qc,qn,e1,e2⟩ := reorder cube P inj inside b coord non b1 b2
  obtain ⟨a,d,u,u9,eq⟩ := tagged Q tag e1 e2 h0 h1 h2 rest
    (fun j hj => equal_of_path Q b qc qn r _ _ (conn j hj))
  exact ⟨Q,a,d,u,qi,ins,qc,qn,u9,eq⟩

end FiniteModuli.TripleNormalize420
end

section
open Finset
namespace FiniteModuli.Twin420
abbrev I := Fin 9
abbrev D := Fin 10
abbrev F := ZMod 7
abbrev V := D → F

def dot (f x : V) : F := ∑ k,f k*x k

def gate (w a : Nat) (k : D) : F :=
  if k=9 then -(a : F) else ((w >>> (6*k.val))%64 : Nat)
def axis (w : Nat) (k : D) : F :=
  if k=9 then 0 else ((w >>> (6*k.val))%64 : Nat)

private theorem gate_zero (w : Nat) (x : V) (one : x 9=1) :
    dot (gate w (dot (axis w) x).val) x=0 := by
  have repr (i : D) : gate w (dot (axis w) x).val i =
      axis w i - (if i=9 then dot (axis w) x else 0) := by
    by_cases h : i=9 <;> simp [gate,axis,h]
  change (∑ k,gate w (dot (axis w) x).val k*x k)=0
  simp only [repr,sub_mul,Finset.sum_sub_distrib,ite_mul,zero_mul]
  simp [one,dot]

abbrev Context := List (Nat × Nat)

def combine : Context → Nat → V
  | [], _ => fun _ => 0
  | (w,a)::xs, s => fun k => ((s%8 : Nat) : F)*gate w a k + combine xs (s/8) k

private theorem combine_zero (x : V) (ctx : Context) (s : Nat)
    (h : ∀ v∈ctx,dot (gate v.1 v.2) x=0) : dot (combine ctx s) x=0 := by
  induction ctx generalizing s with
  | nil => simp [dot,combine]
  | cons v tail ih =>
    have hz := h v (by simp)
    have hs := ih (s/8) (fun q hq => h q (by simp [hq]))
    simp only [dot,combine,add_mul,Finset.sum_add_distrib,mul_assoc,←Finset.mul_sum] at hz hs ⊢
    rw [hz,hs,mul_zero,zero_add]

def tag (K : Nat) (i : I) := (K >>> (4*i.val))%16
def col (K : Nat) (i : I) (k : D) : F := if tag K i=k.val then 1 else 0
def point (K : Nat) (x : V) (i : I) : F :=
  if h : tag K i<10 then x ⟨tag K i,h⟩ else 0

theorem col_eval (K : Nat) (u : V) (i : I) : dot (col K i) u = point K u i := by
  unfold dot point col
  by_cases h : tag K i<10
  · let z : D := ⟨tag K i,h⟩
    simp only [dif_pos h,ite_mul,one_mul,zero_mul]
    have eq (k : D) : tag K i=k.val ↔ k=z := by simp [z,Fin.ext_iff,eq_comm]
    simp [eq,z]
  · have ne (i' : D) : tag K i≠i'.val := by have := i'.isLt; omega
    simp [h,ne]

def mask (e : I) (m : Nat) : Finset I :=
  univ.filter fun j => j≠e ∧ m.testBit (j.val-(if e.val<j.val then 1 else 0))=true

def total {R : Type*} [AddCommGroup R] (s : Finset I) (e : I) (v : I → R) :=
  ∑ i∈s,(v i-v e)

def residual (K : Nat) (s : Finset I) (e : I) (k : D) : F :=
  total s e (fun i => col K i k)

private theorem total_residual (K : Nat) (s : Finset I) (e : I) (x : V) :
    dot (residual K s e) x=total s e (point K x) := by
  unfold dot residual total
  simp only [Finset.sum_mul,sub_mul,Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  have same (j : I) : (∑ k,col K j k*x k)=point K x j := col_eval K x j
  rw [Finset.sum_comm (s:=univ) (t:=s) (f:=fun k _ => col K e k*x k)]
  simp only [same]

def baseAt (B : Nat) (i : I) := (B >>> (5*i.val))%32

def supports (B K : Nat) (ctx : Context) (e : I) (S T : Finset I) (s : Nat) : Prop :=
  total S e (fun i => (baseAt B i : ZMod 30))=total T e (fun i => (baseAt B i : ZMod 30)) ∧
  ∀ k, residual K S e k-residual K T e k=combine ctx s k

instance (B K : Nat) (ctx : Context) (e : I) (S T : Finset I) (s : Nat) :
    Decidable (supports B K ctx e S T s) := by unfold supports; infer_instance

private def proj30 : ZMod 420 →+* ZMod 30 := ZMod.castHom (by decide) (ZMod 30)
private theorem proj30_val (x : ZMod 420) : (proj30 x).val=x.val%30 := by
  rw [←ZMod.natCast_zmod_val x,map_natCast,ZMod.val_natCast,ZMod.natCast_zmod_val]

private theorem projection {B K : Nat} (ctx : Context) (e : I) (S T : Finset I) (s : Nat)
    (ok : supports B K ctx e S T s) (x : V) (h : ∀v∈ctx,dot (gate v.1 v.2) x=0)
    (P : I → ZMod 420) (a d : F) (base : ∀ j,(P j).val%30=baseAt B j)
    (right : ∀ j,Parity420.proj7 (P j)=a+d*point K x j) :
    (Triple420.subsetValue P e S).val%210=(Triple420.subsetValue P e T).val%210 := by
  apply Nat.mod_lcm (n:=30) (m:=7)
  · have val (j : I) : proj30 (P j)=(baseAt B j : ZMod 30) := by
      rw [←base j,←proj30_val,ZMod.natCast_zmod_val]
    change (Triple420.subsetValue P e S).val%30=(Triple420.subsetValue P e T).val%30
    rw [←proj30_val,←proj30_val]
    apply congrArg ZMod.val
    simpa only [Triple420.subsetValue,map_sum,map_sub,val,total] using ok.1
  · have flat : total S e (point K x)=total T e (point K x) := by
      have eq := congrArg (fun z : V => dot z x) (funext ok.2)
      change dot (fun k => residual K S e k-residual K T e k) x=dot (combine ctx s) x at eq
      rw [combine_zero x ctx s h] at eq
      simp only [dot,sub_mul,Finset.sum_sub_distrib] at eq
      change dot (residual K S e) x-dot (residual K T e) x=0 at eq
      simpa only [total_residual,sub_eq_zero] using eq
    have fieldEq : Parity420.proj7 (Triple420.subsetValue P e S)=
        Parity420.proj7 (Triple420.subsetValue P e T) := by
      simp only [Triple420.subsetValue,map_sum,map_sub,right,add_sub_add_left_eq_sub,←mul_sub,←Finset.mul_sum]
      exact congrArg (d*·) flat
    change (Triple420.subsetValue P e S).val%7=(Triple420.subsetValue P e T).val%7
    simpa only [CubeCRT.right_val] using congrArg ZMod.val fieldEq

def leaf (B K : Nat) (ctx : Context) (c : Nat) : Prop :=
  let e : I := Fin.ofNat 9 (c%16)
  let S := mask e ((c>>>4)%256)
  let T := mask e ((c>>>12)%256)
  let U := mask e ((c>>>20)%256)
  S≠T ∧ T≠U ∧ S≠U ∧ supports B K ctx e S T ((c>>>28)%512) ∧
    supports B K ctx e T U (c>>>37)

instance (B K : Nat) (ctx : Context) (c : Nat) : Decidable (leaf B K ctx c) := by
  unfold leaf
  infer_instance

private theorem leaf_sound {B K : Nat} (ctx : Context) (c : Nat) (hc : leaf B K ctx c)
    {A : Finset (ZMod 420)} (cube : CubeCRT.Cubes A) (P : I → ZMod 420)
    (inj : Function.Injective P) (inside : ∀j,P j∈A)
    (x : V) (h : ∀v∈ctx,dot (gate v.1 v.2) x=0) (a d : F)
    (b : ∀j,(P j).val%30=baseAt B j) (r : ∀j,Parity420.proj7 (P j)=a+d*point K x j) : False := by
  apply Triple420.forbid cube P inj inside _ _ _ _ _ _ _ hc.1 hc.2.2.1 hc.2.1
    (projection ctx _ _ _ _ hc.2.2.2.1 x h P a d b r)
    (projection ctx _ _ _ _ hc.2.2.2.2 x h P a d b r)
  all_goals simp [mask]

def check (B K : Nat) (word : Nat→Nat) : Nat → Context → Nat → Bool
  | 0, _, _ => false
  | n+1, ctx, i =>
    let t := word i
    if t%2=0 then decide (leaf B K ctx (t/2))
    else (List.range 7).all fun a =>
      check B K word n (((t>>>7),a)::ctx) ((t/2)%64+a)

theorem sound {B K : Nat} (word : Nat→Nat) (n : Nat) (ctx : Context) (i : Nat)
    (yes : check B K word n ctx i=true)
    {A : Finset (ZMod 420)} (cube : CubeCRT.Cubes A) (P : I → ZMod 420)
    (inj : Function.Injective P) (inside : ∀j,P j∈A)
    (x : V) (one : x 9=1) (h : ∀v∈ctx,dot (gate v.1 v.2) x=0) (a d : F)
    (b : ∀j,(P j).val%30=baseAt B j) (r : ∀j,Parity420.proj7 (P j)=a+d*point K x j) : False := by
  induction n generalizing ctx i with
  | zero => simp [check] at yes
  | succ n ih =>
    simp only [check] at yes
    split at yes
    · exact leaf_sound ctx _ (of_decide_eq_true yes) cube P inj inside x h a d b r
    · let v := dot (axis (word i >>> 7)) x
      apply ih _ _ (List.all_eq_true.mp yes v.val (List.mem_range.mpr (ZMod.val_lt v)))
      intro q hq
      rcases List.mem_cons.mp hq with e|f
      · subst q
        exact gate_zero _ x one
      · exact h _ f

end FiniteModuli.Twin420

namespace FiniteModuli.Twin420
private def dictionary : Array Nat := #[0x3333339aa,0x3333439aa,0x3334439aa,0x3335339aa,0x3335439aa,0x3344439aa,
0x3355339aa,0x3363339aa,0x3363439aa,0x3365339aa,0x3365439aa,0x3433439aa,
0x3434439aa,0x3535339aa,0x3555339aa,0x3555539aa,0x3733339aa,0x3733439aa,
0x3734439aa,0x3735339aa,0x3735439aa,0x3763339aa,0x3763439aa,0x3765339aa,
0x3765439aa,0x4333439aa,0x4334439aa,0x4343439aa,0x4363439aa,0x4364439aa,
0x4433439aa,0x4434439aa,0x4444439aa,0x4444449aa,0x4445439aa,0x4445449aa,
0x4455459aa,0x4463439aa,0x4464439aa,0x4464449aa,0x4465449aa,0x4555459aa,
0x4664469aa,0x4666469aa,0x4734439aa,0x4735439aa,0x4743439aa,0x4744439aa,
0x4744449aa,0x4745439aa,0x4745449aa,0x4755459aa,0x4763439aa,0x4764439aa,
0x4764449aa,0x4765439aa,0x4765449aa,0x5335339aa,0x5355339aa,0x5355539aa,
0x5455459aa,0x5535339aa,0x5535539aa,0x5545449aa,0x5545459aa,0x5555339aa,
0x5555439aa,0x5555459aa,0x5555559aa,0x5565439aa,0x5565459aa,0x5565539aa,
0x5565559aa,0x5665669aa,0x5735539aa,0x5755339aa,0x5755439aa,0x5755459aa,
0x5755539aa,0x5755559aa,0x5765439aa,0x5765459aa,0x5765539aa,0x5765559aa,
0x6464439aa,0x6464469aa,0x6664469aa,0x6665439aa,0x6665469aa,0x6665669aa,
0x6666439aa,0x6666469aa,0x6666669aa,0x6763639aa,0x6765439aa,0x6765469aa,
0x6765639aa,0x6765669aa,0x6766439aa,0x6766469aa,0x6766639aa,0x6766669aa,
0x7734439aa,0x7737439aa,0x7744479aa,0x7765439aa,0x7765479aa,0x7765739aa,
0x7765779aa,0x7767439aa,0x7767479aa,0x7767739aa,0x7767779aa,0x7774479aa,
0x7775439aa,0x7775479aa,0x7775739aa,0x7775779aa,0x7777439aa,0x7777479aa,
0x7777739aa,0x7777779aa,0x8333339aa,0x8333439aa,0x8335339aa,0x8335439aa,
0x8344439aa,0x8355539aa,0x8363339aa,0x8363439aa,0x8364439aa,0x8365339aa,
0x8365439aa,0x8444439aa,0x8444449aa,0x8445439aa,0x8445449aa,0x8464439aa,
0x8464449aa,0x8465449aa,0x8555439aa,0x8555459aa,0x8555559aa,0x8565439aa,
0x8565459aa,0x8565559aa,0x8664469aa,0x8665469aa,0x8665669aa,0x8666469aa,
0x8666669aa,0x8733339aa,0x8733439aa,0x8734439aa,0x8735339aa,0x8735439aa,
0x8744439aa,0x8744449aa,0x8745439aa,0x8745449aa,0x8755459aa,0x8755559aa,
0x8763339aa,0x8763439aa,0x8764439aa,0x8764449aa,0x8765339aa,0x8765439aa]
private def pages : Array Nat := #[0x45428c4c4c4c626c91a18e9f766176944242a58a9d869d9d8a8a3636a5368aa5,0x486d4fa1a1a1288b325772946996288b326194424c424245458c423f458fa745,0x23a5456d966da18ea1695e703288368a3636a536914876538e5a767662506d91,0x800780969607800780071515a21565150707800707a2157980078015a2159432,0x150797101010977a7a7a7a7a7a10971010101010007a800715a2156515a28007,0x390303595959590e0606063a4b7aa2150780800797107a7a971097107a970715,
0x13137c09a617791717098359595909098317178339413a030303390d033d393a,0x131383097c039a7c13037c9a1313835c830909099a1313130344037c037c0379,0x9831783098348098348480983098309481717170303137c03037c03037c139a,0x831713037c037c9a13139a4f4f4f7c137c037c9a139a4f139a037c8e17098348,0x80070780157a107a1010977a977aa20780158007077a7a7a1303a61709834809,0x151097a215078097839a1303099a13037c0313039a13037c7c0909107aa21507,
0x8926268935a4352a20852085202f2f85202f9c2f2f9a13037c098010a2801580,0x26278a2735a43589262689a41f3535a489262689262689963535a43535892626,0x20209c2f2f202030892626a43526268585208520202f35a42626892689262689,0x6e748b28746e6c149b7d7d949459755893936b286b6c26202085202f2f202085,0xa04da043438d6b955b74606032322323882374955b60775959946b5b6b282860,0x86981198119898017ba14fa14fa14fa1a196969648919148708d43a04d4d864d,
0x738b8b6f736c18646a8b8b6a6c7b167781810816a38181a396a3010110981111,0x185273525f6f5f5232329f4f759f329f9f785864735f647359599494946f5f52,0x6f5b777846646e52774f4fa18e4fa1a16b5b4637636b633223329f6077946418,0x562aa4357189265589897135562a9c044a583e04047f0f6a956e8a36368aa536,0x2f689c7e9c6856a42626558927821d35a43526558989a40c0ca4712689265589,0x40a73c29333c3c24432956a4202f2f8666309989a435a48956562a92207e2f9c,
0x2d77a7589322879e3137a7001b7b01010b255b2b5b2b011e01011901a7a7959e,0x147d37202654262a35867b01275b5b342e4d2026892aa40c12719c3722312343,0x4d4d4d4da05b95954690466e464646906e7063904d4da04d4d4da0727258936a,0x846d756a76386c84846c6a81085b16119811987711111198017b48954690466e,0x384946466d616e67329b1475149b765975766158239393935046466d616e0a0a,0x365c272130795816446d7662766d4d4da0a0a07248589344727314149b729376,
0x79838e4f037a80801010a28007a29680077a9710484fa1322859615994592830,0xa3815c27a370514da05b46606e944314149b755b0a646a9b5f93580a797c9a7c,0x1b19a04d05021f0c2c120c02473ba74e0fa65c49a095161614646a2b606e5d6e,0xa79a139a83808011111a191b251c]
def twinLabels (i : Nat) := dictionary[((pages[i/32]?.getD 0 >>> (8*(i%32))) % 256)]?.getD 0
end FiniteModuli.Twin420

namespace FiniteModuli.Twin420
private def starts : Array Nat := #[0x4e82380fe06902d012c07803b01d00e407003701b00d403e01e007803801a00c0058028012008003801800a0040018008002000,0xd9068c3441a10d0067c33c19d0ce06182d21680a905442a014f0a70534298136093849824a10f07c83a81d20e806c83281760ac,0x12f097448e22a114886843221810b88203f21f80fb87d83ea1f40f987c83e21f00f787b83da1ec0f587543a81d30e206d43681b3,0x13f09f44f827b13d09e44f027713b09d44e827313909c44e026f13709b44d826b13509a44d026713309944c826313109844c025f,0x14f0a7453829b14d0a6453029714b0a545282931490a4452028f1470a3451828b1450a245102871430a145082831410a0450027f,0x15f0af45782bb15d0ae45702b715b0ad45682b31590ac45602af1570ab45582ab1550aa45502a71530a945482a31510a8454029f,
0x1bf8dc06de36e1af8d246903391950c6c61830b1850c2461030717c0ba45b42cb1650b245902c71630b145882c31610b045802bf,0x235116c88a44421a90d083c41d20e106c83440b20510247f43f91f50f887c23e01e88f407823b21d88ec075e3a01cf8e4071e38e,0x2c315dcad05592a514eca7453929514a4a505272889440a024f927c13889a64bd25e12ec9744ab25512a493449924c1224910479,0x32a98fcc6062f31718b4c586163039818bee5f62fa97d0be65f22f897c0bde5e02ef9740b9e5ce2dc16dcb5e5ae2cf965cb10587,0x38e9c70e3670c3859c28e127083839c18dee6f63739b98da06cf35c9ae0d526a83539a98d4a6a43519a88d2668433a9998cca664,0x3eb9f58faa7c63e29f10f867bb3d61e74f3879b3cd1e2cef877b3b99dc8ed47693a99d48ea27503a41d1ce7e73e39e9cb8e5a72c,
0x441a1d10ca85d42720fd06082f41720b505882b41520a50508274132095048823411204d024811408203cff27f83f49fa0fb27d8,0x500a8013e29f04f0a7493869ad4cf265931c9784bba5a12b294a49da4cd264923491248522491148123cd1c88d546322dd150892,0x587ac395feafe57eabf15f6afa575aba95c4ad35622ad5568aa554b2a554fea7e53ea9d54bea4951d28e5454a2950d2865430a09,0x615b0a9836c0c605b0297f6be55eb2f1d770ba95cd2e65730b975c42de56d4b5b5a62cf566ab34599ac91646b14589ac49622b10,0x684341d9f0cf767b33d59ccce5672333997ecb0657b2b995acac64eb27191ac8c645b1f18f6c7a63cb1c58b6c5a625b129876c2c,0x70eb839bfedf06ed372db78dbb6dd36adb54d9b6cd362db14d7b6b635adad4d696b43565a94d496a4351da8cd37694349da4cd17,
0x7c6bddded0f677afbd41e74f3979c3c89e26f0477abb99daeed6763bae1d52e9a745b9f1cdae5e72eb939c9ae4c725b8f1c5ae1e,0x84a421610907583a41ce0e5063831413206d03581a409602d0077fc3fddfecff57f6bf79fbafdc7edbf69fa4fc37da3ecdf3af8e,0x8b8c5c22df16e8b6c5b22c91558aa454e2a514a8a4c522281138894c4a224110a884c42220f106882c3be1b30ca864c3061810aa,0x931c98a4a7244921c8d245922b90e48364191fd8fe47ee3f51e48f1c78a3c31e08e8c74239f1c08dfc6fa35f1ae8d6c67a31f180,0x9c34e166df36e9afcd7a6bb34799c4cde66d3279934c5e62d30797c4ba65c32e0968cb0a5592ab9554a6e53528b93ac9d24e7264,0xa3fd1c28df46ea36d1b28d746aa34d1a28cf43ca1dd096849423a0dd06a8173fc9f6cf7a7833ab9d54ea67513a79d34e7a73b38e,
0xaa3d51aa6152fa90547ea21501a75d35697f4bea5ed2f29774baa5cd2e296f4b6a5ad2d29674b2a58d2c295f4aea4fd24291f480,0xb15d872be35f0af0d782bbf5deae7d73ab8d5c5ae2570eb855b3ad956c6b615afad0567eb2158fac75636b19576ab3d562aaf556,0xba3dd1ae8b744b9adcd2e67732b91dc52e1970bb855c26e116f9b7c5bdeded6e7b6fdb7ad836b2b555aa6d2767db33d99aca1641,0xc38e1c30df860c2fe127091832c11e08b027804c01e00afe77e4beadf1af6f7b6bd3de62f1377abbcdde2eef776bb3dd46e93748,0xca7653729994bc9e64ef275939c956453227912c81e3d31e78f2c78e3c31df8eec76e37b19f8c0c58e2c315f8a0c48e24311f880,0xd46ea33517a8ad44ea234e5a71d3869874c1a51d2868eb473a38d14e86b4099e7cf3675f3759b9cdc66df36d9a7cc1e5d32cb964,
0xd8eec1f60db05d826c0f5e9ae5d726b8f5a9ac5d626ad7569a9ed4eea73537a9ad4cea6352fa96d4aea53527a92d48ea4351fa8e,0xe4371df8edc75e33719789fc4ee1c70df851c12dfe6fef7f5bebdee6f1b78bbc4ddaeed373db88db96d7368db30d97ecbb63fb1e,0xebc75dfad1d67eb37597ac9d63eaa7517a89d43ea17507a57d2ae94f433a17d0ae7a73cf9c9cd5e63731795fcaee4ff27b93bc9c,0x3bb5dc4ee1f6d3b3dd9dece766fb35d99ecc765fb11d79]
private def entries : Array Nat := #[0xb4f00196048da7f8906228a22400a000408c09f09d09e09c39a56f001001001001001001001001001001001001001001,0x5605705502900100100100100131b0014398a943c44643a43b8a643b4464398a543c8a743a70a3ff3fd0a30053fe3fc,0x1a41f41f21f31f105f92f4f78704f692a10d1038445e2843841004842840b36a1c6673cc6d4aeaaec32b0590f9041058,0x2a03a03803907e08200702507e03a03803917900708205c13c0b004205b03205a26d68b48ea89492a8a10d1031f5004,0x1f31f139a5fe0c80830c98e084884514600214514712c14814413d694ac658d6b2a9d3b323f00c00400600b00900a008,0x360340350330632d020a47a2d12cf88a32814600414514712c14814402803a03803994c6d3aed1f61f573a1a41f41f2,
0xb014514712c1481440287d96d6af4ae8af3af55bb03752802d0360340350330637e0afaaf8af9af75c17de037b3d02d,0x86085e10800485f85d995695ac558e6b1a9e3b232300c00400600b00900a00802a12a0011644de4df1350f3007025146,0x702507e03a03803917900708205c13c0b004205b03205a26d44a44babc44c50744744850744cabb44744844a44b861,0x3b532671c02600271b72772b71a59e68d20ba8b2daa8e10d10341b0043432b12af2b02ae01a12623d03a03803907e082,0x3a03803917900708205cb3308404205b03205ab3200100100100100100144e35a48145044f3b532645044f35a48144e,0x91651b5336e451d51c61647d68eabda8c6aaa8f59d02601800501201701501601401a00103a03803907e08200702507e,
0x100100100103a03803907e08200702507e03a03803917900708205c98e0f604205b03205a4ad51d51cb2953351b47d,0x45645358b3a9b513a83ad3243b03a7b5f1980010016bd454456453ace4524551eb1a21ea1e80031e91e7061001001001,0x4e186240105c0a200304205b03205a4ad2341276bb45a45f459acc45845d16213416115f00516015e061452455757454,0x9900d50ee0ec0ed0eb0c70010010010010010010010010010010010cf0010014e143d3d74e23768074014e23763d743d,0x1201701501601401a0010010012d22d32d53684a825c2d4018b4b01201701501601401a03a03803993b0b70b80b60ef,0xb2552078153051a51e51f7f896d98d0a296e5c9648018b4d01201701501601401a0012d22d32d53684a825c2d4018b52,
0x100100103a03803907e08200702507e03a03803917900708205c13c0b004205b03205a26d51a53051e51fb26520b0d,1,0,0x55a55f190190194317101064088088088088088088000000000000000000000000000000000000000000000000000000,0x1cc1ce19b1cb1ca08663e614984872875871873b781cd1cc1ce19b1cb1ca12406456654f1911910a818e100101231064,0x19a1c41c51c71c6b101c3b1127863c98227727927a27601f0e70e60e80d40e50e401e3b89a89ad3b73bf3f63b617d1cd,
0x9a07b07c07a0c73a360a9043a23ab3ae3a109b17d08b09a07b07c07a0c70a91945610a923c6432c717b2c92c813b2ca,0x11211111310411010f0312d32d599199225c2d42d2b3e0e70e60e80d40e50e401e92948e6bf49292811511409b00408b,0xb742eb2e94d32ea2667303c55802eb2e94d32ea2663c5278b1bb1a27727927a2760853142c8ac72caab62c78c72c9528,0x3165a9c43316539d610c10219a1c41c51c71c60041c30fa00d01c2666038f42eb2e90322ea17713917617453f175173,0x19613b1ab1b420217b10c10200428b28a28c24828928803131002b13b2201b44ab17b10c10200411211111310411010f,0x25a2622c61422c325700504d04c04e03f04b04a08600e02b55413b1ab1b420217b10c10200428b28a28c248289288031,
0x7c79549566499539555b6b5704d04c04e03f04b04a08606713b2201b44ab17b10c10200411211111310411010f031143,0xd70f40c50c60c406355863997e97f2c02be2bf2bdb6704d04c04e03f04b04a01e5dc04d04c04e03f04b04a01e0a923c,0x78cb5410100f0ce0ce2970c80830c924c0f206f0f50050d70f40c50c60c422b00f2382970c80830c924c0f206f0f5003,0x5c07c57c32b60042542b52b32b42b21863114a13654a53624a23f73f43624a23654a54a13f73f40a35a778378e00578d,0x9a07b07c07a05f04917e17f3740480b40b20494dd17e17f0480b40b205c0a200304205b03205a18401c7df0c80830c9,0xb8008b09a07b07c07a05f0309b399c74002f04402e0041cd1cc1ce19b1cb1ca0865fd897a048948df1be1bc09b00508b,
0x7b17b37b20a57af5470a91966311ab2622029778037ff0a40e70e60e80d40e50e4124067a6fa7075da71a5d68359309b,0x83384f5370671960670300c80830c902f04402e4260043462c02be2bf2bd1861920d0ad26326416c31ab2622025b17b0,0x64f6781fd1a5a5c0f80e70e60e80d40e50e401e4634be3544624656514644624654be4644639be3548511200cb5e6850,0x5ac78f79c1426e85720a718f3be8764333bd3c13c33bc3be4335ea3bd3c13c33bc70870d57c1200cb70e70cb609ae9ab,0x496794d44d50480b40b240e0a200333f40d3f140cb6923c9709a49a597216702405e0627a87a77a95af7a67a5b85143,0x4e03f04b04a01e1930d02e22e12632671fd1a52ed0f804d04c04e03f04b04a01e3121910a90494d44d5a5b0480b40b2,
0x4d04c04e03f04b04a01ea4867d77da60a4b4064054260043462c02be2bf2bd0c72e22e12632671fd1a52ed0f804d04c,0xad5b860dd0dc0de0d20db0da0311e69af9b01a11e50540be0cb29028f29124928e28db532e22e12632671fd1a52ed0f8,0xfa5ce1d21d11d319c1d01cf01e50c50e75e59438d50d22219d1d51d61d81d7b811d430931501c8f9ad4ad36066c4acd,0x83a1890a65dd83780a836b721960492473d628704839931e0a702b2004b04af1ff2584b52c408a09409509709601f093,0xf80995895d9da9579595ccb8f29028f29124928e28db8902b2384674bb6094664bc36e4684668fc4bb4684674bc36e,0x31d4210cc34542041e41f41d54400f23123110100f0ce0ce0ce2970c80830c924c0f206f0f50050d70f40c50c60c422b,
0x16d4b805c1890a604205b03205a1849c29933d564b9c36cfae50041d21d11d319c1d01cf086067b00afe6c7affafd398,0x53720025f2df1ff34d2de43808a09409509709601f0930fa1920a80a80a835947f4802554b816d1f72b735947f4801f8,0x1f816d1f70620dd0dc0de0d20db0da03135c4934942551f816d1f72b735c4934941f816d1f77ed1200cb5c57eb7dd7e9,0x67a4064055a2773004772775774771b1873938d50d22250c50e738413b9834041241041140f18831501c2b763b981255,0xaef5e9aeeaf05bc2b63022542b52b32b42b25442004b04af1ff2584b52c408a09409509709601f0930faa5e61b92e931,0x2455862810030b10ab0a70aa9685ec1b288b96970457800304d04c04e03f04b04a01e31623002003d08800e00e7da6d5,
0x84641c35847c47e8472a64b705c1890a604205b03205a1840aa20f20d21020e22351006f22320f20d21020e0f206f0a2,0x7e408a09409509709600509354955062b5ed1b288d96b0f206f0050dd0dc0de0d20db0da08623035847c47e3444b72a6,0x8f08e01e02c3160492591b22c50482011aa00309109009208908f08e01e0aa0a822f22f22f00f65b9d177f9cf9d77e6,0x310aa00d41c63d9833446d72a6af60a609109009208908f08e01e0aa0aa9b64fe1b24ff9b82011aa003091090092089,0x4cb4cd02f04402e05c10800404205b03205a18400f0ce0ce0492473d628704839931e0a701c5db0dd0dc0de0d20db0da,0x8908f08e0311925c409109009208908f08e0313115d209109009208908f08e03118e0304cb4cd66a02f04402e030a24,
0x1ee1ec18600e06401c9ba9bb7569bc9b965058ab5009109009208908f08e0319b534d5f34389b710c102004091090092,0x77b02f39831d0a73fb4ea37833b3fa0833f917713917617417d175173b682940c80830c924a2932921f00041a31ef1ed,0x1d51d61d81d70031d453b18f06630a30a2940c80830c924a2932921f00031a31ef1ed1ee1ec0630662322320305a4778,0xa200304205b03205a18430b8528be8bf8c08c35e5aad19a1c41c51c71c6b901c353b30e65c9c95919c89d87cf7ca19d,0x37833b3fa0833f917713917617401f175173b6e00e06400d01c04917e17f3740480b40b20494dd17e17f0480b40b205c,0x631b32112120af1fe1a60ca22415115015213014f14e03b03d01b01b01b01b01b01b01b01b01b01b01b01b01b3fb4ea,
0x3e03df0fb8eda00a028f116702405e41b0f63432b12af2b02aeb3f4744724764739491632a90370a602d036034035033,0x89d2dd0b50b300315115015213014f14e03b20caae60d69f1af1bf1bd1f50021a41f41f21f31f104333c3e23e13e3336,0x9d92ec35d0d80b549b0a259800376a76b5a0769b030d9a2da1a7480d80b50b303700302d03603403503306325e5f0637,0x2514608714514712c148144b9420c4fd6b937f1af72d32800c00200600b00900a0080430d949ba2265d0d835d0b30d9,0x1fe1a60ca22415115015213014f14e03b2cf6018f32d020a47a2d18255d582381e08481f81d2e01644de4df1350f3007,0x27ca64a4e67f24100c0f900600b00900a00804383f6179175e183d80c83c037b7502d0360340350330631b32112120af,
0xa6375c75b5f275a7591eb1a21ea1e8b7f1e91e72e002b80886743086a42f8685cb14653c14514712c148144029a61a62,0xe30d30e00df03b5cd0e20e10e30d30e00df03b12a1b32112120af1fe1a60ca2240e20e10e30d30e00df03b0650d067e,0xf606907309809907202991591a91c08d0a161a91b074b4c0690730980990720291b32112120af1fe1a60ca2240e20e1,0x2a71890a625116702405e30556437ca259f57464f41bf1bd07400506907309809907202948748549048694502405e074,0x3302872015115015213014f14e03b33c3e23e13e33363e03df0fb11c17811b2052181632a920511c17811b49a163218,0x5da4b940383583935647747b94a4034b92a7b6453f25116702405e30545750058c38045c72f57f03700202d036034035,
0xa5f67c48c20b0242da1eb1a21ea1e80621e91e70618c55f93cd17a8b813a32e0370f902d03603403503302835647747b,0x62906b26107d96a3aa3a000328b28a28c24828928803b1938144f76ce4f65d07d67d21eb1a21ea1e80031e91e706148b,0xe10e30d30e00df03b12a0d02733644a42722742752712130e20e10e30d30e00df03b5de0e20e10e30d30e00df03b23b,0x6907309809907202812a8b95f63cd17a8b713a32e0740f90690730980990720280652733644a42722742752712130e2,0x30006e2ec21b1a91ae06d06c06e1ae1a921b3ca06d06c1e618c18b1a11e50540be3006045006bc3805f772e240074002,0x2442365625be0e20e10e30d30e00df53a1434ca4cc6691421be1bc143a234ca4cc1421be1bc1e6b35b341a11e50540be,
0x6ababe0a41d21d11d319c1d01cf0fb12a46936697b0af34842f0ca3480ca36660e4690af4300fc24732f2870cc70757b,0x1af8a124000c00200600b00900a0080430d0692ac332f6aea983b23232bc0022562bb2b92ba2b802a96fab7a79ab9971,0x9ef6650f30070250f50870d70f40c50c60c43086be45a45f459acf45845d17213817116f00517016e06120c20ba7c88f,0x22b2390672390670cf48748549048694000702501808701201701501601404306500c33200600b00900a008043a079ee,0x895a8810d1032bc0022562bb2b92ba2b801a2391261261260a80a88efa0aa0d8f20f30070252bc0872562bb2b92ba2b8,0x29a29853800c33200600b00900a00804319456320c20aa7b88e1af89f23f01800201201701501601404312668a898a86,
0x83182f83082e0f76d1ae6ae791261391491129c24d29b299b4329a2985386c0a8558fa83ad17d77d329c24d29b299003,0x13716b1690f916a1685422f359926a46b4c54c646a0c30ad0c20c00f80c10bf3018e610711a8e76441b198883217d5d8,0x15015213014f14e22d57110100e030aeba1d6b002f04402e81c0045d481a817818816306af2af127ca2ba2a66d24116c,0x3373e53e63e83e7b823e4b83a68a400d16b3a690230222a400324f2a229f2a029e1880309db9a965902f04402e004151,0x1d05d00c0a500600b00900a00802a83e08d0a15e026b2f42f50871cd1cc1ce19b1cb1ca12487a8ba49f8bd8bb3608c1,0x9a07b07c07a53640408d0a136c33d3ea3e940436c08d0a133d3ea3e90265a910e7900021c91c80a7208206209207944,
0x360340350333062684822ee48f2ef7c67c482d0045d782c82a82b8290f731b1988d08d19e38d28d30b50b309b00308b,0xe80d40e50e403b6eeae49f66a96ed6f36ec07400406907309809907202901c1902a810711a25281b1b181903706202d,0x3d93933d82802fe0ff0d9ab060c6a00d80b50b307400306907309809907202931971306b26107d7123f33f20030e70e6,0x1501601402954e0a900f24b05205105304005004f22d3674a64a75c24aa3ed7e17e33674a64a77e23ed4aa6df3341c2,0x5004f0fb5608ca8cb8818cc8cd7f77f53a90043a83ad3243b03a705f23423420820620920793d01302701801f012017,0x298e13605ff8d58e349f8e2059b3c04105805605705505f00f19700f19765806b0ae07d9ca6d2ae90a4052051053040,
0x3477e70ca3470ca3634a34970af7e50fc3341c23d90cc3d82802fe9f46619f36d8afbafc9f2018180012017015016014,0x2a4b5a24f2a229f2a029e187127021127ac08db1c28da6ad8d98dc0bd0ac0bc0ba0050bb0b93011251254973634a30af,0x1c83bb0043ba3c03293c23b906029dab460b6a524e11511400c0a400600b00900a008187021576a33a35a34a36702701,0x11415d0a413315c15a15b15906068c8eb3d48eca8d80580115d00413315c15a15b15906002110037d50210e3834f51c9,0x11211111310411010f18aa538e85888e9a548288270370a402d03603403503318856e18f02c02c48c20b9302da48b115,0x28624628328212226406b0ae07d2e426c2f600528528428624628328212202b02b02b23b65606b26107d9c66caadb0a4,
0xde0d20db0da12212826406b0ae07d2e426c2f600528528428624628328212223a26406b0ae07d2e426c2f6005285284,0x2aa2ab1f6b6c00d00d37106b0ae07d4c038c50b0050dd0dc0de0d20db0da12223a37106b0ae07d4c038c50b0050dd0dc,0x77c79200210d1030a72a808d0a125226b2f42f50870e70e60e80d40e50e4124ad6ad77557546937537522adb4e2532ac,0x1212a808d0a125226b2f42f50870e70e60e80d40e50e412449508d0a136b9c73c432a65436b08d0a14953c432a0265aa,0x4a08623090b90990d90a94b80b41900c0a600600b00900a00802a88762c96c88625a4b42c612f14a14b14d14c084149,0x3f04b04a086361220885ab84a02c325700504d04c04e03f04b04a08636125a4b42c64a02c325700504d04c04e03f04b,
0x802a01b079a1806a07807607707500cb3900600b00900a00802a19206522e7ee08d0a15c66c8ad9ada08404d04c04e,0x900a00802a27317e17f27227427527100c0f600600b00900a00802a0d9a2fa1b7490d80b50b300cb5d00600b00900a,0x1201701501601401a93593793963a98061f938018b7601201701501601401a575a3da3fa3e74c6ff6fd00cb1c00600b,0xc00300600b00900a00802a99665764a9cb9977035775a176e00276d77076f76cb044e64bd4ed4e94e84ba4e7018084,0x4e701808401201701501601401a00ea73a75758a76a6b68559000c0f900600b00900a00802a049a32a1e74a0480b40b2,0xd80b50b316213416115f00316015e539a6c686a14a77a6d6f657300c00200600b00900a00802a4e64bd4ed4e94e84ba,
0x4dc4db3cb10a1090a018108c09f09d09e09c18710ba0f666a10a0e10a10916213416115f18116015eb460d9a97780a96,0xcb06807001302708502001c21e4d80d121f1b602302221f1b60d14d921e02302216602600213616501d05d18510b4da,0x22a388a82584a8150402302216213416115f00516015e53908107f08011811d0540be11808107f0802db05411d071120,0x2216602600213616501d05d1852a510711a2502a31b12a10a00a508c09f09d09e09c18719807959506a078076077075,0x4402e39246e46c47046d93e0540be0590cb04105805605705505f01c21e4d80d121f1b602302221f1b60d14d921e023,0xa206680230220a000308c09f09d09e09c1881296704789102224490f206f449222612478a438c806f0300a33d500502f,
0xb9b060cf01c00f23624b05205105304005004f22d3888a80d18a45040230220bd0ac0bc0ba0030bb0b9513a21a1f0d1,0x5901f0410580560570550600cf00f0cf01859701201701501601422a2cfa516732d020a0132d10bd0ac0bc0ba01f0bb,0x1151140590040410580560570550601e410711a1a01e31b01e205901f0410580560570550601e410711a1a01e31b01e2,0x230220710260020680700130270850ff0fd1e410711a1a01e31b01e205901f04105805605705506037b6824f2a6e4f3,0x3e4e037902302237937503e4c94e002302229d02633100224e11511439221c4d103e21d1b502302221d1b503e4d221c,0x2cb13a2cd0ef1800d50ee0ec0ed0eb0c700e12900e2ce25b2cc17a2cb13a2cd0ef1800d50ee0ec0ed0eb0c75683754c9,
0x11f27b0460451541831231311530ea11617c2ce25b2cc17a2cb13a2cd0ef1800d50ee0ec0ed0eb0c700e2ce25b2cc17a,0x3f06cd357509ae133a3ef3f0863509357ae233a3ef154b41b401311530ea11617c0472e811f105106046045047106105,0x260020680700130270850f19f10d60f00b70b80b60180f801201701501601402910024b05205105304005004f22d0cd,0x1bf1bd25f2df63649c2de1bf1bd0a35ad78279f00579e79db5521c4d103e21d1b502302221d1b503e4d221c023022071,0x3ec42c9e42c22c13383eb3ec42e2c22c142d3383eb154b16b151311530ea11617c00e12900e1971972de49c97d25f2df,0x33905205105304005004f18a4578d61c28d745c9012801e100519f1e01de1df1dd02923d5d37967957975ab794793b0f,
0xa4f74f74e01818001201701501601405f00e3100665b97877867885a578578412254a06633905205105304005004f18a,0x5fb8e46b88e58de7d87d41e100319f1e01de1df1dd02906600d0cd0660cd01859601201701501601422a4e475f751750,0x4f0fb63306b26007d97880e80d0a405205105304005004f0fba49abaa126a8a4c3f33f20f50030d70f40c50c60c4182,0x2c0210499b277e73f0480b40b200305205105304005004f0fb0665650d99b19a673e0d80b50b3003052051053040050,0x625a15a1996399a1b199b2a40b024f2a229f2a029e13d03c03c030a0c9fa74302f04402e018b4201201701501601422a,0x1f31f101a03d03d02045e38203e35346170b32535346103e38245e8a03257160fc0cc7157257f671439403c31c03c238,
0x3403503306338b4fc12e4fb3871bb19916c13716b16900216a16830701c37b48d4f292c4f327023e1f50021a41f41f2,0xa2766c1bb19941300234041241041140f0630a024308c09f09d09e09c04310069eac812e6b4aac1bb19903700202d036,0x608a2871e72871d0c30ad0c20c0b990c10bf06138a44d38f35050527023e0c30ad0c20c00020c10bf061101a29a2612e,0x49e43f34e278b8db8c27727927a276b920d023669aaca2426b7aa50b10ab03700202d03603403503306323323371f66b,0x174b381751735451254369d335f9d534b2962958153d03330033d13cf5d152749e43e8bc43f34e4414404414408c243e,0x11b2052181632a920511c17811b49a1632182a71890a625116702405e30555706407467b0690739e29e6072177139176,
0xab28b412e8b06a48b28b10c30ad0c20c00020c10bf2e062761091396764662a98a1f00621a31ef1ed1ee1ec30611c178,0x9b06208b09a07b07c07a1823b8a11a163b73bf3f63b609b21308b09a07b07c07a1820a024308c09f09d09e09c04300e,0x5e07906206a07807607707502819140e61d93433f40d3f140c09b21308b09a07b07c07a18292492292b92394702405e,0x740020690730980990720280d000e2684752ee4792ef0b10ab07400206907309809907202831948a488491489946024,0x22b19312506e2ec21b1a91ae06d06c06e1ae1a921b3ca06d06c1e618c18b1a11e50540be3002684752ee4792ef0b10ab,0x14112b2214f812daa869c14112b42b42a428026002429427b6d559a31a2e12da3066e14112b42100234542041e41f41d,
0x12b2440676c5a9a12da996b514112b17213817116f00217016e22c0a024308c09f09d09e09c043193aaaaa912d4f8221,0xaa02424f12210b10ab2214f1242a9f6980b10ab42b42a428026002429427b6603d03d0ff03d1957ef5a612d78b5c7141,0x16e0616db52552a52452c52d6e252a524b0eb2452c52d525b028eeb01920a03a0691f177139176174546175173545aa3,0x8548558530636f238e2f92f72f850f6e90f5b930d70f40c50c60c43085eea593d46768994e4a5717213817116f002170,0x29124928e28d25d0cd9651b096698b8fb8fa64785c5e885b85954385a85822ca6524527f281a6678a7898570025e7856,0xc50c60c43080a84ce9873734b686f3f83f54b69aa4ce9f03733f83f58340fc5920cc5d94024002fe0671905b729028f,
0x2fb22726f95148352f2282fd26f2282fb22794f4832282fb2272fd26f48492169bb63aa6b62aa7b6153e0f50050d70f4,0x3d46e46c47046d94802405e0a006208c09f09d09e09c18602110031306402106402112703d4849e02fd228b1f22752f,0x5f8fd9799008ff63497a8fe059b8804105805605705505f02b9fd6646079fe9fc29629517213817116fb6517016e22c,0x18530c31223212806506456d31831319531406556b23523523500d61190e90f94d0c50c60c4059b73041058056057055,0x2db05411d0711200cb06807001302708508107f08020421702405e20408107f08049902421716654106213616501d05d,0x442330a78aa272c3276976843304424ec8a332707102600206807001302708508107f08011811d0540be11808107f080,
0x673a3a13a173a23ab3ae3a12b63932542b52b32b42b2187071a6768006807001302717213817116f01f17016e22c4ec,0x6c06e1ad1a821a3c906d06c07118c18b06807001302708531c48a48849148994301d05d15d0a513315c15a15b1590f7,0xef0020d50ee0ec0ed0eb13d0cd02c8c65016c23815fa70657a0f10020d60f00b70b80b613d02106e4d721a1a81ad06d,0x460451541831231311530ea11617c8b5ab33896a35f43b323f0ef0020d50ee0ec0ed0eb13d8b65013893815f510d103,0xff047a3b66fa3ca3a04604516c13716b16912316a16830719456a5560200472e811f10510604604504710610511f27b,0x6d05f86b66f757429c24d29b29900229a29806108831a0aa0aa38b4fc12e4fb3871bb19916c13716b16900216a168307,
0x30e23338a44d38f35050527023e0c30ad0c20c00020c10bf06130c5bf7ad7ac7ae5b07ab7aa12406554d0ff318ac98c4,0x690b31a91b30a922ff0a309b00308b09a07b07c07a53630b4369d235f9d434b2962957773d03330033d13cf776527570,0x2aa2ab1f602a11c9df2fc226b1e22552e2fa22526e95011b52e2262fc26e2262fa22594e11b2262fa2252fc26e11c178,0x4969362502a33ee2a12a561e4962502a33ee2a16fa13c0b06f96fe7cc6f853d140a37a39a3874b13f13e2ad27d2532ac,0x3c63b43c75820110190103c6700732581b97b96733731b9501101901093f07b07c07a079b3a06a0780760770751822a5,0x6f56ef53d14038e2f92f72f813f13e1402f92f72f850f13f13e7ec3ce27d5c37ea7dc7e8b4400f3b43c7011019010734,
0x44344444535e0a340b33e40a4085484094075403a64d06623a53ac3af3a43a69f74d03a53ac3af3a46f113c0b06f06f4,0x50210e3834f51c91c83bb0043ba3c03293c23b906000c1c100600b00900a0081c0021b2db0c397b096e6b0bb0a49d34f,0x1c002153435b6dc3724c24c35124c24c3b1335b5345123722ff59a0a32f02692f22f116213416115fb7716015eb3737d,0x11211111310411010f18a18f01c00e1b9a2ca057471b81ba1b703700202d03603403503318800c1c100600b00900a008,0x89b5f189e89c813b875cf81281081180fb6b00c1c100600b00900a0081c002c0a912823b61891886d874ae386c86eb7b,0x1e37c91e208411211111310411010f18a02b02b02b68fab510e6a6a9080680271900471872657d72a7170f762388c961,
0x68720820620920736a9627d00a20035ba7ce7c87cb21400c1c100600b00900a0081c002c12800f12823a1e49a79ac1a0,0x14b14d14cb7e14912100d00d55e54b6baa4610e671acba44a45418341417415004416414994208206209207a7a62436a,0x12f14a14b14d14c0021491212659d02e39ce2e515615512f14a14b14d14c002149121699892893aa489157e89612f14a,0x2ae07954306a07807607707501a1952659cd2e39cc2e515615512f14a14b14d14c0021491212654bf2e336f2e5156155,0x94100702507908706a07807607707501a6028f69ed8f78f515615507900206a07807607707501a61c9329332b12af2b0,0x27c4bf9bd36f2410f97a37a27a45ae7a17a0b5665522063f98c9c515615500205205105304005004f25d92792592d926,
0xa0ba0974210a10915d18113315c15a15b15906064e62f9749a39a10079a219d1d51d61d81d70871d43090651959c09c1,0x8107f08049902421716654106213616501d05d18510b4da4dc4db3cb10a1090a018108c09f09d09e09c18612910ba08,0x2008107f08011811d0540be11808107f0802db05411d0711200cb06807001302708501c08107f08020421702405e204,0x91da5267491e48201d48f0bd0ac0bc0ba0a50bb0b9215198129adfade6156a7addae06cb15d00313315c15a15b159060,0xaaf2ca5852c76a12c92c80bd0ac0bc0ba0030bb0b95130210a929d4ef6cc4ee24e1151140bd0ac0bc0ba0040bb0b9215,0x6fc6636009f86fb3aa3a00bd0ac0bc0bab5e0bb0b921502c02c8804ef27f4ee8840b10ab0bd0ac0bc0ba0050bb0b9061,
0xb60f76729f99fba5094201d05d0f10a50d60f00b70b80b60f72d82d62e72d92d77d57d10f10a40d60f00b70b80b60f7,0xadc8648665b305953c04105805605705505f0cf30f18e0cf0cd00f0cd9036306058d48f89765b80f1b840d60f00b70b8,0x21a3c906d06c07118c18b06807001302708500f01c8b3ac1a84ac28aa8ab8acb5805205105304005004f25d7b8865869,0xec0ed0eb02900e0210ff62d5ef0ae89a9754024000051d21d11d319c1d01cf53a06e4d721a1a81ad06d06c06e1ad1a8,0x10604604504710610511f27b0460451541831231311530ea11617c12502c02c7b742c42e2c22c142d5b20efb140d50ee,0xa58a4d67532b7f474d5c87f37f17f27f0b475eb95262087987786b878826b8e5d6824821822820b6a00d0472e811f105,
0x522521523b23b2152b39173c8ea2d82d62e72d92d72d78f073b2d82d62e72d984e425423b7d546424422b70a55a563cc,0x16b169b7c16a16854255b00d00d00f2009856401ff2580ae2c408a09409509709601f0930fa39152252152352bb226e1,0x1c81f00031a31ef1ed1ee1ecb05b283965315326e75118895315326e3888511b2f396b7a76363597c59cb7976216c137,0x4ae3955154ae5153905296d951439587fa956c9a948836de1080c30ad0c20c00050c10bfb4522ea41ab110e6a2a421c9,0x84c84a00484b849b6f2f22f103e4f95062f02695064f903e2f02692f22f15e3425423108004424422b71b07529390514,0x3fdb593023fe3fcb4906606664d62e9739a099e00799f08a094095097096087093b8a6c6a9c03ea9bad8aab69d84d5e4,
0x6605fc8dd9ec9ea0e99eb0c30ad0c20c00840c10bfb3b00d41a45b47146f35246034241a35246047146f45b3427fe3ff,0x4314326c102f04402e709736583108004737735b1906654c1dc9ffa0119e1db1d91da7fd0f65ca7fc7fa7fb7f9b4a127,0xab0a755302002002000000000023723718d18d18d18d30f2370fe0fe0fd0fe0fd0fe01b030ad043143202f04402e030,0x4c161990c3020dd0dc0de0d20db0da08603d20f20d21020e22351006f22320f20d21020e0f206f0a224527f2810030b1,0x37036d4c1a7408a094095097096b9109354964c98664299d2594b22c519d1d51d61d81d70621d430906590691937036d,0x4ff2dd2011aa00309109009208908f08e01e25e2594b22c52dd2011aa00309109009208908f08e01e30d30d95f621a72,
0xfa00d00e88287e6dd87d87c6e0b207db95a95c53e95b95e5bd08a094095097096b8b09354703d55200f00d25e4fe87b,0x13e14037e5034fa38613f13e79b3ce79a5a879927d798b1202100d83b65f9dd5df83863841919a1c41c51c71c60a61c3,0xf30070253030119de01050a02f04402e03050a01101901073d02e6eb1087790046ea7bc7ba24414050337e3864fa13f,0x1101901049801321615853501f1321570e911722901101901011911e01d05d1190110190102dc01d11e1643040a5135,0x1da21401101901020321601302720301101901049801321615853501f1321570e9117229011019010203216013027203,0x4c54c646a4183414174150f841641421503c0110190104514b30ea11645101101901093a0ea4b31dc98f17d19e1db1d9,
0x960840930fa39d5791fa1fc1f91fb39c39d1fa1fc1f91fb70539c158b5cb5b1321570e91172290fe020ac459b6af46b,0x24a2932924ac0fd1001434fd9e137f1421be1bc2ad0052532ac2aa2ab1f601a1589bf6521321570e911708a094095097,0x1f91fb4b14c79e51fa7615a33d277a76039b31f4ac1b94c827e5081b81ba1b71b950827e4c81b81ba1b7294026587002,0x15818c18b1321570e911722923d1b999927e9981b81ba1b776776659f002768765764b174c79b44b11fa1fc1f91fb1fc,0x460450471ac1a72193c80460451dc18312319e1db1d91da21431a06e4d62e634a35506d06c06e35534a2e674406d06c,0x7b51e100219f1e01de1df1dd0280fd0fd47447247647393c0e91171e108419f1e01de1df1dd0280fe0474cf2191a71ac,
0xc702122e5690474cf2191a71ac0460450471ac1a72193c80460451dc18312319e1db1d91da214689377a7e4e3a807b6,0x10a10910b3513494c474110a1097bdb1d1815b47bb7b47b939402c6888ce3d28cfa7d39b31f7c20035b57c17bf7c07be,0x34c2604373353db3dc3de3dd0f63da52671165e9dc7107247cd70f3373e53e63e83e70b03e412102010b9e74c4349351,0x44444535e0a340b33e40a4085484094075400204354a936943434c2604373353db3dc3de3dd0f63da5264354a9369434,0x518b275168ae5192ff8d80a39089e89e99070c30ad0c20c0b480c10bf30155555d6dab2b397b2ab08b2c6e549d34f443,0x1901011911e01d05d1190110190102dc01d11e1643040a51350f300702530303c03c519b2e5175188c95168af8ad517,
0x26a4f039f32107900206a07807607707501a37a2f3a8726a4f039f32107900206a07807607707501a06400d03c03c011,0x20d60f00b70b80b60280880207234d62e6745722729721079b9a06a07807607707506056c55106531755c37a2f33d3,0x5d18503c03c02002000d00d18e37cabf3d36ac4f49027910f10020d60f00b70b80b6028a473775894e3a4a8048000f1,0x96464562898905901f04105805605705505f4eb38532da6aaa13b132269668132d3854eb3b13221660fc0cc13616501d,0xa51350f30070253034e538432ca5aa9339e32069167732c3844e539e3200710fc0cc06807001302708556762660f905,0x1101901011911e01d05d1190110190102dc01d11e164304]
private def tokens : Array Nat := #[0x3000401816000000003474680100010000000000088000002000000011000010000000002200000002000000440000000008050400000000003204028,0x2240805800000000248100c00000000040212000000018011c020000000030023408048000006004601810000000c008c020120000018011802000,0x30013408048000006002601810000000c004c020120000018009802000000003000801815c000000032726801000001c00100b0a00000038002014124,0x4004000000022000080000800000c00000c0020060580000000011204030000000000c408054000800020800000c00001c0010090800000018009c02000,0x30014004000000000020000007c00000c008801000000001800800c0b0000000800340804c00000000850480180000000029020180000000004022200,0x800805854800000100100a8a0000000006a6a5002000000000520402e000000000a408054020000020800000c0010400010000018000080082000003,
0x30029804000000006005281009000000c00a4030200000018014804024000003002900400000000600040302c0000004001000001800000400402e2c0,0x15999400800000001030280300000000041323140000000002012100000040010000000600000e000403830000001c000806052000003800100a080,0x801008c8800000010020111090000002004021200000000400422c2a40000000204000006000000034342801000000006565500200000000b1d1a004,0x28023004000000005003300800000000a006502012000001400c80604000000280190080480000050032008000000002004027260000000400804c4a4,0x3001500c080000006002a01009000000c005401000000001800800c0ac0000028023804000000005004681009000000a008c030200000014011804024,0x4004004000006000006005000800000000c0090010000000018010c020000000030021408048000006004200800000000c005601000000001800aa04024,
0x2840805000000000448100a80000000080414000000000008254526010010000400000602002000000000440010400410000018002002080000003,0x30010028258000001004021a100000002008042412000000401008280000000002c282400c000000033534801000000006666500200000000ca4a2004,0x3001a00c080000006003401009000000c006801000000001800cc020000000030019408048000006003200800000000c005201000000001800a204024,0x7000804440000000d00400706a0000016000d02013000001800e006040000003001c008048000006003800800000000c006a01000000001800d204024,0x100000100000022002000000800000c00100100000000180020000800000110000188002018160000029004007069800001c0020131200000038004024224,0x2800d008048000005001a008000000000160a0900300000000d2d2a004000000019c9c400800000002eb6a80100000000536350020000000004234326,
0x28035804000000005006a81009000000a00d403020000001401a8040240000028035004000000005001b00800000000a0035020120000014006806040,0x30025408048000006004a01810000000c0094020120000018012802000000003001c804000000006003881009000000c006403020000001800c804024,0x400000602080000000000440400010000000088080000000000011000400000000003e000020000000007c00002c000d020130000018012c02000,0xc8282400c0000000b0302803000000006767500200000000c7c7a004000000004888401c00000000488100a0000000008902017000000000c204028,0x3000e008048000006001c00800000000200412a292000000400824c4a400000080100a4a0000000100201292000000020025020170000002080000011,0x3001d004000000006003000800000000c003e010000000018007a04024000003000f00c080000006001e01009000000c003c010000000018007006040,
0x104004000006000006007001810000000c00e002012000001801c002000000003001d804000000006003a81009000000c007403020000001800e804024,0x18408060000000003081009800000000510201800000000020000110004100000000022000032000681009800006200850201200000c4010802000,0x1b8b84008000000031d1c801000000006363500200000000b4d4a004000000015a9a400800000002ab2a80100000000206050070000000018204028,0x2801a004000000005002b00800000000a005502012000001400a8060400000028015008048000005002a00800000000200402b2a00000004008054524,0x28029408048000005005201810000000a00a4020120000014014802000000002801a804000000005003481009000000a006803020000001400d004024,0x3000d804000000006001a81009000000c0034030200000018006804024000003000d00400000000600100302a800000c0010060570000014014c02000,
0x104100000006000020020000004400000c00e201000000001801c204024000003002240804800000600208706b000000c003a010000000018007204024,0x104a8a60000000000c8100c0000000001902017000000000200001f0400000100000006002002000800000c0000c00400000088000102000000011,0x38282400c00000006a322903800000009464520600000000b2d2a004000000005090402000000000951488200000000049020160000000008264626,0x2802500400000000500040302c00000020045020180000004005a24228000000800804c4800000010010090890000002002011100000000200000001f,0x30012004000000006001800800000000c00210e0d800000180040141300000028025804000000005004a81009000000a0094030200000014012804024,0x18800801815c00002900400b0aa00000520040262550000038008046440000007001008884800000e000681009800001a008016155000003400804c4ac,
0x1840805800000000308100a800000000490201702000000020000030018100000000022002000800000000c004000101000001800208000000001f,0x15b9b400800000001131280380000000226250060000000030502d84000000004888401400000000608100a80000000091020180000000012204026,0x1adad40080000000349488010000000068a8900200000000cbcba0040000000196964008000000032524801000000006323100200000000b5552004,0x80040282480000010008048400000001041000001800000208000001f00000005448440100000000a0504801800000006f2f100200000000dcdca004,0x80205b9b48000001004037b70000000200806e6d200000040100dad80000000802011d18000000100402322900000020025020150000004002016140,0x2802a008048000005005400800000000a006e01000000001400da04024000002801b00c080000005003601009000000a006c0100000000040104dad80,
0x30012408048000006001c8302a800000c0038020150000018006402000000003000c408048000005005500800000000a00a9020120000014015006040,0x30017008048000006002e00800000000c005a01000000001800b204024000003001600c080000006002c01009000000c0058010000000018009402000,0x30028408048000006004900800000000c0091020120000018011402000000003002001815c000006002f00800000000c005d02012000001800b806040,0x30039008048000006007200800000000c00c00e0d60000018016c02000000003002d408048000006005a01810000000c00b4020120000018016802000,0x3003c804000000006007881009000000c00f003020000001801e004024000003003c004000000006007300800000000c00e502012000001801c806040,0x18802051915c00003100402120b8000041000000008800008200000000300000a8005408050000014000681009800001c3088870020000038008042400,
0x100004100000006020000800800000c0400010000000018080000002000003001810000000003e000820020000000c0001810000000088000182000000011,0x1240805400000000208d0cb0000000002902014030200000000001f0604000000000022080000800000000c04100000000000f8080082000000003,0x244080580000000040b534a000000000816261500000000102a4a2e00000000205494500000000040a524b800000000814a493000000000a20402c,0x18b8b4008000000031514801000000005e6e500200000000bc5c20040000000171b1400800000002bb3a80100000000142410050000000014204030,0x2519144180000000499188428000000092a2910400000000d8d8a00400000001acac4008000000033736801000000006626100200000000cb4b2084,0x48282400c00000006c342a0400000000d868520800000001a8c8a20e00000002d292401c00000005151482280000000986854070000000130d0a40e,
0x800403430000000019515082380000003262610460000000322c2a006000000058a8a41140000000b0f0e802000000015060500700000002a0c0a00c,0x80205292480000010040a32290000002008049480000000401008a8800000008011408054000001000887069000000200100f0e0000000400201c1a4,0x2801d804000000005003a81009000000a007403020000001400e804024000002801d00400000000500080302b800000800801e1d40000004080000003,0x28038004000000005006300800000000a00c50201200000140188060400000028031008048000005006200800000000a0085020120000014010802000,0x28039408048000005007201810000000a00e402012000001401c8020000000028038804000000005007081009000000a00e003020000001401c004024,0x3000b00c080000006001601009000000c002c010000000018005402000000003000a408048000006001400800000000c001006056000001401cc02000,
0x3001b004000000006003100800000000c006102012000001800b40a0800000030016418148000006002c02820000000c002e010000000018005a04024,0x3002c408048000006005801810000000c00b0020120000018016002000000003001b804000000006003681009000000c006c03020000001800d804024,0x30038014100000006006400800000000c00c6010000000018018a04024000003003100c080000006006201009000000c00c4010000000018016402000,0x5000802825c000009001a8504a8000012002d12114000002400221c1a4000004800403c380000009000807069000001200100d0c0000001801c20c0a4,0x7000403834800000e000806860000001a008046457000003401004c4ac000006801005855400000b00268100b8000014002c02015000002800421c1ae,0xb000805c58000001600100b0a9000002c0020151400000048001a04026000007002013530000000e002016960000001c00110e0d2000003800201e1c0,
0x14802009895400002900200b0aa00000410410000018000080080000003000010000400002200001600160100a800002c002902015000005800422c2a4,0x19002900805c00003200508100b800006400640201600000c800c20402c000018801001816000003100100302c000006200100605700000a401008c8ac,0x37001008884800006e00100989000000dc002012112000010000200001100001b000803835400003600100302b800006a00e90201500000d0008014130,0xe40805800000000108d0cc010004000000000180820000820000030104000004000006001000020000000c00100004000000180001b8008046440,0x2240804c0000000040b130a0000000006902015000000000c20402e00000000164888580000000028810098000000004132318000000000720402e,0x5090401c000000009110804000000000c1020170000000018204026000000002840805c00000000508100b000000000a1020150000000014204026,
0x15898400800000002ad2c8010000000055251002000000008000000300000000c585400c00000001232280280000000222210040000000030502010,0x1a6a640080000000349488210000000067a7900200000000cc4c20840000000193934420000000031918821000000005b6b540200000000ae4e2004,0x292924118000000037372841000000006e2e104200000000da5a200400000001b2b24008000000035554821000000006a2a100200000000d3532084,0x5589841180000000a9110802000000010100000180000001ce4e2084000000030e8e410800000005a12080400000000b2221007000000014a4a2084,0xc9090401400000018b93882100000002d6a69004000000056343208e0000000a50904f100000000b1716802000000016060500700000002c0c0a00a,0x6290904120000000c51110823800000100100000180000006c545220e0000000d868641200000001a2524802800000033cac9102000000066545208a,
0x802015954800000100402aaa0000000200422d2c0000000400825c5a400000080100bcb80000001002017169000000200402d2c00000004004a04030,0x2800801815c00000500080706a00000060400000088000008004a040280000008c140cc00800000100412aaa0000000200815655200000040100aeac0,0x28018804000000005002d00800000000a005902012000001400b0060400000028016008048000005002c00800000000a0052010000000014009002000,0x2802d10d080000005005a21209000000a00b441400000001400e402000000002801c408048000005003801810000000a007002012000001400e002000,0x3001881410000000600209312c000000c004022218000001800640a080000003000843835400000600100504a800000a00b6414000000014016a84824,0x30026008048000006004c00800000000c009205040000001800f402000000003001e408048000006003c01810000000c007802012000001800f002000,
0x3002880400000000600500706b800000c009a0504000000180134020000000030026418148000006004c81009000000c0098050400000018013006040,0x30033088848000006006610900000000c00ca010000000018019204024000003003200c080000006006401009000000c00c001000000001801540a080,0x30038814100000006006900800000000c00d102012000001801a0060400000030034008048000006006800800000000c00cd222120000018019846440,0x3003c01c180000006007803029000000c00f005040000001801cc121000000030039428248000006007205850000000c00e40a092000001801c812100,0x6000805450000000b00228100c0000016002502017000002800a40a080000005001300805800000900110e8e0000001200201d1c0000001801e20c0a4,0x700100b8b4800000c001d028200000018003906052000003000700a080000006000c03835000000c00108b0a90000018002017160000003000402c2a4,
0x7002007874800000e00400e8e0000001c007205040000003800e20c0a4000007001c01410000000e00300706a800001c00412e2d2000003800805e5c0,0xa801900805800001500308100b000002a00250201400000386121160040000070c1814c00800000e0040a7269000001c00811e1d2000003801003e3c0,0x18800e01816000003100080302c000005a006d0201400000ac00380402e00001500100f8f5400002900221d1ca000005200413a3940000080102000003,0x19800b00805400003300148100a800006400450201500000c4014002000000018801c814100000031003883029000006200700504000000c400a002000,0x1b001209895800003600168908b800006c001c0201800000d800320403000001a0013408054000033006508880000006600c91211200000cc019022200,0x400000000005a000800000000000c000314004402018000062800480402e000037001008480000006e001008880000006c00651211200000d800c822200,
0x100100104000006020020020000000c040040000000001808000200000001f010000010000000600282000000000440010410010000018002080000000003,0x1440805c00000000288100a0000000003902014000000000620402e000000000c40805000000000188100981001000010000018082080000000003,0x2058984c0000000040ad2ca000000000813a398000000001027472c00000000204e8e4c00000000409918b8000000006902014000000000b204030,0x448440180000000085048038000000010a09006000000001920402c000000003040806000000000548100a800000000910201700000000102d4d2e,0x60a0401800000000b13088280000000162610030000000028482784000000005090401800000000a12080200000000132310850000000024442008,0x8989401000000001111080280000000216150070000000042c2a00c000000008484401000000000c54488280000000182815c2000000003050200e,
0x173b3400800000002e564801000000005aead00200000000a9492004000000013cbc400800000001c746a0180000000286850850000000048c8a010,0x1a9a94408000000034f4e8010000000068a8904200000000d0d0a010000000019c9c41080000000321209618000000062e2d10800000000c343208c,0x245854218000000037978821000000006d6d520200000000da5a208400000001b3b34808000000036160904000000006bab900200000000d6d6a804,0x2f5b5420800000005b93882100000000b0a090060000000145452084000000028888401c00000004c34288380000000926251050000000124c4a10a,0x393934c1800000007212096180000000d868510800000001ae4e20840000000350904d2000000006a1208e300000000d26251060000000190502d0a,0x51191401400000009a120802000000012222100400000001d252208600000003a1a1482000000007313084280000000e626104300000001ca4a2086,
0x5868641100000000b0d0c803000000016121100400000002c141200e00000005828240180000000abd3c822000000015424100500000002a1412006,0xab1b1420800000015151482280000001e262510300000003c3c3a00c00000007878740140000000d9312802000000019323108500000002c6462106,0xc989842080000001915148228000000321a1900400000006385824040000000c50904b1800000017555482400000002b2a29047000000056545200c,0xd0686401c00000019c9488030000000335251046000000066949208e0000000cd292411400000019a1209e180000003316150840000000650502e86,0xd2aaa51140000001a51508030000000349695404000000068acaa4080000000d149442140000001a1b1a8040000000342a290080000000685452008,0xd9f9f40100000001b3332881000000036525100200000006c646210e0000000d6aaa40140000001ab5348028000000352e2d00600000006a3432008,
0x658585401c000000c711108e400000012a565500300000020800000030000004004000022000000800000000c00000076929104200000008a4c4a10c,0x800d42825400000100128100a000000200210e0d7000000400401412e0000008005408058000001000800000c000002000d020170000004001a0402c,0x80100f4f0000000100201d9d0000000200403a392000000400807270000000080100dcd8000000100201b1a900000020040353400000004008062600,0x80108e4e0000000100211a9a0000000200413e3d2000000400827472400000080104d8d48000001002099189000000200403f3e0000000400807c7a4,0x80200d8d4800000100401a9a00000002006512115000000400904c4b0000000801140805c00000100228100b0000002004502014000000400847a780,0x80204d8d48000001004033b30000000200806665200000040100cac80000000802017d78000000100402f2e9000000200805d5c0000000401006e6c0,
0x8029448448000001005208880000000200a1020130000004011a2422a000000802099590000000100412eae0000000200816665200000040102bcba4,0x2003c008048000003020000007c0000040025020150000008002a040280000008c2925c00800000118503180100000023090530020000004609056004,0x2801009895c00000500200302b000000a00200e0d5000001400400c0b0000002800401816000000500080302b000000800f201000000001001e006040,0x28032004000000005005700800000000a00ad020120000014015806040000002802b008048000005005600800000000a004a010000000014009204024,0x28033408048000005006601810000000a00cc0201200000140198020000000028032804000000005006481009000000a00c8030200000014019004024,0x300104a8a4c00000600180706c000000c002816157000001800380402c000003000640805800000600088706c000000c00100a0980000014019c02000,
0x3001a41815000000600340302c000000c006802018000001800d004028000003001441816000000600280100c000000c0048262580000018008854524,0x3001f408048000006003e01810000000c007c02012000001800f802000000003001c814100000006003883029000000c007005040000001800d20c0b0,0x30027004000000006004c8302a000000c009802014000001801140a080000003002205855c0000060040a322b800000c008062617000001801008482e,0x3002d105000000006005308880000000c00a51211200000180148222000000030027804000000006004e81009000000c009c030200000018013804024,0x3002e408048000006005c01810000000c00b8020120000018017002000000003002d905000000006005aa1209000000c00b4434200000018016884824,0x3003508c880000006006a11109000000c00d421200000001801a40a080000003003388480000000600629110c000000c00c4212000000018017402000,
0x3003d004000000006007902820000000c00dd02012000001801b8060400000030037008048000006006e00800000000c00d621200000001801aa44424,0x480100b4b0000000900108f0e9000001200201f1e0000002400403c3a4000003003d804000000006007a81009000000c00f403020000001801e804024,0x5000a81410000000a00128100b800001400110e0d6000002800201412c000004802440804c00000900408f0eb000001200801a196000002400825c5a4,0x5801c01410000000b00300706a800001600200e0d7000002c00221c1a4000005800403c38000000b000807069000001600100d0c0000002c001a0402c,0x600100b4b0000000c00110e8e0000001600d609080000002c01aa14124000005803502420000000b00403332b0000016007205040000002c00e20c0a4,0x6800201814800000d000402820000001800856a695000003000845a58000000600104b8b4800000c002017970000001800402e2d7000003000805c5a4,
0x6801009490000000d00110e8e0000001a00211e1d2000003400403e3c0000006800807874800000d00100e8e0000001a002016155000003400100e0c0,0x680108b4b0000000d00209918c000001a00412e2d2000003400824c4a4000006801046865800000d002017970000001a00402e2d2000003400805a580,0x6803408480000000d00502322b800001a007205040000003400e20c0a4000006801c01410000000d00300706a800001a004432318000003400883432c,0x7000806866000000e00100b8b0000001c002016152000003800402a280000007000803c38000000e001007069000001c001902017000003401a244424,0x700104a8a4c00000e002093129000001c004035340000003800804e4c0000007001009894800000e002012920000001c00211e1d8000003800422c2a4,0x7001840804c00000e002a01009800001c005102016000003800a20402600000700110a8a4800000e002116960000001c0041363520000038008264626,
0x7002011d18000000e004023229000001c0080454400000038010086840000007002010904800000e004016960000001c00650a095000003800c804026,0x700204b8b4800000e004032b20000001c008055540000003801009e9c0000007002013934800000e004025a50000001c00804a4920000038010092900,0x7003640806000000e006081009800001c00b9020150000038012804026000007002440804c00000e0040b3329000001c00814a492000003801028c8a4,0xa800340804c0000130050810098000026004502014000004c00403c3ae000009000940805000000e186051801000001c30a093002000003860a096004,0xb0007008050000016000c8100a000002c0015020140000058001a0402e00000b0003408058000015003e0100a000002a0079020140000054008a0402a,0x13002014945000002100201312b8000040001000001800008000000000300000d86500bc32000001900200f0ea000003200350a0950000058006a14126,
0x14802015954c00002900401514b800005200800e0d400000a400800c0b0000014800805855000002900100302b800005200100e0d400000980102acaa8,0x15003182420000002a00448100a800005400840100000000a800580402a000015000a40805400002a00040302c000005200904e4d600000a40100ccca6,0x188008028254000031000c8302b000006200180201600000c400200c0ac000017002b00806000002e00548100c0000056002d0201600000ac00580402e,0x18801200400000003100221514b000006200412625800000c400821c1b0000018801008886000003100200504c000006200310201800000c4004234326,0x188024004000000031004400800000006200812625700000c401004442e0000188018038354000031002c83029800006200580201300000c400920402c,0x18803241816000003100640100c000006200c22120000000c40148060400000188029008048000031005200800000006200990605300000c4013004026,
0x190020129248000032004024a40000006400710201600000c800c822200000019001882420000003200160100a800006400290201500000c8003a04028,0x19800e418154000033001c0100a800006430844f00200000c801c204030000019002c40805c000032004239389800006400814a49200000c8010096940,0x198016418158000033002c0100b000006600540201600000cc00980402e000019801300805400003300248100a800006600482625800000cc008874726,0x1a000843835c00003400100504b8000068001d0201700000cc01920c0ae000019803200805c000033004a8100b000006600902625700000cc01108c8ae,0x1a803640805c00003500689110b000006a006d0201500000d4003a0402800001a0029408058000034002a8504a8000068002d0201800000d0005a04028,0x1b0019844400000036002900800000006c00510201200000d800a00200000001b000d42825c00003600180706a000006c00281615700000d800200c0ac,
0x35800805854800006b00100a8a000000ca00210e0d5000019400401412a000030400000000600005e00400b0ab000009a00803e3d700000d810805618e,0x3a801009894800007500201292000000ea00080706000001d400100c0a400003a800201410000007200100706b00000d600211615200001ac00402e2c0,0x500100000006000080080800000c0000ec00a51211200001d801482220000003b002481410000007600108706c00000ec00200a09800001d400804e4c0,0xc5001040806000018a00108100b800030200a14e4d7000060401409492e0000c0802209895c00014900200706a80002680040363530000282000000011,0x4118004000006000820800000000c00100100000000f800066801628482c0000c8801240805800018e00120d0cc000031c00211a198000062c00920402a,0x100000004000022020000000000007c006001041000001800a0000800000110010400004000006002000020000000c0030010000000018004082000000003,
0x400010004000006040800000000004404104004000000180820020000000030104000100000022020040800000000c04004000000000f8080004080000003,0x104c8c5800000000209514b0000000003102018000000000620402c000000000a40805800000000108d0cb81040000010000018204002000000011,0x16488860000000002c9110b8000000005922213000000000b20402e000000001640805000000000209d1cc000000000413a3960000000008274728,0x2056964c00000000409d1cb800000000812a297000000001023432e000000001e40806000000000388504c000000000710a096000000000e214128,0x264080580000000048b534b800000000910201500000000112e4e2a00000000205c9c580000000040b938a800000000816a69300000000102b4b2c,0x30408058000000005c8100b800000000b10a0970000000016204026000000002a509054000000005489089800000000a9020170000000015204028,
0x5292441400000000a52482280000000142411c60000000026462110000000004a8a4414000000008504804000000000d902017000000001a24442a,0x64a4501400000000c746a8400000000182813c2000000002e4e2084000000005494481400000000a92884400000000152510420000000029492408,0x89894218000000010f0e8020000000020e0d0030000000040c0a010000000006cac420800000000d352881000000001a6a50820000000034542086,0x9191421800000001232280380000000246450060000000048c8a008000000009090401800000001212080280000000236350880000000044c4a110,0xd393481000000001a7268820000000032625004000000005555288a00000000a2a24814000000014342a038000000028685206000000004c4c2108,0x12dad4008000000020800000c000000040000016800000007555208800000000e9a9421400000001c3428428000000036665105000000006ccca00a,
0x15999440800000002ad2c8210000000054e4d00200000000a6462004000000014a8a4008000000027372881000000004cecd2020000000099592404,0x175b5480800000002e766901000000005c6c510200000000b8582004000000016cac400800000002d150801000000005868500200000000aecea10e,0x1898940100000000311108038000000061e1d00200000000c3432004000000018484401c000000030908803000000005f2f100200000000bcdca204,0x191914020000000032322803800000006424100800000000c848200e0000000190904018000000031d1c8210000000062e2d10700000000c5452010,0x19a9a4508000000033534821000000006666510200000000cccca10a0000000199994208000000032b2a841000000006525104600000000ca4a2084,0x1a7a74808000000034746a03000000006868500600000000d050201000000001a0a0401c000000033b3a841000000006727104600000000cdcda204,
0x1adad4208000000035756881000000006aead00200000000d555200400000001a9a94218000000035352842800000006a2a140600000000d4542104,0x1b1b14808000000036362883000000006c6c510200000000d8d8a10c00000001b1b14214000000036362841000000006c2c120200000000d7572084,0x1b9b94408000000037170881000000006e2e10c800000000db5b200400000001b5b54818000000036766801000000006cac920200000000d9592084,0x2e2a2481000000005c140b6280000000b2a29006000000016141200e0000000269a9420800000004c948821800000009868560800000000dd5d2004,0x320a0531c00000006353482100000000c42412c8000000018848258c000000030989440c00000005cb4aa4400000000b9695082000000017252280a,0x35696410800000006a92884380000000d4a4910400000001a84827880000000350904e180000000655548a180000000caaa90420000000193532c06,
0x369a9521400000006d150a0280000000d969508200000001b0502f0a0000000360a05d0c00000006c140b4200000000d82815c700000001accca30e,0x388884010000000070d0c82380000000e161508800000001c2c2a10e000000038585420c00000007050480380000000dd2d120200000001b4d4a910,0x39494421800000007292882300000000e4e4d30700000001c8c8a1100000000390904e0c0000000721209a180000000e42412c800000001c848200a,0x3b8b8410800000007616082180000000e8a8940500000001d151208c00000003a0a05b1800000007353482100000000e626104200000001ca4a2410,0x530b0411c0000000a35348a30000000143231048000000028545220800000004c8884010000000090908801800000011c2c12030000000222422008,0x560a05b100000000ac140ae2000000015828100800000002aa4a208a00000005529248100000000a9312803800000015222100500000002a2c2a00c,
0x5919140100000000b1918844000000016323108500000002b45420860000000566a640140000000ac9488220000000158a8940400000002b1512408,0x64383400c0000000b7170821800000016c2c120300000002d454281000000005a8a8440c0000000b5150841800000016929104300000002d0d0a40c,0x6f4b441180000000dd150a0280000001b5a59204000000036646200800000006898942100000000cd150a020000000199291003000000032c4c210c,0xa60a04f1000000014b3328410000000295655082000000052a4a20040000000872b2491c0000000f272680380000001e161500300000003a6c6a106,0xae2a2401800000015951482400000002b2a2904400000005654520080000000ab8b84408000000154d4ca2200000002a8a89045000000054ccca204,0xbbaba401c000000176d6c80200000002e525104600000005b959200c0000000b6aaa401c00000016b53480280000002c9a990050000000571512090,
0xc62a2442000000018b7368010000000316261082000000062acaa0040000000c5393400800000018a52482300000003142413830000000626c6a104,0xc75b5400800000018e362881000000031aaa91470000000634d4a2040000000c69a9400800000018d150881000000031a2a10420000000633532084,0xc9c9c41180000001933328810000000326665082000000064b4b24900000000c9696491c0000001929289040000000323a39042000000064444200e,0xca9a94208000000195352801000000032a2a110200000006535328900000000ca5a5580c000000194544a0300000003282816c7000000065050200a,0xcc4844018000000197170861000000032e2e1082000000065c5c20900000000cb1b14408000000196160881000000032b2b1047000000065555288a,0xcd696491c00000019ad2c8238000000335a59046000000066b4b208a0000000cd292411800000019a1209618000000332a290440000000663432088,
0xce8a8502000000019d1508838000000339a99447000000067353288c0000000ce3a3500c00000019c140a618000000336261106000000066c4c208c,0xd0282402000000019e564923800000033cac91420000000678d8a4040000000cf0b0411c00000019d554a22800000033aaa90020000000674d4a204,0xd0e8e40180000001a19188428000000343231008000000068545208a0000000d0a8a401c0000001a11108038000000341a19044000000068343200c,0xd24a440140000001a45448830000000346a69147000000068c4c22100000000d189842080000001a2d2c8040000000345a59005000000068a4a200c,0xd32b2481c0000001a6564824000000034cac9045000000069555280a0000000d2aaa44180000001a4d4ca038000000349a99406000000069353200a,0xd599940140000001aad2c8038000000355a5900600000006a9c9a00e0000000d4e8e401c0000001a99188028000000351e1d00800000006a3c3a00c,
0xd75b542100000001ae968943000000035cac900600000006b4d4a2040000000d62a258200000001abb3a80400000003572710c700000006ae4e200c,0xd9898401c0000001b2f2e803000000036565508200000006c7c7a00a0000000d8f8f40080000001b19188440000000362e2d00700000006c343208e,0xdb2b241180000001b6362901000000036b2b140200000006d35324900000000da6a640140000001b49488440000000367a7904800000006cecea008,0x400400003e00000080000000b4000000b4262510300000013b15122080000001da9a944080000003591108e3800000065323104200000006dd5d2090,0x6d1e9e4020000000ca19188638000001931a19042000000322949208c000000610888401c000000c0e968921000000181c6c510200000029b5552890,0x800807470000000100100d8d0000000200201a1920000004004032300000000800803c380000001001007069000000200200a0980000004001a04030,
0x800d42826000000100168908a800000200221d1c0000000400423c3a4000000800846864800000100108706c000000200201f1e0000000400403c3a4,0x801106865800000100208f0e9000000200411a196000000400806664000000080100c8c4800000100200f8f0000000200401e1d2000000400803a380,0x8015488854000001002a8504c00000020052050400000004009a44428000000801344845400000100260100a8000002004902015000000400902c2b0,0x80200747000000010039028200000002007106052000000400e00a080000000801940804c00000100300f0eb0000002006016158000000400c01c1aa,0x80200f4f0000000100401d9d0000000200803a392000000401007270000000080200aca80000001004015149000000200801f1e0000000401003c3a4,0x802014d4800000010040292890000002008051500000000401009e9c00000008020139348000001004026a60000000200803f3e0000000401007c7a4,
0x802053934800000100409f1e9000000200813a392000000401023c3a4000000802018d880000001004031309000000200806160000000040100acaac,0x802550905400000100428100c00000020085020170000004010a0402c000000802093530000000100411e9e0000000200816261200000040102a4a24,0x802c824200000001005885049000000200b0090800000004014c222000000008029824200000001005285049000000200a4090800000004014804026,0x8a322bc80800000114625790100000020e20140f2000000408000003b000000810000005a000001020000004400000200c906057000000401900402e,0x8c2c2bc208000001185237841000000230886b00200000046110960040000008c1a17c40800000118342d801000000230281b002000000451c1ae204,0x1000806864800000200100c8c00000003040000008800000461c11e0040000008c3432c008000001186457901000000230c4af202000000461895e104,
0x1001140805800000200228100a8000004004126252000000800804e4c00000010010098948000002002012920000000400211a1920000008004036340,0x10c1917c40800000200562120a8000004008d222150000008010294924000001002012d2800000020040252490000004008049480000000800ca14128,0x2002d408048000004005a01810000000800b4020120000010016802000000001802b00805000000300548100a000000600100000f800000c002000011,0x20033488848000004006611910000000800cc2221200000100198424000000020032884800000004006491109000000800c8212000000010016c02000,0x2003c408048000004007800800000000800e611100000001001ca24224000002003904c480000004007209089000000800e4111000000010019c42400,0x2801003835c00000500200706b000000a00400e0d5000001400800c0b0000002800c804000000005001500800000000a00200e0d4000001400400c0aa,
0x28013408048000005002601810000000a004c020120000014009802000000002801209895800000500201f1eb000000a004026256000001400802c2ac,0x2802001815c000005003308880000000a006512112000001400c8222000000028016814100000005002881009000000a0050010000000014009c02000,0x2802c804000000005005881009000000a00b0030200000014016004024000002802c004000000005005100800000000a0088010000000014010c02000,0x28031844400000005006289089000000a00c4111000000014018402000000002802f408048000005005e01810000000a00bc020120000014017802000,0x2803508c880000005006a11109000000a00d4212000000014019c424000000028033488848000005006611910000000a00cc222120000014019842400,0x2803c004000000005007308880000000a00e512112000001401c8262400000028039048448000005007208880000000a00d621200000001401aa44424,
0x3000540805800000600088706b800000c00100a097000001800200c0a8000002803c804000000005007881009000000a00f003020000001401e004024,0x30007008048000006000e00800000000c001a01000000001800320c0ac0000030006408048000006000c0100b000000c0018010000000018002a0402e,0x3000940805c00000600108f0eb800000c00210e0d7000001800403432e000003000802825c000006000f00800000000c001d020120000018003806040,0x3000e418150000006001c83029000000c003806058000001800700c0ae000003000e014100000006001c0100a000000c00300e0d7000001800601c1a8,0x3001047876000000600208b0ac000000c00410e0d80000018008064630000003001006866000000600200908c000000c00400a098000001800740a080,0x3001481410000000600288100b000000c004826256000001800902c2ac000003001140806000000600228100b800000c004502016000001800826c6b0,
0x30016418158000006002c8302a000000c005802016000001800b0040280000030015824200000006002a85049000000c005409080000001800a80402c,0x3001a854500000006003502820000000c006611100000001800cc121000000030019448448000006003285049000000c006411100000001800c812100,0x3001c41816000000600380302c000000c007002018000001800dc22200000003001b448448000006003609890000000c006c12112000001800d822200,0x3002002825c000006003f00800000000c007609080000001800ea14124000003001d02c280000006003a05049000000c007409080000001800e80402c,0x3002059995c00000600409716b800000c00812e2d6000001801023c3b0000003002043835c00000600401514b800000c00802a2960000018010034330,0x30027084800000006004c8302a800000c009802015000001801208c8ae000003002211915c00000600441312b800000c0085020180000018010a0402e,
0x3002a008048000006005400800000000c00a54241600000180144121000000030027884800000006004e91109000000c009c232200000018013844424,0x3002b00c080000006005601009000000c00ac010000000018015402000000003002a418148000006005481009000000c00a8050400000018015006040,0x3002c00805c000006005708880000000c00ae010000000018015a24224000003002b408048000006005609890000000c00ac121120000018015822200,0x3002e018148000006005c02820000000c00b6090800000018016a14124000003002d02c280000006005a05049000000c00b409080000001801620c0ae,0x30031448448000006006208880000000c00c40908000000180184424000000030030098958000006005d02820000000c00b906052000001801700e0c0,0x30032884800000006006502820000000c00c92221200000180190424000000030031884800000006006308880000000c00c6090800000018018a44424,
0x30034418148000006006802820000000c00d0020170000018019c020000000030033408048000006006601810000000c00cc020120000018019802000,0x30038044400000006006f00800000000c00da01000000001801b204024000003003600c080000006006c01009000000c00d801000000001801a20c0ae,0x30039844400000006007289089000000c00e413120000001801c824224000003003904440000000600720504c000000c00e211100000001801c224224,0x3003b00c080000006007601009000000c00ec01000000001801d402000000003003a408048000006007401810000000c00e802012000001801d002000,0x480100b8b4800000900200f8f0000001200401e1d2000002400803a3800000030c150ec20800000605c03227b800000c00ee01000000001801da04024,0x48020155500000009004017970000001200802e2d2000002401005a5800000048012058560000009002116960000001200411e1d2000002400805e5c0,
0x48029024200000009004a010098000012008162612000002401025c5a4000004802018d880000009004031309000001200806160000000240100bcbac,0x500100a8a6000000a0020139300000014004026252000002800804a480000005000a40805400000a00080706c000001200a6090800000024014a14124,0x5001641815800000a002c0100b0000014004902016000002800827c7aa00000500104b8b6000000a002093129000001400403e3d5000002800807472a,0x5802006866000000b00200d0cb8000016002d02016000002c00502c2b0000005800340805c00000a1b422f803800001400811e1d7000002801003432e,0x580205b9b5c00000b0040a3229000001600807a795000002c0100d4d2e000005802011d18000000b0040232290000016008045440000002c010054530,0x58d5106c01c00000b004b048400000016009542415000002c012a14124000005802502420000000b00469110a000001600846a695000002c0102fcfaa,
0x6000807c78000000c00100f0e9000001800201d1c000000300040323000000058d6119c01800000b1ac215804000001635841b008000002c6ac83e006,0x6001008c88000000c0020111090000018004021200000003000803e3c0000006001007874800000c00200e8e0000001800211e1d20000030004234324,0x6001403835800000c00221514c000001800442a296000003000824c4a4000006001047874800000c0020139300000018004026252000003000804a480,0x600201c9c4800000c004038b80000001800804b4a00000030010094930000006002012924800000c004024a400000018006a05040000003000a01c1b0,0x60a2825c00800000c005609089800001800aa050400000030013ac4c2600000600205c9c4800000c0040a726c000001800814a49200000300100e6e40,0x6800805c58000000d00100b0a9000001a00110e0d2000003400201e1c0000006800403834800000d00080686000000186b4020172000003064805618e,
0x6801009c98000000d002013129000001a00300e0d7000003400502c2b0000006800846864800000d00100d8d0000001a00201a1920000034004032300,0x6801344845000000d00229d1cb000001a00443a394000003400826c6a400000680100dcd8000000d00201b1a9000001a004035340000003400805c5ae,0x6801e41816000000d003c0100c000001a00601f1e0000003400c03c3a4000006801681410000000d002c83029000001a005805040000003400aa1412e,0x680201a9a5000000d00403332c000001a00805a5960000034010096940000006802012924800000d00401d1cc000001a0080333200000034010064624,0x6802219d98000000d004433329000001a00856a69400000340108e4e26000006802116965c00000d0040b736a000001a00815e5d6000003401027c7b0,0x6803c01c18000000d007803029000001a00f005040000003401a442400000006803248884800000d006410900000001a00a5424150000034012c12100,
0x7001005854800000e00200504b000001c0025020140000038001a0402e0000068c4b05c02000000d18441d801000001a30482f002000003401e20c0a4,0x700110a8a6000000e00209514c000001c00412a292000003800821c1ac00000700100aca8000000e002015149000001c004029280000003800802e2c0,0x7001542825800000e002a0100b000001c00500e0d60000038008a74724000007001140805400000e00221d9d0000001c00443a3920000038008864624,0x700200c8c4800000e004017970000001c00802e2d2000003800d40a080000007001a41814800000e003402820000001c006205040000003800aa44430,0x7002018d88000000e004031309000001c00806160000000380100a6a40000007002014944800000e004028a80000001c0080414000000038010066640,0x700205b9b4800000e0040b534b000001c00816261200000380102acaa4000007002054944800000e004036b60000001c00806766000000380100ccca4,
0x7003801410000000e006201009800001c00c00e0d60000038011a8482a000007002300805800000e00448100b000001c00846a696000003801049a980,0x70c1c1ac00800000e18302b801000001c30504f002000003860905e0040000070c0e0dc00800000e181815801000001c00e205040000003801c20c0a4,0x70c281cc00800000e185035801000001c30a067002000003861211e0040000070c2416c00800000e18481d801000001c30886b002000003861109e004,0x71ba01008c800000e372010099000001c30e057002000003861918e0040000070c312bc80800000e186255841000001c30c0a7002000003861412e004,0x880200d4d0000001100209b1a90000022004037360000004400806c6a400000880100d4d00000011000a8100a000001d4a8040076000003a9480400ea,0x8803148884c0000110040bb3a9000002200813635200000440100eeec000000880201d9d4800001100403aba00000022008037360000004401006c6a4,
0xa003100805c00001400609f1ea800002800c03a395000005000d82422c00000a000d00806000001400168908a00000260025020140000048002a04026,0xa8020125200000015003883029800002a007002013000005400a80402a00000a801348885000001500128100a800002a002116152000005400402a280,0xa802350905000001500469110a000002a00850201800000540108d4d2800000a80211696500000150040b736b000002a00814a49200000540100d4d2c,0xb002500804c000016004881009800002c00350a0980000058006a1412a00000b0007408058000015005201009800002a00a1020130000054013a0402a,0xc86100bca1c0000190052a120a000003200650a096000005801c80402600000b003148884c0000160052a120c000002c00a5121130000058014a14126,0x10400000003e000020020000007c000040000000016800006c32803e19000000d803500805800001b0052a120a8000036005d22214000006c006a04028,
0x1100225d9d5400002200443938a80000420410000018000084080000003000010803308885c0000210040ab2a980000420080525130000082080000011,0x148015428248000029002a04840000005200520100000000a400806c6a600001200104f8f5800002400201d1cb000004600b906054000008c017004028,0x14802012924c00002900401f1ea800005200690605600000a400d00402c0000148019824200000029003285049000005200640908000000a400ac12100,0x14802a00805c00002900421d1ca000005200816665800000a401029c9a600001480204e8e5000002900409716b800005200807675700000a40100c4c30,0x15001049896000002a00201918a000005400402221800000a410403618c0000148038044400000029006410900000005200c42120000000a401520c0ae,0x15002710905000002a00460100a800005400881615700000a800cc22200000015001944844800002a003208880000005400482625600000a800826c6a8,
0x15800b40805000002b00160100c0000056002c0201400000a801c422200000015003241815400002a00640100a800005400c50a09200000a8018812100,0x15803800805c00002b00700100a000005600c90605400000ac019004028000015802340805800002b00460100c000005600690605600000ac00d00402c,0x16802b40805c00002d00368100a800005800816665800000b001026c6a8000016002018986000002c00401918a000005600e10605700000ac01c20c0a8,0x17061001c01800002e0c0803802000005c00ed0201700000b801ba04028000017002700804800002e00340302c000005c00540201600000b4019a0402c,0x18800a00400000003100108706c000006200210e0d500000c400403c3ac000018800805855c00003100100504c000006200100e0d800000b831000e00e,0x18801045855800003100200908b000006200400e0d500000c4006c12100000018800d428248000031001a04840000006200290605700000c400500402e,
0x18801300805800003100241b1ab000006200481615800000c4008a7472400001880110ece8000003100221d1c9000006200413231300000c400825452c,0x188016008050000031002b00800000006200550201200000c400a802000000018801441816000003100281312b000006200500201800000c4009c02000,0x18801882420000003100308302c000006200601615800000c400c01c1b00000188018008060000031002c8302b000006200590605400000c400b00402c,0x18801b408048000031003600800000006200690605400000c400d022200000018801a00c08000003100340100a000006200680201200000c400d002000,0x18802053935c00003100408706b800006200806261300000c401009c9ac000018802012925c00003100400b0ac000006200800a09700000c400dc02000,0x18802601410000003100482322b800006200902e2d600000c4011a24230000018802211915c00003100440b0ab800006200816665300000c40102c4c26,
0x188029448448000031005208880000006200a40908000000c401442220000001880288141000000310050810090000062009a0504000000c401320c0a4,0x188031084800000031006208880000006200c40908000000c4016012100000018802b04845c00003100548908b800006200a61110000000c4014c02000,0x188034004000000031006689089000006200cc1312000000c40198242240000188033044400000031006410900000006200c61110000000c4018a24224,0x18803800c080000031007001009000006200e00100000000c401ac020000000188035408048000031006a00800000006200d00302000000c401a004024,0x190010048458000032001d02820000006400390605200000c800700a080000019000940805c00003200108706a800006400200a09500000c407583e20c,0x19001209895800003200240b0ac000006400481615600000c800825c5aa000019001049896000003200208b0ab000006400402a29500000c8008044430,
0x190019448448000032003285049000006400640908000000c800c20c0b00000190018008060000032002e1110c0000064005c2221700000c800aa44430,0x1900271090600000320046a120b000006400882625700000c8010a0402a00001900211a9a5c000032003a0100b000006400661110000000c800cc12100,0x19002b10905400003200548302a800006400a80201500000c8014c121000000190029804000000032005285049000006400a40908000000c8014422200,0x190031044400000032006108880000006400c11e1d600000c801803432c0000190030058558000032005a0100b800006400b10605300000c8016004026,0x190038834300000032007104840000006400e10a09200000c801c20c0ac000019003802420000003200700100b000006400c61110000000c8018a24224,0x19800a40805c00003300148100a0000066001c0201400000cc00320402e0000198006408058000033000a8100b000006600100605800000c801c804030,
0x1980104e8e4c000033002095149800006600390605600000cc00700c0ae000019800e00805800003300188302b800006600300201700000cc005804028,0x19801700805c000033002e0100b0000066005c0201500000cc00b20402e000019801640805800003300260100b000006600490201600000cc008854524,0x19801e418158000033003c0100b000006600690605600000cc00d00402c000019801944845800003300320100b000006600610201600000cc00b84442e,0x198029044400000033004e2120b8000066009c4241600000cc01225c5ae00001980240a8a5c0000330044b332b800006600886261700000cc010894924,0x19803100805c00003300608100b800006600ac4241500000cc01540200000001980298444000000330052a120c000006600a51211700000cc014a24224,0x1a000700805000003400068100c000006800080605800000cc01984442e0000198032854500000033006310900000006600c52221200000cc018842400,
0x1a001004845800003400200302c000006800350a09500000d0006a0403000001a000b40805c00003400160100a800006800250201700000d0003a0402c,0x1a00194484600000340031048400000068005d0201800000d000b20c0b000001a0016008060000034002a8100b000006800411615600000d000821c1b0,0x1a0028004000000034004ea120b8000068009d4241600000d0012a0402a00001a002344845800003400409312b800006800802221700000d000d82422e,0x1a801740805c000035002e8100b000006a00482625800000d4007a0402e00001a800d40805400003400669110b800006800cc0201800000d0015a8482a,0x1a802b00c080000035005601009000006a00a61110000000d4014a2422400001a80290444000000350046b130c000006a00750201600000d400e81412e,0x1b000f408048000036001e01009000006c003c0100000000d800700c0ae00001b000d428260000036000e0100b800006c00190201700000d401aa5452c,
0x1b001f008060000036003c8100c000006c00650201700000d800b80402400001b0016018160000036002b04840000006c00540908000000d8007c02000,0x1b002c509048000036005820a00000006c009d0201500000d801384443000001b0027008048000036004c9110c000006c00950a09800000d801108c8ae,0x1b003308480000003600660100b000006c00c62120000000d8018a4442400001b0031084800000036005ca322b800006c00b84241700000d8016482800,0x1b003c00c080000036007801009000006c00f00100000000d801d80403000001b003a408060000036006691109000006c00cc2322000000d8019844424,0x32800c814100000040820000000c0000810000000018000100282000003000020010000000600004000080000b400008000100000f80000d801e204024,0x40400000000600007600530888000000ea00412625200001b000221c1a4000036000403c38000006c00080706900000d800100d0c000001ac00483432e,
0x5040000000060000a0020800007c000140041000008800028008000001100004e8023448450000082080800000c0001040010000018000202000000011,0xa5391001c01800014a721003802800018100000000f8000300080000011000060000400003e0000c000080000440001460400000018000284002000003,0xc1801a00805c000182001c8302b0000304003802016000060401a44a4800000c08031844400000181006289089000030200c4111000000534015884830,0xda001f40806000019900340100b000032800340a097000064c00340a0800000c9800443835000019300080504a0000322004c020160000610004a0402e,0x4008100000006000800820800000c00100018100000f8002000302000011000400010000003e000800000800000c001000000000024800200000000003b,0x46002040000060008a080000000440011400400000088002202000000011000420000400000600082080000000440010400400000088002080002000011,
0x8018104000006001000820000000c002001001000001800400030200000300080000040000220008c0800000004400118018100000f8002300302000011,0xc0001040000060018000008000044002100040000008800410008000001100081041000000220010200c0800000c0020400410000018004080000000011,0x14004000000022002060080800000c0040030400000018008006002000003000c41000400000600182002000000440030400000000088006002000000011,0x181041040000060030208000000044006040040000008800c00c00200001f0018018004000022003000800000004400504000000000f800a004080000011,0x100104000000022020020040800000c040006040000008808000000200001f010000000000009202000000000000ec040000000000016800c30c002000003,0x104004100000006020800800800000c04100008100000180820000800000030100608100000006020043020000000c0400460010000018080082002000003,
0x200004000000022021020020000004404118004000000880820820000000030104100000000022020803000800000c0410020400000018082002082000003,0x300000100000022043000020000004408100000000000f8100200080000011020010010000002204002000000000b408004000000000f8100080000000011,0x40050400000002208008080000000441000c40010000018200082000000011040000040400000608000002000000440c00c10000000088180002000000011,0x5040000000000220a0060800000004414008004000000f82801000800000110500100000000022082000800000000c1030040010000018202202000000011,0x60050400000003e0c00a08000000044180140040000001830008010200000306000006040000220c0000040800000c1450400000000088282080000000011,0xc080080000000441810000400000088300300002000011]
def treeStart (i : Nat) := (starts[i/32]?.getD 0 >>> (13*(i%32)))%8192
def treeWord (i j : Nat) :=
  let k := treeStart i+j
  let v := (entries[k/32]?.getD 0 >>> (12*(k%32)))%4096
  (tokens[v/8]?.getD 0 >>> (63*(v%8)))%9223372036854775808
end FiniteModuli.Twin420

namespace FiniteModuli.Twin420
open Base420
def accepted (i : Nat) : Prop :=
  let B := tripleRow i
  let K := twinLabels i
  check B K (treeWord i) 4 [] 0=true ∧
  baseAt B 1=baseAt B 0 ∧ baseAt B 2=baseAt B 0 ∧
  tag K 0=10 ∧ tag K 1=10 ∧ tag K 2=9 ∧
  ∀ j : I,3≤j.val →
    tag K j<9 ∧ CubeCRT.paths 30 (baseAt B) 4 j (Fin.ofNat 9 (tag K j))=true

instance (i : Nat) : Decidable (accepted i) := by unfold accepted; infer_instance

def batch (s : Nat) : Nat → Bool
  | 0 => true
  | n+1 => batch s n && decide (accepted (s+n))

def Range (a b : Nat) : Prop := ∀ i, a ≤ i → i < b → accepted i

theorem of_batch (a n : Nat) (h : batch a n=true) : Range a (a+n) := by
  intro i lo hi
  induction n with
  | zero => omega
  | succ n ih =>
    have both : batch a n=true ∧ accepted (a+n) := by simpa [batch] using h
    by_cases eq : i=a+n
    · simpa [eq] using both.2
    · exact ih both.1 (by omega)

theorem join {a b c : Nat} (u : Range a b) (v : Range b c) : Range a c := by
  intro i lo hi
  by_cases h : i < b
  · exact u i lo h
  · exact v i (by omega) hi

end FiniteModuli.Twin420

namespace FiniteModuli.Twin420
open Base420

theorem lift_of_accepted (i : Nat) (valid : accepted i) {A : Finset (ZMod 420)}
    (cube : CubeCRT.Cubes A) (P : I → ZMod 420) (inj : Function.Injective P) (inside : ∀j,P j∈A)
    (b : ∀j,(P j).val%30=baseAt (tripleRow i) j)
    (non : ∀j l,j≠l→¬IsUnit (P j-P l)) : False := by
  obtain ⟨checked,b1,b2,h0,h1,h2,labels⟩ := valid
  let rest (j : I) (hj : 3≤j.val) : tag (twinLabels i) j<9 := (labels j hj).1
  have cn (j : I) (hj : 3≤j.val) :
      CubeCRT.paths 30 (baseAt (tripleRow i)) 4 j ⟨tag (twinLabels i) j, rest j hj⟩=true := by
    have eq : Fin.ofNat 9 (tag (twinLabels i) j)=⟨tag (twinLabels i) j, rest j hj⟩ := by
      apply Fin.ext
      exact Nat.mod_eq_of_lt (rest j hj)
    simpa only [eq] using (labels j hj).2
  obtain ⟨Q,a,d,u,qi,ins,qc,_,one,read⟩ :=
    TripleNormalize420.reorder_and_tag cube P inj inside _ b non b1 b2 _ h0 h1 h2 rest 4 cn
  exact sound (treeWord i) 4 [] 0 checked cube Q qi ins u one (by simp) a d qc read

end FiniteModuli.Twin420

namespace FiniteModuli.Twin420
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert0 : PLift (batch 0 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert2 : PLift (batch 2 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert4 : PLift (batch 4 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert6 : PLift (batch 6 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert8 : PLift (batch 8 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert10 : PLift (batch 10 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert12 : PLift (batch 12 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert14 : PLift (batch 14 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert16 : PLift (batch 16 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert18 : PLift (batch 18 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert20 : PLift (batch 20 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert22 : PLift (batch 22 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert24 : PLift (batch 24 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert26 : PLift (batch 26 1 = true) := ⟨by decide +kernel⟩
theorem region0 : Range 0 27 := (join (join (join (of_batch 0 2 tcert0.down) (join (of_batch 2 2 tcert2.down) (of_batch 4 2 tcert4.down))) (join (join (of_batch 6 2 tcert6.down) (of_batch 8 2 tcert8.down)) (join (of_batch 10 2 tcert10.down) (of_batch 12 2 tcert12.down)))) (join (join (of_batch 14 2 tcert14.down) (join (of_batch 16 2 tcert16.down) (of_batch 18 2 tcert18.down))) (join (join (of_batch 20 2 tcert20.down) (of_batch 22 2 tcert22.down)) (join (of_batch 24 2 tcert24.down) (of_batch 26 1 tcert26.down)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert27 : PLift (batch 27 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert29 : PLift (batch 29 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert31 : PLift (batch 31 2 = true) := ⟨by decide +kernel⟩
theorem region27 : Range 27 33 := (join (of_batch 27 2 tcert27.down) (join (of_batch 29 2 tcert29.down) (of_batch 31 2 tcert31.down)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert33 : PLift (batch 33 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert35 : PLift (batch 35 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert37 : PLift (batch 37 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert39 : PLift (batch 39 1 = true) := ⟨by decide +kernel⟩
theorem region33 : Range 33 40 := (join (join (of_batch 33 2 tcert33.down) (of_batch 35 2 tcert35.down)) (join (of_batch 37 2 tcert37.down) (of_batch 39 1 tcert39.down)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert40 : PLift (batch 40 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert42 : PLift (batch 42 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert44 : PLift (batch 44 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert46 : PLift (batch 46 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert48 : PLift (batch 48 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert50 : PLift (batch 50 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert52 : PLift (batch 52 1 = true) := ⟨by decide +kernel⟩
theorem region40 : Range 40 53 := (join (join (of_batch 40 2 tcert40.down) (join (of_batch 42 2 tcert42.down) (of_batch 44 2 tcert44.down))) (join (join (of_batch 46 2 tcert46.down) (of_batch 48 2 tcert48.down)) (join (of_batch 50 2 tcert50.down) (of_batch 52 1 tcert52.down))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert53 : PLift (batch 53 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert55 : PLift (batch 55 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert57 : PLift (batch 57 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert59 : PLift (batch 59 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert61 : PLift (batch 61 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert63 : PLift (batch 63 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert65 : PLift (batch 65 2 = true) := ⟨by decide +kernel⟩
theorem region53 : Range 53 67 := (join (join (of_batch 53 2 tcert53.down) (join (of_batch 55 2 tcert55.down) (of_batch 57 2 tcert57.down))) (join (join (of_batch 59 2 tcert59.down) (of_batch 61 2 tcert61.down)) (join (of_batch 63 2 tcert63.down) (of_batch 65 2 tcert65.down))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert67 : PLift (batch 67 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert69 : PLift (batch 69 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert71 : PLift (batch 71 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert73 : PLift (batch 73 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert75 : PLift (batch 75 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert77 : PLift (batch 77 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert79 : PLift (batch 79 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert81 : PLift (batch 81 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert83 : PLift (batch 83 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert85 : PLift (batch 85 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert87 : PLift (batch 87 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert89 : PLift (batch 89 2 = true) := ⟨by decide +kernel⟩
theorem region67 : Range 67 91 := (join (join (join (of_batch 67 2 tcert67.down) (join (of_batch 69 2 tcert69.down) (of_batch 71 2 tcert71.down))) (join (of_batch 73 2 tcert73.down) (join (of_batch 75 2 tcert75.down) (of_batch 77 2 tcert77.down)))) (join (join (of_batch 79 2 tcert79.down) (join (of_batch 81 2 tcert81.down) (of_batch 83 2 tcert83.down))) (join (of_batch 85 2 tcert85.down) (join (of_batch 87 2 tcert87.down) (of_batch 89 2 tcert89.down)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert91 : PLift (batch 91 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert93 : PLift (batch 93 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert95 : PLift (batch 95 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert97 : PLift (batch 97 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert99 : PLift (batch 99 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert101 : PLift (batch 101 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert103 : PLift (batch 103 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert105 : PLift (batch 105 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert107 : PLift (batch 107 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert109 : PLift (batch 109 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert111 : PLift (batch 111 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert113 : PLift (batch 113 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert115 : PLift (batch 115 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert117 : PLift (batch 117 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert119 : PLift (batch 119 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert121 : PLift (batch 121 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert123 : PLift (batch 123 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert125 : PLift (batch 125 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert127 : PLift (batch 127 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert129 : PLift (batch 129 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert131 : PLift (batch 131 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert133 : PLift (batch 133 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert135 : PLift (batch 135 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert137 : PLift (batch 137 2 = true) := ⟨by decide +kernel⟩
theorem region91 : Range 91 139 := (join (join (join (join (of_batch 91 2 tcert91.down) (join (of_batch 93 2 tcert93.down) (of_batch 95 2 tcert95.down))) (join (of_batch 97 2 tcert97.down) (join (of_batch 99 2 tcert99.down) (of_batch 101 2 tcert101.down)))) (join (join (of_batch 103 2 tcert103.down) (join (of_batch 105 2 tcert105.down) (of_batch 107 2 tcert107.down))) (join (of_batch 109 2 tcert109.down) (join (of_batch 111 2 tcert111.down) (of_batch 113 2 tcert113.down))))) (join (join (join (of_batch 115 2 tcert115.down) (join (of_batch 117 2 tcert117.down) (of_batch 119 2 tcert119.down))) (join (of_batch 121 2 tcert121.down) (join (of_batch 123 2 tcert123.down) (of_batch 125 2 tcert125.down)))) (join (join (of_batch 127 2 tcert127.down) (join (of_batch 129 2 tcert129.down) (of_batch 131 2 tcert131.down))) (join (of_batch 133 2 tcert133.down) (join (of_batch 135 2 tcert135.down) (of_batch 137 2 tcert137.down))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert139 : PLift (batch 139 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert141 : PLift (batch 141 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert143 : PLift (batch 143 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert145 : PLift (batch 145 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert147 : PLift (batch 147 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert149 : PLift (batch 149 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert151 : PLift (batch 151 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert153 : PLift (batch 153 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert155 : PLift (batch 155 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert157 : PLift (batch 157 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert159 : PLift (batch 159 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert161 : PLift (batch 161 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert163 : PLift (batch 163 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert165 : PLift (batch 165 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert167 : PLift (batch 167 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert169 : PLift (batch 169 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert171 : PLift (batch 171 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert173 : PLift (batch 173 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert175 : PLift (batch 175 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert177 : PLift (batch 177 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert179 : PLift (batch 179 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert181 : PLift (batch 181 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert183 : PLift (batch 183 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert185 : PLift (batch 185 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert187 : PLift (batch 187 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert189 : PLift (batch 189 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert191 : PLift (batch 191 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert193 : PLift (batch 193 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert195 : PLift (batch 195 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert197 : PLift (batch 197 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert199 : PLift (batch 199 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert201 : PLift (batch 201 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert203 : PLift (batch 203 2 = true) := ⟨by decide +kernel⟩
theorem region139 : Range 139 205 := (join (join (join (join (join (of_batch 139 2 tcert139.down) (of_batch 141 2 tcert141.down)) (join (of_batch 143 2 tcert143.down) (of_batch 145 2 tcert145.down))) (join (join (of_batch 147 2 tcert147.down) (of_batch 149 2 tcert149.down)) (join (of_batch 151 2 tcert151.down) (of_batch 153 2 tcert153.down)))) (join (join (join (of_batch 155 2 tcert155.down) (of_batch 157 2 tcert157.down)) (join (of_batch 159 2 tcert159.down) (of_batch 161 2 tcert161.down))) (join (join (of_batch 163 2 tcert163.down) (of_batch 165 2 tcert165.down)) (join (of_batch 167 2 tcert167.down) (of_batch 169 2 tcert169.down))))) (join (join (join (join (of_batch 171 2 tcert171.down) (of_batch 173 2 tcert173.down)) (join (of_batch 175 2 tcert175.down) (of_batch 177 2 tcert177.down))) (join (join (of_batch 179 2 tcert179.down) (of_batch 181 2 tcert181.down)) (join (of_batch 183 2 tcert183.down) (of_batch 185 2 tcert185.down)))) (join (join (join (of_batch 187 2 tcert187.down) (of_batch 189 2 tcert189.down)) (join (of_batch 191 2 tcert191.down) (of_batch 193 2 tcert193.down))) (join (join (of_batch 195 2 tcert195.down) (of_batch 197 2 tcert197.down)) (join (of_batch 199 2 tcert199.down) (join (of_batch 201 2 tcert201.down) (of_batch 203 2 tcert203.down)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert205 : PLift (batch 205 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert207 : PLift (batch 207 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert209 : PLift (batch 209 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert211 : PLift (batch 211 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert213 : PLift (batch 213 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert215 : PLift (batch 215 1 = true) := ⟨by decide +kernel⟩
theorem region205 : Range 205 216 := (join (join (of_batch 205 2 tcert205.down) (join (of_batch 207 2 tcert207.down) (of_batch 209 2 tcert209.down))) (join (of_batch 211 2 tcert211.down) (join (of_batch 213 2 tcert213.down) (of_batch 215 1 tcert215.down))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert216 : PLift (batch 216 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert218 : PLift (batch 218 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert220 : PLift (batch 220 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert222 : PLift (batch 222 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert224 : PLift (batch 224 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert226 : PLift (batch 226 2 = true) := ⟨by decide +kernel⟩
theorem region216 : Range 216 228 := (join (join (of_batch 216 2 tcert216.down) (join (of_batch 218 2 tcert218.down) (of_batch 220 2 tcert220.down))) (join (of_batch 222 2 tcert222.down) (join (of_batch 224 2 tcert224.down) (of_batch 226 2 tcert226.down))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert228 : PLift (batch 228 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert230 : PLift (batch 230 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert232 : PLift (batch 232 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert234 : PLift (batch 234 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert236 : PLift (batch 236 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert238 : PLift (batch 238 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert240 : PLift (batch 240 1 = true) := ⟨by decide +kernel⟩
theorem region228 : Range 228 241 := (join (join (of_batch 228 2 tcert228.down) (join (of_batch 230 2 tcert230.down) (of_batch 232 2 tcert232.down))) (join (join (of_batch 234 2 tcert234.down) (of_batch 236 2 tcert236.down)) (join (of_batch 238 2 tcert238.down) (of_batch 240 1 tcert240.down))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert241 : PLift (batch 241 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert243 : PLift (batch 243 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert245 : PLift (batch 245 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert247 : PLift (batch 247 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert249 : PLift (batch 249 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert251 : PLift (batch 251 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert253 : PLift (batch 253 1 = true) := ⟨by decide +kernel⟩
theorem region241 : Range 241 254 := (join (join (of_batch 241 2 tcert241.down) (join (of_batch 243 2 tcert243.down) (of_batch 245 2 tcert245.down))) (join (join (of_batch 247 2 tcert247.down) (of_batch 249 2 tcert249.down)) (join (of_batch 251 2 tcert251.down) (of_batch 253 1 tcert253.down))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert254 : PLift (batch 254 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert256 : PLift (batch 256 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert258 : PLift (batch 258 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert260 : PLift (batch 260 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert262 : PLift (batch 262 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert264 : PLift (batch 264 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert266 : PLift (batch 266 2 = true) := ⟨by decide +kernel⟩
theorem region254 : Range 254 268 := (join (join (of_batch 254 2 tcert254.down) (join (of_batch 256 2 tcert256.down) (of_batch 258 2 tcert258.down))) (join (join (of_batch 260 2 tcert260.down) (of_batch 262 2 tcert262.down)) (join (of_batch 264 2 tcert264.down) (of_batch 266 2 tcert266.down))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert268 : PLift (batch 268 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert270 : PLift (batch 270 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert272 : PLift (batch 272 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert274 : PLift (batch 274 1 = true) := ⟨by decide +kernel⟩
theorem region268 : Range 268 275 := (join (join (of_batch 268 2 tcert268.down) (of_batch 270 2 tcert270.down)) (join (of_batch 272 2 tcert272.down) (of_batch 274 1 tcert274.down)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert275 : PLift (batch 275 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert277 : PLift (batch 277 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert279 : PLift (batch 279 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert281 : PLift (batch 281 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert283 : PLift (batch 283 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert285 : PLift (batch 285 1 = true) := ⟨by decide +kernel⟩
theorem region275 : Range 275 286 := (join (join (of_batch 275 2 tcert275.down) (join (of_batch 277 2 tcert277.down) (of_batch 279 2 tcert279.down))) (join (of_batch 281 2 tcert281.down) (join (of_batch 283 2 tcert283.down) (of_batch 285 1 tcert285.down))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert286 : PLift (batch 286 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert288 : PLift (batch 288 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert290 : PLift (batch 290 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert292 : PLift (batch 292 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert294 : PLift (batch 294 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert296 : PLift (batch 296 2 = true) := ⟨by decide +kernel⟩
theorem region286 : Range 286 298 := (join (join (of_batch 286 2 tcert286.down) (join (of_batch 288 2 tcert288.down) (of_batch 290 2 tcert290.down))) (join (of_batch 292 2 tcert292.down) (join (of_batch 294 2 tcert294.down) (of_batch 296 2 tcert296.down))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert298 : PLift (batch 298 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert300 : PLift (batch 300 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert302 : PLift (batch 302 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert304 : PLift (batch 304 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert306 : PLift (batch 306 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert308 : PLift (batch 308 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert310 : PLift (batch 310 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert312 : PLift (batch 312 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert314 : PLift (batch 314 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert316 : PLift (batch 316 1 = true) := ⟨by decide +kernel⟩
theorem region298 : Range 298 317 := (join (join (join (of_batch 298 2 tcert298.down) (of_batch 300 2 tcert300.down)) (join (of_batch 302 2 tcert302.down) (join (of_batch 304 2 tcert304.down) (of_batch 306 2 tcert306.down)))) (join (join (of_batch 308 2 tcert308.down) (of_batch 310 2 tcert310.down)) (join (of_batch 312 2 tcert312.down) (join (of_batch 314 2 tcert314.down) (of_batch 316 1 tcert316.down)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert317 : PLift (batch 317 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert319 : PLift (batch 319 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert321 : PLift (batch 321 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert323 : PLift (batch 323 2 = true) := ⟨by decide +kernel⟩
theorem region317 : Range 317 325 := (join (join (of_batch 317 2 tcert317.down) (of_batch 319 2 tcert319.down)) (join (of_batch 321 2 tcert321.down) (of_batch 323 2 tcert323.down)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert325 : PLift (batch 325 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert327 : PLift (batch 327 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert329 : PLift (batch 329 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert331 : PLift (batch 331 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert333 : PLift (batch 333 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert335 : PLift (batch 335 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert337 : PLift (batch 337 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert339 : PLift (batch 339 2 = true) := ⟨by decide +kernel⟩
theorem region325 : Range 325 341 := (join (join (join (of_batch 325 2 tcert325.down) (of_batch 327 2 tcert327.down)) (join (of_batch 329 2 tcert329.down) (of_batch 331 2 tcert331.down))) (join (join (of_batch 333 2 tcert333.down) (of_batch 335 2 tcert335.down)) (join (of_batch 337 2 tcert337.down) (of_batch 339 2 tcert339.down))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert341 : PLift (batch 341 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert343 : PLift (batch 343 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert345 : PLift (batch 345 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert347 : PLift (batch 347 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert349 : PLift (batch 349 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert351 : PLift (batch 351 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert353 : PLift (batch 353 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert355 : PLift (batch 355 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert357 : PLift (batch 357 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert359 : PLift (batch 359 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert361 : PLift (batch 361 2 = true) := ⟨by decide +kernel⟩
theorem region341 : Range 341 363 := (join (join (join (of_batch 341 2 tcert341.down) (of_batch 343 2 tcert343.down)) (join (of_batch 345 2 tcert345.down) (join (of_batch 347 2 tcert347.down) (of_batch 349 2 tcert349.down)))) (join (join (of_batch 351 2 tcert351.down) (join (of_batch 353 2 tcert353.down) (of_batch 355 2 tcert355.down))) (join (of_batch 357 2 tcert357.down) (join (of_batch 359 2 tcert359.down) (of_batch 361 2 tcert361.down)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert363 : PLift (batch 363 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert365 : PLift (batch 365 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert367 : PLift (batch 367 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert369 : PLift (batch 369 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert371 : PLift (batch 371 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert373 : PLift (batch 373 2 = true) := ⟨by decide +kernel⟩
theorem region363 : Range 363 375 := (join (join (of_batch 363 2 tcert363.down) (join (of_batch 365 2 tcert365.down) (of_batch 367 2 tcert367.down))) (join (of_batch 369 2 tcert369.down) (join (of_batch 371 2 tcert371.down) (of_batch 373 2 tcert373.down))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert375 : PLift (batch 375 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert377 : PLift (batch 377 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert379 : PLift (batch 379 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert381 : PLift (batch 381 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert383 : PLift (batch 383 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert385 : PLift (batch 385 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert387 : PLift (batch 387 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert389 : PLift (batch 389 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert391 : PLift (batch 391 2 = true) := ⟨by decide +kernel⟩
theorem region375 : Range 375 393 := (join (join (join (of_batch 375 2 tcert375.down) (of_batch 377 2 tcert377.down)) (join (of_batch 379 2 tcert379.down) (of_batch 381 2 tcert381.down))) (join (join (of_batch 383 2 tcert383.down) (of_batch 385 2 tcert385.down)) (join (of_batch 387 2 tcert387.down) (join (of_batch 389 2 tcert389.down) (of_batch 391 2 tcert391.down)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert393 : PLift (batch 393 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert395 : PLift (batch 395 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert397 : PLift (batch 397 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert399 : PLift (batch 399 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert401 : PLift (batch 401 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert403 : PLift (batch 403 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert405 : PLift (batch 405 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert407 : PLift (batch 407 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert409 : PLift (batch 409 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert411 : PLift (batch 411 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert413 : PLift (batch 413 1 = true) := ⟨by decide +kernel⟩
theorem region393 : Range 393 414 := (join (join (join (of_batch 393 2 tcert393.down) (of_batch 395 2 tcert395.down)) (join (of_batch 397 2 tcert397.down) (join (of_batch 399 2 tcert399.down) (of_batch 401 2 tcert401.down)))) (join (join (of_batch 403 2 tcert403.down) (join (of_batch 405 2 tcert405.down) (of_batch 407 2 tcert407.down))) (join (of_batch 409 2 tcert409.down) (join (of_batch 411 2 tcert411.down) (of_batch 413 1 tcert413.down)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert414 : PLift (batch 414 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert416 : PLift (batch 416 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert418 : PLift (batch 418 2 = true) := ⟨by decide +kernel⟩
theorem region414 : Range 414 420 := (join (of_batch 414 2 tcert414.down) (join (of_batch 416 2 tcert416.down) (of_batch 418 2 tcert418.down)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert420 : PLift (batch 420 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert422 : PLift (batch 422 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert424 : PLift (batch 424 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert426 : PLift (batch 426 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert428 : PLift (batch 428 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert430 : PLift (batch 430 1 = true) := ⟨by decide +kernel⟩
theorem region420 : Range 420 431 := (join (join (of_batch 420 2 tcert420.down) (join (of_batch 422 2 tcert422.down) (of_batch 424 2 tcert424.down))) (join (of_batch 426 2 tcert426.down) (join (of_batch 428 2 tcert428.down) (of_batch 430 1 tcert430.down))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert431 : PLift (batch 431 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert433 : PLift (batch 433 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert435 : PLift (batch 435 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert437 : PLift (batch 437 2 = true) := ⟨by decide +kernel⟩
theorem region431 : Range 431 439 := (join (join (of_batch 431 2 tcert431.down) (of_batch 433 2 tcert433.down)) (join (of_batch 435 2 tcert435.down) (of_batch 437 2 tcert437.down)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert439 : PLift (batch 439 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert441 : PLift (batch 441 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert443 : PLift (batch 443 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert445 : PLift (batch 445 2 = true) := ⟨by decide +kernel⟩
theorem region439 : Range 439 447 := (join (join (of_batch 439 2 tcert439.down) (of_batch 441 2 tcert441.down)) (join (of_batch 443 2 tcert443.down) (of_batch 445 2 tcert445.down)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert447 : PLift (batch 447 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert449 : PLift (batch 449 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert451 : PLift (batch 451 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert453 : PLift (batch 453 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert455 : PLift (batch 455 2 = true) := ⟨by decide +kernel⟩
theorem region447 : Range 447 457 := (join (join (of_batch 447 2 tcert447.down) (of_batch 449 2 tcert449.down)) (join (of_batch 451 2 tcert451.down) (join (of_batch 453 2 tcert453.down) (of_batch 455 2 tcert455.down))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert457 : PLift (batch 457 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert459 : PLift (batch 459 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert461 : PLift (batch 461 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert463 : PLift (batch 463 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert465 : PLift (batch 465 2 = true) := ⟨by decide +kernel⟩
theorem region457 : Range 457 467 := (join (join (of_batch 457 2 tcert457.down) (of_batch 459 2 tcert459.down)) (join (of_batch 461 2 tcert461.down) (join (of_batch 463 2 tcert463.down) (of_batch 465 2 tcert465.down))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert467 : PLift (batch 467 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert469 : PLift (batch 469 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert471 : PLift (batch 471 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert473 : PLift (batch 473 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert475 : PLift (batch 475 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert477 : PLift (batch 477 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert479 : PLift (batch 479 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert481 : PLift (batch 481 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert483 : PLift (batch 483 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert485 : PLift (batch 485 1 = true) := ⟨by decide +kernel⟩
theorem region467 : Range 467 486 := (join (join (join (of_batch 467 2 tcert467.down) (of_batch 469 2 tcert469.down)) (join (of_batch 471 2 tcert471.down) (join (of_batch 473 2 tcert473.down) (of_batch 475 2 tcert475.down)))) (join (join (of_batch 477 2 tcert477.down) (of_batch 479 2 tcert479.down)) (join (of_batch 481 2 tcert481.down) (join (of_batch 483 2 tcert483.down) (of_batch 485 1 tcert485.down)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert486 : PLift (batch 486 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert488 : PLift (batch 488 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert490 : PLift (batch 490 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert492 : PLift (batch 492 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert494 : PLift (batch 494 1 = true) := ⟨by decide +kernel⟩
theorem region486 : Range 486 495 := (join (join (of_batch 486 2 tcert486.down) (of_batch 488 2 tcert488.down)) (join (of_batch 490 2 tcert490.down) (join (of_batch 492 2 tcert492.down) (of_batch 494 1 tcert494.down))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert495 : PLift (batch 495 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert497 : PLift (batch 497 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert499 : PLift (batch 499 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert501 : PLift (batch 501 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert503 : PLift (batch 503 1 = true) := ⟨by decide +kernel⟩
theorem region495 : Range 495 504 := (join (join (of_batch 495 2 tcert495.down) (of_batch 497 2 tcert497.down)) (join (of_batch 499 2 tcert499.down) (join (of_batch 501 2 tcert501.down) (of_batch 503 1 tcert503.down))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert504 : PLift (batch 504 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert506 : PLift (batch 506 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert508 : PLift (batch 508 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert510 : PLift (batch 510 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert512 : PLift (batch 512 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert514 : PLift (batch 514 1 = true) := ⟨by decide +kernel⟩
theorem region504 : Range 504 515 := (join (join (of_batch 504 2 tcert504.down) (join (of_batch 506 2 tcert506.down) (of_batch 508 2 tcert508.down))) (join (of_batch 510 2 tcert510.down) (join (of_batch 512 2 tcert512.down) (of_batch 514 1 tcert514.down))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert515 : PLift (batch 515 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert517 : PLift (batch 517 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert519 : PLift (batch 519 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert521 : PLift (batch 521 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert523 : PLift (batch 523 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert525 : PLift (batch 525 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert527 : PLift (batch 527 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert529 : PLift (batch 529 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert531 : PLift (batch 531 1 = true) := ⟨by decide +kernel⟩
theorem region515 : Range 515 532 := (join (join (join (of_batch 515 2 tcert515.down) (of_batch 517 2 tcert517.down)) (join (of_batch 519 2 tcert519.down) (of_batch 521 2 tcert521.down))) (join (join (of_batch 523 2 tcert523.down) (of_batch 525 2 tcert525.down)) (join (of_batch 527 2 tcert527.down) (join (of_batch 529 2 tcert529.down) (of_batch 531 1 tcert531.down)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert532 : PLift (batch 532 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert534 : PLift (batch 534 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert536 : PLift (batch 536 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert538 : PLift (batch 538 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert540 : PLift (batch 540 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert542 : PLift (batch 542 2 = true) := ⟨by decide +kernel⟩
theorem region532 : Range 532 544 := (join (join (of_batch 532 2 tcert532.down) (join (of_batch 534 2 tcert534.down) (of_batch 536 2 tcert536.down))) (join (of_batch 538 2 tcert538.down) (join (of_batch 540 2 tcert540.down) (of_batch 542 2 tcert542.down))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert544 : PLift (batch 544 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert546 : PLift (batch 546 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert548 : PLift (batch 548 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert550 : PLift (batch 550 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert552 : PLift (batch 552 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert554 : PLift (batch 554 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert556 : PLift (batch 556 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert558 : PLift (batch 558 2 = true) := ⟨by decide +kernel⟩
theorem region544 : Range 544 560 := (join (join (join (of_batch 544 2 tcert544.down) (of_batch 546 2 tcert546.down)) (join (of_batch 548 2 tcert548.down) (of_batch 550 2 tcert550.down))) (join (join (of_batch 552 2 tcert552.down) (of_batch 554 2 tcert554.down)) (join (of_batch 556 2 tcert556.down) (of_batch 558 2 tcert558.down))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert560 : PLift (batch 560 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert562 : PLift (batch 562 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert564 : PLift (batch 564 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert566 : PLift (batch 566 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert568 : PLift (batch 568 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert570 : PLift (batch 570 1 = true) := ⟨by decide +kernel⟩
theorem region560 : Range 560 571 := (join (join (of_batch 560 2 tcert560.down) (join (of_batch 562 2 tcert562.down) (of_batch 564 2 tcert564.down))) (join (of_batch 566 2 tcert566.down) (join (of_batch 568 2 tcert568.down) (of_batch 570 1 tcert570.down))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert571 : PLift (batch 571 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert573 : PLift (batch 573 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert575 : PLift (batch 575 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert577 : PLift (batch 577 1 = true) := ⟨by decide +kernel⟩
theorem region571 : Range 571 578 := (join (join (of_batch 571 2 tcert571.down) (of_batch 573 2 tcert573.down)) (join (of_batch 575 2 tcert575.down) (of_batch 577 1 tcert577.down)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert578 : PLift (batch 578 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert580 : PLift (batch 580 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert582 : PLift (batch 582 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert584 : PLift (batch 584 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert586 : PLift (batch 586 2 = true) := ⟨by decide +kernel⟩
theorem region578 : Range 578 588 := (join (join (of_batch 578 2 tcert578.down) (of_batch 580 2 tcert580.down)) (join (of_batch 582 2 tcert582.down) (join (of_batch 584 2 tcert584.down) (of_batch 586 2 tcert586.down))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert588 : PLift (batch 588 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert590 : PLift (batch 590 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert592 : PLift (batch 592 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert594 : PLift (batch 594 1 = true) := ⟨by decide +kernel⟩
theorem region588 : Range 588 595 := (join (join (of_batch 588 2 tcert588.down) (of_batch 590 2 tcert590.down)) (join (of_batch 592 2 tcert592.down) (of_batch 594 1 tcert594.down)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert595 : PLift (batch 595 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert597 : PLift (batch 597 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert599 : PLift (batch 599 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert601 : PLift (batch 601 1 = true) := ⟨by decide +kernel⟩
theorem region595 : Range 595 602 := (join (join (of_batch 595 2 tcert595.down) (of_batch 597 2 tcert597.down)) (join (of_batch 599 2 tcert599.down) (of_batch 601 1 tcert601.down)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert602 : PLift (batch 602 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert604 : PLift (batch 604 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert606 : PLift (batch 606 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert608 : PLift (batch 608 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert610 : PLift (batch 610 1 = true) := ⟨by decide +kernel⟩
theorem region602 : Range 602 611 := (join (join (of_batch 602 2 tcert602.down) (of_batch 604 2 tcert604.down)) (join (of_batch 606 2 tcert606.down) (join (of_batch 608 2 tcert608.down) (of_batch 610 1 tcert610.down))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert611 : PLift (batch 611 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert613 : PLift (batch 613 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert615 : PLift (batch 615 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert617 : PLift (batch 617 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert619 : PLift (batch 619 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert621 : PLift (batch 621 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert623 : PLift (batch 623 2 = true) := ⟨by decide +kernel⟩
theorem region611 : Range 611 625 := (join (join (of_batch 611 2 tcert611.down) (join (of_batch 613 2 tcert613.down) (of_batch 615 2 tcert615.down))) (join (join (of_batch 617 2 tcert617.down) (of_batch 619 2 tcert619.down)) (join (of_batch 621 2 tcert621.down) (of_batch 623 2 tcert623.down))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert625 : PLift (batch 625 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert627 : PLift (batch 627 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert629 : PLift (batch 629 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert631 : PLift (batch 631 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert633 : PLift (batch 633 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert635 : PLift (batch 635 1 = true) := ⟨by decide +kernel⟩
theorem region625 : Range 625 636 := (join (join (of_batch 625 2 tcert625.down) (join (of_batch 627 2 tcert627.down) (of_batch 629 2 tcert629.down))) (join (of_batch 631 2 tcert631.down) (join (of_batch 633 2 tcert633.down) (of_batch 635 1 tcert635.down))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert636 : PLift (batch 636 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert638 : PLift (batch 638 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert640 : PLift (batch 640 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert642 : PLift (batch 642 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert644 : PLift (batch 644 1 = true) := ⟨by decide +kernel⟩
theorem region636 : Range 636 645 := (join (join (of_batch 636 2 tcert636.down) (of_batch 638 2 tcert638.down)) (join (of_batch 640 2 tcert640.down) (join (of_batch 642 2 tcert642.down) (of_batch 644 1 tcert644.down))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert645 : PLift (batch 645 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert647 : PLift (batch 647 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert649 : PLift (batch 649 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert651 : PLift (batch 651 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert653 : PLift (batch 653 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert655 : PLift (batch 655 2 = true) := ⟨by decide +kernel⟩
theorem region645 : Range 645 657 := (join (join (of_batch 645 2 tcert645.down) (join (of_batch 647 2 tcert647.down) (of_batch 649 2 tcert649.down))) (join (of_batch 651 2 tcert651.down) (join (of_batch 653 2 tcert653.down) (of_batch 655 2 tcert655.down))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert657 : PLift (batch 657 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert659 : PLift (batch 659 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert661 : PLift (batch 661 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert663 : PLift (batch 663 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert665 : PLift (batch 665 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert667 : PLift (batch 667 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert669 : PLift (batch 669 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert671 : PLift (batch 671 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert673 : PLift (batch 673 1 = true) := ⟨by decide +kernel⟩
theorem region657 : Range 657 674 := (join (join (join (of_batch 657 2 tcert657.down) (of_batch 659 2 tcert659.down)) (join (of_batch 661 2 tcert661.down) (of_batch 663 2 tcert663.down))) (join (join (of_batch 665 2 tcert665.down) (of_batch 667 2 tcert667.down)) (join (of_batch 669 2 tcert669.down) (join (of_batch 671 2 tcert671.down) (of_batch 673 1 tcert673.down)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert674 : PLift (batch 674 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert676 : PLift (batch 676 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert678 : PLift (batch 678 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert680 : PLift (batch 680 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert682 : PLift (batch 682 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert684 : PLift (batch 684 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert686 : PLift (batch 686 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert688 : PLift (batch 688 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert690 : PLift (batch 690 2 = true) := ⟨by decide +kernel⟩
theorem region674 : Range 674 692 := (join (join (join (of_batch 674 2 tcert674.down) (of_batch 676 2 tcert676.down)) (join (of_batch 678 2 tcert678.down) (of_batch 680 2 tcert680.down))) (join (join (of_batch 682 2 tcert682.down) (of_batch 684 2 tcert684.down)) (join (of_batch 686 2 tcert686.down) (join (of_batch 688 2 tcert688.down) (of_batch 690 2 tcert690.down)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert692 : PLift (batch 692 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert694 : PLift (batch 694 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert696 : PLift (batch 696 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert698 : PLift (batch 698 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert700 : PLift (batch 700 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert702 : PLift (batch 702 2 = true) := ⟨by decide +kernel⟩
theorem region692 : Range 692 704 := (join (join (of_batch 692 2 tcert692.down) (join (of_batch 694 2 tcert694.down) (of_batch 696 2 tcert696.down))) (join (of_batch 698 2 tcert698.down) (join (of_batch 700 2 tcert700.down) (of_batch 702 2 tcert702.down))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert704 : PLift (batch 704 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert706 : PLift (batch 706 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert708 : PLift (batch 708 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert710 : PLift (batch 710 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert712 : PLift (batch 712 2 = true) := ⟨by decide +kernel⟩
theorem region704 : Range 704 714 := (join (join (of_batch 704 2 tcert704.down) (of_batch 706 2 tcert706.down)) (join (of_batch 708 2 tcert708.down) (join (of_batch 710 2 tcert710.down) (of_batch 712 2 tcert712.down))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert714 : PLift (batch 714 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert716 : PLift (batch 716 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert718 : PLift (batch 718 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert720 : PLift (batch 720 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert722 : PLift (batch 722 2 = true) := ⟨by decide +kernel⟩
theorem region714 : Range 714 724 := (join (join (of_batch 714 2 tcert714.down) (of_batch 716 2 tcert716.down)) (join (of_batch 718 2 tcert718.down) (join (of_batch 720 2 tcert720.down) (of_batch 722 2 tcert722.down))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert724 : PLift (batch 724 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert726 : PLift (batch 726 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert728 : PLift (batch 728 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert730 : PLift (batch 730 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert732 : PLift (batch 732 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert734 : PLift (batch 734 2 = true) := ⟨by decide +kernel⟩
theorem region724 : Range 724 736 := (join (join (of_batch 724 2 tcert724.down) (join (of_batch 726 2 tcert726.down) (of_batch 728 2 tcert728.down))) (join (of_batch 730 2 tcert730.down) (join (of_batch 732 2 tcert732.down) (of_batch 734 2 tcert734.down))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert736 : PLift (batch 736 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert738 : PLift (batch 738 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert740 : PLift (batch 740 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert742 : PLift (batch 742 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert744 : PLift (batch 744 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert746 : PLift (batch 746 1 = true) := ⟨by decide +kernel⟩
theorem region736 : Range 736 747 := (join (join (of_batch 736 2 tcert736.down) (join (of_batch 738 2 tcert738.down) (of_batch 740 2 tcert740.down))) (join (of_batch 742 2 tcert742.down) (join (of_batch 744 2 tcert744.down) (of_batch 746 1 tcert746.down))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert747 : PLift (batch 747 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert749 : PLift (batch 749 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert751 : PLift (batch 751 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert753 : PLift (batch 753 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert755 : PLift (batch 755 1 = true) := ⟨by decide +kernel⟩
theorem region747 : Range 747 756 := (join (join (of_batch 747 2 tcert747.down) (of_batch 749 2 tcert749.down)) (join (of_batch 751 2 tcert751.down) (join (of_batch 753 2 tcert753.down) (of_batch 755 1 tcert755.down))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert756 : PLift (batch 756 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert758 : PLift (batch 758 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert760 : PLift (batch 760 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert762 : PLift (batch 762 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert764 : PLift (batch 764 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert766 : PLift (batch 766 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert768 : PLift (batch 768 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert770 : PLift (batch 770 1 = true) := ⟨by decide +kernel⟩
theorem region756 : Range 756 771 := (join (join (join (of_batch 756 2 tcert756.down) (of_batch 758 2 tcert758.down)) (join (of_batch 760 2 tcert760.down) (of_batch 762 2 tcert762.down))) (join (join (of_batch 764 2 tcert764.down) (of_batch 766 2 tcert766.down)) (join (of_batch 768 2 tcert768.down) (of_batch 770 1 tcert770.down))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert771 : PLift (batch 771 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert773 : PLift (batch 773 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert775 : PLift (batch 775 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert777 : PLift (batch 777 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert779 : PLift (batch 779 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert781 : PLift (batch 781 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert783 : PLift (batch 783 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert785 : PLift (batch 785 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert787 : PLift (batch 787 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert789 : PLift (batch 789 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert791 : PLift (batch 791 1 = true) := ⟨by decide +kernel⟩
theorem region771 : Range 771 792 := (join (join (join (of_batch 771 2 tcert771.down) (of_batch 773 2 tcert773.down)) (join (of_batch 775 2 tcert775.down) (join (of_batch 777 2 tcert777.down) (of_batch 779 2 tcert779.down)))) (join (join (of_batch 781 2 tcert781.down) (join (of_batch 783 2 tcert783.down) (of_batch 785 2 tcert785.down))) (join (of_batch 787 2 tcert787.down) (join (of_batch 789 2 tcert789.down) (of_batch 791 1 tcert791.down)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert792 : PLift (batch 792 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert794 : PLift (batch 794 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert796 : PLift (batch 796 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert798 : PLift (batch 798 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert800 : PLift (batch 800 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert802 : PLift (batch 802 1 = true) := ⟨by decide +kernel⟩
theorem region792 : Range 792 803 := (join (join (of_batch 792 2 tcert792.down) (join (of_batch 794 2 tcert794.down) (of_batch 796 2 tcert796.down))) (join (of_batch 798 2 tcert798.down) (join (of_batch 800 2 tcert800.down) (of_batch 802 1 tcert802.down))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert803 : PLift (batch 803 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert805 : PLift (batch 805 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert807 : PLift (batch 807 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert809 : PLift (batch 809 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert811 : PLift (batch 811 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert813 : PLift (batch 813 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert815 : PLift (batch 815 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert817 : PLift (batch 817 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert819 : PLift (batch 819 2 = true) := ⟨by decide +kernel⟩
theorem region803 : Range 803 821 := (join (join (join (of_batch 803 2 tcert803.down) (of_batch 805 2 tcert805.down)) (join (of_batch 807 2 tcert807.down) (of_batch 809 2 tcert809.down))) (join (join (of_batch 811 2 tcert811.down) (of_batch 813 2 tcert813.down)) (join (of_batch 815 2 tcert815.down) (join (of_batch 817 2 tcert817.down) (of_batch 819 2 tcert819.down)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert821 : PLift (batch 821 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert823 : PLift (batch 823 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert825 : PLift (batch 825 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert827 : PLift (batch 827 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert829 : PLift (batch 829 2 = true) := ⟨by decide +kernel⟩
theorem region821 : Range 821 831 := (join (join (of_batch 821 2 tcert821.down) (of_batch 823 2 tcert823.down)) (join (of_batch 825 2 tcert825.down) (join (of_batch 827 2 tcert827.down) (of_batch 829 2 tcert829.down))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert831 : PLift (batch 831 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert833 : PLift (batch 833 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert835 : PLift (batch 835 2 = true) := ⟨by decide +kernel⟩
theorem region831 : Range 831 837 := (join (of_batch 831 2 tcert831.down) (join (of_batch 833 2 tcert833.down) (of_batch 835 2 tcert835.down)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert837 : PLift (batch 837 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert839 : PLift (batch 839 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert841 : PLift (batch 841 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert843 : PLift (batch 843 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert845 : PLift (batch 845 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert847 : PLift (batch 847 1 = true) := ⟨by decide +kernel⟩
theorem region837 : Range 837 848 := (join (join (of_batch 837 2 tcert837.down) (join (of_batch 839 2 tcert839.down) (of_batch 841 2 tcert841.down))) (join (of_batch 843 2 tcert843.down) (join (of_batch 845 2 tcert845.down) (of_batch 847 1 tcert847.down))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert848 : PLift (batch 848 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert850 : PLift (batch 850 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert852 : PLift (batch 852 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert854 : PLift (batch 854 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert856 : PLift (batch 856 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert858 : PLift (batch 858 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert860 : PLift (batch 860 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert862 : PLift (batch 862 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert864 : PLift (batch 864 2 = true) := ⟨by decide +kernel⟩
theorem region848 : Range 848 866 := (join (join (join (of_batch 848 2 tcert848.down) (of_batch 850 2 tcert850.down)) (join (of_batch 852 2 tcert852.down) (of_batch 854 2 tcert854.down))) (join (join (of_batch 856 2 tcert856.down) (of_batch 858 2 tcert858.down)) (join (of_batch 860 2 tcert860.down) (join (of_batch 862 2 tcert862.down) (of_batch 864 2 tcert864.down)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert866 : PLift (batch 866 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert868 : PLift (batch 868 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert870 : PLift (batch 870 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert872 : PLift (batch 872 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert874 : PLift (batch 874 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert876 : PLift (batch 876 1 = true) := ⟨by decide +kernel⟩
theorem region866 : Range 866 877 := (join (join (of_batch 866 2 tcert866.down) (join (of_batch 868 2 tcert868.down) (of_batch 870 2 tcert870.down))) (join (of_batch 872 2 tcert872.down) (join (of_batch 874 2 tcert874.down) (of_batch 876 1 tcert876.down))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert877 : PLift (batch 877 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert879 : PLift (batch 879 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert881 : PLift (batch 881 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert883 : PLift (batch 883 2 = true) := ⟨by decide +kernel⟩
theorem region877 : Range 877 885 := (join (join (of_batch 877 2 tcert877.down) (of_batch 879 2 tcert879.down)) (join (of_batch 881 2 tcert881.down) (of_batch 883 2 tcert883.down)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert885 : PLift (batch 885 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert887 : PLift (batch 887 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert889 : PLift (batch 889 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert891 : PLift (batch 891 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert893 : PLift (batch 893 2 = true) := ⟨by decide +kernel⟩
theorem region885 : Range 885 895 := (join (join (of_batch 885 2 tcert885.down) (of_batch 887 2 tcert887.down)) (join (of_batch 889 2 tcert889.down) (join (of_batch 891 2 tcert891.down) (of_batch 893 2 tcert893.down))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert895 : PLift (batch 895 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert897 : PLift (batch 897 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert899 : PLift (batch 899 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert901 : PLift (batch 901 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert903 : PLift (batch 903 2 = true) := ⟨by decide +kernel⟩
theorem region895 : Range 895 905 := (join (join (of_batch 895 2 tcert895.down) (of_batch 897 2 tcert897.down)) (join (of_batch 899 2 tcert899.down) (join (of_batch 901 2 tcert901.down) (of_batch 903 2 tcert903.down))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert905 : PLift (batch 905 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert907 : PLift (batch 907 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert909 : PLift (batch 909 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert911 : PLift (batch 911 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert913 : PLift (batch 913 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert915 : PLift (batch 915 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert917 : PLift (batch 917 2 = true) := ⟨by decide +kernel⟩
theorem region905 : Range 905 919 := (join (join (of_batch 905 2 tcert905.down) (join (of_batch 907 2 tcert907.down) (of_batch 909 2 tcert909.down))) (join (join (of_batch 911 2 tcert911.down) (of_batch 913 2 tcert913.down)) (join (of_batch 915 2 tcert915.down) (of_batch 917 2 tcert917.down))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert919 : PLift (batch 919 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert921 : PLift (batch 921 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert923 : PLift (batch 923 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert925 : PLift (batch 925 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert927 : PLift (batch 927 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert929 : PLift (batch 929 2 = true) := ⟨by decide +kernel⟩
theorem region919 : Range 919 931 := (join (join (of_batch 919 2 tcert919.down) (join (of_batch 921 2 tcert921.down) (of_batch 923 2 tcert923.down))) (join (of_batch 925 2 tcert925.down) (join (of_batch 927 2 tcert927.down) (of_batch 929 2 tcert929.down))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert931 : PLift (batch 931 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert933 : PLift (batch 933 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert935 : PLift (batch 935 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert937 : PLift (batch 937 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert939 : PLift (batch 939 1 = true) := ⟨by decide +kernel⟩
theorem region931 : Range 931 940 := (join (join (of_batch 931 2 tcert931.down) (of_batch 933 2 tcert933.down)) (join (of_batch 935 2 tcert935.down) (join (of_batch 937 2 tcert937.down) (of_batch 939 1 tcert939.down))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert940 : PLift (batch 940 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert942 : PLift (batch 942 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert944 : PLift (batch 944 2 = true) := ⟨by decide +kernel⟩
theorem region940 : Range 940 946 := (join (of_batch 940 2 tcert940.down) (join (of_batch 942 2 tcert942.down) (of_batch 944 2 tcert944.down)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert946 : PLift (batch 946 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert948 : PLift (batch 948 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert950 : PLift (batch 950 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert952 : PLift (batch 952 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert954 : PLift (batch 954 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert956 : PLift (batch 956 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert958 : PLift (batch 958 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert960 : PLift (batch 960 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert962 : PLift (batch 962 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert964 : PLift (batch 964 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert966 : PLift (batch 966 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert968 : PLift (batch 968 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert970 : PLift (batch 970 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert972 : PLift (batch 972 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert974 : PLift (batch 974 2 = true) := ⟨by decide +kernel⟩
theorem region946 : Range 946 976 := (join (join (join (of_batch 946 2 tcert946.down) (join (of_batch 948 2 tcert948.down) (of_batch 950 2 tcert950.down))) (join (join (of_batch 952 2 tcert952.down) (of_batch 954 2 tcert954.down)) (join (of_batch 956 2 tcert956.down) (of_batch 958 2 tcert958.down)))) (join (join (join (of_batch 960 2 tcert960.down) (of_batch 962 2 tcert962.down)) (join (of_batch 964 2 tcert964.down) (of_batch 966 2 tcert966.down))) (join (join (of_batch 968 2 tcert968.down) (of_batch 970 2 tcert970.down)) (join (of_batch 972 2 tcert972.down) (of_batch 974 2 tcert974.down)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert976 : PLift (batch 976 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert978 : PLift (batch 978 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert980 : PLift (batch 980 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert982 : PLift (batch 982 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert984 : PLift (batch 984 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert986 : PLift (batch 986 2 = true) := ⟨by decide +kernel⟩
theorem region976 : Range 976 988 := (join (join (of_batch 976 2 tcert976.down) (join (of_batch 978 2 tcert978.down) (of_batch 980 2 tcert980.down))) (join (of_batch 982 2 tcert982.down) (join (of_batch 984 2 tcert984.down) (of_batch 986 2 tcert986.down))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert988 : PLift (batch 988 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert990 : PLift (batch 990 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert992 : PLift (batch 992 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert994 : PLift (batch 994 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert996 : PLift (batch 996 2 = true) := ⟨by decide +kernel⟩
theorem region988 : Range 988 998 := (join (join (of_batch 988 2 tcert988.down) (of_batch 990 2 tcert990.down)) (join (of_batch 992 2 tcert992.down) (join (of_batch 994 2 tcert994.down) (of_batch 996 2 tcert996.down))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert998 : PLift (batch 998 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert1000 : PLift (batch 1000 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert1002 : PLift (batch 1002 2 = true) := ⟨by decide +kernel⟩
theorem region998 : Range 998 1004 := (join (of_batch 998 2 tcert998.down) (join (of_batch 1000 2 tcert1000.down) (of_batch 1002 2 tcert1002.down)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert1004 : PLift (batch 1004 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert1006 : PLift (batch 1006 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert1008 : PLift (batch 1008 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert1010 : PLift (batch 1010 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert1012 : PLift (batch 1012 1 = true) := ⟨by decide +kernel⟩
theorem region1004 : Range 1004 1013 := (join (join (of_batch 1004 2 tcert1004.down) (of_batch 1006 2 tcert1006.down)) (join (of_batch 1008 2 tcert1008.down) (join (of_batch 1010 2 tcert1010.down) (of_batch 1012 1 tcert1012.down))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert1013 : PLift (batch 1013 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert1015 : PLift (batch 1015 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert1017 : PLift (batch 1017 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert1019 : PLift (batch 1019 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert1021 : PLift (batch 1021 2 = true) := ⟨by decide +kernel⟩
theorem region1013 : Range 1013 1023 := (join (join (of_batch 1013 2 tcert1013.down) (of_batch 1015 2 tcert1015.down)) (join (of_batch 1017 2 tcert1017.down) (join (of_batch 1019 2 tcert1019.down) (of_batch 1021 2 tcert1021.down))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert1023 : PLift (batch 1023 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert1025 : PLift (batch 1025 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert1027 : PLift (batch 1027 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert1029 : PLift (batch 1029 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert1031 : PLift (batch 1031 2 = true) := ⟨by decide +kernel⟩
theorem region1023 : Range 1023 1033 := (join (join (of_batch 1023 2 tcert1023.down) (of_batch 1025 2 tcert1025.down)) (join (of_batch 1027 2 tcert1027.down) (join (of_batch 1029 2 tcert1029.down) (of_batch 1031 2 tcert1031.down))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert1033 : PLift (batch 1033 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert1035 : PLift (batch 1035 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert1037 : PLift (batch 1037 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert1039 : PLift (batch 1039 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert1041 : PLift (batch 1041 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert1043 : PLift (batch 1043 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert1045 : PLift (batch 1045 1 = true) := ⟨by decide +kernel⟩
theorem region1033 : Range 1033 1046 := (join (join (of_batch 1033 2 tcert1033.down) (join (of_batch 1035 2 tcert1035.down) (of_batch 1037 2 tcert1037.down))) (join (join (of_batch 1039 2 tcert1039.down) (of_batch 1041 2 tcert1041.down)) (join (of_batch 1043 2 tcert1043.down) (of_batch 1045 1 tcert1045.down))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert1046 : PLift (batch 1046 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert1048 : PLift (batch 1048 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert1050 : PLift (batch 1050 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert1052 : PLift (batch 1052 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert1054 : PLift (batch 1054 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert1056 : PLift (batch 1056 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert1058 : PLift (batch 1058 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert1060 : PLift (batch 1060 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert1062 : PLift (batch 1062 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert1064 : PLift (batch 1064 1 = true) := ⟨by decide +kernel⟩
theorem region1046 : Range 1046 1065 := (join (join (join (of_batch 1046 2 tcert1046.down) (of_batch 1048 2 tcert1048.down)) (join (of_batch 1050 2 tcert1050.down) (join (of_batch 1052 2 tcert1052.down) (of_batch 1054 2 tcert1054.down)))) (join (join (of_batch 1056 2 tcert1056.down) (of_batch 1058 2 tcert1058.down)) (join (of_batch 1060 2 tcert1060.down) (join (of_batch 1062 2 tcert1062.down) (of_batch 1064 1 tcert1064.down)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert1065 : PLift (batch 1065 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert1067 : PLift (batch 1067 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def tcert1069 : PLift (batch 1069 1 = true) := ⟨by decide +kernel⟩
theorem region1065 : Range 1065 1070 := (join (of_batch 1065 2 tcert1065.down) (join (of_batch 1067 2 tcert1067.down) (of_batch 1069 1 tcert1069.down)))
theorem all_accepted (i : Fin 1070) : accepted i.val := (join (join (join (join (join (join region0 region27) (join region33 (join region40 region53))) (join (join region67 region91) (join region139 (join region205 region216)))) (join (join (join region228 region241) (join region254 (join region268 region275))) (join (join region286 region298) (join region317 (join region325 region341))))) (join (join (join (join region363 region375) (join region393 (join region414 region420))) (join (join region431 region439) (join region447 (join region457 region467)))) (join (join (join region486 region495) (join region504 (join region515 region532))) (join (join region544 region560) (join region571 (join region578 region588)))))) (join (join (join (join (join region595 region602) (join region611 (join region625 region636))) (join (join region645 region657) (join region674 (join region692 region704)))) (join (join (join region714 region724) (join region736 (join region747 region756))) (join (join region771 region792) (join region803 (join region821 region831))))) (join (join (join (join region837 region848) (join region866 (join region877 region885))) (join (join region895 region905) (join region919 (join region931 region940)))) (join (join (join region946 region976) (join region988 (join region998 region1004))) (join (join region1013 region1023) (join region1033 (join region1046 region1065))))))) i.val (Nat.zero_le _) i.isLt
end FiniteModuli.Twin420

namespace FiniteModuli.Twin420
theorem triple_lift (i : Fin 1070) {A : Finset (ZMod 420)}
    (cube : CubeCRT.Cubes A) (P : Fin 9 → ZMod 420) (inj : Function.Injective P) (inside : ∀j,P j∈A)
    (b : ∀j,(P j).val%30=(Base420.tripleRow i.val >>> (5*j.val))%32)
    (non : ∀j l,j≠l→¬IsUnit (P j-P l)) : False :=
  lift_of_accepted i.val (all_accepted i) cube P inj inside b non
end FiniteModuli.Twin420
end

section
open Finset
theorem OMA.solution : OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H3_R1.H2 := by
  intro A size zero gen non triple
  classical
  by_contra collision
  have cube : FiniteModuli.CubeCRT.Cubes A := by
    intro z hz S hs T ht same
    by_contra diff
    exact collision ⟨z,hz,S,hs,T,ht,diff,same⟩
  obtain ⟨i,B,P,ok,inj,inside,coordinate,nonunit⟩ :=
    FiniteModuli.Base420.Triple.triple_profile size zero gen non cube triple
  exact FiniteModuli.Twin420.triple_lift i ok P inj inside coordinate nonunit
end
