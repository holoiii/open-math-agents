import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H3_R1_H4_R1
import Mathlib

/-!
# Nonantipodal isolated repetitions modulo 420

Normalize the two parity cases separately. In a singleton class, anchor at its unique member and enumerate the magnitudes of the eight odd nonunits. With two or more members in each class, an affine normalization modulo 30 and an exhaustive field and parity calculation produce an anchored collision.
-/
open Finset
namespace FiniteModuli.IsolatedDirect420

/-- A singleton parity class forces an anchored collision among nine nonunit points. -/
def H1 : Prop :=
  ∀ A : Finset (ZMod 420), A.card = 9 →
    (∀ a ∈ A, ∀ b ∈ A, ¬ IsUnit (b - a)) →
    (∃ a ∈ A, ∀ b ∈ A, b ≠ a → (b - a).val % 2 = 1) →
    ∃ a ∈ A, ∃ S ∈ (A.erase a).powerset, ∃ T ∈ (A.erase a).powerset,
      S ≠ T ∧ (∑ x ∈ S, (x - a)) = ∑ x ∈ T, (x - a)

/-- The isolated, nonantipodal configurations with no singleton parity class have a collision. -/
def H2 : Prop :=
  ∀ A : Finset (ZMod 420), A.card = 9 → (0 : ZMod 420) ∈ A →
    AddSubgroup.closure (A : Set (ZMod 420)) = ⊤ →
    (∀ a ∈ A, ∀ b ∈ A, ¬ IsUnit (b - a)) →
    (¬ (∃ r : ℕ, 3 ≤ (A.filter (fun x => x.val % 30 = r)).card)) → (∃ r : ℕ, 2 ≤ (A.filter (fun x => x.val % 30 = r)).card) → ¬ (∃ r : ℕ, 2 ≤ (A.filter (fun x => x.val % 30 = r)).card ∧ ∃ x ∈ A, (Nat.dist (x.val % 30) r).Coprime 30) →
    (¬ ∃ a ∈ A, a + 210 ∈ A) →
    (∀ a ∈ A, ∃ b ∈ A, b ≠ a ∧ (b - a).val % 2 = 0) →
    ∃ a ∈ A, ∃ S ∈ (A.erase a).powerset, ∃ T ∈ (A.erase a).powerset,
      S ≠ T ∧ (∑ x ∈ S, (x - a)) = ∑ x ∈ T, (x - a)

end FiniteModuli.IsolatedDirect420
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
namespace FiniteModuli.IsolatedField420.RankedRows.ActualData420
private def q0 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x607f2d3d56a62364577d243b051c54bb5f832c41790867a0819951301dee1ee003fb8821848b03fa8a3c01e501e46c8a6b0767d453e51c7d87ac8122,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def q1 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x610072018d,0,0,0,0,0,0,0,0,0,0x556a222893ce581c93cd5f86581b0b380e1409af70675c42238470665c412383017801be5cdd584b299b250997f473d926f697f373d826f5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def q2 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def q3 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x85d085cf6da020bd6d9f20bc57b6247471716bbf57b524737d2374985a8b27496c0c51ff1ebd6d3420516d3362cb205004b279d46b580dcb054023c34dbc23c270da6b28571523d35fde2c9c5fdd54792c9b21376d86708b4d5123a8708a4d5023a70b9a97cd8bfd645560f55b434d063113280119c40bd84d052db219c36feb088e9359701f233c006e9358701e233b006d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x9938993773d9738826a5738726a4985f4f878d4a664d997499c38cf77fec97be97bd7fd14f8b727a4d51259772792596007365df4d3a19f8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def q4 : Array Nat := #[0,0,0,0x7cdd772b68ee2cd58acd79b74f002cd40fc8526a4df32bc78e3689bf7d2078a952694df22bc60586018b62765cc44e872f3429821b4501108fef88b17ed9779b54222ab8010f,0,0,0,0,0,0,0,0,0,0,0x990299015352201059d1268f54f621b473f69088215e6e7e63352ff3018b4f171bd5760a731f86bc987b731c263923c320d8987a843a731b263823c25e262ae473a85869252789a86c8c562f22ed92156f7d229a92146f7c2299,0,0,0,0,0,0x18a0415,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x9938993798878dc5662f32ed738826a5738751b526a404d297794e0a1ac800738c4b7e9e72626464312297be727a259797bd72792596,0,0,0,0,0,0x1c10481,0,0,0,0x68cc4f851c434ef51bb3886b04d304d282f382f24e511b0f53934f3753924f3621312b2c4e021ac04e521b10819c4e981b5684571d9d04321ab103c5536550a71dc803c4234c0177098303a2698c670d530c504e1f67036b01cd670c530b504d1f66036a01cc,0,0,0,0,0,0,0,0,0x6ecb7fe090f50efa6d097e1e8ce17bcb511404318ce07bca5113043000638f338c1b7b05504e2ab9036b8c1a7b04504d036a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def q5 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x2a050cc2,0x10ce315e,0x2a040c7e,0x106e0c87,0xda3315e,0x10cd315e,0,0,0,0x59492607905c5ff3905b5ff274017b71566c2e8e7b70566b2e8d7bab0b68,0,0x905c70315ff3234e905b70305ff2234d57734dda24311a98566c1e6209890404566b1e6109880403089d08ac0b680b8b2add2adc,0,0,0,0,0,0,0,0,0,0x74377c1759492607905c5ff3905b5ff27b71566c2e8e7b70566b2e8d0b68,0,0,0,0,0,0,0x800d0d6c96d47a5a2d7796d37a598de3512198f098ef98c003ef731326307312262f77190b688a1176228a107621,0x800d96d47a5a73132d77263096d37a597312262f98c08de3512198f08a11762298ef8a10762103ef0d6c77190b68]
private def q6 : Array Nat := #[0,0,0,0,0,0,0,0x59492607905c5ff3905b5ff274377b71566c2e8e7b70566b2e8d7c170b68,0,0,0,0,0,0,0,0,0x595b261990806017907f6016745b7b83567e2ea07b82567d2e9f7c290b68,0,0,0x96b07a365dbc10d996af7a355dbb2d5210d88d426db9010377071dcd8a090b6889ff7610622189fe760f6220,0x998199278b4c636e8b4b636d65d0328e98878fac867f7dfa089b9756835558a725655b7628340b68974078e95c6f2c06956278e85c6e2c05,0x884d93ce93cd84b70d6e03dc71044dda1a98548f1e620ef3548e1e610ef20f870b68706750ba238403d7706650b9238303d6,0x7c177437663e663d1062821f821e6782599f1a9f0cbc6781599e1a9e0cbb,0x771996d47a5a5de010fd96d37a595ddf2d7610fc6db88d411ddf01150b688a2d8a11762262338a1076216232,0x6db8771996d47a5a5de010fd96d37a595ddf2d7610fc8d418a11762262338a10762162321ddf8a2d01150b68,0x9993988799278b7063928b6f639165cf328d78fb5c812c18957478fa5c802c178fac7e0c08ad977a867f835558b925775b7628340b689740,0x76d37b9b0b688f3c7ae15ed355dc2dfe08f98f3b7ae05ed255db2dfd08f8,0x1062663e663d74377c17821f821e6782599f1a9f0cbc6781599e1a9e0cbb,0x93e093df884c0d6d71160f87708b23a8708a23a74dda1a9854b350cc1e6203e954b250cb1e6103e884b603ee0b680f170f16,0x10616650664f745b59c30ce059c20cdf7c29824367941ab1824267931ab0,0,0,0,0,0x905c5ff3905b5ff257a94dda24671a98566c1e620989566b1e61098808af08e20b680bc170672b132384047070662b122383046f,0,0,0,0,0x92158c126f9822b592148c116f9722b40b877ba372088bf76f7d8bf66f7c,0x7ba392158c126f9822b592148c116f9722b40b8772088bf76f7d8bf66f7c,0,0,0,0,0,0x57a94dda24671a98905c5ff3905b5ff20bc1566c1e620989566b1e61098808af08e20b6870672b132384047070662b122383046f,0,0,0,0,0,0x9080708b601723a8907f708a601623a757a94dda24671a980bd3567e1e62099b0470567d1e61099a046f08ae08e20b682b252b24,0,0,0,0,0,0,0xd5b7a6c5df27a6b5df18a1a623c8a196580623b73a48f605ef78f5f5ef60b68920c6fa1536f502a22be0347920b6fa0536e502922bd0346,0,0x29eb7a6c5df22d89110f7a6b5df12d88110e73a48a1a623c93468f3c5ed38f3b5ed20b6876987ae155dc2dfe08f97ae055db2dfd08f8,0x65d265d1740198f098ef7bab731326307312262f089c59690c8659680c85,0,0,0,0x96cb77932ab096ca77922aaf61f02eae957e76462963957d7f217c6c76455767323e2f8929620a8465aa32685cdc299a7b340b68202d6d0f202c,0,0,0,0,0,0,0,0,0x65aa32685a5827168e5b800333208e5a800279c0331f2cdd5a5627148d0e7eb631d395e98d0d7eb531d22a435cdd299b7e397b3c0b681fc11fc0,0,0x57c22fe40adf2fe30ade0d5c595c79576b1a62fa562a20f993c978bb5c41258d22440b688927788661495c0c2ba30f298926788561485c0b,0x103e90807f7c6017907f7f7b60160ba97b8375e3567e2ea0099b7b8275e2567d2e9f099a0b757e690b6819ac19ab,0]
private def q7 : Array Nat := #[0x997f666159cb0ce826611e036b2c78bb733f5c412bd8265c0f5e089d0b68899c781161be5b972b2e0eb4899b81f1781061bd5b962b2d0eb3,0,0,0,0,0,0,0x9648625d5ab32f1b27710f5a24da24d978865c0c2ba30f29052d8f5f78855ef65c0b2ba20f28052c0d5a862503030b688927614989266148,0,0,0,0,0x90926029909160282f890a840d5a8f607b8c5ef756872ea909a48f5f7b8b5ef656862ea809a3644a4fa78b0c632e0b6879785cfe2c95101b,0,0,0x7b9b710678865c0c2ba30f2978855c0b2ba20f2801030bc30b688927614989266148,0x7437663e663d7c1799269925737f269c737e269b089b599f0cbc599e0cbb,0x93ce737f269c93cd737e269b057952001ebe99267067238499257066238301034dda1a981e621b9b1e611b9a0bc30b6802e402e3,0x7437737f663e269c737e663d269b7c179926599f0cbc9925599e0cbb089b,0,0,0,0x9648103c8f7f0f5a0e127c6c57672f890e110a84899c61be1bf5899b61bd1bf48625832803030b6878115b972b2e0eb478105b962b2d0eb3,0,0,0,0,0x90926029909160282f890a8474158f607b8c5ef756872ea909a48f5f7b8b5ef656862ea809a37e6b79f75d7d79f65d7c2d1310990b68,0,0,0,0,0,0,0,0x5a56271479c02cdd8b0d632f2c96101c5cfe2c95101b010573a4920c920b8fb5835e0b68979a724d6fa1256a22be9799724c6fa0256922bd,0,0x4110d5c03dd4dda1a9890806017907f60167b83567e2ea01e621b9b0f5f099b7b82567d2e9f1e611b9a0f5e099a0b6802e402e3,0x103e7e6990807f7c6017907f7f7b60160ba97b8375e3567e2ea0099b7b8275e2567d2e9f099a0b750b6819ac19ab,0,0,0x8ad662f879f75d7d2d14109a8a8e79f65d7c2d131099647c647b2bd80f5e089d0b6870cb979a724d58d9256a0bf69799724c58d825690bf5,0,0,0,0xdbb0ce1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd59714d8f187ea45eaf8f177ea35eae7acf55ca2dec08e77ace55c92deb24be08e61c9e0c6b04700c6a046f0426057a0b68,0,0]
private def q8 : Array Nat := #[0,0,0,0,0,0,0,0,0x59e8f3c7ec85ed38f3b7ec75ed27ae155dc2dfe08f97ae055db2dfd24d008f81c9d714d0d6b0c8f04700c8e046f04250b68,0x8f3c5ed38f3b5ed2714d059e0d6b24d004257ec80c8f04707ec70c8e046f1c9d0b687ae155dc2dfe08f97ae055db2dfd08f8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x745d1de1887f93080cfb93070cfa1b07847d716354b350cc091403e9716254b250cb2e18247f091303e8098604240da10b68,0x745d887f930893071de1098604240da1847d54b30cfb091454b22e180cfa09131b070b68716350cc03e9716250cb247f03e8,0,0,0,0,0,0,0,0,0,0,0,0,0x65d78a6a628c7a1c77438a598a58644b8f4e7aea79dc5ee555e52e0709028f4d7ae979db5ee455e42e060901014d8f0f7ad88f0e7ad70b68,0,0,0,0,0,0,0,0x8e5c9858931a7f2b324893197f2a324797da97be96cb97bd96ca014c802192a78de67646727a716c29638de576457279716b29627eba0b68,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def q9 : Array Nat := #[0x986a98f68cba7a25774c663632f498bf97ad014b96bc9791697a55f79790697955f67b0274425c6a29280b6889f67607621889f576066217,0,0,0,0xd1d60872d45798c1a4f73d073cf6db90daa01025ea976635a822386761a714960336502292b2a765d157e445c180b6870165945,0x6be12215639327475a520d6f98968cf125f81dd0905c7a1b5ff32d3823b110be5ff2592501140b688a6b7b71628d566c2e8e64e7566b0988,0x7a6c5df22d89110f7a6b5df12d88110e96b565fb32b971ce24eb20c259fc26ba7ec08a1a623c8a19623b86926481313f2e0c0114790f0b68,0xf5102fa0b68,0x77097bd190806017907f60160b687b83567e2ea0099b7b82567d2e9f099a,0x8b8263a48b8163a3718990808a087904622a60175c8a907f8a077903622960165c8973790b687b83567e2ea0099b7b82567d2e9f099a,0x5a9b0db85a9a0db75371202f601726ed601626ec4d0419c2014a6578567e1a7b099b03626577567d1a7a099a036109860b680caa0ca9,0x6017601626ed26ec5371202f65785a9b1a7b0db8036265775a9a1a7a0db7036109864d0419c2014a0b68567e0caa099b567d0ca9099a,0x1f52293328d0740f014a909270e5602993a090917c906028578b2fad0aa81cdc980e8f715f080b687b8c56872ea909a47b8b56862ea809a3,0x770890ec608390eb60827bb956b42ed609d17bb856b32ed509d07bd00b68,0x10ce228a90ec608326ed90eb608226ec24be4d3a19f87bb9766a56b42ed609d17bb8766956b32ed509d0789d09850b730b68,0x90ec608390eb6082771a7bf40b687bb956b42ed609d17bb856b32ed509d0,0x3320c93099f,0x10cd90ec608390eb608224d026ed26ec78af768e768d09854d3a19f80b85229c0b687bb956b42ed609d17bb856b32ed509d0,0x3140049a1bd790928a356257602990917c906028578b2fad0aa8044a8f725f098f715f080da20b687b8c56872ea909a47b8b56862ea809a3,0,0x93358c907016233393348c8f701523320bbe7b7e71f68c87700d8c86700c,0,0,0,0,0,0,0,0x7ba293598cb4703a235793588cb3703923560bbd72088c99701f8c98701e,0x7ba293598cb4703a235793588cb3703923560bbd72088c99701f8c98701e,0,0,0,0,0,0x979a979924c0724d256a724c2c0e25690c6365545a891b380da6094165535a881b370da509404d0719c508e50bce0b682bb52bb4,0,0,0,0,0,0,0,0,0,0,0,0,0x93c58d2070a623c393c48d1f70a523c27c0e0bbc723e8ccf70558cce7054,0x7c0e93c58d2070a623c393c48d1f70a523c20bbc723e8ccf70558cce7054,0,0,0,0,0,0,0x7cf579555cdb79545cda8b318af27aea63145ee555e52e0709028af17ae963135ee455e42e0609015ea794048f0f94038f0e5ea508e50b68,0,0,0,0,0,0x8f21658a8f2065895eb797be93a17b3b563697bd7b3a5635856078365eb9727a5aa425970dc172795aa325960dc008e495058ede87bb0b68,0,0,0,0,0,0,0,0,0,0,0,0xc932455908070436017236009b6907f704260162cdd235f09b5567e1049099b567d2cc21048099a236a089c03ff0b6819ac19ab,0,0,0,0,0]
private def q10 : Array Nat := #[0,0,0,0x963e50c964d08717907030d450e01d9e8cc779ca5d502ce7106d79c95d4f2ce6106c28e26c4e89c961eb89c861ea1c8b0b6863c08e76,0,0x993f741398f098ef0d5c7f7d731326307312262f03dd9917964489c979ca75da2ce7964389c879c975d9595b0b68,0,0xd8b0d8a8cae23508ae063028adf630126fe952d78b35c392bd00f5678b25c382bcf0f55089d741308ac0b68225b0896225a0895,0,0,0,0,0,0,0,0,0,0,0x77070d5a9386770393857702043570af551f23cc70ae551e23cb03f08692835f0b6851022d9b041f51012d9a041e,0,0,0x7b9b7106010378865c0c2ba30f2978855c0b2ba20f280bc30b688927614989266148,0xcff90ec70af608323cc0a2290eb70ae60822d4923cb0a2123d656b4107f09d156b32cf8107e09d0043524c1089b0b6819ac19ab,0x608360827707770365f6770265f50cff8dc58a0959e70d0459e60d0301030bc30b6856b409d102e456b309d002e3,0x24c190ec608390eb60822d4923d6107f2cf8107e0cff043570af23cc0a2270ae23cb0a21089b0b6856b419ac09d156b319ab09d0,0,0,0,0,0,0,0x23ca65f6107f65f526fe107e2379103c0bcd82af59e70d0482ae59e60d030b880b6867ca2d9b1ae7047067c92d9a2c0e1ae6046f,0,0,0,0,0,0,0,0,0,0x734490fe609590fd6094625c5d822f1a2a408745920c920b2ede09d90105948f727e0b68979a724d6fa1256a22be9799724c6fa0256922bd,0,0x993f0d5c98f098ef7413595b99177f7d731326307312262f03dd964489c979ca75da2ce7964389c879c975d90b68,0x2eb0c71098f,0xf51731326307312262f103e243a8ae063025c390f560aa98adf63015c382fad24520f550aa84d3c19fa0b75232c0b6819ac19ab,0,0,0xd8b0d8a741323508ae063028adf630126fe8cae952d78b35c392bd00f5678b25c382bcf0f55089d08ac0b68225b0896225a0895,0,0,0,0,0,0x96aa99307fe97cb67a3673e271a25dbc2d5310d97a3573e171a15dbb2d5210d895c1984697eb89ff622197ea89fe622001170b6892939292,0,0,0x747f0d6e99837fe996b07a362d5396af7a3599639926992503dc89ff7610737f269c89fe760f737e269b59910b68,0x24708b4c636e0b158b4b636d301924be0b14232c1062737f5c6f269c0f8c737e5c6e269b0f8b4d3b19f90b740f870b6819ac19ab,0,0x747f23868b4c636e0df78b4b636d26fe0df68ce4956378e95c6f2c060f8c78e85c6e2c050f8b08af08e20b682291089622900895,0,0,0,0,0,0,0,0,0,0,0,0xd597a365dbc2d5310d90d047a355dbb2d5224be10d80d0304261c2b04701c2a046f1c9e09850b6889ff62212d9b107f89fe62202d9a107e,0,0,0,0,0xf500f1c,0,0x82ea277171820d592f51818b7b3a56358f0e5ea5978d5e932df408ef8c567a6c5df22d89110f7a6b5df12d88110e0b688a1a623c8a19623b]
private def q11 : Array Nat := #[0,0,0x7bd071057a365dbc2d5310d97a355dbb2d5210d8010289ff622189fe62200c650b68,0x7a365dbc2d5310d97a355dbb2d5210d87bd0710501020c650b6889ff622189fe6220,0xf3f02e80b68,0x8b4c636e24bf0b158b4b636d24be0b142cf8098523d60a220a21089a0b6878e95c6f2c0619ac0f8c78e85c6e2c0519ab0f8b,0,0,0,0,0,0,0x103b8d298b4c636e8d288b4b636d7bd0724d256a724c25690bbe09850b6877035c6f2d9b0f8c77025c6e2d9a0f8b,0,0,0,0,0,0x2585258401ce95f377932c962ab095f277922c952aaf0bbe0306103b0b68957e771e2d9b2a3b0fa70599957d771d2d9a2a3a0fa60598,0,0,0,0,0x1f5071750d5c261a28ce91227bd460b956cf51fe2ef109ec91217bd360b856ce2ef009eb7b9e569990645ffb2eba09b503dd7ab86d6e0b680bf6,0,0,0x57732431236a65c065bf98de597b10490c9898dd597a2cc210480c9772ef260c040472ee260b0403089d78ae09840b68225b0896225a0895,0,0,0,0,0,0,0,0x7437989798de93868af27703631498dd93858af17702631397a895bd72ef260c72ee260b01170b6870af23cc70ae23cb,0,0,0x7a6c5df22d89110f909a7a6b60315df12d88110e82596dda7cc757c27cc657c10d6e81427b248a1a623c8a19623b2f260a2197d48c0d0b68,0x8b8263a48b8163a36bf47cc757c27cc657c12fe30dff0ade106288a475725a8a79045c8a2c210fa779035c892c200fa6918988da84750b68,0,0,0x5205db75429878565aa965898de65f698dd65f5627e92e52f3a0fe772ef260c72ee260b257a08af8ec30b6859e722910d04089659e60d03,0,0xdb910fe,0,0,0,0,0,0,0x97808af0baa,0x9780b9908ad,0x93b1318828f4713764623120886a6ef6221388696ef522127cae746b521b04568abc8abb85636a0772005131042970f7877f7e0a70f6312724137a94002789d2845f6ab5612e1dd2922f845e78d66ab42bf31dd1,0xe6a0baa005d,0x5dc055625dbf5561938d8a570a328af28af157d457d30af08ebe8ebd7b28794261b45fce51a32e452c5f04c0089d5ba05b9f53890ebc,0x5dec8003332080025a4732696330548f548e2f491b48621b4df62ed925521ab47c2e7c2d2f4a0e7b757166c8534c50ba03d750b903d6,0x96d002c02fb,0x2fb0954005d,0x979a7e26314397997e25314271ff8bf7724d256a8bf6724c25697a930027,0x57d315d2b75,0x57d2b75315d,0xe5f017f315d,0x5a530d705a520d6f6b5164e864e7315d6f1d806f66aa19c7806e66a919c6,0x65805aad0dca5aac0dc90d4d65545a890da665535a880da573ba6bc831821a2131811a2080db66e019fd002680da66df19fc0025,0xa4c101e,0x103d315d0062,0x5a782736824c6e3767a664c467a564c3107d2246804b66ce5876804a5875,0x1c450bee315d,0x315d2af704ff,0x1bc7315d0b94,0x2734315d0027,0x1f42090c315d,0xab11f93315d,0xe2c315d1a83,0x315d24f4035a,0x20e00925315d,0x1add315d0bad,0x2c8c315d03bb,0x3274315d002a,0x65b8824c687e5984687d65b65983315e0c727d8e812367a65876812267a55875]
private def q12 : Array Nat := #[0x2d6401bf315d,0x80034fb580024fb490898074620b4d7a2ec91a388fd58c99315e8fd48c9880507beb8f607e384e4d8f5f7e374e4c8c008bff,0x1bc7315d0b94,0x315d089d0480,0x2128315d096d,0x57d2b75315d,0x101e0a4c,0xb2f315d2011,0xb2f315d2011,0x107d01b008ce,0x1bc70b94315d,0x315d2128096d,0x315d1add0bad,0x51c22e1315d,0x315d04e62275,0x1add315d0bad,0x2c44315d0373,0x315d2c440373,0xe2c315d1a83,0x315d0a090efb,0xa09315d0efb,0xefb0a09315d,0xa09315d0efb,0x101e0a4b,0x1bc7315d0b94,0x27350dc6,0x28c10c8b,0x29870d09,0x1efa315d0954,0x1b49315d0c19,0xab11f93315d,0xd24291b,0xa00035b315d,0x1add315d0bad,0x9c70e65315d,0x1012315d090d,0x29870d09,0x2c440373315d,0x1b49315d0c19,0x29870d09,0x1b490c19315d,0xab1315d1f93,0xd092987,0x491315d08ae,0x4ff315d2af7,0x8d00f340b94,0x315d30e801d5,0x1b49315d0c19,0x24ac03a2315d,0x4e62275315d,0x315d1b490c19,0x1add03250f35,0x1b49315d0c19,0x11042f39,0x4ff315d2af7,0xde4315d1a3b,0x315d30e801d5,0x2c8c03bb315d,0x11042f39,0x315d1b490c19,0x57d315d2b75,0x57d315d2b75,0x1c4527a00bad,0x9c71c4522e1,0x315d1b490c19,0x315d01d530e8,0x2c8c315d03bb,0x1c450bee315d,0x27c41bc70c19,0xde4315d1a3b,0x20e0315d0925,0x27c4315d006f,0xab1315d1f93,0x52e315d2305,0x315d1b6d0c3d,0x4ff315d2af7,0x9af315d0e7d,0xb2f2011315d,0x23050a331bc7,0x52e315d2305]
private def q13 : Array Nat := #[0x315d1a3b0de4,0x315d2c440373,0x4ff315d2af7,0x1b6d315d0c3d,0x1b6d315d0c3d,0x1b6d315d0c3d,0x1b6d315d0c3d,0x24ac03a2315d,0xde4315d1a3b,0x32bd0fae,0x4ff315d2af7,0x57d315d2b75,0x57d315d2b75,0x53409790d3f,0x1c45315d0bee,0x315d0bee1c45,0x96d2cef1bc7,0x2cef0c902011,0xcf602fd09c3,0x20110c902cef,0x2cef1efa0bad,0x2cef30e804ff,0x96d1bc72cef,0x2cef32740373,0x10122cef1f93,0x50b01510efb,0x807180dc729f103e73d5804d03648082258f1a2a8cc4225021781d9a842650d21d9097948bdf835c033700288c0a71eb67680bd20bd1,0x80db7e2666e080da7e2566df50c01d7e539820567a936f1d0b948bf78bf6,0x979a7e26314397997e25314271ff8bf7724d256a8bf6724c25697a930027,0xe640b94,0x2e2a0c72005e,0x8e380e1382c9987c62cb658e324c5a824ef127401baf759a28b755e0229e9326680067ff2e2a89a809834d651a235c1e307d0f3b5c1d307c0f3a,0x89d090d005e,0x3f00e9a,0x56b31e42af7,0x272d65c998de82a698dd82a50d272b96103c683f1b5c683e4d981b5b0c958cd455f3512272ef4d3f260c72ee260b89137b6d0b94005c005b,0x30e80c950027,0x1a830c950bad,0x57d1f931c33,0x30e80cfc1bc7,0x96d03fc0cfc,0x9c70c19057d,0xe640b94,0x6762808158ac4d518080673958ab4d501a56598b6ce58c1231280bae8c11,0x24ac0cfc0e65,0x106030e8002c,0x10600c191a3b,0x10620b941a3b,0x30e80c19089d,0x242527c403bb,0x950094ff73077538285575372854005f69bb090d972572052522972472042521,0x2d1c0cfc1f93,0xcfc00ff0c19,0x7f710c1b8c63809c7dba8c62809b7db977aa8ba6806666b38ba5806566b2,0xb4c27a01f93,0xb4c03fc0c19,0xbee005d0bad,0x4ff27c422e1,0x7f6f0c1b8bb880c07d8d675e8bb77d8c675d0bee8b948093674c8b938092674b,0x89b0bee30e8,0xd5a0bee090d,0xb94006f0c19,0x89b006f1a3b,0xd5a006f2e2a,0xc3d0d5a0956,0x20111c3304ff,0x201104321bc7,0xa3320113274,0x1e509750e80,0x45600ff0373,0xefb0349,0xbee0eac,0xc3f8bee80e47df98bed80e37df877ac7d610b948b94809c670d8b93809b670c,0xc3d0c96089d,0x60b22d7073d968e15af526f61bfe73d868e026f51bfd62a787b06dc797f497f382218204820366ef65996374325730324da3040a2b79,0x57d03a200ff,0x1a3b0c960400,0x90ec90eb4f134f127bb92ed67bb82ed5761d4dfc4dfb2e2a66a501190118,0x25f008af0412,0x2cef21550efb]
private def q14 : Array Nat := #[0x2cef0efb2155,0x2cef21280b94,0xc8b28c1,0x2cef1efa0bad,0xab12cef090d,0x2e2a2cef0415,0x218b10a22af7,0x218b0ab130e8,0x218b24ac0bad,0x218b0d422275,0x218b24ac0bad,0x218b0ab130e8,0x218b1a3b0415,0x1bc7218b03bb,0x2425218b0c19,0xd430bf30309,0x2a0404322b75,0xbee005d0bad,0xab10bee0432,0xb2f0c190415,0x318a1b490c3d,0x22e120110bad,0x2a7004152305,0x2a700b2f1f93,0xae003300111,0xb1d0c3d0415,0x1bc732aa0c3d,0x318a1c330bee,0x109b0498,0x3a210750a98,0x96d03fd1075,0x30e8107509af,0x10752ecc1a3b,0x10752ecc1a3b,0x107509af30e8,0xe130fa8,0x92405150d5c,0xd5d1075005f,0x1f930bca2b75,0xcc02a71,0xc9d0fc6,0x2a710cc0,0x10f501000bee,0xa1410f6,0xd5d0bee0186,0x2a710cc0,0xdcb0d5d006f,0x2a8310fb,0x20110e65005e,0x2011043309af,0xace2ecc2011,0x45701000373,0x2ecc0c3d09e5,0x2f380c3d09af,0x21b80ead0100,0xa091a3b0100,0xd3b05b2,0xdc525f1,0xd5d01860bee,0x10f90ffd,0x1f930bca2b75,0xab11c332b75,0x318a1c330bee,0xda71add0bee,0x31e41add0c19,0xe0a04871a3c,0x51c04ff006f,0x31e401012e2a,0xd5d01d50c3d,0xf3d2c8c0c3d,0x10120c3d0101,0x51c0db92af7,0x24e220110d5d,0xb1d23051add,0x230521280d5d,0x31e40d5d1a3b,0xb2f0d5d0373,0x2986052e2af7,0xe9b2af70c3d,0x31c01add0c3d]
private def q15 : Array Nat := #[0xd5d0c3d01d5,0x2d1c0d5d0ead,0xd5d31e41a3b,0x31e42e2a0101,0xa332af71b6d,0x9c72b751b49,0x1f300d5d2b75,0x318a056b2b75,0xd5d25f01b6d,0x24e20f3d0bee,0x4650fc3,0x24e20d5d2011,0xf3d0d812af7,0xd810e7d0101,0xe672af8,0x24e220110d5d,0xd5d0c3d01d5,0x31c109cb040a,0x56b09c70c3d,0xcfc01110c3d,0xd8131c01a3b,0x925056b0d81,0xd8109e52e2a,0x56b31e42af7,0x25f01b490d81,0xbee01470d81,0xd810bee0147,0x1f3001471f93,0xde204d00a5a,0x1f422af70ded,0xded0e7d0175,0x218b24490c3d,0x218b24490c3d,0xef90dbe01e3,0x218b10a22af7,0x24b525f00415,0x1b4904152011,0x68bf8b708b6f2d0a78fb2c188a7c78fa2c17668a014891736f2c91726f2b,0x32aa04a52af7,0x24f40ded1f93,0x4e60da72b75,0x51c291a2b75,0xded25f01add,0x51c09c70bee,0xded2ecc097a,0x51c1add2011,0x2cef0c902011,0xb3404b40c16,0x97808af0baa,0,0,0,0,0,0,0,0xe6a0baa005d,0,0,0,0,0,0,0,0,0,0,0,0,0xb9a0e68005d,0,0,0,0x9909758c58a625647e0397888f1897878f170b88007995017acf72b0536f502a2dec2af87ace72af536e50292deb,0,0,0,0,0x8f3c8f3b096d7b0872bc58b8257685eb7ae169682dfe85ea7ae069672dfd,0]
private def q16 : Array Nat := #[0x24244e1e23311adc08af0e8d08e108b3979a724d63bf5852256a225b202d0b6f03629799724c63be5851308e2dbe2569225a0b6e0361,0,0,0,0,0,0x911487fa95a66d5f4e2623398f9b1d3291bb08ae587b1fa230ec72b24fc0005e97ac727163e35864258e0b81727063e25c0b5863258d0b80,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x7b0872bc85eb696863e358641c850b8185ea696763e258632af71c840b80,0x6155561e2e1322dc5ee62ba40bee6f98647c58d90bf6647b58d80bf5002c619b58bf0eac09546f3e63e358640b81894a63e258632b7e0b80,0x9030925,0,0,0,0,0,0,0x97808af0baa,0x65e232a05c3c28fa63887446909290914e351af35ca55531975a5ca455302b7525de7b8c6d34510b2ea904287b8b6d33510a2ea80427,0,0,0xb2808e50c15,0xe000dff65f665f559e70d0459e60d034e371af570197bcb7bca0b74032f01510a2385eb69682b131c8585ea69672b121c84,0xb280c1508e5,0xb2902fd0c16,0xe000dff65f665f559e70d0459e60d034e371af50a2370197bcb7bca0b74032f015185eb69682b131c8585ea69672b121c84,0xb4c08e40c27,0,0,0,0,0x99289938993797f976647ef6738873870c1508af0151979a724d63bf5852256a0b6f9799724c63be585125690b6e,0,0,0,0,0,0,0,0,0,0x711b2438711a24379278927773f70b2f629459dc2f52269a7afc6b457afb6b446f6e80db66e019fd0e63057580da66df19fc0e620574,0x53260387cae0b4b544c303670ab32dc76c56c8a5be06f986f975ebf6a3d668c60f3039c014a4fc01c7e6f7d86cb6f7c,0,0,0,0,0,0,0,0,0x9938993799287ef67388738708af97f90c1576640151979a724d63bf5852256a0b6f9799724c63be585125690b6e,0,0,0,0x24250bc5,0,0,0,0,0,0x99287f1a995c995b739a739908ae981d0c277676016397ac727163e35864258e0b8197ab727063e25863258d0b80,0,0,0,0,0]
private def q17 : Array Nat := #[0,0,0,0,0,0xabc0bcf08ac,0,0,0,0x9ae0e9f08ac,0,0,0x30507d32304f664e330c5a5c7f4e5a5b326b6b455ed305756b445ed252572af7057480db66e055dc19fd08f980da66df55db19fc08f8,0x87f9050c7f6a32877f6932868c998c9884127019006208b309ae85eb75e369681c8500fe85ea75e269671c8400fd,0xea00ba900ff,0x304f778429e45ca50b5d5ca4583f0fc10b5c55375d27271e5a9e8fc363895f638fc25ed36fa05ed2089c5b9a0100920c55dc08f955db08f8,0,0,0x7151246e7150246d742d92e492e30ab105991e6105986f8053b0206e08b380ff66f25b7c53f61a0f0e9986cb80fe66f15b7b53f51a0e0e98,0,0,0,0,0,0,0x645793b19103622f2eed7c160dfa868f835c58ac0bc958ab0bc88a6973a10a4495686a60677e7bc627026555321304716e6f5b7c0e9909416e6e61875b7b0e98094085f0830e7dad6fb802e95f434fcb2c011c8978e376b5696b7891710b6c8b4fc01c7e91f2890d7245696008e889ae2cb189ad2cb029d7,0,0,0,0,0,0,0,0x8e40e6709ae,0,0x990c2cd52cd420a870190410033b4fc01c7e8c9a08bb85eb696863e358641c850b8100fe85ea696763e25863281e1c840b8000fd,0xbd00e6700ff,0x1c435d50106d5d4f106c0ba809ae61eb1e6204d361ea1e6104d20b754fc01c7e010063e3586419ac0b8163e2586330a919ab0b80,0,0,0x73d926f673d84f0026f50ab197f44df397f386cb4df21e61860f697a55791c97089601108ea2860e69795e0c55782dbe1c960895010f,0,0,0xb4c0bf208e2,0xb4c0bf208e2,0,0,0,0,0,0,0x9e40e9e08e2,0,0,0,0,0,0,0,0,0,0x7fd632f30e247fd532f20e23048e0dd30dd2091554b31e6254b21e614fc01c7e01638ccf50cc2b2503e98cce50cb2b2403e8,0x7fd632f37fd532f26ef95b08655d8ccf8cce570a21fc64a2204954b350cc03e954b250cb2b7503e8683825742b25949c2b24,0x88657fd632f37fd532f205788ccf8cce701909e40061844808e985eb761969681c8500fe85ea761869671c8400fd,0xeb20c1500ff,0xacf0f1e02e9,0x716324807162247f551921d7930893075de32aa17f8432a15aa227607571899c28a6899b28a5089b6c8c010078112b2e0eab78102b2d0eaa,0x7fd632f37fd532f28865059c8ccf763d8cce763c8448703d0a08007308fb860f697a1c970110860e69791c96010f,0xc150eb200ff,0x4f2a1be87fd659e732f30d047fd559e632f20d038ccf65f68cce65f5042b1e6204d31e6104d203f0089b4fc01c7e010002e519ac19ab,0,0,0x5780bc5551f1e620f95551e1e610f944fc020a41c7e08e9015a63bf5852510222910b6f041f63be585151012df422900b6e041e,0,0,0,0,0,0,0]
private def q18 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0x9ae08e40e67,0,0x410990c8c9a2cd52cd420a87019033b4fc01c7e08bb85eb696863e358641c850b8100fe85ea696763e25863281e1c840b8000fd,0xbd00e6700ff,0x1c4309ae5d50106d5d4f106c0ba861eb1e6204d361ea1e6104d20b754fc01c7e010063e3586419ac0b8163e2586330a919ab0b80,0,0,0,0,0,0xce22f5c,0,0x800c3329800b332877655dd610f3886b84578cea62575531958f8ce9625655308444510b042884436ebf510a2af721dc19ab08a70427,0,0,0,0,0,0,0xbf40e9d00ff,0,0,0xb270b2620a67f4632630d4c7f4532622a160d4b4f291be70d070a23534b534a010303394fc01c7e8c87501803358c8650170334,0x2cef664c330a65c9963a76ba65c829d72a1186b186b08cf073c355df229d1a9069cb5d7d1ce869ca1ce750cf1d8d015159570c7459560c73,0x65f665f5576324212a160d4c0d4b4e871b4559e70d0459e60d030b7308e103d11cd70a2385eb69682bb51c8585ea69672bb41c84,0x65c965c88cf06e1221d776cd0d4c608754e27bf90a2386b186b055df50cf2b04229d1d8d307f098b69cb59571ce80c7469ca59561ce70c73,0xb4b0b4a0d197f6a32870d4c7f6932862a160d4b4f3b20b81bf90a23536f536e0115034b4fc01c7e8c99502a03478c9850290346,0x4f3b1bf90d190b4b2a160b4a0a237f6a536f502a32870d4c03477f69536e502932860d4b0346011520b8034b4fc01c7e8c998c98,0x99b32cef664c330a76ba29d78cf09095811498ba80ff98b980fe809f6f8066f21a0f66f11a0e95306a706017567e099b6016567d099a,0x99b3551921d72cef8e485db210cf8cf098ba80ff601798b980fe60165e462b0473655c70292e66f2567e1a0f099b66f1567d1a0e099a,0x99b32cef8cf0885b84bc04970d4b98ba80ff66f260171a0f98b980fe66f160161a0e918888d908b45b752833567e099b649f567d099a,0x667010795d406a14538153806e336c92503303506c9150321fae034f61ee4d5d2eac1a1b8ca27f7c5c1e32998ca17f7b5c1d32980f3a,0x577524330d4c2a160d4b08e11ce90a23661a59f90d16661959f80d154e991b570b8503d1860f697a2bc71c97860e69792bc61c96,0x62ef2cef6ca4662c5a021fc10d1f83d76ca3662b5a010d1e5597517a22551e382833862169835c301ca00f4d86206982649f5c2f1c9f,0xc180e9f0027,0xa980ea0089c,0x5a90274e6635663488ae74a090646ae9846d4d5d1a1b598d0caa598c2eba0ca951051dc3098b770353815033035077025380503209c7034f,0xab1006202fa,0x85d7887a63a463a36f0a85d405af5af50e1260315af40e114f171bd56b1f87f95a9b0db85a9a0db7511f1ddd53815767538087486d836ad465785a0b57050d2865775a0a57040d2787456d386acb4e481b065371202f99c07fc57a6d5df32ab14e031ac1676293367c6e603357695c8a50330fa703505c8950320fa6034f66ed52d8967b90398cf486b27edb65ca328810140ccf4feb4d5152d54fea4d5050161cd44fcb1c8989af836d69604d4019fe098a03485ef75c1e0f3b006e5ef65c1d0f3a006d,0x740073d973d898f098ef7baa106d106c002a50d81d9697f4731397f37312,0x271a2fad207073d926f60d4c0abb73d826f50d4b0aba1bb10aaa030303d14fc01c7e098b97f452df4fe202ff97f352de4fe11f8a02fe,0xb4d0bf302fa,0xc2a0e9e005d,0x55367c8095d526901e200fac4f171bd574105a8a2748749665db27b39373749565da8f410f1c64485a1f310626dd59b226706d22987a86566d216a3f675d5c41203e1d5c1a7a7b3869b675341cd20cee6fb76d3819c25a04562f26c203d972e7708c0cea8375738870a65960567e26a523c30c7d8374766970a5595f567d52a823c20c7c,0x4dcf4dce60174d5a60164d590a337b0b7547567e099b0077567d099a0076,0xc290eb0006f,0xace0eb2089b,0x5aa2276077f059fc26ba995c739a530c26b7995b909a7399530b2f2626b60a337b7d55972255862169835c301ca0862069825c2f1c9f,0x88005210052d520f052c54c5633754c4658a5aa4105b0dc165895d3d5aa3105a0dc084225cf5546161e261e150d503f250d403f10330,0xa090f1c0330,0x10f590e97cb660836082965d7bc8624120f857f34f8324b11c4186c42a4566472cd58de57f7b66462fb62cd495d55ca95c0e56ec332266f359cd268b035183c680e47f2b324886a72aff89cf612b2de972c758d574fd543919f8722b2efc61d12e8f89c069ef56b452a91d0c0cb309d102e48f8389bf69ee599556b31d0b0cb209d002e3,0x73d973d8740098f098ef7baa106d106c002a50d81d9697f4731397f37312,0x52190536521805356844547451924f37547351914f366a965eb74eaf647c619a647b619901cc58d955f70bf658d855f60bf509130332,0x3320e8b09af,0x271a2fad73d926f60d4c0abb73d826f50d4b0aba20701bb10aaa030303d14fc01c7e098b97f452df4fe202ff97f352de4fe11f8a02fe,0x10d910d87436992699257c1673d973d80060510e1dcc97f4737f97f3737e,0,0,0,0,0x982a9829993f76d096457f4773f473f359482606905c54b3905b54b20bbe011b7b7150cc2e8e2af87b7050cb2e8d,0,0,0,0,0,0x221f93ce93cd75cb8861706723848860706661f323830063271577ba200c0a98920c8c007e386fa16aa322be9712920b7e376fa060dc22bd]
private def q19 : Array Nat := #[0,0x9080907f74000ab17b832ea07b822e9f7baa595a261885eb696885ea6967,0,0,0x60b060af5c5e96a762de62dd0ef956f329360a105c5c56f229350a0f08e57b2a8ea380ff7aa266f21a0f0e998ea280fe7aa166f11a0e0e98,0,0,0,0,0,0,0,0,0,0,0x769d88610ab2886056b74fa623751c6454b56aa31dc06aa21dbf1bea58dc534e259a200c72c45b3597be727a259797bd72795b332596,0,0x60b060af56f30a1056f20a0f7af8758e50381cf608e48927788689267885,0,0,0x71367135089d30d477bb6c4e0e8b2bb681356f3e557981346f3d5578225a,0,0xdb90ce1,0,0x93e057cb93df57ca09a56674667375ef099d8861708b5fd859ba23a88860708a64cc5fd723a758722530678e5eb253722b70203028d56aa32af7,0x77187f6b98ba98b99962595a261896d5743c743b9080551f907f551e0bbd01637b8351022ea02b767b8251012e9f,0x9080907f771899627f6b595a261896d57b83743c2ea07b82743b2e9f98ba551f510298b9551e51010bbd01632b76,0,0,0,0,0,0,0,0x5a8d274b0ace909188a375cb28ff88af8243788667942ba31ab182427885679362292ba21ab00075862477f0098b89279748892660dc28a525ba,0,0,0,0,0,0x5a8d274b329375cb1df00ace667459ba0cd76673622959b90cd631071ca3007577f08ed96d4663f5586d0b8a974863f460dc586c25ba0b89,0,0,0x718f24ac556522235ac5278392f50e085c822940652663342ff28c550c305ba1285f2b75915688c286168322608a2d48978c64473105,0x90ec90eb0b1d7c167bb92ed67bb82ed574365990264e85eb696885ea6967,0x8a587a2c8a0879dc8a0779db70a670a523c2723f7055937370542371,0xeb00bbc0070,0xb2f7c28745a5990264e90ec90eb860f7bb9697a2ed6860e7bb869792ed5,0x937370a67a2c70a523c279dc705579db705423718a58723f8a088a07,0,0,0x4e9c24361b5a0ef898de72ef260c21dd98dd72ee260b234308e5098308e963bf585222910b6f047063be585130c42df422900b6e046f,0,0,0,0x2a7e75e3290028ff03437e844f1f314f28d5899c824367941ab1899b824267931ab078ca78115b3451532b2e1fc1781060dc51522b2d1fc0,0,0,0,0x98f098ef4e9b24351b597313263021dd04707312262f046f234208e40f1c098308fb63e3586422b50b8163e2586330d62e1822b40b80,0,0,0x8826107f107e84a29326775404707753046f67140b8894cd8ec189a80e9c4fc01c7e098b01ab0e5108965e0c0e500895,0,0,0,0,0,0,0,0,0,0x23d456f482af1bf582ae1b5e920c67ca1ae7920b67c92c0e1ae61c9e1a1f035e098b01246fa122be1a2a089601106fa022bd1a290895010f,0,0x4f851c435d50106d5d4f106c710361eb2bc709a404d361ea2bc609a304d208e409834fc01c7e010063e358641f670b8163e258631f660b80,0x9af02eb098b,0,0,0x71367135089d0e8b7006098b81356f3e5579225b81346f3d5e0c5578225a,0]
private def q20 : Array Nat := #[0,0,0x60c260c175ef109a10990d8a678e099d09a582af67ca56e1295a1ae709fe82ae67c964cc56e029591ae609fd91f4890f86b4836f5c1728d52af7,0,0,0,0x99258b3924be903e51b82c111e76955b737f5dbc269c737e269b28d560f67d5c08e3200d4fc027f41c7e0100644f589a0bb7644e58990bb6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x8abd938670af23cc938570ae2c5f23cb728703c94e461b04824367941ab1824267931ab00b768a371aa100820896006e0895006d,0,0,0,0,0,0,0,0xe690b98006f,0,0,0,0x9780b9908ad,0,0x5dd62a43912b912a33288cdf59d78d447fcd7be632ea2f038d437fcc7be56ebf32e92f028ca48cea668f558b510b19ac08a82af70427,0x7e387e377f829097981f8c00647c2b768bff647b7dc608e985eb696858d91c850bf685ea696758d81c840bf5,0x6647664688ab4fb71c75608310c76082582410c6551921d754b5217365f665f5603157d45fce57d36e9857b00acd57af0acc6b1a4ea01b5e5f7e57055f7d57046218599656b40cb309d16217599556b30cb209d06d8183ee53e74e2320a5846a822198a993f38e0b8b8358265ee54eef5ee456474eee80e150541d1292a6909c7944774c7149603356d92397563650d5095303f25eb7563550d44e1f095203f1808750144db01cd21a6e865266a4812552d895ac8a3687f678365fd055f74feb4df355f652d54fea4df24cf519b3006286268329668b6c9669b450251ce350121cd00100840f7dfa696067a75eb958d156494de2258f1aa05e6758ac55e50bc9090201105e6658ab55e40bc80901010f,0x89d0e690954,0x8d840d5f4f754f7996e88542051d9810993f8ded0ae4963e6019577c2cd7243a97ec60335705318b570498d38d3074f498c5897a87820fa90955693b4e3b693a60314e3a915688c285f0830e02e96c4591d808fb81aa81a9,0x72bc97ac97ab0b997b08727152df4fe2258e02ff727052de4fe1258d02fe,0,0,0,0,0,0x1f4f90fd54a87ef0215079ca2ce7990179c92ce62cdc2930263c740889c982af2edf263989c882ae282200705b35095467ca1ae767c91ae6,0,0x7b0872bc85eb696863e358641c850b8185ea696763e258632af71c840b80,0x62fe2fbc2e52621661f22eb72dc6646c2ba4647c58d90bf6647b58d80bf555b5002c557594af63e3586430d70b81976c63e258630b80,0x9030925,0,0,0,0,0,0x8b0d60c28b0c60c182af70d382ae70d20bf167ca56e11ae709fe67c956e01ae609fd0b877dc708bb19ac08a819ab08a7,0,0,0,0,0,0x6f0b52911f4f88b055652223222060c21106638860c15de8582411050b41553821f6526e889a889085d205ad666b6326666a6325605e5d8510a26f0e552121df69025d2c574462a760045d2b574310480a6082f4846285426b1a624509fe62445cec56e0100909fd846f542120df044a87826b085f7e5ca555310fc2620e5ca456aa55300fc109c782b66db050ca1d8853fc20ba874384856ac94e4f1b0d04600cc551b54f6c0cc404d2819e5372203082215eb75bde0efb8075679169eb6d524e351af3673393f38a36736e62582f165393510b042859205392510a0c3d0427817280510179812550bc4d531d7a1a11762c651631d455f750214e296418615a55f6534150204e280913033d6c48014d69654d3c19fa002c014a4fc01c7e010069605864559d0b8101465e395863559c0b8008b90145,0x912b666b912a666a88a759b82676331b552121df0db959a82f030cc57be559a70cc47c3e746754cc60c82ab6850604e163165692276d935a711c704c6ed221ef8de57f2a6ed1632521ee763b045359c0267e7dfb54647bf9844d79ca7469844c79c974685f082ce6645f5f101d2419fa7d927a9d77a930937285949e2e086f3e225b6f3d225a1cde,0x82de52724f6c058f4fbb1c794fb81c76666b5aec666a5aeb0e08688d68156e6860955dbc10d965f5636460945dbb580010d80d5d04ff6bab1b2b6d2d541a512f4e290cc56526578b5419512e4e280cc40aa851361df4512c1dea5c785f505c770f94510e1dcc81ac5401514320bf1e0162215f0956bd09da014662205f0856bc536509d90145501d1cdb699866c7018755f7504e5eb755f6504d0efb091301184fc01c7e63e360dd58644feb0b8163e260dc5b33586352d54fea0e500b800307,0,0,0,0,0x97808af0baa,0x97902eb0bab,0x65e232a08ae08adf9921800c78b34f7f2bd0800b78b24f7e2bcf69984e32975a4e312b7525de0b758ca66fb65ff6554f2cb4220d014f014e,0,0,0x31e50ce4,0]
private def q21 : Array Nat := #[0x5df2110f5df1110e995c7a5a4f7f995b7a594f7e6a31530e8a114e3226b78a107399623b4e3126b60e580b9103055871252f6fb6646b014f014e,0x983097d0726897cf72670b91754497ad092791fa8039644f589a52df4fe20bb702ff644e589952de4fe10bb602fe,0,0,0x6b535a8e0d6127010d5876b3568553fd78e5646529d3691021df78484e294e285856645a1c7e08e969606f7422916f73,0,0,0x6e7d2cdc51bc54710db4316a4f3e5bc12b7c1dce038b0daa691121e975c0747c4e294e286c4f30825b804fc0696055795578,0,0,0,0x24355dca5aa07d2b88b021ad5531553070bc58dc5291259a510b04285ca4510a04270c215eb24e351af397be727a259797bd72792596,0,0,0x30340db9,0,0,0,0,0,0,0xe9f0b970111,0,0,0,0,0xabc0bcf08ac,0,0x7a5a2d777a592d768b0d8b0c4f7f4f7e03ca8a1170d34e328a1070d24e317288011b08bb19ac08a8014f19ab08a7014e,0,0,0xbcd0e9e0147,0,0,0,0,0xabc0bcf08ac,0,0x800c800b91262cf08011661a6619988a7eb08cea59f90d168ce959f80d15099d860f697a1c97860e69791c96,0x71a271a1609560940a2370af57b00acd70ae57af0acc5fa1668a033956bd56bc,0xa98089d0e9f,0xabd0bd002e8,0x740098f098ef0bcf7baa731352df4fe2263002ff731252de4fe1262f02fe,0xace08af0e9e,0,0,0,0,0x608a2d488b4c8b4b874476130a98920c78e92e7c2c06920b78e82e7b2c050bbe835d727d01128ed96fa16d7c22be20996fa05b3322bd20980e50,0,0x7baa740085eb696863e358641c850b8185ea696763e258632af71c840b80,0x7fef302a7f9557ad65c065bf2fbc261f597b23570c98597a23560c9723ca61d6006262f25b36099d63e358640b8163e258630b80,0x9a509c7,0,0,0,0,0xcfd0cac,0x51ab8b4c8b4b6e1c7a274fa34fa278e96d7c5c934e442c0620990fb078e84e432c0520980faf244f1c915b5a08ce0161831a60dc0160,0,0x96358f750f5057652423731668780ca10ca00bbd669908bb9185668f558b19ac08a89184668e5e30558a19ab08a7,0,0xace5df2110f5df1110e51ab55012a757e65623c623b279d2cd828cd5ada5ad97c220148758963f560dd586d0b8a94ae63f460dc586c0b89,0,0,0x7c28745a860f697a644f589a1c970bb7860e6979644e58992b751c960bb6,0x637e6bfc2fcc2f2b2eec635e65f665f561d561828a5959e70d0459e60d0360f6696422de006122323118644f589a0bb7644e58990bb6,0x9db0a33,0,0,0,0,0x63738d5e55642a9b579055622d45222082e65d2d27bc749e0e8d4fa80f2d930a8b0653dc0bbe86ae91e4890886bf83830e821c9165326c6d,0,0,0,0,0x97808af0baa,0x65e265be1eb07b9a980b652b8bcd0f1a950172c20f005b49728567574fc0307f562e7835668f5600252b19ac091d8038668e55ff252a19ab,0]
private def q22 : Array Nat := #[0,0,0,0x65d7242387f893aa584030500b5d93a9583f304f0b5c70c123de70c084116a315f635f620b91030558716fb65be208ce281753e4057553e30574,0,0xb280c1508e5,0,0,0x10380d580987,0x5c7d293b65f665f54e871b456dd9501a1cd80fe60a220fe50a21047e0b73677b03d90d4d789872ef4fc72bb5789772ee52a84fc62bb4,0x10380d580987,0x8b828b8173b37bf15af553815af453800e11790450332c210350790350322c200fe5034f5b9c4e01285a1abf5eb1674c674b315d1a68,0x105c09860d6a,0x91197d4530620dc10acd91187d4430610dc00acc04458fcc7bf82f151faf1a188fcb7bf72f141fae1a170b8503eb005e0d4d2bc72bc6,0xd6a105c0986,0x59e666b666a6082677b03eb0d4d51731e314fa71c6527730b8578aa73134fd92bc70fb90cc509d178a9731259a752cc4fd82bc60fb80cc409d0,0xda010c80985,0,0,0,0,0,0,0,0,0,0,0,0x5ed35ed2289c4fa91c67551f105b0914551e1b37105a09131c9d1b080bbd0eb0040655dc510208f9041f55db510108f8041e,0,0,0,0,0,0,0xd582c0e1e1394ca751d551f5102283a1b380941041f94c9751c551e510128391b370940041e4d0719c508e50bce03d90c6b0c6a,0,0,0,0,0,0,0x1e1394ee096594ed09640bf20d6a752f551f284c1b38752e551e2c32284b1b374d0619c408e403eb51020c8f041f51010c8e041e,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def q23 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0xc7108ab0e88,0,0,0,0,0,0,0x6e69982d8d986017601673fd567e099b73fc567d099a821f67821a9f821e67811a9e75e7030108bb2add2adc,0x7329990e982b953f6017597b0c98953e6016597a0c9765c0567e099b9523925c65bf567d099a7f7f0c69991895288caf08b3,0x20a87c838cbe60175d50106d60165d4f106c61eb567e099b61ea567d2cc229e0099a94d16c991cd3089c02e619ac19ab,0,0,0,0,0,0,0,0,0,0,0,0,0xc9408e10f18,0xc940f1808e1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x29ab0dbc,0,0x6ef96083608298bd8de0745756b409d1745656b309d076410915824367941ab1824267931ab003492b252b24,0x6ef998bd608360828de07457745676418243824203490915679456b42b251ab109d1679356b32b241ab009d0,0xd6e103c005e,0x7395989795ab608359e70d0495aa608259e60d039984997a65f656b409d19559929265f556b309d00c7b955e8ce57feb08e9,0xf540c1402e5,0x20a77cb960835dbc10d960825dbb10d88d2a622156b409d1622056b32cf82a1609d01cd294f56cab089b02e619ac19ab,0x9996800f60836082997a661a66190c7a955e8d0973b998bb95ab59f90d1695aa59f80d1508fb56b409d1955992b656b309d0,0xf540c1402e5,0x60835dbc10d960825dbb10d87cb92cf82a1694f520a78d2a6cab1cd2089b02e6622156b419ac09d1622056b319ab09d0,0,0,0xc678dcc73959938960e82af75bf67ca28dc1ae79937960d82ae75be67c928db1ae6014a08e9034089af22912290,0,0,0,0,0,0,0,0,0x73b9995c9632995b96318dde0c7982af75d128ee82ae75d028ed014a08fb036489c167ca22b51ae767c922b41ae6,0,0,0,0,0]
private def q24 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0x800c3329800b33288cea8ce96b7657c2553157c1553070fb62372ef55ff52cb3510b0428578b510a0aa804274e361af468c668c52af7,0xc720e6602e5,0x65c065bf050d597b0c98597a0c971d97963275d10f5f0aa9963175d028ed24520f5e0aa84d3c19fa0b75232c02e60b9419ac19ab,0,0,0,0,0,0,0,0,0,0,0x2a7e60192cd76095609457f70b14632f5cfe03ee1bd5735c8255679d56bd1aba09da8254679c56bc1ab909d98c075598501c22561cda2b75,0xc960e9c02e5,0x579969e0b15969d24be0b141dcd232c65f665f5760759e70f950d04760659e629230f940d034d3b19f90b7402e60bca19ac19ab,0,0,0,0,0,0xcff098310c8,0x10c80cff0983,0,0,0,0,0,0,0,0,0,0,0,0xf3f09830c6c,0,0,0,0,0,0,0xf5109830c90,0,0,0,0xcfd0cac,0,0,0,0,0,0,0,0x5b150471d052cef29e05e4953512b07200f044a62274e022ee51ac07f7c3299953e7f7b32988ca25381503303508ca153805032034f,0x969e5dbc10d90df70b15969d5dbb10d80df60b1401027607622129240fe60a227606622029230fe50a210e9e098b0c6c02e402e3,0xf8a0d5802e5,0x761e969e8b4c1088969d8b4b108701038d2a89f778e976072c0629240a2278e876062c0529230a21089a02e619ac19ab,0x969e5de010fd0e090b15969d5ddf10fc0e080b14100a0a2210090a210eb00114099d0c9076076233292402f676066232292302f5,0xd580f8a02e5,0x969e8b4c969d8b4b761e108810870a220a210103089a02e68d2a89f778e976072c06292419ac78e876062c05292319ab,0x8c5170d323ef51557095310331ab2b960c665ee555e5090293b25ee455e430c409014fe74e491ca51b07098b5555511d043a5554511c102d0439,0,0,0,0,0,0,0,0,0]
private def q25 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x2ff28ddc5761323560b956cf09ec60b856ce51fd09eb051a295655ce502e228c1cec7c38767d09b582c167d31af082c067d22af71aef,0xc720e6602e5,0x8ddd8ddc7f19785468c6623c60b95df256cf110f09ec68c5623b60b85df156ce110e09eb1f1c62065d35569962055ffb569809b502e60b94,0,0,0,0,0,0,0,0,0,0,0x2fe86dec6b136c054e9a1b5878930c27100a0d160a2210090d150a21696403ee295e268509158bdc72c24fd9310d02f68bdb72c152cc4fd8310c02f5,0xc960e9c02e5,0x667233307c8596d48b8296d38b819126632f57c28e12632e57c1701c790476222c21293f7903762131ae2c20293e50db918902e60bca02fe,0,0,0,0,0,0,0,0,0xd020f3e02e5,0,0x107c21ac5ab65ab5553e821f821e67821a9f67811a9e675c755e670d01bb670c01ba5eba2b7863bf585231040b6f63be585131030b6e,0x4f750e125af40e1182434e3b82426538315d01578bee67941ab17df8679331151ab063e358641a690b8180bf674b63e258631a680b80,0x21406e8e2cf3748f0b325ebe1e4b048f7f1b61e34df31a7b4df2780c66c019c261944e9829e474fb5d250f348ba663fe8ba5,0x7fd773e37c6d5a385a37663c32fa107d298c6fb74e8d66f95e50228a1ebe8c3e7b8a620403f01a5b52eb77b00e9a668f668e,0x82430e2482420e2310c710c60d4d0fb90fb80da3042267941ab167931ab063e31a7b63e21a7a4d0319c158640b8158630b80,0x5d562a1473ad5dd660192cd7825582544dd51a93315d55d050c0228e1d7e679d1aba679c5b571ab90e7463f5586d0b8a63f4586c0b89,0x82af82ae5ab60dd22ea1655c1ed367ca1ae70cc57f4e67c91ae66f67644f80e3644e4df2315d6a57670d589a0bb78ba558991a290bb6,0xd4d82af800c745782ae800b74567ccc0da267ca1ae767c91ae6644f644e0b84589a2dad0bb758992dac0bb6,0x82af7c6d82ae7c6c663c32fa7e54909b909a98f7315e956298c1910197a367ca644f1ae797a267c9644e1ae60b718039589a0bb758990bb6,0x4e684e677728735c315d01848c1b82558c1a825455d050c0228e1d7e59c7679d1aba679c3139289c1ab963f5586d0b8a63f4586c0b89,0xd6e0f40005d,0xd6d0f52006f,0x7c746b4c4fec1caa915688c2567b233994618e8b7d906f4166920e660b8485ed830b02e66f3e69835e0d55792dad225b1ca008966f3d698255782dac225a1c9f0895,0x60956094550c51e204ff824557cb0ae857ca54df51b50ae704d205346bd28866822452911f4f88636b0851800abb603a579d54a0517f0aba049c6b4968bf545221105fd85fd76b160491844951fa1eb804246efa51571e156af784468137571653b60a336d306a5754b821766aa7685e53df209d67b24e981b56661a5a2f5393661962ef5d585a2e539250f84f6c10750d4b041550ee1dac6d9d812886bd6d7f88a15f1259f956bd4f370d1609da03c565ad62685f115c9b59f856bc50a74f3609d903c4810453101fce534e200c01526d6c51941e5201125c3059720f4d0c8f649f5c2f59714eaf0f4c0c8e80986cbb010350251ce36cb084726f8759df56c7269d2385644f559d530c4e29644e5e395920559c530b4e280c3d08b901cc4fe01c9e50021cc00073671183814d3919f7035c6961732f621958d14fc82ed71c8660ef589a557952df0bb708960146641860ee5e0c5b575899557852de0e740bb608950145,0x995c995b96449643909a739a26b7739926b687f9855f6b495de42aa275da28f775d92f2628f65a0026be87ba6b0a0bca84125e472b05005f,0x4fb54fb45a8d274b96b076104e4d292d96af7c90760f4e4c2fad292c664e330c52921f50989e764d5eb34d5e2b711a1c016a01692815,0xda30f510111,0x10ce0d5802e6,0x4f7f4f7e0d5d7c18761e644f4e32644e4e31589a0bb7014f58990bb6014e,0xda201470f87,0x748d27aa748c27a94fb54fb44e4d4e4c0d5d674c1a699868674b1a6850d14d5f1d8f1a1d016a80bf0169648558b50bd2648458b40bd1,0xc960ef602e6,0x636e636d659365927ea45c6f593c0f8c0c597ea35c6e593b0f8b0c580bca01a901a86f780f3f4ddb1a99005f0b7119ac19ab,0,0,0,0,0,0,0,0x569909b55ffb681b58d90bf68f9e825d58d81b370bf585eb6968647c2f9c1c85051b85ea7c7e6967647b543d51fd2f9b2b751c84051a,0,0,0,0,0,0,0,0]
private def q26 : Array Nat := #[0,0x993b7fe998de938698dd9385989a8f6070af23cc8f5f70ae23cb01178dcf714c97f70e9a8a0872ef260c8a0772ee260b,0,0x807074040c5e804c0915647c25a9647b25a8789f0bac85eb696858d91c8519d00bf608f085ea696758d81c8419cf0bf508ef,0x8d41608360828ddd8ddc0c5e7eb10f878fc4824325a9824225a80915679456b41ab109d1679356b31ab009d0,0x603166375ff50eeb902f6fd722f46fd6548522f3595d261b0c5e86b5837008e991d6860f8162697a68902fe41bad91d5860e6979688f2fe31bac,0x728c8c3e7df8728b25a8723e8bee7da8723b973f8bed7da7723a2557,0x728c8c3e7df8728b25a8723e8bee7da8723b973f8bed7da7723a2557,0,0,0x103c0c6f09877bcf882582af7fe867ca65f659e71ae70d0482ae7fe767c965f559e61ae60d0384a108e922912290,0,0,0,0,0,0x1060800c661a800b66197bf3884909860c9384b382af59f90d1682ae59f80d1508fb67ca22b51ae767c922b41ae6,0,0,0x8545747f98de98dd2cf887851e131aa182af82ae1e610b88047d0b71039172ef67ca260c1ae7089672ee67c9260b1ae60895,0,0,0,0,0,0,0x65c065bf76d1597b0c98597a0c9709867b9950d91d9789c979ca89c879c9,0,0,0,0,0,0,0,0x7cba05797f285494770f7c6c2f89230d7394200c538b20491c2a64206c50687130d31a9b60de5579500f5578500e0ee9,0,0,0x77077a367a357bcf510f1dcd65f665f5098589ff59e70d0489fe59e60d03,0,0x5c230ef608af77f094798351756e6f745e0d557922918350756d6f735578,0,0x98c08de3745d999696d659f90d1659f80d15977c0c5e7f1a860f661a860e66198c4e595d261b0421723b697a2cf0723a6979,0,0,0,0,0,0,0,0,0,0x7a362d537a352d5224be7c180f40867b76191088867a761810871c9e014d0b710f3c89ff69b01ccd0c6b89fe69af1ccc0c6a,0,0,0,0x73d08d827f3c73cf26ec72e08c907e4a72dd97e18c8f7e4972dc25f9,0xb150b14716324807162247f4f3b1bf90c5d9308867b0a2203b39307867a0a2103b2045a099d040669b01ccd0f4d69af1ccc0f4c,0x73d08d827f3c73cf26ec72e08c907e4a72dd97e18c8f7e4972dc25f9,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x938693858e1b770b53e87da95c7959e887bf87be7ea30b7171f470af6a525579500f23cc1d6f95b370ae6a51260223cb1d6e0ee90895032b]
private def q27 : Array Nat := #[0,0,0x2a6b2cf179687a6c748d2d897a6b748c2d885cf39869662c57c2662b57c1535b09858fa88a1a5a0257050d1f92898a1962715a010d1e,0,0,0xef608af7dfc669a60de8351756e6f74557922918350756d6f735578288a,0,0,0,0,0,0,0,0,0,0x97808af0baa,0,0,0,0,0,0,0,0x5782f8997f473d926f697f373d826f573948d2b51041dc20b881c87015a8ebf867b69b01ccd08960146867a69af1ccc08950145,0,0,0,0,0,0,0,0,0xbcd0e9e0147,0,0,0,0,0xabc0bcf08ac,0,0x6b9d8883848156b8237677f90a2365936592098b867b69b0593c2bfd1ccd0f950c59867a69af593b2bfc1ccc0f940c58,0x8882659365926b9c867b867a848056b823760a2369b02bfd1ccd0fb969af2bfc1ccc0fb8780b099d593c0c59593b0c58,0x71a271a1609560940a2370af57b00acd70ae57af0acc5fa1668a033956bd56bc,0xa98089d0e9f,0xef90b970112,0x1e8a1d7373d926f6104973d8325926f5104865930d4c65922fad0d4b0bcf089a0029011b97f4593c19ac0c5997f3593b19ab0c58,0xace08af0e9e,0x5260057d5af50e120b275af458090e110b2654105f4865385f478611831d02f8014860f855790e87089660f75e0c5b6955780e860895,0xabd0bd002e8,0x7f3d73d9659326f67c9073d8659226f5776321925d41209429d2538c982153f45015089a5f1397f4593c19ac0c5997f3593b0c58,0,0,0,0,0x327e271a87d865d265d184031a9c6b6d789b099d23572356255008bb87bf6a5259691d6f0c8687be6a5159681d6e0c85,0x1052105104100a9887bf6a521d6f0abb04d387be6a511d6e0aba04d24dde1a9c0062099d8baf7d9630b30e758bae7d9530b20e74,0,0,0,0,0,0,0x99638dce0ace989998e78d8398e68d82714b960f7fed87bf6a521d6f87be6a511d6e0bbe01488be57e02311f8be47e01311e,0,0,0x6650664f87fb6bb587bf59c332d827740ce087be59c20cdf1a9b09d325e06a5223c31d6f6a5123c21d6e841478ad0915,0x47c0b270b261088108787bf04d387be04d24ddd1a9b006109d30ace8be57e026a52311f1d6f0ee18be47e016a51311e1d6e0ee0,0x9db0a33,0,0,0,0,0xc6e76cd76cc6e3965d26e3865d187bf87be0bbe76d0011b08bb6a5259691d6f0c8608966a5159681d6e0c850895,0,0,0,0x97808af0baa,0,0,0,0x4ef41bb24ddd1a9b0c500c4f0b910b740029009d8f188bf77e267acf31432dec19ac0ee18f178bf67e257ace31422deb19ab0ee0]
private def q28 : Array Nat := #[0,0xb280c1508e5,0x9980997f73947e0373402cf0733f98f7957c548f548e0b7401518f187acf50ba2dec03d78f177ace50b92deb03d6,0,0x4ef31bb17f6a32870d947f6932860d934ddc1a9a905c1025905b10240bc70b730029013f8c997b712e8e19ac8c987b702e8d19ab,0,0,0,0,0,0x6ee6950094ff056a5a59271752e54fa91fa31c6773a682e57538285582e47537285422981f6e0bbe55e222a050e94d2667e51b0267e41b01,0,0,0x2a4d0ce6,0,0,0,0,0,0,0,0xf400bcc032d,0,0x30340d18,0,0,0,0xc7108ab0e88,0,0,0,0x99235aa40dc163645aa30dc0680a7c257c240f9468fe59e826a6658a65898ca85599517c22571e3a315d0b71811166fb1a18811066fa1a17,0x8af0f400e9a,0,0,0x99b26087556274561ea5325373745ffd60b956cf09ec60b856ce09eb5eb555ce502e228c1cec6afe08ce82c167d31af082c067d21aef,0x6be51e037457717574562103543b4ee899b2201760b956cf09ec60b85c4156ce09eb6ae901041cec66626661569859cc0ce959cb0ce8,0,0,0,0,0x9386663e9385663d0c607c170e9a7619599f1e620cbc7618599e2c5f1e610cbb1cd4014a032e70af23cc0ef370ae23cb0ef2,0,0x32e014a,0,0xbc10c19,0,0,0,0xd5d0c63,0,0,0,0,0,0xb280c1508e5,0x88af885b2cef846e044904978f4e54c58f4d54c40b74918828581abd7aea5b8e50d52e0703f286cb7ae963fd5b8d50d42e061e610c0703f1,0,0x57d03d10efb,0x57d03d10efb,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def q29 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xe370dcb,0xd6e0c18017f,0x109b044e,0x10db0fc8,0xd6e0a4403d1,0x10db663e663d0b52269d04711aea677a599f0cbc599e0cbb03d1914f6f1a22371faf0c0800fe914e6f1922361fae0c0700fd,0xe8a1add03d1,0x21280d21,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x98ba6392536f98b96391536e99ae743c5c81502a0f9e03479574743b5c8050290f9d03467eb30425729103d1,0,0,0,0,0xde60465,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def q30 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0x77932ab077922aaf6bc1749627b3749527b2555c221a5a1626d451391df7987b987a245267a4591d25db0424957e957d925c5a0026be03d12a202a1f,0,0,0,0,0,0,0x50f051f,0,0,0,0,0,0,0,0,0,0,0,0,0,0x5ad0496,0,0,0,0xefb09ae0432,0xfad0f8d,0x107500730efb,0x10750d6a2011,0x2e721bc71075,0xd6a10752011,0x5380fb1,0x107575fb711b6a2524381d42711a6a2424371d416fc29278867292778671,0x10750d6e08e5,0x8822882110756afd1e1a6afc1e196dda6693914f6f1a2237914e6f192236,0x3034005d291a,0x10750e8a1efa,0x2e721bc71075,0x212810750ba8,0xde30fae,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x1038291a08ac,0,0xd6b03ed0983,0,0,0x103885468ca5991d991c09c3233c233b8cdf85f283108624832704e7842103fc7bb04fc77baf52a84fc6,0,0,0,0,0,0,0]
private def q31 : Array Nat := #[0,0x93cc038f038e89fd57c9248798e26dda56b74d39237519f762232ee16b581038681b1b38681a1b371ab809df8c947b755a96511827541dd60c6f72e76d8664fb31b96f696f67932689a87019098371fe646355c33121228178906d34205102e46d3352a8205002e3,0,0,0,0x96cf8ae5103875e861ca2e8883756d22203f83746d21203e977b92598c4d7b080502976e93088ea37163248093078ea27162247f,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x103803bb0b4c,0,0,0,0,0,0,0,0,0,0,0x1038298608e2,0,0,0,0x4ff29862305,0,0,0,0,0x29aa1b490e7d,0x29aa1f930a33,0xda104230983,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x10f5999f93e38a6595d0103893cc99698d5180e893ad8a2f959a89fd98e28d1b80b272e76f698c940c6f008d932689a87019098371fe4dda63c084f86d3402e46d33205002e3,0,0,0]
private def q32 : Array Nat := #[0x7cba96a8767a935505027c6d7c6c89e986a882af67ca1ae786a782ae67c91ae65b3227f091e48908984769ef1d0c69ee1d0b,0,0,0,0,0,0,0,0x215510752b75,0x106f1067,0x10752b752155,0x7664905c905b107580db66e019fd80da66df19fc6f1d7b712e8e7b702e8d,0xda40dab85309215921483ed5490214e6f7d229a6f7c22991075597626348651673486f27b6a658c324a5eb02b6e87f56a6d1d8a87f46a6c1d89,0x88228821107570aa6b976afd1e1a6afc1e19914f6f1a2237914e6f192236,0x10750e8a1efa,0x2fb610750921,0x107509250415,0x5a01077,0x6af87cad218b65f659e70d0465f559e60d03510f1dcd914f6f1a914e6f19,0x10ff3034,0x303410ff,0x850c6e5357ad5fa90b2d2bf86f3e59722ecd225b0c8f6f3d5971225a0c8e4cf519b396f55f8c7d916e3d7b6a593e55710f602050,0xda30ba80415,0x2d1c24250070,0x30220f1a0415,0x11120c32,0,0,0,0,0,0,0,0,0,0x82ea82e95497826181bf53f653f568056804818b818a019a67134e2f1aed53534df91ab77c78549a98f191237f6b6393305110fe99948d0762502f0e0ce28cb57bf05aed57a827ab2466800e7b346c1f535697ad95768c137e27734a511e1ddc66a45571222f,0x10501040029,0,0,0,0,0,0,0,0x91197d456c0b3062911885cf7d44306174b769538fcc7bf82f158fcb7bf72f14897391c9296e267a86b729d50b6c60fb252d929d7d8d,0,0,0,0,0,0x528e05ab528d05aa051b54df051a4fa61c6454c5050054c4690b82905180517f515c0479515b0478823868604e9053ff53fe53b650d503f250d403f1538103bc810b88aa018a0189846904444df34df24d7c1a3a672e80ce4d3919f752f1035052f0034f807d671267e64d510110010f66c16c4c1d3269ba01984fc702e4006e4fc602e3006d,0,0,0,0,0,0,0,0,0x1c3b6bd10b3496bc4ee950e750e6999767b3312a74a90c9079d22cef7b0285574f1d681b1b38681a6a066fb76194222f2dfd,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x68797ce9771c5c3724a24dee1aac5f4b539353922ed309ce7e4f32680a2f681b681a5ea253e92b6020a76fb703375b7d52a9,0,0,0,0,0]
private def q33 : Array Nat := #[0,0,0xbd30efb,0,0,0,0,0,0xde60499,0,0,0,0,0,0,0,0,0,0x998d88267703631496a6770263135db22a1f99b499848dc574360da05adc279a886b99638d42910310de8ce598874ddb0d0495bc60315cc829350d038cf10ccc95685d670f408cdc84a2845768be52f2265e04320a2163ea74c8723f71fe2dee256a02e4640658fc52a802e3,0,0,0,0,0,0xf52089b0e7d,0xc250348,0x528e52605210520f82eb54cd519268dc046f54104f00680f680681044e6d681f4edc041e03b280981aec90e57675662e32ec10c0818c8fc5766380047728007395d178d0236288aa7fd77d4676fb746a6b1965795df332372ab1504550444d457b34590825c697ad94ef8ed18c137eae7bf069cc61415c9d2dff295b0eac0bee530300fe530200fd668b84697e9c5ff459b255712cb2222f0444,0x8e5b801533321f4c8e5a801433315dd463562a402a5a322467636eaf299a8cfc7eb631d38cfb7eb531d209ce64595b7d1cdf0110,0x5a8d274b51530fe6047051520fe5046f681f4ddb1a990a850a8467ec733c5ef764575ef60f54668b6c45014a0bc203910bc90bc8,0x1170103005f,0x106202e90e9b,0xc9603f0089b,0,0,0,0,0,0,0,0,0,0x458043d,0,0,0,0,0,0,0,0,0,0x88a054c5889f54c44f171bd560c62d846ad01ded6acf1dec70d02c931b5070a051b76d8e539350d51bf503f26d8d539250d403f183ea08af,0,0,0,0,0,0,0,0,0,0x555e555d55315530524e056b51e204ff541a512f044c5419512e044b510b042853ec510a4f6c0427685e53b64e621b2003f24f0003f101c101c0536588ab4e2903a14e2803a04dd61a94504e4df3036b532f504d4df2036a01464da10145846a04454feb011052d54fea4d6b0307010f4cf519b3698567e74fc702e452a84fc602e30088,0,0,0,0x8e097fb17d2932ce30464f841c4263a7306551b504d2964b93558d5f8d5e7f0632235564222204eb70508fe78fe668a153921bbe8f820f5d991a041389e909c47c4d94f18c52813581348cb11d3f8ed3978995018eda60842d420eb50bca8938832c78586c762b751f93,0,0,0,0x97a1a3c,0,0,0,0,0,0,0,0,0,0]
private def q34 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xf51089a0e7d,0x5dbc27607f9c68c2742e4f701b7452f44f1f73875ea5228a55d353db760f55d253da2c040488697652a50b74668a30816e2a914f0c6a,0x14d01020101,0x10ce02e80f3d,0xd020426089a,0,0,0,0xe1c0453,0,0x10120460,0,0,0,0,0,0x10120461,0,0,0,0,0,0,0,0,0,0,0x730113,0,0]
private def q35 : Array Nat := #[0,0,0x10a2044e,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x92159214694370c379166f9822b579156f9722b40b8778fb6f7d78fa6f7c,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def q36 : Array Nat := #[0,0,0,0,0,0,0,0xb2f09ed,0x9ed0b2f,0,0,0,0x58400b5d583f24250b5c75597af980ff66f25f631a0f80fe66f15f621a0e,0,0,0,0,0,0,0,0,0,0x548f548e8f7676d00abc5a530d705a520d6f03fe64e8233364e723320bbe8b5202fa7e6550ba03d77e6450b903d6,0,0,0,0,0x7c9a54b37c9954b20d6a0a970a961d7e1aed0bbd74cf09a6012463bf585250cc0b6f03e963be585150cb27df20740b6e03e8,0x8abc68901bad8abb688f1bac0123668c0bbd67c278bc701f78bb701e,0,0,0,0,0,0,0,0,0,0,0xb4c69561c7369551c727b0c74e50330914f818f6f1a2237914e818e6f192236,0,0,0,0,0,0,0,0x73fd4f13271a73fc4f1227194dfc982051b54dfb242504d291736f2c4fd9224902f60119941591726f2b52cc4fd827df224802f50118,0,0x1aec7d18551f7d17551e1d8f0da051020adf041f510120ce0ade041e0bbc74e109ee017e63e358640b8163e2586327df0b80,0x70a62c848b5470a58b04791670558b03791570541bf4094f71ee69ea,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def q37 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x4dcf65894dce0a01729d1b4909fb1eda5aa44d5a5aa34d590dc025258243720567941ab1007797248242720467935a2e25211ab00076,0,0,0,0,0,0,0,0,0,0,0x889f941374625fd85fd725ba1b4903c47c0357cb530c0ae857ca530b0ae791736f2c6d462249974891726f2b6d45649f224820620d4b,0,0,0,0,0,0,0,0,0,0,0,0x8ae2af70925,0,0,0,0,0,0,0,0,0xda104e91a3b,0,0,0,0,0,0,0,0,0,0,0]
private def q38 : Array Nat := #[0,0,0,0,0,0,0,0,0x5bbe55ef560055ff720369812de108d1222f8978781a55e58977781955e4,0,0,0,0,0,0,0,0,0,0,0,0,0,0x89788111674c1a6989778110674b5ec91a6808b66f90892766fb892666fa,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x8b85649998d892a86ccb82dc70af553123cc82db70ae5a01553023cb02fb8c816734097893866809662c1b2693856808662b510a1d141b25,0,0,0,0,0,0,0,0,0,0x4200cd82af7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x68d179421c330a2a033a74c72e418af278f268c656bd8af178f168c556bc]
private def q39 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x8af282c168c61be38af182c068c560431be208eb706889ff67d389fe67d2,0,0,0,0,0,0,0,0,0,0,0x6f084f7f4f7e222465dd329b57cb0ae8770257ca0ae768780abc5fd887e25fd76d6d5f664e326dba4e311db602fa589d9791014f2557014e,0,0,0,0,0,0,0,0,0,0,0x60b32d7168786557321565dd329b69561c73109a057587e269551c72109905746d6d0abc818f818e02fa91df6f62227f91de6f61227e1db6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def q40 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x93c593c46ebf7c0a70a623c37c0970a523c274237bb970557bb870540bbc,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xc75103f,0,0,0]
private def q41 : Array Nat := #[0x76675d50106d5d4f106c7bd18243679461eb1ab18242679361ea27f11ab0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xcab1075,0,0,0xb2b1fff,0,0,0,0x5dbc10d95dbb10d8766682af82ae7bd067ca62211ae767c9622027f11ae6,0,0xb4f2011,0,0,0,0,0,0,0,0,0,0x51745844250273ad0c5f945e8672945d867162b01b37625e5b95594c260a63c33081032f0f1874e76a252804109a04e574e66a242803109904e4,0xf186d22203f6d21203e7bae74e5032f914f83756f1a2237914e83746f192236,0,0,0,0,0,0x886c622b2ee96ed221ef6ed121ee94f584580433844d6083844c60828ed75e6e2b2c0eb20b7b307f55714fc8222f56b409d156b309d0,0x774a2a670c5e790894ee6d2294ed6d21687d1b9a0ee9595d261b74400bc28375752f577a5210284c0a97052d8374752e5779520f284b0a96052c,0xb220c5e728b7da26c448ebe7ad8723b6c921faf8ebd7ad7723a1fae,0,0,0,0,0x853285247c99824450d61d946d588f836d5720748136567f233d5f095f08578b0aa808e4917788d186f4250b1aa308ac222f1c86011127f1,0,0,0,0,0,0,0x10c86ed221ef6ed121ee7c2c751b03d1914f844d6f1a2237914e844c6f192236,0x6ef622136ef5221210c89173845f6f2c22499172845e6f2b22487c2b751a03d1,0,0,0,0xa030a4a,0x101c5cfe101b849e849d570581f16e805704219d0a2191736f2c52df4fe222491bf502ff91726f2b603152de4fe127f122481bf402fe,0,0,0,0,0x24b5056b27f1,0x5c930fb0639a5c920faf91df6f62534b5018227f033591de86f86f61534a5017227e1ea003345f0a2bc881861c618185694327f11c60,0,0x969e91226ef62213969d91216ef522128480771a0c5d84460b6b0c760406845f760729240f4d845e760629230f4c,0x6b7c0c5d668a04058f727b9e72dd6d4620638f717b9d72dc6d452062,0x98f17fbc96da884c96d788468845107791736f2c6b0f224991726f2b6b0e22488fc984b67679599326510c5d0cac72dd72dc,0,0,0,0x21440a31,0,0]
private def q42 : Array Nat := #[0xb631f31,0,0,0xc7027f2,0,0,0,0,0,0,0,0,0,0,0,0,0,0x66b658ca258803c872b150851d4303230322668c08b66a04698508b3008258eb4feb0c08095303086f8558ea4fea0c0709520307,0,0,0,0,0,0,0,0,0x89d0b6c08b608e9,0,0,0,0,0x51a304c053898dcd7663747d63162fd40da87cb698985c165a3028d426ee6fbe64fc5e5731ba2b1508e97e9c77f75571222f,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x88a0889f4f784dcf4dce2a2a97df547821368c06570a23c866ff03904d5a4d590b88727663e730a5860f697a1c970077860e69791c960076,0,0,0,0x912b7f2b3248221c912a7f2a32478b4279422c5f1c337be62f0390d97ed97be52f020f2a8de68de52c0e8c532e5a0c2e948c1cf202f6,0,0,0,0,0,0,0,0,0,0,0,0]
private def q43 : Array Nat := #[0,0x21ca2af71075,0,0,0,0,0,0,0,0,0x218b2af710a2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x578742b038f038e51581e1666ec59a2266050210acd033e705d50200acc033d668b08eb6b4869bb08e9015a5a2f0d4c5a2e0d4b,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x98b08af0b6b08eb,0,0,0,0,0,0x4f7f4f7e1e74910387857c18993b7fea90ff95688545867b4e32867a4e3196f48b9069b01ccd014f69af1ccc014e,0,0,0,0x90ff10da766398985dbe2a7c95647338510c1dca53388dcd63165ef92fd42bb70da8098b7cb678996450310e71025571222f,0,0,0,0x90cd1b9687c5575c678e09cb6a9c76b309c2960f8c9189ed50c32bd050c203df67d92dde7aae77ba22675571831b831a,0,0x9c709a5,0,0,0xa99011a,0xbd0099d,0,0,0,0,0,0,0x2cef01d52af7,0,0]
private def q44 : Array Nat := #[0,0,0x8e42af709c7,0,0x21ca10752af7,0,0,0,0,0,0,0,0,0x3331add2af7,0,0,0x10b40cfd2af7,0,0,0,0,0,0,0,0,0,0,0,0,0xa2a70068af278f268c656bd8af178f168c556bc69b72e712848033a093c,0,0,0,0,0,0x24c0570e570d287f668b093d78548af278f256bd8af178f156bc1be2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x964796b776d0960f7f620abc98e787ec73d926f698e687eb73d826f5621097f46a911dae97f36a90620e1dad0bbe02fa8f7e,0,0,0,0,0,0,0,0x7f6296b79647960f98e787ec73d926f698e687eb73d826f58f7e76d062100abc0bbe02fa97f46a911dae97f36a90620e1dad,0,0,0,0,0,0x2cef01d52af7,0,0,0,0,0x8e42af709c7,0,0xde409c7014a]
private def q45 : Array Nat := #[0,0,0,0,0,0,0xffa04912af7,0,0,0,0,0,0,0,0,0,0,0,0x5a385a377938636a5cce8f607b7a594520518f5f7b795944668a0a80,0,0,0,0,0,0,0,0x905384f87c6d214490527c6c8f607b7a6d3459458f5f7b796d33594403db74c6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x6302548f0d796301548e1ea00d780c607e6e7e6d74e20b6a1aa202f90e885c3950ba0f5608a803d75c3850b90f5508a703d6,0,0,0xe650300,0,0,0,0,0,0,0,0x552421e231a60b9c31a50b9b0c660b930b9208e503d508ed007398de72ef63bf5852260c0b6f002698dd72ee63be5851260b0b6e0025,0x60c92d8770d323f093b270d223ef98de5636095398dd56355353095208e572ef63bf5852260c0b6f72ee63be5e935851260b0b6e0361,0x1bc08e50921,0x8e40921007b,0x9977997682b7745727747456690427731c2166573315110298de98dd741727345d7b2a3958eb989e58ea4d980c0791e662772f354d791a370411732e67dc4d3f264b1af9732d67db63fd4d3e264a1af8890a6f9f08e55e6c50c82b2a1d8672ef63bf5852260c0b6f005c980572ee63be5851260b0b6e005b,0x96a8859f057a8785854580e0052096a29866872b8086988892968b46984730232a711c3400610f8708e294178e650e40956b,0x96ba85c3059e87a985578104053296a2873d8098988892ba8b58986b30352a831c46986e00730f8708e294178e650e40958f,0x6e8c522151b21e708e050de0215993fc889862e42fa299728d4857b4247221900d2382cd213493cf8ead8b4d807064470e880b28940d58eb940c58ea715853491d2e1d9901b798b599c28756940f87550a00943b846009ed043b2396707895078ee058e02877036097cd94918f548bfd0f2f03b98c050eb0559832822256092167348cf58a1c75d365d45cd452ea299209f7972f928b8bb98a094d641a220b9409e40027569950e70404569850e60403,0x4fa455f755f609131bff699350041c9d8614834452db1f9920161cc74e60832b4fd7002c699122f803c0007991bc559d559c,0x97b08fd00ff,0x50758b715e798a2d685b861f6989699152e41fa252d968134fe04cf5030f6c5019c46c464d051f991c8a19c3031f1d34006e,0x653b62472f052ab1303e203451c56d2c52f85b38313450111ccf6c7897f473d963e3586426f61bc80b8197f373d863e2586326f50b80,0x9120958005d,0x5552221065f60dd365f50dd265785a9b0db865775a9a0db7032559e70d0459e60d0309110c5e08b600ff26541af90b9326531af80b92,0x647c647b992758fc0c198d210cfc58d90bf658d84d7d0bf5627659e22f3426a06406009a002c00ff63e358640b81007763e258630b800076,0x97f48d4d73d926f697f38d4c73d826f51c4e7fd7729e81b27fc3729d646932e025ba55a3226101118baf7d9630b397488bae7d9530b2,0x601754b3601654b25ffb549751c21e80687751c11e7f5699569809b5040380e16b4b8b75567e50cc1037099b03e962cb5d19567d50cb4edc1036099a03e850701d2e80876d3150154e2f1cd31aed8f4161d04de10f3b61cf5e3955b752d54de00f3a08d4668c0062948792a150001cbe4fff1cbd5e1f559d4feb00fe60d35e1e5b21559c4fea0e3e08b9030700fd]
private def q46 : Array Nat := #[0x82266b55822596498624807286238071812a6d3b812998da0f5b8327804e6c56697d03028326804d697c030185f2831002eb010585f1830f02ea0104982f8c830c5e08b600290028971494178e658bd47d8e72cc6fcf0e400baf,0x65db65da4f000d8a5a5c5a5b0d785a2f10375a2e4edc10360d4b64de4df30c7d64cc4df20c7c50f34e1a1db11ad850f24e191db01ad761d05c1e4de10f3b649f61cf5c1d4de00f3a50eb1da963e3011063e24d23010f673858640b8100fe58634d110b8000fd50c71d8563bf0b6f63be60d35b210e3e0b6e002e,0x602954c5602854c4880168a585270502576751b5882984a551b41e7251b850eb1da96d6d4ddb1a996d6c5ef75a2f5687539309a45ef65a2e5686539209a36a11842303fe86fb52d86a5c57695c30559d4feb4df30f4d649f5e395c2f559c52d54fea4df20f4c6c4c7c9277af64a15e3b5958261663e3586455794fc70b81089602e4011063e2586355784fc60b80089502e3010f,0x96b4963390818244105c96758e5f0e3a989a904589a01020097b95258f7381360f4e985b91b60f9008eb94178e650e400111,0x10750efb0073,0xfad0f8d,0x50705150073,0x107500730efb,0x215510752b75,0x2b7521551075,0x2b7521551075,0x10752b752155,0x10752b752155,0x2b7521551075,0x7c7d107709e483fc7df96b4583fb7df86b4477f48bee890c86cc8bed890b86cb,0xd6e107508e5,0x107757b057af78e7687e687d7a978ebe81237b294fc78ebd81227b284fc6,0x21ca2af71075,0xf8d1c450e64,0x1efa10750e8a,0x107524ac1cc3,0x10750ab103bb,0x2e721bc71075,0x2c8c10751f93,0x10752af721ca,0,0,0,0xdab0d2e,0,0,0,0xd5908ac0e7d,0,0,0,0x577a57797f6b0d6b64e086cc6b452af886cb6b4464de77f483fc5a5c83fb5a5b,0x73a052371ef58b54605c572f2d1a23ed740a625b2f190d6b5a9e51c21e805de12a9f79162c32884a53a92a362067687859cf268d19f698f1624f5d7e2a3c78fb1b37766755fd22bb5bb5287365175ac131d5277f8cb5734a0c909359703a2357982093587039235697978be2668c74eb89064e2c932589a773db098251544e331e121af173fd6b45271a86cb73fc6b4427191e61,0x74390d6b048082256a11050c75ca5d2c29005d2b28ff812909ae6b456b44668c69a066a34fc702e452a84fc602e3,0xd6b2ecc00ff,0,0xdab110c,0,0,0,0,0xdab04d008fe,0,0,0,0,0x98f098ef661a6619731359f926300d16731259f8262f0d1508ae7b017a94,0,0xb1d057d0e7d,0,0,0,0,0xb2f2af71c33,0xb2f0d6b218b,0x3bb1bc7218b,0x2e7209ae218b,0x2ecc1d2f0b2f,0,0x30e8218b0ab1,0,0,0,0,0,0x2d1c218b0e7d,0,0,0,0,0x218b04900c27,0,0,0,0]
private def q47 : Array Nat := #[0x2af71fff0efb,0xd6b08e20efb,0xf9f09ae1d2f,0x4e10f9c091b,0,0,0,0,0,0x57c257c17fd70da1655e86cc6b452b7686cb6b44655c77f3840e5ab6840d5ab5,0x2b751c330ab1,0x2f382b750415,0x996699548df30dce936489e609c199278d600d3b98c70da1935289d409af8d4e0d294d238d210cfc4d11932589a70982002e,0x30341c330e7d,0x74380da1822475ca5d6229365d6129350492812809e46b456b446a23668b05786a0c66d94fc702e452a84fc602e3,0xda12f3800ff,0,0xb1d0e7d057d,0,0,0,0xb316b456b4486cc844486cb844377f27e2a8f218ba67afc8f208ba57afb,0,0,0,0x2f5c08e30efb,0,0x2cb910750c25,0x2cb910750c25,0xdab0d2e,0x10752cb90c25,0x2cb910750c25,0x738a905c905b1075739480db66e019fd80da66df19fc7b712e8e7b702e8d,0xda40dab042d04720d044d980d03622a4d3f62294d3e75bf61d0594e0c6b005c75be61cf5d19594d0c6a005b,0x87ab10ce993c998185598d2d91e298978dcc748327a089068ce20cbd983b,0x21ca2af71075,0x10750e6401bc,0x10750f5108fd,0x10760a9d0e9f,0x107524ac1cc3,0x1075035c04ff,0x10750de40029,0x107509250415,0x2c8c10751f93,0x2e7210751bc7,0x21ca10752af7,0x11100fca,0x4ff1075035c,0x2cef21ca0e7d,0xda42cf063647f3e63668684673a6739808169c25c78594e808069c15c77594d,0x10ce2cef0117,0x1f422cef0412,0x2cef1e580e64,0x2cef0d421cc3,0x2cef2fb603bb,0x2cef21ca0e7d,0x2cef10121f93,0x1bc72cef096d,0x2cef01d52af7,0x2af71fff0efb,0xe64005d0efb,0xe8a1d2f0efb,0xda403fe1cc3,0x10ce2fb60029,0xda31f9309c7,0xdcc10cd03a4,0x2b750e9a1cc3,0x2b750ef60029,0xeac30221add,0xef60eac1f93,0x30340f870073,0x1add1d53056b,0x30221d5309c7,0x1bc704811d53,0x57d30222af7,0x2af71fff0efb,0x4ff1c332011,0x7f4c7ad87ad777ba0e7f8f0f890c836c80e4670d8f0e890b836b80e3670c,0,0]
private def q48 : Array Nat := #[0,0x43600630412,0x10602af70103,0x10606ef95aed27ab855705327330825d87a9714d677e932656b7517123751e2f6aa378736aa22e181b3789a84d3919f709838f20,0x10600d9f0458,0x2e7201170e8a,0,0x30e803fe0d9f,0,0,0x43609c70115,0,0,0x2d2e0d9f0e7d,0,0,0x998d0cc028f50d1d03dc8cdc2c081a98825e5ef75ef61d36677e4fd4534e7e9c51541bdb681b681a50166fb76c4509435b7d283b5e0c,0,0x436018c096d,0,0xd9f10122af7,0x7f5063785c9c63765c9b08e47d858ed08ba67b4d59728ecf8ba57b4c5971,0x4360ef60d9f,0,0x73d926f673d826f50ab17b9697f497f36960860f697a1c97860e69791c96,0,0,0xfca011603fe,0,0xcbd0b82018d,0x601760164fa91c670d6a09b609b5567e551f099b567d551e099a50154e4a1cd31b08047151020f17041f51010f16041e0364,0xe8a1d2f0efb,0x2e72089b0efb,0,0,0,0,0xf400b70,0,0x71bd24da71bc24d973d926f673d826f597f497f304eb053a979a724d256a0d289799724c25690d27007569600b94225b225a,0,0x60836082887f76fb65793237824356b409d187d9824256b309d0932689a867941ab17b4c67932e692b751ab057ad4dde246b1a9c847d,0xdcc2b750520,0x2b750ef60029,0x2b751b4909c7,0x60c260c160b060af608360826070605e57b00acd603157af0acc6889574457435705570456f30a1056f20a0f56e109fe56e009fd810456b409d156b309d05ee55ee456474e1f86c0809866f786ac6d0260724df35eb74df250811d3f606083846992806b66ca50141cd20073839498878dc57e290da0603355f7011055f6010f805966b868a5577424320c2679445eb956495e6709025e660901668b00344cf219b04e23,0x52000730e7d,0x1bdc900a0c7b2cb6232f26a80da078f2733778f12653714f1cd20f96812322e291e781227ad377a9752a558652ec2244646358f669600bca6f74,0x6647608366466364608276fb510d1dcb92e584f70f94608a2d48932689a870196aa609838af30ace6d347df86d33311560f62db47ac90ef68bee02e48bed52a802e3,0x2fd02e9005e,0x7fe860837fe7608296559963993251b896b3951475ca76fb8cd856b4293609d18cd756b351b5293509d094f58d42867f93268fb489a862242ee20983539353926fba63ea30a88355789c7ac9974a8c407dfa83096c4a58ac0bc983086c4958ab0bc8,0x68ea68e9810481aa1af981a94f001af8809801aa4df31a8d676f4df21a8c670255f422b2668b809c671f0110809b671e010f,0x89b033808e902e5,0x5320ef60a03,0xab123051b49,0x68a76ce67e0a63ea5e0a03288c12830958ac4fd98c1183086c4958ab4fd8,0x1b490f1a03fe,0x4322c440b82,0,0x434291a1d53,0,0,0xbca0338,0x65d790f6688926d42fc485531bea2d11606d8c0c0be793e2254887a50f948f1e6c860ef94ddd0343943e8eb0591b5774972f8bb90b94642a,0,0x45809c7005f,0x103c04580dcc,0,0,0,0xbee034a,0,0x96cc901e0ff993e38a650a4097bf96968fe80fc34da193ad8a2f0a0a960f8f618c1c0f3c0bf74d6b932689a809830b700088,0,0x2af71fff0efb,0x29aa08e40efb,0x302209580efb,0,0xab17b9673d926f673d826f597f497f36960860f697a1c97860e69791c96,0]
private def q49 : Array Nat := #[0,0x1a3b03680ef8,0x7a362d537a352d527ca289ff6ef6221389fe70786ef52212845f845e6fb9591558b0506c1d2a8a1c5c1f4df428dd1ab20e7e03620361,0x2b750a5708e3,0,0x43401e60e7d,0xefd2af80eec,0x7f6f906590640efd8444825e7b9e8443825d7b9d77f089c0681b89bf681a,0x2fb61c330efb,0x103a1f300efb,0,0,0x47d0114096d,0,0,0x47d0ab1057d,0x3a41012014c,0x10cb2b750114,0x302204ff2b75,0x547821365eb710cb7a232f26577e243c87b9855e6deb053955f768a155f61bbe09136bd05f0d2bcb6f4a5962262065793237813587d981340c29677d936e89cc5e464ddb2b041a9909a7909a,0x56b0eac0a98,0x3022014d0ef6,0x10cb0ace1e73,0xab110cb2128,0x3022057d2af7,0x57d1e731a3b,0x30341e730925,0,0xa9831c01d53,0,0,0xab11012014a,0,0x56b31e42af7,0x14a31e40f1c,0x7f98748b511263025fd857cb0ae863015fd757ca952d8d295c392edf26390f567bc1731b5c380f555ed8014a65290070614a58532e082511,0,0,0x2af71fff0efb,0x7c917c900ae07e2b0efd8f728810690e8f71690d8ba6816b6af48ba5816a6af3,0x4ff0b1d0efb,0,0x912b912a0b1d7bcc7be62f037be52f026960860f697a1c97860e69791c96,0,0,0x4130b1d014c,0,0xb1d24491a3b,0xb1d057d0e7d,0x2f5c014c2b75,0x56e7827b635d4f7f4f7e566181822c2e81f46fe262335de04e3210fd62325ddf51644e3158bb2de753064d421fc41a00030a014f7def,0x7a0163062fc47f587f5724bf24be052f77db70e5240204f777da70e4240104f6014c0b8f4d0419c274d608bb758928a602f6758828a502f5,0x60ba70c751741e325b93513c1dfa887f855505305eb961e79779908387a7847d6ac1502d1ceb0458552121df957592b788cd7e5c63925c8155f70f9e0bd2995b7e5b63915eb75c8055f60f9d0bd191796b6667d0621e51231de14ddb1a99867b867a,0x370014b0e7d,0x10752b752155,0x2b7521551075,0x2b7510752155,0x5ee55ee410c710c654c5209054c4208f016f55e550d5090203f255e450d4090103f15fb92c770304619e2e5c58e525a30472,0x10750ef61e73,0x10753022089a,0x30221e970925,0x1c3303731e97,0,0,0x521549a0b1f6e05786c52105497520f642c592a560050e7642a592955ff50e6,0,0,0,0x990299016b5104e8731c2639731b263865a832660520597e515355e25f0d2bcb036f82e567e55be81b0202f682e467e452cc1b0102f5,0x52000730e7d,0x51e04a50e7d,0x2cef103a005f,0x82de81ac10c86b842cf06b83740297d3903a97bf8c1c786c86f986f8781f9732967c7af5642c84716f3e592a560084706f3d642a592955ff,0x100033302e8,0x2af71fff0efb,0x2ecc1b490efb,0xe160aaa0179,0x6ec75dba576c29e4241b09c98cb48309594e4fd98cb38308594d52cc4fd8,0x105e0dcc0413,0x2d1d0d22]
private def q50 : Array Nat := #[0x29aa1b490e7d,0x1b4909c72b75,0xa5704810e7d,0x14803310330,0,0x2af71fff0efb,0x105e1f030efb,0,0x99838d476bf49312912c996e8b79996d99398d2a7ffb5ada570e5ad9570d764c997295885bbc59d5650259d401126504860f619a860e61995bba,0,0x101204130113,0,0,0x2b7510752155,0x85a063aa30688e515f462c04887881047ebf31db1012872c87f184528098666733255ee72ba58ea2047f84372e93044e670d80e31a29,0,0x549a5d624f37627a5d614f366cdc4eaf5351786c0e7f5600500f55ff500e,0x2cb90c6c1f93,0x10bf0463,0x321a2cb9014a,0x553321f17fd67fd56e9152011ebf80db66e080da66df6ae00c6c8ccf8cce,0x999b60b0999a60af5ae85a4c270a73fd577a73fc1e6e70d2622629d97376635356f326930a10737556f226920a0f09876cd6014a572223e0,0x24ac014a291a,0xb6421cb,0x2cef21550efb,0x2cef21550efb,0x2cef0c902011,0x2cef21ca0e7d,0x9870410291a,0x218b0c902b75,0,0x95402e50efb,0,0x273596e085c38224059e968690e410bf321b9805994f873d812898b4947b98a08ad80ab301030fb308e18f1195d0925e2000,0,0x2a7184a3047e96e098fb2ecd882782488ad80ab3956b813a98b40fb3949f8e380e139866011508e18f23987c9552925e2012,0,0x10750ace02e5,0,0,0,0x824782239365813993538bd5812709c29541850b04e6806b011490671cc48059010209839715951d87152156003490552144,0x1e73098302e5,0x1e73098302e5,0x30bb2af703bb,0x240b0c30,0xd230f5d,0x291a01e130bb,0x101230bb09c2,0x20e030bb09c7,0x30bb1a3b0bad,0x96d30bb1f93,0x101230bb09c2,0x101101d30e81,0x1109099e0bca,0x549f51fb0dea605880dc5c785c77101a543a20f79389809358eb809258ea84275e1455bf2ad22eb8226a90192931307e005d66b330a1977e66b2,0x824382427f7d65c065bf103d6794597b6793597a51b11e6f7eaa58532511,0x2fb66fd356782336999473968d075df42ab25cdc299a9791723b25589790723a255793d98a0163e430a2811166fb1a18811066fa1a170bad,0x51c2b75291a,0xd421110,0x3bb09d409c2,0xcf509d40bad,0xf400a0c013f,0x1efb0a14,0x29aa0a2e0bad,0xa3329aa1f93,0xa2e048e2af7,0xad40e130e69,0xa400a330e66,0x41030341fff,0xf5d0ced,0x315d2b75057d,0x107b0ac203cc,0xa98315d1cc3,0x107c03e6092b,0xab1315d1f93,0x4ff315d2af7,0x56b318a2b75,0x2b7521ca0c6c,0xc6c01110bad]
private def q51 : Array Nat := #[0x7f4c8c3f80e48c3e80e377ac0baf8bdc809c7da8670d8bdb809b7da7670c,0x21ca0b1d1060,0x2cef0d421cc3,0x1efa2cef0bad,0xc4003910e81,0x60b25dbe2d702a7c60ba2d78852e68e11bfe852d7cfc68e030191bfd614b55cc2e09228a82046d4f206c82036d4e206b6991014a6fab02f7,0x2af71d530c19,0xe661fff0c3d,0x553721f565db601765da60165a760d9351b41e7265c05a5c65bf5a5b0d7851111dcf597b0c9864de597a0c9780e150b71d750c7d099b51a34edc0c7c099a04c050701d2e8087678f63e3587f4de163e25e39587e53894de00b9b668c00625864559d4fc70b8102e400fe63c75863559c52a84fc60b8008b902e300fd,0x51a304c06baf79ab659b6b0d93c190858a708011743810600a4b66c793cf657963933237305153894e1f9529786773966511622f5668512231cf2eed23261de06af550050322013c697894878f41720155c622840f1c08b6979b8bef8a096c8a6ac868be622b2ee90bca09e4,0,0x2c8c2b750062,0x27c40dbb,0x7d2433358b830b5e94049403774a2a6793d393b28a0d706c09e826df92a670d323f087c770d268a161ab5bde23ef1bbe0efb97d58c0e726d6b65668b5e6c2b2a0be95e5652bc2b141f7a955a813570825b8e239f1d810eab955981347081615a239e1d800eaa,0x90991074953493de82b68b158a06817209e197bf8c1c0bf70ace796f6e382c8c2155915688c2089d014d979b8bef0bca8428,0xace8b048b03813e7967813d79667b0077a9092789f6806666b389f5806566b2,0xcf60c2f,0,0,0xde40c190073,0,0,0,0x321a0bad1b49,0xae0321a0986,0xa9c321a0b1d,0,0x7f807b801e78962b2cc5104a0d7a9347906e51ab0c0f70fa6b451e626b448fc172ea6c448f9864a2236275e4559e60dd60dc0895,0,0x582368a97f676e8651612f3a5a385a376ff95fd664b8038b5a600e8b25eb87d974d34ddd1a9b2c6d309b235a0a5b500f500e,0,0x24490bc7,0,0x5a842742989e5ca2296087a860842d4285566d2c8135644f813468a1644e2b751bbe4e2f1aed860f697a589a1c970bb7860e697958991c960bb6,0x8248648e5ee55c0c0f29648d5ee45c0b56470f280c4609648804813a679986ab6d018071647c5918647b5eb759170c3451c51e83644f58eb644e61875ea558ea56230c0709401fa4842669921fa366ca50b61d7401158393036e58d955f70bf6643c58d855f652cc50054d230ed70bf509130322687c66b8804d5e6758c74fd90be402f6642a5e6658c64fd84d110be302f5668b4cf119af00285e555b7c589a55d30e990bb702e463fd5e545b7b589955d252a80e980bb608ef02e3002e,0x87f3824484390414999698df991890f08d0989a010cb0ce4097b8c9181360c6c955e91b68caf0c8a08eb97148bd40baf0111,0,0xb1d0c19014d,0x5ec9851004eb04ea6a436461095364605bcc0ee909525600091d5e9355ff091c871a0bc0613653384da10bbf688d63f5500f032c63f461005b60500e4d6b0e7d032b55790b8a089602f65e0c557852cc0b89089502f50088,0xd3e0c2f,0xc1c960f513f1dfd8969867b6593867a6592612c566a4d072dea232819c50ac68f610f3c863369b0593c1ccd0c5969af593b1ccc0c58,0x2cef01d52af7,0x110a014a2af7,0x2193991810868caf730e0c8a244a7f6095c47bab6b485a2f5a2e0d4b77ba55a9226798105ef8831b23579820831a19cf,0x33302e80100,0x82b327305f0a1e731c3c5421816f0d3e25eb0bf95de12a9f281e895191ed68712b181a9b6fc92dc08174500f8173500e032b,0x73d926f673d826f565936592089a7e6873285948260697f4593c97f3593b,0x1e730b950112,0,0xbaf09860e81,0xfb70dbb,0,0x8e50b970303,0xd5d017a03a5,0,0,0x6b9d65a565a45a4099866d38990392798ae163032fc10abc68226a5d92558cbe8abd62df2f9d0c990a980c6264a8547c0c614d3d19fb8ce777f30cc24ddb7d9750b103ce50b003cd7b807202232769754ddc1a9a6c444fca1c88831c7d7371f46f515579089660dc5b3355780e500895,0xf930c9b,0,0x103a0d810b95,0x2cef1e580e64,0x30222cef0103,0xeac2af71d2f,0x2fb61b490eac,0x7f357c917c9077a80f3c09c98f728c7e8324806666b38f718c7d8323806566b2,0x1b4909c72b75,0,0xc280c1c0469,0x4ff0ace0eac,0,0xde401120ee9,0x3a501140ee9,0,0x52f01140148,0,0x1e970f842b75,0x2b752200102d,0,0x1add2815102d,0x93f58b4f0b2a93bf8ae3828e0abe80e881fe0a4980b2928d008d9257098c01d9867c8352032d9218892108fc8610831c02f7]
private def q52 : Array Nat := #[0x4ff315d2af7,0x10ea0a380c28,0x220003a5315d,0x2b750de41e73,0x1add0c6d02f8,0x2b750f3c1efa,0x4e8032e0d42,0,0x1ade051e0bf0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x4edc51fe051b51fd051a09df87264de18725543d4de008af014a6a016a00,0,0,0,0,0,0,0,0x4edc51fe051b51fd051a09df87264de18725543d4de008af014a6a016a00,0,0,0,0,0,0,0,0,0,0x4e6098709c2,0,0,0,0,0,0,0,0x9632963129fb04e750be1d7c75d128ee75d028ed08ed1c9b012571fe1d95935a89c1914f6f1a223702e40110914e6f19223602e3010f,0x68a40ab476de2d5060090a9979cb5d3f2fb821847f9e733e57b731637329678651ba4df34df25b82011d1c91668f668e27df,0,0,0,0,0,0,0x51c09870a2e]
private def q53 : Array Nat := #[0x52e09860a40,0,0,0x9632963129fb935a50be1d7c1d9504e789c175d128ee75d028ed08ed1c9b012571fe914f6f1a223702e40110914e6f19223602e3010f,0x1bfd554e220c800c3329800b62f833281bc796e263342ff28cea8ce95cfe8fda62350f5e55ea011d501a767d646158a30bc09415646058a227df0bbf,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x3370bca,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x98603a2090e,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x4e6098609b0,0,0,0]
private def q54 : Array Nat := #[0,0,0,0,0,0,0,0x509050821851d767ba9799d63bf6017799c63be6016585a1cdd09a8098c012509825852567e0b6f099b5851567d0b6e099a,0,0,0,0x7c7f65c07c7e65bf76cf04e6597b0c98597a0c9787d863e363e284030062099e098258640b8100fe58630b8000fd,0xf7a0f79099e63e30b9c63e20b9b585825160b7303ed5b2e27ec0309914f6f1a586422371f790b81914e6f19586322361f780b80,0x10642eba106373ff0abf7229710963e325467228710863e22545089c2513099e0982971c586419ac0b81971b586319ab0b80,0,0,0,0,0,0,0x667466736370302e65966da2317193c559ba0cd793c459b90cd66ae856b651314fa523741def1c6370552372705423711fb6543b0309,0,0,0,0x2215059905981d7509f07c27098279d363e3608379d263e26082587e1cee099e017f586456b40b8109d1586356b30b8009d0,0x2215059905981d7509f07c27098279d363e3608356b409d179d263e26082587e56b309d01cee099e017f58640b8158630b80,0,0,0,0x7cb565f67cb465f559e70d0459e60d0387fc051c77050982644f644e8415006109d4589a0bb700fe58990bb600fd,0xa2e010309d4,0x70d979258243555e8242555d1fff6794512f1ab1044c6793512e1ab0044b,0x743510d02f2610cf0b2b098272957109644f25b272947108644e25b1089b251309d49752589a19ac0bb79751589919ab0bb6,0x882288216afd1e1a6afc1e197914052e86a886a76fc3007369ef1d0c69ee1d0b,0x8d3b8d3a27c4887e7457745693250982598e644f644e2f2620110eac91736f2c589a22491fc10bb791726f2b589922481fc00bb6,0x74350b2b10d010cf098272957109644f25b272947108644e2f2625b1089b251309d49752589a19ac0bb79751589919ab0bb6,0,0,0x70d882af555e82ae555d792467ca512f1ae7044c67c9512e1ae6044b1f93,0,0,0,0x1105624562445c3b28f9964460b9964360b80f94659678aa75da56cf28f709ec78a975d956ce2bc628f609eb6fb569734e461b041fff,0x8e30a2e005f,0,0x9b40a9c005d,0,0,0,0x666b0e24666a0559888c6f051c385af55af41c2521075ab666195ab54f10885d050354500dc15aa3544f0dc05482518e658a6029044c65896028044b215c84be6b1d68a459f959f81d7459d54eef0cf2653859d44eee0cf153ac206a83e68d69650c59a84e200cc5650b59a70cc44db01a6e655e644f58eb4df3013d644e58ea4df2863a668b6c4e589a557950210bb7089601105899557850200bb60895010f,0xac209200103,0x7f8297d28c0b72bb97a38c3f7295644f25b297a28c3e7294644e25b1089b948c8f4f9752589a0bb7975158990bb6,0,0,0,0x5567526a556652690586554e220c662c5dbc10d9662b63645dbb10d854df8224885d5a02515c0d1f04795a015422515b0d1e0478682960b960b858120b2f5c785c774f6c0f9484be81285f7456cf09ec56ce09eb01034e294e284fff1cbd60dd558b52df4fe208a8014660dc5e305b33558a52de4fe10e5008a70145,0,0x60b758232d7524e188780dbd2fb90a62969a90228452042d80de54cf218d94ac86a55f9f8ac10cdc0a9c1aac80840cc65393515353925152915688c2839f927d5eea2ba809a00343005f8b1851b8,0x21f652151ed3661a5ab666195ab50dd2551921d75de010fd5ddf578b54cd10fc0aa8547b213963025d7463015d73109051c21e806b1159f90d16655c629e59f80d151df26b1351211ddf01646ac053f820b6940562335f095c3956d8515309f562325f085c38515209f4046f5374203251321df0615a5bde0efb50551d134d3b19f950121cd055564df422141ab26485500f032c64845338500e032b6692005f6c8b8a246f1259a94fc826671c86558b0bd208a85e30558a0bd108a7,0xa0e0ad100ff,0xa0d0ae30111,0,0,0,0x73ff7fee99166593659298e78d8373d926f698e68d8273d826f58cad9093089a952e97f4593c0c5997f3593b0c58,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def q55 : Array Nat := #[0,0x28ea83ed1d3395027886648e2ba38f0e7885648d2ba2587d0987505a8edb758b1a500b68892758c70be4892658c60be3,0,0,0x1c3309dc,0,0x4dde1a9c990e8c9c98d5933e72dd703a25fa98d472dc703925f988af7faa667d60951d30667c6094846e5e252ae356bd09da56bc09d9,0,0x82dc82db71796809528e1b266808528d1b25795908b655e922a7035153ff53fe,0x82e75ab1276f555e2c3c0e365b18555d2c3b0e35625b2f1993be8188749788466b0f1e2c88456b0e1e2b0986089b8a6d512f044c512e044b,0,0x2e2c868461be61bd0f04668b63e8586951cd30a625271e8b099791736f2c5b9722491cdf0eb491726f2b5b9622481cde0eb3,0,0,0,0,0,0,0,0,0,0,0xb59014008ae,0,0,0,0x7179795987ec4f1387eb4f12568b23496a914dfc1dae6a904dfb1dad0986,0,0,0,0,0,0x218b1a3b0415,0,0,0x795982ee6f084f7f82ed6f074f7e84686dbb67f74e321b1484676dba67f64e311b13089d098508ac014f014e,0,0,0x5ad0fc3,0,0,0,0,0x3330bcd08eb,0,0,0,0,0,0,0,0,0,0x853176cf79ca65d22ce70a8579c965d12ce60a840987011486f30b6889c959690f7a0c8602f689c859680f790c8502f5,0,0,0xace08af0e9e,0x55674f7f4f7e1e745e5b4dde2b191a9c78d18823849f541a4e324e3191e2890655df6c70867b69b0670d1ccd014f867a69af1ccc014e,0,0x27250b2e65d21bad0aa965d12fad1bac0aa808b50b68251103f3914f6f1a596922370c8609b6914e6f1959682eba22360c8509b5,0x9350630224530aa9934f63012cc224520aa8236a0986089a0b6870435c39236019ac0f5609b670425c38235f19ab0f5509b5,0,0,0xcbe110c,0x85c177177a5a66502d770aa97a59664f2d760aa8873b8a1159c3100a0ce08a1059c210090cdf0986014a0b68032c032b,0,0xc1708ed02fa,0,0x7a6c2d891e747a6b2d88987595d298218f7b8a1a8f7a8a195e5a4ddd2b181a9b949e8f2277d3648558b5558b0bd2648458b4558a0bd1,0xabb906d8daf7f600aba67b25c3128ef7f7e50e77e6d7baf50e6318a2ecc09c76c446a816a9b011a60dd60dc5b330e50,0x57d1e731a3b,0xb51279166501bf50b15664f30191bf40b14043b59c30ce00a2259c22f260cdf0a2108fd0b68252391736f2c224991726f2b2248,0xcc009960330,0x997f998e69565a5c1e741c730d7969551c720b266a4f7b1a818f818e5f475b3b2af088cd64df536f502a03477ac5536e50292de20346,0,0,0x2f9d05576334220f0ccf96dd7fcd32ea96dc7fcc32e958cc0a9c95d21db18d44763429518d437633295084652f1255994d390905032c,0,0,0]
private def q56 : Array Nat := #[0,0xf841a3b0f57,0,0x59a199806662997f666158097b6620034d92790d73405f4859cc265d0ce9790c733f5f4759cb265c0ce8089d5b7028b25143894255d3,0xde10f57,0,0,0x4dd174b50ad1931a86ba695686b9695553e2568d234b09dd644857cd727b69dd1cfa69dc2d011cf9098550ce818f65c9818e716b595624880c73,0,0,0,0x57cd248b1bd387fe716c551687fd716b551556c32381730c6b1a540131a820bf6a7f1d9c73e16a7e56741d9b08af09845c8a51775c895176,0,0,0,0,0,0,0,0,0,0,0,0,0,0x555a22186650664f82b3523151731e3160b95de05ab610fd60b85ddf5ab510fc2159632657c2632557c151c51e8351571e151e4a4ee8655c578b68a88104816f53fa513c20b81dfa67b2995d59c356cf0ce009ec59c256ce0cdf09eb4dde1a9c014a4df61ab48d3c763e6a89655e5f0956995f085698809886b5837069cf0073668a4ff81fa9032f97928bdd7eae59a926670bb863fe500f032c500e032b,0,0x60cb60ca58240b41889b6efa6c06551921d74f7f4f7e82b363025a5c63015a5b0d7851b504d28463816f6db667ce4e861b445f7e5f7d64de014a53930f5653920f55861364854e326484615a5bde53384e310efb831f697e02fa558b500f0bd208a8032c5e30558a500e0bd108a7032b,0x709f7a5a57cb2d770ae87a5957ca2d760ae70aa92cc20aa801878a115fd88a105fd71ca6007d8ede09108bf2089a19ac19ab,0,0x30220f4e1a3b,0x95808ae0174,0,0,0,0,0x60704f291be765c94f250ae865c85d22547c4f24103f0ae7547821365fd857325fd757310a4e4e8b50b10c7403ce61fc50b00c7303cd64976164649661635bf00f0d01a8534b534a558b501808a85e30558a501708a7,0,0,0,0,0x6f0c5df52ab365fd32bb633454b8217690e6749664977a11749564965bf02d2e0f0d977b95d25ab0276e1d455aa527638fd5534b81cd534a1f0c66a8570c7aef624a2f0872637b8666e35f4b0eb50be58c9983f37f6a716c68c658be558b32871be30bdb08a803358c9883f27f6976c36e1d68c55e3058bd3286213a1be20bda0334,0x10b61ade0d6d,0,0,0,0,0,0,0,0x7285036d8bf77e2661be5b9731430eb48bf67e2561bd5b9631420eb31ca6011f8f8009b28bf1089919ac0e75308e19ab0e74,0xb520ad00103,0x10c40da8,0xa9b03fc08e4,0,0,0,0xc130b6d0e9a,0,0,0,0,0,0,0,0,0,0,0,0x637d23c87c0a7c0978f278f17470010378862ba30e1278852ba20e1161bb728822440e9a8927860f697a1c970adf8926860e69791c960ade,0x74037bad648e648d2b63860f697a58c71c970be4860e697958c61c960be3,0x5db47c0a7c095db2909b622a909a6229796861be24da61bd24d9089b0ef692c9860f697a5b971c970eb40adf860e69795b961c960eb30ade,0x920c729525b2920b729425b17b9c710701150eac97526fa122be97516fa022bd,0,0,0,0xe370ccf96dd96dc63943052555623a022148d447fcd763432ea29518d437fcc763332e9295020c9646231208c3e7a7d500e30c42b63,0x555722155ff92cb70bb97a3672952d5325b27a3572942d5225b1644c310a0cad7ec0735c091d040d68a11bbe091c040c975289ff975189fe1075,0,0x7bd27107935073d926f6934f73d826f501140f4e97f47043236097f37042235f]
private def q57 : Array Nat := #[0x7c2a745c6650664f867b867a2cb969b059c31ccd0ce069af59c21ccc0cdf,0,0x7437663e663d7c1787bf599f0cbc87be599e0cbb6a521d6f6a512b631d6e,0x302f7a5a2d7790647a592d766b488a1157cb2a200f830ae88a1077025c6557ca2a1f0f820ae7089a7b7d331100285c4329015fd85fd72eba,0xd010f5002f7,0xd000f86032d,0x106102f90c25,0x636e636d5d6a10870dae548f548e51b504d24de462725c6f0f8c5c6e0f8b539350ba03d750b903d608de5e9c08dd6689032f,0,0x8e5f0e3a963390818244105c989a96b4985b9675904589a01020097b95258f7381360f4e91b60f9008eb94178e650e400111,0,0x7f8297c08f4e86a8729525b28f4d86a7729425b10b6d02fb754494cb97527aea69ef1d0c97517ae969ee1d0b,0,0x960f9904909287ec73d926f6909187eb73d826f575e60b6d7fee02fa97f47b8c6a911dae97f37b8b6a901dad,0,0x7c8287ec5d5087eb5d4f08b575e6568a234809a56a9161eb1dae6a9061ea1dad,0,0x4f7f4f7e79b04f141bd29387242668ea4e3268e94e3191e1890577b98a5191df77d26f625e67227f014f91de77d16f615e66227e014e,0x96338011995e9122884673eb27089121884573ea2707764098187bd46b0f1e2c98177bd36b0e1e2b0b6c0330,0,0x10392fc00a852fbf0a846b75678d03e1567520510992567420500991739866de584f250d08ed668a74c574c327e0253d74c227df253c,0,0x8a5c24269380793c5e5a4fc32b181c81867f835577fa69b4668a783f8a50817478f255c123338a4f817378f155c02332,0x105d0aa90aa867b16b755699206309b65698206209b566dd7305668a4fca1c88011c74c5585425120405011a74c327e074c227df,0,0,0x89d0b6b7b3e08ab8c0086ba7e387b0569dd534b50181cfa03358bff86b97e377b0469dc534a50171cf90334,0,0x2d2e014a319c,0,0x761c97527295534b25b297517294534a25b10b6b7cb858a6256450185017,0,0,0x1add315d0bad,0x7cb8886a7fe86ab5548f1dd288697fe76ab4548e1dd108af0b6a08e18cd87c1350ba03d78cd77c1250b903d6,0x9e8098c,0x93f58b4f0b2a93bf8ae3828e0abe80e881fe0a4980b2928d008d9257098c01d9867c8352032d9218892108fc8610831c02f7,0x5a9d96448858964388575abe21f76ad2855a656e52df75d96b1752de28f61e340b6c032f971c72294fe2254602ff971b72284fe1254502fe,0,0xa9b098f,0x5efc2bba8d7b548f548e93257b2297f5932393224fc31c8189a7783f7004681b627250ba27f2232103d77003681a627150b9232003d6,0x5df1110e23eb6596737888575abe106120c17ec1534b6b17688f623b534a1e340d3008fc0bd397527295501825b2033597517294501725b10334,0x9a00ae3,0x56b24b527f1,0x1add103f27f1,0x6bc054db24c358046956572925cd1c730a466955572825cc58736b1b591225d0607a0d0d607922ab0b6b4d5d1a1b818f0350818e034f,0,0xf8604ff30fa,0x33066b2e85d3936273f4607a54c59361607958a92567931d8b105a56982a7031234e703065ec234d08af0b6a87444dff572950d583d75728,0x87c299ad96d499ac96d377187cc7762273498d557f9f7cc67621734883f66a55668908fc6ca469cb1fc183d76ca369ca1fc0,0x1add0d563085,0x10b404ff032f,0xd0932ab,0x10752b752155,0x5ed35ed27d34107755dc54f208f955db08f85cd597ad8c1354b354b2994f64533111558e7ab5015086cc5e1f50cc03e9980586cb50cb03e8,0x98ce8e5487ad5ed3515c5ed2107798627eb855dc54b308f955db54b208f89720645331115cd5558e86cc557950cc03e986cb50cb03e8,0x10751e582275,0x2a041a831075,0x107503a309c7,0xba821281075,0x107501d50e7d,0x10750e9a00ff,0x82f754b3059954b2527b059871ba714d68db2cea825d6e6e54975260218b057d570b23c9601c2cda82b36b97850a78e370a056b72375688888616b45681b50e7886084946b44681a541050e61e611b370403791c56b923779326811450cc6d726b3b53f550cb208f1e5803e8677e569e235c5f0d2bcb4e981b568833532f81046fb84d3919f76aa3202d1dc003a186cb6d0f6aa2202c1dbf03a0892c80987867816f89a8809f09837330670d838680e36cf4670c500520111a2903226f314d0e19cc007377ba558e224c007a4fbf1c7d66f252bb66f1,0x218b0d422275,0x3bb002c0115,0x2d1c218b0e7d,0x218b287809c7,0x2a04218b096d,0x936779d15766242456a978d34ddd1a9b83ea83e989d7949f8f236cad1fca6cac53411fc9005f5344860f697a66b34fc71c97860e69791c96,0x5791bc70d34,0x97800ff0a57,0x5762cef0c70,0x2cef0a3003dc,0x303405762275,0x3bb2cef2fb6,0x2cef04e72878,0x9c72cef1a3b,0x2cef1bc7096d,0x2cef0f3c1d2f,0x6083608257b00acd57af4edc0acc68770a225fa10a214dda1a9856b409d156b309d04de14de0015a50821d40867f6a0501515490214e094109408355501c1cda033055d308f000fe55d208ef00fd6c5a69814d3d19fb034e61ca2e8866d96a0f668b4cf219b05a3b26f9]
private def q58 : Array Nat := #[0x4fa51c6358400b5d583f0b5c60314f756017601657ee0b0b5ffb4f0957670a845fb457055fb357040a2180dd67335f635f6209b553742032567e4e05099b567d4e04099a4db21a704e581b16096d01578083911a4da1861686266ccc80714d6b0121832202fd030583290304804d1abc005e959a008885f2831052f802eb85f1830f02ea85f0830e02e9699930b600280c90,0x695660831c73695560821c7290c1992795f5818f7f4f56b409d1818e7f4e56b309d08d215490214e83d87b21670d5e552276670c5e54,0x326b0ab46083215f60827cb26b5429e51a825495920c56b409d1920b56b34e3a09d01fc82ad94d94287c4da36fa122be08966fa0670c22bd,0xda408ee0e7d,0x4e710ce0ba8,0x608360824e3456b44e3b09d156b309d04dbf4dcc4dcf4dce03791c375e6761ca2e884d5a4d594fe96aa666fe5e222ae01d5700770076,0xf3c1bc70f42,0xda304150ba8,0xa9a10cd0e7d,0x9ea0e670f3c,0x1d2f23050e7d,0x302204e72305,0x1c3309c72305,0xa331bc72305,0x1c331d530415,0xf3c1c452e2a,0x9c7051d0efb,0xa5704810e7d,0xc260f3c045f,0x4ff00620114,0x56b291a2305,0x1e73097829aa,0x2cef0ef403d8,0x2cef0d5a0432,0x2cef1efa0bad,0x4ff30e82cef,0x2cef02e52986,0xacd60310acc80e0673f859b05764de14de0535a03ba80866a056dd759df269d0940872767d400fe00fd6c5a4d3d19fb91e289066fb61d3308e17bcc747c6c8a612f2ded03d86ca0668b4cf219b06960,0x6083608260314f75601760165ffb4eef4eee570557040a2156b44e3b09d156b34e3a09d0569956984e1f09b553755374099b567d099a6d025ee55ee456504dbc096d015783ee563656354da1013c504b1d09504a1d085e934d6b6988865255e54d5109025e7855e44d5009010088668c5015668b50141cd255790896006e5e0c55780895006d,0x96a76083528e05ab6082528d05aa991b62e02f9e659632547bc456b453ff09d156b353fe09d0976e917a88d4623a5e770baf5e675021,0x608360826031570557044df34df281046a05748e0b315647718185bf6de9603359df269d059a0110010f6c594d3c19fa809868a57bf07968668b4d0419c291e289066fb608e187396c8a6960614156492dff03ea,0x8f238100954e907d105897c186c68378035380940bdc20120b750986943d91c78eaf8c1e91d78ea489790e7f0954006f5b60,0x588608360820f4d0f4c647c56b40f0509d1647b56b30f0409d0530a1fc808ae012558d90bf608960362015858d80bf5089503610157,0x82af82ae884d778c74628552855192a9644f644e917a86524fec1caa925d67ca5e67589a315e1ae70bb7925c67c95e6658991ae60bb6,0x661b82af82ae78a529e561bb107c2c4a644f644e2e4255fb52e322b91dfa1a51669a621167ca589a1ae70bb7089667c958991ae60bb6033d,0x52e315d2305,0x1b490c19315d,0x103c03a22305,0x10601fff0304,0x4f7f4f7e99a1659365925f3f593c0c595f3e593b0c5890c57b6e576524230c1b50c34e3250c24e3191e5890977c658852543014f014e,0x214324b50c19,0x8c390c14673961871a568f190ef46f74229191e76f7353412290033d098797555b2e27ec947163c0307e5b7c0e995b7b0e98,0x7e395ee55ee45650096d935d6a018f208c2c7b28759a6a002e4528b71d1d99225d552a135af927b77afc75894dab28a625b27afb75885e784daa2e1828a525b180755a3e577726fc243570fc65ce328c993c538520438f510f2c03c880dc6744975255e50902975194ae86297d9e55e44d7d30bb090198ed80514fe81ca68ca7861465c55a614fe73283271f1ca50c8269d866ec52e21fa091d78082973794827aa2973694818ea28bd27aa169a62dbe1cc3009a8c8d0c68002c832002fb8d2d89c4733259644fcb4d5526221c891a130d08948e7262897972b15b4755712805222f0954005d83097d725579252b089685fc83087d716c495578308e252a1f660895,0x61be592a80e361bd59296b6e920c8978920b8977509503b2722e6fa1670d5b97530322be0eb46fa0670c5b96530222bd1a290eb30986,0x9404940393d793d6608e82af8b6682ae825e938570d370d22cf270af8af12c5f791f681b2c3c239f791e681a60282c3b239e78f267ca237b1ae778f1705d67c9237a1ae6563322f1967d925e920b97d581047e34646628982b784dbe89788977672e2e798ef98c0e8098726d66f755c622845ebc1f982309670d559d4df322be670c559c4df222bd08b9281485f0668b5b6f4ff01cae0073050377af8093557908960110809255780895010f,0x1ee896a2663932f77fd8878876414f008fac0f8759c52683511e1ddc902e4fc41c82696302fa97ae8c140bef736501105ffb09b5010f,0x534150711d1d038e5f102bce765c6e7c59e2520226a01ec0886c5ff52cb386296d9261d451182e921dd684584dda1a980433033d96a28fac70596963663932f70f870b737e946b084fbf1c7d19ac803819ab]
private def pages : Array (Array Nat) := #[q0,q1,q2,q3,q4,q5,q6,q7,q8,q9,q10,q11,q12,q13,q14,q15,q16,q17,q18,q19,q20,q21,q22,q23,q24,q25,q26,q27,q28,q29,q30,q31,q32,q33,q34,q35,q36,q37,q38,q39,q40,q41,q42,q43,q44,q45,q46,q47,q48,q49,q50,q51,q52,q53,q54,q55,q56,q57,q58]
private def expand : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,w => if w=0 then [] else ((w &&& 65535)-1)::expand n (w >>> 16)
def codes (i : Nat) := expand 178 (((pages[i/80]?.getD #[])[i%80]?).getD 0)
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

namespace FiniteModuli.IsolatedField420.MaskTree.FastEntry.Paired
open ConstantChecker420 ConstantReplay420 Truth420

def slot (e : Fin 9) (k : Fin 8) : Fin 9 :=
  if k.val < e.val then ⟨k.val,by omega⟩ else ⟨k.val+1,by omega⟩

private theorem index (e : Fin 9) (k : Fin 8) :
    8-(slot e k).val-(if (slot e k).val<e.val then 1 else 0) = 7-k.val ∧ slot e k≠e := by
  revert e k
  decide +kernel

private def sc (d : Nat) (x acc : Int) : Int := if d=0 then acc else if d=1 then acc+x else acc-x
private def tr (d : Nat) (x acc : Nat) : Nat := if d=0 then acc else acc ^^^ x

def scPair (a b : Int) (u : Nat) : Int :=
  (#[0,b,-b,a,a+b,a-b,-a,b-a,-a-b] : Array Int)[u]?.getD 0
def trPair (a b u : Nat) : Nat :=
  if u=0 then 0 else if u<3 then b else if u%3=0 then a else a ^^^ b

private theorem pairSc (u : Fin 9) (a b k : Int) :
    sc (u.val/3) a (sc (u.val%3) b k) = k + scPair a b u := by
  fin_cases u <;> simp [sc,scPair] <;> ring

private theorem pairTr (u : Fin 9) (a b k : Nat) :
    tr (u.val/3) a (tr (u.val%3) b k) = k ^^^ trPair a b u := by
  fin_cases u <;> simp [tr,trPair,Nat.xor_comm,Nat.xor_left_comm]

def baseFast (B c : Nat) : Int :=
  let e:=anchorOf c
  let z:=coord B e
  let f k:=coord B (slot e k)-z
  let q:=c/9
  scPair (f 0) (f 1) (q/729%9) + scPair (f 2) (f 3) (q/81%9) +
    scPair (f 4) (f 5) (q/9%9) + scPair (f 6) (f 7) (q%9)

def truthFast (c : Nat) : Nat :=
  let e:=anchorOf c
  let z:=col e
  let f k:=col (slot e k) ^^^ z
  let q:=c/9
  trPair (f 0) (f 1) (q/729%9) ^^^ trPair (f 2) (f 3) (q/81%9) ^^^
    trPair (f 4) (f 5) (q/9%9) ^^^ trPair (f 6) (f 7) (q%9)

private theorem foldExcept {A : Type} (f : Fin 9 → A → A) (e : Fin 9) (skip : ∀ v, f e v=v) (v : A) :
    (List.finRange 9).foldr f v = (List.finRange 8).foldr (fun k => f (slot e k)) v := by
  have eq : ∀ (js : List (Fin 9)), js.foldr f v=(js.filter (·!=e)).foldr f v := by
    intro js
    induction js with
    | nil => rfl
    | cons a js ih =>
      by_cases h : a=e
      · simp [h,skip,ih]
      · simp [h,ih]
  have same : ∀ h : Fin 9, (List.finRange 9).filter (·!=h)=(List.finRange 8).map (slot h) := by decide +kernel
  rw [eq,same,List.foldr_map]

private theorem scalarFold (B H c : Nat) :
    (RowEval420.eval B H c).base = (List.finRange 8).foldr (fun k v =>
       sc (c/9 / 3^(7-k.val) %3) (coord B (slot (anchorOf c) k)-coord B (anchorOf c)) v) 0 ∧
    (RowEval420.eval B H c).truth = (List.finRange 8).foldr (fun k v =>
       tr (c/9 / 3^(7-k.val) %3) (col (slot (anchorOf c) k) ^^^ col (anchorOf c)) v) 0 := by
  let e := anchorOf c
  let bs (j : Fin 9) (v : Int) := if j=e then v else sc (digitAt c j) (coord B j-coord B e) v
  let ts (j : Fin 9) (v : Nat) := if j=e then v else tr (digitAt c j) (col j ^^^ col e) v
  have step (js : List (Fin 9)) : (RowEval420.scan B H c js).base=js.foldr bs 0 ∧
      (RowEval420.scan B H c js).truth=js.foldr ts 0 := by
    induction js with
    | nil => exact ⟨rfl,rfl⟩
    | cons j js ih =>
      change (RowEval420.step B H c j (RowEval420.scan B H c js)).base=bs j _ ∧
        (RowEval420.step B H c j (RowEval420.scan B H c js)).truth=ts j _
      by_cases off : j=anchorOf c
      · simp [RowEval420.step,mark,bs,ts,e,off,ih]
      · have hd : digitAt c j=0 ∨ digitAt c j=1 ∨ digitAt c j=2 := by
          have h : digitAt c j<3 := Nat.mod_lt _ (by decide)
          omega
        rcases hd with z|z|z <;> simp [RowEval420.step,mark,bs,ts,e,off,z,sub_eq_add_neg,sc,tr,ih]
  have h := step (List.finRange 9)
  rw [foldExcept bs e (by simp [bs]), foldExcept ts e (by simp [ts])] at h
  simpa only [RowEval420.eval,bs,ts,e,if_neg (index _ _).2,digitAt,(index _ _).1] using h

private theorem foldInt (q : Nat) (f : Fin 8 → Int) :
    (List.finRange 8).foldr (fun k v => sc (q / 3^(7-k.val)%3) (f k) v) 0 =
 scPair (f 0) (f 1) (q/729%9) + scPair (f 2) (f 3) (q/81%9) + scPair (f 4) (f 5) (q/9%9) + scPair (f 6) (f 7) (q%9) := by
  let b0 : Fin 9 := ⟨q/729%9,Nat.mod_lt _ (by decide)⟩
  have t0 : q/2187%3=b0.val/3 ∧ q/729%3=b0.val%3 := by dsimp [b0]; omega
  let b2 : Fin 9 := ⟨q/81%9,Nat.mod_lt _ (by decide)⟩
  have t2 : q/243%3=b2.val/3 ∧ q/81%3=b2.val%3 := by dsimp [b2]; omega
  let b4 : Fin 9 := ⟨q/9%9,Nat.mod_lt _ (by decide)⟩
  have t4 : q/27%3=b4.val/3 ∧ q/9%3=b4.val%3 := by dsimp [b4]; omega
  let b6 : Fin 9 := ⟨q%9,Nat.mod_lt _ (by decide)⟩
  have t6 : q/3%3=b6.val/3 ∧ q/1%3=b6.val%3 := by dsimp [b6]; omega
  change sc (q/2187%3) (f 0) (sc (q/729%3) (f 1) (sc (q/243%3) (f 2) (sc (q/81%3) (f 3) (sc (q/27%3) (f 4) (sc (q/9%3) (f 5) (sc (q/3%3) (f 6) (sc (q/1%3) (f 7) (0)))))))) = _
  rw [t0.1,t0.2,t2.1,t2.2,t4.1,t4.2,t6.1,t6.2]
  simp only [pairSc,Int.zero_add]
  dsimp only [b0,b2,b4,b6]
  ring

private theorem foldNat (q : Nat) (f : Fin 8 → Nat) :
    (List.finRange 8).foldr (fun k v => tr (q / 3^(7-k.val)%3) (f k) v) 0 =
 trPair (f 0) (f 1) (q/729%9) ^^^ trPair (f 2) (f 3) (q/81%9) ^^^ trPair (f 4) (f 5) (q/9%9) ^^^ trPair (f 6) (f 7) (q%9) := by
  let b0 : Fin 9 := ⟨q/729%9,Nat.mod_lt _ (by decide)⟩
  have t0 : q/2187%3=b0.val/3 ∧ q/729%3=b0.val%3 := by dsimp [b0]; omega
  let b2 : Fin 9 := ⟨q/81%9,Nat.mod_lt _ (by decide)⟩
  have t2 : q/243%3=b2.val/3 ∧ q/81%3=b2.val%3 := by dsimp [b2]; omega
  let b4 : Fin 9 := ⟨q/9%9,Nat.mod_lt _ (by decide)⟩
  have t4 : q/27%3=b4.val/3 ∧ q/9%3=b4.val%3 := by dsimp [b4]; omega
  let b6 : Fin 9 := ⟨q%9,Nat.mod_lt _ (by decide)⟩
  have t6 : q/3%3=b6.val/3 ∧ q/1%3=b6.val%3 := by dsimp [b6]; omega
  change tr (q/2187%3) (f 0) (tr (q/729%3) (f 1) (tr (q/243%3) (f 2) (tr (q/81%3) (f 3) (tr (q/27%3) (f 4) (tr (q/9%3) (f 5) (tr (q/3%3) (f 6) (tr (q/1%3) (f 7) (0)))))))) = _
  rw [t0.1,t0.2,t2.1,t2.2,t4.1,t4.2,t6.1,t6.2]
  simp only [pairTr,Nat.zero_xor]
  dsimp only [b0,b2,b4,b6]
  ac_rfl

theorem baseFast_eq (B H c : Nat) : baseFast B c = (RowEval420.eval B H c).base :=
  ((scalarFold B H c).1.trans (foldInt _ _)).symm

theorem truthFast_eq (B H c : Nat) : truthFast c = (RowEval420.eval B H c).truth :=
  ((scalarFold B H c).2.trans (foldNat _ _)).symm

end FiniteModuli.IsolatedField420.MaskTree.FastEntry.Paired

namespace FiniteModuli.IsolatedField420.MaskTree.FastEntry.Words
open ConstantChecker420 ConstantReplay420
private def slice (s i : Nat) := (s >>> (5*i))%32
private def alpha (m : Nat) : Nat := if m=0 then 1 else if m=1 then 2 else 0
private def coefficients : Nat := 0x20000000021000000001200000040040000004023000000401100000020030000002022000000201200008000040000800023000080001400008040060000804025000080401300008020050000802024000080201100004000030000400022000040001300004040050000404024000040401200004020040000402023000040201201000000040100000023010000001401000040060100004025010000401301000020050100002024010000201401008000060100800025010080001601008040080100804027010080401501008020070100802026010080201301004000050100400024010040001501004040070100404026010040401401004020060100402025010040201100800000030080000022008000001300800040050080004024008000401200800020040080002023008000201300808000050080800024008080001500808040070080804026008080401400808020060080802025008080201200804000040080400023008040001400804040060080404025008040401300804020050080402024008040201
private def entry (t : Nat) := (coefficients >>> (40*t)) % 2^40
private def middle (w v : Nat) := ((w*v) >>> 27)%512
private def quarter (a0 a1 a2 a3 t z : Nat) : Int :=
  let w:=a0 + 512*a1 + 262144*a2 + 134217728*a3
  let a:=entry t
  (middle w (a%2^36) : Int) - (middle w 134480385 : Nat) - ((a/2^36 : Nat) - (4 : Int))*(z : Int)

def baseFast (B c : Nat) : Int :=
  let e:=anchorOf c
  let q:=c/9
  let z:=slice B e
  let a k:= slice B (Paired.slot e k).val
  quarter (a 0) (a 1) (a 2) (a 3) (q/81%81) z +
    quarter (a 4) (a 5) (a 6) (a 7) (q%81) z

private theorem extractEntry (t : Fin 81) : entry t %2^36 =
    134217728*alpha (t.val/27) + 262144*alpha (t.val/9%3) +
    512*alpha (t.val/3%3) + alpha (t.val%3) ∧
    entry t /2^36 = alpha (t.val/27)+alpha (t.val/9%3)+alpha (t.val/3%3)+alpha (t.val%3) := by
  revert t
  decide +kernel

private theorem center (x y : Fin 4 → Nat) (hx : ∀ j,x j≤31) (hy : ∀ j,y j≤2) :
    middle (x 0+512*x 1+262144*x 2+134217728*x 3)
      (134217728*y 0+262144*y 1+512*y 2+y 3) = x 0*y 0+x 1*y 1+x 2*y 2+x 3*y 3 := by
  let lo := x 0*y 3 + 512*(x 0*y 2+x 1*y 3) + 262144*(x 0*y 1+x 1*y 2+x 2*y 3)
  let m := x 0*y 0+x 1*y 1+x 2*y 2+x 3*y 3
  let hi := x 1*y 0+x 2*y 1+x 3*y 2 + 512*(x 2*y 0+x 3*y 1) + 262144*x 3*y 0
  have e : (x 0+512*x 1+262144*x 2+134217728*x 3)*(134217728*y 0+262144*y 1+512*y 2+y 3) =
      lo + 134217728*(m+512*hi) := by dsimp [lo,m,hi];ring
  have b (i j : Fin 4) : x i*y j≤62 := Nat.mul_le_mul (hx i) (hy j)
  have low : lo < 134217728 := by
    dsimp [lo]
    have := b 0 3; have := b 0 2; have := b 1 3; have := b 0 1; have := b 1 2; have := b 2 3
    omega
  have small : m<512 := by
    dsimp [m]; have := b 0 0; have := b 1 1; have := b 2 2; have := b 3 3; omega
  unfold middle
  rw [e,Nat.shiftRight_eq_div_pow]
  change (lo+134217728*(m+512*hi))/134217728%512=m
  omega

private theorem weight (t : Fin 9) (x y z : Int) :
  (alpha (t.val/3) : Int)*(x-z)+(alpha (t.val%3) : Int)*(y-z)-(x-z)-(y-z) =
    Paired.scPair (x-z) (y-z) t.val := by
  fin_cases t <;> norm_num [alpha,Paired.scPair] <;> ring

private theorem fourSpec (x : Fin 4→Nat) (bx : ∀ i,x i≤31) (z : Nat) (t : Fin 81) :
    quarter (x 0) (x 1) (x 2) (x 3) t z =
      Paired.scPair ((x 0:Int)-↑z) ((x 1:Int)-↑z) (t.val/9) +
      Paired.scPair ((x 2:Int)-↑z) ((x 3:Int)-↑z) (t.val%9) := by
  let y : Fin 4 → Nat := ![alpha (t.val/27),alpha (t.val/9%3),alpha (t.val/3%3),alpha (t.val%3)]
  have bound (k) : alpha k≤2 := by unfold alpha; split_ifs <;> decide
  have byy (i : Fin 4) : y i≤2 := by fin_cases i <;> exact bound _
  have a := center x y bx byy
  have b := center x (fun _=>1) bx (by decide)
  change middle (x 0+512*x 1+262144*x 2+134217728*x 3) (134217728*alpha (t.val/27)+262144*alpha (t.val/9%3)+512*alpha (t.val/3%3)+alpha (t.val%3)) =
    _ at a
  change middle (x 0+512*x 1+262144*x 2+134217728*x 3) 134480385 = _ at b
  let l : Fin 9 := ⟨t.val/9,by have := t.isLt;omega⟩
  let r : Fin 9 := ⟨t.val%9,Nat.mod_lt _ (by decide)⟩
  have q : l.val/3=t.val/27 ∧ l.val%3=t.val/9%3 ∧ r.val/3=t.val/3%3 ∧ r.val%3=t.val%3 := by dsimp [l,r];omega
  dsimp only [quarter]
  rw [(extractEntry t).1,(extractEntry t).2,a,b]
  change _=Paired.scPair _ _ l.val+Paired.scPair _ _ r.val
  rw [←weight l,←weight r,q.1,q.2.1,q.2.2.1,q.2.2.2]
  simp only [show y 0=alpha (t.val/27) from rfl, show y 1=alpha (t.val/9%3) from rfl, show y 2=alpha (t.val/3%3) from rfl, show y 3=alpha (t.val%3) from rfl, Nat.mul_one,Nat.cast_add,Nat.cast_mul]
  ring

theorem baseFast_eq (B H c : Nat) : baseFast B c = (RowEval420.eval B H c).base := by
  rw [←Paired.baseFast_eq]
  let e:=anchorOf c
  let q:=c/9
  let l : Fin 81:=⟨q/81%81,Nat.mod_lt _ (by decide)⟩
  let r : Fin 81:=⟨q%81,Nat.mod_lt _ (by decide)⟩
  let a (i : Fin 8) := slice B (Paired.slot e i).val
  let x : Fin 4→Nat := ![a 0,a 1,a 2,a 3]
  let y : Fin 4→Nat := ![a 4,a 5,a 6,a 7]
  have small (i) : a i≤31 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have bx (j : Fin 4) : x j≤31 := by fin_cases j <;> exact small _
  have byy (j : Fin 4) : y j≤31 := by fin_cases j <;> exact small _
  change quarter (x 0) (x 1) (x 2) (x 3) l _ + quarter (y 0) (y 1) (y 2) (y 3) r _=_
  rw [fourSpec x bx _ l,fourSpec y byy _ r]
  have qq : l.val/9=q/729%9 ∧ l.val%9=q/81%9 ∧ r.val/9=q/9%9 ∧ r.val%9=q%9 := by dsimp [l,r];omega
  rw [qq.1,qq.2.1,qq.2.2.1,qq.2.2.2]
  change (_+_)+(_+_) = (_+_)+_+_
  ac_rfl

end FiniteModuli.IsolatedField420.MaskTree.FastEntry.Words

namespace FiniteModuli.IsolatedField420.MaskTree.FastEntry.Words
open ConstantChecker420 ConstantReplay420 Truth420
private def map0 : Nat := 0x7078307078385850107078307078385850186860286860204048007078307078385850107078307078385850186860286860204048087870387870305058187870387870305058106068206068284840007074307074345450107074307074345450146460246460204044007074307074345450107074307074345450146460246460204044047470347470305054147470347470305054106064206064244440007072307072325250107072307072325250126260226260204042007072307072325250107072307072325250126260226260204042027270327270305052127270327270305052106062206062224240007071307071315150107071307071315150116160216160204041007071307071315150107071307071315150116160216160204041017170317170305051117170317170305051106061206061214140007070b07070b0d0d0107070b07070b0d0d010e0e020e0e0204040807070b07070b0d0d0107070b07070b0d0d010e0e020e0e020404080f0f030f0f030505090f0f030f0f0305050906060a06060a0c0c000b0b070b0b070d0d010b0b070b0b070d0d010e0e020e0e020808040b0b070b0b070d0d010b0b070b0b070d0d010e0e020e0e020808040f0f030f0f030909050f0f030f0f030909050a0a060a0a060c0c000d0d070d0d070b0b010d0d070d0d070b0b010e0e040e0e040808020d0d070d0d070b0b010d0d070d0d070b0b010e0e040e0e040808020f0f050f0f050909030f0f050f0f050909030c0c060c0c060a0a000e0e070e0e070b0b020e0e070e0e070b0b020d0d040d0d040808010e0e070e0e070b0b020e0e070e0e070b0b020d0d040d0d040808010f0f060f0f060a0a030f0f060f0f060a0a030c0c050c0c050909000f0f070f0f070b0b030f0f070f0f070b0b030d0d050d0d050909010f0f070f0f070b0b030f0f070f0f070b0b030d0d050d0d050909010e0e060e0e060a0a020e0e060e0e060a0a020c0c040c0c04080800
private def map1 : Nat := 0x7878b87878b8d8d8187878b87878b8d8d818e8e828e8e8284848887878b87878b8d8d8187878b87878b8d8d818e8e828e8e828484888f0f030f0f030505090f0f030f0f0305050906060a06060a0c0c000b8b878b8b878d8d818b8b878b8b878d8d818e8e828e8e828888848b8b878b8b878d8d818b8b878b8b878d8d818e8e828e8e828888848f0f030f0f030909050f0f030f0f030909050a0a060a0a060c0c000d8d878d8d878b8b818d8d878d8d878b8b818e8e848e8e848888828d8d878d8d878b8b818d8d878d8d878b8b818e8e848e8e848888828f0f050f0f050909030f0f050f0f050909030c0c060c0c060a0a000e8e878e8e878b8b828e8e878e8e878b8b828d8d848d8d848888818e8e878e8e878b8b828e8e878e8e878b8b828d8d848d8d848888818f0f060f0f060a0a030f0f060f0f060a0a030c0c050c0c050909000f0f078f0f078b8b830f0f078f0f078b8b830d8d850d8d850909018f0f078f0f078b8b830f0f078f0f078b8b830d8d850d8d850909018e8e860e8e860a0a028e8e860e8e860a0a028c0c048c0c048888800f0f074f0f074b4b430f0f074f0f074b4b430d4d450d4d450909014f0f074f0f074b4b430f0f074f0f074b4b430d4d450d4d450909014e4e460e4e460a0a024e4e460e4e460a0a024c0c044c0c044848400f0f072f0f072b2b230f0f072f0f072b2b230d2d250d2d250909012f0f072f0f072b2b230f0f072f0f072b2b230d2d250d2d250909012e2e260e2e260a0a022e2e260e2e260a0a022c0c042c0c042828200f0f071f0f071b1b130f0f071f0f071b1b130d1d150d1d150909011f0f071f0f071b1b130f0f071f0f071b1b130d1d150d1d150909011e1e160e1e160a0a021e1e160e1e160a0a021c0c041c0c041818100f0f070f0f070b0b030f0f070f0f070b0b030d0d050d0d050909010f0f070f0f070b0b030f0f070f0f070b0b030d0d050d0d050909010e0e060e0e060a0a020e0e060e0e060a0a020c0c040c0c040808000
private def word0 : Nat := 0x6996699669966996699669966996699669966996699669966996699669966996c33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33ca55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55a0ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff0996699669966996699669966996699669966996699669966996699669966996633cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aaff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff0096969696969696969696969696969696969696969696969696969696969696963c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5af0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f06666666666666666666666666666666666666666666666666666666666666666ccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000000000000000000000000000000000000000000000000000000000000000
private def word1 : Nat := 0xffffffff0000ffff00000000ffffffff00000000ffff0000ffffffff0000ffffffff0000000000000000ffffffff00000000ffffffffffffffff00000000ffff0000ffff00000000ffff0000ffff0000ffff0000ffffffff0000ffff00000000000000000000ffffffffffffffffffffffffffffffff0000000000000000ffff00000000ffffffff00000000ffff0000ffffffff00000000ffffffff000000000000ffffffff00000000ffffffffffffffff00000000ffffffff000000000000ffff0000ffff0000ffff0000ffffffff0000ffff0000ffff0000ffff0000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffff00000000ffff0000ffffffff0000ffff00000000ffff0000ffffffff000000000000ffffffffffffffff0000000000000000ffffffffffffffff000000000000ffff0000ffffffff0000ffff00000000ffff0000ffffffff0000ffff0000ffffffffffffffff0000000000000000ffffffffffffffff00000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff0000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff00000000000000000000000000000000000000000000000000000000000000000000
private def showMask (m : Nat) : Nat :=
  ((word0 >>> (256*(m%16))) % 2^256) ^^^ ((word1 >>> (256*(m/16))) % 2^256)
private def projection (table e t : Nat) := (table >>> (8*(81*e+t)))%256

def truthFast (c : Nat) : Nat :=
  let q:=c/9
  let e:=c%9
  showMask (projection map0 e (q/81%81)) ^^^ showMask (projection map1 e (q%81))

private theorem firstTruth : ∀ (e : Fin 9) (t : Fin 81),
    showMask (projection map0 e t) =
    Paired.trPair (col (Paired.slot e 0) ^^^ col e) (col (Paired.slot e 1) ^^^ col e) (t.val/9) ^^^
      Paired.trPair (col (Paired.slot e 2) ^^^ col e) (col (Paired.slot e 3) ^^^ col e) (t.val%9) := by
  decide +kernel
private theorem lastTruth : ∀ (e : Fin 9) (t : Fin 81),
    showMask (projection map1 e t) =
    Paired.trPair (col (Paired.slot e 4) ^^^ col e) (col (Paired.slot e 5) ^^^ col e) (t.val/9) ^^^
      Paired.trPair (col (Paired.slot e 6) ^^^ col e) (col (Paired.slot e 7) ^^^ col e) (t.val%9) := by
  decide +kernel

theorem truthFast_eq (B H c : Nat) : truthFast c = (RowEval420.eval B H c).truth := by
  rw [←Paired.truthFast_eq]
  let q:=c/9
  let e:=anchorOf c
  let l : Fin 81:=⟨q/81%81,Nat.mod_lt _ (by decide)⟩
  let r : Fin 81:=⟨q%81,Nat.mod_lt _ (by decide)⟩
  change showMask (projection map0 e l) ^^^ showMask (projection map1 e r) = _
  rw [firstTruth,lastTruth]
  have eps : l.val/9=q/729%9 ∧ l.val%9=q/81%9 ∧ r.val/9=q/9%9 ∧ r.val%9=q%9 := by
    dsimp [l,r];omega
  change _=Paired.trPair _ _ (q/729%9) ^^^ Paired.trPair _ _ (q/81%9) ^^^
    Paired.trPair _ _ (q/9%9) ^^^ Paired.trPair _ _ (q%9)
  rw [eps.1,eps.2.1,eps.2.2.1,eps.2.2.2]
  simp only [e,Nat.xor_assoc]

end FiniteModuli.IsolatedField420.MaskTree.FastEntry.Words

namespace FiniteModuli.IsolatedField420.MaskTree.FastEntry.Words
open AffineAxes

def quick (B H c : Nat) : Entry :=
  let v := baseFast B c
  ⟨field H c, (Truth420.bias (v/30) ^^^ truthFast c)%2^256, (c/9%6561 != 0) && (v%30==0)⟩

theorem quick_eq (B H c : Nat) : quick B H c = FastEntry.quick B H c := by
  simp only [quick,FastEntry.quick,baseFast_eq B H c,truthFast_eq B H c]

def passes (B H : Nat) (cs : List Nat) (prior fuel : Nat) (tr : Trace) : Bool :=
  let a := cs.foldr (fun c z => addEntry (quick B H c) z) initial
  a.valid && polyGo a.linear a.ones a.masks cs.length prior fuel tr unitBasis 1

theorem passes_eq (B H : Nat) (cs : List Nat) (prior fuel : Nat) (tr : Trace) :
    passes B H cs prior fuel tr=FastEntry.passes B H cs prior fuel tr := by
  simp only [passes,FastEntry.passes,FastEntry.build,quick_eq]
end FiniteModuli.IsolatedField420.MaskTree.FastEntry.Words

section
namespace FiniteModuli.IsolatedField420.Unphased
open MaskTree.AffineAxes

def codes (i : Nat) :=
  RankedRows.ActualData420.codes i

def closed (i : Nat) : Bool :=
  let B := Base420.isolatedRow i
  IsolatedResidual420.oddCount B == 1 || MaskTree.FastEntry.Words.passes B (axisProfile B) (codes i) (2^256-1) 10 (treeAt i)

theorem result {i : Nat} (h : closed i=true) (ne : IsolatedResidual420.oddCount (Base420.isolatedRow i) ≠ 1) :
    MaskTree.FastEntry.passes (Base420.isolatedRow i) (axisProfile (Base420.isolatedRow i)) (codes i)
      (2^256-1) 10 (treeAt i)=true := by
  simpa only [closed,MaskTree.FastEntry.Words.passes_eq,beq_eq_false_iff_ne.mpr ne,Bool.false_or] using h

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

private def fieldRange (a n : Nat) (h : Verified a n := by
    set_option maxRecDepth 150000 in set_option maxHeartbeats 0 in exact fromCheck _ _) : PLift (Verified a n) := ⟨h⟩
private def f0 := fieldRange 0 128

private def f1 := fieldRange 128 128

private def f2 := fieldRange 256 128

private def f3 := fieldRange 384 121

private def f4 := fieldRange 505 50

private def f5 := fieldRange 555 40

private def f6 := fieldRange 595 125

private def f7 := fieldRange 720 17

private def f8 := fieldRange 737 70

private def f9 := fieldRange 807 50

private def f10 := fieldRange 857 57

private def f11 := fieldRange 914 35

private def f12 := fieldRange 949 95

private def f13 := fieldRange 1044 55

private def f14 := fieldRange 1099 91

private def f15 := fieldRange 1190 112

private def f16 := fieldRange 1302 73

private def f17 := fieldRange 1375 51

private def f18 := fieldRange 1426 53

private def f19 := fieldRange 1479 12

private def f20 := fieldRange 1491 12

private def f21 := fieldRange 1503 41

private def f22 := fieldRange 1544 38

private def f23 := fieldRange 1582 59

private def f24 := fieldRange 1641 25

private def f25 := fieldRange 1666 2

private def f26 := fieldRange 1668 50

private def f27 := fieldRange 1718 40

private def f28 := fieldRange 1758 102

private def f29 := fieldRange 1860 75

private def f30 := fieldRange 1935 93

private def f31 := fieldRange 2028 22

private def f32 := fieldRange 2050 6

private def f33 := fieldRange 2056 43

private def f34 := fieldRange 2099 100

private def f35 := fieldRange 2199 40

private def f36 := fieldRange 2239 101

private def f37 := fieldRange 2340 128

private def f38 := fieldRange 2468 114

private def f39 := fieldRange 2582 84

private def f40 := fieldRange 2666 105

private def f41 := fieldRange 2771 128

private def f42 := fieldRange 2899 128

private def f43 := fieldRange 3027 128

private def f44 := fieldRange 3155 128

private def f45 := fieldRange 3283 70

private def f46 := fieldRange 3353 128

private def f47 := fieldRange 3481 128

private def f48 := fieldRange 3609 61

private def f49 := fieldRange 3670 9

private def f50 := fieldRange 3679 13

private def f51 := fieldRange 3692 82

private def f52 := fieldRange 3774 79

private def f53 := fieldRange 3853 35

private def f54 := fieldRange 3888 51

private def f55 := fieldRange 3939 45

private def f56 := fieldRange 3984 51

private def f57 := fieldRange 4035 53

private def f58 := fieldRange 4088 25

private def f59 := fieldRange 4113 17

private def f60 := fieldRange 4130 114

private def f61 := fieldRange 4244 110

private def f62 := fieldRange 4354 23

private def f63 := fieldRange 4377 55

private def f64 := fieldRange 4432 51

private def f65 := fieldRange 4483 38

private def f66 := fieldRange 4521 42

private def f67 := fieldRange 4563 30

private def f68 := fieldRange 4593 29

private def f69 := fieldRange 4622 18

private def f70 := fieldRange 4640 28

private def f71 := fieldRange 4668 13

private def f72 := fieldRange 4681 5

private def f73 := fieldRange 4686 1

theorem all_checked : Verified 0 4687 := (combine (combine (combine (combine (combine (combine (combine f0.down f1.down) (combine f2.down f3.down)) (combine (combine f4.down f5.down) (combine f6.down f7.down))) (combine (combine (combine f8.down f9.down) (combine f10.down f11.down)) (combine (combine f12.down f13.down) (combine f14.down f15.down)))) (combine (combine (combine (combine f16.down f17.down) (combine f18.down f19.down)) (combine (combine f20.down f21.down) (combine f22.down f23.down))) (combine (combine (combine f24.down f25.down) (combine f26.down f27.down)) (combine (combine f28.down f29.down) (combine f30.down f31.down))))) (combine (combine (combine (combine (combine f32.down f33.down) (combine f34.down f35.down)) (combine (combine f36.down f37.down) (combine f38.down f39.down))) (combine (combine (combine f40.down f41.down) (combine f42.down f43.down)) (combine (combine f44.down f45.down) (combine f46.down f47.down)))) (combine (combine (combine (combine f48.down f49.down) (combine f50.down f51.down)) (combine (combine f52.down f53.down) (combine f54.down f55.down))) (combine (combine (combine f56.down f57.down) (combine f58.down f59.down)) (combine (combine f60.down f61.down) (combine f62.down f63.down)))))) (combine (combine (combine (combine f64.down f65.down) (combine f66.down f67.down)) (combine (combine f68.down f69.down) (combine f70.down f71.down))) (combine f72.down f73.down)))

end FiniteModuli.IsolatedField420.Unphased

namespace FiniteModuli.IsolatedField420.Unphased

theorem balanced_of_field_checks (verified : Verified 0 4687) : _root_.FiniteModuli.IsolatedDirect420.H2 := by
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

private theorem FiniteModuli.IsolatedDirect420.balanced : FiniteModuli.IsolatedDirect420.H2 :=
  FiniteModuli.IsolatedField420.Unphased.balanced_of_field_checks FiniteModuli.IsolatedField420.Unphased.all_checked
open Finset
namespace FiniteModuli.OddMajority420

abbrev R := ZMod 420
abbrev I := Fin 8
def Independent (f : I→R) : Prop :=
  Function.Injective (fun S : Finset I=>∑ i∈S,f i)
def Anchored (f : I→R) : Prop :=
  ∀(e : I) (S T : Finset I), e∉S → e∉T →
    (∑i∈S,(f i-f e))=(∑i∈T,(f i-f e)) → S=T
def Law (f : I→R) : Prop :=
  Independent f ∧ Anchored f ∧ ∀i,(f i).val%2=1 ∧ ¬ IsUnit (f i)
def mag (v : R) := min v.val (420-v.val)
def key (v : R) := (420-v.val.gcd 420)*420+mag v
def Normal (f : I→R) : Prop :=
  ∀(i j : I),i ≤ j → ∀ u : (ZMod 420)ˣ, (∀ l : I, l < i → mag ((u:R)*f l)=mag (f l))→
    key (f i)≤key ((u:R)*f j)

end FiniteModuli.OddMajority420
open Finset
open scoped List
namespace FiniteModuli.OddMajority420

private theorem change_law {f : I→R} (h : Law f) (u : Rˣ) (σ : Equiv.Perm I) :
    Law (fun i=>(u:R)*f (σ i)) := by
  have hu : (u:R).val.Coprime 420 := (ZMod.isUnit_iff_coprime _ _).mp (by simp)
  have uo : (u:R).val%2=1 := by
    have od := (hu.of_dvd_right (by decide : 2∣420)).odd_of_right
    obtain ⟨k,hk⟩:=od
    omega
  refine ⟨?_,?_,?_⟩
  · intro S T eq
    apply Finset.map_injective σ.toEmbedding
    apply h.1
    change (∑i∈S.map σ.toEmbedding,f i)=(∑i∈T.map σ.toEmbedding,f i)
    simp only [Finset.sum_map,Equiv.coe_toEmbedding]
    apply (Units.mulLeft u).injective
    simpa [Finset.mul_sum] using eq
  · intro e S T hs ht eq
    apply Finset.map_injective σ.toEmbedding
    apply h.2.1 (σ e) _ _ (by simpa using hs) (by simpa using ht)
    simp only [Finset.sum_map,Equiv.coe_toEmbedding]
    apply (Units.mulLeft u).injective
    change (u:R)*(∑i∈S,(f (σ i)-f (σ e)))=(u:R)*(∑i∈T,(f (σ i)-f (σ e)))
    simpa only [Finset.mul_sum,mul_sub] using eq
  · intro i
    obtain ⟨of_,nu⟩:=h.2.2 (σ i)
    constructor
    · rw [ZMod.val_mul,Nat.mod_mod_of_dvd _ (by decide : 2∣420),Nat.mul_mod,uo,of_]
    · exact fun bad=>nu (isUnit_of_mul_isUnit_right bad)

private theorem row_lt {n : Nat} {f g : Fin n → Nat} (i : Fin n)
    (front : ∀l,l < i → f l=g l) (at_i : f i < g i) : List.ofFn f < List.ofFn g := by
  induction n with
  | zero=>exact Fin.elim0 i
  | succ n ih=>
    rw [List.ofFn_succ,List.ofFn_succ,List.cons_lt_cons_iff]
    cases i using Fin.cases with
    | zero=>exact Or.inl at_i
    | succ k=>
      exact Or.inr ⟨front 0 (show 0 < k.val + 1 from Nat.zero_lt_succ _),ih k (fun l hl=>front l.succ (Fin.succ_lt_succ_iff.mpr hl)) at_i⟩

private theorem gcd_preserved (u : Rˣ) (x : R) : ((u:R)*x).val.gcd 420=x.val.gcd 420 := by
  have hu : (u:R).val.Coprime 420 := (ZMod.isUnit_iff_coprime _ _).mp (by simp)
  rw [ZMod.val_mul,← Nat.gcd_rec 420 ((u:R).val*x.val),Nat.gcd_comm 420]
  exact hu.gcd_mul_left_cancel _

theorem normalize (f : I→R) (h : Law f) : ∃ g, Law g ∧ Normal g := by
  classical
  let F : Set (I→R) := {g | Law g}
  obtain ⟨g,hg,best⟩ := Set.exists_min_image F (fun g=>List.ofFn (fun i=>key (g i))) (Set.toFinite _) ⟨f,h⟩
  refine ⟨g,hg,?_⟩
  intro i j hij u fix
  let σ := Equiv.swap i j
  let q := fun l : I=>(u:R)*g (σ l)
  have qok : Law q:=change_law hg u σ
  have lo := best q qok
  by_contra! bad
  apply (not_lt_of_ge lo)
  apply row_lt i
  · intro l lt
    have a : l≠i := ne_of_lt lt
    have b : l≠j := ne_of_lt (lt_of_lt_of_le lt hij)
    simp only [q,σ,Equiv.swap_apply_of_ne_of_ne a b,key,gcd_preserved,fix l lt]
  · simpa [q,σ] using bad

end FiniteModuli.OddMajority420
namespace FiniteModuli.OddMajority420

theorem law_of_physical {A : Finset R} (cube : CubeCRT.Cubes A) (P : Fin 9→R)
    (inj : Function.Injective P) (inside : ∀i,P i∈A)
    (non : ∀i j,i≠j → ¬IsUnit (P i-P j)) (e : Fin 9)
    (uniqueParity : ∀i,i≠e → (P i-P e).val%2=1) :
    Law (fun j : I=>P (e.succAbove j)-P e) := by
  let emb : I ↪ Fin 9 := ⟨e.succAbove,Fin.succAbove_right_injective⟩
  have escape (S : Finset I) : e∉S.map emb := by
    intro h
    obtain ⟨i,_,hi⟩:=Finset.mem_map.mp h
    exact Fin.succAbove_ne _ _ hi
  refine ⟨?_,?_,fun i=>⟨uniqueParity _ (Fin.succAbove_ne _ _),non _ _ (Fin.succAbove_ne _ _)⟩⟩
  · intro S T eq
    apply Finset.map_injective emb
    apply CubeCRT.indexed_cube cube P inj inside e (escape S) (escape T)
    simpa [Finset.sum_map,emb] using eq
  · intro a S T hs ht eq
    have avoid (U : Finset I) (hn : a∉U) : emb a∉U.map emb := by simpa using hn
    apply Finset.map_injective emb
    apply CubeCRT.indexed_cube cube P inj inside (emb a) (avoid _ hs) (avoid _ ht)
    simpa [Finset.sum_map,emb] using eq
end FiniteModuli.OddMajority420
section
namespace FiniteModuli.OddMajority420
def units : Nat → List Nat
  | 0 => [1, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 121, 127, 131, 137, 139, 143, 149, 151, 157, 163, 167, 169, 173, 179, 181, 187, 191, 193, 197, 199, 209]
  | 1 => [1, 11, 13, 23, 37, 47, 59, 61, 71, 73, 83, 97, 107, 109, 121, 131, 143, 157, 167, 169, 179, 181, 191, 193]
  | 2 => [1, 19, 41, 59, 61, 79, 101, 121, 139, 179, 181, 199]
  | 3 => [1, 29, 83, 113, 139, 167, 169, 197]
  | 4 => [1, 59, 61, 121, 179, 181]
  | 5 => [1, 83, 167, 169]
  | 6 => [1, 139]
  | 7 => [1]
  | _ => []
def domain : Nat := 0xaa08228288228a0a20a228a88208a8a22822828a208a0a2082a8
def pick : Nat → Nat
  | 0 => 0x2000000000000000008002080a8
  | 1 => 0x800000000000000002000000000000020008022080a8
  | 2 => 0x2000000000080000008002000000200080020088082082a8
  | 3 => 0x8000000200000008020000200800008220080208a0a2082a8
  | 4 => 0x80020008002000800200080020008002000800200880a2082a8
  | 5 => 0x2008020080200802008020080200802008220082208a0a2082a8
  | 6 => 0x8208208208208208208228a08208a0822822828a208a0a2082a8
  | 7 => 0xaa08228288228a0a20a228a88208a8a22822828a208a0a2082a8
  | _ => 0
private def advicePage : Nat → Nat
  | 0 => 0x252900353d0b0035000001000011001f8317001d4f0053000b0b000043000d0d00003b17006b11001300002b00015900001f11000100000100002f01010100
  | 1 => 0x47291d1700000d00000b003b65000013110071000017000d2500130b0000111d008900001f13000d
  | 2 => 0x25b5000b3d0b00c100000100009d000d831700a93b0053000b0b000049000d0d00003b17006b0100250000610001bf00006d01000100000100002f01010100
  | 3 => 0x4725171700000d00000b003bb30000790100a7000017000d25000b0b00001717008f00003b0d000d
  | 4 => 0x792900013db3001300000100003b00c73b1300134f002900016500003d00b50100003b3d002901001300000100016500000165000100000100000101010100
  | 5 => 0x3d291313000029000001003b6500001313003b00003d00133d0013290000018b006500003b130065
  | 6 => 0x17100711d1d005300000100001d00017153001d1d005300a90100000100017100001d010053c5000100000100010100000101000100000100000101010100
  | 7 => 0x531d1d7100000100001d001d530000531d007100000100a71d001d710000531d00710000018b001d
  | 8 => 0x79b500013db3007900000100003b00b53b0100793b00b50001b300003d00b50100003b3d00b50100790000010001b300000101000100000100000101010100
  | 9 => 0x3d7901790000b5000001003bb300007901003b00003d00013d00b3b50000013d00b300003b0100b3
  | 10 => 0x1a700a9a90100530000010000a90001a75300a901005300a9010000010001a70000a901005301000100000100010100000101000100000100000101010100
  | 11 => 0x530153a70000010000a90001530000530100a700000100a7a90001a70000530100a7000001a700a9
  | 12 => 0x1010001018b00010000010000010001018b00018b000100010100000100010100000101000101000100000100010100000101000100000100000101010100
  | 13 => 0x18b8b01000001000001008b010000018b0001000001008b01008b010000018b00010000018b0001
  | 14 => 0x10100010101000100000100000100010101000101000100010100000100010100000101000101000100000100010100000101000100000100000101010100
  | 15 => 0x1010101000001000001000101000001010001000001000101000101000001010001000001010001
  | _ => 0
def advice (s v : Nat) := ((advicePage (s*2+(v/2)/64)) >>> (8*((v/2)%64))) % 2^8
private def edgeCodes : Nat → Nat
  | 0 => 0x1848000004000028006000000018000000020009000030000005060000000102400000180001200300000000b00000000c0048000180000024400000000614000000c00009002000000003800000006001400008000000608080
  | 1 => 0x1848000004000028006000000018000000020009000030000005060000000102400000180001200300000000b00000000c0048000180000024400000000614000000c0000e00200000000380000000d001400008000000608080
  | 2 => 0x184800000400002800600000001800000002000900003000000c060000000102400000180002e00300000000b00000000c00b0000180000054400000000628000000c000130020000240039100008060014000080000f0608080
  | 3 => 0x18480000040000280060000000180000000a40090000300000050600000005024000009c0001201300000000b00000004a00480009000000251800088021140001f4000f8900780003a0039c0000d9a001400008000190608080
  | 4 => 0x184800000400002800600000001800000002002f00003000000c06000000010b800000180005a00300000000b00000000c01600001800000ac400000000628000000c0002a00200002400391000080d0014000080000f0608080
  | 5 => 0x18480000040000280390000000180000000a40090001c0000005370000000502400000d80001201a80000000b0000000680048000cc00000251800088032140001f6200f8e00780003a0039c0000db0001400008000190608080
  | 6 => 0x184cf000040000280069c0004d180260000a4009960034a0000c0601240005024048009e3802f193008a0000b00022004b0cb00849004100551800100021280003f4001f1300780007a003bc0001d9a0014000080003a0608080
  | 7 => 0x184cf000040000280399c0004d180260000a402f9601c4a0000c37012400050b804800da3805b19a808a0000b0002200690d60084cc04100ad1800100032280003f6201f2a00780007a003bc0001db00014000080003a0608080
  | _ => 0
private def edgeMasks : Nat → Nat
  | 0 => 0x2a8208a0a208a28288288a2a20022a288a08a0a28820828820aa082000082080082002002082080082082002002080082080002082a8208a08208a28288288a2a20022a288a08a0a28820828020aa0aa08028208228a0220a228a88008a8a22822028a20820a0002a82a8000a08200a28088088a2a20022a28880880a280208280008a0a200028208008a02200228288008a0a20022028800820a000208208000208200208008008208200208208008008200208200008000000000000000000000000000000000000000000000000000000
  | 1 => 0x20800000020020800800800020020820800800020020820000000aa00028208008a02202228a88008a0a20022028800820a00022828800020820022808800820820022828800800820020820000820aa08228208228a0a20a228a88008a8a22822828a20820a2082a82a8208a0a208a28288288a2a20022a288a08a0a28822828820aa0aa08028208228a0220a228a88008a8a22822028a20820a0082a8288000a08200228088008a0a20022828800880a200208280008a0aa00028208028a02202228a88008a8a22022028a00820a0002a8
  | 2 => 0x288000a08200a28088008a0a20022828800880a200208280008a0a200028208028a02200228a88008a0a20022028800820a0002282a8000a08200a28088008a2a20022828800880a200208280008a0aa08228208228a0a20a228a88008a8a22822028a20820a0082a82a8000a08200a28088008a2a20022a28880880a200208280008a00200000000008000200000000008000200000000000000000000008000000000200008000000000200008000000000200000000008200000000008200200000000008208200000000008200000000
  | 3 => 0x20000000800000000000020000000800000000000000000aa08028208228a0220a228a88008a8a22822028a00820a0002a820000020000000800000820000020000000800000000000000000820000800000020000020820000800000020000800800000000020800020000000800800820820020000000800820020800000000a200028208008a00200228288008a0a20022028800820800020820800020800020800800820820020800000800820020820000000aa08228208228a0220a228a88008a8a22822028a20820a0082a8
  | 4 => 0x208000208200228008008208200208208008008200208200008208200008208008a00200228208008208200200208008208000208208000a08200228008008a08200208208008008200208200008208200028208008a00200228208008a082002002080082080002082a8200a08208a28088288a2a20022a28880880a28020828000aa00000008000000200000000000008000000000000000000000000288000a08200228008008a0820022820800800820020820000820a200028208008a00200228208008a0a200220208008208000208
  | 5 => 0x2a8000a08200228088008a0a20022828800880a200208280008a0aa00028208028a02200228288008a0a20022028800820a0002282a8000a08200a28088088a0a20022828800880a200208280008a0aa00028208028a02202228a88008a0a20022028800820a0002282a8000a08200a28088088a2a20022a28800880a200208280008a0aa00028208028a02202228a88008a8a22022028800820a0002282a8200a08200a28088088a2a20022a28880880a28020828000aa0aa08028208228a02202228a88008a8a22022028a00820a0002a8
  | 6 => 0x288000a0820022800800820820020820800800820020820000820a200028208008a02200208208008208200200208008208000208288000a08200228088008a0820020820800800820020820000820a200028208008a02200228288008208200200208008208000208288000a08200228088008a0a20022820800800820020820000820a200028208008a02200228288008a0a200200208008208000208288000a08200228088008a0a20022828800880820020820000820a200028208008a02200228288008a0a200220288008208000208
  | 7 => 0x20800020820020800800820820020820800800000000000000000820000820800820020020820800820820020020000000000000020800020820020800800820820020820800800820000000000000820000820800820020020820800820820020020800800000000020800020820020800800820820020820800800820020800000000820000820800820020020820800820820020020800820800000028800020820020800800820820020820800800820020820000820a200028208008200200208208008208200200208008208000208
  | 8 => 0x208000208200208008008000000000000000000000000000000008200008208008200200208000000000000000000000000000000208000208200208008008208000000000000000000000000000008200008208008200200208208000000000000000000000000000208000208200208008008208200200000000000000000000000008200008208008200200208208008200000000000000000000000208000208200208008008208200208200000000000000000000008200008208008200200208208008208200000000000000000000
  | 9 => 0x200000000000000000000000000000000000000000000000000008200000000000000000000000000000000000000000000000000208000200000000000000000000000000000000000000000000008200008200000000000000000000000000000000000000000000208000208200000000000000000000000000000000000000000008200008208008000000000000000000000000000000000000000208000208200208000000000000000000000000000000000000008200008208008200200000000000000000000000000000000000
  | _ => 0
private def limits (a : Nat) := (0x8200008208008200200208208008208200200208008208000208288000a08200228088008a0a20022828800880a200208280008a080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a8000a08200a28088088a2a20022a28880880a28020828000aa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aa08028208228a0220a228a88008a8a22822028a20820a0082a800000000000000000000000000000000000000000000000000000a2000082080082002002082080082082002002080082080002082080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000082000080000000000000000000000000000000000000000000002a8208a08208a28288288a2a20022a288a08a0a28820828820aa0000000000000000000000000000000000000000000000000000020800020800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aa08028208028a02202228a88008a8a22022028a00820a0002a800000000000000000000000000000000000000000000000000000aa00028208008a02200228288008a0a20022028800820a000228208000208200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000288000a082002080080082082002082080080082002082000082082000082080080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a8208a08208a28088288a2a20022a288a0880a28820828020aa0a200028208008a002002082080082082002002080082080002080000000000000000000000000000000000000000000000000000082000082080082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a8200a08208a28088088a2a20022a28880880a28020828000aa0aa00028208028a02200228288008a0a20022028800820a00022800000000000000000000000000000000000000000000000000000820000820800820020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a200028208008a022002082080082082002002080082080002082080002082002080080080000000000000000000000000000000000000000000000000000000000000000000000000000000000002a8000a08200a28088088a0a20022828800880a200208280008a08200008208008200200208000000000000000000000000000000288000a08200228088008a0820020820800800820020820000820000000000000000000000000000000000000000000000000000020800020820020800800820800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aa08228288228a0a20a228a88008a8a22822828a208a0a2082a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000208000208200208008008208200000000000000000000000000000000000000000000000000000000000000000000000000000000288000a08200228088008a0a2002082080080082002082000082082000082080082002002082080080000000000000000000000002a8000a08200a28088088a2a20022828800880a200208280008a0000000000000000000000000000000000000000000000000000020800020820020800800820820020800000000000000000000000a200028208008a02200228288008a0820020020800820800020800000000000000000000000000000000000000000000000000000820000820800820020020820800820800000000000000000000000000000000000000000000000000000000000000000000000000aa00028208028a02202228a88008a8a20022028800820a0002282a8200a08208a28088288a2a20022a28880880a28020828000aa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000820000820800820020020820800820820000000000000000000000000000000000000000000000000000000000000000000000000a200028208008a02200228288008a0a2002002080082080002082a8208a08208a28288288a2a20022a288a0880a28820828020aa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008200008208008200200208208008208200200000000000000000288000a08200228088008a0a20022828800880820020820000820000000000000000000000000000000000000000000000000000020800020820020800800820820020820800800800000000000000aa00028208028a02202228a88008a8a22022028800820a00022800000000000000000000000000000000000000000000000000000aa08028208228a0220a228a88008a8a22822028a00820a0002a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002080002082002080080082082002082080080082000000000000000000000000000000000000000000000000000000000000000002a8208a0a208a28288288a2a20022a288a08a0a28820828820aa0820000820800820020020820800820820020020800800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020800020820020800800820820020820800800820020800000000a200028208008a02200228288008a0a20022028800820800020800000000000000000000000000000000000000000000000000000aa08228208228a0a20a228a88008a8a22822828a20820a0082a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a8200a08208a28088288a2a20022a288a0880a28820828000aa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000082000082080082002002082080082082002002080082080000002a8000a08200a28088088a2a20022a28880880a280208280008a0a200028208008a02200228288008a0a20022028800820a000208208000208200208008008208200208208008008200208200008000000000000000000000000000000000000000000000000000000 >>> (210*(a/2))) &&& (2^210-1)
def after (s v : Nat) := if s=7 then limits v else
  let j:=(edgeCodes s >>> (7*(v/2))) &&& 127
  (edgeMasks (j/8) >>> (210*(j%8))) &&& (2^210-1)
private def stabPage : Nat → Nat
  | 0 => 0x65460030020560061060030460560025060034060560465060000060564065060430060520065064030060160065020030064560
  | 1 => 0x75470050040570071070050470570045070054070570475070010070574075070450070540075074050070170075040050074570
  | 2 => 0x67460060020760064060060460760027060064060760467060020060764067060460060720067064060060460067020060064760
  | 3 => 0x65760030060560065060030760560065060037060560765060030060567065060730060560065067030060560065060030067560
  | 4 => 0x77470070040770074070070470770047070074070770477070040070774077070470070740077074070070470077040070074770
  | 5 => 0x75770050070570075070050770570075070057070570775070050070577075070750070570075077050070570075070050077570
  | 6 => 0x67760060060760067060060760760067060067060760767060060060767067060760060760067067060060760067060060067760
  | 7 => 0x77770070070770077070070770770077070077070770777070070070777077070770070770077077070070770077070070077770
  | _ => 0
def stab (s v : Nat) := ((stabPage (s*1+(v/2)/128)) >>> (4*((v/2)%128))) % 2^4
def normMul (u a : Nat) := min ((u*a)%420) (420-(u*a)%420)
def rank (a : Nat) := (420-a.gcd 420)*420+a
end FiniteModuli.OddMajority420
end

section
open Finset
namespace FiniteModuli.OddMajority420

theorem independent_flip {f : I→R} (h : Independent f) (sg : I→Bool) :
    Independent (fun i=>if sg i then -f i else f i) := by
  classical
  let flip (S : Finset I) := univ.filter (fun i=> (i∈S) ≠ (sg i=true))
  let K := ∑i : I,if sg i then f i else 0
  have sums (S : Finset I) :
      (∑i∈S,if sg i then -f i else f i)+K = ∑i∈flip S,f i := by
    have same : (∑i∈S,if sg i then -f i else f i)=
       ∑i : I,if i∈S then (if sg i then -f i else f i) else 0 := by simp
    rw [same]
    change _ + (∑i : I,_) = _
    rw [←Finset.sum_add_distrib,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases mem : i∈S <;> cases sg i <;> simp [mem]
  intro S T eq
  have same : flip S=flip T := h ((sums S).symm.trans ((congrArg (·+K) eq).trans (sums T)))
  ext i
  have mem : i∈flip S ↔ i∈flip T := by rw [same]
  cases bit : sg i with
  | false => simpa [flip,bit] using mem
  | true => exact not_iff_not.mp (by simpa [flip,bit] using mem)

theorem mag_cast (z : R) : (mag z : R) = if z.val≤210 then z else -z := by
  by_cases low : z.val≤210
  · rw [if_pos low,mag,Nat.min_eq_left (by omega),ZMod.natCast_zmod_val]
  · rw [if_neg low,mag,Nat.min_eq_right (by omega),Nat.cast_sub (Nat.le_of_lt z.val_lt),ZMod.natCast_self,
      zero_sub,ZMod.natCast_zmod_val]

theorem independent_mag {f : I→R} (h : Independent f) : Independent (fun i=>(mag (f i) : R)) := by
  have good:=independent_flip h (fun i=>decide (210<(f i).val))
  have eq : (fun i=>if decide (210<(f i).val) then -f i else f i)=(fun i=>(mag (f i):R)) := by
    funext i; rw [mag_cast]; by_cases h : (f i).val≤210 <;> simp_all
  exact eq ▸ good
end FiniteModuli.OddMajority420
end

section

namespace FiniteModuli.OddMajority420

theorem unit_mag (u : Rˣ) (v : R) : mag ((u:R)*v)=normMul (u:R).val (mag v) := by
  have negmag (z : R) : mag (-z)=mag z := by
    simp only [mag,ZMod.neg_val']
    by_cases zero : z.val=0
    · simp [zero]
    · have bound:=z.val_lt
      rw [Nat.mod_eq_of_lt (by omega : 420-z.val<420)]
      omega
  have asMag : mag ((u:R)*((mag v : Nat):R))=mag ((u:R)*v) := by
    rw [mag_cast];split
    · rfl
    · rw [mul_neg,negmag]
  rw [←asMag,mag,ZMod.val_mul,ZMod.val_natCast]
  have bound : mag v<420 := lt_of_le_of_lt (Nat.min_le_left _ _) v.val_lt
  simp only [Nat.mod_eq_of_lt bound,normMul]

theorem key_rank (v : R) : key v=rank (mag v) := by
  have same : ∀v : Fin 420, v.val.gcd 420=(min v.val (420-v.val)).gcd 420 := by decide +kernel
  unfold key rank
  rw [same ⟨v.val,v.val_lt⟩];rfl

def legal (v : Nat) := v<210 ∧ v%2=1 ∧ v.gcd 420≠1

theorem lawful {f : I→R} (law : Law f) (i : I) : legal (mag (f i)) ∧ domain.testBit (mag (f i))=true := by
  have h:=law.2.2 i
  have cop : (f i).val.gcd 420≠1 := fun m=>h.2 (by
    simpa only [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime (f i).val 420).mpr m)
  have ok : ∀v : Fin 420,v.val%2=1→v.val.gcd 420≠1→
    legal (min v.val (420-v.val)) ∧ domain.testBit (min v.val (420-v.val))=true := by
    unfold legal;decide +kernel
  exact ok ⟨_,(f i).val_lt⟩ h.1 cop

def basisRow (s a : Nat) :=
  let u:=advice s a
  let next:=stab s a
  u<420 && u.Coprime 420 && (units s).contains u && next<8 &&
    ((units next).all fun v=>(units s).contains v && normMul v a==a) &&
    (decide (rank a≤rank (normMul u a)) == (pick s).testBit a)

def edgeRow (s a c : Nat) := !(a != c && rank a≤rank (normMul (advice s c) c)) || (after s a).testBit c

theorem basis_ok (s : Fin 8) (a : Nat) (h : legal a) : basisRow s.val a=true := by
  have all : ∀s : Fin 8,∀a : Fin 210, legal a.val → basisRow s.val a.val=true := by
    unfold legal;decide +kernel
  exact all s ⟨a,h.1⟩ h

def tab (s : Nat) := (List.range 210).all fun a=> !domain.testBit a ||
  (List.range 210).all fun c=> !domain.testBit c || edgeRow s a c
def row (s : Nat) (h : tab s=true := by set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in decide +kernel) : PLift (tab s=true) := ⟨h⟩
private def e0 := row 0
private def e1 := row 1
private def e2 := row 2
private def e3 := row 3
private def e4 := row 4
private def e5 := row 5
private def e6 := row 6
private def e7 := row 7
theorem edge_ok (s : Fin 8) (a c : Nat) (ha : a<210) (hc : c<210) (ma : domain.testBit a=true) (mc : domain.testBit c=true) : edgeRow s.val a c=true := by
  have all : tab s.val=true := by
    fin_cases s
    · exact e0.down
    · exact e1.down
    · exact e2.down
    · exact e3.down
    · exact e4.down
    · exact e5.down
    · exact e6.down
    · exact e7.down
  have A:=List.all_eq_true.mp all a (List.mem_range.mpr ha)
  simp only [ma,Bool.not_true,Bool.false_or] at A
  simpa [mc] using List.all_eq_true.mp A c (List.mem_range.mpr hc)
end FiniteModuli.OddMajority420
end

section
open Finset
namespace FiniteModuli.OddMajority420
def rot (d w : Nat) := ((w <<< d) ||| (w >>> (420-d))) &&& (2^420-1)
def more (w d : Nat) := (w ||| rot d w) ||| rot (420-d) w
private theorem rotated {d b x : Nat} (hd : d ≤ 420) (h : (rot d b).testBit x=true) :
    ∃ t,b.testBit t=true ∧ (x : R)=(t : R)+d := by
  simp only [rot,Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,
    Bool.and_eq_true,Bool.or_eq_true] at h
  rcases h.1 with ⟨hle,hbit⟩|hbit
  · have le : d ≤ x := of_decide_eq_true hle
    exact ⟨x-d,hbit,by rw [←Nat.cast_add,Nat.sub_add_cancel le]⟩
  · exact ⟨420-d+x,hbit,by
      rw [←Nat.cast_add,show 420-d+x+d=420+x by omega,Nat.cast_add,ZMod.natCast_self,zero_add]⟩

def SumWord (f : I→R) (n w : Nat) : Prop := ∀x,w.testBit x=true →
    ∃S T : Finset I,(∀j∈S,j.val<n) ∧ (∀j∈T,j.val<n) ∧ (x:R)=(∑j∈S,f j)-(∑j∈T,f j)

theorem begin_word (f : I→R) : SumWord f 0 1 := by
  intro x bit
  have z : x=0 := by rw [show (1:Nat)=2^0 by decide,Nat.testBit_two_pow] at bit;simpa [eq_comm] using bit
  exact ⟨∅,∅,by simp,by simp,by simp [z]⟩

theorem more_word (f : I→R) (j : I) (v w : Nat) (val : (v:R)=f j) (small : v≤420)
    (old : SumWord f j.val w) : SumWord f (j.val+1) (more w v) := by
  intro x bit
  simp only [more,Nat.testBit_or,Bool.or_eq_true] at bit
  have grow {U : Finset I} (hi: ∀k∈U,k.val<j.val) : (∀k∈U,k.val<j.val+1) ∧
      (∀k∈insert j U,k.val<j.val+1) ∧ j∉U := by
    exact ⟨fun k hk=>Nat.lt_succ_of_lt (hi _ hk),fun k hk=>by
      rcases mem_insert.mp hk with rfl|h;exact Nat.lt_succ_self _;exact Nat.lt_succ_of_lt (hi _ h),
      fun h=>(Nat.lt_irrefl _ (hi j h))⟩
  rcases bit with (asIs|pos)|neg
  · obtain ⟨S,T,s,t,eq⟩:=old x asIs
    exact ⟨S,T,(grow s).1,(grow t).1,eq⟩
  · obtain ⟨q,m,eq⟩:=rotated small pos
    obtain ⟨S,T,s,t,ev⟩:=old q m
    refine ⟨insert j S,T,(grow s).2.1,(grow t).1,?_⟩
    rw [eq,ev,val,Finset.sum_insert (grow s).2.2];abel
  · obtain ⟨q,m,eq⟩:=rotated (Nat.sub_le 420 v) neg
    obtain ⟨S,T,s,t,ev⟩:=old q m
    refine ⟨S,insert j T,(grow s).1,(grow t).2.1,?_⟩
    rw [eq,ev,Nat.cast_sub small,ZMod.natCast_self,zero_sub,val,Finset.sum_insert (grow t).2.2];abel

theorem unseen {f : I→R} (ind : Independent f) {n w : Nat} (old : SumWord f n w)
    (j : I) (out : n≤j.val) (v : Nat) (val : (v:R)=f j) : w.testBit v=false := by
  by_contra! hit
  obtain ⟨S,T,s,t,eq⟩:=old v (Bool.eq_true_of_not_eq_false hit)
  have notT : j∉T := fun h=>Nat.not_lt_of_ge out (t j h)
  have notS : j∉S := fun h=>Nat.not_lt_of_ge out (s j h)
  have same : S=insert j T := ind (by
    change (∑i∈S,f i)=∑i∈insert j T,f i
    rw [Finset.sum_insert notT,←val,eq];abel)
  exact notS (same.symm ▸ Finset.mem_insert_self j T)

theorem mags_injective {f : I→R} (law : Law f) : Function.Injective (fun i=>mag (f i)) := by
  intro i j h
  have s : ({i} : Finset I)={j} := independent_mag law.1 (by simpa using congrArg (fun n : Nat=>(n:R)) h)
  exact Finset.singleton_injective s

end FiniteModuli.OddMajority420
end

section
open Finset
namespace FiniteModuli.OddMajority420
namespace Signs

private def total (f : I→R) (a : I) (t : Finset I) := ∑i∈t,(f i-f a)
private def rotn (d n : Nat) := ((n <<< d) ||| (n >>> (420-d))) &&& (2^420-1)
private def off (x a : Nat) := (x+420-a)%420
def reach (a : Nat) : List Nat → Nat×Bool
  | [] => (1,true)
  | x::xs =>
    let z := reach a xs
    if x=a then z else
      let shifted := rotn (off x a) z.1
      (z.1 ||| shifted,z.2 && (z.1 &&& shifted)==0)

private theorem rbits {d b x : Nat} (hd : d ≤ 420) (h : (rotn d b).testBit x=true) :
    ∃ t,b.testBit t=true ∧ (x : R)=(t : R)+d := by
  simp only [rotn,Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,
    Bool.and_eq_true,Bool.or_eq_true] at h
  rcases h.1 with ⟨hle,hbit⟩|hbit
  · have le : d ≤ x := of_decide_eq_true hle
    exact ⟨x-d,hbit,by rw [←Nat.cast_add,Nat.sub_add_cancel le]⟩
  · exact ⟨420-d+x,hbit,by
      rw [←Nat.cast_add,show 420-d+x+d=420+x by omega,Nat.cast_add,ZMod.natCast_self,zero_add]⟩

theorem reach_ok (Q : I → R) (cube : Anchored Q) (a : I) (l : List I) (nd : l.Nodup) :
    let z := reach (Q a).val (l.map (fun i => (Q i).val))
    (∀ t,z.1.testBit t=true → ∃ S : Finset I,S⊆l.toFinset ∧ a∉S ∧ (t:R)=total Q a S) ∧
      z.2=true := by
  induction l with
  | nil =>
    constructor
    · intro t h
      change (1:Nat).testBit t=true at h
      have eq : t=0 := by rw [show (1:Nat)=2^0 by decide,Nat.testBit_two_pow] at h;simpa [eq_comm] using h
      exact ⟨∅,by simp,by simp,by simp [eq,total]⟩
    · rfl
  | cons i ls ih =>
    let d := off (Q i).val (Q a).val
    let z := reach (Q a).val (ls.map (fun i => (Q i).val))
    have outside := (List.nodup_cons.mp nd).1
    obtain ⟨rep,ok⟩ := ih ((List.nodup_cons.mp nd).2)
    have sub {S : Finset I} (hs : S⊆ls.toFinset) : S⊆(i::ls).toFinset := by
      simpa using (hs.trans (Finset.subset_insert i _))
    by_cases equal : (Q i).val=(Q a).val
    · simp only [List.map_cons,reach,equal,if_true]
      exact ⟨fun t h => by obtain ⟨S,ss,aa,hh⟩ := rep t h;exact ⟨S,sub ss,aa,hh⟩,ok⟩
    · have ia : a≠i := fun eq => equal (eq ▸ rfl)
      have cast : (d : R)=Q i-Q a := by
        rw [show d=off (Q i).val (Q a).val from rfl,off,ZMod.natCast_mod,
          Nat.cast_sub (by have := ZMod.val_lt (Q a);omega),Nat.cast_add,ZMod.natCast_self,
          add_zero,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
      have translated {t : Nat} (h : (rotn d z.1).testBit t=true) :
          ∃ S : Finset I,S⊆ls.toFinset ∧ a∉S ∧ (t:R)=total Q a (insert i S) := by
        obtain ⟨v,hit,e⟩ := rbits (Nat.mod_lt _ (by decide : 0 < 420)).le h
        obtain ⟨S,ss,aa,vv⟩ := rep v hit
        have im : i∉S := fun m => outside (List.mem_toFinset.mp (ss m))
        refine ⟨S,ss,aa,?_⟩
        change (t:R)=(v:R)+d at e
        change _=∑ j∈insert i S,(Q j-Q a)
        rw [e,cast,vv,Finset.sum_insert im]
        exact add_comm _ _
      simp only [List.map_cons,reach,equal,if_false]
      constructor
      · intro t hit
        rcases (by simpa only [Nat.testBit_or,Bool.or_eq_true] using hit :
          z.1.testBit t=true ∨ (rotn d z.1).testBit t=true) with old|more
        · obtain ⟨S,ss,aa,eq⟩ := rep t old
          exact ⟨S,sub ss,aa,eq⟩
        · obtain ⟨S,ss,aa,eq⟩ := translated more
          exact ⟨insert i S,Finset.insert_subset (by simp) (sub ss),by simp [ia,aa],eq⟩
      · have disjoint : (z.1 &&& rotn d z.1)=0 := by
          apply Nat.eq_of_testBit_eq
          intro t
          simp only [Nat.testBit_and,Nat.zero_testBit]
          cases h : z.1.testBit t with
          | false => rfl
          | true =>
            apply Bool.eq_false_iff.mpr
            intro h'
            obtain ⟨S,ss,aa,eq⟩ := rep t h
            obtain ⟨T,ts,ab,et⟩ := translated (by simpa using h')
            have bad := cube a S (insert i T) aa (by simp [ia,ab]) (eq.symm.trans et)
            exact outside (List.mem_toFinset.mp (ss (bad.symm ▸ Finset.mem_insert_self i T)))
        change (z.2 && (z.1 &&& rotn d z.1)==0)=true
        rw [disjoint,ok];rfl


private def advance (a x w : Nat) :=
  if x=a then (w,true) else
    let v:=rotn (off x a) w
    (w ||| v,(w &&& v)==0)

private theorem reach_more (a x : Nat) (xs : List Nat) :
    reach a (x::xs) = ((advance a x (reach a xs).1).1, (reach a xs).2 && (advance a x (reach a xs).1).2) := by
  by_cases eq : x=a <;> simp [reach,advance,eq]

private def signpath (a : Nat) : List Nat → List Nat → Nat → Bool
  | [],seen,_ => (seen.reverse.drop 1).all fun z=>(reach z seen).2
  | m::ms,seen,w =>
    let go (v : Nat) :=
      let t:=advance a v w
      t.2 && signpath a ms (v::seen) t.1
    go m || go (420-m)

private theorem live {f : I→R} (cube : Anchored f) (a : I) (l seen : List I)
    (nd : (seen.reverse++l).Nodup) : signpath (f a).val (l.map fun i=>mag (f i))
      (seen.map fun i=>(f i).val) (reach (f a).val (seen.map fun i=>(f i).val)).1=true := by
  induction l generalizing seen with
  | nil =>
    apply List.all_eq_true.mpr
    intro x hx
    have mem := (List.drop_sublist 1 _).subset hx
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp (List.mem_reverse.mp mem)
    exact (reach_ok f cube i seen (by simpa using nd)).2
  | cons i l ih =>
    have nd' : ((i::seen).reverse++l).Nodup := by simpa [List.reverse_cons,List.append_assoc] using nd
    have pre : (i::seen).Nodup := List.nodup_reverse.mp (List.nodup_append.mp nd').1
    let w:=(reach (f a).val (seen.map fun i=>(f i).val)).1
    let t:=advance (f a).val (f i).val w
    have eq:=reach_more (f a).val (f i).val (seen.map fun i=>(f i).val)
    have ok:=(reach_ok f cube a (i::seen) pre).2
    simp only [List.map_cons,eq,Bool.and_eq_true] at ok
    have pass : t.2=true := ok.2
    have rest:=ih (i::seen) nd'
    simp only [List.map_cons,eq] at rest
    have pos : (f i).val=mag (f i) ∨ (f i).val=420-mag (f i) := by
      unfold mag
      have lt:=(f i).val_lt
      omega
    have score : (t.2 && signpath (f a).val (l.map fun j=>mag (f j))
        ((f i).val::seen.map fun j=>(f j).val) t.1) = true := by rw [pass];exact rest
    simp only [List.map_cons,signpath,Bool.or_eq_true]
    rcases pos with lo|hi
    · left;simpa only [←lo,t,w] using score
    · right;simpa only [←hi,t,w] using score

end Signs

def terminal : List Nat → Bool
  | []=>false
  | m::ms=> !Signs.signpath m ms [m] 1

private theorem terminal_first {f : I→R} (h : Anchored f) (first : mag (f 0)=(f 0).val) :
    terminal (List.ofFn fun i=>mag (f i))=false := by
  let l:=List.ofFn (fun i : Fin 7=>i.succ)
  have nd : (([0]:List I).reverse++l).Nodup := by decide +kernel
  have e:List.ofFn (fun i=>mag (f i))=mag (f 0)::l.map (fun i=>mag (f i)) := by
    rw [List.ofFn_succ];simp [l]
  rw [e,terminal,first]
  have q:=Signs.live h 0 l [0] nd
  simpa [Signs.reach] using q

theorem terminal_of_law (f : I→R) (h : Law f) : terminal (List.ofFn fun i=>mag (f i))=false := by
  by_cases sm : (f 0).val≤210
  · exact terminal_first h.2.1 (by unfold mag;omega)
  let g : I→R:=fun i=> -f i
  have gcu : Anchored g := by
    intro a s t sa ta eq
    apply h.2.1 a s t sa ta
    have pt (i : I) : g i-g a= -(f i-f a)  := by change -f i - -f a = -(f i-f a); abel
    simpa only [pt,Finset.sum_neg_distrib,neg_inj] using eq
  have magn : ∀x:R,mag (-x)=mag x := by decide +kernel
  have small : ∀x:R,210<x.val → mag (-x)=(-x).val := by decide +kernel
  have e := terminal_first (f:=g) gcu (small (f 0) (by omega))
  simpa only [g,magn] using e

end FiniteModuli.OddMajority420
end

section
open Finset
namespace FiniteModuli.OddMajority420.LowBits
def enough : Nat → Nat → Bool
  | 0,_=>true
  | k+1,b=>b != 0 && enough k (b &&& (b-1))
private theorem survives {b i j : Nat} (small : i<j) (hi : b.testBit i=true)
    (hj : b.testBit j=true) : (b &&& (b-1)).testBit j=true := by
  let d:=2^j
  have bd : 0<d := by simp [d]
  have pos : 0<b%d := by
    by_contra! h
    have z : b%d=0 := by omega
    have hb : (b%d).testBit i=true := by simp [d,Nat.testBit_mod_two_pow,small,hi]
    simp [z] at hb
  have eq : (b-1)/d = b/d := by
    have split:=Nat.mod_add_div b d
    have lt:=Nat.mod_lt b bd
    have replace : b-1=d*(b/d)+(b%d-1) := by omega
    have hz : (b%d-1)/d=0 := Nat.div_eq_of_lt (by omega)
    rw [replace,Nat.mul_add_div bd,hz,Nat.add_zero]
  rw [Nat.testBit_and,hj,Bool.true_and,Nat.testBit_eq_decide_div_mod_eq]
  rw [Nat.testBit_eq_decide_div_mod_eq] at hj
  simpa only [show (b-1)/2^j=b/2^j from eq] using hj
theorem enough_of_set {k b : Nat} (S : Finset Nat) (bound : k≤S.card)
    (mem : ∀i∈S,b.testBit i=true) : enough k b=true := by
  induction k generalizing S b with
  | zero=>rfl
  | succ k ih=>
    have nzS : S.Nonempty := Finset.card_pos.mp (by omega)
    let i:=S.min' nzS
    have hi : i∈S := Finset.min'_mem _ _
    have nz : b≠0 := by intro e;have h:=mem i hi;simp [e] at h
    rw [enough,Bool.and_eq_true]
    refine ⟨bne_iff_ne.mpr nz,ih (S.erase i) (by have:=Finset.pred_card_le_card_erase (s:=S) (a:=i); omega) ?_⟩
    intro j hj
    obtain ⟨ne,m⟩:=Finset.mem_erase.mp hj
    exact survives (lt_of_le_of_ne (Finset.min'_le S j m) ne.symm) (mem i hi) (mem j m)
end FiniteModuli.OddMajority420.LowBits
end

section
namespace FiniteModuli.OddMajority420.LowBits
def index (x : Nat) := (0x696a946b1b95226cbf1c39962723466d5ec0311d4d3a7e979f2818244a470a6e645fa6c10d32521e7a4eb93b717f1398ada089296719bd255c4b9d48620b786fab655a60a9a73fc2410eca33c453cf1f437b074f10ba753ccc72b2803514b599c6ae8fa1558a832ad168931a21be3826455d304c7d9e17490963a50c5179b87012ac8866bc5b9c6177aa59a83e40c9c3ce42060f74cbb134b4c58e5482d0922037442f7c1608a450b71187bb9b76583dc8cd0573b0b38d8191362e15a3b6869a57c704af8c902da28556038b2c84022b010000 >>> (8*(x%211))) %256
def allBits (f : Nat → Bool) : Nat → Nat → Bool
  | 0,b=>b==0
  | k+1,b=>
    if b=0 then true else
      let t:=b &&& (b-1)
      let bit:=b ^^^ t
      let i:=index bit
      bit==1<<<i && f i && allBits f k t
theorem allBits_at {f : Nat→Bool} {fuel b j : Nat} (h : allBits f fuel b=true)
    (hit : b.testBit j=true) : f j=true := by
  induction fuel generalizing b with
  | zero=>simp only [allBits,beq_iff_eq] at h;subst b;simp at hit
  | succ k ih=>
    have nz : b≠0 := by intro e;subst b;simp at hit
    simp only [allBits,if_neg nz,Bool.and_eq_true,beq_iff_eq] at h
    let t:=b &&& (b-1)
    let i:=index (b ^^^ t)
    have bit : b ^^^ t=1<<<i := h.1.1
    by_cases e:j=i
    · exact e ▸ h.1.2
    apply ih h.2
    have eq:=congrArg (fun w : Nat=>w.testBit j) bit
    rw [Nat.testBit_xor,Nat.one_shiftLeft,Nat.testBit_two_pow_of_ne (Ne.symm e),hit] at eq
    cases z:t.testBit j <;> simp_all
end FiniteModuli.OddMajority420.LowBits
end

section
namespace FiniteModuli.OddMajority420

structure State where
  group : Nat
  free : Nat
  differences : Nat
  taken : List Nat
def start : State := ⟨0,domain,1,[]⟩
def options (t : State) := t.free &&& pick t.group
def append (t : State) (a : Nat) : State :=
  let ds:=more t.differences a
  let keep:=t.free &&& after t.group a
  ⟨stab t.group a,keep ^^^ (keep &&& ds),ds,a::t.taken⟩

end FiniteModuli.OddMajority420
end

section
open Finset
namespace FiniteModuli.OddMajority420

private theorem basis {s a : Nat} (hs : s<8) (ha : legal a) :
    advice s a<420 ∧ (advice s a).Coprime 420 ∧ advice s a∈units s ∧ stab s a<8 ∧
    (∀v∈units (stab s a),v∈units s ∧ normMul v a=a) ∧
    (decide (rank a≤rank (normMul (advice s a) a))=(pick s).testBit a) := by
  have h:=basis_ok ⟨s,hs⟩ a ha
  simp only [basisRow,Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem,List.all_eq_true,beq_iff_eq] at h
  exact ⟨h.1.1.1.1.1,h.1.1.1.1.2,h.1.1.1.2,h.1.1.2,h.1.2,h.2⟩

structure Fits (f : I→R) (n : Nat) (t : State) : Prop where
  group : t.group<8
  fix : ∀v∈units t.group,∀i : I,i.val<n→normMul v (mag (f i))=mag (f i)
  live : ∀j : I,n≤j.val→t.free.testBit (mag (f j))=true
  sums : SumWord (fun j=>(mag (f j):R)) n t.differences
  values : t.taken.reverse=(List.ofFn fun j=>mag (f j)).take n

theorem fits_start {f : I→R} (h : Law f) : Fits f 0 start :=
  ⟨by decide,fun _ _ _ lo=>by omega,fun j _=>(lawful h j).2,begin_word _,rfl⟩

private theorem lower {f : I→R} (h : Law f) (normal : Normal f) {n : I} {t : State}
    (fit : Fits f n.val t) (j : I) (le : n≤j) :
    rank (mag (f n))≤rank (normMul (advice t.group (mag (f j))) (mag (f j))) := by
  let a:=mag (f j)
  let v:=advice t.group a
  have g:=basis fit.group (lawful h j).1
  let U : Rˣ := ZMod.unitOfCoprime v g.2.1
  have repr : (U:R).val=v := by
    change ((v:ZMod 420).val)=v
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt g.1]
  have mn:=normal n j le U (fun i hi=>by
    rw [unit_mag,repr]
    exact fit.fix v g.2.2.1 i hi)
  simpa only [key_rank,unit_mag,repr] using mn

theorem selected {f : I→R} (h : Law f) (normal : Normal f) {n : I} {t : State}
    (fit : Fits f n.val t) : (options t).testBit (mag (f n))=true := by
  have g:=basis fit.group (lawful h n).1
  have p:=g.2.2.2.2.2.symm.trans (decide_eq_true (lower h normal fit n le_rfl))
  simpa [options,Nat.testBit_and,fit.live n le_rfl] using p

theorem retain {f : I→R} (h : Law f) (normal : Normal f) {n : I} {t : State}
    (fit : Fits f n.val t) : Fits f (n.val+1) (append t (mag (f n))) := by
  let a:=mag (f n)
  let q:=append t a
  let m : I→R:=fun i=>(mag (f i):R)
  have la:=lawful h n
  have g:=basis fit.group la.1
  have sd:=more_word m n a t.differences rfl (by have lim:=la.1.1;omega) fit.sums
  refine ⟨g.2.2.2.1,?_,?_,sd,?_⟩
  · intro v mem i hi
    obtain ⟨was,same⟩:=g.2.2.2.2.1 v mem
    by_cases eq : i=n
    · subst i;exact same
    · apply fit.fix v was
      have facts:=i.isLt
      have diff:=Fin.val_ne_of_ne eq
      omega
  · intro j hj
    let c:=mag (f j)
    have lc:=lawful h j
    have ne : n≠j := by intro eq;subst j;omega
    have sep : a≠c := fun eq=>ne (mags_injective h eq)
    have lo:=lower h normal fit j (by exact Nat.le_of_succ_le hj)
    have e:=edge_ok ⟨t.group,fit.group⟩ a c la.1.1 lc.1.1 la.2 lc.2
    have adj : (after t.group a).testBit c=true := by simpa [edgeRow,sep,lo,a,c] using e
    have absent:=unseen (independent_mag h.1) sd j hj c rfl
    change ((t.free &&& after t.group a) ^^^ ((t.free &&& after t.group a) &&& more t.differences a)).testBit c=true
    have prev : t.free.testBit c=true:=fit.live j (Nat.le_of_succ_le hj)
    simp [Nat.testBit_xor,Nat.testBit_and,prev,adj,absent]
  · change (a::t.taken).reverse=_
    rw [List.reverse_cons,fit.values]
    simpa only [List.getElem_ofFn,a] using (List.take_succ_eq_append_getElem (show n.val<(List.ofFn (fun j=>mag (f j))).length by rw [List.length_ofFn];exact n.isLt)).symm

end FiniteModuli.OddMajority420
end

section
namespace FiniteModuli.OddMajority420.Chunks
def after (s v : Nat) := OddMajority420.after s v
def options (t : State) := t.free &&& pick t.group
def append (t : State) (a : Nat) : State :=
  let ds:=more t.differences a
  let keep:=t.free &&& after t.group a
  ⟨stab t.group a,keep ^^^ (keep &&& ds),ds,a::t.taken⟩

private def each (f : Nat→Bool) : Nat→Nat→Bool
  | 0,b => b==0
  | n+1,b => if b=0 then true else
    let i:=LowBits.index (b ^^^ (b &&& (b-1)))
    f i && each f n (b ^^^ (1<<<i))

private theorem each_at {f : Nat→Bool} {fuel b i : Nat} (h : each f fuel b=true)
    (hit : b.testBit i=true) : f i=true := by
  induction fuel generalizing b with
  | zero=>simp only [each,beq_iff_eq] at h;subst b;simp at hit
  | succ k ih=>
    have nz : b≠0 := by intro e;subst b;simp at hit
    rw [each,if_neg nz,Bool.and_eq_true] at h
    by_cases hi : i=LowBits.index (b ^^^ (b &&& (b-1)))
    · exact hi ▸ h.1
    · exact ih h.2 (by simpa [Nat.testBit_xor,Nat.one_shiftLeft,
        Nat.testBit_two_pow_of_ne (Ne.symm hi)] using hit)

private def delta (d a : Nat) := (d <<< a) ||| (d >>> a) ||| (d >>> (420-a))
private def sevenFree (free d a : Nat) :=
  let keep := free &&& limits a
  keep ^^^ (keep &&& delta d a)

def seven : Nat → Nat → Nat → List Nat → Bool
  | 0,_,_,l => terminal l.reverse
  | n+1,free,d,l => each (fun a=>
      let fresh:=sevenFree free d a
      if LowBits.enough n fresh then seven n fresh (more d a) (a::l) else true) 210 free

def walk : Nat → State → Bool
  | 0,t=>terminal t.taken.reverse
  | n+1,t=>if t.group=7 then seven (n+1) t.free t.differences t.taken else LowBits.allBits (fun a=>
      let y:=append t a
      if LowBits.enough n y.free then walk n y else true) 210 (options t)

end FiniteModuli.OddMajority420.Chunks
end

section
namespace FiniteModuli.OddMajority420.Chunks
private def seedPage : Nat → Nat
  | 0 => 0x8281a8804140d14020a06720105033300828193804140c84020a0636010503090000b48180004546c00022a1200011503000087be800043d7c00021e4e00010f210000878d800043c2400021e060001071b0000838480004173400020b720001059b000082c88000415f400020abe000105270000829080004146c00020a1200010399000081c6800040e04000206f600010375000081b7800040d8c000206ba00010357000081a8800040d14000206720001033300008193800040c840002063600010309
  | 1 => 0x82a0be8041505cc020a82be010541550082a093804150484020a8236010541090082a08180414df34020a6f720105379b00829bc880414ddf4020a6ee60105375f00829baa80414dd04020a6e4e0105372100829b8d80414dc24020a6e06010519cd00828cdc80414666c020a33220105197d00828cb980414657c020a32aa0105194100828c9b80414649c020a32420105191b00828c8480414640c020a073e01050399008281c6804140e04020a06f601050375008281b7804140d8c020a06ba01050357
  | 2 => 0x83828d8041c1464020e0a1201070503008381cf8041c0e64020e071a01070381008381bd8041c0dd4020e06de01070363008381ae8041c0d5c020e06a2010703450083819c8041c0ccc020e064e010703210083818d8041c0c24020ae79a010573b90082b9cd80415ce44020ae6fa010573270082b99080415cc6c020ae612010573030082aae68041556e4020aab36010555910082aabe8041555cc020aaabe010555270082aa9080415546c020aaa12010555030082a0e68041506e4020a833601054191
  | 3 => 0x838ce68041c666c020e33320107199100838cc68041c6604020e32f60107197500838cb78041c658c020e32be0107195d00838cab8041c6554020e32a20107194500838c9c8041c64cc020e324e0107192100838c8d8041c6424020e3206010705cd008382dc8041c166c020e0b3201070591008382c68041c1604020e0afa0107057b008382ba8041c15cc020e0ade01070563008382af8041c1574020e0aae01070555008382a88041c1514020e0a82010705390083829b8041c14cc020e0a4e01070521
  | 4 => 0x83d08d8041e8464020f42120107a1030083c2e58041e1684020f0a4e0107851b0083c28c8041e1424020f0a06010777cb0083bbd08041dde14020eee4e0107771b0083bb8c8041ddc24020eee0601075bcb0083add08041d6e14020eb6ee01075b270083ad8d8041d6c64020eb61201075b030083a6e58041d3684020e9b0a01074d770083a6ad8041d349c020e9a3601074d190083a6848041d340c020e6396010731a1008398c28041cc5dc020e62b60107314d0083988d8041cc464020e621201073103
  | 5 => 0x8783cf8043c1e6c021e0f32010f0791008783c68043c1e04021e0efa010f077b008783ba8043c1dcc021e0ede010f0763008783af8043c1d74021e0eae010f0751008783a28043c1ce4021e0e66010f0727008783908043c1c6c021e0e12010f0703008782e68043c16e4021e0b36010f0591008782be8043c15cc021e0abe010f0555008782a08043c14dc021e0a4e010f05210087828d8043c1464021e0a12010f05030083e5938041f2c6c020f96320107cb090083e5828041f2c0c020f43960107a127
  | 6 => 0x87a0938043d0484021e8236010f41090087a0818043cdf34021e6f72010f379b00879bbe8043cdd7c021e6eaa010f374100879b938043cdc84021e6e36010f370900879b818043cb70c021e5b4a010f2d87008796be8043cb57c021e5a96010f2d410087969b8043cb49c021e5a42010f2d1b0087968c8043cb424021e5a0a010f2d0300878ce68043c66e4021e3336010f197d00878cb98043c657c021e32aa010f194100878c9b8043c649c021e3242010f191b00878c848043c640c021e0f9a010f07b9
  | 7 => 0x87e18c8043f0c24021f860a010fc3030087d2e18043e95f4021f4abe010fa5410087d29b8043e949c021f4a42010fa51b0087d28c8043e9424021f4a0a010fa5030087c3e18043e1e94021f0efa010f875f0087c3a08043e1cdc021f0e4e010f87210087c38d8043e1c64021f0e12010f87050087c3818043d2f0c021e974a010f4b870087a5be8043d2d7c021e9682010f4b370087a5938043d2c84021e9636010f4b190087a5848043d2c14021e9606010f41cd0087a0dc8043d066c021e82fa010f415f
  | 8 => 0x8a83c2804541ddc022a0eb60115074d008a8398804541c9c022a0e3601150719008a8384804541c14022a0e06011505cd008a82dc80454167c022a0b3601150599008a82c8804541634022a0b020115057d008a82bd8045415d4022a0ae60115056f008a82b180454157c022a0aba01150557008a82aa804541544022a0a8a01150541008a829c8045414dc022a0a6601150527008a829080454146c022a0a3201150509008a82818043f0df4021f86be010fc3410087e19b8043f0c9c021f8642010fc31b
  | 9 => 0x8aa68c804553424022a9a0a01154d03008a9fde80454fe4c022a7eee01153f4d008a9f9880454fc6c022a7e1201153f07008a9f8280454fc0c022a6396011531a1008a98bb80454c56c022a629a01153127008a988d80454c464022a621201153103008a87cf804543e64022a1f1a01150f81008a87be804543dec022a1eea01150f6f008a87b1804543d7c022a1eba01150f57008a87a8804543d14022a1e8201150f39008a8799804543c9c022a1e4201150f1b008a8784804543c0c022a0f96011507a1
  | 10 => 0x9182818048c0e7c024607320123038d009181c08048c0dec024606ea0123036f009181b18048c0d74024606ae01230351009181a28048c0ce40246066601230327009181908048c0c6c024606120115bd77008adea680456f4c4022b7a4e0115bd1b008ade8480456f41c022b7a0a0115bd03008ac9de804564ddc022b269a01159331008ac993804564c6c022b261201159307008ac982804564c0c022aef4201157727008abb8d80455dc64022aee1201157703008aa6e5804553684022a9a4e01154d1b
  | 11 => 0x918a828048c540c02461f9a01230fb9009187d28048c3e6c02461f2201230f87009187be8048c3dcc02461ebe01230f4b009187a08048c3cb402461e4e01230f210091878d8048c3c6402461e1201230f05009187818048c1f2c02460f4201230785009183bb8048c1d6c02460e9a012307310091838d8048c1c6402460e1201230705009183818048c173402460b720123059b009182c88048c15f402460ae60123055f009182aa8048c150402460a6e01230527009182908048c146c02460a3201230509
  | 12 => 0xb482af805a4155402d20a820169053700b48293805a4148402d20a360169051900b48284805a4140c02475e620123af190091d7838048ebc1402475e06012331cb009198c28048cc5dc0246624e0123311b0091988c8048cc4240246620a0123310300918ce68048c666c024633220123195f00918caa8048c649c024632420123191b00918c848048c640c02462b96012315a100918ac98048c561402462aee0123155b00918aa68048c54fc02462a620123152700918a8d8048c546402462a1201231507
  | 13 => 0x83988281805a48cc402d246320169231500b49187805a48c1c02d2460a0169230300b48ade805a4564c02d22aee0169154d00b48a9f805a454c402d22a4e0169151b00b48a84805a4541c02d22a0601690fa500b487c3805a43df402d21ebe01690f4b00b487a0805a43cb402d21e4e01690f2100b4878d805a43c6402d21e1201690f0500b48781805a41e8402d20f0a0169077700b483ad805a41d3402d20e620169072700b4838d805a41c2402d20e06016905b900b482cd805a4164402d20afa01690573
  | 14 => 0x83a682bec1d3415ee0e9a0aeb074d057383a682b7c1d34158e0e9a0abf074d055d83a682abc1d3415560e9a0aa3074d054583a6829cc1d3414de0e9a0a67074d052783a68290c1d34146e0e9a0a33074d050983a68281c1cc417360e620b730731059b839882ccc1cc416460e620b1b07310581839882bec1cc415ee0e620aeb07310573839882b7c1cc4158e0e620abf0731055d839882abc1cc415560e620aa307310545839882a0c1cc414e60e620a6f0731052783988290c1cc4146e0e620a3307310509
  | 15 => 0x83bb82aac1ddc15460eee0a8b0777054183bb829cc1ddc14de0eee0a670777052783bb8290c1ddc146e0eee0a330777050983bb8281c1d6c17360eb60b73075b059b83ad82ccc1d6c16460eb60b1b075b058183ad82bec1d6c15ee0eb60aeb075b057383ad82b7c1d6c158e0eb60abf075b055783ad82aac1d6c15460eb60a8b075b054183ad829cc1d6c14de0eb60a67075b052783ad8290c1d6c146e0eb60a33075b050983ad8281c1d3417360e9a0b73074d059b83a682ccc1d3416460e9a0b1b074d0581
  | 16 => 0x83d0828cc1e8414260f420a07078505cd83c282dcc1e14167e0f0a0b370785059983c282c6c1e1416060f0a0afb0785057b83c282bac1e1415ce0f0a0adf0785056383c282afc1e1415760f0a0aaf0785055583c282a8c1e1415160f0a0a830785053983c2829bc1e1414ce0f0a0a4f0785052183c2828dc1e1414660f0a0a130785050383bb82e6c1ddc16e60eee0b3f0777059b83bb82ccc1ddc16460eee0b1b0777058183bb82bec1ddc15ee0eee0ae70777056f83bb82b1c1ddc157e0eee0abb07770557
  | 17 => 0x878382c6c3c1c16061e0e0afb0f07057b878382bac3c1c15ce1e0e0adf0f070563878382afc3c1c15761e0e0aaf0f070555878382a8c3c1c15161e0e0a830f0705398783829bc3c1c14ce1e0e0a4f0f0705218783828cc3c1c14260f420b9b07a105b983d082cdc1e8416660f420b2307a1058d83d082c0c1e8415f60f420af707a1057583d082b9c1e8415be0f420ac707a1055f83d082aec1e84155e0f420aab07a1055183d082a2c1e8415060f420a7307a1053783d08299c1e84149e0f420a4307a1051b
  | 18 => 0x878398abc3c1cc5561e0e62a30f07314d878398a2c3c1cc5061e0e626f0f07313387839893c3c1cc4861e0e62330f07310987839882c3c1cc40e1e0e339b0f0719b987838cd5c3c1c667e1e0e33370f07199987838cc8c3c1c66361e0e33030f07197d87838cbdc3c1c65d61e0e32e70f07196f87838cb1c3c1c657e1e0e32bb0f07195787838caac3c1c65461e0e328b0f07194187838c9cc3c1c64de1e0e32670f07192787838c8dc3c1c64261e0e0b9b0f0705b9878382cfc3c1c166e1e0e0b330f070591
  | 19 => 0x87839be6c3c1cdee61e0e6f3f0f07379b87839bccc3c1cde461e0e6f1b0f07378187839bbec3c1cddee1e0e6eeb0f07377387839bb7c3c1cdd8e1e0e6ebf0f07375d87839babc3c1cdd561e0e6ea30f07374587839ba0c3c1cdce61e0e6e670f07372787839b8dc3c1cdc261e0e6e070f0731cd878398e5c3c1cc6e61e0e63430f07319f878398cdc3c1cc6661e0e63230f07318d878398c2c3c1cc6061e0e62fb0f07317b878398bbc3c1cc5d61e0e62e70f07316f878398b1c3c1cc57e1e0e62bb0f07315b
  | 20 => 0x8783a6c2c3c1d36061e0e9afb0f074d7b8783a6bbc3c1d35d61e0e9ae70f074d6f8783a6afc3c1d35761e0e9ab70f074d578783a6a8c3c1d35061e0e9a730f074d338783a693c3c1d34861e0e9a370f074d198783a684c3c1d34161e0e9a070f0741cd8783a0dcc3c1d067e1e0e83370f0741998783a0c8c3c1d06361e0e83030f07417d8783a0bdc3c1d05d61e0e82e70f07416f8783a0b1c3c1d057e1e0e82bb0f0741558783a0a8c3c1d05161e0e82670f0741278783a090c3c1d046e1e0e82130f074103
  | 21 => 0x8783ada8c3c1d6d061e0eb6730f075b378783ad99c3c1d6c9e1e0eb6430f075b1b8783ad8cc3c1d6c261e0eb60b0f075b038783aae6c3c1d56e61e0eab570f07559f8783aacdc3c1d56661e0eab230f07558d8783aac0c3c1d55f61e0eaaf70f0755758783aab9c3c1d55be1e0eaac70f07555f8783aaabc3c1d55461e0eaa8b0f0755398783aa99c3c1d549e1e0eaa430f07551b8783aa84c3c1d540e1e0e9b9b0f074dcb8783a6dcc3c1d36ae1e0e9b430f074d9f8783a6cdc3c1d36661e0e9b230f074d8d
  | 22 => 0x8783bbccc3c1dde461e0eef0b0f0777818783bbbec3c1dddee1e0eeeeb0f0777738783bbb1c3c1ddd7e1e0eeebb0f0777578783bbaac3c1ddd461e0eee8b0f0777418783bb9cc3c1ddcde1e0eee670f0777278783bb90c3c1ddc6e1e0eee330f0777098783bb82c3c1ddc0e1e0eb79b0f075bcb8783addcc3c1d6eae1e0eb7430f075b9f8783adcdc3c1d6e661e0eb7230f075b8d8783adc2c3c1d6e061e0eb6fb0f075b7b8783adbbc3c1d6dd61e0eb6e70f075b6f8783adafc3c1d6d761e0eb6af0f075b55
  | 23 => 0x8783d0a0c3c1e84e61e0f426f0f07a1338783d093c3c1e84861e0f42370f07a1198783d084c3c1e84161e0f42070f0785cd8783c2e5c3c1e16e61e0f0b570f0785a18783c2cfc3c1e16661e0f0b230f0785818783c2bdc3c1e15d61e0f0ae70f0785638783c2afc3c1e15761e0f0aaf0f0785558783c2a8c3c1e15161e0f0a830f0785398783c29bc3c1e14ce1e0f0a4f0f0785218783c28dc3c1e14661e0f0a130f0785058783c281c3c1ddf361e0eef970f0777b98783bbd5c3c1dde861e0eef3f0f07779b
  | 24 => 0x8783e5cdc3c1f2e661e0f97230f07cb8d8783e5c0c3c1f2df61e0f96f70f07cb758783e5b9c3c1f2dbe1e0f96c70f07cb5f8783e5aec3c1f2d5e1e0f96ab0f07cb518783e5a2c3c1f2d061e0f96730f07cb378783e599c3c1f2c9e1e0f96430f07cb1b8783e58cc3c1f2c261e0f960b0f07cb038783d0e6c3c1e872e1e0f43730f07a19f8783d0cdc3c1e86461e0f431b0f07a1818783d0bec3c1e85ee1e0f42eb0f07a1738783d0b7c3c1e858e1e0f42bf0f07a15d8783d0abc3c1e85561e0f42a30f07a145
  | 25 => 0x87a58390c3d2c1c6e1e960e330f4b070987a58382c3d2c1c0e1e5a0f9b0f2d07cb879683dcc3cb41e861e5a0f3f0f2d079b879683ccc3cb41e461e5a0f1b0f2d0785879683c0c3cb41df61e5a0ef70f2d0777879683bac3cb41dce1e5a0edf0f2d0763879683afc3cb41d761e5a0eb70f2d0757879683aac3cb41d461e5a0e9b0f2d0745879683a0c3cb41ce61e5a0e6f0f2d073387968398c3cb41c9e1e5a0e430f2d071b8796838cc3cb41c261e5a0e0b0f2d07038783e5e6c3c1f2ee61e0f97570f07cb9f
  | 26 => 0x87c383aac3e1c1d461f0e0e9b0f87074587c383a0c3e1c1ce61f0e0e6f0f87073387c38398c3e1c1c9e1f0e0e430f87071b87c3838cc3e1c1c261f0e0e0b0f87070387a583e6c3d2c1f2e1e960f730f4b07ab87a583d0c3d2c1e6e1e960f330f4b079187a583c6c3d2c1e161e960f030f4b077d87a583bdc3d2c1dde1e960eeb0f4b077387a583b7c3d2c1d8e1e960ebf0f4b075d87a583adc3d2c1d5e1e960eab0f4b075187a583a6c3d2c1d161e960e830f4b073987a5839bc3d2c1cce1e960e630f4b0727
  | 27 => 0x87d283bbc3e941dd61f4a0ee70fa5076f87d283b1c3e941d7e1f4a0ebb0fa5075b87d283abc3e941d561f4a0ea30fa5074d87d283a2c3e941d061f4a0e730fa5073787d28399c3e941cc61f4a0e4f0fa5072187d2838dc3e941c661f4a0e130fa5070587d28381c3e1c1f361f0e0f970f8707b987c383d5c3e1c1e861f0e0f3f0f87079b87c383ccc3e1c1e461f0e0f1b0f87078587c383c0c3e1c1df61f0e0ef70f87077787c383bac3e1c1dce1f0e0edf0f87076387c383afc3e1c1d761f0e0eb70f870757
  | 28 => 0x87e183cfc3f0c1e6e1f860f330fc3079187e183c6c3f0c1e161f860f030fc3077d87e183bdc3f0c1dde1f860eeb0fc3077387e183b7c3f0c1d8e1f860ebf0fc3075d87e183adc3f0c1d5e1f860eab0fc3075187e183a6c3f0c1d161f860e830fc3073987e1839bc3f0c1cce1f860e630fc3072787e18390c3f0c1c6e1f860e330fc3070987e18382c3f0c1c0e1f4a0f9b0fa507cb87d283dcc3e941eae1f4a0f430fa5079f87d283cdc3e941e661f4a0f230fa5078d87d283c2c3e941e061f4a0efb0fa5077b
  | 29 => 0x8a8783a6c543c1d162a1e0e83150f07398a87839bc543c1cce2a1e0e63150f07278a878390c543c1c6e2a1e0e33150f07098a878382c543c1c0e2a1e0b9b150f05b98a8782cfc543c166e2a1e0b33150f05918a8782c6c543c16062a1e0afb150f057b8a8782bac543c15ce2a1e0adf150f05638a8782afc543c15762a1e0aaf150f05558a8782a8c543c15162a1e0a83150f05398a87829bc543c14ce2a1e0a4f150f05218a87828dc543c14662a1e0a13150f050387e183e6c3f0c1ee61f860f570fc307a1
  | 30 => 0x8a878cccc543c66362a1e3303150f197d8a878cbdc543c65d62a1e32e7150f196f8a878cb1c543c657e2a1e32bb150f19578a878caac543c65462a1e328b150f19418a878c9cc543c64de2a1e3267150f19278a878c90c543c646e2a1e3213150f19038a8783e6c543c1f2e2a1e0f73150f07a18a8783cfc543c1e6e2a1e0f33150f07918a8783c6c543c1e162a1e0f03150f077d8a8783bdc543c1dde2a1e0eeb150f07738a8783b7c543c1d8e2a1e0ebf150f075d8a8783adc543c1d5e2a1e0eab150f0751
  | 31 => 0x8a8798b1c543cc57e2a1e62bb150f315b8a8798abc543cc5462a1e629b150f31458a8798a0c543cc4e62a1e6267150f31278a879890c543cc46e2a1e6233150f31098a879882c543cc40e2a1e5b87150f2da58a8796c3c543cb6062a1e5afb150f2d7b8a8796bbc543cb5d62a1e5adf150f2d638a8796afc543cb5762a1e5aaf150f2d4d8a8796a5c543cb5162a1e5a83150f2d398a87969bc543cb4c62a1e5a43150f2d1b8a87968cc543cb41e2a1e5a0b150f2d038a878ce6c543c66e62a1e333f150f199b
  | 32 => 0x8a87a58dc543d2c662a1e9613150f4b078a87a582c543d2c0e2a1e6f9b150f37b98a879bcfc543cde6e2a1e6f33150f378d8a879bc0c543cddf62a1e6ef7150f37758a879bb7c543cdd8e2a1e6ebf150f375d8a879babc543cdd562a1e6ea3150f37458a879ba0c543cdce62a1e6e67150f37278a879b90c543cdc6e2a1e6e13150f37038a8798e6c543cc72e2a1e6373150f31a18a8798cfc543cc66e2a1e6333150f31918a8798c6c543cc6062a1e62fb150f317b8a8798bbc543cc5d62a1e62e7150f316f
  | 33 => 0x8a87a6cdc543d36662a1e9b23150f4d8d8a87a6c0c543d35f62a1e9af7150f4d778a87a6bac543d35ce2a1e9adf150f4d638a87a6afc543d35762a1e9aaf150f4d558a87a6a8c543d35162a1e9a83150f4d398a87a69bc543d34ce2a1e9a4f150f4d218a87a68dc543d34662a1e9a13150f4d058a87a681c543d2f0e2a1e974b150f4b8d8a87a5c3c543d2e062a1e96fb150f4b778a87a5bac543d2d8e2a1e96bf150f4b5d8a87a5abc543d2d362a1e9683150f4b398a87a59bc543d2cce2a1e9663150f4b21
  | 34 => 0x8a87c3a0c543e1ce62a1f0e6f150f87338a87c398c543e1c9e2a1f0e43150f871b8a87c38cc543e1c262a1f0e0f150f87058a87c381c543ddf362a1eef73150f77a18a87bbcfc543dde662a1eef23150f778d8a87bbc0c543dddee2a1eeeeb150f77738a87bbb7c543ddd8e2a1eeebf150f775d8a87bbabc543ddd562a1eeea3150f77458a87bba0c543ddce62a1eee6f150f77338a87bb93c543ddc862a1eee37150f77198a87bb84c543ddc162a1eee07150f4dcd8a87a6e5c543d36e62a1e9b43150f4d9f
  | 35 => 0x8a87e193c543f0c862a1f8637150fc3198a87e184c543f0c1e2a1f860b150fc3038a87d2e1c543e95f62a1f4af7150fa5778a87d2bac543e95be2a1f4ac7150fa55f8a87d2aec543e955e2a1f4aa3150fa54d8a87d2a2c543e95062a1f4a73150fa5378a87d299c543e94c62a1f4a4f150fa5218a87d28dc543e94662a1f4a13150fa5078a87d282c543e940e2a1f0f87150f87a58a87c3cfc543e1e662a1f0efb150f87778a87c3bac543e1dbe2a1f0ebf150f875d8a87c3abc543e1d462a1f0e9b150f8745
  | 36 => 0x8a9882dcc54c416ae2a620b3f1531059b8a9882ccc54c416462a620b1b153105818a9882bec54c415ee2a620aeb153105738a9882b7c54c4158e2a620abf1531055d8a9882abc54c415562a620aa3153105458a98829cc54c414de2a620a67153105278a98828dc54c414662a620a13153105038a87e1ccc543f0e362a1f8703150fc37d8a87e1bdc543f0dde2a1f86eb150fc36f8a87e1b1c543f0d7e2a1f86bb150fc3578a87e1a8c543f0d362a1f868b150fc3418a87e19cc543f0cde2a1f8667150fc331
  | 37 => 0x8abb82a8c55dc15162aee0a83157705398abb829bc55dc14ce2aee0a4f157705218abb828dc55dc14662aee0a13157705038aa6bbd0c5535dc9e2a9aee37154d77198aa6bb84c5535dc162a9aee07153f0fc38a9f87d2c54fc3e362a7e1f0f153f0f818a9f87bec54fc3dee2a7e1eef153f0f758a9f87b7c54fc3d7e2a7e1ebb153f0f578a9f87a8c54fc3d362a7e1e97153f0f418a9f879bc54fc3cce2a7e1e63153f0f2d8a9f8793c54fc3c862a7e1e33153f0f098a9f8783c54fc3c162a7e1e07153105cd
  | 38 => 0x8ade8781c564c3f0e2b261f4b15930f9f8ac987c3c564c3e062b261efb15930f778ac987bac564c3d8e2b261ebf15930f5d8ac987abc564c3d462b261e9b15930f4b8ac987a2c564c3d062b261e7315930f378ac98799c564c3cc62b261e5b15930f278ac98790c564c3c6e2b261e3315930f098ac98783c564c3c162b261e07157705cd8abb82dcc55dc16ae2aee0b3f1577059b8abb82ccc55dc16362aee0b031577057d8abb82bdc55dc15d62aee0ae71577056f8abb82b1c55dc157e2aee0aaf15770555
  | 39 => 0x918783aec8c3c1d6e461e0eaf230f0755918783a8c8c3c1d36461e0e8b230f07419187839bc8c3c1cce461e0e63230f072791878390c8c3c1c66461e0e13230f070591878381c56f43e962b7a1f3f15bd0f8d8ade87c3c56f43e062b7a1efb15bd0f7b8ade87bbc56f43dd62b7a1edf15bd0f638ade87afc56f43d762b7a1eaf15bd0f518ade87a6c56f43d2e2b7a1e8b15bd0f418ade879cc56f43cde2b7a1e6715bd0f318ade8796c56f43c9e2b7a1e4315bd0f1b8ade878cc56f43c262b7a1e0f15bd0f05
  | 40 => 0x918798cfc8c3cc66e461e6333230f3191918798c6c8c3cc616461e6303230f317d918798bdc8c3cc5de461e62eb230f3173918798b7c8c3cc57e461e62bb230f3157918798aac8c3cc546461e6283230f31399187989bc8c3cc4ce461e624f230f31219187988dc8c3cc466461e6213230f310591879881c8c3c1f36461e0f97230f07b9918783d0c8c3c1e7e461e0f37230f0799918783c8c8c3c1e36461e0f0b230f0781918783bec8c3c1dee461e0eef230f0775918783b9c8c3c1dbe461e0ec7230f075f
  | 41 => 0x918a8781c8c3f0ee6461f8737230fc37d9187e1b9c8c3f0d7e461f86ab230fc3419187e19bc8c3f0cc6461f864f230fc3219187e18dc8c3f0c66461f8613230fc3079187e182c8c3f0c0e461eab9b230f55b99187aacdc8c3d5646461eaafb230f55739187aaafc8c3d549e461eaa43230f551b9187aa84c8c3d540e461e6f9b230f37b991879bcdc8c3cde46461e6efb230f377391879bafc8c3cdd56461e6e83230f372791879b90c8c3cdc6e461e6e13230f3703918798e6c8c3cc72e461e6373230f31ab
  | 42 => 0x918ade87c8c56f426462b7a0f2315bd05918ade81c8c543f36462a1f9723150fc3918a87dcc8c543e96462a1f4323150f9f918a87cdc8c543e66462a1f2323150f8d918a87c3c8c543e16462a1f0323150f7d918a87bdc8c543dde462a1eeb23150f73918a87b7c8c543d8e462a1ebf23150f5d918a87adc8c543d5e462a1eab23150f51918a87a6c8c543d2e462a1e8b23150f41918a879cc8c543cde462a1e6723150f31918a8796c8c543c9e462a1e4323150f1b918a878cc8c543c26462a1e0f23150f05
  | 43 => 0xb482e690da417346ed20b9a136905cd0391d78ae5c8ebc564e475e2b0b23af155b91d78aa6c8ebc54fe475e2a6323af152791d78a8dc8ebc5466475e2a1f23af150991d78a83c8ebc5416475e2a0723af0fcd91d787dcc8ebc3e96475e1f2323af0f8791d787b9c8ebc3d7e475e1eab23af0f4b91d787a0c8ebc3cde475e1e6323af0f2d91d78793c8ebc3c86475e1e3723af0f1991d78784c8ebc3c1e475e1e0b23af0f03918aded0c8c56f5de462b7ab72315bd4d918ade98c8c56f49e462b7a372315bd19
  | 44 => 0xb4838cccda41c6646d20e331b69071981b4838cbada41c65bed20e32c76907195fb4838caeda41c6556d20e32a369071945b4838c9cda41c64ced20e324f69071921b4838c8dda41c6426d20e3207690705cdb48382dcda41c167ed20e0b3769070599b48382c8da41c1636d20e0b036907057db48382bdda41c15ced20e0adf69070563b48382afda41c155ed20e0aab69070551b48382a2da41c1506d20e0a7369070537b4838299da41c149ed20e0a436907051bb483828cda41c1426d20e0a076905cd27
  | 45 => 0xb48783e5da43c1ee6d21e0f57690f07a1b48783cfda43c1e6ed21e0f33690f0791b48783c6da43c1e16d21e0f03690f077db48783bdda43c1dded21e0eeb690f0773b48783b7da43c1d8ed21e0ebf690f075db48783adda43c1d5ed21e0eab690f0751b48783a6da43c1d16d21e0e83690f0739b487839bda43c1cced21e0e63690f0727b4878390da43c1c6ed21e0e33690f0709b4878382da43c1c0ed20f964f6907cb1bb483e58cda41f2c26d20f960b6907cb03b4838ce6da41c66aed20e333f6907199b
  | 46 => 0xb48a82c6da4541606d22a0afb6915057bb48a82bada45415ced22a0adf69150563b48a82afda4541576d22a0aaf69150555b48a82a8da4541516d22a0a8369150539b48a829bda45414ced22a0a4f69150521b48a828dda4541466d22a0a1369150503b487e1beda43f0d7ed21f8683690fc337b487e193da43f0c86d21f8637690fc319b487e184da43f0c1ed21f860b690fc303b4879be6da43cdee6d21e6f37690f377db4879bafda43cdd56d21e6e4f690f3721b4879b8dda43cdc26d21e6e07690f07cd
  | 47 => 0xb491d798da48ebc66d2475e2b6923af0fb491d783da48ebc16d2475e0769150fc3b48a87d2da4543e1ed22a1f0369150f7db48a87bbda4543d7ed22a1ebb69150f57b48a87a8da4543d36d22a1e9769150f41b48a879cda4543cded22a1e6769150f31b48a8796da4543c9ed22a1e4369150f1bb48a878cda4543c26d22a1e0f69150f05b48a8781da4541736d22a0b73691505abb48a82cfda454166ed22a0b3369150591
  | _ => 0
def seed (i : Nat) := (seedPage (i/48) >>> (33*(i%48))) % 2^33
def sizeFrom (code : Nat) := if code < 2^17 then 2 else if code < 2^25 then 3 else 4

def restore : Nat → Nat → State
  | 0,_ => start
  | n+1,z => append (restore n (z >>> 8)) (z%256)

def seedOK (i : Nat) := let z:=seed i; let d:=sizeFrom z; walk (8-d) (restore d z)

def record : List Nat → Nat
  | [] => 1
  | a::tail => (record tail <<< 8)+a

def seek (z : Nat) : Nat → Nat → Nat → Nat
  | 0,l,_=>l
  | n+1,l,h=>if l=h then l else
    let m:=(l+h)/2
    if seed m < z then seek z n (m+1) h else seek z n l m

def sameState (s t : State) := s.group==t.group && s.free==t.free && s.differences==t.differences && s.taken==t.taken

def hit (rem : Nat) (t : State) : Bool :=
  let code:=record t.taken
  let j:=seek code 12 0 2296
  let z:=seed j
  let d:=sizeFrom z
  j<2296 && rem==8-d && z==code && sameState t (restore d z)

def outer : Nat → Nat → State → Bool
  | 0,rem,t=>hit rem t
  | n+1,rem,t=>if hit rem t then true else
    LowBits.allBits (fun a=>let q:=append t a
      if LowBits.enough (rem-1) q.free then outer n (rem-1) q else true) 210 (options t)
end FiniteModuli.OddMajority420.Chunks
end

section
open Finset
namespace FiniteModuli.OddMajority420.Chunks

private theorem after_same (s : Fin 8) (a : Fin 210) :
    after s.val a.val=OddMajority420.after s.val a.val := rfl

private theorem retain_fast {f : I→R} (h : Law f) (normal : Normal f) {n : I} {t : State}
    (fit : Fits f n.val t) : Fits f (n.val+1) (append t (mag (f n))) := by
  have eq:=after_same ⟨t.group,fit.group⟩ ⟨mag (f n),(lawful h n).1.1⟩
  simpa only [append,OddMajority420.append,eq] using retain h normal fit

private theorem plenty_fast {f : I→R} (h : Law f) {n : Nat} (small : n≤8) {t : State} (fit : Fits f n t) :
    LowBits.enough (8-n) t.free=true := by
  let U : Finset I:=univ.filter fun i=>n ≤ i.val
  let S:=U.image (fun i=>mag (f i))
  apply LowBits.enough_of_set S
  · have card : ∀j : Fin 9, (univ.filter (fun i : I=>j.val ≤ i.val)).card=8-j.val := by decide +kernel
    rw [Finset.card_image_of_injective U (mags_injective h)]
    exact (card ⟨n,by omega⟩).ge
  · intro y m
    obtain ⟨j,mem,rfl⟩:=Finset.mem_image.mp m
    exact fit.live j (Finset.mem_filter.mp mem).2

private theorem delta_in {w a c : Nat} (ha : a≤420) (hc : c<420)
    (test : (delta w a).testBit c=true) : (more w a).testBit c=true := by
  have back : 420-(420-a)=a := by omega
  simp only [delta,Nat.testBit_or,Bool.or_eq_true] at test
  simp only [more,rot,Nat.testBit_or,Nat.testBit_and,Nat.testBit_two_pow_sub_one,
    decide_eq_true hc,Bool.and_true,Bool.or_eq_true,back]
  rcases test with (x|x)|x
  · exact Or.inl (Or.inr (Or.inl x))
  · exact Or.inr (Or.inr x)
  · exact Or.inl (Or.inr (Or.inr x))

private theorem seven_retain {f : I→R} (h : Law f) (normal : Normal f) {n : I} {t : State}
    (fit : Fits f n.val t) (g : t.group=7) :
    let a := mag (f n)
    Fits f (n.val+1) ⟨7,sevenFree t.free t.differences a,more t.differences a,a::t.taken⟩ := by
  let a:=mag (f n)
  have la:=lawful h n
  have keep:=OddMajority420.retain h normal fit
  have sg : stab 7 a = 7 := (by unfold legal; decide +kernel : ∀ v : Fin 210, legal v.val → stab 7 v.val=7) ⟨a,la.1.1⟩ la.1
  have lim : OddMajority420.after 7 a=limits a := rfl
  refine ⟨by change 7<8; decide,?_,?_,keep.sums,keep.values⟩
  · intro u hu i hi
    apply keep.fix u _ i hi
    simpa only [OddMajority420.append,g,sg,a] using hu
  · intro j hj
    let c:=mag (f j)
    have old:=keep.live j hj
    change ((t.free &&& OddMajority420.after t.group a) ^^^ ((t.free &&& OddMajority420.after t.group a) &&& more t.differences a)).testBit c=true at old
    rw [g,lim] at old
    simp only [Nat.testBit_xor,Nat.testBit_and] at old
    change (sevenFree t.free t.differences a).testBit c=true
    simp only [sevenFree,Nat.testBit_xor,Nat.testBit_and]
    have hc : c<420:=by have:= (lawful h j).1.1; change mag (f j)<420; omega
    have ha : a≤420:=by have:=la.1.1;change mag (f n)≤420;omega
    have inc:=delta_in (w:=t.differences) ha hc
    generalize (t.free.testBit c && (limits a).testBit c)=v at old ⊢
    cases v <;> cases p:(more t.differences a).testBit c <;> cases q:(delta t.differences a).testBit c <;> simp_all

private theorem seven_false {f : I→R} (h : Law f) (normal : Normal f) (rem : Nat) {n : Nat}
    (size : n+rem=8) {t : State} (fit : Fits f n t) (g : t.group=7) :
    seven rem t.free t.differences t.taken=false := by
  induction rem generalizing n t with
  | zero=>
    have eq : n=8 := by omega
    simpa [seven,fit.values,eq] using terminal_of_law f h
  | succ r ih=>
    let i : I:=⟨n,by omega⟩
    by_contra! no
    have live:=each_at (show each _ _ _=true from Bool.eq_true_of_not_eq_false no) (fit.live i (by simp [i]))
    let a:=mag (f i)
    let v : State:=⟨7,sevenFree t.free t.differences a,more t.differences a,a::t.taken⟩
    have fresh : Fits f (n+1) v:=seven_retain h normal (n:=i) fit g
    have eno:=plenty_fast h (by omega : n+1≤8) fresh
    have ar : 8-(n+1)=r:=by omega
    rw [ar] at eno
    have bad:=ih (n:=n+1) (t:=v) (by omega) fresh rfl
    change LowBits.enough r (sevenFree t.free t.differences a)=true at eno
    change seven r (sevenFree t.free t.differences a) (more t.differences a) (a::t.taken)=false at bad
    change (if LowBits.enough r (sevenFree t.free t.differences a) then seven r (sevenFree t.free t.differences a) (more t.differences a) (a::t.taken) else true)=true at live
    simp [eno,bad] at live
private theorem fails {f : I→R} (h : Law f) (normal : Normal f) (rem : Nat) {n : Nat}
    (size : n+rem=8) {t : State} (fit : Fits f n t) : walk rem t=false := by
  induction rem generalizing n t with
  | zero =>
    have eq : n=8 := by omega
    simpa [walk,fit.values,eq] using terminal_of_law f h
  | succ r ih =>
    by_cases gg : t.group=7
    · rw [walk,if_pos gg]
      exact seven_false h normal _ size fit gg
    let i : I:=⟨n,by omega⟩
    by_contra! no
    have good:=Bool.eq_true_of_not_eq_false no
    rw [walk,if_neg gg] at good
    have live:=LowBits.allBits_at good (selected h normal (n:=i) fit)
    have fresh:=retain_fast h normal (n:=i) fit
    have eno:=plenty_fast h (by omega : n+1≤8) fresh
    have ar : 8-(n+1)=r := by omega
    rw [ar] at eno
    have bad:=ih (n:=n+1) (by omega) fresh
    simp [eno,bad] at live

theorem same_of_test {s t : State} (h : sameState s t=true) : s=t := by
  cases s; cases t
  simp only [sameState,Bool.and_eq_true,beq_iff_eq] at h
  rcases h with ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩;rfl

theorem at_hit (ok : ∀j : Fin 2296,seedOK j.val=true) {t : State} {rem : Nat}
    (h : hit rem t=true) : walk rem t=true := by
  simp only [hit,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨hj,er⟩,_⟩,same⟩:=h
  calc
    walk rem t = _ := congrArg₂ walk er (same_of_test same)
    _ = true := ok ⟨_,hj⟩

private theorem not_hit {f : I→R} (h : Law f) (normal : Normal f)
    (ok : ∀j : Fin 2296,seedOK j.val=true) {s : State} {r z : Nat}
    (sz : z+r=8) (wf : Fits f z s) : hit r s=false := by
  apply Bool.eq_false_iff.mpr
  intro bad
  exact Bool.false_ne_true ((fails h normal r sz wf).symm.trans (at_hit ok bad))

private theorem outer_false {f : I→R} (h : Law f) (normal : Normal f)
    (ok : ∀j : Fin 2296,seedOK j.val=true) (depth : Nat) {rem n : Nat}
    (size : n+rem=8) (less : depth≤rem) {t : State} (fit : Fits f n t) : outer depth rem t=false := by
  induction depth generalizing t rem n with
  | zero=>exact not_hit h normal ok size fit
  | succ d ih=>
    rw [outer,if_neg (fun yes=>Bool.false_ne_true ((not_hit h normal ok size fit).symm.trans yes))]
    by_contra! no
    let i : I:=⟨n,by omega⟩
    have yes:=LowBits.allBits_at (Bool.eq_true_of_not_eq_false no) (selected h normal (n:=i) fit)
    have next:=retain_fast h normal (n:=i) fit
    have eq : 8-(n+1)=rem-1 := by omega
    have enough:=plenty_fast h (by omega : n+1≤8) next
    rw [eq] at enough
    have bad:=ih (n:=n+1) (rem:=rem-1) (by omega) (by omega) next
    simp [enough,bad] at yes

theorem finish (ok : ∀j : Fin 2296,seedOK j.val=true) (sweep : outer 4 8 start=true)
    (f : I→R) (h : Law f) (normal : Normal f) : False := by
  have no:=outer_false h normal ok 4 (n:=0) (rem:=8) (by decide) (by decide) (fits_start h)
  exact Bool.false_ne_true (no.symm.trans sweep)
end FiniteModuli.OddMajority420.Chunks
end

section
namespace FiniteModuli.OddMajority420.Chunks

def rows (a : Nat) : Nat → Bool
  | 0=>true
  | n+1=>seedOK (a+n) && rows a n

structure Tested (a n : Nat) : Prop where
  get : ∀j,a ≤ j → j < a+n → seedOK j=true

theorem runRange (a n : Nat) (check : rows a n=true := by decide +kernel) : Tested a n := by
  constructor
  intro j low high
  induction n with
  | zero=>omega
  | succ n ih=>
    rw [rows,Bool.and_eq_true] at check
    by_cases eq:j=a+n
    · exact eq ▸ check.1
    · exact ih check.2 (by omega)

theorem merge {a n m : Nat} (l : Tested a n) (r : Tested (a+n) m) : Tested a (n+m) := by
  constructor
  intro i low high
  by_cases h : i < a+n
  · exact l.get i low h
  · exact r.get i (by omega) (by omega)
end FiniteModuli.OddMajority420.Chunks
end
namespace FiniteModuli.OddMajority420.Chunks
private def certifyRange (a n : Nat) (h : Tested a n := by
    set_option maxRecDepth 12000 in exact runRange _ _) : PLift (Tested a n) := ⟨h⟩
private def p0 := certifyRange 0 8
private def p8 := certifyRange 8 10
private def p18 := certifyRange 18 3
private def p21 := certifyRange 21 1
private def p22 := certifyRange 22 1
private def p23 := certifyRange 23 1
private def p24 := certifyRange 24 1
private def p25 := certifyRange 25 1
private def p26 := certifyRange 26 1
private def p27 := certifyRange 27 4
theorem g0 : Tested 0 31 := (merge (merge (merge p0.down p8.down) (merge p18.down (merge p21.down p22.down))) (merge (merge p23.down p24.down) (merge p25.down (merge p26.down p27.down))))
private def p31 := certifyRange 31 3
private def p34 := certifyRange 34 1
private def p35 := certifyRange 35 1
private def p36 := certifyRange 36 5
private def p41 := certifyRange 41 5
private def p46 := certifyRange 46 13
private def p59 := certifyRange 59 6
private def p65 := certifyRange 65 6
private def p71 := certifyRange 71 7
private def p78 := certifyRange 78 3
theorem g31 : Tested 31 50 := (merge (merge (merge p31.down p34.down) (merge p35.down (merge p36.down p41.down))) (merge (merge p46.down p59.down) (merge p65.down (merge p71.down p78.down))))
private def p81 := certifyRange 81 4
private def p85 := certifyRange 85 7
private def p92 := certifyRange 92 4
private def p96 := certifyRange 96 9
private def p105 := certifyRange 105 5
private def p110 := certifyRange 110 7
private def p117 := certifyRange 117 4
private def p121 := certifyRange 121 5
private def p126 := certifyRange 126 14
private def p140 := certifyRange 140 2
theorem g81 : Tested 81 61 := (merge (merge (merge p81.down p85.down) (merge p92.down (merge p96.down p105.down))) (merge (merge p110.down p117.down) (merge p121.down (merge p126.down p140.down))))
private def p142 := certifyRange 142 1
private def p143 := certifyRange 143 4
private def p147 := certifyRange 147 1
private def p148 := certifyRange 148 1
private def p149 := certifyRange 149 1
private def p150 := certifyRange 150 2
private def p152 := certifyRange 152 1
private def p153 := certifyRange 153 2
private def p155 := certifyRange 155 3
private def p158 := certifyRange 158 3
theorem g142 : Tested 142 19 := (merge (merge (merge p142.down p143.down) (merge p147.down (merge p148.down p149.down))) (merge (merge p150.down p152.down) (merge p153.down (merge p155.down p158.down))))
private def p161 := certifyRange 161 3
private def p164 := certifyRange 164 2
private def p166 := certifyRange 166 1
private def p167 := certifyRange 167 2
private def p169 := certifyRange 169 2
private def p171 := certifyRange 171 4
private def p175 := certifyRange 175 3
private def p178 := certifyRange 178 3
private def p181 := certifyRange 181 7
private def p188 := certifyRange 188 2
theorem g161 : Tested 161 29 := (merge (merge (merge p161.down p164.down) (merge p166.down (merge p167.down p169.down))) (merge (merge p171.down p175.down) (merge p178.down (merge p181.down p188.down))))
private def p190 := certifyRange 190 1
private def p191 := certifyRange 191 3
private def p194 := certifyRange 194 1
private def p195 := certifyRange 195 2
private def p197 := certifyRange 197 1
private def p198 := certifyRange 198 2
private def p200 := certifyRange 200 2
private def p202 := certifyRange 202 2
private def p204 := certifyRange 204 1
private def p205 := certifyRange 205 3
theorem g190 : Tested 190 18 := (merge (merge (merge p190.down p191.down) (merge p194.down (merge p195.down p197.down))) (merge (merge p198.down p200.down) (merge p202.down (merge p204.down p205.down))))
private def p208 := certifyRange 208 2
private def p210 := certifyRange 210 2
private def p212 := certifyRange 212 2
private def p214 := certifyRange 214 1
private def p215 := certifyRange 215 4
private def p219 := certifyRange 219 1
private def p220 := certifyRange 220 3
private def p223 := certifyRange 223 1
private def p224 := certifyRange 224 3
private def p227 := certifyRange 227 2
theorem g208 : Tested 208 21 := (merge (merge (merge p208.down p210.down) (merge p212.down (merge p214.down p215.down))) (merge (merge p219.down p220.down) (merge p223.down (merge p224.down p227.down))))
private def p229 := certifyRange 229 2
private def p231 := certifyRange 231 1
private def p232 := certifyRange 232 3
private def p235 := certifyRange 235 3
private def p238 := certifyRange 238 1
private def p239 := certifyRange 239 4
private def p243 := certifyRange 243 1
private def p244 := certifyRange 244 1
private def p245 := certifyRange 245 3
private def p248 := certifyRange 248 2
theorem g229 : Tested 229 21 := (merge (merge (merge p229.down p231.down) (merge p232.down (merge p235.down p238.down))) (merge (merge p239.down p243.down) (merge p244.down (merge p245.down p248.down))))
private def p250 := certifyRange 250 1
private def p251 := certifyRange 251 5
private def p256 := certifyRange 256 3
private def p259 := certifyRange 259 4
private def p263 := certifyRange 263 2
private def p265 := certifyRange 265 3
private def p268 := certifyRange 268 6
private def p274 := certifyRange 274 1
private def p275 := certifyRange 275 1
private def p276 := certifyRange 276 2
theorem g250 : Tested 250 28 := (merge (merge (merge p250.down p251.down) (merge p256.down (merge p259.down p263.down))) (merge (merge p265.down p268.down) (merge p274.down (merge p275.down p276.down))))
private def p278 := certifyRange 278 1
private def p279 := certifyRange 279 2
private def p281 := certifyRange 281 1
private def p282 := certifyRange 282 4
private def p286 := certifyRange 286 2
private def p288 := certifyRange 288 2
private def p290 := certifyRange 290 5
private def p295 := certifyRange 295 1
private def p296 := certifyRange 296 2
private def p298 := certifyRange 298 3
theorem g278 : Tested 278 23 := (merge (merge (merge p278.down p279.down) (merge p281.down (merge p282.down p286.down))) (merge (merge p288.down p290.down) (merge p295.down (merge p296.down p298.down))))
private def p301 := certifyRange 301 4
private def p305 := certifyRange 305 6
private def p311 := certifyRange 311 2
private def p313 := certifyRange 313 1
private def p314 := certifyRange 314 4
private def p318 := certifyRange 318 1
private def p319 := certifyRange 319 5
private def p324 := certifyRange 324 2
private def p326 := certifyRange 326 2
private def p328 := certifyRange 328 3
theorem g301 : Tested 301 30 := (merge (merge (merge p301.down p305.down) (merge p311.down (merge p313.down p314.down))) (merge (merge p318.down p319.down) (merge p324.down (merge p326.down p328.down))))
private def p331 := certifyRange 331 5
private def p336 := certifyRange 336 4
private def p340 := certifyRange 340 8
private def p348 := certifyRange 348 4
private def p352 := certifyRange 352 1
private def p353 := certifyRange 353 1
private def p354 := certifyRange 354 4
private def p358 := certifyRange 358 7
private def p365 := certifyRange 365 1
private def p366 := certifyRange 366 1
theorem g331 : Tested 331 36 := (merge (merge (merge p331.down p336.down) (merge p340.down (merge p348.down p352.down))) (merge (merge p353.down p354.down) (merge p358.down (merge p365.down p366.down))))
private def p367 := certifyRange 367 4
private def p371 := certifyRange 371 6
private def p377 := certifyRange 377 3
private def p380 := certifyRange 380 3
private def p383 := certifyRange 383 5
private def p388 := certifyRange 388 3
private def p391 := certifyRange 391 2
private def p393 := certifyRange 393 1
private def p394 := certifyRange 394 4
private def p398 := certifyRange 398 1
theorem g367 : Tested 367 32 := (merge (merge (merge p367.down p371.down) (merge p377.down (merge p380.down p383.down))) (merge (merge p388.down p391.down) (merge p393.down (merge p394.down p398.down))))
private def p399 := certifyRange 399 1
private def p400 := certifyRange 400 2
private def p402 := certifyRange 402 4
private def p406 := certifyRange 406 3
private def p409 := certifyRange 409 3
private def p412 := certifyRange 412 3
private def p415 := certifyRange 415 4
private def p419 := certifyRange 419 1
private def p420 := certifyRange 420 1
private def p421 := certifyRange 421 1
theorem g399 : Tested 399 23 := (merge (merge (merge p399.down p400.down) (merge p402.down (merge p406.down p409.down))) (merge (merge p412.down p415.down) (merge p419.down (merge p420.down p421.down))))
private def p422 := certifyRange 422 1
private def p423 := certifyRange 423 4
private def p427 := certifyRange 427 1
private def p428 := certifyRange 428 1
private def p429 := certifyRange 429 1
private def p430 := certifyRange 430 1
private def p431 := certifyRange 431 2
private def p433 := certifyRange 433 8
private def p441 := certifyRange 441 1
private def p442 := certifyRange 442 5
theorem g422 : Tested 422 25 := (merge (merge (merge p422.down p423.down) (merge p427.down (merge p428.down p429.down))) (merge (merge p430.down p431.down) (merge p433.down (merge p441.down p442.down))))
private def p447 := certifyRange 447 9
private def p456 := certifyRange 456 2
private def p458 := certifyRange 458 3
private def p461 := certifyRange 461 1
private def p462 := certifyRange 462 1
private def p463 := certifyRange 463 1
private def p464 := certifyRange 464 3
private def p467 := certifyRange 467 1
private def p468 := certifyRange 468 4
private def p472 := certifyRange 472 3
theorem g447 : Tested 447 28 := (merge (merge (merge p447.down p456.down) (merge p458.down (merge p461.down p462.down))) (merge (merge p463.down p464.down) (merge p467.down (merge p468.down p472.down))))
private def p475 := certifyRange 475 2
private def p477 := certifyRange 477 1
private def p478 := certifyRange 478 4
private def p482 := certifyRange 482 1
private def p483 := certifyRange 483 3
private def p486 := certifyRange 486 3
private def p489 := certifyRange 489 1
private def p490 := certifyRange 490 1
private def p491 := certifyRange 491 1
private def p492 := certifyRange 492 5
theorem g475 : Tested 475 22 := (merge (merge (merge p475.down p477.down) (merge p478.down (merge p482.down p483.down))) (merge (merge p486.down p489.down) (merge p490.down (merge p491.down p492.down))))
private def p497 := certifyRange 497 4
private def p501 := certifyRange 501 1
private def p502 := certifyRange 502 4
private def p506 := certifyRange 506 1
private def p507 := certifyRange 507 2
private def p509 := certifyRange 509 4
private def p513 := certifyRange 513 14
private def p527 := certifyRange 527 6
private def p533 := certifyRange 533 3
private def p536 := certifyRange 536 7
theorem g497 : Tested 497 46 := (merge (merge (merge p497.down p501.down) (merge p502.down (merge p506.down p507.down))) (merge (merge p509.down p513.down) (merge p527.down (merge p533.down p536.down))))
private def p543 := certifyRange 543 1
private def p544 := certifyRange 544 1
private def p545 := certifyRange 545 3
private def p548 := certifyRange 548 1
private def p549 := certifyRange 549 1
private def p550 := certifyRange 550 2
private def p552 := certifyRange 552 3
private def p555 := certifyRange 555 1
private def p556 := certifyRange 556 2
private def p558 := certifyRange 558 4
theorem g543 : Tested 543 19 := (merge (merge (merge p543.down p544.down) (merge p545.down (merge p548.down p549.down))) (merge (merge p550.down p552.down) (merge p555.down (merge p556.down p558.down))))
private def p562 := certifyRange 562 1
private def p563 := certifyRange 563 1
private def p564 := certifyRange 564 1
private def p565 := certifyRange 565 3
private def p568 := certifyRange 568 1
private def p569 := certifyRange 569 2
private def p571 := certifyRange 571 1
private def p572 := certifyRange 572 3
private def p575 := certifyRange 575 1
private def p576 := certifyRange 576 1
theorem g562 : Tested 562 15 := (merge (merge (merge p562.down p563.down) (merge p564.down (merge p565.down p568.down))) (merge (merge p569.down p571.down) (merge p572.down (merge p575.down p576.down))))
private def p577 := certifyRange 577 4
private def p581 := certifyRange 581 1
private def p582 := certifyRange 582 1
private def p583 := certifyRange 583 1
private def p584 := certifyRange 584 1
private def p585 := certifyRange 585 2
private def p587 := certifyRange 587 1
private def p588 := certifyRange 588 2
private def p590 := certifyRange 590 6
private def p596 := certifyRange 596 4
theorem g577 : Tested 577 23 := (merge (merge (merge p577.down p581.down) (merge p582.down (merge p583.down p584.down))) (merge (merge p585.down p587.down) (merge p588.down (merge p590.down p596.down))))
private def p600 := certifyRange 600 1
private def p601 := certifyRange 601 1
private def p602 := certifyRange 602 4
private def p606 := certifyRange 606 2
private def p608 := certifyRange 608 2
private def p610 := certifyRange 610 2
private def p612 := certifyRange 612 2
private def p614 := certifyRange 614 2
private def p616 := certifyRange 616 4
private def p620 := certifyRange 620 1
theorem g600 : Tested 600 21 := (merge (merge (merge p600.down p601.down) (merge p602.down (merge p606.down p608.down))) (merge (merge p610.down p612.down) (merge p614.down (merge p616.down p620.down))))
private def p621 := certifyRange 621 1
private def p622 := certifyRange 622 2
private def p624 := certifyRange 624 3
private def p627 := certifyRange 627 3
private def p630 := certifyRange 630 3
private def p633 := certifyRange 633 1
private def p634 := certifyRange 634 1
private def p635 := certifyRange 635 1
private def p636 := certifyRange 636 1
private def p637 := certifyRange 637 1
theorem g621 : Tested 621 17 := (merge (merge (merge p621.down p622.down) (merge p624.down (merge p627.down p630.down))) (merge (merge p633.down p634.down) (merge p635.down (merge p636.down p637.down))))
private def p638 := certifyRange 638 1
private def p639 := certifyRange 639 7
private def p646 := certifyRange 646 2
private def p648 := certifyRange 648 2
private def p650 := certifyRange 650 2
private def p652 := certifyRange 652 2
private def p654 := certifyRange 654 4
private def p658 := certifyRange 658 1
private def p659 := certifyRange 659 1
private def p660 := certifyRange 660 1
theorem g638 : Tested 638 23 := (merge (merge (merge p638.down p639.down) (merge p646.down (merge p648.down p650.down))) (merge (merge p652.down p654.down) (merge p658.down (merge p659.down p660.down))))
private def p661 := certifyRange 661 1
private def p662 := certifyRange 662 1
private def p663 := certifyRange 663 1
private def p664 := certifyRange 664 2
private def p666 := certifyRange 666 1
private def p667 := certifyRange 667 1
private def p668 := certifyRange 668 1
private def p669 := certifyRange 669 4
private def p673 := certifyRange 673 12
private def p685 := certifyRange 685 16
theorem g661 : Tested 661 40 := (merge (merge (merge p661.down p662.down) (merge p663.down (merge p664.down p666.down))) (merge (merge p667.down p668.down) (merge p669.down (merge p673.down p685.down))))
private def p701 := certifyRange 701 18
private def p719 := certifyRange 719 15
private def p734 := certifyRange 734 16
private def p750 := certifyRange 750 12
private def p762 := certifyRange 762 13
private def p775 := certifyRange 775 15
private def p790 := certifyRange 790 15
private def p805 := certifyRange 805 16
private def p821 := certifyRange 821 19
private def p840 := certifyRange 840 12
theorem g701 : Tested 701 151 := (merge (merge (merge p701.down p719.down) (merge p734.down (merge p750.down p762.down))) (merge (merge p775.down p790.down) (merge p805.down (merge p821.down p840.down))))
private def p852 := certifyRange 852 17
private def p869 := certifyRange 869 10
private def p879 := certifyRange 879 18
private def p897 := certifyRange 897 11
private def p908 := certifyRange 908 11
private def p919 := certifyRange 919 12
private def p931 := certifyRange 931 11
private def p942 := certifyRange 942 12
private def p954 := certifyRange 954 16
private def p970 := certifyRange 970 15
theorem g852 : Tested 852 133 := (merge (merge (merge p852.down p869.down) (merge p879.down (merge p897.down p908.down))) (merge (merge p919.down p931.down) (merge p942.down (merge p954.down p970.down))))
private def p985 := certifyRange 985 13
private def p998 := certifyRange 998 13
private def p1011 := certifyRange 1011 15
private def p1026 := certifyRange 1026 13
private def p1039 := certifyRange 1039 13
private def p1052 := certifyRange 1052 11
private def p1063 := certifyRange 1063 12
private def p1075 := certifyRange 1075 11
private def p1086 := certifyRange 1086 15
private def p1101 := certifyRange 1101 11
theorem g985 : Tested 985 127 := (merge (merge (merge p985.down p998.down) (merge p1011.down (merge p1026.down p1039.down))) (merge (merge p1052.down p1063.down) (merge p1075.down (merge p1086.down p1101.down))))
private def p1112 := certifyRange 1112 17
private def p1129 := certifyRange 1129 14
private def p1143 := certifyRange 1143 15
private def p1158 := certifyRange 1158 14
private def p1172 := certifyRange 1172 5
private def p1177 := certifyRange 1177 8
private def p1185 := certifyRange 1185 12
private def p1197 := certifyRange 1197 16
private def p1213 := certifyRange 1213 15
private def p1228 := certifyRange 1228 15
theorem g1112 : Tested 1112 131 := (merge (merge (merge p1112.down p1129.down) (merge p1143.down (merge p1158.down p1172.down))) (merge (merge p1177.down p1185.down) (merge p1197.down (merge p1213.down p1228.down))))
private def p1243 := certifyRange 1243 12
private def p1255 := certifyRange 1255 11
private def p1266 := certifyRange 1266 12
private def p1278 := certifyRange 1278 13
private def p1291 := certifyRange 1291 15
private def p1306 := certifyRange 1306 14
private def p1320 := certifyRange 1320 12
private def p1332 := certifyRange 1332 12
private def p1344 := certifyRange 1344 14
private def p1358 := certifyRange 1358 9
theorem g1243 : Tested 1243 124 := (merge (merge (merge p1243.down p1255.down) (merge p1266.down (merge p1278.down p1291.down))) (merge (merge p1306.down p1320.down) (merge p1332.down (merge p1344.down p1358.down))))
private def p1367 := certifyRange 1367 8
private def p1375 := certifyRange 1375 11
private def p1386 := certifyRange 1386 12
private def p1398 := certifyRange 1398 12
private def p1410 := certifyRange 1410 17
private def p1427 := certifyRange 1427 7
private def p1434 := certifyRange 1434 9
private def p1443 := certifyRange 1443 11
private def p1454 := certifyRange 1454 8
private def p1462 := certifyRange 1462 8
theorem g1367 : Tested 1367 103 := (merge (merge (merge p1367.down p1375.down) (merge p1386.down (merge p1398.down p1410.down))) (merge (merge p1427.down p1434.down) (merge p1443.down (merge p1454.down p1462.down))))
private def p1470 := certifyRange 1470 18
private def p1488 := certifyRange 1488 10
private def p1498 := certifyRange 1498 13
private def p1511 := certifyRange 1511 11
private def p1522 := certifyRange 1522 7
private def p1529 := certifyRange 1529 5
private def p1534 := certifyRange 1534 13
private def p1547 := certifyRange 1547 9
private def p1556 := certifyRange 1556 18
private def p1574 := certifyRange 1574 11
theorem g1470 : Tested 1470 115 := (merge (merge (merge p1470.down p1488.down) (merge p1498.down (merge p1511.down p1522.down))) (merge (merge p1529.down p1534.down) (merge p1547.down (merge p1556.down p1574.down))))
private def p1585 := certifyRange 1585 11
private def p1596 := certifyRange 1596 8
private def p1604 := certifyRange 1604 9
private def p1613 := certifyRange 1613 11
private def p1624 := certifyRange 1624 7
private def p1631 := certifyRange 1631 7
private def p1638 := certifyRange 1638 10
private def p1648 := certifyRange 1648 17
private def p1665 := certifyRange 1665 14
private def p1679 := certifyRange 1679 16
theorem g1585 : Tested 1585 110 := (merge (merge (merge p1585.down p1596.down) (merge p1604.down (merge p1613.down p1624.down))) (merge (merge p1631.down p1638.down) (merge p1648.down (merge p1665.down p1679.down))))
private def p1695 := certifyRange 1695 9
private def p1704 := certifyRange 1704 15
private def p1719 := certifyRange 1719 5
private def p1724 := certifyRange 1724 10
private def p1734 := certifyRange 1734 16
private def p1750 := certifyRange 1750 17
private def p1767 := certifyRange 1767 17
private def p1784 := certifyRange 1784 13
private def p1797 := certifyRange 1797 11
private def p1808 := certifyRange 1808 3
theorem g1695 : Tested 1695 116 := (merge (merge (merge p1695.down p1704.down) (merge p1719.down (merge p1724.down p1734.down))) (merge (merge p1750.down p1767.down) (merge p1784.down (merge p1797.down p1808.down))))
private def p1811 := certifyRange 1811 3
private def p1814 := certifyRange 1814 15
private def p1829 := certifyRange 1829 20
private def p1849 := certifyRange 1849 16
private def p1865 := certifyRange 1865 10
private def p1875 := certifyRange 1875 11
private def p1886 := certifyRange 1886 11
private def p1897 := certifyRange 1897 12
private def p1909 := certifyRange 1909 3
private def p1912 := certifyRange 1912 6
theorem g1811 : Tested 1811 107 := (merge (merge (merge p1811.down p1814.down) (merge p1829.down (merge p1849.down p1865.down))) (merge (merge p1875.down p1886.down) (merge p1897.down (merge p1909.down p1912.down))))
private def p1918 := certifyRange 1918 11
private def p1929 := certifyRange 1929 10
private def p1939 := certifyRange 1939 8
private def p1947 := certifyRange 1947 4
private def p1951 := certifyRange 1951 9
private def p1960 := certifyRange 1960 12
private def p1972 := certifyRange 1972 9
private def p1981 := certifyRange 1981 11
private def p1992 := certifyRange 1992 7
private def p1999 := certifyRange 1999 3
theorem g1918 : Tested 1918 84 := (merge (merge (merge p1918.down p1929.down) (merge p1939.down (merge p1947.down p1951.down))) (merge (merge p1960.down p1972.down) (merge p1981.down (merge p1992.down p1999.down))))
private def p2002 := certifyRange 2002 4
private def p2006 := certifyRange 2006 4
private def p2010 := certifyRange 2010 7
private def p2017 := certifyRange 2017 3
private def p2020 := certifyRange 2020 6
private def p2026 := certifyRange 2026 4
private def p2030 := certifyRange 2030 2
private def p2032 := certifyRange 2032 3
private def p2035 := certifyRange 2035 5
private def p2040 := certifyRange 2040 7
theorem g2002 : Tested 2002 45 := (merge (merge (merge p2002.down p2006.down) (merge p2010.down (merge p2017.down p2020.down))) (merge (merge p2026.down p2030.down) (merge p2032.down (merge p2035.down p2040.down))))
private def p2047 := certifyRange 2047 7
private def p2054 := certifyRange 2054 2
private def p2056 := certifyRange 2056 1
private def p2057 := certifyRange 2057 6
private def p2063 := certifyRange 2063 7
private def p2070 := certifyRange 2070 10
private def p2080 := certifyRange 2080 10
private def p2090 := certifyRange 2090 7
private def p2097 := certifyRange 2097 5
private def p2102 := certifyRange 2102 6
theorem g2047 : Tested 2047 61 := (merge (merge (merge p2047.down p2054.down) (merge p2056.down (merge p2057.down p2063.down))) (merge (merge p2070.down p2080.down) (merge p2090.down (merge p2097.down p2102.down))))
private def p2108 := certifyRange 2108 1
private def p2109 := certifyRange 2109 5
private def p2114 := certifyRange 2114 8
private def p2122 := certifyRange 2122 7
private def p2129 := certifyRange 2129 13
private def p2142 := certifyRange 2142 16
private def p2158 := certifyRange 2158 6
private def p2164 := certifyRange 2164 1
private def p2165 := certifyRange 2165 1
private def p2166 := certifyRange 2166 5
theorem g2108 : Tested 2108 63 := (merge (merge (merge p2108.down p2109.down) (merge p2114.down (merge p2122.down p2129.down))) (merge (merge p2142.down p2158.down) (merge p2164.down (merge p2165.down p2166.down))))
private def p2171 := certifyRange 2171 6
private def p2177 := certifyRange 2177 4
private def p2181 := certifyRange 2181 5
private def p2186 := certifyRange 2186 8
private def p2194 := certifyRange 2194 10
private def p2204 := certifyRange 2204 3
private def p2207 := certifyRange 2207 9
private def p2216 := certifyRange 2216 6
private def p2222 := certifyRange 2222 1
private def p2223 := certifyRange 2223 7
theorem g2171 : Tested 2171 59 := (merge (merge (merge p2171.down p2177.down) (merge p2181.down (merge p2186.down p2194.down))) (merge (merge p2204.down p2207.down) (merge p2216.down (merge p2222.down p2223.down))))
private def p2230 := certifyRange 2230 7
private def p2237 := certifyRange 2237 13
private def p2250 := certifyRange 2250 15
private def p2265 := certifyRange 2265 9
private def p2274 := certifyRange 2274 10
private def p2284 := certifyRange 2284 5
private def p2289 := certifyRange 2289 1
private def p2290 := certifyRange 2290 4
private def p2294 := certifyRange 2294 2
theorem g2230 : Tested 2230 66 := (merge (merge (merge p2230.down p2237.down) (merge p2250.down p2265.down)) (merge (merge p2274.down p2284.down) (merge p2289.down (merge p2290.down p2294.down))))
theorem checkedSeeds : Tested 0 2296 := (merge (merge (merge (merge (merge g0 g31) (merge g81 (merge g142 g161))) (merge (merge g190 g208) (merge g229 (merge g250 g278)))) (merge (merge (merge g301 g331) (merge g367 (merge g399 g422))) (merge (merge g447 g475) (merge g497 (merge g543 g562))))) (merge (merge (merge (merge g577 g600) (merge g621 (merge g638 g661))) (merge (merge g701 g852) (merge g985 (merge g1112 g1243)))) (merge (merge (merge g1367 g1470) (merge g1585 (merge g1695 g1811))) (merge (merge g1918 (merge g2002 g2047)) (merge g2108 (merge g2171 g2230))))))
theorem everySeed (i : Fin 2296) : seedOK i.val=true := checkedSeeds.get _ (Nat.zero_le _) i.isLt
end FiniteModuli.OddMajority420.Chunks

section
namespace FiniteModuli.OddMajority420.Chunks
set_option maxRecDepth 16000 in
theorem root_checked : outer 4 8 start=true := by decide +kernel
end FiniteModuli.OddMajority420.Chunks
end

section
namespace FiniteModuli.OddMajority420

theorem no_normal (f : I→R) (h : Law f) (normal : Normal f) : False :=
  Chunks.finish Chunks.everySeed Chunks.root_checked f h normal
end FiniteModuli.OddMajority420
end
namespace FiniteModuli.OddMajority420

private theorem singleton_closed (reject : ∀f : I→R, Law f → Normal f → False) :
    _root_.FiniteModuli.IsolatedDirect420.H1 := by
  classical
  intro A size non singleton
  obtain ⟨a,ha,odd⟩:=singleton
  by_contra missing
  have cube : CubeCRT.Cubes A := by
    intro z hz S hs T ht eq
    by_contra ne
    exact missing ⟨z,hz,S,hs,T,ht,ne,eq⟩
  let E : A ≃ Fin 9 := Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using size)
  let P (j : Fin 9) : R := (E.symm j).val
  have inj : Function.Injective P := Subtype.val_injective.comp E.symm.injective
  have inside (i) : P i∈A := (E.symm i).property
  let e:=E ⟨a,ha⟩
  have pe : P e=a := congrArg Subtype.val (E.symm_apply_apply _)
  have colors (i : Fin 9) (ne : i≠e) : (P i-P e).val%2=1 := by
    rw [pe]
    exact odd (P i) (inside i) (fun eq=>ne (inj (eq.trans pe.symm)))
  have lawful:=law_of_physical cube P inj inside (fun i j _=>non (P j) (inside j) (P i) (inside i)) e colors
  obtain ⟨g,h,n⟩:=normalize _ lawful
  exact reject g h n

end FiniteModuli.OddMajority420
private theorem FiniteModuli.IsolatedDirect420.singleton : FiniteModuli.IsolatedDirect420.H1 :=
  FiniteModuli.OddMajority420.singleton_closed FiniteModuli.OddMajority420.no_normal
namespace FiniteModuli.IsolatedDirect420
private theorem join : H1 → H2 → OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H3_R1_H4_R1.H2 := by
  classical
  intro singleton balanced A size zero gen non triple pair iso sep
  by_cases lone : ∃ a ∈ A, ∀ b ∈ A, b ≠ a → (b - a).val % 2 = 1
  · exact singleton A size non lone
  apply balanced A size zero gen non triple pair iso sep
  intro a ha
  by_contra missing
  apply lone
  refine ⟨a,ha,?_⟩
  intro b hb ne
  have bad : (b-a).val%2≠0 := fun h=>missing ⟨b,hb,ne,h⟩
  omega

end FiniteModuli.IsolatedDirect420
theorem OMA.solution : OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H3_R1_H4_R1.H2 := by
  apply FiniteModuli.IsolatedDirect420.join
  · exact FiniteModuli.IsolatedDirect420.singleton
  · exact FiniteModuli.IsolatedDirect420.balanced
