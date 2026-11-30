import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H3_R1
import Mathlib

/-!
# A repeated residue with a unit-distance neighbor

In a set without unit differences, a neighbor at unit distance modulo 30
forces the two members of a repeated residue to agree modulo seven. The two
elements differ by 210. Removing one of them preserves every anchored
subset-sum inequality after projection to modulus 210. A possible difference
of 210 between two lifted sums can be removed by inserting or exchanging the
omitted point.

A putative eight-point configuration modulo 210 has a representative whose
first three coordinates minimize the ordered pair after affine transformations
and relabeling. There are 139 admissible starting triples. For each one a
finite search checks the possible five remaining residues, retaining only
nonunit differences and choices consistent with the anchored subset sums.
This proves the unit-neighbor branch of the nine-residue minimum-modulus
reduction originating with @oglesbyn's step.
-/

section
open Finset
namespace FiniteModuli.CubeCRT

/-- All anchored binary subset sums are distinct. -/
def Cubes {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) : Prop :=
  ∀ z∈A, Set.InjOn (fun T : Finset G => ∑ x∈T,(x-z)) ((A.erase z).powerset : Set (Finset G))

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

namespace FiniteModuli.TwinQuotient420
open Finset

def project : ZMod 420 →+* ZMod 210 := ZMod.castHom (by decide : 210 ∣ 420) _

theorem fiber {x y : ZMod 420} (h : project x = project y) :
    x = y ∨ x = y + 210 := by
  have hv := congrArg ZMod.val h
  simp only [project, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast] at hv
  have hx := x.val_lt
  have hy := y.val_lt
  by_cases he : x.val = y.val
  · exact Or.inl (ZMod.val_injective _ he)
  · right
    apply ZMod.val_injective 420
    rw [ZMod.val_add, show (210 : ZMod 420).val = 210 by decide]
    omega

private def total (P : Fin 9 → ZMod 420) (e : Fin 9) (S : Finset (Fin 9)) :=
  ∑ i ∈ S, (P i - P e)

private theorem add_point (P : Fin 9 → ZMod 420) (e a : Fin 9) (S : Finset (Fin 9))
    (ha : a ∉ S) : total P e (insert a S) = (P a-P e) + total P e S :=
  sum_insert ha

private theorem physical {A : Finset (ZMod 420)} (cube : CubeCRT.Cubes A)
    (P : Fin 9 → ZMod 420) (inj : Function.Injective P) (inside : ∀ i, P i ∈ A)
    {keep gone : Fin 9} (distinct : keep ≠ gone) (twin : P gone = P keep + 210)
    {e : Fin 9} (eg : e ≠ gone) {S T : Finset (Fin 9)} (es : e ∉ S) (et : e ∉ T)
    (gs : gone ∉ S) (gt : gone ∉ T) (eq : project (total P e S) = project (total P e T)) :
    S = T := by
  rcases fiber eq with direct | shift
  · exact CubeCRT.indexed_cube cube P inj inside e es et direct
  exfalso
  have reverse : total P e T = total P e S + 210 := by
    rw [shift, add_assoc, show (210:ZMod 420)+210=0 by decide, add_zero]
  by_cases ek : e = keep
  · subst e
    have he : keep ∉ insert gone T := by simp [distinct, et]
    have same : total P keep S = total P keep (insert gone T) := by
      rw [add_point P keep gone T gt, shift, twin]
      abel
    have bad := CubeCRT.indexed_cube cube P inj inside keep es he same
    exact gs (bad ▸ mem_insert_self _ _)
  have swapContradiction (U V : Finset (Fin 9)) (eu : e ∉ U) (ev : e ∉ V)
      (gu : gone ∉ U) (gv : gone ∉ V) (ku : keep ∈ U)
      (sv : total P e V = total P e U + 210) : False := by
    have gu' : gone ∉ U.erase keep := fun h => gu (mem_of_mem_erase h)
    have eu' : e ∉ insert gone (U.erase keep) := by
      intro h
      exact (mem_insert.mp h).elim eg (fun m => eu (mem_of_mem_erase m))
    have split : (P keep-P e) + total P e (U.erase keep) = total P e U :=
      add_sum_erase U (fun i => P i-P e) ku
    have same : total P e (insert gone (U.erase keep)) = total P e V := by
      rw [add_point P e gone _ gu', sv, ←split, twin]
      abel
    have bad := CubeCRT.indexed_cube cube P inj inside e eu' ev same
    exact gv (bad ▸ mem_insert_self _ _)
  by_cases ks : keep ∈ S
  · exact swapContradiction S T es et gs gt ks reverse
  by_cases kt : keep ∈ T
  · exact swapContradiction T S et es gt gs kt shift
  have heS : e ∉ insert keep S := by simp [ek, es]
  have heT : e ∉ insert gone T := by simp [eg, et]
  have same : total P e (insert keep S) = total P e (insert gone T) := by
    rw [add_point P e keep S ks, add_point P e gone T gt, shift, twin]
    abel
  have bad := CubeCRT.indexed_cube cube P inj inside e heS heT same
  have ng : gone ∉ insert keep S := by simp [Ne.symm distinct, gs]
  exact ng (bad ▸ mem_insert_self _ _)

def Indexed (Q : Fin 8 → ZMod 210) : Prop :=
  ∀ (e : Fin 8) (S T : Finset (Fin 8)), e ∉ S → e ∉ T →
    (∑ i ∈ S, (Q i-Q e)) = (∑ i ∈ T, (Q i-Q e)) → S=T

theorem quotient {A : Finset (ZMod 420)} (cube : CubeCRT.Cubes A)
    (P : Fin 9 → ZMod 420) (inj : Function.Injective P) (inside : ∀ i, P i ∈ A)
    {keep gone : Fin 9} (distinct : keep ≠ gone) (twin : P gone = P keep + 210)
    (f : Fin 8 ↪ Fin 9) (avoids : ∀ i, f i ≠ gone) :
    Indexed (fun i => project (P (f i))) := by
  intro e S T es et h
  have anchor (U : Finset (Fin 8)) (eu : e ∉ U) : f e ∉ U.map f := by
    intro m
    obtain ⟨i, hi, eq⟩ := mem_map.mp m
    exact eu (f.injective eq ▸ hi)
  have missing (U : Finset (Fin 8)) : gone ∉ U.map f := by
    intro m
    obtain ⟨i, _, eq⟩ := mem_map.mp m
    exact avoids i eq
  apply Finset.map_injective f
  apply physical cube P inj inside distinct twin (avoids e) (anchor S es) (anchor T et)
      (missing S) (missing T)
  simpa only [total, map_sum, map_sub, sum_map] using h

theorem injective_of_indexed {Q : Fin 8 → ZMod 210} (cube : Indexed Q) :
    Function.Injective Q := by
  intro i j h
  by_contra ne
  have hi : i ∉ ({j} : Finset (Fin 8)) := by simpa using ne
  have eq := cube i {j} ∅ hi (notMem_empty _) (by simp [h])
  exact (Finset.singleton_ne_empty j) eq

theorem nonunit_project {x y : ZMod 420} (h : ¬ IsUnit (x-y)) :
    ¬ IsUnit (project x - project y) := by
  rw [← map_sub]
  let z := x-y
  change ¬ IsUnit (project z)
  intro u
  have unitNat : z.val.Coprime 210 := by
    apply (ZMod.isUnit_iff_coprime _ _).mp
    simpa only [project, ZMod.castHom_apply, ZMod.cast_eq_val] using u
  have gcd : ∀ j : Fin 420, j.val.Coprime 210 → j.val.Coprime 420 := by decide +kernel
  have unit420 := (ZMod.isUnit_iff_coprime z.val 420).mpr (gcd ⟨z.val,z.val_lt⟩ unitNat)
  exact h (by simpa only [ZMod.natCast_zmod_val] using unit420)

theorem remove_twin {A : Finset (ZMod 420)} (cube : CubeCRT.Cubes A)
    (P : Fin 9 → ZMod 420) (inj : Function.Injective P) (inside : ∀ i, P i ∈ A)
    {keep gone : Fin 9} (distinct : keep ≠ gone) (twin : P gone = P keep + 210)
    (nonunit : ∀ i j, i ≠ j → ¬ IsUnit (P i-P j)) :
    ∃ Q : Fin 8 → ZMod 210, Function.Injective Q ∧ Indexed Q ∧
      ∀ i j, i ≠ j → ¬ IsUnit (Q i-Q j) := by
  let f : Fin 8 ↪ Fin 9 := ⟨gone.succAbove, Fin.succAbove_right_injective⟩
  have cubes := quotient cube P inj inside distinct twin f (Fin.succAbove_ne gone)
  exact ⟨_, injective_of_indexed cubes, cubes,
    fun i j ne => nonunit_project (nonunit _ _ (fun eq => ne (f.injective eq)))⟩
end FiniteModuli.TwinQuotient420

namespace FiniteModuli.TwinQuotient420
open Finset

private theorem share_seven {x y : ZMod 420} (non : ¬IsUnit (x-y))
    (unit : (Nat.dist (y.val%30) (x.val%30)).Coprime 30) : x.val%7=y.val%7 := by
  let c := ZMod.castHom (by decide : 30 ∣ 420) (ZMod 30)
  let d := ZMod.castHom (by decide : 7 ∣ 420) (ZMod 7)
  have h30 : ((x-y).val%30).Coprime 30 := by
    change ((x-y).val%30).gcd 30=1
    have h := gcd_val_diff (c y) (c x)
    rw [← map_sub] at h
    simp only [c, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast] at h
    exact h.trans unit
  have notC : ¬(x-y).val.Coprime 420 := fun h =>
    non (by simpa only [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime _ _).mpr h)
  have facts : ∀ i : Fin 420, (i.val%30).Coprime 30 →
      ¬i.val.Coprime 420 → i.val%7=0 := by decide +kernel
  have zero : d x - d y=0 := by
    rw [← map_sub]
    apply ZMod.val_injective 7
    simpa only [d, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast, ZMod.val_zero] using
      facts ⟨(x-y).val,(x-y).val_lt⟩ h30 notC
  simpa only [d, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast] using
    congrArg ZMod.val (sub_eq_zero.mp zero)

private theorem is_twin {x y : ZMod 420} (different : x ≠ y)
    (thirty : x.val%30=y.val%30) (seven : x.val%7=y.val%7) :
    x = y + 210 := by
  have hv : x.val % 210 = y.val % 210 :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 30 7)).mp ⟨thirty,seven⟩
  have eq : project x = project y := by
    apply ZMod.val_injective 210
    simpa only [project, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast] using hv
  exact (fiber eq).resolve_left different

theorem of_no_eight (noEight : ∀ Q : Fin 8 → ZMod 210, Function.Injective Q →
    Indexed Q → (∀ i j, i ≠ j → ¬IsUnit (Q i-Q j)) → False) :
    OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H3_R1.H3 := by
  classical
  intro A size _ _ non _ adjacent
  by_contra noCollision
  have cube : CubeCRT.Cubes A := by
    intro a ha S hs T ht eq
    by_contra ne
    exact noCollision ⟨a,ha,S,hs,T,ht,ne,eq⟩
  obtain ⟨r,hr,z,hz,unit⟩ := adjacent
  obtain ⟨x,hx,y,hy,xy⟩ := Finset.one_lt_card.mp hr
  obtain ⟨hx,xr⟩ := mem_filter.mp hx
  obtain ⟨hy,yr⟩ := mem_filter.mp hy
  have seven (w : ZMod 420) (hw : w ∈ A) (wr : w.val%30=r) : w.val%7=z.val%7 := by
    exact share_seven (non z hz w hw) (by simpa only [wr] using unit)
  have pair := is_twin xy (xr.trans yr.symm) ((seven x hx xr).trans (seven y hy yr).symm)
  let E : A ≃ Fin 9 := Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using size)
  let P (j : Fin 9) : ZMod 420 := (E.symm j).val
  have pin : Function.Injective P := Subtype.val_injective.comp E.symm.injective
  have inside (i) : P i ∈ A := (E.symm i).property
  let keep := E ⟨y,hy⟩
  let gone := E ⟨x,hx⟩
  have pkeep : P keep = y := congrArg Subtype.val (E.symm_apply_apply _)
  have pgone : P gone = x := congrArg Subtype.val (E.symm_apply_apply _)
  have ne : keep ≠ gone := fun eq => xy (pgone.symm.trans ((congrArg P eq.symm).trans pkeep))
  obtain ⟨Q,inj,good,bad⟩ := remove_twin cube P pin inside ne
    (by simpa only [pkeep,pgone] using pair)
    (fun i j _ => non (P j) (inside j) (P i) (inside i))
  exact noEight Q inj good bad
end FiniteModuli.TwinQuotient420
end

section
namespace FiniteModuli
theorem unit_normalizes {N : ℕ} [NeZero N] (x : ZMod N) :
    ∃ u : (ZMod N)ˣ, (u : ZMod N)*x = (x.val.gcd N : ℕ) := by
  obtain ⟨d,hd,_,⟨u,rfl⟩,h⟩ := ZMod.eq_unit_mul_divisor x
  have e : x.val.gcd N=d := by
    rw [h,gcd_unit_mul,ZMod.val_natCast,←Nat.gcd_rec,Nat.gcd_eq_right hd]
  refine ⟨u⁻¹,?_⟩
  rw [e,h,←mul_assoc,Units.inv_mul,one_mul]

end FiniteModuli
end

section
namespace FiniteModuli.Neighbors210

def Before (a b x y z : Nat) : Prop := ∀ u : Nat, u.Coprime 210 →
  a*210+b ≤ ((u*(y+210-x))%210)*210 + (u*(z+210-x))%210

def tail (i : Fin 5) : Fin 8 := ⟨i.val+3,by omega⟩

end FiniteModuli.Neighbors210
end

section
namespace FiniteModuli.Neighbors210

private def seedAPage : Nat → Nat
  | 0 => 0x202020202020202020202020202020202020202
  | 1 => 0x202020202020202020202020202020202020202
  | 2 => 0x303030303030303030303030303020202020202
  | 3 => 0x505050505050505030303030303030303030303
  | 4 => 0x606060606060606060606050505050505050505
  | 5 => 0xa0a0a0a0a0a0a0a070707070707070707070707
  | 6 => 0x462a23231e1e1515150f0f0f0f0e0e0e0e0e0e
  | _ => 0
def seedA (j : Fin 139) : Nat := ((seedAPage (j.val/20)) >>> (8*(j.val%20))) % 256

private def seedBPage : Nat → Nat
  | 0 => 0x242322201e1b18161412100e0c0a090807060504
  | 1 => 0x5452504e4d484644413e3c3a39383332302e2c2a
  | 2 => 0x2724211e1c1b1815120f0c0a09066664625f5d57
  | 3 => 0x28231e19140f0c0a695a574e4b423f3633302d2a
  | 4 => 0x5a42302a241e181514120c69504b46413c37322d
  | 5 => 0x5a5046322d281e1469544d463f38312a231c150e
  | 6 => 0x8c5469465a3c693f2a693c2d1e5446382a231c
  | _ => 0
def seedB (j : Fin 139) : Nat := ((seedBPage (j.val/20)) >>> (8*(j.val%20))) % 256

def cands (j : Fin 139) : Nat := match j.val with
  | 0 => 0x1f555555555555555555555d55555d555555555555555555557c0
  | 1 => 0xe90452530453494c14c535b04115b4c52452534c11494c105780
  | 2 => 0x555555575557555d55d57555515575d55555575d55555d555300
  | 3 => 0x2c11434611470d18519074e10054f09431434718050d18415600
  | 4 => 0x1951575555575d54555555d54055d55565575755555d54544400
  | 5 => 0x845071245161049449161a40051a4d065061609141849055000
  | 6 => 0x545475555551d55555575554055555555575515555951511000
  | 7 => 0x15555535554154d54d15575405534957155570d15555d544000
  | 8 => 0x55575555561d1c515575d54055d45165575505555d55510000
  | 9 => 0x1155515540115155914550405435545154550c555054440000
  | 10 => 0x5144345441441558155614041b5d145505601551049100000
  | 11 => 0x52450506194414d571d54054d44535535105141948400000
  | 12 => 0x40541514005851014165004110d405414204045149000000
  | 13 => 0x125244140149441545b44000719011450109044048000000
  | 14 => 0x4201041949409061a50040b49461065209041940000000
  | 15 => 0x520554194955d525254054b4d55552560d540900000000
  | 16 => 0x1305460d58154055d10044d4d135464100140c00000000
  | 17 => 0x401000004141140404010004411011400001000000000
  | 18 => 0x305120d4c10c524b14014a05124525104140000000000
  | 19 => 0x10004041850800024004000504104530c100000000000
  | 20 => 0x506155d509144b5405520d421555708100000000000
  | 21 => 0x110085010856084401084412142510c400000000000
  | 22 => 0x401000400000100040000000000001000000000000
  | 23 => 0x141049408020100045208041000404000000000000
  | 24 => 0x61c00109524844015800161425300000000000000
  | 25 => 0x21049409000b40051249021021300000000000000
  | 26 => 0x1d08104424854004801121424400000000000000
  | 27 => 0x809409024250041209061025000000000000000
  | 28 => 0x40408100010004040400101000000000000000
  | 29 => 0x101408500040010201001424000000000000000
  | 30 => 0x8101020810044801020400000000000000000
  | 31 => 0x810c520844014a00121400000000000000000
  | 32 => 0x100000200000200000400000000000000000
  | 33 => 0x504120904004800121000000000000000000
  | 34 => 0x109000250051209060000000000000000000
  | 35 => 0x9020b14044809100000000000000000000
  | 36 => 0x4000000044000100000000000000000000
  | 37 => 0x1120804014808400000000000000000000
  | 38 => 0x4010001000000000000000000000
  | 39 => 0x210040008000000000000000000000
  | 40 => 0x20250040200000000000000000000000
  | 41 => 0x240054800000000000000000000000
  | 42 => 0x4054000000000000000000000000
  | 43 => 0x14010000000000000000000000000
  | 44 => 0x14040000000000000000000000000
  | 45 => 0x0
  | 46 => 0x9249249249249249249249249249249249249249249249249200
  | 47 => 0x1049249249249249249249249249249249249249249249209000
  | 48 => 0x902100820004000a201081200048108041000200051008000
  | 49 => 0x241249249249249049241241241249248249249249209048000
  | 50 => 0x49269249249248049209289209249248049249249249240000
  | 51 => 0x9249201249048048249249245209240049049249251200000
  | 52 => 0x124920924824804924924924d249208048249249219000000
  | 53 => 0x2292412482480412010c1240049048041241240248000000
  | 54 => 0x41209208248001008208208249040009208208240000000
  | 55 => 0x8001000208040048081204201040008001040200000000
  | 56 => 0x9249041248008249041048248208049041240200000000
  | 57 => 0x1009008248048040001240001008008209049000000000
  | 58 => 0x248040040040200001200000048040048048000000000
  | 59 => 0x41200000008208000200009208040000240000000000
  | 60 => 0x9000008040248001000009048008001200000000000
  | 61 => 0x1200048008008049208048008048001000000000000
  | 62 => 0x40048048041240000040048008000000000000
  | 63 => 0x200000000040040000000000000
  | 64 => 0x8000000000001000000008000000000000000000
  | 65 => 0x48048048001200008048040000000000000000
  | 66 => 0x40000001000040040000000000000000000
  | 67 => 0x48008000200008040000000000000000000
  | 68 => 0x40001000000000000000000000000000
  | 69 => 0x200040000000000000000000000
  | 70 => 0x1000000000000000000000000000
  | 71 => 0x1000000000000000000000000000
  | 72 => 0x2108421084210842108421084210842108421084210842108000
  | 73 => 0x1000000042040001004001040028001040010040000000
  | 74 => 0x108421084210842108421084210842108421084210842100000
  | 75 => 0x8421084210802100421004210040108421084210842000000
  | 76 => 0x401084200842000420084200842100421080210840000000
  | 77 => 0x21084010842008021004010840008421004210800000000
  | 78 => 0x1084210802108001084200800108421084210000000000
  | 79 => 0x84000042100001004200000108001084200000000000
  | 80 => 0x200042008000084200800108421004000000000000
  | 81 => 0x200800100001004010800100400080000000000000
  | 82 => 0x10000000000000200000000001000000000000000
  | 83 => 0x2000000004000000008020000000000000000
  | 84 => 0x108000000200000008400000000000000000
  | 85 => 0x2100000004000000108000000000000000000
  | 86 => 0x108000004200000100000000000000000000
  | 87 => 0x4000000000000000000000000000
  | 88 => 0x4000000000000000000000000000
  | 89 => 0x1041041041041041041041041041041041041041041041040000
  | 90 => 0x40041041041041041041000041041041041041040001000000
  | 91 => 0x8001040010040001001000000040000001101000040000000
  | 92 => 0x8040001001000000040000001001000040000041000000000
  | 93 => 0x1000041000040001040000001041000040040000040000000
  | 94 => 0x41040001040001041000001040000041001001000000000
  | 95 => 0x1000000000041000000041000000000040000000000
  | 96 => 0x41000000001040000001041000040001000000000000
  | 97 => 0x1000040000001000000041000000000000000000000
  | 98 => 0x40000040000001000000000000000000000000
  | 99 => 0x40000000000000000000000000000000
  | 100 => 0x810204081020408102040810204081020408102040810200000
  | 101 => 0x10204081020408102040810204081020408102040810000000
  | 102 => 0x204081000400102040010204000020408102040800000000
  | 103 => 0x4081020008102000810200081020408102040000000000
  | 104 => 0x81000408002040010200081020408002000000000000
  | 105 => 0x1000400102040800200080020400100000000000000
  | 106 => 0x20000000000010004001000008000000000000000
  | 107 => 0x8002000000200000020400000000000000000
  | 108 => 0x8102000010200000020000000000000000000
  | 109 => 0x200001000000000000000000000
  | 110 => 0x10000000000000000000000000000
  | 111 => 0x10000000000000000000000000000
  | 112 => 0x100401004010040100401004010040100401004010040000000
  | 113 => 0x401004010040100401000010040100401000210000000000
  | 114 => 0x1080010040100000000000000000400004000000000000
  | 115 => 0x80000040000000000000040100000000000000000000
  | 116 => 0x0
  | 117 => 0x40100400000000000100000000000000000000
  | 118 => 0x40000000000000000000000
  | 119 => 0x0
  | 120 => 0x10004001000400100040010004001000400100040000000000
  | 121 => 0x204000000000100000000004000000400100000000000000
  | 122 => 0x4001000400100040000004001000000100000000000000
  | 123 => 0x100000000000000000400000000000000000
  | 124 => 0x400100000000000001000000000000000000000
  | 125 => 0x100000000000000000000000000000000000
  | 126 => 0x8001000200040008001000200040008001000200000000000
  | 127 => 0x1000000040008001000200000008001000000000000000
  | 128 => 0x200000000001000000040000000000000000000000
  | 129 => 0x1000000000000000000000000000000
  | 130 => 0x200001000008000040000200001000008000000000000000
  | 131 => 0x1000000000000000200001000000000000000000000
  | 132 => 0x40000000000000000000000000000000
  | 133 => 0x1000000040000001000000040000000000000000000000
  | 134 => 0x0
  | 135 => 0x80000000100000000200000000000000000000000000
  | 136 => 0x100000000000000000000000000000000000
  | 137 => 0x1000000000040000000000000000000000000000000
  | 138 => 0x0
  | _ => 0

def MinOn (a b : Nat) (xs : List Nat) : Prop :=
  ∀ x ∈ xs, ∀ y ∈ xs, ∀ z ∈ xs, x ≠ y → x ≠ z → y ≠ z → Before a b x y z

end FiniteModuli.Neighbors210
end

section
open Finset
namespace FiniteModuli.Neighbors210

abbrev Ix := Fin 8
abbrev R := ZMod 210

def Law (Q : Ix → R) : Prop := Function.Injective Q ∧ TwinQuotient420.Indexed Q ∧
    ∀ i j, i≠j → ¬IsUnit (Q i-Q j)

private def move (P : Ix → R) (s : Equiv.Perm Ix) (u : Rˣ) (i : Ix) :=
  (u:R)*(P (s i)-P (s 0))

private theorem moved (P : Ix → R) (s : Equiv.Perm Ix) (u : Rˣ) (law : Law P) :
    Law (move P s u) := by
  obtain ⟨inj,cube,non⟩ := law
  have delta (i e : Ix) : move P s u i-move P s u e=(u:R)*(P (s i)-P (s e)) := by
    unfold move;ring
  refine ⟨fun i j h => s.injective (inj (sub_left_inj.mp ((Units.mulLeft u).injective h))),?_,?_⟩
  · intro e S T hs ht eq
    apply Finset.map_injective s.toEmbedding
    apply cube (s e)
    · simpa using hs
    · simpa using ht
    apply (Units.mulLeft u).injective
    change (u:R)*_=(u:R)*_
    simpa only [delta,Finset.sum_map,Equiv.coe_toEmbedding,←Finset.mul_sum] using eq
  · intro i j ne h
    rw [delta] at h
    exact non _ _ (s.injective.ne ne) (isUnit_of_mul_isUnit_right h)

theorem relabel (Q : Ix→R) (s : Equiv.Perm Ix) (law : Law Q) (hz : Q (s 0)=0) : Law (Q ∘ s) := by
  have eq : move Q s 1 = Q ∘ s := by funext i; simp [move,hz]
  exact eq ▸ moved Q s 1 law

private def rank (q : Ix → R) := (q 1).val*210+(q 2).val

private def three (i j k : Ix) : Equiv.Perm Ix :=
  let a := Equiv.swap 0 i
  let b := (Equiv.swap 1 (a.symm j)).trans a
  (Equiv.swap 2 (b.symm k)).trans b

private theorem puts (i j k : Ix) (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    three i j k 0=i ∧ three i j k 1=j ∧ three i j k 2=k := by
  revert i j k
  decide +kernel

private theorem normalized (P : Ix → R) (law : Law P) :
    ∃ Q : Ix → R,Law Q ∧ Q 0=0 ∧ ∀ (i j k : Ix),i≠j → i≠k → j≠k → ∀u : Rˣ,
    rank Q≤((u:R)*(Q j-Q i)).val*210+((u:R)*(Q k-Q i)).val := by
  classical
  let hit (n : Nat) := ∃ (s : Equiv.Perm Ix) (u : Rˣ), rank (move P s u)=n
  let f := move P (Equiv.refl _) 1
  have ex : ∃ n,hit n := ⟨rank f,Equiv.refl _,1,rfl⟩
  obtain ⟨s0,u0,e⟩ := Nat.find_spec ex
  let Q := move P s0 u0
  have good : Law Q := moved P s0 u0 law
  have zero : Q 0=0 := by simp [Q,move]
  change rank Q=Nat.find ex at e
  refine ⟨Q,good,zero,?_⟩
  intro i j k ij ik jk u
  let s := three i j k
  obtain ⟨h0,h1,h2⟩ := puts i j k ij ik jk
  let q := move Q s u
  have composed : q=move P (s.trans s0) (u*u0) := by
    funext v
    simp only [q,Q,move,Equiv.trans_apply,Units.val_mul]
    ring
  have mem : hit (rank q) := ⟨s.trans s0,u*u0,congrArg rank composed.symm⟩
  have h := Nat.find_min' ex mem
  simpa only [←e,rank,q,s,move,h0,h1,h2] using h

private theorem cmp {Q : Ix→R} (i j : Ix) (u : Nat) (hu : u.Coprime 210) :
    (((ZMod.unitOfCoprime u hu:Rˣ):R)*(Q j-Q i)).val = (u*((Q j).val+210-(Q i).val))%210 := by
  change ((u:R)*(Q j-Q i)).val=_
  rw [ZMod.val_mul,ZMod.val_natCast,Nat.mod_mul_mod]
  have ci : (Q i).val≤(Q j).val+210 := by have := (Q i).val_lt;omega
  have cast : ((((Q j).val+210-(Q i).val:Nat):R))=Q j-Q i := by
    rw [Nat.cast_sub ci,Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
    rw [ZMod.natCast_self,add_zero]
  rw [←cast,ZMod.val_natCast,Nat.mul_mod_mod]

theorem physical_seed (P : Ix → R) (law : Law P) :
    ∃ Q : Ix→R, Law Q ∧ Q 0=0 ∧ 0<(Q 1).val ∧ (Q 1).val<(Q 2).val ∧ (Q 1).val∣210 ∧
    (∀i j : Ix,i≠j → ¬ (Nat.dist (Q i).val (Q j).val).Coprime 210) ∧
    ∀ i j k : Ix,i≠j → i≠k → j≠k → Before (Q 1).val (Q 2).val (Q i).val (Q j).val (Q k).val := by
  obtain ⟨Q,g,z,h⟩ := normalized P law
  have pos : 0<(Q 1).val := by
    by_contra! e
    have bad : Q 1=Q 0 := ZMod.val_injective 210 (by rw [z,ZMod.val_zero];omega)
    exact (by decide : (1:Ix)≠0) (g.1 bad)
  have diff : (Q 1).val≠(Q 2).val := fun e => (by decide : (1:Ix)≠2) (g.1 (ZMod.val_injective _ e))
  have swap := h 0 2 1 (by decide) (by decide) (by decide) 1
  simp only [z,sub_zero,Units.val_one,one_mul,rank] at swap
  have ord : (Q 1).val<(Q 2).val := by omega
  obtain ⟨u,eu⟩ := unit_normalizes (Q 1)
  have norm := h 0 1 2 (by decide) (by decide) (by decide) u
  simp only [rank,z,sub_zero,eu,ZMod.val_natCast] at norm
  have ga := Nat.gcd_le_left 210 pos
  have small := (Q 1).val_lt
  have other := ((u:R)*Q 2).val_lt
  have gd : (Q 1).val.gcd 210=(Q 1).val := by rw [Nat.mod_eq_of_lt (by omega)] at norm;omega
  refine ⟨Q,g,z,pos,ord,gd ▸ Nat.gcd_dvd_right _ _,?_,?_⟩
  · intro i j ne co
    apply g.2.2 _ _ ne
    apply (ZMod.natCast_zmod_val (Q i-Q j)) ▸ (ZMod.isUnit_iff_coprime (Q i-Q j).val 210).mpr _
    change (Q i-Q j).val.gcd 210=1
    rw [gcd_val_diff,Nat.dist_comm]
    exact co
  · intro i j k ij ik jk u hu
    simpa only [rank,cmp i j u hu,cmp i k u hu] using h i j k ij ik jk (ZMod.unitOfCoprime u hu)

end FiniteModuli.Neighbors210
end

section
namespace FiniteModuli.Neighbors210
open Finset

private theorem sort_values (v : Fin 5 → Nat) (inj : Function.Injective v) :
    ∃ σ : Equiv.Perm (Fin 5), ((List.finRange 5).map (fun i => v (σ i))).Pairwise (·<·) := by
  classical
  let S := univ.image v
  have h (i : Fin 5) : v i∈S := mem_image.mpr ⟨i,mem_univ _,rfl⟩
  have bij : Function.Bijective (fun i => (⟨v i,h i⟩: S)) := by
    refine ⟨fun _ _ e => inj (congrArg Subtype.val e),?_⟩
    intro a
    obtain ⟨j,_,e⟩ := mem_image.mp a.property
    exact ⟨j,Subtype.ext e⟩
  let t := Equiv.ofBijective _ bij
  have card : S.card=5 := by simp only [S,card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  let e := S.orderIsoOfFin card
  let σ : Equiv.Perm (Fin 5) := e.toEquiv.trans t.symm
  refine ⟨σ,?_⟩
  have eq (i) : v (σ i)=(e i).val := congrArg Subtype.val (t.apply_symm_apply (e i))
  rw [List.pairwise_map]
  exact (by decide : (List.finRange 5).Pairwise (·<·)).imp (fun {a b} lt => by
    rw [eq,eq]
    exact e.strictMono lt)

private def liftTail (s : Equiv.Perm (Fin 5)) : Equiv.Perm Ix :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr (Equiv.refl (Fin 3)) s).trans finSumFinEquiv)

private theorem right_tail (i : Fin 5) : Fin.natAdd 3 i=tail i := Fin.ext (by simp [tail];omega)

private theorem lift_at (s : Equiv.Perm (Fin 5)) (i : Fin 5) : liftTail s (tail i)=tail (s i) := by
  have rr (k : Fin 5) : finSumFinEquiv (Sum.inr k : Fin 3 ⊕ Fin 5)=tail k :=
    (finSumFinEquiv_apply_right k).trans (right_tail k)
  rw [←rr,←rr]
  change finSumFinEquiv ((Equiv.sumCongr (Equiv.refl (Fin 3)) s) (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr i))))=_
  rw [Equiv.symm_apply_apply]
  rfl

theorem sorted_relabel (Q : Ix→R) (law : Law Q) (z : Q 0=0) :
    ∃ Q' : Ix→R,Law Q' ∧ Q' 0=0 ∧ Q' 1=Q 1 ∧ Q' 2=Q 2 ∧
      (∀ i,∃j,Q' (tail i)=Q (tail j)) ∧
      ((List.finRange 5).map (fun i => (Q' (tail i)).val)).Pairwise (·<·) := by
  have inj : Function.Injective (fun i => (Q (tail i)).val) := by
    intro i j eq
    have a := law.1 (ZMod.val_injective _ eq)
    have b := congrArg Fin.val a
    change i.val+3=j.val+3 at b
    exact Fin.ext (by omega)
  obtain ⟨σ,hσ⟩ := sort_values _ inj
  let s := liftTail σ
  have h0 : s 0=0 := rfl
  have h1 : s 1=1 := rfl
  have h2 : s 2=2 := rfl
  refine ⟨Q ∘ s,relabel Q s law (by rw [h0,z]),?_,?_,?_,?_,?_⟩
  · simpa only [Function.comp_apply,h0] using z
  · exact congrArg Q h1
  · exact congrArg Q h2
  · intro i;exact ⟨σ i,congrArg Q (lift_at σ i)⟩
  · simpa only [Function.comp_apply,s,lift_at] using hσ
end FiniteModuli.Neighbors210
end

section
namespace FiniteModuli.Neighbors210

def SeedsCovered : Prop := ∀ a b : Nat, 0<a → a<b → b<210 → a∣210 →
    1<a.gcd 210 → 1<b.gcd 210 → 1<(b-a).gcd 210 → MinOn a b [0,a,b] →
    ∃ j : Fin 139,seedA j=a ∧ seedB j=b

def CandidatesCovered : Prop := ∀ (j : Fin 139) (z : Nat),0<z → z<210 → z≠seedA j → z≠seedB j →
    1<z.gcd 210 → 1<(Nat.dist (seedA j) z).gcd 210 → 1<(Nat.dist (seedB j) z).gcd 210 →
    MinOn (seedA j) (seedB j) [0,seedA j,seedB j,z] → (cands j).testBit z=true

theorem normalized_of_cover (seeds : SeedsCovered) (candidates : CandidatesCovered) (P : Ix→R) (lp : Law P) :
    ∃ (j : Fin 139) (Q : Ix→R),Q 0=0 ∧ (Q 1).val=seedA j ∧ (Q 2).val=seedB j ∧
      (∀i,(cands j).testBit (Q (tail i)).val=true) ∧
      ((List.finRange 5).map (fun i => (Q (tail i)).val)).Pairwise (·<·) ∧ Law Q := by
  obtain ⟨Q,law,zero,pos,ord,dvd,non,min⟩ := physical_seed P lp
  let a := (Q 1).val
  let b := (Q 2).val
  have q0 : (Q 0).val=0 := by simp [zero]
  have distinct (i j : Ix) (ne : i≠j) : (Q i).val ≠ (Q j).val := fun h => ne (law.1 (ZMod.val_injective _ h))
  have components (i j : Ix) (ne : i≠j) : 1<(Nat.dist (Q i).val (Q j).val).gcd 210 := by
    have h := non i j ne
    change _ ≠ 1 at h
    have p : 0<(Nat.dist (Q i).val (Q j).val).gcd 210 := Nat.gcd_pos_of_pos_right _ (by decide)
    omega
  have unit0 (i : Ix) (ne : i≠0) : 1<(Q i).val.gcd 210 := by simpa [q0,Nat.dist] using components i 0 ne
  have sub : Nat.dist a b=b-a := by dsimp [a,b,Nat.dist];omega
  have minimal (xs : List Nat) (sub : ∀x∈xs, ∃ i,(Q i).val=x) : MinOn a b xs := by
    intro x hx y hy z hz xy xz yz
    obtain ⟨i,rfl⟩ := sub x hx
    obtain ⟨j,rfl⟩ := sub y hy
    obtain ⟨k,rfl⟩ := sub z hz
    exact min i j k (fun h => xy (congrArg (fun v => (Q v).val) h))
      (fun h => xz (congrArg (fun v => (Q v).val) h)) (fun h => yz (congrArg (fun v => (Q v).val) h))
  have base : ∀x∈[0,a,b],∃i,(Q i).val=x := by
    intro x mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact ⟨0,q0⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  obtain ⟨j,aj,bj⟩ := seeds a b pos ord (Q 2).val_lt dvd (unit0 1 (by decide)) (unit0 2 (by decide))
    (sub ▸ components 1 2 (by decide)) (minimal _ base)
  have live (t : Fin 5) : (cands j).testBit (Q (tail t)).val=true := by
    let z := (Q (tail t)).val
    have tailNe (h : Ix) (lh : h.val<3) : tail t≠h := by
      intro bad
      have v := congrArg Fin.val bad
      dsimp [tail] at v
      omega
    have ne0 := distinct (tail t) 0 (tailNe _ (by decide))
    rw [q0] at ne0
    apply candidates j z (by dsimp [z];omega) (Q (tail t)).val_lt
    · rw [aj];exact distinct _ _ (tailNe _ (by decide))
    · rw [bj];exact distinct _ _ (tailNe _ (by decide))
    · exact unit0 _ (tailNe _ (by decide))
    · rw [aj];exact components 1 _ (Ne.symm (tailNe _ (by decide)))
    · rw [bj];exact components 2 _ (Ne.symm (tailNe _ (by decide)))
    · rw [aj,bj]
      apply minimal
      intro x mem
      by_cases eq : x=z
      · exact ⟨tail t,eq.symm⟩
      · exact base _ (by simpa [eq] using mem)
  obtain ⟨W,wl,w0,w1,w2,tr,sorted⟩ := sorted_relabel Q law zero
  refine ⟨j,W,w0,(congrArg ZMod.val w1).trans aj.symm,(congrArg ZMod.val w2).trans bj.symm,?_,sorted,wl⟩
  intro i
  obtain ⟨t,eq⟩ := tr i
  rw [eq]
  exact live t

end FiniteModuli.Neighbors210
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
def unary (w : Words) (v : Nat) : Bool := !w.2.2.testBit v
def pairOK (w : Words) (y z : Nat) : Bool :=
  !w.1.testBit (off z y) && !w.2.1.testBit ((y+z)%210)

end FiniteModuli.Halves210
end

section
open Finset
namespace FiniteModuli.Halves210

def reach (a : Nat) : List Nat → Nat×Bool
  | [] => (1,true)
  | x::xs =>
    let z := reach a xs
    if x=a then z else
      let shifted := rotn (off x a) z.1
      (z.1 ||| shifted,z.2 && (z.1 &&& shifted)==0)

private theorem rbits {d b x : Nat} (hd : d ≤ 210) (h : (rotn d b).testBit x=true) :
    ∃ t,b.testBit t=true ∧ (x : R)=(t : R)+d := by
  simp only [rotn,Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,
    Bool.and_eq_true,Bool.or_eq_true] at h
  rcases h.1 with ⟨hle,hbit⟩|hbit
  · have le : d ≤ x := of_decide_eq_true hle
    exact ⟨x-d,hbit,by rw [←Nat.cast_add,Nat.sub_add_cancel le]⟩
  · exact ⟨210-d+x,hbit,by
      rw [←Nat.cast_add,show 210-d+x+d=210+x by omega,Nat.cast_add,ZMod.natCast_self,zero_add]⟩

theorem reach_ok (Q : I → R) (cube : Cubes Q) (a : I) (l : List I) (nd : l.Nodup) :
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
        obtain ⟨v,hit,e⟩ := rbits (Nat.mod_lt _ (by decide : 0 < 210)).le h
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

end FiniteModuli.Halves210
end

section
open FiniteModuli.Halves210
namespace FiniteModuli.Neighbors210

def unitMask : Nat := 821732049625014741713011789280065452279065721747862421950027773
def nonUnit (x y : Nat) := unitMask.testBit (off y x)

private theorem nonUnit_of {x y : R} (h : ¬IsUnit (y-x)) : nonUnit x.val y.val=true := by
  have finite : ∀ i : Fin 210,unitMask.testBit i.val=decide (¬i.val.Coprime 210) := by decide +kernel
  have hn : ¬(y-x).val.Coprime 210 := by
    intro cp
    have ok := (ZMod.isUnit_iff_coprime (y-x).val 210).mpr cp
    exact h (by simpa using ok)
  have d : ((off y.val x.val : Nat) : R)=y-x := by
    rw [off,ZMod.natCast_mod,Nat.cast_sub (by have := ZMod.val_lt x;omega),Nat.cast_add,
      ZMod.natCast_self,add_zero,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
  have vv := congrArg ZMod.val d
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt (show off y.val x.val<210 from Nat.mod_lt _ (by decide))] at vv
  rw [nonUnit,vv,finite ⟨(y-x).val,ZMod.val_lt _⟩]
  exact decide_eq_true hn

def adjacent (w : Words) (y z : Nat) := decide (y<z) && nonUnit y z && pairOK w y z

def acceptable (ps : List Nat) := (reach (ps.head?.getD 0) ps).2

def recurs : Nat → List Nat → List Nat → Bool
 | 0,ps,_ => !acceptable ps
 | n+1,ps,vs =>
    !acceptable ps || (let w:=allMasks ps
                       let cs:=vs.filter (unary w)
                       decide (cs.length<n+1) || cs.all (fun y =>
                         let next:=cs.filter (adjacent w y)
                         decide (next.length<n) || recurs n (y::ps) next))

def values (c : Nat) := (List.range 210).filter (fun j => c.testBit j)
def blocked (a b c : Nat) :=
  let ps:=[0,a,b]
  !(reach a ps).2 || !(reach b ps).2 || recurs 5 ps (values c)

private theorem goodPair {Q : I→R} {w : Words} {l : List I} (h : Admits w Q l)
    {e f : I} (en : e∉l) (fn_ : f∉l) (ne : e≠f) : pairOK w (Q e).val (Q f).val=true := by
  obtain ⟨a,b⟩:=h.2 _ _ en fn_ ne
  have s : ((Q e).val+(Q f).val)%210=(Q e+Q f).val := (ZMod.val_add _ _).symm
  have m : ((off (Q f).val (Q e).val : Nat):R)=Q f-Q e := by
    rw [off,ZMod.natCast_mod,Nat.cast_sub (by have := ZMod.val_lt (Q e);omega),Nat.cast_add,
      ZMod.natCast_self,add_zero,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
  have d := congrArg ZMod.val m
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt (show off (Q f).val (Q e).val<210 from Nat.mod_lt _ (by decide))] at d
  simp [pairOK,s,d,a,b]

private theorem complete {Q : I→R} (cube : Cubes Q) (non : ∀i j,i≠j→¬IsUnit (Q i-Q j))
    (left : List I) (l : List I) (vs : List Nat)
    (nd : l.Nodup) (nonempty : l≠[]) (nr : left.Nodup) (sep : ∀i∈left,i∉l)
    (ord : (left.map (fun i=>(Q i).val)).Pairwise (·<·))
    (mem : ∀i∈left,(Q i).val∈vs) :
    recurs left.length (l.map (fun i=>(Q i).val)) vs=false := by
  have good : acceptable (l.map (fun i=>(Q i).val))=true := by
    cases l with
    | nil => exact (nonempty rfl).elim
    | cons j ls => exact (reach_ok Q cube j (j::ls) nd).2
  induction left generalizing l vs with
  | nil => simpa [recurs] using good
  | cons j js ih =>
    let w:=allMasks (l.map (fun i=>(Q i).val))
    let cs:=vs.filter (unary w)
    let y:=(Q j).val
    have ad:=all_admit cube l nd
    have has (i) (m : i∈j::js) : (Q i).val∈cs := List.mem_filter.mpr
      ⟨mem i m,by simp [unary,w,ad.1 i (sep i m)]⟩
    have sub : (j::js).map (fun i=>(Q i).val) ⊆ cs := by
      intro z hz;obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hz;exact has i hi
    have card := ord.nodup.length_le_of_subset sub
    simp only [List.length_map,List.length_cons] at card
    let next:=cs.filter (adjacent w y)
    have ii:=List.pairwise_cons.mp ord
    have covered (i) (m:i∈js) : (Q i).val∈next := by
      have neq : j≠i := fun eq => (List.nodup_cons.mp nr).1 (eq ▸ m)
      have im:=List.mem_cons_of_mem j m
      apply List.mem_filter.mpr
      refine ⟨has i im,?_⟩
      have fo:=goodPair ad (sep j (.head _)) (sep i im) neq
      have gt:=ii.1 _ (List.mem_map.mpr ⟨i,m,rfl⟩)
      simp [adjacent,y,gt,nonUnit_of (non i j (Ne.symm neq)),w,fo]
    have sub' : js.map (fun i=>(Q i).val) ⊆ next := by
      intro z hz;obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hz;exact covered i hi
    have card':=ii.2.nodup.length_le_of_subset sub'
    simp only [List.length_map] at card'
    have newnd:=List.nodup_cons.mpr ⟨sep j (.head _),nd⟩
    have nc : ∀i∈js,i∉j::l := by
      intro i m;exact fun h => (List.mem_cons.mp h).elim
        (fun eq => (List.nodup_cons.mp nr).1 (eq ▸ m)) (sep i (.tail _ m))
    have nxt:=ih (j::l) next newnd (by simp) (List.nodup_cons.mp nr).2 nc ii.2 covered (reach_ok Q cube j _ newnd).2
    change (!acceptable (l.map _) || (decide (cs.length<js.length+1) || cs.all _))=false
    simp only [good,Bool.not_true,Bool.false_or,decide_eq_false (Nat.not_lt.mpr card)]
    apply Bool.eq_false_iff.mpr
    intro all
    have z:=List.all_eq_true.mp all y (has j (.head _))
    change (decide (next.length<js.length) || recurs js.length (y::l.map _) next)=true at z
    rw [decide_eq_false (Nat.not_lt.mpr card'),Bool.false_or] at z
    exact Bool.noConfusion (nxt.symm.trans z)


theorem blocked_sound (a b c : Nat) {Q : Fin 8→ZMod 210} (cube : Cubes Q)
    (non : ∀i j,i≠j → ¬IsUnit (Q i-Q j)) (h0 : (Q 0).val=0) (ha : (Q 1).val=a) (hb : (Q 2).val=b)
    (members : ∀ i : Fin 5,c.testBit (Q (tail i)).val=true)
    (ord : ((List.finRange 5).map (fun i=>(Q (tail i)).val)).Pairwise (·<·)) :
    blocked a b c=false := by
  let l : List I := [0,1,2]
  let js := (List.finRange 5).map tail
  have nd : l.Nodup := by decide
  have rs := complete cube non js l (values c) nd (by decide) (by decide) (by decide)
    (by simpa [js,List.map_map,Function.comp_def] using ord) (by
      intro i m;obtain ⟨v,_,rfl⟩:=List.mem_map.mp m
      exact List.mem_filter.mpr ⟨List.mem_range.mpr (ZMod.val_lt _),members v⟩)
  have fa := (reach_ok Q cube 1 l nd).2
  have fb := (reach_ok Q cube 2 l nd).2
  simp only [l,List.map_cons,List.map_nil,h0,ha,hb] at fa fb rs
  simpa [blocked,fa,fb,js] using rs
end FiniteModuli.Neighbors210
end

section
open FiniteModuli.Halves210
namespace FiniteModuli.Neighbors210

def need (a b : Nat) :=
  let ps:=[0,a,b]
  (reach a ps).2 && (reach b ps).2 && acceptable ps
def fourths (a b c : Nat) : List (Nat×List Nat) :=
  if need a b then
    let ps:=[0,a,b]
    let w:=allMasks ps
    let cs:=(values c).filter (unary w)
    if cs.length<5 then [] else
      (cs.map (fun y => (y,cs.filter (adjacent w y)))).filter (fun r=>4≤r.2.length)
  else []

def task (a b c j : Nat) : Bool :=
  ((fourths a b c)[j]?.map (fun t => recurs 4 [t.1,0,a,b] t.2)).getD true

theorem from_fourths (a b c : Nat) (m : Nat) (len : (fourths a b c).length=m)
    (all : ∀ j : Fin m,task a b c j.val=true) : blocked a b c=true := by
  let ps:=[0,a,b]
  let w:=allMasks ps
  let cs:=(values c).filter (unary w)
  by_cases aa : (reach a ps).2=true
  · by_cases bb : (reach b ps).2=true
    · by_cases good : acceptable ps=true
      · have ok : need a b=true := by simp [need,ps] at *;exact ⟨⟨aa,bb⟩,good⟩
        change (!(reach a ps).2 || !(reach b ps).2 || (!acceptable ps || (decide (cs.length<5) || cs.all _)))=true
        simp only [aa,bb,good,Bool.not_true,Bool.false_or]
        by_cases small : cs.length<5
        · simp [small]
        · rw [decide_eq_false small,Bool.false_or]
          apply List.all_eq_true.mpr
          intro y hy
          let rest := cs.filter (adjacent w y)
          change (decide (rest.length<4) || recurs 4 [y,0,a,b] rest)=true
          by_cases tiny : rest.length<4
          · simp [tiny]
          · rw [decide_eq_false tiny,Bool.false_or]
            have mem : (y,rest) ∈ fourths a b c := by
              rw [fourths,if_pos ok]
              change (y,rest)∈(if cs.length<5 then [] else _)
              rw [if_neg small]
              exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨y,hy,rfl⟩,decide_eq_true (Nat.le_of_not_gt tiny)⟩
            obtain ⟨j,hj,atj⟩ := List.getElem_of_mem mem
            have h := all ⟨j,len ▸ hj⟩
            simpa only [task,List.getElem?_eq_getElem hj,atj,Option.map_some,Option.getD_some] using h
      · simp only [blocked,recurs,show acceptable [0,a,b]=false from Bool.eq_false_iff.mpr good,
          Bool.not_false,Bool.true_or,Bool.or_true]
    · change (!(reach a ps).2 || !(reach b ps).2 || _)=true
      simp [Bool.eq_false_iff.mpr bb]
  · change (!(reach a ps).2 || _ || _)=true
    simp [Bool.eq_false_iff.mpr aa]

def case210 (j : Fin 139) := blocked (seedA j) (seedB j) (cands j)

end FiniteModuli.Neighbors210
end

section
open FiniteModuli.Halves210
namespace FiniteModuli.Neighbors210

def stage (a b c y : Nat) :=
  if !c.testBit y then true else
    let ps:=[0,a,b]
    let w:=allMasks ps
    if !need a b || !unary w y then true else
      let cs:=(values c).filter (unary w)
      let next:=cs.filter (adjacent w y)
      decide (next.length<4) || recurs 4 (y::ps) next

theorem of_stage (a b c : Nat) (all : ∀ y,y<210→stage a b c y=true) : blocked a b c=true := by
  apply from_fourths a b c _ rfl
  intro i
  let t:=(fourths a b c)[i.val]
  have mem : t∈fourths a b c := List.getElem_mem ..
  let w:=allMasks [0,a,b]
  let cs:=(values c).filter (unary w)
  by_cases full : need a b=true
  · unfold fourths at mem
    rw [if_pos full] at mem
    change t∈(if cs.length<5 then [] else _) at mem
    split at mem
    · simp at mem
    obtain ⟨hy,hn⟩ := List.mem_filter.mp mem
    obtain ⟨y,cy,e⟩ := List.mem_map.mp hy
    have cv := List.mem_filter.mp cy
    have bits:=List.mem_filter.mp cv.1
    have hv:=List.mem_range.mp bits.1
    have good:=all y hv
    have m : 4≤(cs.filter (adjacent w y)).length := by
      have hn' : 4≤t.2.length := of_decide_eq_true hn
      rw [←e] at hn'
      exact hn'
    change ((fourths a b c)[i.val]?.map _).getD true=true
    rw [List.getElem?_eq_getElem i.isLt]
    change recurs 4 (t.1::[0,a,b]) t.2=true
    rw [←e]
    change recurs 4 [y,0,a,b] (cs.filter (adjacent w y))=true
    simp only [stage,bits.2,Bool.not_true,if_false,full,cv.2,Bool.false_or,Bool.false_eq_true] at good
    change (decide ((cs.filter (adjacent w y)).length<4) || recurs 4 [y,0,a,b] (cs.filter (adjacent w y)))=true at good
    rwa [decide_eq_false (Nat.not_lt.mpr m),Bool.false_or] at good
  · simp [fourths,full] at mem

def Checks (j : Fin 139) (s n : Nat) : Prop :=
  ∀ y,s≤y→y<s+n→stage (seedA j) (seedB j) (cands j) y=true
def sweep (j : Fin 139) (s n : Nat) :=
  (List.range' s n).all (stage (seedA j) (seedB j) (cands j))
theorem by_sweep {j s n} (check : sweep j s n=true) : Checks j s n := by
  intro y lo hi
  exact List.all_eq_true.mp check y (List.mem_range'.mpr ⟨y-s,by omega,by omega⟩)
theorem combine {j s n m} (l : Checks j s n) (r : Checks j (s+n) m) : Checks j s (n+m) := by
  intro y low hi
  by_cases k : y<s+n
  · exact l y low k
  · exact r y (by omega) (by omega)
theorem closed {j} (checks : Checks j 0 210) : case210 j=true :=
  of_stage _ _ _ (fun y h => checks y (Nat.zero_le _) h)
end FiniteModuli.Neighbors210
end

section
namespace FiniteModuli.Neighbors210
def tile (j : Fin 139) (s n : Nat)
    (h : sweep j s n=true := by set_option maxRecDepth 100000 in
                                  set_option maxHeartbeats 0 in decide +kernel) :
    PLift (Checks j s n) := ⟨by_sweep h⟩
def smallSeed (j : Fin 139)
    (h : case210 j=true := by set_option maxRecDepth 100000 in
                                set_option maxHeartbeats 0 in decide +kernel) :
    PLift (case210 j=true) := ⟨h⟩
end FiniteModuli.Neighbors210
end

section
namespace FiniteModuli.Neighbors210
private theorem impossible (seeds : SeedsCovered) (candidates : CandidatesCovered)
    (blockedAll : ∀ j : Fin 139, case210 j = true) (P : Ix → R) (law : Law P) : False := by
  obtain ⟨j,Q,zero,ha,hb,live,ord,good⟩ := normalized_of_cover seeds candidates P law
  have bad := blocked_sound _ _ _ good.2.1 good.2.2 (by rw [zero]; rfl) ha hb live ord
  exact Bool.noConfusion (bad.symm.trans (blockedAll j))

theorem complete_of_checks (seeds : SeedsCovered) (candidates : CandidatesCovered)
    (blockedAll : ∀ j : Fin 139, case210 j = true) : OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H3_R1.H3 :=
  TwinQuotient420.of_no_eight fun P inj cube non =>
    impossible seeds candidates blockedAll P ⟨inj,cube,non⟩
end FiniteModuli.Neighbors210
end

section
namespace FiniteModuli.Neighbors210

private def unitPage : Nat := 0xd1d18b9d298b1d8317291311711d0d0d25170b1f1313493d43711f25b50d953b13250b1d110b2b2fa91353a71749430d1143256d671f130b0bb57911b3950dbb1d132f47490b8b4317110ba3132b650d7fa92b112553291f971717594f430b3bc51135174f25356b01679d678313110d0d0b1f8f3d7925133bb31d7f2f0da7290d1d6d610b2f11c1bb494701438ba3790d17113d1f0b591d3b13176d6b6567110d7f8f89132b7f01292561c7c12901ad79973d011d176d61114f89bf010bc72fadc501016135bf012f4f0101013501010101
private def stabPage : Nat → Nat
  | 2 => 0x10101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101
  | 3 => 0x474701474701474701474701474701474701474701474701474701474701474701474701474701474701474701474701474701474701474701474701474701474701474701470101470101470101470101470101470101470101470101470101470101470101470101470101470101470101470101470101470101470101470101470101470101470101470101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101
  | 5 => 0xa9a97f2b01a9a97f2b01a9a97f2b01a9a97f2b01a9a97f2b01a9a97f2b01a9a97f2b01a9a97f2b01a9a92b7f017fa92b7f017fa92b7f017fa92b7f017fa92b7f017fa92b7f017fa92b7f017fa92b7f017fa92b7f012b2ba97f012b2ba97f012b2ba97f012b2ba97f012b2ba97f012b2ba97f012b2ba97f012b2ba97f012b7f01a9012b7f01a9012b7f01a9012b7f01a9012b7f01a9012b7f01a9012b7f01a9012b7f01a9012b7f01010101010101010101010101010101010101010101010101010101010101010101010101010101010101
  | 6 => 0x474701474701474701474701474701474701474701474701474701474701474701474701474701474701474701474701474701474701474701474701474701474701474701470101470101470101470101470101470101470101470101470101470101470101470101470101470101470101470101470101470101470101470101470101470101470101470101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101
  | 7 => 0xb5b53d97791f01b5b53d97791f01b5b53d97791f01b5b53d97791f01b5b5791f1f3d0197b5791f1f3d0197b5791f1f3d0197b5791f1f3d0197b5791f977901793db51f977901793db51f977901793db51f977901793db51f9779013d971fb53d79013d971fb53d79013d971fb53d79013d971fb53d79013d1f9779b597013d1f9779b597013d1f9779b597013d1f9779b597013d1f973d01b5011f79973d01b5011f79973d01b5011f79973d01b5011f79973d01010101010101010101010101010101010101010101010101010101010101
  | 10 => 0xa9a97f2b01a9a97f2b01a9a97f2b01a9a97f2b01a9a97f2b01a9a97f2b01a9a97f2b01a9a97f2b01a9a92b7f017fa92b7f017fa92b7f017fa92b7f017fa92b7f017fa92b7f017fa92b7f017fa92b7f017fa92b7f012b2ba97f012b2ba97f012b2ba97f012b2ba97f012b2ba97f012b2ba97f012b2ba97f012b2ba97f012b7f01a9012b7f01a9012b7f01a9012b7f01a9012b7f01a9012b7f01a9012b7f01a9012b7f01a9012b7f01010101010101010101010101010101010101010101010101010101010101010101010101010101010101
  | 14 => 0xb5b53d97791f01b5b53d97791f01b5b53d97791f01b5b53d97791f01b5b5791f1f3d0197b5791f1f3d0197b5791f1f3d0197b5791f1f3d0197b5791f977901793db51f977901793db51f977901793db51f977901793db51f9779013d971fb53d79013d971fb53d79013d971fb53d79013d971fb53d79013d1f9779b597013d1f9779b597013d1f9779b597013d1f9779b597013d1f973d01b5011f79973d01b5011f79973d01b5011f79973d01b5011f79973d01010101010101010101010101010101010101010101010101010101010101
  | 15 => 0xc5c57f2b1d1d1d7f2b1d711d711d01a9c57f2b1d1d717f2b1d711d7f2b01a9477f2b1d1d717f2b1da91d1d47017f472bc51d7f71477f1d471d2b47017f472b1d1d7fa9477f1d7f1d2b71017fa92b1d017fa92b7f1d1d2ba97101712b1d1d012bc5c57f1d1d2ba97101472b1d7f012b2ba97f1dc52ba97f01472b1d7f012b47711d1dc57f47a901471d0147012b7f711d01c57fc5a9012b1d01a9012b7f1d1d012b7fc5a9012b7f01710101011d01010101c5c5011d7101010101011d0101010101c501010101010101010101010101010101
  | 21 => 0xbf653d65291f0b83292997791f0b29833d0b0b1f01b5bf3d97791f0bb52965831fbf0b0b0b0b1f833d0197b579291f3d0b972979471f3d0b0bb5791f294701834729bf47790b793db51f0b0b017965b51f976501793d291f97790b290b0b0b3d29013dbf1f293d790165971f833d790b0b0b1fb53d79013d47bf7947830147290b47b50b0b3d1f47792947013d1f2979b597013d1f0b0b0b2901bf7983650165011f79973dbfb50129790b3d8329011f79973d0183010129650165bf010b0101010101010101bf0101010101010101010101
  | 30 => 0xc5c57f2b1d1d1d7f2b1d711d711d01a9c57f2b1d1d717f2b1d711d7f2b01a9477f2b1d1d717f2b1da91d1d47017f472bc51d7f71477f1d471d2b47017f472b1d1d7fa9477f1d7f1d2b71017fa92b1d017fa92b7f1d1d2ba97101712b1d1d012bc5c57f1d1d2ba97101472b1d7f012b2ba97f1dc52ba97f01472b1d7f012b47711d1dc57f47a901471d0147012b7f711d01c57fc5a9012b1d01a9012b7f1d1d012b7fc5a9012b7f01710101011d01010101c5c5011d7101010101011d0101010101c501010101010101010101010101010101
  | 35 => 0xc7678b9d258b139da313139dc10d0d0d25a3791f1313493d43791f25b50da90d132501a9bb7f2b1fa91349132549430d2543256d671f132597b5791f4fc10dbb1313612549018b432b8b43a3132b3d0d7fa92b25253db51f97250d494f430dc74313c1434f25a36d01679d67b5139d0d0d971fb53d792513132ba97f430d9dbb0d256d6101c71fc1bb499701438ba3790d97253d1f438ba3c7131f6d7f61670d0d7f67a9132b7f011f2561c7c1b5011f79973d016d016d61014f25430101c7bb0d4f010161c10101bb4f0101010101010101
  | 42 => 0xbf653d65291f0b83292997791f0b29833d0b0b1f01b5bf3d97791f0bb52965831fbf0b0b0b0b1f833d0197b579291f3d0b972979471f3d0b0bb5791f294701834729bf47790b793db51f0b0b017965b51f976501793d291f97790b290b0b0b3d29013dbf1f293d790165971f833d790b0b0b1fb53d79013d47bf7947830147290b47b50b0b3d1f47792947013d1f2979b597013d1f0b0b0b2901bf7983650165011f79973dbfb50129790b3d8329011f79973d0183010129650165bf010b0101010101010101bf0101010101010101010101
  | 70 => 0xc7678b9d258b139da313139dc10d0d0d25a3791f1313493d43791f25b50da90d132501a9bb7f2b1fa91349132549430d2543256d671f132597b5791f4fc10dbb1313612549018b432b8b43a3132b3d0d7fa92b25253db51f97250d494f430dc74313c1434f25a36d01679d67b5139d0d0d971fb53d792513132ba97f430d9dbb0d256d6101c71fc1bb499701438ba3790d97253d1f438ba3c7131f6d7f61670d0d7f67a9132b7f011f2561c7c1b5011f79973d016d016d61014f25430101c7bb0d4f010161c10101bb4f0101010101010101
  | 105 => 0xd1d18b9d298b1d8317291311711d0d0d25170b1f1313493d43711f25b50d953b13250b1d110b2b2fa91353a71749430d1143256d671f130b0bb57911b3950dbb1d132f47490b8b4317110ba3132b650d7fa92b112553291f971717594f430b3bc51135174f25356b01679d678313110d0d0b1f8f3d7925133bb31d7f2f0da7290d1d6d610b2f11c1bb494701438ba3790d17113d1f0b591d3b13176d6b6567110d7f8f89132b7f01292561c7c12901ad79973d011d176d61114f89bf010bc72fadc501016135bf012f4f0101013501010101
  | _ => 0
private def indexPage : Nat → Nat
  | 2 => 0x2d002c002b00002a00290000000000280000270026002500242300000000220021002000001f00001e001d001c1b1a000000001918001700160015001400000000001312110010000f00000e00000d000c000b000a000900080007000605040302010000000000
  | 3 => 0x4700000000000000000000000000004600004500000000000000004400004300000000000000004200004100000000000000004000003f00003e00003d00003c00003b00003a00003900003800373600003500003400003300003200003100302f00002e000000000000
  | 5 => 0x58000000000000000000000000000000000000000000000000570000000056000000005500000000540000000053000000005200000000510000000050000000004f000000004e000000004d000000004c000000004b000000004a000049004800000000000000000000
  | 6 => 0x6300000000000000000000000000000000000000000000006200000000000000000000000000000000006100000000006000000000005f00000000005e00000000005d00005c5b005a000000000059000000000000000000000000
  | 7 => 0x6f00000000000000000000000000000000000000006e0000000000006d0000000000006c0000000000006b0000000000006a0000000000006900000000000068000000000000670000000000006600000000000065000000000000640000000000000000000000000000
  | 10 => 0x77000000000000000000760000000000000000007500000000000000000000000000000000000000740000000073000000007200000000000000000071000000000000000000700000000000000000000000000000000000000000
  | 14 => 0x7d000000000000000000000000007c000000000000000000000000007b000000000000000000000000007a000000000000790000000000007800000000000000000000000000000000000000000000000000000000
  | 15 => 0x8100000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000007f00000000000000000000000000007e000000000000000000000000000000000000000000000000000000000000
  | 21 => 0x84000000000000000000000000000000000000000000000000000000000000000000000000000000000083000000000000000000000000000000000000000082000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 30 => 0x86000000000000000000000000000000000000000000000000000000000085000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 35 => 0x88000000000000000000000000000000000000000000000000000000000000000000008700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 42 => 0x89000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 70 => 0x8a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0

private def pickUnit (x y z : Nat) : Nat :=
  let d := (y+210-x)%210
  let g := d.gcd 210
  let u := (unitPage >>> (8*d)) % 256
  let v := (stabPage g >>> (8*((u*(z+210-x))%210))) % 256
  u*v

private def testTriple (a b x y z : Nat) : Bool :=
  let u := pickUnit x y z
  decide (x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ u.Coprime 210 ∧
    ((u*(y+210-x))%210)*210 + (u*(z+210-x))%210 < a*210+b)

private def hasEarlier (a b : Nat) (xs : List Nat) : Bool :=
  xs.any (fun x => xs.any (fun y => xs.any (fun z => testTriple a b x y z)))

private theorem no_earlier {a b xs} (h : MinOn a b xs) : hasEarlier a b xs = false := by
  apply Bool.eq_false_iff.mpr
  intro hw
  obtain ⟨x,hx,hxs⟩ := List.any_eq_true.mp hw
  obtain ⟨y,hy,hys⟩ := List.any_eq_true.mp hxs
  obtain ⟨z,hz,hxyz⟩ := List.any_eq_true.mp hys
  obtain ⟨hxy,hxz,hyz,hu,hh⟩ := of_decide_eq_true hxyz
  exact (Nat.not_lt_of_ge (h x hx y hy z hz hxy hxz hyz _ hu)) hh

def lookupSeed (a b : Nat) : Fin 139 :=
  ⟨((indexPage a >>> (8*b)) % 256) % 139, Nat.mod_lt _ (by decide)⟩

def seedRow (a : Nat) (b : Nat) : Bool :=
  let j := lookupSeed a b
  !(decide (a<b ∧ 1<Nat.gcd b 210 ∧ 1<Nat.gcd (b-a) 210)) ||
    ((seedA j == a) && (seedB j == b)) || hasEarlier a b [0,a,b]

def candRow (j : Fin 139) (z : Nat) : Bool :=
  let a := seedA j
  let b := seedB j
  (cands j).testBit z || !(decide (0<z ∧ z ≠ a ∧ z ≠ b ∧ 1<Nat.gcd z 210 ∧
    1<Nat.gcd (Nat.dist a z) 210 ∧ 1<Nat.gcd (Nat.dist b z) 210)) ||
    hasEarlier a b [0,a,b,z]

def all210 (f : Nat → Bool) : Bool := (List.range 210).all f

theorem all210_get {f n} (h : all210 f=true) (hn : n<210) : f n=true :=
  List.all_eq_true.mp h n (List.mem_range.mpr hn)

theorem seedRow_sound {a b} (hab : a<b) (hb : 1<Nat.gcd b 210) (hd : 1<Nat.gcd (b-a) 210)
    (hm : MinOn a b [0,a,b]) (h : seedRow a b = true) :
    ∃ j : Fin 139, seedA j = a ∧ seedB j = b := by
  simp [seedRow, hab,hb,hd,no_earlier hm] at h
  exact ⟨_,h⟩

theorem candRow_sound {j z} (hz : 0<z) (hza : z≠seedA j) (hzb : z≠seedB j)
    (h0 : 1<Nat.gcd z 210) (ha : 1<Nat.gcd (Nat.dist (seedA j) z) 210)
    (hb : 1<Nat.gcd (Nat.dist (seedB j) z) 210)
    (hm : MinOn (seedA j) (seedB j) [0,seedA j,seedB j,z]) (h : candRow j z=true) :
    (cands j).testBit z = true := by
  simpa [candRow,hz,hza,hzb,h0,ha,hb,no_earlier hm] using h

end FiniteModuli.Neighbors210
end

section
namespace FiniteModuli.Neighbors210


set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private def eligible210 (a : Nat) : Bool := decide (0<a ∧ a∣210 ∧ 1<a.gcd 210)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private def all_seeds : PLift (all210 (fun a => !eligible210 a || all210 (seedRow a)) = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem seed_complete (a b : Nat) (ha : 0<a) (hab : a<b) (hb : b<210) (hd : a∣210)
    (hga : 1<a.gcd 210) (hgb : 1<b.gcd 210) (hgd : 1<(b-a).gcd 210) (hm : MinOn a b [0,a,b]) :
    ∃ j : Fin 139,seedA j=a ∧ seedB j=b := by
  have hv := all210_get all_seeds.down (Nat.lt_trans hab hb)
  have hs : all210 (seedRow a) = true := by simpa [eligible210,ha,hd,hga] using hv
  exact seedRow_sound hab hgb hgd hm (all210_get hs hb)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private def candAt (n : Nat) : Bool := all210 (candRow ⟨n%139,Nat.mod_lt _ (by decide)⟩)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private def candBlock (d : Nat) : Bool := (List.range 10).all (fun i => candAt (d*10+i))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private def candBlock0 : PLift (candBlock 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private def candBlock1 : PLift (candBlock 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private def candBlock2 : PLift (candBlock 2 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private def candBlock3 : PLift (candBlock 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private def candBlock4 : PLift (candBlock 4 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private def candBlock5 : PLift (candBlock 5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private def candBlock6 : PLift (candBlock 6 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private def candBlock7 : PLift (candBlock 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private def candBlock8 : PLift (candBlock 8 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private def candBlock9 : PLift (candBlock 9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private def candBlock10 : PLift (candBlock 10 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private def candBlock11 : PLift (candBlock 11 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private def candBlock12 : PLift (candBlock 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private def candBlock13 : PLift (candBlock 13 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem block_good (d : Nat) (hd : d<14) : candBlock d = true :=
  match d with
  | 0 => candBlock0.down
  | 1 => candBlock1.down
  | 2 => candBlock2.down
  | 3 => candBlock3.down
  | 4 => candBlock4.down
  | 5 => candBlock5.down
  | 6 => candBlock6.down
  | 7 => candBlock7.down
  | 8 => candBlock8.down
  | 9 => candBlock9.down
  | 10 => candBlock10.down
  | 11 => candBlock11.down
  | 12 => candBlock12.down
  | 13 => candBlock13.down
  | n+14 => by omega

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem candidate_complete (j : Fin 139) (z : Nat) (hz : 0<z) (hlt : z<210) (hza : z≠seedA j)
    (hzb : z≠seedB j) (h0 : 1<z.gcd 210) (ha : 1<(Nat.dist (seedA j) z).gcd 210)
    (hb : 1<(Nat.dist (seedB j) z).gcd 210)
    (hm : MinOn (seedA j) (seedB j) [0,seedA j,seedB j,z]) : (cands j).testBit z=true := by
  have hj := j.isLt
  have hrow := List.all_eq_true.mp (block_good (j.val/10) (by omega)) (j.val%10)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have he : (j.val/10)*10+j.val%10 = j.val := by omega
  change candAt ((j.val/10)*10+j.val%10) = true at hrow
  rw [he] at hrow
  have ht : all210 (candRow j) = true := by simpa [candAt,Nat.mod_eq_of_lt hj] using hrow
  exact candRow_sound hz hza hzb h0 ha hb hm (all210_get ht hlt)

end FiniteModuli.Neighbors210
end

section
namespace FiniteModuli.Neighbors210
private def n2x0 := tile 2 0 4
private def n2x4 := tile 2 4 4
private def n2x8 := tile 2 8 4
private def n2x12 := tile 2 12 4
private def n2x16 := tile 2 16 4
private def n2x20 := tile 2 20 4
theorem part2x0 : Checks 2 0 24 := (combine (combine n2x0.down (combine n2x4.down n2x8.down)) (combine n2x12.down (combine n2x16.down n2x20.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n2x24 := tile 2 24 4
private def n2x28 := tile 2 28 4
private def n2x32 := tile 2 32 4
private def n2x36 := tile 2 36 4
private def n2x40 := tile 2 40 4
private def n2x44 := tile 2 44 4
theorem part2x6 : Checks 2 24 24 := (combine (combine n2x24.down (combine n2x28.down n2x32.down)) (combine n2x36.down (combine n2x40.down n2x44.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n2x48 := tile 2 48 4
private def n2x52 := tile 2 52 4
private def n2x56 := tile 2 56 4
private def n2x60 := tile 2 60 4
private def n2x64 := tile 2 64 4
private def n2x68 := tile 2 68 4
theorem part2x12 : Checks 2 48 24 := (combine (combine n2x48.down (combine n2x52.down n2x56.down)) (combine n2x60.down (combine n2x64.down n2x68.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n2x72 := tile 2 72 4
private def n2x76 := tile 2 76 4
private def n2x80 := tile 2 80 4
private def n2x84 := tile 2 84 4
private def n2x88 := tile 2 88 4
private def n2x92 := tile 2 92 4
theorem part2x18 : Checks 2 72 24 := (combine (combine n2x72.down (combine n2x76.down n2x80.down)) (combine n2x84.down (combine n2x88.down n2x92.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n2x96 := tile 2 96 4
private def n2x100 := tile 2 100 4
private def n2x104 := tile 2 104 4
private def n2x108 := tile 2 108 4
private def n2x112 := tile 2 112 4
private def n2x116 := tile 2 116 4
theorem part2x24 : Checks 2 96 24 := (combine (combine n2x96.down (combine n2x100.down n2x104.down)) (combine n2x108.down (combine n2x112.down n2x116.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n2x120 := tile 2 120 4
private def n2x124 := tile 2 124 4
private def n2x128 := tile 2 128 4
private def n2x132 := tile 2 132 4
private def n2x136 := tile 2 136 4
private def n2x140 := tile 2 140 4
theorem part2x30 : Checks 2 120 24 := (combine (combine n2x120.down (combine n2x124.down n2x128.down)) (combine n2x132.down (combine n2x136.down n2x140.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n2x144 := tile 2 144 4
private def n2x148 := tile 2 148 4
private def n2x152 := tile 2 152 4
private def n2x156 := tile 2 156 4
private def n2x160 := tile 2 160 4
private def n2x164 := tile 2 164 4
theorem part2x36 : Checks 2 144 24 := (combine (combine n2x144.down (combine n2x148.down n2x152.down)) (combine n2x156.down (combine n2x160.down n2x164.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n2x168 := tile 2 168 4
private def n2x172 := tile 2 172 4
private def n2x176 := tile 2 176 4
private def n2x180 := tile 2 180 4
private def n2x184 := tile 2 184 4
private def n2x188 := tile 2 188 4
theorem part2x42 : Checks 2 168 24 := (combine (combine n2x168.down (combine n2x172.down n2x176.down)) (combine n2x180.down (combine n2x184.down n2x188.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n2x192 := tile 2 192 4
private def n2x196 := tile 2 196 4
private def n2x200 := tile 2 200 4
private def n2x204 := tile 2 204 4
private def n2x208 := tile 2 208 2
theorem part2x48 : Checks 2 192 18 := (combine (combine n2x192.down n2x196.down) (combine n2x200.down (combine n2x204.down n2x208.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
theorem law2 : case210 2=true := closed (combine (combine (combine part2x0 part2x6) (combine part2x12 part2x18)) (combine (combine part2x24 part2x30) (combine part2x36 (combine part2x42 part2x48))))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n1x0 := tile 1 0 4
private def n1x4 := tile 1 4 4
private def n1x8 := tile 1 8 4
private def n1x12 := tile 1 12 4
private def n1x16 := tile 1 16 4
private def n1x20 := tile 1 20 4
theorem part1x0 : Checks 1 0 24 := (combine (combine n1x0.down (combine n1x4.down n1x8.down)) (combine n1x12.down (combine n1x16.down n1x20.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n1x24 := tile 1 24 4
private def n1x28 := tile 1 28 4
private def n1x32 := tile 1 32 4
private def n1x36 := tile 1 36 4
private def n1x40 := tile 1 40 4
private def n1x44 := tile 1 44 4
theorem part1x6 : Checks 1 24 24 := (combine (combine n1x24.down (combine n1x28.down n1x32.down)) (combine n1x36.down (combine n1x40.down n1x44.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n1x48 := tile 1 48 4
private def n1x52 := tile 1 52 4
private def n1x56 := tile 1 56 4
private def n1x60 := tile 1 60 4
private def n1x64 := tile 1 64 4
private def n1x68 := tile 1 68 4
theorem part1x12 : Checks 1 48 24 := (combine (combine n1x48.down (combine n1x52.down n1x56.down)) (combine n1x60.down (combine n1x64.down n1x68.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n1x72 := tile 1 72 4
private def n1x76 := tile 1 76 4
private def n1x80 := tile 1 80 4
private def n1x84 := tile 1 84 4
private def n1x88 := tile 1 88 4
private def n1x92 := tile 1 92 4
theorem part1x18 : Checks 1 72 24 := (combine (combine n1x72.down (combine n1x76.down n1x80.down)) (combine n1x84.down (combine n1x88.down n1x92.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n1x96 := tile 1 96 4
private def n1x100 := tile 1 100 4
private def n1x104 := tile 1 104 4
private def n1x108 := tile 1 108 4
private def n1x112 := tile 1 112 4
private def n1x116 := tile 1 116 4
theorem part1x24 : Checks 1 96 24 := (combine (combine n1x96.down (combine n1x100.down n1x104.down)) (combine n1x108.down (combine n1x112.down n1x116.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n1x120 := tile 1 120 4
private def n1x124 := tile 1 124 4
private def n1x128 := tile 1 128 4
private def n1x132 := tile 1 132 4
private def n1x136 := tile 1 136 4
private def n1x140 := tile 1 140 4
theorem part1x30 : Checks 1 120 24 := (combine (combine n1x120.down (combine n1x124.down n1x128.down)) (combine n1x132.down (combine n1x136.down n1x140.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n1x144 := tile 1 144 4
private def n1x148 := tile 1 148 4
private def n1x152 := tile 1 152 4
private def n1x156 := tile 1 156 4
private def n1x160 := tile 1 160 4
private def n1x164 := tile 1 164 4
theorem part1x36 : Checks 1 144 24 := (combine (combine n1x144.down (combine n1x148.down n1x152.down)) (combine n1x156.down (combine n1x160.down n1x164.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n1x168 := tile 1 168 4
private def n1x172 := tile 1 172 4
private def n1x176 := tile 1 176 4
private def n1x180 := tile 1 180 4
private def n1x184 := tile 1 184 4
private def n1x188 := tile 1 188 4
theorem part1x42 : Checks 1 168 24 := (combine (combine n1x168.down (combine n1x172.down n1x176.down)) (combine n1x180.down (combine n1x184.down n1x188.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n1x192 := tile 1 192 4
private def n1x196 := tile 1 196 4
private def n1x200 := tile 1 200 4
private def n1x204 := tile 1 204 4
private def n1x208 := tile 1 208 2
theorem part1x48 : Checks 1 192 18 := (combine (combine n1x192.down n1x196.down) (combine n1x200.down (combine n1x204.down n1x208.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
theorem law1 : case210 1=true := closed (combine (combine (combine part1x0 part1x6) (combine part1x12 part1x18)) (combine (combine part1x24 part1x30) (combine part1x36 (combine part1x42 part1x48))))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n4x0 := tile 4 0 4
private def n4x4 := tile 4 4 4
private def n4x8 := tile 4 8 4
private def n4x12 := tile 4 12 4
private def n4x16 := tile 4 16 4
private def n4x20 := tile 4 20 4
theorem part4x0 : Checks 4 0 24 := (combine (combine n4x0.down (combine n4x4.down n4x8.down)) (combine n4x12.down (combine n4x16.down n4x20.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n4x24 := tile 4 24 4
private def n4x28 := tile 4 28 4
private def n4x32 := tile 4 32 4
private def n4x36 := tile 4 36 4
private def n4x40 := tile 4 40 4
private def n4x44 := tile 4 44 4
theorem part4x6 : Checks 4 24 24 := (combine (combine n4x24.down (combine n4x28.down n4x32.down)) (combine n4x36.down (combine n4x40.down n4x44.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n4x48 := tile 4 48 4
private def n4x52 := tile 4 52 4
private def n4x56 := tile 4 56 4
private def n4x60 := tile 4 60 4
private def n4x64 := tile 4 64 4
private def n4x68 := tile 4 68 4
theorem part4x12 : Checks 4 48 24 := (combine (combine n4x48.down (combine n4x52.down n4x56.down)) (combine n4x60.down (combine n4x64.down n4x68.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n4x72 := tile 4 72 4
private def n4x76 := tile 4 76 4
private def n4x80 := tile 4 80 4
private def n4x84 := tile 4 84 4
private def n4x88 := tile 4 88 4
private def n4x92 := tile 4 92 4
theorem part4x18 : Checks 4 72 24 := (combine (combine n4x72.down (combine n4x76.down n4x80.down)) (combine n4x84.down (combine n4x88.down n4x92.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n4x96 := tile 4 96 4
private def n4x100 := tile 4 100 4
private def n4x104 := tile 4 104 4
private def n4x108 := tile 4 108 4
private def n4x112 := tile 4 112 4
private def n4x116 := tile 4 116 4
theorem part4x24 : Checks 4 96 24 := (combine (combine n4x96.down (combine n4x100.down n4x104.down)) (combine n4x108.down (combine n4x112.down n4x116.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n4x120 := tile 4 120 4
private def n4x124 := tile 4 124 4
private def n4x128 := tile 4 128 4
private def n4x132 := tile 4 132 4
private def n4x136 := tile 4 136 4
private def n4x140 := tile 4 140 4
theorem part4x30 : Checks 4 120 24 := (combine (combine n4x120.down (combine n4x124.down n4x128.down)) (combine n4x132.down (combine n4x136.down n4x140.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n4x144 := tile 4 144 4
private def n4x148 := tile 4 148 4
private def n4x152 := tile 4 152 4
private def n4x156 := tile 4 156 4
private def n4x160 := tile 4 160 4
private def n4x164 := tile 4 164 4
theorem part4x36 : Checks 4 144 24 := (combine (combine n4x144.down (combine n4x148.down n4x152.down)) (combine n4x156.down (combine n4x160.down n4x164.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n4x168 := tile 4 168 4
private def n4x172 := tile 4 172 4
private def n4x176 := tile 4 176 4
private def n4x180 := tile 4 180 4
private def n4x184 := tile 4 184 4
private def n4x188 := tile 4 188 4
theorem part4x42 : Checks 4 168 24 := (combine (combine n4x168.down (combine n4x172.down n4x176.down)) (combine n4x180.down (combine n4x184.down n4x188.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n4x192 := tile 4 192 4
private def n4x196 := tile 4 196 4
private def n4x200 := tile 4 200 4
private def n4x204 := tile 4 204 4
private def n4x208 := tile 4 208 2
theorem part4x48 : Checks 4 192 18 := (combine (combine n4x192.down n4x196.down) (combine n4x200.down (combine n4x204.down n4x208.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
theorem law4 : case210 4=true := closed (combine (combine (combine part4x0 part4x6) (combine part4x12 part4x18)) (combine (combine part4x24 part4x30) (combine part4x36 (combine part4x42 part4x48))))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n8x0 := tile 8 0 4
private def n8x4 := tile 8 4 4
private def n8x8 := tile 8 8 4
private def n8x12 := tile 8 12 4
private def n8x16 := tile 8 16 4
private def n8x20 := tile 8 20 4
theorem part8x0 : Checks 8 0 24 := (combine (combine n8x0.down (combine n8x4.down n8x8.down)) (combine n8x12.down (combine n8x16.down n8x20.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n8x24 := tile 8 24 4
private def n8x28 := tile 8 28 4
private def n8x32 := tile 8 32 4
private def n8x36 := tile 8 36 4
private def n8x40 := tile 8 40 4
private def n8x44 := tile 8 44 4
theorem part8x6 : Checks 8 24 24 := (combine (combine n8x24.down (combine n8x28.down n8x32.down)) (combine n8x36.down (combine n8x40.down n8x44.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n8x48 := tile 8 48 4
private def n8x52 := tile 8 52 4
private def n8x56 := tile 8 56 4
private def n8x60 := tile 8 60 4
private def n8x64 := tile 8 64 4
private def n8x68 := tile 8 68 4
theorem part8x12 : Checks 8 48 24 := (combine (combine n8x48.down (combine n8x52.down n8x56.down)) (combine n8x60.down (combine n8x64.down n8x68.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n8x72 := tile 8 72 4
private def n8x76 := tile 8 76 4
private def n8x80 := tile 8 80 4
private def n8x84 := tile 8 84 4
private def n8x88 := tile 8 88 4
private def n8x92 := tile 8 92 4
theorem part8x18 : Checks 8 72 24 := (combine (combine n8x72.down (combine n8x76.down n8x80.down)) (combine n8x84.down (combine n8x88.down n8x92.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n8x96 := tile 8 96 4
private def n8x100 := tile 8 100 4
private def n8x104 := tile 8 104 4
private def n8x108 := tile 8 108 4
private def n8x112 := tile 8 112 4
private def n8x116 := tile 8 116 4
theorem part8x24 : Checks 8 96 24 := (combine (combine n8x96.down (combine n8x100.down n8x104.down)) (combine n8x108.down (combine n8x112.down n8x116.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n8x120 := tile 8 120 4
private def n8x124 := tile 8 124 4
private def n8x128 := tile 8 128 4
private def n8x132 := tile 8 132 4
private def n8x136 := tile 8 136 4
private def n8x140 := tile 8 140 4
theorem part8x30 : Checks 8 120 24 := (combine (combine n8x120.down (combine n8x124.down n8x128.down)) (combine n8x132.down (combine n8x136.down n8x140.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n8x144 := tile 8 144 4
private def n8x148 := tile 8 148 4
private def n8x152 := tile 8 152 4
private def n8x156 := tile 8 156 4
private def n8x160 := tile 8 160 4
private def n8x164 := tile 8 164 4
theorem part8x36 : Checks 8 144 24 := (combine (combine n8x144.down (combine n8x148.down n8x152.down)) (combine n8x156.down (combine n8x160.down n8x164.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n8x168 := tile 8 168 4
private def n8x172 := tile 8 172 4
private def n8x176 := tile 8 176 4
private def n8x180 := tile 8 180 4
private def n8x184 := tile 8 184 4
private def n8x188 := tile 8 188 4
theorem part8x42 : Checks 8 168 24 := (combine (combine n8x168.down (combine n8x172.down n8x176.down)) (combine n8x180.down (combine n8x184.down n8x188.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n8x192 := tile 8 192 4
private def n8x196 := tile 8 196 4
private def n8x200 := tile 8 200 4
private def n8x204 := tile 8 204 4
private def n8x208 := tile 8 208 2
theorem part8x48 : Checks 8 192 18 := (combine (combine n8x192.down n8x196.down) (combine n8x200.down (combine n8x204.down n8x208.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
theorem law8 : case210 8=true := closed (combine (combine (combine part8x0 part8x6) (combine part8x12 part8x18)) (combine (combine part8x24 part8x30) (combine part8x36 (combine part8x42 part8x48))))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n7x0 := tile 7 0 4
private def n7x4 := tile 7 4 4
private def n7x8 := tile 7 8 4
private def n7x12 := tile 7 12 4
private def n7x16 := tile 7 16 4
private def n7x20 := tile 7 20 4
theorem part7x0 : Checks 7 0 24 := (combine (combine n7x0.down (combine n7x4.down n7x8.down)) (combine n7x12.down (combine n7x16.down n7x20.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n7x24 := tile 7 24 4
private def n7x28 := tile 7 28 4
private def n7x32 := tile 7 32 4
private def n7x36 := tile 7 36 4
private def n7x40 := tile 7 40 4
private def n7x44 := tile 7 44 4
theorem part7x6 : Checks 7 24 24 := (combine (combine n7x24.down (combine n7x28.down n7x32.down)) (combine n7x36.down (combine n7x40.down n7x44.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n7x48 := tile 7 48 4
private def n7x52 := tile 7 52 4
private def n7x56 := tile 7 56 4
private def n7x60 := tile 7 60 4
private def n7x64 := tile 7 64 4
private def n7x68 := tile 7 68 4
theorem part7x12 : Checks 7 48 24 := (combine (combine n7x48.down (combine n7x52.down n7x56.down)) (combine n7x60.down (combine n7x64.down n7x68.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n7x72 := tile 7 72 4
private def n7x76 := tile 7 76 4
private def n7x80 := tile 7 80 4
private def n7x84 := tile 7 84 4
private def n7x88 := tile 7 88 4
private def n7x92 := tile 7 92 4
theorem part7x18 : Checks 7 72 24 := (combine (combine n7x72.down (combine n7x76.down n7x80.down)) (combine n7x84.down (combine n7x88.down n7x92.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n7x96 := tile 7 96 4
private def n7x100 := tile 7 100 4
private def n7x104 := tile 7 104 4
private def n7x108 := tile 7 108 4
private def n7x112 := tile 7 112 4
private def n7x116 := tile 7 116 4
theorem part7x24 : Checks 7 96 24 := (combine (combine n7x96.down (combine n7x100.down n7x104.down)) (combine n7x108.down (combine n7x112.down n7x116.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n7x120 := tile 7 120 4
private def n7x124 := tile 7 124 4
private def n7x128 := tile 7 128 4
private def n7x132 := tile 7 132 4
private def n7x136 := tile 7 136 4
private def n7x140 := tile 7 140 4
theorem part7x30 : Checks 7 120 24 := (combine (combine n7x120.down (combine n7x124.down n7x128.down)) (combine n7x132.down (combine n7x136.down n7x140.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n7x144 := tile 7 144 4
private def n7x148 := tile 7 148 4
private def n7x152 := tile 7 152 4
private def n7x156 := tile 7 156 4
private def n7x160 := tile 7 160 4
private def n7x164 := tile 7 164 4
theorem part7x36 : Checks 7 144 24 := (combine (combine n7x144.down (combine n7x148.down n7x152.down)) (combine n7x156.down (combine n7x160.down n7x164.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n7x168 := tile 7 168 4
private def n7x172 := tile 7 172 4
private def n7x176 := tile 7 176 4
private def n7x180 := tile 7 180 4
private def n7x184 := tile 7 184 4
private def n7x188 := tile 7 188 4
theorem part7x42 : Checks 7 168 24 := (combine (combine n7x168.down (combine n7x172.down n7x176.down)) (combine n7x180.down (combine n7x184.down n7x188.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n7x192 := tile 7 192 4
private def n7x196 := tile 7 196 4
private def n7x200 := tile 7 200 4
private def n7x204 := tile 7 204 4
private def n7x208 := tile 7 208 2
theorem part7x48 : Checks 7 192 18 := (combine (combine n7x192.down n7x196.down) (combine n7x200.down (combine n7x204.down n7x208.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
theorem law7 : case210 7=true := closed (combine (combine (combine part7x0 part7x6) (combine part7x12 part7x18)) (combine (combine part7x24 part7x30) (combine part7x36 (combine part7x42 part7x48))))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n3x0 := tile 3 0 4
private def n3x4 := tile 3 4 4
private def n3x8 := tile 3 8 4
private def n3x12 := tile 3 12 4
private def n3x16 := tile 3 16 4
private def n3x20 := tile 3 20 4
theorem part3x0 : Checks 3 0 24 := (combine (combine n3x0.down (combine n3x4.down n3x8.down)) (combine n3x12.down (combine n3x16.down n3x20.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n3x24 := tile 3 24 4
private def n3x28 := tile 3 28 4
private def n3x32 := tile 3 32 4
private def n3x36 := tile 3 36 4
private def n3x40 := tile 3 40 4
private def n3x44 := tile 3 44 4
theorem part3x6 : Checks 3 24 24 := (combine (combine n3x24.down (combine n3x28.down n3x32.down)) (combine n3x36.down (combine n3x40.down n3x44.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n3x48 := tile 3 48 4
private def n3x52 := tile 3 52 4
private def n3x56 := tile 3 56 4
private def n3x60 := tile 3 60 4
private def n3x64 := tile 3 64 4
private def n3x68 := tile 3 68 4
theorem part3x12 : Checks 3 48 24 := (combine (combine n3x48.down (combine n3x52.down n3x56.down)) (combine n3x60.down (combine n3x64.down n3x68.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n3x72 := tile 3 72 4
private def n3x76 := tile 3 76 4
private def n3x80 := tile 3 80 4
private def n3x84 := tile 3 84 4
private def n3x88 := tile 3 88 4
private def n3x92 := tile 3 92 4
theorem part3x18 : Checks 3 72 24 := (combine (combine n3x72.down (combine n3x76.down n3x80.down)) (combine n3x84.down (combine n3x88.down n3x92.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n3x96 := tile 3 96 4
private def n3x100 := tile 3 100 4
private def n3x104 := tile 3 104 4
private def n3x108 := tile 3 108 4
private def n3x112 := tile 3 112 4
private def n3x116 := tile 3 116 4
theorem part3x24 : Checks 3 96 24 := (combine (combine n3x96.down (combine n3x100.down n3x104.down)) (combine n3x108.down (combine n3x112.down n3x116.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n3x120 := tile 3 120 4
private def n3x124 := tile 3 124 4
private def n3x128 := tile 3 128 4
private def n3x132 := tile 3 132 4
private def n3x136 := tile 3 136 4
private def n3x140 := tile 3 140 4
theorem part3x30 : Checks 3 120 24 := (combine (combine n3x120.down (combine n3x124.down n3x128.down)) (combine n3x132.down (combine n3x136.down n3x140.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n3x144 := tile 3 144 4
private def n3x148 := tile 3 148 4
private def n3x152 := tile 3 152 4
private def n3x156 := tile 3 156 4
private def n3x160 := tile 3 160 4
private def n3x164 := tile 3 164 4
theorem part3x36 : Checks 3 144 24 := (combine (combine n3x144.down (combine n3x148.down n3x152.down)) (combine n3x156.down (combine n3x160.down n3x164.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n3x168 := tile 3 168 4
private def n3x172 := tile 3 172 4
private def n3x176 := tile 3 176 4
private def n3x180 := tile 3 180 4
private def n3x184 := tile 3 184 4
private def n3x188 := tile 3 188 4
theorem part3x42 : Checks 3 168 24 := (combine (combine n3x168.down (combine n3x172.down n3x176.down)) (combine n3x180.down (combine n3x184.down n3x188.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n3x192 := tile 3 192 4
private def n3x196 := tile 3 196 4
private def n3x200 := tile 3 200 4
private def n3x204 := tile 3 204 4
private def n3x208 := tile 3 208 2
theorem part3x48 : Checks 3 192 18 := (combine (combine n3x192.down n3x196.down) (combine n3x200.down (combine n3x204.down n3x208.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
theorem law3 : case210 3=true := closed (combine (combine (combine part3x0 part3x6) (combine part3x12 part3x18)) (combine (combine part3x24 part3x30) (combine part3x36 (combine part3x42 part3x48))))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n5x0 := tile 5 0 4
private def n5x4 := tile 5 4 4
private def n5x8 := tile 5 8 4
private def n5x12 := tile 5 12 4
private def n5x16 := tile 5 16 4
private def n5x20 := tile 5 20 4
theorem part5x0 : Checks 5 0 24 := (combine (combine n5x0.down (combine n5x4.down n5x8.down)) (combine n5x12.down (combine n5x16.down n5x20.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n5x24 := tile 5 24 4
private def n5x28 := tile 5 28 4
private def n5x32 := tile 5 32 4
private def n5x36 := tile 5 36 4
private def n5x40 := tile 5 40 4
private def n5x44 := tile 5 44 4
theorem part5x6 : Checks 5 24 24 := (combine (combine n5x24.down (combine n5x28.down n5x32.down)) (combine n5x36.down (combine n5x40.down n5x44.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n5x48 := tile 5 48 4
private def n5x52 := tile 5 52 4
private def n5x56 := tile 5 56 4
private def n5x60 := tile 5 60 4
private def n5x64 := tile 5 64 4
private def n5x68 := tile 5 68 4
theorem part5x12 : Checks 5 48 24 := (combine (combine n5x48.down (combine n5x52.down n5x56.down)) (combine n5x60.down (combine n5x64.down n5x68.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n5x72 := tile 5 72 4
private def n5x76 := tile 5 76 4
private def n5x80 := tile 5 80 4
private def n5x84 := tile 5 84 4
private def n5x88 := tile 5 88 4
private def n5x92 := tile 5 92 4
theorem part5x18 : Checks 5 72 24 := (combine (combine n5x72.down (combine n5x76.down n5x80.down)) (combine n5x84.down (combine n5x88.down n5x92.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n5x96 := tile 5 96 4
private def n5x100 := tile 5 100 4
private def n5x104 := tile 5 104 4
private def n5x108 := tile 5 108 4
private def n5x112 := tile 5 112 4
private def n5x116 := tile 5 116 4
theorem part5x24 : Checks 5 96 24 := (combine (combine n5x96.down (combine n5x100.down n5x104.down)) (combine n5x108.down (combine n5x112.down n5x116.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n5x120 := tile 5 120 4
private def n5x124 := tile 5 124 4
private def n5x128 := tile 5 128 4
private def n5x132 := tile 5 132 4
private def n5x136 := tile 5 136 4
private def n5x140 := tile 5 140 4
theorem part5x30 : Checks 5 120 24 := (combine (combine n5x120.down (combine n5x124.down n5x128.down)) (combine n5x132.down (combine n5x136.down n5x140.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n5x144 := tile 5 144 4
private def n5x148 := tile 5 148 4
private def n5x152 := tile 5 152 4
private def n5x156 := tile 5 156 4
private def n5x160 := tile 5 160 4
private def n5x164 := tile 5 164 4
theorem part5x36 : Checks 5 144 24 := (combine (combine n5x144.down (combine n5x148.down n5x152.down)) (combine n5x156.down (combine n5x160.down n5x164.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n5x168 := tile 5 168 4
private def n5x172 := tile 5 172 4
private def n5x176 := tile 5 176 4
private def n5x180 := tile 5 180 4
private def n5x184 := tile 5 184 4
private def n5x188 := tile 5 188 4
theorem part5x42 : Checks 5 168 24 := (combine (combine n5x168.down (combine n5x172.down n5x176.down)) (combine n5x180.down (combine n5x184.down n5x188.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n5x192 := tile 5 192 4
private def n5x196 := tile 5 196 4
private def n5x200 := tile 5 200 4
private def n5x204 := tile 5 204 4
private def n5x208 := tile 5 208 2
theorem part5x48 : Checks 5 192 18 := (combine (combine n5x192.down n5x196.down) (combine n5x200.down (combine n5x204.down n5x208.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
theorem law5 : case210 5=true := closed (combine (combine (combine part5x0 part5x6) (combine part5x12 part5x18)) (combine (combine part5x24 part5x30) (combine part5x36 (combine part5x42 part5x48))))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n6x0 := tile 6 0 4
private def n6x4 := tile 6 4 4
private def n6x8 := tile 6 8 4
private def n6x12 := tile 6 12 4
private def n6x16 := tile 6 16 4
private def n6x20 := tile 6 20 4
theorem part6x0 : Checks 6 0 24 := (combine (combine n6x0.down (combine n6x4.down n6x8.down)) (combine n6x12.down (combine n6x16.down n6x20.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n6x24 := tile 6 24 4
private def n6x28 := tile 6 28 4
private def n6x32 := tile 6 32 4
private def n6x36 := tile 6 36 4
private def n6x40 := tile 6 40 4
private def n6x44 := tile 6 44 4
theorem part6x6 : Checks 6 24 24 := (combine (combine n6x24.down (combine n6x28.down n6x32.down)) (combine n6x36.down (combine n6x40.down n6x44.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n6x48 := tile 6 48 4
private def n6x52 := tile 6 52 4
private def n6x56 := tile 6 56 4
private def n6x60 := tile 6 60 4
private def n6x64 := tile 6 64 4
private def n6x68 := tile 6 68 4
theorem part6x12 : Checks 6 48 24 := (combine (combine n6x48.down (combine n6x52.down n6x56.down)) (combine n6x60.down (combine n6x64.down n6x68.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n6x72 := tile 6 72 4
private def n6x76 := tile 6 76 4
private def n6x80 := tile 6 80 4
private def n6x84 := tile 6 84 4
private def n6x88 := tile 6 88 4
private def n6x92 := tile 6 92 4
theorem part6x18 : Checks 6 72 24 := (combine (combine n6x72.down (combine n6x76.down n6x80.down)) (combine n6x84.down (combine n6x88.down n6x92.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n6x96 := tile 6 96 4
private def n6x100 := tile 6 100 4
private def n6x104 := tile 6 104 4
private def n6x108 := tile 6 108 4
private def n6x112 := tile 6 112 4
private def n6x116 := tile 6 116 4
theorem part6x24 : Checks 6 96 24 := (combine (combine n6x96.down (combine n6x100.down n6x104.down)) (combine n6x108.down (combine n6x112.down n6x116.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n6x120 := tile 6 120 4
private def n6x124 := tile 6 124 4
private def n6x128 := tile 6 128 4
private def n6x132 := tile 6 132 4
private def n6x136 := tile 6 136 4
private def n6x140 := tile 6 140 4
theorem part6x30 : Checks 6 120 24 := (combine (combine n6x120.down (combine n6x124.down n6x128.down)) (combine n6x132.down (combine n6x136.down n6x140.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n6x144 := tile 6 144 4
private def n6x148 := tile 6 148 4
private def n6x152 := tile 6 152 4
private def n6x156 := tile 6 156 4
private def n6x160 := tile 6 160 4
private def n6x164 := tile 6 164 4
theorem part6x36 : Checks 6 144 24 := (combine (combine n6x144.down (combine n6x148.down n6x152.down)) (combine n6x156.down (combine n6x160.down n6x164.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n6x168 := tile 6 168 4
private def n6x172 := tile 6 172 4
private def n6x176 := tile 6 176 4
private def n6x180 := tile 6 180 4
private def n6x184 := tile 6 184 4
private def n6x188 := tile 6 188 4
theorem part6x42 : Checks 6 168 24 := (combine (combine n6x168.down (combine n6x172.down n6x176.down)) (combine n6x180.down (combine n6x184.down n6x188.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n6x192 := tile 6 192 4
private def n6x196 := tile 6 196 4
private def n6x200 := tile 6 200 4
private def n6x204 := tile 6 204 4
private def n6x208 := tile 6 208 2
theorem part6x48 : Checks 6 192 18 := (combine (combine n6x192.down n6x196.down) (combine n6x200.down (combine n6x204.down n6x208.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
theorem law6 : case210 6=true := closed (combine (combine (combine part6x0 part6x6) (combine part6x12 part6x18)) (combine (combine part6x24 part6x30) (combine part6x36 (combine part6x42 part6x48))))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n11x0 := tile 11 0 4
private def n11x4 := tile 11 4 4
private def n11x8 := tile 11 8 4
private def n11x12 := tile 11 12 4
private def n11x16 := tile 11 16 4
private def n11x20 := tile 11 20 4
theorem part11x0 : Checks 11 0 24 := (combine (combine n11x0.down (combine n11x4.down n11x8.down)) (combine n11x12.down (combine n11x16.down n11x20.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n11x24 := tile 11 24 4
private def n11x28 := tile 11 28 4
private def n11x32 := tile 11 32 4
private def n11x36 := tile 11 36 4
private def n11x40 := tile 11 40 4
private def n11x44 := tile 11 44 4
theorem part11x6 : Checks 11 24 24 := (combine (combine n11x24.down (combine n11x28.down n11x32.down)) (combine n11x36.down (combine n11x40.down n11x44.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n11x48 := tile 11 48 4
private def n11x52 := tile 11 52 4
private def n11x56 := tile 11 56 4
private def n11x60 := tile 11 60 4
private def n11x64 := tile 11 64 4
private def n11x68 := tile 11 68 4
theorem part11x12 : Checks 11 48 24 := (combine (combine n11x48.down (combine n11x52.down n11x56.down)) (combine n11x60.down (combine n11x64.down n11x68.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n11x72 := tile 11 72 4
private def n11x76 := tile 11 76 4
private def n11x80 := tile 11 80 4
private def n11x84 := tile 11 84 4
private def n11x88 := tile 11 88 4
private def n11x92 := tile 11 92 4
theorem part11x18 : Checks 11 72 24 := (combine (combine n11x72.down (combine n11x76.down n11x80.down)) (combine n11x84.down (combine n11x88.down n11x92.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n11x96 := tile 11 96 4
private def n11x100 := tile 11 100 4
private def n11x104 := tile 11 104 4
private def n11x108 := tile 11 108 4
private def n11x112 := tile 11 112 4
private def n11x116 := tile 11 116 4
theorem part11x24 : Checks 11 96 24 := (combine (combine n11x96.down (combine n11x100.down n11x104.down)) (combine n11x108.down (combine n11x112.down n11x116.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n11x120 := tile 11 120 4
private def n11x124 := tile 11 124 4
private def n11x128 := tile 11 128 4
private def n11x132 := tile 11 132 4
private def n11x136 := tile 11 136 4
private def n11x140 := tile 11 140 4
theorem part11x30 : Checks 11 120 24 := (combine (combine n11x120.down (combine n11x124.down n11x128.down)) (combine n11x132.down (combine n11x136.down n11x140.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n11x144 := tile 11 144 4
private def n11x148 := tile 11 148 4
private def n11x152 := tile 11 152 4
private def n11x156 := tile 11 156 4
private def n11x160 := tile 11 160 4
private def n11x164 := tile 11 164 4
theorem part11x36 : Checks 11 144 24 := (combine (combine n11x144.down (combine n11x148.down n11x152.down)) (combine n11x156.down (combine n11x160.down n11x164.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n11x168 := tile 11 168 4
private def n11x172 := tile 11 172 4
private def n11x176 := tile 11 176 4
private def n11x180 := tile 11 180 4
private def n11x184 := tile 11 184 4
private def n11x188 := tile 11 188 4
theorem part11x42 : Checks 11 168 24 := (combine (combine n11x168.down (combine n11x172.down n11x176.down)) (combine n11x180.down (combine n11x184.down n11x188.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n11x192 := tile 11 192 4
private def n11x196 := tile 11 196 4
private def n11x200 := tile 11 200 4
private def n11x204 := tile 11 204 4
private def n11x208 := tile 11 208 2
theorem part11x48 : Checks 11 192 18 := (combine (combine n11x192.down n11x196.down) (combine n11x200.down (combine n11x204.down n11x208.down)))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
theorem law11 : case210 11=true := closed (combine (combine (combine part11x0 part11x6) (combine part11x12 part11x18)) (combine (combine part11x24 part11x30) (combine part11x36 (combine part11x42 part11x48))))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n15x0 := tile 15 0 12
private def n15x12 := tile 15 12 12
private def n15x24 := tile 15 24 12
private def n15x36 := tile 15 36 12
private def n15x48 := tile 15 48 12
private def n15x60 := tile 15 60 12
private def n15x72 := tile 15 72 12
private def n15x84 := tile 15 84 12
private def n15x96 := tile 15 96 12
theorem part15x0 : Checks 15 0 108 := (combine (combine (combine n15x0.down n15x12.down) (combine n15x24.down n15x36.down)) (combine (combine n15x48.down n15x60.down) (combine n15x72.down (combine n15x84.down n15x96.down))))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n15x108 := tile 15 108 12
private def n15x120 := tile 15 120 12
private def n15x132 := tile 15 132 12
private def n15x144 := tile 15 144 12
private def n15x156 := tile 15 156 12
private def n15x168 := tile 15 168 12
private def n15x180 := tile 15 180 12
private def n15x192 := tile 15 192 12
private def n15x204 := tile 15 204 6
theorem part15x9 : Checks 15 108 102 := (combine (combine (combine n15x108.down n15x120.down) (combine n15x132.down n15x144.down)) (combine (combine n15x156.down n15x168.down) (combine n15x180.down (combine n15x192.down n15x204.down))))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
theorem law15 : case210 15=true := closed (combine part15x0 part15x9)
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n14x0 := tile 14 0 12
private def n14x12 := tile 14 12 12
private def n14x24 := tile 14 24 12
private def n14x36 := tile 14 36 12
private def n14x48 := tile 14 48 12
private def n14x60 := tile 14 60 12
private def n14x72 := tile 14 72 12
private def n14x84 := tile 14 84 12
private def n14x96 := tile 14 96 12
theorem part14x0 : Checks 14 0 108 := (combine (combine (combine n14x0.down n14x12.down) (combine n14x24.down n14x36.down)) (combine (combine n14x48.down n14x60.down) (combine n14x72.down (combine n14x84.down n14x96.down))))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n14x108 := tile 14 108 12
private def n14x120 := tile 14 120 12
private def n14x132 := tile 14 132 12
private def n14x144 := tile 14 144 12
private def n14x156 := tile 14 156 12
private def n14x168 := tile 14 168 12
private def n14x180 := tile 14 180 12
private def n14x192 := tile 14 192 12
private def n14x204 := tile 14 204 6
theorem part14x9 : Checks 14 108 102 := (combine (combine (combine n14x108.down n14x120.down) (combine n14x132.down n14x144.down)) (combine (combine n14x156.down n14x168.down) (combine n14x180.down (combine n14x192.down n14x204.down))))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
theorem law14 : case210 14=true := closed (combine part14x0 part14x9)
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n10x0 := tile 10 0 12
private def n10x12 := tile 10 12 12
private def n10x24 := tile 10 24 12
private def n10x36 := tile 10 36 12
private def n10x48 := tile 10 48 12
private def n10x60 := tile 10 60 12
private def n10x72 := tile 10 72 12
private def n10x84 := tile 10 84 12
private def n10x96 := tile 10 96 12
theorem part10x0 : Checks 10 0 108 := (combine (combine (combine n10x0.down n10x12.down) (combine n10x24.down n10x36.down)) (combine (combine n10x48.down n10x60.down) (combine n10x72.down (combine n10x84.down n10x96.down))))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n10x108 := tile 10 108 12
private def n10x120 := tile 10 120 12
private def n10x132 := tile 10 132 12
private def n10x144 := tile 10 144 12
private def n10x156 := tile 10 156 12
private def n10x168 := tile 10 168 12
private def n10x180 := tile 10 180 12
private def n10x192 := tile 10 192 12
private def n10x204 := tile 10 204 6
theorem part10x9 : Checks 10 108 102 := (combine (combine (combine n10x108.down n10x120.down) (combine n10x132.down n10x144.down)) (combine (combine n10x156.down n10x168.down) (combine n10x180.down (combine n10x192.down n10x204.down))))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
theorem law10 : case210 10=true := closed (combine part10x0 part10x9)
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n18x0 := tile 18 0 12
private def n18x12 := tile 18 12 12
private def n18x24 := tile 18 24 12
private def n18x36 := tile 18 36 12
private def n18x48 := tile 18 48 12
private def n18x60 := tile 18 60 12
private def n18x72 := tile 18 72 12
private def n18x84 := tile 18 84 12
private def n18x96 := tile 18 96 12
theorem part18x0 : Checks 18 0 108 := (combine (combine (combine n18x0.down n18x12.down) (combine n18x24.down n18x36.down)) (combine (combine n18x48.down n18x60.down) (combine n18x72.down (combine n18x84.down n18x96.down))))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n18x108 := tile 18 108 12
private def n18x120 := tile 18 120 12
private def n18x132 := tile 18 132 12
private def n18x144 := tile 18 144 12
private def n18x156 := tile 18 156 12
private def n18x168 := tile 18 168 12
private def n18x180 := tile 18 180 12
private def n18x192 := tile 18 192 12
private def n18x204 := tile 18 204 6
theorem part18x9 : Checks 18 108 102 := (combine (combine (combine n18x108.down n18x120.down) (combine n18x132.down n18x144.down)) (combine (combine n18x156.down n18x168.down) (combine n18x180.down (combine n18x192.down n18x204.down))))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
theorem law18 : case210 18=true := closed (combine part18x0 part18x9)
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n9x0 := tile 9 0 12
private def n9x12 := tile 9 12 12
private def n9x24 := tile 9 24 12
private def n9x36 := tile 9 36 12
private def n9x48 := tile 9 48 12
private def n9x60 := tile 9 60 12
private def n9x72 := tile 9 72 12
private def n9x84 := tile 9 84 12
private def n9x96 := tile 9 96 12
theorem part9x0 : Checks 9 0 108 := (combine (combine (combine n9x0.down n9x12.down) (combine n9x24.down n9x36.down)) (combine (combine n9x48.down n9x60.down) (combine n9x72.down (combine n9x84.down n9x96.down))))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n9x108 := tile 9 108 12
private def n9x120 := tile 9 120 12
private def n9x132 := tile 9 132 12
private def n9x144 := tile 9 144 12
private def n9x156 := tile 9 156 12
private def n9x168 := tile 9 168 12
private def n9x180 := tile 9 180 12
private def n9x192 := tile 9 192 12
private def n9x204 := tile 9 204 6
theorem part9x9 : Checks 9 108 102 := (combine (combine (combine n9x108.down n9x120.down) (combine n9x132.down n9x144.down)) (combine (combine n9x156.down n9x168.down) (combine n9x180.down (combine n9x192.down n9x204.down))))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
theorem law9 : case210 9=true := closed (combine part9x0 part9x9)
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n16x0 := tile 16 0 12
private def n16x12 := tile 16 12 12
private def n16x24 := tile 16 24 12
private def n16x36 := tile 16 36 12
private def n16x48 := tile 16 48 12
private def n16x60 := tile 16 60 12
private def n16x72 := tile 16 72 12
private def n16x84 := tile 16 84 12
private def n16x96 := tile 16 96 12
theorem part16x0 : Checks 16 0 108 := (combine (combine (combine n16x0.down n16x12.down) (combine n16x24.down n16x36.down)) (combine (combine n16x48.down n16x60.down) (combine n16x72.down (combine n16x84.down n16x96.down))))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n16x108 := tile 16 108 12
private def n16x120 := tile 16 120 12
private def n16x132 := tile 16 132 12
private def n16x144 := tile 16 144 12
private def n16x156 := tile 16 156 12
private def n16x168 := tile 16 168 12
private def n16x180 := tile 16 180 12
private def n16x192 := tile 16 192 12
private def n16x204 := tile 16 204 6
theorem part16x9 : Checks 16 108 102 := (combine (combine (combine n16x108.down n16x120.down) (combine n16x132.down n16x144.down)) (combine (combine n16x156.down n16x168.down) (combine n16x180.down (combine n16x192.down n16x204.down))))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
theorem law16 : case210 16=true := closed (combine part16x0 part16x9)
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n20x0 := tile 20 0 12
private def n20x12 := tile 20 12 12
private def n20x24 := tile 20 24 12
private def n20x36 := tile 20 36 12
private def n20x48 := tile 20 48 12
private def n20x60 := tile 20 60 12
private def n20x72 := tile 20 72 12
private def n20x84 := tile 20 84 12
private def n20x96 := tile 20 96 12
theorem part20x0 : Checks 20 0 108 := (combine (combine (combine n20x0.down n20x12.down) (combine n20x24.down n20x36.down)) (combine (combine n20x48.down n20x60.down) (combine n20x72.down (combine n20x84.down n20x96.down))))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n20x108 := tile 20 108 12
private def n20x120 := tile 20 120 12
private def n20x132 := tile 20 132 12
private def n20x144 := tile 20 144 12
private def n20x156 := tile 20 156 12
private def n20x168 := tile 20 168 12
private def n20x180 := tile 20 180 12
private def n20x192 := tile 20 192 12
private def n20x204 := tile 20 204 6
theorem part20x9 : Checks 20 108 102 := (combine (combine (combine n20x108.down n20x120.down) (combine n20x132.down n20x144.down)) (combine (combine n20x156.down n20x168.down) (combine n20x180.down (combine n20x192.down n20x204.down))))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
theorem law20 : case210 20=true := closed (combine part20x0 part20x9)
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n13x0 := tile 13 0 12
private def n13x12 := tile 13 12 12
private def n13x24 := tile 13 24 12
private def n13x36 := tile 13 36 12
private def n13x48 := tile 13 48 12
private def n13x60 := tile 13 60 12
private def n13x72 := tile 13 72 12
private def n13x84 := tile 13 84 12
private def n13x96 := tile 13 96 12
theorem part13x0 : Checks 13 0 108 := (combine (combine (combine n13x0.down n13x12.down) (combine n13x24.down n13x36.down)) (combine (combine n13x48.down n13x60.down) (combine n13x72.down (combine n13x84.down n13x96.down))))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n13x108 := tile 13 108 12
private def n13x120 := tile 13 120 12
private def n13x132 := tile 13 132 12
private def n13x144 := tile 13 144 12
private def n13x156 := tile 13 156 12
private def n13x168 := tile 13 168 12
private def n13x180 := tile 13 180 12
private def n13x192 := tile 13 192 12
private def n13x204 := tile 13 204 6
theorem part13x9 : Checks 13 108 102 := (combine (combine (combine n13x108.down n13x120.down) (combine n13x132.down n13x144.down)) (combine (combine n13x156.down n13x168.down) (combine n13x180.down (combine n13x192.down n13x204.down))))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
theorem law13 : case210 13=true := closed (combine part13x0 part13x9)
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n12x0 := tile 12 0 12
private def n12x12 := tile 12 12 12
private def n12x24 := tile 12 24 12
private def n12x36 := tile 12 36 12
private def n12x48 := tile 12 48 12
private def n12x60 := tile 12 60 12
private def n12x72 := tile 12 72 12
private def n12x84 := tile 12 84 12
private def n12x96 := tile 12 96 12
theorem part12x0 : Checks 12 0 108 := (combine (combine (combine n12x0.down n12x12.down) (combine n12x24.down n12x36.down)) (combine (combine n12x48.down n12x60.down) (combine n12x72.down (combine n12x84.down n12x96.down))))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n12x108 := tile 12 108 12
private def n12x120 := tile 12 120 12
private def n12x132 := tile 12 132 12
private def n12x144 := tile 12 144 12
private def n12x156 := tile 12 156 12
private def n12x168 := tile 12 168 12
private def n12x180 := tile 12 180 12
private def n12x192 := tile 12 192 12
private def n12x204 := tile 12 204 6
theorem part12x9 : Checks 12 108 102 := (combine (combine (combine n12x108.down n12x120.down) (combine n12x132.down n12x144.down)) (combine (combine n12x156.down n12x168.down) (combine n12x180.down (combine n12x192.down n12x204.down))))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
theorem law12 : case210 12=true := closed (combine part12x0 part12x9)
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n48x0 := tile 48 0 12
private def n48x12 := tile 48 12 12
private def n48x24 := tile 48 24 12
private def n48x36 := tile 48 36 12
private def n48x48 := tile 48 48 12
private def n48x60 := tile 48 60 12
private def n48x72 := tile 48 72 12
private def n48x84 := tile 48 84 12
private def n48x96 := tile 48 96 12
theorem part48x0 : Checks 48 0 108 := (combine (combine (combine n48x0.down n48x12.down) (combine n48x24.down n48x36.down)) (combine (combine n48x48.down n48x60.down) (combine n48x72.down (combine n48x84.down n48x96.down))))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def n48x108 := tile 48 108 12
private def n48x120 := tile 48 120 12
private def n48x132 := tile 48 132 12
private def n48x144 := tile 48 144 12
private def n48x156 := tile 48 156 12
private def n48x168 := tile 48 168 12
private def n48x180 := tile 48 180 12
private def n48x192 := tile 48 192 12
private def n48x204 := tile 48 204 6
theorem part48x9 : Checks 48 108 102 := (combine (combine (combine n48x108.down n48x120.down) (combine n48x132.down n48x144.down)) (combine (combine n48x156.down n48x168.down) (combine n48x180.down (combine n48x192.down n48x204.down))))
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
theorem law48 : case210 48=true := closed (combine part48x0 part48x9)
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny21 := smallSeed 21
theorem law21 : case210 21=true := tiny21.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny24 := smallSeed 24
theorem law24 : case210 24=true := tiny24.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny25 := smallSeed 25
theorem law25 : case210 25=true := tiny25.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny51 := smallSeed 51
theorem law51 : case210 51=true := tiny51.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny50 := smallSeed 50
theorem law50 : case210 50=true := tiny50.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny52 := smallSeed 52
theorem law52 : case210 52=true := tiny52.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny55 := smallSeed 55
theorem law55 : case210 55=true := tiny55.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny26 := smallSeed 26
theorem law26 : case210 26=true := tiny26.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny27 := smallSeed 27
theorem law27 : case210 27=true := tiny27.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny19 := smallSeed 19
theorem law19 : case210 19=true := tiny19.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny47 := smallSeed 47
theorem law47 : case210 47=true := tiny47.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny49 := smallSeed 49
theorem law49 : case210 49=true := tiny49.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny53 := smallSeed 53
theorem law53 : case210 53=true := tiny53.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny23 := smallSeed 23
theorem law23 : case210 23=true := tiny23.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny73 := smallSeed 73
theorem law73 : case210 73=true := tiny73.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny31 := smallSeed 31
theorem law31 : case210 31=true := tiny31.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny33 := smallSeed 33
theorem law33 : case210 33=true := tiny33.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny34 := smallSeed 34
theorem law34 : case210 34=true := tiny34.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny30 := smallSeed 30
theorem law30 : case210 30=true := tiny30.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny17 := smallSeed 17
theorem law17 : case210 17=true := tiny17.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny35 := smallSeed 35
theorem law35 : case210 35=true := tiny35.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny54 := smallSeed 54
theorem law54 : case210 54=true := tiny54.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny91 := smallSeed 91
theorem law91 : case210 91=true := tiny91.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny0 := smallSeed 0
theorem law0 : case210 0=true := tiny0.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny22 := smallSeed 22
theorem law22 : case210 22=true := tiny22.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny28 := smallSeed 28
theorem law28 : case210 28=true := tiny28.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny29 := smallSeed 29
theorem law29 : case210 29=true := tiny29.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny32 := smallSeed 32
theorem law32 : case210 32=true := tiny32.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny36 := smallSeed 36
theorem law36 : case210 36=true := tiny36.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny37 := smallSeed 37
theorem law37 : case210 37=true := tiny37.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny38 := smallSeed 38
theorem law38 : case210 38=true := tiny38.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny39 := smallSeed 39
theorem law39 : case210 39=true := tiny39.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny40 := smallSeed 40
theorem law40 : case210 40=true := tiny40.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny41 := smallSeed 41
theorem law41 : case210 41=true := tiny41.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny42 := smallSeed 42
theorem law42 : case210 42=true := tiny42.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny43 := smallSeed 43
theorem law43 : case210 43=true := tiny43.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny44 := smallSeed 44
theorem law44 : case210 44=true := tiny44.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny45 := smallSeed 45
theorem law45 : case210 45=true := tiny45.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny46 := smallSeed 46
theorem law46 : case210 46=true := tiny46.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny56 := smallSeed 56
theorem law56 : case210 56=true := tiny56.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny57 := smallSeed 57
theorem law57 : case210 57=true := tiny57.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny58 := smallSeed 58
theorem law58 : case210 58=true := tiny58.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny59 := smallSeed 59
theorem law59 : case210 59=true := tiny59.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny60 := smallSeed 60
theorem law60 : case210 60=true := tiny60.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny61 := smallSeed 61
theorem law61 : case210 61=true := tiny61.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny62 := smallSeed 62
theorem law62 : case210 62=true := tiny62.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny63 := smallSeed 63
theorem law63 : case210 63=true := tiny63.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny64 := smallSeed 64
theorem law64 : case210 64=true := tiny64.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny65 := smallSeed 65
theorem law65 : case210 65=true := tiny65.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny66 := smallSeed 66
theorem law66 : case210 66=true := tiny66.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny67 := smallSeed 67
theorem law67 : case210 67=true := tiny67.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny68 := smallSeed 68
theorem law68 : case210 68=true := tiny68.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny69 := smallSeed 69
theorem law69 : case210 69=true := tiny69.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny70 := smallSeed 70
theorem law70 : case210 70=true := tiny70.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny71 := smallSeed 71
theorem law71 : case210 71=true := tiny71.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny72 := smallSeed 72
theorem law72 : case210 72=true := tiny72.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny74 := smallSeed 74
theorem law74 : case210 74=true := tiny74.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny75 := smallSeed 75
theorem law75 : case210 75=true := tiny75.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny76 := smallSeed 76
theorem law76 : case210 76=true := tiny76.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny77 := smallSeed 77
theorem law77 : case210 77=true := tiny77.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny78 := smallSeed 78
theorem law78 : case210 78=true := tiny78.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny79 := smallSeed 79
theorem law79 : case210 79=true := tiny79.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny80 := smallSeed 80
theorem law80 : case210 80=true := tiny80.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny81 := smallSeed 81
theorem law81 : case210 81=true := tiny81.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny82 := smallSeed 82
theorem law82 : case210 82=true := tiny82.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny83 := smallSeed 83
theorem law83 : case210 83=true := tiny83.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny84 := smallSeed 84
theorem law84 : case210 84=true := tiny84.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny85 := smallSeed 85
theorem law85 : case210 85=true := tiny85.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny86 := smallSeed 86
theorem law86 : case210 86=true := tiny86.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny87 := smallSeed 87
theorem law87 : case210 87=true := tiny87.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny88 := smallSeed 88
theorem law88 : case210 88=true := tiny88.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny89 := smallSeed 89
theorem law89 : case210 89=true := tiny89.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny90 := smallSeed 90
theorem law90 : case210 90=true := tiny90.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny92 := smallSeed 92
theorem law92 : case210 92=true := tiny92.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny93 := smallSeed 93
theorem law93 : case210 93=true := tiny93.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny94 := smallSeed 94
theorem law94 : case210 94=true := tiny94.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny95 := smallSeed 95
theorem law95 : case210 95=true := tiny95.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny96 := smallSeed 96
theorem law96 : case210 96=true := tiny96.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny97 := smallSeed 97
theorem law97 : case210 97=true := tiny97.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny98 := smallSeed 98
theorem law98 : case210 98=true := tiny98.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny99 := smallSeed 99
theorem law99 : case210 99=true := tiny99.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny100 := smallSeed 100
theorem law100 : case210 100=true := tiny100.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny101 := smallSeed 101
theorem law101 : case210 101=true := tiny101.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny102 := smallSeed 102
theorem law102 : case210 102=true := tiny102.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny103 := smallSeed 103
theorem law103 : case210 103=true := tiny103.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny104 := smallSeed 104
theorem law104 : case210 104=true := tiny104.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny105 := smallSeed 105
theorem law105 : case210 105=true := tiny105.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny106 := smallSeed 106
theorem law106 : case210 106=true := tiny106.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny107 := smallSeed 107
theorem law107 : case210 107=true := tiny107.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny108 := smallSeed 108
theorem law108 : case210 108=true := tiny108.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny109 := smallSeed 109
theorem law109 : case210 109=true := tiny109.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny110 := smallSeed 110
theorem law110 : case210 110=true := tiny110.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny111 := smallSeed 111
theorem law111 : case210 111=true := tiny111.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny112 := smallSeed 112
theorem law112 : case210 112=true := tiny112.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny113 := smallSeed 113
theorem law113 : case210 113=true := tiny113.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny114 := smallSeed 114
theorem law114 : case210 114=true := tiny114.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny115 := smallSeed 115
theorem law115 : case210 115=true := tiny115.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny116 := smallSeed 116
theorem law116 : case210 116=true := tiny116.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny117 := smallSeed 117
theorem law117 : case210 117=true := tiny117.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny118 := smallSeed 118
theorem law118 : case210 118=true := tiny118.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny119 := smallSeed 119
theorem law119 : case210 119=true := tiny119.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny120 := smallSeed 120
theorem law120 : case210 120=true := tiny120.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny121 := smallSeed 121
theorem law121 : case210 121=true := tiny121.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny122 := smallSeed 122
theorem law122 : case210 122=true := tiny122.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny123 := smallSeed 123
theorem law123 : case210 123=true := tiny123.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny124 := smallSeed 124
theorem law124 : case210 124=true := tiny124.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny125 := smallSeed 125
theorem law125 : case210 125=true := tiny125.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny126 := smallSeed 126
theorem law126 : case210 126=true := tiny126.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny127 := smallSeed 127
theorem law127 : case210 127=true := tiny127.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny128 := smallSeed 128
theorem law128 : case210 128=true := tiny128.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny129 := smallSeed 129
theorem law129 : case210 129=true := tiny129.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny130 := smallSeed 130
theorem law130 : case210 130=true := tiny130.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny131 := smallSeed 131
theorem law131 : case210 131=true := tiny131.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny132 := smallSeed 132
theorem law132 : case210 132=true := tiny132.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny133 := smallSeed 133
theorem law133 : case210 133=true := tiny133.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny134 := smallSeed 134
theorem law134 : case210 134=true := tiny134.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny135 := smallSeed 135
theorem law135 : case210 135=true := tiny135.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny136 := smallSeed 136
theorem law136 : case210 136=true := tiny136.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny137 := smallSeed 137
theorem law137 : case210 137=true := tiny137.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
private def tiny138 := smallSeed 138
theorem law138 : case210 138=true := tiny138.down
end FiniteModuli.Neighbors210

namespace FiniteModuli.Neighbors210
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem blocked_all (j : Fin 139) : case210 j=true := by
  fin_cases j
  · exact law0
  · exact law1
  · exact law2
  · exact law3
  · exact law4
  · exact law5
  · exact law6
  · exact law7
  · exact law8
  · exact law9
  · exact law10
  · exact law11
  · exact law12
  · exact law13
  · exact law14
  · exact law15
  · exact law16
  · exact law17
  · exact law18
  · exact law19
  · exact law20
  · exact law21
  · exact law22
  · exact law23
  · exact law24
  · exact law25
  · exact law26
  · exact law27
  · exact law28
  · exact law29
  · exact law30
  · exact law31
  · exact law32
  · exact law33
  · exact law34
  · exact law35
  · exact law36
  · exact law37
  · exact law38
  · exact law39
  · exact law40
  · exact law41
  · exact law42
  · exact law43
  · exact law44
  · exact law45
  · exact law46
  · exact law47
  · exact law48
  · exact law49
  · exact law50
  · exact law51
  · exact law52
  · exact law53
  · exact law54
  · exact law55
  · exact law56
  · exact law57
  · exact law58
  · exact law59
  · exact law60
  · exact law61
  · exact law62
  · exact law63
  · exact law64
  · exact law65
  · exact law66
  · exact law67
  · exact law68
  · exact law69
  · exact law70
  · exact law71
  · exact law72
  · exact law73
  · exact law74
  · exact law75
  · exact law76
  · exact law77
  · exact law78
  · exact law79
  · exact law80
  · exact law81
  · exact law82
  · exact law83
  · exact law84
  · exact law85
  · exact law86
  · exact law87
  · exact law88
  · exact law89
  · exact law90
  · exact law91
  · exact law92
  · exact law93
  · exact law94
  · exact law95
  · exact law96
  · exact law97
  · exact law98
  · exact law99
  · exact law100
  · exact law101
  · exact law102
  · exact law103
  · exact law104
  · exact law105
  · exact law106
  · exact law107
  · exact law108
  · exact law109
  · exact law110
  · exact law111
  · exact law112
  · exact law113
  · exact law114
  · exact law115
  · exact law116
  · exact law117
  · exact law118
  · exact law119
  · exact law120
  · exact law121
  · exact law122
  · exact law123
  · exact law124
  · exact law125
  · exact law126
  · exact law127
  · exact law128
  · exact law129
  · exact law130
  · exact law131
  · exact law132
  · exact law133
  · exact law134
  · exact law135
  · exact law136
  · exact law137
  · exact law138
end FiniteModuli.Neighbors210
end

section
open FiniteModuli.Neighbors210
theorem OMA.solution : OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H3_R1.H3 :=
  complete_of_checks seed_complete candidate_complete blocked_all
end
