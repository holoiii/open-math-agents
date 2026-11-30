import OMAReductions.R_oeis_a347637_R1
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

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
namespace K4TwoBridge
open K4Guard K4Linear K4Atlas
def node (i : Nat) (t f : Tree) := if t=f then t else .node i t f

def plug (yes no : Tree) : Tree → Tree
  | .leaf n => if n=1 then yes else no
  | .node i l r => node i (plug yes no l) (plug yes no r)

theorem node_eval (g : Nat → Bool) (i : Nat) (l r : Tree) :
    (node i l r).eval g = if g i then l.eval g else r.eval g := by
  by_cases h:l=r
  · subst r; simp [node]
  · simp [node,h,Tree.eval]

theorem eval_plug (g : Nat → Bool) (y n : Tree) (t : Tree) :
    (plug y n t).eval g=if t.eval g=1 then y.eval g else n.eval g := by
  induction t with
  | leaf i => by_cases h:i=1 <;> simp [plug,Tree.eval,h]
  | node i l r hl hr =>
    cases h:g i <;> simp [plug,node_eval,Tree.eval,h,hl,hr]

inductive Exp where
  | yes | no | ask (i : Nat) | cond (guard yes no : Exp)

def Exp.build (tests : Nat → Tree) : Exp → Tree → Tree → Tree
  | .yes,y,_ => y
  | .no,_,n => n
  | .ask i,y,n => plug y n (tests i)
  | .cond guard lhs rhs,y,n => guard.build tests (lhs.build tests y n) (rhs.build tests y n)

noncomputable def Exp.den (p : Nat → Prop) : Exp → Prop := by
  classical
  exact fun e => e.rec True False p (fun _ _ _ test yes no => if test then yes else no)

theorem Exp.build_ok (g : Nat → Bool) (tests : Nat → Tree) (pred : Nat → Prop)
    (link : ∀ i,(tests i).eval g=1 ↔ pred i) (e : Exp) (y n : Tree) :
    ((e.build tests y n).eval g=1) ↔ (by classical exact if e.den pred then y.eval g=1 else n.eval g=1) := by
  classical
  induction e generalizing y n with
  | yes => simp [Exp.build,Exp.den]
  | no => simp [Exp.build,Exp.den]
  | ask i =>
    by_cases h : pred i <;> simp [Exp.build,Exp.den,eval_plug,link i,h]
  | cond guard lhs rhs ihg ihy ihn =>
    rw [Exp.build,ihg]
    have he : (.cond guard lhs rhs : Exp).den pred = (if guard.den pred then lhs.den pred else rhs.den pred) := rfl
    rw [he]
    by_cases h:guard.den pred
    · simp only [if_pos h]
      exact ihy y n
    · simp only [if_neg h]
      exact ihn y n
end K4TwoBridge
end

section
section
open K4Wire K4Linear K4Guard
namespace B3Data
def root : Classifier := ⟨((words 25 32 0x2f2037908087c3c8441e201e0e210f78708eb84404201e21ef1020d7890073c4443dfe222201010308790187800401e0222f00110f8f907bfc0085fe221a0ff21f78f88687fc43de3e21ef0ff2f7f879780780443e0200e1f010f8008887fc435ffe201 ++ words 25 32 0xe1001f78010807fc439e3e0441e20000878093fbc075c1e042ff0100f08808bc7fc421e2026ff01217808093fc80380402060f1e120089087c40039e2221a11e10370781703ffc4c03fc2102021087f80983bfc41fe20460f0f137810868380843fe4022 ++ words 25 32 0x1002137f080603c387c21c0201012108ff88843c8439fc201ae10010f0808800048005e2021ff200c078f098040405c21e3af001100170084078404205e210f010f078907bc3c07821de21f1110e7888803c7c4381fe040f01f1300f88083c7c4c3c221e)).map (atom 4 4), K4Wire.tree (words 21 32 0x12ca2b080004f28ac09456e00006c00043e8fe2f47f0000077d1f840001ff47e07a23100002ffafe200003febf83f58a400005ffff100001c0001bfffe000007ffff03ff58000009fd62900002fd118928adc ++ words 21 32 0x25c4b14a658a4000310001c8001056188400043482203cb1480007630c420001e8c11000007e32c52096290000144188400033106200000d40006e00452102290831480002a00019000118000a651fc528fe0 ++ words 21 32 0xdc76000018770d81986c0dc6290000b40000a0005990621083108000a20005990620083100000a620c520002a80015e408a500452906290000bc0008a0004dd862100013f20881f2c5200023cc31080009330440 ++ words 21 32 0x3cca2b0a410040006f0003b80000240000000710003aca0b00105800007300072480390000260002b0002d80018c000d328ec200035ca3b02108a400065d476100019f51d81a845200002ee3b08000ba0005f ++ words 21 32 0x4d8cb148258a4000051062100024441880000930004a801148408a420c520000280021c000040008900401482008000fa000830000000021401001208000003f800206415b8008c40002800000c000220006d ++ words 21 32 0x900200002340000a2080200054882140410000008f000028821080013e000a51042000029c00080200400005080028c400a000050104280000c40012e0002958621000275e58a490440000028c31080013230440 ++ words 21 27 0x4000f60008b0005580001641004000b70005d8002fe50188082dc0005ec0000240000000b9904004a20000015b20842000578002cc0016b02050a10284881400016300040)⟩
end B3Data
end

section
open K4Wire K4Linear K4Guard
namespace B3Data.G0
def table : List (List (Nat × Nat)) := moves 5 (words 8 32 0x4746422d2c2b008382812a2927006462612928260044434127262500242322 ++ words 8 32 0x676433322f0069666332312e008685824a4944302f2d006765624948432f2e2c ++ words 8 32 0x5148008c8b85504f47006d6b654f4e46004d4c4500898784343330008886836a ++ words 8 32 0x918e88736f6900726e68008f8d8754534a008e8c86706d67535249006f6c6652 ++ words 8 12 0x93908a00928f8974706a00)
def group : Group := ⟨((words 25 32 0x10120008098404048201e5e101010000808bc0004000042010f11e0807080004442002220101f10080f89bc03c78203e22100000780905800400001fe200001108000888404442000220f0020c7811058404001e0241af0120f7808003c04008202001 ++ words 25 32 0x1011207f8906038040001de20100f2e08788e84040442020020011110878880407c7c200002101121080789bfc483801fe40101f12087f0a3c04829e00416f0220a780106bc0883001e220f0220d007788bc00839e02006f0120c7809073c0403de02002 ++ words 25 32 0xf01117f890583804382400020f020d787887803fcbc21fe260e010200778f03c083c01fe3e0f100008879684004802402001fed140807893fc48341c02020101000f808783c08002400000f020e0887973c3c40020004010fe15088888443fc503fda2a ++ words 25 32 0xf120e0f888003b745001fe44f0111108088883c4448201c3c0f120d78008883c403401e2260f01120089000440804200220f0f1020789060400043e00220f00f1f07880707c04383e221c0edd15007f918400403e0222001011088088803c444001e222 ++ words 25 21 0x1e0023cf00f1d78000f07c443c01fe42f0111e007f97003bc7c220400100e1f078905bc03c403e0218f000110f888603b744c3fda260f111f00800003c0441e1e202)).map (atom 4 4),[⟨root,affine 4 0x432141111001110001100001011111,((words 9 32 0xb184013e1e82a010803814c00000000000ca311401180340e01470e800000a8480a02 ++ words 9 32 0x1a000860069001a0ce6632990c6000a8020011054421e001891015432110480331f90cc4 ++ words 9 32 0x45c0016321bc016eb6800154998000d800219ae1900a40341924118020020000e8d4)).map ref⟩,
⟨root,affine 4 0x432041111001110001100001011111,((words 9 32 0xb1d4014d1382a01260388ce87339000e20c3811401370048a01531e000000a8588603 ++ words 9 32 0x1a0c80e0069001a0ce66b2992c6520a8020036054424851188bc154321140804f2710cc4 ++ words 9 32 0x5e40016325e0016ebb80015498a0002409219da1800a5034180502002001b2607096)).map ref⟩,
⟨root,affine 4 0x431141111001110001100001011111,((words 9 32 0xb4a401582b8281d081408ce80000000000cad914013b1cc8601530e800000a0489603 ++ words 9 32 0x1a0000a007f001f8fa663e192f6001c00200300504248002d0bc14432c94068331910cf4 ++ words 9 32 0x45c0016b2600016eb6800140089800d800219521900ab15419050201a001f0007896)).map ref⟩,
⟨root,affine 4 0x422141111001110001100001011111,((words 9 32 0xb185075e1e828012b1508d047300000000cc0800013b0048601471e000000a0489603 ++ words 9 32 0x880000a008700218ce66be19200000a8020014050024851188bc14432ca14004f1f90d08 ++ words 9 32 0x63000163262c016e3b800145d888011400219da1900ae03419050200200202607112)).map ref⟩,
⟨root,affine 4 0x332141111001110001100001011111,((words 9 32 0xb4a4013e4702a012d16091040046800000c2d80001181cc8a01531e000000a8008603 ++ words 9 32 0x930000e0092001f92266c8192c600000020011054d65c514791015432110400332f90d08 ++ words 9 32 0x45c0016b25bc016eca800155d980012800219ae1800a4154180f0281a001b000e896)).map ref⟩],
  facts (words 7 32 0x1c3c00a0e0074b00c8880246400e9e01c0b01e0b0018140409202130 ++ words 7 32 0x1003a4100d81808524010aa0075301aa300a18c0581a03c3900d9f80 ++ words 7 32 0x20280b1640481e03a49003050025440407a00917015238024c400c ++ words 7 32 0x744806aa001c3b01ca080a93c028be01b3000a888061b400c3e03446 ++ words 7 32 0x8602445003a380780c0122a003030049980253403806022200038e80 ++ words 7 32 0x284808038615805048f80401858044201004049680ed288802584046 ++ words 7 32 0x848388030500807c081803058880c118080cd18a80b872b804051580 ++ words 7 32 0x24089803c706805020880251ee80e1b8880250f680d858f801c6ed80 ++ words 7 32 0x60119806c082802808b8080060806010880a470880cd408805048080 ++ words 7 32 0x251f2802430980a470a806011880ed28a802431480e47e180a042380 ++ words 7 32 0x889073e03544257c072dc44f8024082af0109012de030128ba4050 ++ words 7 32 0x2340120c1c980885094500480c1ea03742224c016280888038486dd ++ words 7 32 0x1a440602404fc3017a41824040121085180e0800910058091260241c ++ words 7 5 0x9070b14),
  rays (words 4 32 0x1330133013301330133013301330133 ++ words 4 32 0x1330133013301330133013301330133 ++ words 4 32 0x1330143013301330133013301330133 ++ words 4 32 0x30133013301330133013301330133013 ++ words 4 32 0x30133013301330133013301330133013 ++ words 4 32 0x30133013301330133013301330133013 ++ words 4 32 0x1333014301330133013301330133013 ++ words 4 32 0x13330130130130133301433014401333 ++ words 4 32 0x33301333013430013301330144013330 ++ words 4 32 0x33013013330143201555013340133301 ++ words 4 32 0x40133301330013301333013330133301 ++ words 4 32 0x12301333014430133301333013430133 ++ words 4 32 0x13334013330133330135340133430132 ++ words 4 32 0x133301333013301eeee0135340143330 ++ words 4 32 0x33401232132301330133301433013430 ++ words 4 27 0x12232313323201334301332015),
  cover (words 8 32 0x1c1e57001e5700181c1e57001e570085149b166318a71a0d1c1e57001e570037 ++ words 8 32 0x99181c009985149b1e166318311a0d1c0000166318311a0d1c009910151216 ++ words 8 32 0x977520149b22166324db26000073752b0c0e121e161c0000181c000085161c ++ words 8 32 0x20432a16001400cb47130a20432ab1166314b92c7d2e7100130a0c1220160028 ++ words 8 32 0x32b534ab3600493f05080c0a122016001400cb7514d32022166300c77513120a ++ words 8 32 0x3c3836002751655561060c081230163600a932383600a9090fa3149b30c11663 ++ words 8 32 0x120616363e400033872732383e4036001733875b0f6106149b3a1663322d345f ++ words 8 32 0xb103b1c54215623585c8d005a3d0052352c7954215623585c007f5a3d008904 ++ words 8 32 0x5c00001b4d103b1c54585c00001b5623585c00001bc9dd894c111663144e5d50 ++ words 8 32 0x5623585c8d005a3d005254215623585c007f5a3d00a118310e1663145e505458 ++ words 8 32 0x215623585c8d005a3d005254215623585c007f5a3d00b714d7500b103b1c5421 ++ words 8 32 0x585c00001b4d103b1c54585c00001b5623585c00001be14c1116500b103b1c54 ++ words 8 32 0x120e165054585c00001b4d103b1c54585c00001b5623585c00001bd514d75054 ++ words 8 32 0xe1663145e95626d50546a001f4d10641d66bb68546a00532f41ad7b67834a25 ++ words 8 32 0x10641d66546a00532f81ad14d750546a001f4d10641d66546a00532f9fad6760 ++ words 8 32 0x2016636028486a00c5694b28486abd00697759d1484a25120e1650546a001f4d ++ words 8 32 0xdf70bf28728b009d7b6b464a25122016486a00006914d76c486a0000698f5914 ++ words 8 32 0x45af70728b00d914cd2072300001c370728b0093146e9120602872300001af4b ++ words 8 32 0x4f14d7787276006f4f07a5741663147276cf004f7b29444a2546126e20723000 ++ words 8 31 0x2424a1240160014d778000703147416633a78001955397b124016727600b3)⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem maps_ok : group.entries.all (Entry.valid group.atoms)=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cores_ok : allCores group.atoms group.clauses group.weights=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cells_ok : group.finite (maskLaw table)=true := by decide +kernel
theorem law {x : V} (hx : x.nn) : maskLaw table (group.real x)=true :=
  Group.sound maps_ok cores_ok cells_ok hx
end B3Data.G0
end

section
open K4Wire K4Linear K4Guard
namespace B3Data.G1
def table : List (List (Nat × Nat)) := moves 5 (words 8 32 0x4746422d2c2b006462612a2927006462612928260044434127262500242322 ++ words 8 32 0x676433322f0069666332312e006765624a4944302f2d006765624948432f2e2c ++ words 8 32 0x6c66525148006d6b65504f47006d6b654f4e46004d4c4500696663343330006a ++ words 8 32 0x6f6974706a0074706a736f6900726e68006f6c6654534a00706d67535249006f ++ words 8 6 0x726e680073)
def group : Group := ⟨((words 25 32 0xf11100788f8003844002026010f2f00808000040441e02000002100078878004004001e40010f2e000797803c47801e21c0001000008090000444020221010000078880800040200222000011080788080000400022210001100008010004000002001 ++ words 25 32 0x10800f898003c781e201c0f020e007f8803c043c1e221e0edd15007f918007c4804020000ff20007f0b003fc541fda2c00112100078a03c482c0222210f1110070080003bc401e022201020000788003c044004200000012000088883b745001fe44 ++ words 25 32 0xf120e000f8a03c40001e041e00ff1f000889003fcbc01fe28001122078889003c4401c020400ef1e00070f83c4834003e22000f1d07880683c0800000242001f10010080803f8541fda2a000f13007889838040401de220f011200890000408081e2418 ++ words 25 12 0xe100080008003c7c1e041a0f010d07888683b744c1fda2800112007888f8380438040020)).map (atom 4 4),[⟨root,affine 4 0x332130111001110001100001001111,((words 9 32 0x2880012b1501401000000052001401808088b818011f0b402011c0a80000050205a03 ++ words 9 32 0xa0039000e06e0a8003446240480200360280000351a0cc0a2d990c4602f170b658 ++ words 9 32 0x4780005069040140000000a0c9f8007c0016cf611009e0ec11000000a000f0003c74)).map ref⟩,
⟨root,affine 4 0x332030111001110001100001001111,((words 9 32 0x291c0146228140100000008843210181c080381801200140201140980020050700a02 ++ words 9 32 0xc0020039000e06e0a00036464d04802004c02800004b1a1280a2d991246048208b658 ++ words 9 32 0x54c000506d480140020000a0ca8800a00416d3e1000a70ec100000002001a0d86832)).map ref⟩,
⟨root,affine 4 0x331130111001110001100001001111,((words 9 32 0x2d5801552a016050000000880000018080888818011201c0a05140a80000058200e02 ++ words 9 32 0x5a000b00088420a84836b62411802003f02c0000002d1280b2dac924b02f290b6ae ++ words 9 32 0x478000586d800140000000b00af8007c0016d7a1100ae97011000005a001d0007432)).map ref⟩,
⟨root,affine 4 0x322130111001110001100001001111,((words 9 32 0x28801962150160100000004c43140000008938184b120140a011c0998400058200e02 ++ words 9 32 0x60005a0067001986e0a04836120004832005102c00004b1a1280b2dac994c848170b6c6 ++ words 9 32 0x5b0000506cb80140820000b6b9b000d40016d3e1100b48ec110000002000f0d868d0)).map ref⟩],
  facts (words 6 32 0x10502680022f034ac020f01e14049b01ee4020b008a40a20 ++ words 6 32 0x44048d038200a1c008c4021b0301c04870087c020d034e40 ++ words 6 32 0x2c09061c0d012c020674020454089e1c080c3c0202240204 ++ words 6 32 0x1c0204240306740b0ccc088c8c09066c0288040781ac099c ++ words 6 32 0x267067408020e101c28674070a08700c2844c0d8c1c091e ++ words 6 32 0x6407820c794088c19b00c201b407820cb00c2843c0bac307 ++ words 6 11 0x40e3041c060c284),
  rays (words 3 32 0x60b60b05b05b05b05b06305b ++ words 3 32 0x60b60b60b60b60b60b60b60c ++ words 3 32 0x4cb40b05b60b60b60b60b60b ++ words 3 32 0x60b7416d82d82db05b60b6c1 ++ words 3 32 0x2996816d82db05b60b6c160b ++ words 3 32 0x5b60b6c16c168a60b6c16d8 ++ words 3 32 0x5b6c14d82db05305b6c16ed ++ words 3 21 0x2db60b48a4c1b5b),
  cover (words 7 32 0x1c48c0000a4812300001dce2a48c0a38c90b6495949e59998006b280 ++ words 7 32 0x3cd4e2114b501b181515520bd2430018a8818709180000492300001d ++ words 7 32 0x831c52618900398f5e99c1975124010708a4d8d40c768920096c52d1 ++ words 7 32 0x3c7000a4c014004b4458a5a78e21406d5035098013022c41e3831200 ++ words 7 32 0x3eb8e348a018348ad804d3f6450c0abaf901a710b022c91807e10308 ++ words 7 32 0x7a3cf8a540dc1c42c08b246e9a002ed000f4efc40c38d003760d0037 ++ words 7 21 0x25820e3474780073c01e8f60d1d1e001cf00)⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem maps_ok : group.entries.all (Entry.valid group.atoms)=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cores_ok : allCores group.atoms group.clauses group.weights=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cells_ok : group.finite (maskLaw table)=true := by decide +kernel
theorem law {x : V} (hx : x.nn) : maskLaw table (group.real x)=true :=
  Group.sound maps_ok cores_ok cells_ok hx
end B3Data.G1
end

section
open K4Wire K4Linear K4Guard
namespace B3Data.G2
def table : List (List (Nat × Nat)) := moves 5 (words 8 32 0x4746422d2c2b006362612a2927004443412928260044434127262500242322 ++ words 8 32 0x66634a494433322f0047464232312e006665624a4944302f2d004948432f2e2c ++ words 8 32 0x4e46525148006c6b65504f47005251484f4e46004d4c45006967643433300068 ++ words 8 32 0x6f6954534a00716e68504f47004d4c45006f6d6754534a006e6c66535249004f ++ words 8 6 0x73706a0072)
def group : Group := ⟨((words 25 32 0xf010010008098404048201e5e101010000808bc0004000042010f11e080f880407c4de01e3c101f11780905800400001fe20f0020c78110584038400022210001100808884000445e0241e0001108808880400001e0241a1010007808003c04008202001 ++ words 25 32 0x1110080080843f85421fe2810ed14080890003bc40201e5c00101208788e84040442020020011110878880407c7c200002101121080789803fc80203e2410fe147809053c0082de0441400f110781106bc0400c01de22f0020e7809063c04839e0201e ++ words 25 32 0xf00111000980803c44c0024021002020800883c3c408200021f0011078078f803744c01fe46100100f80888003c4440024001002000800083c3c43c01fe5e10ff1300778f003fc7c2002401001020876898403c480002020001000800013c3c400200040 ++ words 25 14 0x3c00478200006f00f1d78000f003fc85e0223c00ff2e00778f840080401ba2400ff227808888404444201c3c)).map (atom 4 4),[⟨root,affine 4 0x322131011000110001100001010111,((words 9 32 0x694800001d02e0110078141851280000008a110409180240e011d0e93c000b8600a02 ++ words 9 32 0x1a00082000000158aa54298220e002001a001405c1a263f170f8170b9e8f0762f0982e00 ++ words 9 32 0x438000d044000159ac000174396800ae0005c021100800441123110020038220d800)).map ref⟩,
⟨root,affine 4 0x322031011000110001100001010111,((words 9 32 0x5f0697800001282e012407888145d2e000b6082d10401330048601391c93c000b8508203 ++ words 9 32 0x1a0c80e000000158aa54a98200e492001a003205c1a4648170b0170b9e91c76461182e00 ++ words 9 32 0x584000d040000159b000017438b8002a0c05c02100080044100504802001b2287000)).map ref⟩,
⟨root,affine 4 0x321131011000110001100001010111,((words 9 32 0x6ca001442582c2510138881451000000008a710401371ac8201390e800000b0609a03 ++ words 9 32 0x1a0000a000000194c85431820c4001a002002d0581a4600268b0160ba611c602f0282e68 ++ words 9 32 0x438000d840000159ac00016068b000ae0005c02110080128110504812001f0007800)).map ref⟩,
⟨root,affine 4 0x222131011000110001100001010111,((words 9 32 0x6ca000003382e012a1488c0051330000008270006b181ac8601391c93c000b8008203 ++ words 9 32 0x6b0000e000000194d454b48200e00000c6001405cc65648340f8170b9e8f0002f1582e00 ++ words 9 32 0x438000d840000159b7000176d96800d80005c02100080128101302812001b220d800)).map ref⟩],
  facts (words 7 32 0x1c4c03a3000c5b007a280303c0463e01c070060980a4740121000f1f ++ words 7 32 0x16007170038d806c0c060140204b007a680d8fc00e1e00c310038580 ++ words 7 32 0xd9e8010140189200c330079280a54c0406000f4700482808430008 ++ words 7 32 0xe45003806005080038a80c42804e12031440028880645c0366001865 ++ words 7 32 0x1412130048600313c030240234301a9f80780c04482003030061080 ++ words 7 32 0x1ba61700c021700620e5005880100508170162301013904501a8a6f ++ words 7 32 0x190a0b010066900c02130178517006040d003030700f810300622d7 ++ words 7 32 0xd810500c021501c00bf016a20101a85c1005810f00601150141217 ++ words 7 32 0x791d501ba61301a33170159251005861900c0233017851300b8917 ++ words 7 32 0x2e01412042c042305a180b4621e10060b010090819009921d00c0231 ++ words 7 32 0x3116e808c9009d00a0c0b2203142316403204157802c5011701ab30b ++ words 7 32 0x600bfda012183b5c0668054b802804a9700603112a00c124ea404e ++ words 7 28 0x119216285ce80b46008b8202018199c0162820680d0300e5),
  rays (words 4 32 0x30133013013301330133013301330133 ++ words 4 32 0x33013301330130143013301330133014 ++ words 4 32 0x33013301330133013301330133013301 ++ words 4 32 0x33013301330133013301330133013301 ++ words 4 32 0x13301301330133013301330133013301 ++ words 4 32 0x13301330133013301330133013301330 ++ words 4 32 0x1330133401333013330133013301330 ++ words 4 32 0x43301330155501333013330133300133 ++ words 4 32 0x1333013330134301333013330133301 ++ words 4 32 0x33014320133013301330144013430013 ++ words 4 32 0x30133301333013340133301301333013 ++ words 4 32 0x30144201343013534013013013330144 ++ words 4 32 0x30133301354301433301333013301334 ++ words 4 32 0x301eeee0133301330143301533401334 ++ words 4 32 0x13322301334301333301333013330133 ++ words 4 7 0x122332),
  cover (words 8 32 0xa0c2b0e121418000716180081d567101b121415164f18291aa11c27000351 ++ words 8 32 0x181424263700263700102426370026370071168d1407108f2257242637002637 ++ words 8 32 0x142400ad102400ad71168d261407100d22572400001407100d22572400ad2001 ++ words 8 32 0x1814002e009b168d2814072ac72c0000b77f12471e1826142400001024000071 ++ words 8 32 0x8532ab349f121877360043633d080a120c1814001600bb16c928140700c17f0c ++ words 8 32 0x3c3600255d13590608301436121800072f9932381218360099192f09bd169714 ++ words 8 32 0x35007304180614363e007d2532383e36003f7d53455906168d3a140732193439 ++ words 8 32 0x6f7348311407164a3b4c214e1f200b245256a90054350050651aaf525600a354 ++ words 8 32 0x525600a35435008b100d1e140716584c214e5256000005200b245256000005cf ++ words 8 32 0x56a90054350050525600a35435006916cb4c214e1f200b245256a90054350050 ++ words 8 32 0x5c316cb4c214e5256000005200b245256000005db4831144c214e1f200b2452 ++ words 8 32 0x200a4b5ec56062004d236db10f93181e144c214e5256000005200b2452560000 ++ words 8 32 0xcb4c214e620049200a4b5e62004d836d0f5a1e140716587b5c114c214e620049 ++ words 8 32 0xbf614662b30e0017612db546181e144c214e620049200a4b5e62004d9d6d16 ++ words 8 32 0x4c214662000e00156116cb644c214662000e001761892d160c14074c215a4662 ++ words 8 32 0x33b9686a8700a51666754c210c5a6a30003391d968d76a8700b15b44180c14 ++ words 8 32 0x136a6ed1005fb11d424418664c210c6a30004191686a8700d316cd4c210c6a30 ++ words 8 31 0x2401870144c006a6e00a75f16cb724c006a6e00796b55956c1407164c3a00)⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem maps_ok : group.entries.all (Entry.valid group.atoms)=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cores_ok : allCores group.atoms group.clauses group.weights=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cells_ok : group.finite (maskLaw table)=true := by decide +kernel
theorem law {x : V} (hx : x.nn) : maskLaw table (group.real x)=true :=
  Group.sound maps_ok cores_ok cells_ok hx
end B3Data.G2
end

section
open K4Wire K4Linear K4Guard
namespace B3Data.G3
def table : List (List (Nat × Nat)) := moves 5 (words 8 32 0x4746422d2c2b004344412a2927004443412928260044434127262500242322 ++ words 8 32 0x33300048434a494433322f0047464232312e004a4944302f2d004948432f2e2c ++ words 8 32 0x5249004f4e465251480053544a504f47005251484f4e46004d4c450046474234 ++ words 8 31 0x4c4d45004e4f4654534a00515248504f47004d4c45004f504754534a0053)
def group : Group := ⟨((words 25 32 0x1111006e89003fc8801e22200f10100788f803c43c001c2200101300080880008400024000010010007978003c8000022100f10e0000088000400002024000111000880000040200222000100200090080004040000200011108000880004000002001 ++ words 25 32 0xf11000778f000387c003e22000f1d0000908007c4000020600fe1500768a0003c4c00260200f1130077888000042003e26000f1e007f88000448001ba2600ff23000f89000040801fe4000fe16007f8a803b454002242000f14007788003c478000240 ++ words 25 6 0x7c5001fe3e001112007f97803fc50002244)).map (atom 4 4),[⟨root,affine 4 0x222120011000110001100001000111,((words 9 32 0x207400001181001000000006150701406118d014291b0a40201120903c00040185203 ++ words 9 32 0xa5c00048b4580a80046402104800002b02000002a148a00804138984a240001000 ++ words 9 32 0x4640a0408c000132000000800188006000020022300800bc23000000a0a0d0703400)).map ref⟩,
⟨root,affine 4 0x222020011000110001100001000111,((words 9 32 0x35020d000001981001000000018070301418110e014051d0140201130983c1c040600a02 ++ words 9 32 0xb0025c00048b4580a00044403b04800003a020000039148e00804138dc4a360001000 ++ words 9 32 0x4f80a040880001320180008001e8007803020022200800bc2200000020a170305c00)).map ref⟩,
⟨root,affine 4 0x221120011000110001100001000111,((words 9 32 0x2500010e1f81205000000018150701406118801405220440a05130900000048182202 ++ words 9 32 0x52000b0007c3c0a84844882110002003102400000e218e00904210dc82240001040 ++ words 9 32 0x46400048880001320000009002300060000200223008011423000005200180006000)).map ref⟩],
  facts (words 6 32 0x60b0122c018b0125c019702e9c068f0267004850066c0189 ++ words 6 32 0x2a100a16500818102c1401a302c6c0b090043c01ab006740 ++ words 6 32 0x28500610d01019902e04900611100608701c28502069701c ++ words 6 32 0x10701c2ab0282ad01a0dd00611501029901c29702a70100e ++ words 6 32 0x2661064028811302040a14070a20101a083240608085006 ++ words 6 11 0x71a0831c07020df),
  rays (words 3 32 0x5b05b05b05b05b05b05b05b ++ words 3 32 0x5c05b05b06305b05b05b05b ++ words 3 32 0x2db05b60a65a06b60b05b063 ++ words 3 32 0x5a05c80c6c16d82d82db058 ++ words 3 32 0x6818d82db05b60b6c16d82db ++ words 3 32 0x68a60b6d82996816d82d8299 ++ words 3 22 0x14d96902db05bb41),
  cover (words 7 32 0x1461036480131c40d920015c88922808c2239b903649894a65a080 ++ words 7 32 0x4c003b5380cc0d1164f432024501415d1290018518206c9001e40d92 ++ words 7 32 0x15658a9a6080940015884c9c80940028cb34606885e7019e2e41221 ++ words 7 32 0xc0019f5461eac8e19688013dd840c68c10002803f10988001401f90 ++ words 7 32 0x303561960000251418c2e00cd62e00cce8138617450c006ac5d14615 ++ words 7 19 0x940630b9800002d62e600000b4621221)⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem maps_ok : group.entries.all (Entry.valid group.atoms)=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cores_ok : allCores group.atoms group.clauses group.weights=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cells_ok : group.finite (maskLaw table)=true := by decide +kernel
theorem law {x : V} (hx : x.nn) : maskLaw table (group.real x)=true :=
  Group.sound maps_ok cores_ok cells_ok hx
end B3Data.G3
end

section
open K4Wire K4Linear K4Guard
namespace B3Data.G4
def table : List (List (Nat × Nat)) := moves 5 (words 8 32 0x2726252d2c2b006362612a292700444241292826002d2c2b27262500242322 ++ words 8 32 0x30006866634a474433322f0049464332312e00666562302f2d004745422f2e2c ++ words 8 32 0x2f004f4c4632312e006c6b652a2927004d4b4529282600242322006967643433 ++ words 8 32 0x6f6954504a00716e68534f4900524e48006f6d67343330006e6c66504d473332 ++ words 8 6 0x73706a0072)
def group : Group := ⟨((words 25 32 0xf002000807880400004201e24ff020d0900800003cbc201c26120000080789bfc0831e00416f0020c08808843c04400200000e010100078fbc00839e0041af0011f0101800403c4420022110012000008884038400002210001107801078400000200001 ++ words 25 32 0x1308000907c0439e000201f010f0706890003c89e002220101108800888380400001e3c0f01110081003c0043c200040110f2e0807978383444001e401f010008008040400043e1a221f0d127f810704038503e1a2612000178078f04004841e0400 ++ words 25 32 0xf1d0881003c00438200004100e1f0781063c03c403e0218f000110f80868383441e002240e010e780080040387800002401010008000880008400002240f01120081008440804200220f001010887968403cb81e041a100010f800883c03c7c1e041c ++ words 25 4 0xf0011e78078ebc00078001e5a)).map (atom 4 4),[⟨root,affine 4 0x321131101001010000100001011011,((words 9 32 0x2c1001361a8240014068386833000000005990c401000f40001301780000090200003 ++ words 9 32 0x3d00000003c000ec742b1c8e06e0003802001d0480a28000d09812138b89444170e04e68 ++ words 9 32 0x41800059c1140144a180012188b800840009c440b00a083c0b0d0180a0040000fc7c)).map ref⟩,
⟨root,affine 4 0x321031101001010000100001011011,((words 9 32 0xb02d34011007824010e0680c984b250009205240c401000140001472300000090380002 ++ words 9 32 0x3d27000003c000ec742b9c8e26e0803802001f0480a1a1b0d06412138b8a0441d1384e68 ++ words 9 32 0x54800059c50401449c800121885000460409ca80a009083c0a0e1000200512813c78)).map ref⟩,
⟨root,affine 4 0x311131101001010000100001011011,((words 9 32 0xb02c1023541a826000d0700c244b000000005a980031000140001302300000098200002 ++ words 9 32 0x5800000005700158742baa8e2920003802160a04c021a1b0d06413138e8a4101d0e04e24 ++ words 9 32 0x57000059c56c01441c80013248e800b40009ca80b11a283c0b0e1000200402813cb2)).map ref⟩,
⟨root,affine 4 0x221131101001010000100001011011,((words 9 32 0x280001363002400150a03424332f80000052f00031002ec0005472300000090000002 ++ words 9 32 0x6200000002c000b85a2b860e26e0002002001d0487a2a1b3089812138b89410170b04e24 ++ words 9 32 0x41800051c5140144b200012248b800c60009c440a00a08d40a140707a0051000fc78)).map ref⟩],
  facts (words 7 32 0x108c0081a0044100f0e0068200285600d3700784005ca00100601e1a ++ words 7 32 0x800d050018200346c036060040900f1400600c0443400e3f0020f80 ++ words 7 32 0x213ad0038507002020f0020db90091107002811100403800804018 ++ words 7 32 0x39dbf0020cb9011841b00e8e0d002021300b8d23001811b00b8d07 ++ words 7 32 0x681270020185002020b00282110070099009110d00b8d4100f0103 ++ words 7 32 0x4c884010020cad00e8e070020dbb0020cb100b8f1a00b8d0d00201bf ++ words 7 32 0x360090e041c03e1c08180442012500b8d094e007010e44024449d680 ++ words 7 32 0x644c808050701061c01a1c293ad00b9322349c01c10652b70048403 ++ words 7 4 0x20302),
  rays (words 3 32 0x5b05b05b05b05b06405b05b ++ words 3 32 0x5b05b05b05b05b05b05b063 ++ words 3 32 0x60190160b60b60b60b60b60b ++ words 3 32 0x5b05b60b6c16c18d82db05b ++ words 3 32 0x6c18d82db05d60b6c16d82db ++ words 3 32 0x2d831b05b60b05b05b60c8c1 ++ words 3 32 0x60b6c18d832c06480b6c1898 ++ words 3 32 0x2d14c19102d82db60b45305b ++ words 3 32 0x46288169329a40c6c16c16d8 ++ words 3 24 0x5a4816d260a6d829a),
  cover (words 8 32 0x706080e18002b1018002b2f0a210c570e131037125514431618002b18002b27 ++ words 8 32 0xa210e1312311e201722285b2a2c0b2e00050024152673285b2a2c0b2e000500 ++ words 8 32 0x5b2a2c0b2e000500511222285b2a2c0b2e00050024285b2a2c0b2e0005003377 ++ words 8 32 0x49267b3c000f3a49103c000f03230d1d1c25080e22285b2a2c0b2e0005002428 ++ words 8 32 0xf45121c3f383a3c000f673a3c000f67772e69300e131283326334361c3f383a ++ words 8 32 0x6080e1a3c004d29123e1a3c004d297577591a080e1c3f383a3c000f453a3c00 ++ words 8 32 0x510a223c001f243c001f33390a210e131e4211223c001f2415263c001f6b0704 ++ words 8 32 0xe5f0a711e424f22083d3c00012441263c00017d611b080e223c001f243c001f ++ words 8 32 0x1a532838092e0e22083c000113243c0001510a22083c00013b243c00016d7f44 ++ words 8 32 0x5d2d191c04080e3c0000143c000081123a350e1346483c65003c650047792d ++ words 8 13 0x2401c04080e3c0000126f3c4b)⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem maps_ok : group.entries.all (Entry.valid group.atoms)=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cores_ok : allCores group.atoms group.clauses group.weights=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cells_ok : group.finite (maskLaw table)=true := by decide +kernel
theorem law {x : V} (hx : x.nn) : maskLaw table (group.real x)=true :=
  Group.sound maps_ok cores_ok cells_ok hx
end B3Data.G4
end

section
open K4Wire K4Linear K4Guard
namespace B3Data.G5
def table : List (List (Nat × Nat)) := moves 5 (words 8 32 0x2726252d2c2b004442412a292700444241292826002d2c2b27262500242322 ++ words 8 32 0x43343330004a474433322f0049464332312e00474542302f2d004745422f2e2c ++ words 8 32 0x4733322f004f4c4632312e004d4b452a2927004d4b4529282600242322004946 ++ words 8 32 0x524e4800534f4954504a0054504a534f4900524e48004f4c4634333000504d)
def group : Group := ⟨((words 25 32 0xf1f00000983c043c0002240001200007898080400001e5e000e1507868a0000488001e280f020c0080884380400001e3c0f01110081000000040020000010f2f0007900383448001e44030200000708000387c0002210001110780800000402000220 ++ words 25 31 0x7808680804801e021c0e0d1007868903804381e02200200100007890003c740200020f020000808000000480004200001210007888080404001c280f0d1301018003804041e02240102010081010043cb8000200000e1107810680000421e041c)).map (atom 4 4),[⟨root,affine 4 0x221120101001010000100001001011,((words 9 32 0x2c04011208816000000000200f078380205800381b0000000000c0580000058080001 ++ words 9 32 0x30002812028084c3a1c02002001b02c00001a0c8600b130a85c2c150a04c20 ++ words 9 32 0x49000058988c0122000000b0d8a8002200098340b00908800b0000000001f0007c3c)).map ref⟩,
⟨root,affine 4 0x221020101001010000100001001011,((words 9 32 0x2b02c74012a1001601000000052281383808051283801010000201260c8004a058200000 ++ words 9 32 0x1880000030002812020084e3a3002002002f02c00002e0c8b40b130a8b02c1b1184c20 ++ words 9 32 0x418000589c840122008000b0d9b8006c01098d40a009a0800a00000000032198c806)).map ref⟩,
⟨root,affine 4 0x211120101001010000100001001011,((words 9 32 0x2b02c041b3a088140000000007228078000005800381b0000000010c0c8e000050080000 ++ words 9 32 0xe000007c3d000f012020204e080002036563702800002e0c8b40a130d8ec601b0a04c72 ++ words 9 32 0x441c000589c500122808000a358d8004000098d40b0d918800b0000000001f198c87e)).map ref⟩],
  facts (words 4 22 0xa810c202d023025027029),
  rays (words 3 26 0x16c17016c160b60b60b),
  cover (words 5 21 0x240140690e62a06a0b1c98000b)⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem maps_ok : group.entries.all (Entry.valid group.atoms)=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cores_ok : allCores group.atoms group.clauses group.weights=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cells_ok : group.finite (maskLaw table)=true := by decide +kernel
theorem law {x : V} (hx : x.nn) : maskLaw table (group.real x)=true :=
  Group.sound maps_ok cores_ok cells_ok hx
end B3Data.G5
end

section
open K4Wire K4Linear K4Guard
namespace B3Data.G6
def table : List (List (Nat × Nat)) := moves 5 (words 8 32 0x2726252d2c2b004342412a292700322e31292826002d2c2b27262500242322 ++ words 8 32 0x4947443433300048464333322f0029262832312e00464542302f2d002f2e2c ++ words 8 32 0x4c46302d33322f0027252632312e004c4b452a2927002d2b2c29282600242322 ++ words 8 31 0x53504a00524f4934303300514e482a272900242223004f4d47343330004e)
def group : Group := ⟨((words 25 32 0x10010108070a0403448200242100f1178078f0000400201e24f002000807880400004200204000f2f0807098400008201e26f0020b7801060003c7c000222f0020e0800887c00835e0023e1001117801078400800201c200001108000880400000200001 ++ words 25 32 0x100201780087040387800002410001100010800004480002021002020800883c00404201e5c100010f800883c03c7c0000261000127800080003440001e44f0011100078f3c0043c200040100f2f0800080800440001a3e000f200800804400480201a22 ++ words 25 6 0x3c00478200006f00f1d78000f0003cb4001e3a)).map (atom 4 4),[⟨root,affine 4 0x211121001000010000100001010011,((words 9 32 0x1a0240c00001582c000f05030061a030000004950a42d000b40001281409c000b0180003 ++ words 9 32 0x2f000004400000b85a231601210000680a34190580a1e200a07c160b088783a110782c06 ++ words 9 32 0x3414000482400013499800161288800640005802090000038090a0380a00310d0c000)).map ref⟩,
⟨root,affine 4 0x211021001000010000100001010011,((words 9 32 0x1a024e800000702c010c0501c1a391c0006e041b0a405000140001351a89c000b0680002 ++ words 9 32 0x2f1d8004400000b85a239601010220680a34170580a14150a04c160b088843a190502c06 ++ words 9 32 0x34f800048200001349600016128e068360305802080080038080c0c002003d1c8f000)).map ref⟩,
⟨root,affine 4 0x111121001000010000100001010011,((words 9 32 0x1a0200000002082c001007828001a2000000041f80025000940005351a89c000b0000002 ++ words 9 32 0x430000000001309448238481010000185a34190585a20152107c160b0887844110802c00 ++ words 9 32 0x204140004020000d34a30001645888008800058020800000ac080f0605a003d0d0c000)).map ref⟩],
  facts (words 6 32 0x48401c180b1e018bc0199006cc050d0061c0384022780517 ++ words 6 32 0xbc0184240b020c01842c068814004754018254010102c500 ++ words 6 32 0xac01938401843c0896500502740a24380183340894640d03 ++ words 6 32 0xc40586040906a40db45c04081406abbc01938c06014c0d17 ++ words 6 32 0x140b9a08301a5821406811550141d574089c500906940197 ++ words 6 11 0x69421d840e30681),
  rays (words 3 32 0x60b60b60b60b60b05b06405b ++ words 3 32 0x60c6c16c02c160b60b60b60b ++ words 3 32 0x5b06360c6c16d831305b60b ++ words 3 32 0x31b06360b60c6c16d82db064 ++ words 3 32 0x32405b60b6c160b6c17582d8 ++ words 3 30 0x169b05b4c16d82d82d82d8),
  cover (words 7 32 0x5e8110006009861c409002a209002afc2880e2928c42388332400a85 ++ words 7 32 0x58011ad0c6009a3cbd022000c0163cbd022000c0512c6cc013434e1e ++ words 7 32 0x28b0023134e8ab2818d2c008cb2c008e8a26a91d9a1a58da692a1543 ++ words 7 32 0x5800888580089f2cc079a1a20e9c58008938a1070634516004624b2e ++ words 7 32 0x28e4f22603cd2c005c42c005eb96603cd291134e2c005e5b10cc079a ++ words 7 32 0xb4f58f401a580003858000552cca3b416c139a1ad96370106299 ++ words 7 7 0x8c040cc0d2c)⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem maps_ok : group.entries.all (Entry.valid group.atoms)=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cores_ok : allCores group.atoms group.clauses group.weights=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cells_ok : group.finite (maskLaw table)=true := by decide +kernel
theorem law {x : V} (hx : x.nn) : maskLaw table (group.real x)=true :=
  Group.sound maps_ok cores_ok cells_ok hx
end B3Data.G6
end

section
open K4Wire K4Linear K4Guard
namespace B3Data.G7
def table : List (List (Nat × Nat)) := moves 5 (words 8 32 0x2726252d2c2b003330342a292700322e31292826002d2c2b27262500242322 ++ words 8 32 0x2826002423220029272a3433300033322f0029262832312e00302f2d002f2e2c ++ words 8 32 0x2527343330002e2c302d33322f0027252632312e002c2b2d2a2927002d2b2c29 ++ words 8 24 0x2322240028262934303300312e322a2729002422230026)
def group : Group := ⟨((words 25 32 0xf110000818003850001a240001010007088000042001e3e0000130000890000480001e260001020007978003854001a2600012200078a0003c78001e400000110000800003440001e440000100000908001044001c3e0001108000888000402000220 ++ words 25 4 0xf1200078e8000048000420)).map (atom 4 4),[⟨root,affine 4 0x111110001000010000100001000011,((words 9 32 0xb02404000007012000000000020b05820020480020000000000000d0683000048080001 ++ words 9 32 0xe00018281202808122e1601800161502400001409848090487844200f0001202 ++ words 9 32 0x5c6c100482400171a000000900078001c000240209000006409000000010180586000)).map ref⟩,
⟨root,affine 4 0x111010001000010000100001000011,((words 9 32 0xb0245c00000c812010000000061c0e02006040582000010000201130983016048180000 ++ words 9 32 0x108000e00018281202008102e0701800162002400001f0987809048787420150001202 ++ words 9 32 0x605c14100482000171a0080009001202c46010240208008006408000000010220e08800)).map ref⟩],
  facts (words 5 30 0xe0bc10334083040258043038a05080228047),
  rays (words 3 32 0x80c9016c1cc160c80b80b60b ++ words 3 4 0x5a),
  cover (words 5 27 0x9c6022007b4c744220691261a02a62c05)⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem maps_ok : group.entries.all (Entry.valid group.atoms)=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cores_ok : allCores group.atoms group.clauses group.weights=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cells_ok : group.finite (maskLaw table)=true := by decide +kernel
theorem law {x : V} (hx : x.nn) : maskLaw table (group.real x)=true :=
  Group.sound maps_ok cores_ok cells_ok hx
end B3Data.G7
end
end

section
open OMA.S_oeis_a347637

namespace OMA.A347637

private theorem winning {k t : ℕ} {c : Position} :
    winsWithFuel k (t+1) c = true ↔ ∃ i j, i ≠ j ∧ k+1 ≤ c i ∧
      winsWithFuel k t (move k c i j) = false := by
  simp [winsWithFuel, List.any_eq_true, List.mem_finRange, and_assoc]

/- Heap zero is distinguished. A bounded side heap may receive two consecutive
transfers when initially empty. -/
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

end OMA.A347637
end

section
open OMA.S_oeis_a347637

namespace OMA.A347637.SingleToken

/- Put a single transferable block on top of four bounded residual heaps. -/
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

/- The unique block moves to its destination and the old source loses one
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

/- The Boolean game outcome is invariant under relabelling the four vertices. -/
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

/- With two empty heaps, sending a block to a zero hands the opponent a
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

/- A stack at height 2k+y (y≥2) loses precisely when unstacking leaves
unequal residuals. -/
theorem stack_loses_iff {k x y : ℕ} (hx : x ≤ k) (hy : y ≤ k) (hy2 : 2 ≤ y) :
    nextWins k (stack k x y) = false ↔ x ≠ y-1 := by
  have h := (unstack hx hy hy2).trans (split_loses_iff hx (by omega))
  cases hw : nextWins k (stack k x y) <;> simp [hw] at h ⊢ <;> tauto

/- At heights 2k and 2k+1, transferring to an empty heap ends the game. -/
end OMA.A347637.TwoEmpty
end

section
open OMA.S_oeis_a347637

namespace OMA.A347637.Blocks

/- A heap with b whole blocks and r residual pebbles physically contains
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

/- A candidate losing-position predicate can be checked independently for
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

/- Delete the selected coordinate and append it at the end. -/
noncomputable def putLast (i : Fin 4) : LabelPerm :=
  if i=0 then mkPerm ![1,2,3,0] (by decide)
  else if i=1 then mkPerm ![0,2,3,1] (by decide)
  else if i=2 then Equiv.swap 2 3
  else Equiv.refl _

/- Swap the source with the first coordinate having its residual. -/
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

/- Every sorted oracle transition is checked with the same canonical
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

end OMA.A347637.Blocks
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

/- A finite conjunction of independent placement laws suffices. The nested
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
  (B3Data.root.eval ⟨k,a,b,c,d⟩).testBit 0=true
def B3P1 (k a b c d : Int) : Prop :=
  (B3Data.root.eval ⟨k,a,b,c,d⟩).testBit 1=true
def B3P2 (k a b c d : Int) : Prop :=
  (B3Data.root.eval ⟨k,a,b,c,d⟩).testBit 2=true
def B3P3 (k a b c d : Int) : Prop :=
  (B3Data.root.eval ⟨k,a,b,c,d⟩).testBit 3=true
def B3P4 (k a b c d : Int) : Prop :=
  (B3Data.root.eval ⟨k,a,b,c,d⟩).testBit 4=true
def B3P5 (k a b c d : Int) : Prop :=
  (B3Data.root.eval ⟨k,a,b,c,d⟩).testBit 5=true
def B3P6 (k a b c d : Int) : Prop :=
  (B3Data.root.eval ⟨k,a,b,c,d⟩).testBit 6=true
def B3P7 (k a b c d : Int) : Prop :=
  (B3Data.root.eval ⟨k,a,b,c,d⟩).testBit 7=true
def B3P8 (k a b c d : Int) : Prop :=
  (B3Data.root.eval ⟨k,a,b,c,d⟩).testBit 8=true
def B3P9 (k a b c d : Int) : Prop :=
  (B3Data.root.eval ⟨k,a,b,c,d⟩).testBit 9=true
def B3P10 (k a b c d : Int) : Prop :=
  (B3Data.root.eval ⟨k,a,b,c,d⟩).testBit 10=true
def B3P11 (k a b c d : Int) : Prop :=
  (B3Data.root.eval ⟨k,a,b,c,d⟩).testBit 11=true
def B3P12 (k a b c d : Int) : Prop :=
  (B3Data.root.eval ⟨k,a,b,c,d⟩).testBit 12=true
def B3P13 (k a b c d : Int) : Prop :=
  (B3Data.root.eval ⟨k,a,b,c,d⟩).testBit 13=true
def B3P14 (k a b c d : Int) : Prop :=
  (B3Data.root.eval ⟨k,a,b,c,d⟩).testBit 14=true
def B3P15 (k a b c d : Int) : Prop :=
  (B3Data.root.eval ⟨k,a,b,c,d⟩).testBit 15=true
def B3P16 (k a b c d : Int) : Prop :=
  (B3Data.root.eval ⟨k,a,b,c,d⟩).testBit 16=true
def B3P17 (k a b c d : Int) : Prop :=
  (B3Data.root.eval ⟨k,a,b,c,d⟩).testBit 17=true
def B3P18 (k a b c d : Int) : Prop :=
  (B3Data.root.eval ⟨k,a,b,c,d⟩).testBit 18=true
def B3P19 (k a b c d : Int) : Prop :=
  (B3Data.root.eval ⟨k,a,b,c,d⟩).testBit 19=true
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
open K4Guard K4Linear K4Atlas OMA.A347637.Blocks.Oracle
namespace K4TwoBridge
def conditions (x : V) : Nat → Prop
  | 0 => (x.b)=0
  | 1 => (x.c)=(x.a)
  | 2 => (x.d)=(x.a)
  | 3 => (x.e)=(x.a)
  | 4 => (x.d)=(x.e)
  | 5 => (x.b + x.c + (-x.d))≤(-2)
  | 6 => (x.b + x.c + (-x.d))=(-1)
  | 7 => (x.b + x.c + (-x.d))=0
  | 8 => (x.b + x.c + (-x.d))%2=0
  | 9 => (x.c)≤(x.d)
  | 10 => (x.c)≤(x.e)
  | 11 => (x.c)=(x.d)
  | 12 => (x.d)≤(x.c)
  | 13 => (x.d)≤(x.e)
  | 14 => (x.e)≤(x.c)
  | 15 => (x.e)≤(x.d)
  | 16 => (x.d)<(x.c + -1)
  | 17 => (x.e)=(x.c + -1)
  | 18 => (x.c)=0
  | 19 => (x.c)=(x.e)
  | 20 => (x.b)=(x.c)
  | 21 => (x.c)<(x.d + -1)
  | 22 => (x.e)=(x.d + -1)
  | 23 => (x.d)=0
  | 24 => (x.d)=(x.c)
  | 25 => (x.c)<(x.e + -1)
  | 26 => (x.d)=(x.e + -1)
  | 27 => (x.d + 1)=(x.e)
  | _ => False
def conditionsTree : Nat → Tree
  | 0 => (.node 13 (.node 12 (.leaf 0) (.leaf 1)) (.leaf 0))
  | 1 => (.node 5 (.leaf 0) (.node 4 (.leaf 1) (.leaf 0)))
  | 2 => (.node 3 (.leaf 0) (.node 2 (.leaf 1) (.leaf 0)))
  | 3 => (.node 1 (.leaf 0) (.node 0 (.leaf 1) (.leaf 0)))
  | 4 => (.node 11 (.node 10 (.leaf 0) (.leaf 1)) (.leaf 0))
  | 5 => (.node 9 (.leaf 1) (.leaf 0))
  | 6 => (.node 7 (.node 9 (.leaf 0) (.leaf 1)) (.leaf 0))
  | 7 => (.node 8 (.node 7 (.leaf 0) (.leaf 1)) (.leaf 0))
  | 8 => (.node 6 (.leaf 1) (.leaf 0))
  | 9 => (.node 15 (.leaf 1) (.leaf 0))
  | 10 => (.node 14 (.leaf 1) (.leaf 0))
  | 11 => (.node 15 (.node 16 (.leaf 0) (.leaf 1)) (.leaf 0))
  | 12 => (.node 16 (.leaf 0) (.leaf 1))
  | 13 => (.node 11 (.leaf 1) (.leaf 0))
  | 14 => (.node 17 (.leaf 0) (.leaf 1))
  | 15 => (.node 10 (.leaf 0) (.leaf 1))
  | 16 => (.node 19 (.leaf 0) (.leaf 1))
  | 17 => (.node 14 (.leaf 0) (.node 18 (.leaf 1) (.leaf 0)))
  | 18 => (.node 21 (.node 20 (.leaf 0) (.leaf 1)) (.leaf 0))
  | 19 => (.node 14 (.node 17 (.leaf 0) (.leaf 1)) (.leaf 0))
  | 20 => (.node 23 (.node 22 (.leaf 0) (.leaf 1)) (.leaf 0))
  | 21 => (.node 25 (.leaf 1) (.leaf 0))
  | 22 => (.node 11 (.leaf 0) (.node 24 (.leaf 1) (.leaf 0)))
  | 23 => (.node 27 (.node 26 (.leaf 0) (.leaf 1)) (.leaf 0))
  | 24 => (.node 16 (.leaf 0) (.node 15 (.leaf 1) (.leaf 0)))
  | 25 => (.node 29 (.leaf 1) (.leaf 0))
  | 26 => (.node 10 (.node 28 (.leaf 0) (.leaf 1)) (.leaf 0))
  | 27 => (.node 10 (.node 28 (.leaf 0) (.leaf 1)) (.leaf 0))
  | _ => .leaf 0
def codes : Nat → Exp
  | 0 => (.cond (.ask 0) (.cond (.ask 1) (.cond (.ask 2) (.ask 3) .no) .no) (.cond (.ask 4) .no (.cond (.ask 5) .no (.cond (.ask 6) .no (.cond (.ask 7) .no (.cond (.ask 8) .yes .no))))))
  | 1 => (.cond (.ask 0) (.cond (.ask 9) (.ask 10) .no) (.cond (.ask 11) (.cond (.ask 4) .yes (.cond (.ask 5) .no (.cond (.ask 6) .no (.cond (.ask 7) .no (.cond (.ask 8) .yes .no))))) (.cond (.ask 4) .yes (.cond (.ask 5) .yes (.cond (.ask 6) .yes (.cond (.ask 7) .yes (.cond (.ask 8) .yes .no)))))))
  | 2 => (.cond (.ask 0) (.cond (.ask 12) (.ask 13) .no) (.cond (.ask 11) (.cond (.ask 4) .yes (.cond (.ask 5) .no (.cond (.ask 6) .no (.cond (.ask 7) .no (.cond (.ask 8) .yes .no))))) (.cond (.ask 4) .no (.cond (.ask 5) .no (.cond (.ask 6) .no (.cond (.ask 7) .yes (.cond (.ask 8) .yes .no)))))))
  | 3 => (.cond (.ask 0) (.cond (.ask 14) (.ask 15) .no) (.cond (.ask 11) (.cond (.ask 4) .yes .no) .no))
  | 4 => (.cond (.ask 0) (.cond (.ask 16) (.cond (.ask 17) .no .yes) .no) (.cond (.ask 4) .no (.cond (.ask 5) .no (.cond (.ask 6) .no (.cond (.ask 7) .no (.cond (.ask 8) .yes .no))))))
  | 5 => (.cond (.ask 0) (.cond (.ask 11) (.cond (.ask 18) .yes (.cond (.ask 19) .no .yes)) .no) (.cond (.ask 20) (.cond (.ask 11) (.cond (.ask 4) .yes (.cond (.ask 5) .no (.cond (.ask 6) .no (.cond (.ask 7) .no (.cond (.ask 8) .yes .no))))) (.cond (.ask 4) .no (.cond (.ask 5) .no (.cond (.ask 6) .no (.cond (.ask 7) .yes (.cond (.ask 8) .yes .no)))))) (.cond (.ask 11) (.cond (.ask 4) .no (.cond (.ask 5) .no (.cond (.ask 6) .no (.cond (.ask 7) .no (.cond (.ask 8) .yes .no))))) (.cond (.ask 4) .no (.cond (.ask 5) .no (.cond (.ask 6) .no (.cond (.ask 7) .yes (.cond (.ask 8) .yes .no))))))))
  | 6 => (.cond (.ask 0) (.cond (.ask 19) (.cond (.ask 18) .yes (.cond (.ask 11) .no .yes)) .no) (.cond (.ask 20) (.cond (.ask 11) (.cond (.ask 4) .yes .no) .no) .no))
  | 7 => (.cond (.ask 0) (.cond (.ask 21) (.cond (.ask 22) .no .yes) .no) (.cond (.ask 11) (.cond (.ask 4) .no (.cond (.ask 5) .no (.cond (.ask 6) .no (.cond (.ask 7) .no (.cond (.ask 8) .yes .no))))) (.cond (.ask 5) .yes (.cond (.ask 6) .no (.cond (.ask 7) .yes (.cond (.ask 8) .yes .no))))))
  | 8 => (.cond (.ask 0) (.cond (.ask 4) (.cond (.ask 23) .yes (.cond (.ask 24) .no .yes)) .no) (.cond (.ask 20) (.cond (.ask 4) .yes .no) (.cond (.ask 11) .no (.cond (.ask 4) .yes .no))))
  | 9 => (.cond (.ask 0) (.cond (.ask 25) (.cond (.ask 26) .no .yes) .no) (.cond (.ask 11) (.cond (.ask 4) .no (.cond (.ask 27) .no .yes)) (.cond (.ask 4) (.cond (.ask 5) .yes (.cond (.ask 6) .no (.cond (.ask 7) .yes (.cond (.ask 8) .yes .no)))) (.cond (.ask 27) .no .yes))))
  | _ => .no
private theorem atom0 (x : V) : flags atoms x 0=A.value x (.le ⟨1,0,0,0,-1⟩ (0)) := by
  change ((atoms[0]?).getD _).value x = _
  rw [←fastAtom_ok]
  rfl
private theorem atom1 (x : V) : flags atoms x 1=A.value x (.le ⟨1,0,0,0,-1⟩ (-1)) := by
  change ((atoms[1]?).getD _).value x = _
  rw [←fastAtom_ok]
  rfl
private theorem atom2 (x : V) : flags atoms x 2=A.value x (.le ⟨1,0,0,-1,0⟩ (0)) := by
  change ((atoms[2]?).getD _).value x = _
  rw [←fastAtom_ok]
  rfl
private theorem atom3 (x : V) : flags atoms x 3=A.value x (.le ⟨1,0,0,-1,0⟩ (-1)) := by
  change ((atoms[3]?).getD _).value x = _
  rw [←fastAtom_ok]
  rfl
private theorem atom4 (x : V) : flags atoms x 4=A.value x (.le ⟨1,0,-1,0,0⟩ (0)) := by
  change ((atoms[4]?).getD _).value x = _
  rw [←fastAtom_ok]
  rfl
private theorem atom5 (x : V) : flags atoms x 5=A.value x (.le ⟨1,0,-1,0,0⟩ (-1)) := by
  change ((atoms[5]?).getD _).value x = _
  rw [←fastAtom_ok]
  rfl
private theorem atom6 (x : V) : flags atoms x 6=A.value x (.par ⟨0,1,1,1,0⟩) := by
  change ((atoms[6]?).getD _).value x = _
  rw [←fastAtom_ok]
  rfl
private theorem atom7 (x : V) : flags atoms x 7=A.value x (.le ⟨0,1,1,-1,0⟩ (-1)) := by
  change ((atoms[7]?).getD _).value x = _
  rw [←fastAtom_ok]
  rfl
private theorem atom8 (x : V) : flags atoms x 8=A.value x (.le ⟨0,1,1,-1,0⟩ (0)) := by
  change ((atoms[8]?).getD _).value x = _
  rw [←fastAtom_ok]
  rfl
private theorem atom9 (x : V) : flags atoms x 9=A.value x (.le ⟨0,1,1,-1,0⟩ (-2)) := by
  change ((atoms[9]?).getD _).value x = _
  rw [←fastAtom_ok]
  rfl
private theorem atom10 (x : V) : flags atoms x 10=A.value x (.le ⟨0,0,0,1,-1⟩ (-1)) := by
  change ((atoms[10]?).getD _).value x = _
  rw [←fastAtom_ok]
  rfl
private theorem atom11 (x : V) : flags atoms x 11=A.value x (.le ⟨0,0,0,1,-1⟩ (0)) := by
  change ((atoms[11]?).getD _).value x = _
  rw [←fastAtom_ok]
  rfl
private theorem atom12 (x : V) : flags atoms x 12=A.value x (.le ⟨0,1,0,0,0⟩ (-1)) := by
  change ((atoms[12]?).getD _).value x = _
  rw [←fastAtom_ok]
  rfl
private theorem atom13 (x : V) : flags atoms x 13=A.value x (.le ⟨0,1,0,0,0⟩ (0)) := by
  change ((atoms[13]?).getD _).value x = _
  rw [←fastAtom_ok]
  rfl
private theorem atom14 (x : V) : flags atoms x 14=A.value x (.le ⟨0,0,1,0,-1⟩ (0)) := by
  change ((atoms[14]?).getD _).value x = _
  rw [←fastAtom_ok]
  rfl
private theorem atom15 (x : V) : flags atoms x 15=A.value x (.le ⟨0,0,1,-1,0⟩ (0)) := by
  change ((atoms[15]?).getD _).value x = _
  rw [←fastAtom_ok]
  rfl
private theorem atom16 (x : V) : flags atoms x 16=A.value x (.le ⟨0,0,1,-1,0⟩ (-1)) := by
  change ((atoms[16]?).getD _).value x = _
  rw [←fastAtom_ok]
  rfl
private theorem atom17 (x : V) : flags atoms x 17=A.value x (.le ⟨0,0,1,0,-1⟩ (-1)) := by
  change ((atoms[17]?).getD _).value x = _
  rw [←fastAtom_ok]
  rfl
private theorem atom18 (x : V) : flags atoms x 18=A.value x (.le ⟨0,0,1,0,-1⟩ (1)) := by
  change ((atoms[18]?).getD _).value x = _
  rw [←fastAtom_ok]
  rfl
private theorem atom19 (x : V) : flags atoms x 19=A.value x (.le ⟨0,0,1,-1,0⟩ (1)) := by
  change ((atoms[19]?).getD _).value x = _
  rw [←fastAtom_ok]
  rfl
private theorem atom20 (x : V) : flags atoms x 20=A.value x (.le ⟨0,0,1,0,0⟩ (-1)) := by
  change ((atoms[20]?).getD _).value x = _
  rw [←fastAtom_ok]
  rfl
private theorem atom21 (x : V) : flags atoms x 21=A.value x (.le ⟨0,0,1,0,0⟩ (0)) := by
  change ((atoms[21]?).getD _).value x = _
  rw [←fastAtom_ok]
  rfl
private theorem atom22 (x : V) : flags atoms x 22=A.value x (.le ⟨0,1,-1,0,0⟩ (-1)) := by
  change ((atoms[22]?).getD _).value x = _
  rw [←fastAtom_ok]
  rfl
private theorem atom23 (x : V) : flags atoms x 23=A.value x (.le ⟨0,1,-1,0,0⟩ (0)) := by
  change ((atoms[23]?).getD _).value x = _
  rw [←fastAtom_ok]
  rfl
private theorem atom24 (x : V) : flags atoms x 24=A.value x (.le ⟨0,0,0,1,-1⟩ (1)) := by
  change ((atoms[24]?).getD _).value x = _
  rw [←fastAtom_ok]
  rfl
private theorem atom25 (x : V) : flags atoms x 25=A.value x (.le ⟨0,0,1,-1,0⟩ (-2)) := by
  change ((atoms[25]?).getD _).value x = _
  rw [←fastAtom_ok]
  rfl
private theorem atom26 (x : V) : flags atoms x 26=A.value x (.le ⟨0,0,0,1,0⟩ (-1)) := by
  change ((atoms[26]?).getD _).value x = _
  rw [←fastAtom_ok]
  rfl
private theorem atom27 (x : V) : flags atoms x 27=A.value x (.le ⟨0,0,0,1,0⟩ (0)) := by
  change ((atoms[27]?).getD _).value x = _
  rw [←fastAtom_ok]
  rfl
private theorem atom28 (x : V) : flags atoms x 28=A.value x (.le ⟨0,0,0,1,-1⟩ (-2)) := by
  change ((atoms[28]?).getD _).value x = _
  rw [←fastAtom_ok]
  rfl
private theorem atom29 (x : V) : flags atoms x 29=A.value x (.le ⟨0,0,1,0,-1⟩ (-2)) := by
  change ((atoms[29]?).getD _).value x = _
  rw [←fastAtom_ok]
  rfl
private theorem leaf0 (x : V) : (conditionsTree 0).eval (flags atoms x)=1 ↔ conditions x 0 := by
  simp only [conditionsTree, Tree.eval, atom12,atom13, conditions, A.value, V.dot]
  split_ifs <;> simp_all <;> omega
private theorem leaf1 (x : V) : (conditionsTree 1).eval (flags atoms x)=1 ↔ conditions x 1 := by
  simp only [conditionsTree, Tree.eval, atom4,atom5, conditions, A.value, V.dot]
  split_ifs <;> simp_all <;> omega
private theorem leaf2 (x : V) : (conditionsTree 2).eval (flags atoms x)=1 ↔ conditions x 2 := by
  simp only [conditionsTree, Tree.eval, atom2,atom3, conditions, A.value, V.dot]
  split_ifs <;> simp_all <;> omega
private theorem leaf3 (x : V) : (conditionsTree 3).eval (flags atoms x)=1 ↔ conditions x 3 := by
  simp only [conditionsTree, Tree.eval, atom0,atom1, conditions, A.value, V.dot]
  split_ifs <;> simp_all <;> omega
private theorem leaf4 (x : V) : (conditionsTree 4).eval (flags atoms x)=1 ↔ conditions x 4 := by
  simp only [conditionsTree, Tree.eval, atom10,atom11, conditions, A.value, V.dot]
  split_ifs <;> simp_all <;> omega
private theorem leaf5 (x : V) : (conditionsTree 5).eval (flags atoms x)=1 ↔ conditions x 5 := by
  simp only [conditionsTree, Tree.eval, atom9, conditions, A.value, V.dot]
  split_ifs <;> simp_all <;> omega
private theorem leaf6 (x : V) : (conditionsTree 6).eval (flags atoms x)=1 ↔ conditions x 6 := by
  simp only [conditionsTree, Tree.eval, atom7,atom9, conditions, A.value, V.dot]
  split_ifs <;> simp_all <;> omega
private theorem leaf7 (x : V) : (conditionsTree 7).eval (flags atoms x)=1 ↔ conditions x 7 := by
  simp only [conditionsTree, Tree.eval, atom7,atom8, conditions, A.value, V.dot]
  split_ifs <;> simp_all <;> omega
private theorem leaf8 (x : V) : (conditionsTree 8).eval (flags atoms x)=1 ↔ conditions x 8 := by
  simp only [conditionsTree, Tree.eval, atom6, conditions, A.value, V.dot]
  split_ifs <;> simp_all <;> omega
private theorem leaf9 (x : V) : (conditionsTree 9).eval (flags atoms x)=1 ↔ conditions x 9 := by
  simp only [conditionsTree, Tree.eval, atom15, conditions, A.value, V.dot]
  split_ifs <;> simp_all <;> omega
private theorem leaf10 (x : V) : (conditionsTree 10).eval (flags atoms x)=1 ↔ conditions x 10 := by
  simp only [conditionsTree, Tree.eval, atom14, conditions, A.value, V.dot]
  split_ifs <;> simp_all <;> omega
private theorem leaf11 (x : V) : (conditionsTree 11).eval (flags atoms x)=1 ↔ conditions x 11 := by
  simp only [conditionsTree, Tree.eval, atom15,atom16, conditions, A.value, V.dot]
  split_ifs <;> simp_all <;> omega
private theorem leaf12 (x : V) : (conditionsTree 12).eval (flags atoms x)=1 ↔ conditions x 12 := by
  simp only [conditionsTree, Tree.eval, atom16, conditions, A.value, V.dot]
  split_ifs <;> simp_all <;> omega
private theorem leaf13 (x : V) : (conditionsTree 13).eval (flags atoms x)=1 ↔ conditions x 13 := by
  simp only [conditionsTree, Tree.eval, atom11, conditions, A.value, V.dot]
  split_ifs <;> simp_all <;> omega
private theorem leaf14 (x : V) : (conditionsTree 14).eval (flags atoms x)=1 ↔ conditions x 14 := by
  simp only [conditionsTree, Tree.eval, atom17, conditions, A.value, V.dot]
  split_ifs <;> simp_all <;> omega
private theorem leaf15 (x : V) : (conditionsTree 15).eval (flags atoms x)=1 ↔ conditions x 15 := by
  simp only [conditionsTree, Tree.eval, atom10, conditions, A.value, V.dot]
  split_ifs <;> simp_all <;> omega
private theorem leaf16 (x : V) : (conditionsTree 16).eval (flags atoms x)=1 ↔ conditions x 16 := by
  simp only [conditionsTree, Tree.eval, atom19, conditions, A.value, V.dot]
  split_ifs <;> simp_all <;> omega
private theorem leaf17 (x : V) : (conditionsTree 17).eval (flags atoms x)=1 ↔ conditions x 17 := by
  simp only [conditionsTree, Tree.eval, atom14,atom18, conditions, A.value, V.dot]
  split_ifs <;> simp_all <;> omega
private theorem leaf18 (x : V) : (conditionsTree 18).eval (flags atoms x)=1 ↔ conditions x 18 := by
  simp only [conditionsTree, Tree.eval, atom20,atom21, conditions, A.value, V.dot]
  split_ifs <;> simp_all <;> omega
private theorem leaf19 (x : V) : (conditionsTree 19).eval (flags atoms x)=1 ↔ conditions x 19 := by
  simp only [conditionsTree, Tree.eval, atom14,atom17, conditions, A.value, V.dot]
  split_ifs <;> simp_all <;> omega
private theorem leaf20 (x : V) : (conditionsTree 20).eval (flags atoms x)=1 ↔ conditions x 20 := by
  simp only [conditionsTree, Tree.eval, atom22,atom23, conditions, A.value, V.dot]
  split_ifs <;> simp_all <;> omega
private theorem leaf21 (x : V) : (conditionsTree 21).eval (flags atoms x)=1 ↔ conditions x 21 := by
  simp only [conditionsTree, Tree.eval, atom25, conditions, A.value, V.dot]
  split_ifs <;> simp_all <;> omega
private theorem leaf22 (x : V) : (conditionsTree 22).eval (flags atoms x)=1 ↔ conditions x 22 := by
  simp only [conditionsTree, Tree.eval, atom11,atom24, conditions, A.value, V.dot]
  split_ifs <;> simp_all <;> omega
private theorem leaf23 (x : V) : (conditionsTree 23).eval (flags atoms x)=1 ↔ conditions x 23 := by
  simp only [conditionsTree, Tree.eval, atom26,atom27, conditions, A.value, V.dot]
  split_ifs <;> simp_all <;> omega
private theorem leaf24 (x : V) : (conditionsTree 24).eval (flags atoms x)=1 ↔ conditions x 24 := by
  simp only [conditionsTree, Tree.eval, atom15,atom16, conditions, A.value, V.dot]
  split_ifs <;> simp_all <;> omega
private theorem leaf25 (x : V) : (conditionsTree 25).eval (flags atoms x)=1 ↔ conditions x 25 := by
  simp only [conditionsTree, Tree.eval, atom29, conditions, A.value, V.dot]
  split_ifs <;> simp_all <;> omega
private theorem leaf26 (x : V) : (conditionsTree 26).eval (flags atoms x)=1 ↔ conditions x 26 := by
  simp only [conditionsTree, Tree.eval, atom10,atom28, conditions, A.value, V.dot]
  split_ifs <;> simp_all <;> omega
private theorem leaf27 (x : V) : (conditionsTree 27).eval (flags atoms x)=1 ↔ conditions x 27 := by
  simp only [conditionsTree, Tree.eval, atom10,atom28, conditions, A.value, V.dot]
  split_ifs <;> simp_all <;> omega
theorem condition_link (x : V) (i : Nat) : (conditionsTree i).eval (flags atoms x)=1 ↔ conditions x i := by
  by_cases hi : i<28
  · interval_cases i
    · exact leaf0 x
    · exact leaf1 x
    · exact leaf2 x
    · exact leaf3 x
    · exact leaf4 x
    · exact leaf5 x
    · exact leaf6 x
    · exact leaf7 x
    · exact leaf8 x
    · exact leaf9 x
    · exact leaf10 x
    · exact leaf11 x
    · exact leaf12 x
    · exact leaf13 x
    · exact leaf14 x
    · exact leaf15 x
    · exact leaf16 x
    · exact leaf17 x
    · exact leaf18 x
    · exact leaf19 x
    · exact leaf20 x
    · exact leaf21 x
    · exact leaf22 x
    · exact leaf23 x
    · exact leaf24 x
    · exact leaf25 x
    · exact leaf26 x
    · exact leaf27 x
  · obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (show 28≤ i by omega)
    subst i
    simp [Nat.add_comm 28 u,conditionsTree,conditions,Tree.eval]
def model (i : Nat) := (codes i).build conditionsTree (.leaf 1) (.leaf 0)
private theorem matches0 : model 0=fastTree depth (fastRoot 2 0) := by decide +kernel
private theorem source0 (x : V) : (codes 0).den (conditions x) ↔ B2P0 x.a x.b x.c x.d x.e := by
  classical
  simp only [codes,Exp.den,conditions,B2P0]
  try simp only [sub_eq_add_neg,add_assoc,add_comm,add_left_comm]
  split_ifs <;> simp_all <;> omega
private theorem matches1 : model 1=fastTree depth (fastRoot 2 1) := by decide +kernel
private theorem source1 (x : V) : (codes 1).den (conditions x) ↔ B2P1 x.a x.b x.c x.d x.e := by
  classical
  simp only [codes,Exp.den,conditions,B2P1]
  try simp only [sub_eq_add_neg,add_assoc,add_comm,add_left_comm]
  split_ifs <;> simp_all <;> omega
private theorem matches2 : model 2=fastTree depth (fastRoot 2 2) := by decide +kernel
private theorem source2 (x : V) : (codes 2).den (conditions x) ↔ B2P2 x.a x.b x.c x.d x.e := by
  classical
  simp only [codes,Exp.den,conditions,B2P2]
  try simp only [sub_eq_add_neg,add_assoc,add_comm,add_left_comm]
  split_ifs <;> simp_all <;> omega
private theorem matches3 : model 3=fastTree depth (fastRoot 2 3) := by decide +kernel
private theorem source3 (x : V) : (codes 3).den (conditions x) ↔ B2P3 x.a x.b x.c x.d x.e := by
  classical
  simp only [codes,Exp.den,conditions,B2P3]
  try simp only [sub_eq_add_neg,add_assoc,add_comm,add_left_comm]
  split_ifs <;> simp_all <;> omega
private theorem matches4 : model 4=fastTree depth (fastRoot 2 4) := by decide +kernel
private theorem source4 (x : V) : (codes 4).den (conditions x) ↔ B2P4 x.a x.b x.c x.d x.e := by
  classical
  simp only [codes,Exp.den,conditions,B2P4]
  try simp only [sub_eq_add_neg,add_assoc,add_comm,add_left_comm]
  split_ifs <;> simp_all <;> omega
private theorem matches5 : model 5=fastTree depth (fastRoot 2 5) := by decide +kernel
private theorem source5 (x : V) : (codes 5).den (conditions x) ↔ B2P5 x.a x.b x.c x.d x.e := by
  classical
  simp only [codes,Exp.den,conditions,B2P5]
  try simp only [sub_eq_add_neg,add_assoc,add_comm,add_left_comm]
  split_ifs <;> simp_all <;> omega
private theorem matches6 : model 6=fastTree depth (fastRoot 2 6) := by decide +kernel
private theorem source6 (x : V) : (codes 6).den (conditions x) ↔ B2P6 x.a x.b x.c x.d x.e := by
  classical
  simp only [codes,Exp.den,conditions,B2P6]
  try simp only [sub_eq_add_neg,add_assoc,add_comm,add_left_comm]
  split_ifs <;> simp_all <;> omega
private theorem matches7 : model 7=fastTree depth (fastRoot 2 7) := by decide +kernel
private theorem source7 (x : V) : (codes 7).den (conditions x) ↔ B2P7 x.a x.b x.c x.d x.e := by
  classical
  simp only [codes,Exp.den,conditions,B2P7]
  try simp only [sub_eq_add_neg,add_assoc,add_comm,add_left_comm]
  split_ifs <;> simp_all <;> omega
private theorem matches8 : model 8=fastTree depth (fastRoot 2 8) := by decide +kernel
private theorem source8 (x : V) : (codes 8).den (conditions x) ↔ B2P8 x.a x.b x.c x.d x.e := by
  classical
  simp only [codes,Exp.den,conditions,B2P8]
  try simp only [sub_eq_add_neg,add_assoc,add_comm,add_left_comm]
  split_ifs <;> simp_all <;> omega
private theorem matches9 : model 9=fastTree depth (fastRoot 2 9) := by decide +kernel
private theorem source9 (x : V) : (codes 9).den (conditions x) ↔ B2P9 x.a x.b x.c x.d x.e := by
  classical
  simp only [codes,Exp.den,conditions,B2P9]
  try simp only [sub_eq_add_neg,add_assoc,add_comm,add_left_comm]
  split_ifs <;> simp_all <;> omega
private theorem denote (i : Nat) (x : V) (link : model i=fastTree depth (fastRoot 2 i)) :
    classify 2 i x=true ↔ (codes i).den (conditions x) := by
  classical
  rw [classify_iff,tree,←fastRoot_ok,←fastTree_ok]
  change (fastTree depth (fastRoot 2 i)).eval (flags atoms x)=1 ↔ _
  rw [←link]
  simpa [model,Tree.eval] using (codes i).build_ok (flags atoms x) conditionsTree (conditions x) (condition_link x) (.leaf 1) (.leaf 0)
theorem correct0 (x : V) : classify 2 0 x=true ↔ B2P0 x.a x.b x.c x.d x.e := (denote 0 x matches0).trans (source0 x)
theorem correct1 (x : V) : classify 2 1 x=true ↔ B2P1 x.a x.b x.c x.d x.e := (denote 1 x matches1).trans (source1 x)
theorem correct2 (x : V) : classify 2 2 x=true ↔ B2P2 x.a x.b x.c x.d x.e := (denote 2 x matches2).trans (source2 x)
theorem correct3 (x : V) : classify 2 3 x=true ↔ B2P3 x.a x.b x.c x.d x.e := (denote 3 x matches3).trans (source3 x)
theorem correct4 (x : V) : classify 2 4 x=true ↔ B2P4 x.a x.b x.c x.d x.e := (denote 4 x matches4).trans (source4 x)
theorem correct5 (x : V) : classify 2 5 x=true ↔ B2P5 x.a x.b x.c x.d x.e := (denote 5 x matches5).trans (source5 x)
theorem correct6 (x : V) : classify 2 6 x=true ↔ B2P6 x.a x.b x.c x.d x.e := (denote 6 x matches6).trans (source6 x)
theorem correct7 (x : V) : classify 2 7 x=true ↔ B2P7 x.a x.b x.c x.d x.e := (denote 7 x matches7).trans (source7 x)
theorem correct8 (x : V) : classify 2 8 x=true ↔ B2P8 x.a x.b x.c x.d x.e := (denote 8 x matches8).trans (source8 x)
theorem correct9 (x : V) : classify 2 9 x=true ↔ B2P9 x.a x.b x.c x.d x.e := (denote 9 x matches9).trans (source9 x)
end K4TwoBridge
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

/- Integer form of the ordinary rule. For concrete placements and an equality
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
end OMA.A347637.Blocks.Oracle
end

section
open OMA.S_oeis_a347637
namespace OMA.A347637.Blocks.Oracle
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
section
open OMA.S_oeis_a347637 K4Guard K4Linear
namespace OMA.A347637.Blocks.Oracle.Wire
abbrev Edge := Fin 4 × Fin 4
def counts (b : Position) : Counts := ⟨b 0,b 1,b 2,b 3⟩
def point (k : Nat) (x : IPosition) : V := ⟨k,x 0,x 1,x 2,x 3⟩
def post (b : Position) (first : Fin 4 → Fin 4) (e : Edge) : Position :=
  transfer b e.1 e.2 ∘ Equiv.swap e.1 (first e.1)
def samplePoints (k : Nat) (x : IPosition) (reps : List (Fin 4)) : List V :=
  point k x :: reps.map (fun j => point k (decI x j))
def label (cs : List Counts) (reps : List (Fin 4)) (b : Position) (f : Fin 4 → Fin 4) (e : Edge) : Nat × Nat :=
  (reps.idxOf (f e.1)+1,cs.idxOf (counts (post b f e)))
def validEdge (cs : List Counts) (reps : List (Fin 4)) (b : Position) (f : Fin 4 → Fin 4) (e : Edge) : Bool :=
  decide (reps[reps.idxOf (f e.1)]?=some (f e.1) ∧ cs[cs.idxOf (counts (post b f e))]?=some (counts (post b f e)))
def covers (xs ys : List (Nat × Nat)) : Bool := xs.all fun p => decide (p∈ys)
def rowOK (cs : List Counts) (reps : List (Fin 4)) (tab : List (List (Nat × Nat)))
    (b : Position) (f : Fin 4 → Fin 4) (i : Nat) : Bool :=
  let es := tab[i]?.getD []
  let phys := edges b
  let expected := phys.map (label cs reps b f)
  decide (cs[i]?=some (counts b) ∧ tab[i]?=some es) &&
    (phys.all (validEdge cs reps b f) && (covers es expected && covers expected es))
def represents (cs : List Counts) (M : V → Nat) : Prop :=
  ∀ i q, cs[i]?=some q → ∀ (k : Nat) (x : IPosition),
    selected q k (x 0) (x 1) (x 2) (x 3) ↔ (M (point k x)).testBit i=true
theorem physicalLawTail {M : V → Nat} {cs : List Counts} (hm : represents cs M) {reps : List (Fin 4)}
    {tab : List (List (Nat × Nat))} {b : Position} {f : Fin 4 → Fin 4} {i k : Nat} {x : IPosition}
    (tail : List Nat) (ok : rowOK cs reps tab b f i=true)
    (law : maskLaw tab (((samplePoints k x reps).map M)++tail)=true) : rawOrd k b f x := by
  let es := tab[i]?.getD []
  let vs := (samplePoints k x reps).map M ++ tail
  let phys := edges b
  let enc := label cs reps b f
  obtain ⟨hps,hrest⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨hq,htab⟩ := of_decide_eq_true hps
  obtain ⟨hvalid,hmoves⟩ := Bool.and_eq_true_iff.mp hrest
  obtain ⟨hleft,hright⟩ := Bool.and_eq_true_iff.mp hmoves
  have hroot : read k b x ↔ getBit vs 0 i=true := hm i (counts b) hq k x
  have hh := atBit law i es (List.mk_mem_zipIdx_iff_getElem?.mpr htab)
  have one (e : Edge) (he : e∈phys) :
      read k (post b f e) (decI x (f e.1)) ↔ getBit vs (enc e).1 (enc e).2=true := by
    have ha := List.all_eq_true.mp hvalid e he
    obtain ⟨hpos,hcount⟩ := of_decide_eq_true ha
    have out := hm _ _ hcount k (decI x (f e.1))
    have hlen : reps.idxOf (f e.1)+1<((samplePoints k x reps).map M).length := by
      have hs := (List.getElem?_eq_some_iff.mp hpos).1
      simpa [samplePoints] using Nat.succ_lt_succ hs
    dsimp only [getBit,vs,enc,label]
    rw [List.getElem?_append_left hlen]
    simp only [samplePoints,List.map_cons,List.getElem?_cons_succ,List.getElem?_map]
    rw [hpos]
    exact out
  unfold rawOrd
  rw [allCases_iff]
  apply hroot.trans (hh.trans ?_)
  constructor
  · intro h e he hres
    have hmap : enc e ∈ phys.map enc := List.mem_map.mpr ⟨e,he,rfl⟩
    have hout := of_decide_eq_true (List.all_eq_true.mp hright (enc e) hmap)
    exact h _ hout ((one e he).mp hres)
  · intro h edge he hv
    have hmap := of_decide_eq_true (List.all_eq_true.mp hleft edge he)
    obtain ⟨e,hep,rfl⟩ := List.mem_map.mp hmap
    exact h e hep ((one e hep).mpr hv)
theorem physicalLaw {M : V → Nat} {cs : List Counts} (hm : represents cs M) {reps : List (Fin 4)}
    {tab : List (List (Nat × Nat))} {b : Position} {f : Fin 4 → Fin 4} {i k : Nat} {x : IPosition}
    (ok : rowOK cs reps tab b f i=true)
    (law : maskLaw tab ((samplePoints k x reps).map M)=true) : rawOrd k b f x :=
  physicalLawTail hm [] ok (by simpa using law)
end OMA.A347637.Blocks.Oracle.Wire
end
end

section
section
open OMA.S_oeis_a347637 K4Linear K4Guard
namespace OMA.A347637.Blocks.Oracle.Wire
def scalarRepresents (cs : List Counts) (C : Nat → V → Bool) : Prop :=
  ∀ i q, cs[i]?=some q → ∀ (k : Nat) (x : IPosition),
    selected q k (x 0) (x 1) (x 2) (x 3) ↔ C i (point k x)=true
def countRank (q : Counts) : Nat := (q.q1+q.q2+q.q3+2).choose 3 + (q.q2+q.q3+1).choose 2 + q.q3
def rankOK (cs : List Counts) : Bool := cs.zipIdx.all fun (q,i) => decide (countRank q=i)
theorem readsRank {C : Nat → V → Bool} {cs : List Counts} (hm : scalarRepresents cs C)
    (hr : rankOK cs=true) (k : Nat) (b : Position) (hb : counts b∈cs) (x : IPosition) :
    read k b x ↔ C (countRank (counts b)) (point k x)=true := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hb
  have ht := List.all_eq_true.mp hr (counts b,i) (List.mk_mem_zipIdx_iff_getElem?.mpr hi)
  have eq : countRank (counts b)=i := of_decide_eq_true ht
  rw [eq]
  exact hm i _ hi k x
end OMA.A347637.Blocks.Oracle.Wire
end
end

section
open OMA.S_oeis_a347637 OMA.A347637.Blocks OMA.A347637.Blocks.Oracle
namespace B2Data
def counts2 : List Counts := [⟨2,0,0,0⟩,⟨1,1,0,0⟩,⟨1,0,1,0⟩,⟨1,0,0,1⟩,⟨0,2,0,0⟩,⟨0,1,1,0⟩,⟨0,1,0,1⟩,⟨0,0,2,0⟩,⟨0,0,1,1⟩,⟨0,0,0,2⟩]
theorem rank_ok : Wire.rankOK counts2=true := by decide +kernel
theorem mem_of_sum (q : Counts) (hs : q.q0+q.q1+q.q2+q.q3=2) : q∈counts2 := by
  obtain ⟨a,b,c,d⟩ := q
  change a+b+c+d=2 at hs
  have h : ∀ a b c d : Fin 3, (a : Nat)+b+c+d=2 → (⟨a,b,c,d⟩ : Counts)∈counts2 := by decide +kernel
  exact h ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ ⟨d,by omega⟩ hs
set_option maxHeartbeats 1600000 in
theorem represents : Wire.scalarRepresents counts2 (K4Atlas.classify 2) := by
  intro i q hh k x
  obtain ⟨hi,hq⟩ := List.getElem?_eq_some_iff.mp hh
  have hb : i<10 := hi
  subst q
  interval_cases i
  · exact (K4TwoBridge.correct0 ⟨k,x 0,x 1,x 2,x 3⟩).symm
  · exact (K4TwoBridge.correct1 ⟨k,x 0,x 1,x 2,x 3⟩).symm
  · exact (K4TwoBridge.correct2 ⟨k,x 0,x 1,x 2,x 3⟩).symm
  · exact (K4TwoBridge.correct3 ⟨k,x 0,x 1,x 2,x 3⟩).symm
  · exact (K4TwoBridge.correct4 ⟨k,x 0,x 1,x 2,x 3⟩).symm
  · exact (K4TwoBridge.correct5 ⟨k,x 0,x 1,x 2,x 3⟩).symm
  · exact (K4TwoBridge.correct6 ⟨k,x 0,x 1,x 2,x 3⟩).symm
  · exact (K4TwoBridge.correct7 ⟨k,x 0,x 1,x 2,x 3⟩).symm
  · exact (K4TwoBridge.correct8 ⟨k,x 0,x 1,x 2,x 3⟩).symm
  · exact (K4TwoBridge.correct9 ⟨k,x 0,x 1,x 2,x 3⟩).symm
theorem read_of_sum (k : Nat) (b r : Position) (hs : b 0+b 1+b 2+b 3=2) :
    read k b (integers r) ↔ K4Atlas.classify 2 ((b 1+b 2+b 3+2).choose 3 + (b 2+b 3+1).choose 2 + b 3)
      ⟨k,r 0,r 1,r 2,r 3⟩=true :=
  Wire.readsRank represents rank_ok k b (mem_of_sum _ hs) (integers r)
theorem verdict_of_sum (k : Nat) (b r : Position) (hs : b 0+b 1+b 2+b 3=2) :
    verdict k b r ↔ K4Atlas.classify 2 ((b 1+b 2+b 3+2).choose 3 + (b 2+b 3+1).choose 2 + b 3)
      ⟨k,r 0,r 1,r 2,r 3⟩=true := by
  have hb : 2≤∑ i,b i := by rw [Fin.sum_univ_four]; omega
  exact (read_eq_verdict k r hb).trans (read_of_sum k b r hs)
end B2Data
end

section
open OMA.S_oeis_a347637

namespace OMA.A347637.Blocks.Oracle

def baseLaw (k T : ℕ) (q : Counts) : Prop :=
  ∀ r, ordered r → (∀ i,r i≤ k) → (∑ i,board k q.position r i)≤ T → direct q.position r →
    (nextWins k (board k q.position r)=false ↔ verdict k q.position r)

theorem layer_of_laws {k T : ℕ} {q : Counts}
    (base : baseLaw k T q) (laws : AllCases (law k T q) patterns) :
    Layer k T (verdict k) direct q.position := by
  refine ⟨base,?_,?_⟩
  · intro r ho cap hT hd hz
    obtain ⟨j,hj,_⟩ := (show ∃ i,0< q.position i ∧ r i=0 from hz)
    have hocc : ∃ i,0< q.position i := ⟨j,hj⟩
    have hzero := least_zero ho hz
    have hhas := (hasZero_iff ho hocc).mpr hz
    have hh : 3≤∑ i,q.position i := by
      have hmin : r 0=0 := by have := first_le ho (least q.position); omega
      unfold direct at hd
      omega
    have h := concrete_of_law r ho cap hT hd laws
    rw [rawCase,if_pos hhas] at h
    exact ⟨least q.position,least_pos q.position hocc,hzero,normalize_of_raw hh (least_pos q.position hocc) h⟩
  · intro r ho cap hT hd hp
    have hb : 2≤∑ i,q.position i := by unfold direct at hd; omega
    have hocc : ∃ i,0< q.position i := by
      by_contra! hh
      have he (i : Fin 4) : q.position i=0 := by have := hh i; omega
      simp [he] at hb
    have hhas : hasZero q.position (pattern r) ≠ true := by
      intro h
      obtain ⟨i,hi,hr⟩ := (hasZero_iff ho hocc).mp h
      have := hp i hi
      omega
    have h := concrete_of_law r ho cap hT hd laws
    rw [rawCase,if_neg hhas,pattern_firsts r ho] at h
    exact ordinary_of_raw hb hp h

theorem allCases_of_laws {k B T : ℕ} (base : ∀ q,baseLaw k T q)
    (certs : AllCases (fun q => AllCases (law k T q) patterns) (placements B)) :
    ∀ b r, ordered r → (∑ i,b i)≤ B → (∀ i,r i≤ k) → (∑ i,board k b r i)≤ T →
      (nextWins k (board k b r)=false ↔ verdict k b r) := by
  apply of_placement_cases (verdict k) direct
  rw [allCases_iff] at certs ⊢
  intro q hq
  exact layer_of_laws (base q) (certs q hq)

end OMA.A347637.Blocks.Oracle
end

section
namespace OMA.A347637.Blocks.Oracle

def intRelation (e : Bool) (u v : ℤ) : Prop := if e then u=v else u< v

structure Inputs (k : ℕ) (q : Counts) (p : Pattern) (a b c d : ℕ) : Prop where
  k1 : (1 : ℤ) ≤ k
  a0 : (0 : ℤ) ≤ a
  a1 : p.zero=false → (1 : ℤ) ≤ a
  ab : (a : ℤ) ≤ b
  bc : (b : ℤ) ≤ c
  cd : (c : ℤ) ≤ d
  dk : (d : ℤ) ≤ k
  k9 : (9 : ℤ) ≤ k
  odd : (k : ℤ)%2=1
  five : q.q0+q.q1+q.q2+q.q3=5 → (a : ℤ)+b+c+d≤(k : ℤ)+9
  six : q.q0+q.q1+q.q2+q.q3=6 → (a : ℤ)+b+c+d≤9
  zero : if p.zero then (a : ℤ)=0 else (0 : ℤ)< a
  first : intRelation p.ab a b
  second : intRelation p.bc b c
  third : intRelation p.cd c d

private theorem relation_le {u v : ℕ} {e : Bool} (h : relation e u v) :
    (u : ℤ)≤ v ∧ intRelation e u v := by
  cases e <;> simp [relation,intRelation] at h ⊢ <;> omega

theorem makeInputs (k : ℕ) (q : Counts) (p : Pattern) (a b c d : ℕ)
    (hk : 9≤ k) (ho : k%2=1) (hg : fits p a b c d) (hd : d≤ k)
    (ht : k*(q.q0+q.q1+q.q2+q.q3)+(a+b+c+d) ≤ 6*k+9) : Inputs k q p a b c d := by
  rcases hg with ⟨h0,h1,h2,hz⟩
  obtain ⟨hab,u⟩ := relation_le h0
  obtain ⟨hbc,v⟩ := relation_le h1
  obtain ⟨hcd,w⟩ := relation_le h2
  have h5 (he : q.q0+q.q1+q.q2+q.q3=5) : (a :ℤ)+b+c+d≤(k:ℤ)+9 := by
    rw [he] at ht
    omega
  have h6 (he : q.q0+q.q1+q.q2+q.q3=6) : (a :ℤ)+b+c+d≤9 := by
    rw [he] at ht
    omega
  refine ⟨by omega,by omega,?_,hab,hbc,hcd,by omega,by omega,by omega,h5,h6,?_,u,v,w⟩
  · intro he
    simp [he] at hz
    omega
  · cases he : p.zero <;> simp [he] at hz ⊢ <;> omega

theorem law_of_inputs {k : ℕ} (q : Counts) (p : Pattern) (hk : 9≤ k) (hodd : k%2=1)
    (h : ∀ a b c d : ℕ, Inputs k q p a b c d →
      rawCase k q.position p (integers ![a,b,c,d])) : law k (6*k+9) q p := by
  unfold law
  split
  · intro a b c d hg hd ht
    exact h _ _ _ _ (makeInputs k q p a b c d hk hodd hg hd ht)
  · trivial

end OMA.A347637.Blocks.Oracle
end

section
section
open K4Wire K4Linear OMA.A347637.Blocks OMA.A347637.Blocks.Oracle
namespace B3Data
def cs : List Counts := [⟨3,0,0,0⟩,⟨2,1,0,0⟩,⟨2,0,1,0⟩,⟨2,0,0,1⟩,⟨1,2,0,0⟩,⟨1,1,1,0⟩,⟨1,1,0,1⟩,⟨1,0,2,0⟩,⟨1,0,1,1⟩,⟨1,0,0,2⟩,⟨0,3,0,0⟩,⟨0,2,1,0⟩,⟨0,2,0,1⟩,⟨0,1,2,0⟩,⟨0,1,1,1⟩,⟨0,1,0,2⟩,⟨0,0,3,0⟩,⟨0,0,2,1⟩,⟨0,0,1,2⟩,⟨0,0,0,3⟩]
theorem represents : Wire.represents cs root.eval := by
  intro i q h k x
  obtain ⟨hi,hsel⟩ := List.getElem?_eq_some_iff.mp h
  have bound : i<20 := hi
  subst q
  interval_cases i <;> rfl
end B3Data
end

section
open OMA.S_oeis_a347637 OMA.A347637.Blocks OMA.A347637.Blocks.Oracle K4Wire K4Guard K4Linear
namespace B3Data.Geometry
def gap (b : Bool) : Int := if b then 0 else 1
def base (p : Pattern) : Aff :=
  let a := gap p.ab
  let b := gap p.bc
  let c := gap p.cd
  ⟨⟨1,1,a,b,c⟩,⟨0,1,0,0,0⟩,⟨0,1,a,0,0⟩,⟨0,1,a,b,0⟩,⟨0,1,a,b,c⟩,
    ⟨1+a+b+c,1,1+a,1+a+b,1+a+b+c⟩⟩
def gaps (p : Pattern) (k : Nat) (x : IPosition) : V :=
  ⟨(k:Int)-x 3,x 0-1,if p.ab then 0 else x 1-x 0-1,if p.bc then 0 else x 2-x 1-1,if p.cd then 0 else x 3-x 2-1⟩
private theorem restored (p : Pattern) (k : Nat) (x : IPosition) (hp : 0< x 0) (ht : x 3≤ k)
    (ha : intRelation p.ab (x 0) (x 1)) (hb : intRelation p.bc (x 1) (x 2)) (hc : intRelation p.cd (x 2) (x 3)) :
    (gaps p k x).nn ∧ (base p).apply (gaps p k x)=Wire.point k x := by
  obtain ⟨a,b,c,z⟩ := p
  cases a <;> cases b <;> cases c <;> simp [intRelation] at ha hb hc <;>
    simp [gaps,base,gap,Aff.apply,V.dot,V.nn,Wire.point] <;> omega
def decMatrix (m : Aff) (j : Fin 4) : Aff :=
  {m with bias := ⟨m.bias.a,m.bias.b-(if j=0 then 1 else 0),m.bias.c-(if j=1 then 1 else 0),
    m.bias.d-(if j=2 then 1 else 0),m.bias.e-(if j=3 then 1 else 0)⟩}
private theorem dec_restore {m : Aff} {z : V} {k : Nat} {x : IPosition} (h : m.apply z=Wire.point k x) (i : Fin 4) :
    (decMatrix m i).apply z=Wire.point k (decI x i) := by
  have e := V.mk.inj h
  fin_cases i <;> simp [decMatrix,Aff.apply,Wire.point,decI] at e ⊢ <;> omega
def roles (p : Pattern) (reps : List (Fin 4)) : List (Classifier × Aff) :=
  (root,base p)::reps.map (fun i => (root,decMatrix (base p) i))
def specs (g : Group) := g.entries.map fun d => (d.raw,d.matrix)
theorem family {p : Pattern} {reps : List (Fin 4)} {g : Group} {tab : List (List (Nat×Nat))}
    (hp : p.zero=false) (hshape : specs g=roles p reps) (hl : ∀ {z : V}, z.nn → maskLaw tab (g.real z)=true)
    (hrows : cs.zipIdx.all (fun (q,i) => Wire.rowOK cs reps tab q.position (firsts p) i)=true)
    (k : Nat) (hk : 9≤ k) (ho : k%2=1) (q : Counts) (hq : q∈cs) :
    OMA.A347637.Blocks.Oracle.law k (6*k+9) q p := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hq
  have hv := List.all_eq_true.mp hrows (q,i) (List.mk_mem_zipIdx_iff_getElem?.mpr hi)
  apply law_of_inputs _ _ hk ho
  intro a b c d h
  let x := integers ![a,b,c,d]
  let z := gaps p k x
  have h0 : 0<(a:Int) := by simpa [hp] using h.zero
  obtain ⟨hn,he⟩ := restored p k x h0 h.dk h.first h.second h.third
  have hw := hl hn
  have hem : g.real z=(specs g).map (fun d => d.1.eval (d.2.apply z)) := by simp [Group.real,specs,List.map_map,Function.comp_def]
  change maskLaw tab (g.real z)=true at hw
  rw [hem,hshape] at hw
  have hdec (j : Fin 4) := dec_restore he j
  have hreal : maskLaw tab ((Wire.samplePoints k x reps).map root.eval)=true := by
    simpa [roles,Wire.samplePoints,List.map_map,Function.comp_def,z,he,hdec] using hw
  simpa only [rawCase,hasZero,hp,Bool.false_and,Bool.false_eq_true,if_false] using Wire.physicalLaw represents hv hreal
end B3Data.Geometry
end

section
open OMA.A347637.Blocks OMA.A347637.Blocks.Oracle K4Wire K4Linear
namespace B3Data.G0
private def pat : Pattern := ⟨false,false,false,false⟩
private def reps : List (Fin 4) := [0, 1, 2, 3]
private theorem layout : Geometry.specs group=Geometry.roles pat reps := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows_ok : B3Data.cs.zipIdx.all (fun (q,i) => Wire.rowOK B3Data.cs reps table q.position (firsts pat) i)=true := by decide +kernel
def smallFamily := @B3Data.Geometry.family pat reps group table rfl layout (@law) rows_ok
end B3Data.G0
end

section
open OMA.A347637.Blocks OMA.A347637.Blocks.Oracle K4Wire K4Linear
namespace B3Data.G1
private def pat : Pattern := ⟨false,false,true,false⟩
private def reps : List (Fin 4) := [0, 1, 2]
private theorem layout : Geometry.specs group=Geometry.roles pat reps := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows_ok : B3Data.cs.zipIdx.all (fun (q,i) => Wire.rowOK B3Data.cs reps table q.position (firsts pat) i)=true := by decide +kernel
def smallFamily := @B3Data.Geometry.family pat reps group table rfl layout (@law) rows_ok
end B3Data.G1
end

section
open OMA.A347637.Blocks OMA.A347637.Blocks.Oracle K4Wire K4Linear
namespace B3Data.G2
private def pat : Pattern := ⟨false,true,false,false⟩
private def reps : List (Fin 4) := [0, 1, 3]
private theorem layout : Geometry.specs group=Geometry.roles pat reps := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows_ok : B3Data.cs.zipIdx.all (fun (q,i) => Wire.rowOK B3Data.cs reps table q.position (firsts pat) i)=true := by decide +kernel
def smallFamily := @B3Data.Geometry.family pat reps group table rfl layout (@law) rows_ok
end B3Data.G2
end

section
open OMA.A347637.Blocks OMA.A347637.Blocks.Oracle K4Wire K4Linear
namespace B3Data.G3
private def pat : Pattern := ⟨false,true,true,false⟩
private def reps : List (Fin 4) := [0, 1]
private theorem layout : Geometry.specs group=Geometry.roles pat reps := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows_ok : B3Data.cs.zipIdx.all (fun (q,i) => Wire.rowOK B3Data.cs reps table q.position (firsts pat) i)=true := by decide +kernel
def smallFamily := @B3Data.Geometry.family pat reps group table rfl layout (@law) rows_ok
end B3Data.G3
end

section
open OMA.A347637.Blocks OMA.A347637.Blocks.Oracle K4Wire K4Linear
namespace B3Data.G4
private def pat : Pattern := ⟨true,false,false,false⟩
private def reps : List (Fin 4) := [0, 2, 3]
private theorem layout : Geometry.specs group=Geometry.roles pat reps := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows_ok : B3Data.cs.zipIdx.all (fun (q,i) => Wire.rowOK B3Data.cs reps table q.position (firsts pat) i)=true := by decide +kernel
def smallFamily := @B3Data.Geometry.family pat reps group table rfl layout (@law) rows_ok
end B3Data.G4
end

section
open OMA.A347637.Blocks OMA.A347637.Blocks.Oracle K4Wire K4Linear
namespace B3Data.G5
private def pat : Pattern := ⟨true,false,true,false⟩
private def reps : List (Fin 4) := [0, 2]
private theorem layout : Geometry.specs group=Geometry.roles pat reps := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows_ok : B3Data.cs.zipIdx.all (fun (q,i) => Wire.rowOK B3Data.cs reps table q.position (firsts pat) i)=true := by decide +kernel
def smallFamily := @B3Data.Geometry.family pat reps group table rfl layout (@law) rows_ok
end B3Data.G5
end

section
open OMA.A347637.Blocks OMA.A347637.Blocks.Oracle K4Wire K4Linear
namespace B3Data.G6
private def pat : Pattern := ⟨true,true,false,false⟩
private def reps : List (Fin 4) := [0, 3]
private theorem layout : Geometry.specs group=Geometry.roles pat reps := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows_ok : B3Data.cs.zipIdx.all (fun (q,i) => Wire.rowOK B3Data.cs reps table q.position (firsts pat) i)=true := by decide +kernel
def smallFamily := @B3Data.Geometry.family pat reps group table rfl layout (@law) rows_ok
end B3Data.G6
end

section
open OMA.A347637.Blocks OMA.A347637.Blocks.Oracle K4Wire K4Linear
namespace B3Data.G7
private def pat : Pattern := ⟨true,true,true,false⟩
private def reps : List (Fin 4) := [0]
private theorem layout : Geometry.specs group=Geometry.roles pat reps := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows_ok : B3Data.cs.zipIdx.all (fun (q,i) => Wire.rowOK B3Data.cs reps table q.position (firsts pat) i)=true := by decide +kernel
def smallFamily := @B3Data.Geometry.family pat reps group table rfl layout (@law) rows_ok
end B3Data.G7
end

section
open OMA.A347637.Blocks OMA.A347637.Blocks.Oracle
namespace B3Data
theorem mem_of_sum (q : Counts) (hq : q.q0+q.q1+q.q2+q.q3=3) : q∈cs := by
  obtain ⟨a,b,c,d⟩ := q
  change a+b+c+d=3 at hq
  have check : ∀ a b c d : Fin 4, (a : Nat)+b+c+d=3 → (⟨a,b,c,d⟩ : Counts) ∈ cs := by decide +kernel
  exact check ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ ⟨d,by omega⟩ hq
theorem positive (k : Nat) (hk : 9≤ k) (ho : k%2=1) (q : Counts) (hq : q∈cs)
    (p : Pattern) (hz : p.zero=false) : OMA.A347637.Blocks.Oracle.law k (6*k+9) q p := by
  obtain ⟨a,b,c,z⟩ := p
  change z=false at hz
  subst z
  cases a <;> cases b <;> cases c
  · exact G0.smallFamily k hk ho q hq
  · exact G1.smallFamily k hk ho q hq
  · exact G2.smallFamily k hk ho q hq
  · exact G3.smallFamily k hk ho q hq
  · exact G4.smallFamily k hk ho q hq
  · exact G5.smallFamily k hk ho q hq
  · exact G6.smallFamily k hk ho q hq
  · exact G7.smallFamily k hk ho q hq
theorem positive_of_sum (k : Nat) (hk : 9≤ k) (ho : k%2=1) (q : Counts)
    (hq : q.q0+q.q1+q.q2+q.q3=3) (p : Pattern) (hz : p.zero=false) :
    OMA.A347637.Blocks.Oracle.law k (6*k+9) q p := positive k hk ho q (mem_of_sum q hq) p hz
end B3Data
end
end

section

namespace K4Guard

def verifyPage (cs : List Facts) (ts : List Tree) (law : List Nat → Bool) :
    Nat → Nat → Cover → Facts → Bool
  | 0,_,tr,fs => verify cs ts law tr fs
  | n+1,i,.branch q y z,fs => if i < 2^n then
      verifyPage cs ts law n i y ((q,true)::fs)
    else verifyPage cs ts law n (i-2^n) z ((q,false)::fs)
  | _+1,_,.good,fs => verify cs ts law .good fs
  | _+1,_,.bad j,fs => verify cs ts law (.bad j) fs

theorem verifyPages (cs : List Facts) (ts : List Tree) (law : List Nat → Bool)
    (n : Nat) (tr : Cover) (fs : Facts)
    (h : ∀ i < 2^n, verifyPage cs ts law n i tr fs = true) :
    verify cs ts law tr fs = true := by
  induction n generalizing tr fs with
  | zero => exact h 0 (by decide)
  | succ n ih =>
    have pos : 0 < 2^n := Nat.two_pow_pos n
    cases tr with
    | good => exact h 0 (Nat.two_pow_pos _)
    | bad j => exact h 0 (Nat.two_pow_pos _)
    | branch q y z =>
      simp only [verify,Bool.and_eq_true]
      constructor
      · apply ih
        intro i hi
        have hit := h i (by rw [Nat.pow_succ]; omega)
        simpa [verifyPage,hi] using hit
      · apply ih
        intro i hi
        have hit := h (i+2^n) (by rw [Nat.pow_succ]; omega)
        simpa [verifyPage,show ¬i+2^n < 2^n by omega] using hit
end K4Guard

namespace K4Wire
open K4Guard K4Linear

def Group.page (o : Group) (law : List Nat → Bool) (n i : Nat) :=
  verifyPage o.clauses (o.entries.map Entry.normal) law n i o.regions []

theorem Group.finite_of_pages (o : Group) (law : List Nat → Bool) (n : Nat)
    (h : ∀ i < 2^n, o.page law n i = true) : o.finite law = true :=
  verifyPages _ _ _ _ _ _ h

def Group.entryCheck (o : Group) (i : Nat) : Bool :=
  match o.entries[i]? with
  | none => true
  | some e => e.valid o.atoms

theorem Group.entries_of_checks (o : Group) (N : Nat) (hlen : o.entries.length=N)
    (h : ∀ i < N, o.entryCheck i=true) : o.entries.all (Entry.valid o.atoms)=true := by
  apply List.all_eq_true.mpr
  intro e he
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp he
  have bound := (List.getElem?_eq_some_iff.mp hi).1
  simpa only [Group.entryCheck,hi] using h i (by omega)
end K4Wire

section
open K4Wire K4Linear K4Guard
namespace B3Zero
def complement2 : Classifier := ⟨((words 25 12 0xf110007888783c4438022201001f0007800883c00401e201c0010fe00f800003c040000200)).map (atom 4 4),K4Wire.tree (words 11 32 0x1f43eafd0fa01604406bfeffc0354869001ff8a9100300a0240580d7f5feafd00b01abeb7d0fa00fec9d97e0 ++ words 11 27 0x40280b0260540b81101affbff00d521a4006ab2d64035fd7fa01abeb7d01302a05c08dfa)⟩
end B3Zero
end

section
open K4Wire K4Linear K4Guard
namespace B3Zero.G0
def table : List (List (Nat × Nat)) := moves 5 (words 8 32 0x27004d4b452f2e26002d2c25008800860085008300820081008900870084008a ++ words 8 32 0x4e48006f6d6734332a006e6c66504d47333229004f4c46323128006c6b65302f ++ words 8 20 0x73706a00726f6954504a00716e68534f490052)
def group : Group := ⟨((words 25 32 0x1010100800003c0403424000000f02f08780987f80482020421000127f880704440421e2022021000000808403c04801c03e100001781006bc0403c1e0024011001088000840004000002110002008780f8404001e02000101010800008bc04008202001 ++ words 25 32 0x1010227f880003c404c01e02200e01d0008003c0803c1e002611000008780f0404005e02006100010f80008bc000781e201c00f01f7808070004048020000f100007800080000041e020021f100f076809003c088200001f010110080084404044002022 ++ words 25 32 0x1000027810060440009e00024f0001f0788068040005e200041f100d07680800440002400021fe01008081004000441e202002100278100703c00440220040f100000780f000404de2001e1f1001076808803c085e02024101012007817043c0483fc022 ++ words 25 9 0x1e000381f10000078103c0407c002020f0100c007816bfc403401c03c)).map (atom 4 4),[⟨B3Data.root,affine 4 0x321031110001100001000000011101,((words 7 32 0x509d20102884014278e1a305801424048011c3458100000001018282 ++ words 7 32 0xad52980a00274c97223c421080808021fbc74e1b085ad9a3260b96aa ++ words 7 32 0x40004f1f101d3980087710064a8b71920207012bc28080b96a259)).map ref⟩,
⟨B3Data.root,affine 4 0x320031110001100001000000011101,((words 8 32 0x267a010178097721740a7218700014120110016e6d53010000000009066b03 ++ words 8 32 0x5654050090008e8c4b8a4688105c010044093f5e008684092d848280307e2d7c ++ words 8 32 0x10000264698016966760901880064542d9912010196121c520d0094008893)).map ref⟩,
⟨B3Data.root,affine 4 0x311031110001100001000000011101,((words 8 32 0xa027245b5b2209013f9e0a9c9a160000120100016e0153010000000009066b03 ++ words 8 32 0x66540500b000ae4c4a8a4640004201ac0009015eaa3884092d84a8a6a42e2da2 ++ words 8 32 0x100002746b60168ba0009ab40acb8542db712015b60121c5201005cb440b3)).map ref⟩,
⟨B3Data.root,affine 4 0x221031110001100001000000011101,((words 8 32 0x28267a0101c20801c1be5e9c18bc0014130100010e6d1d010000003e08545303 ++ words 8 32 0x64000b00d0008ece4acc464400ca0100400821c8aac636082d3634a630c42da2 ++ words 8 32 0x100002646620169b80008ab4400d2002d6313010196133c1c0d00425a4493)).map ref⟩,
⟨complement2,affine 4 0x332131110111100011000010011101,((words 7 12 0x1472f02001aa3f2a00000)).map ref⟩], facts (words 8 32 0x5465005269009e7300067900747d001c7d004087005c9300769700be9d0064b7 ++ words 8 32 0x51001c51000a5100105300545500425b009e5d003c5d00965f00385f00566500 ++ words 8 32 0x541100741b005e1b003e1f007821006021008637001e3b006c51005e510044 ++ words 8 32 0x1c0c004403000a0300ca05005405004205001405005e09001c09000c0900140f ++ words 8 32 0x9e78c700c0be00766000964400b83e007638007622009e20005e2000201e00 ++ words 8 32 0x60537700545d8100545d8300385395003e0a9700761f9d00543db700c876bd ++ words 8 32 0x5c05690044536900523e6b0054516d00201c73003e0a750006217500425375 ++ words 8 32 0x420353004251530074645d0074385d001c025d00741f5d00541f6300420a65 ++ words 8 32 0x540d5100060d5100801c5300441c5300520e5300400a530012065300880353 ++ words 8 32 0x763c1d007612250054202f0006353b006c093d0044093d000c1b3d005c0551 ++ words 8 32 0x54090d00543e0f00762611000802110001071100543e13003e1013000a011b ++ words 8 32 0x940305005402070012020700520209005c0509003a1c0b003e0a0b0044020b ++ words 8 32 0x3c36020054080100120801007a7605006e6a050074300500520e05000e0405 ++ words 8 32 0x1c539d0074545dc9008478740060441c0086401c0040381c0086201c0038201c ++ words 8 32 0x7654435d000601516d005e065f7300541c63730012065f750054201c7f00ca ++ words 8 32 0x75300881b3d5300401b3d5300523e065b00541c085d0074062f5d006454375d ++ words 8 32 0x76061d3500663e0a4100543e0a41003e0a064100540407510008060253000601 ++ words 8 32 0x60237750012061d359500746001779d00845e120100520e080900540a071b00 ++ words 8 32 0x523e10080900520607090d000a08061b53000806045153001c0607535d0008 ++ words 8 32 0x607090f00543e0a021b25007668420a1b5300543e0a021b6700c854017577bd ++ words 8 3 0x523e), rays (words 3 32 0x5b05c05b05b05b05b05b05b ++ words 3 32 0x6405b05b05c05b05b05b05b ++ words 3 32 0x5b05b05b05b05b05c05b05b ++ words 3 32 0x60b05c05b05b05b05b05b064 ++ words 3 32 0x60b60b60b60b60b60b60b60c ++ words 3 32 0x60b60c60b60b60b60b60b60b ++ words 3 32 0x6c16d832406380b60b60b60b ++ words 3 32 0x2db06360c9016d832405b60c ++ words 3 32 0x60b6c17182db05c60b6c16e0 ++ words 3 32 0x2dc06480b60b7016d82d305b ++ words 3 32 0x6c16d82d305b05b60b6c16d8 ++ words 3 32 0x2dc05b80b6c16d82db05b80b ++ words 3 32 0x2dc05b06480b05b60b6c16e0 ++ words 3 32 0x6c18d82d82db06360b0016d8 ++ words 3 32 0x60b6c16d82db05805b05b60c ++ words 3 32 0x5b60b6c16c16016d82db05b ++ words 3 32 0x5a68192406380c6c16d02da ++ words 3 32 0x8db05b60c9202e360b6c191b ++ words 3 32 0x4982db60b48a6c16dc064901 ++ words 3 32 0x5b6c16914d82d82d82dc60b ++ words 3 32 0x5b40b48a6c192405c6c16db ++ words 3 32 0x45a4c18d83a480b49951a05b ++ words 3 32 0x29b60a69969a05368b49829b ++ words 3 32 0x4c14d22d240c69c05a4ca4d0 ++ words 3 32 0x7132d26814d22d240a4da29a ++ words 3 3 0xa), cover (words 9 32 0x1f2b4851b0831cec7f33054d1394c1c4a4270313570ac134f4bc001d89a7a5e000ecc255 ++ words 9 32 0x56908ec7f331484e062f00077198e840ec7b3322cd0521381896402f000769f9d894aa1c ++ words 9 32 0x4e9783a001a9d824c34b181fa3c189513a5e0e800c01b1e0c4a89d2f074005d2b950383e ++ words 9 32 0xe8007ed5090f062542f07400d76a888ec7d0930d30053016878312a274bc1d000f06254 ++ words 9 32 0x4e910bc910018dd25f10018ec3c18950bc1d0013478312a1783a0026820ec121e0c4a85e ++ words 9 32 0x65ae478544e910bd050032d7265679d824c34b180323c2a1cc885e48801e6e93006c7854 ++ words 9 32 0x3b049869694980363c599513a5e0e8023e381d1da561261a600a602d0f0a89d2217a0a00 ++ words 9 32 0x2a1d8bc1d002e49a081e150ec122f244009d0917922004eb5ca876091783a004eae5ae36 ++ words 9 32 0x87cc59a3e04484c8b836978003b5c004bc001db34a4270f01878543b17922002f244004d ++ words 9 32 0x72a4885e0e0008a4715b4c860c0e1484e062a0f8bc001db349a541f02080882f0007711 ++ words 9 32 0x2394ca20a061480c5407108bc1c001148e4b6d93410540729c845e0e0008a474bc5ca92f ++ words 9 32 0x269440ed92a021104005108bc1c001148e992882537150435cac233305c14442f0700045 ++ words 9 32 0x110dc383b5f1513ac83480180544e800ce3972994b20403250b80a2a108bc1c001148e21 ++ words 9 32 0x4f49c7c221a87076be2a1e590009bb00a8790019c729e4207076be2a27590000000dea3e ++ words 9 32 0x64000d6c02a27400672eb9472593a021089e0e0ed7c544eb200000018464ae5101d81078 ++ words 9 32 0x80880ecfd3d03c4cb74f1bc7c0811168383b5f1513ac8001ad80544e800ce1c1daf8a89d ++ words 9 32 0x60150003f338e4f40f13278de3e04304383b5f151900035b9d80540039cce3962964c074 ++ words 9 32 0x1daf8a8c8000007e0308880ec0860a78383b5f1519000000fc063e0e0ed7c5464000003f ++ words 9 32 0x60150004d338e4f49e378f8383b5f151900035935805400134ce39719642474043053c1c ++ words 9 32 0x4f07076be2a32000002680c22203b278383b5f151900000134063e0e0ed7c5464000004d ++ words 9 32 0x7b80126e70f9d010843aa193c3883880800077bac229e1c0cc4040003c5da1185a540c74 ++ words 9 32 0x96b2800f90fa95461c5d990e8ff10234fc0b182d500fb411dd3c08421d470aa653dc00ca ++ words 9 32 0x18278383d65150004d2796dbe540e2ec8874044b53c20002042220479f8163084a013c08 ++ words 9 32 0x579721a100e1b10a142a178003b5f9048b352f018e89e0e2ec40540013502111023cfc0d ++ words 9 32 0xed62452e434213f0e1b10a145e9504a5e000ec8a3e22070d80e2a178003b64c8d6245 ++ words 9 32 0x36038a85e000ec9add58914b81c3621428542f000764d24915a2081f070d80e99951425e ++ words 9 32 0x2f0701400138a45a2f158189a56119b0dc8304178380a0009c522d738bcd413050187c1c ++ words 9 32 0x4158465e0e0280027148b5ce5403170d86e2f0701400138a45ae117aac886c3740c1113 ++ words 9 27 0x8a46a03150b85e0e0280027148b5124d2a02226442f0701400138a45a87)⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem entry0 : group.entryCheck 0=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem entry1 : group.entryCheck 1=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem entry2 : group.entryCheck 2=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem entry3 : group.entryCheck 3=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem entry4 : group.entryCheck 4=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem entries_ok : group.entries.all (Entry.valid group.atoms)=true := by
  apply group.entries_of_checks 5 (by decide +kernel)
  intro i hi
  change i < 5 at hi
  interval_cases i
  · exact entry0
  · exact entry1
  · exact entry2
  · exact entry3
  · exact entry4
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem constraints_ok : allCores group.atoms group.clauses group.weights=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem region0 : group.page (maskLaw table) 3 0=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem region1 : group.page (maskLaw table) 3 1=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem region2 : group.page (maskLaw table) 3 2=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem region3 : group.page (maskLaw table) 3 3=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem region4 : group.page (maskLaw table) 3 4=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem region5 : group.page (maskLaw table) 3 5=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem region6 : group.page (maskLaw table) 3 6=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem region7 : group.page (maskLaw table) 3 7=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem regions_ok : group.finite (maskLaw table)=true := by
  apply group.finite_of_pages _ 3
  intro i hi
  change i < 8 at hi
  interval_cases i
  · exact region0
  · exact region1
  · exact region2
  · exact region3
  · exact region4
  · exact region5
  · exact region6
  · exact region7
theorem law {x : V} (hx : x.nn) : maskLaw table (group.real x)=true :=
  Group.sound entries_ok constraints_ok regions_ok hx
end B3Zero.G0
end

section
open K4Wire K4Linear K4Guard
namespace B3Zero.G1
def table : List (List (Nat × Nat)) := moves 5 (words 7 32 0x4e026cb8abd72600b562501a00660194063018806101a4067019006a ++ words 7 32 0x920294e90027cc8cd19aa01426c766c94809f3233262a004d971582f ++ words 7 17 0xa53a400a73e4d4a128054a12a9cf)
def group : Group := ⟨((words 25 32 0xf100e00780f80040001e20000ed0120078110004040020021001012000808804000001e05e00f01407f00980040880000260f100d00880843c404404200000f01200700f83c0048022002010002000008400004001e0200010108000088004004002001 ++ words 25 28 0x3200001081003b40400220000fe01100081080000481e2020021002078008804400804002000f01e07880103b404401e042001013007817003c04c1fc02400102307880783c404c01e02200e01d0780098040004002004)).map (atom 4 4),[⟨B3Data.root,affine 4 0x221020110001100001000000001101,((words 7 32 0x3424c010258481000001424406061c04601141408100000011218283 ++ words 7 32 0x31e807401c3602d19b018b80805c2400058a94093ca13244480f1c ++ words 7 32 0x400012ce0011c300095ac0000187a08e0205f0e0001e8060b1801)).map ref⟩,
⟨B3Data.root,affine 4 0x220020110001100001000000001101,((words 7 32 0x22501032043d000004625106061cf46017d0debd0000001101a182 ++ words 7 32 0x30280bc02e5a02b995818c00806020000015aa083d529504538f4c ++ words 7 32 0x400010c9d011c31e0803600001879d8e020700e00f0280b002c01)).map ref⟩,
⟨B3Data.root,affine 4 0x211020110001100001000000001101,((words 7 32 0xd024c2d5a584010000066c84000c1c0461b7cf5e810003100101a182 ++ words 7 32 0x18302f68003a3600b992e18b96f2682000088aaa083d5386ed880f6a ++ words 7 32 0x1e400012c90011e180088abb900187908e02b5f0e00f00806111745)).map ref⟩,
⟨complement2,affine 4 0x222120110101100011000010001101,((words 4 12 0x306c071c0)).map ref⟩], facts (words 7 32 0x820180b8201e0100b8280181400c1a01e4100c2b805d5c00cb202d5b ++ words 7 32 0xa02d3c0e006020e02d3c1601e065a01805760032f7a0063b7a01805 ++ words 7 32 0x16003010e2c03c582188060085bb00f0406b200608020213e0a02c03 ++ words 7 21 0xb02030316003040e2dd8078c96070020302), rays (words 3 32 0x60b60b60b05b05b05b06305c ++ words 3 32 0x5b60b6c18d82db05b60b6c1 ++ words 3 32 0x2a30582db05b60b6530582dc ++ words 3 32 0x69a0532d02d82d82d14c16d8 ++ words 3 18 0x14d32d340a699), cover (words 7 32 0x347885c76d2c18001b218001b546b8eda57700ac187c0325e30f80 ++ words 7 32 0x12f060660f802736c1f1910019ad0c3470b7c5c421001972c180068c ++ words 7 32 0x45e061a2070b00a48c20cf180c0034a8910f0630004d0897831980 ++ words 7 29 0x2081ac3018006874a30431b0b800572200291819e0022f0437)⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem entry0 : group.entryCheck 0=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem entry1 : group.entryCheck 1=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem entry2 : group.entryCheck 2=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem entry3 : group.entryCheck 3=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem entries_ok : group.entries.all (Entry.valid group.atoms)=true := by
  apply group.entries_of_checks 4 (by decide +kernel)
  intro i hi
  change i < 4 at hi
  interval_cases i
  · exact entry0
  · exact entry1
  · exact entry2
  · exact entry3
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem constraints_ok : allCores group.atoms group.clauses group.weights=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem region0 : group.page (maskLaw table) 2 0=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem region1 : group.page (maskLaw table) 2 1=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem region2 : group.page (maskLaw table) 2 2=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem region3 : group.page (maskLaw table) 2 3=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem regions_ok : group.finite (maskLaw table)=true := by
  apply group.finite_of_pages _ 2
  intro i hi
  change i < 4 at hi
  interval_cases i
  · exact region0
  · exact region1
  · exact region2
  · exact region3
theorem law {x : V} (hx : x.nn) : maskLaw table (group.real x)=true :=
  Group.sound entries_ok constraints_ok regions_ok hx
end B3Zero.G1
end

section
open K4Wire K4Linear K4Guard
namespace B3Zero.G2
def table : List (List (Nat × Nat)) := moves 5 (words 7 32 0x4e0193150bd72600b562501a00660194063018806101a4067019006a ++ words 7 32 0x4e016ac4a027cd8ed19aa013a64666c94805eb933262a004c971582f ++ words 7 17 0xa742500a53e4b466a80519d2182f)
def group : Group := ⟨((words 25 32 0x100000f808088404044002022001000080808040000001e05e10f0130870088404084200024f0100d000808000404201e02400e01f080000bc08035e0201e001002080001000004220004010f01f0808003c04000200020101010800008bc04008202001 ++ words 25 32 0x10000300780f000404c01a03e00f021780809040404801e05c10f012087008040408800200200f01100700ebc0803c00002410f01e080800bc0400c204000100010f80008bc0007801e03ef0100e0008093c00040000020f01001080810003404001e044 ++ words 25 11 0x1010080408005e0003ef0001c100808003c081e0203e00f02d7808060038079e04018)).map (atom 4 4),[⟨B3Data.root,affine 4 0x211021010000100001000000010101,((words 7 32 0x309510000804013e70d06305800a280490f203c68100005001018282 ++ words 7 32 0x992a4c6000224282f8a3c24e9ab86c21aa82cc980810c172c54a0426 ++ words 7 32 0x16c0004a50001b3580082ef1c5494200940202914a0300809c05e00)).map ref⟩,
⟨B3Data.root,affine 4 0x210021010000100001000000010101,((words 7 32 0xd49340103984b93f90662307800a2804901c17e4810000000121ae83 ++ words 7 32 0x99282801c03d7883d8af425380b87825ad069cb80911c376c546844e ++ words 7 32 0x40004854001b359c096bd1c5494200940207f143520780f807a00)).map ref⟩,
⟨B3Data.root,affine 4 0x111021010000100001000000010101,((words 8 32 0x18246800008408011782504a1880000a1501005f105f1b0100000a34084a4903 ++ words 8 32 0x54000d00008e7a8c408a153c00261f3836081f868088300808302e462a860800 ++ words 8 32 0x969500002415005b59920008813c38900008011501007e15281a0f003a013c00)).map ref⟩,
⟨complement2,affine 4 0x221121010110100001000010010101,((words 7 12 0x186a802021a5351600000)).map ref⟩], facts (words 8 32 0x1a47000c47001249004a4b00284f004a5500485b008263000667003869003a7b ++ words 8 32 0x500500b001a0b000e0b004a13006419005019001c27005e47005047003c4700 ++ words 8 32 0x383200382000541e00501e001e1c00341a008216001a0e003c03000c03004a ++ words 8 32 0x475f00381a63001e1a6300524965004a4f6f0032497d00863881007e3c005238 ++ words 8 32 0x47490064544f0054364f001a024f00641d4f00381d4f003c19550048345d004a ++ words 8 32 0x54700060f47006c1a49003c1a49004810490014064900740349003a0349003a ++ words 8 32 0xb3300381933000e1933003c1a370050163700340c3700061f37004e0547003a ++ words 8 32 0x713000c0119003c05190038281b00381423001e06290006272f005e0b33003c ++ words 8 32 0x20b004e050b00340c0d004a0b0f004a34110058341300382413000802130001 ++ words 8 32 0x3805003c1a05002a1a050048100500100405007c0305004a0207001402070048 ++ words 8 32 0x381a0072361a00721e1a0030280200705001004a08010014080100605c050068 ++ words 8 32 0x4a383b4f0014063751004a1a3753004a3414570050065163004a384f6b006e ++ words 8 32 0x749003c14194900741933490036193349004834064d004a1a084f004a38294f ++ words 8 32 0x1a1602370056340c3b004a340c3b00340c063b00100804490008060249000601 ++ words 8 32 0x14061b2f7d004a48080b004810080b004a3c020d004a0c07190038061b2f00 ++ words 8 32 0x80b004806070b0f000c08061949001a0607494f00060147495f003228021b7d ++ words 8 32 0x483406070b11004a34140c192300080602151b310086524a01658100483412), rays (words 3 32 0x5b05b05b05b05b05b05b05b ++ words 3 32 0x5b06405b05b05b05b05b05c ++ words 3 32 0x60b60b60b60b60b60b60b05c ++ words 3 32 0x60b60c60b60b60b60b60b60b ++ words 3 32 0x5c60c6c16d832406480b60b ++ words 3 32 0x6c16e02db05a60b8c16d8324 ++ words 3 32 0x60b60b6c16d82db05b80c6c1 ++ words 3 32 0x6e02db05b40b6c16e02db05b ++ words 3 32 0x5b80b6c16e02dc05b60b6c1 ++ words 3 32 0x5b05b40c90160b6c16d82dc ++ words 3 32 0x5b05b60c6c16d831b0582c0 ++ words 3 32 0x6d82d305b60b6c16d82db058 ++ words 3 32 0x9202da05b60b60b60b00b6c1 ++ words 3 32 0x8d82db05b6c14c19240646c1 ++ words 3 32 0x8c169305b6c16914d82db60b ++ words 3 32 0x71b0636c16d82d82d82d305b ++ words 3 32 0x29b05a45360c9202db05d6c1 ++ words 3 32 0x2da60c9303a480b48a6c16d0 ++ words 3 32 0x4d029b60a69969a05368b498 ++ words 3 32 0x5348a4d839b80c4dc05a4ca ++ words 3 13 0x29c4cb49a), cover (words 9 32 0x1c1dcac552c1400c8d0007d2ed918868687d1e38c28231c1dcac0b2c31c4905280003e31 ++ words 9 32 0x3f0a03a4a339401a0014074946728034003d1b92834343e8f070772b1400c007087dca14 ++ words 9 32 0x680046a30a0a03a4a2803400a55188090131c1d42893140749467280340048098e02893 ++ words 9 32 0x10d763f0f01890131c0a03a4a28034002b1407494500680056082404c7014140749450 ++ words 9 32 0xa24c504a338f0a0cd003b51648098e028933f0a094471e140b6003dbd4504a338f0a05b ++ words 9 32 0x98e0285006800ce8b528c090131c051267e798a10a4a339401a00748c82d032404c70e7 ++ words 9 32 0x2816c002b25120263828034008b15820504a2404c70142816c00670a140b60033a949448 ++ words 9 32 0xfb5daafb4e8d00c2b043ac90132a0e0a0000f9fca0000fa7438061412890131c140b600 ++ words 9 32 0x4d8214a48030ac78500d0004e290bbc44a0e0d12868062404ca0000f8206c48099d0a000 ++ words 9 32 0x148bc5a0c071282048030e8a01a0009c527137a841048032a474500d0004e29309a5be10 ++ words 9 32 0xd0004e29008ac5aa725020e80c1d1403400138a4c62d32b7410a52603c183c280680027 ++ words 9 32 0x25a1801010b1289600198683e822519d0c00000589467001e56a411c8100c7c061287450 ++ words 9 32 0xb128ce08002dc66392e024c808380683e822519d0c000001d72b50f0e010660d07d044a ++ words 9 32 0x118589400118cd2a392917012646287870cb3401448893500c341f41128ce08430008ab7 ++ words 9 32 0x430000023038787008488683e82252180000118589400118ccd005120683e82252180045 ++ words 9 32 0x158589400158ccd01a0fa089486001145616250005633588e4285c0499010910d07d044a ++ words 9 32 0x2e8ec6a1e1b0017ebd6897c0c5c04990341f411290c00000ac0e1e1c0683e82252180000 ++ words 9 32 0x4795070c92e024c84f0f15c54cf3630cdc3c668504600609701264041c092721a0786c00 ++ words 9 32 0xf1643421150f0940015abd5a4a0d23c785c0499010f90f0009a1e2c8a90e6c001b4d61a ++ words 9 32 0x7d36ef4189d024e69848345e29928a0000fa644eff28018b809320691e1e25000564d ++ words 9 32 0x2f041fa4a34940001f4189c9cd30941c345e2992822500007c4e5c048d0781a2f0409450 ++ words 9 32 0x6018b8091a068bc1025140001f15aad062727068bc5325140001f1589d3e082e024681a ++ words 9 32 0x9854321b0b818564c0797010500d03000130a8656e5e3014410500d03000130a8656e1b ++ words 9 32 0x2f180a01a0600026150cacc36731e17010db28068180009854325e303dc10db280681800 ++ words 9 13 0x2241280c4e2e140340c0004c2a19)⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem entry0 : group.entryCheck 0=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem entry1 : group.entryCheck 1=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem entry2 : group.entryCheck 2=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem entry3 : group.entryCheck 3=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem entries_ok : group.entries.all (Entry.valid group.atoms)=true := by
  apply group.entries_of_checks 4 (by decide +kernel)
  intro i hi
  change i < 4 at hi
  interval_cases i
  · exact entry0
  · exact entry1
  · exact entry2
  · exact entry3
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem constraints_ok : allCores group.atoms group.clauses group.weights=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem region0 : group.page (maskLaw table) 2 0=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem region1 : group.page (maskLaw table) 2 1=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem region2 : group.page (maskLaw table) 2 2=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem region3 : group.page (maskLaw table) 2 3=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem regions_ok : group.finite (maskLaw table)=true := by
  apply group.finite_of_pages _ 2
  intro i hi
  change i < 4 at hi
  interval_cases i
  · exact region0
  · exact region1
  · exact region2
  · exact region3
theorem law {x : V} (hx : x.nn) : maskLaw table (group.real x)=true :=
  Group.sound entries_ok constraints_ok regions_ok hx
end B3Zero.G2
end

section
open K4Wire K4Linear K4Guard
namespace B3Zero.G3
def table : List (List (Nat × Nat)) := moves 5 (words 7 32 0x4e0193150bd72600b56250120046011404301080410124047011004a ++ words 7 32 0x50c17a700b562500bd82768cd50066c94805eb933262a003368a982f ++ words 7 14 0x2c5a9402e5e99a3354018b2)
def group : Group := ⟨((words 25 32 0x1013007817003c04c01c022001023007808803807400002400201100780f800408401a02000f022000809000400000202200f02f00780a0038048002044000013000808003c04801c03e001002000008400004001e0200010108000088004004002001 ++ words 25 4 0xf01e000810003407c01e042)).map (atom 4 4),[⟨B3Data.root,affine 4 0x111010010000100001000000000101,((words 6 32 0x409500012241000006401306381305285041000181246143 ++ words 6 32 0xc96c022aa80563a632202488900006078925e71a600256 ++ words 6 32 0xc2500c24e02538c00902690030904e040b8e00094c981980)).map ref⟩,
⟨B3Data.root,affine 4 0x110010010000100001000000000101,((words 7 32 0x821b0102d0425000003220046061c946255c452a500000011018882 ++ words 7 32 0x302c6085a24202887c018980a44c2000002f9e0812f1d3830004a6 ++ words 7 32 0x6094000103c0011c312080101200182408e020640e00902808006001)).map ref⟩,
⟨complement2,affine 4 0x111110010100100001000010000101,((words 4 12 0x316c071c0)).map ref⟩], facts (words 7 32 0xcbc04448012010118280441400c0a00b0b0030680483c0041e01823 ++ words 7 32 0x46012080d0400c1004040061400c041c042482c0240c840260a8c024 ++ words 7 25 0xc1038b4600406042c040020c5800c0438b009810b), rays (words 3 32 0x60b80b60b60b60b05b05b05c ++ words 3 32 0x6d82c16e02db05b60c6c1741 ++ words 3 32 0x69a05b05b60b60b6c15182c1 ++ words 3 7 0xa699), cover (words 7 32 0x4518600163c68818402a23308b00126ceb02a402a233091c4186c013 ++ words 7 32 0x2848a40c9880c002c600165c626202002b00948083a007070018805 ++ words 7 32 0x803000b3e304278001488008460648008a410b4011200d2061621800 ++ words 7 3 0x8206)⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem entry0 : group.entryCheck 0=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem entry1 : group.entryCheck 1=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem entry2 : group.entryCheck 2=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem entries_ok : group.entries.all (Entry.valid group.atoms)=true := by
  apply group.entries_of_checks 3 (by decide +kernel)
  intro i hi
  change i < 3 at hi
  interval_cases i
  · exact entry0
  · exact entry1
  · exact entry2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem constraints_ok : allCores group.atoms group.clauses group.weights=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem region0 : group.page (maskLaw table) 2 0=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem region1 : group.page (maskLaw table) 2 1=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem region2 : group.page (maskLaw table) 2 2=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem region3 : group.page (maskLaw table) 2 3=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem regions_ok : group.finite (maskLaw table)=true := by
  apply group.finite_of_pages _ 2
  intro i hi
  change i < 4 at hi
  interval_cases i
  · exact region0
  · exact region1
  · exact region2
  · exact region3
theorem law {x : V} (hx : x.nn) : maskLaw table (group.real x)=true :=
  Group.sound entries_ok constraints_ok regions_ok hx
end B3Zero.G3
end

section
open K4Wire K4Linear K4Guard
namespace B3Zero.G4
def table : List (List (Nat × Nat)) := moves 5 (words 7 32 0x1a00660194069019c06a01a00660194063018806101a4067019006a ++ words 7 22 0x53a1280529f25a3054028ce90cd7a900c9728)
def group : Group := ⟨((words 25 32 0xf0011008001bc00045e0003c0000137880003c00041e2001e0e001f0000083c0004802002100001208000884800003e0020100022080009044000022002101000008000003c004802000411000108000800000422000401000010800084000044200001 ++ words 25 18 0x880041e00038f1000e07000f04400082000041300010980003c0007de200041200207880008380075e000261200010f800f0400084020002)).map (atom 4 4),[⟨B3Data.root,affine 4 0x210021100001000000000000011001,((words 6 32 0x60c1010401c025705449000e3012810090010000001c4003 ++ words 6 32 0xd2e000cc0c2e0ecade2a80589875c990078769e8a079d694 ++ words 6 32 0x100032b6411fc04795e63ab9a60c04100c5c15c0e187b7)).map ref⟩,
⟨B3Data.root,affine 4 0x200021100001000000000000011001,((words 7 32 0x843021932003002e040c07c400001804025005c00100000000c10002 ++ words 7 32 0x78b80509e0262e052952600a00c21c180979001306349a3444c74d40 ++ words 7 32 0x16400018aa1d70cb0086929a1545c6a10c326400c02040807109353)).map ref⟩,
⟨B3Data.root,affine 4 0x110021100001000000000000011001,((words 7 32 0x30357010200380b624bc0257000e1a5c025016c01700000160eb8002 ++ words 7 32 0x7400000c202f0004d151e00100984c1c4db9000f0734791443c44d40 ++ words 7 32 0xc95c0001aa8c810f500879278c620068c0d020400d12044805060f33)).map ref⟩,
⟨complement2,affine 4 0x221021100111000010000000011001,((words 6 12 0x415c3004b973c0001)).map ref⟩], facts (words 7 32 0x5c2c01c2a00e1701119805ccc034760173b0099d8008ec02e7e0023f ++ words 7 32 0x40556804055f803c55f80685a18040569802c0402e06022070040380 ++ words 7 32 0x5c20e801010e80a820f805c20f807859280685968018116803c1d680 ++ words 7 32 0x68582803c0c3804460a801008a803c0ca803058d80b4b8e80a820e80 ++ words 7 32 0x8488aad00f0b066601e160d0c0424456980806018078581808858280 ++ words 7 32 0x320171804640181808c80806041d01686043a010082e840182c19480 ++ words 7 32 0x2656805c68c010068c021602d1e0e2c00c1018a8040205950060b06 ++ words 7 32 0x3020a993e01e1c34582804068c082a00c080c54c803c304153e00c04 ++ words 7 2 0x1e), rays (words 3 32 0x5c05b05b05b05b05b05b05b ++ words 3 32 0x60bb0160b60b60b60b05b05b ++ words 3 32 0x2db05b05b60b7016a02db065 ++ words 3 32 0x60b8c16d82db06560c6c1718 ++ words 3 32 0x5b05b60b6c16c16d82db05b ++ words 3 32 0x2d306560b7182db05b60b453 ++ words 3 32 0x60b6d82db05b9014cb40b6d8 ++ words 3 32 0x60a6c16c16914d82d02d14c1 ++ words 3 32 0x6903126536816914d82d14c1 ++ words 3 32 0x49189260a68169229a4526c1 ++ words 3 4 0x53), cover (words 7 32 0xee60e265f128c6683d72d00d07ae5a008aaae71ea65e6b1b4a6b9680 ++ words 7 32 0x4cd1704001448b0e18e265f11a2e092c00d432532f34d170496006c7 ++ words 7 32 0x2f06001357c45a5cac0103d6e22e5200c9782f0e2668b82000a24587 ++ words 7 32 0x83acc42116972b0040f5b88b9480325e088b4b9580207adc45ca4019 ++ words 7 32 0x833461811697002a40f2e00ef497830009a1169700c240f2e00ef497 ++ words 7 32 0x864ce96086045a5c00d903cb801b8a5e0c011697003640f2e006e297 ++ words 7 32 0xb30129aa87c32e4e039f53011f8ccb0aa1f0cb9380cf527865d54067 ++ words 7 32 0xa8b82006addcdd406023f195170062cf8c0466bcd45c11f8062cd118 ++ words 7 32 0x300200135bc02b086c6153108000800cd00da70f18095170036e5ac0 ++ words 7 11 0x8b085c10c00800268c)⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem entry0 : group.entryCheck 0=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem entry1 : group.entryCheck 1=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem entry2 : group.entryCheck 2=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem entry3 : group.entryCheck 3=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem entries_ok : group.entries.all (Entry.valid group.atoms)=true := by
  apply group.entries_of_checks 4 (by decide +kernel)
  intro i hi
  change i < 4 at hi
  interval_cases i
  · exact entry0
  · exact entry1
  · exact entry2
  · exact entry3
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem constraints_ok : allCores group.atoms group.clauses group.weights=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem region0 : group.page (maskLaw table) 3 0=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem region1 : group.page (maskLaw table) 3 1=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem region2 : group.page (maskLaw table) 3 2=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem region3 : group.page (maskLaw table) 3 3=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem region4 : group.page (maskLaw table) 3 4=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem region5 : group.page (maskLaw table) 3 5=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem region6 : group.page (maskLaw table) 3 6=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem region7 : group.page (maskLaw table) 3 7=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem regions_ok : group.finite (maskLaw table)=true := by
  apply group.finite_of_pages _ 3
  intro i hi
  change i < 8 at hi
  interval_cases i
  · exact region0
  · exact region1
  · exact region2
  · exact region3
  · exact region4
  · exact region5
  · exact region6
  · exact region7
theorem law {x : V} (hx : x.nn) : maskLaw table (group.real x)=true :=
  Group.sound entries_ok constraints_ok regions_ok hx
end B3Zero.G4
end

section
open K4Wire K4Linear K4Guard
namespace B3Zero.G5
def table : List (List (Nat × Nat)) := moves 5 (words 7 32 0x1200460114049011c04a0120046011404301080410124047011004a ++ words 7 22 0x325ca00335ea5a305401a3054cd7a900c9728)
def group : Group := ⟨((words 25 18 0x3800741e003e01000301000880400400400200e001f00000903c004400002601000100800843c00480200040000100080000000042000022)).map (atom 4 4),[⟨B3Data.root,affine 4 0x110010100001000000000000001001,((words 5 32 0x31041080800000c5290220107000000000120801 ++ words 5 32 0x201c0eb08089f245826b1000302447ca82945ec ++ words 5 32 0xf1c0023ce1220243c8c043cc4084040040091a41)).map ref⟩,
⟨B3Data.root,affine 4 0x100010100001000000000000001001,((words 6 32 0x4040871c014000005480a008101207000001000680142000 ++ words 6 32 0x20801c1da9080163962161d00850004005853d68825913d4 ++ words 6 32 0x78700010e44714204545640020f4041c7004001000490591)).map ref⟩,
⟨complement2,affine 4 0x111010100101000010000000001001,((words 4 12 0x100102803181)).map ref⟩], facts (words 5 29 0xc41c801047021b7021f7070204040818347), rays (words 3 32 0x29305b05b05c60b60b60b05b ++ words 3 5 0x2e2), cover (words 5 29 0x2e20053a3443000d0e083825cb010700380f)⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem entry0 : group.entryCheck 0=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem entry1 : group.entryCheck 1=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem entry2 : group.entryCheck 2=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem entries_ok : group.entries.all (Entry.valid group.atoms)=true := by
  apply group.entries_of_checks 3 (by decide +kernel)
  intro i hi
  change i < 3 at hi
  interval_cases i
  · exact entry0
  · exact entry1
  · exact entry2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem constraints_ok : allCores group.atoms group.clauses group.weights=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem region0 : group.page (maskLaw table) 2 0=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem region1 : group.page (maskLaw table) 2 1=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem region2 : group.page (maskLaw table) 2 2=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem region3 : group.page (maskLaw table) 2 3=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem regions_ok : group.finite (maskLaw table)=true := by
  apply group.finite_of_pages _ 2
  intro i hi
  change i < 4 at hi
  interval_cases i
  · exact region0
  · exact region1
  · exact region2
  · exact region3
theorem law {x : V} (hx : x.nn) : maskLaw table (group.real x)=true :=
  Group.sound entries_ok constraints_ok regions_ok hx
end B3Zero.G5
end

section
open K4Wire K4Linear K4Guard
namespace B3Zero.G6
def table : List (List (Nat × Nat)) := moves 5 (words 7 32 0x1200460114049011c04a0120046011404301080410124047011004a ++ words 7 10 0x3360a8048012404a)
def group : Group := ⟨((words 25 26 0x800049e0003ef0001c0800018800045e00022f0001e000009bc000402000422000100000083c00048000024100011080011040004820000010000200000844000802000021000100800084000044200001)).map (atom 4 4),[⟨B3Data.root,affine 4 0x100011000000000000000000010001,((words 6 32 0x4e1000001c02d304405000838130b00b0010002001c4003 ++ words 6 32 0x91e02202001e0dc39431a4c16074cb4005071d401650b1c4 ++ words 6 32 0xb1100038e00b1ea04745406878704e00000e4c14c0981500)).map ref⟩,
⟨B3Data.root,affine 4 0x11000000000000000000010001,((words 6 32 0x4f7800001c044b4de06e0083d30110110130002121de002 ++ words 6 32 0xa0000c4ac0000a43d40042c16072d1b805071d40225111de ++ words 6 32 0xd2f0003cf0111f2047bd407000704f00000f2c12c0681500)).map ref⟩,
⟨complement2,affine 4 0x110011000110000000000000010001,((words 5 12 0x8663093d348001)).map ref⟩], facts (words 6 32 0x47101204078301224028f01e8c0323024a407a900ca40129 ++ words 6 32 0x41303229301e29300a11302449d03229d01425d0244ab01e ++ words 6 32 0x48302448501e0850140c901414901218d00a0910140d101e ++ words 6 32 0x44040611300610274010115d02a4868c050547101e18102a ++ words 6 4 0x32286), rays (words 3 32 0x5b05b05b05c05b05b05c05b ++ words 3 32 0x5b60b6c16d82eb05b60b05b ++ words 3 32 0x582d82db05b60b8c16d82db ++ words 3 32 0x6982e30582db05b0582db05b ++ words 3 20 0x5b40b6c16c16c1), cover (words 7 32 0x52a920c3c100010a0c386143d20c3c11a80162598e5691dac2e78e80 ++ words 7 32 0x207801128780115ea430a207803128780255aa45103cfc0148278c80 ++ words 7 32 0x8443006e5191e0800fa146199392034f1b00c8f044e00ac3264820a ++ words 7 9 0x22428f040019e80)⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem entry0 : group.entryCheck 0=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem entry1 : group.entryCheck 1=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem entry2 : group.entryCheck 2=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem entries_ok : group.entries.all (Entry.valid group.atoms)=true := by
  apply group.entries_of_checks 3 (by decide +kernel)
  intro i hi
  change i < 3 at hi
  interval_cases i
  · exact entry0
  · exact entry1
  · exact entry2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem constraints_ok : allCores group.atoms group.clauses group.weights=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem region0 : group.page (maskLaw table) 2 0=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem region1 : group.page (maskLaw table) 2 1=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem region2 : group.page (maskLaw table) 2 2=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem region3 : group.page (maskLaw table) 2 3=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem regions_ok : group.finite (maskLaw table)=true := by
  apply group.finite_of_pages _ 2
  intro i hi
  change i < 4 at hi
  interval_cases i
  · exact region0
  · exact region1
  · exact region2
  · exact region3
theorem law {x : V} (hx : x.nn) : maskLaw table (group.real x)=true :=
  Group.sound entries_ok constraints_ok regions_ok hx
end B3Zero.G6
end

section
open K4Wire K4Linear K4Guard
namespace B3Zero.G7
def table : List (List (Nat × Nat)) := moves 5 (words 6 32 0x2802602502902702a02802602502302202102902702402a ++ words 6 8 0x2a02802902a)
def group : Group := ⟨((words 25 4 0x110000090000042000020)).map (atom 4 4),[⟨B3Data.root,affine 4 0x10000000000000000000000001,((words 4 32 0x15200050000211025000000000215201 ++ words 4 32 0x21800125608018500106556026052 ++ words 4 32 0x60005500501506100515000501006160)).map ref⟩,
⟨complement2,affine 4 0x100010000100000000000000000001,((words 2 12 0x4160d1)).map ref⟩], facts (words 3 3 0x17), rays (words 2 4 0x1f), cover (words 4 5 0x20810)⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem entry0 : group.entryCheck 0=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem entry1 : group.entryCheck 1=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem entries_ok : group.entries.all (Entry.valid group.atoms)=true := by
  apply group.entries_of_checks 2 (by decide +kernel)
  intro i hi
  change i < 2 at hi
  interval_cases i
  · exact entry0
  · exact entry1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem constraints_ok : allCores group.atoms group.clauses group.weights=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem region0 : group.page (maskLaw table) 2 0=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem region1 : group.page (maskLaw table) 2 1=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem region2 : group.page (maskLaw table) 2 2=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem region3 : group.page (maskLaw table) 2 3=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem regions_ok : group.finite (maskLaw table)=true := by
  apply group.finite_of_pages _ 2
  intro i hi
  change i < 4 at hi
  interval_cases i
  · exact region0
  · exact region1
  · exact region2
  · exact region3
theorem law {x : V} (hx : x.nn) : maskLaw table (group.real x)=true :=
  Group.sound entries_ok constraints_ok regions_ok hx
end B3Zero.G7
end

section
open OMA.S_oeis_a347637 OMA.A347637.Blocks OMA.A347637.Blocks.Oracle K4Linear K4Guard K4Wire
namespace B3Zero

def cs2 : List Counts := [⟨2,0,0,0⟩,⟨1,1,0,0⟩,⟨1,0,1,0⟩,⟨1,0,0,1⟩,⟨0,2,0,0⟩,⟨0,1,1,0⟩,⟨0,1,0,1⟩,⟨0,0,2,0⟩,⟨0,0,1,1⟩,⟨0,0,0,2⟩]
def secondPoint (k : Nat) (x : IPosition) : V := ⟨k,x 1,x 2,x 3,k⟩
def twoMatches : Prop := ∀ i q, cs2[i]?=some q → ∀ k a b c : Int,
  1≤ k → 0≤ a → a≤ b → b≤ c → c≤ k → (selected q k a b c k ↔ (complement2.eval ⟨k,a,b,c,k⟩).testBit i=false)

private theorem sameFirst (p : Pattern) (x : IPosition)
    (hab : intRelation p.ab (x 0) (x 1)) (hbc : intRelation p.bc (x 1) (x 2)) (hcd : intRelation p.cd (x 2) (x 3)) (j : Fin 4) : x (firsts p j)=x j := by
  obtain ⟨u,v,w,z⟩ := p
  cases u <;> cases v <;> cases w <;> fin_cases j <;> simp_all [intRelation,firsts]

private theorem normArgument (k : Nat) (x : IPosition) (i : Fin 4) (h0 : x 0=0) (h1 : x 0≤ x 1) (h2 : x 1≤ x 2) (h3 : x 2≤ x 3) (hz : x i=0) :
    ((fun v => if v=i then (k:Int) else x v) ∘ putLast i) = ![x 1,x 2,x 3,(k:Int)] := by
  fin_cases i
  · funext j; fin_cases j <;> rfl
  · change x 1=0 at hz
    funext j; fin_cases j <;> first | rfl | (change x 0=x 1; omega)
  · change x 2=0 at hz
    funext j; fin_cases j <;> first | rfl | (change x 0=x 1; omega) | (change x 1=x 2; omega)
  · change x 3=0 at hz
    funext j; fin_cases j <;> first | rfl | (change x 0=x 1; omega) | (change x 1=x 2; omega) | (change x 2=x 3; omega)

noncomputable def normCount (b : Position) := Wire.counts (remove b (least b) ∘ putLast (least b))
noncomputable def checkedRow (reps : List (Fin 4)) (table : List (List (Nat×Nat))) (p : Pattern) (b : Position) (i : Nat) : Bool :=
  if hasZero b p then
    let q := normCount b
    let j := cs2.idxOf q
    decide (B3Data.cs[i]?=some (Wire.counts b) ∧ cs2[j]?=some q ∧ table[i]?=some [(reps.length+1,j)])
  else Wire.rowOK B3Data.cs reps table b (firsts p) i

theorem physical (hm : twoMatches) (k : Nat) (b : Position) (x : IPosition) (p : Pattern)
    (reps : List (Fin 4)) (table : List (List (Nat×Nat))) (i : Nat)
    (hk : (1 : Int)≤ k) (h0 : x 0=0) (h1 : x 0≤ x 1) (h2 : x 1≤ x 2) (h3 : x 2≤ x 3) (h4 : x 3≤ k)
    (hab : intRelation p.ab (x 0) (x 1)) (hbc : intRelation p.bc (x 1) (x 2)) (hcd : intRelation p.cd (x 2) (x 3))
    (ck : checkedRow reps table p b i=true)
    (law : maskLaw table (((Wire.samplePoints k x reps).map B3Data.root.eval)++[complement2.eval (secondPoint k x)])=true) : rawCase k b p x := by
  by_cases hz : hasZero b p=true
  · simp only [rawCase,hz,if_true,rawNorm]
    let q := normCount b
    let j := cs2.idxOf q
    have ⟨hq,ht,hrow⟩ := of_decide_eq_true (show decide (B3Data.cs[i]?=some (Wire.counts b) ∧ cs2[j]?=some q ∧ table[i]?=some [(reps.length+1,j)])=true from by simpa only [checkedRow,hz,if_true,q,j] using ck)
    have pre := B3Data.represents i (Wire.counts b) hq k x
    have pos := of_decide_eq_true (Bool.and_eq_true_iff.mp hz).2
    have hh := sameFirst p x hab hbc hcd (least b)
    rw [pos,h0] at hh
    rw [normArgument k x (least b) h0 h1 h2 h3 hh.symm]
    have target := hm j q ht k (x 1) (x 2) (x 3) hk (by omega) h2 h3 h4
    change (selected (Wire.counts b) k (x 0) (x 1) (x 2) (x 3)) ↔ selected q k (x 1) (x 2) (x 3) k
    rw [pre,target]
    have rel := atBit law i [(reps.length+1,j)] (List.mk_mem_zipIdx_iff_getElem?.mpr hrow)
    let vs := (Wire.samplePoints k x reps).map B3Data.root.eval
    have hn : vs.length=reps.length+1 := by simp [vs,Wire.samplePoints]
    have hit : getBit (vs++[complement2.eval (secondPoint k x)]) (reps.length+1) j=(complement2.eval (secondPoint k x)).testBit j := by
      rw [←hn]; simp [getBit]
    change _ ↔ ∀ q∈[(reps.length+1,j)], ¬getBit (vs++[complement2.eval (secondPoint k x)]) q.1 q.2 = true at rel
    have front : getBit (((Wire.samplePoints k x reps).map B3Data.root.eval)++[complement2.eval (secondPoint k x)]) 0 i=(B3Data.root.eval (Wire.point k x)).testBit i := by simp [getBit,Wire.samplePoints]
    rw [front] at rel
    simp only [List.mem_singleton,forall_eq,hit,Bool.not_eq_true] at rel
    simpa only [secondPoint] using rel
  · simp only [rawCase,hz,if_false]
    exact Wire.physicalLawTail B3Data.represents [complement2.eval (secondPoint k x)] (by simpa only [checkedRow,hz,Bool.false_eq_true,if_false] using ck) law

end B3Zero
end

section
open K4Wire K4Guard K4Linear OMA.A347637.Blocks.Oracle
namespace B3Zero
private theorem atoms2 : complement2.atoms = [(A.le ⟨0,1,0,0,0⟩ (0)),(A.le ⟨1,0,-1,0,0⟩ (0)),(A.le ⟨0,0,-1,1,0⟩ (0)),(A.le ⟨-1,0,1,0,0⟩ (-2)),(A.le ⟨0,0,1,-1,0⟩ (-2)),(A.le ⟨1,0,0,-1,0⟩ (0)),(A.le ⟨1,0,0,-1,0⟩ (1)),(A.le ⟨0,-1,1,0,0⟩ (0)),(A.par ⟨0,1,1,1,0⟩),(A.le ⟨0,1,1,-1,0⟩ (-2)),(A.le ⟨0,1,1,-1,0⟩ (-1)),(A.le ⟨0,1,1,-1,0⟩ (0))] := rfl
private theorem rootform (g : Nat → Bool) : complement2.root.eval g = (if g 0 then (if g 1 then 1008 else (if g 2 then (if g 3 then 473 else 985) else (if g 4 then (if g 5 then 125 else (if g 6 then 893 else 381)) else (if g 5 then 765 else (if g 6 then 1021 else 509))))) else (if g 2 then (if g 5 then (if g 7 then 657 else 1009) else (if g 8 then (if g 6 then 840 else 328) else (if g 6 then 1023 else 511))) else (if g 5 then (if g 9 then 125 else (if g 10 then 765 else (if g 11 then 125 else (if g 8 then 125 else 765)))) else (if g 9 then (if g 6 then 893 else 381) else (if g 10 then (if g 6 then 1021 else 509) else (if g 11 then (if g 6 then 857 else 345) else (if g 8 then (if g 6 then 840 else 328) else (if g 6 then 1023 else 511)))))))) := rfl
private def simple2 (k a b c : Int) : Nat → Bool
  | 0 => decide (a ≤ 0)
  | 1 => decide (k + (-b) ≤ 0)
  | 2 => decide ((-b) + c ≤ 0)
  | 3 => decide ((-k) + b ≤ -2)
  | 4 => decide (b + (-c) ≤ -2)
  | 5 => decide (k + (-c) ≤ 0)
  | 6 => decide (k + (-c) ≤ 1)
  | 7 => decide ((-a) + b ≤ 0)
  | 8 => decide ((a + b + c) % 2 = 0)
  | 9 => decide (a + b + (-c) ≤ -2)
  | 10 => decide (a + b + (-c) ≤ -1)
  | 11 => decide (a + b + (-c) ≤ 0)
  | _ => false
private theorem simple2_flag (k a b c : Int) (i : Nat) (hi : i<12) :
    flags complement2.atoms ⟨k,a,b,c,k⟩ i = simple2 k a b c i := by
  rw [atoms2]
  interval_cases i <;> simp [flags,simple2,A.value,V.dot] <;> first | omega | congr 1 <;> omega
private noncomputable def original2 (k a b c : Int) : List Bool := by classical exact [decide (B2P0 k a b c k),decide (B2P1 k a b c k),decide (B2P2 k a b c k),decide (B2P3 k a b c k),decide (B2P4 k a b c k),decide (B2P5 k a b c k),decide (B2P6 k a b c k),decide (B2P7 k a b c k),decide (B2P8 k a b c k),decide (B2P9 k a b c k)]
private def bitRow2 (m : Nat) : List Bool := [!m.testBit 0,!m.testBit 1,!m.testBit 2,!m.testBit 3,!m.testBit 4,!m.testBit 5,!m.testBit 6,!m.testBit 7,!m.testBit 8,!m.testBit 9]
private theorem row125 : bitRow2 125 = [false,true,false,false,false,false,false,true,true,true] := by decide +kernel
private theorem row328 : bitRow2 328 = [true,true,true,false,true,true,false,true,false,true] := by decide +kernel
private theorem row345 : bitRow2 345 = [false,true,true,false,false,true,false,true,false,true] := by decide +kernel
private theorem row381 : bitRow2 381 = [false,true,false,false,false,false,false,true,false,true] := by decide +kernel
private theorem row473 : bitRow2 473 = [false,true,true,false,false,true,false,false,false,true] := by decide +kernel
private theorem row509 : bitRow2 509 = [false,true,false,false,false,false,false,false,false,true] := by decide +kernel
private theorem row511 : bitRow2 511 = [false,false,false,false,false,false,false,false,false,true] := by decide +kernel
private theorem row657 : bitRow2 657 = [false,true,true,true,false,true,true,false,true,false] := by decide +kernel
private theorem row765 : bitRow2 765 = [false,true,false,false,false,false,false,false,true,false] := by decide +kernel
private theorem row840 : bitRow2 840 = [true,true,true,false,true,true,false,true,false,false] := by decide +kernel
private theorem row857 : bitRow2 857 = [false,true,true,false,false,true,false,true,false,false] := by decide +kernel
private theorem row893 : bitRow2 893 = [false,true,false,false,false,false,false,true,false,false] := by decide +kernel
private theorem row985 : bitRow2 985 = [false,true,true,false,false,true,false,false,false,false] := by decide +kernel
private theorem row1008 : bitRow2 1008 = [true,true,true,true,false,false,false,false,false,false] := by decide +kernel
private theorem row1009 : bitRow2 1009 = [false,true,true,true,false,false,false,false,false,false] := by decide +kernel
private theorem row1021 : bitRow2 1021 = [false,true,false,false,false,false,false,false,false,false] := by decide +kernel
private theorem row1023 : bitRow2 1023 = [false,false,false,false,false,false,false,false,false,false] := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem normalized2 (k a b c : Int) (hk : 1≤ k) (ha : 0≤ a) (hab : a≤ b) (hbc : b≤ c) (hck : c≤ k) : original2 k a b c = bitRow2 (complement2.eval ⟨k,a,b,c,k⟩) := by
  rw [Classifier.eval,rootform]
  simp only [simple2_flag k a b c 0 (by decide),simple2_flag k a b c 1 (by decide),simple2_flag k a b c 2 (by decide),simple2_flag k a b c 3 (by decide),simple2_flag k a b c 4 (by decide),simple2_flag k a b c 5 (by decide),simple2_flag k a b c 6 (by decide),simple2_flag k a b c 7 (by decide),simple2_flag k a b c 8 (by decide),simple2_flag k a b c 9 (by decide),simple2_flag k a b c 10 (by decide),simple2_flag k a b c 11 (by decide),simple2,decide_eq_true_eq]
  split_ifs
  all_goals first | have h0 : ((a = 0) = True) := eq_true (by omega) | have h0 : ((a = 0) = False) := eq_false (by omega) | skip
  all_goals first | have h1 : ((b = k) = True) := eq_true (by omega) | have h1 : ((b = k) = False) := eq_false (by omega) | skip
  all_goals first | have h2 : ((c = k) = True) := eq_true (by omega) | have h2 : ((c = k) = False) := eq_false (by omega) | skip
  all_goals first | have h3 : ((k = k) = True) := eq_true (by omega) | have h3 : ((k = k) = False) := eq_false (by omega) | skip
  all_goals first | have h4 : ((((a + b) - c) ≤ (-2)) = True) := eq_true (by omega) | have h4 : ((((a + b) - c) ≤ (-2)) = False) := eq_false (by omega) | skip
  all_goals first | have h5 : ((((a + b) - c) = (-1)) = True) := eq_true (by omega) | have h5 : ((((a + b) - c) = (-1)) = False) := eq_false (by omega) | skip
  all_goals first | have h6 : ((((a + b) - c) = 0) = True) := eq_true (by omega) | have h6 : ((((a + b) - c) = 0) = False) := eq_false (by omega) | skip
  all_goals first | have h7 : (((((a + b) - c) % 2) = 0) = True) := eq_true (by omega) | have h7 : (((((a + b) - c) % 2) = 0) = False) := eq_false (by omega) | skip
  all_goals first | have h8 : ((b ≤ c) = True) := eq_true (by omega) | have h8 : ((b ≤ c) = False) := eq_false (by omega) | skip
  all_goals first | have h9 : ((b ≤ k) = True) := eq_true (by omega) | have h9 : ((b ≤ k) = False) := eq_false (by omega) | skip
  all_goals first | have h10 : ((b = c) = True) := eq_true (by omega) | have h10 : ((b = c) = False) := eq_false (by omega) | skip
  all_goals first | have h11 : ((c ≤ b) = True) := eq_true (by omega) | have h11 : ((c ≤ b) = False) := eq_false (by omega) | skip
  all_goals first | have h12 : ((c ≤ k) = True) := eq_true (by omega) | have h12 : ((c ≤ k) = False) := eq_false (by omega) | skip
  all_goals first | have h13 : ((k ≤ b) = True) := eq_true (by omega) | have h13 : ((k ≤ b) = False) := eq_false (by omega) | skip
  all_goals first | have h14 : ((k ≤ c) = True) := eq_true (by omega) | have h14 : ((k ≤ c) = False) := eq_false (by omega) | skip
  all_goals first | have h15 : ((c < (b - 1)) = True) := eq_true (by omega) | have h15 : ((c < (b - 1)) = False) := eq_false (by omega) | skip
  all_goals first | have h16 : ((k = (b - 1)) = True) := eq_true (by omega) | have h16 : ((k = (b - 1)) = False) := eq_false (by omega) | skip
  all_goals first | have h17 : ((b = 0) = True) := eq_true (by omega) | have h17 : ((b = 0) = False) := eq_false (by omega) | skip
  all_goals first | have h18 : ((a = b) = True) := eq_true (by omega) | have h18 : ((a = b) = False) := eq_false (by omega) | skip
  all_goals first | have h19 : ((b < (c - 1)) = True) := eq_true (by omega) | have h19 : ((b < (c - 1)) = False) := eq_false (by omega) | skip
  all_goals first | have h20 : ((k = (c - 1)) = True) := eq_true (by omega) | have h20 : ((k = (c - 1)) = False) := eq_false (by omega) | skip
  all_goals first | have h21 : ((c = 0) = True) := eq_true (by omega) | have h21 : ((c = 0) = False) := eq_false (by omega) | skip
  all_goals first | have h22 : ((c = b) = True) := eq_true (by omega) | have h22 : ((c = b) = False) := eq_false (by omega) | skip
  all_goals first | have h23 : ((b < (k - 1)) = True) := eq_true (by omega) | have h23 : ((b < (k - 1)) = False) := eq_false (by omega) | skip
  all_goals first | have h24 : ((c = (k - 1)) = True) := eq_true (by omega) | have h24 : ((c = (k - 1)) = False) := eq_false (by omega) | skip
  all_goals first | have h25 : (((c + 1) = k) = True) := eq_true (by omega) | have h25 : (((c + 1) = k) = False) := eq_false (by omega) | skip
  all_goals simp [*,original2,B2P0,B2P1,B2P2,B2P3,B2P4,B2P5,B2P6,B2P7,B2P8,B2P9,row125,row328,row345,row381,row473,row509,row511,row657,row765,row840,row857,row893,row985,row1008,row1009,row1021,row1023]

end B3Zero
end

section
open OMA.S_oeis_a347637 OMA.A347637.Blocks OMA.A347637.Blocks.Oracle K4Linear
namespace B3Zero
private theorem of_slot {p : Prop} [Decidable p] {b : Bool} (h : some (decide p)=some (!b)) : p ↔ b=false := by
  cases b <;> by_cases hp : p <;> simp_all
theorem twoMatches_ok : twoMatches := by
  classical
  intro i q hi k a b c hk ha hab hbc hck
  have he := normalized2 k a b c hk ha hab hbc hck
  obtain ⟨hlt,qe⟩ := List.getElem?_eq_some_iff.mp hi
  have bnd : i<10 := hlt
  subst q
  interval_cases i
  · exact of_slot (congrArg (fun xs : List Bool => xs[0]?) he)
  · exact of_slot (congrArg (fun xs : List Bool => xs[1]?) he)
  · exact of_slot (congrArg (fun xs : List Bool => xs[2]?) he)
  · exact of_slot (congrArg (fun xs : List Bool => xs[3]?) he)
  · exact of_slot (congrArg (fun xs : List Bool => xs[4]?) he)
  · exact of_slot (congrArg (fun xs : List Bool => xs[5]?) he)
  · exact of_slot (congrArg (fun xs : List Bool => xs[6]?) he)
  · exact of_slot (congrArg (fun xs : List Bool => xs[7]?) he)
  · exact of_slot (congrArg (fun xs : List Bool => xs[8]?) he)
  · exact of_slot (congrArg (fun xs : List Bool => xs[9]?) he)
end B3Zero
end

section
open OMA.S_oeis_a347637 OMA.A347637.Blocks OMA.A347637.Blocks.Oracle K4Wire K4Guard K4Linear
namespace B3Zero

def gap (b : Bool) : Int := if b then 0 else 1
def offset (p : Pattern) : Int := if p.ab && p.bc && p.cd then 1 else 0

def baseMatrix (p : Pattern) : Aff :=
  let a := gap p.ab
  let b := gap p.bc
  let c := gap p.cd
  ⟨⟨1,0,a,b,c⟩,.zero,⟨0,0,a,0,0⟩,⟨0,0,a,b,0⟩,⟨0,0,a,b,c⟩,
    ⟨a+b+c+offset p,0,a,a+b,a+b+c⟩⟩

def gaps (p : Pattern) (k : Nat) (x : IPosition) : V :=
  ⟨(k:Int)-x 3-offset p,0,if p.ab then 0 else x 1-x 0-1,
    if p.bc then 0 else x 2-x 1-1,if p.cd then 0 else x 3-x 2-1⟩

private theorem restored (p : Pattern) (k : Nat) (x : IPosition) (h0 : x 0=0) (hk : (1:Int)≤ k) (ht : x 3≤ k)
    (ha : intRelation p.ab (x 0) (x 1)) (hb : intRelation p.bc (x 1) (x 2)) (hc : intRelation p.cd (x 2) (x 3)) :
    (gaps p k x).nn ∧ (baseMatrix p).apply (gaps p k x)=Wire.point k x := by
  obtain ⟨a,b,c,z⟩ := p
  cases a <;> cases b <;> cases c <;> simp [intRelation] at ha hb hc <;>
    simp [gaps,baseMatrix,offset,gap,Aff.apply,V.zero,V.dot,V.nn,Wire.point,h0] <;> omega

def decMatrix (m : Aff) (j : Fin 4) : Aff :=
  {m with bias := ⟨m.bias.a,m.bias.b-(if j=0 then 1 else 0),m.bias.c-(if j=1 then 1 else 0),
    m.bias.d-(if j=2 then 1 else 0),m.bias.e-(if j=3 then 1 else 0)⟩}

def secondMatrix (m : Aff) : Aff :=
  ⟨m.r0,m.r2,m.r3,m.r4,m.r0,⟨m.bias.a,m.bias.c,m.bias.d,m.bias.e,m.bias.a⟩⟩

private theorem dec_restored {m : Aff} {z : V} {k : Nat} {x : IPosition} (h : m.apply z=Wire.point k x) (i : Fin 4) :
    (decMatrix m i).apply z=Wire.point k (decI x i) := by
  have e := V.mk.inj h
  fin_cases i <;> simp [decMatrix,Aff.apply,Wire.point,decI] at e ⊢ <;> omega

private theorem second_restored {m : Aff} {z : V} {k : Nat} {x : IPosition} (h : m.apply z=Wire.point k x) :
    (secondMatrix m).apply z=secondPoint k x := by
  have e := V.mk.inj h
  simp [secondMatrix,Aff.apply,Wire.point,secondPoint] at e ⊢
  tauto

def roles (p : Pattern) (reps : List (Fin 4)) : List (Classifier×Aff) :=
  (B3Data.root,baseMatrix p) :: (reps.map fun j => (B3Data.root,decMatrix (baseMatrix p) j)) ++ [(complement2,secondMatrix (baseMatrix p))]

def specs (g : Group) := g.entries.map fun d => (d.raw,d.matrix)

theorem coordinates {p : Pattern} {reps : List (Fin 4)} {g : Group} {tab : List (List (Nat×Nat))}
    (hs : specs g=roles p reps) (hl : ∀ {z : V}, z.nn → maskLaw tab (g.real z)=true)
    (k : Nat) (x : IPosition) (h0 : x 0=0) (hk : (1:Int)≤ k) (ht : x 3≤ k)
    (ha : intRelation p.ab (x 0) (x 1)) (hb : intRelation p.bc (x 1) (x 2)) (hc : intRelation p.cd (x 2) (x 3)) :
    maskLaw tab (((Wire.samplePoints k x reps).map B3Data.root.eval)++[complement2.eval (secondPoint k x)])=true := by
  let z := gaps p k x
  obtain ⟨hn,he⟩ := restored p k x h0 hk ht ha hb hc
  have hw := hl hn
  have em : g.real z = (specs g).map (fun q => q.1.eval (q.2.apply z)) := by simp [Group.real,specs,List.map_map,Function.comp_def]
  change maskLaw tab (g.real z)=true at hw
  rw [em,hs] at hw
  have de (j : Fin 4) := dec_restored he j
  have se := second_restored he
  simpa [roles,Wire.samplePoints,List.map_map,Function.comp_def,z,he,de,se] using hw

theorem family {p : Pattern} {reps : List (Fin 4)} {g : Group} {tab : List (List (Nat×Nat))}
    (hp : p.zero=true) (hs : specs g=roles p reps) (hl : ∀ {z : V}, z.nn → maskLaw tab (g.real z)=true)
    (ck : B3Data.cs.zipIdx.all (fun (q,i) => checkedRow reps tab p q.position i)=true)
    (hm : twoMatches) (k : Nat) (hk : 9≤ k) (ho : k%2=1) (q : Counts) (hq : q∈B3Data.cs) : OMA.A347637.Blocks.Oracle.law k (6*k+9) q p := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hq
  have hv := List.all_eq_true.mp ck (q,i) (List.mk_mem_zipIdx_iff_getElem?.mpr hi)
  apply law_of_inputs _ _ hk ho
  intro a b c d h
  have ha : (a:Int)=0 := by simpa only [hp,if_true] using h.zero
  exact physical hm k q.position (integers ![a,b,c,d]) p reps tab i h.k1 ha h.ab h.bc h.cd h.dk h.first h.second h.third hv (coordinates hs hl k _ ha h.k1 h.dk h.first h.second h.third)

end B3Zero
end

section
open OMA.A347637.Blocks OMA.A347637.Blocks.Oracle K4Wire K4Linear
namespace B3Zero.G0
private def pat : Pattern := ⟨false,false,false,true⟩
private def reps : List (Fin 4) := [1, 2, 3]
private theorem layout : specs group=roles pat reps := rfl
set_option maxRecDepth 8192 in
private theorem rowsOK : B3Data.cs.zipIdx.all (fun (q,i) => checkedRow reps table pat q.position i)=true := by decide +kernel
def smallFamily := @B3Zero.family pat reps group table rfl layout (@law) rowsOK
end B3Zero.G0
end

section
open OMA.A347637.Blocks OMA.A347637.Blocks.Oracle K4Wire K4Linear
namespace B3Zero.G1
private def pat : Pattern := ⟨false,false,true,true⟩
private def reps : List (Fin 4) := [1, 2]
private theorem layout : specs group=roles pat reps := rfl
set_option maxRecDepth 8192 in
private theorem rowsOK : B3Data.cs.zipIdx.all (fun (q,i) => checkedRow reps table pat q.position i)=true := by decide +kernel
def smallFamily := @B3Zero.family pat reps group table rfl layout (@law) rowsOK
end B3Zero.G1
end

section
open OMA.A347637.Blocks OMA.A347637.Blocks.Oracle K4Wire K4Linear
namespace B3Zero.G2
private def pat : Pattern := ⟨false,true,false,true⟩
private def reps : List (Fin 4) := [1, 3]
private theorem layout : specs group=roles pat reps := rfl
set_option maxRecDepth 8192 in
private theorem rowsOK : B3Data.cs.zipIdx.all (fun (q,i) => checkedRow reps table pat q.position i)=true := by decide +kernel
def smallFamily := @B3Zero.family pat reps group table rfl layout (@law) rowsOK
end B3Zero.G2
end

section
open OMA.A347637.Blocks OMA.A347637.Blocks.Oracle K4Wire K4Linear
namespace B3Zero.G3
private def pat : Pattern := ⟨false,true,true,true⟩
private def reps : List (Fin 4) := [1]
private theorem layout : specs group=roles pat reps := rfl
set_option maxRecDepth 8192 in
private theorem rowsOK : B3Data.cs.zipIdx.all (fun (q,i) => checkedRow reps table pat q.position i)=true := by decide +kernel
def smallFamily := @B3Zero.family pat reps group table rfl layout (@law) rowsOK
end B3Zero.G3
end

section
open OMA.A347637.Blocks OMA.A347637.Blocks.Oracle K4Wire K4Linear
namespace B3Zero.G4
private def pat : Pattern := ⟨true,false,false,true⟩
private def reps : List (Fin 4) := [2, 3]
private theorem layout : specs group=roles pat reps := rfl
set_option maxRecDepth 8192 in
private theorem rowsOK : B3Data.cs.zipIdx.all (fun (q,i) => checkedRow reps table pat q.position i)=true := by decide +kernel
def smallFamily := @B3Zero.family pat reps group table rfl layout (@law) rowsOK
end B3Zero.G4
end

section
open OMA.A347637.Blocks OMA.A347637.Blocks.Oracle K4Wire K4Linear
namespace B3Zero.G5
private def pat : Pattern := ⟨true,false,true,true⟩
private def reps : List (Fin 4) := [2]
private theorem layout : specs group=roles pat reps := rfl
set_option maxRecDepth 8192 in
private theorem rowsOK : B3Data.cs.zipIdx.all (fun (q,i) => checkedRow reps table pat q.position i)=true := by decide +kernel
def smallFamily := @B3Zero.family pat reps group table rfl layout (@law) rowsOK
end B3Zero.G5
end

section
open OMA.A347637.Blocks OMA.A347637.Blocks.Oracle K4Wire K4Linear
namespace B3Zero.G6
private def pat : Pattern := ⟨true,true,false,true⟩
private def reps : List (Fin 4) := [3]
private theorem layout : specs group=roles pat reps := rfl
set_option maxRecDepth 8192 in
private theorem rowsOK : B3Data.cs.zipIdx.all (fun (q,i) => checkedRow reps table pat q.position i)=true := by decide +kernel
def smallFamily := @B3Zero.family pat reps group table rfl layout (@law) rowsOK
end B3Zero.G6
end

section
open OMA.A347637.Blocks OMA.A347637.Blocks.Oracle K4Wire K4Linear
namespace B3Zero.G7
private def pat : Pattern := ⟨true,true,true,true⟩
private def reps : List (Fin 4) := []
private theorem layout : specs group=roles pat reps := rfl
set_option maxRecDepth 8192 in
private theorem rowsOK : B3Data.cs.zipIdx.all (fun (q,i) => checkedRow reps table pat q.position i)=true := by decide +kernel
def smallFamily := @B3Zero.family pat reps group table rfl layout (@law) rowsOK
end B3Zero.G7
end

section
open OMA.A347637.Blocks OMA.A347637.Blocks.Oracle
namespace B3Data
theorem small_zero_of_sum (k : Nat) (hk : 9≤ k) (ho : k%2=1) (q : Counts) (hs : q.q0+q.q1+q.q2+q.q3=3) (p : Pattern) (hz : p.zero=true) : OMA.A347637.Blocks.Oracle.law k (6*k+9) q p := by
  have hq := mem_of_sum q hs
  obtain ⟨u,v,w,z⟩ := p
  change z=true at hz
  subst z
  cases u <;> cases v <;> cases w
  · exact B3Zero.G0.smallFamily B3Zero.twoMatches_ok k hk ho q hq
  · exact B3Zero.G1.smallFamily B3Zero.twoMatches_ok k hk ho q hq
  · exact B3Zero.G2.smallFamily B3Zero.twoMatches_ok k hk ho q hq
  · exact B3Zero.G3.smallFamily B3Zero.twoMatches_ok k hk ho q hq
  · exact B3Zero.G4.smallFamily B3Zero.twoMatches_ok k hk ho q hq
  · exact B3Zero.G5.smallFamily B3Zero.twoMatches_ok k hk ho q hq
  · exact B3Zero.G6.smallFamily B3Zero.twoMatches_ok k hk ho q hq
  · exact B3Zero.G7.smallFamily B3Zero.twoMatches_ok k hk ho q hq
end B3Data
end

section
open OMA.A347637.Blocks OMA.A347637.Blocks.Oracle
namespace B3Data
theorem three (k : Nat) (hk : 9≤ k) (ho : k%2=1) (q : Counts)
    (hs : q.q0+q.q1+q.q2+q.q3=3) (p : Pattern) : OMA.A347637.Blocks.Oracle.law k (6*k+9) q p := by
  cases hz : p.zero with
  | false => exact positive_of_sum k hk ho q hs p hz
  | true => exact small_zero_of_sum k hk ho q hs p hz
end B3Data
end
end

section
section
open K4Wire K4Linear K4Guard
namespace B3Data.Atlas

def canon : A → A
  | .le w c => .le w c
  | .par w => .par (rem w)

theorem canon_value (x : V) (a : A) : (canon a).value x=a.value x := by
  cases a with
  | le => rfl
  | par w => simp only [canon,A.value,← dot_rem]

def same : A → A → Bool
  | .le w c, .le v d => decide (w=v ∧ c=d)
  | .par w, .par v => decide (w=v)
  | _,_ => false

theorem same_ok {a b : A} (h : same a b=true) : a=b := by
  cases a <;> cases b <;> simp_all [same]

def ids : List Nat := [70, 61, 32, 31, 30, 77, 82, 84, 60, 58, 41, 33, 40, 36, 34, 62, 35, 39, 37, 71, 38, 57, 51, 50, 22, 31, 85, 95, 16, 43, 42, 96, 45, 44, 49, 47, 46, 97, 48, 44, 31, 87, 86, 98, 112, 28, 31, 88, 99, 56, 53, 52, 55, 54, 59, 73, 72, 100, 101, 102, 83, 69, 75, 74, 78, 89, 103, 90, 104, 68, 65, 64, 62, 91, 105, 63, 62, 106, 44, 80, 92, 107, 93, 108, 31, 67, 66, 81, 109, 110, 54, 42, 94, 76, 111, 79]

def key (j : Nat) := ids[j]?.getD 0

def shifted : Tree := root.root.rename fun j => .fwd (key j)

private theorem indices : (List.range 96).all (fun i =>
    same (canon (root.atoms[i]?.getD (.le .zero (-1)))) (K4Atlas.fastAtom (key i)))=true := by decide +kernel
private theorem bounded : root.root.bounded 96=true := by decide +kernel

theorem aligned (x : V) : root.eval x=shifted.eval (flags K4Atlas.atoms x) := by
  apply Tree.rename_ok _ bounded
  intro i hi
  have hv := same_ok ((List.all_eq_true.mp indices) i (List.mem_range.mpr hi))
  rw [K4Atlas.fastAtom_ok] at hv
  change (root.atoms[i]?.getD (.le .zero (-1))).value x=(K4Atlas.atoms[key i]?.getD (.le .zero (-1))).value x
  rw [←hv,canon_value]

private theorem walk_small (g : Nat → Bool) (fuel i : Nat) : K4Atlas.walk g fuel i<2 := by
  induction fuel generalizing i with
  | zero => exact Nat.mod_lt _ (by decide)
  | succ fuel ih =>
    unfold K4Atlas.walk
    split
    · assumption
    · dsimp only
      split <;> apply ih

private theorem bit0 {i : Nat} (h : i<2) : i.testBit 0=decide (i=1) := by
  have : i=0 ∨ i=1 := by omega
  rcases this with rfl|rfl <;> decide

def small (i : Nat) := K4Atlas.fastTree K4Atlas.depth (K4Atlas.fastRoot 3 i)

theorem target (i : Nat) (x : V) : ((small i).eval (flags K4Atlas.atoms x)).testBit 0=K4Atlas.classify 3 i x := by
  unfold small K4Atlas.classify
  rw [K4Atlas.fastRoot_ok,K4Atlas.fastTree_ok,← K4Atlas.walk_eq]
  exact bit0 (walk_small _ _ _)

theorem of_match {i : Nat} (h : shifted.project i=(small i).project 0) (x : V) :
    (root.eval x).testBit i=K4Atlas.classify 3 i x := by
  rw [aligned,←target]
  apply Bool.eq_iff_iff.mpr
  rw [←Tree.project_ok,←Tree.project_ok,h]
end B3Data.Atlas
end

section
open K4Guard K4Linear
namespace B3Data.Atlas
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem page0 : shifted.project 0=(small 0).project 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem page1 : shifted.project 1=(small 1).project 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem page2 : shifted.project 2=(small 2).project 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem page3 : shifted.project 3=(small 3).project 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem page4 : shifted.project 4=(small 4).project 0 := by decide +kernel
end B3Data.Atlas
end

section
open K4Guard K4Linear
namespace B3Data.Atlas
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem page5 : shifted.project 5=(small 5).project 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem page6 : shifted.project 6=(small 6).project 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem page7 : shifted.project 7=(small 7).project 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem page8 : shifted.project 8=(small 8).project 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem page9 : shifted.project 9=(small 9).project 0 := by decide +kernel
end B3Data.Atlas
end

section
open K4Guard K4Linear
namespace B3Data.Atlas
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem page10 : shifted.project 10=(small 10).project 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem page11 : shifted.project 11=(small 11).project 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem page12 : shifted.project 12=(small 12).project 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem page13 : shifted.project 13=(small 13).project 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem page14 : shifted.project 14=(small 14).project 0 := by decide +kernel
end B3Data.Atlas
end

section
open K4Guard K4Linear
namespace B3Data.Atlas
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem page15 : shifted.project 15=(small 15).project 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem page16 : shifted.project 16=(small 16).project 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem page17 : shifted.project 17=(small 17).project 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem page18 : shifted.project 18=(small 18).project 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem page19 : shifted.project 19=(small 19).project 0 := by decide +kernel
end B3Data.Atlas
end

section
open OMA.S_oeis_a347637 K4Linear OMA.A347637.Blocks OMA.A347637.Blocks.Oracle
namespace B3Data
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem atlas_eq (i : Nat) (hi : i<20) (x : V) : (root.eval x).testBit i=K4Atlas.classify 3 i x := by
  interval_cases i
  · exact Atlas.of_match Atlas.page0 x
  · exact Atlas.of_match Atlas.page1 x
  · exact Atlas.of_match Atlas.page2 x
  · exact Atlas.of_match Atlas.page3 x
  · exact Atlas.of_match Atlas.page4 x
  · exact Atlas.of_match Atlas.page5 x
  · exact Atlas.of_match Atlas.page6 x
  · exact Atlas.of_match Atlas.page7 x
  · exact Atlas.of_match Atlas.page8 x
  · exact Atlas.of_match Atlas.page9 x
  · exact Atlas.of_match Atlas.page10 x
  · exact Atlas.of_match Atlas.page11 x
  · exact Atlas.of_match Atlas.page12 x
  · exact Atlas.of_match Atlas.page13 x
  · exact Atlas.of_match Atlas.page14 x
  · exact Atlas.of_match Atlas.page15 x
  · exact Atlas.of_match Atlas.page16 x
  · exact Atlas.of_match Atlas.page17 x
  · exact Atlas.of_match Atlas.page18 x
  · exact Atlas.of_match Atlas.page19 x
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem scalarMatches : Wire.scalarRepresents cs (K4Atlas.classify 3) := by
  intro i q h k x
  obtain ⟨hi,_⟩ := List.getElem?_eq_some_iff.mp h
  have hh := represents i q h k x
  rwa [atlas_eq i hi] at hh
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem atlasRank : Wire.rankOK cs=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem atlas_mem (q : Counts) (hq : q.q0+q.q1+q.q2+q.q3=3) : q∈cs := by
  obtain ⟨a,b,c,d⟩ := q
  change a+b+c+d=3 at hq
  have check : ∀ a b c d : Fin 4, (a : Nat)+b+c+d=3 → (⟨a,b,c,d⟩ : Counts) ∈ cs := by decide +kernel
  exact check ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ ⟨d,by omega⟩ hq
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem read_of_sum (k : Nat) (b r : Position) (hs : b 0+b 1+b 2+b 3=3) :
    read k b (integers r) ↔ K4Atlas.classify 3 ((b 1+b 2+b 3+2).choose 3 + (b 2+b 3+1).choose 2 + b 3)
      ⟨k,r 0,r 1,r 2,r 3⟩=true :=
  Wire.readsRank scalarMatches atlasRank k b (atlas_mem _ hs) (integers r)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem verdict_of_sum (k : Nat) (b r : Position) (hs : b 0+b 1+b 2+b 3=3) :
    verdict k b r ↔ K4Atlas.classify 3 ((b 1+b 2+b 3+2).choose 3 + (b 2+b 3+1).choose 2 + b 3)
      ⟨k,r 0,r 1,r 2,r 3⟩=true := by
  have hb : 2≤∑ i,b i := by rw [Fin.sum_univ_four]; omega
  exact (read_eq_verdict k r hb).trans (read_of_sum k b r hs)
end B3Data
end
end

section
section
open OMA.S_oeis_a347637 OMA.A347637 OMA.A347637.Blocks OMA.A347637.Blocks.Oracle
namespace K4Two
/- The ten two-block placements are indexed by the lexicographic order of their occupied heap pairs. -/
def counts : List Counts := [⟨2,0,0,0⟩,⟨1,1,0,0⟩,⟨1,0,1,0⟩,⟨1,0,0,1⟩,⟨0,2,0,0⟩,⟨0,1,1,0⟩,⟨0,1,0,1⟩,⟨0,0,2,0⟩,⟨0,0,1,1⟩,⟨0,0,0,2⟩]
def placement (j : Nat) : Counts := counts[j]?.getD ⟨0,0,0,0⟩
def pat (s : Nat) : Pattern := ⟨s.testBit 2,s.testBit 1,s.testBit 0,false⟩
def pred : Nat → Int → Int → Int → Int → Int → Prop
  | 0 => B2P0
  | 1 => B2P1
  | 2 => B2P2
  | 3 => B2P3
  | 4 => B2P4
  | 5 => B2P5
  | 6 => B2P6
  | 7 => B2P7
  | 8 => B2P8
  | _ => B2P9
/- Each successor is encoded by ten times the decremented residual index plus its placement. -/
def rows : List (List Nat) :=
  [[1,2,3],[4,5,6,10,12,13],[5,7,8,20,21,23],[6,8,9,30,31,32],[11,15,16],
   [12,17,18,21,24,26],[13,18,19,31,34,35],[22,25,28],[23,26,29,32,35,37],[33,36,38],
   [1,2,3],[4,5,6,10,12,13],[5,7,8,20,21,23],[6,8,9,20,21,23],[11,15,16],
   [12,17,18,21,24,26],[13,18,19,21,24,26],[22,25,28],[23,26,29,23,26,29],[22,25,28],
   [1,2,3],[4,5,6,10,12,13],[5,7,8,10,12,13],[6,8,9,30,31,32],[11,15,16],
   [12,17,18,12,17,18],[13,18,19,31,34,35],[11,15,16],[13,18,19,32,35,37],[33,36,38],
   [1,2,3],[4,5,6,10,12,13],[5,7,8,10,12,13],[6,8,9,10,13,12],[11,15,16],
   [12,17,18,12,17,18],[13,18,19,13,19,18],[11,15,16],[13,18,19,12,18,17],[11,16,15],
   [1,2,3],[4,5,6,4,5,6],[5,7,8,20,21,23],[6,8,9,30,31,32],[1,2,3],
   [5,7,8,21,24,26],[6,8,9,31,34,35],[22,25,28],[23,26,29,32,35,37],[33,36,38],
   [1,2,3],[4,5,6,4,5,6],[5,7,8,20,21,23],[6,8,9,20,21,23],[1,2,3],
   [5,7,8,21,24,26],[6,8,9,21,24,26],[22,25,28],[23,26,29,23,26,29],[22,25,28],
   [1,2,3],[4,5,6,4,5,6],[5,7,8,7,5,8],[6,8,9,30,31,32],[1,2,3],
   [5,7,8,5,4,6],[6,8,9,31,34,35],[2,1,3],[8,6,9,32,35,37],[33,36,38],
   [1,2,3],[4,5,6,4,5,6],[5,7,8,7,5,8],[6,8,9,9,6,8],[1,2,3],
   [5,7,8,5,4,6],[6,8,9,6,4,5],[2,1,3],[8,6,9,8,5,7],[3,1,2]]
def successors (s j : Nat) := rows[10*s+j]?.getD []
def child (k a b c d : Int) (n : Nat) : Prop :=
  match n/10 with
  | 0 => pred (n%10) k (a-1) b c d
  | 1 => pred (n%10) k a (b-1) c d
  | 2 => pred (n%10) k a b (c-1) d
  | _ => pred (n%10) k a b c (d-1)
def scalar (s j : Nat) (k a b c d : Int) : Prop :=
  pred j k a b c d ↔ AllCases (fun n => ¬child k a b c d n) (successors s j)
def recurrence (s j : Nat) : Prop := ∀ k a b c d : Int, 1≤ k → 1≤ a → a≤ b → b≤ c → c≤ d → d≤ k →
  intRelation (pat s).ab a b → intRelation (pat s).bc b c → intRelation (pat s).cd c d →
  scalar s j k a b c d

set_option maxHeartbeats 5000000 in
/- Every row is the ordinary physical move list, including permutations at tied residuals. -/
theorem wired (s : Fin 8) (j : Fin 10) (k a b c d : Nat) :
    rawCase k (placement j).position (pat s) (integers ![a,b,c,d]) ↔ scalar s j k a b c d := by
  fin_cases s <;> fin_cases j <;> rfl

theorem of_recurrence (H : ∀ s : Fin 8, ∀ j : Fin 10, recurrence s j)
    (k : Nat) (hk : 9≤ k) (ho : k%2=1) (q : Counts) (hs : q.q0+q.q1+q.q2+q.q3=2)
    (p : Pattern) : law k (6*k+9) q p := by
  cases p with
  | mk u v w zero =>
    cases zero
    · have qmem : ∃ j : Fin 10, placement j=q := by
        obtain ⟨a,b,c,d⟩ := q
        change a+b+c+d=2 at hs
        have hall : ∀ a b c d : Fin 3, (a : Nat)+b+c+d=2 →
          ∃ j : Fin 10, placement j=⟨a,b,c,d⟩ := by decide +kernel
        exact hall ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ ⟨d,by omega⟩ hs
      have ppat : ∃ s : Fin 8, pat s=⟨u,v,w,false⟩ := by
        cases u <;> cases v <;> cases w <;> decide
      obtain ⟨j,rfl⟩ := qmem
      obtain ⟨s,he⟩ := ppat
      rw [←he]
      apply law_of_inputs _ _ hk ho
      intro a b c d h
      exact (wired s j k a b c d).mpr
        (H s j k a b c d h.k1 (h.a1 rfl) h.ab h.bc h.cd h.dk h.first h.second h.third)
    · have hsum : (∑ i,q.position i)=2 := by
        simpa [Counts.position,Fin.sum_univ_succ,Nat.add_assoc] using hs
      simp [law,needed,hsum]

set_option maxHeartbeats 8000000 in
theorem laws0 : ∀ j : Fin 10, recurrence 0 j.val := by
  intro j
  fin_cases j
  all_goals
    intro k a b c d hk h1 hab hbc hcd hdk hp hq hr
    simp [pat,intRelation] at hp hq hr
    simp [scalar,successors,rows,AllCases,child,pred,B2P0,B2P1,B2P2,B2P3,B2P4,B2P5,B2P6,B2P7,B2P8,B2P9]
    first | grind | (try simp (disch := omega); all_goals grind (splits := 35))

set_option maxHeartbeats 8000000 in
theorem laws1 : ∀ j : Fin 10, recurrence 1 j.val := by
  intro j
  fin_cases j
  all_goals
    intro k a b c d hk h1 hab hbc hcd hdk hp hq hr
    simp [pat,intRelation] at hp hq hr
    simp [scalar,successors,rows,AllCases,child,pred,B2P0,B2P1,B2P2,B2P3,B2P4,B2P5,B2P6,B2P7,B2P8,B2P9]
    grind

set_option maxHeartbeats 8000000 in
theorem laws2 : ∀ j : Fin 10, recurrence 2 j.val := by
  intro j
  fin_cases j
  all_goals
    intro k a b c d hk h1 hab hbc hcd hdk hp hq hr
    simp [pat,intRelation] at hp hq hr
    simp [scalar,successors,rows,AllCases,child,pred,B2P0,B2P1,B2P2,B2P3,B2P4,B2P5,B2P6,B2P7,B2P8,B2P9]
    grind

set_option maxHeartbeats 8000000 in
theorem laws3 : ∀ j : Fin 10, recurrence 3 j.val := by
  intro j
  fin_cases j
  all_goals
    intro k a b c d hk h1 hab hbc hcd hdk hp hq hr
    simp [pat,intRelation] at hp hq hr
    simp [scalar,successors,rows,AllCases,child,pred,B2P0,B2P1,B2P2,B2P3,B2P4,B2P5,B2P6,B2P7,B2P8,B2P9]
    grind

set_option maxHeartbeats 8000000 in
theorem laws4 : ∀ j : Fin 10, recurrence 4 j.val := by
  intro j
  fin_cases j
  all_goals
    intro k a b c d hk h1 hab hbc hcd hdk hp hq hr
    simp [pat,intRelation] at hp hq hr
    simp [scalar,successors,rows,AllCases,child,pred,B2P0,B2P1,B2P2,B2P3,B2P4,B2P5,B2P6,B2P7,B2P8,B2P9]
    first | grind | (try simp (disch := omega); all_goals grind (splits := 35))

set_option maxHeartbeats 8000000 in
theorem laws5 : ∀ j : Fin 10, recurrence 5 j.val := by
  intro j
  fin_cases j
  all_goals
    intro k a b c d hk h1 hab hbc hcd hdk hp hq hr
    simp [pat,intRelation] at hp hq hr
    simp [scalar,successors,rows,AllCases,child,pred,B2P0,B2P1,B2P2,B2P3,B2P4,B2P5,B2P6,B2P7,B2P8,B2P9]
    grind

set_option maxHeartbeats 8000000 in
theorem laws6 : ∀ j : Fin 10, recurrence 6 j.val := by
  intro j
  fin_cases j
  all_goals
    intro k a b c d hk h1 hab hbc hcd hdk hp hq hr
    simp [pat,intRelation] at hp hq hr
    simp [scalar,successors,rows,AllCases,child,pred,B2P0,B2P1,B2P2,B2P3,B2P4,B2P5,B2P6,B2P7,B2P8,B2P9]
    grind

set_option maxHeartbeats 8000000 in
theorem laws7 : ∀ j : Fin 10, recurrence 7 j.val := by
  intro j
  fin_cases j
  all_goals
    intro k a b c d hk h1 hab hbc hcd hdk hp hq hr
    simp [pat,intRelation] at hp hq hr
    simp [scalar,successors,rows,AllCases,child,pred,B2P0,B2P1,B2P2,B2P3,B2P4,B2P5,B2P6,B2P7,B2P8,B2P9]
    grind

theorem two (k : Nat) (hk : 9≤ k) (ho : k%2=1) (q : Counts)
    (hs : q.q0+q.q1+q.q2+q.q3=2) (p : Pattern) : law k (6*k+9) q p := by
  apply of_recurrence _ k hk ho q hs p
  intro s
  fin_cases s
  · exact laws0
  · exact laws1
  · exact laws2
  · exact laws3
  · exact laws4
  · exact laws5
  · exact laws6
  · exact laws7
end K4Two
end
end

section
open OMA.S_oeis_a347637

namespace OMA.A347637.OneEmpty

def splitB (k a b c : ℕ) : Position := ![0,c,k+a,k+b]
def stackB (k x y z : ℕ) : Position := ![0,x,y,2*k+z]
def splitP (a b c : ℕ) : Prop := a=b ∧ (a=0 ∨ a≠c)
def stackP (x y z : ℕ) : Prop := min x y < z-1 ∧ max x y ≠ z-1

private theorem reorder {k : ℕ} {p q : Position} (r : Fin 4 → Fin 4)
    (hb : Function.Bijective r) (he : ∀ i, p (r i)=q i) :
    nextWins k p = nextWins k q := by
  let σ : LabelPerm := Equiv.ofBijective r hb
  rw [← relabel_outcome k p σ, show p ∘ σ=q from funext he]

private theorem single4 {k x y z w : ℕ} (hx : x≤ k) (hy : y≤ k) (hz : z≤ k) (hw : w≤ k) :
    nextWins k (![x,y,z,k+w] : Position) = false ↔ w≤ x ∧ w≤ y ∧ w≤ z := by
  let r : Position := ![x,y,z,w]
  have hr (i : Fin 4) : r i ≤ k := by fin_cases i <;> simp [r] <;> omega
  have he : (![x,y,z,k+w] : Position) = SingleToken.board k r 3 := by
    funext v; fin_cases v <;> simp [r,SingleToken.board]
  rw [he,SingleToken.loses_iff_min k r 3 hr]
  constructor
  · intro h
    exact ⟨h 0,h 1,h 2⟩
  · rintro ⟨h₁,h₂,h₃⟩ v
    fin_cases v <;> simp [r] <;> omega

private theorem split_swap (k a b c : ℕ) :
    nextWins k (splitB k a b c) = nextWins k (splitB k b a c) := by
  apply reorder ![0,1,3,2] (by decide)
  intro i; fin_cases i <;> rfl

private def L (k : ℕ) (p : Position) (i j : Fin 4) := nextWins k (move k p i j)=false

private theorem split_options {k a b c : ℕ} (ha : 0< a) (hb : 0< b) (hc : c≤ k) :
    let p := splitB k a b c
    nextWins k p=true ↔ L k p 2 0 ∨ L k p 2 1 ∨ L k p 2 3 ∨
      L k p 3 0 ∨ L k p 3 1 ∨ L k p 3 2 := by
  dsimp only
  rw [TwoEmpty.wins_iff]
  constructor
  · rintro ⟨i,j,hn,hi,hl⟩
    fin_cases i <;> fin_cases j <;> simp [splitB] at hi hn <;> try omega
    all_goals unfold L; tauto
  · rintro (h|h|h|h|h|h)
    · exact ⟨2,0,by decide,by simp [splitB]; omega,h⟩
    · exact ⟨2,1,by decide,by simp [splitB]; omega,h⟩
    · exact ⟨2,3,by decide,by simp [splitB]; omega,h⟩
    · exact ⟨3,0,by decide,by simp [splitB]; omega,h⟩
    · exact ⟨3,1,by decide,by simp [splitB]; omega,h⟩
    · exact ⟨3,2,by decide,by simp [splitB]; omega,h⟩

private theorem stack_options {k x y z : ℕ} (hk : 0< k) (hx : x≤ k) (hy : y≤ k) :
    let p := stackB k x y z
    nextWins k p=true ↔ L k p 3 0 ∨ L k p 3 1 ∨ L k p 3 2 := by
  dsimp only
  rw [TwoEmpty.wins_iff]
  constructor
  · rintro ⟨i,j,hn,hi,hl⟩
    fin_cases i <;> fin_cases j <;> simp [stackB] at hi hn <;> try omega
    all_goals unfold L; tauto
  · rintro (h|h|h)
    · exact ⟨3,0,by decide,by simp [stackB]; omega,h⟩
    · exact ⟨3,1,by decide,by simp [stackB]; omega,h⟩
    · exact ⟨3,2,by decide,by simp [stackB]; omega,h⟩

/- Both board forms admit a mutual induction on the sum of their residuals.
A move into the empty heap leaves at most one transferable block. -/
private theorem both (k : ℕ) (hk : 0< k) (n : ℕ) :
    (∀ a b c, a+b+c=n → a≤ k → b≤ k → c≤ k →
      (nextWins k (splitB k a b c)=false ↔ splitP a b c)) ∧
    (∀ x y z, x+y+z=n → x≤ k → y≤ k → z≤ k →
      (nextWins k (stackB k x y z)=false ↔ stackP x y z)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    constructor
    · intro a b c hsum ha hb hc
      by_cases h0 : a=0
      · subst a
        change nextWins k (![0,c,k,k+b] : Position)=false ↔ _
        rw [single4 (by omega) hc le_rfl hb]
        unfold splitP
        omega
      by_cases hb0 : b=0
      · subst b
        rw [split_swap]
        change nextWins k (![0,c,k,k+a] : Position)=false ↔ _
        rw [single4 (by omega) hc le_rfl ha]
        unfold splitP
        omega
      have hopt := split_options (k:=k) (by omega : 0< a) (by omega : 0< b) hc
      dsimp only at hopt
      have h20 : L k (splitB k a b c) 2 0 ↔ (b)≤(k) ∧ (b)≤(c) ∧ (b)≤(a-1) := by
        have he : nextWins k (move k (splitB k a b c) 2 0) = nextWins k (![k,c,a-1,k+(b)] : Position) := by
          apply reorder ![0,1,2,3] (by decide)
          intro v; fin_cases v <;> simp [splitB, move]; omega
        rw [L,he]
        exact single4 (by omega) (by omega) (by omega) (by omega)
      have h21 : L k (splitB k a b c) 2 1 ↔ splitP (c) (b) (a-1) := by
        have he : nextWins k (move k (splitB k a b c) 2 1) = nextWins k (splitB k (c) (b) (a-1)) := by
          apply reorder ![0,2,1,3] (by decide)
          intro v; fin_cases v <;> simp [splitB, move] <;> omega
        rw [L,he]
        exact (ih ((c)+(b)+(a-1)) (by omega)).1 _ _ _ rfl (by omega) (by omega) (by omega)
      have h23 : L k (splitB k a b c) 2 3 ↔ stackP (c) (a-1) (b) := by
        have he : nextWins k (move k (splitB k a b c) 2 3) = nextWins k (stackB k (c) (a-1) (b)) := by
          apply reorder ![0,1,2,3] (by decide)
          intro v; fin_cases v <;> simp [splitB, stackB, move] <;> omega
        rw [L,he]
        exact (ih ((c)+(a-1)+(b)) (by omega)).2 _ _ _ rfl (by omega) (by omega) (by omega)
      have h30 : L k (splitB k a b c) 3 0 ↔ (a)≤(k) ∧ (a)≤(c) ∧ (a)≤(b-1) := by
        have he : nextWins k (move k (splitB k a b c) 3 0) = nextWins k (![k,c,b-1,k+(a)] : Position) := by
          apply reorder ![0,1,3,2] (by decide)
          intro v; fin_cases v <;> simp [splitB, move]; omega
        rw [L,he]
        exact single4 (by omega) (by omega) (by omega) (by omega)
      have h31 : L k (splitB k a b c) 3 1 ↔ splitP (a) (c) (b-1) := by
        have he : nextWins k (move k (splitB k a b c) 3 1) = nextWins k (splitB k (a) (c) (b-1)) := by
          apply reorder ![0,3,2,1] (by decide)
          intro v; fin_cases v <;> simp [splitB, move] <;> omega
        rw [L,he]
        exact (ih ((a)+(c)+(b-1)) (by omega)).1 _ _ _ rfl (by omega) (by omega) (by omega)
      have h32 : L k (splitB k a b c) 3 2 ↔ stackP (c) (b-1) (a) := by
        have he : nextWins k (move k (splitB k a b c) 3 2) = nextWins k (stackB k (c) (b-1) (a)) := by
          apply reorder ![0,1,3,2] (by decide)
          intro v; fin_cases v <;> simp [splitB, stackB, move] <;> omega
        rw [L,he]
        exact (ih ((c)+(b-1)+(a)) (by omega)).2 _ _ _ rfl (by omega) (by omega) (by omega)
      rw [h20,h21,h23,h30,h31,h32] at hopt
      unfold splitP stackP at *
      cases hw : nextWins k (splitB k a b c) <;> simp [hw] at hopt ⊢ <;> omega
    · intro x y z hsum hx hy hz
      by_cases h0 : z=0
      · subst z
        have he : stackB k x y 0 = (![0,x,y,k+k] : Position) := by
          funext v; fin_cases v <;> simp [stackB]; omega
        rw [he,single4 (by omega) hx hy le_rfl]
        unfold stackP
        omega
      have hopt := stack_options (z:=z) hk hx hy
      dsimp only at hopt
      have h30 : L k (stackB k x y z) 3 0 ↔ (z-1)≤(k) ∧ (z-1)≤(x) ∧ (z-1)≤(y) := by
        have he : nextWins k (move k (stackB k x y z) 3 0) = nextWins k (![k,x,y,k+(z-1)] : Position) := by
          apply reorder ![0,1,2,3] (by decide)
          intro v; fin_cases v <;> simp [stackB, move]; omega
        rw [L,he]
        exact single4 (by omega) (by omega) (by omega) (by omega)
      have h31 : L k (stackB k x y z) 3 1 ↔ splitP (x) (z-1) (y) := by
        have he : nextWins k (move k (stackB k x y z) 3 1) = nextWins k (splitB k (x) (z-1) (y)) := by
          apply reorder ![0,2,1,3] (by decide)
          intro v; fin_cases v <;> simp [splitB, stackB, move] <;> omega
        rw [L,he]
        exact (ih ((x)+(z-1)+(y)) (by omega)).1 _ _ _ rfl (by omega) (by omega) (by omega)
      have h32 : L k (stackB k x y z) 3 2 ↔ splitP (y) (z-1) (x) := by
        have he : nextWins k (move k (stackB k x y z) 3 2) = nextWins k (splitB k (y) (z-1) (x)) := by
          apply reorder ![0,1,2,3] (by decide)
          intro v; fin_cases v <;> simp [splitB, stackB, move] <;> omega
        rw [L,he]
        exact (ih ((y)+(z-1)+(x)) (by omega)).1 _ _ _ rfl (by omega) (by omega) (by omega)
      rw [h30,h31,h32] at hopt
      unfold stackP splitP at *
      cases hw : nextWins k (stackB k x y z) <;> simp [hw] at hopt ⊢ <;> omega

theorem split_loses_iff {k a b c : ℕ} (hk : 0< k) (ha : a≤ k) (hb : b≤ k) (hc : c≤ k) :
    nextWins k (splitB k a b c)=false ↔ a=b ∧ (a=0 ∨ a≠c) :=
  (both k hk (a+b+c)).1 _ _ _ rfl ha hb hc

theorem stack_loses_iff {k x y z : ℕ} (hk : 0< k) (hx : x≤ k) (hy : y≤ k) (hz : z≤ k) :
    nextWins k (stackB k x y z)=false ↔ min x y < z-1 ∧ max x y ≠ z-1 :=
  (both k hk (x+y+z)).2 _ _ _ rfl hx hy hz

end OMA.A347637.OneEmpty
end

section
open OMA.S_oeis_a347637

namespace OMA.A347637.Blocks

private theorem permuted {k : ℕ} (p t : Position) (σ : Fin 4 → Fin 4)
    (hs : Function.Bijective σ) (he : p ∘ σ = t) : nextWins k p = nextWins k t := by
  have h := relabel_outcome k p (Equiv.ofBijective σ hs)
  change nextWins k (p ∘ σ) = nextWins k p at h
  rw [he] at h
  exact h.symm

theorem two_zero_0 {k b c d : ℕ} (_hk : 0< k) (hb : b≤ c) (hc : c≤ d) (hd : d≤ k) :
    nextWins k (![2*k,b,c,d] : Position) = false ↔ b=k ∧ c=k ∧ d=k := by
  let r : Position := ![k,b,c,d]
  have h : (![2*k,b,c,d] : Position) = SingleToken.board k r 0 := by
    funext v; fin_cases v <;> simp [r, SingleToken.board, two_mul]
  rw [h,SingleToken.loses_iff_min k r _ (by intro v; fin_cases v <;> simp [r] <;> omega)]
  constructor
  · intro h
    have h₀ := h 0
    have h₁ := h 1
    have h₂ := h 2
    have h₃ := h 3
    simp [r] at *; omega
  · intro h v
    fin_cases v <;> simp [r] at * <;> omega

theorem two_zero_1 {k b c d : ℕ} (_hk : 0< k) (hb : b≤ c) (hc : c≤ d) (hd : d≤ k) :
    nextWins k (![k,k+b,c,d] : Position) = false ↔ b≤ c ∧ b≤ d := by
  let r : Position := ![k,b,c,d]
  have h : (![k,k+b,c,d] : Position) = SingleToken.board k r 1 := by
    funext v; fin_cases v <;> simp [r, SingleToken.board]
  rw [h,SingleToken.loses_iff_min k r _ (by intro v; fin_cases v <;> simp [r] <;> omega)]
  constructor
  · intro h
    have h₀ := h 0
    have h₁ := h 1
    have h₂ := h 2
    have h₃ := h 3
    simp [r] at *; omega
  · intro h v
    fin_cases v <;> simp [r] at * <;> omega

theorem two_zero_2 {k b c d : ℕ} (_hk : 0< k) (hb : b≤ c) (hc : c≤ d) (hd : d≤ k) :
    nextWins k (![k,b,k+c,d] : Position) = false ↔ c≤ b ∧ c≤ d := by
  let r : Position := ![k,b,c,d]
  have h : (![k,b,k+c,d] : Position) = SingleToken.board k r 2 := by
    funext v; fin_cases v <;> simp [r, SingleToken.board]
  rw [h,SingleToken.loses_iff_min k r _ (by intro v; fin_cases v <;> simp [r] <;> omega)]
  constructor
  · intro h
    have h₀ := h 0
    have h₁ := h 1
    have h₂ := h 2
    have h₃ := h 3
    simp [r] at *; omega
  · intro h v
    fin_cases v <;> simp [r] at * <;> omega

theorem two_zero_3 {k b c d : ℕ} (_hk : 0< k) (hb : b≤ c) (hc : c≤ d) (hd : d≤ k) :
    nextWins k (![k,b,c,k+d] : Position) = false ↔ d≤ b ∧ d≤ c := by
  let r : Position := ![k,b,c,d]
  have h : (![k,b,c,k+d] : Position) = SingleToken.board k r 3 := by
    funext v; fin_cases v <;> simp [r, SingleToken.board]
  rw [h,SingleToken.loses_iff_min k r _ (by intro v; fin_cases v <;> simp [r] <;> omega)]
  constructor
  · intro h
    have h₀ := h 0
    have h₁ := h 1
    have h₂ := h 2
    have h₃ := h 3
    simp [r] at *; omega
  · intro h v
    fin_cases v <;> simp [r] at * <;> omega

theorem two_zero_4 {k b c d : ℕ} (hk : 0< k) (hb : b≤ c) (hc : c≤ d) (hd : d≤ k) :
    nextWins k (![0,2*k+b,c,d] : Position) = false ↔ c < b-1 ∧ d ≠ b-1 := by
  have h := permuted (k:=k) ![0,2*k+b,c,d] (OneEmpty.stackB k c d b) (![0,2,3,1]) (by decide) (by
    funext v; fin_cases v <;> simp [OneEmpty.stackB,Function.comp_apply])
  rw [h]
  have w := OneEmpty.stack_loses_iff (x:=c) (y:=d) (z:=b) hk (by omega) (by omega) (by omega)
  rw [w]; omega

theorem two_zero_5 {k b c d : ℕ} (hk : 0< k) (hb : b≤ c) (hc : c≤ d) (hd : d≤ k) :
    nextWins k (![0,k+b,k+c,d] : Position) = false ↔ b=c ∧ (b=0 ∨ b≠d) := by
  have h := permuted (k:=k) ![0,k+b,k+c,d] (OneEmpty.splitB k b c d) (![0,3,1,2]) (by decide) (by
    funext v; fin_cases v <;> simp [OneEmpty.splitB,Function.comp_apply])
  rw [h]
  have w := OneEmpty.split_loses_iff (a:=b) (b:=c) (c:=d) hk (by omega) (by omega) (by omega)
  exact w

theorem two_zero_6 {k b c d : ℕ} (hk : 0< k) (hb : b≤ c) (hc : c≤ d) (hd : d≤ k) :
    nextWins k (![0,k+b,c,k+d] : Position) = false ↔ b=d ∧ (b=0 ∨ b≠c) := by
  have h := permuted (k:=k) ![0,k+b,c,k+d] (OneEmpty.splitB k b d c) (![0,2,1,3]) (by decide) (by
    funext v; fin_cases v <;> simp [OneEmpty.splitB,Function.comp_apply])
  rw [h]
  have w := OneEmpty.split_loses_iff (a:=b) (b:=d) (c:=c) hk (by omega) (by omega) (by omega)
  exact w

theorem two_zero_7 {k b c d : ℕ} (hk : 0< k) (hb : b≤ c) (hc : c≤ d) (hd : d≤ k) :
    nextWins k (![0,b,2*k+c,d] : Position) = false ↔ b < c-1 ∧ d ≠ c-1 := by
  have h := permuted (k:=k) ![0,b,2*k+c,d] (OneEmpty.stackB k b d c) (![0,1,3,2]) (by decide) (by
    funext v; fin_cases v <;> simp [OneEmpty.stackB,Function.comp_apply])
  rw [h]
  have w := OneEmpty.stack_loses_iff (x:=b) (y:=d) (z:=c) hk (by omega) (by omega) (by omega)
  rw [w]; omega

theorem two_zero_8 {k b c d : ℕ} (hk : 0< k) (hb : b≤ c) (hc : c≤ d) (hd : d≤ k) :
    nextWins k (![0,b,k+c,k+d] : Position) = false ↔ c=d ∧ (c=0 ∨ c≠b) := by
  have h := permuted (k:=k) ![0,b,k+c,k+d] (OneEmpty.splitB k c d b) (![0,1,2,3]) (by decide) (by
    funext v; fin_cases v <;> simp [OneEmpty.splitB,Function.comp_apply])
  rw [h]
  have w := OneEmpty.split_loses_iff (a:=c) (b:=d) (c:=b) hk (by omega) (by omega) (by omega)
  exact w

theorem two_zero_9 {k b c d : ℕ} (hk : 0< k) (hb : b≤ c) (hc : c≤ d) (hd : d≤ k) :
    nextWins k (![0,b,c,2*k+d] : Position) = false ↔ b < d-1 ∧ c ≠ d-1 := by
  have h := permuted (k:=k) ![0,b,c,2*k+d] (OneEmpty.stackB k b c d) (![0,1,2,3]) (by decide) (by
    funext v; fin_cases v <;> simp [OneEmpty.stackB,Function.comp_apply])
  rw [h]
  have w := OneEmpty.stack_loses_iff (x:=b) (y:=c) (z:=d) hk (by omega) (by omega) (by omega)
  rw [w]; omega

end OMA.A347637.Blocks
end

section
open OMA.S_oeis_a347637
namespace OMA.A347637.Blocks.Oracle
private theorem raw_zero_0 (k b c d : ℕ) (hk : 0< k) (hb : b≤ c) (hc : c≤ d) (hd : d≤ k) :
    nextWins k (board k ![2,0,0,0] ![0,b,c,d])=false ↔ verdict k ![2,0,0,0] ![0,b,c,d] := by
  have he : board k ![2,0,0,0] ![0,b,c,d]=![2*k,b,c,d] := by
    funext i; fin_cases i <;> simp [board]; omega
  rw [he]
  change nextWins k ![2*k,b,c,d]=false ↔ B2P0 k 0 b c d
  rw [two_zero_0 hk hb hc hd]
  simp [B2P0]
private theorem raw_zero_1 (k b c d : ℕ) (hk : 0< k) (hb : b≤ c) (hc : c≤ d) (hd : d≤ k) :
    nextWins k (board k ![1,1,0,0] ![0,b,c,d])=false ↔ verdict k ![1,1,0,0] ![0,b,c,d] := by
  have he : board k ![1,1,0,0] ![0,b,c,d]=![k,k+b,c,d] := by
    funext i; fin_cases i <;> simp [board]
  rw [he]
  change nextWins k ![k,k+b,c,d]=false ↔ B2P1 k 0 b c d
  rw [two_zero_1 hk hb hc hd]
  simp [B2P1]
private theorem raw_zero_2 (k b c d : ℕ) (hk : 0< k) (hb : b≤ c) (hc : c≤ d) (hd : d≤ k) :
    nextWins k (board k ![1,0,1,0] ![0,b,c,d])=false ↔ verdict k ![1,0,1,0] ![0,b,c,d] := by
  have he : board k ![1,0,1,0] ![0,b,c,d]=![k,b,k+c,d] := by
    funext i; fin_cases i <;> simp [board]
  rw [he]
  change nextWins k ![k,b,k+c,d]=false ↔ B2P2 k 0 b c d
  rw [two_zero_2 hk hb hc hd]
  simp [B2P2]
private theorem raw_zero_3 (k b c d : ℕ) (hk : 0< k) (hb : b≤ c) (hc : c≤ d) (hd : d≤ k) :
    nextWins k (board k ![1,0,0,1] ![0,b,c,d])=false ↔ verdict k ![1,0,0,1] ![0,b,c,d] := by
  have he : board k ![1,0,0,1] ![0,b,c,d]=![k,b,c,k+d] := by
    funext i; fin_cases i <;> simp [board]
  rw [he]
  change nextWins k ![k,b,c,k+d]=false ↔ B2P3 k 0 b c d
  rw [two_zero_3 hk hb hc hd]
  simp [B2P3]
private theorem raw_zero_4 (k b c d : ℕ) (hk : 0< k) (hb : b≤ c) (hc : c≤ d) (hd : d≤ k) :
    nextWins k (board k ![0,2,0,0] ![0,b,c,d])=false ↔ verdict k ![0,2,0,0] ![0,b,c,d] := by
  have he : board k ![0,2,0,0] ![0,b,c,d]=![0,2*k+b,c,d] := by
    funext i; fin_cases i <;> simp [board]; omega
  rw [he]
  change nextWins k ![0,2*k+b,c,d]=false ↔ B2P4 k 0 b c d
  rw [two_zero_4 hk hb hc hd]
  simp [B2P4]; omega
private theorem raw_zero_5 (k b c d : ℕ) (hk : 0< k) (hb : b≤ c) (hc : c≤ d) (hd : d≤ k) :
    nextWins k (board k ![0,1,1,0] ![0,b,c,d])=false ↔ verdict k ![0,1,1,0] ![0,b,c,d] := by
  have he : board k ![0,1,1,0] ![0,b,c,d]=![0,k+b,k+c,d] := by
    funext i; fin_cases i <;> simp [board]
  rw [he]
  change nextWins k ![0,k+b,k+c,d]=false ↔ B2P5 k 0 b c d
  rw [two_zero_5 hk hb hc hd]
  simp [B2P5]
private theorem raw_zero_6 (k b c d : ℕ) (hk : 0< k) (hb : b≤ c) (hc : c≤ d) (hd : d≤ k) :
    nextWins k (board k ![0,1,0,1] ![0,b,c,d])=false ↔ verdict k ![0,1,0,1] ![0,b,c,d] := by
  have he : board k ![0,1,0,1] ![0,b,c,d]=![0,k+b,c,k+d] := by
    funext i; fin_cases i <;> simp [board]
  rw [he]
  change nextWins k ![0,k+b,c,k+d]=false ↔ B2P6 k 0 b c d
  rw [two_zero_6 hk hb hc hd]
  simp [B2P6]
private theorem raw_zero_7 (k b c d : ℕ) (hk : 0< k) (hb : b≤ c) (hc : c≤ d) (hd : d≤ k) :
    nextWins k (board k ![0,0,2,0] ![0,b,c,d])=false ↔ verdict k ![0,0,2,0] ![0,b,c,d] := by
  have he : board k ![0,0,2,0] ![0,b,c,d]=![0,b,2*k+c,d] := by
    funext i; fin_cases i <;> simp [board]; omega
  rw [he]
  change nextWins k ![0,b,2*k+c,d]=false ↔ B2P7 k 0 b c d
  rw [two_zero_7 hk hb hc hd]
  simp [B2P7]; omega
private theorem raw_zero_8 (k b c d : ℕ) (hk : 0< k) (hb : b≤ c) (hc : c≤ d) (hd : d≤ k) :
    nextWins k (board k ![0,0,1,1] ![0,b,c,d])=false ↔ verdict k ![0,0,1,1] ![0,b,c,d] := by
  have he : board k ![0,0,1,1] ![0,b,c,d]=![0,b,k+c,k+d] := by
    funext i; fin_cases i <;> simp [board]
  rw [he]
  change nextWins k ![0,b,k+c,k+d]=false ↔ B2P8 k 0 b c d
  rw [two_zero_8 hk hb hc hd]
  simp [B2P8]
private theorem raw_zero_9 (k b c d : ℕ) (hk : 0< k) (hb : b≤ c) (hc : c≤ d) (hd : d≤ k) :
    nextWins k (board k ![0,0,0,2] ![0,b,c,d])=false ↔ verdict k ![0,0,0,2] ![0,b,c,d] := by
  have he : board k ![0,0,0,2] ![0,b,c,d]=![0,b,c,2*k+d] := by
    funext i; fin_cases i <;> simp [board]; omega
  rw [he]
  change nextWins k ![0,b,c,2*k+d]=false ↔ B2P9 k 0 b c d
  rw [two_zero_9 hk hb hc hd]
  simp [B2P9]; omega
private theorem two_counts (q : Counts) (h : (∑ i,q.position i)=2) :
    q=⟨2,0,0,0⟩ ∨ q=⟨1,1,0,0⟩ ∨ q=⟨1,0,1,0⟩ ∨ q=⟨1,0,0,1⟩ ∨ q=⟨0,2,0,0⟩ ∨ q=⟨0,1,1,0⟩ ∨ q=⟨0,1,0,1⟩ ∨ q=⟨0,0,2,0⟩ ∨ q=⟨0,0,1,1⟩ ∨ q=⟨0,0,0,2⟩ := by
  obtain ⟨a,b,c,d⟩ := q
  simp [Counts.position,Fin.sum_univ_succ] at h
  have ha : a≤2 := by omega
  have hb : b≤2 := by omega
  have hc : c≤2 := by omega
  have hd : d≤2 := by omega
  have tiny (v : ℕ) (hv : v≤2) : v=0 ∨ v=1 ∨ v=2 := by omega
  rcases tiny a ha with rfl|rfl|rfl <;> rcases tiny b hb with rfl|rfl|rfl <;> rcases tiny c hc with rfl|rfl|rfl <;> rcases tiny d hd with rfl|rfl|rfl <;> first | decide | omega
theorem base_explicit {k : ℕ} (hk : 0< k) (T : ℕ) (q : Counts) : baseLaw k T q := by
  intro r ho cap _ hd
  rcases hd with hs|⟨hs,hz⟩
  · simp [verdict,hs]
  obtain ⟨a,b,c,d,rfl⟩ := split_pos r
  change a=0 at hz
  subst a
  obtain ⟨hb0,hb,hc⟩ := ho
  have hd := cap 3
  rcases two_counts q hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact raw_zero_0 k b c d hk hb hc hd
  · exact raw_zero_1 k b c d hk hb hc hd
  · exact raw_zero_2 k b c d hk hb hc hd
  · exact raw_zero_3 k b c d hk hb hc hd
  · exact raw_zero_4 k b c d hk hb hc hd
  · exact raw_zero_5 k b c d hk hb hc hd
  · exact raw_zero_6 k b c d hk hb hc hd
  · exact raw_zero_7 k b c d hk hb hc hd
  · exact raw_zero_8 k b c d hk hb hc hd
  · exact raw_zero_9 k b c d hk hb hc hd
end OMA.A347637.Blocks.Oracle
end

section
open OMA.S_oeis_a347637 OMA.A347637.Blocks OMA.A347637.Blocks.Oracle
namespace K4Packet

theorem sum_of_placement {n : Nat} {q : Counts} (h : q∈placements n) :
    q.q0+q.q1+q.q2+q.q3≤ n := by
  simp only [placements,List.mem_flatMap,List.mem_range,List.mem_map] at h
  obtain ⟨a,ha,b,hb,c,hc,d,hd,rfl⟩ := h
  dsimp
  omega

end K4Packet
end

section
open OMA.S_oeis_a347637 OMA.A347637 OMA.A347637.Blocks OMA.A347637.Blocks.Oracle

private theorem lower_complete {k : Nat} (hk : 9 ≤ k)
    (two : ∀ q : Counts, q.q0+q.q1+q.q2+q.q3=2 → ∀ p, law k (6*k+9) q p)
    (three : ∀ q : Counts, q.q0+q.q1+q.q2+q.q3=3 → ∀ p, law k (6*k+9) q p) :
    ∀ b r, ordered r → (∑ i, b i) ≤ 3 → (∀ i, r i ≤ k) → (∑ i, board k b r i) ≤ 6*k+9 →
      (nextWins k (board k b r)=false ↔ verdict k b r) := by
  apply allCases_of_laws (base_explicit (by omega) _)
  rw [allCases_iff]
  intro q hq
  rw [allCases_iff]
  intro p _
  have bound := K4Packet.sum_of_placement hq
  by_cases h2 : q.q0+q.q1+q.q2+q.q3=2
  · exact two q h2 p
  by_cases h3 : q.q0+q.q1+q.q2+q.q3=3
  · exact three q h3 p
  have sm : (∑ i, q.position i) < 2 := by
    rw [Fin.sum_univ_four]
    change q.q0+q.q1+q.q2+q.q3<2
    omega
  simp [law,needed,show ¬2<(∑ i,q.position i) by omega,show ¬(∑ i,q.position i)=2 by omega]

theorem OMA.solution : OMA.R_oeis_a347637_R1.H1 := by
  intro k odd hk b r ordered_r cap_r t c n j x forecast bottom top cap_phys _reachable
  change if (∑ i, board k b r i)%2=1 then forecast → nextWins k (board k b r)=false
      else nextWins k (board k b r)=false → forecast
  have ho : k%2=1 := by obtain ⟨u,hu⟩ := odd; omega
  have outcome := lower_complete hk (K4Two.two k hk ho) (B3Data.three k hk ho)
    b r ordered_r top cap_r cap_phys
  have faith : verdict k b r ↔ forecast := by
    change verdict k b r ↔ (Classical.choose OMA.R_oeis_a347637_R1.affine_partition) t j x = true
    rw [K4Atlas.prescribed_classification]
    have ht : t = 2 ∨ t = 3 := by change (∑ i,b i)=2 ∨ (∑ i,b i)=3; omega
    rcases ht with h | h
    · rw [h]
      exact B2Data.verdict_of_sum k b r (by simpa only [t,Fin.sum_univ_four] using h)
    · rw [h]
      exact B3Data.verdict_of_sum k b r (by simpa only [t,Fin.sum_univ_four] using h)
  split
  · exact (outcome.trans faith).mpr
  · exact (outcome.trans faith).mp
end
