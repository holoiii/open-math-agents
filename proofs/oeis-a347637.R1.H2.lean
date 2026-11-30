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
open OMA.S_oeis_a347637
namespace OMA.A347637.Blocks.ParityStrategy

noncomputable def extend (k : Nat) (R P : Position → Position → Prop) (b r : Position) : Prop := by
  classical
  exact if R b r then P b r else nextWins k (board k b r)=false

theorem extend_inside {k : Nat} {R P : Position → Position → Prop} {b r : Position}
    (inside : R b r) : extend k R P b r ↔ P b r := by classical simp [extend,inside]

theorem extend_outside {k : Nat} {R P : Position → Position → Prop} {b r : Position}
    (outside : ¬R b r) : extend k R P b r ↔ nextWins k (board k b r)=false := by
  classical simp [extend,outside]

theorem restricted {k B T : Nat} (R P Done : Position → Position → Prop)
    (known : ∀ b r, ordered r → (∑ i,b i)≤ B → (∀ i,r i≤ k) → (∑ i,board k b r i)≤ T →
      R b r → Done b r → Orients (∑ i,board k b r i) (P b r) (nextWins k (board k b r)=false))
    (normalize : ∀ b r, ordered r → (∑ i,b i)≤ B → (∀ i,r i≤ k) → (∑ i,board k b r i)≤ T →
      R b r → ¬Done b r → (∃ i,0< b i ∧ r i=0) →
      ∃ i, 0< b i ∧ r i=0 ∧ R (remove b i ∘ putLast i) (fill k r i ∘ putLast i) ∧
        (P b r ↔ P (remove b i ∘ putLast i) (fill k r i ∘ putLast i)))
    (keep : ∀ b r, R b r → ∀ i j : Fin 4,i≠j → 0< b i → 0< r i →
      R (transfer b i j ∘ decPerm r i) (remove r i ∘ decPerm r i))
    (ordinary : ∀ b r, ordered r → (∑ i,b i)≤ B → (∀ i,r i≤ k) → (∑ i,board k b r i)≤ T →
      R b r → ¬Done b r → (∀ i,0< b i → 0< r i) →
      Orients (∑ i,board k b r i) (P b r) (∀ i j,i≠j → 0< b i →
        ¬P (transfer b i j ∘ decPerm r i) (remove r i ∘ decPerm r i))) :
    ∀ b r, ordered r → (∑ i,b i)≤ B → (∀ i,r i≤ k) → (∑ i,board k b r i)≤ T →
      Orients (∑ i,board k b r i) (extend k R P b r) (nextWins k (board k b r)=false) := by
  classical
  apply sorted_oriented (extend k R P) (fun b r => ¬R b r ∨ Done b r)
  · intro b r hr hb hc ht hd
    by_cases hR : R b r
    · rw [extend_inside hR]
      exact known b r hr hb hc ht hR (hd.resolve_left (not_not.mpr hR))
    · exact of_equiv (extend_outside hR)
  · intro b r hr hb hc ht hd hz
    obtain ⟨hR,nd⟩ : R b r ∧ ¬Done b r := by tauto
    obtain ⟨i,hb,hz,keepR,eq⟩ := normalize b r hr hb hc ht hR nd hz
    exact ⟨i,hb,hz,(extend_inside hR).trans (eq.trans (extend_inside keepR).symm)⟩
  · intro b r hr hb hc ht hd hp
    obtain ⟨hR,nd⟩ : R b r ∧ ¬Done b r := by tauto
    rw [extend_inside hR]
    have congruent : (∀ i j,i≠j → 0< b i → ¬extend k R P (transfer b i j ∘ decPerm r i)
        (remove r i ∘ decPerm r i)) ↔ (∀ i j,i≠j → 0< b i →
        ¬P (transfer b i j ∘ decPerm r i) (remove r i ∘ decPerm r i)) := by
      constructor <;> intro H i j hn hi
      · exact fun h => H i j hn hi ((extend_inside (keep b r hR i j hn hi (hp i hi))).mpr h)
      · exact fun h => H i j hn hi ((extend_inside (keep b r hR i j hn hi (hp i hi))).mp h)
    rw [congruent]
    exact ordinary b r hr hb hc ht hR nd hp
end OMA.A347637.Blocks.ParityStrategy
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
open OMA.S_oeis_a347637 OMA.A347637.Blocks OMA.A347637.Blocks.Oracle
namespace K4ParityPacket
def Reach (b r : Position) := (∑ i,b i)=5 → ∃ v,r v≤5

def childLaw (k : Nat) (b r : Position) := ∀ i j,i≠j → 0< b i →
  ¬verdict k (transfer b i j ∘ decPerm r i) (remove r i ∘ decPerm r i)


end K4ParityPacket
namespace OMA.A347637.Blocks
theorem ordinary_keeps_small {r : Position} {M : ℕ} (h : ∃ i, r i≤ M) (s : Fin 4)
    (σ : LabelPerm) : ∃ i, (remove r s ∘ σ) i≤ M := by
  obtain ⟨i,hi⟩ := h
  refine ⟨σ.symm i,?_⟩
  by_cases he : i=s <;> simp [Function.comp_apply,remove,he] at * <;> omega


end OMA.A347637.Blocks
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
theorem physicalRowScalar {C : Nat → V → Bool} {cs : List Counts} (hm : scalarRepresents cs C)
    {reps : List (Fin 4)} {tab : List (List (Nat × Nat))} {b : Position} {f : Fin 4 → Fin 4}
    {i k : Nat} {x : IPosition} (ok : rowOK cs reps tab b f i=true)
    (hmv : C i (point k x) = !((tab[i]?.getD []).any fun (j,t) =>
      C t ((samplePoints k x reps)[j]?.getD .zero))) : rawOrd k b f x := by
  let es := tab[i]?.getD []
  let phys := edges b
  let enc := label cs reps b f
  obtain ⟨hparent,hrest⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨hq,_⟩ := of_decide_eq_true hparent
  obtain ⟨hvalid,hmoves⟩ := Bool.and_eq_true_iff.mp hrest
  obtain ⟨hleft,hright⟩ := Bool.and_eq_true_iff.mp hmoves
  have hbit : C i (point k x)=true ↔ ∀ p∈es, ¬C p.2 ((samplePoints k x reps)[p.1]?.getD .zero)=true := by
    rw [hmv]
    simp [es]
  have one (e : Edge) (he : e∈phys) :
      read k (post b f e) (decI x (f e.1)) ↔ C (enc e).2 ((samplePoints k x reps)[(enc e).1]?.getD .zero)=true := by
    obtain ⟨hpos,hcount⟩ := of_decide_eq_true (List.all_eq_true.mp hvalid e he)
    have out := hm _ _ hcount k (decI x (f e.1))
    simp only [enc,label,samplePoints,List.getElem?_cons_succ,List.getElem?_map]
    rw [hpos]
    exact out
  unfold rawOrd
  rw [allCases_iff]
  apply (hm i _ hq k x).trans (hbit.trans ?_)
  constructor
  · intro h e he hc
    have hmap : enc e ∈ phys.map enc := List.mem_map.mpr ⟨e,he,rfl⟩
    exact h _ (of_decide_eq_true (List.all_eq_true.mp hright (enc e) hmap)) ((one e he).mp hc)
  · intro h p hp hc
    have he := of_decide_eq_true (List.all_eq_true.mp hleft p hp)
    obtain ⟨e,hphysical,rfl⟩ := List.mem_map.mp he
    exact h e hphysical ((one e hphysical).mpr hc)
end OMA.A347637.Blocks.Oracle.Wire
end

section
open OMA.S_oeis_a347637 OMA.A347637.Blocks OMA.A347637.Blocks.Oracle
namespace B4Data
def counts4 : List Counts := [⟨4,0,0,0⟩,⟨3,1,0,0⟩,⟨3,0,1,0⟩,⟨3,0,0,1⟩,⟨2,2,0,0⟩,⟨2,1,1,0⟩,⟨2,1,0,1⟩,⟨2,0,2,0⟩,⟨2,0,1,1⟩,⟨2,0,0,2⟩,⟨1,3,0,0⟩,⟨1,2,1,0⟩,⟨1,2,0,1⟩,⟨1,1,2,0⟩,⟨1,1,1,1⟩,⟨1,1,0,2⟩,⟨1,0,3,0⟩,⟨1,0,2,1⟩,⟨1,0,1,2⟩,⟨1,0,0,3⟩,⟨0,4,0,0⟩,⟨0,3,1,0⟩,⟨0,3,0,1⟩,⟨0,2,2,0⟩,⟨0,2,1,1⟩,⟨0,2,0,2⟩,⟨0,1,3,0⟩,⟨0,1,2,1⟩,⟨0,1,1,2⟩,⟨0,1,0,3⟩,⟨0,0,4,0⟩,⟨0,0,3,1⟩,⟨0,0,2,2⟩,⟨0,0,1,3⟩,⟨0,0,0,4⟩]
theorem rank_ok : Wire.rankOK counts4=true := by decide +kernel
theorem mem_of_sum (q : Counts) (hs : q.q0+q.q1+q.q2+q.q3=4) : q∈counts4 := by
  obtain ⟨a,b,c,d⟩ := q
  change a+b+c+d=4 at hs
  have h : ∀ a b c d : Fin 5, (a : Nat)+b+c+d=4 → (⟨a,b,c,d⟩ : Counts)∈counts4 := by decide +kernel
  exact h ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ ⟨d,by omega⟩ hs
set_option maxHeartbeats 1600000 in
theorem represents : Wire.scalarRepresents counts4 (K4Atlas.classify 4) := by
  intro i q hh k x
  obtain ⟨hi,hq⟩ := List.getElem?_eq_some_iff.mp hh
  have hb : i<35 := hi
  subst q
  interval_cases i <;> rfl
theorem read_of_sum (k : Nat) (b r : Position) (hs : b 0+b 1+b 2+b 3=4) :
    read k b (integers r) ↔ K4Atlas.classify 4 ((b 1+b 2+b 3+2).choose 3 + (b 2+b 3+1).choose 2 + b 3)
      ⟨k,r 0,r 1,r 2,r 3⟩=true :=
  Wire.readsRank represents rank_ok k b (mem_of_sum _ hs) (integers r)
theorem verdict_of_sum (k : Nat) (b r : Position) (hs : b 0+b 1+b 2+b 3=4) :
    verdict k b r ↔ K4Atlas.classify 4 ((b 1+b 2+b 3+2).choose 3 + (b 2+b 3+1).choose 2 + b 3)
      ⟨k,r 0,r 1,r 2,r 3⟩=true := by
  have hb : 2≤∑ i,b i := by rw [Fin.sum_univ_four]; omega
  exact (read_eq_verdict k r hb).trans (read_of_sum k b r hs)
end B4Data
end

section
open OMA.S_oeis_a347637 OMA.A347637.Blocks OMA.A347637.Blocks.Oracle
namespace B5Data
def counts5 : List Counts := [⟨5,0,0,0⟩,⟨4,1,0,0⟩,⟨4,0,1,0⟩,⟨4,0,0,1⟩,⟨3,2,0,0⟩,⟨3,1,1,0⟩,⟨3,1,0,1⟩,⟨3,0,2,0⟩,⟨3,0,1,1⟩,⟨3,0,0,2⟩,⟨2,3,0,0⟩,⟨2,2,1,0⟩,⟨2,2,0,1⟩,⟨2,1,2,0⟩,⟨2,1,1,1⟩,⟨2,1,0,2⟩,⟨2,0,3,0⟩,⟨2,0,2,1⟩,⟨2,0,1,2⟩,⟨2,0,0,3⟩,⟨1,4,0,0⟩,⟨1,3,1,0⟩,⟨1,3,0,1⟩,⟨1,2,2,0⟩,⟨1,2,1,1⟩,⟨1,2,0,2⟩,⟨1,1,3,0⟩,⟨1,1,2,1⟩,⟨1,1,1,2⟩,⟨1,1,0,3⟩,⟨1,0,4,0⟩,⟨1,0,3,1⟩,⟨1,0,2,2⟩,⟨1,0,1,3⟩,⟨1,0,0,4⟩,⟨0,5,0,0⟩,⟨0,4,1,0⟩,⟨0,4,0,1⟩,⟨0,3,2,0⟩,⟨0,3,1,1⟩,⟨0,3,0,2⟩,⟨0,2,3,0⟩,⟨0,2,2,1⟩,⟨0,2,1,2⟩,⟨0,2,0,3⟩,⟨0,1,4,0⟩,⟨0,1,3,1⟩,⟨0,1,2,2⟩,⟨0,1,1,3⟩,⟨0,1,0,4⟩,⟨0,0,5,0⟩,⟨0,0,4,1⟩,⟨0,0,3,2⟩,⟨0,0,2,3⟩,⟨0,0,1,4⟩,⟨0,0,0,5⟩]
theorem rank_ok : Wire.rankOK counts5=true := by decide +kernel
theorem mem_of_sum (q : Counts) (hs : q.q0+q.q1+q.q2+q.q3=5) : q∈counts5 := by
  obtain ⟨a,b,c,d⟩ := q
  change a+b+c+d=5 at hs
  have h : ∀ a b c d : Fin 6, (a : Nat)+b+c+d=5 → (⟨a,b,c,d⟩ : Counts)∈counts5 := by decide +kernel
  exact h ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ ⟨d,by omega⟩ hs
set_option maxHeartbeats 1600000 in
theorem represents : Wire.scalarRepresents counts5 (K4Atlas.classify 5) := by
  intro i q hh k x
  obtain ⟨hi,hq⟩ := List.getElem?_eq_some_iff.mp hh
  have hb : i<56 := hi
  subst q
  interval_cases i <;> rfl
theorem read_of_sum (k : Nat) (b r : Position) (hs : b 0+b 1+b 2+b 3=5) :
    read k b (integers r) ↔ K4Atlas.classify 5 ((b 1+b 2+b 3+2).choose 3 + (b 2+b 3+1).choose 2 + b 3)
      ⟨k,r 0,r 1,r 2,r 3⟩=true :=
  Wire.readsRank represents rank_ok k b (mem_of_sum _ hs) (integers r)
theorem verdict_of_sum (k : Nat) (b r : Position) (hs : b 0+b 1+b 2+b 3=5) :
    verdict k b r ↔ K4Atlas.classify 5 ((b 1+b 2+b 3+2).choose 3 + (b 2+b 3+1).choose 2 + b 3)
      ⟨k,r 0,r 1,r 2,r 3⟩=true := by
  have hb : 2≤∑ i,b i := by rw [Fin.sum_univ_four]; omega
  exact (read_eq_verdict k r hb).trans (read_of_sum k b r hs)
end B5Data
end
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
namespace K4Packet
open OMA.S_oeis_a347637 OMA.A347637.Blocks OMA.A347637.Blocks.Oracle
open K4Atlas K4Linear

def coords : List (Fin 4) := [0,1,2,3]

theorem point_zero (v : V) : lower 0 v=v := by cases v; simp [lower]

theorem point_sub (k : Nat) (x : IPosition) (s : Nat) (hs : s<5) :
    (Wire.samplePoints k x coords)[s]?.getD .zero=lower s (Wire.point k x) := by
  interval_cases s <;> simp [Wire.samplePoints,coords,Wire.point,lower,decI]

theorem classified_call (b : Nat) (x : V) (c : Call) :
    classify b c.1 (lower c.2 x)=(realCall b x c == 1) := by
  apply Bool.eq_iff_iff.mpr
  simp [classify,realCall]

theorem any_values {α : Type} {xs : List α} {p q : α → Bool} (agree : ∀c∈xs,p c=q c) :
    xs.any p=xs.any q := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  constructor <;> rintro ⟨v,hv,yes⟩
  · exact ⟨v,hv,(agree v hv).symm.trans yes⟩
  · exact ⟨v,hv,(agree v hv).trans yes⟩

theorem physical_calls {tier i k : Nat} {cs : List Counts} {reps : List (Fin 4)}
    {tab : List (List (Nat × Nat))} {b : Position} {f : Fin 4 → Fin 4} {x : IPosition}
    {rest : List Call} (hr : Wire.scalarRepresents cs (classify tier))
    (layout : Wire.rowOK cs reps tab b f i=true) (row : tab[i]?.getD []=rest.map Prod.swap)
    (samples : ∀ c∈rest, (Wire.samplePoints k x reps)[c.2]?.getD .zero=lower c.2 (Wire.point k x))
    (rule : moveOK (((i,0)::rest).map (realCall tier (Wire.point k x)))=true) : rawOrd k b f x := by
  apply Wire.physicalRowScalar hr layout
  have root := classified_call tier (Wire.point k x) (i,0)
  rw [show ((i,0) : Nat × Nat).2=0 by rfl,point_zero] at root
  have h := beq_iff_eq.mp rule
  change (realCall tier (Wire.point k x) (i,0) == 1) = !((rest.map (realCall tier (Wire.point k x))).any (· == 1)) at h
  rw [row,root,h,List.any_map,List.any_map]
  apply congrArg Bool.not
  apply any_values
  rintro ⟨j,s⟩ hc
  simp only [Function.comp_apply,Prod.swap]
  rw [samples (j,s) hc]
  exact (classified_call tier (Wire.point k x) (j,s)).symm

theorem physical_coords {tier i k : Nat} {cs : List Counts} {tab : List (List (Nat × Nat))}
    {b : Position} {f : Fin 4 → Fin 4} {x : IPosition} {rest : List Call}
    (hr : Wire.scalarRepresents cs (classify tier)) (layout : Wire.rowOK cs coords tab b f i=true)
    (row : tab[i]?.getD []=rest.map Prod.swap) (small : ∀c∈rest,c.2<5)
    (rule : moveOK (((i,0)::rest).map (realCall tier (Wire.point k x)))=true) : rawOrd k b f x :=
  physical_calls hr layout row (fun c hc => point_sub k x c.2 (small c hc)) rule
end K4Packet
end

section
namespace K4Packet
open OMA.S_oeis_a347637 OMA.A347637.Blocks OMA.A347637.Blocks.Oracle
open K4Atlas K4Linear

def oneTable (i : Nat) (xs : List Call) := List.replicate i ([] : List (Nat×Nat)) ++ [xs.map Prod.swap]

theorem at_oneTable (i : Nat) (xs : List Call) : (oneTable i xs)[i]?.getD []=xs.map Prod.swap := by
  simp [oneTable,List.getElem?_append_right]

def physicalOK (cs : List Counts) (q : Counts) (p : Pattern) (i : Nat) (calls : List Call) :=
  match calls with
  | h::rest => (h == (i,0)) && !hasZero q.position p && rest.all (fun c => decide (c.2<5)) &&
      Wire.rowOK cs coords (oneTable i rest) q.position (firsts p) i
  | [] => false

theorem checked_raw {tier k i : Nat} {cs : List Counts} {q : Counts} {p : Pattern} {x : IPosition}
    {calls : List Call} (hr : Wire.scalarRepresents cs (classify tier)) (phys : physicalOK cs q p i calls=true)
    (rule : moveOK (calls.map (realCall tier (Wire.point k x)))=true) : rawCase k q.position p x := by
  cases calls with
  | nil => simp [physicalOK] at phys
  | cons h rest =>
    obtain ⟨⟨⟨root,hz⟩,small⟩,tab⟩ := (show ((_ ∧ _) ∧ _) ∧ _ from by
      simpa only [physicalOK,Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] using phys)
    subst h
    rw [rawCase,if_neg (by simp [hz])]
    exact physical_coords hr tab (at_oneTable i rest) (fun c hc => of_decide_eq_true ((List.all_eq_true.mp small) c hc)) rule
end K4Packet
end

section
namespace K4Atlas.Parity
open K4Guard K4Linear

def strategy (odd : Bool) (xs : List Nat) : Bool :=
  match xs with
  | [] => false
  | parent::children =>
    if odd then !(parent == 1) || !(children.any (· == 1))
    else (parent == 1) || children.any (· == 1)

def cell (b : Nat) (maps : Nat → Nat → Nat) (odd : Bool) (calls : List Call) (fs : Facts) : Bool :=
  match calls with
  | [] => false
  | root::children =>
    if odd then (oneCall b maps fs root == some 0) ||
      children.all (fun c => oneCall b maps fs c == some 0)
    else (oneCall b maps fs root == some 1) ||
      children.any (fun c => oneCall b maps fs c == some 1)

theorem cell_sound {b : Nat} {maps : Nat → Nat → Nat} {g : Nat → Bool} {x : V}
    {fs : Facts} (hf : agree g fs) (calls : List Call) (ok : ∀ c∈calls,mapOK maps g x c.2)
    (odd : Bool) (accepted : cell b maps odd calls fs=true) :
    strategy odd (calls.map (realCall b x))=true := by
  cases calls with
  | nil => simp [cell] at accepted
  | cons h rest =>
    cases odd
    · obtain root|child := (show oneCall b maps fs h=some 1 ∨
          ∃ c∈rest,oneCall b maps fs c=some 1 from by simpa [cell] using accepted)
      · simp [strategy,oneCall_ok hf (ok h (.head _)) root]
      · obtain ⟨c,hc,good⟩ := child
        have existsWin : (rest.map (realCall b x)).any (· == 1)=true :=
          List.any_eq_true.mpr ⟨_,List.mem_map.mpr ⟨c,hc,rfl⟩,by simp [oneCall_ok hf (ok c (.tail _ hc)) good]⟩
        simp [strategy,existsWin]
    · obtain root|children := (show oneCall b maps fs h=some 0 ∨
          ∀ c∈rest,oneCall b maps fs c=some 0 from by simpa [cell] using accepted)
      · simp [strategy,oneCall_ok hf (ok h (.head _)) root]
      · have no : (rest.map (realCall b x)).any (· == 1)=false := by
          apply Bool.eq_false_iff.mpr
          intro yes
          obtain ⟨v,hv,hit⟩ := List.any_eq_true.mp yes
          obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hv
          simp [oneCall_ok hf (ok c (.tail _ hc)) (children c hc)] at hit
        simp [strategy,no]
end K4Atlas.Parity
end

section
open OMA.S_oeis_a347637 OMA.A347637.Blocks OMA.A347637.Blocks.Oracle K4Atlas K4Linear
namespace K4Packet

theorem physicalNone {tier i k : Nat} {cs : List Counts} {b : Position} {f : Fin 4 → Fin 4}
    {x : IPosition} {rest : List Call} (hr : Wire.scalarRepresents cs (classify tier))
    (layout : Wire.rowOK cs coords (oneTable i rest) b f i=true) (small : ∀ c∈rest,c.2<5) :
    (!(rest.map (realCall tier (Wire.point k x))).any (· == 1))=true ↔
    AllCases (fun e : Fin 4 × Fin 4 => ¬read k (Wire.post b f e) (decI x (f e.1))) (edges b) := by
  let es := rest.map Prod.swap
  let phys := edges b
  let enc := Wire.label cs coords b f
  obtain ⟨_,remainder⟩ := Bool.and_eq_true_iff.mp layout
  obtain ⟨valid,moves⟩ := Bool.and_eq_true_iff.mp remainder
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp moves
  rw [at_oneTable i rest] at left right
  have child (e : Wire.Edge) (he : e∈phys) (c : Call) (hc : c∈rest) (eq : enc e=c.swap) :
      read k (Wire.post b f e) (decI x (f e.1)) ↔ realCall tier (Wire.point k x) c=1 := by
    obtain ⟨hpos,hcount⟩ := of_decide_eq_true (List.all_eq_true.mp valid e he)
    have ebit : read k (Wire.post b f e) (decI x (f e.1)) ↔
        classify tier (enc e).2 ((Wire.samplePoints k x coords)[(enc e).1]?.getD .zero)=true := by
      simp only [enc,Wire.label,Wire.samplePoints,List.getElem?_cons_succ,List.getElem?_map]
      rw [hpos]
      exact hr _ _ hcount k (decI x (f e.1))
    rw [eq] at ebit
    simp only [Prod.snd_swap,Prod.fst_swap,point_sub k x c.2 (small c hc)] at ebit
    exact ebit.trans (by rw [classified_call tier (Wire.point k x) c]; exact beq_iff_eq)
  rw [allCases_iff]
  have no : (!(rest.map (realCall tier (Wire.point k x))).any (· == 1))=true ↔
      ∀ c∈rest, realCall tier (Wire.point k x) c≠1 := by simp
  rw [no]
  constructor
  · intro h e he win
    have hmap : enc e∈phys.map enc := List.mem_map.mpr ⟨e,he,rfl⟩
    have out := of_decide_eq_true (List.all_eq_true.mp right (enc e) hmap)
    obtain ⟨c,hc,eq⟩ := List.mem_map.mp out
    exact h c hc ((child e he c hc eq.symm).mp win)
  · intro h c hc win
    have out := of_decide_eq_true (List.all_eq_true.mp left c.swap (List.mem_map.mpr ⟨c,hc,rfl⟩))
    obtain ⟨e,he,eq⟩ := List.mem_map.mp out
    exact h e he ((child e he c hc eq).mpr win)

theorem orient_bits {N : Nat} (odd r c : Bool) (phase : N%2=1 ↔ odd=true)
    (h : (if odd then !r || !c else r || c)=true) : ParityStrategy.Orients N (r=true) ((!c)=true) := by
  cases odd <;> cases r <;> cases c <;> simp_all [ParityStrategy.Orients]

theorem checked_oriented {tier k i N : Nat} {odd : Bool} {cs : List Counts} {q : Counts} {p : Pattern}
    {x : IPosition} {calls : List Call} (hr : Wire.scalarRepresents cs (classify tier))
    (phys : physicalOK cs q p i calls=true) (phase : N%2=1 ↔ odd=true)
    (accepted : Parity.strategy odd (calls.map (realCall tier (Wire.point k x)))=true) :
    ParityStrategy.Orients N (read k q.position x)
      (AllCases (fun e : Fin 4 × Fin 4 => ¬read k (Wire.post q.position (firsts p) e)
        (decI x (firsts p e.1))) (edges q.position)) := by
  cases calls with
  | nil => simp [physicalOK] at phys
  | cons h rest =>
    obtain ⟨⟨⟨root,_⟩,small⟩,tab⟩ := (show ((_ ∧ _) ∧ _) ∧ _ from by
      simpa only [physicalOK,Bool.and_eq_true,beq_iff_eq] using phys)
    subst h
    obtain ⟨parent,_⟩ := Bool.and_eq_true_iff.mp tab
    obtain ⟨idx,_⟩ := of_decide_eq_true parent
    have par := hr i _ idx k x
    have pbit := classified_call tier (Wire.point k x) (i,0)
    rw [show ((i,0) : Nat × Nat).2=0 by rfl,point_zero] at pbit
    have ep : read k q.position x ↔ (realCall tier (Wire.point k x) (i,0)==1)=true :=
      par.trans (by rw [←pbit])
    have ec := physicalNone (k:=k) hr tab (fun c hc => of_decide_eq_true ((List.all_eq_true.mp small) c hc)) (x:=x)
    have directed := orient_bits (N:=N) odd (realCall tier (Wire.point k x) (i,0)==1)
      ((rest.map (realCall tier (Wire.point k x))).any (· == 1)) phase (by
        simpa only [List.map_cons,Parity.strategy] using accepted)
    exact ParityStrategy.trans (ParityStrategy.of_equiv ep) (ParityStrategy.trans directed (ParityStrategy.of_equiv ec))
end K4Packet
end

section
namespace K4Packet
open K4Guard K4Linear K4Atlas
def readBlock (w : Nat) (packed : List (Nat × Nat)) : List Nat := packed.flatMap fun (n,x) => K4Wire.words w n x
def lit (v : Nat) : Nat × Bool := (v/2,decide (v%2=1))
def vec (n : Nat) : V := K4Wire.vector 4 n
def unpackAtom (v : Nat) : A := if 2^26≤ v then .par (vec v) else .le (vec v) (K4Wire.signed 6 (v/2^20))
private def extraStore : K4Quick.Store :=
(.node 704
(.node 352
(.node 160
(.node 64
(.node 32
(.leaf 32 0x9e3e22f8383c827878904fff110be22400bc4441f8790802010100403c201008041f877f88502f20021e3c2f3843c41078f8800f1e17de1fe4144008400f0883d0f0e105e004210040400f0808800f01001e3e20007fc401f879082ff11103e3e40043fc84080788010f110)
(.leaf 32 0x7e03c20f3c384448f81080e0110021fe400c380842f9078bcf01e107e024008bc3c4208708bef10e113e2042f47ffc41107f8b9f00e107e204003fc441e787f9030f0207e1e3e20038441ef00883bff1f1781e1e207c3c80280f88030e2100a01c42003fc81df8870bbf1ff1))
(.node 32
(.leaf 32 0x77e1c20f380045ff900800fe0117c21de20384041f87f8802f0111761fc201007840278888860f12001e00201bfc04407078882f1020041de2203c7c801f810886200f20a5c020fc38385df87f0bff10f101fe022203c449ef80f0bf10fe17bfe2220c3c481ff870883e1110)
(.node 32
(.leaf 32 0x11e20221c3c880378f8880e01117fe03e203c3c45ffff8881e10f1121e044fc07f84078790030f21175de22008780402100083fef0f10a5e04003880400f8f88beef011041e3e40fc38441070903eff020104022007c3845f0708802f0210741fc40effc3c5f8f878820f111)
(.leaf 32 0x77e01c4fbc3bc430ff88bf0f2f171fffe2effc080007088800ff117e1ffe2043ffc5f708080001ef17dc1e2223c08803f800901f01e10421c20ff83fc41807900520f2001c0420fb807c4410788bff021005e0220f3c3f840887f882f201001de04013c84401f88088801f20))))
(.node 96
(.node 32
(.leaf 32 0x5e0440fc3f88040901006102100c04220184048030f90806002101041c201c87c40280090010e210043c040f383c81e77008020f120043fe400fc0881ef780806f112012402401040040290f88071ff20001de40140b840391008041ff100c3fe202407c8030f89004ff012)
(.node 32
(.leaf 32 0x3fe04000783c4080878b70e0e1001c1e20838045f07870840e0120002022143c089fff80809f00227e3e1c2fc043841f9008851f0f201c01e2fbc0384200009001001107e004017c008820f8083b000e102040200b8004437f8093ff20f10e220201040384381108071ef10)
(.leaf 32 0x9e23e21780049ff007084010207bfe1e21c7c04040878808002100021c40f3fc3c84008103ce101003e2420fc3c3c9e87f083fe1110041e040ffc388017f8083f1ff20082202013c40403788103fff210101e026147c4801788793e010e108041e2ebc7841f877903ae1110)))
(.node 32
(.leaf 32 0x7de404014478402080883de00f17e201c4efbc3c438f810081f02010200201fc8080007f100910220021e4401008440197f88030e01005c204020040480870083d0e0f10805e20ffc03c9dff008041e0100800240f47f84048089004f12100de0020fc043c417780886000f4)
(.node 32
(.leaf 32 0x104002003c7841e0778805111200c24020f7c3c41ff80880800f130201fe40003840388f900820f107e003c204007c5b807708000ef17c01e400803845f007f0bf00f200801c2400004442807913f00ef20a024401bc4085d070880802e1002004201bc3c49ff81788710110)
(.leaf 32 0x3e3e04fc07805e0ff8802e110101fe40003c3c85e78f880210f207c1fe42083c4001780800612f1077e0240efc3c80007ff9060ff120e022201004385df10083df21107bc2220ffffc81df07f8bdf0ff10e21e402043c81df079007f02200c21e20e83b841fff8900811020)))))
(.node 160
(.node 64
(.node 32
(.leaf 32 0xbe05e2ffc3c082879003bf0e02061e5e2047fc083700813ff21007c3de021038840080710bd0ff207801c0218b84002080800002e10043c202f7c3804070880bff1f0101fe202003c841f7f0803f0ff02043c40004478401017903e10e01081e3c213c07c42078f8bde0f02)
(.leaf 32 0x7a1fe20e03f841c87f1008f110105e2400143c480007788bdf1f2009e0422efc7c81d0070804ff1f1061fe240c07809c8070084201007fdfe0214bc8000087f0bc01e1073e1c2220804001ff0808401f2013e24020c438081780903d10e107be3c02fc7f804088708880f102))
(.node 32
(.leaf 32 0x63fe04fc4380407809002f0201701de40ec03c400087883cf0f1105c04020384400000ff0bdf0f20081e4221803c082087813ff1f117bc3e02103c7c808709003f2100761fe401b808040ff90003f02106c1fc4000bfc41c7870839f0e2073fc202f3c7805f7f080bd10ef1)
(.node 32
(.leaf 32 0x2020217c0809f00f0088f1102041e400040840017008086ff1027fe5e021c44400208700bdf0ef1083fe22083cbc5e07f88820e2010604200fc3f805f80f78bce0f110241e0213c07842780808000f200441e40ec038400f010800e01f177ffe221883c4407810803f0200)
(.leaf 32 0x7e2400f3ffc09f8f08004f1100041fe062080480190f88041ff20101e2060bc4404201780821ff107e1fc0400384040779003c0ff01003de020407c05b87700800ef017c1e400083840420708100011010a1e404fffc401f8ff8089f020207e4202147fc080707808400102))))
(.node 96
(.node 32
(.leaf 32 0x7a1de02ebf88001008803bfe100083c2001bc0401f80f8082ef1010c01e08ff838042009003be110007c0402f03f804178781891020079e1c020f8840028710087102100a2024013c080038f90804ff10075ffc02f7ffc0440f9000520e100403e40f83bc0820888006f1200)
(.node 32
(.leaf 32 0x77c0200f384801d0ff0808011200be242007848003788f889002107821c40fc0b84018f1003c1ff207e03e2003fc841c877883f0e120741de40dfc7841e07790370fe101004420147bc41ef0780bf10e0277dfe0220404003f9100061f100061c2000b84800400881010e100)
(.leaf 32 0x71e1e4020b84003010803cfff200821e40e383c81b877083eff1200822240efc7841f80788bbf0f1001e1e241803c4c208f900620f1079de4000800785f807788100f037601e40fc03845f807f08100e120401e44f803bc8189788020021011e0204247c800108f080202f10)))
(.node 32
(.leaf 32 0xc1e20423c40840790803d1ef01041e402fbfc805f8f000bd0e0f27e3c202ec3c401fff80104f1f0179fe2020b880041908003d0f21077fe400f878801dff78085020107c1dfe2f438841e8f0880201e017bfe400f3fc441f0f00080ff11105e2000e7bc4002809003af0120)
(.node 32
(.leaf 32 0x6e1fc4013c4384007888b6fe10177fc202ebf8405d7f800bfff012003c004fc3bc45d8700803ff011001c20408b80404788013f2e100761e02013c43c5e7f808860f112741c00204bc00411790001e2100003c022187c08407f08088f12017e1c04223c83c4278f00801fe01)
(.leaf 32 0x71fe040f438444201080010f0e10403de21804009cff88883f201077de02217c844007087884f1ff16e1de40103c8801f0878860f0220403fc2043c84418f00138ef1107e3c020047804411781001e20107fc3e02eff8045f0f00804f21000de21c2fff8405d870883afe011))))))
(.node 352
(.node 160
(.node 64
(.node 32
(.leaf 32 0x83e400f078401c8708008010020802002fbbc009f87880bbff1000c1e206180b840278f81061200001fe2041c0bc04301700b9e10001044020003f809e8708082f20000c02000fc3bc04087801bb0f200021c204083c808207801b90e00101de002100400800880085f2002)
(.leaf 32 0x7e1c0220438048107811001f0e1063e420107bc41c779003cef001781de02dbf8801cff100081100001de20217cbc05d8f88003e10001224000f43f805d0708005f20000de240207fc00c271080010e2010e042201b840080170803e1e020043e400f43bc09eff00085f1200))
(.node 32
(.leaf 32 0x1205c20107c081c778103e0f22003c2040f0383c5b7f010011f1200a05e20e3f8041cff0103be1200763fc2003bc045e078903a0e010763e0201c04081f8f1003c0e2100be2040f7fc841f87808860f013701de20f03848027887907020f10c041c2fc783c5f87078bb0f020)
(.node 32
(.leaf 32 0x79e1c04f7c8401d700883cf10e1043c0020c7fc05ef0880bee20010842000f3c4441df0878bce0f020820042ffc0085ef0800bee101179e04201c4bc41bf78803c0f11006021c21c04385e710083ef211079fe2401c48040308f9036fe100080244017c4084401008370e110)
(.leaf 32 0x124022017c4045cf87083af0e206ffc202e780045ef900800f01110de22020bc444418f87881f021101c200424803c9ff0801062e01008201c41bc4009ef080881f00e101c020410bc00420f000beeff017bc42000384441d78708881f021124020014bc3c42907f8baf00e1))))
(.node 96
(.node 32
(.leaf 32 0x75c0002ffbc0040f8001bbf200077e200007c00081790013fe01010e21c020c7ffc5e780713be0f110be00241083c05f707f8bde021079c2200f7807c44907888310ff179de040ebbc0441790883ef01207fe0402f3c0385ef0088bee02016fde2201843c09f77878bce1f01)
(.node 32
(.leaf 32 0x71c22002048001ff0100b7e01007fe04402040800288780871202005e4400ffc44804907080821f1005e40400478081f70080811ff2001c00060bc800430ff9000f11016dc2000e7c440010f78086100020de040407c84041f0001871ff0277e0400efc040017810106f1102)
(.leaf 32 0x7fe2420fb80045f0ff9000f101171e3c20df84441cf8808021e0f101c00241bc00880f9008871f0f277e0040efc00400f000902f002277c0020fb803c9ff000887100e179c1e020843809d77f80b7ef20009e4400efbc005cf810037fe2007fde202ff804081f80800810001)))
(.node 32
(.leaf 32 0x71c4020efc8441d707f8b7e0f2077e20402480041b700880920f100c20440dff8401cf80880210ef103e24021bc0409df90103ce00f104201c410403c5d77878b7ef02009e40402040880217f8839f002075c0020dff8081c7008038e12007bc2400ffbc0441f80083f10e20)
(.node 32
(.leaf 32 0xc42020ffbc080407808800e0217e001c20c4008027007902ef0f100221c21c3c08440781084010e2701c1c2147804420080880020e172001e2fc0038c20800887f002111e00422000045c70070862f011081e1c21fc004448888836ffff11000002dbbc401c78090092e100)
(.leaf 32 0x7c201c2fc40385bf007085110210c4002210bc04021007882200e109c0022f7f804040801003f00f27dfc1e223c004dd7700806000127ffc0402040084400009060f0f201fc04024080840f9010042101007c002020400480f000804f00110a401c21000044100010bc000e1)))))
(.node 160
(.node 64
(.node 32
(.leaf 32 0xe01e422003c842000f13800ee10c01e221003f842000f0851202075c202020b804020780887010110a000201404081fff810bbf00f1120004204803842f807980000120a0004217c80440900083d000f10e20022203c0484888103bfe0f105e0040fc003c9e8807885ff0f2)
(.leaf 32 0x5c02e403c05f8070184101010fe040223c08044000808410e0271c1c021c884003f7880862f101081fc0210078043f80808602f110801e221c00445f787100710f211001e241c00885f000f0bce0f100a20242eb838403007f93c00ff105c1fe200407842000888200110))
(.node 32
(.leaf 32 0x75dc2001800409fff10008102011000204183fc0807f100090220103e440010844001f0080081010203c02001000404100100bfef200101e20220084003010808621100101c2041c7c40827078102eff010023c021c3c8044079008401e02701dc02183c40428f0808401101)
(.node 32
(.leaf 32 0x7a01e021c4040430090082ff20173ffc021c7c8044889003f00f027a21e0217ffc09bf07008320f0212024041c8040837f880bcef1000a2240218804042178800220e0109c02020fc3c09f7f78088f01037a1dc021bc840441010084ff101781dc020843c0828f88107ff201)
(.leaf 32 0xe03c0223840082017888601f020641e221043c85f087080600f120c41e02eb83c4020809084f02f108003e2df838401880f08400f210e003c414408002807f087001e111c02041448800380880850010077e1e02e7c38044801008120e010be1e0600004082801008120100))))
(.node 96
(.node 32
(.leaf 32 0x63e20413fc804478801b7ee1001204200f038804381080bdfe002102200414b800410100084ff00279fc00214384083108000311e01081e4021c078084f900088221000bde202e43c005f870018411001042200023c8004400800841e00271dc0021bc400430f801050fe01)
(.node 32
(.leaf 32 0x763e002e7f8005f8f001012e0010bfe006000400828100088110010242000f43c00420f900862f00107fc0042044801d7f780befe00211e5e02183c011f8780108012026fdc00210448042797808401f01045e20008b800427080087f210179de004178800417f8808902001)
(.leaf 32 0xe5e202207c0083817888801f02065e022e7fc041e7f81086f2011083e042183c049d7f078b9ef0107fc2040ebbc081bff008041102109e41e210043c41178083f2e0107bfc1e2dfb80404810083c0e02106221c2103c084380871050f0e1065e202e7fc401e7f9008501201)))
(.node 32
(.leaf 32 0x10402041c804042978800620e017fc40021880004378081862e00177de004f384004408001041f0010de20060c7f804388100bef22007de1c042483805cf0000892e0010e42200f3c0008490000822000107c1e041c840000f7f8084f02010e21c0413bc404279000871e002)
(.node 32
(.leaf 32 0xe200401bc004c18f870871002103e2042fbc0388490070872101007c01e407bc3c427801087100e20e5e0221048801bf08803cf120077e0202f388401d7870080f0e0277e2002ebf800437800104f00037be00021040008008001061f201125e00213f80082080008620f02)
(.leaf 23 0x244000020811037e01100c21e422483c05cf07880310fe103c1fe22043c0820901005100206fc202024b8041df800880f00e27bc01e4e3bc041e7081007200110a5e0201c803c4310070832e010)))))))
def extra : List (Nat × Nat) := extraStore.chunks
private theorem extraStore_ok : extraStore.valid=true := by decide +kernel
private theorem extraLookup (i : Nat) : extraStore.pick 27 i=K4Packed.read 27 extra i := K4Quick.Store.pick_ok _ _ extraStore_ok _

def bank (i : Nat) : A := if i<1675 then fastAtom i else
  if i<3074 then ((extraStore.pick 27 (i-1675)).map unpackAtom).getD fallback else fallback
private def t1 : List (Nat × Nat) := K4Quick.st1.chunks
private def t2 : List (Nat × Nat) := K4Quick.st2.chunks
private def t3 : List (Nat × Nat) := K4Quick.st3.chunks
private def t4 : List (Nat × Nat) := K4Quick.st4.chunks
def maps (s i : Nat) : Nat := if 1675 ≤ i then 6148 else match s with
  | 0 => 2*i
  | 1 => (K4Quick.st1.pick 13 i).getD 0
  | 2 => (K4Quick.st2.pick 13 i).getD 0
  | 3 => (K4Quick.st3.pick 13 i).getD 0
  | 4 => (K4Quick.st4.pick 13 i).getD 0
  | _ => 2*i
end K4Packet
end

section
namespace K4Packet
open K4Guard K4Linear K4Atlas

def validEntry (s i : Nat) : Bool :=
  let a := moved s (fastAtom i)
  let key := maps s i
  equivalent a.1 (bank (key/2)) && (a.2 == decide (key%2=1))

theorem oneEntry {s i : Nat} (h : validEntry s i=true) (x : V) :
    (fastAtom i).value (lower s x)=codeEval (fun j => (bank j).value x) (maps s i) := by
  obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
  have val := equivalent_eq h1
  have flip := beq_iff_eq.mp h2
  rw [moved_value,val,flip]
  by_cases eq : maps s i %2=1 <;> simp [codeEval,eq]

theorem rawLength : atoms.length=1675 := by decide +kernel

theorem allMapOK (verified : ∀ s<5,∀ i<1675,validEntry s i=true)
    (s : Nat) (hs : s<5) (x : V) : mapOK maps (fun j => (bank j).value x) x s := by
  intro i
  change ((atoms[i]?).getD fallback).value (lower s x)=_
  rw [← fastAtom_ok]
  by_cases hi : i<1675
  · exact oneEntry (verified s hs i hi) x
  · have upper : atoms.length ≤ i := by rw [rawLength]; omega
    have no : atoms[i]?=none := by simp [Nat.not_lt.mpr upper]
    rw [fastAtom_ok,no]
    simp [codeEval,maps,Nat.le_of_not_gt hi,bank,fallback,A.value,V.zero,V.dot]

end K4Packet
end

section
namespace K4Cuts
open K4Linear
structure Step where
  i : Nat
  j : Nat
  p : Nat
  q : Nat
  byN : Nat

def combine (t : Step) (s r : C) : C :=
  ⟨V.linear t.p s.w (V.linear t.q r.w .zero), t.p*s.cap+t.q*r.cap⟩

theorem combine_ok (x : V) (t : Step) {s r : C} (h : s.holds x) (k : r.holds x) :
    (combine t s r).holds x := by
  change (V.linear t.p s.w (V.linear t.q r.w .zero)).dot x ≤ _
  rw [V.linear_dot,V.linear_dot]
  have hz : V.zero.dot x=0 := by simp [V.zero,V.dot]
  rw [hz,add_zero]
  exact add_le_add (mul_le_mul_of_nonneg_left h (by positivity)) (mul_le_mul_of_nonneg_left k (by positivity))

def divided (c : C) (v : Nat) : C :=
  ⟨⟨c.w.a/v,c.w.b/v,c.w.c/v,c.w.d/v,c.w.e/v⟩,c.cap/v⟩

def exactDiv (c : C) (v : Nat) := decide (0< v ∧ V.linear v (divided c v).w .zero=c.w)

theorem divided_ok {x : V} {c : C} {v : Nat} (h : c.holds x) (good : exactDiv c v=true) :
    (divided c v).holds x := by
  obtain ⟨hp,he⟩ := of_decide_eq_true good
  change (divided c v).w.dot x ≤ c.cap/(v:Int)
  apply (Int.le_ediv_iff_mul_le (by exact_mod_cast hp)).2
  rw [mul_comm]
  have bound := V.linear_dot (v:Int) (divided c v).w V.zero x
  have hz : V.zero.dot x=0 := by simp [V.zero,V.dot]
  rw [he,hz,add_zero] at bound
  rw [←bound]
  exact h

def nonnegRows : List C :=
  [⟨⟨-1,0,0,0,0⟩,0⟩,⟨⟨0,-1,0,0,0⟩,0⟩,⟨⟨0,0,-1,0,0⟩,0⟩,
   ⟨⟨0,0,0,-1,0⟩,0⟩,⟨⟨0,0,0,0,-1⟩,0⟩]
theorem nonnegRows_ok {x : V} (h : x.nn) : ∀ z∈nonnegRows,z.holds x := by
  rcases h with ⟨a,b,c,d,e⟩
  intro z hz
  simp only [nonnegRows,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl <;> simp [C.holds,V.dot, *]

def accepts (pool : List C) (final : Nat) : List Step → Bool
  | [] =>
    match pool[final]? with
    | some c => decide (c.w.nn ∧ c.cap<0)
    | none => false
  | h::hs =>
    match pool[h.i]?,pool[h.j]? with
    | some left,some right =>
      let z := combine h left right
      exactDiv z h.byN && accepts (pool++[divided z h.byN]) final hs
    | _,_ => false

theorem accepts_no {x : V} (pos : x.nn) (final : Nat) :
    ∀ steps pool, (∀ c∈pool,c.holds x) → accepts pool final steps ≠ true
  | [],pool,all,h => by
    cases he : pool[final]? with
    | none => simp [accepts,he] at h
    | some c =>
      have hh : c.w.nn ∧ c.cap<0 := by simpa [accepts,he] using h
      exact (not_lt_of_ge (le_trans (V.dot_nn hh.1 pos) (all c (List.mem_of_getElem? he)))) hh.2
  | st::ss,pool,all,h => by
    cases hl : pool[st.i]? with
    | none => simp [accepts,hl] at h
    | some a =>
      cases hr : pool[st.j]? with
      | none => simp [accepts,hl,hr] at h
      | some b =>
        have both : exactDiv (combine st a b) st.byN=true ∧
            accepts (pool++[divided (combine st a b) st.byN]) final ss=true := by
          simpa only [accepts,hl,hr,Bool.and_eq_true] using h
        apply accepts_no pos final ss _ _ both.2
        intro c hc
        rcases List.mem_append.mp hc with h1|h1
        · exact all c h1
        · have := List.mem_singleton.mp h1
          subst c
          exact divided_ok (combine_ok x st (all a (List.mem_of_getElem? hl)) (all b (List.mem_of_getElem? hr))) both.1

structure Trace where
  steps : List Step
  final : Nat
def check (cs : List C) (t : Trace) := accepts (cs++nonnegRows) t.final t.steps
theorem check_no {x : V} (hx : x.nn) (cs : List C) (t : Trace) (valid : ∀ c∈cs,c.holds x) :
    check cs t ≠ true := accepts_no hx _ _ _ (fun c hc => (List.mem_append.mp hc).elim (valid c) (nonnegRows_ok hx c))

def checkMany (cs : List C) (ts : List Trace) := ts.any (check cs)
theorem many_no {x : V} (hx : x.nn) (cs : List C) (ts : List Trace) (valid : ∀ c∈cs,c.holds x) :
    checkMany cs ts=false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨t,_,h⟩ := List.any_eq_true.mp hit
  exact check_no hx cs t valid h

def noBranch (ls : List Lit) (ts : List Trace) : Bool :=
  let cs := constraints ls
  checkMany cs ts || everyRem (fun r => !(ls.all (fun (a,b) => a.compat b r)) ||
    checkMany (cs.map (C.shift r)) ts)

theorem noBranch_ok {x : V} (hx : x.nn) (ls : List Lit) (ts : List Trace)
    (all : ∀ z∈ls,z.1.value x=z.2) : noBranch ls ts ≠ true := by
  let cs := constraints ls
  have hc : ∀ c∈cs,c.holds x := by
    intro c h
    obtain ⟨p,hp,hee⟩ := List.mem_filterMap.mp h
    exact A.ineq_ok (all p hp) c hee
  intro h
  obtain h|h := Bool.or_eq_true_iff.mp h
  · exact Bool.noConfusion ((many_no hx _ _ hc).symm.trans h)
  · have check := everyRem_ok h x
    have hp : (ls.all (fun (a,b) => a.compat b (rem x)))=true :=
      List.all_eq_true.mpr (fun p h => A.compat_ok (all p h))
    have hv : ∀ q∈cs.map (C.shift (rem x)),q.holds (quo x) := by
      intro q hh
      obtain ⟨c,hin,rfl⟩ := List.mem_map.mp hh
      exact C.shift_ok (hc c hin)
    change (!(ls.all _) || checkMany (cs.map (C.shift (rem x))) ts)=true at check
    simp [hp,many_no (quo_nn hx) _ ts hv] at check

end K4Cuts
end

section
namespace K4Core
open K4Linear K4Guard
inductive Cert where
  | ray (rows : List (List Nat))
  | cut (rows : List K4Cuts.Trace)

def valid (bank : Nat → A) (facts : Facts) (proof : Cert) : Bool :=
  let ls := facts.map (fun p => (bank p.1,p.2))
  match proof with
  | .ray r => noCore ls r
  | .cut r => K4Cuts.noBranch ls r

theorem sound {x : V} {bank : Nat → A} {facts : Facts} {proof : Cert} (nn : x.nn)
    (ok : valid bank facts proof=true) : ¬agree (fun j => (bank j).value x) facts := by
  intro factsOk
  let ls := facts.map fun p => (bank p.1,p.2)
  have all : ∀ p∈ls,p.1.value x=p.2 := by
    intro p hp
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hp
    exact factsOk f hf
  cases proof with
  | ray rs => exact noCore_ne nn ls rs all ok
  | cut ts => exact K4Cuts.noBranch_ok nn ls ts all ok

def page (pages : Array (Array Nat)) (i : Nat) : Nat :=
  ((pages[i/32]?).getD #[])[i%32]?.getD 0

def vector (n : Nat) : List Nat := K4Wire.words ((n/16)%16) (n%16) (n/256)
def rowWords (n : Nat) : List Nat := K4Wire.words 13 (n%16) (n/2^17)
def clause (n : Nat) : Facts := (rowWords n).map K4Packet.lit
def packID (n : Nat) : Nat := (n/16)%8192
def raysFrom (rs bundle : Array (Array Nat)) (n : Nat) : List (List Nat) :=
  let v := page bundle n
  (K4Wire.words 12 (v%8) (v/8)).map (fun i => vector (page rs i))

def tile (f : Nat → Bool) (offset len : Nat) :=
  (List.range len).all (fun i => f (offset+i))

theorem in_tile {f : Nat → Bool} {start count : Nat} (h : tile f start count=true)
    {i : Nat} (hi : start≤ i ∧ i< start+count) : f i=true := by
  have le : i-start < count := by omega
  have good := (List.all_eq_true.mp h) (i-start) (List.mem_range.mpr le)
  simpa only [Nat.add_sub_cancel' hi.1] using good

end K4Core
end

section
section
namespace K4Pages

def Verified (f : Nat → Bool) (a b : Nat) : Prop := ∀ i, a≤ i → i< b → f i=true

theorem check {f : Nat → Bool} {a b : Nat} (h : K4Core.tile f a (b-a)=true) : Verified f a b := by
  intro i lo hi
  exact K4Core.in_tile h (by omega)

theorem join {f : Nat → Bool} {a b c : Nat} (h : Verified f a b) (j : Verified f b c) : Verified f a c := by
  intro i lo hi
  by_cases m : i< b
  · exact h i lo m
  · exact j i (by omega) hi
end K4Pages
end

section
namespace K4Pages
theorem halves {f : Nat → Bool} {a b : Nat} (l : Verified f a ((a+b)/2)) (r : Verified f ((a+b)/2) b) : Verified f a b := join l r
end K4Pages
end
end

section
namespace K4Packet
private def mapChannel0 := validEntry 0
end K4Packet
namespace K4Packet
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem checkedChannel0Chunk0 : K4Pages.Verified mapChannel0 0 280 := by
  apply K4Pages.halves <;> apply K4Pages.halves <;> apply K4Pages.halves
  all_goals apply K4Pages.check <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem checkedChannel0Chunk1 : K4Pages.Verified mapChannel0 280 560 := by
  apply K4Pages.halves <;> apply K4Pages.halves <;> apply K4Pages.halves
  all_goals apply K4Pages.check <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem checkedChannel0Chunk2 : K4Pages.Verified mapChannel0 560 840 := by
  apply K4Pages.halves <;> apply K4Pages.halves <;> apply K4Pages.halves
  all_goals apply K4Pages.check <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem checkedChannel0Chunk3 : K4Pages.Verified mapChannel0 840 1120 := by
  apply K4Pages.halves <;> apply K4Pages.halves <;> apply K4Pages.halves
  all_goals apply K4Pages.check <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem checkedChannel0Chunk4 : K4Pages.Verified mapChannel0 1120 1400 := by
  apply K4Pages.halves <;> apply K4Pages.halves <;> apply K4Pages.halves
  all_goals apply K4Pages.check <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem checkedChannel0Chunk5 : K4Pages.Verified mapChannel0 1400 1675 := by
  apply K4Pages.halves <;> apply K4Pages.halves <;> apply K4Pages.halves
  all_goals apply K4Pages.check <;> decide +kernel
theorem checkedChannel0 (i : Nat) (bound : i<1675) : mapChannel0 i=true :=
  (K4Pages.join (K4Pages.join checkedChannel0Chunk0 (K4Pages.join checkedChannel0Chunk1 checkedChannel0Chunk2)) (K4Pages.join checkedChannel0Chunk3 (K4Pages.join checkedChannel0Chunk4 checkedChannel0Chunk5))) i (Nat.zero_le _) bound
end K4Packet

namespace K4Packet
private def mapChannel1 := validEntry 1
end K4Packet
namespace K4Packet
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem checkedChannel1Chunk0 : K4Pages.Verified mapChannel1 0 280 := by
  apply K4Pages.halves <;> apply K4Pages.halves <;> apply K4Pages.halves
  all_goals apply K4Pages.check <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem checkedChannel1Chunk1 : K4Pages.Verified mapChannel1 280 560 := by
  apply K4Pages.halves <;> apply K4Pages.halves <;> apply K4Pages.halves
  all_goals apply K4Pages.check <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem checkedChannel1Chunk2 : K4Pages.Verified mapChannel1 560 840 := by
  apply K4Pages.halves <;> apply K4Pages.halves <;> apply K4Pages.halves
  all_goals apply K4Pages.check <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem checkedChannel1Chunk3 : K4Pages.Verified mapChannel1 840 1120 := by
  apply K4Pages.halves <;> apply K4Pages.halves <;> apply K4Pages.halves
  all_goals apply K4Pages.check <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem checkedChannel1Chunk4 : K4Pages.Verified mapChannel1 1120 1400 := by
  apply K4Pages.halves <;> apply K4Pages.halves <;> apply K4Pages.halves
  all_goals apply K4Pages.check <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem checkedChannel1Chunk5 : K4Pages.Verified mapChannel1 1400 1675 := by
  apply K4Pages.halves <;> apply K4Pages.halves <;> apply K4Pages.halves
  all_goals apply K4Pages.check <;> decide +kernel
theorem checkedChannel1 (i : Nat) (bound : i<1675) : mapChannel1 i=true :=
  (K4Pages.join (K4Pages.join checkedChannel1Chunk0 (K4Pages.join checkedChannel1Chunk1 checkedChannel1Chunk2)) (K4Pages.join checkedChannel1Chunk3 (K4Pages.join checkedChannel1Chunk4 checkedChannel1Chunk5))) i (Nat.zero_le _) bound
end K4Packet

namespace K4Packet
private def mapChannel2 := validEntry 2
end K4Packet
namespace K4Packet
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem checkedChannel2Chunk0 : K4Pages.Verified mapChannel2 0 280 := by
  apply K4Pages.halves <;> apply K4Pages.halves <;> apply K4Pages.halves
  all_goals apply K4Pages.check <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem checkedChannel2Chunk1 : K4Pages.Verified mapChannel2 280 560 := by
  apply K4Pages.halves <;> apply K4Pages.halves <;> apply K4Pages.halves
  all_goals apply K4Pages.check <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem checkedChannel2Chunk2 : K4Pages.Verified mapChannel2 560 840 := by
  apply K4Pages.halves <;> apply K4Pages.halves <;> apply K4Pages.halves
  all_goals apply K4Pages.check <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem checkedChannel2Chunk3 : K4Pages.Verified mapChannel2 840 1120 := by
  apply K4Pages.halves <;> apply K4Pages.halves <;> apply K4Pages.halves
  all_goals apply K4Pages.check <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem checkedChannel2Chunk4 : K4Pages.Verified mapChannel2 1120 1400 := by
  apply K4Pages.halves <;> apply K4Pages.halves <;> apply K4Pages.halves
  all_goals apply K4Pages.check <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem checkedChannel2Chunk5 : K4Pages.Verified mapChannel2 1400 1675 := by
  apply K4Pages.halves <;> apply K4Pages.halves <;> apply K4Pages.halves
  all_goals apply K4Pages.check <;> decide +kernel
theorem checkedChannel2 (i : Nat) (bound : i<1675) : mapChannel2 i=true :=
  (K4Pages.join (K4Pages.join checkedChannel2Chunk0 (K4Pages.join checkedChannel2Chunk1 checkedChannel2Chunk2)) (K4Pages.join checkedChannel2Chunk3 (K4Pages.join checkedChannel2Chunk4 checkedChannel2Chunk5))) i (Nat.zero_le _) bound
end K4Packet

namespace K4Packet
private def mapChannel3 := validEntry 3
end K4Packet
namespace K4Packet
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem checkedChannel3Chunk0 : K4Pages.Verified mapChannel3 0 280 := by
  apply K4Pages.halves <;> apply K4Pages.halves <;> apply K4Pages.halves
  all_goals apply K4Pages.check <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem checkedChannel3Chunk1 : K4Pages.Verified mapChannel3 280 560 := by
  apply K4Pages.halves <;> apply K4Pages.halves <;> apply K4Pages.halves
  all_goals apply K4Pages.check <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem checkedChannel3Chunk2 : K4Pages.Verified mapChannel3 560 840 := by
  apply K4Pages.halves <;> apply K4Pages.halves <;> apply K4Pages.halves
  all_goals apply K4Pages.check <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem checkedChannel3Chunk3 : K4Pages.Verified mapChannel3 840 1120 := by
  apply K4Pages.halves <;> apply K4Pages.halves <;> apply K4Pages.halves
  all_goals apply K4Pages.check <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem checkedChannel3Chunk4 : K4Pages.Verified mapChannel3 1120 1400 := by
  apply K4Pages.halves <;> apply K4Pages.halves <;> apply K4Pages.halves
  all_goals apply K4Pages.check <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem checkedChannel3Chunk5 : K4Pages.Verified mapChannel3 1400 1675 := by
  apply K4Pages.halves <;> apply K4Pages.halves <;> apply K4Pages.halves
  all_goals apply K4Pages.check <;> decide +kernel
theorem checkedChannel3 (i : Nat) (bound : i<1675) : mapChannel3 i=true :=
  (K4Pages.join (K4Pages.join checkedChannel3Chunk0 (K4Pages.join checkedChannel3Chunk1 checkedChannel3Chunk2)) (K4Pages.join checkedChannel3Chunk3 (K4Pages.join checkedChannel3Chunk4 checkedChannel3Chunk5))) i (Nat.zero_le _) bound
end K4Packet

namespace K4Packet
private def mapChannel4 := validEntry 4
end K4Packet
namespace K4Packet
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem checkedChannel4Chunk0 : K4Pages.Verified mapChannel4 0 280 := by
  apply K4Pages.halves <;> apply K4Pages.halves <;> apply K4Pages.halves
  all_goals apply K4Pages.check <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem checkedChannel4Chunk1 : K4Pages.Verified mapChannel4 280 560 := by
  apply K4Pages.halves <;> apply K4Pages.halves <;> apply K4Pages.halves
  all_goals apply K4Pages.check <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem checkedChannel4Chunk2 : K4Pages.Verified mapChannel4 560 840 := by
  apply K4Pages.halves <;> apply K4Pages.halves <;> apply K4Pages.halves
  all_goals apply K4Pages.check <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem checkedChannel4Chunk3 : K4Pages.Verified mapChannel4 840 1120 := by
  apply K4Pages.halves <;> apply K4Pages.halves <;> apply K4Pages.halves
  all_goals apply K4Pages.check <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem checkedChannel4Chunk4 : K4Pages.Verified mapChannel4 1120 1400 := by
  apply K4Pages.halves <;> apply K4Pages.halves <;> apply K4Pages.halves
  all_goals apply K4Pages.check <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem checkedChannel4Chunk5 : K4Pages.Verified mapChannel4 1400 1675 := by
  apply K4Pages.halves <;> apply K4Pages.halves <;> apply K4Pages.halves
  all_goals apply K4Pages.check <;> decide +kernel
theorem checkedChannel4 (i : Nat) (bound : i<1675) : mapChannel4 i=true :=
  (K4Pages.join (K4Pages.join checkedChannel4Chunk0 (K4Pages.join checkedChannel4Chunk1 checkedChannel4Chunk2)) (K4Pages.join checkedChannel4Chunk3 (K4Pages.join checkedChannel4Chunk4 checkedChannel4Chunk5))) i (Nat.zero_le _) bound
end K4Packet

namespace K4Packet
theorem maps_verified (s : Nat) (hs : s<5) (i : Nat) (hi : i<1675) : validEntry s i=true := by
  interval_cases s
  · exact checkedChannel0 i hi
  · exact checkedChannel1 i hi
  · exact checkedChannel2 i hi
  · exact checkedChannel3 i hi
  · exact checkedChannel4 i hi
theorem physical_map {s : Nat} (h : s<5) (x : K4Linear.V) :
    K4Atlas.mapOK maps (fun j => (bank j).value x) x s := allMapOK maps_verified s h x
end K4Packet
end

section
namespace K4Quick
open K4Atlas K4Packet K4Guard
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem vnodeData : snodeData.valid=true := K4Atlas.edgeStore_ok
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem vt1 : st1.valid=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem vt2 : st2.valid=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem vt3 : st3.valid=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem vt4 : st4.valid=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def edge (i : Nat) := (snodeData.pick 39 (i-2)).getD 0
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem edge_ok (i : Nat) : edge i=fastEdge i := rfl
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def shifts (s i : Nat) : Nat := if 1675 ≤ i then 6148 else match s with
  | 0 => 2*i
  | 1 => (st1.pick 13 i).getD 0
  | 2 => (st2.pick 13 i).getD 0
  | 3 => (st3.pick 13 i).getD 0
  | 4 => (st4.pick 13 i).getD 0
  | _ => 2*i
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem shifts_ok (s i : Nat) : shifts s i=maps s i := rfl
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def program : Nat → Nat → Tree
  | 0,i => .leaf (i%2)
  | d+1,i => if i<2 then .leaf i else
    let w := edge i
    .node (w/2^28) (program d (w/2^14%2^14)) (program d (w%2^14))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem program_ok (d i : Nat) : program d i=fastTree d i := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih => simp only [program,fastTree,edge_ok,ih]; rfl
end K4Quick
end

section
open K4Quick K4Linear K4Atlas K4Guard
namespace K4ParityPacket

def bank (i : Nat) : A := if i=3075 then .le ⟨2,-1,-1,-1,-1⟩ (-10)
  else if i=3076 then .le ⟨1,-1,-1,-1,0⟩ (-10) else K4Packet.bank i

def smallStore (store : Store) := (store.chunks.flatMap (fun r => K4Packed.unpack 13 r.1 r.2)).all (fun i => decide (i≤6148))

theorem small_key (store : Store) (good : store.valid=true) (bound : smallStore store=true) (i : Nat) :
    (store.pick 13 i).getD 0≤6148 := by
  rw [Store.pick_ok _ _ good,K4Packed.read_eq]
  cases h : (store.chunks.flatMap (fun r => K4Packed.unpack 13 r.1 r.2))[i]? with
  | none => decide
  | some value =>
    exact of_decide_eq_true (List.all_eq_true.mp bound value (List.mem_iff_getElem?.mpr ⟨i,h⟩))

set_option maxRecDepth 10000 in
private theorem small1 : smallStore st1=true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem small2 : smallStore st2=true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem small3 : smallStore st3=true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem small4 : smallStore st4=true := by decide +kernel

theorem map_upper (s i : Nat) (hs : s<5) : K4Packet.maps s i≤6148 := by
  rw [←shifts_ok]
  by_cases hi : 1675≤ i
  · simp [shifts,hi]
  · interval_cases s
    · simp [shifts,hi]; omega
    · simpa only [shifts,hi,if_false] using small_key st1 vt1 small1 i
    · simpa only [shifts,hi,if_false] using small_key st2 vt2 small2 i
    · simpa only [shifts,hi,if_false] using small_key st3 vt3 small3 i
    · simpa only [shifts,hi,if_false] using small_key st4 vt4 small4 i

theorem physical_map {s : Nat} (hs : s<5) (x : V) : mapOK K4Packet.maps (fun j => (bank j).value x) x s := by
  intro i
  have old := K4Packet.physical_map hs x i
  have lt := map_upper s i hs
  simpa only [codeEval,bank,show K4Packet.maps s i/2 ≠ 3075 by omega,
    show K4Packet.maps s i/2 ≠ 3076 by omega,if_false] using old
end K4ParityPacket
end

section
open K4Guard K4Linear K4Atlas
open OMA.A347637.Blocks OMA.A347637.Blocks.Oracle
namespace K4Packet
private theorem atom557 : bank 557=A.le ⟨1,0,0,0,0⟩ (0) := equivalent_eq (by decide +kernel)
private theorem atom12 : bank 12=A.le ⟨0,1,0,0,0⟩ (-1) := equivalent_eq (by decide +kernel)
private theorem atom23 : bank 23=A.le ⟨0,1,-1,0,0⟩ (0) := equivalent_eq (by decide +kernel)
private theorem atom15 : bank 15=A.le ⟨0,0,1,-1,0⟩ (0) := equivalent_eq (by decide +kernel)
private theorem atom11 : bank 11=A.le ⟨0,0,0,1,-1⟩ (0) := equivalent_eq (by decide +kernel)
private theorem atom1 : bank 1=A.le ⟨1,0,0,0,-1⟩ (-1) := equivalent_eq (by decide +kernel)
private theorem atom2670 : bank 2670=A.le ⟨1,0,0,0,0⟩ (8) := equivalent_eq (by decide +kernel)
private theorem atom44 : bank 44=A.par ⟨1,0,0,0,0⟩ := equivalent_eq (by decide +kernel)
private theorem atom2671 : bank 2671=A.le ⟨1,-1,-1,-1,-1⟩ (-10) := equivalent_eq (by decide +kernel)
private theorem atom13 : bank 13=A.le ⟨0,1,0,0,0⟩ (0) := equivalent_eq (by decide +kernel)
private theorem atom22 : bank 22=A.le ⟨0,1,-1,0,0⟩ (-1) := equivalent_eq (by decide +kernel)
private theorem atom16 : bank 16=A.le ⟨0,0,1,-1,0⟩ (-1) := equivalent_eq (by decide +kernel)
private theorem atom10 : bank 10=A.le ⟨0,0,0,1,-1⟩ (-1) := equivalent_eq (by decide +kernel)
def domain (b : Nat) (p : Pattern) : Facts :=
  [(557,false),(12,false),(23,true),(15,true),(11,true),(1,false)] ++
  (if b=5 then [(2670,false),(44,false),(2671,false)] else []) ++
  [(13,p.zero),(22,!p.ab),(16,!p.bc),(10,!p.cd)]
theorem domain_sound {k a b c d level : Nat} {q : Counts} {p : Pattern}
    (hlevel : q.q0+q.q1+q.q2+q.q3=level) (hs : Inputs k q p a b c d) :
    agree (fun j => (bank j).value ⟨k,a,b,c,d⟩) (domain level p) := by
  have k1:=hs.k1; have a0:=hs.a0; have ab:=hs.ab; have bc:=hs.bc
  have cd:=hs.cd; have dk:=hs.dk; have k9:=hs.k9; have oo:=hs.odd
  have aa:=hs.first; have bb:=hs.second; have cc:=hs.third; have zz:=hs.zero
  intro z hz
  simp only [domain,List.mem_append] at hz
  rcases hz with (common|extra)|ties
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at common
    rcases common with rfl|rfl|rfl|rfl|rfl|rfl
    · simp [atom557,A.value,V.dot]
      omega
    · simp [atom12,A.value,V.dot]
      omega
    · simp [atom23,A.value,V.dot]
      omega
    · simp [atom15,A.value,V.dot]
      omega
    · simp [atom11,A.value,V.dot]
      omega
    · simp [atom1,A.value,V.dot]
      omega
  · by_cases five : level=5
    · have cap:=hs.five (hlevel.trans five)
      simp only [five,ite_true,List.mem_cons,List.not_mem_nil,or_false] at extra
      rcases extra with rfl|rfl|rfl
      · simp [atom2670,A.value,V.dot]
        omega
      · simp [atom44,A.value,V.dot]
        omega
      · simp [atom2671,A.value,V.dot]
        omega
    · simp [five] at extra
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at ties
    rcases ties with rfl|rfl|rfl|rfl
    · cases hp : p.zero <;> simp [hp,intRelation,atom13,A.value,V.dot] at * <;> omega
    · cases hp : p.ab <;> simp [hp,intRelation,atom22,A.value,V.dot] at * <;> omega
    · cases hp : p.bc <;> simp [hp,intRelation,atom16,A.value,V.dot] at * <;> omega
    · cases hp : p.cd <;> simp [hp,intRelation,atom10,A.value,V.dot] at * <;> omega
end K4Packet
end

section
open K4Guard K4Linear K4Atlas
open OMA.A347637.Blocks OMA.A347637.Blocks.Oracle
namespace K4ParityPacket

def domain (level : Nat) (p : Pattern) (odd : Bool) : Facts :=
  K4Packet.domain level p ++
  (if level=5 then [(2750,true),(70,odd)] else [(2670,false),(44,false),(3075,false),(70,!odd)])

private theorem atom2750 : bank 2750 = .le ⟨0,1,0,0,0⟩ 5 := by
  change K4Packet.bank 2750=_
  exact equivalent_eq (by decide +kernel)
private theorem atom70 : bank 70 = .par ⟨0,1,1,1,1⟩ := by
  change K4Packet.bank 70=_
  exact equivalent_eq (by decide +kernel)
private theorem atom2670 : bank 2670 = .le ⟨1,0,0,0,0⟩ 8 := by
  change K4Packet.bank 2670=_
  exact equivalent_eq (by decide +kernel)
private theorem atom44 : bank 44 = .par ⟨1,0,0,0,0⟩ := by
  change K4Packet.bank 44=_
  exact equivalent_eq (by decide +kernel)
private theorem original {j level : Nat} {v : Bool} {p : Pattern} (h : (j,v)∈K4Packet.domain level p) :
    bank j = K4Packet.bank j := by
  have lt : j<3075 := by
    by_cases h5 : level=5
    all_goals simp only [K4Packet.domain,h5,ite_true,ite_false,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    all_goals omega
  simp [bank,show j≠3075 by omega,show j≠3076 by omega]

theorem domain_sound {k a b c d level : Nat} {q : Counts} {p : Pattern} {odd : Bool}
    (hlevel : q.q0+q.q1+q.q2+q.q3=level) (hs : Inputs k q p a b c d)
    (lv : level=4 ∨ level=5) (cap : k*level+(a+b+c+d)≤6*k+9)
    (small : level=5 → a≤5) (hp : odd = decide ((k*level+(a+b+c+d))%2=1)) :
    agree (fun j => (bank j).value ⟨k,a,b,c,d⟩) (domain level p odd) := by
  have base := K4Packet.domain_sound hlevel hs
  have hk:=hs.k9
  have ho:=hs.odd
  intro z hz
  rcases List.mem_append.mp hz with x|y
  · rcases z with ⟨j,v⟩
    simpa only [original x] using base (j,v) x
  · rcases lv with rfl|rfl
    · simp only [show (4:Nat)≠5 by decide,if_false,List.mem_cons,List.not_mem_nil,or_false] at y
      rcases y with rfl|rfl|rfl|rfl
      · simp [atom2670,A.value,V.dot]
        omega
      · simp [atom44,A.value,V.dot]
        omega
      · simp [bank,A.value,V.dot]
        omega
      · subst odd
        simp [atom70,A.value,V.dot]
        apply Bool.eq_iff_iff.mpr
        simp
        omega
    · simp only [if_true,List.mem_cons,List.not_mem_nil,or_false] at y
      rcases y with rfl|rfl
      · simp [atom2750,A.value,V.dot]
        exact_mod_cast small rfl
      · subst odd
        simp [atom70,A.value,V.dot]
        omega
end K4ParityPacket
end

section
open OMA.S_oeis_a347637 OMA.A347637 OMA.A347637.Blocks OMA.A347637.Blocks.Oracle
open OMA.A347637.Blocks.ParityStrategy
namespace K4ParityPacket

def count (q : Counts) := q.q0+q.q1+q.q2+q.q3

theorem eta_counts (b : Position) : (Wire.counts b).position=b := by
  funext i
  fin_cases i <;> rfl

theorem count_sum (b : Position) : count (Wire.counts b)=(∑ i,b i) := by
  rw [Fin.sum_univ_four]
  rfl

theorem amount (k : Nat) (b r : Position) : (∑ i,board k b r i)=
    k*count (Wire.counts b)+(r 0+r 1+r 2+r 3) := by
  rw [count_sum,Finset.mul_sum,Fin.sum_univ_four,Fin.sum_univ_four]
  simp [board]
  omega

private theorem res_eta (r : Position) : (![r 0,r 1,r 2,r 3] : Position)=r := by
  funext i
  fin_cases i <;> rfl

def rawChildren (k : Nat) (b : Position) (f : Fin 4 → Fin 4) (x : IPosition) :=
  AllCases (fun e : Fin 4 × Fin 4 => ¬read k (Wire.post b f e) (decI x (f e.1))) (edges b)

theorem child_law_iff {k : Nat} {b r : Position} (hb : 2≤∑ i,b i) (hp : ∀i,0< b i→0< r i) :
    rawChildren k b (firstEqual r) (integers r) ↔ childLaw k b r := by
  rw [rawChildren,allCases_iff]
  have child (i j : Fin 4) (ij : i≠j) (hi : 0< b i) :
      verdict k (transfer b i j ∘ decPerm r i) (remove r i ∘ decPerm r i) ↔
        read k (Wire.post b (firstEqual r) (i,j)) (decI (integers r) (firstEqual r i)) := by
    rw [read_eq_verdict,dec_integer r i (hp i hi)]
    · rfl
    · rw [relabel_total,transfer_sum b i j ij hi]
      exact hb
  constructor
  · intro hall i j ij hi loss
    exact hall (i,j) ((edges_iff b i j).mpr ⟨ij,hi⟩) ((child i j ij hi).mp loss)
  · intro hall e he loss
    obtain ⟨i,j⟩ := e
    obtain ⟨ij,hi⟩ := (edges_iff b i j).mp he
    exact hall i j ij hi ((child i j ij hi).mpr loss)

def rawResult (k n : Nat) (q : Counts) (p : Pattern) (r : Position) :=
  Orients n (read k q.position (integers r)) (rawChildren k q.position (firsts p) (integers r))

end K4ParityPacket
end

section
open OMA.S_oeis_a347637 OMA.A347637 OMA.A347637.Blocks OMA.A347637.Blocks.Oracle
open OMA.A347637.Blocks.ParityStrategy K4ParityPacket
namespace K4Fallback
private def rawPrediction (k : Nat) (b r : Position) :=
  (Classical.choose OMA.R_oeis_a347637_R1.affine_partition) (∑ i,b i)
    ((b 1+b 2+b 3+2).choose 3+(b 2+b 3+1).choose 2+b 3) ![(k:Int),r 0,r 1,r 2,r 3]=true
def Certified (k N : Nat) := ∀ b r : Position, ordered r → (∀ i,r i≤ k) →
  2≤(∑ i,b i) → (∑ i,b i)≤ N → (∑ i,board k b r i)≤6*k+9 → Reach b r →
  Orients (∑ i,board k b r i) (rawPrediction k b r) (nextWins k (board k b r)=false)
def Bridge (N k : Nat) := ∀ b r : Position, (∑ i,b i)=N → (verdict k b r ↔
  K4Atlas.classify N ((b 1+b 2+b 3+2).choose 3+(b 2+b 3+1).choose 2+b 3)
    ⟨k,r 0,r 1,r 2,r 3⟩=true)
private theorem raw_correct {k N} (bridge : Bridge N k) (b r : Position) (h : (∑ i,b i)=N) :
    rawPrediction k b r ↔ verdict k b r := by
  rw [rawPrediction,K4Atlas.prescribed_classification,h]
  exact (bridge b r h).symm

theorem raise {k N : Nat} (low : 4≤ N) (high : N≤5) (previous : Certified k (N-1))
    (prev : Bridge (N-1) k) (current : Bridge N k)
    (normal : ∀ b r, ordered r → (∑ i,b i)=N → (∀ i,r i≤ k) →
      (∑ i,board k b r i)≤6*k+9 → (∃ i,0< b i ∧ r i=0) →
      ∃ i,0< b i ∧ r i=0 ∧ (verdict k b r ↔ verdict k (remove b i ∘ putLast i) (fill k r i ∘ putLast i)))
    (ordinary : ∀ b r, ordered r → (∑ i,b i)=N → (∀ i,r i≤ k) →
      (∑ i,board k b r i)≤6*k+9 → Reach b r → (∀ i,0< b i→0< r i) →
      Orients (∑ i,board k b r i) (verdict k b r) (childLaw k b r)) :
    Certified k N := by
  let R := fun b r : Position => 2≤(∑ i,b i) ∧ Reach b r
  have allB : ∀ b r, ordered r → (∑ i,b i)≤ N → (∀ i,r i≤ k) → (∑ i,board k b r i)≤6*k+9 →
      Orients (∑ i,board k b r i) (extend k R (rawPrediction k) b r) (nextWins k (board k b r)=false) := by
    apply restricted R (rawPrediction k) (fun b _ => (∑ i,b i)≤ N-1)
    · intro b r hr _ hc ht inside old
      exact previous b r hr hc inside.1 old ht inside.2
    · intro b r hr hb hc ht _ notOld zero
      have level : (∑ i,b i)=N := by omega
      obtain ⟨i,hi,hz,eq⟩ := normal b r hr level hc ht zero
      have smaller : (∑ j,(remove b i ∘ putLast i) j)=N-1 := by
        rw [relabel_total]
        have := remove_sum b i hi
        omega
      refine ⟨i,hi,hz,⟨by omega,?_⟩,(raw_correct current _ _ level).trans (eq.trans (raw_correct prev _ _ smaller).symm)⟩
      intro five
      omega
    · intro b r inside i j hij hi _ 
      have same : (∑ z,(transfer b i j ∘ decPerm r i) z)=(∑ z,b z) := by
        rw [relabel_total,transfer_sum b i j hij hi]
      refine ⟨by rw [same];exact inside.1,?_⟩
      intro five
      exact ordinary_keeps_small (inside.2 (same.symm.trans five)) i (decPerm r i)
    · intro b r hr hb hc ht inside notOld play
      have level : (∑ i,b i)=N := by omega
      apply trans (of_equiv (raw_correct current _ _ level))
      apply trans (ordinary b r hr level hc ht inside.2 play)
      apply of_equiv
      unfold childLaw
      apply forall_congr'
      intro i
      apply forall_congr'
      intro j
      apply forall_congr'
      intro ij
      apply forall_congr'
      intro hi
      apply not_congr
      exact (raw_correct current _ _ (by rw [relabel_total,transfer_sum b i j ij hi,level])).symm
  intro b r hr hc lo hi total reach
  have out := allB b r hr hi hc total
  have inside : R b r := ⟨lo,reach⟩
  exact trans (of_equiv (extend_inside inside).symm) out
end K4Fallback
end

section
namespace K4Packet.FourCover
open K4Guard

inductive Tape where
  | good
  | next (clause : Nat) (rest : Tape)
  | split (guard : Nat) (pos neg : Tape)

def unit (fs clause : Facts) : Option (Nat × Bool) :=
  match clause.filter (fun p => decide (p ∉ fs)) with
  | [p] => some (p.1,!p.2)
  | _ => none

theorem unit_sound {g : Nat → Bool} {fs clause : Facts} {v : Nat × Bool}
    (ha : agree g fs) (hc : ¬agree g clause) (h : unit fs clause=some v) : agree g (v::fs) := by
  cases eq : clause.filter (fun p => decide (p ∉ fs)) with
  | nil => simp only [unit,eq,reduceCtorEq] at h
  | cons p tail =>
    cases tail with
    | cons b tl => simp only [unit,eq,reduceCtorEq] at h
    | nil =>
      obtain rfl : (p.1,!p.2)=v := by simpa only [unit,eq,Option.some.injEq] using h
      have hn : g p.1 ≠ p.2 := by
        intro yes
        apply hc
        intro e he
        by_cases m : e ∈ fs
        · exact ha e m
        · have hh : e ∈ clause.filter (fun t => decide (t ∉ fs)) := by simp [he,m]
          rw [eq] at hh
          obtain rfl : e=p := by simpa using hh
          exact yes
      intro z hz
      rcases List.mem_cons.mp hz with rfl | old
      · cases hp : p.2 <;> cases hg : g p.1 <;> simp_all
      · exact ha z old

def run (core : Nat → Facts) (bound : Nat) (accept : Facts → Bool) : Tape → Facts → Bool
  | .good,fs => accept fs
  | .next n t,fs => decide (n< bound) && (unit fs (core n)).any (fun p => run core bound accept t (p::fs))
  | .split q l r,fs => run core bound accept l ((q,true)::fs) && run core bound accept r ((q,false)::fs)

theorem sound {core : Nat → Facts} {bound : Nat} {accept : Facts → Bool} {g : Nat → Bool} {P : Prop}
    (clauses : ∀ j< bound, ¬agree g (core j)) (ok : ∀ fs, agree g fs → accept fs=true → P) :
    ∀ t fs, agree g fs → run core bound accept t fs=true → P
  | .good,fs,ha,hv => ok fs ha hv
  | .next n t,fs,ha,hv => by
    obtain ⟨limit,h⟩ := Bool.and_eq_true_iff.mp hv
    simp only [Option.any_eq_true] at h
    obtain ⟨p,hp,hc⟩ := h
    exact sound clauses ok t _ (unit_sound ha (clauses n (of_decide_eq_true limit)) hp) hc
  | .split q l r,fs,ha,hv => by
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp hv
    cases h : g q with
    | false =>
      apply sound clauses ok r _ _ hr
      intro u hu
      rcases List.mem_cons.mp hu with rfl|hm
      · exact h
      · exact ha u hm
    | true =>
      apply sound clauses ok l _ _ hl
      intro u hu
      rcases List.mem_cons.mp hu with rfl|hm
      · exact h
      · exact ha u hm

def decode (vs : List Nat) : Tape :=
  let step (st : List Tape) (v : Nat) :=
    if v=0 then .good::st else if v%2=1 then match st with
      | t::rest => .next (v/2) t::rest
      | [] => []
    else match st with
      | r::l::rest => .split (v/2-1) l r::rest
      | _ => []
  (vs.foldl step []).head?.getD .good

end K4Packet.FourCover
end

section
namespace K4Quick
open K4Atlas K4Packet K4Guard

def call (b : Nat) (fs : Facts) (c : Call) := fastPart (shifts c.2) fs (program depth (fastRoot b c.1))
theorem call_ok (b : Nat) (fs : Facts) (c : Call) : call b fs c=oneCall b maps fs c := by
  simp only [call,oneCall,fastProgram,program_ok,funext (shifts_ok c.2)]

def check (b : Nat) (xs : List Call) (fs : Facts) :=
  match xs with
  | [] => false
  | hd::tl =>
    match call b fs hd with
    | none => false
    | some v => if v=1 then tl.all (fun c => call b fs c == some 0)
                        else tl.any (fun c => call b fs c == some 1)

theorem check_ok (b : Nat) (xs : List Call) (fs : Facts) : check b xs fs=cell b maps xs fs := by
  cases xs with
  | nil => rfl
  | cons c cs =>
    cases h : oneCall b maps fs c <;> simp only [check,cell,call_ok,h]
end K4Quick
end

section
namespace K4Quick
open K4Atlas K4Guard K4Packet K4Packet.FourCover

def number (p : Nat × Bool) := 2*p.1+p.2.toNat

theorem number_inj (p q : Nat × Bool) : number p=number q ↔ p=q := by
  obtain ⟨i,b⟩ := p
  obtain ⟨j,c⟩ := q
  cases b <;> cases c <;> simp [number] <;> omega

def add (v : Nat) (p : Nat × Bool) := v ||| 2^(number p)
def word (fs : Facts) := fs.foldr (fun p v => add v p) 0

theorem bit_word (p : Nat × Bool) : ∀ fs : Facts, (word fs).testBit (number p) = decide (p∈fs)
  | [] => by simp [word]
  | q::rest => by
    change (add (word rest) q).testBit _ = _
    simp only [add,Nat.testBit_or,Nat.testBit_two_pow,bit_word p rest,number_inj,List.mem_cons]
    by_cases h : p=q <;> simp [h,Ne.symm]

def fetch (v c : Nat) : Option Bool :=
  if v.testBit (2*(c/2)+1) then some (decide (c%2≠1)) else
  if v.testBit (2*(c/2)) then some (decide (c%2=1)) else none

theorem fetch_word (fs : Facts) (c : Nat) : fetch (word fs) c=locate fs c := by
  have h1 := bit_word (c/2,true) fs
  have h0 := bit_word (c/2,false) fs
  simp only [number,Bool.toNat_true,Bool.toNat_false,Nat.add_zero] at h1 h0
  simp only [fetch,locate,h1,h0,decide_eq_true_eq]

def part (m : Nat → Nat) (v : Nat) : Tree → Option Nat
  | .leaf n => some n
  | .node q l r =>
    match fetch v (m q) with
    | some true => part m v l
    | some false => part m v r
    | none =>
      match part m v l,part m v r with
      | some a,some b => if a=b then some a else none
      | _,_ => none

theorem part_word (m : Nat → Nat) (fs : Facts) : ∀ t, part m (word fs) t=fastPart m fs t
  | .leaf _ => rfl
  | .node q l r => by
    cases hk : locate fs (m q) with
    | none => cases hl : fastPart m fs l <;> cases hr : fastPart m fs r <;> simp only [part,fastPart,fetch_word,hk,part_word m fs l,part_word m fs r,hl,hr]
    | some a => cases a <;> simp only [part,fastPart,fetch_word,hk,part_word m fs l,part_word m fs r]

def atWord (b v : Nat) (c : Call) := part (shifts c.2) v (program depth (fastRoot b c.1))

theorem atWord_ok (b : Nat) (fs : Facts) (c : Call) : atWord b (word fs) c=call b fs c := by
  simp only [atWord,call,part_word]

def wordCheck (b : Nat) (xs : List Call) (v : Nat) :=
  match xs with
  | [] => false
  | hd::tl =>
    match atWord b v hd with
    | none => false
    | some n => if n=1 then tl.all (fun c => atWord b v c == some 0)
                        else tl.any (fun c => atWord b v c == some 1)

theorem wordCheck_ok (b : Nat) (xs : List Call) (fs : Facts) : wordCheck b xs (word fs)=cell b maps xs fs := by
  rw [←check_ok]
  cases xs with
  | nil => rfl
  | cons c cs =>
    cases h : call b fs c <;> simp only [check,wordCheck,atWord_ok,h]

def forceWord (w : Nat) (clause : Facts) :=
  match clause.filter (fun p => !(w.testBit (number p))) with
  | [p] => some (p.1,!p.2)
  | _ => none

theorem forceWord_ok (fs clause : Facts) : forceWord (word fs) clause=unit fs clause := by
  simp only [forceWord,unit,bit_word,decide_not]
  all_goals cases eq : clause.filter (fun p => !decide (p∈fs)) with
  | nil => rfl
  | cons a l => cases l <;> rfl

def wave (core : Nat → Facts) (bound : Nat) (accept : Nat → Bool) : Tape → Nat → Bool
  | .good,w => accept w
  | .next i t,w => decide (i< bound) && (forceWord w (core i)).any (fun p => wave core bound accept t (add w p))
  | .split q l r,w => wave core bound accept l (add w (q,true)) && wave core bound accept r (add w (q,false))

theorem wave_ok (core : Nat → Facts) (bound b : Nat) (xs : List Call) : ∀ (t : Tape) (fs : Facts),
    wave core bound (wordCheck b xs) t (word fs)=run core bound (cell b maps xs) t fs
  | .good,fs => wordCheck_ok b xs fs
  | .next i t,fs => by
    simp only [wave,run,forceWord_ok]
    cases h : unit fs (core i) with
    | none => rfl
    | some p => simp only [Option.any_some]; exact congrArg (decide (i< bound) && ·) (wave_ok core bound b xs t (p::fs))
  | .split q l r,fs => congrArg₂ Bool.and (wave_ok core bound b xs l ((q,true)::fs)) (wave_ok core bound b xs r ((q,false)::fs))
end K4Quick
end

section
namespace K4Atlas.Parity
open K4Guard K4Packet K4Packet.FourCover K4Quick

def wordCell (b : Nat) (odd : Bool) (calls : List Call) (w : Nat) : Bool :=
  match calls with
  | [] => false
  | h::tl =>
    if odd then atWord b w h == some 0 || tl.all (fun c => atWord b w c == some 0)
    else atWord b w h == some 1 || tl.any (fun c => atWord b w c == some 1)

theorem wordCell_ok (b : Nat) (odd : Bool) (calls : List Call) (fs : Facts) :
    wordCell b odd calls (word fs)=cell b maps odd calls fs := by
  cases calls with
  | nil => rfl
  | cons hd tl => simp only [wordCell,cell,atWord_ok,call_ok]

theorem wave_ok (core : Nat → Facts) (bound b : Nat) (odd : Bool) (calls : List Call) :
    ∀ t fs, wave core bound (wordCell b odd calls) t (word fs)=run core bound (cell b maps odd calls) t fs
  | .good,fs => wordCell_ok b odd calls fs
  | .next i t,fs => by
    simp only [wave,run,forceWord_ok]
    cases h : unit fs (core i) with
    | none => rfl
    | some p => exact congrArg (decide (i< bound) && ·) (wave_ok core bound b odd calls t (p::fs))
  | .split q l r,fs => congrArg₂ Bool.and (wave_ok core bound b odd calls l ((q,true)::fs)) (wave_ok core bound b odd calls r ((q,false)::fs))
end K4Atlas.Parity
end

section
namespace K4ParityPacket
open K4Guard K4Core K4Atlas K4Linear K4Packet.FourCover
theorem of_ready {tier bound close : Nat} {core : Nat → Facts} {t : Tape} {odd : Bool}
    {fs : Facts} {x : V} {calls : List Call}
    (impossible : ∀ i< bound, ¬agree (fun j => (bank j).value x) (core i))
    (facts : agree (fun j => (bank j).value x) fs)
    (small : ∀ c∈calls,c.2<5)
    (verified : (if close=0 then K4Quick.wave core bound (Parity.wordCell tier odd calls) t (K4Quick.word fs)
      else decide (close-1< bound) && (core (close-1)).all (fun p => decide (p∈fs)))=true) :
    Parity.strategy odd (calls.map (realCall tier x))=true := by
  by_cases hz : close=0
  · rw [if_pos hz] at verified
    exact sound impossible (fun fs ha cert => Parity.cell_sound ha calls (fun c hc => physical_map (small c hc) x) odd cert)
      t fs facts ((Parity.wave_ok core bound tier odd calls t fs).symm.trans verified)
  · rw [if_neg hz] at verified
    obtain ⟨bound,derivation⟩ := Bool.and_eq_true_iff.mp verified
    exact False.elim ((impossible (close-1) (of_decide_eq_true bound))
      (fun c hc => facts c (of_decide_eq_true (List.all_eq_true.mp derivation c hc))))
end K4ParityPacket
end

section
section
namespace K4Lits
abbrev Pages := Array (Array (Nat × Nat))
def atPage (pages : Pages) (i : Nat) : Nat :=
  let b := ((pages[i/1024]?).getD #[])[i/32%32]?.getD (0,0)
  let w := b.1 % 16
  let base := (b.1 >>> 4) % 256
  let lengths := b.1 >>> 12
  let shift := w*(i%32)
  let pre := lengths % (1 <<< shift)
  let mask : Nat := match w with
    | 5 => 0x7c1f07c1f07c1f07c1f07c1f07c1f07c1f07c1f
    | 6 => 0x3f03f03f03f03f03f03f03f03f03f03f03f03f03f03f03f
    | 7 => 0x1fc07f01fc07f01fc07f01fc07f01fc07f01fc07f01fc07f01fc07f
    | 8 => 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
    | 9 => 0x7fc01ff007fc01ff007fc01ff007fc01ff007fc01ff007fc01ff007fc01ff007fc01ff
    | _ => 0
  let lo := base*(i%32) + (((pre &&& mask) + ((pre >>> w) &&& mask)) % ((1 <<< (2*w))-1))
  let width := base + ((lengths >>> shift) % (1 <<< w))
  (b.2 >>> lo) % (1 <<< width)
private def tokens0 : Array (Nat × Nat) := #[(0x6b400034000000d00000001a0001a000000000000e5,0x202f00fc0280208a1205880aa05803642e50b641d50014353016807e0178c0206d846a1ec86a202f010c0d9010c1d701000b2014807e02d806e02f808201a846e02c),(0x1a0d35a003400d3400680006b5ad6b40d000000e5,0x10f6c2e700f8056301806c02e014806c00500d805e11480da01b00ac53710ac04201b015402802c86920158008035154c403154404002a806c055001008201f010403e01780b4043a6e402e00285b61b189c2432),(0x1a01a0000009da34000d00000034034001a34d00000d0e6,0x22a48a1628d80b40420158a2a01f00d8082139857e144876602f00f8080059016807c02b00a800a15e8a3202a016422710a43170c1c05e02c869611b017c3b118f405a01f00be9b94de81b405f0e341190e3c02e014),(0xd00000000068001a00000d00002700001a00d34d0000000e6,0x2115808405509c41df138c27d1d3439b017807c02f1cec7f1010805c0051004673143c0420158516d9d845e02100d8054055195477b019c05e02100bdacf00f806e02100bc04201b872a1c980ca0fd),(0x34068000000000000068000000035a02701a0000e6,0x11ffdc116f1411b0e147ab00d83aa5c180bc03602c915e43387e605984c6112860a3c8845a02d010806a03a83fe13d8d5a0f18080351017807c02b6abc03e01700a008212280bc0420158b6e1b0),(0x680000d0034000000068d00000d69a00001a0000000006800e6,0x404201b00ac111090c1db017807c02a0200165fd904680b6456c09edbb83a6118806c02a02a871c05b18ac5c70e2c0da02d80b4042017806c00402ab7aa1f884d601b00a800a1c4862ad66859e2da8b2e02d00f80820fc),(0xd34000002769a00068d34003434d00000d0279da0e6,0x82263368bda2f78b32183017c38a02db6e2351b7c20e880bc02e01401640da02f00fc03e01700a4233000c036017001405811a805c0550dcc4d5016807c02e014010400402c808400511cc78707740b202d87c602d010805c02900b800802801a805400401a),(0x69a68d34d000000d2734d34000000002768d0000273400000e6,0x1017807c0290178050035075806c05500f80aa17300fc05a0159616357b5fe3bf80bc03e01a01000b202d00f80680410c180b61c7036c00402a986e1618a561a689ea0f0807c02e00200a403e017001403e00297023068a2e01b00b8050055017800a534cb962e2),(0x1a69a3400009da68d00000000001a68d3400000000e6,0x121bc7f718ec37f301405e01f00d403e01a010402a002015438a02f8b462b5b8f202f00d8054059017805c00500f806c0556b380be8518f1e2a696de30786eed4a808400401a808402a00280bc02f04680be7fc9612591859a603),(0x349e768d34d3400000000000000009da34d0e6,0x42dd0fac7396aac7231774593071c0a500f806c02e014010405e02100a806a02d010805403500d80080590178056215017c02802a846c02b22f40710e0c39110b454b14d41d9144c4dd015c03e01b001008202f00a80b202c02c442a02d),(0x3400000000000000000279da34d34d00000000035a3400000e6,0x100d8aa2669840e07f80ee16f87c25c68e3e331c8fe25189ae0170010050041010806c02e02a808402e0148080235036807e0ea1384226021968254f98d2037830e0008068059016800803501003aa0d797ea0b7),(0x9d39a34340000000000000000000020a7343468d0e7,0x8cd2dba87ded548c7edcd8f5227d899e02f00f8068041010806c02e00285cc05a021806c02a0ea80b402f2fdd0a1081474f413c74515c457315144977f6c261016807c02e01400d008201700a006805900f806c02b00a80b201a01540040ea),(0x69a34d00000000000000000000002768d3400000000e6,0x107f63fb6e0c3d30b980bc03f017805c05910080be01500d4ca301ccb6d14347410f5c16d81ec27f08ec26f182c8631915b8f016807c02e01480bc02a01a846c0db00a80aa535932e8e4a45e338),(0x69a68d340000000000000034d279e769a68d3400000000000e6,0x1017805c03503680bc04300f8054035016080202c0e24afb3cf48eb13345470dc5b4783f459d6f8c05e01f00b8050041017808402e014016403e01700a006a01f00d8054041016805c02801a80bc00401a85cc05a01f81b405a01f816405f0d8807e45f8c3f0268f2621b8cba124),(0xd349da69a69a69a68d0000000000000000000000009e70e6,0x239787a202f00f806c04002c80b403e01500d008202f00f805403500d53729bd08d807c02b00d00a805900d80b006d016807c035075806c04100b8008055016805403507581b6635a3fe8299776318b662083b52e3fa85763968b1e2d0b82608289be1d9017808403707580b403e01b),(0x680000000000000000000035ad35ad00000000000e5,0x202c0c14a9d2b2c2c11aec24719340ab1afc7fd110c26917ac24b1fcc6d39dae47d08d80bc03f01000b0235010805405501600da1a900fc0280ea9ff6224870e3c68c9f0258f0a3be),(0x68d13a73468d1a1a0000000000000000000000000068d20a73468d1a0e7,0x405e01b00b805005900f806c02a020015405a01b00b805201b00b80501d50d4807c02f00f806c1d5010806c02f00d805c1d5001046a5ffbe372e4a46e2cdc0f23a38a9e52f86764278e430908a0e269846c03e01401000b202d010805400401a846c05e01f00d008005900f806c04002a805c02802080b402e002800803402a85b405a021),(0x69a680000000000000000000000000000000000000000d340e6,0x202d00b805201700a006a1c90168086650a3e28e5986b2d4853629487fa8c987aa43084363a18af603fc0c62dda1262ec8cae1a28b3e466814f04c8a46268805c00401400d00b202f010805c02801a),(0x82353a7346800000000000000000000000000000414e9cd1a0e7,0x421f09e45796bdc05e02100d805c02802c8050035017808402e01480b403e01500d405402c0af405e01700a423926551c743ae39d463cbb996acea36f4435d0ccdb3f1acc40916ac595017807c02a01a01000b202f00f805c035017805c02801a83f405e01f80bc00402c),(0x1a346b400000000104d1a346800000000000000000000000000000000e7,0x806804100d80b202d00d41d601f00d808005515d45b129f44a712bc03e01700a006804002c85b405e021859c05a01f83ac03601486c405a02191d25a19f227a49892763824e242b78e1b5c1d228287be2fbc08e169a41e11e),(0x6b5a003400001a0035a01b5,0x405e021016405e020016403e020016405a01480b4041017808403508d80b202f00dc03e01a80bc02908d808005900d805201b01040340200164028020016405e01a)]
private def tokens : Array (Array (Nat × Nat)) := #[tokens0]
def tokenWords : Nat → Nat → List Nat
  | 0,_ => []
  | fuel+1,v => if v≤1 then [] else v%8192 :: tokenWords fuel (v >>> 13)
def unpack : Nat → Nat → List Nat
  | 0,_ => []
  | f+1,v =>
    if v≤1 then [] else
    if v%2=0 then tokenWords 6 (atPage tokens ((v >>> 1)%16)) ++ unpack f (v >>> 5)
    else if v%4=1 then tokenWords 6 (atPage tokens (16+(v >>> 2)%128)) ++ unpack f (v >>> 9)
    else if v%8=3 then tokenWords 6 (atPage tokens (144+(v >>> 3)%512)) ++ unpack f (v >>> 12)
    else (v >>> 3)%8192 :: unpack f (v >>> 16)
def key (v : Nat) := if v%2=0 then (v >>> 1)%32 else if v%4=1 then (v >>> 2)%256 else (v >>> 2)%8192
def tail (v : Nat) := v >>> (if v%2=0 then 6 else if v%4=1 then 10 else 15)
end K4Lits
end
section
namespace K4ParityCodec
open K4Lits
def compactRay : Nat → Nat → List Nat
  | 0,_ => []
  | f+1,v =>
    if v≤1 then [] else
    if v%4<3 then v%4 :: compactRay f (v >>> 2)
    else if v%32<31 then #[3,4,6,5,12,8,10][(v >>> 2)%8]?.getD 0 :: compactRay f (v >>> 5)
    else (v >>> 5)%262144 :: compactRay f (v >>> 23)
def readRay (v : Nat) : List Nat :=
  if v%2=0 then compactRay 15 (v >>> 1) else K4Core.vector (v >>> 1)
def component (r : K4Linear.V) : Nat → Int
  | 0 => r.a | 1 => r.b | 2 => r.c | 3 => r.d | _ => r.e

private def det2 (a b : Nat) (p q : K4Linear.V) : Int :=
  component p a * component q b - component p b * component q a
private def det3 (a b c : Nat) (p q r : K4Linear.V) : Int :=
  component p a * det2 b c q r - component q a * det2 b c p r + component r a * det2 b c p q
private def det4 (a b c d : Nat) (p q r s : K4Linear.V) : Int :=
  component p a * det3 b c d q r s - component q a * det3 b c d p r s +
  component r a * det3 b c d p q s - component s a * det3 b c d p q r

def minor : List Nat → List K4Linear.V → Int
  | [],_ => 1
  | [a],[p] => component p a
  | [a,b],[p,q] => det2 a b p q
  | [a,b,c],[p,q,r] => det3 a b c p q r
  | [a,b,c,d],[p,q,r,s] => det4 a b c d p q r s
  | j::js,rs => (rs.zipIdx.map (fun (r,i) =>
      let v := component r j * minor js (rs.eraseIdx i)
      if i%2=0 then v else -v)).sum

def multipliers (raw : Nat) (norm : List K4Linear.V) : List Nat :=
  if raw%4=0 then readRay (raw >>> 2) else
  let support := raw >>> 7
  let cols := (List.range 5).filter fun i => (raw >>> 2).testBit i
  let rs := norm.zipIdx.filter (fun (_,i) => support.testBit i)
  norm.zipIdx.map fun (_,i) => if support.testBit i then
    (minor cols ((rs.filter fun u => u.2 != i).map Prod.fst)).natAbs else 0

def decodeGeo (bank : Nat → K4Linear.A) (catalog : Nat → Nat) (i : Nat) (fs : K4Guard.Facts) : List (List Nat) :=
  let v := catalog i
  let a := fs.map fun (p : Nat × Bool) => (bank p.1,p.2)
  let norm := (K4Linear.constraints a).map K4Linear.C.w
  if v%4<2 then [multipliers v norm] else
    (K4Wire.words 13 ((v >>> 2)%8) (v >>> 5)).map fun j => multipliers (catalog j) norm
private def inOrder (x y : Nat) : Bool :=
  if x%2=0 then y%2=1 || y≤ x else y%2=1 && x≤ y

private def combine : Nat → List Nat → List Nat → List Nat
  | 0,x,y => x++y
  | _+1,[],y => y
  | _+1,x,[] => x
  | fuel+1,x::xs,y::ys =>
    if inOrder x y then x :: combine fuel xs (y::ys) else y :: combine fuel (x::xs) ys

def readAnchor (a n : Nat) : List Nat :=
  if a=0 then unpack 16 n else
  if n%2=0 then unpack 16 (n >>> 1) else
    let k := a%16
    let subset := n >>> 1
    let init := ((unpack 16 (a >>> 4)).zipIdx.filter fun (_,i) => subset.testBit i).map Prod.fst
    combine 16 init (unpack 16 (subset >>> k))

end K4ParityCodec
end
section
namespace K4ParityPacket.B4
open K4Core K4Linear K4Guard
private def certs0 : Array (Nat × Nat) := #[(0x1084318c44180641882309083090620804110462095,0x34cc85b1bfeb91b51ba57e7bb6b89ff9ddef5ce8dea6e77b1edefaf7677a5ffef4efade670bed795f73c6fdef9d),(0x20c652144518c620146201063208622144121465095,0x2d3bb5b52bdfed6b79bdf9bd5ef8ef5addcff1d0f97b76bf9723a9dfdddb9bdeda5fedb2b99ddff6ccd0bc9dd6f6637dfd),(0x41dac6318c5ad6aba00c6316b5accc5ad6b5290b025,0x64301d7fbc4ee33b846dd7b2d6dab691b28deadbc04155136d7b7fecf7bcb5d56e6b6b3b039deefd736b88d9ced52c42d23cb9),(0x2109018c6210821084000018e2106210841084000b5,0x63bdbbfb2ef61c05c5663b94edb7bef9d5cced77a7266aa666786eb1d536c7605f55e0292b6fee9bdf8f7a3bb2dc86ceb77c7457437f4d05),(0x210841c46388c6318c6314842108520c820294a50a5,0xaef699d967648def6c3801cad8eead61c0965626712b7f9b5ad6d692b199de5b1002eac95be5badb159a5b5821cab536200a1542711f5fbe7f7a5eeabd),(0x1420217c5d7cbe10be01901ff8340d794b2212240a5,0xa99b301eaa1407aa9b1995b1c5882ce7482d98b1059ae842cb55d010e559c0c50873af0d11a408554202c15226c500f2be1e805f558c12302fbac0108af0b15550e40bcac7967867fdcb7b750c255e9ee93b0e02daaded),(0x8208208240208208208208104d041041041a900404000100c6,0xe47762dd7b751dcfd720db480b6ab2d6cadaab66b99ab669d8416085efcf2b6f808d5915bfadc76a1b3b9952e0c321174054656783155085ef1b100e8ab19b0db18268a),(0xfca00ecbc27188c41cc6294a52c8a5294b2290840a5,0x2c616b817dd66817d56005f560b660421623ac4019aa184c418ad2cc2c341a2cd232c8cf5ea361fdf0fef4fee1def5fde7fbc6f788eeefdb4862eac33b66f6bfed2b59c3b758c2151677efde8b79f5),(0x40038001001139e3ab79e75e4003c034f00078e3ce00e3d10b6,0x1720002b98c21652b8aee19401bd5a96ce00faaf004956706fc21ceb410e55980d116d043a5748b6421ceb345b210e74a05ac10e75ac1280873a5010e5621c50862b08fc2c95448b255726e2d9a2db059ba182155520855520302a60df0582a1003cab18008a),(0x3913d1ad03410413c13d13c1ad174f05044174e04f04f0000b6,0xbc2d3563a07454201d156202355808bb45b22d294d05a2acc5a2abf1bcdb318509a2aac6140e6aba8034ab300d2a886d91830bd45a12be059eacb0b6059eec5167aa6a61c07255b60bb5488c3818a2ce7701672a286cc246a891b3166abecfd5),(0x3dc74104141034b40e06a04f04f3d00413dc74001000040e0c6,0x48c5bea918b105beeb3458815c754569634a9b38122ab380acabe05656c0ecabd85baab016e2a533928c7c46415194847762db54696600905430120ab40296a8c6c506502d654a021c2d675be2cf062bbce7cd73616aab737496d916a2a105a6a),(0x70000035e07bb20681ac639ac781ef7b81c03c0f0d5,0x1280202b863bedd9aeb5614130ac5805cad06d9204b543804eaf42ff172bb1c366172562974812cabe09655f04aaa1c04554281155c05c6ab342d4ab9add00cb55c609355d403f54a007eab18dd42cd170bab9b6202495531b3c5bea),(0x4104d0410417013c105c04170104f72972938000e3c02c00d6,0x13eecde335acb0bc952dcca5328aca1b6c8b4032ce9296db0ca2a49590470b1920bc5d1dac73b690b585e0e8c362a5b205deac1863c2ea76442de1878baa58f0b305d4ec085a41511744aa22e857dd7deba1173aae8173abbbb10b995d2d),(0x39c003b60035cddadc00000e738007001b06c1b0e5,0x32adb800f4ab380f4ac6d71adc345fcac045a42fe76163852c385faab380b4a87016956704300b4ebe2fc55b22fb55c3b6fada6b68edb62fa55880d855b62f9557eb5f6db009f5553b4dae0215117bba915c4021c2f57511b6c8c1c5e6e),(0xb42e084217382e73819739a00000e00000000000e5,0x982b931862a4cedfa30a5490d8f7b1ce6306da430555e21d554315b48608acb8606abb0600aecf7601a4038766e0df56241cc5754398ae2e7819dcf7635b341bcad7d75ddd5574b5d2b73ddcae72b5),(0xd3400033400018d68000001800340000000003400f5,0x2d217507f5d6c87f559af72f6e4b5940c6556b04a0630ec7eb8cb718ed441d2ab4862aab48628abceb78f6e5edbfdb57b8e0f62ac5cd6bdbd0622aa95b52769ded339a63b4ab694ed19db485da30f74f3d),(0x6842d084210843a08400001a006800003406b40c0f5,0x3321942ac8b6c4770e1932aacf6a7b66af65ff65cf64ef638e7060a88c85d0b3b0933f9f7ebefcfdf87b710c755e2f7a9eda42ea040bb90ef1f9e3bbc4b6ee17201addb2f6d20402b1c18dab4f6c38634a),(0x84216042100000000000019902c000000003000105,0x68ff727fb880db04ee4632f550ef6833b15edf8fdf83df23df1fdeafde4bde1bdd9fdd5fdd33dcb0656aca464032b7689cc38654acdfdcbfdc9bdc7fdc6bdc5edc40db90442ac19db9fd),(0x5318a8b046004c3008a93b9052944b2596920c630e5,0x65112457ccf517a93d45eb1d463a1c1a8c9e06a2b4a2b4ca2b288d51589511aa8aaa2c2a23454547028b41c458c33156112111b2223544768c4c888be3305644113a4137ac16413c0b1c481457af2bf793fbc35d),(0x91a16ac1a5b31ae9294a8cce04a48621129811080c5,0x46f1a321a88859c33554cf8023894e759010c4c668ac39674653a2f8e1c4e88d60e8d5f49e713d28938d1c3451d0d161a345468d11af10688d7880d194f22d22cf2911d148b148b0522cb232322cf8911d448b40666ab248a4a48b2248),(0xaa919ec1ef7e0e8ab0c81b50d629656280800d6a115,0x158e37378c55719b4f66cd6669606334899a58018cd266328668d32c63c86274563462741634636ff0603489a18831bdd1ac9f6b16b5c32e059e19673c32d19e1871e1872d6384e8b1c233a0c70c38383871c714491c03d0ff44d31ee72a118103432761d7b13c8e985a4185aa336565d7590),(0x9b484a91870d5a044b34838f48559855250d212400418309116,0x3b400201e9496660cf3006c001518d52ad40188c62c4e38ce95014028f10633cc8065a339764c0c00529335e1ba2c9c560f64798ccdc80932c4d3e12c8d32719c2a74bbe58c70f2c6dd06c589d2ef8589e58c2ef1878bc423245223c9eeb0f7d9c5882cf43992811e871271612ce718f7839c5721ce2388070e25673938e2cc711f40a234fd98264d2266d268b2b67718),(0xc30c30c30c30c3082082082082082041041041000ff1c280a6,0xa92d046633315904c446213105848c2278672c729708704684682642622600794f19c1348648c01c2601c0602000a002006222485a606d582b3449121c801232ad13b4ca1bd292c4),(0x8421084210842108421084210842100000000000d5,0xd037119c267011b8d6ce9b2769ada4a68a5a256821a02660d90263158a5621188261a584461098286089f0ef4e7233821c08d866c2b529),(0x10821084210842108421084210842108421084200e5,0x1020b010be4f7a0eea35d13b9277206e29dc14b8267046e011b26b56f6886d0959a6b32765eeca19924b1ad634ec49588130e7614ac28d820b0217c1d),(0x25e1a48001901f340041000000000000000000000106,0xa20014f08319e7878c00006480631e669f000964998d830ce26418524856bc161bba29122423019005264630e422c822937b0109e81de1f5d2bdd0b5b41db235b21db0b9a8b593dd9021880988058109)]
private def certs : Array (Array (Nat × Nat)) := #[certs0]
def lookup (j : Nat) := K4Lits.atPage certs j
private def anchors0 : Array (Nat × Nat) := #[(0x301c820946599c0e652a2566189b2ac44992a3468f00a8214321c614137,0x4eb60e34c36d4510d75144350b624c2aa972575b19cd9f86a28871d14e72adc14d1a09b6b414f32d1aa1e025bb358af1871a85f514435b17c3514437f86a28861d2338bd6e21d0b382c5d4deb710ec15bb354ba2366adb79ded812e20db39ded7762760e36ce68236356e4dd046d0a290f958ba69716eb5d3514437d150d1a716dc67a716dc76b4d6a97ac26d3ad51664e9710ee4991677182aee2280e356dc43a5c6357a34b8d3adb061ae80c760e36),(0x9c811c64ec0d1a005672aae02b9e4255f5c065431a069041a46309321a7,0x51ad52d18deab90f33c30ea69e5f8d52d8787106f62b353648778357d7df55b4dd2c3bb42f08a55c855d37070df4b2accf229781e0d67a5baf39930f318f29ad9add9e17ac6b524dd9b624c93766558d76d3d464967762127306bde3cd758ede24dbb3763a9d408faae937067dc001b25aefbec9b766d13ba939a36293548e3af906b0dbdde692e461906b7a718f1b919f63b124851cc4e2da266b9e9361ddf090f00dea267d56a0f3c856ecf52356d67243e98d9ddaebb7e731c3b7f54b34d48518aecf52559bd9dd9bde22f0b05eee2f17333b061afdb60e304ab5bf334f760e3508262910e30d35811a34e2096ac64b4b8824acf4a55b),(0x7f15e386331bb142f08b67e44f0d6a784152a45b4b2a022364c84c350e7,0x37065180849ccab806f5ceb0230f3b0c595700def9d79c7e27ae6250dbaa44f4d991815700de61519318921e01bc774de3918004329cab806f5befa4b231631c037a98dd4462cab806f5f6b95a819562910232cab74ac8655a8fdc0aab11372b50318824ab775b7e964a8f1ae9655bb95c0aad7a964a8cab16395c1ae92c951f27a712adc0aad18af5bc7ee0978dd98c5e6673110ac6ced2c3d3da419e1825bb6d9e6556c98d2205bb326b04e662092b35cc4e277697e361e1c744271a89d8cdb16fb76609aa3993662167c78b87cc78136d0aa91859b692157a96789a6dd8),(0x2cac43a3084f175aa579d34900115468aaa36b25d28894c0880dd8a30e7,0x113830cdaf09392d191d6559c75f97937b198336b92b956bec7f9c937d3dcc19b4e3194af5e94aaf92ca785568cefb830cdaf07146b1636639b766b116365d1b74ab3a34d9961edef5a24d875f46639f06a55aca4f747c38b458fd8e9a4538ce9290ec9db7d8c8b057cd7d8d7ac6a55afb1af58a9c4c6f2306e904ab307bf1328c05cc123fce55bd746ccccc64c62090abc037baada443ec3cf23018956fe26c118e01bbee0c62cab1b0c5ae72326310e894ab806f50aba464c6255c0379856e0f5cc8b806f33af899460258),(0x848e51d4439dc12a38a001ec8a206ab181b6879912284955b7e60885117,0x27e6918899593e7ccf9bdf5a918cb3211bf00cf21514b30e08adc7a5bc44fa622cb624988984bc1f4492cc3e5a558b7d089f4ccd233a8ca78a598463cf5b6a8ea116166dd5c44c136b6293622668459f8b1132b6befab11328750bcaba42265e34bcc9a1132f1e799333ad31f27a71b9e532cea1174df466a296e1833617aee7566388995e4966388994419cab381366388f75fd50aae622692bc6ccc4e22657b1622612b478c22cd4c5d9944bbb7146f1333c855720588f746adace487b133ea9e42b1132ea4ab778c44ca2578518822d62a636),(0x3a816175cd4395242c0034498eac145162116540193214004564c0531f7,0x50947510649a61bdf6cc6fa245c037983d8ff792474c5cc4b51ebf1d3e0f5bc42a4d1d3f26995700dee367b86916ab1895700df2056227d179249ec74c63c9bd474c63e2acd7a3a7806ef1d3e155e7a6d57c8855aac63c2ae01bdcea151d31895700dea490f3e88c700de6750aae7a2312ae01bd693d118895e7a7d12ae01bbc2ab902f446255c037a98d96990c55c037ab5595700de20f61153099566c5332abf12c66a661d2acc40d7aa67c12acd8a67c2ac58a66557d6584caaf889862006412ae01bcc14e22612f3d13f3889967e6319f35748458750be06b9f37c),(0xf12fa6354249b6b1a2017faa1c76985474c35ce08b89245e1d6,0x45bd7ee96b7160ca839957b5dbfb76fa5acf33913dd806ac033d2dd7bb39ff2522c4ada0f124ea1a02abf1291d0e5be5f027c92735da7cac72db69d1f4180030d326ba9d408c66f44b7b64b9de50ec32974851df747d06a669265d69b08c180bacab36cdf33b7885f7e872c2e9e6b9013168fa02dba6d49a2d0e5b7a4c5a3eb5fec4fdd3a1a09bfd8b50d036dc45e17bb0639b1d06180aafd51d805f8ab1d06183cf1c0fd280380ed98b0ccadfa3a51b70b633ed428db749905399c74a559cc5828a0e2ef6c3d51db21be4a026076a12b37),(0x524caad20f43a24e00abb48aac4b8a14628549952ba4516128075d36137,0xbad8858b591655bf25c046adfa18b8095662c83043d95700deb8f6412abc0acd0e324a6e56892ae796caafc7b388274a559e932890b3209567c90242ebf920f35b33d0eec4079f33eaf302378cb98e5fa34f691d0e5825bb155b63b10b50b3e8034c719ef6eeb1488118cdcb99f404d609ce81ac792014e3412dc7a5ce80094e2751169663b2a49b3622de7b6fc6c5d4044317e33aeae2c16d98c6fa08018e76eb5d6d1ad7ba079bb110b78d9636c18003189718a7b885e860c0f7fb68a458a83e55ec5d2d72ad33b1b37acb98e5c1496eaf516872c26dec575dbfb493008d72b36d3bfb9c89a348685a),(0x849412712c85a23ebce44402dc9a384859e342970b0070e1c5c9c712117,0x19f3f910f8a80678e7d5e6fd627e8f4da088a2ab3cdd58918079b53438aae2acc4d05875c6cda8a2b6d68b63d93ec8ab57aa0b0e45d6fafb4037436b8f2b57eb1486a556d74f295aeb32c0403c2aec541ec9b522e7d93281b1361e5e82c3ae3d1b9c3189fa2b713ab15058727b162bbb6d1454aad0c4f10ad9562b910ad801c5058725d752b7d4161c8ab314579adbab68b62d5322ace75fc0ae9ade849b07e4ab18fb1482df9700deb1f6050e3110fa7998fbf3ceb1f6097),(0x2c09608c2245,0x32063e7cd2acc520602ac6bae121295622d8b6130156b6a777655790178ad8a635d67dae38)]
private def anchors : Array (Array (Nat × Nat)) := #[anchors0]
private def cells0 : Array (Nat × Nat) := #[(0x1cc40f40c7471c31009525cf51a21160050c1cb30710e387166,0x8adf8eb61ac3a99513dfdac24404ec2a62205bea1848bf5acd9cafd508b83f32acb57d72a127097be637c2f578232496c0d018cd3f91db29b13df12871901346894b82fa1d054c4451fc02c581155f7e9564857f7f2a477a256e2c08957895b9b0aa00acb0d915eb5e7e7745088d36ac5ec28fe1a5ae86a2a84e1510c552ccb95ba8c54a4b028c54a8b62518bd),(0x7090cc3c41331c07830d354018e11000e08001000404d592186,0x424c4aff29282e4a45630a556e6166a977125798c54f842f57ac8d927ac8dcd4503e995629530bf76bb73317bd332b391891728d368c35c6952ab4d0335d6d92ec5798e73adc56bd5cd4a490eed2d303b652f607efd1a4cde977122d87f0b4c115b54dc968322c46b13e86332255e2a7d4be76332d767247bd392313cf40ad089ef9165a9ea8570d2a8c1),(0x21c0c90cc0000c50c30c300c414225105159411184104326166,0xd048d91a12739dae518ac35cfe64a454c0955af2798c3bdb5eaee9493ba56c3df4c9689816234c4fa18667cec332d76bc9deaf254ec3ac8d53bdab6236f2d4ed8fc313f75a366a1dfc91538a07f31ef73d5de46c93bc8dcd418c76c3ad266fb6d445b0caa8ce5c9684cab11b343e864d6f9d935aa22ed58e849831b8de51b01),(0x32508178e6c730204cb80163cd171c3901b4868b1a162c716364071a0f7,0x6d052fc4aded050fdc1f1454d896bb16ed44609fdaec62016a1fcf0ae75e34ce7e6ce1cd423304ffbd54e36ad1cdf2c3348a65d06a221cbf49688f2d90ad05ec52c928b18b27f2d25cc99a4e29284735b507392408c5928b725a5a096d9979ac0a290f888407e4d9a46ac04e0e94e6230c66945b01a09aa17c22a8173b3542de1d0b6c4586c0aa8a0b5cd95202246318d0934c89186),(0x48f6567cf6494892493593465525408591d925d4c71d0110116,0x5aee7ae42ef67ae42929fd143a7a157e1dc6161dfc8aec301f98eccc641ed32f5aab0530a6685bae45ec35cd2a556ac0b11ad03e8634918957805a993e763491c951896bb34d35277a69a6a4adda669a43cc9d0e5ffced7b72c1ed0255a85053bf5c7e436dfa778b2d190e5fc6d6248d78c54e3961cc665aec6641ef033bbbd199e2ba5e40),(0xb5869280d40c2150122052055ce208148d55205208205148126,0x2197e15b34c3a39ac80c539e4819cba19566e991ef443154a81433742bdc9b65480a6448f81a07ee662b619fd22c745be44ff9732e3f4bb192ab1f264b2c0b118b12457ee4aac12f6a032522a3020f7cc2b5dab93bd5725b2d8c55430635eb643ea20de0f61dfbaecaade859cad02c46f42fa19d2be7674ac95aa17efd730e6f42),(0x2c030339558f4d72d488748e11145120410405064c181414176,0xde1d10a2305972476f2b3c2839cb036174cb31102fa5eb098f29ff5539891b9dfada902406ff0e94a94ffa2d8b2875f6a2a84cee78649b0315df02865d857f8073957b6076246711b1018a98883d9e858307b912a782f799084f80bf2ac6f16ebf8d2a7a67a1428cd40d79a9c91aad851dbf4b530253ff4a7303f25efe4682fda5b633412522e7698667a6f0d16c0c91),(0x1d64c70c01c30d90c6657a57b493422c5549249249505145176,0x79adeb7b8e1fa3f238eb15bf27a32a467e0ccd85a323ed1e5726dfabb8633686f0c5ad18a15b6faa3399b72358ae0a333502d79b5fb6290fcd7d4ed814521df91fa8533c10bcedb951b3b7f39028c5aa173eb76b536612ded1417b14291d8c158206bce8225b4f9afb3aae387f8615f93e86048cfca6044f3dd214a7fd1246bee72a2abaaddba6ecd1a248c31a248),(0x30948d4e950421010401b6148c34ca9462a028a5862c8791146,0x15e309b113a84d8cf151bea60a9916b7456bb2b3390a25605bf8508c943822f0a8bdd7e8a89a48bb8b753409be150c099c6a099c29890930db719536199267e9766050e5591ea126256ac074a6f12740f144a5c58112af3e1462016a1fce1fc6d678488b4b9b1afd0e8b53dd466252f2c08957cf0be762d4f572c39a522755284277b85b968236c96db603a08dccda6),(0x24014c20030c50550145c20520b3823884123852d72590a0156,0x34971485fca56ef22af9838752d8be9a96176b5674918e7194d3da559a35a69992143370854639ab1240d105237873d0c4ae5d865d16cc5552cd50b3d4856bd41cc643addbae43a9a7642d24d817532ad90b7987b19463534180bd724d6c6b7a865bb72406ac0fb40b2d0cd9814332c28a639d1ad86250ef4adc64abd6235115894b84),(0x80ce01be0c7c1e71c0ec1b0e39bc6701c1f99c63195,0x2c16f7edbebdbb74d583bf0199a4d642ba9dcda86df9b594dc18fd8c4f1e42c0b51cb0e6e9649920a7412b711f3b74b0491178772d555372d590af2a8d78c9478d4aa35c15921730cc315d6e7ae1bb070ed1fafa6f1ab1ede0e66142eb60e6c1ca8d6cd0a217e85234966857537691bf69564879c89cd5f467592dcd5f4529c1c3f0febe9f8dca35f0c2),(0x6c11474531c514d9cd38e3850c05541c70cc0c70000c31cc186,0x17a8bc3955ba76aa7dd583bfd72bd68851120312c7650b0ddd689a9bd0954fe22f3e7950e77ee6b61a5de61588e8456136984f3bed84df3743b237de8323b2a9a60e0fbc3a69545dfb4aa399e85ea9a81e2d32cc6cadc9c795434c1c91f86ad9e1f272b63652f440d9a7374b6e44485fb899d82a9c9caad8507393931176614809ceea8b87f1542),(0x7573213194102539d1240a9469b4d74922a129324a28a963116,0x73231ce7293bb2e36aa0e5dab124ec948ac54c69620263181589d2bc2255bb9e630b04ff31857e9c7043ec639c658cd025570c331d1af0f185b28ca36d50aeb6b1153124543ce95ed18e60a6ddce661414c24c54c45d2fdc48fce95fcc4a3d339fcd35b773f9a33433835b0e6afc8ef38487d9e85633409c85b4e346442c7408d98c895c3257a810117e1a8597c1df8742ccc6e),(0x60e5d85d555129b46155dbd1f2f66d15000d79642924c8890e6,0x87da359a0a7129192c5d2869a962a34acc16e2dcae6f6506e51204a0fe7868849c4181a441817e38eed58886584489203163708d0a302e90a0424c32d084abf1d0779d2544cbc3ecac42b19bf1f840b0d721e0f697e30e314e74c3f0a61bd2b695f081432e42c5fce468ca3b9fb7c2e65fab3e16e3b909a7c115f0c9d6ee7b61609fe3f9ed89e7bf5de90fb77a58cd02556794dbb742),(0x19435d66618d18d58c4495b241044920914c44071345840e116,0x907ad5f8f3a858796e3c57a0a73d0fcd1d829cf3bf3522f3f1fce552bc5228c4c1dfc9236906651eea9a319df02e9cb126cd190bf7ea4ae46fad51e3f6adc168a3f1263bcee44e5e0c7f027a8d0ba70d19dfb0a4573c11987b84cfb59a3255ed8c94ffa94ccfda681fdd1c94fda438c150b7c38c0642fda2918735086b84da4435c6693b9342),(0x74458ac942d54873545283416141cc00741310340c71c1d6166,0x931b84acda9db2b3ea14f6c12dc55dcf6d90c65621ddf412b6b32a9ad6215bea12d904f8696bf5339dba33944f8fe719873c68c931b849a176392b7aa16513d8ec69514ef7638fe72a62f025ef742bf6c81873563fcab952a39afbabb5c32c9eee1957103e5eea841f9ab522506ea813e30cb2a88da5f2339a7dd5b4941b8a4522196a81a101bfc3b262de73fc3ce64951a9f3cab17d205f52d),(0x249a6048741d4070070c00c054015124824841371331544e176,0xa46db676a45bb658fb40a386f202f440c7fffb470de0812634887182929bb31b4508777735034570f766ead50f6afce9971f9743256e142afda810137ba5faf52931bdd2753b24b8fc6dc351d6dcf1be389cf809c43850fbf479cf19318f2a93a8f2ca36e31c11ae1ee3e2eac94fd63453d0abf6439813670efe81da96915f5491b0eefaa912670139a9124f7eb06a4ad),(0xdc28628c21240b4c30c30d81000e07506103cc78c1c71c7166,0x3b5b4855b318fe6ca6ec613eca0466c6224febe4b9692e118a1dee26204783c779c65e2a8fe709b4c7f38c816c8dd794edae982dd7485feba42874c636810ee6b08d7f6be46413e8587bc44fb412eda76ee6325de1d6efa74e876efe9fb4cb85c95cc2e4bbdbbeb963bbdb7daaaddb7562ab7ed02b755bb41c574fe8e27b226405d33b1ffed811c9f348),(0x40a4963aaa41ca1938b0a1ce5042033853a83204185,0x18730031978e3465277caa398347b988d18f078558cda6405c3231ffe3c1e191607ebb3f642ea0c6462c9ec0834bb2748ce912dede55acb58f1b84b7168a3ef85944f1de71902a863f924b5dff31123c1e7ba6d30f63305a9936908471123253e1db10a197224677bd64ab3cc3f70235ae7b25a11597898f8797d1be79901a840c8c277a85942ef5f4ad),(0x44820844844c20110a70148d145b580084c830c30abe720d176,0x1f49198fabb6937313ad62e72344fd8e848b5c747d5d850f899d7fbdae1d7b088f3184613be5e17d23e1642c5c0872ff346423fc26df0ebddd70ecbf9891804745ac023a17f2817679ae1324267e1ee20d8a4387c5ae20d8e751d1841db1309b020c60518945c3dc2089084785102425e0ea16f8e1c4f9a343f5c743cbe8b66a11c712779c6f4a4f549551ec40c3c42ca278018c),(0x8138634095a12404d339024915155845a48565a5e138e3950c6,0x10bef0bd729d78894212208470be71d78883217ae02174ed3be1589788a1ec2798e63806e0af9a91f8148894213bd23e42663e50d03f769d48ac4ae5e06c5037d655190b2fa8c2872f8d58cce1fd435ffbf8818124ab26ef5102a8764bb11013a69a3b7c34d6044bfd7c3d956a6ba42897e98a077a428998b5cb86),(0xb0f28829628a4c104f14515131c2850c700508a4c070c0c0186,0x1eae6d85700dcb12cf60c55ef8b3d26c1284b9197580f54bad903d26cc355b84ae776cb021553b162c91804aaba9e8b9d0ee9ce8774c449d9d8abbba34335dd1a18cec9ddcbc037742de42ac0c4ee589700dea70ae6c15622250c089dbb391bed6534269b4224c6f5212f17c8c99db04a1267617ceca16f28e046cc0a17ce8e955ccaa3bc5dacdc2ae5540),(0x3192d264cb8d0093129d3d90e2641410453635910450b348126,0x668c12ad9a30ac25896227a90924df428810285a3a89ea2e62862e6db55b954f18a1fa1564c53bead46ab842971ac102797ae2b6f9b62d2a9e3128712b0f3e2c854e2db2edb6f094e1b6d78255adb7e05189c62518743b6e79c6a4889db8b984818a29ee303428c2f7270542b6db8c830adb9edade31186211ff393862d736caa17070e3c36b8d452e01ba3090a79773199c820312b544fd),(0x30821a56155048e1401457487df4035832c62cf0d328c2c6146,0x6a4cf646c4eca60436e6ac58a2d06b90857cc51c9c9d89d8cdbe426c4d221bef27a285be2d7179c781128ad267e295f799685beccbbeae42b3562058a7167d6a1d29b681323c6150db7062478c36fc0a4c4f3186eb8cf541993d3c0373a159aa48f136d8f53eb7205bac834686776e48166c922c517273205b95ce8d11307309e26dc1127d7640),(0x49579e39628a3c64965963ce30041531024c49545124c0230f6,0xbbd878216e0db25c05cefc9a386039d731c037059882d868b9391024552b3f72d1a2b54b4547e82503d46486a58a354e6798cdc932ccc381d101129182c58eb5be40436d640ad816c9759035271d5102276ba15cefd742be604cef1caf598b79b86f51b144c0d499254289d92140be4a4886d9c813b03d36776550517),(0x61804c90f3004185625225082144c524238e16738526a282156,0x2ac61a6078a576b0d307868967c3b1170c08163b9b376300a42b6c7ad18087d830a0428522ac705e97319b763c0264a6dd3f224aed96e55f70c461c415ffc33f6c9ee55ef04443c41bd4c33f75d00319b48018caeffd800c4408de382ec570d98d0e777235f3448b25defc8547312895bd5128ca39ae40b806ec42c919557a98033e143a3cf8502a6dbbde01bd10b496084271b448),(0x30c40060030c41054940d00064a28d28758e38e3a765a38d146,0x13330e4851330e5a96f5f2c2818ac851330db0c1b1a8aa54d31c0810db1c08110bf06b1910bf064952e9f20c842da42ac65dcd20248c5b959c56923ead2102951688604850db1c2041ac70819885fb869398f10a950da1400c34d23d178e02ac6458dca089297749205ac1f26856b0f2f37e9e2b9e590d36ee70d5dffbf3217b492f0210998814386),(0xcb1707b4e379f10050671152e4a5cc1092912525175,0x448fceb83eceecac4ae428f1b3821322fe555ea600e24c78527b6927596c676275238d1927b77ba205c01dc8d4893580aae02219e4d2a06d3144c8bf95629cb803ba1443bee857cc04c855c144b673c04cd95d6c30dd2c7e3f865dbe9a15220470d824d02f0465f2a122214099692728c548307309bca244a58f8ef8cbb7ba42811aa40),(0x1e3c185060058f064d28f192049b0e2d4970ef9413269140a1450594177,0x106322b3b644ad5eced92ab2624936260414c199e29312997c1a84872ff25a125d7444869f9f5f1ea7984364a11f95462560e7c44ae4e2d0993ceb57381221195700dc29bee460e6024162922e518ef59aa11a27ff09c28a07e558c65f87abc137831e2ba2556a0d0ce462278e5c79478f444be72279ec13b79682955b305c61227be459684ba195700dde0b4b673f98b244b396c3313a370d988613869d45acf8b3b6c0f3c21448bcaab854),(0x34ca0c30c30e31324c41500c60c45960943342324f309272116,0x1caea27cc1cf011214659cb3c037050a31940d7dc7784fad4113ea6b08102f14592e863de114ef5a3014294247d4ee1633116b70d62b1a972a70512e871de12f3268e180dfd852b6fef92d0920b18b264ac14c8a13613c52a5086df9236453fc81d6cba54525c543c394326640ef7e212f392144f89ba58082984ab5727285e294a8532c520c2f4de4d41),(0x2d40d1c181cb113c0028e2248fa91a7489f223428d2e340921a8cb0d137,0x33676926711832f7e34e30aad1c41884245eea731c03705bcbf1854fa0b89c084657221194e3b830c82c117ad180b69cd48a166cffcadba58d0cc43f9c340aaf6ab6676d9cd63a0521f5e68563b69dfdb0845ca9accd9404e89e7fa59404094ff80544d85cd613e1dfeb76515637346019129958a65c630112c9ca8d25518398c044c78f0d85f32cc27d2d302045b806f9eb13df15dfb3418a85182448),(0x40925042481924000924093134410c2c648e4152d4550535146,0x60d9e58606920630379825856caf921a5d6b3137011647211723ebfb16476ce722ab9827fbc83770b91b74042c604ae2160aa3162dd4348552385211f163727ec0b9b34db162743c87afd240af216f2da1572f2150cda0c45bc1cc4ede71a320f6811096936c13623c5f533103c5c1599881239f2b4229df044e329c641827099b3c6c3850a86dbc3819b34e310c053d38b0b)]
private def cells1 : Array (Nat × Nat) := #[(0x7164975d4657bd52871c728a41465041830041e4d9019340106,0x34912f5dd96ab960b8384ae789b6122e1f9572158a2deec40b172ba4f9cd40b3d9a166b070f4c2c7b7cd48ac1ce48575bb03988a35d303496606f29fcae59819136a3496da8d07d734f507df2e31902c1b39b58b657864e989bce52bad9718640a35a540e540989be440a318760a31db79641448c0a0fae69eb3303358387198598be986ecd8),(0x5500002595504cc89e5595532c82d44143cb4c8611464a480f6,0x44ec32a204045c65eba81bd0bd535021d178739aa1d55339aaf542f025ebc09b09ebb790ac96ab7ab0837b3b1832a8a5857aed64281700dee42bede3464aae6c136228e66caf5499191b723440d9a64aae6ccd1162c45b102404ee46a6dc512626fd4f588628926f5df9767c5caa943790cc503490a89436dc242a4d4dbebb32d58a0cc),(0x2803875ce60920839071c31181a45124520c30861c719405166,0x925d4184a832469516a212a4da83191d5f2cde986a549a3842d49b08304e02c59a68ad92f088119b8b3b58a7cc4fdcf6d03a52d16378a333a44c66c58dcce9c3181f373443ecce8ad7da5f8c3229ce2afc64d6123a4a058a315a940ac9669409c4729ebd29710a56658408bfba67c217789c85c05a41121f61eee2ad8ac1c153c6b50724be1f73afb18bf79547c933633c088456d22248),(0x121e90c103cb8c06009971800803141c5141c385103414d0a144cb0d167,0x9d74bc851887d7eb799e418c6239ef036dc7a8763e6606f54ba078dd2e01e61ca3700dc3df52c70278dc40931e604eb9813db26bd485931fd4789c1770d9bc8520f2349b3d6fc85cd3e46bce791c6e259aa4712ef7e16f20510d719451fe0b95f13313701ceb12f85bc9998642624d68c651da5c95fc6c94fc4986640f89c4580dc1cf180af43ed9aa04c4c2ec13ac43ee02f40),(0x325461042000100000a90386108c18f668f3e3c988387060f389460c117,0x4ba7f127d01333b4864249af06332ede78851b302302ac296c30362819107b040b16058d02eb7fd1240c977b0a0643fc34cb10ac777b6508155b0d3324231d56d930add5448519b188698e23ac64265c717c66c621a721aeb59116710b5a3010231c37104810233cce15231d474dc431e09c4789e186d4757cb2dc61a75063b181304381388f13930da8e97fd5b8c2b8fa587085d293842),(0x30738eb8d4003134070c30c768e8c75cc0c104e087413041166,0x23376c688c993fa16e0c155c06e0cc4dc05147c78c6225742aded24d0c84af6c310e3ba5f429d592e9ca309ec97491069f3ec205147cf2a8e63adb2b7c28f1a6240f1d58a3c1e09a8b3ea7d19477d3253e906219e325c4865448f07811864449b6a8b11b3e648835d899e3b12051e0753305724789a83194831082404ccc0af063301762534ec4),(0x28904fa8e2c629d3d616808f495ec41040042612579891151b6,0x24161d9b73c63eb316314079c5cab22ec257e6bad06314ed7616fed763d63515de8f58d456725c635a85655698315bf5eb823dac313df16ed44578cb55ee14febc6b6622987efd2032a9c2f7f98edd0b397432ac44e144ebc7ec1680c654687fec40c0ac9128ff3e01ba8b99ff7d142247f328484bd742df1cca10fd7613a0f7c1115b22fe3c1f695d267007691d0a4d27bb4f5b80b39f9249ec4ae69ce00d22328443bc750999b2592c8c8),(0x11930b75b7501c415ad442cd41525028841102a34a355391186,0x46b3421463e97be21f3e1974143bae86f06aae47bc32ba21c9e95a06658c531d86c0a315116c6a86453050a026c0a078a24b254ad968a157f60eb218ac3bfaa191590cc0c51de4a3128414c624a9f143a3121532e9aa254c04d42555352fd2aa9850a86db81d94cb86d4b41edcac1701b6ef266e8296f2139ffe12af3274168a43bc8453e4db06ac27c2cc930973b60e180b0dd05b9282c04cb30501e6360b829a),(0x5822d24862c20870d318609c24601a11f00b4a041f4921001a6,0x64a3da0c6262f30c6315d6e7a71ba9960e6292a6196166eb4f72272fa77976a25b1d7d36ccd46b15a1a649e072cf66254e8407356254aa962f3162d6ed11afc60b5b045e1500b508abf620dae9a4855a857537a177a1d92672a62c0a1f48de28545a9caa4d4b69c37b39a2161dd9cd2bce9b2b9c8c79e976c31bc80c56dc9a115dfa0b4aa4dd9b0ddd7945498318c796ff98073a97a7a6f42),(0x14915a17245001041624a6556052076506d030c307759314176,0x16eb88ed04cd5fbbdac8091093a2cf187e3f22afd1ac424c4ac54ebbc487daee2bc56fe09fc2ccc5adb9033a577a34e699ceb468ece97d4ddce3ac66e560b5501173d7a8bc3869d3b7aaa9971eeba1018bcba50ba161be2c91bab348ecd98383ef0ea849f17ea2ebe50a8bbe2f4ef59585453ddacd10366f1bac0bf7ab345c3f9a42c18fd17a1b7e0518b5336151787ea24be1d553e35642bc3aef31),(0x1602b88110f707a159246d52864870ca71b0d53ef3db9ea196,0x12639d09d4b3256f4d163b1d68a778a58b463e8633ab19d44bde714f74a9e60c64fca9ac5169073521264063bcf3a9193cd34d093028c5921dd6b1d080c6a5e50b7df08179ced153f62fa6c34cfd87778a5d86241d5dd829a19a8492a8f6d0268d1ccf042999c49ca0ed38cd8a2bd2dc8a96e576811a126050e8d4d63a1018a738a0a5be993d14af84dcc52fc18deb42e1e09fc14d52a1b684a5f32cc9c4e3f32f82a6247e8daec18dd2d6a4491e09fc14d52a16e919),(0x4898b34e008f80f4894893ac1047c0507a4b34b34744b6ca176,0x31fff4aff33212f3eb5be37890839ad2d855faa1ed590d9e26ee4c6c500580ab1bc7f25108bf04d542ac482618779914805fe5a3a6baa8fe709a7b04b3c819dbbb146a45c95c8e164bbc968556edb45baab6906316edb4455edbc064b778095f6a870de405c06984f89319c4e090b6e31c2342afd50f6a35c4dfe1dfc72dd92d03d9030133165adfa2d1d2a498ce5a93a864f49336f30aa54c9f3c04c29c7b904f2896),(0xcc3890c72526502c90072503076c30cc1284143574181b6,0xf54c9855c9d77214664c2831f0aafeb163f2176c1f8584a6a4ced9191ad72e7046804ab24d4804aabec46bc0a016a191382c02d42b04c58b59463a43bd02c2903bd5d345ac5ce8cd7ec748ba916b8e969576fde7322ea4277d348508ff029026dc2482d0c8d7f3432345ac0245d4f859cd090cb17860120f106c2fb6417aafcfda0550018918b413684ad909bc80bc910a1d725790a17da6972572a82),(0x4032c50cca5b3435902403109c245930e2cb4d448715e253196,0x572716fb386146f372074eb18764f70e22cd18956f3189442b44cc0ac96db79ecd33c8148c99ecd36dcf86a4b45ce4314f301ab6b390e6d956f674f0a7d90855cdcdcee5895c21648ee4caae3d16050cc75ee21efffc47fc32fca22521140211c331c3444dda231e197e2582143ac55dc343ac335c3772c3ac2ac1772eaad7ee2aff60526d4243af6ec355cce2f1bcdf99003516622b05eb8ef31b06268da),(0x40106883c3041a0810a178804381420ca901840383220c9890e001831a7,0x14db77bc0372821536e309526bbd8e10a2dcf2044d2463030ecd6858903d6593620ff1942d2418c522d5b582d8e11b52632d889d8b9780b03526226406b0513b19b8ebe4ab806e164447df2984ab06d2c66d8aa9dae71b144a0d650b5a93234a89d923b3cf4ba4b64bd020738eabc115bcef19d7b6dbcdce99bd363af113bbc9211629c606ad1e30dd72250b35e30b5703c72862f05215add6b885ec359d4),(0x32081051988c26842035002166b34d29844a7916a6a97526126,0x6cadc885917f68b5cb06e00e24d22515d69275031645fe229cb80324da75d6dd691248a7206666e242d754c85133de30db742b6c42fcc4952e9f0fb4ebc4ed2e250986df23687e242ab1e034cf097376b0d31290aac675c32582c93beab1d5721f692a149a92ea5e3845f15e70e771c11a219c10a2512079c193620ff1861648c5a2fb06e00c3a1cbfc43fdbad8a1d0e5f2d4f422d17d8379c755108a93536c5b9c84c2),(0x54728a0411ca39515a06904d6547618890040005106506441c6,0x171ef0732550deb57229852ab1ac428482c3a0c8deb38a46e5582b16732d05508adf944842e8655bcda9855b8fbaa262ce8dcf19b5d0fb4d32cf7dce5a22b6ba0512b8fbb66299e846f0856fffb93202ab1e048de3a96c5ac48de3b12c48bda2caa5d836247e241e550f903123f121f26272d0d1cc42115aef6f10ae00e759b396855a0e74112e3ef806ec50a335e84661022e6c957b69dbb0f0f173188dae93de01ba1da8877ae42),(0x3897a112184810928435d7e25cc00f45134301e5c04cd8041a6,0x692151d2dadea0d9e96cd5bb070ef04e9bd534e0d9df0d0b7533125518cfa422e95575a31865b39d6ad2b827f0aa5552c2a956d364081a85e6418b67d71056f3d2f70e437436bd778e1f6e7a615429c30d777433d324b8f10bf159f3d39ddadae60d7ae5bd53cdc9e9831cf6d79e96dc85bbba1f1f7110726a1653637ea7e0b11ab4285d0c9a253dc437e47bca2a06366b994c2cc99f5972dae74e040e86cc9816091cb13e72670222),(0xb8b1d530c309ac70d50c78163498c91002526b134910c3b0196,0xc24787dc74429d10871d5f74e23848f8c9513b113b1c5b4f6f4a215ac6621309513bb48448df4125ba3350a81138c67a29722f0ee5aaaa6e5aaf5e04d8a485f5df842d9d8ccc185426f00de92c6f422d0e8ef818bcf875b0ac0fe7c46c05f8b43a557781c067e3b0a8bbfd85b1bcc6881b3712a1526f5de21436fc0a3154cdcd42a05022718cf5573243f3d456badcf712a1a3e3c54cb803996bd59c2e3757ab063c4d383675765),(0xa0e000b6d3d03190ee04ba9030ab1354845524f3d43985551c6,0x3006367806e0761c6eb106b92ba282702c2db7204a8cd9034c711f5f43a7c717c66c81a727e2bae4c60460961418c121db5af70d9a1c2158a176410ed2276665128485fd60c42f92a30eaf83380cdc0cf97191b02b58310be48a4519c9a1bae212b5230aeea28600ca31d21be814fbce6552f10171a9fb8b59a36c51a672ab8a9c4bbdb885ceb5ef04450de40a21ae3be57acdab6364f70b0f16151ce15ddc42e7593d894c429359bd6199e2562e625d1b774927b12ce9db6285d825f685),(0x34031549d64968c81e995a4c3e755025ca19ace3ddacc110136,0xbe669649d56b97838815ab180b88142b06c4d309917fc48219cb803c4872973cadc0858031e0f288ad99a10ad217f0ab393207229e47c10e5fae8c700dcee695ac42ad24428fd7e01bb598a4f93d8948d27bb10475624927b8e3157f248318f9b993273c10ba53c10b656bd068848600eba51a8b0a53a46a0d014a18159221783773d27551ad73d26c2cccb485fcaa39a40e453c9a555ed11e702b0298b3f690d620d20a2),(0x3ce60d59c18628830858b28f74a0180cc4cc2472078cc4e01a6,0x24cdee4bb116c34bb6885a0a58c48ac5ee4b46171b28957971f4555955e1acdda1ade15ce651b0d6cf98606becf987ad9c371ef31837825b176a508089ef8edd0ea1c95acec3744abfa67ed2cd42d3956d76a361fddd0cdfdfcb0c477a65117db003b6b82d5f6dcdc2eb7fd3142badc88398a1522050031904db7010325df848155b26121643fd132aab6336426f18a5b212f22e2d6f8c841cd3737c64dc03794ce9),(0x40424870c10000e0980046797074932d476420c1d93cc3c71b6,0xb9d841fcceb32ff497ab92db6103e1549850c82c18f28dd641c35a5da495266f67822c66e1404daf4f3190595427aac63824cde256fd744c58ecc28957b5e99aa94ca7655299a831e03a280e35250a2760ed8a03e05896457b1d1d9337d0495c4458c501d62a9623528d4844abd0269559831e12eecc85f38498b1e518cb0e3f12bc0993a02621c211c503f21f19ccb728c6df7b86b2e3263775a977404a8099719212a07ee6846),(0x155525526953677a124554945c542f197225524dbac9189116,0xcce1424e4a2181013618642e7a559954a06a8d61ab3d2aec2a42a257822ace652ecd10ab1194959e75b29c25d9358544aeed0b4f4cb6551ad24cf326c8558f9643ef6a68855ea42f588d9b50912af40bdaa0adda969a43e6a3424c2a12ff86b362168e06be2a694a83da65fddc864a3b62a746a1c968250e23bd719450d70d02ce0e64dc6d08c1668c0a4545b2a84ce0e595a0c3230c72ca),(0x2543d981238930aa8d75658c58c94e20c2cc10010c0ce5cb176,0x726e0aa27634ca955d494ffa178133b9e8179260ada6b76c42f0c6ce0d0bc5f86e9a7adb853d328e850a32dbd02b500e73d0638eb4eb5eb053b8547acd9e8927d6592338a8527914aae1491bf1b578664062a7244f4d4afeee42146a1c205d342629cff4409ef0cb6f8124d72a407c2e328a1a9448f81a81aa36b5733bc8dac4a9d92f74a6d86cc642c58db85f43e0a98489578a9ed237e76a1e04),(0x84c30930954935225c6955804e185e4cf6193ea39f7d75d70f6,0x28d6054d33773226663496ccc6b76148a69c291a49d85753409c85bc86915c9e9bb50b03925b8515ee4d8be3aa85e7bf63049389979b19ede1b02cc47b6ef1526f082c96dbc9213aeda7f1622138f3564cbf0ef7c9b1bb9edceceab99cb6dc23e339f888b2d73363246cd40b5e7ee4313d33cd68ac56fc8e38d4cedfb15c23e2467ecca8484b7a896c7b1e0a4384),(0x69a25d08e2424c524939e7ce1c00c01101c75603cf0c040c186,0x399741db7f791e65d08adfde460e6e889146b56baa30cd4e647d728d7b582648c6787a164a1a8175bace36aca12708bd58ce18cdad4045cf49a16670a583bf0e85989375ea8117871ef8dbd554c330b077e924572c6051cdcc2f558c0fb4b4a18b439ddc6a8cf398c514cf857a2c7dd1267011a1f1632ad2c936236b3a50afb6136e37440de42b15b608560e1d84e875f4dc6a),(0x3104004196544103096596ce55235d2919ab2939a85a58ca106,0x210789f235aea17a62ef8dbb8bf25d2ec13a111ecd091f199f2a924085d3b34b1c8dbb741a28fbc42bed88d69d416477a33ae49038919d764e918fe73211cf4963442b19b830c1624cdc1118bb548087d81338ca97c2cd191947384e8c83be99fa208f418915be99eaeeeda948192db42903997294bbfca358544ac8ab5859fd0639d092a0d4efeef54e1318b72afd6219e1d9adc),(0x80a20435245824d4105d02cb3d10cf1cc0195d0b643d1489176,0x21262c7946c68ee4bfe25ae557ee9ec04f5d48b1d39c99b11d19cf4cfd0d020e60c4abdeaf1cf1b4db7186b798d4a40b79e51b5a986b153912bad01371598a9ed8a9b4853db36d444f6e865154a84454c5570d8c423df70d9814cf14e1c34b73ce8d163f89f52e13a341cfc1a412ea52f3c58cf95b1eb20f320612612ff86b3f21abe12625786b3b31cc9aa7f770983bf7f771947b708d991ae542c40),(0x90f3deb5048f7547ec86181864f00c85049d54f64c350429106,0x726e7cdcab62a64c7eceecef7b585910f61a78c05b33eeb277f21c0ee761763341a05d888f17b1811e0f543d891b076e14bdc4d8943e6df3124f5e9233b4a6b0a4f04955c5ce657a48cec29414c122a6c21491bf6a2a4692feee5102f1528426e7052ae424664d08cab515265fe617bad048c7e814521f4b7cf6ac12311a9154980499bc8a338255653eb255fd131635fa836235fce30638eb22e518b1),(0x41230c2ac25050760054c2cb32544981515b72554871c30c166,0x14bcf2a9a557b199421de4ad67bb9c48a9e2051ceccc65aec18c62feeeac33b49b82223c1e6e0888f1845522163d8f4bd163a18499c55c29c51a1fa154dba0a619dda8c23ea82c1a7cc2f7081e18c0b5d9863f97f77111e3508e10b6930944503f1649c90b679ea72fa26bf3504e8596e533e6ebf7263e356464f5f65dd4521cb4a6b0ed7762262e0d68c40a2dc94bb113660d4f276ec709c213d33533eaf4cd4),(0x1dc54c54f44a28048b4285d099124e8d514524d18949b8db186,0x10a17853a141e4233d5226111e1160867f49198ca190b029134dd8b5c418ca1b13c005240f84c106222a0c4184fb6348b19241712c61faece4ac44bddc565ca8fc0ad3ad942e9c2a3f9ed9ef1a527ed50ca869f8527ed417476b66456e2dd0f27614ae91b0e253e40787f770d4201c40d32feee427549b4178a4da0a3d8f388c3f5c75747e51f5dda9c3c12f4b73e53e1ab5e895fe6157062c63d6410fc435c4aff2e1855b9)]
private def cells2 : Array (Nat × Nat) := #[(0xe02492531c91c074056724c21451e35124a28822020d85f166,0x801ca4798d6a66ab721beab9f223d5a69a06226f2a68447b3198f40fdcd3b41a69a05ad5cd3ba9b408597834ab79c30cea04293f8554c2809930107c7c3adc9219540c3df3d996151e9c6855fa5db50a149e97664a8b1e06aeb84a7809d35aeda083ebb50b2516a425fba9e2077ba94b25ae5dc8d6b177736fabe6650a174169376276bb7d0c84850f8507864de1be81402eb84b3),(0x76752192234a084854f912064ec46e408102a2448e1c705802a446050f7,0x2db9edade4189a685e7b507ce6615ae6db55b8b591338921e70b538ea29bb1aa7085243771596eaa7ef36f00dd74c89a599034428a58c55ef8b31a65d6025d69820573bb60b29648de20365afa2d22f106e01b82d8aa7ee9834855c037adf062aeee234335dc468633b09ddcb7cb885ae8391488391bc901c09adbe44598dae5cc46d75f2330e455ccaa73c5dac99216fce3408ab58),(0x2540085da41897358e44cc986188d23d708d822cab4876db136,0x18efa93b1137731583feb6d92f048df7ba1eee02cc666e4729373bff1377b66ceebe5044ec35bc2be2d0c35bc357d855fd120f9a370b9388c45b95c358d92f8205cefc4cecd189985610c90d90fa6dd0d2ab8d4992591d0113b629a3a021aff7d5f30c8085a38c22250a2c8c5327b38cb06d45c90b1a65c6039b61917c43e3db65db69e80102db7e4189c6ae30a976dcf6a0fd4d0021453dd90da24601c2b507ea500d0a0d6db7610e8),(0xc275d239044e38e6db4d77207aa42749a8c065e98c9655090c6,0x5b27e920d77b0615cefe9246694283de34c95ce33e6cf3add853ae03918d3a68086de5020d794082db91a056c97eac42ad92f140f136e281a938ee50a9c648ee5737d7cc519562c530b258a1df4d8c379caa62d92fd02e77e7d3743a3c2a25889ce35abe455737d5f30c80fc0889f0fad242a0538b8893d302a04e2cb428ce4428fba9b65217347dd3eb290b6eb96b0d249c8),(0xc630c6324c801902d7059c70a71d53c5dce872fe115,0x1ea30ad4184999939ae347a8c1ac694a1b734a506b9840939ce2152a7d4842f4980a6577fc2bca51911e318c0aefb95397c52813aa9d83a17a4c2200603e484eaf54ec2c6f55c0062275023c0bb15c3317a1cee7234430645deeac2e75be4e42c85935c2f1e48cab0e5ae00f7d9d8747efe126e354489d41aef6461692d92ee205b27e92ec680),(0x48e24938538948235614225b4c76430e12170c95503001db186,0x32464d04ce5c019d61a43696ce71992384ce5d243cf82120e760810a9841dc74423c297b346ee4f5808564502209f27a33105f12d9a46f6ed611be54a46a58f8e7c65dbd224564e1a4408dc65310c67513a050b47e70aa70dba1120d74227a4c1a4e6ea1bffea83a102e1fe1e6e623622ec40a543367844ac0a3123b21dfe55390a1e1fe191abd073ade6e93144cc2a4306d82),(0x3445a6d8e52f56fa445842082001043513441042440931071b6,0x44ecea2b2c570c415ecc9c6598fadb664c0ac94233914c679d6851a11e01b8b09d3d6c6983998905e51a89b93140fcab188d66fc477e09bc6be6b4ae72278f94655d3f12379c89e7b08276f2d3986b1650ae8655bf311b74b31452ad8ce623f5c01ce466887b9992bdbb391a746e7234687e3c2b607ae474289179561cb5891fe27d9da3d9c9a36c67433ae00e9636caf8272149ae6688c5de34458a4f6677b010557e382219e430e),(0x5258f92266c9a82e7c6134a30f162510e1512855891e540203230ca9107,0x482c18cc3546257c5ee85d8087d89d38c185053e6342776ceef8d905a9d9818513b39345629ffe6cb9955d62a1e1aa86c18ea8d264d5e6471428b9782a95120f605dba580eb70942af463bea22de0a60d9e96a067a61420c780617e5519577e27ae241e1762502496e09b01d684ceadd915efc27dc4ad82957b22945e646a05626228eeb56ef0a14ca24397d5ac3642c483f1a394a1765b826b7e1207010c89d3c519a72d),(0x1c025e86811824c3195561491c845f2d404140a95334a39e1a6,0x60c7d6a7b037940817d4faa5a9338c51fd122713b62b9a2ce24562d9e8118e95b865fc0a3f34a2d9e12aedd119edb343813132b36a96a4e28d68513b6287bb870b21644c33e44d2a0568b7ad2c9ae4288857d4f8b1888b5b86ba4d506223abf7a66236a4c2a48a31d2262766d331d0aba4e32a7ee28e57eb25a8915e8374aa2157a566a204527c3ddc8cf7539c858148bb96efed5ac1c09d42ec1c0ae4481c4c0dfd89d39c4de75),(0x79545474845446331b69446144f9666c071b312557317494126,0x1a4814c4dd9a5753129b366a96b96f8552e6cc395cbb463237387ea7c4085416cc8d4e3883e6e482d2ece68549817f7aef4c5fbde85a4d658b5380ac702d4f4f6ba9d899d0ab9b132a058afba352a8b5f55b235058887f386b15814fac4da236d3bfb613995359c916ca8717a95cae98cb37a5b6f31c4700dc17d2dc08174df30f9715df20a90a7a68138b2d0a312b97c8d039660a152ace1c33b9e2a581),(0x900400424d4cd34d40815324f28655458630594e1867121a6,0xd8d8d7a206cd1a5622ec8120273a37aeeb85170762278b0364c0814c4ddda5313f6364b848145bddc810a989ba902156c975205cefc8cd181bc988cc4789b74e08cbff7606c0740cb8d48b149ef2b28634c5bdc0436ffda758a1527bca908798c79696b3536203fcfab6de1fc33a155abe986b653f92b75b46bd2b4d3fdc68c644dbb0b490b3d031a616602f5029f644fd41e5d9096fd01),(0x71cc1c300084c453a8030040c3895596000c00c01c36d0166,0x733981172f2c88907c6251ad7adb118cfac082996478b5813ad605d6f1c1727c4f5badba9a23c50bbf3304483cc176221f640e89d3f21a5e4dd40a39a0750bd5d40905e1fd7864553f5e1bd443c960bd78b90b7af3aeed2b61526977aec151cc0a7164ad26a645f6db2ab94c8a39b657aa9910bf7f66c8dfb360fbd10c3a3668bbe7d770),(0x50521130420879144e32a440545308615395308145610425166,0x9ed87d84d4a2d88e1642c2a815e87d84d4a04de1774b150a33ea6b252d41a0922e981279d219defc71d512140b1465a52e94aa74548bfba8b0a276050f7704b49620981b5020775eb3192f78613df9938a945cbc2291a9b75274643d6a1d1a3191ffb62c3f990ec454a2e5e48aa7ac483c828905308a478a51409d4a281ccb18e7192c41a9ce092b0c377e356c62fe7adba78de9),(0x38f1935c6a0f20a18619330a39728c4d34d354c5400d0d07166,0x2308e512f6336cd28e53130a91451f02994a8cef9f4a26ee4ae8605147c9ec63cb0d3f5e8f18640da4819031a60e602c66652b117c103d77e10a4d4dba5a5326f136c24c4df8204c4fe06c6642e2ecca3771a7116024906b6408cbf9a78c45b33dc0e622d99fc81b0990b35b0c8081592af6d9dd03429ec5d2050bb3e0a17903ea7c8174c0a3b6945b3d023166e97d14570957e40),(0x4ca1474100cc40320e310b0c01c01a04d2466405144c42491c6,0x2ab6910299404727d81911888ea3868eaf8f2cd0a396874c8b1d2f20f2bc3ccba5a22556812736a4065540339798704277994704234835f690ff70a306931b52ab2ac719e36f3188e7bc0da3ef2bccc0d878a5d0347b1c03063ca3469ab3db47c14a8e639577304d2b873d639be1d5885dc366f042b2483c11a0564d9eb744edcd3e08d80379c77cce379cf3137cef362fa40af9de6174f89fb89273e085c4839e040),(0x6b231e00c30c3ce2d0a927982d47557d092a044444044bd9176,0x10fb02d9f87b3cf9fba67d5caa653dce4c7c4b58815aadfcec54deced01cfabbd0b593177214a046ed2f6c783cfa6011b3354188999b90a223bbe34a6cc6cc773caa38a185f3bdee68315976f634186982c4dab589490b3ab1d2c25e26c355b88f554ef00dc75cd8996186980811bc433e1d7b74f65d6320664c34fcfacf559cc9869fa05927facc131274bad444a5591545819f5a88906a9a138b6522790a32ae01bc78a739e6f6c1ce142),(0x45d39b49065258569255b9ce952a61250890494415b0030c146,0x4d6d36fc031a61913a721319b308446103d7a25150a28f884d2bc53604223017e886557180cf74345577fc4a5943bd3e46c658c7d6963a1e2feacb18c67835a6043ad68fc8a83cd581d194706b052392bf354653ef4e1d21b8e31af78873cfaf8ca797bc57dfb2c0b3d60c962ded0f479297464c1929f60353be406109f192e4639db0f6f910f06c90b6ccf04c814885d83260925b8fa61e2709ff8d140cf18d040cf58e040),(0x54bb092813812453873055926517680001091105840064451c6,0x110304c7e353d9d44bf4913475f5c8354ef8f120745df53d1dd4dae7b99b956849d217f28e22a60cf091a23bfcc95bcf3fa6cd8897f82291ef1fac303c2ebc3f5d660fffcab24927b74f5b80815bbd3f4e1ace7e056db0ddf79cf8bb868293db267e9d866ade73d22b9289c43efe4ae2a0426e8604155e22478b0368302626f1502627fd76215a8a3ec97685afc69ba580859c04cbd7d036124d32313a7351e3c2244),(0x3531ce2894273197932993d44001112093111cc389454327186,0xc9482f640c0ac24c34d1a3de89a35cc0375cb428dca90174f2bd3d8958c464cd8498564a71650d3701338e0813c895824aca59e75b84bb453662c6bd6defcd32e14d2d0e5f04b589c383d8a9b885b4e01bc698b99322eff3b5ce881f0eaddb013c5382b4905d619ecd48a9ea75aa76431404e0146e5a155e16b5d0d9c6aac92a7f7709c2a848cad052fb4365c48bd222e5ac22c3f5df440d6a61ac7208ed),(0xf86308d4880a111690242456703110492a921cfc195,0x58cc3231fc9d3877a069124b0c9a6b0eb2d4328e3b9960936fdde659870976cb9f7019b011f1c9efaf33a7236d49ab05b6a5cd815e0ea94378994841b4849cc616928681753294ade4b6c6418fdf90db7c4b953801c5b7d30da494d0ba9b87ec1726e85b52e7619e9ac37ad0b68ec53fdb66da62d2a84dbce7fe218e1462519063fedb3c5b91b0d0930a8b186f31),(0x38e24e2492dd48724f5945a54873dd1e23cb3e21c02c750b166,0xde1d27f6d8f5fd0bd48f6786bd75310a8953f3c934601cea2f64a096b523c1f806f1a62e9ec13d69ed22936823a8fa23732716b6863abe1d69646b1249c59528e97875a591ac4f384bb450a07ccb34a61a9c031c9eb79c0accb4f6cf3b5034f5c8d9cb560efc677cb0c50dd4dd396221273b9c347370fd828cefd05a6d87efc49a8467cf1b980b7cc81bc1b425424d7b3dc031987864a),(0xb4104dc4041c049e550247ace89135434520504640d353196,0x3d5d5b545df7fb5b0a3d4fa5718542a7d635550c291d42542a159e976996a0274d92b13a0afc81b5cbf046d76d746fa0500a9d4850788a262333916f79ccf244c277d83166be97f8817c85afc818b59003806e5f88fb8bda688301b1326300dc8f206fb64178d3d881904e352225eec435e302b1c91435e23e9731fe78b6ee57e34f6d9f286a44dc1116bb1cd998a8318c6f10a666dd7052999e29a6982),(0x900552b23a6f64c62581c32330f3d734c317509429405518126,0x6924912c690abff4617a6c323178926fa29d4899b6db921d699a6792121df9101f1336dcf643522a79b6c2355bcd5113fc2b55b855e3cc77adaf31eeda875208ae717ac4335ca67d4ed4296bcab38b5f702c28e5185e8b48903b8b03ee9d0fa2d90cd70d6c8abb86b31981a9c752223280ab99c5e2ed6894adf9982f9c742fbe1f9e314e92e6153ecc6a8542b3c6ac8c973f69000c271aae8f31975f22a911cb5eb8a),(0x71cc0c4101eb8072d024f4512105560098900cc40f311251186,0x18036130e872536eb6287439cb90e8f3132ae01bbcbfbce310b095268b738c956364bfae738187992ad93e20ee240e7288db27f1a20ee9304ea6e088883fffbe373bf2acc853ae0eeede75a6db09514bc7f84578b979836c46aaf832358a2dce3256aad72055b6ac5be8157c99b3784ab65ac5c373ac2a3112f8acb9230cd294b803e752dd64f7827d8619ef8261464f6a61493bb6aea444dc2e4e02d96e570d172f303988),(0x3086890c35a04e130f54f0ce24f4893041192d000421b6511e6,0x592af69a99b5c93daa61600c32559cc57be93c12d5b588438a2f45b9e192b9e625e5f2188f490a895f33a868b884f8e504dc3522203fb76fd87d7a4440bd5ba22763941370d6eb62956737e6cc6390f070d6cb79b86999e2d93982879fc0860d19bf1c8358af31af40a38da8a5f874d6bddb0d392304115d10c50c0734255b2fd4ef3a8a7fab1a9d954272ac00cfdc0b76b44a5408e5b9330e7f1cf0373ac4af9dd228bf216198103a1c1439fc0a6cd31),(0x164cb09062c08b2e5458b143a1892040800284068d102c5831a588941e7,0xb174af3264c4ed8af5a2abf217e4c366179629deb4aecdb22d6e1ac904dd0cbba938852b21619d33092f326814f1fbdcc9c123ac89f371ef803996eb57276670e6bd6604a05d0c8bfcfe6c477c0a07ce0b6d56ef52193e225ee8258f3cc16cecd9b47371f70a255c7fd08d68b505b5823776c48de5895b1a1f53b0aa1573956bece1891f923baebae99aadc4598cc21ee3b9d6119cb016cb80386b1508ce8a63ceb2489574acb10ef24c77ed7216198209b90),(0x38f2d4602a5848fa467130841de9475800c77479194321cc196,0x5d4c2cf842ae42cfc48dbd644c6c2bd496ecc521e92316e67b9a28c777478b6264c601badb5b748c6ccff69183d84a3f8b58030c9394b07b02da1897f430fe0ffc74690bf8644b6b46e067c3ac268c0ac7469adb344468dda235223138b5b863fc01851f0ab806e0a2ede171a1564904ea80d0b612b39701330b0f35bac50ac2bba84f9c18f9a468acf95700deca40dd231f5379be31d5f0e966ac2478b67ba4e23d0ecf848f0e8d6f36685c2),(0x78932236b64d0d80043442646c20897d92c238b48f5951101d6,0x2494db88b7c43c5d7a2e6288d197f3039889249a9b7d7670bcb02abdbfb2ce123c5b3c8713d442bdbcc3ed9ad8a8362959bd39ccf6fd4c657bd164824148f2171d190637d65d8bc3fa6190eaa7b1cdbe75dff2fae0efc5a25e5e6286e2f3e6161d194d617eee2343f9dc46c05f98aa23019e1917a73da27637c5c154fd75b145c1d1408d6f86bd103073b54c64985870d2b075f0aeec20436fd927abee923112ce85dbae49efc56146eb902d585101fe3e8443),(0x66a64578526c917245249b2bea45e040b1c02d4510459713166,0x20f6128e7e64c1ef70ed0d9a7e64e0ffc16c7d0182dc0d9dc3aab668fae3b33472a128ece16d0c62f991b7f0e6783ff649047c2ffc85fee4c4a0b2373f92e72d1cac2c3a3958577e30a91189c5e699f87378bb7ae40b806e2ed600cc4c855c0371e457fc6a7ca2a061d26b14be882d9018cdfa6df8593b79d7c13d5ab733c3257aeee10be5446c8dae258f3ac4bbaacba48cc39321560c4245c126f04b7b5625625a0c209d8cd7b01634b55830883980),(0x54c40d01044194734c2968553013846a5a0520d29111a0441c6,0x146b64df48803999b764852999af4ca49df15bbcc7d8f8b052040adcce8c256103cba9b62b7909b19b130c8bd3ab388a3d8dae39033f375618d1b79b345c5cf319759a2ac518e94f44c9f318c4e2cfc43b9c4ed8a41552263baf151436cd888e55ee9632298c4ee08e14427c331d71137a7b9933eb1ec86d3cc9869fc1238b24edeb4bb690d56c8ee78c08caae2bbe297d1e2218e97d65c068f00c0e234131d9abb1105f42ae042d99ad042),(0x85a2359259b38d485355819e6e2533c08000c40220ce500196,0xa153095f539c2145b3fa2128f2364e7686cd91b9f21cef07ff954f264eaaf2a9e5718fdf95678e2b42e01b9f10d1fb433fe1a4f07fe0f4b190bf86453b502b01a745dbc1e9631faf233332a49ec62412e6171ec527b842bb9088779248ccab806e313c72171770215700dc40dbc3cde1d75b18e726c175bd2b22812698cac1df8742cd8262e92e30aea6632af577ac35c98ca81462186efd0a4f0b3c8a17af9bac162316e67fed2310c64a),(0x3cc44430c28c5407a23041d114554b1491450a048e916249186,0x4f6e70c156c31ed6464895a876c92c3a825ee4a2563a05620260a26f0c0a10973b4e89c9918f047f384bf58f29edc653b361b7e950ce0735ee751b0de1457980a7925ae198afb7db6c97582a55cc254faee10b327048f64b5d6974821a5d6c0894ab615819f5b022508da143ad56e8e85a0caa5886bfdf19553b4862065d968a90bf854323f88df88979743a6e60561e9ab0637ed21)]
private def cells3 : Array (Nat × Nat) := #[(0x2c864448835158d00410811b2d24d5900344008b5934d1601b6,0x15880b5dcf63365417daa1892bbd863b838be08970d39ef87938e13ffae315f7ff0edf8ca9dbf8a5b766f2aef88078ecf954640d8191911b5f374a36de4f946efd9cf98de793e52e3f4039b82405415ce0945073f0093b84a6412e1ee6164c7a56d5c2a25c7f19c6d4c427fdace6c2b89f1d5ced856bac81a738912040fbac4d28dc3de3f9caaabc4c98c02dc27af2e33277327cf7a3866696e1cdc4724f6c338049c89f7),(0x1c141020e56b891234485246c4825a5c0362a60203162c38b06a8a03187,0x1a039f91205ced89eb25aa60ef68992fd7312c61cd28e89216798c831d1453f91db1c27e9c2a3c6d7d112236de88911bbfc44a98de7a224550da752d860df1e09839f837173f3b86331ca5c94e753bd2ea074a55591127873d2674a556e15d1a79063c0ed8e13ff84a3a51d894dc82f9ef03b64a5ed7a9a4aec0c0cc8daff9ab31b6fe3426377fc7a46f3f8d09d951e1d6f33ca990dc3dd1ecb5fc12a30ec98d8e4),(0x8563ca6c836872d4d044c31c208208a0d14851a10a02f6d3166,0xc277c7f3951367de8255ae8ddccaf70742e65627428f07a2461c48db4ff4815ec6545f6c360c6946a1897981528d43b65e74f6c360550c6c8c2432c028ee12197afe8a9843b8249c53ddf0666cbdfe1d4b147f1c07eb22cbdde58d3dd79314257c7811c1f0e2470bec3164db0987f3b7c8bea097e5cc4add8892031c97360408c80c70dc4498de8548baee7b3480753a291db1c27b6125ea86946e67b316c3d33d885),(0x3e17c7145141149157a8b61b8134100c4755b990071c3414196,0x8bd8abb985b0d8146212ce516c469d1abf29667b1f2f2b63b5e3c08edf8f02086e34e8d5f14215afb748943f12a6040fa7a8f4395768a6bc67634773eae5510317b9f370d931f8c895b96cef794d8418a98e07858ff942e5ce0d28e4a6ccf9be4a119e255e808309f3b82adf6aecb98e178c592ebc361f7757d8673c4da77f2376eeb0dd71bbf42855ac077ad363786db556379e19130e6d3621d6ee1148d9d7fd123380),(0x16336f51471d85011a1418d111040c010b8065534f4138c7186,0x741fae3a81188ed905a2c2e453f92b47cf60c76a28c476c5ed50c495cc3d5b0c57dec3a457fd4edf8acadb0dbedf8e264eecdea87b5b193386364328c973b84892e3ffced60a064b6d3b7bd86817ee946c0a9c15df1f9efd39a901af24b4cef7eb6d11e0f8fe71947b7108dff2e88dc0e13f3e1b8c831a75ba1ed4359e93d21418c0a31c3517231e874b12387343a584829a51c5c15e85d3c2fd3330baf2d0a946a18b2476cbcea8eddd5),(0x25c25648d30930631d340b8994b5e160c3cb5738ec8e850f106,0x3c52189b531abaee33d8c0c4ec46b792276a6096848d5d286c26d02665a81322564db21502ca51944e8b58e595472ff35d856c312133e19883d089b78761276eb412b4130846fb6f217cee1ec97add7da0074a84de3237f24cf433718c84be650df18ba102b448d8ec1ff875b9dfb929ab14cf0eb7252573afe9d2467a53b6979f230f6fbae71bc1b9264652e463edec2734dc585),(0x101a0d28918a58a04128d60818100c0d02d24e12c78d14c9196,0x4fae03123582d09e40a3100971c87a736caa36e1f4e44020ad10115acc9688511929c503024087779c2c9c5ba96442a149122713c52906ba5ac31697192257d340c954120e111fa54bdea35213bd428c9c70a048ee7c5276487115b9b6557cad309df2c953f49551a137e4160c6472570d7a1f309b052ff574ee692891b57d5d05a3122b2b856fce68356032b0d66c63562a5568e684),(0x4d514c29551271115016081421b5574857a10104cf8cb3d0126,0x183340b9a285c79551815cad0338fef76bb53440815afde18962e85c9c0544da49d16c2816e5716333bbe9d0a4da6ecced1c10924ad02ca6d148b64acf318340168e43d5005a384975d903cc6816ab72d096f033b277518b251d951303c74512d112b9035dbddd360c6917f9670affb3340306a525faed4b34bc96b970d7e801780aa954e9a4dc7792d62e1aff604284),(0x25620d14801860c44c30d44a35d35620d6c28c934d3d8196156,0x35dcb7e5ee5f2402535e4edd86d7450f613a92844cf1b4207adf977e617ce948576b29770a5094bb8a2740351660816bf729d8b6239860493c67085bf3afc3ddef24326085f7c6102105e17ce484089c17ae3af10ba73c2e7407ee3a1dbe30c0ec44accd85b7b94985563c3599d90caf76360a042b9da6d10adf1aa171382e26ec2e3da4c4a43a9982040b38ef0244),(0x40648935536048200934568009768c38238989724916344d186,0xba442d38a4ba46b942e902971d64ce490e2244f7f5311219fe59655710d0f3ee42868f831b6dd495c35d8033217d5b4c0da99c4b298c6b6434ff9b1122cc34c5a031b6df426bcaae6278b028965310c6195261a7f81ab86528b63c0140869f825a13e1837cc918066353d163594b788417b35d472af74de3cd87f3f2455dc379219ae1ba0c671d6cdf33b76522a8fb96157e0b933bd4f180),(0x56455d59125a4d355145d0113b839554a5d57516985916850c6,0x21d5e09814738336ab72d33b10944ac1835decb693a9632584ba684d26e045c3c1c10924e04a32b9b634458a0e651360db681b035b4099d8f602c07e074dc8e8b792640ed987d8145a7e88cbae4b10285be2c817686dbacb9634bc66ac27ae71dd051338fe838b098bb10c09240d7ee12075ed268a67621c429f5c82250248720a190c4),(0x1024b30a9530f01c30c60cc0860865cb41f09744274e2d31b6,0x12490922c767545f3ed7a4d252c5b63de6a4378855a31f24a6e88b01aeb1db6c3a23fa072630bb46354c3ec01996d8f0fb71de75e21d2ed61f3040df9cc1024c7a040f240a1c3558cca813aebcc966311730811c77d668cd981a25b63c53024c6ec7ae8a0baf43ec4bdaac6bdc0b7443ddd77ddcd0e577636044f558649ac8142f10ce159996b86388d0e9f4930ea721b0eaf04958487578042124d833d3bd82),(0x322aa500c5594e59596e486a8eb59a65435650d49680d55a0d6,0x21b78894af959f7c696d65e0f055bbb0dc3ff4e0f374dfc2c45f2052a617ce10eff2aba14cce56c25bd7d7a916bd1ea35ebb41ac952a7d0bb21ae83442985133d6f186d82d77a8d00d602bd0fb688134c952a217e2d1ed4ba7c3ec0a42f86baee74fc8349ceaa13133de3afa792de6e1bd47540af42ad9b1e485fb8686db902e06b62056a4e6e5ca557a2d5e70e4ad1891e3d6340612f021f00),(0x2cb0c714c1e51ee34b1ca3c53901cd54f0075ce0c529540f186,0x448bd6e31891f8f94b92b85120aafc2074d8ce3a4d77b710ae00ee23594c5cd9225d5c66219f520594c0a3117364aac2b27b0275a2c8bfadc638031f2974943c184e274e07325a485d8cd2740fae035da8bb7d26309f26446cd09a612214d3e1142f9a39eb1502bda762219f9206f2d10086bbcd95f27820a0e6c2249b2b61249d40580a58f965955c65dbc92721604d021f00),(0x50ca9a5cc49332384c2404113d27c80d531746104f34d256136,0x8a878d2a1b93392d729960c2fc92b15875bbe6f34070a01d348a717c54534261af58760a206b6dba29058119ddce12ee9842abc18db2ce84267e4cc08ce8c54964b19855bb2d154655781714bc540d584cc9a3a0c2664da2409b701a20023bad02ccd5001e680f8510509f08b4b8c48c267ceec55d0c5a86954b4fffb0ebbf70fef10ff289d3a37708d05b708d6fff443002),(0x8b0a596df34965948925865970079e45574e7555c97195660d6,0x48cfc6220664e7dba46221e437bec2c4b760f4b0529ff100a241a352443c54305ac42b8eb55f73380a86beea61ad3002f0302b77a88284a9290aa0144cd183d2c26bee6c1ad315df09c2158ac4efcf63fe9743d434aac295d185804d455e688913bf170744bc604c305de90bf323de8868a9e88298e1a29df71603cd644905a1b6dc761af7271792284dd3e4f229fe019e80),(0x99154001e30966b70931831a35734d51f9a94518c14ec85a116,0x2473fa24b18511cea22db096d39a8bae62d42b2a16d39a8c45b727d7048942aa3e40a5c668d53028c4541cd3085f8e1fcb3844083543439f665855bbe09e384839a8226bef50d2a94ccdc25fb351ac7d506db661c2b65c213b266099b1d9ad798cd08ef189f5f359a54b6c56fc9f966236889e79870a53fe01c4b29b27f22d6c9a0712e98288992311507caaf509778e1f101f91c35f93f2a8044),(0x5d924041e71032024935b3295ef2609c619964e36024854f126,0x349168fb86100c899f9226f921224b7b929770c6352201a8b186176adafdd65d16c478d6e678d20896cdfdab8f2f4ef294c2ae43985bc8452477e6e27082b99e3a9295b37dc2c8f5660199d8f6a2c06fcc6cf04c02c8e0a5c70a25dad001164779c1354b02804b68a87140c17140e5d92db2ba3cbb082f4d0a867716021dbe2e0763412b23393b0131323edc68cf1758f5301e48b5b86),(0xbaa4b5a8816ade3dadfb80eb2381e32406061cd3175,0xc9c7944aa307247e512d9e1fb5c582a398b220bd510e180f2439dc34b8fc7aff842be7d8060d0cd1819a126763d6680de59a3325a115b34c588b90581032511f85dfe7dc9444033e625e32334077acd1902805bdf8a516ff4445849013b51ba9c224cee78d48133b5e16f29ca9de504073792e3c22572fdcae41cdca548bcea8e68f6a320a62043d80),(0x6152673104b041039330026234cc14a102554b6b233087a6136,0x158374b30102c66812092a4d20922ac6755e8bd878f829814893a57533620a6e88b113a5f26b6ee75613a6db1e0862558d6c589db1b382e6de9d50baf26b9450aa8a06d228bd4627c432d21bce4a6e9612db0f9695b63c591c779f1ce9ab1935838126378e0439e27cebbff966ec9bded2c022f0ee35772f5396028e63138b6ab7530b077a9d98bc395428fef53b35532a8a5bd40850966b551a02762db09b65e28818f2cd5f5d),(0x52ae10ba4a684aa0c5a93d063000e039cec0310c195,0x1268f6da039978d1a04ea2188b5a4ed8eca892630a641a9fca495d141a9d492b46bc6c9028d7117240b1df30adb1ecc0ab19d5985263c60732ec09eb0106afb2807478d0210906af34fd3a8357cad80829a8c087d8cc0bc54606d2a342bbfe23124d19810bb9ea2343b56b09188f16fd583b4b180e36b2c4ea4d62d63c88ba4a59b3003e04),(0x81831376040040c40741094d16269e3912c530f50840820c156,0x220be052b33aa566340b72ba285df8cac7a8c1acc2052a190bb36a730fb02c05c9da1ac1a036c27d27636977312f973b9a27c8349ce02b622e026481b6b9926406bd4a330fb80b8eedc569d2a198685b4c72149b1d1637b877dcd9816bd0e4717ffbe814756ab1be86a16ca818871d05396309cc98604621dc3620fbf2c6120fbfa88b0163b62c2b6c791650d58d83424c661815dff20c4),(0x2a68c13329910012606253874614507c98f40518cd283cd8f1e60a0c0c7,0x140bbdf428f1b478213176166d4af503342492626ed028a3f066e128ac9df944aa307f038da9133306b6819e3e8166306c993c508c27d45d488d9bb602d262ede97cae78c04622e645672dec5cc659e8468c33cc8d8abadda311f452925666760522debe31273790bd71331aaf02879b86db58b07e81f18d2f65a191133de34503d46ca07b2d340a54c2d04a87dd8b52da414c),(0x96548d33126056e32741000d91074841250d5a418d2a2590146,0x1263388f139825a8e9783190d0af0cf2de71427cc9fccc9c099c0c2e01931b45954d27e4cea7030ade639ee4c92179981b350a51cff3c959bb94545c9ae11205c7cce55b4a89df876bd02408c47d2458e2440e040e1cf700c18dc3dee58e2ac9aeec498f030efdbd7259f7fb02656790275c159f529ed935dc859ede36f04ea41e279854a985e1c3d0d8f8c9323792184e1b5d66d7c937929173d6e6be91cb2a8e58d8fcb184),(0x4327c924940025525254fceeb8104d64a295a9144af5628d136,0x121172a30b04fe051c772f10c2790ff41071dc06da91285ba90687fa9337643fc35dc96385588438db0e2bc0ccdb6cd08502b766842b258246458bad83fa12eb7604c86bcec88e7ac466c629e26454bd56c42c34c372183ed1d0ada30a0477b6b24c6c97089db6d140896e8a0448c53da64e9908bc86bb264501c847e872d54ac751d373200d139926371c4789c186296e3abfa6e30d3a823d8c09821c0),(0x65c255868955849499410809515262655420cc9018590656106,0x523262e71032ede1a63ba24dac811b34035849998c5e0ccbe4ba7cccd60c1a165dbc5a1a62d6a366bd96b989bc05d8dd118854606d22111f584b04ab580882f8dfec98bac40c98f8018dd11827521677fee2c049b62631036db081ccb02ff6d27ee26ed220e22e92e782816a27229d89b92d735c8b211f10b23e4d21c4f6d6281638110b0d32eb958824b1c75339d82240b06cecb62d45eb100e),(0x79c78c5d7014854318897718a4f3d85e33cf3d73cb40b5e3126,0xaf49a0aae95282af989ba5ea8a3ebd128d0ae40ee46d95d5536c5693810b76679c95999b25c5026660d3e198a16cae4acc956b477234fcf4ebd34d9a8177209eb053f3b42638e8c67c94ba763d97220e540f659f9954fb117f0bbb65118f13bd2d40b3c6ec91becb9eb1440cf9f974bda644c255e1113263e4ec14cef0544885f8202c24ba7ca91ab062a8150b10f806a0d81127e7a9f370d48935023134da),(0x4084e534c5d51c030802096a2ce10338b21380a4d03cc4ce1a6,0xb79826b3a070c68da84809c7f3966a5bcdfa9461928d199e6321198361bc522d8df6c801f4da376863164eab360ffc153a918244bd40b6f612b9b00188bc6091291e49003c8d89dbc6d0c4b237a891310318896cce510a3f78cffbd509097985d428a483f9a8f64ed5a9b173bb7b24cf5bf42a01897c02bd8bb0ab1b1673f27b12ec4cfc9edf4f7349edd3f4e31a0a621f4c859365cdd2c049a3d81b010530557f440999c993f42),(0x89e14e34c5c36c53905ce2ca30400724b42a3d32d80046481a6,0x189b4a32c3f15aeb02a7463efd0fa79137351a5afe41b1aa20601662873361257112e3f10242ca5e6685615fa1991876b3c68f7a368d86c6273f4c62c99d0817a2e0709f96e9f3dd1796e9af68a4a4ac6dbc72c2550dcf8cf392be24ef7b0889873fc569d15c2908d70f7ea5d596bff9215ae4c679b2b21f8621dea8601257096c3c9350ca5971fa9652cb8fe70ed03a992b4ea77b63cdb7eba3f9d635970e76a176),(0x3117216931eb95f1dc2c40075414cc0153051591541403dc186,0x905806446bf99b9805344418fe6e4225c32c5e187b1b5062d623e85858fd898e18db2bab37d947194e8c4709fe4227c6efc320072617de05b28c413732eef0d9ca5aa1a51ed54d1d971fbbcdb92bf9e3def3a9216f4312947458049a3f40262ac550c1b5019c3804d73a04d737e801827c99e698fe7ad8246a214ff2206e401fe50b3bcba2a0346aa1b21a0342bf503a15a1ac8c7b3d10f069998ef3833d65),(0x48f2967535060941d22e99861930930c01930050e121994c1b6,0x5bffc2ae9352245f7787bf891fbcf40db63c00e73266f118855d4a127f5d6b0f09ca5df9bc637156f56359d95bb585654ea0479b8ab39e98b220a147806fd0b965360e066c34fc4311abab43a9c5e118852bd7a222f6115770db0866b86876fbc1c556b61dbb0d5630032aaaec04e2ea9c4c550a079e8945e9312b7a670faaf0dcf55cd0dc905a611b6a6311abde213be027c89aa7c380a57c624ec297c4ac5bbe4317c32c5b155c),(0x28924d2522055c719b79f6c764e3292d138f25308538e0051a6,0xf95ae41608c4bc0b8500353b2663bcfa6e44ce95e04d0da5bb9c4a4293404d6124c6a66a552c5a366191f610e770da490daa30edf10f085cc9ec44ac26cd556d809f026cd7c471f8a31f531d57c76116b70d239f0cc0aa3062a1fcd215adb7f000a2d74f2019e84dd0e8be28d695518a7fc08450d150f9692a14cbe0d850b96efccb732ab10c6ffa9ce64ca985fbf08d5e82dd2b9b701f10f085aee3465c01f846)]
private def cells4 : Array (Nat × Nat) := #[(0x2a400a4000b1616024a26044c2e4497041e4dd4b1f5,0x140384e709101f14b3fd028f4f9a6869e6afd2386092a8b5c8b7e01babb9aab4f7363a8ee2345a3c4e55ede863abe469aa3a5ed16d328c5a7cce55fdf161daf8224623f1b8ac604f4ae215638d850362033ee34c700c8975463a5f56ade64d69e76dbcf1a1e1498c789caad644ecbe5511b557e55d966e03eec6b8b940374b091b17c112dfff2f63bce55291887b6e0815630cdb7044afd58c031ce12eb6895bf20),(0x3df4941c75db3891d57579402c62e84c630b5ca2095831d41b6,0x22064d6505090bfd86decaa206225f2f6e15578c95bfe17c603efdd668153f759a401e507f17a5c8b78d6fdc7e8709de00ab09aef068285343b9320c783c9f2c457c783c9a19d07b4c07dc0a1fb8cd248143855fe10f0f589098a203f8ee669a1de392eaaef11337248147e01bdd2116e175fe5a85cdd95fda64ed255b8c8980fbe32bfb136177f5875fa1dc0a0c86ba098140a677cb18487dac1ea58d04eb77ecb26c0a0cb5e2157f586e7),(0xcac40cb2d51cb2d130b1c761875421c54e39120c22120e186,0x29d0f1a2070d1dc2225e8118fe4ec295fe2aee4d3ad1c686539ea9308773fb86195e00a871d1f0729b212ce56d8dbebd5d91d818275dc2598d70c66d729efe71a523c7851b47a1133afe248f41ea249e06ae49036073a6edb13570a4f4a30995156f2d856d3f7f77ecad3246f3133388c94c4cce23bd33fbb889337bf42cdc76fcd205c1bffbb4e10fc522470bc18c63d9b86c374d5268f7d9040f),(0x2802044225515a249928835a4106d8644887b0b40852640f166,0x4ea19aac57b21d6632e4ad70dc8d4b3c3b6215fec0a017dc4d1dfa10cefcc9bfd9c6b93bcdb86bf10774b302985ff10a7088f36320b86b1684d990bd5e6b102150f4c6f3dff083f5431a956196b9cb6dc1ea458f9b0481b5344bc0d5b4809ba021360bc5c041cb24ef9ae081b5306f06b07b5b09b5048da1b4583ebf9a18ae0fbf2ed192805d1b47db2c943ba8ed94aa4eea311c273b4245df6c1a1385f3b043d84),(0x5cf292b0f18c2ba4dc3a331b34e3946501d200b0c041c546176,0x2ff6d1940da0c742ad4143d96b170d89ba830b60b87fb243cdc6514efaee749cc1622e61031dde449fddcce53d6143e051680530ced10b720b0bbe6d6dc33c02be87c3850797e40dfae670108677337e8f7faf2ff6227339e99d25879b86bfd9836c45fecc0d62232ff49284152a05b8bfb8ec283cabb68b49bb13a41661d571dccb302759495808f1b302f177b5023aaf36a8f186420f891ba0924acea53a0ab58c),(0x4c5870e8039c361c387007c2101a344ad0c2448d18243081225043197,0x40b2322fd61dce8d0bbd2184a02d6ae613a2aee711ad7de7576337c0b0b4782895633bd72a98608607b61b9562db61f98c085fb9c46866b9c46ea6c20798c9ef00dc5ae433a937738fe1970ed628b93e207b206e574d23723e23738efa5d0094aa0e17bc934913b677d3c2935ecd902ca631dec1f49975e207a4c5eb33aeea75dbd96b970d088f263f5fee5fd011332032732a8e5c4d879fbfd8049ccabb897f),(0x71084a7d178d7d039a15c7cc66a0c61e75140045491c73cb196,0x1cdb74866d86878687a110c14347c18db6ceb93ea975b1020c6816dbfa19bea86156f14085578b52ed898b1632ebbb4434fc981ab725ce826c65d6ca1a7e359ea550c0e5ef89738527cf0bb1201cbef12ef0e5fc041ed134fa0929bc52d0480f8eeff0741b43203ebbb425fc2ceead5eb21280c2d85980861786078559b56d8617f94db2cc30fc626db17ff13a70c6f90ee718378231baf50cab68b63b9d66b633984e99de959840b66fafd8e),(0x3d03003cc1c33106957993030822873cf2c620657df0e6f0186,0x36a7a5626043fff9a6ac762f4ac50f9b4225dac34ef68811e2fded8753b28192b47028177ba76b216055d6272160521f86c3872fe0424f049bd948b6f77356f6f4132a8a599de34c4085da3810dbd2041af481ecb76a446f268e88815afde6817b33eeddc6147a96204359e38124c74981773de94f6cc35bcca2a490d6f0d5fc3b2abf109f9d30d7f17300bb9b90f3703af068115d2f66016f5e99e5d3441b46a550957),(0x3054070c38151cd0080cbdcb3983c62ca18c0a908b2c60d31a6,0xc4988ca2875d3704473ce2a31423a73b3529d41a122480c8f021e7e4e655f65a981606dd90acf197f06c0a545a67cfbae8360604d1fd090dba044c09a206c252a2d16170ab2a9f223aee19e7e9938132731c85aea570ec6bc2c3bfcaa3b6a017a7f662da7329850f2730923086792810f2f77f445dcf2bb626e82d2732ab57c586d9c64c4da01ac2604c4536021fce3b9a1fbf21d0f3f90eab86),(0x8cf24e0001e780f1c8547406b9434620c30868f76045b6021a6,0x9e4980717a74341caad2ecc90bc38e9246c93dfd441fe9ba48582b8204511f557223be0b7806e7bb53673faab129ae90eaacc3b76fbd93a370dc02d9cf34687c1b22a82f65c01c36caf827b99384b073093ab298b982abf50df74cef05578a04157c4a9e0c2d83980ae41256120fbf2e080885fcb820220af9ec5881f924abd4c98837c8e2c04407c63b77dd0188178607855a7a2205fe5ceeed2204649de209e217e2b8b008da444b58),(0x2e010a81c2462b4c7d2a26054c9f30714a5262d01b5648a442e60e220e7,0xcd48fc33fffa99cccd9f5a90b3502b4584db80f20b840e57da9af3d2064cc4f3dda7d6db3b9e5360166062bbe2d00b11bfb68c076abd6e936382b14577f73516e55d896389e7a1dd1afbeca34573b9e3d07349a2dd8c8ed668c52f5b0515df02907f1c76e91e8a639c414b8c9212b5e8f0b14bf2f2c419c533cbd1486e97ed06a9b1f934b34c319e6c6a28ad32c18c185db6d219159f09bc5c745c35903896aa8671141428a67ab3b864b),(0x5e98954146900155606578936138d09e533a707d2bb4c5dc0f6,0x22dff2128088179013b68a378b7fa072a921642c027294cedbc8d87ff959430d3f769588c89fea738713d525b710a126917972a9652eef25cefcc0bfa90fb2016b74d16cfc095b511bc4c71623c511a20c045a7c520ddb31181f5c50c6af4531cd65c1a954182f359db1899fed685523e6fec0a311507336150ec56550365ade9a63bfb0617073b1a1e5ec576160e7635f9cd1f02acab7e7cdff9108f9dcf34b72c577c5a2d5c),(0x1441a3147cd35870110730131533f5533115589cc449417166,0x2b190ef64030ce707156017b5abf4830eed4adc55a3fa13136ee7d4b9a55a2d9af43cfcc4c336588a6d2d2d90631017325ec617c755d6dfb78ab036a62c88c47c87732ddcd11a0b393b1646eb6d04629e46b9189f85a151cd723138b6ab728a12df246910565ac5e7e88c00a1cee7166f03b5f0485115ff3e24de256137e356df145a0f8f47c4b7c5b3e1685473b9e260fd57634445cbe4cd01ce3ec8b7b82),(0x2c22ce34934b1cb2d21c264fa435c31cd0150dc4901e56541b6,0x13acf5bdf4416ef726f39f78a938d4fd118017b2014f9534677c8cc65c03dac5d64c4fc4a7c124cf1b69465fe42501196f40c8349ec809dbf56b06cd2c0bd658c258cc45d01544ee2ad1ea830170ff18879bcdb0e7fa83932943cfc9ce6a90381b9022465fc0d814a8b43badbfea91028118939ac96b036a4408cbf9599d9086f4ac757a87a7bf1c756a9c317f771ac45ffefa9867f4563efa2c2e550d2a45fbd023e5a5),(0x61d2dd7478d745b4913962ca1653c71c360c3003505164091b6,0x17ecfab95592d6fda4f9b955d207263f27c80cef78653af865bb667814fbf87ebc4df359020c7086070fd850781c7de9fe1c1f1366c63562a241e19083f4e99f37841efece82e36ff484f62c87cce0a7cde12efb9736d0fc6ba969efa0d902a17d06134f60509b77a21aafd91d4704878eaf8893a3a5e636ae018391ade6dc76cc40fdbceff890b9edd370ca74a9c3db4138bd1237414c35624ed2a39aefc5fd9a1c54309d20e0efdc466809a1b803ac),(0x31c07e21a05440a4116974140198196cf4210cc5070cb1c7196,0x143b703580f6590d82441d07ff119f9f5f9a82e384ab95531e5612be42896ccf2adf622ee912940f65869cc64ee4c7e4156035d409861500dd262e033bde193242a4408c3278bdb3f34536b47553f31ede986c24782131c760b83033e6e55dd897bcfafed67cdf03064c7c9b555e9b9def29b00b153ecb9eb098118cf905d8087d81402d761b5e176431241e272eb91e2f82accb9cf5b5e358359c6487dc94b8c83538a4ec883954a),(0x7c944821155800d5ab24d60634900d6a34128d5690fad1901c6,0x2205e0520b742a7d3ad5e105e23be0db7b21112fa5b551a3f5f9ab176f20964d5a2ef8e595472c807c809df280c16fa3367e9fb214dece7fc1ec86cfb39f9249ec4add130f27b702d8ecfd3bbc24de7ebc809da2e8c14e425015c90dba580829ca06c0414edb47621daf0d0a22be2b69d067bec682569b7dd144f0134db8e95ba4e020fc246e822d07c72ad35fd8f1da1ff43f3d147e92c05513b3f36b4761d5848f9acf5835cfa3b2c453e7d7e6b3d73e6e4d3c691905d8087d8f13b2dc),(0x74fb53a4f9485140ce3cb60d015bde14e3935579d3861698136,0x13a8118bf155738b53f3ec28c63806e774415d94fa382fb0d3f20d5c1b0d4f0cdf84835c57c62253bb48d732840ae44e2db01e93bfe23dfa7c89e75ae5c342af4fc03aab84836bb806e475aa3decdaaff933a0801bfc03253e8a45e01b83fffaa8c0373d327cffeb7b17f13afa0f1ec89c8181928876260d3f586d1e8a45a218ad81538c7ca406fb7d9fe82c4da49ca03a2d900f8adedd9019ebfa0825334d0f6ecb4b1),(0x24b0d32cd0103074241cb90d24c0102cd1d420c21650b1d8196,0xf55c15622361f9f2666861d1a363e5b70503ed2184a0341e09fdf59266f44405dfa111e30be44cd5ccbaf933ea88ebb44288ef8c700ddfafac55fc3a345afd3a6adb0fc62d56efdea7c50cd7e999e79a3b537f7cd99333cced48927f358204493ef64ce821937a730bff1c8d123f289ae81e75c01c3642c5e283f12640a812483462adb56e2bfc15cc9b0fef5c9ab0fff9da976b400186980),(0xe170b0c040c1cc1cc1c75071a6,0x1103e142da98c4a0ff10ed7217f003fcc469c44bf892c6056388d24e0a04805ff1087f10313e6d4c80bc711b13623cc998ea3f1354757c9a0d5c03de7558d87eaad572362fe8ae31b1fe68c)]
private def cells : Array (Array (Nat × Nat)) := #[cells0,cells1,cells2,cells3,cells4]
def core (i : Nat) : Facts := (K4ParityCodec.readAnchor (K4Lits.atPage anchors (i/16)) (K4Lits.tail (K4Lits.atPage cells i))).map K4Packet.lit
private def cuts : Nat → List K4Cuts.Trace
  | 0 => [⟨[⟨4,0,1,1,1⟩,⟨4,1,1,1,3⟩,⟨5,0,1,1,1⟩,⟨3,13,2,1,1⟩,⟨12,2,1,1,1⟩,⟨15,11,2,1,1⟩,⟨15,14,3,1,1⟩,⟨16,17,1,1,1⟩],18⟩]
  | _ => []
def proof (i : Nat) : Cert :=
  let key := K4Lits.key (K4Lits.atPage cells i)
  if key<8000 then .ray (K4ParityCodec.decodeGeo K4ParityPacket.bank lookup key (core i)) else .cut (cuts (key-8000))
def test (i : Nat) := valid K4ParityPacket.bank (core i) (proof i)
end K4ParityPacket.B4
end
section
namespace K4ParityPacket.B4
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem packet0 : K4Pages.Verified test 0 192 := by
  apply K4Pages.halves <;> apply K4Pages.halves <;> apply K4Pages.check <;> decide +kernel
end K4ParityPacket.B4
end

section
namespace K4ParityPacket.B4
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem packet1 : K4Pages.Verified test 192 384 := by
  apply K4Pages.halves <;> apply K4Pages.halves <;> apply K4Pages.check <;> decide +kernel
end K4ParityPacket.B4
end

section
namespace K4ParityPacket.B4
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem packet2 : K4Pages.Verified test 384 576 := by
  apply K4Pages.halves <;> apply K4Pages.halves <;> apply K4Pages.check <;> decide +kernel
end K4ParityPacket.B4
end

section
namespace K4ParityPacket.B4
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem packet3 : K4Pages.Verified test 576 768 := by
  apply K4Pages.halves <;> apply K4Pages.halves <;> apply K4Pages.check <;> decide +kernel
end K4ParityPacket.B4
end

section
namespace K4ParityPacket.B4
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem packet4 : K4Pages.Verified test 768 960 := by
  apply K4Pages.halves <;> apply K4Pages.halves <;> apply K4Pages.check <;> decide +kernel
end K4ParityPacket.B4
end

section
namespace K4ParityPacket.B4
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem packet5 : K4Pages.Verified test 960 1152 := by
  apply K4Pages.halves <;> apply K4Pages.halves <;> apply K4Pages.check <;> decide +kernel
end K4ParityPacket.B4
end

section
namespace K4ParityPacket.B4
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem packet6 : K4Pages.Verified test 1152 1344 := by
  apply K4Pages.halves <;> apply K4Pages.halves <;> apply K4Pages.check <;> decide +kernel
end K4ParityPacket.B4
end

section
namespace K4ParityPacket.B4
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem packet7 : K4Pages.Verified test 1344 1536 := by
  apply K4Pages.halves <;> apply K4Pages.halves <;> apply K4Pages.check <;> decide +kernel
end K4ParityPacket.B4
end

section
namespace K4ParityPacket.B4
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem packet8 : K4Pages.Verified test 1536 1728 := by
  apply K4Pages.halves <;> apply K4Pages.halves <;> apply K4Pages.check <;> decide +kernel
end K4ParityPacket.B4
end

section
namespace K4ParityPacket.B4
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem packet9 : K4Pages.Verified test 1728 1920 := by
  apply K4Pages.halves <;> apply K4Pages.halves <;> apply K4Pages.check <;> decide +kernel
end K4ParityPacket.B4
end

section
namespace K4ParityPacket.B4
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem packet10 : K4Pages.Verified test 1920 2112 := by
  apply K4Pages.halves <;> apply K4Pages.halves <;> apply K4Pages.check <;> decide +kernel
end K4ParityPacket.B4
end

section
namespace K4ParityPacket.B4
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem packet11 : K4Pages.Verified test 2112 2304 := by
  apply K4Pages.halves <;> apply K4Pages.halves <;> apply K4Pages.check <;> decide +kernel
end K4ParityPacket.B4
end

section
namespace K4ParityPacket.B4
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem packet12 : K4Pages.Verified test 2304 2496 := by
  apply K4Pages.halves <;> apply K4Pages.halves <;> apply K4Pages.check <;> decide +kernel
end K4ParityPacket.B4
end

section
namespace K4ParityPacket.B4
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem packet13 : K4Pages.Verified test 2496 2688 := by
  apply K4Pages.halves <;> apply K4Pages.halves <;> apply K4Pages.check <;> decide +kernel
end K4ParityPacket.B4
end

section
namespace K4ParityPacket.B4
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem packet14 : K4Pages.Verified test 2688 2880 := by
  apply K4Pages.halves <;> apply K4Pages.halves <;> apply K4Pages.check <;> decide +kernel
end K4ParityPacket.B4
end

section
namespace K4ParityPacket.B4
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem packet15 : K4Pages.Verified test 2880 3072 := by
  apply K4Pages.halves <;> apply K4Pages.halves <;> apply K4Pages.check <;> decide +kernel
end K4ParityPacket.B4
end

section
namespace K4ParityPacket.B4
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem packet16 : K4Pages.Verified test 3072 3264 := by
  apply K4Pages.halves <;> apply K4Pages.halves <;> apply K4Pages.check <;> decide +kernel
end K4ParityPacket.B4
end

section
namespace K4ParityPacket.B4
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem packet17 : K4Pages.Verified test 3264 3456 := by
  apply K4Pages.halves <;> apply K4Pages.halves <;> apply K4Pages.check <;> decide +kernel
end K4ParityPacket.B4
end

section
namespace K4ParityPacket.B4
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem packet18 : K4Pages.Verified test 3456 3648 := by
  apply K4Pages.halves <;> apply K4Pages.halves <;> apply K4Pages.check <;> decide +kernel
end K4ParityPacket.B4
end

section
namespace K4ParityPacket.B4
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem packet19 : K4Pages.Verified test 3648 3840 := by
  apply K4Pages.halves <;> apply K4Pages.halves <;> apply K4Pages.check <;> decide +kernel
end K4ParityPacket.B4
end

section
namespace K4ParityPacket.B4
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem packet20 : K4Pages.Verified test 3840 4032 := by
  apply K4Pages.halves <;> apply K4Pages.halves <;> apply K4Pages.check <;> decide +kernel
end K4ParityPacket.B4
end

section
namespace K4ParityPacket.B4
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem packet21 : K4Pages.Verified test 4032 4224 := by
  apply K4Pages.halves <;> apply K4Pages.halves <;> apply K4Pages.check <;> decide +kernel
end K4ParityPacket.B4
end

section
namespace K4ParityPacket.B4
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem packet22 : K4Pages.Verified test 4224 4416 := by
  apply K4Pages.halves <;> apply K4Pages.halves <;> apply K4Pages.check <;> decide +kernel
end K4ParityPacket.B4
end

section
namespace K4ParityPacket.B4
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem packet23 : K4Pages.Verified test 4416 4608 := by
  apply K4Pages.halves <;> apply K4Pages.halves <;> apply K4Pages.check <;> decide +kernel
end K4ParityPacket.B4
end

section
namespace K4ParityPacket.B4
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem packet24 : K4Pages.Verified test 4608 4720 := by
  apply K4Pages.halves <;> apply K4Pages.halves <;> apply K4Pages.check <;> decide +kernel
end K4ParityPacket.B4
end

section
namespace K4ParityPacket.B4
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem complete : K4Pages.Verified test 0 4720 := (K4Pages.join (K4Pages.join (K4Pages.join (K4Pages.join packet0 (K4Pages.join packet1 packet2)) (K4Pages.join packet3 (K4Pages.join packet4 packet5))) (K4Pages.join (K4Pages.join packet6 (K4Pages.join packet7 packet8)) (K4Pages.join packet9 (K4Pages.join packet10 packet11)))) (K4Pages.join (K4Pages.join (K4Pages.join packet12 (K4Pages.join packet13 packet14)) (K4Pages.join packet15 (K4Pages.join packet16 packet17))) (K4Pages.join (K4Pages.join packet18 (K4Pages.join packet19 packet20)) (K4Pages.join (K4Pages.join packet21 packet22) (K4Pages.join packet23 packet24)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem allTests (i : Nat) (hi : i<4720) : test i=true := complete i (Nat.zero_le _) hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem allImpossible {x : K4Linear.V} (nn : x.nn) (i : Nat) (hi : i<4720) :
    ¬ K4Guard.agree (fun j => (K4ParityPacket.bank j).value x) (core i) :=
  K4Core.sound nn (allTests i hi)
end K4ParityPacket.B4
end
end

section
namespace K4TapeCodec

private def offset (base v : Nat) : Nat :=
  if v%2=0 then base+v/2 else base-(v/2+1)

private def lastClause : Nat → Nat → Nat → Nat
  | 0, _, fallback => fallback
  | len+1, tape, fallback =>
    if tape%2=1 then (tape%16384)/2 else lastClause len (tape >>> 14) fallback

/-- A copy uses completed tokens within this row. Tokens are stored newest first. -/
def read (header common : Nat → Nat) (base : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat → List Nat
  | 0, _, acc, count, _, _, _ => (K4Wire.words 14 count acc).reverse
  | left+1, bits, acc, count, last, next, widths =>
    let h := header bits
    let tag := h%16
    let k := (widths >>> (4*tag))%16
    let body := bits >>> (h/16)
    let x := body%2^k
    let rest := body >>> k
    if 9≤ tag && tag≤11 then
      let d := if tag=9 then 5 else if tag=10 then 8 else 9
      let dist := x%2^d+1
      let len := (x >>> d)+3
      let copy := (acc >>> (14*(dist-len)))%2^(14*len)
      read header common base left rest ((acc <<< (14*len))+copy) (count+len)
        (lastClause len copy last) next widths
    else
      let v := match tag with
        | 0 => 0
        | 1 | 2 => common x
        | 3 => x
        | 4 | 14 => 2*offset last x+1
        | 5 | 15 => 2*offset base x+1
        | 6 | 7 => 2*offset next x+1
        | 8 => 2*x
        | 12 => (acc >>> (14*x))%16384
        | _ => acc%16384
      let odd := v%2=1
      let id := v/2
      read header common base left rest ((acc <<< 14)+v) (count+1)
        (if odd then id else last) (if odd then max next (id+1) else next) widths

end K4TapeCodec
end

section
open K4Guard K4Linear K4Atlas K4Core K4Packet.FourCover
namespace K4ParityPacket.B4
private def models0 : Array Nat := #[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]
private def models1 : Array Nat := #[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x7465d55620b19c3a59ba030645049c9d07201450794d5c9a7ad246774e4becc7a320fbab0d84f1b7c15a2f1be519aaa8594da08ce6eea916338b4baa0340176ddac0ab46b7c2823046828c8108a080e0b392c6794d5619973a867106671b19e4c8198fca31f528b55aca884f86325858ce1d2e37fba321f9463ee267808208064646464e7568040156788a778d10c0a321c6466c889e96fb3000f3ed41e8047c7004b0632333212a1801c01481f0638000001447f27968000,0x1d00043596f1a0000f331013d5be73de86465e41ea303102dfc0b7d04cb83848062,0x7465d594ec08ce662ecd67a4507e97674df46053d169a864e4e773558888ad07dc45653b1ba53c2c504d57b7edf3fbfee8c4efbb262d76b2e4fafdf41dd6b00bc08ce1919192c2c447058325886a1ce4048e0fe5d888bfa3ca0ca6a6101767b8d219da233b88d9acf5131bfbbdff63233ceefe4e71ca35c0fd9b85ffcbb0c8c8cf0073068c27567bc680776a96219dbf9a30b6b8377c00e5c88f0cbd15ef9464d141dc1f20009e19c0e5a801ce6fcb4711c8e5db9404395a073,0x74567517f724b4ddc0322440344014f1f7a7905b9746026c7ddbe3cee3c541accc9ff8384a0ba,0x7465d517f4bb26a7eff190a26a8b908613ae44b008d67a9f448e307e4fca72791e654339832d79f4d9747952f800638600c9,0x3a2b3a8bfadf877404e05b708cc117ede37ea36071b1aac1b3de40315d18ac5f0229b81d3f2d440790674b0a48ed10cfcaa801c0255825b0310235c0c6b68c2005379aea814643dc8cf28c923c67b500005629cb341320ef4c45b97eb9fa27cee3c5e0916b00d6f5c7e328c78d00d3,0x7465d48f32a81da08670cb5eea28bfa5d9d32918141291eab2d1768f68fda53824e3e0e83bb61f824c60046fe8ee37c278af6821919aa3ddf77ca02e80fc9e00276fc008e043cf74d84b07eb8588fc64af68219c4e81d38413216b18005da86a9953f8be102,0x745674e9178145e6a8774f219b9550caffc83ad60008cf5d801a181fd1993c2d230002ca38d1dcabfa3233c56c00efde3d4f29e6c577e8006d8032b48542ed90fd824919df58ac00e0d607e32144000468ee00394663e061076b31f8d2124,0x1d197545fd2ec12c1b1032d3fb4a701d373543b8e402d3825f80023838151,0x7456745903800000008801b20dc1a2839aa5eeb2b00383bbf402d3125461511e5f846158,0x3a32ea479950ce81dc196bc8a0fd2ece99730c0a0948f54168bb47b45c3fb4a7049c7c91741dda8fd6408c6fe8ccf61ddc03128f2ec6a81466386e169,0x3a2b3a74bcc0faa283db6195cf20337f64005451bfa333d87709200f2fe86a93f0f683c1125781adebf852178,0x75ad10e7500f21948481525de8c9a171a86c084be0b1042f82fbab3a87b6039b60b6dc91741c423820c088e08ae19bd19a231aaa889ecec6752b1114784860f6605008e39580164784a209cde8c8cc6a2f4d886752b11ed6091aee8a0ff6400ecc6c90703f070004239eb8b7f057b8d4182,0x1d1521d3b6e8790b207f140022002460053c61831a7605e8267f8de5e8016bedc37a0b9fc03233321641c6838381953fa386a1ac,0xe8cba97221d6e8650f23dce65d19037df8201c0,0x1d159d2e443add0f23dce658b1e0001129cb2d17ded11b46c1d1b47a7145e581e7d03a384c1c3,0xe8cba97221d4b7403dc837df81a1cc,0xe8ace97221c25add6c9ee01bee0f907117ded1989edf8321cf,0x1d19751dc43be4e6f4c70f2d153da350ce13d7208248a0eccfbab3a87b1ec1cdbdb036db922e838a5ecbffd018545fa38601d6,0x7456747710ef96cc2c81c0883d70b17e2848de98e1e5a2a7b27656d5b1420c1ff01e34136349aea49b079ed16b8920db3d9c004ec0f1a0fe0be38741e0,0x153148eba92265f919362f4911816c54a3233c882e7708018591c102e5780594ffba7643233d47497916c54ac44c820b2a7dc600cc91d25345b152cee107cef9b7d39c728d7011ab62399d748de0a9e01945e86467475ab627d00257cf946f29c0ec13e8fa3e39aac614f1803903e08e40f5f07031057ba38e41ed,0xa9854767491106b9a5b9dc00057600624c08fc00a0db3f0aa6373b4ec01358026ba6d09001c57238f7c0066c38c36209e341d1c005bc1c41c683838388621b,0xa9803287465d4910f28e433f2865d70cea55238de360e3f6fa2471834664d94efe84c418fcdf0cc76f720015ee519d3f860236,0xa98188ca1d159d2443c971703b637c00723409358026b40a2f2ddc7cfa29f058783e247]
private def models2 : Array Nat := #[0x1531f11e43aea3b8917a20237b1a9997b29ec33c495c00c745f18de53b83824e,0x54cfc4790ece8ee245e8be6f58cc8fb3ec66651c560d7b29edf830256,0x54c5c803aea8c44b5ba6ccb8bd968237df81e258,0x54c5cb83b3a2a25add3665c5ecb41776ccc4014c9c6838382c259,0x4475ad10e751dc01756fbeb0cee777413c579bf0be891c60d1991d6095ff051bca703a71c7f1ffaa06197a2bd72385225c,0x8c47454874e8ee0622eadf7e5151023608b5f31835a2b9f82e265,0x3764945f023c66ebf070700d6f53cdc0c04d8fa3c3832269,0x54947bfd8bab89eb57d47ff820272,0x68be01baff80e274,0x1519185f9425eba27ad406bf06bcd7826275,0x345f5c9baff80e27a,0xa8c2e91b84b0a0e0eba2791cd78382627a,0xd17df80827f,0xa8de1849eb92802ab623b096149d1d744f5afa146bcd783627f,0x1a4bd730d6f53cc8a33ca3b606dacf91af5a58e3487b6a80d79af01afe00b84c1cd784c284,0xab3af33402381028d,0xd1a5464097ae66d5ebf818290,0x546172520dcf4eba27814b5d2c6be851af35003830293,0xd1a408f4cd897ae66d5ebf818296,0x2a30b928fa010609e2df0137d744f33a6d74b1afa146bcd68cdb83a297,0x34949beb986b309f7a8d240f6d549c6bcd7fde35ff82e299,0xa928cd6006b67a29818cbc89207f4643d190e0e75d1744fb80d738fe20700384c29b,0xd1a5427c025eb991ebf8182a9,0x2a30b8094f61587dc37328fc3ec497c83f00956bb0a4f9827ad74b1afa146bcd780d4886b8522ac,0x69283ae61acbb81ea34af88f6d549c6bcd7fde35ff82e2b2,0xa9287574294fcc81e8921e3ff5d1754e0fcc6b960410a3c9c3f8342b4,0xe86a2d160509b6438fa6e40fcf7a1600382a2b8,0xe8aa29ef07c8004f05425040655b297e011d6dbc02b5828096e1c7d372656df4dd190ebd838e57edee80dae30015b07ffa81c1d9723091fb2b6f0038ce683800238962bf,0x378042dc,0x5474637015207c800045001b7819d0b36f0238322dc,0x378042e7,0x2a3ace864646641719e0000d5a51e5481a65d3651408e85b8342e7]
private def models3 : Array Nat := #[0x378042f3,0x151d165c8b246001f8838467a24a4316230441bbbc6d88d9aeceaba3204dfbed028301b7c1e7b6231bf6d5506506193193effcc56056c0096f80640bbe06ec679f23f800e28a1cbbe0434005cd190e323233218b1001c0700e84f81d3f838c62f3,0x1a3a7adc8697f178781231c,0xa8e9eb72125218b10de793058be80e000190ff82e31c,0x37804323,0x151d165fe40a888b6996f258c9c9ef282486f1b1c520c13c7beab803dc3dde16fff166c3eb1f84c323,0x1a688749f17a19f41a48c4e19a23f58ba9ec1c18b7b737df00380043f870a201919d9fdc3233cbc54007207ea7801f03e04540a032787432c,0x2a388d10e93ec5bd2cd0a42a82595bba92450808de456088ad5ab005d77a9b57b555e2abc6c1ed807ab00f56f2000172b21e57b28e0d907003f8122b8a2471ef80020a1516b036f62388c34a,0x37804360,0xa9a227c3a319170963dc8ab826417d82e68cbda9fc08881320f92c1461ee24316285e2df6ec86b854360,0x37804370,0x2a688749f0c612d327b81ca438fb67e9bba32f613dcf7f9520234681f25dee19193db901f61bc69800011a9048d5b0a8c284f39e9288b86a370,0x1a3a439b317abc5c67946231222a8b81e37f,0x15bc43a439b31eb4deb7123408509e075b3e03ad25110382a384,0x1d0d3510caa6e8db6bacf56e938f60e7d8c8bd6339bba33caa020ecc702319827c3a04f460e8e819ed5f856386,0x7454d443596e0652fc0fc1a18d423e0fcf7810b32f003838391,0x1d0d356545e6cdd49ae00718c2588f33767b278cc8e00021e7ff5ac3232b4515fb19e3be0a90d88ee47f1a424452131a28acdb4bcf2336a6070191fd1535001f888398,0x7454d515377ffd6d81fb007d70dc96643e2fb9022e42c37800325ddd02f2606438443af,0x7434d515351eaff8123bb,0x7454d517768ddf24b536ac5af6c56ffcc39914dc9a80e45b949eeaa8dada1ec9fc9a0338ea91c66678065e7db01ed7464d1e33da818849a0a7a011d65d977f8003e9b923d60163cceb0321d9d67e1e0994353f9556d7000c974e59a06238c23bb,0x3a1a6a47b94dc0ea32dbb6d171ffda0249604408ac47bc58a33f20e11f00cb7e4541641f0000c3a32f87a385a3d8,0xe8a9a9d2196c2dbf0b8145eaa64582195f05b60d55a191ee3e0fed53150be044000b28cf55728b7e453042b81880bb004fe092d6c41256f24f5d4fccc80bf03f3055deb20ca0d07031c5fff9fbd83d3cc819001a4115c8a0c406d9b60fc0036cdb07e90a512f65d84e67ff285db31c1c03125cd982e0fc00070000aa8a5f85ab3ff94a77f6401309801c6fd447c164183807c1e2792a3ec,0x743780641a,0x1d1535164c4722d7a86f0013f8f5b9037068b7e82e23e54a640dd81bb04c81553d5b97fa3d374d827bf4aff3622d82249bf18e3058a4b5b004f5a2a04b1019d74c5e7837068a02a40bf4aa9e85ab3fc1c9ab0222e12d57838a441a,0x3a1a6a47b94640ec16242c263957228cae64fef56c85c260190b94f83242d,0xe8a9a9d2e5067d8c36c45c7fe38005448a0e37744dac104dac7d30f44918ec5f2a5a3ff23b852432,0x1d0d21c38b80a43f,0x1d1521c3885903a46ffca445c730c18d0283d2376b16f4489666546c097580bab07febb1ef801b3d95e352b11ff41cfa0ce26c81f67d8ce66ce3372076ddb79005906007c7000642881dd091002941320001953f8b043f,0x7437806463,0x1d1521c3886322e12c7ba7c0a2afe9bdb29eecfd7f68bef419158a2003cfa074ef80a91a6e02c6f75811a6cc02088b4fe3d3ec60b8c8c7a7f864463,0x7437806469,0x1d1521c3886309643c7bbcf46ee4b741eac33a3e047f4cfdb767e9bb45f7a0ff4ddb77f952172ce7f5ea22c7b7c90f1f666ba2344521c82e8ff868469]
private def models4 : Array Nat := #[0x3a1b78b80846f,0xe8a90e6cc2c81ce4b435eb82e53e0c8c9667a87af4c76ba2358a4181d9d570caa6c07b844e3039a384a46f,0xd1068e92265dee9791d81c08fe942f83621e6a61be0fddd3b2e50b6b6613abb8c32334b7207054023831fd2801f86c474,0x688547491106a5b9dc006ef80fe835caf84329445453a50015b074243b81f5b2f8ae8799e000281c61871460fff774700386a48a,0x3443883780849b,0x688710a8e9220f10de8ae2eed8170b94d6e1b86f1b14408d2fcfac72ef8008800208288d8a692b5f7297bc085efe2cc800b3869ba6cb31356064096ba53926ae03659cfe55ecbb88649b,0x344388749162bc243d7a14599091434324446f24ae33fbb940211fc37868383c4b0,0x1a21c43a48b15e121ebd462cc8f8cb6325c46f24a27ac9880002f00f8af15834868d8fe2a7bc9044521f4ec3c6e930321f85a4ba,0x3443a1b78b80a4c1,0x1a21d151c4d9863004b2e24340eedae17ce9ed88e54b946a94ba0c9edf2618e34c3789e21788be2df6edaab8504c1,0x64b0d1dad2f80a4c9,0x12e4c5474870baad2f8cf15127ea0e0267a0c60d6ba94dc18ff8304c9,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]
private def models5 : Array Nat := #[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1d0d022eaab4882ebb112c434717f3b02ccd8fbab3a8278b7e0fdf53c1441eead1bede6a8083801096d663bff2010c3879c666238ca9a1a227867766054bcfb500dcf8010e23ba388c4ce,0x1d159d10c019b2dfbd729ea0f51800d33c0b7fbb0b7e77132e3bb8344e2,0x1d0d7a4ebfa3bad8b2d0681077b19d6c7573cec0735f2e4fa6cba3ad60211bef82258346ec90b39c728d777efd953ff008676ddb1d5ccb6b6711c1cc5f2e44799530670cb5e08fcd083ba388c4e8,0x1d159d45fd0229bb8322632f20a0029e3ef55c41b33a63eb9f8913e7741605f4c6b111382ffe3cb8464f9,0x3a0064cd86a835d4770bb6621b7bdec757341cd72c4f53e9ce3946bbbf7e3393fa4ff3c798be5c88f32a70c33865af047e6fa6cba0ef6c7862500,0xece8aa2fedcee83bc80032326c4015c1926ef5fc41b33f63eb9f8db89f3ba0b406b1711a2ffe0c99d384e503,0x3a1af49d7f4771be23dc12631f3cc0278af386b4c33c19c4ea8c08dcce8f6c51e0422730038384250a,0xe8ace9d20a2cf88bcd57b73c86498aaa6d7fdf5ac000256831aed57385a46000118d1dcabfa13d98cc76adaf64efd9b17e7bfce6c577edae01b6324c7f48402ecbb89ffc3092d8c1c09ff4881dac09a4e08f86b571ff8a4513,0xe86bad261dc6aa6cb825f8002381c51f,0x1d159d1640fc033c522c38ee354ee5892d8dee598e1e5f82e523,0x3a1af49d7f4771be23dd642f6379009e2bce1ad30ce275431c3c998ed8bfc0844e653cc783842528,0x745674e9051672c5141cd54373ca3b8ed57ad649f1c785e86003237f4772a84f660b5af6bd89231c3cbfa457c7b501349e3147c35984bff86452e]
private def models6 : Array Nat := #[0x7434873a8e21e432909796384715868e78de36058acfb38ac07158aede26f5b1113c57816ddf6c35dd0775a3fa4dd6f5ec26198d45e9b100675ac1279020e4ede80872ec3353790705b200119eb95ef49b896533,0x3a2a43a74710f2164edff1409907e6148c00a78f8c0a760dd4d1ab002f6133aeffa383e546,0x7435d4b910e1c43c8651ee84c8a864385337df82054d,0x1d159d2e4438710f23dd099157290e54d257922fbd0e1cc1f82c54d,0x1d0d752e4438710961e4878f779e37df81c54e,0x745674b910e1c42587921e3dde78df7f4de69257922fbd0e1cd98181f83454e,0x3a1aea438790ee43d4bd84cebb03723509e0eccc033ad60937135c1d59032137929f7c505253ac73d7f49b84c54f,0x3a2b3a438790ee43cbe85907b27fc5027c600a244999f10d50f66f6133aec0d829fb7ed1abe30832393dc202760dd4f811f8385a552,0xa983475d491531194ca2109831b1094fe2ba08526275b1610594f9367640195235dad1b6e7b7d39c728d77b604ad88ecdf6351e5eb833a3ad5b13e80279f27a5d90e9a5f3558e804740c87c2657b88c55a,0x54c2a3b3a4888336aa507e52345d06b95f09eb46e77935d3684800e2b81c7be003761c618ca484f8d29e2219fe000b7838834710dcf86856c,0xa98710ca1d750d1e448b3c09be5f51c8e5db42675d405aa3c097f830576,0x1530e21943b3a2a3c8912fa5c5ddb09326037df38e14694f12ccf82c579,0x2a61c43c875d49121ebd8d4cc92960a495ca4a4acbe1b49b82a57a,0x1530e21e43b3a4890f5e8cf4b3204ac560d252c15f82457a,0x54c5cac708eba868f2245a604df2fa5c4949c347211b4e133aee32d69e24bff83657a,0x54c5cac708ece8a8f2244be97125270dddb09326437df38e14694f12ccf83057a,0x17d0e86ba922df023285d07119fa56a278af31f4e71ca35ded812b8e28e13cf93d2e338c7f412fe0e6dc0ee3f2b85257a,0x17d0e8ace922174c5648fc02689885061469cb8d02769d81a6b62124630e2b958f5bdc790384657d,0x6fda2517cc47075cc35bd4f370024460fcd782a586,0x2a4a3dfebabab89eb57d07ff82058b,0x1a2f99f80a58c,0x546f0c2e09f1b097ae89e469635e6bf82258c,0x1a2fb9f80a58e,0x2a30ba46a12c289fa7c1d744f239af13d4f82658e,0xd17df808591,0x2a3081c968c998527875d13d6ac413d0a79f435643838591,0x1a025e01adea798690f6d549c6bcd7fde35fc1cd783059a,0xa8380659d,0x680690c93e25f46d5ebf81859e,0x15185c94831b7ddbeba279a49f5ae9635f428d79a8a52694b83059f,0x34834a5747a5925fc6d5ebf81a59f,0xa8c2e4ac410609e4df5d13d4493bb5d2c6be851af3514a4f6783459f]
private def models7 : Array Nat := #[0x34949bee386b7493ef51a44c58f6d549c6bcd7fde35ff82e5a1,0x15253ac29594e4d7629818a8660124d3f8a8e60e9f12cdf5d1744fbfe635372ff10a767c087b8445a1,0x34694ae154cc04bdc70aaa7ebf8185a4,0x2a30b8ac664b730bc122c9b07a0922c40fd7615827ad406be851af35e4822cd78465a5,0x1a4a7581dc70d65dc0f51a44c58f6d549c6bcd7fde35ff8305a8,0xa929d60faca53f4374609287ec475d1741c7fe635140cc19a30762383a5aa,0x141038065b2,0xe8a8ccb145ecadbff503b3a9e02289800dd003a38325b3,0x378045ba,0x151d3adc18dca448bf91724dbf09162ac0e042cdbd11fb82c5ba,0x378045be,0xa8e8cd4a0206f0c1de40c25d08b15607b922285b8285be,0x378045c6,0xa8e9d6165c8b246001118d4def08923044189f311d6f5b62066fb58ac62d30137ebb40a0f24dbe8f6d8cf06eb1fcaa81c8430664102ef8c426ed9496176d8c2a60191864f816f1962e0f779297060b3a0fe0638a21c2fd4f179cf89e5c6,0x69d61d40401a5f8105d8,0x2a75875010921bc60b98a066f97605ed1ca5570067c0b0b78cb103e120311f8405d9,0x378045e2,0x2a3a75859722d62583a460191919e0921bd8a020c13c7beab865533ec98a0647d8547dde855f8465e2,0xd3443a4f8bd2f7e8333652136b02238b907a872debf7025b1c8cf26f5be38385ea,0x2a388d10e93ec5bd2cd0a92a83248a10322bc8af5ab5ecdabdaaaf155cb60f6c13d5b0a4a6f8b5cac8b95a3b3eaec6a7386c03f86b73965c51422e3df0551620a1516b5ecdbc9b0387a5f1,0x378045f9,0x153444f874eb0c645c7b9157291b74d3b3f4cdd197b0fe8d42e34c0a0cdee6402de32c5f8445f9,0x37804600,0x2a68874eb13efec319171ee4ef948dba7ed9fabdc32337a0c680fcd35f2a34d26c4fb0de1bc4c000000019f92ac004284f1efb110bb868600,0x68e90e3acbebfb17a36f84907ca6cb25b61c5762382a60b,0x2b2d874871d65f5fda159f3f63893ab1accff00edf5ec0bd39c53b459bf31070001f844611,0x7434d4432825561eae82cad4f6697bac47a1362608cc824df832617,0x7454d443596e3979b2b11ce3e3623838382661e,0x3a1a6aa0b80a624,0x1d1535454ddfff6363ba9c763b9988d672b2c4702280b178ebe6045c8586f023cb325c9b50101d8cf848624,0x1d505b6580d43780e62c,0x74d45408c66145dd071e0cc05a89301c2b623ef960de1fe500d5850b2525e464b936392e381d8cf84862d]
private def models8 : Array Nat := #[0x7434d5414b123dfed0f9e65129cb6e12f81a637,0x3a2a6a758e9104e7868829345eaa335821f5ad6e50db36d98e08ec8313385ed52917d24b292084c08aa90167869170b00c1477fdb480aa0f2064c1da7d4fcb363fb9f0337aca19796fdb6d3f577023e15c8a8e5903e66dd08073fc0708db610027fa42944bdb02733fc647fb360ffa60e0e018920182e3fb9fe00238dc637,0x7437806647,0x1d153ac6a8085903b12579116450b88fd2ae249e4f898ec5fad91f836647,0x3a1a6aa0aac091eebd8679406381c64a,0x3a2a6a758e9104e77d90f668b2abaaf5ac729c41d98fd9000e5168ab859b8c76d15b8d6047eaa4059b457b591f09231d8be1b3f86264f,0x1d0d21c38b80a658,0x1d1521c38859118a7d237fe224cdc4b2a54d0283c9d9d8b7b7259995e3012ab2304d9414a422fcd36b22f4c26b65652a35f7e6db3915a63389f004d983399c38386a658,0x7437806661,0x7454870e23ac319171ee38c8abfa6496ecfd3768bef46f44fe46499a6024af23ec458ab0383846661,0x7437806664,0xe8a90e3ac3890f0c645c7bbcf46ea436c86e1b0ce8f91ba70fe9925fb3f4fda2fbd1bc4689ab676bf05f234c92bc8fb116c0d725956f4023864664,0x3a1b2db80866b,0x3a2a438eb21e5f42c81c13e34a4145c5091224cca9531a30b86f703629c63b4598bb004d6460990619e0198e2df1954cfbb92d0b2307c7b8583b8386466b,0xd10683808678,0x1a2151d24441a96e77291a2dbb5924c4ffa0d72be13d6249cf6552948a16ad92567d090ee07c1c570817c9be0034bca0e30c38a307e0e48b983866679,0x1a21c43a1b2db80c67f,0xd10e21d15244be83c432554d71776d7097b2564fe72f601ef92a66046030a4ad7c324a4981fbbde205fc599251cc071b1bc6cb323d692324a09a7d74a019e5018e49d9bda5e50a8e70b87a67f,0x1a21c43a48b150f5eb06f3324a476925719fdc32724b99a3f0de1b4bb83668a,0xd10e21d2458a87af68379992b6ada4ae2a59492fe60e2b069291dafc5783668c,0x1a20132263a1b2db80e68d,0x3443a2a4897d0c62644d172e24a44a699c61000f87fc67680003dae2f2a16647ac1b0a10b87ba37c1ddb5c2112c9593f9d5d823f0f19a3432a8595686434695f17178d010e7d9f683847df8dc2024ecded310bcb89268e,0x2fa0d4f2f8086a0,0x5f42a3a4885d2115658784323e002f6047e9f842831237b86940285cf74e0492b312ad09279743ec7703e9a5f15cca1768ef2be103657476238686a0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]
private def models9 : Array Nat := #[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]
private def models10 : Array Nat := #[0x3a1aea3232c0954dd24817e7adeb6bf86ab09e2dfd6ea7c68861902e4f94265a47741e1dbbc36a31f754db04f16fc00a3040a73a0c81566c39f6c0ad38014608d1cddd00504604d9c683feb0010a7d440873e5008d35740459b0f10917f08d763203e98099311655a1fbe4d0984f86425c6886019cd88092c17d00b7c023b976012cdc88c80a2673ab40200ab3c50e4d59c68861c3cc0cd8188b2449bd14d30f908ee8dc381d330e402532a2b4b92c6ad,0xe8ace81110d65bc681c2600374d2b005be1b5d229dc1341d00d736409cb31ef8004cba38406dc,0x1d0d97cea268658115e654507e9761919ea20b198cfd1574afb8c468c2103cd55b76d816e0bed77ab9d88618af83b11d6b3493ca6d22820e5d814734a2320a59b0e55d008a0f11c692110484c64104d97f7abca30db0f78e2189903f2ec0919a51049cc64679463d1e0869c6809d7e8caa0543e49db843e60eb4815e3e8e074db7a05438e86e5,0xe8acbe9de22fe93e66c57c9bba3a382070a,0x3a1aea268658159a45fd2ec3232bc5351b6bdfe32144d513a86d808430eae603d4faf21b51801d88ecfdf406cbc385c70e,0xe8ace8e6cfc8bfa4f99ab1dd070a5fba436c9edecb6ef0ddbf7c2bc3122006c4ca69d0d10a48d5d7c82e5540b6b82bbcd7540a030545f76d1b46cb2b272cc00bf540754d99bf20e39991072cff62388e717,0xe868380872f,0x3a2b3b1a323232a44e90aefd003a4207094cf8fb26000168f86f488642884d074e82923575da007ed07676e3858730,0x1d0d752997c56b80e742,0x1d1562380a742,0xe86d317565456a07011196bc8a0fd2ec323310584a47aa72aebb49b623f68e7e607620e85a5f848744,0x3a2b3a044e922839aa2cad88fe3800545ac7f79464f232ce4b83474b,0x1d0d97cea268658115e4240e50db064860a63f75c0eeb8ddfad6f0fe5d80470588ba6caf95d31e13c52eae566e4be2b86882513044304d962210c4c91f83e400002466cd841273293963c27881c07f161d1eb7811aa189d7e8caa05888f9276e10f981a70f5a40af1f024f6cc2e9b6f40adb2f8c2755,0x7456e8b97c24f9b0b34a93d67fa381a76b,0xebaf28cc0694cbe2bc56b81876d,0x76779461380e771,0xecbe6b2da33aac8c8ccc8237008d06d18547fd070a656b82a771,0x765f3596d1a75f30318dc1c48d0aaa962c7fd06787b3ee40f32a050d26583820afb83c779,0x1d0d751340468115a97c7c42887666c086468a31235669f4d922ea9b626c9b623c161cfcc0ae58000fc07c93b76151eb4b85a780,0x3a2b2a58380a78d,0x189835d44d0cb0265015c1602ba71d85052b8213383abdd84f16fc86122cc1a3220b5750c0c203083f2ec805f0794d536c0f5809eb2658d87761ffbedc52882011441e519839574a0584a20dc6046886030f52382be7a7856930974786c9126e02082fb2f845be0e6f8e97674db7a0504a46a45ea9c949b602acf14bae91855bf40621b29a5fc7c84775a5af878e078e,0x18985408ce8e6a5b9de35e400001ba695b0b0f3a19c76914ee09a0e9d00670f0939664e538f851f84a7a6,0x626750d1d1345680895e0a2c0acd4aa8603a6dbd02998b30d8ab83abe275fb88a9784c65f0be9cd036a32999c3d9806adf606c8c4bf3b878607ae,0x189a7454747367e9550d48a77166bbc232344e75308f6003b664e59aba7a37e5aa9c9860fc0fdbea2764380641d9307c801320e019d3c1c650386e7b7,0xc4cea3b29840889aad2c2895a12366a541c50d5c42ab30de63b7a0504a47aa72aebb49b1982c3fb65d0008f0d8569748c2af8349d7e893a769a64ba332495d9f1aa786e7cc,0xc4d3a3b3f8558e0960952131ee495f0afe969665b8247d7,0x62668c00220c04ea258742889a112d5b087666568488c8c178e58d1b34fbaa6d8a2ba321c09db81d47deb08188f5a59f20111eb4b85c7d8,0xc4cd188ec5980b80e7e7,0x190a23a1b2f9d6bf08048ace1fac569b17d2e52c68ab2077dd5c21b51bb01070548f83829461251f0707e46f002a78567e7,0x6598838087f5,0x349582f811e3375f89c67d1d73512b03a38267f6,0xa92977fae89ab55d5df4b173ff81e7fb]
private def models11 : Array Nat := #[0x1a2fae91baff80e7fb,0xad061765492f5d1356aad8d7c0d78227fb,0x1a2fae91baff80e7fe,0x2a3230bec92a4685a70705190eba26ad40adbd04f93000d783a7fe,0xd17df808806,0x155623093d725141cc3aba321319a17e9c496149c1d744d5aab6f8c8d783c806,0x3497ae6394ad8b917943966e8715d6079f035e3487b70e503b21c06bf8384680a,0x559d7a32085b810814,0x68d28f4025eb99b50383818817,0x2a30b92906a7075d13544996aad8d780d782881a,0x1a34811ea1d12f5ccdab9f81881c,0xa8c2e4a3e80418278b7c04df5d13544a1d5aab635f8c8d783281d,0xd2526fae6a702bb86d256c5c8a0a8472cdd0e2baea5e7b3135e3487b2c9ca49e32d3e789aff4c784c81f,0x2a4a2e95be0294fd4643ae8367820820,0xd1a51e9836904bd7336adc5f81a825,0xa8c2e0253de162a30db99c7043a8539f32bae89aa242ac98da25aab635ecc4d7844827,0x69283ae6df02bb8034b7162e1ecb2729278cb4f87026bf82e82d,0xa928ba39f4bad3393f321d75d8b382082f,0x7435168b0184da057b3e3eaa32c17f9ef42c015c4f82a832,0xe8aa29ef07c952013c178941652fc023adb78056b0310522c19f1f551995b7d36c1684d1d7b071cafdbdd2a46d71800ad83ffd40e0ec160cc6123f656de0070239a0a226043892836,0x3780484d,0x151d18dc04581b0306b11cac093fd8000d71f19522ed8280c53952f9000646788ba68c6b37ad25deb494ef9e9461b47d8c12356c4235697a6536f2231fb87484d,0x37804861,0x54759d7064664171774e8080356585f2a40b72e84591408e85b834861,0x37804869,0x151d165c0010445923010894e4eb1e6313d55ad1684d83982f6c41d2f4ca4587e04464a30da0a258800905c141784da4e5d8b22786a869,0x3474f445728c2c581a5f8381c879,0xa8e9e88a19dcc58a0b0982c5e007e0115011f82a87e,0x37804884,0x151d165f640a888b5b968c864489e8c9464ec648d701720223d2f43a1f41fe1fd3df840884,0x6f28e8da2f5c6ddf34641e76e57e71f8512f7ceb4b87d86580ee93174246a3482003cab11f1f84c88c,0xaf28e8da953340f61838cad103112a40008216ada6b053b6e76c47ec0a353c03eaa3368fe555c0dd5ec82491426136844ac12b1440e3df0004136f62387e899]
private def models12 : Array Nat := #[0x378048af,0xaf28da1d18cf981ded232010659a947d91309620850d8106184206849af841c7ca315b3158fc051b94622e9a23ae17e385a8af,0x378048bc,0x15e51d1b47a22828b4cae106061011af702318fd03c370d9a60000edbb6fdf2920bb0a8f12c549e73964bcf69194ae122c4c298385c8bc,0x3477940897aa52ff290f994ba2781c8c8,0xaab611de52627b5299f70002346741f07852700382c8cd,0x3a1a6a21954dd1b6d759eadd2799073edfb17ac08e6eebbe655011c7cfa071d3fca04f86388984f460f8e387996a24df8568d2,0x1d153510d65b8e5e6ca5f81f83431a847ca7f3dfa790b32f0038388da,0xe869aa3a65453146ea4d2656033ac0007020c13834f89ab1b0966623a3d21f011dbbeb5a28d363a19ec85486c0a80fa3cd17ef27679476d98478d23a37d8c8e6e7a9a54cd728c86ee71f8cf28075183ad1f2a5e96130c323f21f55e10021f8bc8de,0xe8a9aa3a453149bbffe72207a205a2cb1df1a2b6223b4ece0d30914100b2a031b47e040a0c0fdf94c30e66b1781a50110002963e52cf0b2bc6a5663fe4df1e7837cb000000a50fa3894904,0x7434d515351eaff81291f,0x7454d517747ab36ee925a9b67ca15bff23d79f3229b93503910a4f75546d6d0f613fc9a1e9cc0b2ea840be323df00cbcfb77d8f6b40c8f3a7cb51261dd4c24d053d0f226475976cfca478d31f4c67ad1cceb3fcc876740e042d32b8aab6b948efa664bd334101d8cf8c091f,0x1a868e91ee093182ac08f626175801c0888a990b58c1c45e303f170d0113f838931,0xd45474e91d111533322b91688341811feb20ca0d0703335ff0748528b801e1c7d93000a4e77302216519eb457f94114c305e2786693b,0x743780694b,0x3a2a6a8e85903916c3c2001e9d166215d9d4ed6c006e0d14c8821bc6e9f000f201154149e422999a0aacaeb000a60a2e86fdb3044d5819055f93c1b834520f4dbbaec14f80aa9e81f8399a8aac1f6580c50962a4e69578389c94b,0x1d0d3523c33ca40e61621f54ccb2ca45d3c2cfc1ca020e2b83295f,0x1d15353a546618186cea53822b42ffc7000a891487137bcbd90d661758000e1f58fa0ff0cf445196c5f407e029f23b85a969,0xe869aa3a425145610ccd10ca8c32830c98e57c7d74643f070c90c1e54d2be519747f15c5475b193a32881c0329469b2987c2dd8cf288179863060ed47bca952cd2184c32c2e50cd021c1f890973,0x3a2a6a8e85916695a52616054870ff8cfc83dbb904b603aad837fc0323bc9fc0887982030a46ffdfe5d11cb442d0a1395df4ca9d98629ac2ab6578d4b05841ff45fee0437cfa4b7907c974a0b92c12a8ff89c990,0x74378069a8,0x1d15354747a229a7099618c7e81d987835b34cd29650c566471bc6c06080046f81e5430cac768f2df12c02a4e580010549b2c12a66b4d53e47314e6b8709a8,0x7794378089b6,0xef28a9e822308a43dcf7f11a18c7e864c8ffa0ce8ff024164c0016af6132ab76efef0cab76c4171ead914868fc4b15204ad3eee6b85e9b6,0x1d0d43b4f8089c3,0x3a2bcbf5845903811995eb9c50cf110d33d88c818a300cb74eeadfc4681d2f6383a9c3,0x72869a8866570554991d91e8a959ea291c106e8b7c043053abf74ecbbb8eded83d008116c1794506e939360ec80f7ce7969eb7719c1074460aa40e005acf50381d6008ae80422666ef91b16a24df8929ca,0x39454d48352f2e7701eb26cb3d83f46863508f8e527ff457cc6428924a621800652fc0fc17bb810b32f04385a9de,0x1ca1a6a3b2b8ab8ba30c0e045b772074f610021f82a9eb,0x39454d47654b34d14bc30a5e16140ece21636eaa2358032a3003f3814ebe14431a304c80005ec1d7b4704c801406364f9de381330cca00006f04081d9db6aabdd7603badf501fbe04eebcbffa445104bb2ec00b5b0a30c060dffc8106f5878860e004ca29253cc4139a20c10a18383a2be6ced2d5492b40fa885f8e89f1,0x1ca6a1a3b2a968f6bb65b76d91e2ed6522ab6f7f72ee1bdf2d1ec3099a0039e8cde96044451966658bc5ee8c495cfa13c556ebda368da776d859d1861de152e112d6518a15c4f87ca17,0x729a8a8ecaa5a3347b7d8d1beefb825c04b19811b4604c06d8008e003de073147b11a18b11465b14d8f39b7c24521f45df85ca22]
private def models13 : Array Nat := #[0xe50d43b4f808a2c,0xe5151d4644cf62320628cc784cb6fe2343180ed8180bc771d9a629a91945fcc12ac47019d07d19f3e258a93ce72c979970930a68bc9ca8383860a2c,0x232261a3bca2e9590c8c8cca6e33f27a0a011f8b0a8cdfdeb928ffb658383ea34,0x232262a3bca2e9e70f192654d514ce4fc4cb98381ea42,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]
private def models14 : Array Nat := #[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x7436253a89a19604aac10c05b9f10adf754db04f16fa19be8d29dc809b73122a697f6e809bb33634c7bf43e423b8227856a43,0xe8aced04303a3812a4d,0xe86c4a474ea26865812862bc4ebf4650c851657d7ef565b10d1d83f37fcfb11d6b3493ca66cb559549c8b36c4c91c1c04eb9c0f94c2e5356b86aa50,0x1d15e59dac48a0ee4b814a5a,0xe80089c6266a835d44d0cb024741450313a292dcd38a300fb737d365aa6d93b7d9e0e03e58e5356b84aa5b,0x3b3b58b97832062dcd38a3228188e038c4f822a63,0x44a1d0d397cf80aa67,0x1d159d8de0c7389d18748577e9d0670e908a2f3e1299f1f64ca4e7b331bcca4e773f0de9150e633653a80daed2939acf84ca67,0x3947435d44d015f706b4cd18fd0381aa6d,0x394745674e853e0c76b9a062dd2a0eaf808b463f432244cb39201da94dc003bdcc06de9e383ea6f,0x44a1d0d397cff780ca78,0xe8acec6fef062d2ccb392f48a189aa61cc66fc69d3b11b5da527359a3830a78,0xe86c4a474ea26865812862bc4ebf4650caa968480dc464ecf33646d843132205f8057145e67589809beb78a4f94c2e5356b854a7a,0x1d153a14c1cb3a76b9ca93d67f816a7d,0x395f88e8cbe675a3198c3816a7e,0x1ca3a32f9a76b14a80fbeaf84b4711945baa6b89967241991f000ef736e26de983838a81,0x728eb4675d900c9dca625a255a640ca1b81ca85,0xe51d68d3af984b20669ac419e1ecf3bccc08db150c5277b983877f99b7a7466b1222e4b838a86,0x7436253a89a196048eb83206275fa525b9a7146ab027db9be9b2d536c9dbecf29e527c8b0be5356b846a8c,0x745654b3c6cf80aa8c]
private def models15 : Array Nat := #[0x1ca1b129d44d0cb026599a5a321e9b00a57aa6d8278b7fac0bb7c9b3b2e52941ea90656fb016f8832730b80f25302361534bf8f908ee5356b86ca8c,0x3945593b58a951f812a96,0x396cc08caa2be0d7513432c08af16e2746291b0be9b2d536c21804caa7f892fa0f94c2e5356b844a98,0xe59dac42b2bdc41c6553816a9b,0x22523a50ce48b706c0e1fd75654f0ad315a64dbc808aa64b19495cfa13f8d55b832a9c,0x72cec6a867245b855e11ce27fa0c5151964942b8e833d703d21145e7cdbe7d09fc6aac0004a67c742f5357d46434c0d3acf0236bb4a4e6b3472f85aa9d,0xe568d5a5a710522506bacd812b4c12c8189d7e96e69d040c27db9be9b2d536c9dbecf29e527c8b0be5356b84caa2,0x395a35696dc693b5884b2062dcd3b82001f003822aa6,0x1a7722506ba89a19604ac988e862c2a697f3eea9b609e13cf908ee5356b83aaa8,0x1a70f19dac4ac81f810aac,0x6d0945f0ccaee0ee390338bb81caad,0xa92977fae89ab55d5df4b173ff81eab0,0x68be95df80aab0,0x15e0c2f4612f5dc5aab635f8c8d7822ab0,0x68be95df80aab4,0x1519185de49588401cfaeb2d5001356df1909f267ff980d782cab4,0xd17df808ab7,0x15362308b333f324ac075de5aab6f8c8d7824ab7,0x1a524bdc71fda6047170d21ecfb8e503801d06bf82aab8,0x559d71940acc085b810abd,0x1a34a3d0da25ee39b56e2f0c7818abe,0xa8c2e4a418dbf13bae89aa2436ad55b1af40d4cd7828abe,0x34694ae8f4c3897b8e6d5b8b8381aabe,0x2a30b92d0830b60e6da3730f5d135449875aab635f8c8d7830abf,0xde0da2925ee3a89c7170d21ecfb8e5039b1874626bf82eac2,0xa928ba5eff26714a7ea331d74036b822ac6,0x68d28f436a5730e25ee39b514f40bcf81cacb,0x5461769253d28d778b13366d9b407c1d2f44e2efae8052931b4c3ad55b1af40d4cd783eacb,0x355881411283b8ec7d4c7170d21ecfb8e51f1f1c518f9e26bf830acd,0x54945d53b2eb4ce4fc8418cfaefc93820acf,0x1410ecd20d0227bd0b18ba60a004b4381ead1,0x1d159a48be6595b7fea076741b4f889800dd292dacfc3832ad6]
private def models16 : Array Nat := #[0x37804adc,0x2a3a31b81cb5c80004274f7b50ab14fa54c28c368fb61b796ee71fb836adc,0x37804ae4,0x54766933ad3c51987202bbc0de197167ee400e116a30ab74fa5553c14bb838ae4,0x37804aec,0xa8e8b2e044a558810ef3104bc509d3ded5981c43e5c69d04500c7f328c36a1c0b834aec,0x1a3a7a22a8c820611a5c7be725ac240bcf820af1,0xa8e9e88a832cc1071c50162fba80ada20a7ee400e011500bb93821fe7f838af4,0x37804afd,0xa8e8b2e0448b4b119122886983a07cbc53e08a014661cce9294414ea7830afd,0xde51d1b5265809cb3145eb8c8516250f80f2044a4cee93a18ba681f9b2a7832b04,0xaf28e8da9a52a6681ec34574f8398a796d1fcaab83a7689d984d64d91413924c40a244fcf8b7d020b848b0d,0x37804b13,0x2bca36874633e60772cf68089160a3bdab310679025e3ec045074766383ab13,0x37804b1d,0x15e51d1b4319f3096115c0894b14ad33b369543b4c0888fa3b967b49c48b01145e4cf4fb14661c8c7996e1a269963220a6049302cc0558c0733efb29543b20ac7868b1d,0x68ecd2e5504d3a6405ebf280b87d4b8c1d3d903398e382ab27,0x54766972b4ef90710e8c9908f0fc39cff814048d1996e4621fe1f003832b2d,0x3a1a6a219412a8c9eae61d996568d29e697ba61a983809b1330ccd1b16a24df832b32,0x7454d443596e3979b28cb4f38f8f69038383826b34,0xe869aa3a552f80cb37,0x3a2a6a8e914c526ee5449b6fad906cb2b0e0d342f66d9f7c65239366f8b26268a6860c9d79f662bbdeccdf3358bc08cd16d292173e24426065666532ecf1c9b241e7c2b876b37,0xea8273c26a1b8c780eb45,0x1d3515474d3a6922ee98da7d24b33a2cb512689ce78f472b19b905327238df00c1659a5f8a28df025ee00c5d302110d3ee7874f20628c5b8080b8f083787e64113aecb00cdd97404387eb45,0xd434748f7024ea7c394159812e34f818b59,0x6a2a3a74a9fdb2645722a522683419370ff59432fdb87a42945ca4a7a5127c7d93000c6f32939dcd87a228dce347e9c3f858b5a,0x3947437808b61,0x3947454d4f4452062dc65a5586697b86fb8e1e3a99a2957123f05f561164e58fd34a3b4505ca6e53d987615e1755802dfa18ae045b69b9ea9dad8c0f322c96a9821d90c5299333441e9a3878b61,0x6a1a3a4787be0e282abc3404381cb6a,0xd45474e94317ecea534b94d17db0eb161dfbc800728af78f4fb625b666549c3f90c2228cb62f394b54f848b6f,0x7434d51d0380cb74,0xe8a9aa3a16459a576903f19f94d24f9bb94d1cebb4d14d9418de364dfc6c11db064ebcfcf96ee580a2334274d3353a038721ca759a577d32a3661b3c0a66264d5b2f124726db6b872b75]
private def models17 : Array Nat := #[0x1ca7c474d43780cb7c,0x39474d454f445196959e26699b66ddb07623a6d274a81f188c6a945dbf843323e0f9c3b0af0baac03ef800e78d32ca018a07d6225935b3ce240b868b7c,0x1ca3a6b1c43780cb86,0x728e9a8a9e88a40c5b8cb0c63f49bb9b1175c97198433a3f53905934e04e49746c2bc2eab29da6768c5734cb2808ba980ab7031cf20c0f32983034ab896cf2f864b86,0xe869a8380ab8d,0xe8a9aa3a69d348591ee13cac35a3e06a2cd81c8db60b6edb5ee80c7182e2701171499a98514434dcf1ea0628c5b9012b28f2c14cb940438000074bcc3ec262e9e3874b8e,0x1ca1a6a2180cac76d7f0af6a959f6dac9b3b26476aa48e729d99a357c2939b330ecd1b16a24df83eba3,0x39454d48352acdcee9ea99eb26cb1d839c7c7b481ddbfe89de9b1eb40a53cb365c2c53d3c73e12f846ba6,0x1cbb60437808bab,0xe515359a52a5981ef8b4d24e276fa73c2c989a29a757e3b41f69da75e7e9ddf76cbc48c333e160c4d5df60e146be1f47ea2c3c4354c4fa7da7d585e409f5981913b7b56673ccbc9b43878bab,0xd4351d20e123cb28b7436f099bc95393454659092b9f427785d56ea1a9d2e618a444e12e34f83abb6,0x1a8aa3a95c746683d835a3cd8c8c8c8cf1970b0e15c041a0e196b97fa420251a7144045040001cee6bf85ef1ea7605384d1b0776a05feb1844518a32d8a5b95393454928576b2ea6c9f4840e6df3e84ef0baac002397d650017e5814e134b54f89cbba,0xe5350d812f80abce,0xe5351569c31ab4b192e27096a9e0550596e1000faa9e604cecc10dbaa19e4a176ddf7125d018fc0e5808a6667c3ac30a2f2655a191113d11af8f78518ba65463d978e9791fe5fa57e140c518b7011b0981e7a65c3888bce,0x34e0226a1a21b94ff0329bd32611130ecd1b16a24df826be0,0x34e3515174ac9e44323e0032c360e71f1ed2476eff0226a298cbc800cb8581f15f87844be5,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]
private def models18 : Array Nat := #[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]
private def models19 : Array Nat := #[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x18b0681453a891652b54c64646630b7e5145ccb5139d461ae292e172c822a07fba76456a9b81654465c8b015413939c33d26b85cb0728c202d657078884ae080e208881f718ad53822546288c8cccbeb5139c12618f966b80019191919e4aaa0170be339dcc83b6968c87d6e1c0000c8c8c8c8cf2801d03fb4a4890cd2bc8000878efbbe7559f01582600491c6f800511e444032a390c8c8c89e6a4fa1fc9f28cedb6de1e80e9ffe3938bf1,0xc58554728a9d01066d464696e770001da3051db023b78cbc800c523f1bf116cc894c801db418394307e1c4183a385ec44,0x31651ca29d40886caa9186cfa93ae2b45bb30ccdf17ba62ae0723c28c727e5f284895aa519e3527c547d59c224718346633359968bb528fe242994f16e6f9913f870c58,0x62ca39454e8056540880fa930a3bc448fa8c8c8c9910e08c65e41486c18b45da7369aaf397d453c3eb0008903e36c83b400eb983806291e32b86cc68,0x31651ca29d72c0caa5a191919e50fa9307b13a3dc9299601274ef41f832c82,0x31651ca2a7538caa5a363dc929967c449d3bd462cc80eb8340c15f82cc8b,0x3162e4051ca29d59cb295c4a49c34727e4576982554613652ed464646528b52990930e9f3c25b21fd4be000c47f00c8737dfa3860c8c,0x18b172228e5153bec4a57129270df81aca0,0x4f151c52c59d47756e8b2c5d071fac56828a2e1fa40130cc4f4cbed0e11238e968bb51b068ccfb0760d90ffb4a4895b6f23841da3e0f3187c176f16e8fc341f2b86eca0,0xde2a38a58b4e8eeadcaa58baa7ab0ef0fd25650fc5794609a264497f0f6c1ac09867f83eca8,0x1bb24a2f811e3375f89c67c1c035bd4f37009b2609b1f07003834caf,0x54947bfd7575713d6afa58b9fff820cb5,0x34b6b4945f5cd364dd7dd27643f1d435bd4f30f6b900cf3552743d6215ee83b2a78000ff20003a6c3860cb5,0x152d25befcd1bec0cada5f81f9f7c67340c82269efae89eb5185c665b56c9a0000beb014cc3ebe3c9a0025166c0019cd07cc032b00ccc800339a0369d00473063884cc8,0x1a2fae91baff80ece1,0x5461748c593992c28383ae89e13e4fa696f13d4f828ce1,0xd17df808ce3,0x546f0c24f5c940155cf1073fe4c96149c1d744f5afe3c9bc681d34b783cce3,0x943416a3e8280007003818ce7,0x128a82d474651687ec6803e81fb09889eb57d98c9a8e9bd37f1e4de35d34b7846cec]
private def models20 : Array Nat := #[0x34b4978ea623810cf3,0x152d25c5e0031a695c0010da5fa6f7ea5bae8382ecf5,0xd2d25e3a91883810cfc,0x54b494f41d5883912d427bc519018d3b01e01f591bf5d623832cfd,0x1a4a4e3a8088d65dc0f53cc3487b6aa4e02ad353bf44d643d0e3e49a8281c0b4808ff84ad03,0xa9280960813f7e23d14c0f8dd8927fdd88fc645493071504c0c4b8a7e7b2003c82ec600331fae8bae7fcc9a5afa5fe207003866d0c,0xd25e3a854bee23581ebf816d1c,0x15185c04a7b0a2af9df77db11be827e2b624a8ffbb21fb7616ad7614ef6ee13d6aad9358d7e3c9bc6ba696f1564d34b40a4b866d1d,0xd25071d42889cd811acbb81ea798690f6d549c055a6a0afbc5346738fa1c4ff83cd24,0x5494bab5629f9883d1247c7feba2eb9d9f9934b6bcb0418fa3834d26,0x5a1b5a4b458679b34f90690fee93b2a7838ea1adea7987b0cbc828cd549d0f58857ba7478ce997c1ba58380a4a440be9a82b868d2a,0x5a2b5a9b81a438d2ff19f925656d2fc0fc00e155e096555f5d00ce68394b02260404f5a935669ac6bf1e4de35f85ad39,0x2d0dad25e3ab9303812d43,0x168ad68c6ea1845cd304de031ac94e585b9349992cab008eb6dea5b82ed44,0x5a1b5ace92493071444f812d47,0x168ad6b3a4924de6417071444c1c88072cd8519018d1568a5f82ed48,0xb437806d4c,0x168a8b2e02cdc002149190ab3b32cf588dbfee8ff946486b32e27838d4c,0x34b4f428a9e14045e87d5356d5bc049daae0707326092c255c86f182fe1c114b83cd56,0x152d3d40424a430de7fd5e5fe6c055c0ff822d5c,0xb437806d5e,0x2d15165df30a324620eb18381d80f3da0de02ae40c91ae3e81f834d5e,0xd2945a778bd36e620a4e57b9558dfd066a20fc1b121740238384568ca801d8addcc3bcf062debc80b3311d1e8cb950e8fc288c8cb7afdc02a290898c8cf000a9e0043890d64,0x54a5169de9507b0c58be8a39fc8002448542a2e635568650057079b06befe8087c5bd2cd0b3b598d7c924c36cdb2848fd5ab405d6b2dabdaaaf155e360f6c03d5807aba03bc08d5e78dc2b6f4177cdb6dfb293d9f5c83f9007f001c5103977c000008536f6238ced83,0x37804da1,0xa94a3bc5a319170963dd1b864c8e12ae460b80000868d2103947963ce3fa3128a0967fd1addd923609e4a464005187a7da435d97085e2df6eca4b872da1,0x37804db3,0xa94a2d3bc3184b50f7331fe8d64a464dc4032144f6f94c8007d86f1a658c0011a5ed0175c284f16fb76ddc5581de74385cdb3,0xd2d294d98bd03d18d5b660e2b81cdbe,0x54189694a6cc7a937bce88d429760d5839f7433a0fb11d9f01d6ddabb03838dc2,0xb434945f50dd326d43f1384f8ea1adea79b8067359753a001363e8e9a82b83edc6,0x2d15e12aea07ebb65b89eb57d07ff826dcd]
private def models21 : Array Nat := #[0x1686d6c5a256537526b838be199b5496c0025828d9fd6b5190fa886469729d9875303a0ac7ba5c750d6f53cc3d867e40cacc49eaa4e65af749d7b0702d60311e8733513f6c7ff896dcf,0x168ad6a6ef95a0112f2159c534bac56b07ece19992e7d9f6c875d07bae496f6227982a019b587d1fa3a3854de5,0x16d686c5a3d5f80edf0,0x2dad1525dd92ccdd19b6065705ec0cb0688fee1a476c93dda72d2af801ba0c02555b49e8049588d7cbbeeab8062765758cc1187857f5a1b5345d613d1f56fb1a69ad888018fa9adfd00c97028c10746eba27ad7764b2f727bb10c4ef8114dc019d902a816d7008d6096c0655b31f9be6c1fd80860baa7905198fad8c8a8079d8027a3e5c783f1e04b6cd59cb72da6f1a7903f60017d68e701b4c08b33a65a89302010004c539669fe64393edf0,0x1686d691e81cb28e2be7ab2e663db552701569a82bd13598ff6800cac4a77b8ea67acc6b7a9e664f968ff850e1e,0x5a2a4a1458200059c7f20fec007a3cda7600198fca89eaad6b23b8ed05f96512b2aac62b14c0dbb6ec493feec47ec1524d1c5413631255ad2fd0fd5b56fae9d2adef204d06d647c1681f023896e26,0xb436b4978eae4c80983591ebf81ce3f,0x5a2b5a2c8857340402519a225a699ad7c89553d03fa6d88f0d4dd8d75d197221731f185d5b26819b3303aa663fe640aed93933531bc0039e2501ea02124d1e9bfe49af9be6fb48a604bac09aa9f6e2007554f40fc00ebbc99013e960ebc227ad409ac6bf1e4de35f8c6e41,0x5a1b5a4bc85f1d432145a8731adea47818b2e670387b6aa4e02ad350570268cf781f9382d33051913f848e5b,0x5a2b5a4a755839adf37560465a5331f41fe19e89207fc053e4775d192e274a557f1c002a2e7029a00418f83854e62,0x5a1a528ef21219d90c48f9e49b712e67d3b5ba331c0fc3e019e500705f15c32525ca205067e408e327e079b19192c0d63002b431c3e019e5018e0e5184a07862c65e9b769119e6c29d9c605198e2ea488cc1e95079a2c299d68cf1db0166f0c21c81f07b23e387f4d374d82800be0e1f8067643143e5010e019e023cb00594713f8fee69,0x5a2a528ef0b2ad695544e35910c48d88e06db6efba7ac47b046527ecc9262f6bd97686eff0cc0ca13035638baeb5221ab033d360aefb328f48d95ae303803063c5bd38c599b4a103a6b66d5578bad83358816335a066b003a462b03dd6022ecd941fc5253c513d17c7be52e45db6da50a55b393d7dff08af8c8c91138c0990000021459be4f6238fceab,0xb437806ece,0xb454a51de18c8b84b1ee38d1bbdb6d3cf09572305db6532374c04a49829b002dbb6db6130017068ae984346c47feb780d334a1bd0587252326c2cc042935536d24cab0010d59e9f690d765b68e7f87aece,0xb437806ed9,0xb454a51de18c25afb3dde7a3711ae6c0ce8f91ba68f5bc00c9d9291923e6decdcf50f6f94563ec378d32c629e7446816b643956f94b85ced9,0x2d0d294d983643525def01ab6cb7026e2b81cee0,0x2d15294d985937642b9d68114b064a48656d2bb1497ae71446f99ea4def3a23463b151ab55c88519e2df67c2df6edcfb854ee1,0xa50696c5e65aee9791d81c08fe942f83621fbe0fc28bb25966e8c87a5642a7fb8c545c1074461d0183b11de41b34043d28c9c85f074023e3fa50021f890ee5,0x14a152d8bc41a96e7700019d80001aac1fd06b95f083903ba3cdd28000623d09001c5724bc7d88e18b1f0238001c71f2808312fc0003cd28000e8e48b980000000062389cf06,0x14a0d2d8bd2a619f162af8b40229f0f55c32b29321d190e0835ca7f838f2e,0x52854b62f4a9867c4599b493162b44e3636eaa18d182689360670aad3ebe065c28b3b03ead9e0f5f013b8408e98ef81aa73010ac5163f2038cc47a50c8cf24eb7d40b9ec46e28fe32a98c99196d5585311fe760870f10f92a66f2071bcc8551b453495f1493d36cbcce36796c6d64db2bc36574af889ab24ecf2539e55ecbb8def38,0xa516c5e954b41b8b3e057b6ef9463b6ede3cf7f15e1320e77bd399951491da25a4c6f24aec87e1b14b84ef56,0x14a2d8bd2a96857141c00097c10114874e46b9ff8af099073bde9ccc8d8cb72d92d263792513d6324c497f3013d75b069491da23acbc03e2bc54f497536c14c6e930311f870f5d,0x14a2d0d6e0cf80af65,0x14a2d156cc31ab70965c4a4b017f0f868d0cb6d271784ab03bce3dbe5c31c699630254068f9f3a086df6ec09507237cf858f65,0x60696a380af6c,0x388a9694a17432746bbe7d25654aeca484323e0523fb2a2604551013f0cb6fe6f78f6b741a4200c00f29b87fc60e8ff858f6e,0x0,0x0,0x0,0x0]
private def models22 : Array Nat := #[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]
private def models23 : Array Nat := #[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x18b06a8e514ea04594ad53922c3b98cd117e514584b60c49aef902d16c369d080b6144e55318573c23ddb66e66b576d2b08263208202182c3f9f26c145d915aa63232329446465a97c9ce197903b6cd9f527db4b46411e6db07e7c1db2dc366dcb7d48fe1401951ca83232279a93e958a68d902076db6ebff9fc14f16ff8ccf7a,0x3802f94,0x31651ca29d467e65588e32b10b8e4fc868b2566576989e6a4fbf2739b8f6c36cc458bb74b126829d18c5f9c39f67d83f690236c06f98b73223ed894f16ff86cf94,0x3802fa0,0xc594728a755632a0ee494cb641cef41f81efa0,0x3802fa2,0x3162e55b94728a7519cc4b8835830770dc8e4fca8c95995da6279a93efc9cede2cc436ed9f527db4b1268298c97162fcc98f36cf8fed2045da3137c9c7c98129e2dff646cf872fa2,0x3802fa7]
private def models24 : Array Nat := #[0x19894728a758e22ebeb0d1182d92b356401919191919e65e60e4cd76f162d5c40c63982d89016c289caa615ce98faeebb60f4f0f3d159ad5daac798f2226829fb6279a93efc9ce4d2e803ecbb476b07e7fb4811776dbc3d98129e2df868188195f2b8a2fa7,0x3802fba,0xd792517cc476adc035bd4f376594d90e9a40b82afba,0x3802fc0,0x696d692805f24fe2986b7a9e61ecc47003d746594c08e9a40b836fc0,0x3802fc7,0x1a2f99f80afc7,0x3802fc7,0xd17df808fc7,0x3802fc7,0x9680b51f6438a6673cf814fc7,0x3802fca,0x69692f14c335cb810fca,0x3802fca,0x34b4978a66a1cf80efca,0x3802fca,0x692977c53506b2ee3bdea798690f6d549c055a6a77d89a32d0a9fa1cc4d2050ff840fca,0x3802fcd,0x1a4bc530a967658d668e4c1ebf818fcd,0x3802fce,0x34941c530f11acbb81ea798690f6d549c055a6a77f89a32d0a9fa1dc4d2040ff840fce,0x3802fd1,0x2d0dad254e34582ab699cf8a61adea7987b3106439f6e20d5c3103f1e9a40b836fd1,0x3802fd4,0x5a1b5a4bc537266a1cf812fd4,0x3802fd4,0x5a1acad25e2991c985db36a1cf818fd4,0x3802fd6,0xb437806fd6,0x3802fd6,0x3802fd6,0x3802fd6]
private def models25 : Array Nat := #[0xb437806fd6,0x3802fd6,0xd2945a778bd36e196c14ca4e57b9558df8c8516242445d0c8cb7a035be6f5bd2e50227840fd6,0x3802fdd,0x37804fdd,0x3802fdd,0x37804fdd,0x3802fdd,0x69694acc45eb8aba5b7edfb5eced501c43041637fca356042b768accfa0e2bd3840fdd,0x3802fe5,0x2d0d2517cdca9d7e8b5369b993ed5b8a61adea79bc981e9a40b82cfe5,0x3802fe5,0x1686d6c5a2565afd26bb7927d6b7b6dd39f2668ce29b23885446f3f1d4a73ba5c530d6f53cc3d808b73e633c2965e843ad9fa6d2654fff864fe5,0x3802fef,0x16d686c5a3d5f80efef,0x3802fef,0x2d0dad23d03965129dee299c453f565ccc7b6aa4e02ad34817a26b21db4b0032b0383efef,0x3802ff5,0xb436b4978a6e4c8080359c813955ebf81eff5,0x3802ff6,0x2d0dad23c081cb289498be299c453f565ccc7b6aa4e02ad34817e26d19e38992a795b6783eff6,0x3802ff7,0x5a1a528ef212197504c312307926dc4b99f4ed6c64662781f87ea5d43301cba966adf15c32525ca26974dcc1f2e9d9c77c65d173e6c6464b0358ca5d333ad0c70fd4ba4e63e5eb174bcefbf12323232e919f0c58cbd36e741cc65b05383c718033d281fd8b9de6d6f9bd6e0022e7598028b9b27c056c916e269b5d27728187354f8c2ff7,0x3803004,0xb437807004,0x3803004,0xb437807004,0x3803004,0x2d0d29598836430a2abbc92c2aedd533e436bdcb740d60dc4b6151fdef57a6ac62585f06ac5e1456bd38cd7799da038aff84f004,0x380300a,0x2941a5b17995dba5a3360f0da389564d9d97cb828ed4a0fc64c8bc127ca02a7a3f0aa50001f85300a,0x3803019]
private def models26 : Array Nat := #[0x2945a1b17b314a81101867c4147157c5e3c204a271b9d293b19d2c3461f6d47aae191a22e9bd72960fca00c8f6b2f857019,0x3803029,0x528b62f62deb06f08d6c839b3241da495c67430f070d132d570c329587c3f837029,0x380302c,0x528b4362f66218d5b97106b06ca5835bd6d48ae727ca08047c18e0ec76d5a8e699aff3199902c6770cf9463e22a2cc785702c,0x380303c,0x198834b62f0ba5654c3d29bd326432c0f3414fb6e63c39580f5b82f03c,0x3803040,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]
private def models27 : Array Nat := #[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]
private def models28 : Array Nat := #[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x9c47e89a8e5140647cdd464646488b132632647eb15a19194a2ca19a916a597959311d3b0307c80007900010fb200038060b4c0d47863040,0x9c47e89a8e5140c591f39d3a5cc140318e6ac91f821060,0x1a4a7f998be0478cdd7e2719f29e3a809587373fbcf827064,0x2a4a6dfeba26ad40bab962e7f81d065,0xd2dad2517ccbf9b364dd7dd16fa21bfc750b64ac398e47b1d16624d08cdadda01193dfb43a135c493e0e501065dcf85f066,0x152d25185ddc33e6ca595b4bf4defcfbe0cd66f4f8e599a26aefae89ab507b049bf20a9102c5cb66acc0ccd669ce19252a5b85d075,0x345516ec928be19e9f9e51bd00dd7623f8ea16cbb8658f2561ccc478e3d4b35022784507c,0x2a2a8b495128c2e00204148d0ac8a4ebe49264ca3866066da3fe06d28467988fe80474024d28a00a6c8800643ae89ab5a9f6099ad313e4cfff30229a988006664e641c003042b88b08a,0xd17df8090a3,0x54ff731849eb9280bab672cd013398cd0bf3fe4c96149c1d744d289604df9532f83b0a3,0x128682d47d0514b3aa6ce85d93c8dccbf6744c5b038230a6,0x128a82d46927dd1607ec6803e927f6764c4d12d7334c66849af45f4dfc4df95b2f8410a7,0x5a1a4bc750b663d5eb8130a9,0x5a2a4b8bda5392a653bc485246000f69b9a9ba6e1ab6d2fd37bf4eff008699b215e5f368e2a5bae8384f0a9,0x69692f1d42d98f2c6af4d0b010381b0b0,0x152d253d6814fd8a07225a84ec32324c2d8d3b01ecff98fa07eba067f4f8330b1,0x4a1b5d8bab901ef1a2b08d563003821c13381d9d1316cbb895538370b4,0x25151757d89128d7782003a00d86347effba1c933f3393f20866d179b12ecec9a08264ab3732d7334c66849af45f4d2d47ce29a98b85b0bd,0xd192545a968978ea16d9baa14f2622b954a531cf8250c4,0x15192545a968617ce55e0494f445311c140618fc2e9e07475de2383b0c6]
private def models29 : Array Nat := #[0x1a4b2c78ea16cbbb38a07e6cfe9a561cdc1ecfb8e514a62ec47b02d35a1334707566238410ce,0xa928ba56fab3e6d1b9cce4fcd289a0c67d750413412f8210d5,0x5a1b5a4b45abbc9697cd94d83487f749f44b47699cf8ea16c958736b963d848d8a6994f8d3099ca294c5ba0e0d5ec820c985fb34f68c29ae249f00ce6a03661695cf8710d5,0x168ad6a6e0690ec57fcf925656d2fc53f94b5027d8b0e6b4fa6cd85a7b330ad744d02c126a62eb4d3f9b3e1cd0219a5344c53cab8570de,0x5a1a4bc750b663d5eb8130e2,0xb4549463772ce4a9836060e01905ef6c0f426cca59cb2acc6d41760d5b697e9bdfa96ebb50b8470e2,0xb436b59d24926d479f40a4f8130e9,0xb456b59d24926f320bf32e814983912192737ac3232dc2d8d1568a5f82f0e9,0x2d0d25e3a85b66e63d5eb8150ea,0xb454597b900004280918a5ecb3d003d7fa1a667f84456e64736792f8350ea,0x2d0d3d11473b9b9165ac637c8f141db4b074758514b82b0f1,0x2d153d115b980ffabcbfcd9abb3e35727f81f0f5,0xb4378070f6,0xb4545970586464d55981d80f3d114ce9dd4819235c7d357a7f8310f6,0xd1545a325e8cf36e256f4c882003050e7ccb2840e8e0e3a9c4534ac39867ccbe0ea59a8a4a7b1ea3189438530fa,0x2a922a8b4951283d879ca48b2207a8d8bda3f0798ec572a22d58c564fd66495008ec66f1fa28e7b2000512150ac89c6bf75c0cc0d3b07fd88e92da508678cbfd9069c3d744d011ce56a066fd8200135310000f52c0b3d6581042b8b7103,0x68c92a2d33c968978ea16d508644b4f28a2d8f2c61ae40531cf82b11e,0xa8c92a2d4b44a7a32518cf40175294c7318c7e80530588e10a1a2e264f4023cf6979a8d3e3e6179ccdb4530818c1e174f03a3aed42a09a12d69986790d53ae5c531ccc174604e1d5b87b11f,0x2a83780712b,0x1542a5a4a92d1ec0688c229e4b011a18c7e81cd32c6e702dbd9a3027ca011b81456258002acdb69f79d94b84912b,0x34b4554e22f40edbe9d0170fa290381b133,0xa968aa9c40e21df1073da94cf98080c2c48d7852700382f135,0xb434945f0c9ba8b5369b993fca78ea16c95873700382b139,0xb455649575373a7fae89ab5ccd319b9b3ff82313b,0xb436b49594dd49aede49f17c3336811d809a0e361c85fad66ef4d1ef36f04fea2a0d26ed4d8c8b5343a0a6ee4fdd2e3a85b2561cd9f847b3eee32b31260294c5bb93c2ab050e6e8cdbb46c94b0e17ed9787f0000339ab5169611cc4f89b13b,0x168ad6a6ef95897dd32c2eb7515cf6da5f8a7f296a04f8110fada7b311ae159bf61b8cf01958735a7d3cec20832231ad744d6c1760aeb0a6a62eb4d3f9b3350cd859a5344c53cab877146,0x16d686c5a3d5f80f14d,0x16d68a92eeb24b2f685ec6c50668a6e7024ec5323b142c2ad0557a396a24d009556d27a70bcc92b0baf977dd5384e6060f68f0a99b436a64bac0bd84f47d5bec6926b015968c5b7be7d26b0277d333846664bb334ff43a375d1356b99908b8167bac66d09309c9eed24df4a3cdeee1cb5319a1310b6b800060ad6e069e3d826fdcc08b35665a89326a62eb40804019e37ae74cd3fcc6fe4ea790514d,0x2d0d2525447b9fe6616d1f0016133a00bb2791acf0f32fc750b64ac39aa79cc1a26062384116d,0x168a929d2a7c2f76992a91c80aef516b14c4149b0c701bf03fef658518bee269829b0812f71a2f36241671b103df40fac8dfae89abe2ed7334c66849af45f4d922fd824d4c5d6b87b173,0x5a1b5a4bc750b6cdcc7abd3427204f81b17c,0x2d151640f238799392a699a9d86464f217018381c9930818ec4be055ad4f4e459fe85becf83d17c]
private def models30 : Array Nat := #[0xb436b4971b0f1d42d98f0c8c89190c2478106898e61ecfb8e514a62fb253b45f8364d368047ccc295f9c1ae7d4b3563851182,0x2d15ad253a52dfa14b9926a8af70b98e6979a51360fa0ff0fc3f5dc5c2d0b83518a,0x16868c92a254243233cd91919843cd11d30c30c00f8e0e3a85b2ee1963c958730cc20e7c00003a966a298404f85318d,0x2d15192544a2cac706206d3c688ad6335b11facc92623db0f63370fc03c5c9e121491b2b5c66fc31d5f00c2ee1f81b4a119eebc9989ff3252eb49f7905212f3043e1875d1359363ad588f609353175a00008f42d67acb2993c242b8af198,0x2d0d19254968978ea16d50bcd318f096458e7204f8251b1,0x5a2a324a92d128c67cc9b59cfd6d469b962a2e11b3010af42c3303b0c3c0559d9f30700fa8594ff5da85278682684b702305c19cb8551b3,0xb4378071b8,0x5a2a324a92d1e88ac2c28bd9c0685c2468631fa022ea9ce56986747ddbe6996360616950f85b7b301656eda98339712ce59aab38cc361919156f94b8591b8,0x5a1a2aa7106c860ef7abd43e8a50f8781b1bb,0xb454554e2164b509d6cf73dd3713869b634a36e9f7453bb8661ac1f022e2b87b11aa55203008d196e9dd40f0b0f0d878571bc,0x5506928be655ed9b0eb0d3b0707671a2ec9c1421e6e883a63e0e0f404394f1d42d92b0e6e00038531c3,0xaa15255d4c36d1fae89afd2dd15ae6698c0ff8291ce,0xe4cf069692c77c1c750b65dce898f58e0239c92b0e619e0018abc383a966a0238431d1,0xe4cf0a9692966e391cef3b0bb41014bcaafca2faa7b6cbce5b07e2451c0020cf4504b34ccaa675c3d78d94c60cfa29322066c0595b116d8bd6bdbea0477c48848a0dc80853ce66da29aac2d3d69dbb6e8bbb46fff946153b7d408c5c0c29e933fd33021d744d5d61b56a399865e8d8ec6dc0004c6684fd87838fa81d9247d82001353175a0001b20003806639091db,0x3933c96834b4961773e3a85b66e1264c08a561cd08298d11ecfb8e514a62fb2530d99fe26d018e6c5f5664384d205,0xe4cf25a152d253d07025e034a270387ae8382520d,0x1545a1a67a7100f5aaf3880cc1c4b2c68a5bb87821211,0x2a8b454cf4e23d88d52a03706123465863440668b84063070311cd32c629ad80518ccdbe258ab3dae7de73d9670a0fbb87853213,0x27106968aa174aca9f785929bc3f99cdba8177183a382d219,0x9c42a5a2a85d0c96d25c4066519593dde6323233c10c8f800447f6544dedd3545339ee734fcdbe9a90a6f7b84121f,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]
private def models31 : Array Nat := #[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]
private def models32 : Array Nat := #[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1882517c335fbb56e2985b1fde639b81d226,0x3803228,0x4b8b6b49402f927f14c2da8399987e2cf823228,0x380322d,0x12e1545a4aa867895bd32217c93f8a6c7cc1cd3307e2cf82b22d,0x3803230]
private def models33 : Array Nat := #[0x12e2d15433ca12805f7e2985b607313823230,0x3803235,0x4a8c416a3e40860be2985b30732381b235,0x3803237,0x1692e25e2985b33811237,0x3803237,0x1692e25e2985b33811237,0x3803237,0x3b112a2525d730bc99ef584cf8a6c7c8c47303821237,0x3803238,0x5512e2545b8e8f4450383817238,0x380323a,0x3b10380723a,0x380323b,0x5a4bab495d8d160aada673e2985b4711cd9d988321cf82523b,0x380323d,0xb49712f14c2dbe781123d,0x380323d,0x2d25cc25e2985b2381323d,0x380323f,0x5a4b8978a616d39b81123f,0x380323f,0x380323f,0x380323f,0x5a4b8978a616d39b81123f,0x380323f,0x12e1545a4abb119e2f44ade991040064f0fe9f14d8fa188e6cecc4763cc431287e4f83b23f,0x3803243,0x649512e2dc74319f30961140f50b81b243,0x3803244,0x1545a4ab1d1ef2822a0346e6609c973f266bc7825244,0x3803248]
private def models34 : Array Nat := #[0x25c5a2a86466b897ae2c280ccf81892cf10928f838a67114d839a1d8f01195387e4f83b248,0x380324d,0xb497128be6e54ebf45a9b4dcc9f6adc530b69cc39b82324d,0x380324d,0x2d25d5a4bbc59132d7e935dbc93e0e2985b4b811cd9d98fc59a382f24d,0x3803250,0x1692ead3d5f80d250,0x3803250,0x1692e25254925b2179323dd54b0b68fa38a616d3987303829250,0x3803253,0x2d25c4bc530b663d5eb813253,0x3803253,0x2d25c4b488ecd9023c135a71e2985b4e61cd4ad581cf827253,0x3803256,0x1692e19255d88cf12a23a684932bc4c3c5363eab0239b3b52c732194382f256,0x3803259,0xb4970c92ac744bd82985b23819259,0x380325b,0x2d25c324ab1d12fcdc29810c781925b,0x380325c,0x5a4b8550c8cac964bc0d90e7b9ed90059c0667d4c43623e8ef791c530b6af0239b3b5188e5c384325c,0x3803263,0xaa25c4a2fa78d1d13210f3876adc530b69cc39b825263,0x3803266,0x3933c4b8b495762256f5685e2af17878a6c7dc6047303827266,0x3803267,0x3933d8eb809267,0x3803267,0x2a8b4970c8cf181256443184ab12caf69c0667dfc6537e0e2985b6d811cd9d9b8c4067402383f267,0x380326b,0x1a7b10112525dc17c0e0a6506adc5363ef30239b82726b,0x3803270]
set_option maxRecDepth 4096 in
private def models : Array (Array Nat) := #[models0,models1,models2,models3,models4,models5,models6,models7,models8,models9,models10,models11,models12,models13,models14,models15,models16,models17,models18,models19,models20,models21,models22,models23,models24,models25,models26,models27,models28,models29,models30,models31,models32,models33,models34]
private def commonWords : Array Nat := #[
  0x4e800536f02aa139428e65841aa05d04d765ac11c00040e5134c000,0x46418500551190a180ee002416e0ef811465b4302038c1ee03b0d68,0x49018483241c80c820f97decde40458dcd0e64d9e00bd05109c85f1,0x37b0d5803c01750315967385467b13ad03304001cc006c30706c8140,0x14940fb2ad408391360fb26bc2430b7065117157f90c15a9908594b3,0x353020201740295284c31071854d081cd5d02285b50155ac9414c1e8,0x87411a35fc13100d00e71b3465983f51213a7d2400ec514537941ca,0x1e246db1b1c132087028c03c800f685cc152cf418c17200e432d4a31,
  0x97d1bd46a50c31b44643161455714dc527147432c00e596f4e14b75,0x153c0840b301a906980e985260e3413cfad03f8ab3143c3c00518218,0x3784d812d2c4341904dea0f6c2f3001c02b665d917621d7e53764b39,0x35aca9f2934a4914cc120137c3c20c241e90a9800d6c552d1461d12d,0x1aa416814044a1123c103041e11383fd9b55f8d59555bd3e84874d5f,0x1eec661156c53112f445f0eb4229042400365a57f352ed1893b6cea9,0x1c5c69511c43a80c3c3fa004633f5a3523f4304e172cdca5927543a4,0x36019c9660d7ef40653ec3b74d0d3294bf92aec9d1260c91942487b5,
  0x43d500d35a4ba32d24b31299c6bb197d28a0cec3d608f40218615a85,0x16ec5230e791fe0e0c31100f5e85772db976ddd9d7552d4874dbd251,0x372cd7b2ebcb932c54a650b9031e0ae82a81d74338193c60f17bc1ba,0xe7cd9a0b7c255032408f91ae08166fd9815fed57f412503704e0ead,0x3bf4dc135f4ce72e1cb7928149c520d46cf06a052b14644f107e83af,0x7dfddc168ed9e964fd84756ed49b524548f4dfd1cf445505540f5023,0xefc35703a03130a6c29108ac17104bc0f309c003f8c9615184ee0eb,0x22a47951e7c6e71b246991974637184c60115444e90e604410c203cf,
  0x561d53b0f20ffb3fc43ca3c74dd33404c773114b972ab4a9d296c98f,0x61c10b915618d858e0cf832df2d7bf5c196f2db6b6c3d9f1677598f,0x22e485b2105072203480303107331c9c5c313cc3ed0fbc3a5382819f,0x4b1523d48ad1d9459d10743e5031358ccb731f4c412e44b47286c93f,0x6e15b736a95a9769e5a7767ed9c166859af5fdd68359dd51b527537b,0x4ec26a03440c102f40413fba45b84de1258335d4d7485d0b6f95baf,0x111429c10343d70f0c3cd0ea439d0e6c3970d5430b0bc42cf09ac002,0x1db46fb1bcc69f07c8dba14f417e14344d512fc4c112dc46f11e4392]
private def common (i : Nat) : Nat := (commonWords[i/16]! >>> (14*(i%16)))%16384
private def headTag (w : Nat) : Nat := (if w.testBit 0 then (if w.testBit 1 then (if w.testBit 2 then 48 else (if w.testBit 3 then (if w.testBit 4 then 92 else (if w.testBit 5 then 105 else 110)) else 67)) else (if w.testBit 2 then 49 else (if w.testBit 3 then 68 else (if w.testBit 4 then 85 else (if w.testBit 5 then 111 else (if w.testBit 6 then 122 else (if w.testBit 7 then 135 else (if w.testBit 8 then 152 else (if w.testBit 9 then 173 else 171))))))))) else (if w.testBit 1 then 34 else 38))
def raw (j : Nat) : List Nat :=
  let w := page models j
  let base := w%8192
  K4TapeCodec.read headTag common base ((w >>> 13)%1024) (w >>> 23) 0 0 base base 0x9805ed867364e950
private def trips : Array Nat := #[
  0x304222880c184058a302861414184090810206080c20c0418402,0x6144240c1c2460d90486892034102191c50a10284c7202440e12,0xd2c587162b34e151c68a881c52308292ca1218508cb304461622,0x1134768223a4501d1028e4e30687983338f191e70c89206228831,0x124c949a44a20624a27111238868a442491211231047148281a3c,0x185cb471a5930a2caaa151650a6aac525952918594523c9899e4b,0xe2cd2c2c6465631b0c989960c479c612ca30aea971854b6bb05a,0x1b70e4e3672491389e61c4d2ce2d2e6c6d735b4d9a9b68d48a069,
  0x1f790489a817193e3ac9edc74f4eb87a4d23c9c61e5b60e8e3073,0x113922fb68c81b45bf022a07d1491c8940d44bcd211f6906f3e82,0x21753913a9b8624d450a6923d330389485c49c10a4a1812499e91,0x1c6d82cacc15d560b6d2e585572cb0b155458b0baa565152b2aa1,0x2181c2eb2e16d870c0fb65c61b2d2ed97de68b6bb45d7192c2cc9,0x21762313b0981c84c2e405f6e03036f979a7cbed3c6285d2e32e9]
private def group (i : Nat) : List Call :=
  let w := (trips[i/10]! >>> (21*(i%10)))%2^21
  (K4Wire.words 6 3 (w >>> 3)).map (fun x => (x,w%8))
private def queries : Array Nat := #[
  0x0,0x3d4740000708280000dced0000001a90000000000000000000000000000000000000000000000000000000000000000000000,0x42000000da40001a1b100003133a00005c614000000b6400015da90028ab32b004a505f6000092b2800011151001f21a73,0x1720726002c34e0c000051b900000929a000d114d60000188c800203d018003851d30000053440000063e80000086500000009a,0x3e434e600007a8e80000e10500001b9da00000035200006706800b8ca05801416bf30000277b4004660f2c7488adde000e12ba3,0x1b48000343620000626740000b8c280000016c80002bb520051566560094a0bec000125650000222a2,0x0,0x3d5440086869cc0000f51d00001ba0a0000373b40000006a40000000000000000000000000000000000000000000000000000,
  0x2194000000268000000108000002d90000616c40000cece80001b1850000002d90000496a400a0accac0159417d800024aca,0x22222b77800384ae8c005881c9800b0d3830000146e4000018a680044453580000623200070f406000e1474c000014d10000010fa,0x4959400007aa88010d0d3980001ea3a00003741400006e768000000d4800013c1a002d3281600645afcc00009ded000e183cb,0x5b20000c2d8800019d9d00003630a0000005b2000092d4801415995802b282fb,0x0,0x4a4e5f6000076b2800011151001f2fa73000047474000070828000164ed0000001a900000000000000000000000000000000000,0x53440000063e80000006500000009a000000042000000da40001a1a90000312a200005c4140000006a400015da90028b2b2b,0x147b4004660f2c74acadde000d12ba3001720726004a34e0c000051b900000929a000d0f4d600000a8c800203d018005051d3,
  0x516565600949cbec0000ed650000222a2003e5f4e600008e8e80000e10500002c9da00000035200006706800b8c2058014103f3,0x1b48000343520000625440000b8828000000d480002bb52,0x0,0x426a4009ecacac0181397d80001daca00005554400ccbe9cc00011d1d000035a0a0000593b40000006a400000000000000000,0x100f40600141474c000014d10000008fa000000194000000268000000108000001b100003c6a4000090a88000169050000001a9,0x1b30816004c40fcc000051ed0010983cb2c2b2b77800344ae8c00c481c980128d3830000146e400000ca68002c3d35800002a32,0x352000084d48013d95958030272fb00003b5940000aaa8801997d39800023a3a00006b4140000b2768000000d480000ac1a,0x362000078d480001215100002d20a,
  0x0,0x5c614000000b64000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0xd114d60000188c80021c9018003b81d30000343440000063e80000086500003709a000000042000000da40001a1b100003133a,0x4200006706800b8ca05801416bf30000277b40046f2f2c7489ddde000e3a3a3001740726002c74e0c00004db900000929a,0x626740000b8c280000016c80002bc1a0051568160094a0fcc000125ed00002229a003e434d600007a8c80000e07d00001b8ca,0x1b4800034362,0x0,0x616c40000cece80001b1850000002d90000000000000000000000000000000000000000000000000000000000000000000000,
  0x136e4000018a6800444535800006232000772406000ee074c0000d0d10000010fa0000021940000dc268000000108000002d9,0x371f400006e32800000010800013c1a002d3281600645afcc00009ded000e3cbcb2222777780038e8e8c005901c9800b1d383,0x5b20000c2d8800019d9d00003630a0000005b200009306801415a05802b283f30000497b400007aa68010d0d3580001ea32,0x0,0x0,0x42000000da4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x174072600e674e0c00004db900000929a000d864d60000b08c80021c901803d381d30000343440000063e80002106500003709a,0x3e764d60000728c80000e07d0000378ca00000004200006706800ba220580142f3f30000247b40046f2f2c75f5ddde0022ba3a3,
  0x1b48000344520000626440000b85480000002480002bc1a005180816009498fcc000061ed00002229a,0x0,0x0,0x841940000dc268000000108000000000000000000000000000000000000000000000000000000000000000000000000000000,0x7f7d77778008ae8e8c01e101c980399d3830000136e40000d2a680226193580002c23200827240600f4e074c0000d0d10000458fa,0x187b400007ea6801d5d93580001ca320000711f40000de32800000010800017c1a006388816010ebcfcc000091ed00293cbcb,0xe20000531480001759100004295200000009200003d068012e0205803e263f3]
def calls (i : Nat) : List Call :=
  let w := (queries[i/12]! >>> (35*(i%12)))%2^35
  if w=0 then [] else (i%35,0)::(K4Wire.words 8 (w%8) (w >>> 3)).flatMap group
private def premiseCode : Nat → Nat
  | 0 => 0x23700c058a6e005404202d00d800802e01f01780608b4e
  | 1 => 0x23300c058a6e005404202d00d800802e01f01780608b4e
  | 2 => 0x23700c058a6e005404202d00d000802e01f01780608b4e
  | 3 => 0x23300c058a6e005404202d00d000802e01f01780608b4e
  | 4 => 0x23700c058a6e005004202d00d800802e01f01780608b4e
  | 5 => 0x23300c058a6e005004202d00d800802e01f01780608b4e
  | 6 => 0x23700c058a6e005004202d00d000802e01f01780608b4e
  | 7 => 0x23300c058a6e005004202d00d000802e01f01780608b4e
  | 8 => 0x23700c058a6e005404002d00d800802e01f01780608b4e
  | 9 => 0x23300c058a6e005404002d00d800802e01f01780608b4e
  | 10 => 0x23700c058a6e005404002d00d000802e01f01780608b4e
  | 11 => 0x23300c058a6e005404002d00d000802e01f01780608b4e
  | 12 => 0x23700c058a6e005004002d00d800802e01f01780608b4e
  | 13 => 0x23300c058a6e005004002d00d800802e01f01780608b4e
  | 14 => 0x23700c058a6e005004002d00d000802e01f01780608b4e
  | 15 => 0x23300c058a6e005004002d00d000802e01f01780608b4e
  | 16 => 0x23700c058a6e005404202c00d800802e01f01780608b4e
  | 17 => 0x23300c058a6e005404202c00d800802e01f01780608b4e
  | 18 => 0x23700c058a6e005404202c00d000802e01f01780608b4e
  | 19 => 0x23300c058a6e005404202c00d000802e01f01780608b4e
  | 20 => 0x23700c058a6e005004202c00d800802e01f01780608b4e
  | 21 => 0x23300c058a6e005004202c00d800802e01f01780608b4e
  | 22 => 0x23700c058a6e005004202c00d000802e01f01780608b4e
  | 23 => 0x23300c058a6e005004202c00d000802e01f01780608b4e
  | 24 => 0x23700c058a6e005404002c00d800802e01f01780608b4e
  | 25 => 0x23300c058a6e005404002c00d800802e01f01780608b4e
  | 26 => 0x23700c058a6e005404002c00d000802e01f01780608b4e
  | 27 => 0x23300c058a6e005404002c00d000802e01f01780608b4e
  | 30 => 0x23700c058a6e005004002c00d000802e01f01780608b4e
  | 31 => 0x23300c058a6e005004002c00d000802e01f01780608b4e
  | _ => 0
def start (i : Nat) (odd : Bool) : Facts :=
  let w := premiseCode (2*(i/35)+odd.toNat)
  (K4Wire.words 13 (w%32) (w/32)).map K4Packet.lit
def tape (j : Nat) := decode (raw j)
def live (j : Nat) : Bool := decide (0< page models j)
private def impossible : Array Nat := #[
  0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,
  0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,
  0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,
  0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,
  0x0,0x0,0x0,0x0,0x0,0x0,0x7ca8001f2a0007ca8001f2a0007ca8001f2a0007ca8001f2a0007ca8001f2a000,0x7ca8001f2a0007ca8001f2a0007ca8001f2a0007ca8001f2a0007ca8001f2a000,
  0x7ca8001f2a0007ca8001f2a0007ca8001f2a0007ca8001f2a0007ca8001f2a000,0x7ca8001f2a0007ca8001f2a0007ca8001f2a0007ca8001f2a0007ca8001f2a000,0x0,0x0,0x0,0x0,0x0,0x0,
  0x0,0x0,0x0,0x0,0x91480024520009148002452000914800000000000000000000000000000000000,0x91480024520009148002452000914800245200091480024520009148002452000,0x91480024520009148002452000914800245200091480024520009148002452000,0x91480024520009148002452000914800245200091480024520009148002452000]
def closed (j : Nat) : Nat := (impossible[j/20]?.getD 0 >>> (13*(j%20)))%8192
def ready (j : Nat) : Bool :=
  let odd := decide (j%2=1)
  !live j || (if closed j=0 then K4Quick.wave core 4720 (K4Atlas.Parity.wordCell 4 odd (calls (j/2))) (tape j) (K4Quick.word (start (j/2) odd)) else decide (closed j-1<4720) && (core (closed j-1)).all (fun p => decide (p∈start (j/2) odd)))
end K4ParityPacket.B4
end

section
open K4Guard K4Linear K4Atlas
open OMA.S_oeis_a347637 OMA.A347637.Blocks OMA.A347637.Blocks.Oracle
namespace K4ParityPacket

namespace B4
theorem actual_row {q : Counts} {p : Pattern} {k a b c d i : Nat}
    (hs : Inputs k q p a b c d) (hlevel : count q=4)
    (cap : k*count q+(a+b+c+d)≤6*k+9) (reach : count q=5 → a≤5)
    (good : ∀ j<1120,ready j=true)
    (records : ∀ odd : Bool, i<560 ∧ live (2*i+odd.toNat)=true ∧ start i odd=domain 4 p odd ∧
      (∀ c∈calls i,c.2<5) ∧ K4Packet.physicalOK B4Data.counts4 q p (Wire.countRank q) (calls i)=true) :
    rawResult k (k*count q+(a+b+c+d)) q p ![a,b,c,d] := by
  let n:=k*count q+(a+b+c+d)
  let odd:=decide (n%2=1)
  let x : V := ⟨k,a,b,c,d⟩
  obtain ⟨lt,live',start',bounds,layout⟩ := records odd
  have nsum : 2*i+odd.toNat<1120 := by cases hv : odd <;> simp <;> omega
  have fst : (2*i+odd.toNat)/2=i := by cases hv : odd <;> simp <;> omega
  have flag : decide ((2*i+odd.toNat)%2=1)=odd := by cases hv : odd <;> simp <;> omega
  have check := good _ nsum
  simp only [ready,live',Bool.not_true,Bool.false_or,flag,fst] at check
  have physical : agree (fun j => (bank j).value x) (start i odd) := by
    rw [start']
    exact domain_sound hlevel hs (by omega) (by simpa only [hlevel] using cap)
      (fun e => reach (hlevel.trans e)) (by simp only [odd,n,hlevel])
  have game := of_ready (tier:=4) (x:=x) (fun j hj => allImpossible (by simp [x,V.nn]) j hj) physical bounds check
  exact K4Packet.checked_oriented B4Data.represents layout (by simp [n,odd]) game
end B4
end K4ParityPacket
end

section
open OMA.S_oeis_a347637 OMA.A347637.Blocks OMA.A347637.Blocks.Oracle
namespace B3Data
def counts3 : List Counts := [⟨3,0,0,0⟩,⟨2,1,0,0⟩,⟨2,0,1,0⟩,⟨2,0,0,1⟩,⟨1,2,0,0⟩,⟨1,1,1,0⟩,⟨1,1,0,1⟩,⟨1,0,2,0⟩,⟨1,0,1,1⟩,⟨1,0,0,2⟩,⟨0,3,0,0⟩,⟨0,2,1,0⟩,⟨0,2,0,1⟩,⟨0,1,2,0⟩,⟨0,1,1,1⟩,⟨0,1,0,2⟩,⟨0,0,3,0⟩,⟨0,0,2,1⟩,⟨0,0,1,2⟩,⟨0,0,0,3⟩]
theorem rank_ok : Wire.rankOK counts3=true := by decide +kernel
theorem mem_of_sum (q : Counts) (hs : q.q0+q.q1+q.q2+q.q3=3) : q∈counts3 := by
  obtain ⟨a,b,c,d⟩ := q
  change a+b+c+d=3 at hs
  have h : ∀ a b c d : Fin 4, (a : Nat)+b+c+d=3 → (⟨a,b,c,d⟩ : Counts)∈counts3 := by decide +kernel
  exact h ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ ⟨d,by omega⟩ hs
set_option maxHeartbeats 1600000 in
theorem represents : Wire.scalarRepresents counts3 (K4Atlas.classify 3) := by
  intro i q hh k x
  obtain ⟨hi,hq⟩ := List.getElem?_eq_some_iff.mp hh
  have hb : i<20 := hi
  subst q
  interval_cases i <;> rfl
theorem read_of_sum (k : Nat) (b r : Position) (hs : b 0+b 1+b 2+b 3=3) :
    read k b (integers r) ↔ K4Atlas.classify 3 ((b 1+b 2+b 3+2).choose 3 + (b 2+b 3+1).choose 2 + b 3)
      ⟨k,r 0,r 1,r 2,r 3⟩=true :=
  Wire.readsRank represents rank_ok k b (mem_of_sum _ hs) (integers r)
theorem verdict_of_sum (k : Nat) (b r : Position) (hs : b 0+b 1+b 2+b 3=3) :
    verdict k b r ↔ K4Atlas.classify 3 ((b 1+b 2+b 3+2).choose 3 + (b 2+b 3+1).choose 2 + b 3)
      ⟨k,r 0,r 1,r 2,r 3⟩=true := by
  have hb : 2≤∑ i,b i := by rw [Fin.sum_univ_four]; omega
  exact (read_eq_verdict k r hb).trans (read_of_sum k b r hs)
end B3Data
end

section
namespace K4Atlas.Norm
open K4Linear K4Guard

/-- Evaluation points for the two sides of an occupied-zero normalization. -/
def subst (lower : Bool) (s : Fin 4) (x : V) : V := match lower,s.val with
  | false,0 => ⟨x.a,0,x.c,x.d,x.e⟩ | false,1 => ⟨x.a,x.b,0,x.d,x.e⟩
  | false,2 => ⟨x.a,x.b,x.c,0,x.e⟩ | false,_ => ⟨x.a,x.b,x.c,x.d,0⟩
  | true,0 => ⟨x.a,x.c,x.d,x.e,x.a⟩ | true,1 => ⟨x.a,x.b,x.d,x.e,x.a⟩
  | true,2 => ⟨x.a,x.b,x.c,x.e,x.a⟩ | true,_ => ⟨x.a,x.b,x.c,x.d,x.a⟩

def coeff (lower : Bool) (s : Fin 4) (w : V) : V := match lower,s.val with
  | false,0 => ⟨w.a,0,w.c,w.d,w.e⟩ | false,1 => ⟨w.a,w.b,0,w.d,w.e⟩
  | false,2 => ⟨w.a,w.b,w.c,0,w.e⟩ | false,_ => ⟨w.a,w.b,w.c,w.d,0⟩
  | true,0 => ⟨w.a+w.e,0,w.b,w.c,w.d⟩ | true,1 => ⟨w.a+w.e,w.b,0,w.c,w.d⟩
  | true,2 => ⟨w.a+w.e,w.b,w.c,0,w.d⟩ | true,_ => ⟨w.a+w.e,w.b,w.c,w.d,0⟩

theorem dot_subst (low : Bool) (s : Fin 4) (w x : V) :
    w.dot (subst low s x)=(coeff low s w).dot x := by
  cases low <;> fin_cases s <;> simp [subst,coeff,V.dot] <;> ring

inductive Guard where
  | le (w : V) (c : ℤ)
  | even (w : V)
  deriving DecidableEq

def Guard.value (x : V) : Guard → Bool
  | .le w c => decide (w.dot x≤ c)
  | .even w => decide (w.dot x%2=0)

inductive View where
  | fixed (b : Bool)
  | ask (q : Guard) (inv : Bool)
  deriving DecidableEq

def View.value (x : V) : View → Bool
  | .fixed b => b
  | .ask q inv => if inv then !(q.value x) else q.value x

def scale (n : ℤ) (w : V) : V := ⟨n*w.a,n*w.b,n*w.c,n*w.d,n*w.e⟩
def divide (n : ℤ) (w : V) : V := ⟨w.a/n,w.b/n,w.c/n,w.d/n,w.e/n⟩
def parity (w : V) : V := ⟨w.a%2,w.b%2,w.c%2,w.d%2,w.e%2⟩
def common (w : V) : ℕ := (((w.a.natAbs.gcd w.b.natAbs).gcd w.c.natAbs).gcd w.d.natAbs).gcd w.e.natAbs
def leading (w : V) := if w.a≠0 then w.a else if w.b≠0 then w.b else
  if w.c≠0 then w.c else if w.d≠0 then w.d else w.e

theorem scale_dot (m : ℤ) (w x : V) : (scale m w).dot x=m*w.dot x := by
  simp [scale,V.dot]; ring

def orient (w : V) (z : ℤ) : View :=
  if w=V.zero then .fixed (decide (0≤ z)) else
  if leading w<0 then .ask (.le (scale (-1) w) (-z-1)) true else .ask (.le w z) false

theorem orient_ok (w x : V) (z : ℤ) : (orient w z).value x=decide (w.dot x≤ z) := by
  by_cases hw : w=V.zero
  · subst w; simp [orient,V.zero,V.dot,View.value]
  · by_cases h : leading w<0
    · by_cases hz : w.dot x≤ z
      · have hh : ¬(-(w.dot x)≤ -z-1) := by omega
        simp [orient,hw,h,View.value,Guard.value,scale_dot,hz,hh]
      · have hh : -(w.dot x)≤ -z-1 := by omega
        simp [orient,hw,h,View.value,Guard.value,scale_dot,hz,hh]
    · simp [orient,hw,h,View.value,Guard.value]

def inequality (w : V) (z : ℤ) : View :=
  let g : ℤ := common w
  let q := divide g w
  if 0< g ∧ w=scale g q then orient q (z/g) else orient w z

theorem inequality_ok (w x : V) (z : ℤ) :
    (inequality w z).value x=decide (w.dot x≤ z) := by
  simp only [inequality]
  split
  · rename_i h
    rw [orient_ok]
    apply decide_eq_decide.mpr
    rw [Int.le_ediv_iff_mul_le h.1, mul_comm _ (common w : ℤ)]
    conv_rhs => rw [h.2,scale_dot]
  · exact orient_ok .. 

private theorem add_mod {a A b B : ℤ} (p : a%2=A%2) (q : b%2=B%2) :
    (a+b)%2=(A+B)%2 := by rw [Int.add_emod,Int.add_emod A,p,q]

private theorem mul_mod (a b : ℤ) : (a%2*b)%2=(a*b)%2 := by
  rw [Int.mul_emod,Int.mul_emod a b,Int.emod_emod]

theorem parity_dot (w x : V) : (parity w).dot x%2=w.dot x%2 := by
  exact add_mod (add_mod (add_mod (add_mod (mul_mod ..) (mul_mod ..)) (mul_mod ..)) (mul_mod ..)) (mul_mod ..)

def simplify (lower : Bool) (s : Fin 4) : A → View
  | .le w t => inequality (coeff lower s w) t
  | .par w => let p := parity (coeff lower s w)
              if p=V.zero then .fixed true else .ask (.even p) false

theorem simplify_ok (low : Bool) (s : Fin 4) (a : A) (x : V) :
    (simplify low s a).value x = a.value (subst low s x) := by
  cases a with
  | le w t => simp only [simplify,inequality_ok,A.value,dot_subst]
  | par w =>
    have h := parity_dot (coeff low s w) x
    by_cases hz : parity (coeff low s w)=V.zero
    · rw [hz] at h
      simp only [V.zero,V.dot,Int.zero_mul,Int.add_zero,Int.zero_emod] at h
      have hv : (coeff low s w).dot x%2=0 := h.symm
      simp [simplify,hz,View.value,A.value,dot_subst,hv]
    · simp [simplify,hz,View.value,Guard.value,A.value,dot_subst,h]

end K4Atlas.Norm

namespace K4Atlas.Norm
open K4Linear K4Guard

inductive Form where
  | val (n : Nat)
  | branch (g : Guard) (y n : Form)
  deriving DecidableEq

def Form.eval (x : V) : Form → Nat
  | .val n => n
  | .branch g y n => if g.value x then y.eval x else n.eval x

def fork (g : Guard) (y n : Form) : Form := if y=n then y else .branch g y n

theorem fork_ok (x : V) (g : Guard) (y n : Form) :
    (fork g y n).eval x = if g.value x then y.eval x else n.eval x := by
  by_cases h : y=n
  · subst n; simp [fork]
  · simp [fork,h,Form.eval]

def project (v : Nat → View) : Tree → Form
  | .leaf n => .val n
  | .node i y n =>
    match v i with
    | .fixed b => if b then project v y else project v n
    | .ask g inv => if inv then fork g (project v n) (project v y) else fork g (project v y) (project v n)

theorem project_ok (t : Tree) (v : Nat→View) (f : Nat→Bool) (x : V)
    (ok : ∀ i, (v i).value x=f i) : (project v t).eval x=t.eval f := by
  induction t with
  | leaf _ => rfl
  | node i y n iy ino =>
    have hh := ok i
    cases he : v i with
    | fixed val =>
      cases val <;> simp [project,Tree.eval,he,←hh,View.value,iy,ino]
    | ask g inv =>
      cases inv <;> cases hg : g.value x <;>
        simp [project,Tree.eval,he,←hh,View.value,hg,fork_ok,iy,ino]

def form (b j : Nat) (low : Bool) (s : Fin 4) : Form :=
  project (fun i => simplify low s (fastAtom i)) (fastTree depth (fastRoot b j))

theorem form_ok (b j : Nat) (low : Bool) (s : Fin 4) (x : V) :
    (form b j low s).eval x = (tree b j).eval (flags atoms (subst low s x)) := by
  unfold form
  rw [fastRoot_ok,fastTree_ok]
  apply project_ok
  intro i
  rw [fastAtom_ok,simplify_ok]
  rfl

def transaction (b j j' : Nat) (s : Fin 4) : Bool :=
  decide (form b j false s=form (b-1) j' true s)

theorem transaction_ok {b j j' : Nat} {s : Fin 4} (ok : transaction b j j' s=true) (x : V) :
    classify b j (subst false s x) = classify (b-1) j' (subst true s x) := by
  have h := of_decide_eq_true ok
  have ev := congrArg (Form.eval x) h
  rw [form_ok,form_ok] at ev
  have hp := classify_iff b j (subst false s x)
  have hq := classify_iff (b-1) j' (subst true s x)
  cases hl : classify b j (subst false s x) <;> cases hr : classify (b-1) j' (subst true s x) <;> simp_all

end K4Atlas.Norm
open OMA.S_oeis_a347637 OMA.A347637.Blocks OMA.A347637.Blocks.Oracle

namespace K4Atlas.Norm

def rank (b : Position) : Nat :=
  (b 1+b 2+b 3+2).choose 3 + (b 2+b 3+1).choose 2 + b 3

def sum4 (b : Position) : Nat := b 0+b 1+b 2+b 3

def point (k : Nat) (r : Position) : K4Linear.V := ⟨k,r 0,r 1,r 2,r 3⟩

noncomputable def child (b : Position) (s : Fin 4) : Position := remove b s ∘ putLast s

noncomputable def cell (B : Nat) (q : Counts) : Bool :=
  let b := q.position
  let s := least b
  transaction B (rank b) (rank (child b s)) s

def Reads (B : Nat) : Prop := ∀ k b r, sum4 b=B →
  (read k b (integers r) ↔ classify B (rank b) (point k r)=true)

private theorem orig_point {r : Position} (k : Nat) {s : Fin 4} (hz : r s=0) :
    subst false s (point k r)=point k r := by
  fin_cases s <;> simp_all [subst,point]

private theorem child_point (k : Nat) (r : Position) (s : Fin 4) :
    subst true s (point k r)=point k (fill k r s ∘ putLast s) := by
  fin_cases s <;> rfl

theorem raw_of_cell {B : Nat} (higher : Reads B) (lower : Reads (B-1))
    (k : Nat) (q : Counts) (r : Position) (hs : sum4 q.position=B)
    (hB : 0< B) (hz : r (least q.position)=0) (hc : cell B q=true) :
    rawNorm k q.position (integers r) (least q.position) := by
  let b := q.position
  let s := least b
  have occ : ∃ i, 0< b i := by
    by_contra! hn
    dsimp [sum4] at hs
    change q.position 0+q.position 1+q.position 2+q.position 3=B at hs
    have ho (i) : b i=0 := Nat.eq_zero_of_le_zero (hn i)
    change b 0+b 1+b 2+b 3=B at hs
    rw [ho,ho,ho,ho] at hs
    omega
  have childSum : sum4 (child b s)=B-1 := by
    have hp := remove_sum b s (least_pos b occ)
    have hr := OMA.A347637.relabel_total (remove b s) (putLast s)
    change b 0+b 1+b 2+b 3=B at hs
    simp only [Fin.sum_univ_four] at hp hr
    unfold sum4 child
    omega
  have d : integers (fill k r s ∘ putLast s) =
      ((fun v => if v=s then (k : ℤ) else integers r v) ∘ putLast s) := by
    funext i
    by_cases he : putLast s i=s <;> simp [integers,fill,Function.comp_apply,he]
  have tr := transaction_ok (b:=B) (j:=rank b) (j':=rank (child b s)) (s:=s) hc (point k r)
  rw [orig_point k hz,child_point] at tr
  change read k b (integers r) ↔ read k (child b s) _
  rw [←d,higher k b r hs,lower k _ _ childSum,tr]

private theorem relation_spec (z : Bool) {a b : Nat} (h : relation z a b) :
    z=decide (a=b) ∧ a≤ b := by
  cases z <;> simp_all [relation]
  omega

private theorem zero_spec (z : Bool) {a : Nat} (h : if z then a=0 else 0< a) :
    z=decide (a=0) := by
  cases z <;> simp_all
  omega

theorem law_of_cell {B : Nat} (higher : Reads B) (lower : Reads (B-1))
    (k T : Nat) (q : Counts) (p : Pattern) (hs : sum4 q.position=B)
    (hB : 0< B) (hz : hasZero q.position p=true) (hc : cell B q=true) :
    law k T q p := by
  unfold law
  split
  · intro a b c d hf _ _
    let r : Position := ![a,b,c,d]
    obtain ⟨hab,hbc,hcd,ha⟩ := hf
    obtain ⟨ea,oa⟩ := relation_spec _ hab
    obtain ⟨eb,ob⟩ := relation_spec _ hbc
    obtain ⟨ec,oc⟩ := relation_spec _ hcd
    have ez := zero_spec _ ha
    have eq : p=pattern r := by
      cases p with
      | mk x y z w =>
        change x=_ at ea
        change y=_ at eb
        change z=_ at ec
        change w=_ at ez
        subst x; subst y; subst z; subst w
        rfl
    have ho : ordered r := ⟨oa,ob,oc⟩
    have zf : r 0=0 ∧ firstEqual r (least q.position)=0 := by
      rw [eq,hasZero,Bool.and_eq_true,pattern_firsts r ho] at hz
      exact ⟨of_decide_eq_true hz.1,of_decide_eq_true hz.2⟩
    have v := first_value r (least q.position)
    rw [zf.2,zf.1] at v
    rw [rawCase,if_pos hz]
    exact raw_of_cell higher lower k q r hs hB v.symm hc
  · trivial

end K4Atlas.Norm
open OMA.S_oeis_a347637 OMA.A347637.Blocks OMA.A347637.Blocks.Oracle
namespace K4Atlas.Norm

noncomputable def page (B offset count : Nat) (rows : List Counts) : Bool :=
  ((rows.drop offset).take count).all (cell B)

theorem page_eval (B offset count : Nat) (rows : List Counts) :
    ((rows.drop offset).take count).all (cell B)=page B offset count rows := rfl
private theorem pg4_0 : page 4 0 4 B4Data.counts4=true := by decide +kernel
private theorem pg4_4 : page 4 4 4 B4Data.counts4=true := by decide +kernel
private theorem pg4_8 : page 4 8 4 B4Data.counts4=true := by decide +kernel
private theorem pg4_12 : page 4 12 4 B4Data.counts4=true := by decide +kernel
private theorem pg4_16 : page 4 16 4 B4Data.counts4=true := by decide +kernel
private theorem pg4_20 : page 4 20 4 B4Data.counts4=true := by decide +kernel
private theorem pg4_24 : page 4 24 4 B4Data.counts4=true := by decide +kernel
private theorem pg4_28 : page 4 28 4 B4Data.counts4=true := by decide +kernel
private theorem pg4_32 : page 4 32 4 B4Data.counts4=true := by decide +kernel
theorem cells4 (q : Counts) (hs : sum4 q.position=4) : cell 4 q=true := by
  apply List.all_eq_true.mp ?_ q (B4Data.mem_of_sum q hs)
  have eq : B4Data.counts4=((B4Data.counts4.drop 0).take 4) ++ ((B4Data.counts4.drop 4).take 4) ++ ((B4Data.counts4.drop 8).take 4) ++ ((B4Data.counts4.drop 12).take 4) ++ ((B4Data.counts4.drop 16).take 4) ++ ((B4Data.counts4.drop 20).take 4) ++ ((B4Data.counts4.drop 24).take 4) ++ ((B4Data.counts4.drop 28).take 4) ++ ((B4Data.counts4.drop 32).take 4) := rfl
  rw [eq]
  simp only [List.all_append,page_eval,pg4_0,pg4_4,pg4_8,pg4_12,pg4_16,pg4_20,pg4_24,pg4_28,pg4_32,Bool.and_self]
theorem zeroLaw4 (higher : Reads 4) (lower : Reads 3) (k T : Nat) (q : Counts) (p : Pattern)
    (hs : sum4 q.position=4) (hz : hasZero q.position p=true) : law k T q p :=
  law_of_cell higher lower k T q p hs (by decide) hz (cells4 q hs)
end K4Atlas.Norm
open OMA.S_oeis_a347637 OMA.A347637.Blocks OMA.A347637.Blocks.Oracle
namespace K4Atlas.Norm
theorem four (k T : Nat) (q : Counts) (p : Pattern) (hq : q.q0+q.q1+q.q2+q.q3=4)
    (hz : hasZero q.position p=true) : law k T q p :=
  zeroLaw4 B4Data.read_of_sum B3Data.read_of_sum k T q p hq hz
end K4Atlas.Norm
end

section
namespace K4ParityPacket.B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem wave0 : K4Pages.Verified ready 0 64 := by
  iterate 4 (all_goals apply K4Pages.halves)
  all_goals apply K4Pages.check <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem wave1 : K4Pages.Verified ready 64 128 := by
  iterate 4 (all_goals apply K4Pages.halves)
  all_goals apply K4Pages.check <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem wave2 : K4Pages.Verified ready 128 192 := by
  iterate 4 (all_goals apply K4Pages.halves)
  all_goals apply K4Pages.check <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem wave3 : K4Pages.Verified ready 192 256 := by
  iterate 4 (all_goals apply K4Pages.halves)
  all_goals apply K4Pages.check <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem wave4 : K4Pages.Verified ready 256 320 := by
  iterate 4 (all_goals apply K4Pages.halves)
  all_goals apply K4Pages.check <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem wave5 : K4Pages.Verified ready 320 384 := by
  iterate 4 (all_goals apply K4Pages.halves)
  all_goals apply K4Pages.check <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem wave6 : K4Pages.Verified ready 384 448 := by
  iterate 4 (all_goals apply K4Pages.halves)
  all_goals apply K4Pages.check <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem wave7 : K4Pages.Verified ready 448 512 := by
  iterate 4 (all_goals apply K4Pages.halves)
  all_goals apply K4Pages.check <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem wave8 : K4Pages.Verified ready 512 576 := by
  iterate 4 (all_goals apply K4Pages.halves)
  all_goals apply K4Pages.check <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem wave9 : K4Pages.Verified ready 576 640 := by
  iterate 4 (all_goals apply K4Pages.halves)
  all_goals apply K4Pages.check <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem wave10 : K4Pages.Verified ready 640 704 := by
  iterate 4 (all_goals apply K4Pages.halves)
  all_goals apply K4Pages.check <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem wave11 : K4Pages.Verified ready 704 768 := by
  iterate 4 (all_goals apply K4Pages.halves)
  all_goals apply K4Pages.check <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem wave12 : K4Pages.Verified ready 768 832 := by
  iterate 4 (all_goals apply K4Pages.halves)
  all_goals apply K4Pages.check <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem wave13 : K4Pages.Verified ready 832 896 := by
  iterate 4 (all_goals apply K4Pages.halves)
  all_goals apply K4Pages.check <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem wave14 : K4Pages.Verified ready 896 960 := by
  iterate 4 (all_goals apply K4Pages.halves)
  all_goals apply K4Pages.check <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem wave15 : K4Pages.Verified ready 960 1024 := by
  iterate 4 (all_goals apply K4Pages.halves)
  all_goals apply K4Pages.check <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem wave16 : K4Pages.Verified ready 1024 1088 := by
  iterate 4 (all_goals apply K4Pages.halves)
  all_goals apply K4Pages.check <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem wave17 : K4Pages.Verified ready 1088 1120 := by
  iterate 4 (all_goals apply K4Pages.halves)
  all_goals apply K4Pages.check <;> decide +kernel
theorem allReady (i : Nat) (hi : i<1120) : ready i=true := (K4Pages.join (K4Pages.join (K4Pages.join (K4Pages.join wave0 wave1) (K4Pages.join wave2 wave3)) (K4Pages.join (K4Pages.join wave4 wave5) (K4Pages.join wave6 (K4Pages.join wave7 wave8)))) (K4Pages.join (K4Pages.join (K4Pages.join wave9 wave10) (K4Pages.join wave11 wave12)) (K4Pages.join (K4Pages.join wave13 wave14) (K4Pages.join wave15 (K4Pages.join wave16 wave17))))) i (Nat.zero_le _) hi
end K4ParityPacket.B4
end

section
open OMA.S_oeis_a347637 OMA.A347637.Blocks OMA.A347637.Blocks.Oracle K4Guard K4Atlas
namespace K4ParityPacket

def patternId (p : Pattern) := 8*p.ab.toNat+4*p.bc.toNat+2*p.cd.toNat+(if p.zero then 0 else 1)

def checkRecords (cs : List Counts) (width tier : Nat) (live : Nat → Bool) (source : Nat → Bool → Facts)
    (calls : Nat → List Call) (p : Pattern) := cs.zipIdx.all fun (q,r) =>
  let i := width*patternId p+r
  hasZero q.position p || (decide (i<16*width) &&
    (calls i).all (fun c => decide (c.2<5)) && K4Packet.physicalOK cs q p r (calls i) &&
    [false,true].all (fun odd => live (2*i+odd.toNat) && source i odd == domain tier p odd))

theorem read_records {cs : List Counts} {width tier : Nat} {live : Nat → Bool} {source : Nat → Bool → Facts}
    {calls : Nat → List Call} {p : Pattern} (checked : checkRecords cs width tier live source calls p=true)
    (rank : Wire.rankOK cs=true) {q : Counts} (hq : q∈cs) (hz : hasZero q.position p=false) (odd : Bool) :
    let i := width*patternId p+Wire.countRank q
    i<16*width ∧ live (2*i+odd.toNat)=true ∧ source i odd=domain tier p odd ∧
    (∀c∈calls i,c.2<5) ∧ K4Packet.physicalOK cs q p (Wire.countRank q) (calls i)=true := by
  obtain ⟨r,hr⟩ := List.mem_iff_getElem?.mp hq
  have hqr := List.mk_mem_zipIdx_iff_getElem?.mpr hr
  have eq : Wire.countRank q=r := of_decide_eq_true (List.all_eq_true.mp rank (q,r) hqr)
  subst r
  have good := List.all_eq_true.mp checked (q,Wire.countRank q) hqr
  simp only [hz,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq] at good
  obtain ⟨⟨⟨bound,shifts⟩,phys⟩,both⟩ := good
  obtain ⟨existsRow,dom⟩ := both odd (by cases odd <;> simp)
  exact ⟨bound,existsRow,dom,shifts,phys⟩
end K4ParityPacket
namespace K4ParityPacket

section
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem good4_0 : checkRecords B4Data.counts4 35 4 B4.live B4.start B4.calls ⟨false,false,false,true⟩=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem good4_1 : checkRecords B4Data.counts4 35 4 B4.live B4.start B4.calls ⟨false,false,false,false⟩=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem good4_2 : checkRecords B4Data.counts4 35 4 B4.live B4.start B4.calls ⟨false,false,true,true⟩=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem good4_3 : checkRecords B4Data.counts4 35 4 B4.live B4.start B4.calls ⟨false,false,true,false⟩=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem good4_4 : checkRecords B4Data.counts4 35 4 B4.live B4.start B4.calls ⟨false,true,false,true⟩=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem good4_5 : checkRecords B4Data.counts4 35 4 B4.live B4.start B4.calls ⟨false,true,false,false⟩=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem good4_6 : checkRecords B4Data.counts4 35 4 B4.live B4.start B4.calls ⟨false,true,true,true⟩=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem good4_7 : checkRecords B4Data.counts4 35 4 B4.live B4.start B4.calls ⟨false,true,true,false⟩=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem good4_8 : checkRecords B4Data.counts4 35 4 B4.live B4.start B4.calls ⟨true,false,false,true⟩=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem good4_9 : checkRecords B4Data.counts4 35 4 B4.live B4.start B4.calls ⟨true,false,false,false⟩=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem good4_10 : checkRecords B4Data.counts4 35 4 B4.live B4.start B4.calls ⟨true,false,true,true⟩=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem good4_11 : checkRecords B4Data.counts4 35 4 B4.live B4.start B4.calls ⟨true,false,true,false⟩=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem good4_12 : checkRecords B4Data.counts4 35 4 B4.live B4.start B4.calls ⟨true,true,false,true⟩=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem good4_13 : checkRecords B4Data.counts4 35 4 B4.live B4.start B4.calls ⟨true,true,false,false⟩=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem good4_14 : checkRecords B4Data.counts4 35 4 B4.live B4.start B4.calls ⟨true,true,true,true⟩=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem good4_15 : checkRecords B4Data.counts4 35 4 B4.live B4.start B4.calls ⟨true,true,true,false⟩=true := by decide +kernel
end
end K4ParityPacket
open OMA.S_oeis_a347637 OMA.A347637.Blocks OMA.A347637.Blocks.Oracle K4Guard K4Atlas
namespace K4ParityPacket
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem records4 (q : Counts) (p : Pattern) (hsum : q.q0+q.q1+q.q2+q.q3=4) (hz : hasZero q.position p=false) (odd : Bool) :
    let i := 35*patternId p+Wire.countRank q
    i<560 ∧ B4.live (2*i+odd.toNat)=true ∧ B4.start i odd=domain 4 p odd ∧
    (∀c∈B4.calls i,c.2<5) ∧ K4Packet.physicalOK B4Data.counts4 q p (Wire.countRank q) (B4.calls i)=true := by
  apply read_records (rank := B4Data.rank_ok) (hq := B4Data.mem_of_sum q hsum) (hz := hz)
  obtain ⟨u,v,w,z⟩ := p
  cases u <;> cases v <;> cases w <;> cases z
  · exact good4_1
  · exact good4_0
  · exact good4_3
  · exact good4_2
  · exact good4_5
  · exact good4_4
  · exact good4_7
  · exact good4_6
  · exact good4_9
  · exact good4_8
  · exact good4_11
  · exact good4_10
  · exact good4_13
  · exact good4_12
  · exact good4_15
  · exact good4_14

end K4ParityPacket
end

section
open OMA.S_oeis_a347637 OMA.A347637 OMA.A347637.Blocks OMA.A347637.Blocks.Oracle
open OMA.A347637.Blocks.ParityStrategy K4ParityPacket
namespace K4Fallback
private theorem eta_res (r : Position) : (![r 0,r 1,r 2,r 3] : Position)=r := by
  funext i
  fin_cases i <;> rfl

theorem normalization {k N : Nat} (low : 3≤ N)
    (both : ∀ q : Counts, count q=N → ∀ p, hasZero q.position p=true → law k (6*k+9) q p)
    (b r : Position) (hr : ordered r) (degree : (∑ i,b i)=N)
    (hc : ∀i,r i≤ k) (ht : (∑ i,board k b r i)≤6*k+9) (hz : ∃ i,0< b i ∧ r i=0) :
    ∃ i,0< b i ∧ r i=0 ∧ (verdict k b r ↔ verdict k (remove b i ∘ putLast i) (fill k r i ∘ putLast i)) := by
  have occ : ∃ i,0< b i := hz.imp (fun _ h => h.1)
  have need : needed b (pattern r)=true := by simp [needed,show 2<(∑ i,b i) by omega]
  have hit := (hasZero_iff hr occ).mpr hz
  have lin := both (Wire.counts b) (by rw [count_sum];exact degree)
    (pattern r) (by rw [eta_counts];exact hit)
  simp only [law,eta_counts,need,if_true] at lin
  rw [amount] at ht
  have raw := lin _ _ _ _ (matches_pattern r hr) (hc 3) ht
  simp only [rawCase,hit,if_true,eta_res] at raw
  exact ⟨least b,least_pos b occ,least_zero hr hz,normalize_of_raw (by omega) (least_pos b occ) raw⟩


theorem moves {k N : Nat} (low : 3≤ N) (hk : 9≤ k) (ho : k%2=1)
    (rows : ∀ (q : Counts) (p : Pattern) (a b c d : Nat),
      Inputs k q p a b c d → count q=N → k*count q+(a+b+c+d)≤6*k+9 →
      (count q=5→a≤5) → hasZero q.position p=false →
      rawResult k (k*count q+(a+b+c+d)) q p ![a,b,c,d])
    (b r : Position) (sorted : ordered r) (degree : (∑ i,b i)=N)
    (hc : ∀i,r i≤ k) (ht : (∑ i,board k b r i)≤6*k+9) (reach : Reach b r) (hp : ∀i,0< b i→0< r i) :
    Orients (∑ i,board k b r i) (verdict k b r) (childLaw k b r) := by
  let q:=Wire.counts b
  have e : count q=(∑ i,b i) := count_sum b
  have sum := amount k b r
  have cap : k*count q+(r 0+r 1+r 2+r 3)≤6*k+9 := by rw [←sum];exact ht
  have occ : ∃ i,0< b i := by
    by_contra! no
    have hz (i : Fin 4) : b i=0 := by have := no i;omega
    simp [hz] at degree
    omega
  have ordin : hasZero q.position (pattern r)=false := by
    apply Bool.eq_false_iff.mpr
    intro bad
    rw [show q.position=b from eta_counts b] at bad
    obtain ⟨i,hi,z⟩ := (hasZero_iff sorted occ).mp bad
    have := hp i hi
    omega
  have lower : count q=5 → r 0≤5 := by
    intro five
    obtain ⟨v,hv⟩ := reach (e.symm.trans five)
    exact (first_le (r:=r) sorted v).trans hv
  have raw := rows q (pattern r) _ _ _ _ (makeInputs k q _ _ _ _ _ hk ho (matches_pattern r sorted) (hc 3) cap)
    (by omega) cap lower ordin
  rw [rawResult,eta_res,show q.position=b from eta_counts b,pattern_firsts r sorted,←sum] at raw
  exact trans (of_equiv (read_eq_verdict k r (by omega))) (trans raw (of_equiv (child_law_iff (by omega) hp)))


theorem up4 : OMA.R_oeis_a347637_R1.H2 := by
  intro k odd hk before
  have prevLayer : Certified k 3 := before
  change Certified k 4
  have ho : k%2=1 := by obtain ⟨s,eq⟩ := odd; omega
  apply raise (by decide) (by decide) prevLayer
  · intro b r hb
    exact B3Data.verdict_of_sum k b r (by simpa only [Fin.sum_univ_four] using hb)
  · intro b r hb
    exact B4Data.verdict_of_sum k b r (by simpa only [Fin.sum_univ_four] using hb)
  · apply normalization (by decide)
    intro q deg p z
    exact K4Atlas.Norm.four k (6*k+9) q p deg z
  · apply moves (by decide) hk ho
    intro q p a b c d hs deg cap reach hz
    exact K4ParityPacket.B4.actual_row hs deg cap reach K4ParityPacket.B4.allReady
      (K4ParityPacket.records4 q p deg hz)


end K4Fallback
end

theorem OMA.solution : OMA.R_oeis_a347637_R1.H2 := by
  exact K4Fallback.up4
