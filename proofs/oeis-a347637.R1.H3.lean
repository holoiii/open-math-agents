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
end K4ParityPacket.B4
section
namespace K4ParityPacket.B5
open K4Core K4Linear K4Guard
private def certs0 : Array (Nat × Nat) := #[(0x294a52426418405914a41488520c842908509084095,0x69e38dcdef3158f5c6f8dc556693e55739f71f2783e7cca0702ad7e6bf9b74ca18600595b399fe67e37d3cf1d78f3f39f1adce7f3e8e6e7ef3bf9),(0x2108318c6388e4318c7110842109e293e5107fe40a5,0x11f4c773170f9c7bebb71d74e7661c33d562c6ce1b7aade36b9af4cca6504f85718eeceb0e98e8ce68de0982a746c40372a902cd5628b1d5360582bc5b342ca05f758c13402fbbb79),(0xda76ddeddb735cb59841084206800000000700000e5,0x16685840bee9817d56302f00bee91817d5630b340beeb8c10a052759a2c456ce2c71623b67019aa18033569405e54102f2abaf0711c8d117f386e6e1ac3d9832bebcc3870aae4e78f1dbe7639d877539d2e6d20e0aaaf1a6e64a9),(0x4149e05f7de38f04f052b1105105172b38044f3ac02b3910b6,0x19c399345076cab385b63b67654d152978b49d454a5c2d275b44fd1693a08b455604f45594c293c955a34005a0aa023f816b0b4256f0b3d53c36302f152436c848d5662c4091bada28b147c5992a42ca56d1b380e0ab30382af01c1544870a1230874ae8dae52316202ce5cc10aab14160a),(0x70104104104105075041004105d74175c7ab40044e40040f0c6,0x48c588161753469333d9998cc965c32b1954d8c0c8559c2e916dbac627b2acf1e62ac61e62a3631a9890dda51716cbac41638b61d0a1b382ca2d7764c59c2d7750b27f0b59d4e0a622d016b4ace16b2bba67d004d50a013558c0135730d880645544018a),(0x3d0068a5c30f2d000f38b34f3cf6c00003cf00d3c00103d00d6,0x1630de153dc9f8a86665051616313ee5690b68a2a2e895a45151743af81e15660341598d5953ec688ae6cff00405438080acc2fcab01baaac704caac61a1aac61ba2a502c604c3b4c3a31cf4da233d57fc4fa562a6c05c6ab346a6ab6cd7c6828d015f10d0153cc094a),(0x1c0001c0039e0001cd7b80f000006b9ce06f6e0e5,0x5e7b77ae2c1b055bf3678d9cb6c904d565cd673630df55438a14aa8569f1a7a6de284aa1c37c55272842ad9283aa7f5a4250454dab30acbe32ecf04336ab30a06ab68a04ab30a04a9266cc0ad93fdd688c549fceb646f0a),(0x704217bc3c08360d818070360031ed0001b7b5ce0e5,0x598518544998663084697945554b8a2aa83534a0a6651374091f9e7850871449de1ad98161288bbaf5b32882b6f5b3069aad3a6d028e143dd99ce5e30a07a553b286aac2422563e38ece2a3911454a18ea0c2fe54385fcab385faab305faa),(0x301b0340d00000001c000340c801a003390001b0f5,0x1b3e6a252656af5a562ed292bb45cdbc31a56815b40a48acbf394e7274e3f9c5e386d67a8c5556de6d7cd6f9bf45a0522751f1870ba0a40ea13336f6ed16b1479d2fe655ce4ca6451d764ca5451d748b18dcb14c68294d0a32e),(0x4190f001ed328a26c88529484210848c484244630c5,0x5f3d4467513c751788c6a2ca32a29cf1c455ac62309088c6a2235119445f29aaa9d61ce0c2c0c4dee1bd6133b8df38673857382635a7b53f3468a5aaa6052c54e1ac858c69cd1b294aba7cf2f9),(0x7184681622615ce455aea3d90caa8879900323b20c5,0x13d1e286a8a1628508a1f58a36963b08de1e985a611a786163908c4f24210a6ea9dae8de4d851a470e5a2f8a1e89d8e1ce89d839d13a29d13c089d19b8798a3cfba4d3c43a26f2b5722f27be454a91486919919424590245e22d029b3ab8eb5a8),(0x3da7da75685134c39558d6204d13cb51231240f2512842400a6,0xe453c564c0a4d1e52c081269121c65068f3f0c3d8d1e4670158c60740621a44a51c6319eb862ab218a30518f67833799b78337997bdc38065d1c4a4a01ec49128a94e951c705c32f7be11acf08d5ef3c235e73c29c8f0b48a72a8d221c2bbd7a1a8f423390e8567a852a15f342d0),(0xe77505cdcb29d5beb22fa59f1aaa9186dea011f4125,0x129818861d5e66780067b24ca09994d32bcae6b5cd62b39e6b1f9142b23cd16131bc9e001ac63ce58c73d2c6dece2c66258000caf26a5000e5526638f4ef135286a8d2e6ce446999739399c622046115a4bcb288d2218a511a68308622b48d06b38ac032888f34c0690e2538474e71bc00011a24cdd64e71c53450da41c719651c46bb834e2bbdce2c38),(0x41041041000033db0a6bbdc9a37135575567e06d669264b0c6,0x1931bb8ca564431e1800db0d92d70e09934818602d4b4f0a0a32034c678f12800a0636526cef2448e141c207691a7080000b4b3207804181a861a262dc06515a42808030d4589400c31420cd306a755aad37af35cc6e46588d3e813e91a5670f4f62128652ac8600a5a9489390403885792844210ad2bd9d77b89d72c5aee27970bb89c615c7dc638db8),(0x8421084210000000000000000000000000000000e5,0x90131466258c40584830826088c109f1c7af9e967419cdc7231c4c6c61aae69d9a4668b1a2668119c7653192c644190163318c6629986c6091),(0x9b141290421042108421084210000000000000000f5,0x9c392c5c2b8563869078c2c0428812279046086641531215e0f1c0b1a831a431a10da01194199215871d84098199d83ba47737ce021a833489688cd0b1984b246644cc811),(0x3155,0x1a8838f8393c)]
private def certs : Array (Array (Nat × Nat)) := #[certs0]
def lookup (j : Nat) := if j<827 then K4ParityPacket.B4.lookup j else K4Lits.atPage certs (j-827)
private def anchors0 : Array (Nat × Nat) := #[(0x608149372e4c6a42b06112a022a1703082550e55111c2429a1230b9c0e7,0x8218198948cb45e25f625235db7ca9bd18948c0315232d275b99f9f9bf9d802526d276f0332fb15d9b56e45deca535d01d5db8595d7819b2e3091437a97d9db7b2e3dd6fb898f3a38bbc9bf54ee2b65c708da51765b8b6e29673239f433b071cd59566109ecb89d1bd09fcf8ee2e06cc8f13e3b8ad017ee2bb2dc494dce8df514439ab283778dda910e6acb3dcab1433b2d4510c3b1a5c53cdb4b8875b712aae9715ef9d2e21d7dc43abdebb8ae434b8875e6d6c904975),(0x1c14a850a893150a45521657448e3ca18051445d09003000001de195117,0x2e0c336b5c2369abef19323464c8b19322c4296c06429388852d80c85a2f119321693b464c8b14bb151bca2ec546e145778d5d941fd8a8de109e592a366472acca2d017d9aec546586e80ae8bcf72c951b6cb62a36d5dd95a4a6ed28b72b50366478d95b454f33e176aced8c6ba58a8db40632a36f71964a8c3adf6580f52ce31b548d2377766d5234a91a6ecd7431f8665fdee16086ba6252306c700c27b107f2a656def462fa80665dfe25236),(0xc7bc565c18810b06143a5e7af1ea04085c7cfb33e7568c3044a8c0e7,0x3d14d31ae98c96da377113e99921da6f7ace1d3192d9dc3c6227d3325f4c6b1531b454c6d309f067f71623a698fe2d1191949b454c6526d59c44fa66ac5e2c8d7f1cd225d22de835eaf16915f7460d6ef593c736a3d7ac9e3987634c736b9c6d33070d36875161ea299f8e6746f427f9fbc7378547e399323a0a3c517be7eee8da0c6e0c336bcf83e2ce98e6559e39875a5ebf4c737d31cc3afc730e955f8e61d6),(0x125870534a92af38e241f2e1d9a5380002812a58aa2a240093224717117,0x2a570168818d4ac0f1295c05ea56058818d4ae0312b0f11d58c1c0668369d2357efb7a4479bdfe940efb7d1d8593f11acc4bde6c0edbecde1df373e6f1f416cd7a4c81c35d53a0bd2640f4295a4dc2dd2640ba0bd295a4dc2d46f3239f428da1c3b662eb4d0e5ded56d6ab69dc7831b5592dcdaac3af6ab2ff73c976ad4b47c40c6d56792f51031b559e4b956ad576c6d59a99875aa66b5330eb6027d4cdab15330eb68a661d7d14cc3a558),(0x321429500bd1a8228611d0a4428a463801214651a21c951a15239539117,0xdd5fc4bf9e22da378b68de2da32be78d2da5f2c40c7b46012adceada6cfb22ad5223e50d70e9ae390607937a2b7e418252e25162c83809dabf79e11e6f2c59063e73c8303459063e711111ac590607c1d8b20e0201a8b20e031c7b5c671edc2fd15181eff9ea57017d8610c0e15cb8b39885a060c0fe4dc581ea57011ae74f38894ae0201ef39894ac7cced5e3bd623ab3bba43af26e2c0f9f38b3b0c21c066e81ef96377a18348ba),(0x15892672492bd88366b502a17103464ca1e285116,0x5cbe662473417f72f99806ae5f3300ceafbdcbe673abef72f99804ec5eee5f3300cdcbe66019d5f797d9bd924559bc5d01995beeacb21d1c5e2f46273380b65a323d6d6ebacfb28981995b24c2dd05de7b46d1bb16d1804f8dea215b69d379bf78b68d76ea656b35ef303c3332b7039b51f995b25f756286f72cf3038b3da39833fd2d9b411a0b1492215b6)]
private def anchors : Array (Array (Nat × Nat)) := #[anchors0]
private def cells0 : Array (Nat × Nat) := #[(0x1c38512202ca97829870e1c48d2436a101e124c6183224c80185060c117,0xd4deaa0bedbd5536cd61af542964945d8b05c5ed932292c18d50924b30372b163f29ef68314325676a880bc0cc18cdb1c6e69b6785bd03f7351a2c2e3314e8dcf4b1a759b63a88d3a0f83352d9909d0f922b8cdd080c915c959c54e83c917d524270dea709552633b93d47badb1a3a9b4d25f6d831d25ec18c0a3128b148aa2c0d3c3ad515fd05da5faa6c07bd02336b87b93d62518bd),(0x48bbcf2f55725072cb4135c04178875115145cb2d65db50f126,0x2787e1864272769a315bf0cb25aae8647c5c3ee58c319f3fa7f677ffbd7210c743fb8d9684d381bf86450daa9903f819c85b6e60b7ed51cc76629d33ea36818cfafd989603905ef5d0ed1c77da8da1de3c277b6d56964974037f0cc6145e0672bd2c175c58fd429849259603ae2c7e606eb8b1f938fb418a57b8d770674ee6c53b4f4eb19b83351d3ba2938f81a39e14ebbcaade93b0f14cd),(0x28a29129154a4cf4530d670a40820030c94c31ca1a55530c136,0x4f21d93a5eaf49d3c87efec3479dd8a8073aaf4e37c30c84e87ced1d66dad73465a4ef848f87644d91ae371c2e1b09b4bad05a802b3424372bb3d649dfbde11ae76aed8d3b87372c7d66363554cf6acdb733b77751a7aae7b54e37cee1caa2a14ed9e54696eba4bd3d57d4375d0671bf797454892bef2e43aa3b2e5a4e5a2c7e2b7e1862a6aa67fa0cf11c662),(0x1c72cd1cb2c71d25188400c728a0964e918608aee4682996176,0x168177b54c2dc99d79df4ee0c137ceec54f8cdb7341276aa4d039daa9340c76a34729ded53dcfa6a19e826f9572c6b3e3d439a2d4fbe721dfbaa124e417b57bcd99d9f336dccfddfdb067e8fed83ef3d468e539ee3eb5500bc3299cb3dcf90d37ed516a73d17e469fb7efa652fdaa793f617b3caf5e30c32f576a8983c8cbc18e8b88e3f984fd14b3dcf6fac332795e59fe0c6a4237cb5497ab80),(0x29338660668619c28f1ac18e41410410020d12911860434d1a6,0x967bce4c5a87b9cbd5c746ece8c5204d19f1254d39cab3d0d7f9977509d28373ef796c931887528d1eef8491509f18b24db1ce343ceac8cc9fdaa13e3076533467f72158beeb1184d392c79e6eb85a7988c6c599f0b897a7c1f166a4d1bcefa57a810ef6a985b953a9d74c6922bd72c64b1e55c394c4bc99d70b245f04972a3a0e7c2f44e9f07d0e6c33ee847ea39b2aa49a5ad34753629aaa6fb6c535505),(0x6cb4943cf5cb2d35d410864fc5022521a36500c315555725146,0x494fcfe1c85ecf1f8c918a4fb15445928c4ed2356ebfa59199cbf0b7346366474502e62e8674ad9d0ce8dda31a281664f1bb4502971ff217ce95d50a631e496507ea3f171d3f1f032f68c6cc8f4dee8724b7664f62b7321af24b4b8f283f31851791679259f8fa558212b28771323b51462c9d4859bf94c58f73e24097abe840d95bb9f1216caae0f8b5282df8b256f43311c708923433a2a84bac649),(0x8070e00080cf2ce81c2c731024e34927e24f3ce14914e185166,0xef9c85015cf2c7a76fb23d4395e992fa0abde38eff155eb35b057b3f69bd25bd4b2c6975baee0e027ceec540ce4280ae7ba3404fd4b648f3cd39fd647c06fb23272f60af49dddf09c74627391a563e6a67b14aee2dcc96dac959fdfd18d3fcf2fb908319febd1e833fa7a13a7f5f4517b2fb50918ef01b99247ce1b18d2dc7457a4b6ca3780df46e3c907c92eaee15e),(0x60c410c9e51001c950b9900c35d36689634d45144935e772106,0x170b3a3188d3a3588d14c7348d40a7348d664f3e4f908b45a9cc9fe1a55183a29f269a370b0297b4abdabb58ba09a3a27fabbb9933fc76798c6b327c860aed2344ec4fa77899b598defba09d8e978dea13f804f8af6f2ed70684fe4c9f78d13a1379cd8633ee0cbe5554a9a5bec8f84df64715ce9a0b8ab74d05a663a682f82dfaa82eed9d5a1f8695460e5ebd059d91a82de062fa86e8d07),(0xc54310036654920ed055055038e28e5d21da40a49639e492116,0x1331fb06191cb82f9ccbbd77d16f16b28533472248c6a06313e42314377ae67d998fc26120e86ef9caa3437f8c47a6661a1b791cb912564b3d0dbe4231ae7e81ccbbc8bf2f162d709ea1c7ee4f50e7d82895e13988d1a2d38a9d97cf497a4b72a36671e44ecd7bde8d1ba2bfceb238cb0bd10b62a4476e86bec17b5c3617a4b4e5a68ce6f82cd6a8b4b999da29f58b253471d9e664ad993c4d49),(0x44011651fb9958875d6223441cb2cb19f49c2cb2860824061a6,0x65bbd923db99d1d91a4a6f45ec251c5ef8f03f0dd273d364605a28153db1c9fe1b235fb5ba2d1239f208fb5ba24bef092b47be343e8ace9cd195a7cc03fb1a0fa617a627f233bf4c5e569eaf11816d0e391fd8f73c727db1b578a8f26f780d9dc46c45a74a9360d73e5c1c38bfc247e8b1fadce428ace8aeffd07363e8aef91a663e776550517cef78666561e7cab12285be1c60286be32f6f92ef1ba47f647836e1f8d0f999bf5b9),(0xaa511435e88c32000430451238e1cd14514e145145497392196,0xda1e0c79de4db241f31ef3037936c67bcc79f17a286688ea9a3809f0cbb740ce43bf6784d3a36fc877eff236f9f31430decc4abdc68cf8fe7cd1adcbaa6078bdc2b5cd1cc4aedc68cba1cf1a207f056db233e3649e362e8cef648ebcd05de84d3f619dd8a99c7d8aa225c9f25ee91f9c46b97c5c195dbbd09c71ae76a35159ddd58e476e348d7ddd5208fa2b3bf6c6df65764e5f4c5efc68de68fd9275b9),(0xc9434010822200400084456245921490600810934024d3481b6,0x2915f4072147e775211f47ef48a735aa6b3e55292ab26c2f756de5d1a01b959a39b9f27346ff9ee1d432309472bb897a411e4af410c1deef983bd312f849db38eba33a399877576625eb167a82bec9e239d1a377fcf84f8b233b6f79b41571d415f536e7373ef52f2235ea7cedbde6c44d1a3dcc468d72f4469a5bc8a0b2dc7917ba97a64b2e43cfbe4dae2879b56c6fe47cde4dff7c6f9cf8ff74939d1c3fc591),(0x55d5c04de5e866e51493a6e486131c85460c750418a217360d6,0x92afd9f524adf0d7d21c844414acfe162ce86c35ecc83184ac928f9dd8ae048d5d00dc68cc77f02295235f583b8aa458f837311a3468b4b86c58fd45c0ce0e80cfed1ac958b0f6bb85c4838bdb859a62bdcdcc99dd84f19dfa1e7874c93fcc517074d3e4489a37a9f637482dce8c2611b120e110bd1945c1bcdc6e2384eb27b93d78b2c9eee4d3dc82e283d1a8feebc65e8f0f0937fc503c182e0d227e436e70e88d6b),(0x3d190030e30cf5136fa111935d76d145a04d85645105145a126,0x4e4e623460c75c749eafbc18f8ad48dfeeeca67d7cd7a3e2b5929878a74487c69d2a6f2fbfa90ebb544ece569e2067574c40ce9587d0d90ebb5444c5411836a8b22a721df1033a222b9af464b631d7a3210eb8e88a61edcc744530e574e3a489e1b214ac3c23c292c78ff9183c3895b634217a54de28669ed6c50ed64857ca9bd0d78ae9ad4bbbc252a30ce59354a53c03c0826f8bf90bf),(0x2db50b2cb1cd75400b80b2cbaaf5082192185996083413c8156,0x258be3daa5bbebb63dd064f1ed506852bff1ed572ff819d2bdf819db63829d64c248b659256af451b0715b995eb8ed04a74addc6bf49e3cbed94a65256ae833b107e87fabb6d53564f1e288376acb3ee20fcad7c44848693cadbec1a63a5cdf4bdb6be4d196ef88a4c91a553fecd2a8f7a3008ebd18b77163f15976e20dc3620fc8550e3aff7ea9d2f3b00477f163f2cefa53010a1f54e),(0x10810422d10820a2082845664032c90221c74070c7407743186,0x650c7b54021ca274aed12f450e4a34b79dfb54c97ca4cb7dfd2449ef47251b2bfe3daae6be3daa2a2e998eb9d390ce961f90ce979d9483a5f6433a5a3e42cf71d2d1f14db19146c1c8c9f5c269f4cf0c6b9d3ab96390eb84d3d960de92c7865aaba38ae022e32f4b27cf6abb8fb24b46ba379a8d83b3daa0cfe2a757fbdaa4a14edbcb4681bf865aa5a78cf8cb46),(0x3d341841040085db5032541034d6096c999635b35656fa0f116,0x4d2d48d54bebd48d54bd1cc51a5e9f62931d2f379246979b912740e5d033b83fd06301f7c11ff61257ce32d832f4f8495f385b7ecbd7c153a52680d9063039f8946c3cbbdca5fa5dfe059d33971af4d05cebd2f3b177b8ecf9971b803e7d6361fa670ce854bb9d3e3095fec36a9b446666e35e999f99cb8bd9743971b652e9747f4ba7c9451d2e7f2c3f84a31a4f331f0cb55f885ba54326c2),(0x38cfcf0c6738cf018ce78396c003708412eae720165,0x5993e33ace73811ae7cc6977fe00f9d33a32de5e6e74e3ab9798d7cb9c098cfee145a5f31a60798d30b78cebbcbf62cde51798d25bcc69877f755db1f3fac8fe12c66983fd0d86fd4531c36dcc8029d840a750429dc0b7d9a238d197fb85211a5f6e4244697f383013b0c4c693c10d62c5ecaed4d98f17992fa9f926e72faf01f233ce62446),(0x80421010000c00074910010001212010430d344144208010186,0x4fc7d18e9bde6147b9e6750cd68c05f63dc2e635a05ff57bcf63652ff55f2da0c60670f63644f635d13c3a5767bf6086c9b8d3b87d8deb3b8d3b57d8ddf3b8d553fd515bf0eb54562e1f634feceffce9de234e99f7f4319f274fef7ac6740d3dab30a4aded598536cfb8d78bdc9e9af7ec6beabfdd1ba4beec1e15fe6a16fad19c5),(0x19c6739c6738d673ac0b6a5a549529296a9ed6f5155,0x5e2f7f6283f63680f63756fee8d8dbff55ff3ff55e4f6351b7ff5519dee3748ff55169e6a4d159ff566c7ff5515ffee8e33b1a216b460286be8d49c767b31a82eecec1f05bbaa82deeeae9dbbaa809ecc6a02fab1bc06ee6d5da33a8c6238e9d886fbe7827e0ef60f9c9d87d95b3e76a56df8ee3bbe866cc8e144),(0x2d53002053192d32cb49c14059510d4519a995c2082112d1166,0x9da7c066e5c3d708d9fbb6fd207b545c1aa99c9aa52c58fce4ca89a315bf6aa614668d8b870d51d43b818e9dffc066ce9fe0337171e74ceb27f7bd6c10e47d1508f720e82cb03cc0dc5ec9c7daa6f31b358b7bdc6bc5a9cb05f68b1f981bed163f29ef1436a970d4f03306336c73a3bee4ade6d8ed52a56e8296546297fb01e72b140fdf09d1617331650c5aa4d1921fc066d1ec5aa4d1),(0x40430c30c30c21979540872071e60f46338e3c06de44c661126,0x824b9dfa659f0eda58d33676cf546808ba97a75aeeeaa00bbbaa800eeeadb1c97b4533c78a68e8a676f34271cb49f58b1f9f07e9347296eea97ab9e53951afd0eb55a871f967f97ab951af961d6a95cc70d1f556aaed54039cf6daec2cd18adfb1aa74379e12f4589f10facc3467be0337feb18c99693858fcf8d921d3b80e0aeb84d38e63998a092f09a6a6c903c32550d7b),(0x65150d2c810435d21550412d64749249840d40f004610584196,0x2377356a39287a84f8b4452b1a1e3261a97433638fb6c5dfe52d64c27d71aa7f6a88d3e3444ec59bf4aa22465f167f49003984fad354c9fc3ac3e6383bdcc158d19fdb9334f8dc99a7c3e7c1e0c7e08d5babc2cf7dc351ec160b6aac3ad7f4687d8802fe91c7b1001fd1a1f33cf819dbab9ef9c15aadcc137dab4dd3e3d4365b9f7196438cdcf996f5b89f31b2bffb982b1a33e32c3725e961fb2571b17746f8de),(0x8ea39314a6953476911551512cb1d92cb64b5071e54000dc196,0x1df3325f16c71b7fdf3325f3f87ba37dfc062d5268c9cbd83423dc7b9d98d0cb6aa5e2126586e74269cb0fce8ce9632fb3a32a3593fc6abc94ffe384666a945db1a9346586f25e961fac5c56e676cf1629459f0bb1faf52f4d3572dcf89346ef6fe59bf14267f490bbc20be95c1c717ab7119dc7fc743f41e8c5f893467c1e587f63d1eefc0bd339750bd1bb3f172a9ec929d2e3daaa1ba9569854632981664f063368e5f),(0x1ca1d07cd32750730740c84c7210170d77075034618cb28a1b6,0x31c6ff5e1a2f7fc45ecbadf6b83809f6aa5bb60660c680ae75d1a02f8a18bdc38bed163f405f340f34e71268cc0c18df8d5793bbedc4714eefc7bdd499d59a32f9fa2c5347656e272634c7fecb056fc89dc947daaa789f1b24b35ecb233e364cb739d1ae720fb9472ddf346e74b19dc3d31b34fe679e2cd1cb77a3178d08672b1f1ee0c18c96df8dcbc52ba97ac2c075a2c7eb43e746d5324d7f2f5e15cfa86c591ef99d1991b82738763dabb86a19e),(0xb176923974a3a9278e38a4ca74c64c32903511a65441040e136,0x48e7c333566d926bca1835c2ae6ce78d6d56db97cf0e5c192de9258e6bdfb92027457f8a4d192d39cd9c2138e59fe0c6ad3a3163abb83819ea13f941f834f509bce5aa0cbe519534b396af09b62352fc1674d55a1f6a86aa43df30a51a82de3ca4b1fa7632b5750d105e992fa0aba708e3b924bd2c3f56fc59384619df949346c6fb92109c72cd797126877a979b1c96ef6e38235099cb0eaa383961d5aac20b9e),(0x2b4a5714a1915c52e92da32e024504c30942348d1b5,0x3346fd1ab347f0562f734ff097bc37193464c9fd91a0fe0312d735c30299b94b36d5b1cdc38b905c50794c69acf9554254e4c4b5ccd2de6f0d15fc52de23f2ef92e792c7a46746e1aa4f9e7467a80d9ace8c646b192df73a3cceb170af4d5fc1deca47b843ef1973787b832647497a4c9e506e2adcd9aed8c25e9a33e0bd70b34e749347a469668d1edc2135ccccdca5e998fb54a6e),(0x10d51100955201668489c51a18b48b3ca48b3d018a2d6410196,0x2563f58d276f6ab3c4957ed8caa225f62827986b35d6362cc537cd1bbb636ac6a5fb6c6d54d497dce3632a48d795d5e0d831abd1ab747be4d1cd8f9a4e6d51ea78a0fdca3fb9b99a5a3fbb268e80c18d5e8fb7eadbcba3793fd237766bdfb0d7073e7ba392e8ceeba46fe682edb88f52cc79cc46b8782c6eaf61b54963d981c1191cf59ae7f01972787b83d23fd1ab72bb76a3739aaa0beac231d6a3fb6119e),(0x59638d592392189149ada2452c70d11c028340f0e118c0d0176,0x1327f6ad553dc1dee4aec68c10fba35de727ac63374573a791b932c3faf8bf797dd7c5fbcb47fba39af21ced832c9f3ad583b3ad53b6f2a8d037f16c15b54aabacf8d3ceba2fde58be75aa0f7e49657fff5e1b87fedab6d7d6688a4d98b1f954ff59bfc247cb3bdaa22727d66960bfd091f8b3063bb35fce68d10127949b548a9a08e1889f9ed095f7a39a34963daac6e),(0xb50424b1043506502006441d48070cc1d01cc1c71e01c7196,0xe15f7370af58c66cbcdce9f778632cfa8d1bb6acea7b8f58c66cc3bfbaa6d9f58d7797fc5adddad40caa2a08660ef78fbb983f831df34d11ffd06697dd5043117fb9e80cbfbe71b866ddad622be773a71d2b1f2be7888b2397a79b6aca99346cf9804a234d05e67567cc5b0567a153f231a7c7dd1aef2b1f898d2e87aa8d2e77a6cd2e7f2c3fce8f87caff9d6ab9d3c0ce),(0x284a5284357d125294a901094b5bc0a42b023498195,0x1c1b7ef0d1eddd5d5bff2cd1b7ddd54677563748ddd5e03773418d159dfe839b1fd6319b456f83b169ea2bfbb747c26fd01f05ffd0680beac6b713b31a82defde1e9df75668feb1b2ddf58de030ae726a5a31865ab39331bb0cb567267be60c61dbc5cde7ceb1b57df297fe83063eb3bcb1de5aa9fa3f0fbe77967ba39207cc69b67874b1aaa7fe83abef7d57fe59),(0x1863c348f19735228b28d61d11208534e1080d930d6c4a40186,0x13a67c634319f18d2c07e6123ebda18f40dfc50c4912c17e6123e672f45ea3187530d3b9664f0e8bdf719743a7074533238ed1cc5d3fd3aeff680cec3c1a336971e55b2145e9506318ef1f47943fb23034f32b55c6ca617b5c3089e981bfc247ca7bcc551103f7d8d3a37f963a19c27a489e48ae552d3a0f0c321386f0cfd492b7994aa090747bfb23a9b06314824ba525ae1cde)]
private def cells1 : Array (Nat × Nat) := #[(0x24eb0d48d58d24f649b969052d49992db4980163c8d55644166,0x6293e0c883554f16abe583186463aa36be7dcfd360cfbbcfddd64fd1fa6c1927f9d8b8cd9fb7edab33ebf431278fe0d19ba9b0497d15e7dc7d2c8c80e21de9bdec46edcb3fe21dc5ee21fd4c92cf729b913c51b17dee17b0432f57623410c97fcabec3f1df2c10caa3789fd7985ee8c0a9732138e7cfe78aeb278df537d591ac7cb220bf4da3a6e78be0d19b8b87c634fecefff7ac52fd918781bfb559e6303314bfe43ae0b7d6a),(0x3901e234d042084ed36d251eda35bb210806a0841b5,0x68a51230d3d17391b2967756dadc4d927e3a5e078e363493fcec5a9cf23cc2f73865eae623621de65b9967bccb73792781b25e6e627410c97fcaa1e8ec2a5cf19d56a9e37b192fe3f7f0d1e1939ba01cea2f416cac9ee5d58454a7aaeaa71be55ad6a8f6564e235ccb49dd4247e7d1ff495dd8c93bf7fd1dc78a57517a770ec634ed5d8c692db18de0306a19a31d27b92c676ff12f4ee3e25e),(0x20cdd821141030c54cb5d00c24549225268d4a066654d489156,0x1703445ead77a37c500fcc4bcc3f10e86ebdc2d336c66e65f720bd65bd64689d049c6552681ce32a9340c71946a0438eb5508fc7f0d0f258f30f2b85922f8a59da39de6969e6728f7fda268d6a022e7ad02fd6af79e33a5d6fd4269e027c33c6ebcefc37b6d60d8668c0cc18ff8fff9e97d0c7a4eefd4271d6ebd8c9fa411e0c6464fa54dbfbf8f2bb570a3b1e5f1235234fddfad83a0f2bf1646792ea4e),(0x64888022035824d24d4081442055cb15239731f4c745f14a1a6,0xac9a0a39d238706b77a6ad92df68bcefc849f52d0d92a37eac8c991fbae391ccd57d67fe357e4c9e34ce7f41b75f723673d2f6a11ef826d423de393de8b47a02fa043a7a606e0e9ed352c68da28e8c74b73e863d253f077ab75ec9731de73f1fa28bd90ffa59546304b9ab013aef2ab1e94b8f6abc86f3a55c238e22376319abed0b3743318f78daf9f8f985ee0ed62d8d919fd877baf9479bc963de6ec59f758bd),(0xa9d60401232276554d51452f14e15068e38924504504a54a1b6,0x4feeaee42b17663f1f1d9e828e6bf44ecc9e828e2adcd991dc46f7dd8fd7474bd13b9ef59c15898da54fbcb90b98ddfcf77d13bbb909bd13fb85831db93779f19cd878ebb832f954a4a9a5a1339dbc30a871ee7311bc26150e5268ca97c324c8ed52d1c5706b7a88d593705439e8a1e56f1fc593f91fef65b34774891ff9db3f54681d057f7a2eef15ce89417156e89416998e897bc16e9aa3dce531bde6d31b226d3fa1fdf31eef30b8330369fd0b),(0x5d33872d070f1cc0c64280cb3593633441080092041148541b6,0xa2b79fda8c707dc6736424d1a3d9cd86a1cd2ce2b23457f28a68ced1f4992978319de3f932537331f5ab557677bc949534b116121f6b7431e941f985ecc0dde08b1f819831a1d39d5200f67304a450e7cd2ddbe130ea89a3a275a1d3b4ca3386f2ab2e967314b49b188791d0e7c328a545a5d946d14fb9d58ecf67bf73f6c634d2c1ac7563b3f25c1b327c4bd9fbc9707453ee06cac8eaecd2dc0d54689c969ce6d44d1),(0x82bc6a93a745943a64810001068d0e6858724105020c68d0a04089161a7,0x9fda01fc854ab368dae208746df46cfc531430d97e158756e2306347074717ee40ce8e1e8dffdc841c0a9c636979e11f0d993acf60ccd11d19a346ef2457ee2e9f8568ddfcc687f86c0ccbb2334b8334668f54e2bd333752f61c5dd84e3c347b554ddd2335f11db5a05a32399199c79562458b97970646be5775346620ff418219d1b4696e3cded317fd91d18699b64f75591afd15a31baa90479b19ed163d5e8d73eceb81a2b3e5b99dffa2abccd1),(0x4938d26c63124926575cd6cc2265041143122042490003501c6,0x788e3a5f8b23eb339bee4b3f4a9e0c6737dc709d1f7cd2d3e239eef21ef4e4dbe5b9f95c1b356dc927b835b8f73951bc260d6ef5e18a19323e1347f164b7df72117eeb47a7e2369e066ff8fdc371c0cd476ce3a82be8f4ffc86fde6c991c5ec991e025ec993d928f4eed1f1feeb4037289a34177329de13a29a37fcf14332b233b6f14317b02da1bb45a9cc4be1a68c0ce1a68f54d9211ee8f6c38e235cb328d793318d34473984e3c1da36b98ea),(0xa84e3cb18a19618648f5cf7074430c31c71c71d10cf90b1c6,0x80d7925a46bbe1947836e235740371a331df5a95455233d108cfbd01925fa2f59324ae0c1aded09ab3a3b024ad229e241ec0d57a971735562e819a314376b7b0354aebc898b1fbcd8198b91bafa0dfb72403f163f120f6a15be299f52e0e243d9fa447e7f69a68dc2d34d1819a69a334f725416696e4a82cb71cecb1c7679d9ab664f1b256696813b1a5fa033b356b26cc8e63f564c879f88ce4683f88fbecc46),(0x28134908a9f234d19f28a7c114200054c480000004240002206,0x25a4ef8848f9523fc35480ca81eb753e0662a073d3936c9154b05df1091f7f306300d51932353f57dee67e7e7da6588cf7890fb8a65c74487dc52ee3b41b6329d495df97dfc7b9232f024f32b55c682568e53a92fb9090ebc422c7e7e75ca037a3f8e46a88c52ee3a489fb10a4b1ec7e254de5f6ad0c2f2a6f03326f15d303360b4e0c9dbd8fc49ddfa354619d82f4137d8fc49d3e6a5ac957d3a2de245de2fe24a3ec7e28f6d922a),(0x3c71de5d53072533cb01048f1c32d71d00cf5a11d248dac7176,0x40dfcc55112c5ff354f27d49d2fb9089c22ef196efaedf9d07e062d4e363eba79c247cafffcd5953e2b5995399b5b7edd0fd8011d2b77dae8e33a4693c7b548952f3215b38e979869a5fa56cf14e869c53b6d6d922a97995eb972c65b8ee46901b56196bf038e34aa7db2455883f7a3008ebd1c2576ec84d7bfdf993a5e660a171d0a1f76998ef219523aa850f950395eb952c6142f14e),(0x49649269676579b6d27e17ac499726e5a9617b1849599dc00c6,0x4cbfdafd9436c9154ba7c39d008f0e760ec50dad52de77ef0c4527106e3a64be0666d1a30432dff4f5657fdf8cf3b9afb25ed588e786740a07cf5d05833f98285c75fcc2a5c38d7f364949c51cdf11a28c75fcc96c63afe6e72e53a5f3e5a7e43068a824a2968bb54bdcc462d1788d2d1f2184b946964fd318679d7fbccad571771f713843648b1ba37991828dc02d3a23033b8ed0694de78c8cbc18cc229848bdfc6),(0x11900d21924452275c8e240d045405514513345394563398196,0x11697de698778f5ea33ce607a8d7797fc5adddb1f7746726299ed8da3f71b6489a298fbcd39b344764d1c1db6485fee246f2fef2fcfdc679e0ef0cd62f5946e1628495dda3c6e64be0862d9c679dc2c1b3e7aa6b3e5564a9a5bdaa5f5ef6abd198bd1c74bcfc39d883f953008e88af9e20dc75e8e1257ceb3d8619be2fbe5dfee008e977bc33a5d8ffc8e9dc5a4f056847056682e64d1f61864f25ed8bef81f7e0997b32eff0b2a891),(0x34042991c282aa96140810a702852a90004102c6891210b22120021b1b7,0xc998e93b6c933f04ca634edfc3634ee3ced5db280cee3dba3e2fc06f919e75537cbc313b71ad72bb7c913f92ff8143231648744eddba43fe20bedd9b977511b827511a277f511a086c90ebe4705e2e1db334319d827518c2ef74989c6ec0a310eef8d3bbc5e4fd35efc91afaafdb2ccc3bdb24557497cd166fa0b749759c2bed19e74627a91ae89e0def213f067f71903c41b86bcefea5acae5e6cd319fd90a3760518ef8faf),(0x10d10d24d0003504043595323084d031860b50487f74874d1a6,0x3297f5e1a0bbed166fe0bfaf0d05bfe8cf3e9dfd19e7897ffa33ceb27a46cfde91a808f9c257e4cd00df4d5404fc135234433c69d0ae7ce12bf2667f2fbc685d18c471f69731bb0e95b3d37bc526470df7cca7ec2ee9bbcb028c7bf91679c99743a346d02eec5e1c899ed3b31c972667aeecc5e1e099244c772ec96d98a03ef3663344edc6b5dd88dc792ffce181462276edfc881c417e70d98851b9d33b319ae89e5766d47fdc10ddc8d23),(0x2c0048e086c98d1a484922510a912a0428502385052244a8e2038505187,0x26afe69b8f4fb2d9ded55d0e68d1ed9f1bbf3397cbd4b8f5357e4b5e9554954b18e50c3b93468c6a683016181bfc247c2207ee3b416f859f119217d0aa7e3287cf74663527486dde438e8f6cc7f1f3fc1ba630cf39c9a3fbb788e80f51bab7fbc37fcff6abc9ef351b7ff19e7d23fc679c6b9f79ae70345673d456f3fb31ea16fb1a0ce2d15fff172fa2df6837e3439f0ce25784ff19e78ecfd46),(0x740000101aa3800d012933c250bfb13582d904211f5,0x23a6652e1a572bb82976dd06276e4674047c35e95ddcde33dc7398760571a68d86c3cc5bfa432e487e77ee62dec74cb01c123e8c4e66347b9c8ce9a58b4aede46b5e16bd0de9d8bf68d1bbe5954f5d98a5dc4273c10d92751ae73c67acd5368fbd9e38a5750bd16f05b9467bc18ce6cea1cf328d60cea1d9656f4edda343fbd64b4ef51ad7065f519534b703509a33fbdeb3884e7c767a15ea3da94d18a1dc6f1),(0x4460387264141300561102840a170a0408f1c78f1726b88972288585197,0x56ebd921d788fab8dd98587430bd0cda0c450ccfaeccfefbace378c3a7c0e59aa7c3e0c7056711d4f3dcf3b4f19bff8e239d6fd1b2341f287cf746634e9efbbe48cdcf7fe8193463a65d6e1a273c9fdf8e238e9c38b8689cd03c0cc3268c9cbc9bd20b16f570e1bd64a5dd1a272777e6138eb75ee8cfdc827cb0fdd19de8cefba37b27d8d579d6ffb68d2fca1f3dd189df7d22675532b274a361a3dabf489be0edc0e49a33fb06382b72398e7c7dd62f601cf45e),(0x44c78421c4119134e03c73d8508b567590002444949183501a6,0xd0f75ff1be73dff8795cd86e84d9efc837eaae1e45462fa40f5157d159ef1a37457f0ef2c8cb9bd86847b819831a1d3be3f3e873ee68314325a73a3ef419fd8319d1ba399f576e06ede342777cd5d5d9cd8e68eaed60caafedbd3b4267cb7ed09bebe23357fa30a8ced1c445ec98e47f6372f1d1f1c9f946d5e393c10de8d0fac9c37b3f70ded1051d28d41375a3469be8f4683c0cd011faca3404f0634057f3a0d017cd03c69a334ef1e4a7eaa68c6e946),(0x4d840c1cb4cb1d43c0b5f30835b25978039951d95e1095891a6,0x901950386ea4a83dca0616472c17f44247cfcf711b67258f69e893b7b5e40c9dbc0cc852a4eefd8bc3274f074a97d893cc619a3766d00b657ea5ea40cc52d5a648d710abe0da467b966d88de2dc1d20ba1922dcf5227e834d1a457d05ab47add9c17ccb192d39cdfd207734b5832af3216fa0386f59ab774689cfed1b5fe902f9f1a36bb77868dbe8d8ff46f1d1b7c18e0afc8d079e379da79b18d1a33bb31ba47dc687c97fdabb4811e88c6eb6a),(0x30d1c642765029c60c41980055041781940c61b40f5d02d01b6,0x27c6ffc86dedacb21c66cba1c548d2e999b9e998fb5434d14a985d14aa14482bcc57daa3fc8d7cc5bdd02a8a941fd145ecb0fcaed5c8d5fc1d95d8f91bef0437fe3b5e58be7f470fc8cbc52df474fcc27cb45d5e8e2ffff1da7313f033a53052c3fffa435e593e764679dd1bd902c570d2c5f067700941ab41a6f737e216e589fff4955e2cdfc8e03a599858ab2497abef271f03650caffcec8cf3b6402548eab57dec815eb8695079a11a572a47bb2f0cb49cec848f),(0x40958f41520095494a04b1831b68c38c633b0e31f5,0x14627a31b12fe5779af0c2a7d4cd1c4bfe09fe9147831aa9ff9173d5f792ffb555731f05f6bc346330b2acaa837d57f5966f92f5235f05e2549d019e4bfa8d67b51fe6851be15f68cf3981fe8e17c5b7e48d79df746759319f168852aef2fe845adcd67d829534bea2f0c10c4fc48adf0cc18ff09077990ffef234f2a5f6ce9cc9cbea08d0a8f8c234bd3f60d52ec7e53a0cb49f9484a39a0bf29d07d86b9e75),(0xd25d62d40d98475989541581782c5cc1d830071030c3101a6,0x3c27d6aa0b7f719e7d3bee33cf12fe8e0ffc9c5d1c3e3a1d89a30a9f2f478e47c64c6f1d1f97694697a78756d58e3f0ec7238f277745ef16f6393e25fff92b3a027831ff1c3716857392dfb21a7c13553ee37bee8df826946ce1831ff1c37462f2d173dc411cb47d6e9c1daaddcf1b8e6f916fadd7a317e5d8d24e8e20feddce26cd9d3374691dbbbc03b2aa69e67c8d0bc89bfa3b3eff8dfbf019e4b9ca33be770efe8dfbf59dda4cdeaa77690a7f019da33cee8df268d9b),(0x24515d7ac2404975929096dd6542cb18764d21d75135d45a166,0x4debe6c2e81cd85673dba2403e202eb2a4c407c18fc4591f84c18d02297d1bd74357193a6900ecbe7a89aa5a19f897f80f50cfc213c5ed16bc64937fb6c0a3164acb634337c18ac91017f50987101f2017dd857a4c80799c4af4990bf7163e48abb86a3df2568c053c92d70f4a978360c7fc861e80ff8e17eadf7786aa68dafec685d1b7c18ff8e7f87519de88dd23ee33ce8c6d065596a0d15ffb8b978dd864ab2f31),(0x6185df6186316182c860f514a5660c94f54098f9cb157955126,0x2576e7a8d1b9deb8ea345e74fea6cb453a7f456730ead96601c63ab342fad9363cd03eb64b7f2fff0933b7d6c945e2a3f4916a76a3fd245a9d32d968b198262f6db25496c6f92e88c5d234d4755f06ddd1bd798b0324805c364e5cdea26a96507f19417dac6323360c62904976ad8f927dce1ae13347aa17f95b437f673c3f212f943e4ad1a1cf8a5c2f47a3f920b61a1d2a7596d43cce3a8a5f036556b94d14fcaac7a),(0x7511d50cc307b031c79d56430860828d229319274b9440021b6,0x319edbb238be91baa719ca498e4e5f26a5a74ef5dd8db7ab83afaac50eec68bcd71dd8d17c54bbf9472ffe092e932f9c79fd64c199b33ff8752cac7e4d4b98bad3648f3b878fc828d2f84243c993d3a41d32cd19de4c57607d7ec38bea82cd05f57a394fa8dabef402f0c95472c4b7dbecb257d86e0c35d66bedbb4721cb93e5a96203e402f1d9201f8c8a7b1b273f6fd1540748c18d3a31fc7f7e8ae12c6a9c3e452b473c6),(0x5c742041702130c1861c208748da5148924821b8d040820d1b6,0x815a8de1c351e4c4e814e9323a0519f75011b1d1e9c121f364eb74953d1ebd72c60b0baba3e5f686317933ba3f9fa86374681f54e1e93afe8d2dc5ef45b8e33663ce05c6e9039c774818e8a7d2e04e2b8782cfc82fdc28e2e1f57b6c0a9c52f26d778d1bbcdafc66d1bbc0cd05f7856de341eb97764bde688e6b5cd021cd585c04fb95203ce0b57def2be192a8e59b5fefd858d033dfb2b3568dbf3b88d1addbe51e1583644d1),(0x2080e1c20c0a803aa8a1c3870e212478da4242c934a278819406c91d0d7,0x1d20938ea81adcbc9d15067caef11a08684197454807d46ac9d64e6d1f5deaec832f18dfeaa11ff24aa0a697db7c9e47f5f93ab6617373f6d433d9a9f07759eef9a3bad52dd53c1dd63b604976fbceabaa3d09d754fd43191a4c4eb2121e9d37b7551dcf9a97b11ae6121e8f4ea2766e7d3b370efa378f41768631049784bc9de8d5fb35896b98fdd01fb8ea64043ae1a6afee26273d264f33090f262f233a6f1e410d43),(0xcc34d3cda5e1c825d38e80810024939691da044087991861b6,0x5094641dedbe0be9ab4a4e8a351e806eaa121e63be5d2a8ad2cf95516491aff6da46bf88fa7e0da467dbe49a7f4a40a70d2e87c3256ea0d7431af45ef48fb236def49e07031d3fb43d238eac9ac5d193a8dfb41df033366d7e0765c2c8e2819a048fe8a1d69277819a0dadc74dafcaebd05f6f365d0e90ee5258cba1d21ddb467bcba3c125cdedcf651f11a692b3e4f58b0d1b4d5f42bed64dced6eda47ef41beb27523bdfc93f770dd1a7b8bd),(0x7c20cb19218a18260a9922a2adb30b4008233d476c0d50c71a6,0x620fcad7f12349f6d679aba76c71d04300b446aedcef4182195439146967bc4c696939c505f719c6d19c99e6a9177805aa49a2582e7141606fe45ce9e74fed67c69e707746580e7141757de7e7c56e3776e67e7e6fe76293163299f3f3b14986949ac638de43ae959632b477ac681fff18772a6faa8a1a2678ca9bc0ccbb4a6266ba606682fb5fef6a87a9cc957d3a551463192b79173a79bbe462ecd6348d8b3069d6348f6c6918daa8c339e),(0x7525441211104082115484047022cb4d460b4cd1890026921b6,0x25dfe152f364a0fd8619b717df3e3063571aff2e87591a5cfe26f52a1918c27bc887e57fde6ac1d8a1929a32a8f2bb831a5bef77a0e57fcd4d1ba37805ad01c1d831bb8d53bbcbb8b0b746fd334b9a5a2f2634b17dc3d6e8cff964ffb55d13c035cd746f00eb360ec18ff19e72c5f2efa342ebfde196adf4acedbef0a378b3063bc28dca57edcc5ecafff9b472a76c62f62007477456ee8a5f622b675db0d278f06d2982),(0x924c7841e1000c10104161aa82043c8c4051a68b0e1c40f0e24385301a7,0xbe5880fbc323164834beb1e4f740f30bf00e89d834f90745a5f28d83bd183b86bbe3e91a6069c6a002616e3a517a00868f63b17a617e200e9877975e8cff983f80688d0431031983bcf20e703c7a314531f28d2a6f2cb2ad1d335fef30b6a879113e19a0023a5fef0676dcd62e0c6d0c7ae9f38e57c1db962cd7418363bd8e8b97d79f8cf397afa00252656de03ee31153a57cfd638de7c72a6d161ae69e7e33cf3e601291a5dfe2d1881f3eb8eaf)]
private def cells2 : Array (Nat × Nat) := #[(0x1c75c70c30031d095794fb17859d4847a31130830721371a1a6,0x2ef8e65cdd3d03949b9afa799b2f0f4ec553469e752cddfb42c6805a99ba86948d36c740ce9a73af233be2746779e787c6f3dcd7dd19c131af3dee8de2a7c8cfca2f4cc8b9a5dfe32de0c64d8cef97a3ae59b3a0de2bf0632ea7e89945d058cd19ef64834b9f83d37b9dff06203a038eb71bd8dfa37731f64b71bd37b9df22bf740753aacc17de62934bbc93a9d5664a6e9642bc97a0023ab51ad73d6a678431494fd02bb67ae50034bc519c9caff8b4aa9078),(0x15149c8ce14004524e6ce3845071c038238e4a00820024821d6,0x96eba231bbe779621cb18adfb545dd2b7f340f99d3b8b1b99fbf9806c5907b9d3bba31ce73a6718a37418ce3b6e780c695d3e031a568ee8cd59587abb20d7034f06b544dd2b36cf35e353e6bde32c28df92faaefa61de5de91a17c2bef1ac7303cb0a37d3a4ba2f15ae5f1e83d2365346f96668f12059cdb8de4d2bc578b13cc85673332f14ec8f6fa16fcc81664f893a87c17594177c51a0d3e35cf123706d94d1),(0x70c42587131854055ca1d7482d12ea51851d2d79071e490f156,0x9dafc89a1a58cf67d851a152fb5e833d2f3b57ca467be44cf65f2919efdf33b5f3d874a4677cf6bec2f7be67ade908d3b6f1e428dda72c620bfd58edf9459e97e532ceafbfb0c72caa2d67c7bf71c8cf7cf9831ab235ff296e8d52f57849d1594f21c75d13d4a368c9b732bbcc8f3b82189d11c74eefc877ee8b48df4b733d0435d340b4e0cee1d8a3418facd5a58e657cbe5d1e4c7f976cb9bbe6a51a3a4e76efb924273b7f3b87ec8f439dc7e6e59),(0x3f2800b2670e110e4cb93268d8971070c08104420842106963664c43187,0x2ce78261f726d0e673d9cc42c0ac9a6f79b20c78ce48d435f8952729682cfc35505bc18fbc789f0acac9d946a5d013eda967a80bf5234a2c2b9e2e6ce19fcbf1bc3c2b3cff47aaf96238f17a5e2bc6ecfc1e242be595b78dd8a77c8bbde2bcfc7e64293e3c16297afa0d3d974197afbc7b9246b493d062ccbfc94693e7dad8116aee42750cee2c05f63dc2c0349407077831a0868efb4511f1beac96dcd2c49dc592bfc59831de46a7c18da05fb2f0e657d00191324373b5713c7),(0x34400010034870934036e2507241c81034c30cfb8fa4f4c81c6,0x28dbf3d1a5fb6b22d73d23d8d5c23c18d0ae781c5293d1d532a7f38d37a387996d1f0dbd1b65c0cd5ceda1b2c76393e70ec7b6b603b21a3e01231d459f70918d73ee48c7ceac1696b36b68acea9ab363e8b5ee113aa8aff6b63d62633bf45be5248d0e7ec5a1784d4ad55169c94ea2d78c53d5c133476502238ec2250d3c96c9e6a1a798478c593de407f2c3e1774f446eec7974def7a464e4b6dc2e4a343ee585fa4add4db248ec),(0x20645f59244f1941440e5675f5401d34451d50d2406502921b6,0x28cfe57f0e1376396ee13ee731b06473e192af590f7a1cfb57247abf84dc266345f1943a7a97560518cd840bb266c205e57fda07d1eae0da95aa9af7a38d78bd103680e10cbd1f1c977e80e281f0c269e283d227e80edcd1c677e283d22bd16bd1f9c1c4dbd1fbd229da6aac9b48d747f7fc749090f46c7f91b9f7477f1aa8d9e5f7ed355eabdd1fdb4677e0abde4d2efda3d7e28e8fea9da8d9ff05bcd5cfb47176b1b77a0b7934b357aa7a5cb0dc2b70ad8d2f),(0x1cc4453834145066cb48ea1201420d24500400421820d1041b6,0x939792d9a225b19658c441433c681d74d40cf642225e112e24f31c6e0db85b1a2f8ca46bee374e919f1994237d1eec2b468e0e8e2e98487b851bddbaa463e8e2ebd5e1b5cb9585f0d8153e1e4ff239746ef66b417defd968dd5346b7759468e0f52c2d1bff346d1f86f24237f54ed02f5becb46896b94c5e0b73aa55ee6f54eb5ccd85918fa333a4b0b465f53b465c9eb22c8e8caf5b5519be162),(0x65901965f8de50c31370f6544974d35e3b30ada4ca5ce6da126,0x964fb8a9bc32c97eda4b8f70ea962fb8a9bc32c57eda450e5bbf555db1a32fb65b82ed8d1f81fc4348d8f95ff9f1786726746adb59d1aa5f702bb3d2ddf2934823591fe0337212934aa58caa7c649a32cf7959632d27b3848f9c9e93cc362cc02a11a582f67091fabef7f300a4e695df97dfc42a2d4e5f6049ff12aac76d958795a3b555244c9cbca4e4234fcdf23cbef46991a489f630b152b4f0abd2b0f6aae521958f93938bd),(0x50f11d39d59d149000514f1558619a08b49b29a6ca2a75c6196,0x357de60ef38d307f2bb17b03cf1e2d5f797f780579a458bbc681c1b1cbe9ff251fdc978bda33be681e5e4fb8dd3ca99151b3e601646c15ce377ee71b61d33277755340f2ed7d6a977fd883103e7293ac7bbec4eee5274d5340f2f30b6165d1f1634b9fc5c6a5432d56f114f2bb8b1adf79e340ecd65bceeb574ccb7de5c677cca5dc4cdb23bb9d3e196365b2df79f210f7797716165a2f2e58cbec8c9d76ffc8bff4cd76e5c677dce9f2e6),(0xc34501555144e14842700b18e1c24025cb1971d45142c21e6,0x121df9a36afbf7ac58d034f6add486236c71635f55f8fd28b30e7de414f07661cfe47e9f8ad72fb8d0bc1dd05b72737c2b16f71ac76736acd525e78468c6979b9d3ed7865dfee1881f3ff22371967d234bbfc18463a5e9ef9d065174168d2c6f96d54ca91697618df8e11fb4915c421ca2f596c7b1d6a15be629efd1c3f30ef71ba383b30e7da92e7d1708e0a345a210fd516a7b28f63a94269cc2bc5afd225f393d183b86983fa8c6),(0x7250d35d34dc9de5d75cc4dca509e0919435824432328500116,0x13e0f5a88b5b9ecf804c0648ee4073b32be4c5aa681f0a134676be4559a153e6c1aa7a5edd91c5f19e727773a0bc3340f140826167a5f6519667a0ee314064eeeb31c46e5b1fc7995f264d53b5fa288d9b9a079e8bb7a47df29679e834a985955552487995f3b5724ead5f796ef96eeeced5ef325e7df3ace59f818e939dbbb2a359f32be76ee488d3b5f3b87236fd8e979b354edfc5a770efe90cfea1a2a34ee3cbed76d05aa5bbe5c963c546),(0x1a85039549e48d15525e56b7ca19a0ce4ca4ca39628e7d3166,0xeb40b290fe8548128e5d1f286e00243d1efb2081fc1bed242fd6394bb17561a3f3a3b0f0768feec3f48e8e0ff6402e8dff3ef0f86e6eaea9f05f2bc34677a91a8c8fc17ea342f2968b2fc356283c5a8b2fa233bf0768b2ef1fa3f10ff229d20b4c8db5b45673ae83d98f07cd8fe057dc507dad90760ef02bed15fdc2a9abc26f978614ceebd0651614ce151a80bea91a15cea36173867f2eed1a7f11f0b8f641),(0x35ec0815e8926d220d26238211730b614710410400880103196,0x36d79d00aa8dd89b8dd0a93babef7cb18b259e8d3b834f985ed70d888d2a6f0330680be2230a7993bb86d3c9d3d11842392af8b4958ddb824bf8d1ca7ec9f73868f3bf8db874b3ed0c291afa46bb8d240f943e8a3b1ea92743502be43be165d0e2f7562873f24bf2baf90afb79b033168eeb8f3fb247f70eafbfbed62121e910ebd1ecf0db73f8b37882b8fc245c581cfe2c4ee10f8d281f4095576301ecc721d5883c958dcf925),(0x10580e80b0a01445411626d2c32894c92e4c892c040705c1c6,0x132ffd8d9432b272d73b6b06307c679dd25f636afbeead92308e410e16872317fd52d5f231f1454aa2407283f11882ddb1f634aa7cb21cb5cce4caef239ee0860c63e759a5a4fd416206302edf6519523f467dc287c02540e57ae92c6540eeb328fb8c786a9c9e7402abd92c1720b3e34f3529967d92c0720b271f413286fe754652663a412f57dee67e7e6437698b1fc4f2424dca5dd2449586649528b6dcf06e7dbc53c0c816f0f90e9587a0cad513a7),(0x5610cc3130e14c33110d841040d46668404f6000003661111c6,0x97cf8199b468cb17c18c5af6358ee8cf0e342a5e7c677c1bc571658c2a7dc35e0c6bc93c19d2d3f64efde58cf797cfcf9aee832dcf871a329ede4c5e8cde0cfe04577cf871a593e0c6f633ce0140c7632c60d7397abd06066590f0daaef2ee1084f746f00b3501833f834b11caa33df465b5db248d9795ffbc6ac266e58fe2e19a8cefdd7e231ff907ff81c2c6b2dc3eaae9c0ce804addd82370add27e4590e26b72939a96332ef2ab8509),(0x584649356a627d224020d3971c72295c30cc5d5321a156181c6,0x8b68cc11c4cae299f191a5f9eb17c925272bbc591eb9a43f6c8f7cc97c5b9b270f2fef06306c7f08dc397d7a2b4ce6c345e696756b58086a9c1ab176d19ff143c591e3c15d36a9327814bd97f7ff4873e57ffb20155c2bce8b40278669eec25ecd2dd84bdcbdbe4b86d5f78140f9d93df66cbe7caf9e94b1be6fc38d2ec779aa682ee233ee5c5e192a86bdc24fc32de381e5cbefe431f2bfe2d2bb631b7f067f0632df773264f735f00bd8d3f8a197cbf58d33b9af8a1948487),(0x810959d4c86501d790b198b8c1f5ce6ebc12c12892822ca20c6,0x4877e879da35d1bee34c0cb73cc27068d335cb452f33095eb97a38b1979ce298cf8f70ec1610cbd1de33bff1ae81e81f37d1e8045a5c345a7de34ba4f88a1ac67fdc150ef2c681f89593aea819b2da05ac938fb398778318b5f8eb3805df1da96330300b11ba971c6b86bff244f77c7a2277e342e619ec9dfbce33beef6f646986797cf91b8d6fa337c71ae8de617e5e68f63997a430479e33bfa66298eccb197995eb9823b3946299e5e69cb1),(0x79550d21d58d01d35910d3484d71d371870785461c1e15071d6,0xb3988cb6e6556636737281b8dcc4ccbde29c2302f3aeb38f0b9953ae6f0dbfbccadd6f229f16bc1bca6340ef24f29fd27b81c06f5e4bde7de4f19ff1e8f9bc90dde0bd3cc73246772c7206c835e0dc891a0d79272062bc178f728cc0c19dd9258de77c19dd9258de75e9658cc81cce9e8754c83dbf9db634fef39e0c6f31f076fef3207e1932fbd03b0549b9afb253cdfe4cefa769e6e526678b374675d93bfba37854b9a4271de7bd324addf3e2ccece419dfb6b063738d53981ba33ac),(0x95585038b79e66255492940cd5279a58e25915989570600c1f6,0x1c332c8777e74dfa5fa2afe23fd21f7c3379b8fa7ff204f8faf7dff71ab1f5ef53e41decbeab8243cc3bc1ba96fa441ef3ffb46d46e27570a6745e7ff261f749f028153f7923fea5be6bb6fd2b833bbe6bb49ab45ef067f2fe72dd060cfe5f6ef3efda4b4e3d1e5f6e9234beff88cc46ba4fb51fbcd97dbb68733be6fb51fc8e0e2cc1ad46e9a4e7ef37166815d1adf0281f3b27f6cd977f81d19c74abdc8c67ddd1bcbe5dbc699ce4dfc69fccffc821d14695cabfd924c8fda33fe4c9e066fa35be5e7c5657ae5258d9cd1876022c4f92759cccc9f368),(0xb0c3354d554438d36335ca1401915550d514c8d34d2042081d6,0x7c0c42d649e03ee3fceba6780f88d46999dc3a29798e9395eb9dc3ba33fe927d665762c6771e5e6d8edba7d8e939e33be76fffc833b8f13e33de2b7e656ab881bfd14aa229672130b18ee3ade4e3f452a889d37bf9c8e91d55ccfdfcd7efb4c4e3e74be243f99630c6f90e8996ce9dc192c674de2906b9bec9ddc33eef171535e73bb48b78a7e9bcd75df79e61aafbbe6b8e38d57def35df06314cfa4abe5feeb68f63b51b99a3bfef24e62fd33d1539cf28f88d23346fbfeb9e4b40cf334b1),(0x72079761c82e560422311ccd76265f42d66350055964d6d5126,0x4e4c2a1cc9a3393727450c68fe214cf5c7afcf8d74d05f6576d02ee6acf995938d3476d6e4e8a18d1b24991cac9fb8d1f807bcda963746f3d2f2ee8c415dbd8b3e326fde319ef3d2f8e3403296e6a9e7f8198b5939c975e50c8e6a834b0dc8a963f8959396d1a3f2b272de347e3d37e73a670d743740a767d3c02780e317419dc7a5d19ef14cf8a9d33a598a63ccd9078346821cbd27279f4727a33bf444e4f4677e125df41dd40a7745b7d96ca78dcf),(0x5a4d1260074b1e223478b52206964434f88388544d3a34891183c8a51a7,0x2dfde6a6e82efac7dfde77d05fe41a82ffa760d2e33bef3fe3d1ec9de42cf3f7a46831805a05f9e83404f00e3249fb6b0634ed31d7f0281f3e7846232a73658cbcc015ce8b3868d33452f32bd73f974e33be2905738688fe5cd9639d6f0cef1c0f06330b14d9d22afb732ae19520662d2af792357417730a3706d05fc1a030b417f416f2f2359ef961918b24dc8d3bccaf9f17985f8319d3399d26cf3a6f70b1b233be576b2c677cd21dcd920bccaf9bb2607325f126dccd2fb29e6aa546e9e4677e2bf12c87ef30d33),(0x666750640950a50890ba7935d65655566559866aaf451d9a106,0x2fe6246011d459fce8f989a3c1a8acf27d06243f231a8112345963c38d6734377639383a1b3a1c6a1bf94ab95416150e3cd3f495bcaad72037439f3c85e133ab6934e868bc42c0ac93f8d3b8b4ba45b994b1beefbc5819399c383df7bc5a5d0a5d31d06853efbcee8bc378b169f906b51ba6a58de49d15256f0bee07fe902ba067a6b7ecfed0f0ae8a557fc46d1e8379b2ab77c4707df7fcaafdd125477a9f79b16bfe43be82ff188d30bfac66bb8f9e7f8f5bf2468ef3aed98cf7),(0x42f06c33424713243450e0268d16240c71b12303a52e00987280c1831b7,0xbc97f11b81b2651a3e7a3679818b592f91e1f47afe2317b792f79b64a0bba3d3be49dbdf7fde6de233cf41682eeb3aa66072383cfb00b2c681d1c3c1a9d947aa6b96c11b856fd1bdf46df7e8d1f95dd2eaf359a43f648efcc97f9afb24d5f9f60c7fb23e7470f39b0d43ea98a41a606e0a873dd3b16881b867dfe2fac713d76df58e27db59cb787a46756819274370eb966fce684b1806828da4b91498681cca9e049d45af84c0d707e068d6ab2da251aba68546),(0x14555211224d280a1095162580c8170424135ce0d332038a216,0x27e67c8db3bd196a146e489e22b4701c295878b52b25ff258fb3c899397834f91c077cb16cdfb0ca9bc1b97bfb5d311d23cae4ede819106315b48d768171037b40ff0598b7ee57fda07c18cdd1c17c1b48cf927555e2c56e879c37fef171548a774b70d0b95d7b25225efc891e9a7d14b8e3b4b9ec948a7bf214774bf48af3f19ff5937404351fde55b9a04bd1dd7e9fdf77edcd77e9ddf7bd1f9dfc9e1d1fbdf79ce6aac99d851bea5a0bb9b8cf7b51fa0bfc835ff3d05fd024e33be606d46e6f2ccc0de49cce6),(0x34435610d49620d50411554420d75410d34d1040044294491d6,0x9767ffa4c2e5d0ea18d2defeb467fcb7fc5a1c851b962bc5b548cbffd1fb7f03609b4136e2d2c97eb4917caffdd378657efde910bba4f975f55c34adfe0d1a564f16d52f32bb39c707c10f4cde91a6f79df60c6954fba6f0caa5fad1a3f2a473b17794683eafbcaf5d211bdc6e9a032a4feb467fca83da11a572c17754247dde5dd1aafaaee8d578b60fea45bc1a35f77ea8e0dab57defbde526868cef95df8b62d7868f6ea8cf3),(0x1498ce70538538e38e30e44e4190104055dc2d02c541704c1c6,0x9af3a0e34d75dd5736fbde5f62d3743b3cd73d3f1a6f6730c9569720cf32af2646995fbbe43cef3ae838d79c765c6ddcc83ddd1bcf6fefa5c677cec5dd71a3fee32b2719b2f474bc677dd1bc5a7e41a628eff8e33ba3792dfd4398778b4e945fbdfec719cc39dd64911cc29dfe490fc7b3c727a298e576693a0c10c533cf648a5cc13ed35dd9823a5c8cef97d3b2cca306cf1c9e97a7da68f4bba4f978f84cd52f2f90eca99b88d23),(0x44c4155cb55555101531095582950b71450b2cb5e4517b4b166,0x36b69b467bd0e9d16d57ddf45a6adf7bdde8767ae9b940c9c340cbe0336853e694751d05dcf18cf7a0b79df18afd3bb9e45afa34b1a0279f30e673f9f24634fe5d2a963abef1bb2a8ad2667c1e7545ade2b2267b2e1f273d9f1695db4e44ae7b1ee58cef9ed79067410f2ecf926a70a97974677cf4be7d2587dfb8d4b19e8783a34f47c727a5e657656e83abef1d2f6bc6ffc749e5d19df2b4f41d3b8e95379d43956d926f735ef60c6),(0x6b5243589901084412891d5,0x148d79f4699d233e7d1a6fa031e804351fde0d1b21ff47ebd1fbc5b7e917ba383c5b551c3d1bfcc19f7e1b1c9ea323c5b55165e2daa21ee849d2b4f95e599397ac736afbd74c8b746416dc8d23)]
private def cells : Array (Array (Nat × Nat)) := #[cells0,cells1,cells2]
def core (i : Nat) : Facts := (K4ParityCodec.readAnchor (K4Lits.atPage anchors (i/16)) (K4Lits.tail (K4Lits.atPage cells i))).map K4Packet.lit
private def cuts : Nat → List K4Cuts.Trace
  | 0 => [⟨[],2⟩,⟨[⟨3,1,1,1,1⟩],12⟩,⟨[⟨4,1,1,2,1⟩],12⟩,⟨[⟨4,1,1,2,1⟩,⟨12,0,1,1,1⟩],13⟩,⟨[⟨5,8,1,1,2⟩,⟨6,8,1,1,1⟩,⟨13,0,1,1,2⟩,⟨12,14,1,1,1⟩],15⟩]
  | 1 => [⟨[⟨3,6,1,1,1⟩,⟨4,6,1,1,1⟩,⟨2,10,1,1,3⟩,⟨11,0,1,1,1⟩,⟨1,12,1,1,1⟩,⟨13,12,1,2,1⟩,⟨15,14,1,1,1⟩],16⟩]
  | 2 => [⟨[⟨2,0,1,1,1⟩,⟨4,6,1,1,1⟩,⟨3,10,1,1,3⟩,⟨11,1,1,1,3⟩,⟨13,12,1,1,1⟩],14⟩]
  | 3 => [⟨[⟨3,0,1,1,1⟩,⟨3,1,1,1,1⟩,⟨4,10,1,1,3⟩,⟨11,2,1,2,3⟩,⟨13,12,1,1,1⟩],14⟩]
  | 4 => [⟨[⟨2,0,1,1,1⟩,⟨3,10,1,1,3⟩,⟨4,1,1,2,3⟩,⟨12,11,1,1,1⟩],13⟩]
  | 5 => [⟨[⟨2,0,2,1,3⟩,⟨3,1,1,1,3⟩,⟨10,9,1,1,1⟩],11⟩]
  | 6 => [⟨[⟨4,0,1,2,1⟩,⟨3,11,2,1,3⟩,⟨5,1,1,2,3⟩,⟨13,12,1,1,1⟩],14⟩]
  | 7 => [⟨[⟨4,0,2,1,1⟩,⟨3,11,1,1,1⟩,⟨2,12,2,1,3⟩,⟨5,1,1,2,3⟩,⟨14,13,1,1,1⟩],15⟩]
  | 8 => [⟨[⟨2,0,1,1,3⟩,⟨1,9,1,1,1⟩,⟨3,9,1,2,1⟩,⟨11,10,1,1,1⟩],12⟩]
  | 9 => [⟨[⟨3,0,2,1,3⟩,⟨4,1,1,2,1⟩,⟨11,10,1,3,1⟩,⟨2,12,1,1,1⟩],13⟩]
  | 10 => [⟨[⟨5,0,1,1,1⟩,⟨5,1,1,1,2⟩,⟨4,12,1,1,2⟩,⟨11,3,1,1,3⟩,⟨14,13,1,1,1⟩],15⟩]
  | 11 => [⟨[⟨4,0,1,1,1⟩,⟨5,2,1,1,3⟩,⟨12,3,1,1,1⟩,⟨12,11,3,1,1⟩,⟨13,1,2,1,1⟩,⟨13,14,1,1,1⟩,⟨16,15,1,1,1⟩],17⟩]
  | 12 => [⟨[⟨2,0,2,1,3⟩,⟨3,0,2,1,3⟩,⟨10,9,1,1,1⟩],11⟩]
  | 13 => [⟨[⟨3,5,1,1,2⟩,⟨2,0,2,1,3⟩,⟨9,1,1,1,2⟩,⟨11,10,1,1,1⟩],12⟩]
  | 14 => [⟨[⟨5,2,1,2,1⟩,⟨3,0,1,1,1⟩,⟨3,11,1,1,1⟩,⟨4,1,1,1,3⟩,⟨14,12,2,1,1⟩,⟨14,13,1,1,1⟩,⟨15,16,1,1,1⟩],17⟩]
  | 15 => [⟨[⟨4,0,2,1,1⟩,⟨3,11,2,1,1⟩,⟨5,1,1,1,3⟩,⟨2,12,4,1,3⟩,⟨13,12,4,1,1⟩,⟨15,14,1,1,1⟩],16⟩]
  | 16 => [⟨[⟨5,1,1,1,2⟩,⟨11,2,1,1,2⟩,⟨12,0,2,1,1⟩,⟨12,3,1,1,1⟩,⟨14,13,1,1,1⟩],15⟩]
  | _ => []
def proof (i : Nat) : Cert :=
  let key := K4Lits.key (K4Lits.atPage cells i)
  if key<8000 then .ray (K4ParityCodec.decodeGeo K4ParityPacket.bank lookup key (core i)) else .cut (cuts (key-8000))
def test (i : Nat) := valid K4ParityPacket.bank (core i) (proof i)
end K4ParityPacket.B5
end
section
namespace K4ParityPacket.B5
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem packet0 : K4Pages.Verified test 0 192 := by
  apply K4Pages.halves <;> apply K4Pages.halves <;> apply K4Pages.check <;> decide +kernel
end K4ParityPacket.B5
end

section
namespace K4ParityPacket.B5
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem packet1 : K4Pages.Verified test 192 384 := by
  apply K4Pages.halves <;> apply K4Pages.halves <;> apply K4Pages.check <;> decide +kernel
end K4ParityPacket.B5
end

section
namespace K4ParityPacket.B5
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem packet2 : K4Pages.Verified test 384 576 := by
  apply K4Pages.halves <;> apply K4Pages.halves <;> apply K4Pages.check <;> decide +kernel
end K4ParityPacket.B5
end

section
namespace K4ParityPacket.B5
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem packet3 : K4Pages.Verified test 576 768 := by
  apply K4Pages.halves <;> apply K4Pages.halves <;> apply K4Pages.check <;> decide +kernel
end K4ParityPacket.B5
end

section
namespace K4ParityPacket.B5
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem packet4 : K4Pages.Verified test 768 960 := by
  apply K4Pages.halves <;> apply K4Pages.halves <;> apply K4Pages.check <;> decide +kernel
end K4ParityPacket.B5
end

section
namespace K4ParityPacket.B5
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem packet5 : K4Pages.Verified test 960 1152 := by
  apply K4Pages.halves <;> apply K4Pages.halves <;> apply K4Pages.check <;> decide +kernel
end K4ParityPacket.B5
end

section
namespace K4ParityPacket.B5
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem packet6 : K4Pages.Verified test 1152 1344 := by
  apply K4Pages.halves <;> apply K4Pages.halves <;> apply K4Pages.check <;> decide +kernel
end K4ParityPacket.B5
end

section
namespace K4ParityPacket.B5
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem packet7 : K4Pages.Verified test 1344 1536 := by
  apply K4Pages.halves <;> apply K4Pages.halves <;> apply K4Pages.check <;> decide +kernel
end K4ParityPacket.B5
end

section
namespace K4ParityPacket.B5
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem packet8 : K4Pages.Verified test 1536 1728 := by
  apply K4Pages.halves <;> apply K4Pages.halves <;> apply K4Pages.check <;> decide +kernel
end K4ParityPacket.B5
end

section
namespace K4ParityPacket.B5
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem packet9 : K4Pages.Verified test 1728 1920 := by
  apply K4Pages.halves <;> apply K4Pages.halves <;> apply K4Pages.check <;> decide +kernel
end K4ParityPacket.B5
end

section
namespace K4ParityPacket.B5
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem packet10 : K4Pages.Verified test 1920 2112 := by
  apply K4Pages.halves <;> apply K4Pages.halves <;> apply K4Pages.check <;> decide +kernel
end K4ParityPacket.B5
end

section
namespace K4ParityPacket.B5
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem packet11 : K4Pages.Verified test 2112 2304 := by
  apply K4Pages.halves <;> apply K4Pages.halves <;> apply K4Pages.check <;> decide +kernel
end K4ParityPacket.B5
end

section
namespace K4ParityPacket.B5
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem packet12 : K4Pages.Verified test 2304 2496 := by
  apply K4Pages.halves <;> apply K4Pages.halves <;> apply K4Pages.check <;> decide +kernel
end K4ParityPacket.B5
end

section
namespace K4ParityPacket.B5
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem packet13 : K4Pages.Verified test 2496 2688 := by
  apply K4Pages.halves <;> apply K4Pages.halves <;> apply K4Pages.check <;> decide +kernel
end K4ParityPacket.B5
end

section
namespace K4ParityPacket.B5
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem packet14 : K4Pages.Verified test 2688 2880 := by
  apply K4Pages.halves <;> apply K4Pages.halves <;> apply K4Pages.check <;> decide +kernel
end K4ParityPacket.B5
end

section
namespace K4ParityPacket.B5
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem packet15 : K4Pages.Verified test 2880 2960 := by
  apply K4Pages.halves <;> apply K4Pages.check <;> decide +kernel
end K4ParityPacket.B5
end

section
namespace K4ParityPacket.B5
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem complete : K4Pages.Verified test 0 2960 := (K4Pages.join (K4Pages.join (K4Pages.join (K4Pages.join packet0 packet1) (K4Pages.join packet2 packet3)) (K4Pages.join (K4Pages.join packet4 packet5) (K4Pages.join packet6 packet7))) (K4Pages.join (K4Pages.join (K4Pages.join packet8 packet9) (K4Pages.join packet10 packet11)) (K4Pages.join (K4Pages.join packet12 packet13) (K4Pages.join packet14 packet15))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem allTests (i : Nat) (hi : i<2960) : test i=true := complete i (Nat.zero_le _) hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem allImpossible {x : K4Linear.V} (nn : x.nn) (i : Nat) (hi : i<2960) :
    ¬ K4Guard.agree (fun j => (K4ParityPacket.bank j).value x) (core i) :=
  K4Core.sound nn (allTests i hi)
end K4ParityPacket.B5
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
namespace K4ParityPacket.B5
private def models0 : Array Nat := #[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]
private def models1 : Array Nat := #[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]
private def models2 : Array Nat := #[0x0,0x0,0x0,0x0,0x0,0x0,0x140f41f80663814000,0x2897ae60a01b1ee1fb509b0098ea0034f03a895cb123174639c3c56661fff846007,0xa062380a01a,0x289000d81ea62a321dab168b42626260352f917986391d8918ec3ff83c01d,0x150d88380a02b,0x51315ed1d9b0d8edf005d3d80b17c76a3a8ad022d00af266e005981cc00662f6f84802c,0x150d88380a03d,0x2891b5163171e83b562cdb6568088bdf82403e,0xa3386d3100380e042,0xa262c6203d00000ed44cad45a8d401db974624c87fc284583d189321f844044,0x28ce8ccc40f41660ed4750356c11685b038382a051,0x5124fa2c627ac781c1da8ea2b526f6c6a2d45662406dbe8607c9d23838058,0x519c27b80805d,0x28903d1b5a8acc79658390dc5e0fea330ff0700383005d,0x519c4624fb80c068,0xa26289e7ac2cc81b5da8989cefd82cc15ab4c14023a3834068,0xa86c756f80a072,0xa275345f327c07a1b7bb60c77ba321da8989d9fd8000ad427ca30a6f4f83842072,0x519c27b808080,0x513199ec55bfbd548681a4e06eb7728ca3e0476a261363aa16c46c8c8cf6c66c081800ea0a322c3820f858080,0x14673562261361692ddb700000d30311c0006980000007e0583e3840095,0xa25ac513c0f3d6426261692d46eef188676c6652c1c1c0c69bfc4ee839438cc40587f84a0a9,0x519cd46d310038100bb,0x2896b16370006e3169abad30498ff8b1fe963fc2f800f8feae5c080b8fecb069f06ba8202fc4a858014643c385a0bd,0x14673562062256f8120ce,0x2896b150513eb1fb64c033aedca021e1f8260d1]
private def models3 : Array Nat := #[0x1467356346438100d9,0x144b58a82a3700000576009f082e5b11e1c04162c1f8320dc,0x146746e1d4c5a838100e8,0x2891d515aa12ddb1309b0015d004f94664df396200989f286652f4fb266f90a0be2375e814643d980000328f8620e9,0x723384c4ccb05620042960e0a028f820106,0x72244f631960b141adabf704745dd0086ec8711b010e0ba5d608687010dcbe0a328f848110,0x72338cb05634023812121,0xe448006582c54e427b57ec4ecc06480f7f7cbb41d44582c147f832124,0x3919c001b0bd5881370026e390002627c1fc72988f8e006ca0007f00e5311e4c000328f85412f,0x7224003617ac527dc41d76f74063b6f82014a,0x723382f56272814023816150,0x1c890bd628105000036df76cb80671da4c00a0cdb31d1fcc15ab94043808d85b31f84e154,0x723380f082b141cc7946fa8989f010d76cc3e0001df311c0064383c16a,0x3913b3b6b3ba784162a725dfb92bbd3011a168dc84ac30380047f2d9a51fc383c17c,0xf086732a01b0ad75b6d2b1cc53708a66cae81cb10383c2dd824c00b0dc0c87001df03c384e185,0x1e109e056bada2ba5de4fdd85d88d8b623db5da3822195,0x695e140d47503812199,0x12271e8af0a65aa0e1d427c2d5c0f29987f82819b,0x378041a3,0x495e14c96a62388a66947f46438261a3,0x378041aa,0x92bdc990a72a8c2d5f4a0a15a970ff8241aa,0x378041ad,0x92a3bb712c6f660f4039a3818ce91f851d4d4e70ee13584644f85abd1053016f8f800ce80641f85c1ad,0x378041bf,0x12271e8a83853358b8141bf,0x378041c0,0x9e15070a64071ba38181c0,0x378041c4,0x91dcc2bb4cd70a66cd16ae9d8e9210b7ee6540a7b6ce9c2998fc090526cd30ff84c1c4,0x378041cb,0x12c2a66bb932147f208e7b38dd36f81e1cb]
private def models4 : Array Nat := #[0x378041cd,0x91dc02ae7b4ca7bb345aba7601d2ebfbda2a073da0ee4c858fda62b62fd34b21f8384c1cd,0x356502df24c5588e14753501cee0002be2d1f82a1d5,0x1342bc28ea6a7392992d5f4b0e9758216ff82a1dc,0x34b3038081df,0x12271e8cd15e14cd626238181e0,0xd6238081e2,0x4d2cd8598ac3853358b8181e4,0x699a07380a1e7,0x9a1662be785335884503a381c1e8,0x37f6f8061eb,0x25ccaedf3c28b48b39b323f802881d90405c003a40e50028a1f83c1eb,0xd17449b8081f7,0x4eee3342657cf0a678141f7,0x6838061f7,0x48ba91454777eb7b7adc29941c2d99469e8910878b53eb0badee41237deff03add05c05821f8461f8,0x374f8061ff,0x94f457b932140261377446c4302c159ae04000a2e017417f080b8361ff,0x1a66b806208,0x92a0e79dbdc990a72a4302c159a039a7e6238000aa2d1f836208,0x3736f806211,0x245d48a2ab285370a1ddc0f5b805e85b11f814e4ded0383b93214e5486c345bb1446859655190e0e0dd3f311f862211,0x68380621e,0x495a19a925c04991c2996a3a9073ed80dd8a2342d437601801604f448a49724da7d3b36e27a245a45f8583f012647e000da5b31f86a21f,0x3428380822d,0x121780622e,0x3780422e,0x90a41b5e780c22e,0x3780422e,0x1217940518daf22dba381822e,0x1a1408685d0380e231,0x48507900380e233]
private def models5 : Array Nat := #[0x1a14147bbb80c236,0x24296d9664f436bcd3812237,0xd0be7808237,0x485e3c0b3248a16dfcf816237,0x1a16cf808238,0x4850306d224f810238,0x68515de780a23b,0x485a31b4462493f33ee091c1972f8381e23b,0xd0be780823d,0x245d0515c37b80c23d,0x685f22eb80a23d,0x12145709eb4437b80e23d,0x35c8380823d,0x4d1c856424f81023e,0x6b90bc624b80c241,0x2541390a2493d0da003814241,0x6b90aa0b80a243,0x915ce4291922b810243,0x6b90a2bb80a243,0x4d1c6db90a9e86f03812243,0xd3342bb808244,0x12c78415ad9a2d113814244,0xa37806246,0x144b109780c246,0xa37806248,0x51204a36b80c248,0xa37806249,0x144a51b402bdcc8b1707e0003820249,0xa3528380a24e,0x2891b494027b80e24f,0x51a3692b380c250,0x51200012b3c83814250]
private def models6 : Array Nat := #[0x146c9aa257c40a23814254,0x28927c9780a257,0x51a94530380c257,0x51229928da003810258,0x51a44a29b80c25a,0x512868b3012f9a31b424b81625a,0xa352ef61e4d2b80e25b,0xa25886896c79252355b27c2b8037b81c25b,0x28d4a27b80a25c,0x28957c3ca4d2565b1bccdb8381825c,0x51ac6a879029b81025d,0x144b517c27b5949bb607e0183f12f1f8382625f,0x1468da6ad0b80c266,0x144b2d73513125279064b816266,0x51ad596bb80c268,0x5122b9886ad089f1196f816268,0xa350935dec3cb824b81226a,0x289930518d64f4381426a,0xa364f0ea6a2bb80e26e,0x5125bb910ea6a279090bea0381826e,0xe46d1900a88b81026f,0xe4489ec644440bb0b812272,0xe4685ea87b80c272,0xe44810f50017aa7213d699064b81c272,0x391aa0b808276,0x39120005ea4fb810276,0x1c8d0a2bb80a278,0x1c89021a005eae7a7b6f7ceb818278,0x7234014750aededa6cb6ca57bda381c27a,0x1c89e7db5bcd814752724f5279092381c27d,0x78436d9002b5dfd63badef81427f,0x78427aaec2b5937be7522b812280]
private def models7 : Array Nat := #[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]
private def models8 : Array Nat := #[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]
private def models9 : Array Nat := #[0x0,0x0,0x0,0x0,0x0,0x0,0x146bd83ed5d70004eb8064381e280,0xa27a145d3dca031f816286,0xa3588380a28b,0x144f424c5144f8066381628c,0x51ac6cf80a291,0x289e85154d0c4ccecc057a8047047fda3826291,0xa3588380a298,0x144d9caa8a0003812299,0x51a3e9881e83b504983802742c990626d4a0f82c29c,0xa2780027d60acc26ab7d2ba381a2a6,0x51b19988380c2aa,0x513274c2462a98f03a38182ab,0x51a2ab8082ae,0xa24b94aa07351019844c7f098192b87e05faf8262ae,0x146dba62f44f94063b500016d8026d49f6c00b1dabacc001fc0003a38442b3,0x2892e48ab4f5361acc2ab95e988e67a0b4b8242c5,0xa358bd94d5ef706a66b7daa191b6d89a991cafd80156f6678163b575ad80033d2f838402ca,0xa24b96a6454d3f69ab0d6615437abd099adf33c8b6b4b8262d0,0x51a2ab8082d0,0x512a785ffec08681935466a302a7b80192bfdbfc7c45898989f07f519c7f8383e2d0,0x28d6bc6346638122dc,0xa25ae11309b15406a54bac10dac9feec86c4d0fce7d9c6405f8302e0,0x51ad47d318e45184c4dcc14650dfe13eac00360000027a60000a304f6be00107f8482e6,0x512d70dba00984d8017b5815d728cc700950b42c0e3f92e1f8342fc,0xa35ab17dc009856000fe07057a623800005009a82fc3836308,0x28901b6b841b1589e6dd7606a5740238069e5b21f828317]
private def models10 : Array Nat := #[0x146b5424c6390516b28ccc3db7b45bbdfe009f560019e2323d37b13f37b06cad77b014601b09ed600011f84c31e,0x144b5c36eb4dec8c8c1cb582bb038ebe5180e1af1c04162c1f82e32a,0x146dba1ecd5883810331,0x2891ecd708aa4bfbcb7b13930107d83d2b574194ac50858a2e0405c04282fb3028b838332,0xe4689899960ac5370214b070302195a3820339,0xe44aedec601b32c170ec2051977021b82033d,0x391a65945056205754643801d5b946638000023834342,0x1c8923096d60366594505c32d826d3909f00126ac0436129af828352,0x65baf0d0a4d6136158beeeb51ca804dc8e005365320f82c359,0x32dd7848006c2e11313730508d0b028f822363,0x196ebc342b17ddd6a3919a6da6e43e46c70b7b284dd6f82836c,0xcb75e120605c27b680aad6cec4468582bb5f382236c,0xe46802f5514c58d5d0989b1f2383eac26262707c8c8c8c8ebdef83636f,0x39124b7b59dd702f5515865b511bed3909a9ded849abc5b66382c370,0x35957c7d9960ac5370214b23e87d6f610caf9def820374,0x504b10170e4fdb189ebbddd45c21b81c375,0x695e16ab51ed4643816377,0x2791e8af0a65ad07b31f36381c37a,0x3780437e,0x24af0a674c45138381637e,0x3780437f,0x24af72642f9b10f3b81637f,0x37804381,0x489f0a83852ec647b3528c0eb0a0f3b824381,0x37804386,0x9a47a2a0e14ca3814386,0x37804389,0x12a6576f0a64071b83818389,0x3780438b,0x920cc2bb56b70a64bb2381838b,0x3780438d,0x90155addc990a3f9ab11cf671bf381e38d]
private def models11 : Array Nat := #[0x35470380838e,0x2483117d95dab5bb93214bb5381a38f,0x3780438f,0x4b0af0ad4bb191ec5191f81a38f,0x34b303808391,0x9b7d1e96b15e14cf66623818392,0x341bcb808394,0x48ba7301662be78533d9b818395,0x1ab599bcb80a396,0x9650b315f3c2a38c45232e67b81e396,0x3556f806398,0x12b58aedf3c2f284287f07dab1440e1f3ae080b826398,0xd51c2eacf80a39c,0x4b9e980af9e164f81439c,0xd20d31b80839d,0x49062bb785e2c22152fa8c2948b3de045232e67b82839d,0x6838063a1,0x256d15ee4850560bb6a4200aeea2e10d2dac15edf0200812b145c0203ac080b8343a2,0xde37351d31b80c3a5,0x12418a8842b079dbdc90a0a27c96d60a6103b127e033efc9a123a4f8363a5,0x34830a651d31b80c3ab,0x13c14d420c576f724282b14c36fb158a2342c52be382c3ab,0x35b6f8063af,0x244f9a65656f8532d47b4bea76a96ccb144685aefee0f82c3af,0xd0af8b8083b4,0x12178063b4,0x378043b4,0x242be21f5e780c3b4,0x378043b4,0x242be2671a1548255e78143b4,0x1a15a10380a3b6,0x4851e5e4024b80e3b7]
private def models12 : Array Nat := #[0x1a1457021def80c3b8,0x12158b68b323cb38123b9,0xd0be78083bb,0x1217b971f1aedc24b8103bb,0x342838083bb,0x48543c7fb1f58624b8103bc,0x68515de780a3bc,0x90a2485512ab849f99f7e4c091c23baf81c3bc,0xd0be78083bd,0x12145d0921bc52b838123bd,0x685f23cb80a3be,0x90a2b8555c21bc24b8103be,0xd7287b8083be,0x2511390a27c6d1b8103be,0xd7224b8083be,0x12a09cada0a24876f95038143be,0x35c90614c24acf80e3bf,0x48ae7217950380e3bf,0xd7224b8083c0,0x122b8d6dcada0a2486f038143c0,0xd5ac87b8083c1,0x12244ac2b51ed6725ae1138143c1,0xa378063c1,0x144f767cc9780c3c1,0xa378063c1,0x289e6fb4b2ab80c3c1,0xa378063c1,0xa252caa8dfb2bc2658bacee4647cbb81e3c1,0x28d4b6ab80a3c1,0x2891f49402ab80e3c1,0xa347d0128380e3c2,0x512253ac0d292b11e78143c4]
private def models13 : Array Nat := #[0x146c9a4b6ab80c3c7,0x1448aaeb4a2ab80c3c7,0x146a514d6bb80c3c7,0x1448a64b2a8075b8103c7,0x146912cca1e4d2b8103c8,0x2896166e6c95a5791242a8952381a3c8,0xa352cca1e4d2b80e3ca,0x513cd9885f63c92b4a1242a86f1381a3ca,0x28d4a3cb80a3ca,0x5136f87949a4a8b7dd7637b8143ca,0x51afa9a8380c3ca,0x2896a2f802ab80e3cb,0x1468fa6a24b80c3cc,0xa24b75ae6afd88da1038143cc,0x51ad41ca2826638143cd,0x1448ae009a6b6ad0b52ef8123d2,0x146a126a24b80c3d3,0x512c136d627c6afd849038163d3,0x28d7ecd47b16e43c29b8123d4,0x2892ddc8855351ec2f8826eaf8163d4,0xe468989a860a88b8103d4,0x72241b19112860bb0b8123d4,0x391a14b77551487b8103d5,0x3912d390f70017aa8a4e52e98fd84fd5c38203d5,0xe46a8202860a24b8103d9,0x3912002860a2bb4f8123da,0xe46a860a24b80c3dc,0x3912279afbd01430515ddfb8143dc,0x7234014b77551487b8123dd,0x1c89a6d6f313ed617aa8a43c9ca5d2da7ec27eaf4f8223de,0x36d90e7da860a88b8103de,0x60902860afab80e3df]
private def models14 : Array Nat := #[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]
private def models15 : Array Nat := #[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]
private def models16 : Array Nat := #[0x0,0x0,0x0,0x0,0x0,0x0,0xa35ea62e04331c4eb8143e0,0x2897a015afc34500b560073aec802676859034f786008d60123160007d6c278acc83ff8423e1,0x6051ac5167b80e3ec,0x16851335a2804c46ee8cd8867b4643c77132b401654618dc5e44fb039ed8918e4cdf8403ee,0xa3588380a3fa,0x144c57bc93a0a3ebca04e9ecb17873a768ad00595b62bc99b80002cac0c018d6823275e2b8463fb,0x146bd63a68882d88e016cc470321cebae3444eaeb6631ce60a320f83e405,0xa2406dec500a2073aecaf11a2b3009d7bddd9b421814045e29b03ed7b83a414,0x1469d55b62042af80e41f,0x2893b16e7034de805515801260f466382641f,0x146bfa6207a5eb8055af9d3b4054aee931a16427e6016c052af83830428,0x51316e70accb7ac781c1cef0ad018d0b28acc4990e68b93a02cd7f83842b,0x51af58b6ed44013079ec000005b09c1f9f7b073aeb8d113abad99863acded06776b842431,0x2897b14ef0a2cbbb7cebb202f57405e234567cb6269177766d0866333f5b8bc803ed7b840439,0x28d00380a43c,0x144bd454237975d50081621717fe75d95e2f240339f7b056a0038383a43e,0x51a758819103810446,0x1449d8a8280f408a8bd26a5bc27c023666383ddef82c448,0x51af58839d75c4eb814450,0xa25fd3d8a77b5510e40d2625f75ba8c8122e08fac001f097c4f94634df3aecaf11da75b00008193504d822ab6bc089af95ba2d18537f5703868451,0x5a146b1fb67b80e464,0x168512262623716e54d2e5da0867b95b103c77132b4dd762cbc914dd9b7ddc5e44fb039ed8918e4cdf846464,0x28d3aad76c4e57da31914381846b,0xa24ec5fb5cbcd796b9c649ee1c9a36e062382646e,0x1469d634ef6c8aadef810471,0x512762a0a937b7ac42de1353937b46c27e8b83826471]
private def models17 : Array Nat := #[0x16851ac50732220a97260e01984d5c00360d30498034e5f28018f5747f83c474,0x1685131400003812485,0x28db6fb3b4c4eb22ead38b8064380000001f82c489,0x2893b514ef9af4cae81cbdd7a84c1ff5d02015b3048b96271b0f9ec1f15f0915f2f4648df21417c84e589dee008d834c82a5b11c00001947f86a493,0x168d13d7cf68f854331c4eb8184ab,0x5a25e89f2915883771b85765e2af11da165857643b2f940118918bc4bb007d6073dc568782ff8424ab,0x168d0ac4167b80e4b4,0x5a25dd058a279df66480f40274623777c74989f2eb7ae01158b07ea37c06dd6ecad1daba42cadb1164b13e5da00d110d93af15f85e4b5,0x168d00563f4e54024dcf51b17a937311b17c000bad729760bcc8e76ae9098152b164eb604313abfb232168ec8b84e4c4,0x2d13b382c503981eb0f131e479afbe76ae931a2b42c88ca5a22b3121362fbe68b93a02cd7f8444cd,0xb468563b49ecde6e5ced0a86b31c4eb81c4d3,0x5a242c5020a7a045477a26ef55008773d111b8b2c40245c1d1c06ced0995a2dfb23237bbb8ec00700026daf7002629f7e888de5f0638664d3,0x5a341ec988541cc8a71001c26fab698000e0010e01319b8052626e600338f8464e4,0xb44ecef65142801e6bd34e24dc27cbdd7a80f776cc701b7abb03be0001c23f17e97b817ab1f84c4fa,0x3d90d65414ecd2da4c49185b1372380048b2c048a2c0e622800ec87e2627ca328f84650a,0x1ec84853b34a2a45db5fdfa6f74ce1010b14317d1f9234bf464383051b,0x695e16a9d623812520,0x4abe47457853275071e67cce60a16ae0795878df82c522,0x37804528,0x125785325a83515f388ae6907f4643826528,0x3780452c,0x24af5a6429ca63ce2d5f4a0a15a968ff82452c,0x3780452e,0x92a3bb71038a68b58dd88fecb33a14c160dbdff0a798e8ee11b2d464a353ac203cee9d9056da43f328cc47584c849f8fc0b24ce81f87052e,0x3780453a,0x255f23a2a0e14c8381453a,0x3780453c,0x49552c0e0447b003f0a0320150960620e37195f83053c,0x37804545,0x91ddf68ad9295c1c299c054616ae9d83955e3d0a8722bb2052d4fc2998fda6890527f84c545,0x3780454d,0x9015b3d68533f6cf1c6e32b81c54d]
private def models18 : Array Nat := #[0x3780454e,0x91dc02b64a57fadd6990b8084fe716ae9d988ede8ad9137b5b981c1fa583f00384854e,0x1ab2b9caeea0000f794b7eb9b81e555,0x901b2bc29e63a5a8c9467e5fe9133a5e6c9dc5190fcba533c094cffa84a67846558,0xd62380855d,0x255f23ab2578533f1a430381855f,0x6b3806560,0x9b3a6559a68e14067e30b14ba321f824560,0x6d962380a566,0x483ccad38533f1845376edcb81c568,0x1b02b806569,0x9b3e6560f0bf4c8a216916cfcc8e03a5e7f828569,0xd2bcd305aa0001052c6e0000164802d42f8382c56c,0x4c0eb2560f0a67812575,0x683806575,0x2703155343bbb7a7adc29934c8385b6fa6ecc24421e2ec973ac26f52091ff001fcadb907e6b043848576,0x1a2703b80857d,0x13cdfd64af5a642fd14555774b9439b017eebb39843766383057d,0x1b67806581,0x912c54086a0f039816990a72a435ca1cc002382a581,0x3656f806588,0x13818aa9a59429b8503807776f4f5b8866b53cf79bd03ad3214d31ca90d27423bed3b9650a6643bde6f5c1bb3856588,0x68380658e,0x24a88aabb324b91a96e1df853274f320eb94036477da776980600588a2b0122925d73766c224ad84885fa5f47a02d8882b06385a58f,0x34283808598,0x1217806599,0x34283808599,0x242b090780c59a,0x3780459a,0x242f38f0004aa08b6fc5b81859a,0x1a150d5380a59c,0x90a3ca08380c59c]
private def models19 : Array Nat := #[0x1a14103b80a59d,0x90a0f38364953381259e,0xd0b0780859f,0x485e3c0e33030b6fc5b81659f,0x342838085a0,0x90a001ee68d078105a1,0x6853e50780a5a3,0x12160896b24ab4f8105a3,0x1b078065a3,0x242d9b00d05f190970391f8165a3,0xd0b055f02cf80e5a5,0x90a7cace9d380e5a6,0xd5a7ab8085a6,0x25112d0a27c6d1b8105a6,0xd5a1609398380e5a6,0x25bf2d0b6495410038145a7,0x6ad0b0780a5a9,0x93e4b4281981b8105a9,0x6ad0a7cb80a5aa,0x93e4c5a16cf9a38125aa,0xdb27cb8085ac,0x961e60a745f2305138145ac,0xa378065ae,0x144f767cc9780c5ae,0x51a7528380c5ae,0x2899ac752e517c0e02f838165af,0xa378065b0,0xa252e5015ee6458bc6fdfe293ac1cbb8205b0,0x4a34280db6a14cdb8eb416e2627ca028f8225b2,0x12890b94075b80e5b9,0xa34f71d4b6ab80e5ba,0x1449d4b3da0c6aa303a65c3f1295600038245ba]
private def models20 : Array Nat := #[0x14681894f5238105c0,0x2898149780a5c3,0x9468514d0b706db8eb416e2626db740238225c3,0x251214534f6ca75b8105c6,0x28d4a29b80a5c6,0xa252a1a12c083978125c6,0x1469d4b0780c5c7,0x144ffa4347529e29bc021d8680c1ec168fc790196f82a5c7,0xa3528380a5cc,0x512af8796164b3d887336e25caf8185cd,0x28d7d47528380e5cd,0xa25ff3ea3a9728be76c0e000381e5ce,0x51a7b8ea5fdb94429b8125d2,0x5125b8ea59ed04c941600f32bfdb63fa2c1f8225d2,0x1469d4b0780c5d4,0x2893e5338ea53c48b66a880a58336fd184042e1f8265d4,0xa34ed34ded928a0c38145d8,0x2893b338146438125db,0x28d01e63a7cb80e5df,0xa24b760e3cc76c9ed8bee038185e0,0x5a378065e1,0x5a25884449780e5e1,0x2d1a9428380c5e3,0xb44b4e0712854e5969848c97ae01158b26057fc38285e4,0x2d1adfb8085e9,0xb44f3e0250a78b8105e9,0xb46a50b37b80c5ea,0x5a2408680942b7e9ec43a17ef8185ea,0x168d01e60a7ca6536d8156f8165ec,0xb44f3ea5b69cc3cc1515b62f94db6f81c5ee,0x3cc36d9215d853bbfad6e1fef8145f0,0xf3090053b26f72b781b8125f0]
private def models21 : Array Nat := #[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]
private def models22 : Array Nat := #[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]
private def models23 : Array Nat := #[0x0,0x0,0x0,0x0,0x0,0x0,0x146bd4c5ce8e244c0205c4328406438225f1,0xa254f0e9e13144560b8df8165f6,0x5a146b1fad5b80e5f7,0x5a1449724c5872b622393051977021b8225f7,0x51a4b8eb17a78b8b2205c5c406638205fc,0x2892e4a9b09d5d595b102eb027d15e3314b5606216777f54bf7ca328f838601,0x51af58804cbd73a388d110228490aeb6644d06aef31176b82e60c,0x18242e5c2778512381260f,0x168d0ac5f73dca02f566062383820611,0xb448553c2426ac551591e1c9a36c3de5804646486ad76f826616,0x28d7f4f60f31a17a02381671d2044b8717336e890859746043834617,0x1ae1214f161010eaf5464b263d0ecf26000382a61f,0x51af58c1e132f5ce8e2344408a15d484d9b16d1341abbd9b776b82e626,0x1ae121709de14596b6f812626,0xb428d0317bca027f438e2344408a1242623828626,0x6b84aee0a8a8881584de5c2b7846d1b08a003b20f82662d,0x2d0a358bd5db94c8b73f936fa19022849091341aa0b264382c634,0x6b84aee0b8489d5a2a2f49a8872de3db46c229cc1c4ecf828637,0xa35eb17045ea0f11eadf3a408970e228490bbdeccc8fd6c76c5903830638,0x1ae121709de21c819353fa16c575b815b72ca96f9182bc5b1f116262d2aeb6e5970014f36f83a639,0xb428d031fad5b81063c,0x5a1449727fcc461cad888d55c9b1a25d919ebba857621b82663d,0x168d0ac5f73dca273f81eddef81a63f,0x5a242a9e12346d87bcb55bd83818640,0xb428d62f716e5321dedcfeb5be8640956f820641,0x6b84aee0b37b0ade8dbca8d887576621cd36fb06355a1f6f82c641]
private def models24 : Array Nat := #[0xb468562f466e534fee71bd8198e0623824645,0x5a242a9e1232324356857677b81664d,0x146c3bd92e3ac5e9e2e4093eed710b2e8c8990d510382664d,0x14497254d84eaeacad8b0f5d610fb9f4ae89555b094d5cffda3801c0320b3b83864e,0x2d1a27af9ed1f0a3891341a204c976865090c4f17ef826656,0x2d126bb090ecb612c6b42eab8df818656,0x2d1ac7e8380c658,0xb449ae7744c2ad985b111c9b189afddddcabd7621aeb7ae438ddacee4bfaf832659,0xb469332b7a8d9897a83cdba87ec1c28006d0c8114234490aef12ee50597464efb6cc42dad843776b84265b,0x35c257700184516527fb63d07e0fef81c662,0x168d7ac5c141e132f5c2a190244d068a1242345b3f65b62cae898cfd91cafd83836664,0xd7095dc4e2ad151dec24388dc5b104e0ae5970014e2fef826665,0x5a3404b98bdcbc28e21644090c4f4fef820669,0x168935c6b726f6eeb8a9b0e55d4d8b0f014c5865e6fd83e3fda382c66a,0x4b86b2a7a0a3e140c41d1c489a0d0b22045090c4fd7ef82c66e,0x35ca984e1f7405d571b83816672,0x1a5785aa7497176623816674,0x26df23a2bc2993b2f89751f30df6b023820676,0x37804679,0x125785325d8450383816679,0x3780467b,0x92bd6990be637fac0f3b81667b,0x3780467c,0x920c02aa3b852ec64971d544b8b81c67c,0x3780467d,0x9b7c8e8ad9e14c8381467d,0x3780467e,0x92aa5a757a03e523855cdc019014f2b41c6e32b82c67e,0x1aa3916f808685,0x920df68ad9295d9c290a2ec4b627f3b820685,0x37804685,0x260515b3d685215f5ab1c6e32b81c685]
private def models25 : Array Nat := #[0x37804685,0x920c65f656c94aeceb4851760a4b627f3b822685,0x37804685,0x480af0a74bb10a33544fcb818685,0x68962bc2d5dffb623814686,0x4811d592bc29955b1c957f8b818688,0x1b697702b808689,0x26ce995534c470a699842976c4ff323822689,0x6d97351df6b80c68d,0x9a106f32b07852148622a36fb8264382268d,0x1b02b806690,0x1367ccac1e168c816dfd21428b81e690,0x6a8eb2d85b80a693,0x26c80a9adf0a67812693,0xd7351df6b80a694,0x124184b15e168b08854be676a1158b7dc1424f826694,0xd12c57b6efadaa17e8d92b805464381e697,0x98240b257ad3217e8a2015fab65d408613439b36f82a69a,0x36c8380869e,0x13644b1553c3aaae0fa39e405a42828dfebe09a1cc002382c69f,0x1adeb8066a4,0x2475758a60307d8962bd690a0a3adacce9c23bed3bb8266a4,0x6f99583c2d53a864bb9466381e6a5,0x4f07615d92bc2993a4ba5f50b2d5f6a134c23bed3bb03452c50c5ff6df8346a9,0xd0a7ab8086ad,0x12178066ad,0xd0a7bb8086ad,0x485133dd0780c6ad,0x6858302b80a6ad,0x2429eaee5660ff6edc4ab8146ad,0x685ef47bb80a6ad,0x90a3ca08380c6ad]
private def models26 : Array Nat := #[0xd0b078086ae,0x242b97dc112d6495138126ae,0xd0b078086ae,0x242f7283feddbb80e6ae,0xd0b40b8086ae,0x242b7e01ee68d078106ae,0xd0b078086af,0x242d98225895338106af,0x1b078066af,0x90b044b0380c6af,0x1a1608380a6b0,0x90a0b30786ab8106b1,0xd5a7ab8086b2,0x25112d0a27c6d1b8106b2,0x6ad0ba7f740b80c6b2,0x96fcb42d925504b515838146b2,0x6ad0b0780a6b3,0x962d0b04b535938106b3,0x3568582258140238146b3,0x125b65aaad6858364d5038146b7,0xdb27ab8086b8,0x92d65614e92e17c5adaf11138146b8,0xa378066b8,0x144f767cc9780c6b8,0x1469d4b40b80c6b8,0xa266b1d4b945f038126b8,0x51a95531d3d478b8106b9,0x2894aa98effe2542fb09027d15e132c5d0f8a4eb2d857cbb82a6b9,0x9468514cdb8eb038106ba,0x12890b94075b80e6bb,0xb46853dc94128a0f2fda260bf4f4bb0238206bc,0xb4485000b795a52ddd740234f81a6c0]
private def models27 : Array Nat := #[0x94685c2d0780c6c5,0x944853c49b643b80e6c5,0x4a3428a66dc75956f8106c5,0x4a2428a64dbca75b8106c5,0x128d0b0780a6c5,0x25121515096ff4760e50038186c5,0x128d0b0780a6c7,0x251217fd22a00f23a43bfeeecf8186c7,0x128d0b0780a6c8,0x944853fbb1e5858043b8126c8,0xa35f51d4b40b80e6c9,0x144bfe7d5408ea5ca2fbdeef8166c9,0x5a3429ee4b28936c2ce580027c0330bb7f8246c9,0x5a24296ee25062a0238166d0,0x128d0b0780a6d4,0x944859bd3380760fe5de5c5443b81a6d4,0x168d0bf976960d6dc5ddca244c17c4ecc0e60a5adb28f82a6d5,0xb448599dfd76c425c4d061def8186dd,0x51b657694eaa63d478b8126df,0x2892dd83929d54dff8950bec2589a7d162eb3b8226df,0x5a378066df,0x2d120fcbb4449780e6df,0x5a3528380a6e0,0x168969df176c4a2f9197097aee6fbf9bb59dfeaef8226e1,0x128d5dcdfb150a66dc75a8def8146e3,0x2512bb800ca75b8106e3,0x4a35770a6995f977078106e5,0x2512bbbe6ed1531043b8126e5,0x168d02554d9780e6e7,0x2d123dbacbb35b4e02554d97ff0bec4d3eb81c6e8,0x25c378066e9,0x25c2409780a6e9]
private def models28 : Array Nat := #[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]
private def models29 : Array Nat := #[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]
private def models30 : Array Nat := #[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]
private def models31 : Array Nat := #[0x0,0x0,0x0,0x0,0x523400f348d8b98f08685fa328f8000e00021a2f1f8326ea,0xa44a191622491acc114bf3982bf011e7b21c96cc5d45c21a6d7e136063423673802380bb643a2c4f9422a96ce3ff8566fa,0xa46916f3c5cc5235008e238f6c0fb7464382670c,0x291309b808713,0xa46916224036c613246000004cc03640e35aac4e4c000013005f8764383e713,0xa448006c8b112c6d14bf0e6c5b09b0012309c9838d9a8041be23bd6d8d30e76383e723,0x291a45bcf173148c6da36c86fc9024c00050a02600bf8e23811ef7b6f621a2d8833df840731,0x2912458896368a63869246000000000cb806cb82846f2fb1ce0553d80ceb509c98380651f476428def85a73d,0x148d008e22de78b988208b8dfb63dca331c0000000032e01b24dd17c1c0c7c06f80021a2c4f94b6c0c70000cb88f65801c0c47003878756,0x29138f8471162258da2804c26df2ec4d42201194e011e429c50985b311c04812c1fbbe0021f84a776,0x11c348c8b29c65e78b988f94b0004c4c4dc6e71426e02c4c47051f24497c00174964882e8c87e004e284c007623860782,0x470922ca719112238dbb8a5f81ee84f8066383828798,0x695f4aaa447010310af81679f,0x278579132a682388dcc45e5b30f2ba73c6ff8287a2,0x446838087a6,0x44495e649908a6b5a41fb5a6238207a7,0x378047aa,0x1257a93244991b6464cd23491f81e7aa,0x378047ac,0x24a8eedc4b1bd986fabf403d2474313675b7bf01143524c8e7019d117d990d6d7f8427ac,0x695e46a8380e7b1,0x12fb65588e44c81822f2d1f81c7b2,0x378047b7,0x248926a15dbcc8065238187b7,0x378047ba,0x248824ca83689ef928c932e48224ccd28ff82a7ba,0x378047be,0x1202abcba9324496c650fea0df81c7be]
private def models32 : Array Nat := #[0x378047bf,0x123bb2501796def68aee65e429f6547afa932463f698ad8bf4d2c87e1cdaf83a7bf,0x1ab2a9c931513dd5c8a1a901ce00af8b33abf8287c3,0x4b0af2286a4991cee69a38548e678227c5,0x34af2356b6f80e7c7,0x9015135e5c8994313117973b7f81c7c7,0xd6238087c8,0x91754615872266b6f8167ca,0xd5e42e8a83217235776f8167cd,0x901567226736c45232e67b81a7ce,0x348838087cf,0x92202bb41c10ab8147d0,0x68ba2249b80a7d3,0x922e6c37542a8e678167d3,0xd224fb8087d5,0x1245c50bae15c5be64c10b649cc23df48c9048ba382a7d5,0x6838067d9,0x975b2bd499225fb1952ea2e10c268732aae0401025628ba382e7da,0x1abcb8067dd,0x24aa9e01f6dbd499226db8268732aac7544fc3a8ad9f70438307dd,0x6838067e2,0x48ba4db2ab281c2877798fb7add0c5e8589a1fe219ad4f3de7b458baf838149922f78db031d12db862329dc1ba7e1310957f85a7e3,0x6838067e7,0x12540bca497e2449b87701132a447182134082adc31194e8453f76cd8199f64984495b09123838447e8,0x446838087ee,0x11125799264229ad6927ed6b23038207ef,0x378047f0,0x9220374576f3227b6f632b8187f0,0x378047f1,0x923cc3374541b6f7b44f732aa8990c20b069855f8382c7f1,0x348838087f4,0x1245c71501f6076238167f5]
private def models33 : Array Nat := #[0x1a4582e910bb80e7f9,0x49135bca46e8cca9f6e678167fb,0x69185c4fb80a7fb,0x491715c9f7b2a7b643ebbe64c10c20b022defa4640245e4f82c7fb,0x44681a8bcbcedbf00c870000005fd60b300000643838367fd,0x2224dd1b20760c68bcbdd1f81a80e,0xd2246a0fef80a811,0x1244dd38e4fccf81f9303816811,0xd22040dc0321c0704ac0081fb02b23a39600038382e813,0x2488ba23437b80c820,0x111a2eb808820,0x44491a71c37b80c820,0xd52479ea800035178fba3818820,0x952444dcebf03802c6583c381c824,0x6a922470ca850381082a,0x12a48e5237401df566c81f96f81882b,0xd5246855380c82d,0x4b1491a22bfef81082d,0x6a92246b80a82f,0x13c62923948d52381282f,0x357973808831,0x2402388a9185259c713814831,0x88d2beaa911c472376310af816832,0x44480af32a4c108e239312b971976f2ba73c6ff826832,0x2237806833,0x444d0af5264991b6464cd234a1f820833,0x2237806836,0x444952bdcc81fd38b1bbd20743524c8e724e2bc0e0000c8383a836,0x4468380883d,0x889374278af526612ec650fea0df81c83e,0x2234dd1380a83e,0x11125400da27876c5b05f45a3f075265551328d4c4700508b07069a3855f84283e]
private def models34 : Array Nat := #[0x22373542e2b660e86a4991ce5ec2d8157f24ecf270183c02e1f836848,0x44493e2bd0d493239cbdb4c9d9e4ee6782284e,0x111a27b80884e,0x2224057814992fd8c9ceeeea2e10c268732aa1e49773f60145f82e84e,0x223484fb80a851,0x88901b12c278a80fb51aea4c9b6e09a1ccaab1d507a6583e3830851,0x4468206ef80a857,0x11124f88d00a86de5ac3527460910b87e9488e96fa9326d9eaef1d67270c465387a65838ea2b061aa007b25a3f55c3d72f8385c858,0x111a27b808862,0x222406f35154a42799b70755ca4c88e30426b8e188ca74223a4563e52c8d334eed048bc3840862,0x22357f2926c8f77ea88e1901a8bcf40d45c0062393c8fdc3830868,0x1112a46109e37dac97f3b6077b43f12f2f707e0f97b83830870,0x2234dd292386542a4fef812874,0x11124d949bacdce4a864a0b03a381c874,0x446a926d42a67ef80e877,0x111246a8c52e489f56dc3816877,0x111a8494e7626c2eb81087a,0x222456f0eefed8a5037a4fef81687a,0x446e6e435246b80e87c,0x88926cff7686a5090c292ce3a5fef81887c,0xa4689d1e2200c5960e011b5fc007197421a97c08ee60a028f83487c,0x2912c451e22bfb81088b,0x291a47a8380c88d,0x29127088f5604278df192cf5ae988e0f402382888e,0x291a47a9363846c81a6000381522e8c83ff828894,0x29138f9847aa381089d,0x148d2246b80a89f,0x291247a91a032e647635b47f37f7402382489f,0xa46a9fd9111c46b3b1368647fd2c1c4e4c00a320f8288a5,0x1489c7c036708888e60594b37212b0c372af80047f2d9a51fa38308ad,0x2386b026115395ac7238148b3,0x11c258454c2fdc2da38128b5]
private def models35 : Array Nat := #[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]
private def models36 : Array Nat := #[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]
private def models37 : Array Nat := #[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]
private def models38 : Array Nat := #[0x0,0x0,0x0,0x0,0x38028b7,0x14a122c4492309f07100bf75265d45c21b136bc38288b7,0x38028bf,0x294309b8088bf,0x38028bf,0x2942036458892461c4e7a6023233a9d6d9804646750ac04672f94063f64383a8bf,0x38028ca,0x52848b11248c389cf4c16c8c8cea75b660db23233a8562b6cba3b00002325be0003801f9404384c8ca,0x38028d6,0x5286d6f8088d6,0x38028d6,0x1c424588924600e2bdb2fdd4b36eea2e10d8b736ba902382a8d6,0x38028da,0x42578380a8da,0x38028db,0x2284afe000d69145b8168db,0x38028df,0x84af53348c95313e232a320f81e8df,0x38028e4,0x422726541c8c91eca53b728b6da9328cc47584531ac7075e38308e4,0x38028eb,0x109561ed6b4723340e5b8168eb,0x38028ee,0x21224987d15dbe68065038188ee,0x38028f0,0x1091cfc036e287d15da2a85b7a7e494ec0984c3a5829df8308f0,0x38028f5,0x858551d4cd227e8650fe6adf81c8f5]
private def models39 : Array Nat := #[0x38028f7,0x439f8f85595da4ea4b6c8c94ec54a611d2ebf8248f7,0x38028f7,0x10f0af22a64b061ec548e97564d7e4829dd0a793b82c8f7,0x38028fb,0x1095a4c7b5adb6f919afb6e5b8168fb,0x38028fb,0x422e8ab0fb23919afb62c62c1f81c8fb,0x38028fe,0x212a03ecce466b0a33d2b62ca2c1f81e8fe,0x3802900,0x1091015da7d1af80fd493a400f5d73402881f826900,0x3802905,0x8488fa21513a547dbcd163169b7f81c905,0x3802905,0x10917145768b6e55b826b0a33c02ac2e02c00a011f82e905,0x380290c,0x42569575334897e6a54ba8b84309a1cd0fb8103a382a90c,0x380290f,0x10e7e2aa7807db6f53db64474b5804d0e69849f80cf85dc5b11f8074f5c8e621d6f83e90f,0x3802917,0x8699f8ad12b2fbdbe1b29a37b223adac36dc31194e17996041ad94af6b7f834917,0x380291a,0x84a9fb6b052a1ce57cfd95808cd523d9f6c4d3862329c06d2c1f82c91a,0x380291d,0x2284af9b258535a60d45b81691d,0x380291d,0x4246170fa2bb7cd133f432b81891d,0x380291d,0x848c2e7143e8ab36a05b72adc0c9b0f912583799d28b7b29df83491d,0x3802922,0x4245cf154a47d90faae3f5243da5f293451021f828922]
private def models40 : Array Nat := #[0x3802926,0x8488fa73c5414a8fb79a30f2c1f81c926,0x3802928,0x2122e28ad32051a16dcab745b9ac28cf26df6d9560f697ca49bd821f834928,0x380292d,0x8a11f54364090bb885cd5d5a381892d,0x3802930,0x10911f4e793f33e40957c0091c088423baf81e930,0x3802933,0x42445d0de294812af822103816933,0x3802935,0x8a1234e786f472f10b812935,0x3802935,0x210292226e798b810935,0x3802936,0x10a9223e9c950d903a3cf818936,0x3802939,0x10e665245c95380e939,0x3802939,0x10e665244d50061e5b11f816939,0x380293c,0x21418d64548f6185259cf1381493c,0x380293c,0x1142578380c93c,0x380293d,0x8a1015ea66c95313a448c84c4ecfef82093d,0x380293e,0x8a164ae2b0eb8f653254d7aee8b09c994613abfbe8298d6383aeb7ef83093e,0x3802940,0x8a16315457a99a7e8650fe6adf81c940,0x3802940,0x8a12bf177b4550508b60ed8b47e95d697003a99b0fa4b062a51a84f94620df5fca7fdd81694384e940]
private def models41 : Array Nat := #[0x380294d,0x450927d8aa2bd4c960c3d8a91d2ea79f735f9295d94eea976a793b82e94d,0x380294d,0x8a12b4481e1b299a5f9a902ea2e10c2687343e1e4977ef7f82c94d,0x380294f,0x8a11545697096f8bb3ed46a51ec56ff4aeb4b9d5da99afbbfdec4d0e687c3d22c0e601db1608840e85db5a5f84c94f,0x3802955,0x4508aa2bfd774ba8d61afbbb0142f5bb45be9490895f4aeb4ba99afb8feedc31194e1e99627c0442606de3c3fd8291b6b484345b21f85c955,0x380295f,0x2284ad264a59ab07ee16fb9600381a95f,0x3802961,0x228548c21546fb3def810961,0x3802961,0x22849b291f4e4acdee0b03aaef8381a961,0x3802963,0x8a12340eabb52e4acdef812963,0x3802964,0x8a1a4325237aadec14e5801f818964,0x3802966,0x22849b1ff2b523d8550c292ce7aadef818966,0x3802966,0x14a106cdde1bdd1e22bfb812966,0x3802967,0x29427088f5514c0a5d67a31bd3bb22d174023a3c98380663832967,0x3802972,0xa50828f112344652c1f814972,0x3802974,0x2943478891a65d402383818974,0x3802978,0x14a1a748df67088f5514c0a5d586a006e55e7a471ebd7e47ef82a978,0x380297b,0x1e7da1051e22bfb80e97b]
private def models42 : Array Nat := #[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]
private def models43 : Array Nat := #[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]
private def models44 : Array Nat := #[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]
private def models45 : Array Nat := #[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x20869191607b622423b2ce275b1931f2960e4892f800c870004c46c0019b381d6013e500fcb8f84a97c,0x104248b02dfb601b2240045017e11b1603cdd7d051baf826991,0x34af2354e8829347efb816997,0x127c7ad1d15e44c9d30420a4c06f0d4021e57c278df82a997,0x111bfab80899a,0x11125799922294f4b1fea4b230382099a,0x6d123ca2fa2a0f54696381a99b,0x9a2444cdf15073324db376e691a4835ac1f2f702382e9a0,0x378049a5,0x92a3bb71038a68b58dca6f583fb2cce8530594dabdbdffc9444411d92049cce81f8409a5,0xd2bc8d50038109a9,0x24f8f5a3a2a0e44c801f8b8189ab,0x446838089ae,0x222785556d4b11ff942a12c00fd73038229af,0x378049b2,0x24882ccad183ba052bfd6e1c8ad4b4eaff251992004825cdf8369b2,0x69507a3548fda1d74fd0ca804348006238269b8,0x278578fa2648fd3f432a830a22fd413439aa37eebb3984376638349bd]
private def models46 : Array Nat := #[0x378049c1,0x268911ac478af160ee414aff5bbdadcc47c1fa59542bfc04654eaf8349c1,0x35651505be44411d9226e602a540615972bba88cb3ed4b7eb9b8369c4,0x2585791104764cbbdb1e92a48ff78209ca,0x34af23548e2def8109cc,0x24f8f5a3a2bc791324706f7f8b8189cc,0x111a35b8089cc,0x44480aa9ad040e64d3038189cc,0x34af1426d60e46ad3e49c698022b838209cf,0x1202a31b913350845376edcb81a9d2,0x111a35b8089d3,0x444919518df3eee0def8129d3,0x111a579a6ab241a480572ac09386909c98056c179a82d42f820f8349d3,0x222403588ca8c6e678149de,0x3489507aa34b494988a0038381e9df,0x491632b5294d039934c6085b24e3ebd657caf838249e3,0x34a91ef46a91fb43ae9fa19546438209e5,0x9825958af1f44c91fa7e8655061445f9aaec4d0e6a8dfbaece610dc4e7def8369e8,0x1b048afa3548fd9343a0168e16497f81e9e8,0x12554f65a18de899a39e40226d8fbb589a1cd51819cb8289e8,0x3689101518dea8d265b47c060be8bf5491f7936f8289ea,0x2689123c554d311cc9f92b34c6d8fc7596de7200345706e8fb82e9ee,0x1a5791aa74410d228c0e019011357f8229f2,0x92a7edaf8c92e46a5b877f35f644c9d1046084d00d91a2de8a845fc99b0381b4b13e01907f8469f7,0x111bfab8089fe,0x8892bccc9114a7a58ff52591b1fef8209fe,0x111a35b8089fe,0x8891ac56f90060a583f0762381e9fe,0x37804a03,0x1244c359951399fbbe4c182974fe9973c983826a03,0x111a35b808a04,0x444a562a9481d5703814a04]
private def models47 : Array Nat := #[0x44695665a5348e0aba4aa700dedbd80d34949d118692aeeb7b00c34be002383aa06,0x222403588ca8c6e67814a0f,0x6912a84dac637ab11869692a9c5b62281db9500ac9154b82ca10,0x1244c315a640a94e9b0def99305e63082c1df6f824a14,0x88d13f1fb2a0f57812a16,0x1112358af7fd9b2070a07ec47623822a17,0x2234af4b5540877779a9274724e1a4ab99018697d0eb6f82ca1d,0x4448d64ac554f0c6f473c806781aa21,0x446a060311c14023818a22,0x44481a0b62380d51bfcba326fee05a4af83822a29,0x88d40c869b672d2ce1186e07300008e0031045fad96f82ea30,0x444a5664c6ab806585800fb7f81aa3a,0xda2444e7eed7d159dbbf567aef818a3d,0x4d122266f8a833173324db3769cbbafd98b48d241ad7f80000026eef838a3d,0xda246092fa56c88daf810a43,0x134488d623c578e863653ef6b181fb1fd2da3b826a43,0xda2455b1518dea8d247c0057bda8fdacdd88a80400311d88fb54b836a44,0x9a2448f3264b4276bf7f814a4c,0xda2455b20643cb7b352160e236023c00000efa8047470028def838a4c,0x13448819300d57231961647eb776f7f81ea59,0x3441113aad85925b26e0000b1000c47515960e00311f834a5b,0x4882227461256d3435f2c1c035e2c1d835d2d1f826a67,0x44695f54e8829347efb816a6c,0x1112832afc315e64e98210526036a5d834eede57c278df828a6c,0x111bfab808a6d,0x22266b15e74cc936cddb32ef48d241ad7f820a6d,0x2237806a6d,0x444952bdcc90795fe3a72ff074c58e94b07eb1bb21c411d938d76938af038383ea6d,0x44695f54ed3efa7e8655d62381ca73,0x889232bc7993b50be9fa1947ddac141b820a75,0x22346b0380aa76,0x4448d630c578d4a8d52600e9960fc00f464382aa77]
private def models48 : Array Nat := #[0x88d2a3a72dcc148940847b87f4023c2d8823b262309c4a000782589f280c152b5bb565f84aa7e,0x2225aeecaf104764817b690152ff7820a8d,0x2234a91ef54ed3efb4380acb81aa8f,0x2224ad12e3ccc36f3c7f1acefda84288bf004d0e6a8dfbaece610dc4f3eef836a90,0x88d2a018dced5fa93a9f49a1d00a1b2aef3c3d02f8382aa91,0x444a146b12c5400f401d326d915084d0e6a8d55779c845376edcb832a93,0x88d2a31b9daa3484e25692a9d3b62281e9fec154b828a98,0x222753ecc31553654a74c8e6b753b81ca9a,0x2234a8c6e76a8821a48b6028c002b20545d829eec1f82ca9c,0x222753ecaa52e23a72c7c65f070755c74c882e77b30426806c8cc3ef45422fe43e52d2d71f2160a021f848aa2,0x22357f1d4ce57c5f4540c87aa66bbe99eaf820aa9,0x444bfe5fc744cdf1502692be664bb6439d62294f4b1fea4b23266abff798a490e6469a1af842aad,0x111a358ebfe5f4ad8c903814ab0,0x22249b1d1ac478c915e3a1a0b03807f4583f00382aab1,0x2234e93656c54637aa3b7b1763491f000a3f622a8aefb7233a3bb5643ff754b834ab6,0x2224e91ea3264b54d990745f81aab8,0x22358755b2064394bb3d017d1e5eef81cabb,0x22269b1d4ada688305806a85824aeff64ada3822abd,0x2234411dcecad87a05f1364dc4c46c002c4c411e6fdf03be070320f83aac1,0x4449361047636c61256d3416a2c042a2d80332d1f838382aacd,0x1446b02015e46a8829347efb81aad2,0x511226136579132608414980c2367a5ad9aed3315d7e795f09e37fc0020f836ad3,0x288d2288daf80aada,0x51127088b0237c648ae7ad74c4763e88eac0b1b8347efb10891af834ada,0x511a449b1c2365c6894aca8152ed11ed31ec1fc9104000548be225aba0307ee05493915ab2ff842ae0,0x1444d3ae11a15f2441017b698152ff7824ae8,0x288d23958aba6f552d0821a451903efe2ee7fec00565ef773ff7f82caec,0xa224895e2cb91455c76623fcb5402380d99105a58c109a10fb2330fbd1508bf947673051907f84aaee,0xa2348882cecad88fa5f64c06211595ffb7bf3001df5008e0643836af9,0x51134e806ce11110493763092b69ab0c0e028d5647f2d9a51fa3830b05,0x410d60444ee5601b26c7089185c1fc4fb9fbbd30122cb051848a2e1fa3834b0b,0x1042489df74000383816b12]
private def models49 : Array Nat := #[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]
private def models50 : Array Nat := #[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]
private def models51 : Array Nat := #[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]
private def models52 : Array Nat := #[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3802b16,0x1095ee5b80ab16,0x3802b16,0x8a12be6c96154643816b16,0x3802b19,0x10d122266faad15f364a9f291518e6a0f824b19,0x3802b1e,0x844c26c8c523a308002b0e81e4a76544b891cd5c4edb4e7c0328f834b1e,0x3802b28,0x1095a4c8eb8f23340e5b816b28,0x3802b29,0x450d5a2b452d3abb983e523ae6623822b29,0x3802b2e,0x8a17db30de6579c495505b03c2855b83826b2e,0x3802b33,0x84a8dfdf1f46683812b33]
private def models53 : Array Nat := #[0x3802b34,0x1450d6d9123c02a59f7c4950ede86295fcf83824b34,0x3802b36,0x42541c78380eb36,0x3802b38,0x84ad26475c7919afb6e5b816b38,0x3802b38,0x1142628aa9ad0431bcd34c9ccaf818b38,0x3802b38,0x2284c31547fd63185b72ade68381ab38,0x3802b39,0x45098a2a31ba40eb623814b39,0x3802b3b,0x8a131457410c64bc6afaf83816b3b,0x3802b3c,0x8a130c545b72ade6a42eb62381ab3c,0x3802b3e,0x21824541c7d19a90eaf814b3e,0x3802b3f,0x21a2448f1553d4b8633a2f368e790381eb3f,0x3802b40,0x43ca2448f15a240745e6c3664381eb40,0x3802b44,0x4254fdb5a472be3cfd95a46eb623816b44,0x3802b46,0x8a12be6c9614262713b816b46,0x3802b46,0x8a12a97af90140559fee87e230381cb46,0x3802b48,0x4509862a97b8df2a00ab519fef4c8087e2333828b48,0x3802b4a,0x2284c5154a4a05afaae623816b4a]
private def models54 : Array Nat := #[0x3802b4c,0x450b9954bcc47003816b4c,0x3802b50,0x2284c315a64a15ac02db956f3523f5d983820b50,0x3802b52,0x1143568aa5e364eb6a1cacff735756c7f4b03820b52,0x3802b53,0x450b9954bca7a4f828e790381ab53,0x3802b55,0x1142568ded4d0c6e0a00d32336f81cb55,0x3802b59,0x2284c51574c6ab894ae7fba5a62381eb59,0x3802b5b,0x210512226e7988af9b254eab52213fb7b734eab826b5b,0x3802b5c,0x28a122478aa5e745c4d943a50e567fbb1fd2da3b824b5c,0x3802b5c,0x21a2448f1574c319d179a96b818b5c,0x3802b5c,0x514246af1574cdb66ab894ae7fba5aa33822b5c,0x3802b5c,0x4246291d18447578a821d75bdf001925872a25c487139cd39a9f3bda3ceef838b5c,0x3802b61,0x45095e93caf80cb61,0x3802b61,0x8a19ac579d9b254eab5221344bb734eab820b61,0x3802b61,0x8a149f572b8ac3af148ec961ca8971556621cffdef826b61,0x3802b63,0x1142552f71f35d6f812b63,0x3802b63,0x2284c3154bdc63544a672dd9fe4156fd17796f7c4e250382ab63]
private def models55 : Array Nat := #[0x3802b66,0x45095f372def80eb66,0x3802b66,0x2284ad12e3e6c36f3c91daf816b66,0x3802b66,0x8a1314569709623cfbbe062381ab66,0x3802b69,0x8a130c5746ee97695de1ae01902add2903cd62382ab69,0x3802b70,0x45095a4c94b8f9ae592c1583818b70,0x3802b71,0x8a17fcbf80744cdf55a2be6c9614262713b824b71,0x3802b72,0x8a126c76ad11e2a97b8e8682d7977c1dff67fbdfdd83828b72,0x3802b74,0x2284e91e2ae9a9b00633a2e96b81ab74,0x3802b75,0x22869b1d23abc540c46dfd94ae7fb83822b75,0x3802b79,0x8a126c76290c223abc5542b5a9ddf50a5627c9b268c28ce2757fdb20f832b79,0x3802b7e,0x5142578380cb7e,0x3802b7f,0xa284e1111337d568ac3ae27260049a452544b89913886dceefef832b7f,0x3802b86,0x28a1a74578380eb86,0x3802b87,0xa284af1f31774023814b87,0x3802b8a,0x51434ea12ece1118a43088eaf15066fdf073bdb187224d56a4426db76e6b4ebfec4d96f83cb8a,0x3802b8e,0x8a484af00380eb8e]
set_option maxRecDepth 4096 in
private def models : Array (Array Nat) := #[models0,models1,models2,models3,models4,models5,models6,models7,models8,models9,models10,models11,models12,models13,models14,models15,models16,models17,models18,models19,models20,models21,models22,models23,models24,models25,models26,models27,models28,models29,models30,models31,models32,models33,models34,models35,models36,models37,models38,models39,models40,models41,models42,models43,models44,models45,models46,models47,models48,models49,models50,models51,models52,models53,models54,models55]
private def commonWords : Array Nat := #[
  0x3b020d000c0351f64dd50ead1711f0433b0470f3f003400f0004000,0x1f6c3cd005d35b0e1c5501fb4553055ca770ec533746dd1bd0154acb,0x11fc3c9170850711b453310a416501f4bf72aec4673764458056d2f9,0xd0539140446b14d8015266c57f046c0734d74e7b00e47134e6d049,0x2c405d434cf432fe458d0e041f54de4ff337c4dd7225c72f1c0c57b,0x34e48211bbc54d133416203348521d4803f4794f813aa429600f0503,0x412cf6f39a4636307cb472b1c7f915dc37f084c17d001564f4dbcf47,0x59651df3ea4b3b2cccb31290489520f47c512c45a206dc19d1681115,
  0x2c34a45211c7011a0458b142c47d11ec4190b3c1b306d41a311800c5,0x17803cb0dac249087c117012c00b595d4194e74ff13d64eab0768be9,0xcdc7fe4f6d0093facf71300cbfd2c3cac90510a511c2c685138c475,0x43450473e1cf6d316cbed2a04a67212472b1c4454f14ac57e0478365,0x106c53217f02d1239820f187019f18980a700f476a58bd1bb46e50f9,0x2d14a8b29648a1205c81f202c7ef1f3c6fd1a4c50513ac4a311cc465,0x133025d08e8101002563b506d3e148251c546d50593e94f7b3c04c39,0x23247ff1e3c72118444bb123c45b109c56e0e8c3710d5c52c0d0c2d5,
  0x47751d5427d0453f84f7737a4d593074beb0578afb2af4a9b2934989,0xd8433923912e6033c77201a406500e80271d1164158c54f14ff5255,0x1bdc6a9172c5a914a4519146c4bd12cc497122c5fe10543f10f04552,0x30acc052dccb032a5ca8925c40d8239482f1f747df1e947291c8c719,0x4d552e74b1d24148b51fb47651c143ecfef3f7cfcd393ce253874c7d,0x19a85b82030183043c5de0284057593563358d53bf4ee53694d9d359,0x1c3456515144df12bc49d12044690e643850dd435f0c343092400299,0x295ca13284429a24a4941237482b203c81320248011fec7f31f5476f,
  0x3984e5b385ce0d379cd8335ccd5b305c2d02e14b632cfcb392bb4a7f,0x472435e42bd0a74285073416d0533720fc33ee4fa73e34f5b3d3cea3,0x84411a054c7e4042c0f7036c5ec1b694b550bd3a74edd3ad4e151f9,0x102c3fb0f143c70efc3b70e943c80dcc36d0be42a50a7c263088c239,0x13bc4d912d4750124c48511e446f1174461117c459115c5ea01d05d4,0x1e9c7911dc47691dac73f1c3c6cf1acc6a3132867d16452d614fc50d,0x290c91c28fc9c922b8957242c89921cc84f20fc7e51f5c7d31f1c7cb,0x2e64b8d2cdcb2f0a70acf2b0cabf2a7ca912a64a932a54a8729d4a4b]
private def common (i : Nat) : Nat := (commonWords[i/16]! >>> (14*(i%16)))%16384
private def headTag (w : Nat) : Nat := (if w.testBit 0 then (if w.testBit 1 then (if w.testBit 2 then 48 else (if w.testBit 3 then (if w.testBit 4 then (if w.testBit 5 then (if w.testBit 6 then (if w.testBit 7 then 142 else (if w.testBit 8 then 151 else (if w.testBit 9 then 169 else (if w.testBit 10 then 188 else (if w.testBit 11 then (if w.testBit 12 then 221 else 219) else (if w.testBit 12 then 218 else 216)))))) else 127) else 101) else 83) else 68)) else 33) else (if w.testBit 1 then 34 else 38))
def raw (j : Nat) : List Nat :=
  let w := page models j
  let base := w%8192
  K4TapeCodec.read headTag common base ((w >>> 13)%1024) (w >>> 23) 0 0 base base 0x9805ed867364e950
private def trips : Array Nat := #[
  0x304222880c184058a302861414184090810206080c20c0418402,0x6144240c1c2460d90486892034102191c50a10284c7202440e12,0xd2c587162b34e151c68a881c52308292ca1218508cb304461622,0x1134768223a4501d1028e4e30687983338f191e70c89206228831,0x124c949a44a20624a27111238868a442491211231047148281a3c,0x185cb471a5930a2caaa151650a6aac525952918594523c9899e4b,0xe2cd2c2c6465631b0c989960c479c612ca30aea971854b6bb05a,0x1b70e4e3672491389e61c4d2ce2d2e6c6d735b4d9a9b68d48a069,
  0x1f790489a817193e3ac9edc74f4eb87a4d23c9c61e5b60e8e3073,0x113922fb68c81b45bf022a07d1491c8940d44bcd211f6906f3e82,0x21753913a9b8624d450a6923d330389485c49c10a4a1812499e91,0x27915734eaa9e65530baa565153246a496351c92a8a59144b2aa1,0x2aa574db4b96155ccf2ad2895673d0b2a275932c2c555163348ac,0x2a9d895cec3aab61575309c6d82cacc15d560d332f2a99774d4ba,0x2db9a575ad27de68b6bb46ba199650cbaec65595b29d7192c2cc9,0x1b61c3754dcbea6ddd7b6afb9b503ed97186cb4bb66da5a9752d3,
  0x30c5d58e0ea8a174b8cba6fadc9856e3bf071617b8a181c2eb2e1,0x34cdf5036f979a7ce56bd33b5e7966f2cf2793ed3c70b1d98d8eb,0x207213a5f04d6f81e9ac0b5d2050b9017db80e773f34b9f79e8fa,0x36c629be313db7896fb44a17623ae10cdb085ebb42b6d61513b09,0x2baa7344b399a49cd54cc67926344f2992394cf348658e432c919,0x30beb365159aa7acdf7546b9ea34cd51bada4d53526cae833cb41,0x35d2f385779baabce99dc6faae36d371cf2b4dd4da71c2c35d161,0x35bf439dda1d2ecce56e673b723bed89c2cc4edae071b3037d781,
  0x1b63b9df1d8eb86c76c353a5fa9]
private def group (i : Nat) : List Call :=
  let w := (trips[i/10]! >>> (21*(i%10)))%2^21
  (K4Wire.words 6 3 (w >>> 3)).map (fun x => (x,w%8))
private def queries : Array Nat := #[
  0x0,0x0,0x6f2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x9ea4b96012f3b66c00025ab5000048d42008b90a2601091536c00020e5100003f47200787d8860000ef0280001c9ed000038baa,0x31f40000043280000004d000000021000000c720001858c80002f30500005b5da0000b0b540000015e40002af110052d55fb,0x23308d63a44570f000709601800b903d300161a746000028dc80000494d000688a6b00000c46400101e80c001c28e98000029a2,0x4a505fd880092b3aac0111534d9f21a768c003d47ce600708398c00dcef2980001ae42000033a74005c6542c00a0b669800013c9a,0x787d8860000ef0280001c9ed000038baa0000006f20000dbd4801a1b3a1803133f2b005c61e260000b7be8015dab75a8ab32edc,
  0xb0b540000015e40002af110052d55fb009ea4b96012f3b66c00025ab5000048d42008b90a2601091536c00020e5100003f472,0xc720001858c80002f30500005b5da,0x0,0x0,0x8a90a2601211536c00020e5100003bc72007d7d8860000ef0280001c5ed000038baa0000006f200000000000000000000000000,0xaf200016b8c80002ef05000060dda0000c6b540000015e400025b11004ed55fb00a4a4b9601553b66c00025ab5000041d42,0x161a746000028dc80000314d000888a6b00000c464000e1e80c001c28e98000029a20000021f40000043280000004d000000021,0x3d47ce6006e8398c00dcef2980001ae42000027a74005a6542c00c8b669800013c9a001c308d64444570f000709601800b103d3,
  0x6f20000b7d480185b3a18033b3f2b006c61e260000b7be80125ab75a82b32edc56505fd880092b3aac00f5534da1a1a768c,0xa4a4b9601553b66c00025ab5000041d42008a90a2601211536c00020e5100003bc72007d7d8860000ef0280001c5ed000038baa,0xaf200016b8c80002ef05000060dda0000c6b540000015e400025b11004ed55fb,0x0,0x0,0x78b38860001290280001c9ed000056baa0000006f20000000000000000000000000000000000000000000000000000000000000,0xb07b4000000de40002af110052dfdfb009ea2b96012f1166c0001d6b5000048d42008bb9a2601093736c0002065100003f472,0x546400101e80c002828e98000029a20000031f40000003280000004d000000021000000c720001858880002f2a100005b472,
  0x33a74005c6142c00a0826980000a49a0023308d63a56570f000689601800b903d300251a746000028dc80000494d000687a6b,0x5c41e2600006bbe8015dab75a8b2b2edc4a4e5fd880076b3aac0111534d9f2fa768c004747ce600708398c0164ef2980001ae42,0x8bb9a2601093736c0002065100003f4720078b38860001290280001c9ed000056baa0000006f20000dbd4801a1aba180312a72b,0xc720001858880002f2a100005b4720000b07b4000000de40002af110052dfdfb009ea2b96012f1166c0001d6b5000048d42,0x0,0x0,0x6f2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x9ca2b9601691166c0001d6b5000047d4200a3b9a2601753736c00020651000054c7200c0b3886000129028000315ed000056baa,
  0x11f40000003280000004d0000000210000007020000ed88800020aa100004ac720000ae7b4000000de40001f3110044dfdfb,0x21308d65856570f0006896018018903d300251a746000028dc80000194d000587a6b00000546400201e80c002828e98000029a2,0x604e5fd880076b3aac0155534db32fa768c004747ce600d68398c0164ef2980001ae42000015a7400366142c0098826980000a49a,0xc0b3886000129028000315ed000056baa0000006f200006dd4800f1aba180242a72b005a41e2600006bbe80109ab75a7b2b2edc,0xae7b4000000de40001f3110044dfdfb009ca2b9601691166c0001d6b5000047d4200a3b9a2601753736c00020651000054c72,0x7020000ed88800020aa100004ac72,0x0,0x0,
  0x0,0xc720001858c80002f30500005b5da0000b0b540000015e40000000000000000000000000000000000000000000000000000,0x1674746000068dc80000494d000688a6b00000c46400119880c001f28e98000371a20000031f40000043280003204d000000021,0x3d80ce600708198c00dceb29800009e42000033a74005c6542c00a0b669800013c9a0023d38d63a45a30f000733a01800bbd3d3,0x420000dbd4801a1b3a1803133f2b005c61e260000b7be8015f7775a8ab6dedc4a50d8d880093abaac0112374d9f21c3e8c,0x9ea4e56012f3bc4c00025b7d000048d3a008b90a1601091534c00020e4d00003f29a00787d4d60000ee8c80001c87d0000388ca,0xc720001858c80002f30500005b5da0000b0b540000015e40002afa90052d5743,0x0,
  0x0,0x0,0xc6b540000015e4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0xc464000f9880c001f28e98000371a20000021f40000043280003204d000000021000000af200016b8c80002ef05000060dda,0x27a74005a6542c00c8b669800013c9a001cd38d64445a30f000733a01800b3d3d3001674746000068dc80000314d000888a6b,0x6c61e260000b7be801277775a82b6dedc5650d8d880093abaac00f6374da1a1c3e8c003d80ce6006e8198c00dceb29800009e42,0x8a90a1601211534c00020e4d00003ba9a007d7d4d60000ee8c80001c47d0000388ca0000000420000b7d480185b3a18033b3f2b,0xaf200016b8c80002ef05000060dda0000c6b540000015e400025ba9004ed574300a4a4e5601553bc4c00025b7d000041d3a,
  0x0,0x0,0x0,0x0,0x31f40001d63280003204d000000021000000c720000000000000000000000000000000000000000000000000000000000000,0x23d38d63bc3a30f0024b3a01800bbd3d300d474746000068dc80000494d0006f6a6b0000ac46400119880c037b28e98000371a2,0x4a99d8d88008babaac0112374d9f6bc3e8c007f80ce600708198c0334eb29800009e42000033a74005ddf42c00a2ca6980002c49a,0x78d04d60000e68c80001c87d0000648ca0000000420000dbd4801a3c7a180315c72b005c5ee26000049be8015f7775a8f26dedc,
  0xb02a40000001240002afa90052f3f43009ea0e56012e99c4c0000637d000048d3a008bdaa1601090d34c0000e64d00003f29a,0xc72000185e680002f2f900005b322,0x0,0x0,0x0,0x0,0xd474746000068dc800030d4d007976a6b0000ac46401d39880c037b28e98000371a20000f41f40001d63280003204d000000021,0x7f80ce601a48198c0334eb29800009e42000069a74017bdf42c03c2ca6980002c49a00a6d38d7cdc3a30f0024b3a01806e3d3d3,
  0x4200005fd48018fc7a1805bdc72b00ee5ee26000049be8014b7775cff26dedce399d8d88008babaac0232374decebc3e8c,0x98a0e5601c099c4c0000637d00001fd3a0085daa1601ad0d34c0000e64d00003ca9a00cfd04d60000e68c800032c7d0000648ca,0xe2000053e68000176f9000058b220000ec2a400000012400007ba90025f3f43]
def calls (i : Nat) : List Call :=
  let w := (queries[i/12]! >>> (35*(i%12)))%2^35
  if w=0 then [] else (i%56,0)::(K4Wire.words 8 (w%8) (w >>> 3)).flatMap group
private def premiseCode : Nat → Nat
  | 0 => 0x4655f402a021016806e9bc058a6e000802e01f01780608b4f
  | 1 => 0x46d5f402a021016806e9bc058a6e000802e01f01780608b4f
  | 2 => 0x4655f402a021016806a9bc058a6e000802e01f01780608b4f
  | 3 => 0x46d5f402a021016806a9bc058a6e000802e01f01780608b4f
  | 4 => 0x4655f4028021016806e9bc058a6e000802e01f01780608b4f
  | 5 => 0x46d5f4028021016806e9bc058a6e000802e01f01780608b4f
  | 6 => 0x4655f4028021016806a9bc058a6e000802e01f01780608b4f
  | 7 => 0x46d5f4028021016806a9bc058a6e000802e01f01780608b4f
  | 8 => 0x4655f402a020016806e9bc058a6e000802e01f01780608b4f
  | 9 => 0x46d5f402a020016806e9bc058a6e000802e01f01780608b4f
  | 10 => 0x4655f402a020016806a9bc058a6e000802e01f01780608b4f
  | 11 => 0x46d5f402a020016806a9bc058a6e000802e01f01780608b4f
  | 12 => 0x4655f4028020016806e9bc058a6e000802e01f01780608b4f
  | 13 => 0x46d5f4028020016806e9bc058a6e000802e01f01780608b4f
  | 14 => 0x4655f4028020016806a9bc058a6e000802e01f01780608b4f
  | 15 => 0x46d5f4028020016806a9bc058a6e000802e01f01780608b4f
  | 16 => 0x4655f402a021016006e9bc058a6e000802e01f01780608b4f
  | 17 => 0x46d5f402a021016006e9bc058a6e000802e01f01780608b4f
  | 18 => 0x4655f402a021016006a9bc058a6e000802e01f01780608b4f
  | 19 => 0x46d5f402a021016006a9bc058a6e000802e01f01780608b4f
  | 20 => 0x4655f4028021016006e9bc058a6e000802e01f01780608b4f
  | 21 => 0x46d5f4028021016006e9bc058a6e000802e01f01780608b4f
  | 22 => 0x4655f4028021016006a9bc058a6e000802e01f01780608b4f
  | 23 => 0x46d5f4028021016006a9bc058a6e000802e01f01780608b4f
  | 24 => 0x4655f402a020016006e9bc058a6e000802e01f01780608b4f
  | 25 => 0x46d5f402a020016006e9bc058a6e000802e01f01780608b4f
  | 26 => 0x4655f402a020016006a9bc058a6e000802e01f01780608b4f
  | 27 => 0x46d5f402a020016006a9bc058a6e000802e01f01780608b4f
  | 30 => 0x4655f4028020016006a9bc058a6e000802e01f01780608b4f
  | 31 => 0x46d5f4028020016006a9bc058a6e000802e01f01780608b4f
  | _ => 0
def start (i : Nat) (odd : Bool) : Facts :=
  let w := premiseCode (2*(i/56)+odd.toNat)
  (K4Wire.words 13 (w%32) (w/32)).map K4Packet.lit
def tape (j : Nat) := decode (raw j)
def live (j : Nat) : Bool := decide (0< page models j)
private def impossible : Array Nat := #[
  0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,
  0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,
  0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,
  0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,
  0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,
  0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,
  0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,
  0x0,0x0,0x0,0x0,0x0,0x22e00008b800022e00008b800022e00008b800022e00008b800022e00008b8,0x22e00008b800022e00008b800022e00008b800022e00008b800022e00008b8,0x22e00008b800022e00008b800022e00008b800022e00008b800022e00008b8,
  0x22e00008b800022e00008b800022e00008b800022e00008b800022e00008b8,0x22e00008b800022e00008b800022e00008b800022e00008b800022e00008b8,0x22e00008b800022e00008b800022e00008b800022e00008b800022e00008b8,0x22e00008b8,0x0,0x0,0x0,0x0,
  0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,
  0x0,0x0,0x0,0x0,0x22e00008b800022e00008b800022e00008b800022e00008b800022e00008b8,0x22e00008b800022e00008b800022e00008b800022e00008b800022e00008b8,0x22e00008b800022e00008b800022e00008b800022e00008b800022e00008b8,0x22e00008b800022e00008b800022e00008b800022e00008b800022e00008b8,
  0x22e00008b800022e00008b800022e00008b800022e00008b800022e00008b8,0x22e00008b800022e00008b800022e00008b8]
def closed (j : Nat) : Nat := (impossible[j/20]?.getD 0 >>> (13*(j%20)))%8192
def ready (j : Nat) : Bool :=
  let odd := decide (j%2=1)
  !live j || (if closed j=0 then K4Quick.wave core 2960 (K4Atlas.Parity.wordCell 5 odd (calls (j/2))) (tape j) (K4Quick.word (start (j/2) odd)) else decide (closed j-1<2960) && (core (closed j-1)).all (fun p => decide (p∈start (j/2) odd)))
end K4ParityPacket.B5
end

section
open K4Guard K4Linear K4Atlas
open OMA.S_oeis_a347637 OMA.A347637.Blocks OMA.A347637.Blocks.Oracle
namespace K4ParityPacket

namespace B5
theorem actual_row {q : Counts} {p : Pattern} {k a b c d i : Nat}
    (hs : Inputs k q p a b c d) (hlevel : count q=5)
    (cap : k*count q+(a+b+c+d)≤6*k+9) (reach : count q=5 → a≤5)
    (good : ∀ j<1792,ready j=true)
    (records : ∀ odd : Bool, i<896 ∧ live (2*i+odd.toNat)=true ∧ start i odd=domain 5 p odd ∧
      (∀ c∈calls i,c.2<5) ∧ K4Packet.physicalOK B5Data.counts5 q p (Wire.countRank q) (calls i)=true) :
    rawResult k (k*count q+(a+b+c+d)) q p ![a,b,c,d] := by
  let n:=k*count q+(a+b+c+d)
  let odd:=decide (n%2=1)
  let x : V := ⟨k,a,b,c,d⟩
  obtain ⟨lt,live',start',bounds,layout⟩ := records odd
  have nsum : 2*i+odd.toNat<1792 := by cases hv : odd <;> simp <;> omega
  have fst : (2*i+odd.toNat)/2=i := by cases hv : odd <;> simp <;> omega
  have flag : decide ((2*i+odd.toNat)%2=1)=odd := by cases hv : odd <;> simp <;> omega
  have check := good _ nsum
  simp only [ready,live',Bool.not_true,Bool.false_or,flag,fst] at check
  have physical : agree (fun j => (bank j).value x) (start i odd) := by
    rw [start']
    exact domain_sound hlevel hs (by omega) (by simpa only [hlevel] using cap)
      (fun e => reach (hlevel.trans e)) (by simp only [odd,n,hlevel])
  have game := of_ready (tier:=5) (x:=x) (fun j hj => allImpossible (by simp [x,V.nn]) j hj) physical bounds check
  exact K4Packet.checked_oriented B5Data.represents layout (by simp [n,odd]) game
end B5
end K4ParityPacket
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
private theorem pg5_0 : page 5 0 4 B5Data.counts5=true := by decide +kernel
private theorem pg5_4 : page 5 4 4 B5Data.counts5=true := by decide +kernel
private theorem pg5_8 : page 5 8 4 B5Data.counts5=true := by decide +kernel
private theorem pg5_12 : page 5 12 4 B5Data.counts5=true := by decide +kernel
private theorem pg5_16 : page 5 16 4 B5Data.counts5=true := by decide +kernel
private theorem pg5_20 : page 5 20 4 B5Data.counts5=true := by decide +kernel
private theorem pg5_24 : page 5 24 4 B5Data.counts5=true := by decide +kernel
private theorem pg5_28 : page 5 28 4 B5Data.counts5=true := by decide +kernel
private theorem pg5_32 : page 5 32 4 B5Data.counts5=true := by decide +kernel
private theorem pg5_36 : page 5 36 4 B5Data.counts5=true := by decide +kernel
private theorem pg5_40 : page 5 40 4 B5Data.counts5=true := by decide +kernel
private theorem pg5_44 : page 5 44 4 B5Data.counts5=true := by decide +kernel
private theorem pg5_48 : page 5 48 1 B5Data.counts5=true := by decide +kernel
private theorem pg5_49 : page 5 49 1 B5Data.counts5=true := by decide +kernel
private theorem pg5_50 : page 5 50 1 B5Data.counts5=true := by decide +kernel
private theorem pg5_51 : page 5 51 1 B5Data.counts5=true := by decide +kernel
private theorem pg5_52 : page 5 52 4 B5Data.counts5=true := by decide +kernel
theorem cells5 (q : Counts) (hs : sum4 q.position=5) : cell 5 q=true := by
  apply List.all_eq_true.mp ?_ q (B5Data.mem_of_sum q hs)
  have eq : B5Data.counts5=((B5Data.counts5.drop 0).take 4) ++ ((B5Data.counts5.drop 4).take 4) ++ ((B5Data.counts5.drop 8).take 4) ++ ((B5Data.counts5.drop 12).take 4) ++ ((B5Data.counts5.drop 16).take 4) ++ ((B5Data.counts5.drop 20).take 4) ++ ((B5Data.counts5.drop 24).take 4) ++ ((B5Data.counts5.drop 28).take 4) ++ ((B5Data.counts5.drop 32).take 4) ++ ((B5Data.counts5.drop 36).take 4) ++ ((B5Data.counts5.drop 40).take 4) ++ ((B5Data.counts5.drop 44).take 4) ++ ((B5Data.counts5.drop 48).take 1) ++ ((B5Data.counts5.drop 49).take 1) ++ ((B5Data.counts5.drop 50).take 1) ++ ((B5Data.counts5.drop 51).take 1) ++ ((B5Data.counts5.drop 52).take 4) := rfl
  rw [eq]
  simp only [List.all_append,page_eval,pg5_0,pg5_4,pg5_8,pg5_12,pg5_16,pg5_20,pg5_24,pg5_28,pg5_32,pg5_36,pg5_40,pg5_44,pg5_48,pg5_49,pg5_50,pg5_51,pg5_52,Bool.and_self]
theorem zeroLaw5 (higher : Reads 5) (lower : Reads 4) (k T : Nat) (q : Counts) (p : Pattern)
    (hs : sum4 q.position=5) (hz : hasZero q.position p=true) : law k T q p :=
  law_of_cell higher lower k T q p hs (by decide) hz (cells5 q hs)
end K4Atlas.Norm
open OMA.S_oeis_a347637 OMA.A347637.Blocks OMA.A347637.Blocks.Oracle
namespace K4Atlas.Norm
theorem five (k T : Nat) (q : Counts) (p : Pattern) (hq : q.q0+q.q1+q.q2+q.q3=5)
    (hz : hasZero q.position p=true) : law k T q p :=
  zeroLaw5 B5Data.read_of_sum B4Data.read_of_sum k T q p hq hz
end K4Atlas.Norm
end

section
namespace K4ParityPacket.B5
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
private theorem wave17 : K4Pages.Verified ready 1088 1152 := by
  iterate 4 (all_goals apply K4Pages.halves)
  all_goals apply K4Pages.check <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem wave18 : K4Pages.Verified ready 1152 1216 := by
  iterate 4 (all_goals apply K4Pages.halves)
  all_goals apply K4Pages.check <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem wave19 : K4Pages.Verified ready 1216 1280 := by
  iterate 4 (all_goals apply K4Pages.halves)
  all_goals apply K4Pages.check <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem wave20 : K4Pages.Verified ready 1280 1344 := by
  iterate 4 (all_goals apply K4Pages.halves)
  all_goals apply K4Pages.check <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem wave21 : K4Pages.Verified ready 1344 1408 := by
  iterate 4 (all_goals apply K4Pages.halves)
  all_goals apply K4Pages.check <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem wave22 : K4Pages.Verified ready 1408 1472 := by
  iterate 4 (all_goals apply K4Pages.halves)
  all_goals apply K4Pages.check <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem wave23 : K4Pages.Verified ready 1472 1536 := by
  iterate 4 (all_goals apply K4Pages.halves)
  all_goals apply K4Pages.check <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem wave24 : K4Pages.Verified ready 1536 1600 := by
  iterate 4 (all_goals apply K4Pages.halves)
  all_goals apply K4Pages.check <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem wave25 : K4Pages.Verified ready 1600 1664 := by
  iterate 4 (all_goals apply K4Pages.halves)
  all_goals apply K4Pages.check <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem wave26 : K4Pages.Verified ready 1664 1728 := by
  iterate 4 (all_goals apply K4Pages.halves)
  all_goals apply K4Pages.check <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem wave27 : K4Pages.Verified ready 1728 1792 := by
  iterate 4 (all_goals apply K4Pages.halves)
  all_goals apply K4Pages.check <;> decide +kernel
theorem allReady (i : Nat) (hi : i<1792) : ready i=true := (K4Pages.join (K4Pages.join (K4Pages.join (K4Pages.join wave0 (K4Pages.join wave1 wave2)) (K4Pages.join (K4Pages.join wave3 wave4) (K4Pages.join wave5 wave6))) (K4Pages.join (K4Pages.join wave7 (K4Pages.join wave8 wave9)) (K4Pages.join (K4Pages.join wave10 wave11) (K4Pages.join wave12 wave13)))) (K4Pages.join (K4Pages.join (K4Pages.join wave14 (K4Pages.join wave15 wave16)) (K4Pages.join (K4Pages.join wave17 wave18) (K4Pages.join wave19 wave20))) (K4Pages.join (K4Pages.join wave21 (K4Pages.join wave22 wave23)) (K4Pages.join (K4Pages.join wave24 wave25) (K4Pages.join wave26 wave27))))) i (Nat.zero_le _) hi
end K4ParityPacket.B5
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
theorem good5_0 : checkRecords B5Data.counts5 56 5 B5.live B5.start B5.calls ⟨false,false,false,true⟩=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem good5_1 : checkRecords B5Data.counts5 56 5 B5.live B5.start B5.calls ⟨false,false,false,false⟩=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem good5_2 : checkRecords B5Data.counts5 56 5 B5.live B5.start B5.calls ⟨false,false,true,true⟩=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem good5_3 : checkRecords B5Data.counts5 56 5 B5.live B5.start B5.calls ⟨false,false,true,false⟩=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem good5_4 : checkRecords B5Data.counts5 56 5 B5.live B5.start B5.calls ⟨false,true,false,true⟩=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem good5_5 : checkRecords B5Data.counts5 56 5 B5.live B5.start B5.calls ⟨false,true,false,false⟩=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem good5_6 : checkRecords B5Data.counts5 56 5 B5.live B5.start B5.calls ⟨false,true,true,true⟩=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem good5_7 : checkRecords B5Data.counts5 56 5 B5.live B5.start B5.calls ⟨false,true,true,false⟩=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem good5_8 : checkRecords B5Data.counts5 56 5 B5.live B5.start B5.calls ⟨true,false,false,true⟩=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem good5_9 : checkRecords B5Data.counts5 56 5 B5.live B5.start B5.calls ⟨true,false,false,false⟩=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem good5_10 : checkRecords B5Data.counts5 56 5 B5.live B5.start B5.calls ⟨true,false,true,true⟩=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem good5_11 : checkRecords B5Data.counts5 56 5 B5.live B5.start B5.calls ⟨true,false,true,false⟩=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem good5_12 : checkRecords B5Data.counts5 56 5 B5.live B5.start B5.calls ⟨true,true,false,true⟩=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem good5_13 : checkRecords B5Data.counts5 56 5 B5.live B5.start B5.calls ⟨true,true,false,false⟩=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem good5_14 : checkRecords B5Data.counts5 56 5 B5.live B5.start B5.calls ⟨true,true,true,true⟩=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem good5_15 : checkRecords B5Data.counts5 56 5 B5.live B5.start B5.calls ⟨true,true,true,false⟩=true := by decide +kernel
end
end K4ParityPacket
open OMA.S_oeis_a347637 OMA.A347637.Blocks OMA.A347637.Blocks.Oracle K4Guard K4Atlas
namespace K4ParityPacket
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem records5 (q : Counts) (p : Pattern) (hsum : q.q0+q.q1+q.q2+q.q3=5) (hz : hasZero q.position p=false) (odd : Bool) :
    let i := 56*patternId p+Wire.countRank q
    i<896 ∧ B5.live (2*i+odd.toNat)=true ∧ B5.start i odd=domain 5 p odd ∧
    (∀c∈B5.calls i,c.2<5) ∧ K4Packet.physicalOK B5Data.counts5 q p (Wire.countRank q) (B5.calls i)=true := by
  apply read_records (rank := B5Data.rank_ok) (hq := B5Data.mem_of_sum q hsum) (hz := hz)
  obtain ⟨u,v,w,z⟩ := p
  cases u <;> cases v <;> cases w <;> cases z
  · exact good5_1
  · exact good5_0
  · exact good5_3
  · exact good5_2
  · exact good5_5
  · exact good5_4
  · exact good5_7
  · exact good5_6
  · exact good5_9
  · exact good5_8
  · exact good5_11
  · exact good5_10
  · exact good5_13
  · exact good5_12
  · exact good5_15
  · exact good5_14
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


theorem up5 : OMA.R_oeis_a347637_R1.H3 := by
  intro k odd hk before
  have prevLayer : Certified k 4 := before
  change Certified k 5
  have ho : k%2=1 := by obtain ⟨s,eq⟩ := odd; omega
  apply raise (by decide) (by decide) prevLayer
  · intro b r hb
    exact B4Data.verdict_of_sum k b r (by simpa only [Fin.sum_univ_four] using hb)
  · intro b r hb
    exact B5Data.verdict_of_sum k b r (by simpa only [Fin.sum_univ_four] using hb)
  · apply normalization (by decide)
    intro q deg p z
    exact K4Atlas.Norm.five k (6*k+9) q p deg z
  · apply moves (by decide) hk ho
    intro q p a b c d hs deg cap reach hz
    exact K4ParityPacket.B5.actual_row hs deg cap reach K4ParityPacket.B5.allReady
      (K4ParityPacket.records5 q p deg hz)

end K4Fallback
end

theorem OMA.solution : OMA.R_oeis_a347637_R1.H3 := by
  exact K4Fallback.up5
