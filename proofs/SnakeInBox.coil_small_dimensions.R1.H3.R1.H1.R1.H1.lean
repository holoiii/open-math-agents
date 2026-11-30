import OMAReductions.R_SnakeInBox_coil_small_dimensions_R1_H3_R1_H1_R1

/-!
A normalized 45-vertex induced path in the seven-cube has a run of five
different transition directions. Assuming otherwise, each new edge following
four distinct directions must reuse one of them. The two masks record occupied
labels and forbidden neighbors on the two parity sheets. The proofs below show
that a genuine induced path never steps onto a forbidden label. When a new
direction is allowed by both tests, the finite search checks that extension.

Kochut (1996) used first-occurrence order of directions in exhaustive
seven-cube searches. Hood, Recoskie, Sawada and Wong give this convention and
the forbidden-neighbor test in sections 2 and 2.1 (doi:10.1007/s10878-013-9630-z).
Here the three unused coordinates are explicitly permuted into first-occurrence
order. The local five-direction implication and its finite verification are
independent of the published maximum cycle length.
-/

-- Credit: @holoiii
namespace OMA.Q7.Prune

def colors : List ℕ := [0,1,2,4,8,16,32]

def hood (v : ℕ) : ℕ :=
  (1 <<< v) ||| (1 <<< (v ^^^ 1)) ||| (1 <<< (v ^^^ 2)) ||| (1 <<< (v ^^^ 4)) |||
  (1 <<< (v ^^^ 8)) ||| (1 <<< (v ^^^ 16)) ||| (1 <<< (v ^^^ 32))

def opts (a b c d : ℕ) : List ℕ :=
  if a=b ∨ a=c ∨ a=d ∨ b=c ∨ b=d ∨ c=d then colors else [a,b,c,d]

def bans (p : ℕ → BitVec 6) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | i+1 =>
    let h := bans p i
    (h.2 ||| hood (p i).toNat,h.1 ||| (1 <<< (p i).toNat))

end OMA.Q7.Prune

namespace OMA.Q7.Prune

theorem hood_free (v w : ℕ) (h : v ^^^ w ∉ colors) : (hood v).testBit w = false := by
  have distinct {a : ℕ} (ha : a ∈ colors) : v ^^^ a ≠ w := by
    rintro rfl
    exact h (by simpa [← Nat.xor_assoc] using ha)
  have hd : v ≠ w := by simpa using (distinct (a := 0) (by decide))
  simp only [hood, Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
  simp [hd, distinct (a := 1) (by decide), distinct (a := 2) (by decide),
    distinct (a := 4) (by decide), distinct (a := 8) (by decide), distinct (a := 16) (by decide),
    distinct (a := 32) (by decide)]

theorem bans_ok (p : ℕ → BitVec 6)
    (same : ∀ i j : ℕ, i < j → j ≤ 44 → i % 2 = j % 2 → p i ≠ p j)
    (chord : ∀ i j : ℕ, i + 1 < j → j ≤ 44 → i % 2 ≠ j % 2 → (p i ^^^ p j).toNat ∉ colors)
    (n t : ℕ) (hn : n < t) (ht : t ≤ 44) :
    (if n % 2 = t % 2 then (bans p n).1 else (bans p n).2).testBit (p t).toNat = false := by
  induction n with
  | zero => simp [bans]
  | succ n ih =>
    have old := ih (by omega)
    by_cases h : (n+1) % 2 = t % 2
    · have h' : n % 2 ≠ t % 2 := by omega
      rw [if_neg h'] at old
      have fresh := hood_free (p n).toNat (p t).toNat
        (by simpa only [BitVec.toNat_xor] using chord n t hn ht h')
      simp only [if_pos h, bans, Nat.testBit_or, old, fresh, Bool.false_or]
    · have h' : n % 2 = t % 2 := by omega
      rw [if_pos h'] at old
      have fresh : (p n).toNat ≠ (p t).toNat :=
        fun e => same n t (by omega) ht h' (BitVec.eq_of_toNat_eq e)
      simp only [if_neg h, bans, Nat.testBit_or, old, Bool.false_or, Nat.shiftLeft_eq,
        Nat.one_mul, Nat.testBit_two_pow, decide_eq_false fresh]

theorem next_free (p : ℕ → BitVec 6)
    (same : ∀ i j : ℕ, i < j → j ≤ 44 → i % 2 = j % 2 → p i ≠ p j)
    (chord : ∀ i j : ℕ, i + 1 < j → j ≤ 44 → i % 2 ≠ j % 2 → (p i ^^^ p j).toNat ∉ colors)
    (n : ℕ) (hn : n+1 ≤ 44) : (bans p n).2.testBit (p (n+1)).toNat = false := by
  simpa only [if_neg (show n%2 ≠ (n+1)%2 by omega)] using
    bans_ok p same chord n (n+1) (by omega) hn

end OMA.Q7.Prune

namespace OMA.Q7.Prune

def orderedSearch : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0,_,_,_,_,_,_,_,_ => true
  | n+1,v,A,B,a,b,c,d,m =>
    let A' := B ||| hood v
    let B' := A ||| (1 <<< v)
    (opts a b c d).any fun e =>
      let w := v ^^^ e
      decide (e≤2*m) && !B.testBit w && orderedSearch n w A' B' b c d e (max m e)

theorem ordered_step {n v A B a b c d m : ℕ} (children : List ℕ)
    (check : (opts a b c d).filter (fun e => decide (e≤2*m) && !B.testBit (v ^^^ e))=children)
    (close : ∀ e∈children, orderedSearch n (v ^^^ e) (B ||| hood v) (A ||| (1 <<< v)) b c d e (max m e)=false) :
    orderedSearch (n+1) v A B a b c d m=false := by
  apply List.any_eq_false.mpr
  intro e he
  cases h : (decide (e≤2*m) && !B.testBit (v ^^^ e)) with
  | false => simp only [h,Bool.false_and,Bool.false_eq_true,not_false_eq_true]
  | true =>
    have hmem : e∈children := check ▸ List.mem_filter.mpr ⟨he,h⟩
    simp [h,close e hmem]

end OMA.Q7.Prune

namespace OMA.Q7.Prune

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
/-- Permute the unused three coordinates in increasing order of their first
occurrences, fixing all three low bits. -/
theorem color_order (p : ℕ → BitVec 6) :
    ∃ F : BitVec 6 ≃ BitVec 6,
      (∀ x y, F (x ^^^ y) = F x ^^^ F y) ∧
      (∀ x, (F x).toNat ∈ colors ↔ x.toNat ∈ colors) ∧
      F 0 = 0 ∧ F 1 = 1 ∧ F 2 = 2 ∧ F 3 = 3 ∧ F 7 = 7 ∧
      ∀ n < 44, ((F (p n) ^^^ F (p (n+1))) = 16 →
        ∃ j < n, (F (p j) ^^^ F (p (j+1))) = 8) ∧
        ((F (p n) ^^^ F (p (n+1))) = 32 →
        ∃ j < n, (F (p j) ^^^ F (p (j+1))) = 16) := by
  let axes : Fin 6 → Nat × Nat × Nat := ![(3,4,5),(3,5,4),(4,3,5),(4,5,3),(5,3,4),(5,4,3)]
  let a (i : Fin 6) := (1 : BitVec 6) <<< (axes i).1
  let b (i : Fin 6) := (1 : BitVec 6) <<< (axes i).2.1
  let c (i : Fin 6) := (1 : BitVec 6) <<< (axes i).2.2
  let ren (i : Fin 6) (x : BitVec 6) : BitVec 6 := BitVec.ofBoolListLE
    [x.getLsbD 0, x.getLsbD 1, x.getLsbD 2,
      x.getLsbD (axes i).1, x.getLsbD (axes i).2.1, x.getLsbD (axes i).2.2]
  let inv : Fin 6 → Fin 6 := ![0,1,2,4,3,5]
  have check : ∀ i : Fin 6,
      (∀ x, ren (inv i) (ren i x) = x) ∧
      (∀ x, (ren i x).toNat ∈ colors ↔ x.toNat ∈ colors) ∧
      ren i 0=0 ∧ ren i 1=1 ∧ ren i 2=2 ∧ ren i 3=3 ∧ ren i 7=7 ∧
      a i ≠ b i ∧ b i ≠ c i ∧ ren i (a i)=8 ∧ ren i (b i)=16 ∧ ren i (c i)=32 := by
    dsimp only [ren, inv, axes, a, b, c]
    decide +kernel
  have linear (i : Fin 6) (x y : BitVec 6) : ren i (x ^^^ y) = ren i x ^^^ ren i y := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [ren, BitVec.getLsbD_xor, BitVec.getLsbD_ofBoolListLE] <;> rfl
  classical
  let edge (j : ℕ) := p j ^^^ p (j+1)
  let seen (x : BitVec 6) : Prop := ∃ j < 44, edge j = x
  let rank (x : BitVec 6) := if h : seen x then Nat.find h else 44
  have earliest (x : BitVec 6) (j : ℕ) (hj : j<44) (he : edge j=x) : rank x ≤ j := by
    have h : seen x := ⟨j,hj,he⟩
    exact (dif_pos h ▸ Nat.find_min' h ⟨hj,he⟩ : (if h : seen x then Nat.find h else 44) ≤ j)
  have atRank (x : BitVec 6) (ht : rank x < 44) : edge (rank x) = x := by
    by_cases h : seen x
    · simpa only [rank, dif_pos h] using (Nat.find_spec h).2
    · simp [rank,h] at ht
  have earlier {x y : BitVec 6} (hd : x ≠ y) (hl : rank x ≤ rank y) {n : ℕ}
      (hn : n<44) (hy : edge n=y) : ∃ j<n, edge j=x := by
    have hy' := earliest y n hn hy
    have hx' := atRank x (by omega)
    exact ⟨rank x, lt_of_le_of_ne (le_trans hl hy') (fun h => hd (hx'.symm.trans (h ▸ hy))), hx'⟩
  obtain ⟨i, ab, bc⟩ : ∃ i : Fin 6, rank (a i) ≤ rank (b i) ∧ rank (b i) ≤ rank (c i) := by
    by_cases r1 : rank 8 ≤ rank 16
    · by_cases r2 : rank 16 ≤ rank 32
      · exact ⟨0, r1, r2⟩
      · by_cases r3 : rank 8 ≤ rank 32
        · exact ⟨1,r3,le_of_not_ge r2⟩
        · exact ⟨4,le_of_not_ge r3,r1⟩
    · by_cases r3 : rank 8 ≤ rank 32
      · exact ⟨2,le_of_not_ge r1,r3⟩
      · by_cases r2 : rank 16 ≤ rank 32
        · exact ⟨3, r2, le_of_not_ge r3⟩
        · exact ⟨5,le_of_not_ge r2,le_of_not_ge r1⟩
  obtain ⟨left, color, f0,f1,f2,f3,f7, nab,nbc,ea,eb,ec⟩ := check i
  have injective := Function.LeftInverse.injective left
  have invInv : ∀ j, inv (inv j) = j := by dsimp only [inv]; decide
  let F : BitVec 6 ≃ BitVec 6 :=
    ⟨ren i, ren (inv i), left, fun x => by simpa only [invInv] using (check (inv i)).1 x⟩
  refine ⟨F, linear i, color, f0,f1,f2,f3,f7, ?_⟩
  intro n hn
  constructor
  · intro h
    obtain ⟨j,hj,he⟩ := earlier nab ab hn (injective (((linear i _ _).trans h).trans eb.symm))
    exact ⟨j,hj,(linear i _ _).symm.trans ((congrArg (ren i) he).trans ea)⟩
  · intro h
    obtain ⟨j,hj,he⟩ := earlier nbc bc hn (injective (((linear i _ _).trans h).trans ec.symm))
    exact ⟨j,hj,(linear i _ _).symm.trans ((congrArg (ren i) he).trans eb)⟩

end OMA.Q7.Prune

namespace OMA.Q7.Prune

private def orderedEdge (p : ℕ → BitVec 6) (i : ℕ) : ℕ := (p i ^^^ p (i+1)).toNat

private theorem orderedOptsMem {a b c d e : ℕ} (he : e∈colors) (hn : ¬[a,b,c,d,e].Nodup) :
    e∈opts a b c d := by
  unfold opts
  split
  · exact he
  · rename_i h
    by_contra bad
    apply hn
    simp only [List.mem_cons,List.mem_nil_iff,or_false,not_or] at bad
    simp only [not_or] at h
    simp_all [List.nodup_cons,eq_comm]

private def maxSeen (p : ℕ → BitVec 6) : ℕ → ℕ
  | 0 => 4
  | n+1 => max (maxSeen p n) (orderedEdge p n)

private theorem maxSeen_four (p : ℕ → BitVec 6) (n : ℕ) : 4 ≤ maxSeen p n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.le_trans ih (Nat.le_max_left ..)

private theorem maxSeen_bound (p : ℕ → BitVec 6) (i n : ℕ) (hi : i<n) : orderedEdge p i ≤ maxSeen p n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : i=n
    · subst i; exact Nat.le_max_right ..
    · exact Nat.le_trans (ih (by omega)) (Nat.le_max_left ..)

private theorem next_ordered (p : ℕ → BitVec 6) (n : ℕ) (adj : orderedEdge p n∈colors)
    (ord : (p n ^^^ p (n+1)=16 → ∃ j<n, p j ^^^ p (j+1)=8) ∧
      (p n ^^^ p (n+1)=32 → ∃ j<n, p j ^^^ p (j+1)=16)) :
    orderedEdge p n≤2*maxSeen p n := by
  have base := maxSeen_four p n
  have prior {a b : BitVec 6} (h : p n ^^^ p (n+1)=a → ∃j<n, p j ^^^ p (j+1)=b)
      (he : orderedEdge p n=a.toNat) : b.toNat ≤ maxSeen p n := by
    obtain ⟨j,hj,e⟩ := h (BitVec.eq_of_toNat_eq he)
    simpa only [orderedEdge,e] using maxSeen_bound p j n hj
  simp only [colors,List.mem_cons,List.mem_nil_iff,or_false] at adj
  rcases adj with h|h|h|h|h|h|h
  all_goals first | omega | skip
  · have bound : 8 ≤ maxSeen p n := prior ord.1 h
    omega
  · have bound : 16 ≤ maxSeen p n := prior ord.2 h
    omega

private theorem ordered_realizes (p : ℕ → BitVec 6)
    (adj : ∀ i : ℕ, i<44 → orderedEdge p i∈colors)
    (same : ∀ i j : ℕ, i<j → j≤44 → i%2=j%2 → p i≠p j)
    (chord : ∀ i j : ℕ, i+1<j → j≤44 → i%2≠j%2 → (p i ^^^ p j).toNat∉colors)
    (ord : ∀ n<44, (p n ^^^ p (n+1)=16 → ∃ j<n, p j ^^^ p (j+1)=8) ∧
      (p n ^^^ p (n+1)=32 → ∃ j<n, p j ^^^ p (j+1)=16))
    (none : ∀ i : ℕ, i≤39 → ¬[orderedEdge p i,orderedEdge p (i+1),orderedEdge p (i+2),orderedEdge p (i+3),orderedEdge p (i+4)].Nodup)
    (n off : ℕ) (size : off+4+n=44) :
    orderedSearch n (p (off+4)).toNat (bans p (off+4)).1 (bans p (off+4)).2
      (orderedEdge p off) (orderedEdge p (off+1)) (orderedEdge p (off+2)) (orderedEdge p (off+3)) (maxSeen p (off+4))=true := by
  induction n generalizing off with
  | zero => rfl
  | succ n ih =>
    let k := off+4
    have hk : k<44 := by dsimp [k]; omega
    have xor : (p k).toNat ^^^ orderedEdge p k = (p (k+1)).toNat := by
      simp [orderedEdge,BitVec.toNat_xor]
    apply List.any_eq_true.mpr
    refine ⟨orderedEdge p k,orderedOptsMem (adj k hk) (none off (by omega)),?_⟩
    change (decide (orderedEdge p k≤2*maxSeen p k) && !(bans p k).2.testBit ((p k).toNat ^^^ orderedEdge p k) &&
      orderedSearch n ((p k).toNat ^^^ orderedEdge p k) ((bans p k).2 ||| hood (p k).toNat)
        ((bans p k).1 ||| (1 <<< (p k).toNat))
        (orderedEdge p (off+1)) (orderedEdge p (off+2)) (orderedEdge p (off+3)) (orderedEdge p k) (max (maxSeen p k) (orderedEdge p k)))=true
    rw [xor,next_free p same chord k (by omega),decide_eq_true (next_ordered p k (adj k hk) (ord k hk)),Bool.not_false,Bool.true_and]
    exact ih (off+1) (by omega)

theorem ordered_five_from_search
    (closed : orderedSearch 40 7 38655297951 12885099327 0 1 2 4 4=false)
    (p : ℕ → BitVec 6) (v0 : p 0=0) (v1 : p 1=0) (v2 : p 2=1) (v3 : p 3=3) (v4 : p 4=7)
    (adj : ∀ i : ℕ, i<44 → (p i ^^^ p (i+1)).toNat∈colors)
    (same : ∀ i j : ℕ, i<j → j≤44 → i%2=j%2 → p i≠p j)
    (chord : ∀ i j : ℕ, i+1<j → j≤44 → i%2≠j%2 → (p i ^^^ p j).toNat∉colors)
    (ord : ∀ n<44, (p n ^^^ p (n+1)=16 → ∃ j<n, p j ^^^ p (j+1)=8) ∧
      (p n ^^^ p (n+1)=32 → ∃ j<n, p j ^^^ p (j+1)=16)) :
    ∃ i : ℕ, i≤39 ∧
      [p i ^^^ p (i+1), p (i+1) ^^^ p (i+2), p (i+2) ^^^ p (i+3),
       p (i+3) ^^^ p (i+4), p (i+4) ^^^ p (i+5)].Nodup := by
  by_contra! hn
  have none (i : ℕ) (hi : i≤39) :
      ¬[orderedEdge p i,orderedEdge p (i+1),orderedEdge p (i+2),orderedEdge p (i+3),orderedEdge p (i+4)].Nodup := by
    intro h
    apply hn i hi
    exact List.Nodup.of_map BitVec.toNat h
  have h := ordered_realizes p adj same chord ord none 40 0 rfl
  have es : orderedEdge p 0=0 ∧ orderedEdge p 1=1 ∧ orderedEdge p 2=2 ∧ orderedEdge p 3=4 := by
    simp only [orderedEdge, Nat.reduceAdd, v0,v1,v2,v3,v4]
    decide +kernel
  have mask : bans p 4=(38655297951,12885099327) := by
    simp only [bans,v0,v1,v2,v3]
    decide +kernel
  change orderedSearch 40 (p 4).toNat (bans p 4).1 (bans p 4).2 (orderedEdge p 0) (orderedEdge p 1) (orderedEdge p 2) (orderedEdge p 3) (maxSeen p 4)=true at h
  have m : maxSeen p 4=4 := by simp [maxSeen,es.1,es.2.1,es.2.2.1,es.2.2.2]
  rw [v4,mask,m,es.1,es.2.1,es.2.2.1,es.2.2.2] at h
  exact Bool.false_ne_true (closed.symm.trans h)

end OMA.Q7.Prune

namespace OMA.Q7.Prune

/-- Transfer five distinct consecutive directions across the ordering of the three high bits. -/
theorem five_of_ordered (ordered :
    ∀ (p : ℕ → BitVec 6) (_v0 : p 0=0) (_v1 : p 1=0) (_v2 : p 2=1) (_v3 : p 3=3) (_v4 : p 4=7)
    (_adj : ∀ i : ℕ, i<44 → (p i ^^^ p (i+1)).toNat∈colors)
    (_same : ∀ i j : ℕ, i<j → j≤44 → i%2=j%2 → p i≠p j)
    (_chord : ∀ i j : ℕ, i+1<j → j≤44 → i%2≠j%2 → (p i ^^^ p j).toNat∉colors)
    (_first : ∀ n<44, (p n ^^^ p (n+1)=16 → ∃ j<n, p j ^^^ p (j+1)=8) ∧
      (p n ^^^ p (n+1)=32 → ∃ j<n, p j ^^^ p (j+1)=16)),
    ∃ i : ℕ, i≤39 ∧
      [p i ^^^ p (i+1), p (i+1) ^^^ p (i+2), p (i+2) ^^^ p (i+3),
       p (i+3) ^^^ p (i+4), p (i+4) ^^^ p (i+5)].Nodup)
    (p : ℕ → BitVec 6) (v0 : p 0=0) (v1 : p 1=0) (v2 : p 2=1) (v3 : p 3=3) (v4 : p 4=7)
    (adj : ∀ i : ℕ, i<44 → (p i ^^^ p (i+1)).toNat∈colors)
    (same : ∀ i j : ℕ, i<j → j≤44 → i%2=j%2 → p i≠p j)
    (chord : ∀ i j : ℕ, i+1<j → j≤44 → i%2≠j%2 → (p i ^^^ p j).toNat∉colors) :
    ∃ i : ℕ, i≤39 ∧
      [p i ^^^ p (i+1), p (i+1) ^^^ p (i+2), p (i+2) ^^^ p (i+3),
       p (i+3) ^^^ p (i+4), p (i+4) ^^^ p (i+5)].Nodup := by
  obtain ⟨F, hx, hc, f0, f1, _, f3, f7, first⟩ := color_order p
  let q (i : ℕ) := F (p i)
  have col (i j : ℕ) : (q i ^^^ q j).toNat ∈ colors ↔ (p i ^^^ p j).toNat ∈ colors := by
    simp only [q, ← hx, hc]
  obtain ⟨i,hi,good⟩ := ordered q ((congrArg F v0).trans f0) ((congrArg F v1).trans f0)
    ((congrArg F v2).trans f1) ((congrArg F v3).trans f3) ((congrArg F v4).trans f7)
    (fun i hi => (col _ _).mpr (adj i hi))
    (fun i j hij hj he eq => same i j hij hj he (F.injective eq))
    (fun i j hij hj ho => fun mem => chord i j hij hj ho ((col i j).mp mem)) first
  refine ⟨i,hi, List.Nodup.of_map F ?_⟩
  simpa only [List.map_cons, List.map_nil, hx] using good

end OMA.Q7.Prune

namespace OMA.Q7.Prune.Checked
theorem q355 : orderedSearch 29 56 0x4d4d44cf4d87d7ff 0x4044d4d044d4ddf 0 8 16 2 32=false := by decide +kernel

theorem q122 : orderedSearch 30 57 0xb2b220a9b2a9bbff 0x20b220a320b3b3ff 32 0 8 4 32=false := by decide +kernel

theorem q70 : orderedSearch 29 27 0xc00060a3fce3f7ff 0x80007089f889ffff 16 1 0 4 16=false := by decide +kernel

theorem q310 : orderedSearch 30 28 0xf99094499e494ddf 0xd4404083ed87d7ff 32 1 2 32 32=false := by decide +kernel

theorem q110 : orderedSearch 29 25 0x13020a337f3b3ff 0x30102089f3f9bbff 0 8 4 1 16=false := by decide +kernel

theorem q331 : orderedSearch 29 56 0x45044083dfcfd7ff 0x1044044975dd5ddf 8 2 4 32 32=false := by decide +kernel

theorem q321 : orderedSearch 29 59 0x4c044083dfcfdfff 0x80440449ecddcddf 8 1 4 32 32=false := by decide +kernel

theorem q183 : orderedSearch 30 60 0xb0001049fbf9f9df 0xc0006083fcc3f7ff 0 1 2 32 32=false := by decide +kernel

theorem q250 : orderedSearch 30 12 0x90000c49fdd9dfdf 0x4000c483d4c3ffff 16 1 2 16 16=false := by decide +kernel

theorem q214 : orderedSearch 31 43 0x8000e883e883f7ff 0xe8809049b26979df 2 32 16 4 32=false := by decide +kernel

theorem q354 : orderedSearch 28 51 0x8e0c4d4d0c4d4ddf 0x4d4d44cf4d87d7ff 8 16 1 8 32=false := by decide +kernel

theorem q326 : orderedSearch 28 52 0x1054044975fd5ddf 0x54044083fddfd7ff 2 0 8 32 32=false := by decide +kernel

theorem q273 : orderedSearch 28 17 0x9a000449ffdbdfdf 0xc5004083ffc7d7ff 2 4 1 8 16=false := by decide +kernel

theorem q202 : orderedSearch 28 57 0x2b001049bf6b7bdf 0x85006083ff87f7ff 2 0 1 32 32=false := by decide +kernel

theorem q236 : orderedSearch 28 57 0x8a000c49efcbcfdf 0x8200c483ef83ffff 4 2 0 32 32=false := by decide +kernel

theorem q356 : orderedSearch 29 62 0x4d4d44cf4d87d7ff 0x4044d4d044d4ddf 0 8 16 4 32=false := by decide +kernel

theorem q234 : orderedSearch 28 24 0x8a000c49efcbcfdf 0x8200c483ef83ffff 4 2 0 1 16=false := by decide +kernel

theorem q294 : orderedSearch 28 9 0x3a000449ff7b7fdf 0x95004083ff97d7ff 0 4 1 16 16=false := by decide +kernel

theorem q211 : orderedSearch 30 52 0xf9909049b26979df 0xd4406083e883f7ff 32 1 2 8 32=false := by decide +kernel

theorem q60 : orderedSearch 29 49 0xeb8282a38eababff 0xb2202889e889bfff 32 2 4 8 32=false := by decide +kernel
end OMA.Q7.Prune.Checked

namespace OMA.Q7.Prune.Checked
theorem q73 : orderedSearch 30 24 0x100070897199ffff 0x400060a3f4e3f7ff 0 16 2 4 16=false := by decide +kernel

theorem q181 : orderedSearch 29 25 0xc1006083ffc3f7ff 0xb0001049fbf9f9df 1 2 4 1 16=false := by decide +kernel

theorem q74 : orderedSearch 30 20 0x100070897199ffff 0x400060a3f4e3f7ff 0 16 2 8 16=false := by decide +kernel

theorem q54 : orderedSearch 30 46 0x80006889e889ffff 0x480002a3deebebff 4 1 16 32 32=false := by decide +kernel

theorem q296 : orderedSearch 30 30 0x38000449ff797ddf 0x94004083fd97d7ff 2 1 0 2 16=false := by decide +kernel

theorem q15 : orderedSearch 29 56 0x410006a3d7e3efff 0x100068897999ffff 16 2 4 32 32=false := by decide +kernel

theorem q28 : orderedSearch 30 33 0x22b288b288fbfff 0x80202a38eababff 8 2 32 16 32=false := by decide +kernel

theorem q213 : orderedSearch 31 47 0x8000e883e883f7ff 0xe8809049b26979df 2 32 16 0 32=false := by decide +kernel

theorem q87 : orderedSearch 29 25 0xc10020a3ffe3f3ff 0xb0002089fbb9bbff 1 2 4 1 16=false := by decide +kernel

theorem q170 : orderedSearch 30 60 0x71101049b27979df 0x1071609360b3f7ff 1 32 8 0 32=false := by decide +kernel

theorem q192 : orderedSearch 30 45 0xa000f8c9fae9f9df 0x8000e083e883ffff 0 16 32 2 32=false := by decide +kernel

theorem q113 : orderedSearch 28 56 0x31102089f7f9bbff 0x13020a337f3b3ff 8 4 0 32 32=false := by decide +kernel

theorem q49 : orderedSearch 28 25 0x91002889ff99bfff 0x490002a3dfebebff 2 4 0 1 16=false := by decide +kernel

theorem q329 : orderedSearch 28 17 0x124404497fdf5fdf 0x45044083dfcfd7ff 2 4 1 8 16=false := by decide +kernel

theorem q309 : orderedSearch 30 56 0xf99094499e494ddf 0xd4404083ed87d7ff 32 1 2 4 32=false := by decide +kernel

theorem q188 : orderedSearch 28 24 0xa2001849fbebffdf 0x8000e283ea83ffff 4 2 16 1 16=false := by decide +kernel

theorem q277 : orderedSearch 29 20 0xd4004083fdd7d7ff 0x98000449ffd9dddf 1 2 0 8 16=false := by decide +kernel

theorem q59 : orderedSearch 29 56 0xeb8282a38eababff 0xb2202889e889bfff 32 2 4 1 32=false := by decide +kernel

theorem q201 : orderedSearch 28 9 0x2b001049bf6b7bdf 0x85006083ff87f7ff 2 0 1 16 16=false := by decide +kernel
end OMA.Q7.Prune.Checked

namespace OMA.Q7.Prune.Checked
theorem q61 : orderedSearch 31 47 0xe88082a38eababff 0x80002889e889bfff 16 4 32 16 32=false := by decide +kernel

theorem q256 : orderedSearch 31 62 0x4000c483d4c3ffff 0x80000c49ecc9cfdf 4 16 1 32 32=false := by decide +kernel

theorem q343 : orderedSearch 30 28 0x71d41449144d4ddf 0xd44d40874d87d7ff 4 8 2 32 32=false := by decide +kernel

theorem q147 : orderedSearch 30 20 0x90003049f9d9fbff 0x4000e083f4c3ffff 16 1 2 8 16=false := by decide +kernel

theorem q339 : orderedSearch 30 30 0xd4d44449444d4ddf 0xd44d40874d87d7ff 4 8 0 32 32=false := by decide +kernel

theorem q204 : orderedSearch 29 60 0x97016183ed87f7ff 0x29001049bf6979df 1 2 32 4 32=false := by decide +kernel

theorem q255 : orderedSearch 28 51 0x80480c49ecdfcfdf 0x4004c483d4cfffff 8 4 1 32 32=false := by decide +kernel

theorem q128 : orderedSearch 28 62 0x71b230f9b2a9bbff 0x102071b320b3b3ff 1 8 16 2 32=false := by decide +kernel

theorem q164 : orderedSearch 29 25 0x130608377f3f7ff 0x30101049f37979df 0 8 4 1 16=false := by decide +kernel

theorem q325 : orderedSearch 28 21 0x1054044975fd5ddf 0x54044083fddfd7ff 2 0 8 1 16=false := by decide +kernel

theorem q305 : orderedSearch 30 41 0xe8808e498e494ddf 0x8400e883ed87d7ff 32 16 4 2 32=false := by decide +kernel

theorem q89 : orderedSearch 30 60 0xb0002089fbb9bbff 0xc00020a3fce3f3ff 0 1 2 32 32=false := by decide +kernel

theorem q238 : orderedSearch 29 43 0x8e08cc83ec83ffff 0x88000c49eec9cfdf 0 4 32 16 32=false := by decide +kernel

theorem q43 : orderedSearch 28 57 0xab022a89faa9bfff 0x8a0002a3efababff 2 4 32 0 32=false := by decide +kernel

theorem q173 : orderedSearch 29 57 0x1771619361b3f7ff 0x71101049b27979df 32 8 4 1 32=false := by decide +kernel

theorem q34 : orderedSearch 29 61 0x2b0202a38eababff 0x22b288b288fbfff 2 32 8 4 32=false := by decide +kernel

theorem q155 : orderedSearch 28 57 0x8a003049ffcbfbff 0x8200e083eb83ffff 4 2 0 32 32=false := by decide +kernel

theorem q240 : orderedSearch 28 58 0x8e080c49eec9cfdf 0x8e08cc83ec83ffff 4 32 0 1 32=false := by decide +kernel

theorem q103 : orderedSearch 30 53 0xb2202089faa9bbff 0xe880a0a3e8a3b3ff 0 32 2 8 32=false := by decide +kernel

theorem q127 : orderedSearch 28 60 0x71b230f9b2a9bbff 0x102071b320b3b3ff 1 8 16 0 32=false := by decide +kernel
end OMA.Q7.Prune.Checked

namespace OMA.Q7.Prune.Checked
theorem q268 : orderedSearch 30 43 0x88000c49eec9cfdf 0x8400c083ed87ffff 0 16 4 32 32=false := by decide +kernel

theorem q166 : orderedSearch 30 60 0x30101049f37979df 0x30608370f3f7ff 1 0 8 32 32=false := by decide +kernel

theorem q50 : orderedSearch 28 26 0x91002889ff99bfff 0x490002a3dfebebff 2 4 0 2 16=false := by decide +kernel

theorem q304 : orderedSearch 30 43 0xe8808e498e494ddf 0x8400e883ed87d7ff 32 16 4 0 32=false := by decide +kernel

theorem q86 : orderedSearch 29 24 0xc10020a3ffe3f3ff 0xb0002089fbb9bbff 1 2 4 0 16=false := by decide +kernel

theorem q278 : orderedSearch 29 60 0xd4004083fdd7d7ff 0x98000449ffd9dddf 1 2 0 32 32=false := by decide +kernel

theorem q116 : orderedSearch 29 60 0x713030a330f3b3ff 0x30102089f3f9bbff 0 8 32 0 32=false := by decide +kernel

theorem q341 : orderedSearch 31 63 0xd44d40874d87d7ff 0x40d40449044d4ddf 32 4 8 1 32=false := by decide +kernel

theorem q210 : orderedSearch 30 56 0xf9909049b26979df 0xd4406083e883f7ff 32 1 2 4 32=false := by decide +kernel

theorem q193 : orderedSearch 30 47 0xa000f8c9fae9f9df 0x8000e083e883ffff 0 16 32 0 32=false := by decide +kernel

theorem q40 : orderedSearch 28 24 0xa1002889ffa9bfff 0x8a0002a3efababff 2 4 1 0 16=false := by decide +kernel

theorem q226 : orderedSearch 28 17 0x12002c497f5bffff 0x100d483d783ffff 16 4 1 8 16=false := by decide +kernel

theorem q248 : orderedSearch 28 17 0x92000c49ffdbdfdf 0x4100c483d7c3ffff 2 4 1 8 16=false := by decide +kernel

theorem q95 : orderedSearch 29 28 0x890020a3ffabbbff 0xa2002089fbabbbff 4 2 1 4 16=false := by decide +kernel

theorem q275 : orderedSearch 28 57 0x9a000449ffdbdfdf 0xc5004083ffc7d7ff 2 4 1 32 32=false := by decide +kernel

theorem q266 : orderedSearch 28 17 0x8a000c49efcbcfdf 0x8400c283ef87ffff 4 2 16 8 16=false := by decide +kernel

theorem q285 : orderedSearch 30 58 0xdc404449eec9cddf 0xc4004083fdc7d7ff 0 1 32 4 32=false := by decide +kernel

theorem q247 : orderedSearch 28 25 0x92000c49ffdbdfdf 0x4100c483d7c3ffff 2 4 1 0 16=false := by decide +kernel

theorem q144 : orderedSearch 28 25 0x92003049fbdbfbff 0x4100e083f7c3ffff 2 4 1 0 16=false := by decide +kernel

theorem q138 : orderedSearch 33 11 0xe083e083ffff 0x30493049fbff 1 0 2 4 8=false := by decide +kernel

theorem q96 : orderedSearch 30 17 0xa2002089fbabbbff 0x880020a3eeabbbff 0 4 2 8 16=false := by decide +kernel

theorem q347 : orderedSearch 29 40 0xd74d41874d87d7ff 0x71d41449144d4ddf 8 2 4 16 32=false := by decide +kernel

theorem q3 : orderedSearch 38 6 0x89008989ff 0x83008383ff 2 4 0 1 4=false := by decide +kernel

theorem q220 : orderedSearch 32 13 0x2c492c49ffff 0xc483c483ffff 1 4 2 0 8=false := by decide +kernel
end OMA.Q7.Prune.Checked

namespace OMA.Q7.Prune.Checked
theorem q99 : orderedSearch 31 47 0xe880a0a3e8a3b3ff 0xa0002089faa9bbff 2 0 32 16 32=false := by decide +kernel

theorem q334 : orderedSearch 30 58 0xd444444944dd4ddf 0x44044083ddcfd7ff 4 8 32 4 32=false := by decide +kernel

theorem q340 : orderedSearch 30 58 0xd4d44449444d4ddf 0xd44d40874d87d7ff 4 8 0 4 32=false := by decide +kernel

theorem q102 : orderedSearch 30 57 0xb2202089faa9bbff 0xe880a0a3e8a3b3ff 0 32 2 4 32=false := by decide +kernel

theorem q41 : orderedSearch 28 26 0xa1002889ffa9bfff 0x8a0002a3efababff 2 4 1 2 16=false := by decide +kernel

theorem q174 : orderedSearch 29 24 0x1771619361b3f7ff 0x71101049b27979df 32 8 4 32 32=false := by decide +kernel

theorem q346 : orderedSearch 29 57 0xd74d41874d87d7ff 0x71d41449144d4ddf 8 2 4 1 32=false := by decide +kernel

theorem q353 : orderedSearch 28 59 0x8e0c4d4d0c4d4ddf 0x4d4d44cf4d87d7ff 8 16 1 0 32=false := by decide +kernel

theorem q330 : orderedSearch 28 27 0x124404497fdf5fdf 0x45044083dfcfd7ff 2 4 1 2 16=false := by decide +kernel

theorem q23 : orderedSearch 30 63 0x80006889e889ffff 0x400006a3d6e3efff 4 16 1 32 32=false := by decide +kernel

theorem q235 : orderedSearch 28 17 0x8a000c49efcbcfdf 0x8200c483ef83ffff 4 2 0 8 16=false := by decide +kernel

theorem q307 : orderedSearch 31 62 0xd4404083ed87d7ff 0xe88084498e494ddf 4 32 1 0 32=false := by decide +kernel

theorem q115 : orderedSearch 29 61 0x713030a330f3b3ff 0x30102089f3f9bbff 0 8 32 1 32=false := by decide +kernel

theorem q121 : orderedSearch 30 63 0xb2b220a9b2a9bbff 0x20b220a320b3b3ff 32 0 8 2 32=false := by decide +kernel

theorem q293 : orderedSearch 28 17 0x3a000449ff7b7fdf 0x95004083ff97d7ff 0 4 1 8 16=false := by decide +kernel

theorem q282 : orderedSearch 28 17 0x88480449eedfcddf 0xc4044083fdcfd7ff 8 4 1 2 16=false := by decide +kernel

theorem q82 : orderedSearch 29 10 0xc00060a3fce3f7ff 0xa0006089faa9ffff 1 16 0 4 16=false := by decide +kernel

theorem q241 : orderedSearch 28 57 0x8e080c49eec9cfdf 0x8e08cc83ec83ffff 4 32 0 2 32=false := by decide +kernel

theorem q274 : orderedSearch 28 9 0x9a000449ffdbdfdf 0xc5004083ffc7d7ff 2 4 1 16 16=false := by decide +kernel

theorem q66 : orderedSearch 32 10 0x70897089ffff 0x60a360a3f7ff 1 2 0 4 8=false := by decide +kernel

theorem q10 : orderedSearch 32 14 0x68896889ffff 0x6a306a3efff 2 1 4 0 8=false := by decide +kernel

theorem q91 : orderedSearch 31 11 0x880020a3eeabbbff 0xa0002089faa9bbff 2 0 4 16 16=false := by decide +kernel

theorem q320 : orderedSearch 29 11 0x4c044083dfcfdfff 0x80440449ecddcddf 8 1 4 16 16=false := by decide +kernel

theorem q297 : orderedSearch 31 20 0x94004083fd97d7ff 0x28000449be696ddf 4 2 1 8 16=false := by decide +kernel

theorem q136 : orderedSearch 34 5 0x30493049fbff 0x60836083f7ff 2 1 0 8 8=false := by decide +kernel
end OMA.Q7.Prune.Checked

namespace OMA.Q7.Prune.Checked
theorem q97 : orderedSearch 30 57 0xa2002089fbabbbff 0x880020a3eeabbbff 0 4 2 32 32=false := by decide +kernel

theorem q14 : orderedSearch 29 24 0x410006a3d7e3efff 0x100068897999ffff 16 2 4 0 16=false := by decide +kernel

theorem q299 : orderedSearch 30 56 0x79101449be696ddf 0x94004083fd97d7ff 2 1 32 4 32=false := by decide +kernel

theorem q88 : orderedSearch 30 20 0xb0002089fbb9bbff 0xc00020a3fce3f3ff 0 1 2 8 16=false := by decide +kernel

theorem q83 : orderedSearch 29 46 0xc00060a3fce3f7ff 0xa0006089faa9ffff 1 16 0 32 32=false := by decide +kernel

theorem q283 : orderedSearch 28 51 0x88480449eedfcddf 0xc4044083fdcfd7ff 8 4 1 32 32=false := by decide +kernel

theorem q112 : orderedSearch 28 26 0x31102089f7f9bbff 0x13020a337f3b3ff 8 4 0 2 16=false := by decide +kernel

theorem q32 : orderedSearch 28 25 0x2b2b2a8b2a8fbfff 0x2b0202a38eababff 32 8 0 32 32=false := by decide +kernel

theorem q120 : orderedSearch 30 60 0xb2b220a9b2a9bbff 0x20b220a320b3b3ff 32 0 8 1 32=false := by decide +kernel

theorem q345 : orderedSearch 29 56 0xd74d41874d87d7ff 0x71d41449144d4ddf 8 2 4 0 32=false := by decide +kernel

theorem q58 : orderedSearch 29 57 0xeb8282a38eababff 0xb2202889e889bfff 32 2 4 0 32=false := by decide +kernel

theorem q180 : orderedSearch 29 24 0xc1006083ffc3f7ff 0xb0001049fbf9f9df 1 2 4 0 16=false := by decide +kernel

theorem q145 : orderedSearch 28 17 0x92003049fbdbfbff 0x4100e083f7c3ffff 2 4 1 8 16=false := by decide +kernel

theorem q129 : orderedSearch 28 56 0x71b230f9b2a9bbff 0x102071b320b3b3ff 1 8 16 4 32=false := by decide +kernel

theorem q31 : orderedSearch 28 59 0x2b2b2a8b2a8fbfff 0x2b0202a38eababff 32 8 0 2 32=false := by decide +kernel

theorem q190 : orderedSearch 28 57 0xa2001849fbebffdf 0x8000e283ea83ffff 4 2 16 32 32=false := by decide +kernel

theorem q20 : orderedSearch 27 24 0xc40006a3ffe7efff 0x88006889ee89ffff 0 4 1 2 16=false := by decide +kernel

theorem q146 : orderedSearch 28 57 0x92003049fbdbfbff 0x4100e083f7c3ffff 2 4 1 32 32=false := by decide +kernel

theorem q22 : orderedSearch 27 58 0xc40006a3ffe7efff 0x88006889ee89ffff 0 4 1 32 32=false := by decide +kernel
end OMA.Q7.Prune.Checked

namespace OMA.Q7.Prune.Checked
theorem q108 : orderedSearch 30 30 0x30102089f3f9bbff 0x3020a330f3b3ff 1 0 8 2 16=false := by decide +kernel

theorem q333 : orderedSearch 30 62 0xd444444944dd4ddf 0x44044083ddcfd7ff 4 8 32 0 32=false := by decide +kernel

theorem q94 : orderedSearch 29 24 0x890020a3ffabbbff 0xa2002089fbabbbff 4 2 1 0 16=false := by decide +kernel

theorem q53 : orderedSearch 30 14 0x80006889e889ffff 0x480002a3deebebff 4 1 16 0 16=false := by decide +kernel

theorem q148 : orderedSearch 30 60 0x90003049f9d9fbff 0x4000e083f4c3ffff 16 1 2 32 32=false := by decide +kernel

theorem q198 : orderedSearch 29 28 0x85006083ff87f7ff 0x29001049bf6979df 1 2 0 4 16=false := by decide +kernel

theorem q286 : orderedSearch 30 62 0xdc404449eec9cddf 0xc4004083fdc7d7ff 0 1 32 0 32=false := by decide +kernel

theorem q205 : orderedSearch 29 57 0x97016183ed87f7ff 0x29001049bf6979df 1 2 32 1 32=false := by decide +kernel

theorem q156 : orderedSearch 31 63 0x8000e083e883ffff 0x80003049f8c9fbff 2 16 0 32 32=false := by decide +kernel

theorem q242 : orderedSearch 28 51 0x8e080c49eec9cfdf 0x8e08cc83ec83ffff 4 32 0 8 32=false := by decide +kernel

theorem q51 : orderedSearch 29 56 0x490002a3dfebebff 0x90002889f999bfff 1 2 4 32 32=false := by decide +kernel

theorem q33 : orderedSearch 29 56 0x2b0202a38eababff 0x22b288b288fbfff 2 32 8 1 32=false := by decide +kernel

theorem q227 : orderedSearch 28 57 0x12002c497f5bffff 0x100d483d783ffff 16 4 1 32 32=false := by decide +kernel

theorem q21 : orderedSearch 27 18 0xc40006a3ffe7efff 0x88006889ee89ffff 0 4 1 8 16=false := by decide +kernel

theorem q209 : orderedSearch 30 60 0xf9909049b26979df 0xd4406083e883f7ff 32 1 2 0 32=false := by decide +kernel

theorem q254 : orderedSearch 28 17 0x80480c49ecdfcfdf 0x4004c483d4cfffff 8 4 1 2 16=false := by decide +kernel

theorem q101 : orderedSearch 30 60 0xb2202089faa9bbff 0xe880a0a3e8a3b3ff 0 32 2 1 32=false := by decide +kernel

theorem q267 : orderedSearch 28 57 0x8a000c49efcbcfdf 0x8400c283ef87ffff 4 2 16 32 32=false := by decide +kernel

theorem q265 : orderedSearch 28 24 0x8a000c49efcbcfdf 0x8400c283ef87ffff 4 2 16 1 16=false := by decide +kernel

theorem q317 : orderedSearch 30 31 0x80440449ecddcddf 0x44044083ddcfd7ff 4 8 1 0 16=false := by decide +kernel

theorem q288 : orderedSearch 32 13 0x28000449be696ddf 0x84004083ed87d7ff 1 4 2 16 16=false := by decide +kernel

theorem q131 : orderedSearch 38 6 0x49004949df 0x83008383ff 2 4 1 0 4=false := by decide +kernel
end OMA.Q7.Prune.Checked

namespace OMA.Q7.Prune.Checked
theorem q165 : orderedSearch 29 24 0x130608377f3f7ff 0x30101049f37979df 0 8 4 0 16=false := by decide +kernel

theorem q300 : orderedSearch 30 62 0x79101449be696ddf 0x94004083fd97d7ff 2 1 32 2 32=false := by decide +kernel

theorem q228 : orderedSearch 30 30 0x10002c497d59ffff 0xd483d483ffff 2 1 16 2 16=false := by decide +kernel

theorem q162 : orderedSearch 30 30 0x30101049f37979df 0x30608370f3f7ff 1 0 8 2 16=false := by decide +kernel

theorem q182 : orderedSearch 30 20 0xb0001049fbf9f9df 0xc0006083fcc3f7ff 0 1 2 8 16=false := by decide +kernel

theorem q75 : orderedSearch 30 60 0x100070897199ffff 0x400060a3f4e3f7ff 0 16 2 32 32=false := by decide +kernel

theorem q168 : orderedSearch 31 36 0x1071609360b3f7ff 0x20101049b27979df 8 1 32 16 32=false := by decide +kernel

theorem q71 : orderedSearch 29 63 0xc00060a3fce3f7ff 0x80007089f889ffff 16 1 0 32 32=false := by decide +kernel

theorem q319 : orderedSearch 29 25 0x4c044083dfcfdfff 0x80440449ecddcddf 8 1 4 2 16=false := by decide +kernel

theorem q44 : orderedSearch 28 59 0xab022a89faa9bfff 0x8a0002a3efababff 2 4 32 2 32=false := by decide +kernel

theorem q189 : orderedSearch 28 17 0xa2001849fbebffdf 0x8000e283ea83ffff 4 2 16 8 16=false := by decide +kernel

theorem q154 : orderedSearch 28 17 0x8a003049ffcbfbff 0x8200e083eb83ffff 4 2 0 8 16=false := by decide +kernel

theorem q295 : orderedSearch 28 57 0x3a000449ff7b7fdf 0x95004083ff97d7ff 0 4 1 32 32=false := by decide +kernel

theorem q225 : orderedSearch 28 25 0x12002c497f5bffff 0x100d483d783ffff 16 4 1 0 16=false := by decide +kernel

theorem q153 : orderedSearch 28 24 0x8a003049ffcbfbff 0x8200e083eb83ffff 4 2 0 1 16=false := by decide +kernel

theorem q171 : orderedSearch 30 62 0x71101049b27979df 0x1071609360b3f7ff 1 32 8 2 32=false := by decide +kernel

theorem q249 : orderedSearch 28 57 0x92000c49ffdbdfdf 0x4100c483d7c3ffff 2 4 1 32 32=false := by decide +kernel

theorem q311 : orderedSearch 31 54 0xd4404083ed87d7ff 0xe88084498e494ddf 4 32 1 8 32=false := by decide +kernel

theorem q200 : orderedSearch 28 17 0x2b001049bf6b7bdf 0x85006083ff87f7ff 2 0 1 8 16=false := by decide +kernel
end OMA.Q7.Prune.Checked

namespace OMA.Q7.Prune.Checked
theorem q13 : orderedSearch 30 24 0x100068897999ffff 0x400006a3d6e3efff 4 16 2 4 16=false := by
  apply ordered_step [0,32] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q14
  · exact q15

theorem q12 : orderedSearch 31 28 0x400006a3d6e3efff 0x68896889ffff 1 4 16 2 16=false := by
  apply ordered_step [4] (by decide +kernel)
  intro e he
  have h : e=4 := List.mem_singleton.mp he
  subst e
  exact q13

theorem q19 : orderedSearch 28 26 0x88006889ee89ffff 0xc00006a3fee3efff 1 0 4 1 16=false := by
  apply ordered_step [2,8,32] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl | rfl
  · exact q20
  · exact q21
  · exact q22

theorem q18 : orderedSearch 29 27 0xc00006a3fee3efff 0x80006889e889ffff 16 1 0 4 16=false := by
  apply ordered_step [1] (by decide +kernel)
  intro e he
  have h : e=1 := List.mem_singleton.mp he
  subst e
  exact q19

theorem q17 : orderedSearch 30 31 0x80006889e889ffff 0x400006a3d6e3efff 4 16 1 0 16=false := by
  apply ordered_step [4] (by decide +kernel)
  intro e he
  have h : e=4 := List.mem_singleton.mp he
  subst e
  exact q18

theorem q16 : orderedSearch 31 31 0x400006a3d6e3efff 0x68896889ffff 1 4 16 1 16=false := by
  apply ordered_step [0,32] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q17
  · exact q23

theorem q11 : orderedSearch 32 30 0x68896889ffff 0x6a306a3efff 2 1 4 16 16=false := by
  apply ordered_step [2,1] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q12
  · exact q16

theorem q9 : orderedSearch 33 14 0x6a306a3efff 0x28892889bfff 4 2 1 4 8=false := by
  apply ordered_step [0,16] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q10
  · exact q11

theorem q8 : orderedSearch 34 10 0x28892889bfff 0x2a302a3abff 8 4 2 1 8=false := by
  apply ordered_step [4] (by decide +kernel)
  intro e he
  have h : e=4 := List.mem_singleton.mp he
  subst e
  exact q9

theorem q30 : orderedSearch 29 57 0x2b0202a38eababff 0x22b288b288fbfff 2 32 8 0 32=false := by
  apply ordered_step [2,32] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q31
  · exact q32

theorem q29 : orderedSearch 30 57 0x22b288b288fbfff 0x80202a38eababff 8 2 32 8 32=false := by
  apply ordered_step [0,1,4] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl | rfl
  · exact q30
  · exact q33
  · exact q34

theorem q27 : orderedSearch 31 49 0x80202a38eababff 0x82889288fbfff 16 8 2 32 32=false := by
  apply ordered_step [16,8] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q28
  · exact q29

theorem q26 : orderedSearch 32 17 0x82889288fbfff 0x80002a38eababff 2 16 8 2 16=false := by
  apply ordered_step [32] (by decide +kernel)
  intro e he
  have h : e=32 := List.mem_singleton.mp he
  subst e
  exact q27

theorem q25 : orderedSearch 33 19 0x80002a38eababff 0x28892889bfff 4 2 16 8 16=false := by
  apply ordered_step [2] (by decide +kernel)
  intro e he
  have h : e=2 := List.mem_singleton.mp he
  subst e
  exact q26

theorem q39 : orderedSearch 29 24 0x8a0002a3efababff 0xa0002889faa9bfff 0 2 4 1 16=false := by
  apply ordered_step [0,2] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q40
  · exact q41

theorem q42 : orderedSearch 29 57 0x8a0002a3efababff 0xa0002889faa9bfff 0 2 4 32 32=false := by
  apply ordered_step [0,2] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q43
  · exact q44

theorem q38 : orderedSearch 30 25 0xa0002889faa9bfff 0x880002a3eeababff 4 0 2 4 16=false := by
  apply ordered_step [1,32] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q39
  · exact q42

theorem q37 : orderedSearch 31 29 0x880002a3eeababff 0x80002889e889bfff 16 4 0 2 16=false := by
  apply ordered_step [4] (by decide +kernel)
  intro e he
  have h : e=4 := List.mem_singleton.mp he
  subst e
  exact q38

theorem q36 : orderedSearch 32 31 0x80002889e889bfff 0x80002a38eababff 2 16 4 0 16=false := by
  apply ordered_step [2] (by decide +kernel)
  intro e he
  have h : e=2 := List.mem_singleton.mp he
  subst e
  exact q37

theorem q48 : orderedSearch 29 24 0x490002a3dfebebff 0x90002889f999bfff 1 2 4 0 16=false := by
  apply ordered_step [1,2] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q49
  · exact q50

theorem q47 : orderedSearch 30 24 0x90002889f999bfff 0x480002a3deebebff 4 1 2 4 16=false := by
  apply ordered_step [0,32] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q48
  · exact q51

theorem q46 : orderedSearch 31 28 0x480002a3deebebff 0x80002889e889bfff 16 4 1 2 16=false := by
  apply ordered_step [4] (by decide +kernel)
  intro e he
  have h : e=4 := List.mem_singleton.mp he
  subst e
  exact q47

theorem q52 : orderedSearch 31 14 0x480002a3deebebff 0x80002889e889bfff 16 4 1 16 16=false := by
  apply ordered_step [0,32] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q53
  · exact q54

theorem q45 : orderedSearch 32 30 0x80002889e889bfff 0x80002a38eababff 2 16 4 1 16=false := by
  apply ordered_step [2,16] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q46
  · exact q52

theorem q57 : orderedSearch 30 57 0xb2202889e889bfff 0xe88082a38eababff 4 32 2 4 32=false := by
  apply ordered_step [0,1,8] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl | rfl
  · exact q58
  · exact q59
  · exact q60

theorem q56 : orderedSearch 31 61 0xe88082a38eababff 0x80002889e889bfff 16 4 32 2 32=false := by
  apply ordered_step [4] (by decide +kernel)
  intro e he
  have h : e=4 := List.mem_singleton.mp he
  subst e
  exact q57

theorem q55 : orderedSearch 32 63 0x80002889e889bfff 0x80002a38eababff 2 16 4 32 32=false := by
  apply ordered_step [2,16] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q56
  · exact q61

theorem q35 : orderedSearch 33 31 0x80002a38eababff 0x28892889bfff 4 2 16 4 16=false := by
  apply ordered_step [0,1,32] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl | rfl
  · exact q36
  · exact q45
  · exact q55

theorem q24 : orderedSearch 34 27 0x28892889bfff 0x2a302a3abff 8 4 2 16 16=false := by
  apply ordered_step [8,4] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q25
  · exact q35

theorem q7 : orderedSearch 35 11 0x2a302a3abff 0x20892089bbff 2 8 4 2 8=false := by
  apply ordered_step [1,16] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q8
  · exact q24

theorem q6 : orderedSearch 36 9 0x20892089bbff 0xa300a3a3ff 0 2 8 4 8=false := by
  apply ordered_step [2] (by decide +kernel)
  intro e he
  have h : e=2 := List.mem_singleton.mp he
  subst e
  exact q7

theorem q69 : orderedSearch 30 31 0x80007089f889ffff 0x400060a3f4e3f7ff 0 16 1 0 16=false := by
  apply ordered_step [4,32] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q70
  · exact q71

theorem q68 : orderedSearch 31 31 0x400060a3f4e3f7ff 0x70897089ffff 2 0 16 1 16=false := by
  apply ordered_step [0] (by decide +kernel)
  intro e he
  have h : e=0 := List.mem_singleton.mp he
  subst e
  exact q69

theorem q72 : orderedSearch 31 28 0x400060a3f4e3f7ff 0x70897089ffff 2 0 16 2 16=false := by
  apply ordered_step [4,8,32] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl | rfl
  · exact q73
  · exact q74
  · exact q75

theorem q67 : orderedSearch 32 30 0x70897089ffff 0x60a360a3f7ff 1 2 0 16 16=false := by
  apply ordered_step [1,2] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q68
  · exact q72

theorem q65 : orderedSearch 33 14 0x60a360a3f7ff 0x30893089fbff 0 1 2 0 8=false := by
  apply ordered_step [4,16] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q66
  · exact q67

theorem q64 : orderedSearch 34 14 0x30893089fbff 0x20a320a3b3ff 8 0 1 2 8=false := by
  apply ordered_step [0] (by decide +kernel)
  intro e he
  have h : e=0 := List.mem_singleton.mp he
  subst e
  exact q65

theorem q63 : orderedSearch 35 12 0x20a320a3b3ff 0x20892089bbff 2 8 0 1 8=false := by
  apply ordered_step [2] (by decide +kernel)
  intro e he
  have h : e=2 := List.mem_singleton.mp he
  subst e
  exact q64

theorem q81 : orderedSearch 30 14 0xa0006089faa9ffff 0xc00020a3fce3f3ff 0 1 16 0 16=false := by
  apply ordered_step [4,32] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q82
  · exact q83

theorem q80 : orderedSearch 31 14 0xc00020a3fce3f3ff 0xa0002089faa9bbff 2 0 1 16 16=false := by
  apply ordered_step [0] (by decide +kernel)
  intro e he
  have h : e=0 := List.mem_singleton.mp he
  subst e
  exact q81

theorem q85 : orderedSearch 30 24 0xb0002089fbb9bbff 0xc00020a3fce3f3ff 0 1 2 4 16=false := by
  apply ordered_step [0,1] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q86
  · exact q87

theorem q84 : orderedSearch 31 28 0xc00020a3fce3f3ff 0xa0002089faa9bbff 2 0 1 2 16=false := by
  apply ordered_step [4,8,32] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl | rfl
  · exact q85
  · exact q88
  · exact q89

theorem q79 : orderedSearch 32 30 0xa0002089faa9bbff 0x800020a3e8a3b3ff 16 2 0 1 16=false := by
  apply ordered_step [16,2] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q80
  · exact q84

theorem q93 : orderedSearch 30 24 0xa2002089fbabbbff 0x880020a3eeabbbff 0 4 2 1 16=false := by
  apply ordered_step [0,4] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q94
  · exact q95

theorem q92 : orderedSearch 31 25 0x880020a3eeabbbff 0xa0002089faa9bbff 2 0 4 2 16=false := by
  apply ordered_step [1,8,32] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl | rfl
  · exact q93
  · exact q96
  · exact q97

theorem q90 : orderedSearch 32 27 0xa0002089faa9bbff 0x800020a3e8a3b3ff 16 2 0 4 16=false := by
  apply ordered_step [16,2] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q91
  · exact q92

theorem q100 : orderedSearch 31 61 0xe880a0a3e8a3b3ff 0xa0002089faa9bbff 2 0 32 2 32=false := by
  apply ordered_step [1,4,8] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl | rfl
  · exact q101
  · exact q102
  · exact q103

theorem q98 : orderedSearch 32 63 0xa0002089faa9bbff 0x800020a3e8a3b3ff 16 2 0 32 32=false := by
  apply ordered_step [16,2] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q99
  · exact q100

theorem q78 : orderedSearch 33 31 0x800020a3e8a3b3ff 0x20002089b2a9bbff 0 16 2 0 16=false := by
  apply ordered_step [1,4,32] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl | rfl
  · exact q79
  · exact q90
  · exact q98

theorem q77 : orderedSearch 34 31 0x20002089b2a9bbff 0x20a320a3b3ff 8 0 16 2 16=false := by
  apply ordered_step [0] (by decide +kernel)
  intro e he
  have h : e=0 := List.mem_singleton.mp he
  subst e
  exact q78

theorem q111 : orderedSearch 29 24 0x13020a337f3b3ff 0x30102089f3f9bbff 0 8 4 0 16=false := by
  apply ordered_step [2,32] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q112
  · exact q113

theorem q109 : orderedSearch 30 24 0x30102089f3f9bbff 0x3020a330f3b3ff 1 0 8 4 16=false := by
  apply ordered_step [1,0] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q110
  · exact q111

theorem q114 : orderedSearch 30 60 0x30102089f3f9bbff 0x3020a330f3b3ff 1 0 8 32 32=false := by
  apply ordered_step [1,0] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q115
  · exact q116

theorem q107 : orderedSearch 31 28 0x3020a330f3b3ff 0x20102089b2f9bbff 8 1 0 8 16=false := by
  apply ordered_step [2,4,32] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl | rfl
  · exact q108
  · exact q109
  · exact q114

theorem q106 : orderedSearch 32 20 0x20102089b2f9bbff 0x2020a320b3b3ff 16 8 1 0 16=false := by
  apply ordered_step [8] (by decide +kernel)
  intro e he
  have h : e=8 := List.mem_singleton.mp he
  subst e
  exact q107

theorem q105 : orderedSearch 33 20 0x2020a320b3b3ff 0x20002089b2a9bbff 0 16 8 1 16=false := by
  apply ordered_step [0] (by decide +kernel)
  intro e he
  have h : e=0 := List.mem_singleton.mp he
  subst e
  exact q106

theorem q119 : orderedSearch 31 61 0x20b220a320b3b3ff 0x20b220a9b2a9bbff 8 32 0 8 32=false := by
  apply ordered_step [1,2,4] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl | rfl
  · exact q120
  · exact q121
  · exact q122

theorem q118 : orderedSearch 32 53 0x20b220a9b2a9bbff 0x2020a320b3b3ff 16 8 32 0 32=false := by
  apply ordered_step [8] (by decide +kernel)
  intro e he
  have h : e=8 := List.mem_singleton.mp he
  subst e
  exact q119

theorem q126 : orderedSearch 29 60 0x102071b320b3b3ff 0x20b230f9b2a9bbff 16 1 8 16 32=false := by
  apply ordered_step [0,2,4] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl | rfl
  · exact q127
  · exact q128
  · exact q129

theorem q125 : orderedSearch 30 44 0x20b230f9b2a9bbff 0x2020b320b3b3ff 32 16 1 8 32=false := by
  apply ordered_step [16] (by decide +kernel)
  intro e he
  have h : e=16 := List.mem_singleton.mp he
  subst e
  exact q126

theorem q124 : orderedSearch 31 36 0x2020b320b3b3ff 0x20b220a9b2a9bbff 8 32 16 1 32=false := by
  apply ordered_step [8] (by decide +kernel)
  intro e he
  have h : e=8 := List.mem_singleton.mp he
  subst e
  exact q125

theorem q123 : orderedSearch 32 37 0x20b220a9b2a9bbff 0x2020a320b3b3ff 16 8 32 16 32=false := by
  apply ordered_step [1] (by decide +kernel)
  intro e he
  have h : e=1 := List.mem_singleton.mp he
  subst e
  exact q124

theorem q117 : orderedSearch 33 53 0x2020a320b3b3ff 0x20002089b2a9bbff 0 16 8 32 32=false := by
  apply ordered_step [0,16] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q118
  · exact q123

theorem q104 : orderedSearch 34 21 0x20002089b2a9bbff 0x20a320a3b3ff 8 0 16 8 16=false := by
  apply ordered_step [1,32] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q105
  · exact q117

theorem q76 : orderedSearch 35 29 0x20a320a3b3ff 0x20892089bbff 2 8 0 16 16=false := by
  apply ordered_step [2,8] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q77
  · exact q104

theorem q62 : orderedSearch 36 13 0x20892089bbff 0xa300a3a3ff 0 2 8 0 8=false := by
  apply ordered_step [1,16] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q63
  · exact q76

theorem q5 : orderedSearch 37 13 0xa300a3a3ff 0x89008989ff 4 0 2 8 8=false := by
  apply ordered_step [4,0] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q6
  · exact q62

theorem q4 : orderedSearch 38 5 0x89008989ff 0x83008383ff 2 4 0 2 4=false := by
  apply ordered_step [8] (by decide +kernel)
  intro e he
  have h : e=8 := List.mem_singleton.mp he
  subst e
  exact q5

theorem q2 : orderedSearch 39 7 0x83008383ff 0x90009099f 1 2 4 0 4=false := by
  apply ordered_step [1,2] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q3
  · exact q4

theorem q143 : orderedSearch 29 25 0x4100e083f7c3ffff 0x90003049f9d9fbff 1 2 4 1 16=false := by
  apply ordered_step [0,8,32] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl | rfl
  · exact q144
  · exact q145
  · exact q146

theorem q142 : orderedSearch 30 24 0x90003049f9d9fbff 0x4000e083f4c3ffff 16 1 2 4 16=false := by
  apply ordered_step [1] (by decide +kernel)
  intro e he
  have h : e=1 := List.mem_singleton.mp he
  subst e
  exact q143

theorem q141 : orderedSearch 31 28 0x4000e083f4c3ffff 0x80003049f8c9fbff 2 16 1 2 16=false := by
  apply ordered_step [4,8,32] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl | rfl
  · exact q142
  · exact q147
  · exact q148

theorem q140 : orderedSearch 32 30 0x80003049f8c9fbff 0xe083e083ffff 0 2 16 1 16=false := by
  apply ordered_step [2] (by decide +kernel)
  intro e he
  have h : e=2 := List.mem_singleton.mp he
  subst e
  exact q141

theorem q152 : orderedSearch 29 25 0x8200e083eb83ffff 0x88003049fec9fbff 0 4 2 0 16=false := by
  apply ordered_step [1,8,32] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl | rfl
  · exact q153
  · exact q154
  · exact q155

theorem q151 : orderedSearch 30 25 0x88003049fec9fbff 0x8000e083e883ffff 16 0 4 2 16=false := by
  apply ordered_step [0] (by decide +kernel)
  intro e he
  have h : e=0 := List.mem_singleton.mp he
  subst e
  exact q152

theorem q150 : orderedSearch 31 27 0x8000e083e883ffff 0x80003049f8c9fbff 2 16 0 4 16=false := by
  apply ordered_step [2] (by decide +kernel)
  intro e he
  have h : e=2 := List.mem_singleton.mp he
  subst e
  exact q151

theorem q149 : orderedSearch 32 31 0x80003049f8c9fbff 0xe083e083ffff 0 2 16 0 16=false := by
  apply ordered_step [4,32] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q150
  · exact q156

theorem q139 : orderedSearch 33 31 0xe083e083ffff 0x30493049fbff 1 0 2 16 16=false := by
  apply ordered_step [1,0] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q140
  · exact q149

theorem q137 : orderedSearch 34 15 0x30493049fbff 0x60836083f7ff 2 1 0 2 8=false := by
  apply ordered_step [4,16] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q138
  · exact q139

theorem q135 : orderedSearch 35 13 0x60836083f7ff 0x1049104979df 8 2 1 0 8=false := by
  apply ordered_step [8,2] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q136
  · exact q137

theorem q163 : orderedSearch 30 24 0x30101049f37979df 0x30608370f3f7ff 1 0 8 4 16=false := by
  apply ordered_step [1,0] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q164
  · exact q165

theorem q161 : orderedSearch 31 28 0x30608370f3f7ff 0x20101049b27979df 8 1 0 8 16=false := by
  apply ordered_step [2,4,32] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl | rfl
  · exact q162
  · exact q163
  · exact q166

theorem q160 : orderedSearch 32 20 0x20101049b27979df 0x20608360b3f7ff 16 8 1 0 16=false := by
  apply ordered_step [8] (by decide +kernel)
  intro e he
  have h : e=8 := List.mem_singleton.mp he
  subst e
  exact q161

theorem q172 : orderedSearch 30 56 0x71101049b27979df 0x1071609360b3f7ff 1 32 8 4 32=false := by
  apply ordered_step [1,32] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q173
  · exact q174

theorem q169 : orderedSearch 31 60 0x1071609360b3f7ff 0x20101049b27979df 8 1 32 8 32=false := by
  apply ordered_step [0,2,4] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl | rfl
  · exact q170
  · exact q171
  · exact q172

theorem q167 : orderedSearch 32 52 0x20101049b27979df 0x20608360b3f7ff 16 8 1 32 32=false := by
  apply ordered_step [16,8] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q168
  · exact q169

theorem q159 : orderedSearch 33 20 0x20608360b3f7ff 0x20001049b26979df 1 16 8 1 16=false := by
  apply ordered_step [0,32] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q160
  · exact q167

theorem q158 : orderedSearch 34 21 0x20001049b26979df 0x60836083f7ff 2 1 16 8 16=false := by
  apply ordered_step [1] (by decide +kernel)
  intro e he
  have h : e=1 := List.mem_singleton.mp he
  subst e
  exact q159

theorem q179 : orderedSearch 30 24 0xb0001049fbf9f9df 0xc0006083fcc3f7ff 0 1 2 4 16=false := by
  apply ordered_step [0,1] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q180
  · exact q181

theorem q178 : orderedSearch 31 28 0xc0006083fcc3f7ff 0xa0001049fae9f9df 2 0 1 2 16=false := by
  apply ordered_step [4,8,32] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl | rfl
  · exact q179
  · exact q182
  · exact q183

theorem q177 : orderedSearch 32 30 0xa0001049fae9f9df 0x80006083e883f7ff 16 2 0 1 16=false := by
  apply ordered_step [2] (by decide +kernel)
  intro e he
  have h : e=2 := List.mem_singleton.mp he
  subst e
  exact q178

theorem q187 : orderedSearch 29 25 0x8000e283ea83ffff 0xa0001849fae9ffdf 16 4 2 16 16=false := by
  apply ordered_step [1,8,32] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl | rfl
  · exact q188
  · exact q189
  · exact q190

theorem q186 : orderedSearch 30 9 0xa0001849fae9ffdf 0x8000e083e883ffff 0 16 4 2 16=false := by
  apply ordered_step [16] (by decide +kernel)
  intro e he
  have h : e=16 := List.mem_singleton.mp he
  subst e
  exact q187

theorem q185 : orderedSearch 31 11 0x8000e083e883ffff 0xa0001049fae9f9df 2 0 16 4 16=false := by
  apply ordered_step [2] (by decide +kernel)
  intro e he
  have h : e=2 := List.mem_singleton.mp he
  subst e
  exact q186

theorem q191 : orderedSearch 31 47 0x8000e083e883ffff 0xa0001049fae9f9df 2 0 16 32 32=false := by
  apply ordered_step [2,0] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q192
  · exact q193

theorem q184 : orderedSearch 32 15 0xa0001049fae9f9df 0x80006083e883f7ff 16 2 0 16 16=false := by
  apply ordered_step [4,32] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q185
  · exact q191

theorem q176 : orderedSearch 33 31 0x80006083e883f7ff 0x20001049b26979df 1 16 2 0 16=false := by
  apply ordered_step [1,16] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q177
  · exact q184

theorem q199 : orderedSearch 29 25 0x85006083ff87f7ff 0x29001049bf6979df 1 2 0 1 16=false := by
  apply ordered_step [8,16,32] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl | rfl
  · exact q200
  · exact q201
  · exact q202

theorem q197 : orderedSearch 30 24 0x29001049bf6979df 0x84006083ed87f7ff 4 1 2 0 16=false := by
  apply ordered_step [4,1] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q198
  · exact q199

theorem q203 : orderedSearch 30 56 0x29001049bf6979df 0x84006083ed87f7ff 4 1 2 32 32=false := by
  apply ordered_step [4,1] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q204
  · exact q205

theorem q196 : orderedSearch 31 24 0x84006083ed87f7ff 0x28001049be6979df 2 4 1 2 16=false := by
  apply ordered_step [0,32] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q197
  · exact q203

theorem q195 : orderedSearch 32 26 0x28001049be6979df 0x80006083e883f7ff 16 2 4 1 16=false := by
  apply ordered_step [2] (by decide +kernel)
  intro e he
  have h : e=2 := List.mem_singleton.mp he
  subst e
  exact q196

theorem q194 : orderedSearch 33 27 0x80006083e883f7ff 0x20001049b26979df 1 16 2 4 16=false := by
  apply ordered_step [1] (by decide +kernel)
  intro e he
  have h : e=1 := List.mem_singleton.mp he
  subst e
  exact q195

theorem q208 : orderedSearch 31 60 0xd4406083e883f7ff 0xe8809049b26979df 2 32 1 2 32=false := by
  apply ordered_step [0,4,8] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl | rfl
  · exact q209
  · exact q210
  · exact q211

theorem q207 : orderedSearch 32 62 0xe8809049b26979df 0x80006083e883f7ff 16 2 32 1 32=false := by
  apply ordered_step [2] (by decide +kernel)
  intro e he
  have h : e=2 := List.mem_singleton.mp he
  subst e
  exact q208

theorem q212 : orderedSearch 32 47 0xe8809049b26979df 0x80006083e883f7ff 16 2 32 16 32=false := by
  apply ordered_step [0,4] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q213
  · exact q214

theorem q206 : orderedSearch 33 63 0x80006083e883f7ff 0x20001049b26979df 1 16 2 32 32=false := by
  apply ordered_step [1,16] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q207
  · exact q212

theorem q175 : orderedSearch 34 31 0x20001049b26979df 0x60836083f7ff 2 1 16 2 16=false := by
  apply ordered_step [0,4,32] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl | rfl
  · exact q176
  · exact q194
  · exact q206

theorem q157 : orderedSearch 35 29 0x60836083f7ff 0x1049104979df 8 2 1 16 16=false := by
  apply ordered_step [8,2] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q158
  · exact q175

theorem q134 : orderedSearch 36 13 0x1049104979df 0x40834083d7ff 1 8 2 1 8=false := by
  apply ordered_step [0,16] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q135
  · exact q157

theorem q133 : orderedSearch 37 12 0x40834083d7ff 0x49004949df 4 1 8 2 8=false := by
  apply ordered_step [1] (by decide +kernel)
  intro e he
  have h : e=1 := List.mem_singleton.mp he
  subst e
  exact q134

theorem q224 : orderedSearch 29 25 0x100d483d783ffff 0x10002c497d59ffff 1 16 4 1 16=false := by
  apply ordered_step [0,8,32] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl | rfl
  · exact q225
  · exact q226
  · exact q227

theorem q223 : orderedSearch 30 24 0x10002c497d59ffff 0xd483d483ffff 2 1 16 4 16=false := by
  apply ordered_step [1] (by decide +kernel)
  intro e he
  have h : e=1 := List.mem_singleton.mp he
  subst e
  exact q224

theorem q222 : orderedSearch 31 28 0xd483d483ffff 0x2c492c49ffff 4 2 1 16 16=false := by
  apply ordered_step [4,2] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q223
  · exact q228

theorem q221 : orderedSearch 32 12 0x2c492c49ffff 0xc483c483ffff 1 4 2 1 8=false := by
  apply ordered_step [16] (by decide +kernel)
  intro e he
  have h : e=16 := List.mem_singleton.mp he
  subst e
  exact q222

theorem q219 : orderedSearch 33 13 0xc483c483ffff 0xc490c49cfdf 0 1 4 2 8=false := by
  apply ordered_step [0,1] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q220
  · exact q221

theorem q233 : orderedSearch 29 25 0x8200c483ef83ffff 0x88000c49eec9cfdf 0 4 2 0 16=false := by
  apply ordered_step [1,8,32] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl | rfl
  · exact q234
  · exact q235
  · exact q236

theorem q232 : orderedSearch 30 25 0x88000c49eec9cfdf 0x8000c483ec83ffff 16 0 4 2 16=false := by
  apply ordered_step [0] (by decide +kernel)
  intro e he
  have h : e=0 := List.mem_singleton.mp he
  subst e
  exact q233

theorem q239 : orderedSearch 29 59 0x8e08cc83ec83ffff 0x88000c49eec9cfdf 0 4 32 0 32=false := by
  apply ordered_step [1,2,8] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl | rfl
  · exact q240
  · exact q241
  · exact q242

theorem q237 : orderedSearch 30 59 0x88000c49eec9cfdf 0x8000c483ec83ffff 16 0 4 32 32=false := by
  apply ordered_step [16,0] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q238
  · exact q239

theorem q231 : orderedSearch 31 27 0x8000c483ec83ffff 0x80000c49ecc9cfdf 4 16 0 4 16=false := by
  apply ordered_step [2,32] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q232
  · exact q237

theorem q230 : orderedSearch 32 31 0x80000c49ecc9cfdf 0xc483c483ffff 1 4 16 0 16=false := by
  apply ordered_step [4] (by decide +kernel)
  intro e he
  have h : e=4 := List.mem_singleton.mp he
  subst e
  exact q231

theorem q246 : orderedSearch 29 25 0x4100c483d7c3ffff 0x90000c49fdd9dfdf 1 2 4 1 16=false := by
  apply ordered_step [0,8,32] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl | rfl
  · exact q247
  · exact q248
  · exact q249

theorem q245 : orderedSearch 30 24 0x90000c49fdd9dfdf 0x4000c483d4c3ffff 16 1 2 4 16=false := by
  apply ordered_step [1] (by decide +kernel)
  intro e he
  have h : e=1 := List.mem_singleton.mp he
  subst e
  exact q246

theorem q244 : orderedSearch 31 28 0x4000c483d4c3ffff 0x80000c49ecc9cfdf 4 16 1 2 16=false := by
  apply ordered_step [4,16] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q245
  · exact q250

theorem q253 : orderedSearch 29 19 0x4004c483d4cfffff 0x80400c49ecddcfdf 1 8 4 1 16=false := by
  apply ordered_step [2,32] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q254
  · exact q255

theorem q252 : orderedSearch 30 18 0x80400c49ecddcfdf 0x4000c483d4c3ffff 16 1 8 4 16=false := by
  apply ordered_step [1] (by decide +kernel)
  intro e he
  have h : e=1 := List.mem_singleton.mp he
  subst e
  exact q253

theorem q251 : orderedSearch 31 22 0x4000c483d4c3ffff 0x80000c49ecc9cfdf 4 16 1 8 16=false := by
  apply ordered_step [4] (by decide +kernel)
  intro e he
  have h : e=4 := List.mem_singleton.mp he
  subst e
  exact q252

theorem q243 : orderedSearch 32 30 0x80000c49ecc9cfdf 0xc483c483ffff 1 4 16 1 16=false := by
  apply ordered_step [2,8,32] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl | rfl
  · exact q244
  · exact q251
  · exact q256

theorem q229 : orderedSearch 33 31 0xc483c483ffff 0xc490c49cfdf 0 1 4 16 16=false := by
  apply ordered_step [0,1] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q230
  · exact q243

theorem q218 : orderedSearch 34 15 0xc490c49cfdf 0x44834483dfff 4 0 1 4 8=false := by
  apply ordered_step [2,16] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q219
  · exact q229

theorem q217 : orderedSearch 35 11 0x44834483dfff 0x44904494ddf 8 4 0 1 8=false := by
  apply ordered_step [4] (by decide +kernel)
  intro e he
  have h : e=4 := List.mem_singleton.mp he
  subst e
  exact q218

theorem q216 : orderedSearch 36 10 0x44904494ddf 0x40834083d7ff 1 8 4 0 8=false := by
  apply ordered_step [1] (by decide +kernel)
  intro e he
  have h : e=1 := List.mem_singleton.mp he
  subst e
  exact q217

theorem q264 : orderedSearch 29 25 0x8400c283ef87ffff 0x88000c49eec9cfdf 16 4 2 16 16=false := by
  apply ordered_step [1,8,32] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl | rfl
  · exact q265
  · exact q266
  · exact q267

theorem q263 : orderedSearch 30 9 0x88000c49eec9cfdf 0x8400c083ed87ffff 0 16 4 2 16=false := by
  apply ordered_step [16] (by decide +kernel)
  intro e he
  have h : e=16 := List.mem_singleton.mp he
  subst e
  exact q264

theorem q262 : orderedSearch 31 11 0x8400c083ed87ffff 0x88000449eec9cddf 4 0 16 4 16=false := by
  apply ordered_step [2,32] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q263
  · exact q268

theorem q261 : orderedSearch 32 15 0x88000449eec9cddf 0x84004083ed87d7ff 1 4 0 16 16=false := by
  apply ordered_step [4] (by decide +kernel)
  intro e he
  have h : e=4 := List.mem_singleton.mp he
  subst e
  exact q262

theorem q272 : orderedSearch 29 25 0xc5004083ffc7d7ff 0x98000449ffd9dddf 1 2 4 1 16=false := by
  apply ordered_step [8,16,32] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl | rfl
  · exact q273
  · exact q274
  · exact q275

theorem q271 : orderedSearch 30 24 0x98000449ffd9dddf 0xc4004083fdc7d7ff 0 1 2 4 16=false := by
  apply ordered_step [1] (by decide +kernel)
  intro e he
  have h : e=1 := List.mem_singleton.mp he
  subst e
  exact q272

theorem q276 : orderedSearch 30 28 0x98000449ffd9dddf 0xc4004083fdc7d7ff 0 1 2 0 16=false := by
  apply ordered_step [8,32] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q277
  · exact q278

theorem q270 : orderedSearch 31 28 0xc4004083fdc7d7ff 0x88000449eec9cddf 4 0 1 2 16=false := by
  apply ordered_step [4,0] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q271
  · exact q276

theorem q281 : orderedSearch 29 19 0xc4044083fdcfd7ff 0x88400449eeddcddf 1 8 4 1 16=false := by
  apply ordered_step [2,32] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q282
  · exact q283

theorem q280 : orderedSearch 30 18 0x88400449eeddcddf 0xc4004083fdc7d7ff 0 1 8 4 16=false := by
  apply ordered_step [1] (by decide +kernel)
  intro e he
  have h : e=1 := List.mem_singleton.mp he
  subst e
  exact q281

theorem q279 : orderedSearch 31 22 0xc4004083fdc7d7ff 0x88000449eec9cddf 4 0 1 8 16=false := by
  apply ordered_step [4] (by decide +kernel)
  intro e he
  have h : e=4 := List.mem_singleton.mp he
  subst e
  exact q280

theorem q284 : orderedSearch 31 62 0xc4004083fdc7d7ff 0x88000449eec9cddf 4 0 1 32 32=false := by
  apply ordered_step [4,0] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q285
  · exact q286

theorem q269 : orderedSearch 32 30 0x88000449eec9cddf 0x84004083ed87d7ff 1 4 0 1 16=false := by
  apply ordered_step [2,8,32] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl | rfl
  · exact q270
  · exact q279
  · exact q284

theorem q260 : orderedSearch 33 31 0x84004083ed87d7ff 0x80004498e494ddf 16 1 4 0 16=false := by
  apply ordered_step [16,1] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q261
  · exact q269

theorem q292 : orderedSearch 29 25 0x95004083ff97d7ff 0x38000449ff797ddf 1 0 4 1 16=false := by
  apply ordered_step [8,16,32] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl | rfl
  · exact q293
  · exact q294
  · exact q295

theorem q291 : orderedSearch 30 24 0x38000449ff797ddf 0x94004083fd97d7ff 2 1 0 4 16=false := by
  apply ordered_step [1] (by decide +kernel)
  intro e he
  have h : e=1 := List.mem_singleton.mp he
  subst e
  exact q292

theorem q290 : orderedSearch 31 28 0x94004083fd97d7ff 0x28000449be696ddf 4 2 1 0 16=false := by
  apply ordered_step [4,2] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q291
  · exact q296

theorem q298 : orderedSearch 31 60 0x94004083fd97d7ff 0x28000449be696ddf 4 2 1 32 32=false := by
  apply ordered_step [4,2] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q299
  · exact q300

theorem q289 : orderedSearch 32 28 0x28000449be696ddf 0x84004083ed87d7ff 1 4 2 1 16=false := by
  apply ordered_step [0,8,32] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl | rfl
  · exact q290
  · exact q297
  · exact q298

theorem q287 : orderedSearch 33 29 0x84004083ed87d7ff 0x80004498e494ddf 16 1 4 2 16=false := by
  apply ordered_step [16,1] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q288
  · exact q289

theorem q303 : orderedSearch 31 43 0x8400e883ed87d7ff 0xe88084498e494ddf 4 32 16 4 32=false := by
  apply ordered_step [0,2] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q304
  · exact q305

theorem q302 : orderedSearch 32 47 0xe88084498e494ddf 0x84004083ed87d7ff 1 4 32 16 32=false := by
  apply ordered_step [4] (by decide +kernel)
  intro e he
  have h : e=4 := List.mem_singleton.mp he
  subst e
  exact q303

theorem q308 : orderedSearch 31 60 0xd4404083ed87d7ff 0xe88084498e494ddf 4 32 1 2 32=false := by
  apply ordered_step [4,32] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q309
  · exact q310

theorem q306 : orderedSearch 32 62 0xe88084498e494ddf 0x84004083ed87d7ff 1 4 32 1 32=false := by
  apply ordered_step [0,2,8] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl | rfl
  · exact q307
  · exact q308
  · exact q311

theorem q301 : orderedSearch 33 63 0x84004083ed87d7ff 0x80004498e494ddf 16 1 4 32 32=false := by
  apply ordered_step [16,1] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q302
  · exact q306

theorem q259 : orderedSearch 34 31 0x80004498e494ddf 0x40040834d87d7ff 4 16 1 4 16=false := by
  apply ordered_step [0,2,32] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl | rfl
  · exact q260
  · exact q287
  · exact q301

theorem q258 : orderedSearch 35 27 0x40040834d87d7ff 0x44904494ddf 8 4 16 1 16=false := by
  apply ordered_step [4] (by decide +kernel)
  intro e he
  have h : e=4 := List.mem_singleton.mp he
  subst e
  exact q259

theorem q318 : orderedSearch 30 27 0x80440449ecddcddf 0x44044083ddcfd7ff 4 8 1 4 16=false := by
  apply ordered_step [2,16,32] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl | rfl
  · exact q319
  · exact q320
  · exact q321

theorem q316 : orderedSearch 31 31 0x44044083ddcfd7ff 0x44044944dd4ddf 0 4 8 1 16=false := by
  apply ordered_step [0,4] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q317
  · exact q318

theorem q324 : orderedSearch 29 20 0x54044083fddfd7ff 0x1044044975dd5ddf 8 2 0 8 16=false := by
  apply ordered_step [1,32] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q325
  · exact q326

theorem q323 : orderedSearch 30 28 0x1044044975dd5ddf 0x44044083ddcfd7ff 4 8 2 0 16=false := by
  apply ordered_step [8] (by decide +kernel)
  intro e he
  have h : e=8 := List.mem_singleton.mp he
  subst e
  exact q324

theorem q328 : orderedSearch 29 25 0x45044083dfcfd7ff 0x1044044975dd5ddf 8 2 4 1 16=false := by
  apply ordered_step [8,2] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q329
  · exact q330

theorem q327 : orderedSearch 30 24 0x1044044975dd5ddf 0x44044083ddcfd7ff 4 8 2 4 16=false := by
  apply ordered_step [1,32] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q328
  · exact q331

theorem q322 : orderedSearch 31 28 0x44044083ddcfd7ff 0x44044944dd4ddf 0 4 8 2 16=false := by
  apply ordered_step [0,4] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q323
  · exact q327

theorem q332 : orderedSearch 31 62 0x44044083ddcfd7ff 0x44044944dd4ddf 0 4 8 32 32=false := by
  apply ordered_step [0,4] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q333
  · exact q334

theorem q315 : orderedSearch 32 30 0x44044944dd4ddf 0x40440834dcfd7ff 8 0 4 8 16=false := by
  apply ordered_step [1,2,32] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl | rfl
  · exact q316
  · exact q322
  · exact q332

theorem q314 : orderedSearch 33 22 0x40440834dcfd7ff 0x40449044d4ddf 16 8 0 4 16=false := by
  apply ordered_step [8] (by decide +kernel)
  intro e he
  have h : e=8 := List.mem_singleton.mp he
  subst e
  exact q315

theorem q313 : orderedSearch 34 18 0x40449044d4ddf 0x40040834d87d7ff 4 16 8 0 16=false := by
  apply ordered_step [4] (by decide +kernel)
  intro e he
  have h : e=4 := List.mem_singleton.mp he
  subst e
  exact q314

theorem q338 : orderedSearch 31 62 0xd44d40874d87d7ff 0x40d40449044d4ddf 32 4 8 0 32=false := by
  apply ordered_step [32,4] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q339
  · exact q340

theorem q344 : orderedSearch 30 56 0x71d41449144d4ddf 0xd44d40874d87d7ff 4 8 2 4 32=false := by
  apply ordered_step [0,1,16] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl | rfl
  · exact q345
  · exact q346
  · exact q347

theorem q342 : orderedSearch 31 60 0xd44d40874d87d7ff 0x40d40449044d4ddf 32 4 8 2 32=false := by
  apply ordered_step [32,4] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q343
  · exact q344

theorem q337 : orderedSearch 32 62 0x40d40449044d4ddf 0x44d40874d87d7ff 8 32 4 8 32=false := by
  apply ordered_step [0,1,2] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl | rfl
  · exact q338
  · exact q341
  · exact q342

theorem q336 : orderedSearch 33 54 0x44d40874d87d7ff 0x40449044d4ddf 16 8 32 4 32=false := by
  apply ordered_step [8] (by decide +kernel)
  intro e he
  have h : e=8 := List.mem_singleton.mp he
  subst e
  exact q337

theorem q352 : orderedSearch 29 59 0x4d4d44cf4d87d7ff 0x4044d4d044d4ddf 0 8 16 1 32=false := by
  apply ordered_step [0,8] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q353
  · exact q354

theorem q351 : orderedSearch 30 58 0x4044d4d044d4ddf 0x44d44cf4d87d7ff 16 0 8 16 32=false := by
  apply ordered_step [1,2,4] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl | rfl
  · exact q352
  · exact q355
  · exact q356

theorem q350 : orderedSearch 31 42 0x44d44cf4d87d7ff 0x4044d044d4ddf 32 16 0 8 32=false := by
  apply ordered_step [16] (by decide +kernel)
  intro e he
  have h : e=16 := List.mem_singleton.mp he
  subst e
  exact q351

theorem q349 : orderedSearch 32 34 0x4044d044d4ddf 0x44d40874d87d7ff 8 32 16 0 32=false := by
  apply ordered_step [8] (by decide +kernel)
  intro e he
  have h : e=8 := List.mem_singleton.mp he
  subst e
  exact q350

theorem q348 : orderedSearch 33 34 0x44d40874d87d7ff 0x40449044d4ddf 16 8 32 16 32=false := by
  apply ordered_step [0] (by decide +kernel)
  intro e he
  have h : e=0 := List.mem_singleton.mp he
  subst e
  exact q349

theorem q335 : orderedSearch 34 50 0x40449044d4ddf 0x40040834d87d7ff 4 16 8 32 32=false := by
  apply ordered_step [4,16] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q336
  · exact q348

theorem q312 : orderedSearch 35 18 0x40040834d87d7ff 0x44904494ddf 8 4 16 8 16=false := by
  apply ordered_step [0,32] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q313
  · exact q335

theorem q257 : orderedSearch 36 26 0x44904494ddf 0x40834083d7ff 1 8 4 16 16=false := by
  apply ordered_step [1,8] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q258
  · exact q312

theorem q215 : orderedSearch 37 10 0x40834083d7ff 0x49004949df 4 1 8 4 8=false := by
  apply ordered_step [0,16] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q216
  · exact q257

theorem q132 : orderedSearch 38 14 0x49004949df 0x83008383ff 2 4 1 8 8=false := by
  apply ordered_step [2,4] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q133
  · exact q215

theorem q130 : orderedSearch 39 6 0x83008383ff 0x90009099f 1 2 4 1 4=false := by
  apply ordered_step [0,8] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q131
  · exact q132

theorem q1 : orderedSearch 40 7 0x90009099f 0x30003033f 0 1 2 4 4=false := by
  apply ordered_step [0,1] (by decide +kernel)
  intro e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl
  · exact q2
  · exact q130
end OMA.Q7.Prune.Checked

namespace OMA.Q7

/-- At 43 edges the canonical open path can still avoid five consecutive distinct directions. -/
theorem forty_three_without_five :
    let C := [0,1,2,4,8,16,32]
    ∃ p : ℕ → BitVec 6, p 0=0 ∧ p 1=0 ∧ p 2=1 ∧ p 3=3 ∧ p 4=7 ∧
      (∀ i<43, (p i ^^^ p (i+1)).toNat ∈ C) ∧
      (∀ i j, i<j → j≤43 → i%2=j%2 → p i≠p j) ∧
      (∀ i j, i+1<j → j≤43 → i%2≠j%2 → (p i ^^^ p j).toNat ∉ C) ∧
      (∀ i≤38, ¬ [p i ^^^ p (i+1),p (i+1) ^^^ p (i+2),p (i+2) ^^^ p (i+3),
        p (i+3) ^^^ p (i+4),p (i+4) ^^^ p (i+5)].Nodup) := by
  intro C
  let vertices : List (BitVec 6) :=
    [0,0,1,3,7,6,14,10,10,11,15,31,31,27,25,
     25,24,28,28,20,21,21,53,61,61,45,37,36,36,44,
     40,41,33,35,34,50,48,48,49,51,55,54,62,58]
  let p (i : ℕ) : BitVec 6 := vertices.getD i 0
  have edges : ∀ i : Fin 43, (p i.val ^^^ p (i.val+1)).toNat ∈ C := by decide +kernel
  have same : ∀ i j : Fin 44, i.val<j.val → i.val%2=j.val%2 → p i.val≠p j.val := by decide +kernel
  have chord : ∀ i j : Fin 44, i.val+1<j.val → i.val%2≠j.val%2 → (p i.val ^^^ p j.val).toNat ∉ C := by decide +kernel
  have avoid : ∀ i : Fin 39, ¬ [p i.val ^^^ p (i.val+1),p (i.val+1) ^^^ p (i.val+2),
    p (i.val+2) ^^^ p (i.val+3),p (i.val+3) ^^^ p (i.val+4),p (i.val+4) ^^^ p (i.val+5)].Nodup := by decide +kernel
  exact ⟨p,rfl,rfl,rfl,rfl,rfl,(fun i hi => edges ⟨i,hi⟩),
    (fun i j hij hj => same ⟨i,by omega⟩ ⟨j,by omega⟩ hij),
    (fun i j hij hj => chord ⟨i,by omega⟩ ⟨j,by omega⟩ hij),
    (fun i hi => avoid ⟨i,by omega⟩)⟩

end OMA.Q7

theorem OMA.solution : OMA.R_SnakeInBox_coil_small_dimensions_R1_H3_R1_H1_R1.H1 :=
  OMA.Q7.Prune.five_of_ordered
    (OMA.Q7.Prune.ordered_five_from_search OMA.Q7.Prune.Checked.q1)
