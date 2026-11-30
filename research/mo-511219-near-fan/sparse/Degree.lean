import sparse.CellsBase
import fan.TreeTri

namespace AssociaCells
open AssociaTrees BinaryTree Finset OMA.S_mo_511219
open scoped Classical

private def face (a p b : ℕ) : Finset Arc := {(a,b),(a,p),(p,b)}

private theorem face_bounds {a p b : ℕ} (ap : a<p) (pb : p<b) {e : Arc}
    (h : e ∈ face a p b) : a ≤ e.1 ∧ e.1<e.2 ∧ e.2≤b := by
  simp only [face,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl <;> dsimp <;> omega

theorem face_member_bounds (t : BT) (a : ℕ) {C : Finset Arc} {e : Arc}
    (h : C ∈ faceTriples t a) (he : e ∈ C) : a ≤ e.1 ∧ e.1<e.2 ∧ e.2≤a+width t := by
  induction t generalizing a C e with
  | nil => simp [faceTriples] at h
  | node u l r il ir =>
    cases u
    have lw := width_pos l;have rw' := width_pos r
    simp only [faceTriples,List.mem_cons,List.mem_append] at h
    rw [width_node]
    rcases h with rfl|h|h
    · have bd := face_bounds (a:=a) (p:=a+width l) (b:=a+width l+width r)
        (by omega) (by omega) he
      omega
    · have bd := il _ h he;omega
    · have bd := ir _ h he;omega

theorem triple_card {t a C} (h : C ∈ faceTriples t a) : C.card ≤ 3 := by
  induction t generalizing a C with
  | nil => simp [faceTriples] at h
  | node u l r il ir =>
    cases u
    simp only [faceTriples,List.mem_cons,List.mem_append] at h
    rcases h with rfl|h|h
    · exact card_le_three
    · exact il h
    · exact ir h

def incidentFaces (t : BT) (a : ℕ) (e : Arc) :=
  (faceTriples t a).filter (fun C => e∈C)

private theorem outside_empty {t a e} (h : ¬(a ≤ e.1 ∧ e.1<e.2 ∧ e.2≤a+width t)) :
    incidentFaces t a e = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro C hc
  have ⟨hC,hE⟩ := List.mem_filter.mp hc
  exact h (face_member_bounds _ _ hC (of_decide_eq_true hE))

/-- A tree node can contribute a diagonal once as the containing interval
and once more as a child interval. Boundary intervals may occur just once. -/
theorem count_faces (t : BT) (a : ℕ) (e : Arc) :
    (incidentFaces t a e).length ≤ if e=(a,a+width t) then 1 else 2 := by
  induction t generalizing a e with
  | nil => simp [incidentFaces,faceTriples]
  | node u l r il ir =>
    cases u
    let p := a+width l
    let b := p+width r
    have lp := width_pos l;have rp := width_pos r
    have ap : a<p := by dsimp [p];omega
    have pb : p<b := by dsimp [b];omega
    have root : a+width (.node () l r)=b := by dsimp [b,p];rw [width_node];omega
    rw [root]
    have L := il a e
    have R := ir p e
    change (incidentFaces l a e).length ≤ if e=(a,p) then 1 else 2 at L
    change (incidentFaces r p e).length ≤ if e=(p,b) then 1 else 2 at R
    have total : (incidentFaces (.node () l r) a e).length =
        (if e∈face a p b then 1 else 0) +
           (incidentFaces l a e).length + (incidentFaces r p e).length := by
      by_cases mem : e∈face a p b
      · rw [if_pos mem]
        dsimp only [face,b,p] at mem
        simp only [incidentFaces,faceTriples,List.filter_cons,List.filter_append,
          decide_eq_true_eq,if_pos mem,List.length_cons,List.length_append,p]
        omega
      · rw [if_neg mem]
        dsimp only [face,b,p] at mem
        simp only [incidentFaces,faceTriples,List.filter_cons,List.filter_append,
          decide_eq_true_eq,if_neg mem,List.length_append,p,zero_add]
    rw [total]
    have nilL (z : p<e.2 ∨ e.1 < a) : incidentFaces l a e = [] :=
      outside_empty (by change ¬(a≤e.1 ∧ e.1<e.2 ∧ e.2≤p);omega)
    have nilR (z : e.1<p ∨ b<e.2) : incidentFaces r p e = [] :=
      outside_empty (by change ¬(p≤e.1 ∧ e.1<e.2 ∧ e.2≤b);omega)
    by_cases outer : e=(a,b)
    · subst e
      rw [nilL (Or.inl pb),nilR (Or.inl ap)]
      simp [face]
    rw [if_neg outer]
    by_cases left : e=(a,p)
    · have emp := nilR (Or.inl (show e.1 < p by simp [left,ap]))
      rw [if_pos left] at L
      rw [emp];simp only [List.length_nil,add_zero]
      split <;> omega
    by_cases right : e=(p,b)
    · have emp := nilL (Or.inl (show p<e.2 by simp [right,pb]))
      rw [if_pos right] at R
      rw [emp];simp only [List.length_nil,add_zero]
      split <;> omega
    have missing : e ∉ face a p b := by simp [face,outer,left,right]
    rw [if_neg missing,zero_add]
    rw [if_neg left] at L
    rw [if_neg right] at R
    by_cases past : p<e.2
    · rw [nilL (Or.inl past)]; simpa using R
    by_cases earlier : e.1<p
    · rw [nilR (Or.inl earlier)]; simpa using L
    have nil' : incidentFaces l a e = [] := outside_empty (by
      change ¬(a≤e.1 ∧ e.1<e.2 ∧ e.2≤p);omega)
    rw [nil'];simpa using R

/-- Pulling the triangle interaction relation back along an injection cannot
increase any degree beyond four. -/
theorem interaction_degree {V : Type*} [Fintype V] [DecidableEq V]
    (t : BT) (a : ℕ) (f : V ↪ Arc) (v : V) :
    (SimpleGraph.fromRel fun x y : V => touches t a (f x) (f y)).degree v ≤ 4 := by
  classical
  let G : SimpleGraph V := SimpleGraph.fromRel fun x y => touches t a (f x) (f y)
  let C := (incidentFaces t a (f v)).toFinset
  let D := C.biUnion (fun F => F.erase (f v))
  have sub : (G.neighborFinset v).map f ⊆ D := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_map.mp hz
    have adj := (G.mem_neighborFinset v w).mp hw
    have touch : touches t a (f v) (f w) := adj.2.elim id touches_symm
    obtain ⟨ne,F,hF,hv,hw⟩ := touch
    exact mem_biUnion.mpr ⟨F,List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hF,decide_eq_true hv⟩),
      mem_erase.mpr ⟨ne.symm,hw⟩⟩
  have localBound (F) (hm : F∈C) : (F.erase (f v)).card ≤ 2 := by
    obtain ⟨hF,hv⟩ := List.mem_filter.mp (List.mem_toFinset.mp hm)
    have sz := triple_card hF
    rw [card_erase_of_mem (of_decide_eq_true hv)];omega
  have sz : C.card ≤ 2 := by
    refine (List.toFinset_card_le _).trans ((count_faces t a _).trans ?_)
    split <;> omega
  calc
    G.degree v = ((G.neighborFinset v).map f).card := (card_map ..).symm
    _ ≤ D.card := card_le_card sub
    _ ≤ ∑ F ∈ C, (F.erase (f v)).card := card_biUnion_le
    _ ≤ ∑ _F ∈ C, 2 := sum_le_sum localBound
    _ = C.card*2 := by simp
    _ ≤ 4 := by omega

theorem triangulation_degree {n : ℕ} (T : Tri n) (t : BT) (z : ↥T.val) :
    (SimpleGraph.fromRel (fun d e : ↥T.val => touches t 0 (natPair d.val) (natPair e.val))).degree z ≤ 4 := by
  let f : ↥T.val ↪ Arc := ⟨fun d => natPair d.val,fun _ _ h => Subtype.ext (natPair.injective h)⟩
  exact interaction_degree (V:=↥T.val) t 0 f z

end AssociaCells
#print axioms AssociaCells.triangulation_degree
