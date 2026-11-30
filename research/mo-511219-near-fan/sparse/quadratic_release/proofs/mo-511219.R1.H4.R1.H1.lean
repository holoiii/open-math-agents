import OMAReductions.R_mo_511219_R1_H4_R1
import Mathlib

/-! A uniform square-root range for strict shell log-concavity. Sudharsan
Rajendiran posed the original question at https://mathoverflow.net/questions/511219 .
In Left to Solve desk notes #469337 and #470228, @manolosake developed the
retained-diagonal analysis. Note #470228 introduced the nonisolated-diagonal
weight and sequential sampling and established d ≥ 1,000,000(k+1)³ for d = n−3.
Here a coupling of adjacent subset sizes uses the invariance of minimum-distance
endpoint counts under an isolated flip. This proves strict shell log-concavity
for every triangulation when d ≥ 100,000(k+1)². -/


namespace AssociaTrees
open BinaryTree Finset
abbrev BT := BinaryTree Unit
abbrev Arc := ℕ × ℕ

def width (t : BT) := t.numNodes + 1
@[simp] theorem width_nil : width nil = 1 := rfl
@[simp] theorem width_node (l r : BT) : width (.node () l r) = width l + width r := by
  simp [width]; omega
theorem width_pos (t : BT) : 0 < width t := by simp [width]

def arcs : BT → ℕ → Finset Arc
  | .nil,_ => ∅
  | .node () l r,a => insert (a,a+width l+width r) (arcs l a ∪ arcs r (a+width l))

theorem bounds {t : BT} {a : ℕ} {e : Arc} (he : e ∈ arcs t a) :
    a ≤ e.1 ∧ e.1+2 ≤ e.2 ∧ e.2 ≤ a+width t := by
  induction t generalizing a with
  | nil => simp [arcs] at he
  | node v l r il ir =>
    cases v
    simp only [arcs,mem_insert,mem_union] at he
    rw [width_node]
    obtain rfl|h|h := he
    · have := width_pos l; have := width_pos r; dsimp; omega
    · obtain ⟨_,_,_⟩ := il h; omega
    · obtain ⟨_,_,_⟩ := ir h; omega

theorem separate (l r : BT) (a : ℕ) : Disjoint (arcs l a) (arcs r (a+width l)) := by
  apply disjoint_left.mpr
  intro x hl hr
  obtain ⟨_,_,_⟩ := bounds hl; obtain ⟨_,_,_⟩ := bounds hr; omega

theorem outer_absent (l r : BT) (a : ℕ) :
    (a,a+width l+width r) ∉ arcs l a ∪ arcs r (a+width l) := by
  intro h
  rcases mem_union.mp h with h | h <;> have bd := bounds h <;> dsimp at bd
  · have := width_pos r; omega
  · have := width_pos l; omega

theorem card_arcs (t : BT) (a : ℕ) : (arcs t a).card = t.numNodes := by
  induction t generalizing a with
  | nil => rfl
  | node v l r il ir =>
    cases v
    rw [arcs,card_insert_of_notMem (outer_absent l r a), card_union_of_disjoint (separate l r a),il,ir]
    rfl

def cross (e f : Arc) : Prop :=
  e.1 < f.1 ∧ f.1 < e.2 ∧ e.2 < f.2 ∨ f.1 < e.1 ∧ e.1 < f.2 ∧ f.2 < e.2

theorem no_cross (t : BT) (a : ℕ) {e f : Arc} (he : e ∈ arcs t a) (hf : f ∈ arcs t a) :
    ¬cross e f := by
  induction t generalizing a e f with
  | nil => simp [arcs] at he
  | node v l r il ir =>
    cases v
    simp only [arcs,mem_insert,mem_union] at he hf
    rcases he with rfl|e|e <;> rcases hf with rfl|f|f
    case inr.inl.inr.inl => exact il _ e f
    case inr.inr.inr.inr => exact ir _ e f
    all_goals
      unfold cross
      try have ⟨_,_,_⟩ := bounds e
      try have ⟨_,_,_⟩ := bounds f
      try dsimp
      omega

theorem outer_mem {t : BT} {a} (h : 2 ≤ width t) : (a,a+width t) ∈ arcs t a := by
  cases t with
  | nil => simp at h
  | node v l r => cases v; simp [arcs,add_assoc]

/-- Compatible encoded trees on the same interval have the same split at every node. -/
theorem unique (s t : BT) (a : ℕ) (w : width s=width t)
    (compat : ∀ x ∈ arcs s a, ∀ y ∈ arcs t a, ¬cross x y) : s=t := by
  induction s generalizing t a with
  | nil =>
    cases t with
    | nil => rfl
    | node v l r => cases v; simp at w; have := width_pos l; have := width_pos r; omega
  | node v l r il ir =>
    cases v
    cases t with
    | nil => simp at w; have := width_pos l; have := width_pos r; omega
    | node v p q =>
      cases v
      rw [width_node,width_node] at w
      have L := width_pos l; have R := width_pos r
      have P := width_pos p; have Q := width_pos q
      have split : width l=width p := by
        rcases lt_trichotomy (width l) (width p) with h|h|h
        · have hr := outer_mem (a:=a+width l) (t:=r) (by omega)
          have hp := outer_mem (a:=a) (t:=p) (by omega)
          have z := compat _ (mem_insert_of_mem (mem_union_right _ hr)) _
            (mem_insert_of_mem (mem_union_left _ hp))
          exact False.elim (z (Or.inr (by dsimp; omega)))
        · exact h
        · have hl := outer_mem (a:=a) (t:=l) (by omega)
          have hq := outer_mem (a:=a+width p) (t:=q) (by omega)
          have z := compat _ (mem_insert_of_mem (mem_union_left _ hl)) _
            (mem_insert_of_mem (mem_union_right _ hq))
          exact False.elim (z (Or.inl (by dsimp; omega)))
      congr 1
      · exact il _ a split (fun x hx y hy => compat _ (mem_insert_of_mem (mem_union_left _ hx)) _
            (mem_insert_of_mem (mem_union_left _ hy)))
      · apply ir _ (a+width l) (by omega)
        intro x hx y hy
        rw [split] at hy
        exact compat _ (mem_insert_of_mem (mem_union_right _ hx)) _ (mem_insert_of_mem (mem_union_right _ hy))

theorem maximal (t : BT) (a : ℕ) (z : Arc)
    (lo : a ≤ z.1) (hi : z.2 ≤ a+width t) (gap : z.1+2 ≤ z.2)
    (nc : ∀ x ∈ arcs t a, ¬cross z x) : z ∈ arcs t a := by
  induction t generalizing a with
  | nil => simp at hi; omega
  | node v l r il ir =>
    cases v
    rw [width_node] at hi
    rw [arcs] at nc ⊢
    by_cases left : z.2 ≤ a+width l
    · exact mem_insert_of_mem (mem_union_left _ (il a lo left (fun x hx => nc x (by simp [hx]))))
    by_cases right : a+width l ≤ z.1
    · exact mem_insert_of_mem (mem_union_right _ (ir _ right (by omega) (fun x hx => nc x (by simp [hx]))))
    have first : z.1=a := by
      by_contra ne
      have hx := outer_mem (a:=a) (t:=l) (by omega)
      exact nc _ (mem_insert_of_mem (mem_union_left _ hx)) (Or.inr (by dsimp; omega))
    have last : z.2=a+width l+width r := by
      by_contra ne
      have hx := outer_mem (a:=a+width l) (t:=r) (by omega)
      exact nc _ (mem_insert_of_mem (mem_union_right _ hx)) (Or.inl (by dsimp; omega))
    exact mem_insert.mpr (Or.inl (Prod.ext first last))

end AssociaTrees


namespace AssociaCells
open AssociaTrees BinaryTree Finset

def faceTriples : BT → ℕ → List (Finset Arc)
  | .nil,_ => []
  | .node () l r,a =>
    {(a,a+width l+width r),(a,a+width l),(a+width l,a+width l+width r)} ::
      (faceTriples l a ++ faceTriples r (a+width l))

def touches (t : BT) (a : ℕ) (e f : Arc) : Prop :=
  e ≠ f ∧ ∃ C ∈ faceTriples t a, e ∈ C ∧ f ∈ C

theorem touches_symm {t a e f} : touches t a e f → touches t a f e := by
  rintro ⟨ne,C,h,he,hf⟩;exact ⟨ne.symm,C,h,hf,he⟩

end AssociaCells


namespace AssociaCells
open AssociaTrees BinaryTree Finset

/-- Insert an entire interval tree into leaf k of the outer tree. -/
def plug : BT → ℕ → BT → BT
  | .nil, _, u => u
  | .node () l r,k,u => if k < width l then .node () (plug l k u) r
    else .node () l (plug r (k-width l) u)

theorem plug_width (o : BT) (k : ℕ) (u : BT) : width (plug o k u) = width o + (width u-1) := by
  induction o generalizing k with
  | nil => simp [plug];have := width_pos u;omega
  | node v l r il ir => cases v;unfold plug;split <;> simp [il,ir] <;> omega

/-- Every triangulation respecting a specified interval splits into an interior
tree on that interval and an exterior tree with that interval collapsed to one leaf. -/
theorem split_of_arc (t : BT) (a : ℕ) (x y : ℕ) (mem : (x,y) ∈ arcs t a) :
    ∃ o u : BT, width u = y-x ∧ x-a < width o ∧ width o + (y-x-1) = width t ∧
      plug o (x-a) u = t := by
  induction t generalizing a with
  | nil => simp [arcs] at mem
  | node v l r il ir =>
    cases v
    rcases mem_insert.mp mem with eq|mem
    · have h := Prod.mk.inj eq
      try dsimp at h
      obtain ⟨rfl,rfl⟩ := h
      refine ⟨.nil,.node () l r,?_,?_,?_,rfl⟩ <;>
        simp only [width_nil,width_node] <;> have := width_pos l <;> omega
    · rcases mem_union.mp mem with h|h
      · obtain ⟨o,u,wu,xo,wo,pl⟩ := il a h
        refine ⟨.node () o r,u,wu,?_,?_,?_⟩
        · rw [width_node];omega
        · rw [width_node,width_node];omega
        · simp [plug,if_pos xo,pl]
      · obtain ⟨o,u,wu,xo,wo,pl⟩ := ir (a+width l) h
        have off := (bounds h).1
        change a+width l ≤ x at off
        refine ⟨.node () l o,u,wu,?_,?_,?_⟩
        · rw [width_node];omega
        · rw [width_node,width_node];omega
        · rw [plug,if_neg (by omega),show x-a-width l = x-(a+width l) by omega,pl]

/-- The order-preserving change of boundary coordinates when leaf p is expanded. -/
def stretch (p d x : ℕ) : ℕ := if p < x then x+d else x

theorem stretch_mono (p d : ℕ) : StrictMono (stretch p d) := by
  intro i j h; unfold stretch; split_ifs <;> omega

def stretchArc (p d : ℕ) : Arc ↪ Arc :=
  (⟨stretch p d,(stretch_mono p d).injective⟩ : ℕ ↪ ℕ).prodMap ⟨stretch p d,(stretch_mono p d).injective⟩

private theorem map_fixed (t : BT) (a p d : ℕ) (h : a+width t ≤ p) :
    (arcs t a).map (stretchArc p d) = arcs t a := by
  ext e; constructor
  · intro he
    obtain ⟨⟨v,w⟩,hm,rfl⟩ := mem_map.mp he
    have bd := bounds hm; dsimp at bd
    have eq : stretchArc p d (v,w)=(v,w) := Prod.ext
      (if_neg (by omega)) (if_neg (by omega))
    rwa [eq]
  · intro he; rcases e with ⟨v,w⟩
    have bd := bounds he; dsimp at bd
    exact mem_map.mpr ⟨_,he,Prod.ext (if_neg (by omega)) (if_neg (by omega))⟩

private theorem map_shift (t : BT) (a p d : ℕ) (h : p<a) :
    (arcs t a).map (stretchArc p d) = arcs t (a+d) := by
  induction t generalizing a with
  | nil => simp [arcs]
  | node v l r il ir =>
    cases v
    have hw := width_pos l
    simp only [arcs,map_insert,map_union]
    rw [il a h,ir _ (by omega),show a+width l+d = a+d+width l by omega]
    congr 1
    apply Prod.ext <;> change stretch p d _ = _ <;> unfold stretch <;> split_ifs <;> omega

theorem plug_arcs (o u : BT) (k a : ℕ) (hk : k < width o) :
    arcs (plug o k u) a =
      (arcs o a).map (stretchArc (a+k) (width u-1)) ∪ arcs u (a+k) := by
  induction o generalizing a k with
  | nil => have z : k=0 := by simpa using hk
           simp [z,plug,arcs]
  | node v l r il ir =>
    cases v;rw [width_node] at hk
    have hu := width_pos u
    by_cases h : k < width l
    · rw [plug,if_pos h,arcs,plug_width,arcs,map_insert,map_union,il k a h,
        map_shift r _ _ _ (by omega)]
      have top : stretchArc (a+k) (width u-1) (a,a+width l+width r) =
          (a,a+(width l+(width u-1))+width r) := by
        apply Prod.ext <;> change stretch _ _ _ = _ <;> dsimp [stretch] <;> split_ifs <;> omega
      rw [top,show a+(width l+(width u-1))=a+width l+(width u-1) by omega]
      ext; simp only [mem_union,mem_insert];tauto
    · rw [plug,if_neg h,arcs,plug_width,arcs,map_insert,map_union,map_fixed l _ _ _ (by omega)]
      rw [ir (k-width l) (a+width l) (by omega),show a+width l+(k-width l)=a+k by omega]
      have top : stretchArc (a+k) (width u-1) (a,a+width l+width r) =
          (a,a+width l+(width r+(width u-1))) := by
        apply Prod.ext <;> change stretch _ _ _ = _ <;> dsimp [stretch] <;> split_ifs <;> omega
      rw [top];ext;simp only [mem_union,mem_insert];tauto

end AssociaCells


namespace AssociaCells
open AssociaTrees BinaryTree Finset

theorem face_bounds {t : BT} {a : ℕ} {C} (h : C ∈ faceTriples t a) :
    ∀ e ∈ C, a ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ a+width t := by
  induction t generalizing a C with
  | nil => simp [faceTriples] at h
  | node v l r il ir =>
    cases v
    have L := width_pos l;have R := width_pos r
    rw [faceTriples,List.mem_cons,List.mem_append] at h
    intro e he
    rw [width_node]
    rcases h with rfl|h|h
    · simp only [mem_insert, mem_singleton] at he
      rcases he with rfl|rfl|rfl <;> dsimp <;> omega
    · have := il h e he;omega
    · have := ir h e he;omega

private theorem face_fixed {t : BT} {a C} (h : C ∈ faceTriples t a) {p d : ℕ} (h' : a+width t ≤ p) :
    C.map (stretchArc p d) = C := by
  have idd (e : Arc) (he : e ∈ C) : stretchArc p d e = e := by
    obtain ⟨_,lt,le⟩ := face_bounds h e he
    exact Prod.ext (if_neg (by omega)) (if_neg (by omega))
  ext e; constructor
  · rintro h';obtain ⟨f,hf,rfl⟩ := mem_map.mp h'; rwa [idd f hf]
  · exact fun h => mem_map.mpr ⟨e,h,idd e h⟩

private theorem face_shift (t : BT) (a p d : ℕ) (h : p<a) {C} (hc : C ∈ faceTriples t a) :
    C.map (stretchArc p d) ∈ faceTriples t (a+d) := by
  induction t generalizing a C with
  | nil => simp [faceTriples] at hc
  | node v l r il ir =>
    cases v
    have L := width_pos l;have R := width_pos r
    simp only [faceTriples,List.mem_cons,List.mem_append] at hc ⊢
    rcases hc with rfl|h'|h'
    · left; simp only [map_insert,map_singleton]
      have eq (v w) (hv : p<v) (hw : p<w) : stretchArc p d (v,w)=(v+d,w+d) :=
        Prod.ext (if_pos hv) (if_pos hw)
      rw [eq _ _ h (by omega),eq _ _ h (by omega),eq _ _ (by omega) (by omega)]
      grind
    · exact Or.inr (Or.inl (il a h h'))
    · right;right;rw [show a+d+width l = a+width l+d by omega]; exact ir _ (by omega) h'

theorem plug_face_outer (o u : BT) (a k : ℕ) (hk : k < width o) {C}
    (hc : C ∈ faceTriples o a) :
    C.map (stretchArc (a+k) (width u-1)) ∈ faceTriples (plug o k u) a := by
  induction o generalizing k a C with
  | nil => simp [faceTriples] at hc
  | node v l r il ir =>
    cases v
    rw [width_node] at hk
    have L := width_pos l;have R := width_pos r
    simp only [faceTriples,List.mem_cons,List.mem_append] at hc
    by_cases z : k<width l
    · rw [plug,if_pos z,faceTriples,List.mem_cons,List.mem_append,plug_width]
      rcases hc with rfl|h|h
      · left; simp only [map_insert,map_singleton]
        have lo : stretch (a+k) (width u-1) a=a := if_neg (by omega)
        have hi (i) (h : a+k < i) : stretch (a+k) (width u-1) i=i+(width u-1) := if_pos h
        have co (v w) : stretchArc (a+k) (width u-1) (v,w)=(stretch (a+k) (width u-1) v,stretch (a+k) (width u-1) w) := rfl
        rw [co,co,co,lo,hi _ (show a+k < a+width l+width r by omega),hi _ (show a+k < a+width l by omega)]
        grind
      · exact Or.inr (Or.inl (il a k z h))
      · right;right;rw [show a+(width l+(width u-1))=a+width l+(width u-1) by omega]
        exact face_shift r _ _ _ (by omega) h
    · rw [plug,if_neg z,faceTriples,List.mem_cons,List.mem_append,plug_width]
      rcases hc with rfl|h|h
      · left; simp only [map_insert,map_singleton]
        have lo (i) (h : i≤a+k) : stretch (a+k) (width u-1) i=i := if_neg (by omega)
        have hi (i) (h : a+k < i) : stretch (a+k) (width u-1) i=i+(width u-1) := if_pos h
        have co (v w) : stretchArc (a+k) (width u-1) (v,w)=(stretch (a+k) (width u-1) v,stretch (a+k) (width u-1) w) := rfl
        rw [co,co,co,lo _ (show a≤a+k by omega),hi _ (show a+k < a+width l+width r by omega),lo _ (show a+width l≤a+k by omega)]
        grind
      · rw [face_fixed h (by omega)];exact .inr (.inl h)
      · right;right
        have q := ir (a+width l) (k-width l) (by omega) h
        rw [show a+width l+(k-width l)=a+k by omega] at q
        exact q

theorem plug_face_inner (o u : BT) (a k : ℕ) (hk : k < width o) {C}
    (hc : C ∈ faceTriples u (a+k)) : C ∈ faceTriples (plug o k u) a := by
  induction o generalizing k a with
  | nil => have z : k=0 := by simpa using hk
           simpa [z,plug] using hc
  | node v l r il ir =>
    cases v;rw [width_node] at hk
    by_cases z : k<width l
    · rw [plug,if_pos z,faceTriples,List.mem_cons,List.mem_append]
      exact .inr (.inl (il a k z hc))
    · rw [plug,if_neg z,faceTriples,List.mem_cons,List.mem_append]
      right;right;apply ir _ _ (by omega)
      rwa [show a+width l+(k-width l)=a+k by omega]

theorem touch_outer {o u : BT} {a k : ℕ} (hk : k < width o) {e f : Arc}
    (h : touches o a e f) : touches (plug o k u) a
      (stretchArc (a+k) (width u-1) e) (stretchArc (a+k) (width u-1) f) := by
  obtain ⟨hne,C,hC,he,hf⟩ := h
  exact ⟨fun z => hne ((stretchArc _ _).injective z),_,plug_face_outer o u a k hk hC,
    mem_map.mpr ⟨_,he,rfl⟩,mem_map.mpr ⟨_,hf,rfl⟩⟩

theorem touch_inner {o u : BT} {a k : ℕ} (hk : k < width o) {e f : Arc}
    (h : touches u (a+k) e f) : touches (plug o k u) a e f := by
  obtain ⟨hne,C,hC,he,hf⟩ := h
  exact ⟨hne,C,plug_face_inner o u a k hk hC,he,hf⟩

end AssociaCells


namespace AssociaCells
open AssociaTrees BinaryTree Finset
open scoped Classical

noncomputable def active (t : BT) (a : ℕ) (S : Finset Arc) :=
  S.filter (fun e => ∃ f ∈ S, touches t a e f)

noncomputable def fiber (t : BT) (a : ℕ) (S : Finset Arc) :=
  (treesOfNumNodesEq t.numNodes).filter (fun v => arcs t a \ arcs v a = S)

@[simp] theorem mem_fiber {t v : BT} {a S} : v ∈ fiber t a S ↔
    width v = width t ∧ arcs t a \ arcs v a = S := by
  simp [fiber,width]

end AssociaCells


namespace AssociaCells
open AssociaTrees BinaryTree Finset
open scoped Classical

theorem stretched_outside {o u : BT} {a p : ℕ} {e : Arc} (he : e ∈ arcs o a) :
    stretchArc p (width u-1) e ∉ arcs u p := by
  intro inside
  obtain ⟨l,g,r⟩ := bounds inside
  obtain ⟨_,gap,_⟩ := bounds he
  change p ≤ stretch p (width u-1) e.1 at l
  change stretch p (width u-1) e.2 ≤ p+width u at r
  have := width_pos u
  simp only [stretch] at l r
  split_ifs at l r <;> omega

noncomputable def outerMissing (o : BT) (a p d : ℕ) (S : Finset Arc) :=
  (arcs o a).filter fun e => stretchArc p d e ∈ S

theorem split_fiber {o u : BT} {a k : ℕ} (hk : k < width o) (hu : 2 ≤ width u)
    (S : Finset Arc) (ret : (a+k,a+k+width u) ∉ S) :
    (fiber (plug o k u) a S).card ≤
      (fiber o a (outerMissing o a (a+k) (width u-1) S)).card *
      (fiber u (a+k) (S ∩ arcs u (a+k))).card := by
  classical
  set p := a+k
  set d := width u-1
  let A := fiber o a (outerMissing o a p d S)
  let B := fiber u p (S ∩ arcs u p)
  change _ ≤ A.card * B.card
  rw [← card_product]
  apply le_trans _ (card_image_le (f := fun q : BT × BT => plug q.1 k q.2))
  apply card_le_card
  intro v hv
  obtain ⟨wv,miss⟩ := mem_fiber.mp hv
  have root : (p,p+width u) ∈ arcs (plug o k u) a := by
    rw [plug_arcs o u k a hk]
    exact mem_union_right _ (outer_mem hu)
  have vroot : (p,p+width u) ∈ arcs v a := by
    by_contra h; exact ret (miss ▸ mem_sdiff.mpr ⟨root,h⟩)
  obtain ⟨o',u',wu',ko',wo',eq⟩ := split_of_arc v a p (p+width u) vroot
  have ka : p-a=k := by dsimp [p]; omega
  have wu : width u'=width u := by omega
  have wo : width o'=width o := by rw [plug_width] at wv; omega
  rw [ka] at eq ko'
  refine mem_image.mpr ⟨(o',u'),mem_product.mpr ⟨mem_fiber.mpr ⟨wo,?_⟩,mem_fiber.mpr ⟨wu,?_⟩⟩,eq⟩
  all_goals rw [← eq,plug_arcs o u k a hk,plug_arcs o' u' k a ko',wu] at miss
  · ext e
    simp only [outerMissing,mem_filter,mem_sdiff]
    constructor
    · rintro ⟨h,ha⟩
      refine ⟨h,?_⟩
      rw [← miss]; apply mem_sdiff.mpr
      refine ⟨mem_union_left _ (mem_map.mpr ⟨e,h,rfl⟩),?_⟩
      simp only [mem_union,not_or]
      exact ⟨fun h' => ha (mem_map.mp h' |>.elim fun f ⟨hf,heq⟩ => (stretchArc p d).injective heq ▸ hf),
        by simpa only [wu] using (stretched_outside (u:=u') (p:=p) h)⟩
    · rintro ⟨h,hm⟩
      rw [← miss] at hm
      exact ⟨h,fun he => (mem_sdiff.mp hm).2 (mem_union_left _ (mem_map.mpr ⟨e,he,rfl⟩))⟩
  · ext e
    simp only [mem_inter,mem_sdiff]
    constructor
    · rintro ⟨h,ha⟩
      refine ⟨?_,h⟩
      rw [← miss]; apply mem_sdiff.mpr
      refine ⟨mem_union_right _ h,?_⟩
      rintro hm
      rcases mem_union.mp hm with he|he
      · obtain ⟨f,hf,rfl⟩ := mem_map.mp he
        exact stretched_outside hf h
      · exact ha he
    · rintro ⟨hm,h⟩
      rw [← miss] at hm
      exact ⟨h,fun he => (mem_sdiff.mp hm).2 (mem_union_right _ he)⟩

end AssociaCells


namespace AssociaCells
open AssociaTrees BinaryTree Finset
open scoped Classical

theorem split_active (o u : BT) (a k : ℕ) (hk : k < width o) (S : Finset Arc) :
    (active o a (outerMissing o a (a+k) (width u-1) S)).card +
    (active u (a+k) (S ∩ arcs u (a+k))).card ≤
    (active (plug o k u) a S).card := by
  classical
  let p := a+k
  let emb := stretchArc p (width u-1)
  let A := active o a (outerMissing o a p (width u-1) S)
  let B := active u p (S ∩ arcs u p)
  change A.card+B.card ≤ _
  have dis : Disjoint (A.map emb) B := by
    apply disjoint_left.mpr
    intro e he hb
    obtain ⟨f,hf,rfl⟩ := mem_map.mp he
    have of := (mem_filter.mp (mem_filter.mp hf).1).1
    exact stretched_outside of (mem_inter.mp (mem_filter.mp hb).1).2
  rw [← card_map (f:=emb) (s:=A),← card_union_of_disjoint dis]
  apply card_le_card
  intro e he
  rcases mem_union.mp he with h|h
  · obtain ⟨e,hactive,ee⟩ := mem_map.mp h
    subst ee
    obtain ⟨oe,f,of,touch⟩ := mem_filter.mp hactive
    exact mem_filter.mpr ⟨(mem_filter.mp oe).2,emb f,(mem_filter.mp of).2,touch_outer hk touch⟩
  · obtain ⟨ie,f,if',touch⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨(mem_inter.mp ie).1,f,(mem_inter.mp if').1,touch_inner hk touch⟩

end AssociaCells


namespace AssociaCells
open AssociaTrees BinaryTree Finset
open scoped Classical

theorem fiber_bound_of_uncut
    (uncut : ∀ t a, (fiber t a ((arcs t a).erase (a,a+width t))).card ≤
      4 ^ (active t a ((arcs t a).erase (a,a+width t))).card)
    (t : BT) (a : ℕ) (S : Finset Arc) :
    (fiber t a S).card ≤ 4 ^ (active t a S).card := by
  classical
  by_cases pos : (fiber t a S).Nonempty
  · obtain ⟨v,hv⟩ := pos
    obtain ⟨wv,miss⟩ := mem_fiber.mp hv
    have sub : S ⊆ (arcs t a).erase (a,a+width t) := by
      intro e he
      rw [← miss] at he
      obtain ⟨ht,hn⟩ := mem_sdiff.mp he
      apply mem_erase.mpr
      refine ⟨?_,ht⟩
      rintro rfl
      have h := bounds ht
      dsimp at h
      exact hn (wv ▸ outer_mem (t:=v) (by omega))
    by_cases all : (arcs t a).erase (a,a+width t) ⊆ S
    · rw [Subset.antisymm sub all]; exact uncut _ _
    · obtain ⟨⟨x,y⟩,ht,hs⟩ := Finset.not_subset.mp all
      obtain ⟨proper,ht⟩ := mem_erase.mp ht
      obtain ⟨o,u,wu,hk,wo,pl⟩ := split_of_arc t a x y ht
      have bd := bounds ht
      dsimp at bd
      have ow : width o < width t := by omega
      have uw : width u < width t := by
        by_contra! z
        apply proper
        exact Prod.ext (by dsimp;omega) (by dsimp;omega)
      have xp : a+(x-a)=x := by omega
      have cy : x+width u=y := by omega
      have cut := split_fiber (o:=o) (u:=u) (a:=a) hk (by omega) S (by rwa [xp,cy])
      have O := fiber_bound_of_uncut uncut o a (outerMissing o a (a+(x-a)) (width u-1) S)
      have I := fiber_bound_of_uncut uncut u (a+(x-a)) (S ∩ arcs u (a+(x-a)))
      rw [← pl]
      exact cut.trans ((Nat.mul_le_mul O I).trans (by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (split_active _ _ _ _ hk _)))
  · simp [Finset.not_nonempty_iff_eq_empty.mp pos]
termination_by width t

end AssociaCells


namespace AssociaFan
open OMA.S_mo_511219

/-- The side is present whenever it is an interior diagonal. -/
def Side {n} (T : Tri n) (a b : Fin n) : Prop := IsDiag n (a,b) → (a,b) ∈ T.val

private theorem cross_symm {n} {p q : Fin n × Fin n} (h : Crosses p q) : Crosses q p :=
  h.symm

private theorem diag_if_crossed {n} {p q : Fin n × Fin n} (h : Crosses p q) :
    IsDiag n q := by
  have h₁ := p.1.isLt
  have h₂ := p.2.isLt
  simp only [Crosses, Fin.lt_def] at h
  simp only [IsDiag]
  omega

private theorem no_cross_side {n} {T : Tri n} {e} (he : e ∈ T.val) {a b} (h : Side T a b) :
    ¬Crosses e (a,b) := fun hx => T.property.2.1 e he _ (h (diag_if_crossed hx)) hx

/-- The two outside corners of a longest nonspoke are visible from vertex zero. -/
theorem outside_sides {n} [NeZero n] {T : Tri n} {a b : Fin n}
    (hd : (a,b) ∈ T.val) (mx : ∀ d ∈ T.val, d.1.val ≠ 0 →
      d.2.val - d.1.val ≤ b.val-a.val) : Side T 0 a ∧ Side T 0 b := by
  have loop (v : Fin n) (hv : v=a ∨ v=b) : Side T 0 v := by
    intro diag
    by_contra absent
    obtain ⟨e,he,hx⟩ := T.property.2.2 _ diag absent
    have nc := T.property.2.1 _ hd _ he
    have ab := (T.property.1 _ hd).1
    simp only [Crosses,Fin.lt_def,Fin.val_zero] at hx nc
    have mm := mx e he (by omega)
    rcases hv with rfl | rfl <;> omega
  exact ⟨loop a (Or.inl rfl), loop b (Or.inr rfl)⟩

/-- Flip the diagonal of a quadrilateral bounded by four present polygon sides. -/
theorem flip_at {n} [NeZero n] {T : Tri n} {a j b : Fin n}
    (ha : 0 < a.val) (aj : a < j) (jb : j < b)
    (hd : (a,b) ∈ T.val) (outside : Side T 0 a ∧ Side T 0 b)
    (inside : Side T a j ∧ Side T j b) :
    IsTriangulation n (insert (0,j) (T.val.erase (a,b))) := by
  classical
  have across : Crosses (0,j) (a,b) := Or.inl ⟨by exact ha,aj,jb⟩
  have absent : (0,j) ∉ T.val := fun h => T.property.2.1 _ h _ hd across
  have aj' := aj; have jb' := jb
  change a.val < j.val at aj'
  change j.val < b.val at jb'
  have cross_only {z : Fin n × Fin n} (hz : z ∈ T.val) (hx : Crosses (0,j) z) :
      z = (a,b) := by
    have h₁ := no_cross_side hz outside.1
    have h₂ := no_cross_side hz outside.2
    have h₃ := no_cross_side hz inside.1
    have h₄ := no_cross_side hz inside.2
    simp only [Crosses,Fin.lt_def,Fin.val_zero] at hx h₁ h₂ h₃ h₄
    apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
  constructor
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact diag_if_crossed (cross_symm across)
    · exact T.property.1 _ (Finset.mem_erase.mp hz).2
  constructor
  · intro z hz w hw hx
    rcases Finset.mem_insert.mp hz with rfl | hz <;> rcases Finset.mem_insert.mp hw with rfl | hw
    · rcases hx with h | h <;> exact lt_irrefl _ h.1
    · exact (Finset.mem_erase.mp hw).1 (cross_only (Finset.mem_erase.mp hw).2 hx)
    · exact (Finset.mem_erase.mp hz).1 (cross_only (Finset.mem_erase.mp hz).2 (cross_symm hx))
    · exact T.property.2.1 _ (Finset.mem_erase.mp hz).2 _ (Finset.mem_erase.mp hw).2 hx
  · intro z hdiag hmiss
    let U := insert (0,j) (T.val.erase (a,b))
    have zne : z ≠ (0,j) := fun h => hmiss (h ▸ Finset.mem_insert_self ..)
    have newmem : (0,j) ∈ U := Finset.mem_insert_self .. 
    by_cases removed : z = (a,b)
    · exact ⟨_,newmem,removed ▸ cross_symm across⟩
    have zold : z ∉ T.val := fun hz => hmiss (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨removed,hz⟩))
    obtain ⟨e,he,hx⟩ := T.property.2.2 z hdiag zold
    by_cases isold : e = (a,b)
    swap
    · exact ⟨e,Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨isold,he⟩),hx⟩
    subst e
    by_cases hits : Crosses z (0,j)
    · exact ⟨_,newmem,hits⟩
    have side_conflict (u v : Fin n) (hs : Side T u v) (ne : (u,v) ≠ (a,b)) (hc : Crosses z (u,v)) :
        ∃ e ∈ U, Crosses z e :=
      ⟨(u,v),Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨ne,hs (diag_if_crossed hc)⟩),hc⟩
    have diffz : z.1.val ≠ 0 ∨ z.2.val ≠ j.val := by
      by_contra! h
      exact zne (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
    have quad : Crosses z (0,a) ∨ Crosses z (0,b) ∨ Crosses z (a,j) ∨ Crosses z (j,b) := by
      simp only [Crosses,Fin.lt_def,Fin.val_zero] at hx hits ⊢
      omega
    rcases quad with h|h|h|h
    · exact side_conflict _ _ outside.1 (by intro q; have := congrArg (fun p : Fin n × Fin n => p.1.val) q; simp at this; omega) h
    · exact side_conflict _ _ outside.2 (by intro q; have := congrArg (fun p : Fin n × Fin n => p.1.val) q; simp at this; omega) h
    · exact side_conflict _ _ inside.1 (by simp [jb.ne]) h
    · exact side_conflict _ _ inside.2 (by simp [aj.ne']) h

end AssociaFan


namespace AssociaPurity
open scoped Classical
open OMA.S_mo_511219 Finset

def Side {n : ℕ} (u : Fin n × Fin n) : Prop :=
  u.1.val + 1 = u.2.val ∨ (u.1.val = 0 ∧ u.2.val + 1 = n ∧ u.1 < u.2)

def Present {n : ℕ} (T : Tri n) (a b : Fin n) : Prop :=
  (a,b) ∈ T.val ∨ Side (a,b)

theorem increasing {n : ℕ} {T : Tri n} {a b : Fin n} (h : Present T a b) : a < b := by
  rcases h with h|h
  · have d := (T.prop.1 _ h).1
    change a.val + 2 ≤ b.val at d
    exact Fin.lt_def.mpr (by omega)
  · rcases h with h|h
    · change a.val+1=b.val at h
      exact Fin.lt_def.mpr (by omega)
    · exact h.2.2

theorem compat {n : ℕ} {T : Tri n} {a b c d : Fin n}
    (ab : Present T a b) (cd : Present T c d) :
    ¬ (a<c ∧ c<b ∧ b<d) ∧ ¬ (c<a ∧ a<d ∧ d<b) := by
  rcases ab with ab|ab <;> rcases cd with cd|cd
  · have h := T.prop.2.1 _ ab _ cd
    exact ⟨fun z => h (.inl z), fun z => h (.inr z)⟩
  all_goals
    dsimp [Side] at *
    simp only [Fin.lt_def] at *
    omega

theorem split_point {n : ℕ} (T : Tri n) {a b : Fin n} (ab : Present T a b)
    (gap : a.val+2 ≤ b.val) :
    ∃ p : Fin n, a<p ∧ p<b ∧ Present T a p ∧ Present T p b := by
  classical
  let N := univ.filter (fun p : Fin n => p<b ∧ Present T a p)
  let u : Fin n := ⟨a.val+1,by omega⟩
  have hne : N.Nonempty := ⟨u,mem_filter.mpr ⟨mem_univ _, Fin.lt_def.mpr (by dsimp [u]; omega), Or.inr (Or.inl rfl)⟩⟩
  let p := N.max' hne
  have hp := (mem_filter.mp (N.max'_mem hne)).2
  change p<b ∧ Present T a p at hp
  have pa := increasing hp.2
  refine ⟨p,pa,hp.1,hp.2,?_⟩
  by_contra hnot
  have diag : IsDiag n (p,b) := by
    have hs : ¬ Side (p,b) := fun h => hnot (Or.inr h)
    dsimp [Side] at hs
    dsimp [IsDiag]
    simp only [Fin.lt_def] at *
    omega
  obtain ⟨⟨c,d⟩,hm,hx⟩ := T.prop.2.2 _ diag (fun h => hnot (.inl h))
  have e : Present T c d := .inl hm
  have h₁ := compat ab e
  have h₂ := compat hp.2 e
  have maxed (hc : c = a) (hd : d<b) : d ≤ p := by
    apply N.le_max'
    exact mem_filter.mpr ⟨mem_univ _,hd,hc ▸ e⟩
  simp only [Crosses, Fin.lt_def] at hx
  simp only [Fin.lt_def] at h₁ h₂ hp pa
  by_cases ca : c=a
  · have hcd := increasing e
    by_cases db : d<b
    · have z := maxed ca db
      simp only [Fin.le_def] at z
      omega
    · simp only [Fin.lt_def] at db
      omega
  · have ne : c.val ≠ a.val := fun h => ca (Fin.ext h)
    omega

private def inside {n : ℕ} (a b : Fin n) (e : Fin n × Fin n) : Prop :=
  a ≤ e.1 ∧ e.2 ≤ b

private theorem interval_count {n : ℕ} (T : Tri n) :
    ∀ (a b : Fin n), Present T a b →
    (univ.filter (fun e : Fin n × Fin n => (e ∈ T.val ∨ Side e) ∧
      e.1.val+2 ≤ e.2.val ∧ inside a b e)).card = b.val-a.val-1 := by
  classical
  intro a b ab
  have lt := increasing ab
  by_cases gap : a.val+2 ≤ b.val
  · obtain ⟨p,ap,pb,lp,rp⟩ := split_point T ab gap
    let W (l r : Fin n) := univ.filter (fun e : Fin n × Fin n =>
      (e ∈ T.val ∨ Side e) ∧ e.1.val+2 ≤ e.2.val ∧ inside l r e)
    change (W a b).card = _
    have decomp : W a b = insert (a,b) (W a p ∪ W p b) := by
      apply Finset.ext; rintro ⟨c,d⟩
      dsimp only [W]
      simp only [mem_insert, mem_union, Finset.mem_filter, mem_univ, true_and, Prod.mk.injEq]
      simp only [inside]
      constructor
      · rintro ⟨e,gd,ac,db⟩
        have pe : Present T c d := e
        have z₁ := compat lp pe
        have z₂ := compat rp pe
        simp only [Fin.le_def,Fin.lt_def] at *
        by_cases ca : c = a <;> by_cases bd : d = b
        · exact Or.inl ⟨ca,bd⟩
        all_goals
          right
          by_cases dp : d.val ≤ p.val
          · exact Or.inl ⟨e,gd,ac,dp⟩
          · right; refine ⟨e,gd,?_,db⟩
            apply Fin.le_def.mpr
            first | have ne : d.val ≠ b.val := fun h => bd (Fin.ext h); omega
                  | have ne : c.val ≠ a.val := fun h => ca (Fin.ext h); omega
      · rintro (⟨rfl,rfl⟩|⟨e,gd,ac,dp⟩|⟨e,gd,pc,db⟩)
        · exact ⟨ab,gap,le_rfl,le_rfl⟩
        · exact ⟨e,gd,ac,dp.trans pb.le⟩
        · exact ⟨e,gd,ap.le.trans pc,db⟩
    have dis : Disjoint (W a p) (W p b) := by
      apply disjoint_left.mpr
      rintro ⟨c,d⟩ h k
      simp only [W,mem_filter,mem_univ,true_and,inside,Fin.le_def] at h k
      omega
    have absent : (a,b) ∉ W a p ∪ W p b := by
      simp only [W,mem_union,mem_filter,mem_univ,true_and,inside,Fin.le_def]
      simp only [Fin.lt_def] at ap pb; omega
    rw [decomp,card_insert_of_notMem absent,card_union_of_disjoint dis]
    change (W a p).card + (W p b).card + 1 = _
    rw [show (W a p).card = _ from interval_count T a p lp,
        show (W p b).card = _ from interval_count T p b rp]
    simp only [Fin.lt_def] at ap pb
    omega
  · rw [show (univ.filter _) = (∅ : Finset (Fin n × Fin n)) by
          apply Finset.ext; rintro ⟨c,d⟩; simp only [mem_filter,mem_univ,true_and,notMem_empty,iff_false,inside,Fin.le_def]; omega,
        card_empty]
    omega
termination_by a b _ => b.val-a.val
decreasing_by all_goals simp only [Fin.lt_def] at *; omega

/-- Every maximal noncrossing family of polygon diagonals has the same size. -/
theorem triangulation_card {n : ℕ} (hn : 3 ≤ n) (T : Tri n) :
    T.val.card = n-3 := by
  classical
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨n-1, by omega⟩
  have ab : Present T a b := by
    right; right; refine ⟨rfl, ?_, Fin.lt_def.mpr ?_⟩ <;> dsimp [a,b] <;> omega
  have cnt := interval_count T a b ab
  have same : (univ.filter (fun e : Fin n × Fin n =>
      (e ∈ T.val ∨ Side e) ∧ e.1.val+2 ≤ e.2.val ∧ inside a b e)) =
      insert (a,b) T.val := by
    apply Finset.ext; rintro ⟨c,d⟩
    simp only [mem_filter,mem_univ,true_and,mem_insert,Prod.mk.injEq]
    constructor
    · rintro ⟨h,gap,_⟩
      rcases h with h|h
      · exact Or.inr h
      · left; dsimp [Side] at h
        constructor <;> apply Fin.ext <;> dsimp [a,b] <;> omega
    · rintro (⟨rfl,rfl⟩|h)
      · refine ⟨ab, ?_, le_rfl, le_rfl⟩
        dsimp [a,b]; omega
      · refine ⟨Or.inl h,(T.prop.1 _ h).1,?_,?_⟩ <;>
          apply Fin.le_def.mpr <;> dsimp [a,b] <;> omega
  have hnot : (a,b) ∉ T.val := by
    intro h; have ha := (T.prop.1 _ h).2
    dsimp [a,b] at ha; omega
  rw [same,card_insert_of_notMem hnot] at cnt
  dsimp [a,b] at cnt
  omega

/-- A noncrossing family of the correct cardinality is automatically maximal. -/
theorem triangulation_of_card {n : ℕ} (hn : 3 ≤ n) (S : Finset (Fin n × Fin n))
    (valid : ∀ e ∈ S, IsDiag n e)
    (nc : ∀ d ∈ S, ∀ e ∈ S, ¬Crosses d e)
    (size : S.card = n-3) : IsTriangulation n S := by
  classical
  let ok (A : Finset (Fin n × Fin n)) := S ⊆ A ∧
    (∀ e ∈ A, IsDiag n e) ∧ (∀ d ∈ A, ∀ e ∈ A, ¬Crosses d e)
  let candidates := univ.filter ok
  have init : S ∈ candidates := mem_filter.mpr ⟨mem_univ _,Subset.rfl,valid,nc⟩
  obtain ⟨A,hA,hmax⟩ := candidates.exists_max_image Finset.card ⟨S,init⟩
  obtain ⟨sub,vA,nA⟩ := (Finset.mem_filter.mp hA).2
  have tri : IsTriangulation n A := by
    refine ⟨vA,nA,?_⟩
    intro d hd hnA
    by_contra! bad
    have hnew : insert d A ∈ candidates := by
      refine mem_filter.mpr ⟨mem_univ _,sub.trans (subset_insert _ _),?_,?_⟩
      · simp only [mem_insert,forall_eq_or_imp]; exact ⟨hd,vA⟩
      · intro e he f hf
        rcases mem_insert.mp he with heq|heA
        · subst e
          rcases mem_insert.mp hf with hfq|hfA
          · subst f; simp [Crosses]
          · exact bad f hfA
        · rcases mem_insert.mp hf with hfq|hfA
          · subst f; intro cr
            exact bad e heA (cr.elim Or.inr Or.inl)
          · exact nA e heA f hfA
    have large := hmax _ hnew
    rw [card_insert_of_notMem hnA] at large
    omega
  have pure := triangulation_card hn (⟨A,tri⟩ : Tri n)
  have equal : S = A := eq_of_subset_of_card_le sub (by simpa [size] using pure.le)
  exact equal ▸ tri

end AssociaPurity



namespace AssociaFan
open OMA.S_mo_511219 Finset
open scoped Classical

noncomputable def nonspokes {n : ℕ} (T : Tri n) := T.val.filter fun e => e.1.val ≠ 0

noncomputable def theFan (n : ℕ) [NeZero n] : Tri n :=
  ⟨univ.filter (fun d : Fin n × Fin n => IsDiag n d ∧ d.1.val = 0), by
    constructor
    · exact fun d hd => (mem_filter.mp hd).2.1
    constructor
    · intro d hd e he hx
      have a := (mem_filter.mp hd).2.2
      have b := (mem_filter.mp he).2.2
      simp only [Crosses,Fin.lt_def] at hx
      omega
    · intro d dg hm
      have dp : d.1.val ≠ 0 := fun h => hm (mem_filter.mpr ⟨mem_univ _,dg,h⟩)
      have di := dg.1
      let mid : Fin n := ⟨d.1.val+1,by have := d.2.isLt; omega⟩
      have md : IsDiag n (0,mid) := by
        have := d.2.isLt
        dsimp [IsDiag,mid]
        omega
      refine ⟨(0,mid),mem_filter.mpr ⟨mem_univ _,md,rfl⟩,?_⟩
      right
      simp only [Fin.lt_def,Fin.val_zero]
      dsimp [mid]
      omega⟩

theorem empty_iff_fan {n} [NeZero n] (T : Tri n) : nonspokes T = ∅ ↔ T = theFan n := by
  constructor
  · intro empty
    have all (d) (hd : d ∈ T.val) : d.1.val = 0 := by
      by_contra hn
      have contra : d ∈ nonspokes T := mem_filter.mpr ⟨hd,hn⟩
      simp [empty] at contra
    apply Subtype.ext
    ext d
    constructor
    · intro h
      exact mem_filter.mpr ⟨mem_univ _,T.prop.1 _ h,all _ h⟩
    · intro h
      have ⟨dg,hz⟩ := (mem_filter.mp h).2
      by_contra hm
      obtain ⟨e,he,hc⟩ := T.prop.2.2 _ dg hm
      have ze := all _ he
      simp only [Crosses,Fin.lt_def] at hc
      omega
  · rintro rfl
    apply eq_empty_iff_forall_notMem.mpr
    intro d h
    obtain ⟨hd,hn⟩ := mem_filter.mp h
    exact hn (mem_filter.mp hd).2.2

private theorem present_side {n : ℕ} {T : Tri n} {a b : Fin n}
    (p : AssociaPurity.Present T a b) : Side T a b := by
  intro h
  rcases p with h'|h'
  · exact h'
  rcases h' with h'|h'
  · have hg := h.1
    change a.val + 2 ≤ b.val at hg
    change a.val + 1 = b.val at h'
    omega
  · exact False.elim (h.2 ⟨h'.1,h'.2.1⟩)

/-- A prescribed longest nonspoke is replaced by a spoke. -/
theorem step_at {n : ℕ} [NeZero n] (T : Tri n) {a b : Fin n}
    (hmem : (a,b) ∈ nonspokes T)
    (hm : ∀ e ∈ nonspokes T, e.2.val - e.1.val ≤ b.val-a.val) :
    ∃ (U : Tri n) (j : Fin n), (assoc n).Adj T U ∧
      U.val = insert (0,j) (T.val.erase (a,b)) ∧
      nonspokes U = (nonspokes T).erase (a,b) := by
  classical
  obtain ⟨hab,ha⟩ := mem_filter.mp hmem
  obtain ⟨j,aj,jb,s₁,s₂⟩ := AssociaPurity.split_point T (Or.inl hab) (T.prop.1 _ hab).1
  have hs := outside_sides hab (fun e he hz => hm e (mem_filter.mpr ⟨he,hz⟩))
  let U : Tri n := ⟨_,flip_at (Nat.pos_of_ne_zero ha) aj jb hab hs ⟨present_side s₁,present_side s₂⟩⟩
  have gone : (a,b) ∉ U.val := by
    have a0 : a ≠ 0 := fun he => ha (he ▸ rfl)
    simp [U,a0]
  have neq : T ≠ U := fun e => gone (e ▸ hab)
  have diff : T.val \ U.val = {(a,b)} := by
    ext e
    by_cases eq : e=(a,b)
    · subst e; simp [hab,gone]
    · simp [U,eq]; tauto
  refine ⟨U,j,⟨neq,Or.inl (show (T.val \ U.val).card=1 by rw [diff]; simp)⟩,rfl,?_⟩
  ext e
  simp [nonspokes,U,and_left_comm]
  aesop

/-- A flip from any nonfan deletes exactly one nonspoke and adds exactly one spoke. -/
theorem step {n : ℕ} [NeZero n] (T : Tri n) (h : T ≠ theFan n) :
    ∃ (U : Tri n) (a b j : Fin n), (assoc n).Adj T U ∧
      (a,b) ∈ nonspokes T ∧ U.val = insert (0,j) (T.val.erase (a,b)) ∧
      nonspokes U = (nonspokes T).erase (a,b) := by
  classical
  have ne : (nonspokes T).Nonempty := nonempty_iff_ne_empty.mpr ((empty_iff_fan T).not.mpr h)
  obtain ⟨⟨a,b⟩,hm,hmax⟩ := exists_max_image (nonspokes T)
    (fun e : Fin n × Fin n => e.2.val-e.1.val) ne
  obtain ⟨U,j,adj,val,ns⟩ := step_at T hm hmax
  exact ⟨U,a,b,j,adj,hm,val,ns⟩

end AssociaFan


namespace AssociaFan
open OMA.S_mo_511219 Finset
open scoped Classical

theorem walk_to_fan {n : ℕ} [NeZero n] (T : Tri n) :
    ∃ p : (assoc n).Walk T (theFan n), p.length = (nonspokes T).card := by
  classical
  by_cases eq : T = theFan n
  · subst T
    refine ⟨.nil,?_⟩
    rw [(empty_iff_fan _).mpr rfl]
    rfl
  · obtain ⟨U,a,b,j,adj,hmem,_,hns⟩ := step T eq
    have dec : (nonspokes U).card + 1 = (nonspokes T).card := by
      rw [hns,card_erase_of_mem hmem]
      have pos := card_pos.mpr ⟨_,hmem⟩
      omega
    obtain ⟨p,hp⟩ := walk_to_fan U
    exact ⟨p.cons adj,by simp [hp,dec]⟩
termination_by (nonspokes T).card
decreasing_by omega

theorem adj_diff_one {n : ℕ} (hn : 3 ≤ n) {T U : Tri n} (adj : (assoc n).Adj T U) :
    (T.val \ U.val).card = 1 := by
  rcases adj.2 with h|h
  · exact h
  · exact (Finset.card_sdiff_comm (by rw [AssociaPurity.triangulation_card hn T,AssociaPurity.triangulation_card hn U])).trans h

theorem nonspokes_le_of_adj {n : ℕ} (hn : 3 ≤ n) {T U : Tri n} (adj : (assoc n).Adj T U) :
    (nonspokes T).card ≤ (nonspokes U).card + 1 := by
  have part : nonspokes T ⊆ nonspokes U ∪ (T.val \ U.val) := by
    intro e he
    obtain ⟨hT,hz⟩ := mem_filter.mp he
    by_cases hu : e ∈ U.val
    · exact mem_union_left _ (mem_filter.mpr ⟨hu,hz⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hT,hu⟩)
  exact (card_le_card part).trans ((card_union_le ..).trans_eq (by rw [adj_diff_one hn adj]))

theorem dist_to_fan {n : ℕ} [NeZero n] (hn : 3 ≤ n) (T : Tri n) :
    (assoc n).dist T (theFan n) = (nonspokes T).card := by
  obtain ⟨p,hp⟩ := walk_to_fan T
  apply le_antisymm ((assoc n).dist_le p |>.trans_eq hp)
  have lower {A B : Tri n} (w : (assoc n).Walk A B) :
      (nonspokes A).card ≤ w.length + (nonspokes B).card := by
    induction w with
    | nil => simp
    | cons adj w ih =>
      have h := nonspokes_le_of_adj hn adj
      simp only [SimpleGraph.Walk.length_cons]
      omega
  obtain ⟨w,hw⟩ := (show (assoc n).Reachable T (theFan n) from ⟨p⟩).exists_walk_length_eq_dist
  simpa [hw,(empty_iff_fan _).mpr rfl] using lower w

end AssociaFan


namespace AssociaTrees

/-- Number of internal nodes encountered when always taking the left child. -/
def spine : BinaryTree Unit → ℕ
  | .nil => 0
  | .node _ l _ => spine l + 1

@[simp] theorem spine_nil : spine .nil = 0 := rfl
@[simp] theorem spine_node (v : Unit) (l r : BinaryTree Unit) :
    spine (.node v l r) = spine l+1 := rfl

theorem spine_le_nodes (t : BinaryTree Unit) : spine t ≤ t.numNodes := by
  induction t with
  | nil => simp [BinaryTree.numNodes]
  | node _ l r hl _ => simp only [spine,BinaryTree.numNodes]; omega

end AssociaTrees


namespace AssociaTrees
open OMA.S_mo_511219 AssociaPurity Finset
open scoped Classical

def natPair {n : ℕ} : (Fin n × Fin n) ↪ Arc :=
  ⟨fun p => (p.1.val,p.2.val), fun _ _ h => Prod.ext (Fin.ext (congrArg Prod.fst h))
    (Fin.ext (congrArg Prod.snd h))⟩

private theorem ndiag {n : ℕ} {d e : Fin n × Fin n} (hc : Crosses d e) : IsDiag n e := by
  have := d.1.isLt; have := d.2.isLt
  simp only [Crosses,Fin.lt_def] at hc
  unfold IsDiag; omega

private noncomputable def diagSet {n : ℕ} (t : BT) : Finset (Fin n × Fin n) :=
  univ.filter fun d => IsDiag n d ∧ natPair d ∈ arcs t 0

noncomputable def triOf {n : ℕ} (t : BT) (w : width t + 1 = n) : Tri n :=
  ⟨diagSet t, by
    constructor
    · intro d h; exact (mem_filter.mp h).2.1
    constructor
    · intro d hd e he
      exact no_cross t 0 (mem_filter.mp hd).2.2 (mem_filter.mp he).2.2
    · intro d dg notin
      by_contra! bad
      apply notin
      apply mem_filter.mpr
      refine ⟨mem_univ _,dg,maximal t 0 (natPair d) (by simp [natPair]) ?_ dg.1 ?_⟩
      · have := d.2.isLt; change d.2.val ≤ 0+width t; omega
      · intro e he hc
        obtain ⟨_,gap,hi⟩ := bounds he
        let f : Fin n × Fin n := (⟨e.1,by omega⟩,⟨e.2,by omega⟩)
        have hits : Crosses d f := hc
        exact bad f (mem_filter.mpr ⟨mem_univ _,ndiag hits,he⟩) hits⟩

private theorem tree_fit {n : ℕ} (T : Tri n) (a b : Fin n) (ab : Present T a b) :
    ∃ t : BT, a.val+width t=b.val ∧ ∀ e ∈ arcs t a.val,
      ∃ i j : Fin n, Present T i j ∧ (i.val,j.val)=e := by
  have alt := increasing ab
  change a.val < b.val at alt
  by_cases gap : a.val+2 ≤ b.val
  · obtain ⟨k,ak,kb,ha,hb⟩ := split_point T ab gap
    obtain ⟨l,lw,il⟩ := tree_fit T a k ha
    obtain ⟨r,rw',ir⟩ := tree_fit T k b hb
    refine ⟨.node () l r,by rw [width_node];omega,?_⟩
    intro e he
    simp only [arcs,mem_insert,mem_union] at he
    rcases he with rfl|he|he
    · exact ⟨a,b,ab,Prod.ext rfl (by dsimp;omega)⟩
    · exact il _ he
    · rw [lw] at he; exact ir _ he
  · exact ⟨.nil,by simp;omega,by simp [arcs]⟩
termination_by b.val-a.val
decreasing_by all_goals simp only [Fin.lt_def] at *; omega

theorem surj_triOf {n : ℕ} (hn : 3 ≤ n) (T : Tri n) :
    ∃ (t : BT) (w : width t + 1 = n), triOf t w = T := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨n-1,by omega⟩
  have ab : Present T a b := Or.inr (Or.inr ⟨rfl,by dsimp [b];omega,by change 0<n-1;omega⟩)
  obtain ⟨t,hw,fit⟩ := tree_fit T a b ab
  dsimp [a,b] at hw
  have w : width t+1=n := by omega
  refine ⟨t,w,Subtype.ext ?_⟩
  have sub : (triOf t w).val ⊆ T.val := by
    intro d h
    obtain ⟨dg,hm⟩ := (mem_filter.mp h).2
    obtain ⟨i,j,p,hij⟩ := fit _ hm
    have eq : (i,j) = d := natPair.injective hij
    rcases p with p|p
    · exact eq ▸ p
    · have bad : IsDiag n (i,j) := eq ▸ dg
      rcases p with p|p
      · have bd := bad.1
        change i.val+2 ≤ j.val at bd
        change i.val+1 = j.val at p
        omega
      · exact False.elim (bad.2 ⟨p.1,p.2.1⟩)
  apply eq_of_subset_of_card_le sub
  rw [triangulation_card hn T,triangulation_card hn (triOf t w)]

theorem inj_triOf {n} {s t : BT} (hs : width s+1=n) (ht : width t+1=n)
    (eq : triOf s hs = triOf t ht) : s=t := by
  apply unique s t 0 (by omega)
  intro e he f hf hc
  have be := bounds he; have bf := bounds hf
  let E : Fin n × Fin n := (⟨e.1,by omega⟩,⟨e.2,by omega⟩)
  let F : Fin n × Fin n := (⟨f.1,by omega⟩,⟨f.2,by omega⟩)
  have hits : Crosses E F := hc
  have HE : E ∈ (triOf s hs).val := mem_filter.mpr ⟨mem_univ _,ndiag hits.symm,he⟩
  have HF : F ∈ (triOf t ht).val := mem_filter.mpr ⟨mem_univ _,ndiag hits,hf⟩
  rw [eq] at HE
  exact (triOf t ht).prop.2.1 _ HE _ HF hits

/-- The binary-tree encoding of the exact registered triangulations. -/
noncomputable def equivTri {n : ℕ} (hn : 3 ≤ n) :
    {t : BT // t.numNodes = n-2} ≃ Tri n :=
  Equiv.ofBijective (fun u => triOf u.val (by dsimp [width];have := u.prop;omega)) (by
    constructor
    · intro s t h; exact Subtype.ext (inj_triOf _ _ h)
    · intro T
      obtain ⟨t,w,h⟩ := surj_triOf hn T
      exact ⟨⟨t,by unfold width at w;omega⟩,h⟩)

end AssociaTrees


namespace AssociaCells
open AssociaTrees BinaryTree Finset OMA.S_mo_511219
open scoped Classical

private def face (a p b : ℕ) : Finset Arc := {(a,b),(a,p),(p,b)}

private theorem triangleEndpointBounds {a p b : ℕ} (ap : a<p) (pb : p<b) {e : Arc}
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
    · have bd := triangleEndpointBounds (a:=a) (p:=a+width l) (b:=a+width l+width r)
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

namespace AssocPivot
open OMA.S_mo_511219 Finset

theorem cross_symm {n} {d e : Fin n × Fin n} (h : Crosses d e) : Crosses e d := h.symm

private theorem cross_irrefl {n} (d : Fin n × Fin n) : ¬ Crosses d d := by
  rintro (h|h) <;> exact (lt_irrefl _ h.1)

/-- Every noncrossing collection of diagonals extends to a maximal one. -/
theorem extend {n : ℕ} (A : Finset (Fin n × Fin n))
    (valid : ∀ d ∈ A, IsDiag n d)
    (nc : ∀ d ∈ A, ∀ e ∈ A, ¬ Crosses d e) :
    ∃ U : Tri n, A ⊆ U.val := by
  classical
  let good (S : Finset (Fin n × Fin n)) := A ⊆ S ∧ (∀ d ∈ S, IsDiag n d) ∧
    ∀ d ∈ S, ∀ e ∈ S, ¬ Crosses d e
  let choices := univ.filter good
  have hm {S} : S ∈ choices ↔ good S := by simp [choices]
  obtain ⟨S,hS,best⟩ := choices.exists_max_image Finset.card ⟨A,hm.mpr ⟨Subset.rfl,valid,nc⟩⟩
  obtain ⟨sub,ok,noncross⟩ := hm.mp hS
  refine ⟨⟨S,ok,noncross,?_⟩,sub⟩
  intro d hd missing
  by_contra! h
  have enlarged : good (insert d S) := by
    refine ⟨sub.trans (subset_insert _ _),?_,?_⟩
    · intro e he
      rcases mem_insert.mp he with rfl | mem
      · exact hd
      · exact ok _ mem
    · intro e he f hf
      rcases mem_insert.mp he with heq | heS <;> rcases mem_insert.mp hf with hfq | hfS
      all_goals try subst e
      all_goals try subst f
      · exact cross_irrefl _
      · exact h _ hfS
      · exact fun z => h _ heS (cross_symm z)
      · exact noncross _ heS _ hfS
  have bound := best _ (hm.mpr enlarged)
  rw [card_insert_of_notMem missing] at bound
  omega

/-- A diagonal crossing exactly one member of a triangulation can replace it,
once the common cardinality of triangulations has been established. -/
theorem exchange {n : ℕ} (U : Tri n) (a b : Fin n × Fin n)
    (pure : ∀ V : Tri n, V.val.card = U.val.card)
    (ha : a ∈ U.val) (hb : IsDiag n b) (cross : Crosses b a)
    (only : ∀ c ∈ U.val, Crosses b c → c = a) :
    ∃ V : Tri n, V.val = insert b (U.val.erase a) := by
  classical
  have notin : b ∉ U.val := fun h => U.property.2.1 _ h _ ha cross
  let S := insert b (U.val.erase a)
  obtain ⟨V,hV⟩ := extend S (by
    intro c hc
    rcases mem_insert.mp hc with rfl | hc
    · exact hb
    · exact U.property.1 _ (mem_of_mem_erase hc)) (by
    intro d hd e he
    rcases mem_insert.mp hd with hdq | hdS <;> rcases mem_insert.mp he with heq | heS
    all_goals try subst d
    all_goals try subst e
    · exact cross_irrefl _
    · exact fun z => (mem_erase.mp heS).1 (only _ (mem_of_mem_erase heS) z)
    · exact fun z => (mem_erase.mp hdS).1 (only _ (mem_of_mem_erase hdS) (cross_symm z))
    · exact U.property.2.1 _ (mem_of_mem_erase hdS) _ (mem_of_mem_erase heS))
  have eq : S.card = U.val.card := by
    simp [S, notin, card_erase_of_mem ha, Nat.sub_add_cancel (card_pos.mpr ⟨_,ha⟩)]
  exact ⟨V, (Finset.eq_of_subset_of_card_le hV (by rw [pure V,eq])).symm⟩

end AssocPivot

namespace AssocPivot
open OMA.S_mo_511219

/-- Inserting a spoke by a single exchange can only remove a diagonal between
two vertices that were already joined to its center. Perimeter edges are implicit. -/
theorem pivot_endpoints {n : ℕ} [NeZero n] (U V : Tri n) (a b c : Fin n)
    (old : (a,b) ∈ U.val) (new : (0,c) ∈ V.val) (fresh : (0,c) ∉ U.val)
    (keep : ∀ d ∈ U.val, d ≠ (a,b) → d ∈ V.val) :
    (0 < a ∧ a < c ∧ c < b) ∧
    (IsDiag n (0,a) → (0,a) ∈ U.val) ∧ (IsDiag n (0,b) → (0,b) ∈ U.val) := by
  obtain ⟨w,hw,hcross⟩ := U.property.2.2 _ (V.property.1 _ new) fresh
  have hw' : w = (a,b) := by
    by_contra neq
    exact V.property.2.1 _ new _ (keep _ hw neq) hcross
  subst w
  have inside : 0 < a ∧ a < c ∧ c < b := by
    rcases hcross with h | h
    · exact h
    · exact (Fin.not_lt_zero _ h.1).elim
  refine ⟨inside, ?_, ?_⟩
  · intro valid
    by_contra absent
    obtain ⟨⟨i,j⟩,hm,hc⟩ := U.property.2.2 _ valid absent
    have between : 0 < i ∧ i < a ∧ a < j := by
      rcases hc with h|h
      · exact h
      · exact (Fin.not_lt_zero _ h.1).elim
    have neq : (i,j) ≠ (a,b) := fun z => (ne_of_lt between.2.1) (congrArg Prod.fst z)
    have no := V.property.2.1 _ new _ (keep _ hm neq)
    have le : j ≤ c := by
      by_contra! h
      exact no (Or.inl ⟨between.1, lt_trans between.2.1 inside.2.1, h⟩)
    exact U.property.2.1 _ hm _ old (Or.inl ⟨between.2.1,between.2.2,lt_of_le_of_lt le inside.2.2⟩)
  · intro valid
    by_contra absent
    obtain ⟨⟨i,j⟩,hm,hc⟩ := U.property.2.2 _ valid absent
    have between : 0 < i ∧ i < b ∧ b < j := by
      rcases hc with h|h
      · exact h
      · exact (Fin.not_lt_zero _ h.1).elim
    have neq : (i,j) ≠ (a,b) := fun z => (ne_of_gt between.2.2) (congrArg Prod.snd z)
    have no := V.property.2.1 _ new _ (keep _ hm neq)
    have le : c ≤ i := by
      by_contra! h
      exact no (Or.inl ⟨between.1,h, lt_trans inside.2.2 between.2.2⟩)
    exact U.property.2.1 _ old _ hm (Or.inl ⟨lt_of_lt_of_le inside.2.1 le,between.2.1,between.2.2⟩)

end AssocPivot

namespace AssocPivot
open OMA.S_mo_511219 Finset

def incident {n} (j : Fin n) (d : Fin n × Fin n) : Prop := d.1 = j ∨ d.2 = j

instance {n} (j : Fin n) (d : Fin n × Fin n) : Decidable (incident j d) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- All registered diagonals which meet the open ear cut must have endpoint j. -/
theorem crosses_ear_iff {n : ℕ} (j l r : Fin n) (left : l.val+1 = j.val)
    (right : j.val+1 = r.val) (d : Fin n × Fin n) (valid : IsDiag n d) :
    Crosses (l,r) d ↔ incident j d := by
  rcases d with ⟨a,b⟩
  change a.val + 2 ≤ b.val ∧ _ at valid
  change (l.val < a.val ∧ a.val < r.val ∧ r.val < b.val ∨
    a.val < l.val ∧ l.val < b.val ∧ b.val < r.val) ↔ a = j ∨ b = j
  simp only [Fin.ext_iff]
  omega

theorem ear_mem_iff {n} (U : Tri n) (j l r : Fin n)
    (left : l.val+1 = j.val) (right : j.val+1 = r.val) (valid : IsDiag n (l,r)) :
    (l,r) ∈ U.val ↔ ∀ d ∈ U.val, ¬ incident j d := by
  constructor
  · intro hm d hd inc
    exact U.property.2.1 _ hm _ hd ((crosses_ear_iff j l r left right d (U.property.1 _ hd)).mpr inc)
  · intro empty
    by_contra absent
    obtain ⟨d,hd,h⟩ := U.property.2.2 _ valid absent
    exact empty _ hd ((crosses_ear_iff j l r left right d (U.property.1 _ hd)).mp h)

theorem unique_incident_flip {n} (U : Tri n) (j l r : Fin n)
    (left : l.val+1 = j.val) (right : j.val+1 = r.val) (valid : IsDiag n (l,r))
    (pure : ∀ V : Tri n, V.val.card = U.val.card)
    (d : Fin n × Fin n) (hd : d ∈ U.val) (hit : incident j d)
    (unique : ∀ e ∈ U.val, incident j e → e = d) :
    ∃ V : Tri n, V.val = insert (l,r) (U.val.erase d) := by
  apply exchange U d (l,r) pure hd valid
  · exact (crosses_ear_iff j l r left right d (U.property.1 _ hd)).mpr hit
  · intro e he cross
    exact unique e he ((crosses_ear_iff j l r left right e (U.property.1 _ he)).mp cross)

/-- Before the central spoke is present, growing another spoke cannot remove
any diagonal at j, provided j is an interior vertex of the fan's index range. -/
theorem spoke_exchange_preserves {n} [NeZero n] (U V : Tri n) (j c a b : Fin n)
    (valid : IsDiag n (0,j)) (absent : (0,j) ∉ U.val)
    (dropped : (a,b) ∈ U.val) (fresh : (0,c) ∉ U.val)
    (eq : V.val = insert (0,c) (U.val.erase (a,b))) (other : c ≠ j) :
    V.val.filter (incident j) = U.val.filter (incident j) := by
  have keep : ∀ d ∈ U.val, d ≠ (a,b) → d ∈ V.val := by
    intro d hd h
    rw [eq]; exact mem_insert_of_mem (mem_erase.mpr ⟨h,hd⟩)
  obtain ⟨_,pa,pb⟩ := pivot_endpoints U V a b c dropped (by simp [eq]) fresh keep
  have ja : a ≠ j := by rintro rfl; exact absent (pa valid)
  have jb : b ≠ j := by rintro rfl; exact absent (pb valid)
  have zj : (0:Fin n) ≠ j := by
    intro h
    have := valid.1
    simp [←h] at this
  ext d
  simp only [mem_filter]
  constructor
  · rintro ⟨hd,h⟩
    rw [eq,mem_insert] at hd
    rcases hd with rfl|hd
    · exact False.elim (h.elim zj other)
    · exact ⟨mem_of_mem_erase hd,h⟩
  · rintro ⟨hd,h⟩
    refine ⟨keep _ hd ?_,h⟩
    rintro rfl
    exact h.elim ja jb

end AssocPivot

namespace AssocPivot
open OMA.S_mo_511219 Finset AssociaFan

theorem edge_exchange {n} (hn : 3 ≤ n) {U V : Tri n} (adj : (assoc n).Adj U V) :
    ∃ p ∈ U.val, ∃ q ∉ U.val, V.val = insert q (U.val.erase p) := by
  classical
  have card : U.val.card = V.val.card := by rw [AssociaPurity.triangulation_card hn U,AssociaPurity.triangulation_card hn V]
  have eq := Finset.card_sdiff_comm card
  have ord : (U.val \ V.val).card = 1 := by
    rcases (SimpleGraph.fromRel_adj _ _ _).mp adj with ⟨_,h|h⟩
    · exact h
    · exact eq.trans h
  obtain ⟨p,hp⟩ := Finset.card_eq_one.mp ord
  obtain ⟨q,hq⟩ := Finset.card_eq_one.mp (eq.symm.trans ord)
  have pp : p ∈ U.val ∧ p ∉ V.val := mem_sdiff.mp (hp ▸ mem_singleton_self p)
  have qq : q ∈ V.val ∧ q ∉ U.val := mem_sdiff.mp (hq ▸ mem_singleton_self q)
  refine ⟨p,pp.1,q,qq.2,?_⟩
  ext z
  by_cases zp : z=p
  · subst z; simp [pp.2,show p ≠ q from fun e => qq.2 (e ▸ pp.1)]
  by_cases zq : z=q
  · subst z; simp [qq.1]
  have hz : z ∈ V.val ↔ z ∈ U.val := by
    constructor
    · intro h
      by_contra neg
      exact zq (mem_singleton.mp (hq ▸ mem_sdiff.mpr ⟨h,neg⟩))
    · intro h
      by_contra neg
      exact zp (mem_singleton.mp (hp ▸ mem_sdiff.mpr ⟨h,neg⟩))
  simp [zp,zq,hz]

theorem filter_exchange {α} [DecidableEq α] (S : Finset α) {p q : α}
    (hp : p ∈ S) (hq : q ∉ S) (P : α → Prop) [DecidablePred P] :
    ((insert q (S.erase p)).filter P).card + (if P p then 1 else 0) =
      (S.filter P).card + (if P q then 1 else 0) := by
  have fresh : q ∉ (S.erase p).filter P := fun h => hq (mem_of_mem_erase (mem_filter.mp h).1)
  have old : P p → p ∈ S.filter P := fun h => mem_filter.mpr ⟨hp,h⟩
  rw [filter_insert,filter_erase]
  have positive : P p → 0 < (S.filter P).card := fun h => card_pos.mpr ⟨p,old h⟩
  by_cases a : P p <;> by_cases b : P q <;> simp [a,b,hq,hp] <;> have := positive a <;> omega

noncomputable def rebate {n} [NeZero n] (j : Fin n) (U : Tri n) : ℕ :=
  if (0,j) ∈ U.val then 0 else 2 - (U.val.filter (incident j)).card

noncomputable def level {n} [NeZero n] (j : Fin n) (U : Tri n) : ℤ :=
  ((nonspokes U).card : ℤ) + 1 - rebate j U

theorem level_edge {n} [NeZero n] (hn : 3 ≤ n) (j : Fin n) (vj : IsDiag n (0,j))
    {U V : Tri n} (adj : (assoc n).Adj U V) : level j U ≤ level j V + 1 := by
  classical
  obtain ⟨⟨a,b⟩,old,⟨z,c⟩,fresh,ex⟩ := edge_exchange hn adj
  have cnt (P : (Fin n × Fin n) → Prop) [DecidablePred P] :
      (V.val.filter P).card + (if P (a,b) then 1 else 0) =
      (U.val.filter P).card + (if P (z,c) then 1 else 0) := by
    rw [ex]; exact filter_exchange _ old fresh P
  have count := cnt (fun e => e.1.val ≠ 0)
  change (nonspokes V).card + (if a.val ≠ 0 then 1 else 0) =
      (nonspokes U).card + (if z.val ≠ 0 then 1 else 0) at count
  have bound (X : Tri n) : rebate j X ≤ 2 := by unfold rebate; split <;> omega
  have boundV := bound V
  unfold level
  by_cases hz : z = 0
  · subst z
    simp at count
    have qmem : (0,c) ∈ V.val := by simp [ex]
    by_cases same : c = j
    · subst c
      have zero : rebate j V = 0 := by simp [rebate,qmem]
      split_ifs at count <;> omega
    · by_cases mem : (0,j) ∈ U.val
      · have neq : (0,j) ≠ (a,b) := by
          obtain ⟨h,-⟩ := pivot_endpoints U V a b c old qmem fresh (by
            intro e he ne; rw [ex]; exact mem_insert_of_mem (mem_erase.mpr ⟨ne,he⟩))
          exact fun e => (ne_of_gt h.1) (congrArg Prod.fst e).symm
        have inV : (0,j) ∈ V.val := by rw [ex]; exact mem_insert_of_mem (mem_erase.mpr ⟨neq,mem⟩)
        simp only [rebate,mem,inV,if_true,Nat.cast_zero,sub_zero]
        split_ifs at count <;> omega
      · have sameCount := spoke_exchange_preserves U V j c a b vj mem old fresh ex same
        have notV : (0,j) ∉ V.val := by simp [ex,mem,Ne.symm same]
        have sameR : rebate j V = rebate j U := by simp [rebate,notV,mem,sameCount]
        split_ifs at count <;> omega
  · have hz0 : z.val ≠ 0 := by simpa using hz
    by_cases ha : a = 0
    · simp [ha,hz0] at count
      omega
    · have ha0 : a.val ≠ 0 := by simpa using ha
      simp [ha0,hz0] at count
      have notp : (0,j) ≠ (a,b) := fun e => ha (congrArg Prod.fst e).symm
      have notq : (0,j) ≠ (z,c) := fun e => hz (congrArg Prod.fst e).symm
      have fixed : (0,j) ∈ V.val ↔ (0,j) ∈ U.val := by simp [ex,notp,notq]
      by_cases center : (0,j) ∈ U.val
      · have mem := fixed.mpr center
        simp [rebate,center,mem,count]
      · have mem : (0,j) ∉ V.val := fun h => center (fixed.mp h)
        have inc := cnt (incident j)
        simp only [rebate,center,mem,if_false]
        split_ifs at inc <;> omega

end AssocPivot

namespace AssociaSparse
open OMA.S_mo_511219 Finset

def Exchangeable (n : ℕ) : Prop := ∀ (U : Tri n) (a : Fin n × Fin n), a ∈ U.val →
    ∃ (V : Tri n) (b : Fin n × Fin n), Crosses a b ∧ V.val = insert b (U.val.erase a)

theorem missed_le_length {n} (hn : 3 ≤ n) (T : Tri n) {A B : Tri n}
    (p : (assoc n).Walk A B) : (T.val \ B.val).card ≤ (T.val \ A.val).card + p.length := by
  induction p with
  | nil => simp
  | @cons u v w uv p ih =>
    have sub : T.val \ v.val ⊆ T.val \ u.val ∪ (u.val \ v.val) := by
      intro x hx
      by_cases h : x ∈ u.val
      · exact mem_union_right _ (mem_sdiff.mpr ⟨h,(mem_sdiff.mp hx).2⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,h⟩)
    have bound := (card_le_card sub).trans (card_union_le ..)
    rw [AssociaFan.adj_diff_one hn uv] at bound
    simp only [SimpleGraph.Walk.length_cons]
    omega

theorem prescribe_missing {n} (flips : Exchangeable n) (T : Tri n)
    (S : Finset (Fin n × Fin n)) (sub : S ⊆ T.val) :
    ∃ U : Tri n, ∃ w : (assoc n).Walk T U, w.length = S.card ∧ T.val \ U.val = S := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨T,.nil,rfl,sdiff_self⟩
  | @insert a S fresh ih =>
    obtain ⟨U,w,hw,hS⟩ := ih (fun b hb => sub (mem_insert_of_mem hb))
    have ha : a ∈ T.val := sub (mem_insert_self _ _)
    have present : a ∈ U.val := by
      by_contra no
      exact fresh (hS ▸ mem_sdiff.mpr ⟨ha,no⟩)
    obtain ⟨V,b,hcross,hnew⟩ := flips U a present
    have notT : b ∉ T.val := fun h => T.property.2.1 _ ha _ h hcross
    have notU : b ∉ U.val := fun h => U.property.2.1 _ present _ h hcross
    have adj : (assoc n).Adj U V := by
      constructor
      · intro same
        have hb : b ∈ V.val := by simp [hnew]
        exact notU (same ▸ hb)
      · right
        have dif : V.val \ U.val = {b} := by
          ext z
          simp only [hnew,mem_sdiff,mem_insert,mem_erase,mem_singleton]
          grind
        simp [dif]
    refine ⟨V,w.concat adj,by simp [hw,card_insert_of_notMem fresh],?_⟩
    rw [←hS,hnew]
    ext z
    simp only [mem_sdiff,mem_insert,mem_erase]
    grind

theorem all_shell_lower {n} (hn : 3 ≤ n) (flips : Exchangeable n) (T : Tri n) (k : ℕ) :
    (n-3).choose k ≤ s n T k := by
  classical
  let D := T.val.powersetCard k
  let pick (S : ↥D) := (prescribe_missing flips T S.val (mem_powersetCard.mp S.property).1).choose
  have chosen (S : ↥D) : ∃ w : (assoc n).Walk T (pick S),
      w.length = S.val.card ∧ T.val \ (pick S).val = S.val :=
    (prescribe_missing flips T S.val (mem_powersetCard.mp S.property).1).choose_spec
  let X := {U : Tri n | (assoc n).Reachable T U ∧ (assoc n).dist T U=k}
  have belongs (S : ↥D) : pick S ∈ X := by
    obtain ⟨w,hw,he⟩ := chosen S
    have reach : (assoc n).Reachable T (pick S) := ⟨w⟩
    obtain ⟨p,hp⟩ := reach.exists_walk_length_eq_dist
    have lo := missed_le_length hn T p
    have lower : S.val.card ≤ (assoc n).dist T (pick S) := by simpa [he,hp] using lo
    have up := (assoc n).dist_le w
    exact ⟨reach, (le_antisymm (up.trans_eq hw) lower).trans (mem_powersetCard.mp S.property).2⟩
  let f : ↥D → X := fun S => ⟨pick S,belongs S⟩
  have inj : Function.Injective f := by
    intro A B eq
    have h : pick A = pick B := congrArg Subtype.val eq
    exact Subtype.ext ((chosen A).choose_spec.2.symm.trans
      ((congrArg (fun u : Tri n => T.val \ u.val) h).trans (chosen B).choose_spec.2))
  let : Finite (Tri n) := inferInstanceAs (Finite {u : Finset (Fin n × Fin n) // IsTriangulation n u})
  have num := Nat.card_le_card_of_injective f inj
  have dom : Nat.card ↥D = (n-3).choose k := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe,Finset.card_powersetCard, AssociaPurity.triangulation_card hn T]
  rw [dom] at num
  exact num
end AssociaSparse


namespace AssociaPartner
open OMA.S_mo_511219 AssociaPurity AssociaFan AssocPivot Finset
open scoped Classical

theorem parent_triangle {n} (T : Tri n) {l r a b : Fin n}
    (ear : (l,r) ∈ T.val) (ab : Present T a b) (al : a ≤ l) (rb : r ≤ b)
    (diff : (a,b) ≠ (l,r)) :
    (∃ x<l, Present T x l ∧ Present T x r) ∨ (∃ x, r<x ∧ Present T l x ∧ Present T r x) := by
  have gap := (T.prop.1 _ ear).1
  change l.val+2 ≤ r.val at gap
  obtain ⟨p,ap,pb,lp,rp⟩ := split_point T ab (by
    simp only [Fin.le_def] at al rb;omega)
  by_cases left : p≤l
  · by_cases eq : (p,b)=(l,r)
    · have ⟨hp,hb⟩ := Prod.mk.inj eq
      subst p;subst b;exact Or.inl ⟨a,ap,lp,ab⟩
    · exact parent_triangle T ear rp left rb eq
  by_cases right : r≤p
  · by_cases eq : (a,p)=(l,r)
    · have ⟨ha,hp⟩ := Prod.mk.inj eq
      subst a;subst p;exact Or.inr ⟨b,pb,ab,rp⟩
    · exact parent_triangle T ear lp al right eq
  have c1 := compat lp (.inl ear)
  have c2 := compat rp (.inl ear)
  apply False.elim
  apply diff
  apply Prod.ext <;> dsimp <;> apply le_antisymm <;> grind
termination_by b.val-a.val
decreasing_by all_goals simp only [Fin.lt_def,Fin.le_def] at *;omega

private theorem noCross {n} {T : Tri n} {z : Fin n × Fin n} (hz : z ∈ T.val) {a b}
    (p : Present T a b) : ¬Crosses z (a,b) := by
  rcases z with ⟨x,y⟩
  have h := compat (.inl hz) p
  exact fun c => c.elim h.1 h.2

private theorem same_incident {n} {j : Fin n} {d f : Fin n × Fin n}
    (_hd : IsDiag n d) (_hf : IsDiag n f) (i : incident j d) (k : incident j f) : ¬Crosses d f := by
  dsimp [IsDiag,incident,Crosses] at *
  simp only [Fin.ext_iff, Fin.lt_def] at *
  omega

def partnerRel {n} (l r : Fin n) (U V : Tri n) (d : Fin n × Fin n) : Prop :=
  V.val = insert d (U.val.erase (l,r))

theorem exists_partner {n} [NeZero n] (hn : 3 ≤ n) (T : Tri n) (j l r : Fin n)
    (hl : l.val+1=j.val) (hr : j.val+1=r.val) (sp : IsDiag n (0,j)) (ear : (l,r) ∈ T.val) :
    ∃ d : Fin n × Fin n, incident j d ∧ IsDiag n d ∧ ∃ V : Tri n, partnerRel l r T V d := by
  let last : Fin n := ⟨n-1,by omega⟩
  have ab : Present T 0 last := Or.inr (Or.inr ⟨rfl,by dsimp [last];omega,by change 0 < n-1;omega⟩)
  have jpos : 2≤j.val := sp.1
  have diff : ((0:Fin n),last)≠(l,r) := by
    intro h
    have he := congrArg (fun d : Fin n × Fin n => d.1.val) h
    change 0=l.val at he;omega
  have h := parent_triangle T ear ab (Fin.zero_le _) (by change r.val ≤ n-1;omega) diff
  have pure (V : Tri n) : V.val.card=T.val.card := by rw [triangulation_card hn T,triangulation_card hn V]
  rcases h with ⟨x,hx,hxl,hxr⟩|⟨x,hx,hlx,hrx⟩
  · let d := (x,j)
    have valid : IsDiag n d := by
      change x.val+2 ≤ j.val ∧ ¬(x.val=0 ∧ j.val+1=n)
      have := r.isLt
      change x.val<l.val at hx
      omega
    have inc : incident j d := Or.inr rfl
    refine ⟨d,inc,valid,exchange _ _ _ pure ear valid ((crosses_ear_iff _ _ _ hl hr _ valid).mpr inc).symm ?_⟩
    intro z hz hit
    have h₁ := noCross hz hxl
    have h₂ := noCross hz hxr
    have h₃ := T.prop.2.1 _ hz _ ear
    have e := (T.prop.1 _ hz).1
    change Crosses (x,j) z at hit
    simp only [Crosses,Fin.lt_def] at h₁ h₂ h₃ hit
    change x.val<l.val at hx
    apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
  · let d := (j,x)
    have valid : IsDiag n d := by
      change j.val+2 ≤ x.val ∧ ¬(j.val=0 ∧ x.val+1=n)
      change r.val<x.val at hx
      omega
    have inc : incident j d := Or.inl rfl
    refine ⟨d,inc,valid,exchange _ _ _ pure ear valid ((crosses_ear_iff _ _ _ hl hr _ valid).mpr inc).symm ?_⟩
    intro z hz hit
    have h₁ := noCross hz hlx
    have h₂ := noCross hz hrx
    have h₃ := T.prop.2.1 _ hz _ ear
    have e := (T.prop.1 _ hz).1
    change Crosses (j,x) z at hit
    simp only [Crosses,Fin.lt_def] at h₁ h₂ h₃ hit
    change r.val<x.val at hx
    apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega

private theorem unique_partner {n} {j l r : Fin n} (T V W : Tri n)
    {d f : Fin n × Fin n} (inc : incident j d) (inc' : incident j f)
    (rel : partnerRel l r T V d) (rel' : partnerRel l r T W f)
    (fresh : d ∉ T.val) : d=f ∧ V=W := by
  have dV : d ∈ V.val := rel ▸ mem_insert_self ..
  have fW : f ∈ W.val := rel' ▸ mem_insert_self ..
  have dW : d ∈ W.val := by
    by_contra miss
    obtain ⟨z,hz,hc⟩ := W.prop.2.2 d (V.prop.1 _ dV) miss
    rw [show W.val=_ from rel'] at hz
    rcases mem_insert.mp hz with rfl|hz
    · exact same_incident (V.prop.1 _ dV) (W.prop.1 _ fW) inc inc' hc
    · exact V.prop.2.1 d dV _ (rel ▸ mem_insert_of_mem hz) hc
  rw [show W.val=_ from rel'] at dW
  have eq : d=f := (mem_insert.mp dW).resolve_right (fun h => fresh (mem_of_mem_erase h))
  exact ⟨eq,Subtype.ext (rel.trans (eq ▸ rel'.symm))⟩

private theorem undo_swap {α : Type*} [DecidableEq α] (S : Finset α) {a b : α}
    (ha : a ∈ S) (hb : b ∉ S) : insert a ((insert b (S.erase a)).erase b) = S := by
  have no : b ∉ S.erase a := fun h => hb (mem_of_mem_erase h)
  rw [erase_insert no,insert_erase ha]

def unmarkedEar {n} [NeZero n] (j l r : Fin n) (T : Tri n) : Prop :=
  (l,r) ∈ T.val ∧ ¬∃ V : Tri n, partnerRel l r T V (0,j)

def oblique {n} [NeZero n] (j : Fin n) (U : Tri n) : Prop :=
  (0,j) ∉ U.val ∧ (U.val.filter (incident j)).card = 1

private theorem after_pair {n} [NeZero n] {T V : Tri n} {j l r : Fin n}
    (hl : l.val+1=j.val) (hr : j.val+1=r.val) (sp : IsDiag n (0,j))
    (dg : IsDiag n (l,r)) (ear : (l,r) ∈ T.val) {d : Fin n × Fin n}
    (inc : incident j d) (rel : partnerRel l r T V d) (neq : d ≠ (0,j)) :
    oblique j V ∧ (nonspokes T).card = (nonspokes V).card := by
  have none := (ear_mem_iff T j l r hl hr dg).mp ear
  have fresh : d ∉ T.val := fun hm => none d hm inc
  have only : V.val.filter (incident j) = {d} := by
    ext x
    rw [show V.val = _ from rel,mem_filter,mem_insert,mem_singleton]
    constructor
    · rintro ⟨hx,hinc⟩
      exact hx.resolve_right (fun he => none x (mem_of_mem_erase he) hinc)
    · rintro rfl; exact ⟨Or.inl rfl,inc⟩
  have noSp : (0,j) ∉ V.val := fun h => neq ((mem_singleton.mp
    (show (0,j) ∈ ({d} : Finset _) from only ▸ mem_filter.mpr ⟨h,Or.inr rfl⟩)).symm)
  have jpos : 2 ≤ j.val := sp.1
  have lpos : l.val ≠ 0 := by omega
  have dpos : d.1.val ≠ 0 := by
    intro z
    rcases inc with hin|hin
    · rw [hin] at z;omega
    · exact neq (Prod.ext (Fin.ext z) hin)
  have h := filter_exchange T.val ear fresh (fun e => e.1.val ≠ 0)
  change _ + (if l.val ≠ 0 then 1 else 0) = _ + (if d.1.val ≠ 0 then 1 else 0) at h
  rw [←show V.val=_ from rel,if_pos lpos,if_pos dpos] at h
  refine ⟨⟨noSp,by rw [only,card_singleton]⟩,?_⟩
  unfold nonspokes
  omega

private theorem from_oblique {n} [NeZero n] (hn : 3 ≤ n)
    (j l r : Fin n) (hl : l.val+1=j.val) (hr : j.val+1=r.val)
    (dg : IsDiag n (l,r)) (V : Tri n) (ob : oblique j V) :
    ∃ T : Tri n, unmarkedEar j l r T ∧ ∃ d, incident j d ∧ partnerRel l r T V d := by
  obtain ⟨d,hd,unique⟩ := card_eq_one_iff_existsUnique.mp ob.2
  obtain ⟨mem,inc⟩ := mem_filter.mp hd
  have no : (l,r) ∉ V.val := fun he => (ear_mem_iff V j l r hl hr dg).mp he d mem inc
  obtain ⟨T,hT⟩ := unique_incident_flip V j l r hl hr dg (fun S => by
    rw [triangulation_card hn V,triangulation_card hn S]) d mem inc
    (fun e he hi => unique e (mem_filter.mpr ⟨he,hi⟩))
  have rel : partnerRel l r T V d := by
    unfold partnerRel
    rw [hT,undo_swap _ mem no]
  have ear : (l,r) ∈ T.val := hT ▸ mem_insert_self ..
  refine ⟨T,⟨ear,?_⟩,d,inc,rel⟩
  rintro ⟨W,p⟩
  have neq := (unique_partner T V W inc (Or.inr rfl : incident j (0,j)) rel p
    (fun he => (ear_mem_iff T j l r hl hr dg).mp ear _ he inc)).1
  exact ob.1 (neq ▸ mem)

theorem partner_card {n} [NeZero n] (hn : 3 ≤ n) (j l r : Fin n)
    (hl : l.val+1=j.val) (hr : j.val+1=r.val) (sp : IsDiag n (0,j)) (k : ℕ) :
    Set.ncard {T : Tri n | unmarkedEar j l r T ∧ (nonspokes T).card=k} =
    Set.ncard {V : Tri n | oblique j V ∧ (nonspokes V).card=k} := by
  classical
  have dg : IsDiag n (l,r) := by
    have jpos : 2 ≤ j.val := sp.1
    change l.val+2 ≤ r.val ∧ ¬(l.val=0 ∧ r.val+1=n)
    omega
  let pick (T : Tri n) (h : unmarkedEar j l r T) := exists_partner hn T j l r hl hr sp h.1
  let d (T : Tri n) (h : unmarkedEar j l r T) := (pick T h).choose
  let U (T : Tri n) (h : unmarkedEar j l r T) := (pick T h).choose_spec.2.2.choose
  have inc (T) (h : unmarkedEar j l r T) : incident j (d T h) := (pick T h).choose_spec.1
  have rel (T) (h : unmarkedEar j l r T) : partnerRel l r T (U T h) (d T h) :=
    (pick T h).choose_spec.2.2.choose_spec
  have bits (T) (h : unmarkedEar j l r T) :=
    after_pair hl hr sp dg h.1 (inc T h) (rel T h) (fun eq => h.2 ⟨U T h,eq ▸ rel T h⟩)
  apply Set.ncard_congr (fun T ht => U T ht.1)
  · intro T ht
    exact ⟨(bits T ht.1).1,(bits T ht.1).2.symm.trans ht.2⟩
  · intro T S ht hs eq
    let V := U T ht.1
    have e1 := rel T ht.1
    have e2 := rel S hs.1
    have d1 : d T ht.1 ∈ V.val.filter (incident j) :=
      mem_filter.mpr ⟨e1 ▸ mem_insert_self ..,inc T ht.1⟩
    have d2 : d S hs.1 ∈ V.val.filter (incident j) :=
      mem_filter.mpr ⟨by dsimp [V]; rw [eq]; exact e2 ▸ mem_insert_self ..,inc S hs.1⟩
    obtain ⟨z,hz⟩ := card_eq_one.mp (bits T ht.1).1.2
    change V.val.filter _ = _ at hz
    rw [hz,mem_singleton] at d1 d2
    have undoT := undo_swap T.val ht.1.1 (fun hm => (ear_mem_iff T j l r hl hr dg).mp ht.1.1 _ hm (inc T ht.1))
    have undoS := undo_swap S.val hs.1.1 (fun hm => (ear_mem_iff S j l r hl hr dg).mp hs.1.1 _ hm (inc S hs.1))
    rw [←show (U T ht.1).val=_ from e1,eq,d1] at undoT
    rw [←show (U S hs.1).val=_ from e2,d2] at undoS
    exact Subtype.ext (undoT.symm.trans undoS)
  · rintro V ⟨ob,hk⟩
    obtain ⟨T,hT,f,hf,hrel⟩ := from_oblique hn j l r hl hr dg V ob
    have eq := (unique_partner T (U T hT) V (inc T hT) hf (rel T hT) hrel
      (fun hm => (ear_mem_iff T j l r hl hr dg).mp hT.1 _ hm (inc T hT))).2
    exact ⟨T,⟨hT,(bits T hT).2.trans (eq ▸ hk)⟩,eq⟩
theorem split_count {n} [NeZero n] (hn : 3 ≤ n) (j l r : Fin n)
    (hl : l.val+1=j.val) (hr : j.val+1=r.val) (sp : IsDiag n (0,j)) (k : ℕ) :
    Set.ncard {V : Tri n | oblique j V ∧ (nonspokes V).card=k} +
      Set.ncard {T : Tri n | (l,r)∈T.val ∧
        (∃ V : Tri n, V.val=insert (0,j) (T.val.erase (l,r))) ∧ (nonspokes T).card=k} =
      Set.ncard {T : Tri n | (l,r)∈T.val ∧ (nonspokes T).card=k} := by
  classical
  let _ : Finite (Tri n) := inferInstanceAs (Finite {s : Finset (Fin n × Fin n) // IsTriangulation n s})
  rw [←partner_card hn j l r hl hr sp k,←Set.ncard_union_eq]
  · congr 1
    ext T
    simp only [Set.mem_union,Set.mem_ofPred_eq,unmarkedEar,partnerRel]
    tauto
  · apply Set.disjoint_left.mpr
    intro T h₁ h₂
    exact h₁.1.2 h₂.2.1

end AssociaPartner


namespace AssociaSparse
open OMA.S_mo_511219 AssociaPurity AssocPivot

private theorem protected_side {n} {T : Tri n} {p q : Fin n}
    (present : Present T p q) {z : Fin n × Fin n} (mem : z ∈ T.val) :
    ¬Crosses z (p,q) := by
  rcases z with ⟨a,b⟩
  have h := compat (.inl mem) present
  exact fun c => c.elim h.1 h.2

private theorem crossed_diag {n} {d e : Fin n × Fin n} (c : Crosses d e) : IsDiag n d := by
  have := e.1.isLt;have := e.2.isLt
  simp only [Crosses,Fin.lt_def] at c
  unfold IsDiag;omega

/-- Every diagonal in a maximal noncrossing family is flippable. -/
theorem exchangeable {n : ℕ} (hn : 3 ≤ n) : Exchangeable n := by
  classical
  intro T e
  rcases e with ⟨a,b⟩
  intro ab
  let start : Fin n := ⟨0,by omega⟩
  let stop : Fin n := ⟨n-1,by omega⟩
  have root : Present T start stop := Or.inr (Or.inr
    ⟨rfl,by dsimp [stop];omega,by change 0 < n-1;omega⟩)
  have diag := T.prop.1 _ ab
  have diff : (start,stop) ≠ (a,b) := by
    rintro eq
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj eq
    apply diag.2
    exact ⟨h₁ ▸ rfl,by rw [←h₂];dsimp [stop];omega⟩
  obtain ⟨p,ap,pb,apSide,pbSide⟩ := split_point T (.inl ab) diag.1
  have pure (U : Tri n) : U.val.card=T.val.card := by rw [triangulation_card hn U,triangulation_card hn T]
  obtain ⟨x,xa,xas,xbs⟩|⟨x,bx,axs,bxs⟩ := AssociaPartner.parent_triangle T ab root
    (show start ≤ a from Nat.zero_le _) (show b ≤ stop by change b.val≤n-1;omega) diff
  · have cross : Crosses (x,p) (a,b) := Or.inl ⟨xa,ap,pb⟩
    obtain ⟨V,hV⟩ := exchange T (a,b) (x,p) pure ab (crossed_diag cross) cross (by
      intro z hz h
      have h₁ := protected_side xas hz
      have h₂ := protected_side xbs hz
      have h₃ := protected_side apSide hz
      have h₄ := protected_side pbSide hz
      simp only [Crosses,Fin.lt_def] at h h₁ h₂ h₃ h₄
      simp only [Fin.lt_def] at xa ap pb
      apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega)
    exact ⟨V,(x,p),cross.symm,hV⟩
  · have cross : Crosses (p,x) (a,b) := Or.inr ⟨ap,pb,bx⟩
    obtain ⟨V,hV⟩ := exchange T (a,b) (p,x) pure ab (crossed_diag cross) cross (by
      intro z hz h
      have h₁ := protected_side axs hz
      have h₂ := protected_side bxs hz
      have h₃ := protected_side apSide hz
      have h₄ := protected_side pbSide hz
      simp only [Crosses,Fin.lt_def] at h h₁ h₂ h₃ h₄
      simp only [Fin.lt_def] at bx ap pb
      apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega)
    exact ⟨V,(p,x),cross.symm,hV⟩

theorem shell_binomial_lower {n : ℕ} (hn : 3 ≤ n) (T : Tri n) (k : ℕ) :
    (n-3).choose k ≤ s n T k := all_shell_lower hn (exchangeable hn) T k
end AssociaSparse


namespace AssociaGrowth
open Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]
noncomputable def active (G : SimpleGraph V) (S : Finset V) :=
  S.filter fun x => ∃ y ∈ S, G.Adj x y
noncomputable def weight (G : SimpleGraph V) (S : Finset V) : ℝ :=
  4 ^ (active G S).card
noncomputable def mass (G : SimpleGraph V) (j : ℕ) : ℝ :=
  ∑ S ∈ (univ : Finset V).powersetCard j, weight G S
omit [Fintype V] [DecidableEq V] in
@[simp] theorem mem_active (G : SimpleGraph V) (S : Finset V) (x : V) : x ∈ active G S ↔ x∈S ∧ ∃ y ∈ S,G.Adj x y := Finset.mem_filter

omit [Fintype V] in
private theorem outside (G : SimpleGraph V) (S : Finset V) (x : V)
    (h : ¬∃ y ∈ S, G.Adj x y) : weight G (insert x S)=weight G S := by
  have eq : active G (insert x S) = active G S := by
    ext z
    simp only [mem_active, mem_insert]
    constructor
    · rintro ⟨hz,y,hy,adj⟩
      rcases hz with rfl|hz
      · rcases hy with rfl|hy
        · exact False.elim (G.irrefl adj)
        · exact False.elim (h ⟨_,hy,adj⟩)
      · rcases hy with rfl|hy
        · exact False.elim (h ⟨_,hz,adj.symm⟩)
        · exact ⟨hz,y,hy,adj⟩
    · rintro ⟨hz,y,hy,adj⟩;exact ⟨Or.inr hz,y,Or.inr hy,adj⟩
  simp [weight,eq]

private theorem insertion (G : SimpleGraph V) [DecidableRel G.Adj] (deg : ∀ x, G.degree x ≤ 4)
    (S : Finset V) (x : V) : weight G (insert x S) ≤ 1024*weight G S := by
  have sub : active G (insert x S) ⊆ insert x (active G S ∪ G.neighborFinset x) := by
    intro z hz
    obtain ⟨hz,⟨w,hw,hwz⟩⟩ := (mem_active ..).mp hz
    rcases mem_insert.mp hz with rfl|hz
    · exact mem_insert_self .. 
    apply mem_insert_of_mem
    rcases mem_insert.mp hw with rfl|hw
    · exact mem_union_right _ ((G.mem_neighborFinset _ _).mpr hwz.symm)
    · exact mem_union_left _ ((mem_active ..).mpr ⟨hz,w,hw,hwz⟩)
  have size := card_le_card sub
  have hi := card_insert_le x (active G S ∪ G.neighborFinset x)
  have hu := card_union_le (active G S) (G.neighborFinset x)
  have hd : (G.neighborFinset x).card ≤ 4 := deg x
  calc
    weight G (insert x S) ≤ (4:ℝ)^((active G S).card+5) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    _ = _ := by rw [pow_add];unfold weight;ring

private theorem local_sum (G : SimpleGraph V) [DecidableRel G.Adj] (deg : ∀ x, G.degree x≤4)
    (S : Finset V) :
    ∑ x ∈ univ \ S, weight G (insert x S) ≤
      (((Fintype.card V - S.card : ℕ):ℝ) + 4092*S.card) * weight G S := by
  let D := univ \ S
  let bad := D.filter (fun x => ∃ y ∈ S, G.Adj x y)
  have sub : bad ⊆ S.biUnion (fun y => G.neighborFinset y) := by
    intro x hx
    obtain ⟨y,hy,adj⟩ := (mem_filter.mp hx).2
    exact mem_biUnion.mpr ⟨y,hy,(G.mem_neighborFinset _ _).mpr adj.symm⟩
  have maxbad : bad.card ≤ 4*S.card := calc
    _ ≤ _ := card_le_card sub
    _ ≤ ∑ y ∈ S, (G.neighborFinset y).card := card_biUnion_le
    _ ≤ ∑ _ ∈ S, 4 := sum_le_sum fun x _ => deg x
    _ = _ := by simp [mul_comm]
  have total : D.card = Fintype.card V - S.card := by simp [D,card_sdiff_of_subset]
  have estimate (x : V) : weight G (insert x S) ≤
      (1 + 1023*(if ∃ y ∈ S,G.Adj x y then (1:ℝ) else 0))*weight G S := by
    by_cases hx : ∃ y ∈ S,G.Adj x y
    · norm_num [hx];exact insertion G deg S x
    · simp [hx,outside G S x hx]
  calc
    _ ≤ ∑ x ∈ D, (1 + 1023*(if ∃ y ∈ S,G.Adj x y then (1:ℝ) else 0))*weight G S :=
      sum_le_sum fun x _ => estimate x
    _ = ((D.card:ℝ)+1023*bad.card)*weight G S := by
      rw [←sum_mul,sum_add_distrib,←mul_sum,sum_boole];simp [bad]
    _ ≤ _ := by
      rw [total]
      apply mul_le_mul_of_nonneg_right _ (by unfold weight;positivity)
      have b : (bad.card:ℝ) ≤ 4*S.card := by exact_mod_cast maxbad
      linarith

private theorem count_extensions (j : ℕ) (w : Finset V → ℝ) :
    (∑ S ∈ (univ : Finset V).powersetCard j, ∑ x ∈ univ \ S, w (insert x S)) =
    (j+1 : ℕ) * ∑ S ∈ (univ : Finset V).powersetCard (j+1), w S := by
  classical
  let A := (univ : Finset V).powersetCard j
  let B := (univ : Finset V).powersetCard (j+1)
  have eq : (∑ S ∈ A, ∑ x ∈ univ \ S, w (insert x S)) = ∑ S ∈ B, ∑ _x ∈ S, w S := by
    rw [sum_sigma',sum_sigma']
    apply sum_nbij' (fun p => ⟨insert p.2 p.1,p.2⟩) (fun p => ⟨p.1.erase p.2,p.2⟩)
    · rintro ⟨s,x⟩ h
      simp only [mem_sigma,A,B,mem_powersetCard,subset_univ,true_and,mem_sdiff,mem_univ] at h ⊢
      exact ⟨by rw [card_insert_of_notMem h.2,h.1],mem_insert_self ..⟩
    · rintro ⟨s,x⟩ h
      simp only [mem_sigma,A,B,mem_powersetCard,subset_univ,true_and,mem_sdiff,mem_univ] at h ⊢
      exact ⟨by rw [card_erase_of_mem h.2,h.1];omega,notMem_erase x s⟩
    · rintro ⟨s,x⟩ h
      have hx : x ∉ s := (mem_sdiff.mp (mem_sigma.mp h).2).2
      simp [erase_insert hx]
    · rintro ⟨s,x⟩ h
      simp [insert_erase (mem_sigma.mp h).2]
    · simp
  rw [eq, mul_sum]
  apply sum_congr rfl
  intro s hs
  have h := (mem_powersetCard.mp hs).2
  simp [h]

theorem growth_bound (G : SimpleGraph V) [DecidableRel G.Adj] (deg : ∀ x, G.degree x≤4)
    {j : ℕ} (hj : j≤Fintype.card V) :
    mass G j ≤ ((Fintype.card V).choose j : ℝ) *
      ∏ i ∈ range j, (1 + (4092:ℝ)*i/((Fintype.card V:ℝ)-i)) := by
  let d := Fintype.card V
  change mass G j ≤ (d.choose j : ℝ) * ∏ i ∈ range j, (1 + (4092:ℝ)*i/((d:ℝ)-i))
  induction j with
  | zero => simp [mass,weight,active]
  | succ j ih =>
    have lt : j<d := hj
    have step := calc
      (j+1:ℕ) * mass G (j+1) =
          ∑ S ∈ (univ : Finset V).powersetCard j, ∑ x ∈ univ \ S, weight G (insert x S) :=
        (count_extensions j (weight G)).symm
      _ ≤ ∑ S ∈ (univ : Finset V).powersetCard j,
          (((d-j:ℕ):ℝ)+4092*j)*weight G S := by
        apply sum_le_sum
        intro S hS
        simpa only [(mem_powersetCard.mp hS).2] using local_sum G deg S
      _ = (((d-j:ℕ):ℝ)+4092*j)*mass G j := (mul_sum ..).symm
    have hchoose : (d.choose (j+1):ℝ)*(j+1)=(d.choose j:ℝ)*(d-j:ℕ) := by
      exact_mod_cast Nat.choose_succ_right_eq d j
    have pos : (0:ℝ)<d-j := by apply sub_pos.mpr;exact_mod_cast lt
    have p : 0 < (j:ℝ)+1 := by positivity
    apply (mul_le_mul_iff_right₀ p).mp
    rw [prod_range_succ]
    have upper := mul_le_mul_of_nonneg_left (ih lt.le) (by positivity :
      0 ≤ ((d-j:ℕ):ℝ)+4092*j)
    push_cast [Nat.cast_sub lt.le] at hchoose step upper
    let P : ℝ := ∏ i ∈ range j, (1 + (4092:ℝ)*i/((d:ℝ)-i))
    have fact : (d:ℝ)-j+4092*j = ((d:ℝ)-j)*(1+4092*j/((d:ℝ)-j)) := by
      field_simp [pos.ne']
    calc
      _ ≤ _ := step.trans upper
      _ = (d.choose j : ℝ)*((d:ℝ)-j)*P*(1+4092*j/((d:ℝ)-j)) := by rw [fact];dsimp [P];ring
      _ = _ := by rw [←hchoose];dsimp [P];ring

theorem weight_insert_le (G : SimpleGraph V) [DecidableRel G.Adj] (deg : ∀ x, G.degree x ≤ 4)
    (S : Finset V) (x : V) : weight G (insert x S) ≤ 1024 * weight G S :=
  insertion G deg S x

theorem sum_insert_layer (j : ℕ) (w : Finset V → ℝ) :
    (∑ S ∈ (univ : Finset V).powersetCard j, ∑ x ∈ univ \ S, w (insert x S)) =
    (j+1 : ℕ) * ∑ S ∈ (univ : Finset V).powersetCard (j+1), w S :=
  count_extensions j w

end AssociaGrowth


namespace AssociaSparse

/-- The adjacent binomial product loses at least the factor k/(k+1).
The inequality also holds in the truncated range above d. -/
theorem choose_margin (d k : ℕ) (hk : 1 ≤ k) :
    (k+1) * (d.choose (k-1) * d.choose (k+1)) ≤ k * d.choose k ^ 2 := by
  have prev := Nat.choose_succ_right_eq d (k-1)
  rw [show k-1+1=k by omega] at prev
  have low : d.choose (k-1)*(d-k) ≤ d.choose k*k := by
    rw [prev]
    exact Nat.mul_le_mul_left _ (by omega)
  calc
    _ = d.choose (k-1)*(d.choose (k+1)*(k+1)) := by ring
    _ = (d.choose (k-1)*(d-k))*d.choose k := by rw [Nat.choose_succ_right_eq];ring
    _ ≤ (d.choose k*k)*d.choose k := Nat.mul_le_mul_right _ low
    _ = _ := by ring

/-- A relative error of at most 1/(8(k+1)) leaves the binomial
log-concavity inequality strict even if both neighboring shells gain and
the central shell loses that error. -/
theorem close_margin (d k lo mid hi : ℕ) (hk : 1 ≤ k) (hkd : k ≤ d)
    (e : ℝ) (he : 0 ≤ e) (budget : 8*((k:ℝ)+1)*e ≤ 1)
    (left : (lo:ℝ) ≤ d.choose (k-1)*(1+e : ℝ))
    (right : (hi:ℝ) ≤ d.choose (k+1)*(1+e : ℝ))
    (center : d.choose k * (1-e : ℝ) ≤ mid) : lo*hi < mid^2 := by
  have kp : (0 : ℝ) < (k:ℝ)+1 := by positivity
  have ke : 0 ≤ (k:ℝ)*e := by positivity
  have one : 0 ≤ 1-e := by nlinarith
  have shape : (k:ℝ)*(1+e)^2 < ((k:ℝ)+1)*(1-e)^2 := by nlinarith [sq_nonneg e]
  have cm : ((k:ℝ)+1)*((d.choose (k-1):ℝ)*d.choose (k+1)) ≤ (k:ℝ)*(d.choose k:ℝ)^2 := by
    exact_mod_cast choose_margin d k hk
  have cp : 0 < (d.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkd
  have product : (lo:ℝ)*hi ≤ ((d.choose (k-1):ℝ)*d.choose (k+1))*(1+e)^2 := by
    simpa only [sq, mul_mul_mul_comm] using
      (mul_le_mul left right (Nat.cast_nonneg hi) (show 0 ≤ (d.choose (k-1):ℝ)*(1+e) by positivity))
  have sqmid : ((d.choose k:ℝ)*(1-e))^2 ≤ (mid:ℝ)^2 :=
    pow_le_pow_left₀ (mul_nonneg cp.le one) center 2
  have full : ((k:ℝ)+1)*((lo:ℝ)*hi) < ((k:ℝ)+1)*(mid:ℝ)^2 := calc
    _ ≤ ((k:ℝ)+1)*(((d.choose (k-1):ℝ)*d.choose (k+1))*(1+e)^2) :=
      mul_le_mul_of_nonneg_left product kp.le
    _ ≤ ((k:ℝ)*(d.choose k:ℝ)^2)*(1+e)^2 := by
      rw [←mul_assoc];exact mul_le_mul_of_nonneg_right cm (sq_nonneg _)
    _ < ((k:ℝ)+1)*((d.choose k:ℝ)*(1-e))^2 := by
      calc
        _ = ((k:ℝ)*(1+e)^2)*(d.choose k:ℝ)^2 := by ring
        _ < (((k:ℝ)+1)*(1-e)^2)*(d.choose k:ℝ)^2 := mul_lt_mul_of_pos_right shape (sq_pos_of_pos cp)
        _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left sqmid kp.le
  exact_mod_cast (lt_of_mul_lt_mul_left full kp.le)

noncomputable def shellError (d k : ℕ) : ℝ := 5000*((k:ℝ)+1)^2 / d

theorem error_budget (d k : ℕ) (large : 100000*(k+1)^3 ≤ d) :
    20*((k:ℝ)+1)*shellError d k ≤ 1 := by
  have big : (100000:ℝ)*((k:ℝ)+1)^3 ≤ (d:ℝ) := by exact_mod_cast large
  have dp : (0:ℝ) < d := lt_of_lt_of_le (by positivity) big
  unfold shellError
  rw [←mul_div_assoc, div_le_iff₀ dp,one_mul]
  nlinarith only [big]

/-- A uniform, explicit cubic threshold for strict log-concavity from
the relative estimates for the three shells centered at k. -/
theorem strict_shell (d k lo mid hi : ℕ) (hk : 1 ≤ k) (large : 100000*(k+1)^3 ≤ d)
    (left : (lo:ℝ) ≤ d.choose (k-1)*(1+shellError d k : ℝ))
    (right : (hi:ℝ) ≤ d.choose (k+1)*(1+shellError d k : ℝ))
    (center : d.choose k * (1-shellError d k : ℝ) ≤ mid) : lo*hi < mid^2 := by
  have ksmall : k ≤ d := by nlinarith [Nat.zero_le (k*k),Nat.zero_le (k*k*k)]
  have he : 0 ≤ shellError d k := by unfold shellError;positivity
  have bud := error_budget d k large
  exact close_margin d k lo mid hi hk ksmall _ he
    (by nlinarith [mul_nonneg (show (0:ℝ) ≤ k by positivity) he]) left right center

end AssociaSparse


namespace AssociaSparse
open Finset

noncomputable def growth (d i : ℕ) : ℝ := 4092*i / ((d:ℝ)-i)

private theorem product_budget (f : ℕ → ℝ) (t : ℕ) (pos : ∀ i < t, 0 ≤ f i) :
    (∏ i ∈ range t, (1+f i)) * (1 - ∑ i ∈ range t, f i) ≤ 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    have prev (i) (hi : i<t) := pos i (by omega)
    have sumNon : 0 ≤ ∑ i ∈ range t, f i := sum_nonneg (fun i h => prev i (mem_range.mp h))
    have prodNon : 0 ≤ ∏ i ∈ range t, (1+f i) :=
      prod_nonneg (fun i h => by linarith [prev i (mem_range.mp h)])
    have ft := pos t (by omega)
    have m := mul_nonneg sumNon ft
    rw [prod_range_succ,sum_range_succ,mul_assoc]
    apply le_trans _ (ih prev)
    apply mul_le_mul_of_nonneg_left _ prodNon
    nlinarith [sq_nonneg (f t)]

private theorem preceding (d t : ℕ) (e : ℝ) (he : 0 ≤ e)
    (ratio : ∀ i < t, (d.choose i:ℝ) ≤ e * (d.choose (i+1):ℝ)) :
    (∑ i ∈ range (t+1), (d.choose i:ℝ))*(1-e) ≤ d.choose t := by
  induction t with
  | zero =>
    simp
    linarith
  | succ t ih =>
    rw [sum_range_succ,add_mul]
    have old := ih (fun i h => ratio i (by omega))
    have now := ratio t (by omega)
    linarith

theorem upper_shell (d k t s : ℕ) (ht : t ≤ k+1) (large : 100000*(k+1)^3 ≤ d)
    (upper : (s:ℝ) ≤ ∑ j ∈ range (t+1), (d.choose j:ℝ)*∏ i ∈ range j,(1+growth d i)) :
    (s:ℝ) ≤ (d.choose t:ℝ)*(1+shellError d k) := by
  let K := k+1
  let x : ℝ := (K:ℝ)^2/d
  have big : (100000:ℝ)*(K:ℝ)^3 ≤ (d:ℝ) := by exact_mod_cast large
  have K1 : (1:ℝ) ≤ K := by dsimp [K]; exact_mod_cast Nat.le_add_left 1 k
  have Kpos : 0 < (K:ℝ) := by linarith
  have dp : (0:ℝ) < d := lt_of_lt_of_le (by positivity) big
  have cubic : (K:ℝ) ≤ (K:ℝ)^3 := by
    have h := mul_nonneg (sub_nonneg.mpr K1) (sq_nonneg (K:ℝ))
    nlinarith [mul_nonneg (sub_nonneg.mpr K1) Kpos.le]
  have dk : 100000*(K:ℝ) ≤ d := by linarith
  have xx : 0 ≤ x := by dsimp [x];positivity
  have xmax : 100000*x ≤ 1 := by
    dsimp [x]
    rw [←mul_div_assoc,div_le_iff₀ dp,one_mul]
    nlinarith [mul_nonneg (sub_nonneg.mpr K1) (sq_nonneg (K:ℝ))]
  have htK : t ≤ K := ht
  have pot (j : ℕ) (hj : j ≤ K) :
      (∏ i ∈ range j,(1+growth d i))*(1-4200*x) ≤ 1 := by
    have pos (i : ℕ) (hi : i<j) : 0 ≤ growth d i := by
      have hiK : (i:ℝ) ≤ K := by exact_mod_cast (by omega : i ≤ K)
      unfold growth
      apply div_nonneg (by positivity) (by linarith)
    have stack := product_budget (growth d) j pos
    have one (i : ℕ) (hi : i<j) : growth d i ≤ 4200*(K:ℝ)/d := by
      have hiK : (i:ℝ) ≤ K := by exact_mod_cast (by omega : i ≤ K)
      have eq : (0:ℝ) < (d:ℝ)-i := by linarith
      unfold growth
      apply (div_le_div_iff₀ eq dp).mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr hiK) dp.le,
        mul_nonneg (show 0≤(d:ℝ)-100000*K by linarith) Kpos.le,
        mul_nonneg (sub_nonneg.mpr hiK) Kpos.le]
    have lim : (∑ i ∈ range j, growth d i) ≤ 4200*x := calc
      _ ≤ ∑ _i ∈ range j, 4200*(K:ℝ)/d := sum_le_sum (fun i h => one i (mem_range.mp h))
      _ = (j:ℝ)*(4200*(K:ℝ)/d) := by simp
      _ ≤ (K:ℝ)*(4200*(K:ℝ)/d) := mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (by positivity)
      _ = _ := by dsimp [x];ring
    have pp : 0 ≤ ∏ i ∈ range j,(1+growth d i) := prod_nonneg (fun i h => by linarith [pos i (mem_range.mp h)])
    exact (mul_le_mul_of_nonneg_left (by linarith) pp).trans stack
  have budget (i : ℕ) (hi : i<t) : (d.choose i:ℝ) ≤ (2*x) * (d.choose (i+1):ℝ) := by
    have hiK : (i:ℝ)+1 ≤ K := by exact_mod_cast (by omega : i+1 ≤ K)
    have hdK : K ≤ d := by exact_mod_cast (by linarith : (K:ℝ) ≤ d)
    have hid : i ≤ d := by omega
    have hn := Nat.choose_succ_right_eq d i
    have hreal : (d.choose (i+1):ℝ)*((i:ℝ)+1) = (d.choose i:ℝ)*((d:ℝ)-i) := by
      rw [← Nat.cast_sub hid];exact_mod_cast hn
    have den : 0 < (d:ℝ)-i := by linarith
    have frac : ((i:ℝ)+1)/((d:ℝ)-i) ≤ 2*x := by
      dsimp [x]
      rw [←mul_div_assoc,div_le_div_iff₀ den dp]
      have h := mul_nonneg (show 0≤(K:ℝ)-((i:ℝ)+1) by linarith) dp.le
      have h₁ := mul_nonneg (sub_nonneg.mpr K1) Kpos.le
      have h₂ := mul_nonneg (show 0≤(d:ℝ)-2*i by linarith) (sq_nonneg (K:ℝ))
      nlinarith [mul_nonneg h₁ dp.le]
    have rel : (d.choose i:ℝ) = (((i:ℝ)+1)/((d:ℝ)-i))*(d.choose (i+1):ℝ) := by
      field_simp;linarith
    rw [rel]
    exact mul_le_mul_of_nonneg_right frac (by positivity)
  have err : 0 < 1-4200*x := by linarith
  have err' : 0 < 1-2*x := by linarith
  have step : (s:ℝ)*(1-4200*x) ≤ ∑ i ∈ range (t+1), (d.choose i:ℝ) := calc
    _ ≤ _ := mul_le_mul_of_nonneg_right upper err.le
    _ ≤ _ := by
      rw [sum_mul]
      apply sum_le_sum
      intro j hj
      rw [mul_assoc]
      simpa using mul_le_mul_of_nonneg_left (pot j (by have := mem_range.mp hj;omega)) (show (0:ℝ) ≤ d.choose j by positivity)
  have bound := (mul_le_mul_of_nonneg_right step err'.le).trans
    (preceding d t (2*x) (by positivity) budget)
  have undo : 1 ≤ (1+5000*x)*(1-4200*x)*(1-2*x) := by
    have ll : 1-4202*x ≤ (1-4200*x)*(1-2*x) := by nlinarith [sq_nonneg x]
    have pos := mul_nonneg xx (show 0 ≤ 1-100000*x by linarith)
    have ll' := mul_le_mul_of_nonneg_left ll (show 0 ≤ 1+5000*x by linarith)
    nlinarith
  have s0 : 0 ≤ (s:ℝ) := by positivity
  have concl : (s:ℝ) ≤ (d.choose t:ℝ)*(1+5000*x) := calc
    _ ≤ (s:ℝ)*((1+5000*x)*(1-4200*x)*(1-2*x)) := by simpa using mul_le_mul_of_nonneg_left undo s0
    _ = ((s:ℝ)*(1-4200*x)*(1-2*x))*(1+5000*x) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right bound (by linarith)
  simpa only [K,x,shellError,Nat.cast_add,Nat.cast_one,mul_div_assoc] using concl

/-- The whole analytic argument, conditional only on the two
combinatorial estimates on shell counts. -/
theorem strict_of_counts (d k : ℕ) (s : ℕ → ℕ) (hk : 1 ≤ k) (large : 100000*(k+1)^3 ≤ d)
    (lower : d.choose k ≤ s k)
    (count : ∀ t ≤ k+1, (s t:ℝ) ≤ ∑ j ∈ range (t+1), (d.choose j:ℝ)*
      ∏ i ∈ range j,(1+growth d i)) :
    s (k-1)*s (k+1) < (s k)^2 := by
  apply strict_shell d k _ _ _ hk large
  · exact upper_shell _ _ _ _ (by omega) large (count _ (by omega))
  · exact upper_shell _ _ _ _ le_rfl large (count _ le_rfl)
  · have he : 0 ≤ shellError d k := by unfold shellError; positivity
    have h : (d.choose k:ℝ) ≤ s k := by exact_mod_cast lower
    nlinarith [mul_nonneg (show (0:ℝ) ≤ d.choose k by positivity) he]

end AssociaSparse

namespace AssociaSparse
open OMA.S_mo_511219 Finset AssociaGrowth
open scoped Classical

noncomputable def missing {n : ℕ} (T U : Tri n) : Finset ↥T.val :=
  univ.filter fun x => x.val ∉ U.val

theorem missing_card {n} (T U : Tri n) : (missing T U).card = (T.val \ U.val).card := by
  let f : ↥T.val ↪ Fin n × Fin n := ⟨Subtype.val,Subtype.val_injective⟩
  suffices he : (missing T U).map f = T.val \ U.val by rw [←he,card_map]
  ext d
  simp only [mem_map, missing, mem_filter, mem_univ, true_and, mem_sdiff]
  constructor
  · rintro ⟨y,hm,rfl⟩; exact ⟨y.prop,hm⟩
  · rintro ⟨h,m⟩; exact ⟨⟨d,h⟩,m,rfl⟩

theorem shell_upper_of_fibers {n} (hn : 3 ≤ n) (T : Tri n)
    (G : SimpleGraph ↥T.val)
    (fiber : ∀ S, ((Set.ncard {U : Tri n | missing T U = S} : ℕ):ℝ) ≤ weight G S)
    (k : ℕ) : (s n T k : ℝ) ≤ ∑ j ∈ range (k+1), mass G j := by
  classical
  let : Fintype (Tri n) := Fintype.ofEquiv {u : Finset (Fin n × Fin n) // IsTriangulation n u} (Equiv.refl _)
  let Q := univ.filter (fun U : Tri n => (assoc n).Reachable T U ∧ (assoc n).dist T U = k)
  have card : s n T k = Q.card := by
    rw [←Set.ncard_coe_finset]
    unfold s
    congr 1
    ext; simp [Q]
  have le (U) (hu : U ∈ Q) : (missing T U).card ≤ k := by
    obtain ⟨p,hp⟩ := (mem_filter.mp hu).2.1.exists_walk_length_eq_dist
    have h := missed_le_length hn T p
    simpa [missing_card,hp,(mem_filter.mp hu).2.2] using h
  have level := Finset.card_eq_sum_card_fiberwise (s:=Q) (t:=range (k+1))
    (f:=fun U => (missing T U).card) (fun U hu => mem_range.mpr (Nat.lt_succ_of_le (le U hu)))
  rw [card, level,Nat.cast_sum]
  apply sum_le_sum
  intro j _
  let Qj := Q.filter (fun U => (missing T U).card=j)
  have finer := Finset.card_eq_sum_card_fiberwise (s:=Qj)
    (t:=(univ : Finset ↥T.val).powersetCard j) (f:=missing T)
    (fun _ h => mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp h).2⟩)
  change (Qj.card:ℝ) ≤ _
  rw [finer,Nat.cast_sum]
  apply sum_le_sum
  intro S _
  apply le_trans _ (fiber S)
  exact_mod_cast (show (Qj.filter (fun U => missing T U=S)).card ≤ _ by
    rw [←Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (fun u hu => (mem_filter.mp hu).2) (Set.toFinite _))

theorem strict_of_cell_bound {n} (hn : 3 ≤ n) (T : Tri n)
    (G : SimpleGraph ↥T.val) [DecidableRel G.Adj] (deg : ∀ x, G.degree x ≤ 4)
    (fiber : ∀ S, ((Set.ncard {U : Tri n | missing T U = S} : ℕ):ℝ) ≤ weight G S)
    (k : ℕ) (hk : 1≤k) (large : 100000*(k+1)^3 ≤ n-3) :
    s n T (k-1)*s n T (k+1) < s n T k ^ 2 := by
  apply strict_of_counts (n-3) k (s n T) hk large (shell_binomial_lower hn T k)
  intro t ht
  apply (shell_upper_of_fibers hn T G fiber t).trans
  apply sum_le_sum
  intro j hj
  have card : Fintype.card ↥T.val = n-3 := by rw [Fintype.card_coe,AssociaPurity.triangulation_card hn T]
  have jt := mem_range.mp hj
  have big : k+1 ≤ n-3 := by nlinarith [Nat.le_self_pow (by decide : 3 ≠ 0) (k+1)]
  have h := growth_bound G deg (j:=j) (by rw [card]; omega)
  simpa only [card,growth] using h
end AssociaSparse


namespace AssociaCells
open AssociaTrees AssociaSparse OMA.S_mo_511219 Finset
open scoped Classical

def project {n} (T : Tri n) : ↥T.val ↪ Arc :=
  ⟨fun i => natPair i.val,fun _ _ h => Subtype.ext (natPair.injective h)⟩

theorem project_missing {n} (_hn : 3 ≤ n) (t v : BT)
    (wt : width t+1=n) (wv : width v+1=n) :
    (missing (triOf t wt) (triOf v wv)).map (project (triOf t wt)) =
      arcs t 0 \ arcs v 0 := by
  classical
  ext e
  constructor
  · intro h
    obtain ⟨f,hf,rfl⟩ := mem_map.mp h
    obtain ⟨di,ht⟩ := (mem_filter.mp f.prop).2
    have hn := (mem_filter.mp hf).2
    exact mem_sdiff.mpr ⟨ht,fun hv => hn (mem_filter.mpr ⟨mem_univ _,di,hv⟩)⟩
  · intro hm
    obtain ⟨ht,hv⟩ := mem_sdiff.mp hm
    have bd := bounds ht
    simp only [zero_add] at bd
    let f : Fin n × Fin n := (⟨e.1,by omega⟩,⟨e.2,by omega⟩)
    have eq : natPair f = e := Prod.eta _
    have di : IsDiag n f := by
      refine ⟨bd.2.1,?_⟩
      intro bad
      rcases bad with ⟨x,y⟩
      change e.1=0 at x
      change e.2+1=n at y
      have hve := outer_mem (a:=0) (t:=v) (by omega)
      apply hv
      rwa [show (0,0+width v)=e from Prod.ext x.symm (by dsimp; omega)] at hve
    have hf : f ∈ (triOf t wt).val := mem_filter.mpr ⟨mem_univ _,di,eq ▸ ht⟩
    apply mem_map.mpr
    refine ⟨⟨f,hf⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,eq⟩
    intro hm
    exact hv (eq ▸ (mem_filter.mp hm).2.2)

noncomputable def cellGraph {n} (T : Tri n) (t : BT) : SimpleGraph ↥T.val :=
  SimpleGraph.fromRel fun d e => touches t 0 (project T d) (project T e)

theorem active_graph {n} (T : Tri n) (t : BT) (S : Finset ↥T.val) :
    (AssociaGrowth.active (cellGraph T t) S).map (project T) = active t 0 (S.map (project T)) := by
  classical
  ext e
  constructor
  · intro he
    obtain ⟨f,hf,rfl⟩ := mem_map.mp he
    obtain ⟨sf,g,sg,adj⟩ := mem_filter.mp hf
    exact mem_filter.mpr ⟨mem_map.mpr ⟨f,sf,rfl⟩,project T g,mem_map.mpr ⟨g,sg,rfl⟩,
      adj.2.elim id touches_symm⟩
  · intro he
    obtain ⟨hf,g,hg,adj⟩ := mem_filter.mp he
    obtain ⟨f,sf,rfl⟩ := mem_map.mp hf
    obtain ⟨g,sg,rfl⟩ := mem_map.mp hg
    exact mem_map.mpr ⟨f,mem_filter.mpr ⟨sf,g,sg,fun h => adj.1 (congrArg _ h),Or.inl adj⟩,rfl⟩

theorem triangulation_cell_bound {n} (hn : 3 ≤ n) (t : BT) (wt : width t+1=n)
    (bound : ∀ S, (fiber t 0 S).card ≤ 4 ^ (active t 0 S).card)
    (S : Finset ↥(triOf t wt).val) :
    ((Set.ncard {U : Tri n | missing (triOf t wt) U=S} : ℕ):ℝ) ≤
      AssociaGrowth.weight (cellGraph (triOf t wt) t) S := by
  classical
  let T := triOf t wt
  let D := {U : Tri n | missing T U=S}
  let A := fiber t 0 (S.map (project T))
  let E := equivTri hn
  let f (U : D) : BT := (E.symm U.val).val
  have hf (U : D) : f U ∈ A := by
    have sz := (E.symm U.val).prop
    have w : width (f U)+1=n := by unfold width; change (E.symm U.val).val.numNodes+1+1=n; omega
    have eq : triOf (f U) w = U.val := E.apply_symm_apply _
    obtain prop := U.prop
    change missing T U.val=S at prop
    rw [← eq] at prop
    apply mem_fiber.mpr
    refine ⟨by omega,?_⟩
    rw [← project_missing hn t (f U) wt w,prop]
  let g : D → ↥A := fun U => ⟨f U,hf U⟩
  have inj : Function.Injective g := by
    intro U V h
    apply Subtype.ext
    apply E.symm.injective
    exact Subtype.ext (congrArg (fun x : ↥A => x.val) h)
  have card : D.ncard ≤ A.card := by
    rw [← Nat.card_coe_set_eq,← Fintype.card_coe,← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective g inj
  have bd := card.trans (bound _)
  have ac := congrArg Finset.card (active_graph T t S)
  rw [card_map] at ac
  rw [← ac] at bd
  change (D.ncard : ℝ) ≤ 4 ^ (AssociaGrowth.active (cellGraph T t) S).card
  exact_mod_cast bd

end AssociaCells


namespace AssociaSparse
open OMA.S_mo_511219 Finset
open scoped Classical

def Tight {n : ℕ} (T U : Tri n) : Prop :=
  ∃ p : (assoc n).Walk T U, p.length = (missing T U).card

noncomputable def minFiber {n : ℕ} (T : Tri n) (S : Finset ↥T.val) : ℕ :=
  Set.ncard {U : Tri n | missing T U = S ∧ Tight T U}

@[simp] theorem mem_missing {n} (T U : Tri n) (x : ↥T.val) :
    x ∈ missing T U ↔ x.val ∉ U.val := by simp [missing]

@[simp] theorem missing_self {n} (T : Tri n) : missing T T = ∅ := by
  ext x
  simp [x.prop]

end AssociaSparse


namespace AssociaSparse
open OMA.S_mo_511219 Finset
open scoped Classical

private theorem walk_missing {n} (hn : 3 ≤ n) {T U : Tri n} (p : (assoc n).Walk T U) :
    (missing T U).card ≤ p.length := by
  simpa [missing_card] using missed_le_length hn T p

private theorem growth_one {n} (hn : 3 ≤ n) (T : Tri n) {U V : Tri n} (h : (assoc n).Adj U V) :
    ((missing T V) \ (missing T U)).card ≤ 1 := by
  let emb : ↥T.val ↪ Fin n × Fin n := ⟨Subtype.val,Subtype.val_injective⟩
  have sub : ((missing T V \ missing T U).map emb) ⊆ U.val \ V.val := by
    intro d hd
    obtain ⟨e,he,rfl⟩ := mem_map.mp hd
    apply mem_sdiff.mpr
    change e.val ∈ U.val ∧ e.val ∉ V.val
    simpa only [mem_sdiff,mem_missing,not_not,and_comm] using he
  rw [← card_map (f:=emb),← AssociaFan.adj_diff_one hn h]
  exact card_le_card sub

theorem tight_prefix {n} (hn : 3 ≤ n) {T U V : Tri n} (p : (assoc n).Walk T U)
    (adj : (assoc n).Adj U V) (eq : (p.concat adj).length = (missing T V).card) :
    p.length=(missing T U).card ∧ missing T U ⊆ missing T V ∧
    (missing T V).card=(missing T U).card+1 := by
  have add := growth_one hn T adj
  have b := walk_missing hn p
  have cc := card_sdiff_add_card_inter (missing T V) (missing T U)
  have bound := card_le_card (inter_subset_right (s₁:=missing T V) (s₂:=missing T U))
  rw [SimpleGraph.Walk.length_concat] at eq
  refine ⟨by omega,?_,by omega⟩
  have e : missing T V ∩ missing T U = missing T U :=
    eq_of_subset_of_card_le inter_subset_right (by omega)
  intro x hx
  exact (mem_inter.mp (e ▸ hx)).1

/-- A tight path can be peeled one diagonal at a time in reverse. -/
theorem tight_last {n} (hn : 3 ≤ n) {T U : Tri n} (h : Tight T U) (hne : U ≠ T) :
    ∃ V : Tri n, Tight T V ∧ (assoc n).Adj V U ∧ missing T V ⊆ missing T U ∧
      (missing T U).card=(missing T V).card+1 := by
  obtain ⟨p,hp⟩ := h
  cases p with
  | nil => exact False.elim (hne rfl)
  | cons adj tail =>
    obtain ⟨V,q,last,eq⟩ := SimpleGraph.Walk.exists_cons_eq_concat adj tail
    rw [eq] at hp
    obtain ⟨hq,ss,sz⟩ := tight_prefix hn q last hp
    exact ⟨V,⟨q,hq⟩,last,ss,sz⟩



private theorem exchange_adj {n : ℕ} {U V : Tri n} {x b : Fin n × Fin n}
    (_hx : x∈U.val) (hb : b∉U.val) (eq : V.val=insert b (U.val.erase x)) :
    (assoc n).Adj U V := by
  have B : b∈V.val := eq ▸ mem_insert_self ..
  have d : V.val \ U.val = {b} := by
    ext z; simp only [eq,mem_sdiff,mem_insert,mem_erase,mem_singleton]; grind
  exact ⟨fun he => hb (he ▸ B),Or.inr (show (V.val \ U.val).card=1 by rw [d,card_singleton])⟩

private theorem exchange_eq {n : ℕ} (hn : 3≤n) {U V : Tri n} {x b : Fin n × Fin n}
    (h : (assoc n).Adj U V) (hx : x ∈ U.val) (nx : x ∉ V.val)
    (hb : b ∈ V.val) (nb : b ∉ U.val) : V.val=insert b (U.val.erase x) := by
  obtain ⟨r,dr⟩ := card_eq_one.mp (AssociaFan.adj_diff_one hn h)
  obtain ⟨s,ds⟩ := card_eq_one.mp (AssociaFan.adj_diff_one hn h.symm)
  have a : x=r := mem_singleton.mp (dr ▸ mem_sdiff.mpr ⟨hx,nx⟩)
  have c : b=s := mem_singleton.mp (ds ▸ mem_sdiff.mpr ⟨hb,nb⟩)
  subst r;subst s
  ext z
  simp only [mem_insert,mem_erase]
  constructor
  · intro hz
    by_cases hu : z∈U.val
    · exact .inr ⟨fun e => nx (e ▸ hz),hu⟩
    · exact .inl (mem_singleton.mp (ds ▸ mem_sdiff.mpr ⟨hz,hu⟩))
  · rintro (rfl|⟨ne,hu⟩)
    · exact hb
    · by_contra nv
      exact ne (mem_singleton.mp (dr ▸ mem_sdiff.mpr ⟨hu,nv⟩))

private theorem undo_exchange {α} [DecidableEq α] {u v : Finset α} {x b : α}
    (hx : x∈u) (hb : b∉u) (e : v=insert b (u.erase x)) : insert x (v.erase b)=u := by
  rw [e,erase_insert (fun h => hb (mem_of_mem_erase h)),insert_erase hx]

private theorem congr_exchange_adj {n : ℕ} (hn : 3 ≤ n) {u v U V : Tri n} {x b : Fin n × Fin n}
    (adj : (assoc n).Adj u v) (_hu : b∈u.val) (hv : b∈v.val) (nu : x∉u.val) (_nv : x∉v.val)
    (eu : U.val=insert x (u.val.erase b)) (ev : V.val=insert x (v.val.erase b)) :
    (assoc n).Adj U V := by
  have eq : U.val \ V.val = u.val \ v.val := by
    ext z
    simp only [eu,ev,mem_sdiff,mem_insert,mem_erase]
    grind
  have sz := AssociaFan.adj_diff_one hn adj
  rw [← eq] at sz
  exact ⟨fun e => by simp [e] at sz, Or.inl sz⟩

private theorem miss_remove {n} (T : Tri n) {U V : Tri n} {x : ↥T.val} {b : Fin n × Fin n}
    (hb : b∉T.val) (eq : V.val=insert x.val (U.val.erase b)) :
    missing T V = (missing T U).erase x := by
  ext y; simp only [mem_missing,eq,mem_insert,mem_erase,not_or,mem_erase,mem_missing]
  have ne : y.val≠b := fun e => hb (e ▸ y.prop)
  have eq' : y.val=x.val ↔ y=x := Subtype.val_inj
  simp [ne,eq']

def PartnerOn {n} (T : Tri n) (S : Finset ↥T.val) (x : ↥T.val) (b : Fin n × Fin n) : Prop :=
  ∀ U : Tri n, missing T U ⊆ insert x S →
    (x.val ∈ U.val ↔ b ∉ U.val) ∧ ∃ V : Tri n, V.val =
      if x.val ∈ U.val then insert b (U.val.erase x.val) else insert x.val (U.val.erase b)

theorem tight_remove {n} (hn : 3≤n) (T : Tri n) (S : Finset ↥T.val) (x : ↥T.val)
    (b : Fin n × Fin n) (notT : b∉T.val) (part : PartnerOn T S x b)
    (U V : Tri n) (tight : Tight T U) (scope : missing T U ⊆ insert x S)
    (away : x.val ∉ U.val) (eq : V.val=insert x.val (U.val.erase b)) : Tight T V := by
  have bu : b∈U.val := by by_contra h; exact away ((part U scope).1.mpr h)
  obtain ⟨P,pt,adj,sub,sz⟩ := tight_last hn tight (fun e => away (e ▸ x.prop))
  have small := sub.trans scope
  by_cases hx : x.val ∈ P.val
  · have fwd := exchange_eq hn adj hx away bu ((part P small).1.mp hx)
    have same : V=P := Subtype.ext (eq.trans (undo_exchange hx ((part P small).1.mp hx) fwd))
    exact same ▸ pt
  · have bp : b∈P.val := by by_contra h;exact hx ((part P small).1.mpr h)
    obtain ⟨Q,qe⟩ := (part P small).2
    rw [if_neg hx] at qe
    obtain ⟨w,hw⟩ := tight_remove hn T S x b notT part P Q pt small hx qe
    have h := congr_exchange_adj hn adj bp bu hx away qe eq
    refine ⟨w.concat h,?_⟩
    rw [SimpleGraph.Walk.length_concat,hw,miss_remove T notT qe,miss_remove T notT eq,
      card_erase_of_mem ((mem_missing ..).mpr hx),card_erase_of_mem ((mem_missing ..).mpr away)]
    have pos := card_pos.mpr (show (missing T P).Nonempty from ⟨x,(mem_missing ..).mpr hx⟩)
    omega
termination_by (missing T U).card



theorem minFiber_insert_of_partner {n} (hn : 3≤n) (T : Tri n) (S : Finset ↥T.val) (x : ↥T.val)
    (fresh : x∉S) (b : Fin n × Fin n) (notT : b∉T.val) (part : PartnerOn T S x b) :
    minFiber T (insert x S) = minFiber T S := by
  classical
  let A := {U : Tri n | missing T U=S ∧ Tight T U}
  let B := {V : Tri n | missing T V=insert x S ∧ Tight T V}
  have forward (U : Tri n) (hU : U∈A) :
      ∃ V : Tri n, V∈B ∧ V.val=insert b (U.val.erase x.val) := by
    obtain ⟨miss,tw⟩ := hU
    have sub : missing T U ⊆ insert x S := miss ▸ subset_insert ..
    have hx : x.val∈U.val := by by_contra h; exact fresh (miss ▸ (mem_missing ..).mpr h)
    obtain ⟨V,eq⟩ := (part U sub).2
    rw [if_pos hx] at eq
    have vs : missing T V=insert x S := by
      ext y
      have nb : y.val ≠ b := fun e => notT (e ▸ y.prop)
      rw [←miss,mem_insert,mem_missing,mem_missing,eq,mem_insert,mem_erase]
      simp only [nb,false_or,not_and]
      grind
    obtain ⟨p,hp⟩ := tw
    refine ⟨V,⟨vs,⟨p.concat (exchange_adj hx ((part U sub).1.mp hx) eq),?_⟩⟩,eq⟩
    rw [SimpleGraph.Walk.length_concat,hp,miss,vs,card_insert_of_notMem fresh]
  let f (U : Tri n) (h : U∈A) := (forward U h).choose
  have bits (U : Tri n) (h : U∈A) := (forward U h).choose_spec
  change B.ncard=A.ncard
  symm
  apply Set.ncard_congr f (fun U h => (bits U h).1)
  · intro U V hU hV same
    have undo (W : Tri n) (hw : W∈A) : insert x.val ((f W hw).val.erase b)=W.val := by
      have ms := hw.1
      have sub : missing T W ⊆ insert x S := ms ▸ subset_insert ..
      have hx : x.val∈W.val := by by_contra h;exact fresh (ms ▸ (mem_missing ..).mpr h)
      exact undo_exchange hx ((part W sub).1.mp hx) (bits W hw).2
    exact Subtype.ext ((undo U hU).symm.trans (same ▸ undo V hV))
  · intro V hV
    obtain ⟨miss,tight⟩ := hV
    have sub : missing T V ⊆ insert x S := miss ▸ Subset.rfl
    have away : x.val∉V.val := (mem_missing ..).mp (miss ▸ mem_insert_self ..)
    have bv : b∈V.val := by by_contra h;exact away ((part V sub).1.mpr h)
    obtain ⟨U,eq⟩ := (part V sub).2
    rw [if_neg away] at eq
    have um : missing T U=S := by rw [miss_remove T notT eq,miss,erase_insert fresh]
    have hU : U∈A := ⟨um,tight_remove hn T S x b notT part V U tight sub away eq⟩
    exact ⟨U,hU,Subtype.ext ((bits U hU).2.trans (undo_exchange bv away eq))⟩

end AssociaSparse


namespace AssociaCells
open AssociaTrees AssociaSparse AssociaPurity OMA.S_mo_511219 Finset BinaryTree
open scoped Classical

private def Edge (t : BT) (a u v : ℕ) := u+1=v ∨ (u,v)∈arcs t a

private theorem classify {l r : BT} {a u v} (h : Edge (.node () l r) a u v) :
    u+1=v ∨ (u=a ∧ v=a+width l+width r) ∨
    ((u,v)∈arcs l a ∧ v ≤ a+width l) ∨
    ((u,v)∈arcs r (a+width l) ∧ a+width l ≤ u) := by
  rcases h with h|h
  · exact .inl h
  simp only [arcs,mem_insert,mem_union,Prod.mk.injEq] at h
  rcases h with h|h|h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl ⟨h,(bounds h).2.2⟩))
  · exact .inr (.inr (.inr ⟨h,(bounds h).1⟩))

private theorem tri_face {t : BT} {a u v w} (hu : a≤u) (hw : w≤a+width t)
    (uv : u<v) (vw : v<w) (i : Edge t a u v) (j : Edge t a v w) (k : Edge t a u w) :
    {(u,w),(u,v),(v,w)} ∈ faceTriples t a := by
  induction t generalizing a with
  | nil => simp at hw;omega
  | node z l r il ir =>
    cases z
    rw [width_node] at hw
    simp only [faceTriples,List.mem_cons,List.mem_append]
    have R := width_pos r
    have L := width_pos l
    by_cases hl : w≤a+width l
    · have step {b c} (h : Edge (.node () l r) a b c) (bc : b<c) (cL : c≤a+width l) : Edge l a b c := by
        rcases classify h with h|h|⟨m,_⟩|⟨_,h⟩
        · exact .inl h
        · omega
        · exact .inr m
        · omega
      exact .inr (.inl (il hu hl (step i uv (by omega)) (step j vw hl) (step k (by omega) hl)))
    by_cases hr : a+width l≤u
    · have step {b c} (h : Edge (.node () l r) a b c) (bc : b<c) (cL : a+width l≤b) : Edge r (a+width l) b c := by
        rcases classify h with h|h|⟨_,h⟩|⟨m,_⟩
        · exact .inl h
        · omega
        · omega
        · exact .inr m
      exact .inr (.inr (ir hr (by omega) (step i uv hr) (step j vw (by omega)) (step k (by omega) hr)))
    have out : u=a ∧ w=a+width l+width r := by
      rcases classify k with h|h|⟨_,h⟩|⟨_,h⟩ <;> omega
    have mid : v=a+width l := by
      rcases classify i with h|h|⟨_,h⟩|⟨_,h⟩ <;> rcases classify j with h'|h'|⟨_,h'⟩|⟨_,h'⟩ <;> omega
    rw [out.1,out.2,mid]
    exact .inl rfl

private theorem tri_face_present {n} {t : BT} {w : width t+1=n} {u v z : Fin n}
    (i : Present (triOf t w) u v) (j : Present (triOf t w) v z) (k : Present (triOf t w) u z) :
    {natPair (u,z),natPair (u,v),natPair (v,z)} ∈ faceTriples t 0 := by
  have E {b c : Fin n} (h : Present (triOf t w) b c) : Edge t 0 b.val c.val := by
    rcases h with h|h|h
    · exact .inr (mem_filter.mp h).2.2
    · exact .inl h
    · rcases h with ⟨hb,hc,lt⟩
      change b.val=0 at hb
      change c.val+1=n at hc
      have HH : c.val=width t := by omega
      rw [hb,HH]
      by_cases eq : width t=1
      · exact .inl (by omega)
      · have := width_pos t
        exact .inr (by simpa using outer_mem (a:=0) (t:=t) (by omega))
  exact tri_face (Nat.zero_le _) (by have := z.isLt;omega) (Fin.lt_def.mp (increasing i))
    (Fin.lt_def.mp (increasing j)) (E i) (E j) (E k)


private def Swaps {n} (U : Tri n) (e f : Fin n × Fin n) : Prop :=
    (e∈U.val ↔ f∉U.val) ∧ (e∈U.val → ∃ V : Tri n, V.val=insert f (U.val.erase e)) ∧
      (f∈U.val → ∃ V : Tri n, V.val=insert e (U.val.erase f))

private theorem swaps_symm {n} {U : Tri n} {e f} (h : Swaps U e f) : Swaps U f e :=
  ⟨by have h' := h.1; tauto,h.2.2,h.2.1⟩

private theorem quad_swaps {n} (U : Tri n) {a b c d : Fin n}
    (ab : Present U a b) (bc : Present U b c) (cd : Present U c d) (ad : Present U a d) :
    Swaps U (a,c) (b,d) := by
  have lt₁ := increasing ab;have lt₂ := increasing bc;have lt₃ := increasing cd
  have cross : Crosses (a,c) (b,d) := Or.inl ⟨lt₁,lt₂,lt₃⟩
  have Dg {z y : Fin n × Fin n} (h : Crosses z y) : IsDiag n z := by
    have := y.1.isLt;have := y.2.isLt
    simp only [Crosses,Fin.lt_def] at h
    unfold IsDiag;omega
  have clean {p q} (side : Present U p q) {z : Fin n × Fin n} (hz : z∈U.val) : ¬Crosses z (p,q) := by
    obtain ⟨a,b⟩ := z
    have H := compat (.inl hz) side
    exact fun h => h.elim H.1 H.2
  have only {z} (mem : z∈U.val) :
      (Crosses (a,c) z → z=(b,d)) ∧ (Crosses (b,d) z → z=(a,c)) := by
    have h₁ := clean ab mem;have h₂ := clean bc mem;have h₃ := clean cd mem;have h₄ := clean ad mem
    simp only [Crosses,Fin.lt_def] at *
    constructor <;> intro h <;> apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
  have pure (V : Tri n) : V.val.card=U.val.card := by
    have hn : 3 ≤ n := by have := d.isLt; simp only [Fin.lt_def] at *; omega
    rw [triangulation_card hn V,triangulation_card hn U]
  refine ⟨⟨fun h k => U.prop.2.1 _ h _ k cross,?_⟩,?_,?_⟩
  · intro h
    by_contra no
    obtain ⟨z,hz,hit⟩ := U.prop.2.2 _ (Dg cross) no
    exact h ((only hz).1 hit ▸ hz)
  · exact fun h => AssocPivot.exchange U _ _ pure h (Dg cross.symm) cross.symm (fun _ m => (only m).2)
  · exact fun h => AssocPivot.exchange U _ _ pure h (Dg cross) cross (fun _ m => (only m).1)

theorem isolated_partner {n} (t : BT) (w : width t+1=n)
    (S : Finset ↥(triOf t w).val) (x : ↥(triOf t w).val) (_hx : x∉S)
    (iso : ∀ y∈S, ¬(cellGraph (triOf t w) t).Adj x y) :
    ∃ b, b∉(triOf t w).val ∧ ∀ U : Tri n, missing (triOf t w) U ⊆ insert x S →
    (x.val∈U.val ↔ b∉U.val) ∧ ∃ V : Tri n,
      V.val = if x.val∈U.val then insert b (U.val.erase x.val) else insert x.val (U.val.erase b) := by
  classical
  let T := triOf t w
  obtain ⟨⟨l,r⟩,mem⟩ := x
  let X : ↥T.val := ⟨(l,r),mem⟩
  have diag := T.prop.1 _ mem
  have rlt := r.isLt
  have gap : l.val+2≤r.val := diag.1
  let start : Fin n := ⟨0,by omega⟩
  let stop : Fin n := ⟨n-1,by omega⟩
  have root : Present T start stop := .inr (.inr
    ⟨rfl,by dsimp [stop];omega,by change 0<n-1;omega⟩)
  have diff : (start,stop) ≠ (l,r) := by
    rintro eq
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj eq
    apply diag.2
    exact ⟨h₁ ▸ rfl,by rw [←h₂];dsimp [stop];omega⟩
  obtain ⟨p,lp,pr,lpS,prS⟩ := split_point T (.inl mem) gap
  have inn := tri_face_present lpS prS (.inl mem)
  have protect {U : Tri n} (sub : missing T U ⊆ insert X S) {u v : Fin n}
      (side : Present T u v) (ne : (l,r)≠(u,v)) {C}
      (face : C∈faceTriples t 0) (eC : natPair (l,r)∈C) (fC : natPair (u,v)∈C) :
      Present U u v := by
    rcases side with hm|hs
    · left
      by_contra no
      let Y : ↥T.val := ⟨(u,v),hm⟩
      have ym : Y∈missing T U := mem_filter.mpr ⟨mem_univ _,no⟩
      have neq : X≠Y := fun z => ne (congrArg Subtype.val z)
      have adj : (cellGraph T t).Adj X Y :=
        ⟨neq,.inl ⟨fun h => ne (natPair.injective h),C,face,eC,fC⟩⟩
      exact iso Y ((mem_insert.mp (sub ym)).resolve_left neq.symm) adj
    · exact .inr hs
  have finish {b} (cross : Crosses (l,r) b) (sw : ∀ U : Tri n, missing T U ⊆ insert X S → Swaps U (l,r) b) :
      b∉T.val ∧ ∀ U : Tri n, missing T U ⊆ insert X S →
        ((l,r)∈U.val ↔ b∉U.val) ∧ ∃ V : Tri n,
          V.val = if (l,r)∈U.val then insert b (U.val.erase (l,r)) else insert (l,r) (U.val.erase b) := by
    refine ⟨fun h => T.prop.2.1 _ mem _ h cross,?_⟩
    intro U sub
    have H := sw U sub
    refine ⟨H.1,?_⟩
    split_ifs with h
    · exact H.2.1 h
    · exact H.2.2 (by have := H.1;tauto)
  obtain ⟨q,ql,qlS,qrS⟩|⟨q,rq,lqS,rqS⟩ := AssociaPartner.parent_triangle T mem root
    (show start ≤ l from Nat.zero_le _) (show r ≤ stop by change r.val≤n-1;omega) diff
  · refine ⟨(q,p),finish (.inr ⟨ql,lp,pr⟩) ?_⟩
    have out := tri_face_present qlS (.inl mem) qrS
    intro U sub
    apply swaps_symm
    apply quad_swaps U
    · exact protect sub qlS (by simp; grind) out (by simp) (by simp)
    · exact protect sub lpS (by simp; grind) inn (by simp) (by simp)
    · exact protect sub prS (by simp; grind) inn (by simp) (by simp)
    · exact protect sub qrS (by simp; grind) out (by simp) (by simp)
  · refine ⟨(p,q),finish (.inl ⟨lp,pr,rq⟩) ?_⟩
    have out := tri_face_present (.inl mem) rqS lqS
    intro U sub
    apply quad_swaps U
    · exact protect sub lpS (by simp; grind) inn (by simp) (by simp)
    · exact protect sub prS (by simp; grind) inn (by simp) (by simp)
    · exact protect sub rqS (by simp; grind) out (by simp) (by simp)
    · exact protect sub lqS (by simp; grind) out (by simp) (by simp)

end AssociaCells


namespace AssociaSparse
open AssociaCells AssociaTrees OMA.S_mo_511219

/-- Adding a diagonal isolated from the current deletion set leaves the number
of minimum-length endpoints with precisely that deletion set unchanged. -/
theorem minFiber_insert_isolated {n} (hn : 3 ≤ n) (t : BT) (w : width t+1=n)
    (S : Finset ↥(triOf t w).val) (x : ↥(triOf t w).val) (hx : x∉S)
    (iso : ¬∃ y∈S, (cellGraph (triOf t w) t).Adj x y) :
    minFiber (triOf t w) (insert x S) = minFiber (triOf t w) S := by
  obtain ⟨b,nb,part⟩ := isolated_partner t w S x hx (fun y hy adj => iso ⟨y,hy,adj⟩)
  exact minFiber_insert_of_partner hn _ _ _ hx b nb part

end AssociaSparse


namespace AssociaCells
open AssociaTrees BinaryTree Finset
open scoped Classical

private def R (t : BT) (a : ℕ) : Arc := (a,a+width t)
private def proper (t : BT) (a : ℕ) := (arcs t a).erase (R t a)

private theorem root_mem {t : BT} {a} (h : 0<t.numNodes) : R t a ∈ arcs t a :=
  outer_mem (by unfold width;omega)

private theorem proper_card {t : BT} {a} (h : 0<t.numNodes) :
    (proper t a).card = t.numNodes-1 := by rw [proper,card_erase_of_mem (root_mem h),card_arcs]

private theorem subs_left (l r : BT) (a : ℕ) : arcs l a ⊆ proper (.node () l r) a := by
  intro e he
  apply mem_erase.mpr
  refine ⟨?_,mem_insert_of_mem (mem_union_left _ he)⟩
  intro eq
  rw [eq] at he
  have := (bounds he).2.2
  have := width_pos r
  simp only [R,width_node] at *
  omega

private theorem subs_right (l r : BT) (a : ℕ) :
    arcs r (a+width l) ⊆ proper (.node () l r) a := by
  intro e he
  apply mem_erase.mpr
  refine ⟨?_,mem_insert_of_mem (mem_union_right _ he)⟩
  intro eq
  rw [eq] at he
  have := (bounds he).1
  have := width_pos l
  simp only [R] at *
  omega

private theorem left_touch {l r : BT} {a e f} (h : touches l a e f) :
    touches (.node () l r) a e f := by
  obtain ⟨ne,F,hF,he,hf⟩ := h
  exact ⟨ne,F,by simp [faceTriples,hF],he,hf⟩

private theorem right_touch {l r : BT} {a e f} (h : touches r (a+width l) e f) :
    touches (.node () l r) a e f := by
  obtain ⟨ne,F,hF,he,hf⟩ := h
  exact ⟨ne,F,by simp [faceTriples,hF],he,hf⟩

private theorem three_touch (l r : BT) (a : ℕ) :
    let t := BinaryTree.node () l r
    touches t a (R t a) (R l a) ∧ touches t a (R t a) (R r (a+width l)) ∧
      touches t a (R l a) (R r (a+width l)) := by
  dsimp only
  let C : Finset Arc := {(a,a+width l+width r),(a,a+width l),(a+width l,a+width l+width r)}
  have mem : C ∈ faceTriples (.node () l r) a := List.mem_cons_self ..
  have root : R (.node () l r) a ∈ C := by simp [R,C,add_assoc]
  have lf : R l a ∈ C := by simp [R,C]
  have rt : R r (a+width l) ∈ C := by simp [R,C]
  have w₁ := width_pos l; have w₂ := width_pos r
  refine ⟨⟨?_,C,mem,root,lf⟩,⟨?_,C,mem,root,rt⟩,⟨?_,C,mem,lf,rt⟩⟩ <;>
    simp only [R,width_node,ne_eq,Prod.mk.injEq] <;> omega

private theorem root_touches_child {t : BT} (a : ℕ) (many : 2 ≤ t.numNodes) :
    ∃ f ∈ proper t a, touches t a (R t a) f := by
  cases t with
  | nil => simp at many
  | node u l r =>
    cases u
    by_cases hl : 0<l.numNodes
    · exact ⟨_,subs_left l r a (root_mem hl),(three_touch l r a).1⟩
    · have hr : 0<r.numNodes := by simp only [numNodes] at many;omega
      exact ⟨_,subs_right l r a (root_mem hr),(three_touch l r a).2.1⟩

/-- Every nonroot edge in the tree touches its parent edge at a triangle. -/
private theorem touches_up {t : BT} {a e} (he : e∈proper t a) :
    ∃ f ∈ arcs t a, touches t a e f := by
  induction t generalizing a e with
  | nil => simp [proper,arcs] at he
  | node u l r il ir =>
    cases u
    obtain ⟨ne,hm⟩ := mem_erase.mp he
    simp only [arcs,mem_insert,mem_union] at hm
    rcases hm with eq|hm|hm
    · exact False.elim (ne (by simpa [R,add_assoc] using eq))
    · by_cases eq : e=R l a
      · exact ⟨_,root_mem (by simp), eq ▸ touches_symm (three_touch l r a).1⟩
      · obtain ⟨f,hf,h⟩ := il (mem_erase.mpr ⟨eq,hm⟩)
        exact ⟨f,mem_of_mem_erase (subs_left l r a hf),left_touch h⟩
    · by_cases eq : e=R r (a+width l)
      · exact ⟨_,root_mem (by simp), eq ▸ touches_symm (three_touch l r a).2.1⟩
      · obtain ⟨f,hf,h⟩ := ir (mem_erase.mpr ⟨eq,hm⟩)
        exact ⟨f,mem_of_mem_erase (subs_right l r a hf),right_touch h⟩

/-- Removing the outer edge still leaves no isolated proper edge as soon as
there are at least two proper edges. Sibling edges touch across their shared triangle. -/
private theorem active_full (t : BT) (a : ℕ) (many : 3 ≤ t.numNodes) :
    active t a (proper t a) = proper t a := by
  ext e
  constructor
  · exact fun h => (mem_filter.mp h).1
  · intro he
    apply mem_filter.mpr
    refine ⟨he,?_⟩
    cases t with
    | nil => simp at many
    | node u l r =>
      cases u
      obtain ⟨ne,hh⟩ := mem_erase.mp he
      simp only [arcs,mem_insert,mem_union] at hh
      simp only [numNodes] at many
      rcases hh with eq|hm|hm
      · exact False.elim (ne (by simpa [R,add_assoc] using eq))
      · by_cases eq : e=R l a
        · by_cases big : 2 ≤ l.numNodes
          · obtain ⟨f,hf,h⟩ := root_touches_child a big
            exact ⟨f,subs_left l r a (mem_of_mem_erase hf),left_touch (eq ▸ h)⟩
          · exact ⟨_,subs_right l r a (root_mem (by omega)), eq ▸ (three_touch l r a).2.2⟩
        · obtain ⟨f,hf,h⟩ := touches_up (mem_erase.mpr ⟨eq,hm⟩)
          exact ⟨f,subs_left l r a hf,left_touch h⟩
      · by_cases eq : e=R r (a+width l)
        · by_cases big : 2 ≤ r.numNodes
          · obtain ⟨f,hf,h⟩ := root_touches_child (a+width l) big
            exact ⟨f,subs_right l r a (mem_of_mem_erase hf),right_touch (eq ▸ h)⟩
          · exact ⟨_,subs_left l r a (root_mem (by omega)), eq ▸ touches_symm (three_touch l r a).2.2⟩
        · obtain ⟨f,hf,h⟩ := touches_up (mem_erase.mpr ⟨eq,hm⟩)
          exact ⟨f,subs_right l r a hf,right_touch h⟩

theorem uncut_bound (t : BT) (a : ℕ) :
    (fiber t a ((arcs t a).erase (a,a+width t))).card ≤
        4^(active t a ((arcs t a).erase (a,a+width t))).card := by
  classical
  let S := proper t a
  change (fiber t a S).card ≤ 4^(active t a S).card
  have totalBound : (fiber t a S).card ≤ catalan t.numNodes := by
    rw [←treesOfNumNodesEq_card_eq_catalan]
    exact card_le_card (filter_subset _ _)
  by_cases big : 3 ≤ t.numNodes
  · rw [show active t a S=S from active_full t a big, show S.card=t.numNodes-1 from proper_card (by omega)]
    apply totalBound.trans
    obtain ⟨m,eq⟩ : ∃ m, t.numNodes=m+1 := ⟨t.numNodes-1,by omega⟩
    rw [eq,Nat.add_sub_cancel]
    have h := Nat.centralBinom_le_four_pow (m+1)
    rw [←succ_mul_catalan_eq_centralBinom,pow_succ] at h
    have step : 4*catalan (m+1) ≤ (m+1+1)*catalan (m+1) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  · have pos : 1 ≤ 4^(active t a S).card := by exact Nat.one_le_pow _ _ (by decide)
    apply le_trans _ pos
    by_cases two : t.numNodes=2
    · have nonempty : S.Nonempty := card_pos.mp (by rw [show S.card=_ from proper_card (by omega),two];decide)
      have sub : fiber t a S ⊆ (treesOfNumNodesEq 2).erase t := by
        intro v hv
        obtain ⟨hw,diff⟩ := mem_fiber.mp hv
        have ne : v ≠ t := by
          rintro rfl
          rw [sdiff_self] at diff
          exact nonempty.ne_empty diff.symm
        have ww : v.numNodes=2 := by unfold width at hw;omega
        exact mem_erase.mpr ⟨ne,mem_treesOfNumNodesEq.mpr ww⟩
      refine (card_le_card sub).trans ?_
      rw [card_erase_of_mem (mem_treesOfNumNodesEq.mpr two),treesOfNumNodesEq_card_eq_catalan]
      norm_num [catalan_eq_centralBinom_div, Nat.centralBinom, Nat.choose]
    · rcases (show t.numNodes=0 ∨ t.numNodes=1 by omega) with h|h <;>
        rw [h] at totalBound <;> simpa using totalBound
end AssociaCells

namespace AssociaSparse
open OMA.S_mo_511219 Finset AssociaGrowth
open scoped Classical

theorem shell_split {n} (hn : 3 ≤ n) (T : Tri n) (G : SimpleGraph ↥T.val)
    (fiber : ∀ S, ((Set.ncard {U : Tri n | missing T U = S} : ℕ):ℝ) ≤ weight G S)
    (k : ℕ) :
    let tight := ∑ S ∈ (univ : Finset ↥T.val).powersetCard k, (minFiber T S : ℝ)
    tight ≤ (s n T k : ℝ) ∧ (s n T k : ℝ) ≤ tight + ∑ j ∈ range k, mass G j := by
  classical
  dsimp only
  let : Fintype (Tri n) := Fintype.ofEquiv {u : Finset (Fin n × Fin n) // IsTriangulation n u} (Equiv.refl _)
  let Q := univ.filter (fun U : Tri n => (assoc n).Reachable T U ∧ (assoc n).dist T U = k)
  let Qj (j : ℕ) := Q.filter (fun U => (missing T U).card=j)
  have card : s n T k = Q.card := by
    rw [←Set.ncard_coe_finset]
    unfold s
    congr 1
    ext; simp [Q]
  have sub (U) (hu : U ∈ Q) : (missing T U).card ≤ k := by
    obtain ⟨p,hp⟩ := (mem_filter.mp hu).2.1.exists_walk_length_eq_dist
    simpa [missing_card,hp,(mem_filter.mp hu).2.2] using missed_le_length hn T p
  have levels := Finset.card_eq_sum_card_fiberwise (s:=Q) (t:=range (k+1))
    (f:=fun U => (missing T U).card) (fun U hu => mem_range.mpr (Nat.lt_succ_of_le (sub U hu)))
  have slices (j) := Finset.card_eq_sum_card_fiberwise (s:=Qj j)
    (t:=(univ : Finset ↥T.val).powersetCard j) (f:=missing T)
    (fun _ h => mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp h).2⟩)
  have last : ((Qj k).card:ℝ) = ∑ S ∈ (univ : Finset ↥T.val).powersetCard k, (minFiber T S : ℝ) := by
    rw [slices,Nat.cast_sum]
    apply sum_congr rfl
    intro S hS
    have cs := (mem_powersetCard.mp hS).2
    congr 1
    rw [←Set.ncard_coe_finset]
    apply congrArg Set.ncard
    ext U
    change U ∈ (Qj k).filter (fun V => missing T V = S) ↔ missing T U = S ∧ Tight T U
    simp only [Qj,Q,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨⟨⟨reach,dist⟩,size⟩,m⟩
      obtain ⟨p,hp⟩ := reach.exists_walk_length_eq_dist
      exact ⟨m,p,hp.trans (dist.trans size.symm)⟩
    · rintro ⟨m,p,hp⟩
      have size : (missing T U).card=k := m ▸ cs
      have reach : (assoc n).Reachable T U := ⟨p⟩
      obtain ⟨w,hw⟩ := reach.exists_walk_length_eq_dist
      have lb : (missing T U).card ≤ (assoc n).dist T U := by
        simpa [missing_card,hw] using missed_le_length hn T w
      exact ⟨⟨⟨reach, le_antisymm ((assoc n).dist_le p |>.trans_eq (hp.trans size)) (size ▸ lb)⟩,size⟩,m⟩
  have cap (j : ℕ) : ((Qj j).card:ℝ) ≤ mass G j := by
    rw [slices,Nat.cast_sum]
    apply sum_le_sum
    intro S _
    apply le_trans _ (fiber S)
    exact_mod_cast (show ((Qj j).filter (fun U => missing T U=S)).card ≤ _ by
      rw [←Set.ncard_coe_finset]
      exact Set.ncard_le_ncard (fun u hu => (mem_filter.mp hu).2) (Set.toFinite _))
  rw [←last,card]
  change Q.card = ∑ j ∈ range (k+1), (Qj j).card at levels
  rw [levels, sum_range_succ, Nat.cast_add, Nat.cast_sum]
  constructor
  · exact le_add_of_nonneg_left (sum_nonneg (fun j _ => Nat.cast_nonneg _))
  · linarith [sum_le_sum (fun j (_ : j ∈ range k) => cap j)]
end AssociaSparse


namespace AssociaSparse
open OMA.S_mo_511219 AssociaTrees AssociaCells AssociaGrowth
open scoped Classical

theorem all_missing_bound {n} (hn : 3 ≤ n) (t : BT) (w : width t+1=n)
    (S : Finset ↥(triOf t w).val) :
    ((Set.ncard {U : Tri n | missing (triOf t w) U=S} : ℕ):ℝ) ≤ weight (cellGraph (triOf t w) t) S :=
  triangulation_cell_bound hn t w (fiber_bound_of_uncut uncut_bound t 0) S

theorem minFiber_le_weight {n} (hn : 3 ≤ n) (t : BT) (w : width t+1=n)
    (S : Finset ↥(triOf t w).val) :
    (minFiber (triOf t w) S : ℝ) ≤ weight (cellGraph (triOf t w) t) S := by
  classical
  let : Finite (Tri n) := inferInstanceAs (Finite {u : Finset (Fin n × Fin n) // IsTriangulation n u})
  apply le_trans _ (all_missing_bound hn t w S)
  exact_mod_cast (Set.ncard_le_ncard (s:={U : Tri n | missing (triOf t w) U=S ∧ Tight (triOf t w) U})
    (fun U h => h.1) (Set.toFinite {U : Tri n | missing (triOf t w) U=S}))

end AssociaSparse


namespace AssociaGrowth

theorem normalize_coupling {d j : ℕ} (hj : j < d) {a b m : ℝ}
    (h : |((j : ℝ) + 1) * b - ((d : ℝ) - j) * a| ≤ 4096 * j * m) :
    |b / (d.choose (j + 1) : ℝ) - a / (d.choose j : ℝ)| ≤
      4096 * j / ((d : ℝ) - j) * (m / (d.choose j : ℝ)) := by
  have hd : 0 < (d : ℝ) - j := sub_pos.mpr (by exact_mod_cast hj)
  have hc : 0 < (d.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hj.le
  have hn : 0 < (d.choose (j + 1) : ℝ) := by exact_mod_cast Nat.choose_pos hj
  have step := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq d j)
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hj.le] at step
  have ratio : b / (d.choose (j + 1) : ℝ) =
      ((j : ℝ) + 1) * b / (((d : ℝ) - j) * d.choose j) := by
    apply (div_eq_div_iff hn.ne' (mul_pos hd hc).ne').2
    linear_combination -b * step
  rw [ratio, show a / (d.choose j : ℝ) =
      (((d : ℝ) - j) * a) / (((d : ℝ) - j) * d.choose j) by
        field_simp, ← sub_div, abs_div, abs_of_pos (mul_pos hd hc)]
  calc
    _ ≤ (4096 * j * m) / (((d : ℝ) - j) * d.choose j) :=
      div_le_div_of_nonneg_right h (mul_pos hd hc).le
    _ = _ := by rw [div_mul_div_comm]

end AssociaGrowth


namespace AssociaGrowth

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def layer (g : Finset V → ℝ) (j : ℕ) : ℝ :=
  ∑ S ∈ (univ : Finset V).powersetCard j, g S

/-- Only vertices adjacent to the old set can contribute a nonzero change. -/
private theorem local_variation
    (G : SimpleGraph V) [DecidableRel G.Adj] (deg : ∀ x, G.degree x ≤ 4)
    (g : Finset V → ℝ) (hn : ∀ S, 0 ≤ g S) (hb : ∀ S, g S ≤ weight G S)
    (stable : ∀ S x, x ∉ S → (¬ ∃ y ∈ S, G.Adj x y) → g (insert x S) = g S)
    (S : Finset V) :
    ∑ x ∈ univ \ S, |g (insert x S) - g S| ≤ 4096 * S.card * weight G S := by
  let D := univ \ S
  let B := D.filter (fun x => ∃ y ∈ S, G.Adj x y)
  have contain : B ⊆ S.biUnion (fun y => G.neighborFinset y) := by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := (mem_filter.mp hx).2
    exact mem_biUnion.mpr ⟨y,hy,(G.mem_neighborFinset _ _).mpr hxy.symm⟩
  have size : B.card ≤ 4 * S.card := calc
    _ ≤ _ := card_le_card contain
    _ ≤ ∑ y ∈ S, (G.neighborFinset y).card := card_biUnion_le
    _ ≤ ∑ _ ∈ S, 4 := sum_le_sum fun y _ => deg y
    _ = _ := by simp [mul_comm]
  have wpos : 0 ≤ weight G S := (hn S).trans (hb S)
  calc
    _ ≤ ∑ x ∈ D, if ∃ y ∈ S, G.Adj x y then 1024 * weight G S else 0 := by
      apply sum_le_sum
      intro x hx
      by_cases bad : ∃ y ∈ S, G.Adj x y
      · rw [if_pos bad, abs_le]
        have hext := (hb (insert x S)).trans (weight_insert_le G deg S x)
        constructor <;> linarith [hn (insert x S), hn S, hb S]
      · simp [bad, stable S x (mem_sdiff.mp hx).2 bad]
    _ = (B.card : ℝ) * (1024 * weight G S) := by
      rw [← sum_filter]; simp [B]
    _ ≤ _ := by
      have nb : (B.card : ℝ) ≤ 4 * S.card := by exact_mod_cast size
      calc
        _ ≤ (4*S.card:ℝ) * (1024*weight G S) :=
          mul_le_mul_of_nonneg_right nb (by positivity)
        _ = _ := by ring

theorem layer_coupling_raw
    (G : SimpleGraph V) [DecidableRel G.Adj] (deg : ∀ x, G.degree x ≤ 4)
    (g : Finset V → ℝ) (hn : ∀ S, 0 ≤ g S) (hb : ∀ S, g S ≤ weight G S)
    (stable : ∀ S x, x ∉ S → (¬ ∃ y ∈ S, G.Adj x y) → g (insert x S) = g S)
    {j : ℕ} (hj : j < Fintype.card V) :
    |((j:ℝ)+1)*layer g (j+1) - ((Fintype.card V:ℝ)-j)*layer g j| ≤ 4096*j*mass G j := by
  let A := (univ : Finset V).powersetCard j
  have constSum : (∑ S ∈ A, ∑ _x ∈ univ \ S, g S) = ((Fintype.card V:ℝ)-j)*layer g j := by
    unfold layer; rw [mul_sum]; apply sum_congr rfl
    intro S hS
    have nd : (univ \ S).card = Fintype.card V - j := by
      simp [card_sdiff_of_subset, (mem_powersetCard.mp hS).2]
    simp [nd, Nat.cast_sub hj.le]
  have newSum : (∑ S ∈ A, ∑ x ∈ univ \ S, g (insert x S)) = ((j:ℝ)+1)*layer g (j+1) := by
    simpa only [layer, A, Nat.cast_add, Nat.cast_one] using sum_insert_layer j g
  rw [← constSum, ← newSum, ← sum_sub_distrib]
  calc
    _ ≤ ∑ S ∈ A, |(∑ x ∈ univ \ S, g (insert x S)) - ∑ _x ∈ univ \ S, g S| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ S ∈ A, 4096*j*weight G S := by
      apply sum_le_sum
      intro S hS
      rw [← sum_sub_distrib]
      apply (abs_sum_le_sum_abs _ _).trans
      simpa only [(mem_powersetCard.mp hS).2] using local_variation G deg g hn hb stable S
    _ = _ := (mul_sum ..).symm


/-- Uniformly sample a set of size `j` and one of its outside vertices.
The resulting extension is uniform on the next layer. -/
theorem layer_coupling
    (G : SimpleGraph V) [DecidableRel G.Adj] (deg : ∀ x, G.degree x ≤ 4)
    (g : Finset V → ℝ) (hn : ∀ S, 0 ≤ g S) (hb : ∀ S, g S ≤ weight G S)
    (stable : ∀ S x, x ∉ S → (¬ ∃ y ∈ S, G.Adj x y) → g (insert x S) = g S)
    {j : ℕ} (hj : j < Fintype.card V) :
    |layer g (j+1) / ((Fintype.card V).choose (j+1) : ℝ) -
      layer g j / ((Fintype.card V).choose j : ℝ)| ≤
      4096*j/((Fintype.card V:ℝ)-j)*(mass G j / ((Fintype.card V).choose j : ℝ)) :=
  normalize_coupling hj (layer_coupling_raw G deg g hn hb stable hj)

end AssociaGrowth



namespace AssociaSparse
open Finset

private theorem quad_params (d k : ℕ) (big : 100000*(k+1)^2 ≤ d) :
    0 < (d:ℝ) ∧ 4*((k:ℝ)+1) ≤ d ∧ 100000*((k:ℝ)+1)^2 ≤ d := by
  have h : 100000*((k:ℝ)+1)^2 ≤ d := by exact_mod_cast big
  have h' : (k:ℝ)+1 ≤ ((k:ℝ)+1)^2 := by nlinarith [sq_nonneg (k:ℝ), Nat.cast_nonneg (α:=ℝ) k]
  exact ⟨by nlinarith [sq_nonneg (k:ℝ), Nat.cast_nonneg (α:=ℝ) k], by nlinarith, h⟩

private theorem quad_ratio {d k j : ℕ} (big : 100000*(k+1)^2 ≤ d) (hj : j<k+1) :
    ((j:ℝ)+1)/((d:ℝ)-j) ≤ 2*((k:ℝ)+1)/d := by
  obtain ⟨hd, h4, _⟩ := quad_params d k big
  have hj' : (j:ℝ)+1 ≤ (k:ℝ)+1 := by exact_mod_cast (by omega : j+1≤k+1)
  calc
    _ ≤ ((k:ℝ)+1)/(d/2) :=
      div_le_div₀ (by positivity) hj' (by positivity) (by linarith)
    _ = _ := by ring

theorem quad_growth_step {d k j : ℕ} (big : 100000*(k+1)^2 ≤ d) (hj : j<k+1) :
    4096*(j:ℝ)/((d:ℝ)-j)*2 ≤ 16384*((k:ℝ)+1)/d := by
  obtain ⟨_,h4,_⟩ := quad_params d k big
  have jle : (j:ℝ) ≤ k := by exact_mod_cast (by omega : j≤k)
  have bound := (div_le_div_of_nonneg_right (show (j:ℝ) ≤ j+1 by linarith)
    (show 0≤(d:ℝ)-j by linarith)).trans (quad_ratio big hj)
  calc
    _ = 8192*((j:ℝ)/((d:ℝ)-j)) := by ring
    _ ≤ 8192*(2*((k:ℝ)+1)/d) := by linarith
    _ = _ := by ring

theorem quad_product (d k t : ℕ) (big : 100000*(k+1)^2 ≤ d) (ht : t≤k+1) :
    (∏ i ∈ range t, (1+growth d i)) ≤ 2 := by
  obtain ⟨hd,h4,hbig⟩ := quad_params d k big
  have htk : (t:ℝ) ≤ (k:ℝ)+1 := by exact_mod_cast ht
  have inc (i : ℕ) (hi : i ∈ range t) :
      0 ≤ growth d i ∧ growth d i ≤ 8192*((k:ℝ)+1)/d := by
    have hik : i<k+1 := lt_of_lt_of_le (mem_range.mp hi) ht
    have hi' : (i:ℝ) ≤ k := by exact_mod_cast (by omega : i≤k)
    have pos : 0 ≤ (i:ℝ)/((d:ℝ)-i) := div_nonneg (by positivity) (by linarith)
    have bound := quad_growth_step big hik
    unfold growth
    constructor
    · exact div_nonneg (by positivity) (by linarith)
    · linear_combination (norm:=(ring_nf;norm_num)) bound/2 + 4*pos
  have sum_bound : (∑ i ∈ range t, growth d i) ≤ 1/2 := calc
    _ ≤ ∑ _i ∈ range t, 8192*((k:ℝ)+1)/d := sum_le_sum (fun i hi => (inc i hi).2)
    _ = (t:ℝ)*(8192*((k:ℝ)+1)/d) := by simp
    _ ≤ ((k:ℝ)+1)*(8192*((k:ℝ)+1)/d) := mul_le_mul_of_nonneg_right htk (by positivity)
    _ ≤ _ := by rw [←mul_div_assoc,div_le_iff₀ hd]; nlinarith [sq_nonneg ((k:ℝ)+1)]
  calc
    _ ≤ ∏ i ∈ range t, Real.exp (growth d i) := prod_le_prod
      (fun i hi => by linarith [(inc i hi).1])
      (fun i _ => by simpa [add_comm] using Real.add_one_le_exp (growth d i))
    _ = Real.exp (∑ i ∈ range t, growth d i) := (Real.exp_sum _ _).symm
    _ ≤ 2 := (Real.le_log_iff_exp_le (by norm_num)).mp (by linarith [Real.log_two_gt_d9])

theorem quad_preceding (d k t : ℕ) (big : 100000*(k+1)^2 ≤ d) (ht : t≤k+1) :
    (∑ j ∈ range t, (d.choose j:ℝ)*2) ≤ (d.choose t:ℝ)*(8*((k:ℝ)+1)/d) := by
  obtain ⟨hd,h4,_⟩ := quad_params d k big
  have small : 8*((k:ℝ)+1)/d ≤ 2 := by rw [div_le_iff₀ hd];linarith
  induction t with
  | zero => simp; positivity
  | succ t ih =>
    have ht' : t<k+1 := by omega
    have ti : (t:ℝ) ≤ k := by exact_mod_cast (by omega : t≤k)
    have tn : t≤d := by exact_mod_cast (by linarith : (t:ℝ) ≤ d)
    have pos : 0 < (d:ℝ)-t := by linarith
    have ratio : (d.choose t:ℝ) ≤ (2*((k:ℝ)+1)/d)*(d.choose (t+1):ℝ) := by
      have h : (d.choose (t+1):ℝ)*((t:ℝ)+1) = (d.choose t:ℝ)*((d:ℝ)-t) := by
        rw [←Nat.cast_sub tn];exact_mod_cast Nat.choose_succ_right_eq d t
      calc
        _ = (((t:ℝ)+1)/((d:ℝ)-t))*(d.choose (t+1):ℝ) := by field_simp; linarith
        _ ≤ _ := mul_le_mul_of_nonneg_right (quad_ratio big ht') (by positivity)
    rw [sum_range_succ]
    calc
      _ ≤ (d.choose t:ℝ)*(8*((k:ℝ)+1)/d)+(d.choose t:ℝ)*2 :=
        add_le_add (ih (by omega)) le_rfl
      _ ≤ (d.choose t:ℝ)*2+(d.choose t:ℝ)*2 := by
        gcongr
      _ ≤ _ := by linear_combination (norm:=(ring_nf;norm_num)) 4*ratio

end AssociaSparse


namespace AssociaSparse

/-- Strict binomial curvature survives an additive error in consecutive normalized shells.
The central normalized count may be arbitrarily far above one. -/
theorem neighbor_margin (d k lo mid hi : ℕ) (hk : 1 ≤ k) (hkd : k+1 ≤ d)
    (middle : d.choose k ≤ mid) (e : ℝ) (he : 0 ≤ e) (budget : 4*((k:ℝ)+1)*e ≤ 1)
    (left : (lo:ℝ)/d.choose (k-1) ≤ (mid:ℝ)/d.choose k + e)
    (right : (hi:ℝ)/d.choose (k+1) ≤ (mid:ℝ)/d.choose k + e) : lo*hi < mid^2 := by
  have cp (j : ℕ) (hj : j≤d) : 0<(d.choose j:ℝ) := by exact_mod_cast Nat.choose_pos hj
  let H : ℝ := mid/d.choose k
  have hp := cp k (by omega)
  have one : 1≤H := (one_le_div hp).2 (by exact_mod_cast middle)
  have Hpos : 0<H := by linarith
  have shift : H+e ≤ H*(1+e) := by nlinarith [mul_nonneg (sub_nonneg.mpr one) he]
  have stepL : (lo:ℝ) ≤ (d.choose (k-1):ℝ)*(H*(1+e)) := by
    rw [mul_comm]; exact (div_le_iff₀ (cp _ (by omega))).1 (left.trans shift)
  have stepR : (hi:ℝ) ≤ (d.choose (k+1):ℝ)*(H*(1+e)) := by
    rw [mul_comm]; exact (div_le_iff₀ (cp _ hkd)).1 (right.trans shift)
  have pr : (lo:ℝ)*hi ≤ ((d.choose (k-1):ℝ)*d.choose (k+1))*(H*(1+e))^2 := by
    simpa only [sq,mul_mul_mul_comm] using
      mul_le_mul stepL stepR (Nat.cast_nonneg hi) (by positivity)
  have bin : ((k:ℝ)+1)*((d.choose (k-1):ℝ)*d.choose (k+1)) ≤ k*(d.choose k:ℝ)^2 := by
    exact_mod_cast choose_margin d k hk
  have ke : 0 ≤ (k:ℝ)*e := by positivity
  have ee : e ≤ 1 := by linarith
  have sq : (k:ℝ)*e^2 ≤ k*e := by
    have h := mul_nonneg ke (sub_nonneg.mpr ee); nlinarith
  have shape : (k:ℝ)*(1+e)^2 < k+1 := by nlinarith
  have eq : (d.choose k:ℝ)*H=mid := by dsimp [H]; field_simp
  have res : ((k:ℝ)+1)*((lo:ℝ)*hi) < ((k:ℝ)+1)*(mid:ℝ)^2 := calc
    _ ≤ ((k:ℝ)+1)*(((d.choose (k-1):ℝ)*d.choose (k+1))*(H*(1+e))^2) :=
      mul_le_mul_of_nonneg_left pr (by positivity)
    _ ≤ (k*(d.choose k:ℝ)^2)*(H*(1+e))^2 := by
      rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right bin (sq_nonneg _)
    _ = k*(1+e)^2*((d.choose k:ℝ)*H)^2 := by ring
    _ < ((k:ℝ)+1)*((d.choose k:ℝ)*H)^2 := mul_lt_mul_of_pos_right shape (by positivity)
    _ = _ := by rw [eq]
  exact_mod_cast (lt_of_mul_lt_mul_left res (by positivity : 0≤(k:ℝ)+1))

/-- Combining an adjacent-layer estimate and one-sided lower-layer tail. -/
theorem quadratic_comparison (d k : ℕ) (s : ℕ → ℕ) (u : ℕ → ℝ)
    (hk : 1≤k) (large : 100000*(k+1)^2 ≤ d) (middle : d.choose k ≤ s k)
    (lower : ∀ j ≤ k+1, u j ≤ (s j:ℝ)/d.choose j)
    (upper : ∀ j ≤ k+1, (s j:ℝ)/d.choose j ≤ u j+8*((k:ℝ)+1)/d)
    (adj : ∀ j < k+1, |u (j+1)-u j| ≤ 16384*((k:ℝ)+1)/d) :
    s (k-1)*s (k+1) < (s k)^2 := by
  let K : ℝ := (k:ℝ)+1
  have kpos : 0<K := by dsimp [K]; positivity
  have big : 100000*K^2 ≤ (d:ℝ) := by dsimp [K]; exact_mod_cast large
  have dp : (0:ℝ)<d := lt_of_lt_of_le (by positivity) big
  have rng : k+1≤d := by nlinarith [Nat.le_self_pow (by decide : 2≠0) (k+1)]
  have left := (abs_le.mp (adj (k-1) (by omega))).1
  rw [show k-1+1=k by omega] at left
  have right := (abs_le.mp (adj k (by omega))).2
  apply neighbor_margin d k _ _ _ hk rng middle (16392*K/d) (by positivity)
  · change 4*K*(16392*K/d) ≤ 1
    rw [←mul_div_assoc,div_le_iff₀ dp,one_mul]
    nlinarith [sq_nonneg K]
  · have de : 16392*K/d = 8*K/d + 16384*K/d := by ring
    rw [de]; dsimp only [K]
    linarith only [left,lower k (by omega),upper (k-1) (by omega)]
  · have de : 16392*K/d = 8*K/d + 16384*K/d := by ring
    rw [de]; dsimp only [K]
    linarith only [right,lower k (by omega),upper (k+1) le_rfl]

end AssociaSparse


namespace AssociaSparse
open AssociaGrowth Finset
open scoped Classical

/-- For every degree-four interaction graph, an isolated-insertion invariant minimal
fiber controls adjacent shell means to order k/d throughout the quadratic range. -/
theorem quadratic_of_shells {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (deg : ∀ x,G.degree x ≤ 4)
    (g : Finset V → ℝ) (hn : ∀ S,0 ≤ g S) (hb : ∀ S,g S ≤ weight G S)
    (quiet : ∀ S x,x ∉ S → (¬∃ y∈S,G.Adj x y) → g (insert x S) = g S)
    (s : ℕ → ℕ) (k : ℕ) (hk : 1 ≤ k) (large : 100000*(k+1)^2 ≤ Fintype.card V)
    (middle : (Fintype.card V).choose k ≤ s k)
    (split : ∀ t ≤ k+1, layer g t ≤ (s t:ℝ) ∧
      (s t:ℝ) ≤ layer g t + ∑ i∈range t,mass G i) : s (k-1)*s (k+1) < (s k)^2 := by
  let d := Fintype.card V
  let u (j : ℕ) := layer g j / (d.choose j : ℝ)
  have rng : k+1 ≤ d := by change 100000*(k+1)^2 ≤ d at large; nlinarith [Nat.le_self_pow (by decide : 2≠0) (k+1)]
  have pos (j : ℕ) (hj : j≤k+1) : 0 < (d.choose j:ℝ) := by exact_mod_cast Nat.choose_pos (hj.trans rng)
  have bounded (j : ℕ) (hj : j≤k+1) : mass G j ≤ (d.choose j:ℝ)*2 :=
    (growth_bound G deg (hj:=hj.trans rng)).trans
      (mul_le_mul_of_nonneg_left (quad_product d k j large hj) (by positivity))
  apply quadratic_comparison d k s u hk large middle
  · intro j hj; exact div_le_div_of_nonneg_right (split j hj).1 (pos j hj).le
  · intro j hj
    have tail := (sum_le_sum (s:=range j) (fun i hi => bounded i (by have := mem_range.mp hi; omega))).trans
      (quad_preceding d k j large hj)
    have bound := (split j hj).2.trans (add_le_add_right tail _)
    change (s j:ℝ)/d.choose j ≤ layer g j / d.choose j + _
    apply (div_le_iff₀ (pos j hj)).2
    rw [add_mul,div_mul_cancel₀ _ (pos j hj).ne',mul_comm (8*((k:ℝ)+1)/d)]
    exact bound
  · intro j hj
    have hjd : j<d := lt_of_lt_of_le hj rng
    have hpos : 0 ≤ 4096*(j:ℝ)/((d:ℝ)-j) := div_nonneg (by positivity)
      (sub_nonneg.mpr (by exact_mod_cast hjd.le))
    have norm : mass G j/(d.choose j:ℝ) ≤ 2 := (div_le_iff₀ (pos j hj.le)).2 (by simpa only [mul_comm] using bounded j hj.le)
    exact (layer_coupling G deg g hn hb quiet hjd).trans
      ((mul_le_mul_of_nonneg_left norm hpos).trans (quad_growth_step large hj))

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Convenience form for shell decompositions known at every index. -/
theorem quadratic_of_layers (G : SimpleGraph V) [DecidableRel G.Adj] (deg : ∀ x, G.degree x≤4)
    (g : Finset V → ℝ) (hn : ∀ S,0≤g S) (hb : ∀ S,g S≤weight G S)
    (stable : ∀ S x, x∉S → (¬∃ y∈S,G.Adj x y) → g (insert x S)=g S)
    (s : ℕ → ℕ) (k : ℕ) (hk : 1≤k) (big : 100000*(k+1)^2 ≤ Fintype.card V)
    (low : (Fintype.card V).choose k ≤ s k)
    (split : ∀ j, layer g j ≤ (s j : ℝ) ∧ (s j:ℝ) ≤ layer g j + ∑ i ∈ range j,mass G i) :
    s (k-1)*s (k+1)<(s k)^2 :=
  quadratic_of_shells G deg g hn hb stable s k hk big low (fun j _ => split j)

end AssociaSparse



namespace AssociaSparse
noncomputable section
open OMA.S_mo_511219 AssociaTrees AssociaCells AssociaGrowth
open scoped Classical

theorem quadratic_range {n : ℕ} (hn : 3 ≤ n) (T : Tri n) (k : ℕ)
    (hk : 1 ≤ k) (large : 100000*(k+1)^2 ≤ n-3) :
    s n T (k-1)*s n T (k+1) < s n T k ^ 2 := by
  classical
  obtain ⟨t,w,rfl⟩ := surj_triOf hn T
  let T := triOf t w
  let G := cellGraph T t
  let : DecidableRel (cellGraph T t).Adj :=
    inferInstanceAs (DecidableRel (SimpleGraph.fromRel fun d e : ↥T.val => touches t 0 (natPair d.val) (natPair e.val)).Adj)
  let g : Finset ↥T.val → ℝ := fun S => minFiber T S
  have card : Fintype.card ↥T.val = n-3 := by
    rw [Fintype.card_coe,AssociaPurity.triangulation_card hn T]
  have nonneg (S) : 0 ≤ g S := Nat.cast_nonneg _
  have bound (S) : g S ≤ weight G S := minFiber_le_weight hn t w S
  have stable (S) (x) (hx : x ∉ S) (iso : ¬∃ y∈S, G.Adj x y) :
      g (insert x S)=g S := by
    unfold g
    exact_mod_cast minFiber_insert_isolated hn t w S x hx iso
  have split (j : ℕ) : layer g j ≤ s n T j ∧
      (s n T j : ℝ) ≤ layer g j + ∑ i ∈ Finset.range j, mass G i :=
    shell_split hn T G (all_missing_bound hn t w) j
  have lower : (Fintype.card ↥T.val).choose k ≤ s n T k := by
    rw [card]
    exact shell_binomial_lower hn T k
  have size : 100000*(k+1)^2 ≤ Fintype.card ↥T.val := card ▸ large
  exact quadratic_of_shells G (triangulation_degree T t) g nonneg bound stable (s n T) k hk size lower (fun j _ => split j)

end
end AssociaSparse

theorem OMA.solution : OMA.R_mo_511219_R1_H4_R1.H1 := by
  exact fun _ hn T k hk large => AssociaSparse.quadratic_range hn T k hk large
