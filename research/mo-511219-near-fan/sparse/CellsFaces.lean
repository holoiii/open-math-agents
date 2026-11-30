import sparse.CellsSplit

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
