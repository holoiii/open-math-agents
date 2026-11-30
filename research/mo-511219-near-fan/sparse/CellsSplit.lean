import sparse.CellsBase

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
#print axioms AssociaCells.plug_arcs
