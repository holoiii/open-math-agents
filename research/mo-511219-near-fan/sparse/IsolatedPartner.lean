import sparse.CellsTri
import sparse.Flip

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
#print axioms AssociaCells.isolated_partner
