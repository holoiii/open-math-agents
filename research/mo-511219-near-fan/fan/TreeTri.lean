import fan.TreeArcs
import fan.Distance
import ballot.Spine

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
