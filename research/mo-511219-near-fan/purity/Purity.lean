import OMAStatements.S_mo_511219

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

#print axioms AssociaPurity.triangulation_of_card
