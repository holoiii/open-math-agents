import earmetric.Marked
import fan.Formula
import algebra.Sequence

namespace AssociaFibers
open OMA.S_mo_511219 AssociaFan AssociaPurity AssociaSectors AssociaEarMetric Finset
open scoped Classical

noncomputable abbrev raw {n} (U : Tri n) := (nonspokes U).card

def Origin {a b} (U : Tri (AssociaSectors.N a b+1)) : Prop :=
  ∃ V : Tri (AssociaSectors.N a b+1), V.val = insert (0,J a b) (U.val.erase (LL a b, RR a b))

private theorem full (n : ℕ) (hn : 2 ≤ n) (k : ℕ) :
    ((Set.ncard {U : Tri n | raw U=k}:ℕ):ℤ) = NearFan.F n k := by
  have : NeZero n := ⟨by omega⟩
  by_cases large : 3 ≤ n
  · exact AssociaTrees.fan_formula large k
  · have eq : n=2 := by omega
    subst n
    have empty (U : Tri 2) : U.val = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro ⟨x,y⟩ h
      have lt := (U.prop.1 _ h).1
      dsimp at lt; omega
    let U : Tri 2 := ⟨∅,by
      refine ⟨by simp,by simp,?_⟩
      rintro ⟨x,y⟩ dg
      have lt := dg.1
      dsimp at lt; omega⟩
    have zero (S : Tri 2) : raw S=0 := by simp [raw,nonspokes,empty S]
    by_cases hk : k=0
    · subst k; have he : {u : Tri 2 | raw u=0} = {U} := by
        apply Set.ext;intro v; simp only [Set.mem_ofPred_eq,zero,Set.mem_singleton_iff,true_iff]
        exact Subtype.ext ((empty v).trans (empty U).symm)
      rw [he];simp [NearFan.F]
    · have he : {u : Tri 2 | raw u=k} = ∅ := by ext u;simp [zero,Ne.symm hk]
      rw [he];simp [NearFan.F,hk]

private theorem pull {α β : Type*} {P : β → Prop} (e : α ≃ {b // P b}) (w : α→ℕ) (v : β→ℕ)
    (u : ℕ) (h : ∀ a, v (e a).val = w a + 1) :
    Set.ncard {b | P b ∧ v b=u} = Set.ncard {a | w a+1=u} := by
  let f : {a // w a+1=u} ≃ {b // P b ∧ v b=u} :=
    (e.subtypeEquiv (q:=fun b => v b.val=u) (fun a => by rw [h a])).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter P (fun b => v b=u))
  exact (Nat.card_congr f).symm

theorem ear_fiber (a b q : ℕ) :
    ((Set.ncard {U : Tri (AssociaSectors.N a b+1) |
      (LL a b,RR a b) ∈ U.val ∧ raw U=q} : ℕ):ℤ) =
      NearFan.shift (NearFan.F (AssociaSectors.N a b)) 1 q := by
  let e := earEquiv (J a b) (LL a b) (RR a b) rfl rfl (js _ _)
  rw [pull e raw raw q (earEquiv_nonspokes _ _ _ _ _ _)]
  by_cases h : 1 ≤ q
  · have he : {u : Tri (AssociaSectors.N a b) | raw u+1=q} = {u | raw u=q-1} := by apply Set.ext;intro u;change raw u+1=q ↔ raw u=q-1; omega
    rw [he,full _ (by dsimp [AssociaSectors.N];omega)]
    simp [NearFan.shift,h]
  · have he : {u : Tri (AssociaSectors.N a b) | raw u+1=q} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr; intro u h';change raw u+1=q at h';omega
    simp [he,NearFan.shift,h]

private noncomputable def markedEquiv (a b : ℕ) :
    Tri (a+2) × Tri (b+2) ≃ {U : Tri (AssociaSectors.N a b+1) // (LL a b,RR a b) ∈ U.val ∧ Origin (a:=a) (b:=b) U} :=
  (sectorEquiv a b).trans (((earEquiv (J a b) (LL a b) (RR a b) rfl rfl (js _ _)).subtypeEquiv
    (p:=@Marked a b) (q:=fun u : {U : Tri (N a b+1) // (LL a b,RR a b) ∈ U.val} => Origin (a:=a) (b:=b) u.val) (fun t => marked_iff_origin_flip a b t)).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun U : Tri (N a b+1) => (LL a b,RR a b) ∈ U.val) (@Origin a b)))

private theorem markedWeight (a b : ℕ) (s : Tri (a+2) × Tri (b+2)) :
    raw (markedEquiv a b s).val = (raw s.1 + raw s.2) + 1 := by
  change raw ((earEquiv (J a b) (LL a b) (RR a b) rfl rfl (js _ _) (sectorEquiv a b s).val).val) = _
  rcases s with ⟨x,y⟩
  exact (earEquiv_nonspokes (J a b) (LL a b) (RR a b) rfl rfl (js a b) (sectorEquiv a b (x,y)).val).trans
    (congrArg (·+1) (sectorEquiv_nonspokes a b x y))

private noncomputable def convolutionEquiv {α β : Type*} (u : α→ℕ) (v : β→ℕ) (k : ℕ) :
    {s : α×β // u s.1 + v s.2=k} ≃
      (Σ i : Fin (k+1), {a // u a=i.val} × {b // v b=k-i.val}) where
  toFun s := ⟨⟨u s.val.1,by have := s.property;omega⟩, ⟨s.val.1,rfl⟩,⟨s.val.2,by change v s.val.2=k-u s.val.1;have := s.property;omega⟩⟩
  invFun s := ⟨(s.2.1.val,s.2.2.val),by rw [s.2.1.prop,s.2.2.prop]; have := s.1.isLt;omega⟩
  left_inv s := rfl
  right_inv := by
    rintro ⟨⟨i,hi⟩,⟨x,hx⟩,⟨y,hy⟩⟩
    change u x=i at hx
    subst i
    rfl

private theorem convolution (a b k : ℕ) :
    ((Set.ncard {s : Tri (a+2) × Tri (b+2) | raw s.1 + raw s.2 = k}:ℕ):ℤ) =
      NearFan.P (AssociaSectors.N a b+1) (a+2) k := by
  let inst (m : ℕ) : Finite (Tri m) := Finite.of_injective (fun t : Tri m => t.val) Subtype.val_injective
  have h := Nat.card_congr (convolutionEquiv (raw (n:=a+2)) (raw (n:=b+2)) k)
  rw [Nat.card_sigma] at h
  simp only [Nat.card_prod] at h
  change ((Nat.card {s : Tri (a+2) × Tri (b+2) // raw s.1+raw s.2=k}:ℕ):ℤ) = _
  rw [h,Nat.cast_sum]
  unfold NearFan.P
  rw [←Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  rw [Nat.cast_mul]
  change ((Set.ncard {T : Tri (a+2) | raw T=i.val}:ℕ):ℤ) *
     ((Set.ncard {T : Tri (b+2) | raw T=k-i.val}:ℕ):ℤ) = _
  rw [full _ (by omega),full _ (by omega),show AssociaSectors.N a b+1-(a+2)=b+2 by dsimp [AssociaSectors.N];omega]

theorem marked_fiber (a b q : ℕ) :
    ((Set.ncard {U : Tri (AssociaSectors.N a b+1) |
      ((LL a b,RR a b) ∈ U.val ∧ Origin (a:=a) (b:=b) U) ∧ raw U=q} : ℕ):ℤ) =
      NearFan.shift (NearFan.P (AssociaSectors.N a b+1) (a+2)) 1 q := by
  rw [pull (markedEquiv a b) _ raw q (markedWeight a b)]
  by_cases h : 1 ≤ q
  · have he : {s : Tri (a+2) × Tri (b+2) | raw s.1+raw s.2+1=q} = {s | raw s.1+raw s.2=q-1} := by
      apply Set.ext;intro s;change raw s.1 + raw s.2 + 1 = q ↔ raw s.1 + raw s.2 = q-1;omega
    rw [he,convolution]
    simp [NearFan.shift,h]
  · have he : {s : Tri (a+2) × Tri (b+2) | raw s.1+raw s.2+1=q} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr; intro s h';change raw s.1+raw s.2+1=q at h';omega
    simp [he,NearFan.shift,h]

end AssociaFibers
#print axioms AssociaFibers.marked_fiber
