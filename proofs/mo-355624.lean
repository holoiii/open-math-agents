import OMAStatements.S_mo_355624

/-- carrier: scalar, vector, tensor -/
abbrev TP : Type := ℚ × (Fin 4 → ℚ) × (Fin 4 → Fin 4 → ℚ)

def tmul (x y : TP) : TP :=
  (x.1 * y.1, fun i => x.1 * y.2.1 i + y.1 * x.2.1 i,
    fun i j => x.1 * y.2.2 i j + y.1 * x.2.2 i j + x.2.1 i * y.2.1 j)

theorem tmul_assoc (x y z : TP) : tmul (tmul x y) z = tmul x (tmul y z) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [tmul]; ring
  · funext i; simp only [tmul]; ring
  · funext i j; simp only [tmul]; ring

theorem tmul_add (x y z : TP) : tmul x (y + z) = tmul x y + tmul x z := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [tmul, Prod.fst_add]; ring
  · funext i; simp only [tmul, Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring
  · funext i j; simp only [tmul, Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring

theorem tadd_mul (x y z : TP) : tmul (x + y) z = tmul x z + tmul y z := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [tmul, Prod.fst_add]; ring
  · funext i; simp only [tmul, Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring
  · funext i j; simp only [tmul, Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring

theorem tzero_mul (x : TP) : tmul 0 x = 0 := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [tmul]
  · funext i; simp [tmul]
  · funext i j; simp [tmul]

theorem tmul_zero (x : TP) : tmul x 0 = 0 := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [tmul]
  · funext i; simp [tmul]
  · funext i j; simp [tmul]

theorem tone_mul (x : TP) : tmul (1, 0, 0) x = x := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [tmul]
  · funext i; simp [tmul]
  · funext i j; simp [tmul]

theorem tmul_one (x : TP) : tmul x (1, 0, 0) = x := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [tmul]
  · funext i; simp [tmul]
  · funext i j; simp [tmul]

theorem tsmul_mul (r : ℚ) (x y : TP) : tmul (r • x) y = r • tmul x y := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [tmul, Prod.smul_fst, smul_eq_mul]; ring
  · funext i; simp only [tmul, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; ring
  · funext i j; simp only [tmul, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; ring

theorem tmul_smul (r : ℚ) (x y : TP) : tmul x (r • y) = r • tmul x y := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [tmul, Prod.smul_fst, smul_eq_mul]; ring
  · funext i; simp only [tmul, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; ring
  · funext i j; simp only [tmul, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; ring

theorem tmul_central (a : ℚ) (w : Fin 4 → Fin 4 → ℚ) (y : TP) :
    tmul y (a, 0, w) = tmul (a, 0, w) y := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [tmul]; ring
  · funext i; simp only [tmul, Pi.zero_apply]; ring
  · funext i j; simp only [tmul, Pi.zero_apply]; ring

theorem anti_sum (ω : Fin 4 → Fin 4 → ℚ) (h : ∀ i j, ω i j = -ω j i) :
    ((0, 0, ω) : TP) = ∑ i : Fin 4,
      (tmul (0, Pi.single i 1, 0) (0, fun j => ω i j / 2, 0)
        - tmul (0, fun j => ω i j / 2, 0) (0, Pi.single i 1, 0)) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [tmul, Prod.fst_sum]
  · funext k
    simp [tmul, Prod.fst_sum, Prod.snd_sum]
  · funext k l
    simp only [tmul, Prod.fst_sum, Prod.snd_sum, Prod.fst_sub, Prod.snd_sub, Finset.sum_apply,
      Pi.sub_apply, zero_mul, zero_add, Pi.zero_apply, mul_zero, Pi.single_apply]
    simp only [ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, if_true]
    rw [h l k]
    ring

def TA : Type := TP

instance : Ring TA :=
  { (inferInstanceAs (AddCommGroup TP) : AddCommGroup TA) with
    mul := tmul
    one := ((1, 0, 0) : TP)
    mul_assoc := tmul_assoc
    left_distrib := tmul_add
    right_distrib := tadd_mul
    zero_mul := tzero_mul
    mul_zero := tmul_zero
    one_mul := tone_mul
    mul_one := tmul_one }

instance : Module ℚ TA := inferInstanceAs (Module ℚ TP)

instance : Algebra ℚ TA := Algebra.ofModule tsmul_mul tmul_smul

instance : FiniteDimensional ℚ TA := inferInstanceAs (FiniteDimensional ℚ TP)

theorem ta_mul (x y : TA) : x * y = tmul x y := rfl

theorem ta_finrank : Module.finrank ℚ TA = 21 := by
  show Module.finrank ℚ TP = 21
  simp [Module.finrank_prod, Module.finrank_pi_fintype]

def antiM (c : Fin 6 → ℚ) : Fin 4 → Fin 4 → ℚ :=
  ![![0, c 0, c 1, c 2], ![-c 0, 0, c 3, c 4], ![-c 1, -c 3, 0, c 5], ![-c 2, -c 4, -c 5, 0]]

theorem antiM_anti (c : Fin 6 → ℚ) : ∀ i j, antiM c i j = -antiM c j i := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [antiM]

def antiL : (Fin 6 → ℚ) →ₗ[ℚ] TA where
  toFun c := ((0, 0, antiM c) : TP)
  map_add' c d := by
    show ((0, 0, antiM (c + d)) : TP) = ((0, 0, antiM c) : TP) + ((0, 0, antiM d) : TP)
    refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
    funext i j
    fin_cases i <;> fin_cases j <;> simp [antiM] <;> ring
  map_smul' r c := by
    show ((0, 0, antiM (r • c)) : TP) = r • ((0, 0, antiM c) : TP)
    refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
    funext i j
    fin_cases i <;> fin_cases j <;> simp [antiM]

theorem antiL_inj : Function.Injective antiL := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  have h : antiM c = 0 := congrArg (fun x : TP => x.2.2) hc
  funext m
  fin_cases m
  · simpa [antiM] using congrFun (congrFun h 0) 1
  · simpa [antiM] using congrFun (congrFun h 0) 2
  · simpa [antiM] using congrFun (congrFun h 0) 3
  · simpa [antiM] using congrFun (congrFun h 1) 2
  · simpa [antiM] using congrFun (congrFun h 1) 3
  · simpa [antiM] using congrFun (congrFun h 2) 3

def toTA (x : TP) : TA := x

theorem antiL_range :
    LinearMap.range antiL ≤ Submodule.span ℚ {x : TA | ∃ a b : TA, x = a * b - b * a} := by
  rintro _ ⟨c, rfl⟩
  have e : antiL c = ∑ i : Fin 4,
      (toTA (0, Pi.single i 1, 0) * toTA (0, fun j => antiM c i j / 2, 0)
        - toTA (0, fun j => antiM c i j / 2, 0) * toTA (0, Pi.single i 1, 0)) :=
    anti_sum (antiM c) (antiM_anti c)
  rw [e]
  exact Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨_, _, rfl⟩

def cenL : (ℚ × (Fin 4 → Fin 4 → ℚ)) →ₗ[ℚ] TA where
  toFun p := ((p.1, 0, p.2) : TP)
  map_add' p q := by
    show (((p + q).1, 0, (p + q).2) : TP) = ((p.1, 0, p.2) : TP) + ((q.1, 0, q.2) : TP)
    refine Prod.ext (by simp) (Prod.ext (by simp) (by simp))
  map_smul' r p := by
    show (((r • p).1, 0, (r • p).2) : TP) = r • ((p.1, 0, p.2) : TP)
    refine Prod.ext (by simp) (Prod.ext (by simp) (by simp))

theorem cenL_inj : Function.Injective cenL := by
  intro p q h
  have h1 : p.1 = q.1 := congrArg (fun x : TP => x.1) h
  have h2 : p.2 = q.2 := congrArg (fun x : TP => x.2.2) h
  exact Prod.ext h1 h2

theorem cenL_range : LinearMap.range cenL ≤ Subalgebra.toSubmodule (Subalgebra.center ℚ TA) := by
  rintro _ ⟨p, rfl⟩
  show cenL p ∈ Subalgebra.center ℚ TA
  rw [Subalgebra.mem_center_iff]
  intro y
  exact tmul_central p.1 p.2 y

theorem OMA.solution : type_of% @OMA.S_mo_355624.main := by
  intro h
  have h1 := h ℚ TA
  have h2 := Submodule.finrank_quotient_add_finrank
    (Submodule.span ℚ {x : TA | ∃ a b : TA, x = a * b - b * a})
  rw [ta_finrank] at h2
  have h3 := Submodule.finrank_mono antiL_range
  rw [LinearMap.finrank_range_of_inj antiL_inj, Module.finrank_fin_fun] at h3
  have h4 := Submodule.finrank_mono cenL_range
  rw [LinearMap.finrank_range_of_inj cenL_inj] at h4
  have h5 : Module.finrank ℚ (ℚ × (Fin 4 → Fin 4 → ℚ)) = 17 := by
    simp [Module.finrank_prod, Module.finrank_pi_fintype]
  rw [h5] at h4
  have h6 : Module.finrank ℚ (Subalgebra.toSubmodule (Subalgebra.center ℚ TA))
      = Module.finrank ℚ (Subalgebra.center ℚ TA) := rfl
  omega
