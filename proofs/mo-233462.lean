import OMAStatements.S_mo_233462

/-! Sebastian Goette suggested the dilation to the fixed unit box in MathOverflow comment 577642. -/

namespace OMA.S_mo_233462

theorem kernel_smul {H K T : ℝ} (hT : 0 < T) (p : ℝ × ℝ)
    (h₁ : 0 ≤ p.1) (h₂ : 0 ≤ p.2) :
    kernel H K (T • p) = T ^ (2*H*K-2) * kernel H K p := by
  have hp : 0 ≤ p.1 ^ (2*H) + p.2 ^ (2*H) := by positivity
  have hscale : ((T * p.1) * (T * p.2)) ^ (2*H-1) =
      (T ^ (2*(2*H-1))) * (p.1*p.2) ^ (2*H-1) := by
    rw [show T*p.1*(T*p.2) = T^(2:ℝ)*(p.1*p.2) by rw [Real.rpow_two]; ring,
      Real.mul_rpow (Real.rpow_nonneg hT.le _) (mul_nonneg h₁ h₂), ← Real.rpow_mul hT.le]
  have hsum : ((T*p.1)^(2*H)+(T*p.2)^(2*H))^(K-2) =
      T^((2*H)*(K-2))*(p.1^(2*H)+p.2^(2*H))^(K-2) := by
    rw [Real.mul_rpow hT.le h₁, Real.mul_rpow hT.le h₂, ← mul_add,
      Real.mul_rpow (Real.rpow_nonneg hT.le _) hp, ← Real.rpow_mul hT.le]
  have hf : T^(2*(2*H-1))*T^((2*H)*(K-2)) = T^(2*H*K-2) := by
    rw [← Real.rpow_add hT]; congr 1; ring
  unfold kernel
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [hscale, hsum, ← mul_sub, abs_mul, abs_of_pos hT,
    Real.mul_rpow hT.le (abs_nonneg _), ← abs_of_nonneg (Real.rpow_nonneg hT.le (2*H*K-2)),
    ← abs_mul]
  congr 1
  simp only [abs_of_nonneg (Real.rpow_nonneg hT.le (2*H*K-2))]
  linear_combination (p.1*p.2)^(2*H-1)*(p.1^(2*H)+p.2^(2*H))^(K-2)*hf
end OMA.S_mo_233462

open MeasureTheory Filter Set
open scoped Topology

namespace OMA.S_mo_233462

private lemma abs_rpow_integrable {a b r : ℝ} (hr : -1 < r) :
    IntegrableOn (fun x : ℝ => |x| ^ r) (Icc a b) volume := by
  apply LocallyIntegrable.integrableOn_isCompact (k := Icc a b) ?_ isCompact_Icc
  apply locallyIntegrable_of_norm_le_rpow (E := ℝ) (C := 1) (α := -r)
      (by simp) (by simpa using (neg_lt_neg hr))
  · filter_upwards [] with x
    simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) r),
      neg_neg, one_mul]
    exact le_rfl
  · exact (measurable_id.abs.pow_const r).aestronglyMeasurable

private lemma difference_integrable {T r : ℝ} (hr : -1 < r) :
    IntegrableOn (fun p : ℝ × ℝ => |p.1 - p.2| ^ r) (square T)
      (volume.prod volume) := by
  let f : ℝ → ℝ := (Icc (-T) T).indicator (fun x => |x| ^ r)
  let g : ℝ → ℝ := (Icc 0 T).indicator (fun _ => 1)
  have hf : Integrable f volume :=
    abs_rpow_integrable hr |>.integrable_indicator measurableSet_Icc
  have hg : Integrable g volume :=
    (integrableOn_const (C := (1 : ℝ)) (s := Icc 0 T) measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  have hh := (measurePreserving_sub_prod (volume : Measure ℝ) (volume : Measure ℝ)).integrable_comp_of_integrable (hf.mul_prod hg)
  apply hh.integrableOn.congr_fun _ (measurableSet_Icc.prod measurableSet_Icc)
  intro p hp
  have hx : 0 ≤ p.1 ∧ p.1 ≤ T := hp.1
  have hy : 0 ≤ p.2 ∧ p.2 ≤ T := hp.2
  have hd : p.1 - p.2 ∈ Icc (-T) T := ⟨by linarith, by linarith⟩
  simp [f, g, hd, hy]

private lemma product_integrable {T r : ℝ} (hr : -1 < r) :
    IntegrableOn (fun p : ℝ × ℝ => p.1 ^ r * p.2 ^ r) (square T)
      (volume.prod volume) := by
  have h : IntegrableOn (fun x : ℝ => x ^ r) (Icc 0 T) volume :=
    (abs_rpow_integrable hr).congr_fun (fun x hx => by simp only [abs_of_nonneg hx.1])
      measurableSet_Icc
  simpa only [IntegrableOn, square, ← Measure.prod_restrict] using h.mul_prod h

private lemma first_term_le {H K x y : ℝ} (hH : 1 < 2 * H) (hK : K < 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x*y) ^ (2*H-1) * (x^(2*H)+y^(2*H))^(K-2) ≤
      x^(H*K-1) * y^(H*K-1) := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [Real.zero_rpow (by linarith : 2*H-1 ≠ 0)]
    positivity
  rcases hy.eq_or_lt with rfl | hy
  · simp [Real.zero_rpow (by linarith : 2*H-1 ≠ 0)]
    positivity
  have hxy : 0 < x * y := mul_pos hx hy
  have hbase : (x * y) ^ H ≤ x ^ (2 * H) + y ^ (2 * H) := by
    rw [Real.mul_rpow hx.le hy.le]
    rw [show 2*H = H*2 by ring, Real.rpow_mul hx.le, Real.rpow_mul hy.le]
    norm_num only [Real.rpow_two]
    nlinarith [sq_nonneg (x ^ H - y ^ H), sq_nonneg (x ^ H), sq_nonneg (y ^ H)]
  calc
    _ ≤ (x*y) ^ (2*H-1) * ((x*y)^H)^(K-2) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hxy.le _)
      exact Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hxy H) hbase
        (by linarith)
    _ = (x*y) ^ (H*K-1) := by
      rw [← Real.rpow_mul hxy.le, ← Real.rpow_add hxy]
      congr 1
      ring
    _ = _ := Real.mul_rpow hx.le hy.le

theorem kernel_integrable {H K T : ℝ} (hH : 0 < H) (_H1 : H < 1)
    (hK : 0 < K) (K1 : K < 1) (hHK : 1 < 2*H*K) (_hT : 0 < T) :
    IntegrableOn (kernel H K) (square T) (volume.prod volume) := by
  have hH2 : 1 < 2*H := by nlinarith
  have hprod : -1 < H*K-1 := by nlinarith [mul_pos hH hK]
  have hdiff : -1 < 2*H*K-2 := by linarith
  have hcoef : 0 ≤ 2*H*K-1 := by linarith
  have hp := product_integrable (T := T) hprod
  have hd := (difference_integrable (T := T) hdiff).const_mul (2*H*K-1)
  apply (hp.add hd).mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    unfold kernel
    measurability
  · filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
    have ha : 0 ≤ (p.1*p.2) ^ (2*H-1) * (p.1^(2*H)+p.2^(2*H))^(K-2) :=
      mul_nonneg (Real.rpow_nonneg (mul_nonneg hp.1.1 hp.2.1) _) (Real.rpow_nonneg
        (add_nonneg (Real.rpow_nonneg hp.1.1 _) (Real.rpow_nonneg hp.2.1 _)) _)
    have hb : 0 ≤ (2*H*K-1) * |p.1-p.2|^(2*H*K-2) :=
      mul_nonneg hcoef (Real.rpow_nonneg (abs_nonneg _) _)
    change ‖kernel H K p‖ ≤ _
    simp only [kernel, Real.norm_eq_abs, abs_of_nonneg (add_nonneg ha hb)]
    exact add_le_add (first_term_le hH2 K1 hp.1.1 hp.2.1) (le_refl _)

end OMA.S_mo_233462

noncomputable section
namespace OMA.S_mo_233462
open MeasureTheory Filter Set
open scoped Topology Pointwise
private abbrev Quad := (ℝ×ℝ)×(ℝ×ℝ)
private abbrev μ₂ : Measure (ℝ×ℝ) := volume.prod volume
private abbrev μ₄ : Measure Quad := μ₂.prod μ₂
private def box (T : ℝ) : Set Quad := square T ×ˢ square T
private def prodK (H K : ℝ) (z : Quad) := kernel H K z.1 * kernel H K z.2
private def rate (z : Quad) := z.1.1-z.2.1 + (z.1.2-z.2.2)-2
private theorem mbox (T : ℝ) : MeasurableSet (box T) :=
  (measurableSet_Icc.prod measurableSet_Icc).prod (measurableSet_Icc.prod measurableSet_Icc)
private theorem knr (H K : ℝ) (z : Quad) : 0 ≤ prodK H K z :=
  mul_nonneg (abs_nonneg _) (abs_nonneg _)
private theorem prod_int {H K T : ℝ}
    (hi : IntegrableOn (kernel H K) (square T) μ₂) :
    IntegrableOn (prodK H K) (box T) μ₄ := by
  unfold IntegrableOn box
  rw [← Measure.prod_restrict]
  exact hi.mul_prod hi
private theorem meas_kernel (H K : ℝ) : Measurable (kernel H K) := by unfold kernel; fun_prop
private theorem orig_int {H K θ T : ℝ} (hθ : 0<θ) (_hT : 0<T)
    (hi : IntegrableOn (kernel H K) (square T) μ₂) :
    IntegrableOn (integrand H K θ) (box T) μ₄ := by
  have hd := (prod_int hi).const_mul (Real.exp (θ*T)*Real.exp (θ*T))
  apply hd.mono'
  · unfold integrand
    have := meas_kernel H K
    fun_prop
  · filter_upwards [ae_restrict_mem (μ := μ₄) (mbox T)] with z hz
    have b : z.1.1 ∈ Icc 0 T ∧ z.1.2 ∈ Icc 0 T := hz.1
    have c : z.2.1 ∈ Icc 0 T ∧ z.2.2 ∈ Icc 0 T := hz.2
    have h1 : θ*(z.1.1-z.2.1) ≤ θ*T := mul_le_mul_of_nonneg_left (by linarith [b.1.2,c.1.1]) hθ.le
    have h2 : θ*(z.1.2-z.2.2) ≤ θ*T := mul_le_mul_of_nonneg_left (by linarith [b.2.2,c.2.1]) hθ.le
    have he := mul_le_mul_of_nonneg_right (mul_le_mul (Real.exp_le_exp.mpr h1) (Real.exp_le_exp.mpr h2) (Real.exp_pos _).le (Real.exp_pos _).le) (knr H K z)
    simpa [Real.norm_eq_abs,integrand,prodK,kernel,abs_mul,mul_assoc] using he
private theorem scaled_limit {H K θ : ℝ} (hθ : 0<θ) (hK : K<1) (hH : H<1) (hp : 0<H)
    (hi : IntegrableOn (kernel H K) (square 1) μ₂) :
    Tendsto (fun T : ℝ => ∫ z in box 1, Real.exp (θ*rate z*T) * prodK H K z ∂μ₄) atTop (𝓝 0) := by
  have hl : ∀ᵐ z ∂μ₄.restrict (box 1), Tendsto (fun T : ℝ => Real.exp (θ*rate z*T) * prodK H K z) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem (μ := μ₄) (mbox 1)] with z hz
    have b : z.1.1 ∈ Icc 0 1 ∧ z.1.2 ∈ Icc 0 1 := hz.1
    have c : z.2.1 ∈ Icc 0 1 ∧ z.2.2 ∈ Icc 0 1 := hz.2
    by_cases h : rate z < 0
    · have hc := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (mul_neg_of_pos_of_neg hθ h))
      simpa [Function.comp_def] using hc.mul_const (prodK H K z)
    · unfold rate at h
      have e : z.2.1=0 := by linarith [b.1.2,b.2.2,c.1.1,c.2.1]
      have f : z.2.2=0 := by linarith [b.1.2,b.2.2,c.1.1,c.2.1]
      have eq : kernel H K z.2=0 := by
        have hk2 : K-2 ≠ 0 := by linarith
        have hh : 2*H ≠ 0 := by positivity
        have hhk : 2*H*K-2 ≠ 0 := by nlinarith [mul_lt_mul_of_pos_left hK hp]
        simp [kernel,e,f,Real.zero_rpow hh, Real.zero_rpow hk2,Real.zero_rpow hhk]
      simp [prodK,eq]
  have dom := tendsto_integral_filter_of_dominated_convergence (l := (atTop : Filter ℝ)) (μ := μ₄.restrict (box 1))
    (F := fun T z => Real.exp (θ*rate z*T) * prodK H K z) (f := fun _ => (0:ℝ)) (prodK H K)
  simp only [integral_zero] at dom
  apply dom _ _ (prod_int hi) hl
  · apply Eventually.of_forall; intro T
    have := meas_kernel H K
    unfold rate prodK; fun_prop
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    filter_upwards [ae_restrict_mem (μ := μ₄) (mbox 1)] with z hz
    have b : z.1.1 ∈ Icc 0 1 ∧ z.1.2 ∈ Icc 0 1 := hz.1
    have c : z.2.1 ∈ Icc 0 1 ∧ z.2.2 ∈ Icc 0 1 := hz.2
    have e : rate z ≤ 0 := by unfold rate; linarith [b.1.2,b.2.2,c.1.1,c.2.1]
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (knr H K z))]
    exact mul_le_of_le_one_left (knr H K z) (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hθ.le e) hT))
private theorem scale_box {T : ℝ} (hT : 0<T) : T • box 1 = box T := by
  ext z
  rw [mem_smul_set_iff_inv_smul_mem₀ hT.ne']
  change ((0 ≤ T⁻¹*z.1.1 ∧ T⁻¹*z.1.1 ≤ 1) ∧ (0 ≤ T⁻¹*z.1.2 ∧ T⁻¹*z.1.2 ≤ 1)) ∧
    ((0 ≤ T⁻¹*z.2.1 ∧ T⁻¹*z.2.1 ≤ 1) ∧ (0 ≤ T⁻¹*z.2.2 ∧ T⁻¹*z.2.2 ≤ 1)) ↔ _
  simp only [inv_mul_eq_div, le_div_iff₀ hT, div_le_iff₀ hT, zero_mul, one_mul]
  rfl

private theorem scaled_value {H K θ σ C T : ℝ} (hT : 0<T) :
    integralValue H K θ σ C T = (σ^4*C^2/4) *
      ∫ z in box 1, Real.exp (θ*rate z*T)*prodK H K z ∂μ₄ := by
  let e := 2*H*K-2
  let F := fun z : Quad => Real.exp (θ*rate z*T)*prodK H K z
  let : μ₂.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure volume volume
  let : μ₄.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure μ₂ μ₂
  have J := Measure.setIntegral_comp_smul_of_pos μ₄ (integrand H K θ) (box 1) hT
  have dim4 : Module.finrank ℝ Quad = 4 := by simp [Quad,Module.finrank_prod]
  rw [dim4, scale_box hT,smul_eq_mul] at J
  have pt (z : Quad) (hz : z ∈ box 1) :
      integrand H K θ (T • z) = (Real.exp (2*θ*T)*(T^e)^2)*F z := by
    unfold integrand
    rw [Prod.smul_fst,Prod.smul_snd,kernel_smul hT z.1 hz.1.1.1 hz.1.2.1,
      kernel_smul hT z.2 hz.2.1.1 hz.2.2.1]
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul, F, prodK]
    have hh : Real.exp (θ*(T*z.1.1-T*z.2.1))*Real.exp (θ*(T*z.1.2-T*z.2.2)) =
        Real.exp (2*θ*T)*Real.exp (θ*rate z*T) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; unfold rate; ring
    rw [hh]; dsimp [e]; ring
  have J' := setIntegral_congr_fun (μ := μ₄) (mbox 1) pt
  rw [integral_const_mul] at J'
  have sc : T^4*(T^e)^2 = T^(4*H*K) := by
    rw [← Real.rpow_natCast T 4, ←Real.rpow_natCast (T^e) 2, ←Real.rpow_mul hT.le, ←Real.rpow_add hT]
    congr 1; dsimp [e]; ring
  change (σ^4*C^2)/(4*T^(4*H*K)*Real.exp (2*θ*T)) * (∫ z in box T, integrand H K θ z ∂μ₄) = _
  have hh : (∫ z in box T, integrand H K θ z ∂μ₄) = T^4 * ((Real.exp (2*θ*T)*(T^e)^2)*(∫ z in box 1, F z ∂μ₄)) := by
    rw [←J',J]; field_simp
  rw [hh, ←sc]
  change _ = σ^4*C^2/4*(∫ z in box 1, F z ∂μ₄)
  field_simp [ne_of_gt hT, ne_of_gt (Real.exp_pos (2*θ*T)), ne_of_gt (Real.rpow_pos_of_pos hT e)]

theorem solve_by_integrability
    (I : ∀ {H K T : ℝ}, 0<H → H<1 → 0<K → K<1 → 1<2*H*K → 0<T →
       IntegrableOn (kernel H K) (square T) μ₂) :
    type_of% @OMA.S_mo_233462.main := by
  intro H K θ σ C hH H1 hK K1 hHK hθ
  constructor
  · intro T hT
    exact orig_int hθ hT (I hH H1 hK K1 hHK hT)
  · refine ⟨0,?_⟩
    have lim := (scaled_limit hθ K1 H1 hH (I hH H1 hK K1 hHK zero_lt_one)).const_mul (σ^4*C^2/4)
    apply Filter.Tendsto.congr' (f₁ := fun T : ℝ => (σ^4*C^2/4) *
      ∫ z in box 1, Real.exp (θ*rate z*T)*prodK H K z ∂μ₄) _ (by simpa using lim)
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    exact (scaled_value hT).symm

end OMA.S_mo_233462

theorem OMA.solution : type_of% @OMA.S_mo_233462.main :=
  OMA.S_mo_233462.solve_by_integrability OMA.S_mo_233462.kernel_integrable
