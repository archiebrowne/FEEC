/-
The smoothing operator commutes with the exterior derivative.
-/
import FEEC.DeRham.Smoothing

namespace FEEC

open MeasureTheory Filter Topology

local notation "⟪" x ", " y "⟫" => inner ℝ x y

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {n : ℕ}
  {e : OrthonormalBasis (Fin n) ℝ E} {a b : Fin n → ℝ} {k : ℕ}


/-! ### Affine changes of variables -/

theorem sd_integral_aff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {l : ℝ}
    (hl : l ≠ 0) (w : E) (F : E → V) :
    ∫ x, F (l • x + w) = |(l ^ Module.finrank ℝ E)⁻¹| • ∫ z, F z := by
  have h1 : ∀ x, F (l • x + w) = (fun u => F (l • u)) (x + l⁻¹ • w) := fun x => by
    simp [smul_add, smul_smul, hl]
  simp only [h1]
  rw [integral_add_right_eq_self (fun u => F (l • u)) (l⁻¹ • w)]
  exact Measure.integral_comp_smul volume F l

theorem sd_integrable_aff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : E → V}
    (hF : Integrable F) {l : ℝ} (hl : l ≠ 0) (w : E) : Integrable (fun x => F (l • x + w)) := by
  have h1 : ∀ x, F (l • x + w) = (fun u => F (l • u)) (x + l⁻¹ • w) := fun x => by
    simp [smul_add, smul_smul, hl]
  simp only [h1]
  exact (hF.comp_smul hl).comp_add_right _

theorem sd_shrinkMap_eq (r s : ℝ) (y x : E) :
    shrinkMap e a b r s y x =
      (1 - s) • x + (boxCenter e a b - (1 - s) • boxCenter e a b + (s * r) • y) := by
  simp only [shrinkMap, smul_sub]
  abel

/-! ### Pulling back test forms along an affine map -/

theorem sd_codiff_comp {l : ℝ} (w : E) {ψ : E → E [⋀^Fin (k + 1)]→L[ℝ] ℝ}
    (hψ : Differentiable ℝ ψ) (z : E) :
    codiff (fun z => ψ (l⁻¹ • (z - w))) z = l⁻¹ • codiff ψ (l⁻¹ • (z - w)) := by
  have hTi : HasFDerivAt (fun z : E => l⁻¹ • (z - w)) (l⁻¹ • ContinuousLinearMap.id ℝ E) z :=
    ((hasFDerivAt_id z).sub_const w).const_smul l⁻¹
  have h := (hψ (l⁻¹ • (z - w))).hasFDerivAt.comp z hTi
  have h2 : fderiv ℝ (fun z => ψ (l⁻¹ • (z - w))) z =
      (fderiv ℝ ψ (l⁻¹ • (z - w))).comp (l⁻¹ • ContinuousLinearMap.id ℝ E) := h.fderiv
  rw [codiff_apply, codiff_apply, h2, smul_neg, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_smul]
  ext v
  simp

theorem sd_isTestForm_comp {l : ℝ} (hl : l ≠ 0) (w : E) {Ω : Set E}
    {ψ : E → E [⋀^Fin k]→L[ℝ] ℝ} (hψ : IsTestForm Ω ψ)
    (hΩ : ∀ x ∈ tsupport ψ, l • x + w ∈ Ω) :
    IsTestForm Ω (fun z => ψ (l⁻¹ • (z - w))) := by
  have hc : Continuous fun x : E => l • x + w := by fun_prop
  have hK : IsCompact ((fun x : E => l • x + w) '' tsupport ψ) := hψ.hasCompactSupport.image hc
  have hsub : tsupport (fun z => ψ (l⁻¹ • (z - w))) ⊆ (fun x : E => l • x + w) '' tsupport ψ := by
    refine closure_minimal ?_ hK.isClosed
    intro z hz
    refine ⟨l⁻¹ • (z - w), subset_tsupport _ hz, ?_⟩
    simp [smul_smul, hl]
  refine ⟨?_, ?_, ?_⟩
  · exact hψ.contDiff.comp (by fun_prop)
  · exact hK.of_isClosed_subset (isClosed_tsupport _) hsub
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := hsub hz
    exact hΩ x hx

theorem sd_inner_eq {Ω : Set E} (hΩ : MeasurableSet Ω) {j : ℕ} (ω : L2Form Ω j)
    {φ : E → E [⋀^Fin j]→L[ℝ] ℝ} (hφ : IsTestForm Ω φ) :
    ⟪ω, hφ.toLp⟫ = ∫ z, ⟪Ω.indicator (⇑ω) z, Covector.ofAlt (φ z)⟫ := by
  have hz : ∀ x, x ∉ Ω → φ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hφ.tsupport_subset h)
  rw [L2.inner_def]
  calc ∫ x, ⟪ω x, hφ.toLp x⟫ ∂(volume.restrict Ω)
      = ∫ x, ⟪ω x, Covector.ofAlt (φ x)⟫ ∂(volume.restrict Ω) := by
        refine integral_congr_ae ?_
        filter_upwards [hφ.coeFn_toLp] with x hx
        rw [hx]
    _ = ∫ x, ⟪Ω.indicator (⇑ω) x, Covector.ofAlt (φ x)⟫ ∂(volume.restrict Ω) := by
        refine setIntegral_congr_fun hΩ fun x hx => ?_
        simp [Set.indicator_of_mem hx]
    _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [hz x hx]

/-- The key per-translation identity: pushing a test form forward along the affine map
`x ↦ l x + w` (which maps the box into itself) turns the weak derivative of `ω` into the
relation `∫ ⟪ω ∘ T, δψ⟫ = l ∫ ⟪dω ∘ T, ψ⟫`. -/
theorem sd_key {l : ℝ} (hl : l ≠ 0) (w : E)
    (hT : ∀ x ∈ box e a b, l • x + w ∈ box e a b) (p : HΛ (box e a b) k)
    {ψ : E → E [⋀^Fin (k + 1)]→L[ℝ] ℝ} (hψ : IsTestForm (box e a b) ψ) :
    ∫ x, ⟪(box e a b).indicator (⇑(HΛ.toL2 p)) (l • x + w), Covector.ofAlt (codiff ψ x)⟫ =
      l * ∫ x, ⟪(box e a b).indicator (⇑(HΛ.toL2 (HΛ.d p))) (l • x + w),
        Covector.ofAlt (ψ x)⟫ := by
  have hm : MeasurableSet (box e a b) := (isOpen_box e a b).measurableSet
  set F := (box e a b).indicator (⇑(HΛ.toL2 p)) with hF
  set G := (box e a b).indicator (⇑(HΛ.toL2 (HΛ.d p))) with hG
  have hψy : IsTestForm (box e a b) (fun z => ψ (l⁻¹ • (z - w))) :=
    sd_isTestForm_comp hl w hψ (fun x hx => hT x (hψ.tsupport_subset hx))
  have hweak := HΛ.hasWeakExtDeriv p _ hψy
  rw [sd_inner_eq hm, sd_inner_eq hm] at hweak
  have hdiff : Differentiable ℝ ψ := hψ.contDiff.differentiable (by simp)
  have hκ : |(l ^ Module.finrank ℝ E)⁻¹| ≠ 0 := by
    simpa using pow_ne_zero _ hl
  set κ := |(l ^ Module.finrank ℝ E)⁻¹| with hκdef
  have hTi : ∀ x : E, l⁻¹ • ((l • x + w) - w) = x := fun x => by simp [smul_smul, hl]
  -- change of variables, test degree k
  have e1 : ∫ x, ⟪F (l • x + w), Covector.ofAlt (codiff ψ x)⟫ =
      κ * ∫ z, ⟪F z, Covector.ofAlt (codiff ψ (l⁻¹ • (z - w)))⟫ := by
    have := sd_integral_aff hl w (fun z => ⟪F z, Covector.ofAlt (codiff ψ (l⁻¹ • (z - w)))⟫)
    beta_reduce at this
    simp only [hTi, smul_eq_mul] at this
    exact this
  have e2 : ∫ z, ⟪F z, Covector.ofAlt (codiff ψ (l⁻¹ • (z - w)))⟫ =
      l * ∫ z, ⟪F z, Covector.ofAlt (codiff (fun z => ψ (l⁻¹ • (z - w))) z)⟫ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [sd_codiff_comp w hdiff z, map_smul, inner_smul_right]
    rw [← mul_assoc, mul_inv_cancel₀ hl, one_mul]
  have e3 : ∫ x, ⟪G (l • x + w), Covector.ofAlt (ψ x)⟫ =
      κ * ∫ z, ⟪G z, Covector.ofAlt (ψ (l⁻¹ • (z - w)))⟫ := by
    have := sd_integral_aff hl w (fun z => ⟪G z, Covector.ofAlt (ψ (l⁻¹ • (z - w)))⟫)
    beta_reduce at this
    simp only [hTi, smul_eq_mul] at this
    exact this
  rw [e1, e2, ← hweak, e3, hG]
  ring

/-! ### Fubini for the smoothing integral -/

theorem sd_unitBump_continuous : Continuous (unitBump (E := E)) :=
  ContDiffBump.continuous_normed _

theorem sd_unitBump_compact : HasCompactSupport (unitBump (E := E)) :=
  ContDiffBump.hasCompactSupport_normed _

theorem sd_unitBump_support {y : E} (hy : unitBump y ≠ 0) : ‖y‖ < 1 := by
  have : y ∈ Function.support (unitBump (E := E)) := hy
  unfold unitBump at this
  rw [ContDiffBump.support_normed_eq] at this
  simpa using this

theorem sd_shrinkMap_eq' (r s : ℝ) (y x : E) :
    shrinkMap e a b r s y x = (s * r) • y + (boxCenter e a b + (1 - s) • (x - boxCenter e a b)) := by
  simp only [shrinkMap]
  abel

theorem sd_continuous_shrinkMap (r s : ℝ) :
    Continuous (fun q : E × E => shrinkMap e a b r s q.2 q.1) := by
  unfold shrinkMap
  fun_prop

theorem sd_fubini {F : E → Covector E k} (hF : Integrable F) (hFm : StronglyMeasurable F)
    {Θ : E → Covector E k} (hΘ : Continuous Θ) (hΘc : HasCompactSupport Θ) (c r s : ℝ)
    (hl : 1 - s ≠ 0) (ht : s * r ≠ 0) :
    ∫ x, ⟪∫ y, unitBump y • (c • F (shrinkMap e a b r s y x)), Θ x⟫ =
      ∫ y, unitBump y * (c * ∫ x, ⟪F (shrinkMap e a b r s y x), Θ x⟫) := by
  obtain ⟨M, hM⟩ := (sd_unitBump_continuous (E := E)).bounded_above_of_compact_support
    sd_unitBump_compact
  obtain ⟨B, hB⟩ := hΘ.bounded_above_of_compact_support hΘc
  have hρi : Integrable (unitBump (E := E)) :=
    sd_unitBump_continuous.integrable_of_hasCompactSupport sd_unitBump_compact
  have hint_y : ∀ x, Integrable (fun y => unitBump y • (c • F (shrinkMap e a b r s y x))) := by
    intro x
    have h1 : Integrable (fun y : E => F (shrinkMap e a b r s y x)) := by
      simp only [sd_shrinkMap_eq']
      exact sd_integrable_aff hF ht _
    refine Integrable.mono' (h1.norm.const_mul (M * |c|)) ?_ ?_
    · exact (sd_unitBump_continuous.aestronglyMeasurable).smul
        (h1.aestronglyMeasurable.const_smul c)
    · refine Filter.Eventually.of_forall fun y => ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs]
      have := hM y
      rw [Real.norm_eq_abs] at this
      have h0 : 0 ≤ ‖F (shrinkMap e a b r s y x)‖ := norm_nonneg _
      have h2 : 0 ≤ |c| := abs_nonneg _
      calc ‖unitBump y‖ * (‖c‖ * ‖F (shrinkMap e a b r s y x)‖)
          ≤ M * (|c| * ‖F (shrinkMap e a b r s y x)‖) := by
            rw [Real.norm_eq_abs c, Real.norm_eq_abs]
            exact mul_le_mul (by simpa [Real.norm_eq_abs] using hM y) le_rfl (by positivity)
              ((abs_nonneg _).trans (by simpa [Real.norm_eq_abs] using hM y))
        _ = M * |c| * ‖F (shrinkMap e a b r s y x)‖ := by ring
  have step1 : ∀ x, ⟪∫ y, unitBump y • (c • F (shrinkMap e a b r s y x)), Θ x⟫ =
      ∫ y, unitBump y * (c * ⟪F (shrinkMap e a b r s y x), Θ x⟫) := by
    intro x
    rw [real_inner_comm, ← integral_inner (hint_y x)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [real_inner_smul_right]
    rw [real_inner_comm]
  simp only [step1]
  rw [integral_integral_swap]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [integral_const_mul]
  · have hmeas : StronglyMeasurable (fun q : E × E =>
        unitBump q.2 * (c * ⟪F (shrinkMap e a b r s q.2 q.1), Θ q.1⟫)) := by
      refine ((sd_unitBump_continuous.comp continuous_snd).stronglyMeasurable).mul
        (stronglyMeasurable_const.mul ?_)
      exact continuous_inner.comp_stronglyMeasurable
        ((hFm.comp_measurable (sd_continuous_shrinkMap r s).measurable).prodMk
          (hΘ.comp continuous_fst).stronglyMeasurable)
    have hκ : ∀ y : E, Integrable (fun x : E => F (shrinkMap e a b r s y x)) := by
      intro y
      simp only [sd_shrinkMap_eq]
      exact sd_integrable_aff hF hl _
    have hpt : ∀ y x : E, ‖unitBump y * (c * ⟪F (shrinkMap e a b r s y x), Θ x⟫)‖ ≤
        (|unitBump y| * (|c| * B)) * ‖F (shrinkMap e a b r s y x)‖ := by
      intro y x
      rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have h1 : |⟪F (shrinkMap e a b r s y x), Θ x⟫| ≤
          ‖F (shrinkMap e a b r s y x)‖ * B :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hB x) (norm_nonneg _))
      calc |unitBump y| * (|c| * ‖⟪F (shrinkMap e a b r s y x), Θ x⟫‖)
          ≤ |unitBump y| * (|c| * (‖F (shrinkMap e a b r s y x)‖ * B)) := by
            rw [Real.norm_eq_abs]
            gcongr
        _ = _ := by ring
    refine (integrable_prod_iff' hmeas.aestronglyMeasurable).2 ⟨Filter.Eventually.of_forall fun y => ?_, ?_⟩
    · refine Integrable.mono' ((hκ y).norm.const_mul (|unitBump y| * (|c| * B))) ?_ ?_
      · exact (hmeas.comp_measurable (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      · exact Filter.Eventually.of_forall fun x => hpt y x
    · have hκint : ∀ y : E, ∫ x, ‖F (shrinkMap e a b r s y x)‖ =
          |((1 - s) ^ Module.finrank ℝ E)⁻¹| * ∫ z, ‖F z‖ := by
        intro y
        simp only [sd_shrinkMap_eq]
        exact sd_integral_aff hl _ (fun z => ‖F z‖)
      refine Integrable.mono' (hρi.norm.mul_const (|c| * B * (|((1 - s) ^ Module.finrank ℝ E)⁻¹| *
        ∫ z, ‖F z‖))) ?_ ?_
      · exact (hmeas.norm.integral_prod_left').aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun y => ?_
        rw [Real.norm_of_nonneg (integral_nonneg fun x => norm_nonneg _)]
        calc ∫ x, ‖unitBump y * (c * ⟪F (shrinkMap e a b r s y x), Θ x⟫)‖
            ≤ ∫ x, (|unitBump y| * (|c| * B)) * ‖F (shrinkMap e a b r s y x)‖ :=
              integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => norm_nonneg _)
                ((hκ y).norm.const_mul _) (Filter.Eventually.of_forall fun x => hpt y x)
          _ = (|unitBump y| * (|c| * B)) * (|((1 - s) ^ Module.finrank ℝ E)⁻¹| * ∫ z, ‖F z‖) := by
              rw [integral_const_mul, hκint]
          _ = _ := by rw [Real.norm_eq_abs]; ring

/-- **Smoothing commutes with the exterior derivative.** -/
theorem extDeriv_smoothOp (hab : ∀ i, a i < b i) {r s : ℝ} (hr : 0 < r)
    (hrw : ∀ i, r < (b i - a i) / 2) (hs0 : 0 < s) (hs1 : s < 1)
    (p : HΛ (box e a b) k) {x : E} (hx : x ∈ closure (box e a b)) :
    Covector.ofAlt (extDeriv (fun z => (smoothOp e a b r s (HΛ.toL2 p) z).toAlt) x) =
      smoothOp e a b r s (HΛ.toL2 (HΛ.d p)) x := by
  have hm : MeasurableSet (box e a b) := (isOpen_box e a b).measurableSet
  have hl : (1 - s) ≠ 0 := by linarith
  have ht : s * r ≠ 0 := (mul_pos hs0 hr).ne'
  have : IsFiniteMeasure (volume.restrict (box e a b)) :=
    ⟨by simpa using (Tensor.isBounded_box e a b).measure_lt_top⟩
  have hint1 : ∀ {j : ℕ} (ω : L2Form (box e a b) j), Integrable ((box e a b).indicator (⇑ω)) := by
    intro j ω
    rw [integrable_indicator_iff hm]
    exact (Lp.memLp ω).integrable one_le_two
  have hRf : ContDiff ℝ (⊤ : ℕ∞) (fun z => (smoothOp e a b r s (HΛ.toL2 p) z).toAlt) :=
    (Covector.ofAlt.symm : Covector E k ≃L[ℝ] (E [⋀^Fin k]→L[ℝ] ℝ)).contDiff.comp
      (contDiff_smoothOp hab hr hrw hs0 hs1 (HΛ.toL2 p))
  have hRg : Continuous (smoothOp e a b r s (HΛ.toL2 (HΛ.d p))) :=
    (contDiff_smoothOp hab hr hrw hs0 hs1 (HΛ.toL2 (HΛ.d p))).continuous
  have hdc : Continuous (extDeriv (fun z => (smoothOp e a b r s (HΛ.toL2 p) z).toAlt)) := by
    have : extDeriv (fun z => (smoothOp e a b r s (HΛ.toL2 p) z).toAlt) =
        fun x => ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ
          (fderiv ℝ (fun z => (smoothOp e a b r s (HΛ.toL2 p) z).toAlt) x) := rfl
    rw [this]
    exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ).continuous.comp
      (hRf.continuous_fderiv (by simp))
  set A : E → E [⋀^Fin (k + 1)]→L[ℝ] ℝ := fun x =>
    extDeriv (fun z => (smoothOp e a b r s (HΛ.toL2 p) z).toAlt) x -
      (smoothOp e a b r s (HΛ.toL2 (HΛ.d p)) x).toAlt with hA
  have hAc : Continuous A := hdc.sub (Covector.ofAlt.symm.continuous.comp hRg)
  have hAx : ∀ x, Covector.ofAlt (A x) =
      Covector.ofAlt (extDeriv (fun z => (smoothOp e a b r s (HΛ.toL2 p) z).toAlt) x) -
        smoothOp e a b r s (HΛ.toL2 (HΛ.d p)) x := by
    intro x
    simp [hA]
  -- the weak identity
  have key : ∀ {ψ : E → E [⋀^Fin (k + 1)]→L[ℝ] ℝ}, IsTestForm (box e a b) ψ →
      ∫ x, ⟪Covector.ofAlt (A x), Covector.ofAlt (ψ x)⟫ = 0 := by
    intro ψ hψ
    have hint : ∀ F : E → ℝ, Continuous F → (∀ x, x ∉ tsupport ψ → F x = 0) → Integrable F :=
      fun F hF h0 => hF.integrable_of_hasCompactSupport (HasCompactSupport.intro
        hψ.hasCompactSupport h0)
    have hψ0 : ∀ x, x ∉ tsupport ψ → ψ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
    have hψc : Continuous fun x => Covector.ofAlt (ψ x) :=
      Covector.ofAlt.continuous.comp hψ.contDiff.continuous
    have hΘc : Continuous fun x => Covector.ofAlt (codiff ψ x) :=
      Covector.ofAlt.continuous.comp hψ.codiff.contDiff.continuous
    have hΘs : HasCompactSupport fun x => Covector.ofAlt (codiff ψ x) :=
      hψ.codiff.hasCompactSupport.comp_left (g := Covector.ofAlt) (map_zero _)
    have I1 : Integrable fun x => ⟪Covector.ofAlt
        (extDeriv (fun z => (smoothOp e a b r s (HΛ.toL2 p) z).toAlt) x),
        Covector.ofAlt (ψ x)⟫ :=
      hint _ ((Covector.ofAlt.continuous.comp hdc).inner hψc) (fun x hx => by simp [hψ0 x hx])
    have I2 : Integrable fun x => ⟪smoothOp e a b r s (HΛ.toL2 (HΛ.d p)) x,
        Covector.ofAlt (ψ x)⟫ :=
      hint _ (hRg.inner hψc) (fun x hx => by simp [hψ0 x hx])
    simp only [hAx, inner_sub_left]
    rw [integral_sub I1 I2, sub_eq_zero]
    have h1 := integral_inner_extDeriv_eq (ω := fun z => (smoothOp e a b r s (HΛ.toL2 p) z).toAlt)
      (hRf.of_le (by exact_mod_cast le_top)) (hψ.contDiff.of_le (by exact_mod_cast le_top))
      hψ.hasCompactSupport
    simp only [Covector.ofAlt_toAlt] at h1
    rw [h1]
    have f1 := sd_fubini (e := e) (a := a) (b := b) (hint1 (HΛ.toL2 p))
      ((Lp.stronglyMeasurable _).indicator hm) hΘc hΘs ((1 - s) ^ k) r s hl ht
    have f2 := sd_fubini (e := e) (a := a) (b := b) (hint1 (HΛ.toL2 (HΛ.d p)))
      ((Lp.stronglyMeasurable _).indicator hm) hψc
      (hψ.hasCompactSupport.comp_left (g := Covector.ofAlt) (map_zero _)) ((1 - s) ^ (k + 1)) r s
      hl ht
    change ∫ x, ⟪∫ y, unitBump y • ((1 - s) ^ k • (box e a b).indicator (⇑(HΛ.toL2 p))
        (shrinkMap e a b r s y x)), Covector.ofAlt (codiff ψ x)⟫ =
      ∫ x, ⟪∫ y, unitBump y • ((1 - s) ^ (k + 1) • (box e a b).indicator
        (⇑(HΛ.toL2 (HΛ.d p))) (shrinkMap e a b r s y x)), Covector.ofAlt (ψ x)⟫
    rw [f1, f2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    by_cases hρ : unitBump y = 0
    · simp [hρ]
    have hy := (sd_unitBump_support hρ).le
    have hT : ∀ x ∈ box e a b, (1 - s) • x + (boxCenter e a b - (1 - s) • boxCenter e a b +
        (s * r) • y) ∈ box e a b := by
      intro x hx
      have := shrinkMap_mem_box hab hr hrw hs0 hs1 hy (subset_closure hx)
      rwa [sd_shrinkMap_eq] at this
    simp only [sd_shrinkMap_eq]
    rw [sd_key hl _ hT p hψ]
    ring
  -- fundamental lemma
  have hAL := memLp_ofAlt_of_continuous (isOpen_box e a b) (Tensor.isBounded_box e a b) hAc
  have hzero : (hAL.toLp _ : L2Form (box e a b) (k + 1)) = 0 := by
    refine HasWeakExtDeriv.eq_zero_of_forall_inner_toLp_eq_zero (isOpen_box e a b) fun φ hφ => ?_
    have hz : ∀ x, x ∉ box e a b → φ x = 0 := fun x hx =>
      image_eq_zero_of_notMem_tsupport fun h => hx (hφ.tsupport_subset h)
    rw [L2.inner_def]
    calc ∫ x, ⟪(hAL.toLp _ : L2Form (box e a b) (k + 1)) x, hφ.toLp x⟫ ∂(volume.restrict (box e a b))
        = ∫ x, ⟪Covector.ofAlt (A x), Covector.ofAlt (φ x)⟫ ∂(volume.restrict (box e a b)) := by
          refine integral_congr_ae ?_
          filter_upwards [hAL.coeFn_toLp, hφ.coeFn_toLp] with x h1 h2
          rw [h1, h2]
      _ = ∫ x, ⟪Covector.ofAlt (A x), Covector.ofAlt (φ x)⟫ :=
          setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [hz x hx]
      _ = 0 := key hφ
  have hae : (fun x => Covector.ofAlt (A x)) =ᵐ[volume.restrict (box e a b)]
      (fun _ => (0 : Covector E (k + 1))) := by
    filter_upwards [hAL.coeFn_toLp, Lp.eq_zero_iff_ae_eq_zero.1 hzero] with x h1 h2
    rw [← h1, h2]
    rfl
  have hcont : Continuous fun x => Covector.ofAlt (A x) := Covector.ofAlt.continuous.comp hAc
  have hbox : Set.EqOn (fun x => Covector.ofAlt (A x)) (fun _ => (0 : Covector E (k + 1)))
      (box e a b) :=
    Measure.eqOn_open_of_ae_eq hae (isOpen_box e a b) hcont.continuousOn continuousOn_const
  have hcl : closure (box e a b) ⊆ {x | Covector.ofAlt (A x) = 0} :=
    closure_minimal (fun x hx => hbox hx) (isClosed_eq hcont continuous_const)
  have h0 := hcl hx
  simp only [Set.mem_ofPred_eq, hAx, sub_eq_zero] at h0
  exact h0

end FEEC
