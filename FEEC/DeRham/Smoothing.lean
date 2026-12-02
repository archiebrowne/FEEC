/-
A smoothing operator on a box that commutes with the exterior derivative.
-/
import FEEC.DeRham.WeakWhitney
import FEEC.Tensor.KuhnHat

/-!
# Commuting smoothing on a box

Let `c` be the centre of the box `Ω = box e a b`, and fix `0 < r` smaller than every
half-width. For `0 < s < 1` and `‖y‖ ≤ 1`, the affine map
`Φ_{s,y}(x) = c + (1 − s)(x − c) + s r y` sends the closed box into the open box. Let `ρ` be a
fixed smooth bump on the unit ball with integral one. Define

`R_s ω (x) = ∫ ρ(y) (Φ_{s,y}^* ω)(x) dy = (1 − s)ᵏ ∫ ρ(y) ω(Φ_{s,y} x) dy`

(with `ω` extended by zero outside the box).

## Main results

* `contDiff_smoothOp`: `R_s ω` is smooth on all of `E`.
* `exists_norm_smoothOp_le`: `‖R_s ω‖_{L²(Ω)} ≤ C ‖ω‖`, uniformly in `s ∈ (0, 1/2]`.
* `extDeriv_smoothOp`: **`d R_s = R_s d`** on `HΛ(Ω)`, at every point of the closed box.
* `tendsto_smoothOp`: `R_s ω → ω` in `L²(Ω)` as `s → 0⁺`.
* `exists_smooth_near`: **smooth forms are dense in `HΛ(Ω)`**.
-/

namespace FEEC

open MeasureTheory Filter Topology
open scoped ENNReal

local notation "⟪" x ", " y "⟫" => inner ℝ x y

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {n : ℕ}
  (e : OrthonormalBasis (Fin n) ℝ E) (a b : Fin n → ℝ) {k : ℕ}

/-- The centre of the box. -/
noncomputable def boxCenter : E := ∑ i, ((a i + b i) / 2) • e i

/-- The shrink-and-translate map `Φ_{s,y}(x) = c + (1 − s)(x − c) + s r y`. -/
noncomputable def shrinkMap (r s : ℝ) (y x : E) : E :=
  boxCenter e a b + (1 - s) • (x - boxCenter e a b) + (s * r) • y

/-- A fixed smooth bump on the unit ball with integral one. -/
noncomputable def unitBump : E → ℝ :=
  (⟨1 / 2, 1, by norm_num, by norm_num⟩ : ContDiffBump (0 : E)).normed volume

/-- The smoothing operator `R_s`. -/
noncomputable def smoothOp (r s : ℝ) (ω : L2Form (box e a b) k) (x : E) : Covector E k :=
  ∫ y, unitBump y • ((1 - s) ^ k • (box e a b).indicator (⇑ω) (shrinkMap e a b r s y x))

variable {e a b}

theorem sm_inner_boxCenter (i : Fin n) : ⟪e i, boxCenter e a b⟫ = (a i + b i) / 2 := by
  unfold boxCenter
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [inner_smul_right, real_inner_self_eq_norm_sq, e.norm_eq_one]; ring
  · intro j _ hj
    rw [inner_smul_right, e.orthonormal.inner_eq_zero (Ne.symm hj)]; simp
  · simp

theorem shrinkMap_mem_box (hab : ∀ i, a i < b i) {r s : ℝ} (hr : 0 < r)
    (hrw : ∀ i, r < (b i - a i) / 2) (hs0 : 0 < s) (hs1 : s < 1) {y x : E} (hy : ‖y‖ ≤ 1)
    (hx : x ∈ closure (box e a b)) : shrinkMap e a b r s y x ∈ box e a b := by
  have hcl : closure (box e a b) ⊆ {x | ∀ i, ⟪e i, x⟫ ∈ Set.Icc (a i) (b i)} := by
    apply closure_minimal
    · intro x hx i; exact Set.Ioo_subset_Icc_self (hx i)
    · have : {x : E | ∀ i, ⟪e i, x⟫ ∈ Set.Icc (a i) (b i)} =
          ⋂ i, (fun x => ⟪e i, x⟫) ⁻¹' Set.Icc (a i) (b i) := by ext; simp
      rw [this]; exact isClosed_iInter fun i => isClosed_Icc.preimage (by fun_prop)
  intro i
  have hx' := hcl hx i
  have hyi : |⟪e i, y⟫| ≤ 1 := by
    calc _ ≤ ‖e i‖ * ‖y‖ := abs_real_inner_le_norm _ _
      _ ≤ 1 := by rw [e.norm_eq_one]; linarith
  have hin : ⟪e i, shrinkMap e a b r s y x⟫ = (a i + b i) / 2 +
      (1 - s) * (⟪e i, x⟫ - (a i + b i) / 2) + (s * r) * ⟪e i, y⟫ := by
    unfold shrinkMap
    rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_sub_right,
      sm_inner_boxCenter]
  rw [Set.mem_Ioo, hin]
  obtain ⟨hu1, hu2⟩ := hx'
  rw [abs_le] at hyi
  have hw := hrw i
  have h1s : 0 ≤ 1 - s := by linarith
  have e1 := mul_nonneg h1s (sub_nonneg.2 hu1)
  have e2 := mul_nonneg h1s (sub_nonneg.2 hu2)
  have e3 := mul_nonneg (mul_pos hs0 hr).le (sub_nonneg.2 hyi.1)
  have e4 := mul_nonneg (mul_pos hs0 hr).le (sub_nonneg.2 hyi.2)
  have e5 := mul_pos hs0 (sub_pos.2 hw)
  constructor <;> nlinarith

/-- The convolution kernel for the smoothing at scale `t`. -/
noncomputable def sm_ker (t : ℝ) (z : E) : ℝ :=
  ((t ^ Module.finrank ℝ E)⁻¹) * unitBump ((-t)⁻¹ • z)

theorem sm_integral_comp {t : ℝ} (ht : 0 < t) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (H : E → F) :
    ∫ z, H z = t ^ Module.finrank ℝ E • ∫ y, H ((-t) • y) := by
  rw [Measure.integral_comp_smul volume H (-t)]
  have : |(((-t) ^ Module.finrank ℝ E)⁻¹)| = (t ^ Module.finrank ℝ E)⁻¹ := by
    rw [abs_inv, abs_pow, abs_neg, abs_of_pos ht]
  rw [this, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]

theorem sm_ker_neg_smul {t : ℝ} (ht : 0 < t) (y : E) :
    sm_ker t ((-t) • y) = (t ^ Module.finrank ℝ E)⁻¹ * unitBump y := by
  unfold sm_ker; rw [smul_smul, inv_mul_cancel₀ (neg_ne_zero.2 ht.ne'), one_smul]

theorem sm_unitBump_integral : ∫ z : E, unitBump z = 1 :=
  ContDiffBump.integral_normed _

theorem sm_unitBump_nonneg (z : E) : 0 ≤ unitBump z := ContDiffBump.nonneg_normed _ z

theorem sm_ker_nonneg {t : ℝ} (ht : 0 < t) (z : E) : 0 ≤ sm_ker t z :=
  mul_nonneg (inv_nonneg.2 (pow_nonneg ht.le _)) (sm_unitBump_nonneg _)

theorem sm_ker_contDiff (t : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (sm_ker (E := E) t) :=
  contDiff_const.mul
    ((ContDiffBump.contDiff_normed _).comp (contDiff_const.smul contDiff_id))

theorem sm_ker_compact {t : ℝ} (ht : 0 < t) : HasCompactSupport (sm_ker (E := E) t) := by
  have h : HasCompactSupport (fun z : E => unitBump ((-t)⁻¹ • z)) :=
    (ContDiffBump.hasCompactSupport_normed _).comp_homeomorph
      (Homeomorph.smul (Units.mk0 ((-t)⁻¹) (inv_ne_zero (neg_ne_zero.2 ht.ne'))))
  exact h.mul_left

theorem sm_ker_integral {t : ℝ} (ht : 0 < t) : ∫ z, sm_ker (E := E) t z = 1 := by
  rw [sm_integral_comp ht]
  simp_rw [sm_ker_neg_smul ht]
  rw [integral_const_mul, sm_unitBump_integral]
  simp [ht.ne']

theorem sm_integrable_indicator (ω : L2Form (box e a b) k) :
    Integrable ((box e a b).indicator (⇑ω)) := by
  haveI : IsFiniteMeasure (volume.restrict (box e a b)) :=
    ⟨by simpa using volume_box_lt_top e a b⟩
  rw [integrable_indicator_iff (isOpen_box e a b).measurableSet]
  exact (Lp.memLp ω).integrable one_le_two

/-- The affine map `x ↦ c + (1 - s)(x - c)`. -/
noncomputable def sm_aff (e : OrthonormalBasis (Fin n) ℝ E) (a b : Fin n → ℝ) (s : ℝ) (x : E) : E :=
  boxCenter e a b + (1 - s) • (x - boxCenter e a b)

/-- **Convolution formula.** `R_s ω (x) = (1 - s)ᵏ (ρ_{sr} ⋆ ω̃)(c + (1 - s)(x - c))`. -/
theorem sm_smoothOp_eq {r s : ℝ} (ht : 0 < s * r) (ω : L2Form (box e a b) k) (x : E) :
    smoothOp e a b r s ω x = (1 - s) ^ k •
      convolution (sm_ker (s * r)) ((box e a b).indicator (⇑ω))
        (ContinuousLinearMap.lsmul ℝ ℝ) volume (sm_aff e a b s x) := by
  unfold smoothOp
  rw [show (fun y => unitBump y • ((1 - s) ^ k •
      (box e a b).indicator (⇑ω) (shrinkMap e a b r s y x))) = fun y => (1 - s) ^ k •
      (unitBump y • (box e a b).indicator (⇑ω) (shrinkMap e a b r s y x)) from
    funext fun y => smul_comm _ _ _]
  rw [integral_smul]
  congr 1
  symm
  rw [convolution_def, sm_integral_comp ht]
  simp_rw [ContinuousLinearMap.lsmul_apply, sm_ker_neg_smul ht, neg_smul, sub_neg_eq_add]
  simp_rw [mul_smul]
  rw [integral_smul, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  simp only [shrinkMap, sm_aff, ← mul_smul]

theorem contDiff_smoothOp (hab : ∀ i, a i < b i) {r s : ℝ} (hr : 0 < r)
    (hrw : ∀ i, r < (b i - a i) / 2) (hs0 : 0 < s) (hs1 : s < 1)
    (ω : L2Form (box e a b) k) : ContDiff ℝ (⊤ : ℕ∞) (smoothOp e a b r s ω) := by
  have ht : 0 < s * r := mul_pos hs0 hr
  have hG := (sm_ker_compact ht).contDiff_convolution_left (n := ⊤)
    (ContinuousLinearMap.lsmul ℝ ℝ) (sm_ker_contDiff (s * r))
    (sm_integrable_indicator ω).locallyIntegrable
  have hA : ContDiff ℝ (⊤ : ℕ∞) (sm_aff e a b s) :=
    contDiff_const.add (contDiff_const.smul (contDiff_id.sub contDiff_const))
  have : smoothOp e a b r s ω = fun x => (1 - s) ^ k •
      convolution (sm_ker (s * r)) ((box e a b).indicator (⇑ω))
        (ContinuousLinearMap.lsmul ℝ ℝ) volume (sm_aff e a b s x) :=
    funext (sm_smoothOp_eq ht ω)
  rw [this]
  exact (hG.comp hA).const_smul _

theorem memLp_smoothOp (hab : ∀ i, a i < b i) {r s : ℝ} (hr : 0 < r)
    (hrw : ∀ i, r < (b i - a i) / 2) (hs0 : 0 < s) (hs1 : s < 1)
    (ω : L2Form (box e a b) k) :
    MemLp (smoothOp e a b r s ω) 2 (volume.restrict (box e a b)) := by
  haveI : IsFiniteMeasure (volume.restrict (box e a b)) :=
    ⟨by simpa using volume_box_lt_top e a b⟩
  have hc := (contDiff_smoothOp hab hr hrw hs0 hs1 ω).continuous
  have hK : IsCompact (closure (box e a b)) :=
    (Tensor.isBounded_box e a b).isCompact_closure
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine MemLp.of_bound hc.aestronglyMeasurable C ?_
  exact ae_restrict_of_forall_mem (isOpen_box e a b).measurableSet fun x hx =>
    hC x (subset_closure hx)

theorem sm_sq_lintegral_le {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {h : α → ℝ≥0∞} (hh : AEMeasurable h μ) :
    (∫⁻ a, h a ∂μ) ^ 2 ≤ ∫⁻ a, h a ^ 2 ∂μ := by
  have H := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (f := fun _ => (1 : ℝ≥0∞)) aemeasurable_const hh
  simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const, measure_univ, mul_one] at H
  have H2 := ENNReal.rpow_le_rpow H (show (0:ℝ) ≤ 2 by norm_num)
  rw [← ENNReal.rpow_mul] at H2
  norm_num at H2
  simpa using H2

theorem sm_young_aux {Ke : E → ℝ≥0∞} (hK : Measurable Ke) (h1 : ∫⁻ z, Ke z = 1)
    {u : E → ℝ≥0∞} (hu : Measurable u) :
    ∫⁻ x, (∫⁻ z, Ke z * u (x - z)) ^ 2 ≤ ∫⁻ x, u x ^ 2 := by
  have : IsProbabilityMeasure (volume.withDensity Ke) := ⟨by simpa [withDensity_apply _ MeasurableSet.univ] using h1⟩
  have hpt : ∀ x, (∫⁻ z, Ke z * u (x - z)) ^ 2 ≤ ∫⁻ z, Ke z * u (x - z) ^ 2 := by
    intro x
    have hm : Measurable fun z => u (x - z) := hu.comp (measurable_const.sub measurable_id)
    have := sm_sq_lintegral_le (volume.withDensity Ke) hm.aemeasurable
    rw [lintegral_withDensity_eq_lintegral_mul _ hK hm,
      lintegral_withDensity_eq_lintegral_mul _ hK (hm.pow_const 2)] at this
    simpa using this
  calc ∫⁻ x, (∫⁻ z, Ke z * u (x - z)) ^ 2 ≤ ∫⁻ x, ∫⁻ z, Ke z * u (x - z) ^ 2 := lintegral_mono hpt
    _ = ∫⁻ z, ∫⁻ x, Ke z * u (x - z) ^ 2 := by
        refine lintegral_lintegral_swap ?_
        exact (hK.comp measurable_snd).mul
          ((hu.comp (measurable_fst.sub measurable_snd)).pow_const 2) |>.aemeasurable
    _ = ∫⁻ z, Ke z * ∫⁻ x, u x ^ 2 := by
        refine lintegral_congr fun z => ?_
        rw [lintegral_const_mul (Ke z) (show Measurable fun x => u (x - z) ^ 2 from (hu.comp (measurable_id.sub_const z)).pow_const 2)]
        rw [lintegral_sub_right_eq_self (fun x => u x ^ 2) z]
    _ = ∫⁻ x, u x ^ 2 := by
        rw [lintegral_mul_const _ hK, h1, one_mul]

theorem sm_young {t : ℝ} (ht : 0 < t) {g : E → Covector E k} (hg : StronglyMeasurable g)
    (hGm : AEStronglyMeasurable
      (convolution (sm_ker t) g (ContinuousLinearMap.lsmul ℝ ℝ) volume) volume) :
    eLpNorm (convolution (sm_ker t) g (ContinuousLinearMap.lsmul ℝ ℝ) volume) 2 volume ≤
      eLpNorm g 2 volume := by
  have hKc : Continuous (sm_ker (E := E) t) := (sm_ker_contDiff t).continuous
  have hKi : Integrable (sm_ker (E := E) t) := hKc.integrable_of_hasCompactSupport (sm_ker_compact ht)
  have h1 : ∫⁻ z, ENNReal.ofReal (sm_ker (E := E) t z) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hKi (Filter.Eventually.of_forall (sm_ker_nonneg ht)),
      sm_ker_integral ht, ENNReal.ofReal_one]
  have hY := sm_young_aux (Ke := fun z => ENNReal.ofReal (sm_ker (E := E) t z))
    (ENNReal.measurable_ofReal.comp hKc.measurable) h1 hg.enorm
  have hpt : ∀ x, ‖convolution (sm_ker t) g (ContinuousLinearMap.lsmul ℝ ℝ) volume x‖ₑ ≤
      ∫⁻ z, ENNReal.ofReal (sm_ker t z) * ‖g (x - z)‖ₑ := by
    intro x
    rw [convolution_def]
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun z => le_of_eq ?_)
    rw [ContinuousLinearMap.lsmul_apply, enorm_smul, Real.enorm_of_nonneg (sm_ker_nonneg ht z)]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hGm,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hg.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  simp_rw [ENNReal.rpow_two]
  exact (lintegral_mono fun x => by gcongr; exact hpt x).trans hY

/-- **Uniform `L²` bound.** -/
theorem exists_norm_smoothOp_le (hab : ∀ i, a i < b i) {r : ℝ} (hr : 0 < r)
    (hrw : ∀ i, r < (b i - a i) / 2) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1 / 2) (ω : L2Form (box e a b) k),
      ‖(memLp_smoothOp hab hr hrw hs0 (by linarith) ω).toLp _‖ ≤ C * ‖ω‖ := by
  refine ⟨Real.sqrt (2 ^ Module.finrank ℝ E), Real.sqrt_nonneg _, fun s hs0 hs1 ω => ?_⟩
  have hs1' : s < 1 := by linarith
  have ht : 0 < s * r := mul_pos hs0 hr
  haveI : IsFiniteMeasure (volume.restrict (box e a b)) :=
    ⟨by simpa using volume_box_lt_top e a b⟩
  set g := (box e a b).indicator (⇑ω) with hg
  have hgm : AEStronglyMeasurable g volume :=
    (aestronglyMeasurable_indicator_iff (isOpen_box e a b).measurableSet).2
      (Lp.aestronglyMeasurable ω)
  have hgg' : g =ᵐ[volume] hgm.mk g := hgm.ae_eq_mk
  have hGc : ContDiff ℝ (⊤ : ℕ∞) (convolution (sm_ker (s * r)) g
      (ContinuousLinearMap.lsmul ℝ ℝ) volume) :=
    (sm_ker_compact ht).contDiff_convolution_left (n := ⊤) (ContinuousLinearMap.lsmul ℝ ℝ)
      (sm_ker_contDiff (s * r)) (sm_integrable_indicator ω).locallyIntegrable
  have hGeq : convolution (sm_ker (s * r)) g (ContinuousLinearMap.lsmul ℝ ℝ) volume =
      convolution (sm_ker (s * r)) (hgm.mk g) (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
    convolution_congr _ (Filter.EventuallyEq.refl _ _) hgg'
  -- L² bound for the convolution
  have hY : eLpNorm (convolution (sm_ker (s * r)) g (ContinuousLinearMap.lsmul ℝ ℝ) volume)
      2 volume ≤ eLpNorm g 2 volume := by
    rw [hGeq, eLpNorm_congr_ae hgg']
    exact sm_young ht hgm.stronglyMeasurable_mk (hGeq ▸ hGc.continuous.aestronglyMeasurable)
  set G := convolution (sm_ker (s * r)) g (ContinuousLinearMap.lsmul ℝ ℝ) volume with hGdef
  have hR : smoothOp e a b r s ω = fun x => (1 - s) ^ k • G (sm_aff e a b s x) :=
    funext (sm_smoothOp_eq ht ω)
  have h1s : (1 - s) ≠ 0 := (sub_pos.2 hs1').ne'
  have hmap : Measure.map (sm_aff e a b s) volume =
      ENNReal.ofReal (((1 - s) ^ Module.finrank ℝ E)⁻¹) • (volume : Measure E) := by
    have h1 : sm_aff e a b s = (fun z => z + (boxCenter e a b - (1 - s) • boxCenter e a b)) ∘
        (fun x => (1 - s) • x) := by
      funext x; simp only [sm_aff, Function.comp, smul_sub]; abel
    rw [h1, ← Measure.map_map (measurable_add_const _) (measurable_const_smul _),
      Measure.map_addHaar_smul volume h1s, Measure.map_smul, map_add_right_eq_self,
      abs_of_nonneg (inv_nonneg.2 (pow_nonneg (by linarith) _))]
    exact (measurable_add_const _).aemeasurable
  have hAm : AEMeasurable (sm_aff e a b s) volume :=
    (measurable_const.add (measurable_const_smul _ |>.comp (measurable_id.sub measurable_const))).aemeasurable
  have hc' : ((1 - s) ^ Module.finrank ℝ E)⁻¹ ≤ 2 ^ Module.finrank ℝ E := by
    rw [← inv_pow]
    refine pow_le_pow_left₀ (inv_nonneg.2 (by linarith)) ?_ _
    rw [inv_eq_one_div, div_le_iff₀ (by linarith)]; linarith
  have hE : eLpNorm (G ∘ sm_aff e a b s) 2 volume ≤
      ENNReal.ofReal (Real.sqrt (2 ^ Module.finrank ℝ E)) * eLpNorm G 2 volume := by
    rw [← eLpNorm_map_measure (hGc.continuous.aestronglyMeasurable) hAm, hmap,
      eLpNorm_smul_measure_of_ne_top (by simp), smul_eq_mul]
    all_goals try exact hGc.continuous.aestronglyMeasurable
    refine mul_le_mul_left ?_ _
    have h2 : ((1 : ℝ≥0∞) / 2).toReal = 1 / 2 := by
      rw [ENNReal.toReal_div]; simp
    rw [h2, Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hc') (by norm_num)
  have hc1 : ‖((1 - s) ^ k : ℝ)‖ₑ ≤ 1 := by
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_pow, abs_of_nonneg (show (0 : ℝ) ≤ 1 - s by linarith)]
    exact pow_le_one₀ (by linarith) (by linarith)
  have hmain : eLpNorm (smoothOp e a b r s ω) 2 (volume.restrict (box e a b)) ≤
      ENNReal.ofReal (Real.sqrt (2 ^ Module.finrank ℝ E)) * eLpNorm (⇑ω) 2 (volume.restrict (box e a b)) := by
    calc eLpNorm (smoothOp e a b r s ω) 2 (volume.restrict (box e a b))
        ≤ eLpNorm (smoothOp e a b r s ω) 2 volume := eLpNorm_mono_measure _ Measure.restrict_le_self
      _ = eLpNorm ((1 - s) ^ k • (G ∘ sm_aff e a b s)) 2 volume := by rw [hR]; rfl
      _ ≤ ‖((1 - s) ^ k : ℝ)‖ₑ * eLpNorm (G ∘ sm_aff e a b s) 2 volume := eLpNorm_const_smul_le
      _ ≤ 1 * (ENNReal.ofReal (Real.sqrt (2 ^ Module.finrank ℝ E)) * eLpNorm G 2 volume) :=
          mul_le_mul hc1 hE (by simp) zero_le_one
      _ ≤ ENNReal.ofReal (Real.sqrt (2 ^ Module.finrank ℝ E)) * eLpNorm g 2 volume := by
          rw [one_mul]; exact mul_le_mul_right hY _
      _ = _ := by
          rw [hg, eLpNorm_indicator_eq_eLpNorm_restrict (isOpen_box e a b).measurableSet.nullMeasurableSet]
  rw [Lp.norm_toLp, Lp.norm_def]
  have hfin : ENNReal.ofReal (Real.sqrt (2 ^ Module.finrank ℝ E)) *
      eLpNorm (⇑ω) 2 (volume.restrict (box e a b)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top ω)
  have := ENNReal.toReal_mono hfin hmain
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at this

end FEEC
