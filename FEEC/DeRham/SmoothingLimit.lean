/-
Convergence of the smoothing operator; density of smooth forms in HΛ of a box.
-/
import FEEC.DeRham.SmoothingDeriv

namespace FEEC

open MeasureTheory Filter Topology

local notation "⟪" x ", " y "⟫" => inner ℝ x y

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {n : ℕ}
  {e : OrthonormalBasis (Fin n) ℝ E} {a b : Fin n → ℝ} {k : ℕ}


section SL

private lemma sl_fin (e : OrthonormalBasis (Fin n) ℝ E) (a b : Fin n → ℝ) :
    IsFiniteMeasure (volume.restrict (box e a b)) :=
  ⟨by simpa using (Tensor.isBounded_box e a b).measure_lt_top⟩

private lemma sl_ae_comp {t : ℝ} (ht : t ≠ 0) (A : E) {P : E → Prop}
    (h : ∀ᵐ z ∂(volume : Measure E), P z) : ∀ᵐ y ∂(volume : Measure E), P (A + t • y) := by
  have h1 : QuasiMeasurePreserving (fun y : E => t • y) volume volume :=
    Measure.quasiMeasurePreserving_smul volume ht
  have h2 : QuasiMeasurePreserving (fun z : E => A + z) volume volume :=
    (measurePreserving_add_left volume A).quasiMeasurePreserving
  exact (QuasiMeasurePreserving.comp h2 h1).ae h

private lemma sl_unitBump_support : Function.support (unitBump (E := E)) = Metric.ball 0 1 :=
  ContDiffBump.support_normed_eq _

private lemma sl_unitBump_nonneg (y : E) : 0 ≤ unitBump y := ContDiffBump.nonneg_normed _ _

private lemma sl_integral_unitBump : ∫ y : E, unitBump y = 1 := ContDiffBump.integral_normed _

private lemma sl_unitBump_cs : HasCompactSupport (unitBump (E := E)) :=
  ContDiffBump.hasCompactSupport_normed _

private lemma sl_unitBump_eq_zero {y : E} (hy : y ∉ Metric.ball (0 : E) 1) : unitBump y = 0 := by
  rw [← sl_unitBump_support] at hy
  simpa using hy

private lemma sl_unitBump_cont : Continuous (unitBump (E := E)) :=
  ContDiffBump.continuous_normed _

private lemma sl_integrable (ω : L2Form (box e a b) k) (A : E) {t : ℝ} (ht : t ≠ 0) (c : ℝ) :
    Integrable (fun y : E => unitBump y • (c • (box e a b).indicator (⇑ω) (A + t • y))) := by
  have := sl_fin e a b
  have hf : Integrable ((box e a b).indicator (⇑ω)) volume := by
    rw [integrable_indicator_iff (isOpen_box e a b).measurableSet]
    exact (Lp.memLp ω).integrable (by norm_num)
  have h1 : Integrable (fun y : E => (box e a b).indicator (⇑ω) (A + t • y)) volume :=
    (hf.comp_add_left A).comp_smul ht
  have h2 : Integrable (fun y : E => c • (box e a b).indicator (⇑ω) (A + t • y)) volume :=
    h1.smul c
  obtain ⟨C, hC⟩ := (sl_unitBump_cont (E := E)).bounded_above_of_compact_support sl_unitBump_cs
  exact h2.bdd_smul C (sl_unitBump_cont (E := E)).aestronglyMeasurable (Filter.Eventually.of_forall hC)

private lemma sl_shrink {r s : ℝ} (y x : E) :
    shrinkMap e a b r s y x =
      (boxCenter e a b + (1 - s) • (x - boxCenter e a b)) + (s * r) • y := rfl

private lemma sl_ind_ae (f₁ f₂ : E → Covector E k)
    (h : f₁ =ᵐ[volume.restrict (box e a b)] f₂) :
    ∀ᵐ z ∂(volume : Measure E), (box e a b).indicator f₁ z = (box e a b).indicator f₂ z := by
  have := (ae_restrict_iff' (isOpen_box e a b).measurableSet).1 h
  filter_upwards [this] with z hz
  by_cases hzb : z ∈ box e a b
  · simp [Set.indicator_of_mem hzb, hz hzb]
  · simp [Set.indicator_of_notMem hzb]

private lemma sl_smoothOp_sub {r s : ℝ} (hr : 0 < r) (hs0 : 0 < s)
    (ω η : L2Form (box e a b) k) (x : E) :
    smoothOp e a b r s (ω - η) x = smoothOp e a b r s ω x - smoothOp e a b r s η x := by
  have ht : s * r ≠ 0 := (mul_pos hs0 hr).ne'
  unfold smoothOp
  have i1 := sl_integrable ω (boxCenter e a b + (1 - s) • (x - boxCenter e a b)) ht ((1 - s) ^ k)
  have i2 := sl_integrable η (boxCenter e a b + (1 - s) • (x - boxCenter e a b)) ht ((1 - s) ^ k)
  simp only [← sl_shrink] at i1 i2
  rw [← integral_sub i1 i2]
  have hae : (⇑(ω - η)) =ᵐ[volume.restrict (box e a b)] (⇑ω - ⇑η) := Lp.coeFn_sub ω η
  have h2 := sl_ind_ae _ _ hae
  have h3 := sl_ae_comp ht (boxCenter e a b + (1 - s) • (x - boxCenter e a b)) h2
  refine integral_congr_ae ?_
  filter_upwards [h3] with y hy
  simp only [← sl_shrink] at hy
  rw [hy]
  simp [Set.indicator_sub', smul_sub]

private lemma sl_smoothOp_toLp (hab : ∀ i, a i < b i) {r s : ℝ} (hr : 0 < r)
    (hrw : ∀ i, r < (b i - a i) / 2) (hs0 : 0 < s) (hs1 : s < 1)
    {g : E → Covector E k} (hgm : MemLp g 2 (volume.restrict (box e a b))) {x : E}
    (hx : x ∈ closure (box e a b)) :
    smoothOp e a b r s (hgm.toLp g) x =
      ∫ y, unitBump y • ((1 - s) ^ k • g (shrinkMap e a b r s y x)) := by
  have ht : s * r ≠ 0 := (mul_pos hs0 hr).ne'
  unfold smoothOp
  have h1 : (⇑(hgm.toLp g)) =ᵐ[volume.restrict (box e a b)] g := MemLp.coeFn_toLp hgm
  have h2 := (ae_restrict_iff' (isOpen_box e a b).measurableSet).1 h1
  have h3 := sl_ae_comp ht (boxCenter e a b + (1 - s) • (x - boxCenter e a b)) h2
  refine integral_congr_ae ?_
  filter_upwards [h3] with y hy
  simp only [← sl_shrink] at hy
  by_cases hyb : y ∈ Metric.ball (0 : E) 1
  · have hmem := shrinkMap_mem_box hab hr hrw hs0 hs1
      (le_of_lt (by simpa using hyb)) hx
    rw [Set.indicator_of_mem hmem, hy hmem]
  · simp [sl_unitBump_eq_zero hyb]

private lemma sl_unif {r : ℝ} (hr : 0 < r) {g : E → Covector E k} (hg : Continuous g)
    (hgc : HasCompactSupport g) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ x ∈ box e a b,
      ‖(∫ y, unitBump y • ((1 - s) ^ k • g (shrinkMap e a b r s y x))) - g x‖ ≤ ε := by
  obtain ⟨B, hB⟩ := hg.bounded_above_of_compact_support hgc
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB 0)
  obtain ⟨δ, hδ, hδg⟩ := Metric.uniformContinuous_iff.1
    (hgc.uniformContinuous_of_continuous hg) (ε / 2) (by positivity)
  obtain ⟨M0, hM0⟩ := (isBounded_iff_forall_norm_le).1 (Tensor.isBounded_box e a b)
  set M : ℝ := |M0| + ‖boxCenter e a b‖ + r with hMdef
  have hM : 0 ≤ M := by positivity
  have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < δ / (M + 1) :=
    (eventually_lt_nhds (by positivity)).filter_mono nhdsWithin_le_nhds
  have hcont : Continuous (fun s : ℝ => |(1 - s) ^ k - 1| * B) := by fun_prop
  have h2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), |(1 - s) ^ k - 1| * B < ε / 2 :=
    (hcont.tendsto 0 |>.eventually (gt_mem_nhds (by simp; positivity))).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [h1, h2, self_mem_nhdsWithin] with s hs1 hs2 hs0 x hx
  have hs0 : 0 < s := hs0
  have hint : Integrable (fun y : E => unitBump y • ((1 - s) ^ k • g (shrinkMap e a b r s y x))) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · have hc : Continuous (fun y : E => g (shrinkMap e a b r s y x)) :=
        hg.comp (by unfold shrinkMap; fun_prop)
      exact (sl_unitBump_cont (E := E)).smul (hc.const_smul ((1 - s) ^ k))
    · exact (sl_unitBump_cs (E := E)).smul_right
  have hconst : ∫ y : E, unitBump y • g x = g x := by
    rw [integral_smul_const, sl_integral_unitBump, one_smul]
  have hint2 : Integrable (fun y : E => unitBump y • g x) :=
    ((sl_unitBump_cont (E := E)).integrable_of_hasCompactSupport sl_unitBump_cs).smul_const _
  have hsub : (∫ y, unitBump y • ((1 - s) ^ k • g (shrinkMap e a b r s y x))) - g x =
      ∫ y, unitBump y • ((1 - s) ^ k • g (shrinkMap e a b r s y x) - g x) := by
    simp only [smul_sub]
    rw [integral_sub hint hint2, hconst]
  rw [hsub]
  have hbd : Integrable (fun y : E => unitBump y * ε) :=
    ((sl_unitBump_cont (E := E)).integrable_of_hasCompactSupport sl_unitBump_cs).mul_const _
  calc _ ≤ ∫ y : E, unitBump y * ε := by
        refine norm_integral_le_of_norm_le hbd (Filter.Eventually.of_forall fun y => ?_)
        by_cases hyb : y ∈ Metric.ball (0 : E) 1
        · have hy1 : ‖y‖ ≤ 1 := by simpa using hyb.out.le
          rw [norm_smul, Real.norm_of_nonneg (sl_unitBump_nonneg y)]
          refine mul_le_mul_of_nonneg_left ?_ (sl_unitBump_nonneg y)
          set z := shrinkMap e a b r s y x with hz
          have hzx : z - x = (s * r) • y - s • (x - boxCenter e a b) := by
            rw [hz, sl_shrink]; module
          have hxM : ‖x - boxCenter e a b‖ ≤ |M0| + ‖boxCenter e a b‖ :=
            (norm_sub_le _ _).trans (add_le_add ((hM0 x hx).trans (le_abs_self _)) le_rfl)
          have hzn : ‖z - x‖ ≤ s * M := by
            rw [hzx]
            refine (norm_sub_le _ _).trans ?_
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hs0.le,
              Real.norm_of_nonneg (mul_pos hs0 hr).le]
            calc s * r * ‖y‖ + s * ‖x - boxCenter e a b‖ ≤ s * r * 1 + s * (|M0| + ‖boxCenter e a b‖) := by
                  gcongr
              _ = s * M := by rw [hMdef]; ring
          have hzd : dist (g z) (g x) < ε / 2 := by
            refine hδg ?_
            rw [dist_eq_norm]
            refine lt_of_le_of_lt hzn ?_
            have : s * (M + 1) < δ := by rwa [lt_div_iff₀ (by positivity)] at hs1
            nlinarith
          have : (1 - s) ^ k • g z - g x = ((1 - s) ^ k - 1) • g z + (g z - g x) := by
            rw [sub_smul, one_smul]; abel
          rw [this]
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, Real.norm_eq_abs, ← dist_eq_norm]
          have := mul_le_mul_of_nonneg_left (hB z) (abs_nonneg ((1 - s) ^ k - 1))
          linarith
        · simp [sl_unitBump_eq_zero hyb]
    _ = ε := by rw [integral_mul_const, sl_integral_unitBump, one_mul]

/-- The family `s ↦ R_s` on `L²`, extended by the identity outside `(0, 1)`. -/
private noncomputable def slT (hab : ∀ i, a i < b i) {r : ℝ} (hr : 0 < r)
    (hrw : ∀ i, r < (b i - a i) / 2) (s : ℝ) (ω : L2Form (box e a b) k) :
    L2Form (box e a b) k :=
  if h : 0 < s ∧ s < 1 then (memLp_smoothOp hab hr hrw h.1 h.2 ω).toLp _ else ω

private lemma sl_slT_coe (hab : ∀ i, a i < b i) {r : ℝ} (hr : 0 < r)
    (hrw : ∀ i, r < (b i - a i) / 2) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (ω : L2Form (box e a b) k) :
    ⇑(slT hab hr hrw s ω) =ᵐ[volume.restrict (box e a b)] smoothOp e a b r s ω := by
  unfold slT
  rw [dif_pos ⟨hs0, hs1⟩]
  exact MemLp.coeFn_toLp _

private lemma sl_slT_sub (hab : ∀ i, a i < b i) {r : ℝ} (hr : 0 < r)
    (hrw : ∀ i, r < (b i - a i) / 2) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (ω η : L2Form (box e a b) k) :
    slT hab hr hrw s (ω - η) = slT hab hr hrw s ω - slT hab hr hrw s η := by
  refine Lp.ext ?_
  filter_upwards [sl_slT_coe hab hr hrw hs0 hs1 (ω - η), sl_slT_coe hab hr hrw hs0 hs1 ω,
    sl_slT_coe hab hr hrw hs0 hs1 η,
    Lp.coeFn_sub (slT hab hr hrw s ω) (slT hab hr hrw s η)] with x h1 h2 h3 h4
  rw [h4, Pi.sub_apply, h1, h2, h3, sl_smoothOp_sub hr hs0]

private lemma sl_tendsto_g (hab : ∀ i, a i < b i) {r : ℝ} (hr : 0 < r)
    (hrw : ∀ i, r < (b i - a i) / 2) {g : E → Covector E k} (hg : Continuous g)
    (hgc : HasCompactSupport g) (hgm : MemLp g 2 (volume.restrict (box e a b))) :
    Tendsto (fun s : ℝ => ‖slT hab hr hrw s (hgm.toLp g) - hgm.toLp g‖) (𝓝[>] 0) (𝓝 0) := by
  have := sl_fin e a b
  obtain ⟨K, hK0, hK⟩ : ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : L2Form (box e a b) k) (C : ℝ), 0 ≤ C →
      (∀ᵐ x ∂(volume.restrict (box e a b)), ‖f x‖ ≤ C) → ‖f‖ ≤ K * C :=
    ⟨_, by positivity, fun f C hC h => Lp.norm_le_of_ae_bound hC h⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε' : 0 < ε / (2 * (K + 1)) := by positivity
  filter_upwards [sl_unif (e := e) (a := a) (b := b) (k := k) hr hg hgc hε',
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with s hs hsI
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hb : ‖slT hab hr hrw s (hgm.toLp g) - hgm.toLp g‖ ≤ K * (ε / (2 * (K + 1))) := by
    refine hK _ _ hε'.le ?_
    filter_upwards [Lp.coeFn_sub (slT hab hr hrw s (hgm.toLp g)) (hgm.toLp g),
      sl_slT_coe hab hr hrw hsI.1 hsI.2 (hgm.toLp g), MemLp.coeFn_toLp hgm,
      ae_restrict_mem (isOpen_box e a b).measurableSet] with x h1 h2 h3 hx
    rw [h1, Pi.sub_apply, h2, h3, sl_smoothOp_toLp hab hr hrw hsI.1 hsI.2 hgm (subset_closure hx)]
    exact hs x hx
  refine lt_of_le_of_lt hb ?_
  have : K * (ε / (2 * (K + 1))) = ε / 2 * (K / (K + 1)) := by field_simp
  rw [this]
  have h2 : K / (K + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
  nlinarith

private lemma sl_dense (ω : L2Form (box e a b) k) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (g : E → Covector E k) (hg : Continuous g), HasCompactSupport g ∧
      ∃ hgm : MemLp g 2 (volume.restrict (box e a b)), ‖hgm.toLp g - ω‖ < δ := by
  have hmeas := (isOpen_box e a b).measurableSet
  have hf : MemLp ((box e a b).indicator (⇑ω)) 2 (volume : Measure E) := by
    rw [memLp_indicator_iff_restrict hmeas.nullMeasurableSet]
    exact Lp.memLp ω
  obtain ⟨g, hgc, hgn, hg, hgm⟩ := hf.exists_hasCompactSupport_eLpNorm_sub_le
    (ENNReal.ofNat_ne_top) (ε := ENNReal.ofReal (δ / 2)) (by simpa using half_pos hδ)
  have hgm' : MemLp g 2 (volume.restrict (box e a b)) := hgm.restrict _
  refine ⟨g, hg, hgc, hgm', ?_⟩
  rw [norm_sub_rev, Lp.norm_def]
  have e1 : ⇑(ω - hgm'.toLp g) =ᵐ[volume.restrict (box e a b)]
      ((box e a b).indicator (⇑ω) - g) := by
    filter_upwards [Lp.coeFn_sub ω (hgm'.toLp g), MemLp.coeFn_toLp hgm',
      ae_restrict_mem hmeas] with x h1 h2 hx
    rw [h1, Pi.sub_apply, h2, Pi.sub_apply, Set.indicator_of_mem hx]
  have h1 : eLpNorm (⇑(ω - hgm'.toLp g)) 2 (volume.restrict (box e a b)) ≤
      ENNReal.ofReal (δ / 2) := by
    rw [eLpNorm_congr_ae e1]
    exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans hgn
  have := ENNReal.toReal_le_of_le_ofReal (by positivity) h1
  linarith

end SL

/-- **`R_s ω → ω` in `L²`.** -/
theorem tendsto_smoothOp (hab : ∀ i, a i < b i) {r : ℝ} (hr : 0 < r)
    (hrw : ∀ i, r < (b i - a i) / 2) (ω : L2Form (box e a b) k) :
    Tendsto (fun s : ℝ => if h : 0 < s ∧ s < 1 then
        (memLp_smoothOp hab hr hrw h.1 h.2 ω).toLp _ else ω) (𝓝[>] 0) (𝓝 ω) := by
  change Tendsto (fun s : ℝ => slT hab hr hrw s ω) (𝓝[>] 0) (𝓝 ω)
  obtain ⟨C, hC0, hC⟩ := exists_norm_smoothOp_le (e := e) hab hr hrw k
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hδ : 0 < ε / (2 * (C + 1)) := by positivity
  obtain ⟨g, hg, hgc, hgm, hgω⟩ := sl_dense ω hδ
  have hT := Metric.tendsto_nhds.1 (sl_tendsto_g hab hr hrw hg hgc hgm) (ε / 2) (half_pos hε)
  filter_upwards [hT, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with s hs hsI
  have hs0 : 0 < s := hsI.1
  have hs1 : s < 1 := by linarith [hsI.2]
  set η := hgm.toLp g with hη
  have hb : ‖slT hab hr hrw s (ω - η)‖ ≤ C * ‖ω - η‖ := by
    unfold slT
    rw [dif_pos ⟨hs0, hs1⟩]
    exact hC s hs0 hsI.2.le _
  rw [sl_slT_sub hab hr hrw hs0 hs1] at hb
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hs
  rw [dist_eq_norm]
  have hd : slT hab hr hrw s ω - ω =
      (slT hab hr hrw s ω - slT hab hr hrw s η) + (slT hab hr hrw s η - η) + (η - ω) := by
    abel
  rw [hd]
  have h1 := norm_add₃_le (a := slT hab hr hrw s ω - slT hab hr hrw s η)
    (b := slT hab hr hrw s η - η) (c := η - ω)
  rw [norm_sub_rev ω η] at hb
  have h3 : (C + 1) * ‖η - ω‖ < ε / 2 := by
    calc (C + 1) * ‖η - ω‖ < (C + 1) * (ε / (2 * (C + 1))) :=
          mul_lt_mul_of_pos_left hgω (by positivity)
      _ = ε / 2 := by field_simp
  nlinarith [norm_nonneg (η - ω)]

/-- **Smooth forms are dense in `HΛ` of a box.** -/
theorem exists_smooth_near (hab : ∀ i, a i < b i) (p : HΛ (box e a b) k) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (ω : E → E [⋀^Fin k]→L[ℝ] ℝ) (hω : ContDiff ℝ (⊤ : ℕ∞) ω)
      (hdω : Continuous (extDeriv ω)),
      ‖(memLp_ofAlt_of_continuous (isOpen_box e a b) (Tensor.isBounded_box e a b) hω.continuous).toLp _ -
          HΛ.toL2 p‖ +
        ‖(memLp_ofAlt_of_continuous (isOpen_box e a b) (Tensor.isBounded_box e a b)
            hdω).toLp _ -
          HΛ.toL2 (HΛ.d p)‖ < ε := by
  obtain ⟨r, hr, hrw⟩ : ∃ r : ℝ, 0 < r ∧ ∀ i, r < (b i - a i) / 2 := by
    have h : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ ∀ i, r < (b i - a i) / 2 := by
      have h0 : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
      refine h0.and ?_
      refine (Filter.eventually_all.2 fun i => ?_).filter_mono nhdsWithin_le_nhds
      exact eventually_lt_nhds (by linarith [hab i])
    exact h.exists
  have t0 : Tendsto (fun s : ℝ => slT hab hr hrw s (HΛ.toL2 p)) (𝓝[>] 0) (𝓝 (HΛ.toL2 p)) :=
    tendsto_smoothOp hab hr hrw _
  have t1 : Tendsto (fun s : ℝ => slT hab hr hrw s (HΛ.toL2 (HΛ.d p))) (𝓝[>] 0)
      (𝓝 (HΛ.toL2 (HΛ.d p))) := tendsto_smoothOp hab hr hrw _
  have t := (tendsto_iff_norm_sub_tendsto_zero.1 t0).add (tendsto_iff_norm_sub_tendsto_zero.1 t1)
  rw [add_zero] at t
  obtain ⟨s, hs, hsI⟩ := ((t.eventually (gt_mem_nhds hε)).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))).exists
  have hω : ContDiff ℝ (⊤ : ℕ∞) (fun z => (smoothOp e a b r s (HΛ.toL2 p) z).toAlt) :=
    (Covector.ofAlt (E := E) (k := k)).symm.contDiff.comp
      (contDiff_smoothOp hab hr hrw hsI.1 hsI.2 _)
  have hdω : Continuous (extDeriv fun z => (smoothOp e a b r s (HΛ.toL2 p) z).toAlt) :=
    (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ).continuous.comp (hω.continuous_fderiv (by simp))
  refine ⟨_, hω, hdω, ?_⟩
  have e0 : (memLp_ofAlt_of_continuous (isOpen_box e a b) (Tensor.isBounded_box e a b)
      hω.continuous).toLp _ = slT hab hr hrw s (HΛ.toL2 p) := by
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_ofAlt_of_continuous (isOpen_box e a b)
      (Tensor.isBounded_box e a b) hω.continuous), sl_slT_coe hab hr hrw hsI.1 hsI.2 (HΛ.toL2 p)]
      with x h1 h2
    rw [h1, h2]
    simp
  have e1 : (memLp_ofAlt_of_continuous (isOpen_box e a b) (Tensor.isBounded_box e a b)
      hdω).toLp _ = slT hab hr hrw s (HΛ.toL2 (HΛ.d p)) := by
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_ofAlt_of_continuous (isOpen_box e a b)
      (Tensor.isBounded_box e a b) hdω),
      sl_slT_coe hab hr hrw hsI.1 hsI.2 (HΛ.toL2 (HΛ.d p)),
      ae_restrict_mem (isOpen_box e a b).measurableSet] with x h1 h2 hx
    rw [h1, h2]
    exact extDeriv_smoothOp hab hr hrw hsI.1 hsI.2 p (subset_closure hx)
  rw [e0, e1]
  exact hs

end FEEC
