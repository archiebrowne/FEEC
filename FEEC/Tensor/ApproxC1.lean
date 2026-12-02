/-
Approximation by the tensor-product projection for C¹ functions and forms.
-/
import FEEC.Fourier.CosineH1

namespace FEEC

namespace Tensor

open MeasureTheory Filter Topology

local notation "⟪" x ", " y "⟫" => inner ℝ x y

section C1help

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {n : ℕ}

theorem ac1_norm_sq_eq_of_ae (e : OrthonormalBasis (Fin n) ℝ E) (a b : Fin n → ℝ)
    {u : Lp ℝ 2 (volume.restrict (box e a b))} {f : E → ℝ}
    (h : u =ᵐ[volume.restrict (box e a b)] f) : ‖u‖ ^ 2 = ∫ x in box e a b, f x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  rw [hx]; simp [sq]

theorem ac1_inner_toLp_box (e : OrthonormalBasis (Fin n) ℝ E) (a b : Fin n → ℝ) {f g : E → ℝ}
    (hf : MemLp f 2 (volume.restrict (box e a b))) (hg : MemLp g 2 (volume.restrict (box e a b))) :
    ⟪hf.toLp f, hg.toLp g⟫ = ∫ x in box e a b, g x * f x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
  rw [h1, h2]; simp

theorem ac1_tendsto_toLp_of_sq {ι : Type*} {l : Filter ι} (e : OrthonormalBasis (Fin n) ℝ E)
    (a b : Fin n → ℝ) {F : E → ℝ} {Fs : ι → E → ℝ}
    (hF : MemLp F 2 (volume.restrict (box e a b)))
    (hFs : ∀ i, MemLp (Fs i) 2 (volume.restrict (box e a b)))
    (h : Tendsto (fun i => ∫ x in box e a b, (F x - Fs i x) ^ 2) l (𝓝 0)) :
    Tendsto (fun i => (hFs i).toLp (Fs i)) l (𝓝 (hF.toLp F)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : ∀ i, ‖(hFs i).toLp (Fs i) - hF.toLp F‖ =
      Real.sqrt (∫ x in box e a b, (F x - Fs i x) ^ 2) := by
    intro i
    have h2 := ac1_norm_sq_eq_of_ae e a b (u := (hFs i).toLp (Fs i) - hF.toLp F)
      (f := fun x => Fs i x - F x) (by
        filter_upwards [Lp.coeFn_sub ((hFs i).toLp (Fs i)) (hF.toLp F), (hFs i).coeFn_toLp,
          hF.coeFn_toLp] with x h3 h4 h5
        rw [h3, Pi.sub_apply, h4, h5])
    rw [← Real.sqrt_sq (norm_nonneg ((hFs i).toLp (Fs i) - hF.toLp F)), h2]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only; ring
  simp only [h1]
  have := (Real.continuous_sqrt.tendsto 0).comp h
  rw [Real.sqrt_zero] at this
  exact this

theorem ac1_measurable_shapeP (e : OrthonormalBasis (Fin n) ℝ E) (a b : Fin n → ℝ) (N : Fin n → ℕ)
    (s : Fin n → Bool) (q : Fin n → ℕ) : Measurable (shapeP e a b N s q) := by
  unfold shapeP
  exact Finset.measurable_prod _ fun i _ =>
    (Ref.measurable_shape _ _).comp (measurable_inner_e e i)

theorem ac1_abs_shapeP_le_one (e : OrthonormalBasis (Fin n) ℝ E) (a b : Fin n → ℝ) (N : Fin n → ℕ)
    (s : Fin n → Bool) (q : Fin n → ℕ) (x : E) : |shapeP e a b N s q x| ≤ 1 := by
  unfold shapeP
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun i _ => abs_nonneg _) (fun i _ => Ref.abs_shape_le_one _ _ _)

theorem ac1_memLp_shapeP (e : OrthonormalBasis (Fin n) ℝ E) (a b : Fin n → ℝ) (N : Fin n → ℕ)
    (s : Fin n → Bool) (q : Fin n → ℕ) :
    MemLp (shapeP e a b N s q) 2 (volume.restrict (box e a b)) := by
  haveI : IsFiniteMeasure (volume.restrict (box e a b)) :=
    ⟨by simpa using volume_box_lt_top e a b⟩
  exact MemLp.of_bound (ac1_measurable_shapeP e a b N s q).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x => by simpa using ac1_abs_shapeP_le_one e a b N s q x)

theorem ac1_memLp_dualP (e : OrthonormalBasis (Fin n) ℝ E) (a b : Fin n → ℝ) (N : Fin n → ℕ)
    (hab : ∀ i, a i < b i) (hN : ∀ i, 0 < N i) (s : Fin n → Bool) (q : Fin n → ℕ) :
    MemLp (dualP e a b N s q) 2 (volume.restrict (box e a b)) := by
  haveI : IsFiniteMeasure (volume.restrict (box e a b)) :=
    ⟨by simpa using volume_box_lt_top e a b⟩
  obtain ⟨B, hB⟩ := bdd_dualP e a b N s hab hN q
  exact MemLp.of_bound (measurable_dualP e a b N s q).aestronglyMeasurable B
    (Filter.Eventually.of_forall fun x => by simpa using hB x)

/-- The `L²` class of `quasiP F`, as a finite combination of shape-function classes. -/
noncomputable def ac1_quasiL (e : OrthonormalBasis (Fin n) ℝ E) (a b : Fin n → ℝ) (N : Fin n → ℕ)
    (s : Fin n → Bool) (F : E → ℝ) : Lp ℝ 2 (volume.restrict (box e a b)) :=
  ∑ q : (i : Fin n) → Fin (N i + 2),
    (∫ y in box e a b, dualP e a b N s (fun i => q i) y * F y) •
      (ac1_memLp_shapeP e a b N s (fun i => q i)).toLp _

theorem ac1_quasiL_ae (e : OrthonormalBasis (Fin n) ℝ E) (a b : Fin n → ℝ) (N : Fin n → ℕ)
    (s : Fin n → Bool) (F : E → ℝ) :
    ac1_quasiL e a b N s F =ᵐ[volume.restrict (box e a b)] quasiP e a b N s F := by
  have h1 := Lp.coeFn_finsetSum (μ := volume.restrict (box e a b)) Finset.univ
    (fun q : (i : Fin n) → Fin (N i + 2) => (∫ y in box e a b,
      dualP e a b N s (fun i => q i) y * F y) •
      (ac1_memLp_shapeP e a b N s (fun i => q i)).toLp (shapeP e a b N s (fun i => q i)))
  have h2 : ∀ᵐ x ∂(volume.restrict (box e a b)), ∀ q : (i : Fin n) → Fin (N i + 2),
      ((∫ y in box e a b, dualP e a b N s (fun i => q i) y * F y) •
        (ac1_memLp_shapeP e a b N s (fun i => q i)).toLp (shapeP e a b N s (fun i => q i)) :
        Lp ℝ 2 (volume.restrict (box e a b))) x =
      (∫ y in box e a b, dualP e a b N s (fun i => q i) y * F y) *
        shapeP e a b N s (fun i => q i) x := by
    rw [ae_all_iff]; intro q
    filter_upwards [Lp.coeFn_smul (∫ y in box e a b, dualP e a b N s (fun i => q i) y * F y)
      ((ac1_memLp_shapeP e a b N s (fun i => q i)).toLp (shapeP e a b N s (fun i => q i))),
      (ac1_memLp_shapeP e a b N s (fun i => q i)).coeFn_toLp] with x h3 h4
    rw [h3, Pi.smul_apply, h4, smul_eq_mul]
  filter_upwards [h1, h2] with x h3 h4
  rw [ac1_quasiL, h3, Finset.sum_apply]
  simp only [h4, quasiP]
  exact Finset.sum_congr rfl fun q _ => mul_comm _ _

end C1help

/-- **Scalar approximation estimate for `C¹` functions** (no boundary condition). -/
theorem exists_approx_C1 (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] (e : OrthonormalBasis (Fin n) ℝ E)
      (a b : Fin n → ℝ) (N : Fin n → ℕ) (_ : ∀ i, a i < b i) (_ : ∀ i, 0 < N i) (h : ℝ)
      (_ : ∀ i, Ref.meshH (a i) (b i) (N i) ≤ h) (s : Fin n → Bool) (G : E → ℝ)
      (_ : ContDiff ℝ 1 G),
      ∫ x in box e a b, (G x - quasiP e a b N s G x) ^ 2 ≤
        C * h ^ 2 * ∑ i, ∫ x in box e a b, (fderiv ℝ G x (e i)) ^ 2 := by
  obtain ⟨C₀, hC₀, hC⟩ := exists_approx_trig n
  refine ⟨C₀, hC₀, ?_⟩
  intro E _ _ _ _ _ e a b N hab hN h hh s G hG
  haveI : IsFiniteMeasure (volume.restrict (box e a b)) :=
    ⟨by simpa using volume_box_lt_top e a b⟩
  set GM : Finset (Fin n → ℕ) → E → ℝ := fun M => Fourier.cosSum e a b G M with hGM
  have hGMd : ∀ M, ContDiff ℝ 1 (GM M) := fun M => Fourier.contDiff_cosSum e a b G M
  have hGMc : ∀ M, Continuous (GM M) := fun M => (hGMd M).continuous
  have hGc : Continuous G := hG.continuous
  have hmG := memLp_of_continuous_box e a b hGc
  have hmGM := fun M => memLp_of_continuous_box e a b (hGMc M)
  have hconv : Tendsto (fun M => (hmGM M).toLp (GM M)) atTop (𝓝 (hmG.toLp G)) :=
    ac1_tendsto_toLp_of_sq e a b hmG hmGM (Fourier.tendsto_cosSum e hab hG)
  -- the dual coefficients converge
  have hD : ∀ q : (i : Fin n) → Fin (N i + 2), Tendsto (fun M => ∫ y in box e a b,
      dualP e a b N s (fun i => q i) y * GM M y) atTop
      (𝓝 (∫ y in box e a b, dualP e a b N s (fun i => q i) y * G y)) := by
    intro q
    have hd := ac1_memLp_dualP e a b N hab hN s (fun i => q i)
    have := Filter.Tendsto.inner (𝕜 := ℝ) hconv
      (tendsto_const_nhds (x := hd.toLp (dualP e a b N s (fun i => q i))))
    simp only [ac1_inner_toLp_box] at this
    exact this
  have hQ : Tendsto (fun M => ac1_quasiL e a b N s (GM M)) atTop (𝓝 (ac1_quasiL e a b N s G)) := by
    unfold ac1_quasiL
    refine tendsto_finsetSum _ fun q _ => (hD q).smul tendsto_const_nhds
  have hΦ : Tendsto (fun M => (hmGM M).toLp (GM M) - ac1_quasiL e a b N s (GM M)) atTop
      (𝓝 (hmG.toLp G - ac1_quasiL e a b N s G)) := hconv.sub hQ
  have hΦae : ∀ (F : E → ℝ) (hF : MemLp F 2 (volume.restrict (box e a b))),
      hF.toLp F - ac1_quasiL e a b N s F =ᵐ[volume.restrict (box e a b)]
        fun x => F x - quasiP e a b N s F x := by
    intro F hF
    filter_upwards [Lp.coeFn_sub (hF.toLp F) (ac1_quasiL e a b N s F), hF.coeFn_toLp,
      ac1_quasiL_ae e a b N s F] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  have hA : Tendsto (fun M => ∫ x in box e a b, (GM M x - quasiP e a b N s (GM M) x) ^ 2) atTop
      (𝓝 (∫ x in box e a b, (G x - quasiP e a b N s G x) ^ 2)) := by
    have := ((continuous_norm.tendsto _).comp hΦ).pow 2
    simp only [Function.comp_def] at this
    rw [← ac1_norm_sq_eq_of_ae e a b (hΦae G hmG)]
    refine this.congr fun M => ?_
    exact ac1_norm_sq_eq_of_ae e a b (hΦae (GM M) (hmGM M))
  have hS : ∀ i, Tendsto (fun M => ∫ x in box e a b, (fderiv ℝ (GM M) x (e i)) ^ 2) atTop
      (𝓝 (∫ x in box e a b, (fderiv ℝ G x (e i)) ^ 2)) := by
    intro i
    have hcont : ∀ {F : E → ℝ}, ContDiff ℝ 1 F → Continuous fun x => fderiv ℝ F x (e i) :=
      fun hF => (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hm1 := memLp_of_continuous_box e a b (hcont hG)
    have hm2 := fun M => memLp_of_continuous_box e a b (hcont (hGMd M))
    have hc := ac1_tendsto_toLp_of_sq e a b hm1 hm2 (Fourier.tendsto_fderiv_cosSum e hab hG i)
    have := ((continuous_norm.tendsto _).comp hc).pow 2
    simp only [Function.comp_def] at this
    rw [← ac1_norm_sq_eq_of_ae e a b (hm1.coeFn_toLp)]
    refine this.congr fun M => ?_
    exact ac1_norm_sq_eq_of_ae e a b ((hm2 M).coeFn_toLp)
  have hB : Tendsto (fun M => C₀ * h ^ 2 * ∑ i, ∫ x in box e a b, (fderiv ℝ (GM M) x (e i)) ^ 2)
      atTop (𝓝 (C₀ * h ^ 2 * ∑ i, ∫ x in box e a b, (fderiv ℝ G x (e i)) ^ 2)) :=
    (tendsto_finsetSum _ fun i _ => hS i).const_mul _
  refine le_of_tendsto_of_tendsto' hA hB fun M => ?_
  exact hC e a b N hab hN h hh s (GM M) (Fourier.cosSum_mem_span e a b G M)

theorem ac1_contDiff_compC {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} (e : OrthonormalBasis (Fin n) ℝ E) {k : ℕ}
    (T : Fin k → Fin n) {g : E → E [⋀^Fin k]→L[ℝ] ℝ} (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 (compC e T g) :=
  ((Covector.ofAlt : (E [⋀^Fin k]→L[ℝ] ℝ) ≃L[ℝ] Covector E k).contDiff.comp hg).inner ℝ
    contDiff_const

/-- **Approximation estimate for `C¹` forms** (no boundary condition). -/
theorem exists_approx_C1_form (n k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] (e : OrthonormalBasis (Fin n) ℝ E)
      (a b : Fin n → ℝ) (N : Fin n → ℕ) (hab : ∀ i, a i < b i) (hN : ∀ i, 0 < N i) (h : ℝ)
      (_ : ∀ i, Ref.meshH (a i) (b i) (N i) ≤ h)
      (g : E → E [⋀^Fin k]→L[ℝ] ℝ) (hg : ContDiff ℝ 1 g),
      ‖(memLp_of_continuous_box e a b (Covector.ofAlt.continuous.comp hg.continuous)).toLp _ -
          (deRhamComplex (isOpen_box e a b)).dualOp (shapeH (e := e) hab hN)
            (dualL (e := e) hab hN) (fun k => ((k.factorial : ℝ))⁻¹) k
            ((memLp_of_continuous_box e a b
              (Covector.ofAlt.continuous.comp hg.continuous)).toLp _)‖ ^ 2 ≤
        C * h ^ 2 * ∑ i, ∫ x in box e a b, ‖Covector.ofAlt (fderiv ℝ g x (e i))‖ ^ 2 := by
  obtain ⟨C₀, hC₀, hC⟩ := exists_approx_C1 n
  refine ⟨(((k.factorial : ℝ))⁻¹ * ((n ^ k : ℕ) : ℝ)) ^ 2 * C₀, by positivity, ?_⟩
  intro E _ _ _ _ _ e a b N hab hN h hh g hg
  haveI : IsFiniteMeasure (volume.restrict (box e a b)) :=
    ⟨by simpa using volume_box_lt_top e a b⟩
  have hgc : Continuous g := hg.continuous
  set S := ∑ i, ∫ x in box e a b, ‖Covector.ofAlt (fderiv ℝ g x (e i))‖ ^ 2 with hSdef
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => integral_nonneg fun _ => sq_nonneg _
  set B := C₀ * h ^ 2 * S with hBdef
  have hB : 0 ≤ B := by positivity
  set c : (Fin k → Fin n) → ((i : Fin n) → Fin (N i + 2)) → ℝ := fun T q =>
    ∫ y in box e a b, dualP e a b N (pat T) (fun i => (q i : ℕ)) y * compC e T g y with hc
  set X : (Fin k → Fin n) → L2Form (box e a b) k := fun T =>
    Fc e a b T g hgc - ∑ q : (i : Fin n) → Fin (N i + 2), c T q •
      shapeLp e a b N T (fun i => (q i : ℕ)) with hX
  have hD : wOf e a b g hgc - (deRhamComplex (isOpen_box e a b)).dualOp (shapeH (e := e) hab hN)
      (dualL (e := e) hab hN) (fun k => ((k.factorial : ℝ))⁻¹) k (wOf e a b g hgc) =
      ((k.factorial : ℝ))⁻¹ • ∑ T : Fin k → Fin n, X T := by
    rw [dualOp_eq_sum]
    nth_rw 1 [wOf_eq_sum]
    rw [← smul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun T _ => ?_
    simp only [hX, hc]
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [inner_wOf_dualLp hab hN g hgc T q]
  have hT : ∀ T, ‖X T‖ ≤ Real.sqrt B := by
    intro T
    have hGc : Continuous (compC e T g) := continuous_compC e T hgc
    have hH := memLp_sub_quasiP e a b N T hGc
    have hae : X T =ᵐ[volume.restrict (box e a b)] fun x =>
        (compC e T g x - quasiP e a b N (pat T) (compC e T g) x) • Covector.ofAlt (dxT e k T) := by
      filter_upwards [coeFn_Fc (e := e) (a := a) (b := b) T g hgc,
        Lp.coeFn_sub (Fc e a b T g hgc) (∑ q : (i : Fin n) → Fin (N i + 2), c T q •
          shapeLp e a b N T (fun i => (q i : ℕ))),
        sum_shapeLp_ae (e := e) (a := a) (b := b) (N := N) T (c T)] with x h1 h2 h3
      simp only [hX]
      rw [h2, Pi.sub_apply, h1, h3, sub_smul]
      rfl
    have h1 := norm_sq_le_integral (X T) _ _ (norm_ofAlt_dxT_le e T) hae hH.integrable_sq
    have h2 := hC e a b N hab hN h hh (pat T) (compC e T g) (ac1_contDiff_compC e T hg)
    have h3 : ∑ i, ∫ x in box e a b, (fderiv ℝ (compC e T g) x (e i)) ^ 2 ≤ S := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hfc : Continuous fun x => ‖Covector.ofAlt (fderiv ℝ g x (e i))‖ :=
        (Covector.ofAlt.continuous.comp
          ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const)).norm
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg _)
        (memLp_of_continuous_box e a b hfc).integrable_sq
        (Filter.Eventually.of_forall fun x => sq_fderiv_compC_le e T hg x (e i))
    have h4 : ‖X T‖ ^ 2 ≤ B := by
      refine h1.trans (h2.trans ?_)
      exact mul_le_mul_of_nonneg_left h3 (by positivity)
    exact (le_abs_self _).trans (Real.abs_le_sqrt h4)
  have hnorm : ‖wOf e a b g hgc - (deRhamComplex (isOpen_box e a b)).dualOp
      (shapeH (e := e) hab hN) (dualL (e := e) hab hN) (fun k => ((k.factorial : ℝ))⁻¹) k
      (wOf e a b g hgc)‖ ≤ ((k.factorial : ℝ))⁻¹ * ((n ^ k : ℕ) * Real.sqrt B) := by
    rw [hD, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc _ ≤ ∑ T : Fin k → Fin n, ‖X T‖ := norm_sum_le _ _
      _ ≤ ∑ _T : Fin k → Fin n, Real.sqrt B := Finset.sum_le_sum fun T _ => hT T
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul]
  change ‖wOf e a b g hgc - (deRhamComplex (isOpen_box e a b)).dualOp (shapeH (e := e) hab hN)
      (dualL (e := e) hab hN) (fun k => ((k.factorial : ℝ))⁻¹) k (wOf e a b g hgc)‖ ^ 2 ≤ _
  calc _ ≤ (((k.factorial : ℝ))⁻¹ * ((n ^ k : ℕ) * Real.sqrt B)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ = (((k.factorial : ℝ))⁻¹ * ((n ^ k : ℕ) : ℝ)) ^ 2 * B := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hB]; ring
    _ = _ := by rw [hBdef]; ring

end Tensor

end FEEC
