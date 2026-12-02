/-
Integration by parts on a box against a sine factor.
-/
import FEEC.Fourier.TrigDensity
import FEEC.Fourier.CoordSchur

namespace FEEC

namespace Fourier

open MeasureTheory

local notation "⟪" x ", " y "⟫" => inner ℝ x y

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {n : ℕ}

theorem integral_pi_deriv_zero {m : ℕ} (a b : Fin (m + 1) → ℝ) (hab : ∀ i, a i < b i)
    (i : Fin (m + 1)) (F D : (Fin (m + 1) → ℝ) → ℝ) (hD : Continuous D)
    (hF : ∀ y t, HasDerivAt (fun s => F (Function.update y i s)) (D (Function.update y i t)) t)
    (h0 : ∀ y, F (Function.update y i (a i)) = F (Function.update y i (b i))) :
    ∫ y, D y ∂Measure.pi (fun j => volume.restrict (Set.Ioo (a j) (b j))) = 0 := by
  set μ : Fin (m + 1) → Measure ℝ := fun j => volume.restrict (Set.Ioo (a j) (b j)) with hμ
  have hint : Integrable D (Measure.pi μ) := by
    have : Measure.pi μ = volume.restrict (Set.univ.pi fun j => Set.Ioo (a j) (b j)) := by
      rw [volume_pi, Measure.restrict_pi_pi]
    rw [this]
    refine (hD.integrableOn_Icc (a := a) (b := b)).mono_set ?_
    intro y hy
    exact ⟨fun j => (hy j (Set.mem_univ j)).1.le, fun j => (hy j (Set.mem_univ j)).2.le⟩
  have hmp := (measurePreserving_piFinSuccAbove μ i).symm
  have h := hmp.integral_comp' D
  have hint' : Integrable (fun p => D (Fin.insertNth (α := fun _ => ℝ) i p.1 p.2))
      ((μ i).prod (Measure.pi fun j => μ (i.succAbove j))) :=
    (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hint
  rw [← h]
  change ∫ p, D (Fin.insertNth (α := fun _ => ℝ) i p.1 p.2) ∂((μ i).prod (Measure.pi fun j => μ (i.succAbove j))) = 0
  rw [integral_prod_symm _ hint']
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun r => ?_)
  show ∫ t, D (Fin.insertNth (α := fun _ => ℝ) i t r) ∂μ i = 0
  obtain ⟨y0, hy0⟩ : ∃ y0 : Fin (m + 1) → ℝ, y0 = Fin.insertNth (α := fun _ => ℝ) i (a i) r :=
    ⟨_, rfl⟩
  have hu : ∀ t, (Fin.insertNth (α := fun _ => ℝ) i t r : Fin (m + 1) → ℝ) =
      Function.update y0 i t := by
    intro t; rw [hy0, Fin.update_insertNth]
  simp_rw [hu]
  rw [hμ]
  dsimp only
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (hab i).le]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => F (Function.update y0 i s))
    (fun t _ => hF y0 t)]
  · have := h0 y0
    simp [this]
  · exact (hD.comp (by fun_prop)).intervalIntegrable _ _


theorem coordEquiv_symm_apply (e : OrthonormalBasis (Fin n) ℝ E) (y : Fin n → ℝ) :
    (coordEquiv e).symm y = ∑ j, y j • e j := by
  rw [MeasurableEquiv.symm_apply_eq]
  ext i
  rw [coordEquiv_apply, inner_sum]
  simp [inner_smul_right, orthonormal_iff_ite.1 e.orthonormal]

theorem integral_box_fderiv_zero (e : OrthonormalBasis (Fin n) ℝ E) {a b : Fin n → ℝ}
    (hab : ∀ i, a i < b i) {H : E → ℝ} (hH : ContDiff ℝ 1 H) (i : Fin n)
    (ha : ∀ x, ⟪e i, x⟫ = a i → H x = 0) (hb : ∀ x, ⟪e i, x⟫ = b i → H x = 0) :
    ∫ x in box e a b, fderiv ℝ H x (e i) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.pos; omega⟩
  set c := coordEquiv e with hc
  have hcs : ∀ y, c.symm y = ∑ j, y j • e j := coordEquiv_symm_apply e
  have hcont : Continuous (fun y : Fin (m + 1) → ℝ => c.symm y) := by
    simp_rw [hcs]; fun_prop
  have hD : Continuous (fun y : Fin (m + 1) → ℝ => fderiv ℝ H (c.symm y) (e i)) :=
    ((hH.continuous_fderiv one_ne_zero).comp hcont).clm_apply continuous_const
  have h := (measurePreserving_coordEquiv e).setIntegral_preimage_emb
    (coordEquiv e).measurableEmbedding (fun y => fderiv ℝ H (c.symm y) (e i))
    (Set.univ.pi fun i => Set.Ioo (a i) (b i))
  rw [← preimage_pi_coordEquiv] at h
  have h2 : ∫ x in box e a b, fderiv ℝ H x (e i) =
      ∫ x in box e a b, fderiv ℝ H (c.symm (c x)) (e i) := by simp
  rw [h2, h, volume_pi, Measure.restrict_pi_pi]
  refine integral_pi_deriv_zero a b hab i (fun y => H (c.symm y))
    (fun y => fderiv ℝ H (c.symm y) (e i)) hD ?_ ?_
  · intro y t
    have key : ∀ s, c.symm (Function.update y i s) =
        c.symm y + (s - ⟪e i, c.symm y⟫) • e i := by
      intro s
      have := coordEquiv_update e (c.symm y) i s
      rw [← hc] at this
      rw [← MeasurableEquiv.symm_apply_apply c (c.symm y + (s - ⟪e i, c.symm y⟫) • e i), this]
      simp
    simp_rw [key]
    have h1 : HasDerivAt (fun s : ℝ => c.symm y + (s - ⟪e i, c.symm y⟫) • e i) (e i) t := by
      simpa using (((hasDerivAt_id t).sub_const (⟪e i, c.symm y⟫)).smul_const (e i)).const_add
        (c.symm y)
    have := (hH.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t h1
    exact this
  · intro y
    have hk : ∀ s, ⟪e i, c.symm (Function.update y i s)⟫ = s := by
      intro s
      rw [← coordEquiv_apply, ← hc]; simp
    simp only [ha _ (hk _), hb _ (hk _)]


theorem ibp_contDiff_trigProd (e : OrthonormalBasis (Fin n) ℝ E) (a b : Fin n → ℝ)
    (s : Fin n → Bool) (m : Fin n → ℕ) : ContDiff ℝ 1 (trigProd e a b s m) := by
  unfold trigProd
  refine contDiff_prod fun j _ => ?_
  have : ContDiff ℝ 1 (trig1 (s j) (a j) (b j) (m j)) := by
    unfold trig1; split_ifs
    exacts [(contDiff_trigS _).of_le (by exact_mod_cast le_top),
      (contDiff_trigC _).of_le (by exact_mod_cast le_top)]
  exact this.comp (contDiff_const.inner ℝ contDiff_id)

theorem ibp_fderiv_trigProd_apply (e : OrthonormalBasis (Fin n) ℝ E) (a b : Fin n → ℝ)
    (s : Fin n → Bool) (i : Fin n) (hs : s i = false) (m : Fin n → ℕ) (x : E) :
    fderiv ℝ (trigProd e a b (Function.update s i true) m) x (e i) =
      freq (a i) (b i) (m i) * trigProd e a b s m x := by
  classical
  set T := trigProd e a b (Function.update s i true) m with hTdef
  have hT : ContDiff ℝ 1 T := ibp_contDiff_trigProd e a b _ m
  have ho := orthonormal_iff_ite.1 e.orthonormal
  set Q := ∏ j ∈ Finset.univ.erase i, trig1 (s j) (a j) (b j) (m j) ⟪e j, x⟫ with hQ
  have hline : ∀ t : ℝ, T (x + t • e i) = trigS (a i) (b i) (m i) (⟪e i, x⟫ + t) * Q := by
    intro t
    rw [hTdef]
    unfold trigProd
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    · simp [trig1, inner_add_right, inner_smul_right, ho]
    · refine Finset.prod_congr rfl fun j hj => ?_
      have hj : j ≠ i := Finset.ne_of_mem_erase hj
      simp [Function.update_of_ne hj, inner_add_right, inner_smul_right, ho, hj]
  have hP : trigProd e a b s m x = trigC (a i) (b i) (m i) ⟪e i, x⟫ * Q := by
    unfold trigProd
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    simp [trig1, hs]
  have h3 : HasDerivAt (fun t : ℝ => T (x + t • e i))
      (freq (a i) (b i) (m i) * trigC (a i) (b i) (m i) ⟪e i, x⟫ * Q) 0 := by
    simp_rw [hline]
    have h4 := ((hasDerivAt_trigS (a := a i) (b := b i) (m i) (⟪e i, x⟫ + 0)).comp (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).const_add ⟪e i, x⟫)).mul_const Q
    simpa using h4
  have h1 : HasDerivAt (fun t : ℝ => x + t • e i) (e i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e i)).const_add x
  have h2 : HasDerivAt (fun t : ℝ => T (x + t • e i)) (fderiv ℝ T x (e i)) 0 := by
    have := ((hT.differentiable one_ne_zero (x + (0 : ℝ) • e i)).hasFDerivAt).comp_hasDerivAt
      (0 : ℝ) h1
    rw [zero_smul, add_zero] at this
    exact this
  rw [h2.unique h3, hP]
  ring


/-- **Integration by parts on a box** in direction `i` against a trigonometric product whose
`i`-th factor is a sine: no boundary condition on `G` is needed. -/
theorem integral_box_fderiv_mul_trigProd (e : OrthonormalBasis (Fin n) ℝ E) {a b : Fin n → ℝ}
    (hab : ∀ i, a i < b i) {G : E → ℝ} (hG : ContDiff ℝ 1 G) (s : Fin n → Bool) (i : Fin n)
    (hs : s i = false) (m : Fin n → ℕ) :
    ∫ x in box e a b, fderiv ℝ G x (e i) * trigProd e a b (Function.update s i true) m x =
      -(freq (a i) (b i) (m i) * ∫ x in box e a b, G x * trigProd e a b s m x) := by
  set T := trigProd e a b (Function.update s i true) m with hTdef
  set P := trigProd e a b s m with hPdef
  have hT : ContDiff ℝ 1 T := ibp_contDiff_trigProd e a b _ m
  set H : E → ℝ := fun x => G x * T x with hHdef
  have hH : ContDiff ℝ 1 H := hG.mul hT
  have hint : ∀ f : E → ℝ, Continuous f → IntegrableOn f (box e a b) := fun f hf =>
    (hf.continuousOn.integrableOn_compact (isCompact_boxK e a b)).mono_set
      (box_subset_boxK e a b)
  have hTz : ∀ x, (⟪e i, x⟫ = a i ∨ ⟪e i, x⟫ = b i) → T x = 0 := by
    intro x hx
    rw [hTdef]
    unfold trigProd
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp only [Function.update_self, trig1, ite_true]
    unfold trigS
    rcases hx with hx | hx
    · rw [hx]; simp
    · rw [hx]
      have : b i - a i ≠ 0 := (sub_pos.2 (hab i)).ne'
      rw [show Real.pi * (m i : ℝ) * (b i - a i) / (b i - a i) = (m i : ℝ) * Real.pi by field_simp]
      exact Real.sin_nat_mul_pi _
  have hz := integral_box_fderiv_zero e hab hH i (fun x hx => by simp [hHdef, hTz x (Or.inl hx)])
    (fun x hx => by simp [hHdef, hTz x (Or.inr hx)])
  have hkey : ∀ x, fderiv ℝ G x (e i) * T x =
      fderiv ℝ H x (e i) - freq (a i) (b i) (m i) * (G x * P x) := by
    intro x
    have : fderiv ℝ H x = G x • fderiv ℝ T x + T x • fderiv ℝ G x :=
      fderiv_mul (hG.differentiable one_ne_zero x) (hT.differentiable one_ne_zero x)
    rw [this]
    simp only [add_apply, smul_apply, smul_eq_mul,
      hTdef, hPdef, ibp_fderiv_trigProd_apply e a b s i hs m x]
    ring
  have hc1 : Continuous (fun x => fderiv ℝ H x (e i)) :=
    (hH.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hc2 : Continuous (fun x => G x * P x) := hG.continuous.mul (continuous_trigProd e a b s m)
  simp_rw [hkey]
  rw [integral_sub (hint _ hc1) ((hint _ hc2).const_mul _), integral_const_mul, hz]
  ring

end Fourier

end FEEC
