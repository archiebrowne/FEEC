/-
Cosine series of C¹ functions on a box converge in H¹.
-/
import FEEC.Fourier.BoxIBP
import FEEC.Tensor.Approx

/-!
# Cosine series converge in `H¹`

For a `C¹` function `G` on `E`, the cosine expansion of `G` on the box converges in `L²(box)`,
and its termwise `i`-th derivative — the expansion of `∂ᵢ G` with a sine in direction `i` —
converges to `∂ᵢ G` in `L²(box)`. No boundary condition on `G` is needed.
-/

namespace FEEC

namespace Fourier

open MeasureTheory Tensor

local notation "⟪" x ", " y "⟫" => inner ℝ x y

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {n : ℕ}

/-- The all-cosine pattern. -/
def cosPat (n : ℕ) : Fin n → Bool := fun _ => false

/-- The cosine coefficient of `G`. -/
noncomputable def cosCoef (e : OrthonormalBasis (Fin n) ℝ E) (a b : Fin n → ℝ) (G : E → ℝ)
    (m : Fin n → ℕ) : ℝ :=
  (∫ x in box e a b, G x * trigProd e a b (cosPat n) m x) / normProd a b m

/-- The partial sum of the cosine series over a finite set of frequencies. -/
noncomputable def cosSum (e : OrthonormalBasis (Fin n) ℝ E) (a b : Fin n → ℝ) (G : E → ℝ)
    (M : Finset (Fin n → ℕ)) (x : E) : ℝ :=
  ∑ m ∈ M, cosCoef e a b G m * trigProd e a b (cosPat n) m x

section expansion

variable (e : OrthonormalBasis (Fin n) ℝ E) (a b : Fin n → ℝ) (s : Fin n → Bool)

theorem cos_contDiff_trig1 (t : Bool) (a b : ℝ) (m : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (trig1 t a b m) := by
  unfold trig1; split_ifs
  exacts [contDiff_trigS m, contDiff_trigC m]

theorem cos_contDiff_trigProd (m : Fin n → ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (trigProd e a b s m) := by
  unfold trigProd
  refine contDiff_prod fun j _ => ?_
  exact (cos_contDiff_trig1 _ _ _ _).comp ((innerSL ℝ (e j)).contDiff)

theorem cos_trigProd_eq_zero (m : Fin n → ℕ) (i : Fin n) (hi : s i = true) (hm : m i = 0) :
    trigProd e a b s m = 0 := by
  funext x
  unfold trigProd
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [trig1, hi, hm, trigS_zero])

theorem cos_integral_trigProd_mul (hab : ∀ i, a i < b i) (m m' : Fin n → ℕ) :
    ∫ x in box e a b, trigProd e a b s m x * trigProd e a b s m' x =
      if m = m' ∧ ∀ i, s i = true → m i ≠ 0 then normProd a b m else 0 := by
  have h1 : ∀ x, trigProd e a b s m x * trigProd e a b s m' x =
      ∏ i, (trig1 (s i) (a i) (b i) (m i) ⟪e i, x⟫ * trig1 (s i) (a i) (b i) (m' i) ⟪e i, x⟫) := by
    intro x; unfold trigProd; rw [← Finset.prod_mul_distrib]
  simp_rw [h1]
  rw [integral_box_prod e a b (fun i t =>
    trig1 (s i) (a i) (b i) (m i) t * trig1 (s i) (a i) (b i) (m' i) t)]
  simp_rw [integral_trig1_mul (hab _)]
  rw [Finset.prod_ite_zero]
  have key : (∀ i ∈ (Finset.univ : Finset (Fin n)), m i = m' i ∧ (s i = true → m i ≠ 0)) ↔
      (m = m' ∧ ∀ i, s i = true → m i ≠ 0) := by
    constructor
    · intro h
      exact ⟨funext fun i => (h i (Finset.mem_univ i)).1,
        fun i hi => (h i (Finset.mem_univ i)).2 hi⟩
    · rintro ⟨rfl, h⟩ i _
      exact ⟨rfl, h i⟩
  simp only [key]
  rfl

/-- The class of `trigProd s m` in `L²(box)`. -/
noncomputable def cos_trigLp (m : Fin n → ℕ) : Lp ℝ 2 (volume.restrict (box e a b)) :=
  (memLp_of_continuous_box e a b (continuous_trigProd e a b s m)).toLp _

theorem cos_coeFn_trigLp (m : Fin n → ℕ) :
    cos_trigLp e a b s m =ᵐ[volume.restrict (box e a b)] trigProd e a b s m :=
  MemLp.coeFn_toLp _

theorem cos_inner_toLp {f g : E → ℝ} (hf : Continuous f) (hg : Continuous g) :
    ⟪(memLp_of_continuous_box e a b hf).toLp f, (memLp_of_continuous_box e a b hg).toLp g⟫ =
      ∫ x in box e a b, f x * g x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (memLp_of_continuous_box e a b hf),
    MemLp.coeFn_toLp (memLp_of_continuous_box e a b hg)] with x h1 h2
  rw [h1, h2]
  simp [mul_comm]

theorem cos_tendsto_expansion (hab : ∀ i, a i < b i) {g : E → ℝ} (hg : Continuous g)
    (c : (Fin n → ℕ) → ℝ)
    (hc : ∀ m : Fin n → ℕ, (∀ i, s i = true → m i ≠ 0) →
      c m * normProd a b m = ∫ x in box e a b, g x * trigProd e a b s m x) :
    Filter.Tendsto (fun M : Finset (Fin n → ℕ) =>
      ∫ x in box e a b, (g x - ∑ m ∈ M, c m * trigProd e a b s m x) ^ 2)
      Filter.atTop (nhds 0) := by
  classical
  haveI : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
  set μ := volume.restrict (box e a b) with hμ
  let P : Set (Fin n → ℕ) := {m | ∀ i, s i = true → m i ≠ 0}
  let φ : (Fin n → ℕ) → Lp ℝ 2 μ := cos_trigLp e a b s
  let F : Lp ℝ 2 μ := (memLp_of_continuous_box e a b hg).toLp g
  have hφφ : ∀ m m', ⟪φ m, φ m'⟫ = if m = m' ∧ m ∈ P then normProd a b m else 0 := by
    intro m m'
    exact (cos_inner_toLp e a b (continuous_trigProd e a b s m)
      (continuous_trigProd e a b s m')).trans (cos_integral_trigProd_mul e a b s hab m m')
  have hφ0 : ∀ m, m ∉ P → φ m = 0 := by
    intro m hm
    simp only [P, Set.mem_setOf_eq, not_forall] at hm
    obtain ⟨i, hi, hmi⟩ := hm
    have : trigProd e a b s m = 0 := cos_trigProd_eq_zero e a b s m i hi (by simpa using hmi)
    have h2 : φ m =ᵐ[μ] 0 := by
      filter_upwards [cos_coeFn_trigLp e a b s m] with x hx
      rw [hx, this]
    exact Lp.ext (h2.trans (Lp.coeFn_zero _ _ _).symm)
  have hνpos : ∀ m, 0 < normProd a b m := normProd_pos hab
  let v : P → Lp ℝ 2 μ := fun m => (Real.sqrt (normProd a b m.1))⁻¹ • φ m.1
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro m m'
    simp only [v, real_inner_smul_left, real_inner_smul_right, hφφ]
    by_cases h : m = m'
    · subst h
      simp only [ite_true, true_and, m.2]
      have := hνpos m.1
      field_simp
      rw [Real.sq_sqrt this.le]
    · have h' : ¬ (m.1 = m'.1) := fun h' => h (Subtype.ext h')
      simp [h, h']
  have hsp : (Submodule.span ℝ (Set.range v))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro f hf
    have hf' : ∀ m, ⟪φ m, f⟫ = 0 := by
      intro m
      by_cases hm : m ∈ P
      · have h1 := (Submodule.mem_orthogonal' _ _).1 hf (v ⟨m, hm⟩)
          (Submodule.subset_span ⟨⟨m, hm⟩, rfl⟩)
        simp only [v] at h1
        have h2 : (Real.sqrt (normProd a b m))⁻¹ ≠ 0 :=
          inv_ne_zero (Real.sqrt_pos.2 (hνpos m)).ne'
        rw [real_inner_smul_right] at h1
        rw [real_inner_comm]
        exact (mul_eq_zero.1 h1).resolve_left h2
      · rw [hφ0 m hm]; simp
    have hint : ∀ m, ∫ x in box e a b, f x * trigProd e a b s m x = 0 := by
      intro m
      rw [← hf' m, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [cos_coeFn_trigLp e a b s m] with x hx
      rw [hx]
      simp [mul_comm]
    have h0 := eq_zero_of_forall_integral_trigProd e hab s (Lp.memLp f) hint
    exact Lp.ext (h0.trans (Lp.coeFn_zero _ _ _).symm)
  let B := HilbertBasis.mkOfOrthogonalEqBot hv hsp
  have hsum := B.hasSum_repr F
  have hBv : ⇑B = v := HilbertBasis.coe_mkOfOrthogonalEqBot hv hsp
  have hterm : ∀ m : P, B.repr F m • B m = c m.1 • φ m.1 := by
    intro m
    rw [HilbertBasis.repr_apply_apply, hBv]
    have hin : ⟪φ m.1, F⟫ = c m.1 * normProd a b m.1 := by
      rw [hc m.1 m.2]
      refine (cos_inner_toLp e a b (continuous_trigProd e a b s m.1) hg).trans ?_
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _)
    simp only [v, real_inner_smul_left, smul_smul, hin]
    congr 1
    have := hνpos m.1
    field_simp
    rw [Real.sq_sqrt this.le]
    ring
  have hsum2 : HasSum (fun m : Fin n → ℕ => c m • φ m) F := by
    have h1 : HasSum (fun m : P => c m.1 • φ m.1) F := by
      simpa only [hterm] using hsum
    rw [← hasSum_subtype_iff_of_support_subset (s := P)]
    · exact h1
    · intro m hm
      by_contra h
      exact hm (by simp [hφ0 m h])
  have ht : Filter.Tendsto (fun M : Finset (Fin n → ℕ) => ∑ m ∈ M, c m • φ m)
      Filter.atTop (nhds F) := hsum2
  have hcoe : ∀ M : Finset (Fin n → ℕ), (⇑(∑ m ∈ M, c m • φ m : Lp ℝ 2 μ) : E → ℝ) =ᵐ[μ]
      fun x => ∑ m ∈ M, c m * trigProd e a b s m x := by
    intro M
    induction M using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact Lp.coeFn_zero ℝ 2 μ
    | insert m M hm ih =>
      rw [Finset.sum_insert hm]
      filter_upwards [Lp.coeFn_add (c m • φ m) (∑ m ∈ M, c m • φ m),
        Lp.coeFn_smul (c m) (φ m), cos_coeFn_trigLp e a b s m, ih] with x h1 h2 h3 h4
      have h3' : (⇑(φ m) : E → ℝ) x = trigProd e a b s m x := h3
      rw [h1, Pi.add_apply, h2, h4, Finset.sum_insert hm, Pi.smul_apply, h3', smul_eq_mul]
  have hgF : (⇑F : E → ℝ) =ᵐ[μ] g := MemLp.coeFn_toLp _
  have hnorm : ∀ M : Finset (Fin n → ℕ),
      ∫ x in box e a b, (g x - ∑ m ∈ M, c m * trigProd e a b s m x) ^ 2 =
        ‖F - ∑ m ∈ M, c m • φ m‖ ^ 2 := by
    intro M
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub F (∑ m ∈ M, c m • φ m), hgF, hcoe M] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
    rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  refine (Filter.tendsto_congr hnorm).2 ?_
  have := (tendsto_iff_norm_sub_tendsto_zero.1 ht).pow 2
  simp only [norm_sub_rev, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
  exact this

theorem cos_fderiv_trigProd (i : Fin n) (m : Fin n → ℕ) (x : E) :
    fderiv ℝ (trigProd e a b (cosPat n) m) x (e i) =
      -(freq (a i) (b i) (m i) *
        trigProd e a b (Function.update (cosPat n) i true) m x) := by
  classical
  set T := trigProd e a b (cosPat n) m with hTdef
  have hT : Differentiable ℝ T :=
    (cos_contDiff_trigProd e a b _ m).differentiable (by simp)
  have ho := orthonormal_iff_ite.1 e.orthonormal
  set Q := ∏ j ∈ Finset.univ.erase i, trigC (a j) (b j) (m j) ⟪e j, x⟫ with hQ
  have hline : ∀ t : ℝ, T (x + t • e i) = trigC (a i) (b i) (m i) (⟪e i, x⟫ + t) * Q := by
    intro t
    rw [hTdef]
    unfold trigProd
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    · simp [trig1, cosPat, inner_add_right, inner_smul_right, ho]
    · refine Finset.prod_congr rfl fun j hj => ?_
      have hj : j ≠ i := Finset.ne_of_mem_erase hj
      simp [trig1, cosPat, inner_add_right, inner_smul_right, ho, hj]
  have hψ : trigProd e a b (Function.update (cosPat n) i true) m x =
      trigS (a i) (b i) (m i) ⟪e i, x⟫ * Q := by
    unfold trigProd
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    · simp [trig1]
    · refine Finset.prod_congr rfl fun j hj => ?_
      have hj : j ≠ i := Finset.ne_of_mem_erase hj
      simp [trig1, cosPat, Function.update_of_ne hj]
  have h1 : HasDerivAt (fun t : ℝ => T (x + t • e i)) (fderiv ℝ T x (e i)) 0 := by
    have h2 : HasDerivAt (fun t : ℝ => x + t • e i) (e i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e i)).const_add x
    have h3 := (hT (x + (0 : ℝ) • e i)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2
    simp only [zero_smul, add_zero] at h3
    exact h3
  have h2 : HasDerivAt (fun t : ℝ => T (x + t • e i))
      (-(freq (a i) (b i) (m i) * trigS (a i) (b i) (m i) ⟪e i, x⟫) * Q) 0 := by
    have hfun : (fun t : ℝ => T (x + t • e i)) =
        fun t => trigC (a i) (b i) (m i) (⟪e i, x⟫ + t) * Q := funext hline
    rw [hfun]
    have hd := hasDerivAt_trigC (a := a i) (b := b i) (m i) ⟪e i, x⟫
    exact (HasDerivAt.comp_const_add (⟪e i, x⟫) 0 (by simpa using hd)).mul_const _
  rw [h1.unique h2, hψ]
  ring

theorem cos_fderiv_cosSum (G : E → ℝ) (M : Finset (Fin n → ℕ)) (i : Fin n) (x : E) :
    fderiv ℝ (cosSum e a b G M) x (e i) =
      ∑ m ∈ M, -(freq (a i) (b i) (m i) * cosCoef e a b G m) *
        trigProd e a b (Function.update (cosPat n) i true) m x := by
  have hfun : cosSum e a b G M =
      fun y => ∑ m ∈ M, cosCoef e a b G m * trigProd e a b (cosPat n) m y := rfl
  rw [hfun, fderiv_fun_sum (fun m _ =>
    ((cos_contDiff_trigProd e a b (cosPat n) m).differentiable (by simp) x).const_mul _)]
  rw [ContinuousLinearMap.sum_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [fderiv_const_mul ((cos_contDiff_trigProd e a b (cosPat n) m).differentiable (by simp) x),
    ContinuousLinearMap.smul_apply, cos_fderiv_trigProd, smul_eq_mul]
  ring


end expansion

theorem contDiff_cosSum (e : OrthonormalBasis (Fin n) ℝ E) (a b : Fin n → ℝ) (G : E → ℝ)
    (M : Finset (Fin n → ℕ)) : ContDiff ℝ 1 (cosSum e a b G M) := by
  have hfun : cosSum e a b G M =
      fun y => ∑ m ∈ M, cosCoef e a b G m * trigProd e a b (cosPat n) m y := rfl
  rw [hfun]
  refine ContDiff.sum fun m _ => contDiff_const.mul ?_
  exact (cos_contDiff_trigProd e a b (cosPat n) m).of_le (by exact_mod_cast le_top)

theorem cosSum_mem_span (e : OrthonormalBasis (Fin n) ℝ E) (a b : Fin n → ℝ) (G : E → ℝ)
    (M : Finset (Fin n → ℕ)) :
    cosSum e a b G M ∈ Submodule.span ℝ
      (Set.range fun p : (Fin n → Bool) × (Fin n → ℕ) => trigProd e a b p.1 p.2) := by
  have hfun : cosSum e a b G M =
      ∑ m ∈ M, cosCoef e a b G m • trigProd e a b (cosPat n) m := by
    funext x; simp [cosSum]
  rw [hfun]
  exact Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨(cosPat n, m), rfl⟩)

/-- **`L²` convergence of the cosine series.** -/
theorem tendsto_cosSum (e : OrthonormalBasis (Fin n) ℝ E) {a b : Fin n → ℝ}
    (hab : ∀ i, a i < b i) {G : E → ℝ} (hG : ContDiff ℝ 1 G) :
    Filter.Tendsto (fun M => ∫ x in box e a b, (G x - cosSum e a b G M x) ^ 2)
      Filter.atTop (nhds 0) := by
  refine cos_tendsto_expansion e a b (cosPat n) hab hG.continuous (cosCoef e a b G) ?_
  intro m _
  unfold cosCoef
  have := (normProd_pos hab m).ne'
  field_simp

/-- **`L²` convergence of the differentiated cosine series.** -/
theorem tendsto_fderiv_cosSum (e : OrthonormalBasis (Fin n) ℝ E) {a b : Fin n → ℝ}
    (hab : ∀ i, a i < b i) {G : E → ℝ} (hG : ContDiff ℝ 1 G) (i : Fin n) :
    Filter.Tendsto (fun M => ∫ x in box e a b,
        (fderiv ℝ G x (e i) - fderiv ℝ (cosSum e a b G M) x (e i)) ^ 2)
      Filter.atTop (nhds 0) := by
  have hgc : Continuous (fun x => fderiv ℝ G x (e i)) :=
    (hG.continuous_fderiv (by simp)).clm_apply continuous_const
  have key := cos_tendsto_expansion e a b (Function.update (cosPat n) i true) hab hgc
    (fun m => -(freq (a i) (b i) (m i) * cosCoef e a b G m)) (by
      intro m _
      rw [integral_box_fderiv_mul_trigProd e hab hG (cosPat n) i rfl m]
      unfold cosCoef
      have := (normProd_pos hab m).ne'
      field_simp)
  refine key.congr fun M => ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [cos_fderiv_cosSum]

end Fourier

end FEEC
