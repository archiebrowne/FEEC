/-
Weak exterior derivatives of Whitney-type forms built from piecewise affine Lipschitz functions.
-/
import FEEC.DeRham.WhitneySimplex
import FEEC.DeRham.L2Complex
import FEEC.DeRham.Classical

/-!
# Whitney-type forms of piecewise affine functions

Let `f₀, …, f_k : E → ℝ` be Lipschitz and **locally affine off a null set** `Z`. With
`gⱼ x` the gradient of `fⱼ` at `x` (`0` where `fⱼ` is not differentiable), put

* `wForm f x = ∑ⱼ (−1)ʲ fⱼ(x) g₀ ∧ ⋯ ĝⱼ ⋯ ∧ g_k`,
* `dForm f x = g₀ ∧ ⋯ ∧ g_k`.

On any bounded open `Ω`, the class of `wForm f` has weak exterior derivative
`(k + 1) • [dForm f]` (`hasWeakExtDeriv_wForm`). This is the classical identity
`d(∑ⱼ (−1)ʲ fⱼ df₀ ∧ ⋯) = (k + 1) df₀ ∧ ⋯ ∧ df_k`, transferred by mollification. The mollified
gradients converge almost everywhere, because mollifying an affine function changes nothing
locally, and they stay bounded by the Lipschitz constants.
-/

namespace FEEC

open MeasureTheory Simplex Filter Topology

local notation "⟪" x ", " y "⟫" => inner ℝ x y

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {k : ℕ}

/-- The gradient of a function, `0` where it is not differentiable. -/
noncomputable def gradF (f : E → ℝ) (x : E) : E :=
  (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f x)

/-- The Whitney-type form `∑ⱼ (−1)ʲ fⱼ g₀ ∧ ⋯ ĝⱼ ⋯ ∧ g_k`. -/
noncomputable def wForm (f : Fin (k + 1) → E → ℝ) (x : E) : E [⋀^Fin k]→L[ℝ] ℝ :=
  ∑ j : Fin (k + 1), ((-1 : ℝ) ^ (j : ℕ) * f j x) •
    wedgeVec k (fun l => gradF (f (j.succAbove l)) x)

/-- The form `g₀ ∧ ⋯ ∧ g_k`. -/
noncomputable def dForm (f : Fin (k + 1) → E → ℝ) (x : E) : E [⋀^Fin (k + 1)]→L[ℝ] ℝ :=
  wedgeVec (k + 1) (fun l => gradF (f l) x)

/-- `f` is Lipschitz and locally affine off a null set. -/
structure IsPiecewiseAffine (f : E → ℝ) : Prop where
  lipschitz : ∃ K, LipschitzWith K f
  locallyAffine : ∃ Z : Set E, volume Z = 0 ∧ ∀ x ∉ Z, ∃ r > 0, ∃ (L : E →L[ℝ] ℝ) (c : ℝ),
    ∀ y ∈ Metric.ball x r, f y = L y + c

variable {Ω : Set E}

set_option linter.unusedSectionVars false

/-- `wedgeLeft` as a continuous linear map of the vector. -/
noncomputable def wwWedgeLeftL (k : ℕ) :
    E →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin (k + 1)]→L[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun e => wedgeLeft e
      map_add' := fun a b => by
        ext α v
        simp only [wedgeLeft_apply, inner_add_left, ContinuousAlternatingMap.add_apply,
          add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      map_smul' := fun c a => by
        ext α v
        simp only [wedgeLeft_apply, inner_smul_left, ContinuousAlternatingMap.smul_apply,
          smul_apply, RingHom.id_apply, conj_trivial, smul_eq_mul,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring }

theorem wwWedgeLeftL_apply (e : E) (α : E [⋀^Fin k]→L[ℝ] ℝ) :
    wwWedgeLeftL k e α = wedgeLeft e α := rfl

theorem ww_contDiff_wedgeVec {n : WithTop ℕ∞} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    ∀ (k : ℕ) (v : X → Fin k → E), ContDiff ℝ n v → ContDiff ℝ n (fun x => wedgeVec k (v x))
  | 0, v, _ => by simpa [wedgeVec] using contDiff_const
  | k + 1, v, hv => by
    have h1 := contDiff_pi.1 hv 0
    have h2 : ContDiff ℝ n (fun x => Fin.tail (v x)) :=
      contDiff_pi.2 fun i => contDiff_pi.1 hv i.succ
    have := ((wwWedgeLeftL k).contDiff.comp h1).clm_apply (ww_contDiff_wedgeVec k _ h2)
    simpa [wedgeVec, wwWedgeLeftL_apply] using this

theorem ww_continuous_wedgeVec (k : ℕ) : Continuous (fun v : Fin k → E => wedgeVec k v) := by
  have := ww_contDiff_wedgeVec (E := E) (n := 0) k (fun v : Fin k → E => v) contDiff_id
  exact this.continuous

theorem ww_exists_bound_wedgeVec (k : ℕ) (R : ℝ) :
    ∃ B : ℝ, ∀ v : Fin k → E, (∀ l, ‖v l‖ ≤ R) → ‖wedgeVec k v‖ ≤ B := by
  have hc : IsCompact (Set.pi Set.univ fun _ : Fin k => Metric.closedBall (0 : E) R) :=
    isCompact_univ_pi fun _ => isCompact_closedBall _ _
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn (ww_continuous_wedgeVec (E := E) k).continuousOn
  exact ⟨B, fun v hv => hB v (fun l _ => by simpa using hv l)⟩

theorem ww_inner_gradF (f : E → ℝ) (x w : E) : ⟪gradF f x, w⟫ = fderiv ℝ f x w := by
  simp [gradF, InnerProductSpace.toDual_symm_apply]

theorem ww_norm_gradF (f : E → ℝ) (x : E) : ‖gradF f x‖ = ‖fderiv ℝ f x‖ := by
  simp [gradF]

theorem ww_norm_gradF_le {K : NNReal} {f : E → ℝ} (hf : LipschitzWith K f) (x : E) :
    ‖gradF f x‖ ≤ K := by
  rw [ww_norm_gradF]; exact norm_fderiv_le_of_lipschitz ℝ hf

theorem ww_measurable_gradF (f : E → ℝ) : Measurable (gradF f) := by
  have h : Measurable (fderiv ℝ f) := measurable_fderiv ℝ f
  exact (InnerProductSpace.toDual ℝ E).symm.continuous.measurable.comp h

theorem ww_exists_bound_wForm (R M : ℝ) :
    ∃ B : ℝ, ∀ (f : Fin (k + 1) → E → ℝ) (x : E), (∀ j, |f j x| ≤ M) →
      (∀ j, ‖gradF (f j) x‖ ≤ R) → ‖wForm f x‖ ≤ B := by
  obtain ⟨B, hB⟩ := ww_exists_bound_wedgeVec (E := E) k R
  refine ⟨(k + 1 : ℕ) * (|M| * |B|), fun f x hM hR => ?_⟩
  unfold wForm
  refine (norm_sum_le _ _).trans ?_
  have : ∀ j : Fin (k + 1), ‖((-1 : ℝ) ^ (j : ℕ) * f j x) • wedgeVec k (fun l => gradF (f (j.succAbove l)) x)‖ ≤ |M| * |B| := by
    intro j
    rw [norm_smul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_eq_abs]
    exact mul_le_mul ((hM j).trans (le_abs_self M)) ((hB _ fun l => hR _).trans (le_abs_self B))
      (norm_nonneg _) (abs_nonneg _)
  refine (Finset.sum_le_sum fun j _ => this j).trans ?_
  simp

theorem ww_exists_bound_dForm (R : ℝ) :
    ∃ B : ℝ, ∀ (f : Fin (k + 1) → E → ℝ) (x : E), (∀ j, ‖gradF (f j) x‖ ≤ R) → ‖dForm f x‖ ≤ B := by
  obtain ⟨B, hB⟩ := ww_exists_bound_wedgeVec (E := E) (k + 1) R
  exact ⟨B, fun f x hR => hB _ hR⟩

theorem ww_memLp_of_bound {j : ℕ} (hb : Bornology.IsBounded Ω) {g : E → Covector E j}
    (hg : AEStronglyMeasurable g volume) (hbd : ∀ R : ℝ, ∃ C, ∀ x, ‖x‖ ≤ R → ‖g x‖ ≤ C) :
    MemLp g 2 (volume.restrict Ω) := by
  obtain ⟨D, hD⟩ := hb.exists_norm_le
  obtain ⟨C, hC⟩ := hbd D
  have : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : E) D)) :=
    ⟨by simpa using measure_closedBall_lt_top⟩
  have h1 : MemLp g 2 (volume.restrict (Metric.closedBall (0 : E) D)) := by
    refine MemLp.of_bound hg.restrict C ?_
    refine (ae_restrict_iff' Metric.isClosed_closedBall.measurableSet).2
      (Filter.Eventually.of_forall fun x hx => hC x ?_)
    simpa using hx
  refine h1.mono_measure (Measure.restrict_mono (fun x hx => ?_) le_rfl)
  simpa using hD x hx

theorem ww_lip_bound {K : NNReal} {f : E → ℝ} (hf : LipschitzWith K f) (x : E) :
    |f x| ≤ |f 0| + K * ‖x‖ := by
  have := hf.dist_le_mul x 0
  rw [Real.dist_eq, dist_zero_right] at this
  calc |f x| = |(f x - f 0) + f 0| := by ring_nf
    _ ≤ |f x - f 0| + |f 0| := abs_add_le _ _
    _ ≤ _ := by linarith

theorem ww_aestronglyMeasurable_wForm {f : Fin (k + 1) → E → ℝ} (hc : ∀ j, Continuous (f j)) :
    AEStronglyMeasurable (fun x => Covector.ofAlt (wForm f x)) volume := by
  have h : StronglyMeasurable (fun x => wForm f x) := by
    unfold wForm
    refine Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ => ?_
    have h1 : StronglyMeasurable (fun x => (-1 : ℝ) ^ (j : ℕ) * f j x) :=
      ((hc j).measurable.const_mul _).stronglyMeasurable
    have hv : Measurable (fun x => fun l => gradF (f (j.succAbove l)) x) :=
      measurable_pi_iff.2 fun l => ww_measurable_gradF _
    have h2 : StronglyMeasurable (fun x => wedgeVec k (fun l => gradF (f (j.succAbove l)) x)) :=
      (ww_continuous_wedgeVec k).comp_stronglyMeasurable hv.stronglyMeasurable
    exact h1.smul h2
  exact (Covector.ofAlt.continuous.comp_stronglyMeasurable h).aestronglyMeasurable

theorem ww_aestronglyMeasurable_dForm {f : Fin (k + 1) → E → ℝ} :
    AEStronglyMeasurable (fun x => Covector.ofAlt (dForm f x)) volume := by
  have h : StronglyMeasurable (fun x => dForm f x) := by
    unfold dForm
    have hv : Measurable (fun x => fun l => gradF (f l) x) :=
      measurable_pi_iff.2 fun l => ww_measurable_gradF _
    exact (ww_continuous_wedgeVec (k + 1)).comp_stronglyMeasurable hv.stronglyMeasurable
  exact (Covector.ofAlt.continuous.comp_stronglyMeasurable h).aestronglyMeasurable


/-- The volume form on `ℝ^{k+1}`. -/
noncomputable def wwVol (k : ℕ) : (Fin (k + 1) → ℝ) [⋀^Fin (k + 1)]→L[ℝ] ℝ :=
  { (Matrix.detRowAlternating : (Fin (k + 1) → ℝ) [⋀^Fin (k + 1)]→ₗ[ℝ] ℝ) with
    cont := by
      have : Continuous (fun a : Fin (k + 1) → (Fin (k + 1) → ℝ) => (Matrix.of a).det) :=
        Continuous.matrix_det continuous_id
      exact this }

theorem wwVol_apply (a : Fin (k + 1) → (Fin (k + 1) → ℝ)) : wwVol k a = (Matrix.of a).det := rfl

theorem ww_extDeriv_curryLeft_vol (y : Fin (k + 1) → ℝ) :
    extDeriv (fun z => (wwVol k).curryLeft z) y = ((k : ℝ) + 1) • wwVol k := by
  have h := extDeriv_koszul_add_koszul_extDeriv (k := k) (ω := fun _ => wwVol k) (x := y)
    (differentiableAt_const _)
  have h0 : extDeriv (fun _ : Fin (k + 1) → ℝ => wwVol k) = 0 := by
    funext z
    simp only [extDeriv, fderiv_fun_const, Pi.zero_apply]
    exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Fin (k + 1) → ℝ) ℝ)
  rw [h0] at h
  simp only [koszul_zero, Pi.zero_apply, add_zero, fderiv_fun_const, zero_apply] at h
  exact h

theorem ww_fderiv_pi {h : Fin (k + 1) → E → ℝ} (hd : ∀ j, Differentiable ℝ (h j)) (x w : E) :
    fderiv ℝ (fun y j => h j y) x w = fun j => ⟪gradF (h j) x, w⟫ := by
  rw [fderiv_pi (fun j => hd j x)]
  funext j
  simp [ww_inner_gradF]

theorem ww_dForm_eq {h : Fin (k + 1) → E → ℝ} (hd : ∀ j, Differentiable ℝ (h j)) (x : E) :
    dForm h x = (wwVol k).compContinuousLinearMap (fderiv ℝ (fun y j => h j y) x) := by
  ext w
  rw [dForm, wedgeVec_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply, wwVol_apply]
  rw [← Matrix.det_transpose]
  congr 1
  ext i j
  simp [ww_fderiv_pi hd]

theorem ww_wForm_eq {h : Fin (k + 1) → E → ℝ} (hd : ∀ j, Differentiable ℝ (h j)) (x : E) :
    wForm h x = ((wwVol k).curryLeft (fun j => h j x)).compContinuousLinearMap
      (fderiv ℝ (fun y j => h j y) x) := by
  ext w
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.curryLeft_apply_apply, wwVol_apply, ← Matrix.det_transpose,
    Matrix.det_succ_column_zero]
  simp only [wForm, ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
    wedgeVec_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [mul_assoc]
  refine congrArg _ (congrArg₂ _ rfl ?_)
  congr 1
  ext l m
  simp [ww_fderiv_pi hd]

theorem ww_contDiff_gradF {h : E → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h) :
    ContDiff ℝ (⊤ : ℕ∞) (gradF h) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ h) := hh.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  exact (InnerProductSpace.toDual ℝ E).symm.contDiff.comp h1

theorem ww_contDiff_wForm {h : Fin (k + 1) → E → ℝ} (hs : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (h j)) :
    ContDiff ℝ (⊤ : ℕ∞) (wForm h) := by
  unfold wForm
  refine ContDiff.sum fun j _ => ?_
  exact (contDiff_const.mul (hs j)).smul (ww_contDiff_wedgeVec k _
    (contDiff_pi.2 fun l => ww_contDiff_gradF (hs _)))

theorem ww_extDeriv_wForm {h : Fin (k + 1) → E → ℝ} (hs : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (h j))
    (x : E) : extDeriv (wForm h) x = ((k : ℝ) + 1) • dForm h x := by
  have hd : ∀ j, Differentiable ℝ (h j) := fun j => (hs j).differentiable (by simp)
  have e : wForm h = fun y => ((wwVol k).curryLeft (fun j => h j y)).compContinuousLinearMap
      (fderiv ℝ (fun y j => h j y) y) := funext (ww_wForm_eq hd)
  have hF : ContDiff ℝ (⊤ : ℕ∞) (fun y j => h j y) := contDiff_pi.2 hs
  have hω : Differentiable ℝ (fun z : Fin (k + 1) → ℝ => (wwVol k).curryLeft z) :=
    (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := Fin (k + 1) → ℝ) (F := ℝ)
      (n := k) (wwVol k)).differentiable
  rw [e, extDeriv_pullback (r := (⊤ : ℕ∞)) (hω _) hF.contDiffAt (by simp),
    ww_extDeriv_curryLeft_vol, ww_dForm_eq hd]
  ext w
  simp

/-- A family of bump functions with radii tending to `0`. -/
noncomputable def wwBump (m : ℕ) : ContDiffBump (0 : E) :=
  ⟨1 / (2 * ((m : ℝ) + 1)), 1 / ((m : ℝ) + 1), by positivity, by
    have : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    rw [div_lt_div_iff₀ (by positivity) this]
    nlinarith⟩

/-- The mollifier `ρ_m`. -/
noncomputable def wwRho (m : ℕ) : E → ℝ := (wwBump m).normed volume

theorem wwRho_nonneg (m : ℕ) (z : E) : 0 ≤ wwRho m z := (wwBump m).nonneg_normed z

theorem wwRho_continuous (m : ℕ) : Continuous (wwRho (E := E) m) := (wwBump m).continuous_normed

theorem wwRho_compact (m : ℕ) : HasCompactSupport (wwRho (E := E) m) :=
  (wwBump m).hasCompactSupport_normed

theorem wwRho_integral (m : ℕ) : ∫ z, wwRho (E := E) m z = 1 := (wwBump m).integral_normed

theorem wwRho_integrable (m : ℕ) : Integrable (wwRho (E := E) m) :=
  (wwRho_continuous m).integrable_of_hasCompactSupport (wwRho_compact m)

theorem wwRho_support (m : ℕ) {z : E} (hz : wwRho m z ≠ 0) : ‖z‖ < 1 / ((m : ℝ) + 1) := by
  have : z ∈ Function.support (wwRho (E := E) m) := hz
  have h := (wwBump m).support_normed_eq (μ := (volume : Measure E))
  change z ∈ Function.support ((wwBump m).normed (volume : Measure E)) at this
  rw [h] at this
  simpa [wwBump] using this

theorem wwRho_integrable_mul (m : ℕ) {u : E → ℝ} (hu : Continuous u) :
    Integrable (fun z => wwRho m z * u z) :=
  ((wwRho_continuous m).mul hu).integrable_of_hasCompactSupport ((wwRho_compact m).mul_right)

/-- The mollification `ρ_m ⋆ f`. -/
noncomputable def wwMoll (m : ℕ) (f : E → ℝ) : E → ℝ :=
  convolution (wwRho m) f (ContinuousLinearMap.lsmul ℝ ℝ) volume

theorem wwMoll_apply (m : ℕ) (f : E → ℝ) (x : E) :
    wwMoll m f x = ∫ z, wwRho m z * f (x - z) := rfl

theorem wwMoll_contDiff (m : ℕ) {f : E → ℝ} (hf : Continuous f) :
    ContDiff ℝ (⊤ : ℕ∞) (wwMoll m f) :=
  (wwRho_compact m).contDiff_convolution_left (n := ⊤) (ContinuousLinearMap.lsmul ℝ ℝ)
    (wwBump m).contDiff_normed (hf.locallyIntegrable)

theorem wwMoll_sub (m : ℕ) {f : E → ℝ} (hf : Continuous f) (x y : E) :
    wwMoll m f x - f y = ∫ z, wwRho m z * (f (x - z) - f y) := by
  have h1 : Integrable (fun z => wwRho m z * f (x - z)) :=
    wwRho_integrable_mul m (hf.comp (continuous_const.sub continuous_id))
  have h2 : Integrable (fun z : E => wwRho m z * f y) := Integrable.mul_const (wwRho_integrable m) (f y)
  simp only [mul_sub]
  rw [integral_sub h1 h2, integral_mul_const, wwRho_integral, one_mul]
  rfl

theorem wwMoll_lipschitz (m : ℕ) {K : NNReal} {f : E → ℝ} (hf : LipschitzWith K f) :
    LipschitzWith K (wwMoll m f) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have hc := hf.continuous
  have e : wwMoll m f x - wwMoll m f y = ∫ z, wwRho m z * (f (x - z) - f (y - z)) := by
    have h1 : Integrable (fun z => wwRho m z * f (x - z)) :=
      wwRho_integrable_mul m (hc.comp (continuous_const.sub continuous_id))
    have h2 : Integrable (fun z => wwRho m z * f (y - z)) :=
      wwRho_integrable_mul m (hc.comp (continuous_const.sub continuous_id))
    simp only [mul_sub]
    rw [integral_sub h1 h2]
    simp only [wwMoll_apply]
  rw [Real.dist_eq, e]
  have h3 : ∀ z, ‖wwRho m z * (f (x - z) - f (y - z))‖ ≤ wwRho m z * (K * dist x y) := by
    intro z
    rw [norm_mul, Real.norm_of_nonneg (wwRho_nonneg m z)]
    refine mul_le_mul_of_nonneg_left ?_ (wwRho_nonneg m z)
    have := hf.dist_le_mul (x - z) (y - z)
    rw [Real.dist_eq, dist_sub_right] at this
    exact this
  refine (norm_integral_le_of_norm_le (Integrable.mul_const (wwRho_integrable m) (K * dist x y))
    (Filter.Eventually.of_forall h3)).trans_eq' ?_ |>.trans_eq ?_
  · rfl
  · rw [integral_mul_const, wwRho_integral, one_mul]

theorem wwMoll_dist_le (m : ℕ) {K : NNReal} {f : E → ℝ} (hf : LipschitzWith K f) (x : E) :
    |wwMoll m f x - f x| ≤ K * (1 / ((m : ℝ) + 1)) := by
  rw [wwMoll_sub m hf.continuous x x, ← Real.norm_eq_abs]
  have h3 : ∀ z, ‖wwRho m z * (f (x - z) - f x)‖ ≤ wwRho m z * (K * (1 / ((m : ℝ) + 1))) := by
    intro z
    rw [norm_mul, Real.norm_of_nonneg (wwRho_nonneg m z)]
    by_cases hz : wwRho m z = 0
    · simp [hz]
    refine mul_le_mul_of_nonneg_left ?_ (wwRho_nonneg m z)
    have h1 := hf.dist_le_mul (x - z) x
    have h2 : dist (x - z) x = ‖z‖ := by simp
    rw [Real.dist_eq, h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (wwRho_support m hz).le K.2)
  refine (norm_integral_le_of_norm_le
    (Integrable.mul_const (wwRho_integrable m) (K * (1 / ((m : ℝ) + 1))))
    (Filter.Eventually.of_forall h3)).trans_eq ?_
  rw [integral_mul_const, wwRho_integral, one_mul]

theorem wwMoll_sub_eq (m : ℕ) {f : E → ℝ} (hf : Continuous f) {x : E} {r : ℝ}
    {L : E →L[ℝ] ℝ} {c : ℝ} (hL : ∀ y ∈ Metric.ball x r, f y = L y + c)
    (hm : 1 / ((m : ℝ) + 1) ≤ r / 2) :
    ∀ y ∈ Metric.ball x (r / 2), wwMoll m f y - f y = ∫ z, wwRho m z * (-L z) := by
  intro y hy
  rw [wwMoll_sub m hf y y]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  by_cases hz : wwRho m z = 0
  · simp [hz]
  have hz' : ‖z‖ < r / 2 := (wwRho_support m hz).trans_le hm
  have hy' : y ∈ Metric.ball x r := by
    refine Metric.ball_subset_ball (by linarith [(show (0:ℝ) ≤ ‖z‖ from norm_nonneg z)]) hy
  have hyz : y - z ∈ Metric.ball x r := by
    rw [Metric.mem_ball] at hy ⊢
    calc dist (y - z) x ≤ dist (y - z) y + dist y x := dist_triangle _ _ _
      _ < r / 2 + r / 2 := by
        have : dist (y - z) y = ‖z‖ := by simp
        rw [this]; exact add_lt_add hz' hy
      _ = r := by ring
  simp only
  rw [hL _ hyz, hL _ hy', map_sub]
  ring

theorem ww_fderiv_of_eventually {g : E → ℝ} {x : E} {L : E →L[ℝ] ℝ} {c : ℝ}
    (h : ∀ᶠ y in nhds x, g y = L y + c) : fderiv ℝ g x = L := by
  have h1 : HasFDerivAt (fun y => L y + c) L x := L.hasFDerivAt.add_const c
  exact (h1.congr_of_eventuallyEq h).fderiv

theorem ww_gradF_moll (m : ℕ) {f : E → ℝ} (hf : Continuous f) {x : E} {r : ℝ} (hr : 0 < r)
    {L : E →L[ℝ] ℝ} {c : ℝ} (hL : ∀ y ∈ Metric.ball x r, f y = L y + c)
    (hm : 1 / ((m : ℝ) + 1) ≤ r / 2) : gradF (wwMoll m f) x = gradF f x := by
  unfold gradF
  congr 1
  have h1 : fderiv ℝ f x = L := ww_fderiv_of_eventually (c := c)
    (Filter.mem_of_superset (Metric.ball_mem_nhds x hr) fun y hy => hL y hy)
  have h2 : fderiv ℝ (wwMoll m f) x = L := by
    refine ww_fderiv_of_eventually (c := c + ∫ z, wwRho m z * (-L z)) ?_
    refine Filter.mem_of_superset (Metric.ball_mem_nhds x (half_pos hr)) fun y hy => ?_
    have := wwMoll_sub_eq m hf hL hm y hy
    have h3 := hL y (Metric.ball_subset_ball (by linarith) hy)
    show wwMoll m f y = L y + (c + ∫ z, wwRho m z * (-L z))
    linarith
  rw [h1, h2]

theorem ww_tendsto_moll {K : NNReal} {f : E → ℝ} (hf : LipschitzWith K f) (x : E) :
    Tendsto (fun m : ℕ => wwMoll m f x) atTop (𝓝 (f x)) := by
  have h0 : Tendsto (fun m : ℕ => (K : ℝ) * (1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (K : ℝ)
    simpa using this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun m => norm_nonneg _) (fun m => wwMoll_dist_le m hf x) h0

theorem ww_eventually_gradF {f : Fin (k + 1) → E → ℝ} (hc : ∀ j, Continuous (f j)) {x : E}
    (ha : ∀ j, ∃ r > 0, ∃ (L : E →L[ℝ] ℝ) (c : ℝ), ∀ y ∈ Metric.ball x r, f j y = L y + c) :
    ∀ᶠ m : ℕ in atTop, ∀ j, gradF (wwMoll m (f j)) x = gradF (f j) x := by
  refine Filter.eventually_all.2 fun j => ?_
  obtain ⟨r, hr, L, c, hL⟩ := ha j
  have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
    (gt_mem_nhds (half_pos hr))
  filter_upwards [h0] with m hm
  exact ww_gradF_moll m (hc j) hr hL hm.le

theorem ww_bound_wForm {K : Fin (k + 1) → NNReal} {f : Fin (k + 1) → E → ℝ}
    (hK : ∀ j, LipschitzWith (K j) (f j)) (R : ℝ) :
    ∃ C : ℝ, ∀ (m : ℕ) (x : E), ‖x‖ ≤ R →
      ‖Covector.ofAlt (wForm (fun j => wwMoll m (f j)) x)‖ ≤ C := by
  set Kt : ℝ := ∑ j, (K j : ℝ) with hKt
  have hKj : ∀ j, (K j : ℝ) ≤ Kt := fun j =>
    Finset.single_le_sum (f := fun j => (K j : ℝ)) (fun i _ => (K i).2) (Finset.mem_univ j)
  obtain ⟨B, hB⟩ := ww_exists_bound_wForm (E := E) (k := k) Kt (∑ j, |f j 0| + Kt * |R| + Kt)
  refine ⟨‖(Covector.ofAlt : (E [⋀^Fin k]→L[ℝ] ℝ) ≃L[ℝ] Covector E k).toContinuousLinearMap‖ * B,
    fun m x hx => ?_⟩
  refine ((Covector.ofAlt : (E [⋀^Fin k]→L[ℝ] ℝ) ≃L[ℝ] Covector E k).toContinuousLinearMap.le_opNorm
    _).trans ?_
  refine mul_le_mul_of_nonneg_left (hB _ x (fun j => ?_) (fun j => ?_)) (norm_nonneg _)
  · have h1 := wwMoll_dist_le m (hK j) x
    have h2 : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have h3 : (K j : ℝ) * (1 / ((m : ℝ) + 1)) ≤ Kt := by
      calc (K j : ℝ) * (1 / ((m : ℝ) + 1)) ≤ (K j : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left h2 (K j).2
        _ ≤ Kt := by linarith [hKj j]
    have h4 := ww_lip_bound (hK j) x
    have h5 : |f j 0| ≤ ∑ i, |f i 0| :=
      Finset.single_le_sum (f := fun i => |f i 0|) (fun i _ => abs_nonneg _) (Finset.mem_univ j)
    have h6 : (K j : ℝ) * ‖x‖ ≤ Kt * |R| :=
      mul_le_mul (hKj j) (hx.trans (le_abs_self R)) (norm_nonneg _) ((K j).2.trans (hKj j))
    have h7 : |wwMoll m (f j) x| ≤ |wwMoll m (f j) x - f j x| + |f j x| := by
      calc |wwMoll m (f j) x| = |(wwMoll m (f j) x - f j x) + f j x| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    linarith
  · exact (ww_norm_gradF_le (wwMoll_lipschitz m (hK j)) x).trans (hKj j)

theorem ww_bound_dForm {K : Fin (k + 1) → NNReal} {f : Fin (k + 1) → E → ℝ}
    (hK : ∀ j, LipschitzWith (K j) (f j)) :
    ∃ C : ℝ, ∀ (m : ℕ) (x : E), ‖Covector.ofAlt (dForm (fun j => wwMoll m (f j)) x)‖ ≤ C := by
  set Kt : ℝ := ∑ j, (K j : ℝ) with hKt
  have hKj : ∀ j, (K j : ℝ) ≤ Kt := fun j =>
    Finset.single_le_sum (f := fun j => (K j : ℝ)) (fun i _ => (K i).2) (Finset.mem_univ j)
  obtain ⟨B, hB⟩ := ww_exists_bound_dForm (E := E) (k := k) Kt
  refine ⟨‖(Covector.ofAlt : (E [⋀^Fin (k + 1)]→L[ℝ] ℝ) ≃L[ℝ] Covector E (k + 1)).toContinuousLinearMap‖ * B,
    fun m x => ?_⟩
  refine ((Covector.ofAlt : (E [⋀^Fin (k + 1)]→L[ℝ] ℝ) ≃L[ℝ] Covector E (k + 1)).toContinuousLinearMap.le_opNorm
    _).trans ?_
  exact mul_le_mul_of_nonneg_left (hB _ x fun j =>
    (ww_norm_gradF_le (wwMoll_lipschitz m (hK j)) x).trans (hKj j)) (norm_nonneg _)

theorem ww_tendsto_wForm_pt {K : Fin (k + 1) → NNReal} {f : Fin (k + 1) → E → ℝ}
    (hK : ∀ j, LipschitzWith (K j) (f j)) {x : E}
    (ha : ∀ j, ∃ r > 0, ∃ (L : E →L[ℝ] ℝ) (c : ℝ), ∀ y ∈ Metric.ball x r, f j y = L y + c) :
    Tendsto (fun m : ℕ => wForm (fun j => wwMoll m (f j)) x) atTop (𝓝 (wForm f x)) := by
  have hev := ww_eventually_gradF (fun j => (hK j).continuous) ha
  have hlim : Tendsto (fun m : ℕ => ∑ j : Fin (k + 1), ((-1 : ℝ) ^ (j : ℕ) * wwMoll m (f j) x) •
      wedgeVec k (fun l => gradF (f (j.succAbove l)) x)) atTop (𝓝 (wForm f x)) := by
    unfold wForm
    refine tendsto_finsetSum _ fun j _ => ?_
    exact ((ww_tendsto_moll (hK j) x).const_mul _).smul_const _
  refine hlim.congr' ?_
  filter_upwards [hev] with m hm
  unfold wForm
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [hm]

theorem ww_eventually_dForm_pt {K : Fin (k + 1) → NNReal} {f : Fin (k + 1) → E → ℝ}
    (hK : ∀ j, LipschitzWith (K j) (f j)) {x : E}
    (ha : ∀ j, ∃ r > 0, ∃ (L : E →L[ℝ] ℝ) (c : ℝ), ∀ y ∈ Metric.ball x r, f j y = L y + c) :
    ∀ᶠ m : ℕ in atTop, dForm (fun j => wwMoll m (f j)) x = dForm f x := by
  filter_upwards [ww_eventually_gradF (fun j => (hK j).continuous) ha] with m hm
  unfold dForm
  simp only [hm]

theorem ww_tendsto_integral_wForm {f : Fin (k + 1) → E → ℝ} (hf : ∀ j, IsPiecewiseAffine (f j))
    {ψ : E → E [⋀^Fin k]→L[ℝ] ℝ} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    Tendsto (fun m : ℕ => ∫ x, ⟪Covector.ofAlt (wForm (fun j => wwMoll m (f j)) x),
      Covector.ofAlt (ψ x)⟫) atTop
      (𝓝 (∫ x, ⟪Covector.ofAlt (wForm f x), Covector.ofAlt (ψ x)⟫)) := by
  choose K hK using fun j => (hf j).lipschitz
  choose Z hZ0 hZ using fun j => (hf j).locallyAffine
  obtain ⟨R, hR⟩ := hψc.isCompact.isBounded.exists_norm_le
  obtain ⟨C, hC⟩ := ww_bound_wForm hK R
  have hψ' : Continuous (fun x => Covector.ofAlt (ψ x)) := Covector.ofAlt.continuous.comp hψ
  have hs : HasCompactSupport (fun x => ‖Covector.ofAlt (ψ x)‖) :=
    hψc.comp_left (g := fun a => ‖Covector.ofAlt a‖) (by simp)
  have hbd : Integrable (fun x => C * ‖Covector.ofAlt (ψ x)‖) :=
    (continuous_const.mul hψ'.norm).integrable_of_hasCompactSupport hs.mul_left
  refine tendsto_integral_of_dominated_convergence (fun x => C * ‖Covector.ofAlt (ψ x)‖) ?_ hbd
    ?_ ?_
  · intro m
    exact (ww_aestronglyMeasurable_wForm
      (fun j => (wwMoll_lipschitz m (hK j)).continuous)).inner hψ'.aestronglyMeasurable
  · intro m
    refine Filter.Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ tsupport ψ
    · calc ‖⟪Covector.ofAlt (wForm (fun j => wwMoll m (f j)) x), Covector.ofAlt (ψ x)⟫‖
          ≤ ‖Covector.ofAlt (wForm (fun j => wwMoll m (f j)) x)‖ * ‖Covector.ofAlt (ψ x)‖ :=
            norm_inner_le_norm _ _
        _ ≤ C * ‖Covector.ofAlt (ψ x)‖ :=
            mul_le_mul_of_nonneg_right (hC m x (hR x hx)) (norm_nonneg _)
    · have : ψ x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [this]
  · have hZ' : ∀ᵐ x : E, x ∉ ⋃ j, Z j := by
      rw [← measure_eq_zero_iff_ae_notMem]
      exact measure_iUnion_null hZ0
    filter_upwards [hZ'] with x hx
    have hx' : ∀ j, x ∉ Z j := fun j hj => hx (Set.mem_iUnion.2 ⟨j, hj⟩)
    have := ww_tendsto_wForm_pt hK (fun j => hZ j x (hx' j))
    exact ((Covector.ofAlt.continuous.inner continuous_const).tendsto _).comp this

theorem ww_tendsto_integral_dForm {f : Fin (k + 1) → E → ℝ} (hf : ∀ j, IsPiecewiseAffine (f j))
    {ψ : E → E [⋀^Fin (k + 1)]→L[ℝ] ℝ} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    Tendsto (fun m : ℕ => ∫ x, ⟪Covector.ofAlt (dForm (fun j => wwMoll m (f j)) x),
      Covector.ofAlt (ψ x)⟫) atTop
      (𝓝 (∫ x, ⟪Covector.ofAlt (dForm f x), Covector.ofAlt (ψ x)⟫)) := by
  choose K hK using fun j => (hf j).lipschitz
  choose Z hZ0 hZ using fun j => (hf j).locallyAffine
  obtain ⟨C, hC⟩ := ww_bound_dForm hK
  have hψ' : Continuous (fun x => Covector.ofAlt (ψ x)) := Covector.ofAlt.continuous.comp hψ
  have hs : HasCompactSupport (fun x => ‖Covector.ofAlt (ψ x)‖) :=
    hψc.comp_left (g := fun a => ‖Covector.ofAlt a‖) (by simp)
  have hbd : Integrable (fun x => C * ‖Covector.ofAlt (ψ x)‖) :=
    (continuous_const.mul hψ'.norm).integrable_of_hasCompactSupport hs.mul_left
  refine tendsto_integral_of_dominated_convergence (fun x => C * ‖Covector.ofAlt (ψ x)‖) ?_ hbd
    ?_ ?_
  · intro m
    exact ww_aestronglyMeasurable_dForm.inner hψ'.aestronglyMeasurable
  · intro m
    refine Filter.Eventually.of_forall fun x => ?_
    calc ‖⟪Covector.ofAlt (dForm (fun j => wwMoll m (f j)) x), Covector.ofAlt (ψ x)⟫‖
        ≤ ‖Covector.ofAlt (dForm (fun j => wwMoll m (f j)) x)‖ * ‖Covector.ofAlt (ψ x)‖ :=
          norm_inner_le_norm _ _
      _ ≤ C * ‖Covector.ofAlt (ψ x)‖ :=
          mul_le_mul_of_nonneg_right (hC m x) (norm_nonneg _)
  · have hZ' : ∀ᵐ x : E, x ∉ ⋃ j, Z j := by
      rw [← measure_eq_zero_iff_ae_notMem]
      exact measure_iUnion_null hZ0
    filter_upwards [hZ'] with x hx
    have hx' : ∀ j, x ∉ Z j := fun j hj => hx (Set.mem_iUnion.2 ⟨j, hj⟩)
    have h1 : Tendsto (fun m : ℕ => dForm (fun j => wwMoll m (f j)) x) atTop (𝓝 (dForm f x)) :=
      tendsto_const_nhds.congr' ((ww_eventually_dForm_pt hK (fun j => hZ j x (hx' j))).mono
        fun m hm => hm.symm)
    exact ((Covector.ofAlt.continuous.inner continuous_const).tendsto _).comp h1

theorem memLp_wForm (hb : Bornology.IsBounded Ω) {f : Fin (k + 1) → E → ℝ}
    (hf : ∀ j, IsPiecewiseAffine (f j)) :
    MemLp (fun x => Covector.ofAlt (wForm f x)) 2 (volume.restrict Ω) := by
  choose K hK using fun j => (hf j).lipschitz
  have hc : ∀ j, Continuous (f j) := fun j => (hK j).continuous
  refine ww_memLp_of_bound hb (ww_aestronglyMeasurable_wForm hc) fun R => ?_
  set Kt : ℝ := ∑ j, (K j : ℝ) with hKt
  have hKj : ∀ j, (K j : ℝ) ≤ Kt := fun j =>
    Finset.single_le_sum (f := fun j => (K j : ℝ)) (fun i _ => (K i).2) (Finset.mem_univ j)
  obtain ⟨B, hB⟩ := ww_exists_bound_wForm (E := E) (k := k) Kt (∑ j, |f j 0| + Kt * |R|)
  refine ⟨‖(Covector.ofAlt : (E [⋀^Fin k]→L[ℝ] ℝ) ≃L[ℝ] Covector E k).toContinuousLinearMap‖ * B,
    fun x hx => ?_⟩
  refine ((Covector.ofAlt : (E [⋀^Fin k]→L[ℝ] ℝ) ≃L[ℝ] Covector E k).toContinuousLinearMap.le_opNorm
    _).trans ?_
  refine mul_le_mul_of_nonneg_left (hB f x (fun j => ?_) (fun j => ?_)) (norm_nonneg _)
  · refine (ww_lip_bound (hK j) x).trans ?_
    have h1 : |f j 0| ≤ ∑ i, |f i 0| :=
      Finset.single_le_sum (f := fun i => |f i 0|) (fun i _ => abs_nonneg _) (Finset.mem_univ j)
    have h2 : (K j : ℝ) * ‖x‖ ≤ Kt * |R| :=
      mul_le_mul (hKj j) (hx.trans (le_abs_self R)) (norm_nonneg _) ((K j).2.trans (hKj j))
    linarith
  · exact (ww_norm_gradF_le (hK j) x).trans (hKj j)

theorem memLp_dForm (hb : Bornology.IsBounded Ω) {f : Fin (k + 1) → E → ℝ}
    (hf : ∀ j, IsPiecewiseAffine (f j)) :
    MemLp (fun x => Covector.ofAlt (dForm f x)) 2 (volume.restrict Ω) := by
  choose K hK using fun j => (hf j).lipschitz
  refine ww_memLp_of_bound hb ww_aestronglyMeasurable_dForm fun R => ?_
  set Kt : ℝ := ∑ j, (K j : ℝ) with hKt
  have hKj : ∀ j, (K j : ℝ) ≤ Kt := fun j =>
    Finset.single_le_sum (f := fun j => (K j : ℝ)) (fun i _ => (K i).2) (Finset.mem_univ j)
  obtain ⟨B, hB⟩ := ww_exists_bound_dForm (E := E) (k := k) Kt
  refine ⟨‖(Covector.ofAlt : (E [⋀^Fin (k + 1)]→L[ℝ] ℝ) ≃L[ℝ] Covector E (k + 1)).toContinuousLinearMap‖ * B,
    fun x _ => ?_⟩
  refine ((Covector.ofAlt : (E [⋀^Fin (k + 1)]→L[ℝ] ℝ) ≃L[ℝ] Covector E (k + 1)).toContinuousLinearMap.le_opNorm
    _).trans ?_
  exact mul_le_mul_of_nonneg_left (hB f x (fun j => (ww_norm_gradF_le (hK j) x).trans (hKj j)))
    (norm_nonneg _)

theorem ww_integral_identity {f : Fin (k + 1) → E → ℝ} (hf : ∀ j, IsPiecewiseAffine (f j))
    {φ : E → E [⋀^Fin (k + 1)]→L[ℝ] ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ) :
    ((k : ℝ) + 1) * ∫ x, ⟪Covector.ofAlt (dForm f x), Covector.ofAlt (φ x)⟫ =
      ∫ x, ⟪Covector.ofAlt (wForm f x), Covector.ofAlt (codiff φ x)⟫ := by
  choose K hK using fun j => (hf j).lipschitz
  have hcod : ContDiff ℝ (⊤ : ℕ∞) (codiff φ) := ContDiff.codiff (n := ⊤) (by simpa using hφ)
  have hcodc : HasCompactSupport (codiff φ) :=
    hφc.of_isClosed_subset (isClosed_tsupport _) (tsupport_codiff_subset φ)
  have hsm : ∀ m : ℕ, ((k : ℝ) + 1) * ∫ x, ⟪Covector.ofAlt (dForm (fun j => wwMoll m (f j)) x),
      Covector.ofAlt (φ x)⟫ = ∫ x, ⟪Covector.ofAlt (wForm (fun j => wwMoll m (f j)) x),
      Covector.ofAlt (codiff φ x)⟫ := by
    intro m
    have hs : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (wwMoll m (f j)) := fun j =>
      wwMoll_contDiff m (hK j).continuous
    have h1 := integral_inner_extDeriv_eq (ω := wForm (fun j => wwMoll m (f j)))
      ((ww_contDiff_wForm hs).of_le (by exact_mod_cast le_top))
      (hφ.of_le (by exact_mod_cast le_top)) hφc
    simp only [ww_extDeriv_wForm hs, map_smul, real_inner_smul_left, integral_const_mul] at h1
    exact h1
  have T1 := (ww_tendsto_integral_dForm hf hφ.continuous hφc).const_mul ((k : ℝ) + 1)
  have T2 := ww_tendsto_integral_wForm hf hcod.continuous hcodc
  exact tendsto_nhds_unique (T1.congr hsm) T2

/-- **Weak exterior derivative of a Whitney-type form.** -/
theorem hasWeakExtDeriv_wForm (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {f : Fin (k + 1) → E → ℝ} (hf : ∀ j, IsPiecewiseAffine (f j)) :
    HasWeakExtDeriv ((memLp_wForm hb hf).toLp _ : L2Form Ω k)
      (((k : ℝ) + 1) • (memLp_dForm hb hf).toLp _) := by
  intro φ hφ
  rw [L2.inner_def, L2.inner_def]
  have hz : ∀ x, x ∉ Ω → φ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hφ.tsupport_subset h)
  have hz' : ∀ x, x ∉ Ω → codiff φ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hφ.codiff.tsupport_subset h)
  calc ∫ x, inner ℝ ((((k : ℝ) + 1) • (memLp_dForm hb hf).toLp _ : L2Form Ω (k + 1)) x)
        (hφ.toLp x) ∂(volume.restrict Ω)
      = ∫ x, ((k : ℝ) + 1) * ⟪Covector.ofAlt (dForm f x), Covector.ofAlt (φ x)⟫
          ∂(volume.restrict Ω) := by
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul (((k : ℝ) + 1)) ((memLp_dForm hb hf).toLp _),
          (memLp_dForm hb hf).coeFn_toLp, hφ.coeFn_toLp] with x h1 h2 h3
        rw [h1, Pi.smul_apply, h2, h3, real_inner_smul_left]
    _ = ∫ x, ((k : ℝ) + 1) * ⟪Covector.ofAlt (dForm f x), Covector.ofAlt (φ x)⟫ :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [hz x hx]
    _ = ((k : ℝ) + 1) * ∫ x, ⟪Covector.ofAlt (dForm f x), Covector.ofAlt (φ x)⟫ :=
        integral_const_mul _ _
    _ = ∫ x, ⟪Covector.ofAlt (wForm f x), Covector.ofAlt (codiff φ x)⟫ :=
        ww_integral_identity hf hφ.contDiff hφ.hasCompactSupport
    _ = ∫ x, ⟪Covector.ofAlt (wForm f x), Covector.ofAlt (codiff φ x)⟫
          ∂(volume.restrict Ω) :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [hz' x hx]).symm
    _ = _ := by
        refine integral_congr_ae ?_
        filter_upwards [(memLp_wForm hb hf).coeFn_toLp, hφ.codiff.coeFn_toLp] with x h2 h3
        rw [h2, h3]

end FEEC
