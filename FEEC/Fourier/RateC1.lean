/-
An O(h) rate for C¹ loads with no boundary condition.
-/
import FEEC.Fourier.ImprovedEstimate
import FEEC.Fourier.Coexact
import FEEC.Tensor.ApproxC1
import FEEC.DeRham.Classical

/-!
# Convergence rate for `C¹` loads

**Theorem** (`Fourier.box_tensor_rate_C1`). For a box in any dimension and degree `k + 1`
there is `C` such that for every tensor-product grid with cell sizes at most `h` and every `C¹`
form `φ` on `E` (no boundary condition), with load `f = [φ]`,

  `‖σ − σh‖ + ‖u − uh‖ + ‖p − ph‖ ≤ C h (‖f‖ + ∑ᵢ ‖∂ᵢ φ‖)`.
-/

namespace FEEC

namespace Fourier

open MeasureTheory Tensor

local notation "⟪" x ", " y "⟫" => inner ℝ x y

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {n : ℕ}
  (e : OrthonormalBasis (Fin n) ℝ E) {a b : Fin n → ℝ}


/-- An operator on `E` is bounded by the sum of its norms on an orthonormal basis. -/
theorem rc1_opNorm_le_sum_basis {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) : ‖L‖ ≤ ∑ i, ‖L (e i)‖ := by
  refine L.opNorm_le_bound (Finset.sum_nonneg fun i _ => norm_nonneg _) fun v => ?_
  have hv : v = ∑ i, ⟪e i, v⟫ • e i := (e.sum_repr' v).symm
  have hL : L v = ∑ i, ⟪e i, v⟫ • L (e i) := by
    conv_lhs => rw [hv]
    simp [map_sum]
  calc ‖L v‖ = ‖∑ i, ⟪e i, v⟫ • L (e i)‖ := by rw [hL]
    _ ≤ ∑ i, ‖⟪e i, v⟫ • L (e i)‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖L (e i)‖ * ‖v‖ := Finset.sum_le_sum fun i _ => by
        rw [norm_smul, Real.norm_eq_abs]
        have := abs_real_inner_le_norm (e i) v
        rw [e.norm_eq_one, one_mul] at this
        nlinarith [norm_nonneg (L (e i))]
    _ = _ := by rw [Finset.sum_mul]

/-- Pointwise bound of the exterior derivative by the partial derivatives. -/
theorem rc1_exists_norm_ofAlt_alternatizeUncurryFin_le (m : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ L : E →L[ℝ] E [⋀^Fin m]→L[ℝ] ℝ,
      ‖Covector.ofAlt (ContinuousAlternatingMap.alternatizeUncurryFin L)‖ ≤
        c * ∑ i, ‖Covector.ofAlt (L (e i))‖ := by
  set A := ‖(Covector.ofAlt (E := E) (k := m + 1)).toContinuousLinearMap‖ with hA
  set B := ‖(Covector.ofAlt (E := E) (k := m)).symm.toContinuousLinearMap‖ with hB
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  refine ⟨A * ((m : ℝ) + 1) * B, by positivity, fun L => ?_⟩
  have h1 : ‖Covector.ofAlt (ContinuousAlternatingMap.alternatizeUncurryFin L)‖ ≤
      A * ‖ContinuousAlternatingMap.alternatizeUncurryFin L‖ :=
    (Covector.ofAlt (E := E) (k := m + 1)).toContinuousLinearMap.le_opNorm _
  have h2 := ContinuousAlternatingMap.norm_alternatizeUncurryFin_le L
  have h3 := rc1_opNorm_le_sum_basis e L
  have h4 : ∀ i, ‖L (e i)‖ ≤ B * ‖Covector.ofAlt (L (e i))‖ := fun i => by
    have := (Covector.ofAlt (E := E) (k := m)).symm.toContinuousLinearMap.le_opNorm
      (Covector.ofAlt (L (e i)))
    simpa using this
  have h5 : ∑ i, ‖L (e i)‖ ≤ B * ∑ i, ‖Covector.ofAlt (L (e i))‖ := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => h4 i
  have h6 : ‖ContinuousAlternatingMap.alternatizeUncurryFin L‖ ≤
      ((m : ℝ) + 1) * (B * ∑ i, ‖Covector.ofAlt (L (e i))‖) :=
    h2.trans (mul_le_mul_of_nonneg_left (h3.trans h5) (by positivity))
  calc _ ≤ A * ‖ContinuousAlternatingMap.alternatizeUncurryFin L‖ := h1
    _ ≤ A * (((m : ℝ) + 1) * (B * ∑ i, ‖Covector.ofAlt (L (e i))‖)) :=
        mul_le_mul_of_nonneg_left h6 hA0
    _ = _ := by ring

theorem rc1_norm_toLp_sq_of_memLp {Ω : Set E} {j : ℕ} {g : E → Covector E j}
    (hg : MemLp g 2 (volume.restrict Ω)) : ‖hg.toLp g‖ ^ 2 = ∫ x in Ω, ‖g x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hg.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

theorem rc1_sum_le_sq_sum_sqrt (I : Fin n → ℝ) (hI : ∀ i, 0 ≤ I i) :
    ∑ i, I i ≤ (∑ i, Real.sqrt (I i)) ^ 2 := by
  calc ∑ i, I i = ∑ i, Real.sqrt (I i) ^ 2 :=
        Finset.sum_congr rfl fun i _ => (Real.sq_sqrt (hI i)).symm
    _ ≤ _ := Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => Real.sqrt_nonneg _)

/-- The `L²` norm of the exterior derivative of a `C¹` form is bounded by those of the partial
derivatives. -/
theorem rc1_norm_toLp_extDeriv_le (a b : Fin n → ℝ) (m : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (φ : E → E [⋀^Fin m]→L[ℝ] ℝ) (_ : ContDiff ℝ 1 φ)
      (hd : MemLp (fun x => Covector.ofAlt (extDeriv φ x)) 2 (volume.restrict (box e a b))),
      ‖hd.toLp _‖ ≤ c * ∑ i, Real.sqrt
        (∫ x in box e a b, ‖Covector.ofAlt (fderiv ℝ φ x (e i))‖ ^ 2) := by
  obtain ⟨c0, hc0, hc⟩ := rc1_exists_norm_ofAlt_alternatizeUncurryFin_le e m
  refine ⟨c0 * Real.sqrt n, by positivity, fun φ hφ hd => ?_⟩
  have hcont : ∀ i, Continuous (fun x => Covector.ofAlt (fderiv ℝ φ x (e i))) := fun i =>
    Covector.ofAlt.continuous.comp
      ((ContinuousLinearMap.apply ℝ _ (e i)).continuous.comp (hφ.continuous_fderiv one_ne_zero))
  have hint : ∀ i, Integrable (fun x => ‖Covector.ofAlt (fderiv ℝ φ x (e i))‖ ^ 2)
      (volume.restrict (box e a b)) := fun i =>
    (memLp_of_continuous_box e a b (hcont i)).norm.integrable_sq
  have hpt : ∀ x, ‖Covector.ofAlt (extDeriv φ x)‖ ^ 2 ≤
      c0 ^ 2 * n * ∑ i, ‖Covector.ofAlt (fderiv ℝ φ x (e i))‖ ^ 2 := by
    intro x
    have h1 := hc (fderiv ℝ φ x)
    have h2 : ‖Covector.ofAlt (extDeriv φ x)‖ ^ 2 ≤
        (c0 * ∑ i, ‖Covector.ofAlt (fderiv ℝ φ x (e i))‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
      (f := fun i => ‖Covector.ofAlt (fderiv ℝ φ x (e i))‖)
    simp only [Finset.card_univ, Fintype.card_fin] at h3
    calc _ ≤ _ := h2
      _ = c0 ^ 2 * (∑ i, ‖Covector.ofAlt (fderiv ℝ φ x (e i))‖) ^ 2 := by ring
      _ ≤ c0 ^ 2 * (n * ∑ i, ‖Covector.ofAlt (fderiv ℝ φ x (e i))‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
      _ = _ := by ring
  have hI : ∫ x in box e a b, ‖Covector.ofAlt (extDeriv φ x)‖ ^ 2 ≤
      c0 ^ 2 * n * ∑ i, ∫ x in box e a b, ‖Covector.ofAlt (fderiv ℝ φ x (e i))‖ ^ 2 := by
    calc _ ≤ ∫ x in box e a b, c0 ^ 2 * n *
          ∑ i, ‖Covector.ofAlt (fderiv ℝ φ x (e i))‖ ^ 2 :=
          integral_mono hd.norm.integrable_sq
            ((integrable_finsetSum _ fun i _ => hint i).const_mul _) hpt
      _ = _ := by
          rw [integral_const_mul, integral_finsetSum _ fun i _ => hint i]
  have hS := rc1_sum_le_sq_sum_sqrt (n := n)
    (fun i => ∫ x in box e a b, ‖Covector.ofAlt (fderiv ℝ φ x (e i))‖ ^ 2)
    (fun i => integral_nonneg fun x => sq_nonneg _)
  beta_reduce at hS
  have hS0 : 0 ≤ ∑ i, Real.sqrt
      (∫ x in box e a b, ‖Covector.ofAlt (fderiv ℝ φ x (e i))‖ ^ 2) :=
    Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [rc1_norm_toLp_sq_of_memLp hd, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  calc _ ≤ _ := hI
    _ ≤ c0 ^ 2 * n * (∑ i, Real.sqrt
        (∫ x in box e a b, ‖Covector.ofAlt (fderiv ℝ φ x (e i))‖ ^ 2)) ^ 2 :=
        mul_le_mul_of_nonneg_left hS (by positivity)

/-- A `C¹` form on `E` is the `L²` part of an element of `HΛ` of the box, whose derivative is
bounded by the partial derivatives. -/
theorem rc1_exists_hΛ_of_C1 (a b : Fin n → ℝ) (k : ℕ) : ∃ c : ℝ, 0 ≤ c ∧
    ∀ (φ : E → E [⋀^Fin (k + 1)]→L[ℝ] ℝ) (hφ : ContDiff ℝ 1 φ),
      ∃ F : HΛ (box e a b) (k + 1),
        HΛ.toL2 F = (memLp_of_continuous_box e a b
          (Covector.ofAlt.continuous.comp hφ.continuous)).toLp _ ∧
        ‖HΛ.toL2 (HΛ.d F)‖ ≤ c * ∑ i, Real.sqrt
          (∫ x in box e a b, ‖Covector.ofAlt (fderiv ℝ φ x (e i))‖ ^ 2) := by
  obtain ⟨c, hc0, hc⟩ := rc1_norm_toLp_extDeriv_le e a b (k + 1)
  refine ⟨c, hc0, fun φ hφ => ?_⟩
  have hf := memLp_of_continuous_box e a b (Covector.ofAlt.continuous.comp hφ.continuous)
  have hdc : Continuous (extDeriv φ) := by
    have : extDeriv φ = fun x => ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ
        (fderiv ℝ φ x) := rfl
    rw [this]
    exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ).continuous.comp
      (hφ.continuous_fderiv one_ne_zero)
  have hd := memLp_of_continuous_box e a b (Covector.ofAlt.continuous.comp hdc)
  have hw := hasWeakExtDeriv_of_contDiff (isOpen_box e a b) hφ hf hd
  exact ⟨⟨WithLp.toLp 2 (hf.toLp _, hd.toLp _), hw⟩, rfl, hc φ hφ hd⟩

variable {e} in
/-- The `L²` approximation operator of the tensor-product dual system. -/
noncomputable abbrev rc1_dOp (hab : ∀ i, a i < b i) {N : Fin n → ℕ} (hN : ∀ i, 0 < N i) (j : ℕ) :
    L2Form (box e a b) j →L[ℝ] L2Form (box e a b) j :=
  (deRhamComplex (isOpen_box e a b)).dualOp (shapeH (e := e) hab hN)
    (dualL (e := e) hab hN) (fun k => ((k.factorial : ℝ))⁻¹) j

theorem rc1_graph_le {Ω : Set E} {j : ℕ} (x : HΛ Ω j) :
    ‖x‖ ≤ ‖HΛ.toL2 x‖ + ‖HΛ.toL2 (HΛ.d x)‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [est_norm_sq]
  nlinarith [norm_nonneg (HΛ.toL2 x), norm_nonneg (HΛ.toL2 (HΛ.d x))]

theorem rc1_le_mul_sqrt_of_sq_le {x A B : ℝ} (hx : 0 ≤ x) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : x ^ 2 ≤ A * B ^ 2) : x ≤ Real.sqrt A * B := by
  refine (pow_le_pow_iff_left₀ hx (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt hA]; exact h

theorem rc1_norm_le_of_orth {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Eh R T : H) (hEv : Eh = R + T) (hET : ⟪Eh, T⟫ = 0) : ‖Eh‖ ≤ ‖R‖ := by
  have h1 : ‖Eh‖ ^ 2 = ⟪Eh, R⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    have : ⟪Eh, Eh⟫ = ⟪Eh, R + T⟫ := by rw [← hEv]
    rw [this, inner_add_right, hET, add_zero]
  have h2 : ⟪Eh, R⟫ ≤ ‖Eh‖ * ‖R‖ := real_inner_le_norm _ _
  exact est_quad (norm_nonneg _) (norm_nonneg _) (by nlinarith)

theorem rc1_split {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (T : H →L[ℝ] H)
    (f w : H) : w - T w = (f - T f) - ((f - w) - T (f - w)) := by
  have hm : T (f - w) = T f - T w := map_sub T f w
  rw [hm]; abel

set_option maxHeartbeats 400000 in
/-- Reduction of the error in `dσ` to the approximation errors of `f` and of the coexact part. -/
theorem rc1_dsigma_error_le (hab : ∀ i, a i < b i) {N : Fin n → ℕ} (hN : ∀ i, 0 < N i) {k : ℕ}
    (f : L2Form (box e a b) (k + 1)) {σ : HΛ (box e a b) k} {u p : HΛ (box e a b) (k + 1)}
    (hs : ((deRhamComplex (isOpen_box e a b)).segment k).IsSolution f σ u p)
    {σh : (subcomplex e hab hN).carrier k} {uh ph : (subcomplex e hab hN).carrier (k + 1)}
    (hsh : ((subcomplex e hab hN).segment k).toShort.IsSolution f σh uh ph) :
    ‖HΛ.toL2 (HΛ.d σ) - HΛ.toL2 (HΛ.d (σh : HΛ (box e a b) k))‖ ≤
      ‖f - rc1_dOp hab hN (k + 1) f‖ +
      ‖(f - HΛ.toL2 (HΛ.d σ)) - rc1_dOp hab hN (k + 1) (f - HΛ.toL2 (HΛ.d σ))‖ := by
  obtain ⟨τ, hτ0⟩ : ∃ τ : (subcomplex e hab hN).carrier k,
      (τ : HΛ (box e a b) k) = (projection e hab hN).π k σ - (σh : HΛ (box e a b) k) :=
    ⟨⟨(projection e hab hN).π k σ, (projection e hab hN).π_mem k σ⟩ - σh, by simp⟩
  obtain ⟨v, hv⟩ : ∃ v : (subcomplex e hab hN).carrier (k + 1),
      (v : HΛ (box e a b) (k + 1)) = HΛ.d (τ : HΛ (box e a b) k) :=
    ⟨⟨HΛ.d (τ : HΛ (box e a b) k), (subcomplex e hab hN).map_d k τ τ.2⟩, rfl⟩
  have hB := error_eq_B hs hsh v
  have hvv : HΛ.d (v : HΛ (box e a b) (k + 1)) = 0 := by
    rw [hv]; exact (deRhamComplex (isOpen_box e a b)).d_d k (τ : HΛ (box e a b) k)
  have hτ : HΛ.d (τ : HΛ (box e a b) k) =
      HΛ.d ((projection e hab hN).π k σ) - HΛ.d (σh : HΛ (box e a b) k) := by
    rw [hτ0]; exact (HΛ.d).map_sub _ _
  have hcomm : HΛ.d ((projection e hab hN).π k σ) = (projection e hab hN).π (k + 1) (HΛ.d σ) :=
    ((projection e hab hN).comm k σ).symm
  have hι : HΛ.toL2 ((projection e hab hN).π (k + 1) (HΛ.d σ)) =
      rc1_dOp hab hN (k + 1) (HΛ.toL2 (HΛ.d σ)) :=
    (deRhamComplex (isOpen_box e a b)).ι_dualProj _ _ _ (k + 1) (HΛ.d σ)
  have hT : HΛ.toL2 (HΛ.d (τ : HΛ (box e a b) k)) =
      rc1_dOp hab hN (k + 1) (HΛ.toL2 (HΛ.d σ)) -
        HΛ.toL2 (HΛ.d (σh : HΛ (box e a b) k)) := by
    have hm : HΛ.toL2 (HΛ.d ((projection e hab hN).π k σ) - HΛ.d (σh : HΛ (box e a b) k)) =
        HΛ.toL2 (HΛ.d ((projection e hab hN).π k σ)) -
          HΛ.toL2 (HΛ.d (σh : HΛ (box e a b) k)) := map_sub _ _ _
    rw [hτ, hm, hcomm, hι]
  have hEv : HΛ.toL2 (HΛ.d σ) - HΛ.toL2 (HΛ.d (σh : HΛ (box e a b) k)) =
      (HΛ.toL2 (HΛ.d σ) - rc1_dOp hab hN (k + 1) (HΛ.toL2 (HΛ.d σ))) +
        HΛ.toL2 (HΛ.d (τ : HΛ (box e a b) k)) := by
    rw [hT]; abel
  have hET : ⟪HΛ.toL2 (HΛ.d σ) - HΛ.toL2 (HΛ.d (σh : HΛ (box e a b) k)),
      HΛ.toL2 (HΛ.d (τ : HΛ (box e a b) k))⟫ = 0 := by
    have h1 : HΛ.toL2 (v : HΛ (box e a b) (k + 1)) = HΛ.toL2 (HΛ.d (τ : HΛ (box e a b) k)) := by rw [hv]
    have h2 : HΛ.toL2 (HΛ.d (v : HΛ (box e a b) (k + 1))) = 0 := by
      rw [hvv]; exact ContinuousLinearMap.map_zero _
    rw [h1, h2, inner_zero_right, add_zero] at hB
    exact hB
  have hle := rc1_norm_le_of_orth _ _ _ hEv hET
  have hsplit := rc1_split (rc1_dOp hab hN (k + 1)) f (HΛ.toL2 (HΛ.d σ))
  rw [hsplit] at hle
  exact hle.trans (norm_sub_le _ _)

/-- Scaling by the constant, which is zero in dimension zero. -/
noncomputable def rc1_scale (n : ℕ) (K : ℝ) : ℝ := if n = 0 then 0 else K

theorem rc1_exists_h' (hab : ∀ i, a i < b i) {N : Fin n → ℕ} (hN : ∀ i, 0 < N i) (h : ℝ)
    (hh : ∀ i, Ref.meshH (a i) (b i) (N i) ≤ h) :
    ∃ h' : ℝ, 0 ≤ h' ∧ (∀ i, Ref.meshH (a i) (b i) (N i) ≤ h') ∧
      ∀ K X : ℝ, K * h' * X = rc1_scale n K * h * X := by
  by_cases hn : n = 0
  · refine ⟨0, le_rfl, fun i => ?_, fun K X => ?_⟩
    · exfalso
      have := i.2
      omega
    · simp [rc1_scale, hn]
  · have hn' : 0 < n := Nat.pos_of_ne_zero hn
    exact ⟨h, (lt_of_lt_of_le (Ref.meshH_pos (hab ⟨0, hn'⟩) (hN ⟨0, hn'⟩))
      (hh ⟨0, hn'⟩)).le, hh, fun K X => by simp [rc1_scale, hn]⟩

set_option maxHeartbeats 400000 in
/-- The combination step: the error is controlled by the improved `L²` estimates and the
approximation estimates for the load and its coexact part. -/
theorem rc1_core (hab : ∀ i, a i < b i) {N : Fin n → ℕ} (hN : ∀ i, 0 < N i) {k : ℕ}
    (F : HΛ (box e a b) (k + 1)) (f : L2Form (box e a b) (k + 1)) (hF1 : HΛ.toL2 F = f)
    {σ : HΛ (box e a b) k} {u p : HΛ (box e a b) (k + 1)}
    (hs : ((deRhamComplex (isOpen_box e a b)).segment k).IsSolution f σ u p)
    {σh : (subcomplex e hab hN).carrier k} {uh ph : (subcomplex e hab hN).carrier (k + 1)}
    (hsh : ((subcomplex e hab hN).segment k).toShort.IsSolution f σh uh ph)
    (h Cσ Cu Cd C1 C2 c3 I S : ℝ) (hh : 0 ≤ h) (hCσ : 0 ≤ Cσ) (hCu : 0 ≤ Cu) (hCd : 0 ≤ Cd)
    (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hc3 : 0 ≤ c3) (hS : 0 ≤ S) (hIS : I ≤ S ^ 2)
    (A1 : ‖HΛ.toL2 σ - HΛ.toL2 (σh : HΛ (box e a b) k)‖ ≤ Cσ * h * ‖f‖)
    (A2 : ‖HΛ.toL2 u - HΛ.toL2 (uh : HΛ (box e a b) (k + 1))‖ ≤ Cu * h * ‖f‖)
    (A3 : ‖HΛ.toL2 (HΛ.d u) - HΛ.toL2 (HΛ.d (uh : HΛ (box e a b) (k + 1)))‖ ≤
      Cd * h * ‖f‖)
    (A5 : ‖f - rc1_dOp hab hN (k + 1) f‖ ^ 2 ≤ C1 * h ^ 2 * I)
    (A6 : ∀ g : L2Form (box e a b) (k + 1), Summable (nTerm e a b g) →
      ‖g - rc1_dOp hab hN (k + 1) g‖ ^ 2 ≤ C2 * h ^ 2 * Nsq e a b g)
    (A7 : ‖HΛ.toL2 (HΛ.d F)‖ ≤ c3 * S) :
    ‖σ - (σh : HΛ (box e a b) k)‖ + ‖u - (uh : HΛ (box e a b) (k + 1))‖ +
        ‖p - (ph : HΛ (box e a b) (k + 1))‖ ≤
      (Cσ + Cu + Cd + Real.sqrt C1 + Real.sqrt C2 * c3) * h * (‖f‖ + S) := by
  subst hF1
  have hp := p_eq_zero hab hs
  have hph := ph_eq_zero hsh
  have h0 : ‖p - (ph : HΛ (box e a b) (k + 1))‖ = 0 := by rw [hp, hph]; simp
  have g1 := rc1_graph_le (σ - (σh : HΛ (box e a b) k))
  have g2 := rc1_graph_le (u - (uh : HΛ (box e a b) (k + 1)))
  have m1 : HΛ.toL2 (σ - (σh : HΛ (box e a b) k)) =
      HΛ.toL2 σ - HΛ.toL2 (σh : HΛ (box e a b) k) := map_sub _ _ _
  have m2 : HΛ.toL2 (HΛ.d (σ - (σh : HΛ (box e a b) k))) =
      HΛ.toL2 (HΛ.d σ) - HΛ.toL2 (HΛ.d (σh : HΛ (box e a b) k)) := by
    have : HΛ.d (σ - (σh : HΛ (box e a b) k)) = HΛ.d σ - HΛ.d (σh : HΛ (box e a b) k) :=
      map_sub _ _ _
    rw [this]; exact map_sub _ _ _
  have m3 : HΛ.toL2 (u - (uh : HΛ (box e a b) (k + 1))) =
      HΛ.toL2 u - HΛ.toL2 (uh : HΛ (box e a b) (k + 1)) := map_sub _ _ _
  have m4 : HΛ.toL2 (HΛ.d (u - (uh : HΛ (box e a b) (k + 1)))) =
      HΛ.toL2 (HΛ.d u) - HΛ.toL2 (HΛ.d (uh : HΛ (box e a b) (k + 1))) := by
    have : HΛ.d (u - (uh : HΛ (box e a b) (k + 1))) =
        HΛ.d u - HΛ.d (uh : HΛ (box e a b) (k + 1)) := map_sub _ _ _
    rw [this]; exact map_sub _ _ _
  rw [m1, m2] at g1
  rw [m3, m4] at g2
  have hd := rc1_dsigma_error_le e hab hN (HΛ.toL2 F) hs hsh
  obtain ⟨hsum, hNsq⟩ := summable_nTerm_coexact_and_le hab F hs
  have X : ‖HΛ.toL2 F - rc1_dOp hab hN (k + 1) (HΛ.toL2 F)‖ ≤ Real.sqrt C1 * (h * S) := by
    refine rc1_le_mul_sqrt_of_sq_le (norm_nonneg _) hC1 (by positivity) (A5.trans ?_)
    have := mul_le_mul_of_nonneg_left hIS (mul_nonneg hC1 (sq_nonneg h))
    calc _ ≤ C1 * h ^ 2 * S ^ 2 := this
      _ = _ := by ring
  have hdF : Nsq e a b (HΛ.toL2 F - HΛ.toL2 (HΛ.d σ)) ≤ (c3 * S) ^ 2 :=
    hNsq.trans (pow_le_pow_left₀ (norm_nonneg _) A7 2)
  have Y : ‖(HΛ.toL2 F - HΛ.toL2 (HΛ.d σ)) -
      rc1_dOp hab hN (k + 1) (HΛ.toL2 F - HΛ.toL2 (HΛ.d σ))‖ ≤
        Real.sqrt C2 * (h * (c3 * S)) := by
    refine rc1_le_mul_sqrt_of_sq_le (norm_nonneg _) hC2 (by positivity) ((A6 _ hsum).trans ?_)
    have := mul_le_mul_of_nonneg_left hdF (mul_nonneg hC2 (sq_nonneg h))
    calc _ ≤ C2 * h ^ 2 * (c3 * S) ^ 2 := this
      _ = _ := by ring
  have n1 : 0 ≤ (Cσ + Cu + Cd) * h * S := by positivity
  have n2 : 0 ≤ (Real.sqrt C1 + Real.sqrt C2 * c3) * h * ‖HΛ.toL2 F‖ := by positivity
  have hK : (Cσ + Cu + Cd + Real.sqrt C1 + Real.sqrt C2 * c3) * h * (‖HΛ.toL2 F‖ + S) =
      (Cσ + Cu + Cd) * h * S + (Real.sqrt C1 + Real.sqrt C2 * c3) * h * ‖HΛ.toL2 F‖ +
        Cσ * h * ‖HΛ.toL2 F‖ + Cu * h * ‖HΛ.toL2 F‖ + Cd * h * ‖HΛ.toL2 F‖ +
        Real.sqrt C1 * (h * S) + Real.sqrt C2 * (h * (c3 * S)) := by ring
  rw [h0, hK]
  linarith [n1, n2]

set_option maxHeartbeats 400000 in
/-- **`O(h)` convergence for `C¹` loads with no boundary condition.** -/
theorem box_tensor_rate_C1 (hab : ∀ i, a i < b i) (k : ℕ) :
    ∃ C : ℝ, ∀ (N : Fin n → ℕ) (hN : ∀ i, 0 < N i) (h : ℝ)
      (_ : ∀ i, Ref.meshH (a i) (b i) (N i) ≤ h)
      (φ : E → E [⋀^Fin (k + 1)]→L[ℝ] ℝ) (hφ : ContDiff ℝ 1 φ)
      (σ : HΛ (box e a b) k) (u p : HΛ (box e a b) (k + 1))
      (_ : ((deRhamComplex (isOpen_box e a b)).segment k).IsSolution
        ((memLp_of_continuous_box e a b (Covector.ofAlt.continuous.comp hφ.continuous)).toLp _)
        σ u p)
      (σh : (subcomplex e hab hN).carrier k) (uh ph : (subcomplex e hab hN).carrier (k + 1))
      (_ : ((subcomplex e hab hN).segment k).toShort.IsSolution
        ((memLp_of_continuous_box e a b (Covector.ofAlt.continuous.comp hφ.continuous)).toLp _)
        σh uh ph),
      ‖σ - σh‖ + ‖u - uh‖ + ‖p - ph‖ ≤
        C * h * (‖(memLp_of_continuous_box e a b
            (Covector.ofAlt.continuous.comp hφ.continuous)).toLp _‖ +
          ∑ i, Real.sqrt (∫ x in box e a b, ‖Covector.ofAlt (fderiv ℝ φ x (e i))‖ ^ 2)) := by
  refine ⟨rc1_scale n (Classical.choose (exists_sigma_error_le (e := e) hab k) +
    Classical.choose (exists_u_error_le (e := e) hab k) +
    Classical.choose (exists_du_error_le (e := e) hab k) +
    Real.sqrt (Classical.choose (Tensor.exists_approx_C1_form n (k + 1))) +
    Real.sqrt (Classical.choose (exists_approx_series n (k + 1))) *
      Classical.choose (rc1_exists_hΛ_of_C1 e a b k)), fun N hN h hh φ hφ => ?_⟩
  obtain ⟨F, hF1, hF2⟩ := (Classical.choose_spec (rc1_exists_hΛ_of_C1 e a b k)).2 φ hφ
  obtain ⟨h', hh0, hhm, hsc⟩ := rc1_exists_h' hab hN h hh
  intro σ u p hs σh uh ph hsh
  have hcore := rc1_core e hab hN F _ hF1 hs hsh h' _ _ _ _ _ _ _ _
    hh0 (Classical.choose_spec (exists_sigma_error_le (e := e) hab k)).1
    (Classical.choose_spec (exists_u_error_le (e := e) hab k)).1
    (Classical.choose_spec (exists_du_error_le (e := e) hab k)).1
    (Classical.choose_spec (Tensor.exists_approx_C1_form n (k + 1))).1
    (Classical.choose_spec (exists_approx_series n (k + 1))).1
    (Classical.choose_spec (rc1_exists_hΛ_of_C1 e a b k)).1
    (Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _)
    (rc1_sum_le_sq_sum_sqrt _ fun i => integral_nonneg fun x => sq_nonneg _)
    ((Classical.choose_spec (exists_sigma_error_le (e := e) hab k)).2 N hN h' hhm _ σ u p hs
      σh uh ph hsh)
    ((Classical.choose_spec (exists_u_error_le (e := e) hab k)).2 N hN h' hhm _ σ u p hs
      σh uh ph hsh)
    ((Classical.choose_spec (exists_du_error_le (e := e) hab k)).2 N hN h' hhm _ σ u p hs
      σh uh ph hsh)
    ((Classical.choose_spec (Tensor.exists_approx_C1_form n (k + 1))).2 e a b N hab hN h' hhm φ hφ)
    (fun g hg => (Classical.choose_spec (exists_approx_series n (k + 1))).2 e a b N hab hN h'
      hhm g hg) hF2
  exact hcore.trans (le_of_eq (hsc _ _))

end Fourier

end FEEC
