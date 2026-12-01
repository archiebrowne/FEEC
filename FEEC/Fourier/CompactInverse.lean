import FEEC.Fourier.SolutionOperator

/-! # Compactness of the inverse of the Hodge Laplacian on a box -/

namespace FEEC.Fourier

open Tensor ShortHilbertComplex MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {n : ℕ}
  (e : OrthonormalBasis (Fin n) ℝ E) {a b : Fin n → ℝ}

/-- The Fourier energy of the middle solution is bounded for every square-integrable load. -/
theorem boxInverse_energy (hab : ∀ i, a i < b i) (k : ℕ) (f : L2Form (box e a b) (k + 1)) :
    Summable (nTerm e a b (boxInverse e hab k f)) ∧
    Nsq e a b (boxInverse e hab k f) ≤ (‖boxInverse e hab k‖ ^ 2 + 1) * ‖f‖ ^ 2 := by
  let K := boxInverse e hab k
  let term (w : L2Form (box e a b) (k + 1)) (m : Fin n → ℕ) :=
    normProd a b m * ‖coef e a b w m‖ ^ 2
  have hpoint (m) : nTerm e a b (K f) m ≤ term (K f) m + term f m := by
    have hm := congrArg norm (boxInverse_multiplier e hab k f m)
    change ‖(‖xi e a b m‖ ^ 2) • coef e a b (K f) m‖ = _ at hm
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)] at hm
    unfold nTerm term
    rw [← mul_add, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (normProd_pos hab m).le
    nlinarith [congrArg (· * ‖coef e a b (K f) m‖) hm,
      sq_nonneg (‖coef e a b f m‖ - ‖coef e a b (K f) m‖)]
  have hu : HasSum (term (K f)) (‖K f‖ ^ 2) := hasSum_norm_sq_coef hab _
  have hf : HasSum (term f) (‖f‖ ^ 2) := hasSum_norm_sq_coef hab _
  have hs := Summable.of_nonneg_of_le (g := nTerm e a b (K f))
    (fun m ↦ mul_nonneg (mul_nonneg (normProd_pos hab m).le (sq_nonneg _)) (sq_nonneg _))
    hpoint (hu.add hf).summable
  refine ⟨hs, ?_⟩
  calc
    Nsq e a b (K f) ≤ ‖K f‖ ^ 2 + ‖f‖ ^ 2 := hasSum_le hpoint hs.hasSum (hu.add hf)
    _ ≤ (‖K‖ * ‖f‖) ^ 2 + ‖f‖ ^ 2 := by gcongr; exact K.le_opNorm f
    _ = _ := by dsimp only [K]; ring

/-- The ambient tensor projection has finite-dimensional image and is compact. -/
theorem isCompactOperator_tensorProjection (hab : ∀ i, a i < b i) {N : Fin n → ℕ}
    (hN : ∀ i, 0 < N i) (j : ℕ) :
    IsCompactOperator ((deRhamComplex (isOpen_box e a b)).dualOp
      (shapeH (e := e) hab hN) (dualL (e := e) hab hN) (fun k ↦ ((k.factorial : ℝ))⁻¹) j) := by
  let I := compactOperator (RingHom.id ℝ) (L2Form (box e a b) j) (L2Form (box e a b) j)
  change _ ∈ I
  apply I.smul_mem
  apply I.sum_mem
  intro t _
  let z := (deRhamComplex (isOpen_box e a b)).ι j (shapeH (e := e) hab hN j t)
  let F := innerSL ℝ (dualL (e := e) hab hN j t)
  exact (isCompactOperator_of_locallyCompactSpace_dom F).continuous_comp
    (g := fun s : ℝ ↦ s • z) (continuous_id.smul continuous_const)

/-- Compactness in the ambient operator norm, obtained by projecting the continuous solution. -/
theorem isCompactOperator_boxInverse (hab : ∀ i, a i < b i) (k : ℕ) :
    IsCompactOperator (boxInverse e hab k) := by
  let K := boxInverse e hab k
  obtain ⟨A, hA, happrox⟩ := exists_approx_series n (k + 1)
  let B := Real.sqrt (A * (‖K‖ ^ 2 + 1)) + 1
  have hB : 0 < B := by dsimp [B]; positivity
  apply isClosed_setOfPred_isCompactOperator.closure_subset
  refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
  let h := ε / (2 * B)
  have hh : 0 < h := div_pos hε (by positivity)
  choose M hM using fun i : Fin n ↦ exists_nat_gt ((b i - a i) / h)
  let N (i : Fin n) := M i + 1
  have hN (i) : 0 < N i := Nat.succ_pos _
  have hmesh (i) : Ref.meshH (a i) (b i) (N i) ≤ h := by
    have hi := (div_lt_iff₀ hh).mp (hM i)
    unfold Ref.meshH
    rw [div_le_iff₀ (by exact_mod_cast hN i)]
    dsimp [N]
    push_cast
    nlinarith
  let P := (deRhamComplex (isOpen_box e a b)).dualOp (shapeH (e := e) hab hN)
    (dualL (e := e) hab hN) (fun j ↦ ((j.factorial : ℝ))⁻¹) (k + 1)
  refine ⟨P.comp K, (isCompactOperator_tensorProjection e hab hN _).comp_clm K, ?_⟩
  rw [dist_eq_norm]
  have hnorm : ‖K - P.comp K‖ ≤ B * h := by
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hB.le hh.le)
    intro f
    obtain ⟨hs, he⟩ := boxInverse_energy e hab k f
    have h1 := happrox e a b N hab hN h hmesh (K f) hs
    change ‖K f - P (K f)‖ ≤ B * h * ‖f‖
    apply le_of_sq_le_sq _ (by positivity)
    calc
      _ ≤ A * h ^ 2 * Nsq e a b (K f) := h1
      _ ≤ A * h ^ 2 * ((‖K‖ ^ 2 + 1) * ‖f‖ ^ 2) :=
        mul_le_mul_of_nonneg_left he (by positivity)
      _ ≤ (B * h * ‖f‖) ^ 2 := by
        have hsqrt := Real.sq_sqrt (mul_nonneg hA (by positivity : 0 ≤ ‖K‖ ^ 2 + 1))
        have hle : A * (‖K‖ ^ 2 + 1) ≤ B ^ 2 := by
          dsimp only [B]; nlinarith [Real.sqrt_nonneg (A * (‖K‖ ^ 2 + 1))]
        calc
          _ = (A * (‖K‖ ^ 2 + 1)) * (h ^ 2 * ‖f‖ ^ 2) := by ring
          _ ≤ B ^ 2 * (h ^ 2 * ‖f‖ ^ 2) := mul_le_mul_of_nonneg_right hle (by positivity)
          _ = _ := by ring
  have hhB : B * h = ε / 2 := by dsimp only [h]; field_simp [hB.ne']
  exact hnorm.trans_lt (by rw [hhB]; linarith)

end FEEC.Fourier
