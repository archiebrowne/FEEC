/-
Spectral convergence of tensor-product FEEC for the Hodge Laplacian on a box.
-/
import FEEC.Fourier.ImprovedEstimate
import FEEC.Fourier.CompactInverse
import FEEC.Hilbert.MinMax

/-!
# Spectral convergence on a box

* `Fourier.exists_abs_minimax_sub_le`: the min–max values (eigenvalues of the inverse in
  decreasing order, with multiplicity) of the Galerkin inverse converge to those of the
  continuous inverse with rate `h`, uniformly in the index.
* `Fourier.no_spurious_modes`: every nonzero limit of eigenvalues of Galerkin inverses on
  refining grids is an eigenvalue of the continuous inverse.
-/

namespace FEEC

namespace Fourier

open MeasureTheory Tensor Filter Module.End
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {n : ℕ}
  (e : OrthonormalBasis (Fin n) ℝ E) {a b : Fin n → ℝ}

/-- **Eigenvalue convergence with multiplicity and rate.** -/
theorem exists_abs_minimax_sub_le (hab : ∀ i, a i < b i) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (N : Fin n → ℕ) (hN : ∀ i, 0 < N i) (h : ℝ)
      (_ : ∀ i, Ref.meshH (a i) (b i) (N i) ≤ h) (i : ℕ),
      |minimax (gridInverse e hab hN k) i - minimax (boxInverse e hab k) i| ≤ C * h := by
  obtain ⟨C, hC, hCb⟩ := exists_norm_inverse_sub_le e hab k
  refine ⟨C, hC, fun N hN h hh i => ?_⟩
  refine (abs_minimax_sub_le _ _ i).trans ?_
  rw [norm_sub_rev]
  exact hCb N hN h hh

/-- **No spurious modes.** -/
theorem no_spurious_modes (hab : ∀ i, a i < b i) (k : ℕ)
    (N : ℕ → Fin n → ℕ) (hN : ∀ j i, 0 < N j i) (h : ℕ → ℝ)
    (hmesh : ∀ j i, Ref.meshH (a i) (b i) (N j i) ≤ h j) (hh : Tendsto h atTop (𝓝 0))
    (ν : ℕ → ℝ) (hν : ∀ j, HasEigenvalue (gridInverse e hab (hN j) k).toLinearMap (ν j))
    {μ : ℝ} (hμ : Tendsto ν atTop (𝓝 μ)) (hμ0 : μ ≠ 0) :
    HasEigenvalue (boxInverse e hab k).toLinearMap μ := by
  obtain ⟨C, hC, hCb⟩ := exists_norm_inverse_sub_le e hab k
  have hnorm : Tendsto (fun j => ‖gridInverse e hab (hN j) k - boxInverse e hab k‖)
      atTop (𝓝 0) := by
    have : Tendsto (fun j => C * h j) atTop (𝓝 (C * 0)) := hh.const_mul C
    rw [mul_zero] at this
    refine squeeze_zero (f := fun j => ‖gridInverse e hab (hN j) k - boxInverse e hab k‖)
      (fun _ => ContinuousLinearMap.opNorm_nonneg _) (fun j => ?_) this
    have h1 := hCb (N j) (hN j) (h j) (hmesh j)
    have h2 : ‖gridInverse e hab (hN j) k - boxInverse e hab k‖
        = ‖boxInverse e hab k - gridInverse e hab (hN j) k‖ :=
      norm_sub_rev (gridInverse e hab (hN j) k) (boxInverse e hab k)
    exact h2.trans_le h1
  have hx : ∀ j, ∃ x, ‖x‖ = 1 ∧ gridInverse e hab (hN j) k x = ν j • x := by
    intro j
    obtain ⟨v, hv⟩ := (hν j).exists_hasEigenvector
    have hv0 : v ≠ 0 := hv.2
    have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
    refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    · have := hv.apply_eq_smul
      change gridInverse e hab (hN j) k v = ν j • v at this
      rw [map_smul, this, smul_comm]
  choose x hx1 hx2 using hx
  have hcpt := (isCompactOperator_boxInverse e hab k).isCompact_closure_image_closedBall 1
  obtain ⟨y, -, φ, hφ, hy⟩ := hcpt.tendsto_subseq
    (x := fun j => boxInverse e hab k (x j))
    (fun j => subset_closure ⟨x j, by simp [hx1 j], rfl⟩)
  -- μ • x (φ j) → y
  have hlim : Tendsto (fun j => μ • x (φ j)) atTop (𝓝 y) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hb : Tendsto (fun j => ‖gridInverse e hab (hN (φ j)) k - boxInverse e hab k‖
        + |μ - ν (φ j)| + ‖boxInverse e hab k (x (φ j)) - y‖) atTop (𝓝 (0 + 0 + 0)) := by
      refine ((hnorm.comp hφ.tendsto_atTop).add ?_).add ?_
      · have := (hμ.comp hφ.tendsto_atTop)
        have h2 : Tendsto (fun j => |μ - ν (φ j)|) atTop (𝓝 |μ - μ|) :=
          (tendsto_const_nhds.sub this).abs
        simpa using h2
      · have := (tendsto_iff_norm_sub_tendsto_zero.mp hy)
        simpa using this
    rw [add_zero, add_zero] at hb
    refine squeeze_zero (f := fun j => ‖μ • x (φ j) - y‖) (fun _ => norm_nonneg _)
      (fun j => ?_) hb
    have hxj := hx1 (φ j)
    have heq : μ • x (φ j) - y = ((gridInverse e hab (hN (φ j)) k - boxInverse e hab k)
        (x (φ j)) + (μ - ν (φ j)) • x (φ j)) + (boxInverse e hab k (x (φ j)) - y) := by
      have := hx2 (φ j)
      simp only [sub_apply, this, sub_smul]
      abel
    rw [heq]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) le_rfl)
    · calc _ ≤ ‖gridInverse e hab (hN (φ j)) k - boxInverse e hab k‖ * ‖x (φ j)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = _ := by rw [hxj, mul_one]
    · rw [norm_smul, hxj, mul_one, Real.norm_eq_abs]
  have hxl : Tendsto (fun j => x (φ j)) atTop (𝓝 (μ⁻¹ • y)) := by
    have := hlim.const_smul μ⁻¹
    simpa [smul_smul, inv_mul_cancel₀ hμ0] using this
  have hnx : ‖μ⁻¹ • y‖ = 1 := by
    have := (hxl.norm)
    simp only [hx1] at this
    exact tendsto_nhds_unique this tendsto_const_nhds |>.symm ▸ rfl
  have hKx : boxInverse e hab k (μ⁻¹ • y) = y := by
    have h1 := ((boxInverse e hab k).continuous.tendsto _).comp hxl
    exact tendsto_nhds_unique h1 hy
  have hyx : y = μ • (μ⁻¹ • y) := by rw [smul_smul, mul_inv_cancel₀ hμ0, one_smul]
  refine hasEigenvalue_of_hasEigenvector (x := μ⁻¹ • y) ⟨?_, ?_⟩
  · rw [mem_eigenspace_iff]
    change boxInverse e hab k (μ⁻¹ • y) = μ • (μ⁻¹ • y)
    rw [hKx]; exact hyx
  · intro h0
    rw [h0, norm_zero] at hnx
    exact zero_ne_one hnx

end Fourier

end FEEC
