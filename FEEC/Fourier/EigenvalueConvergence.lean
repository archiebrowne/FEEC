import FEEC.Fourier.CompactInverse
import FEEC.Hilbert.SpectralApproximation

/-! # Approximation of positive Hodge eigenvalues by tensor grids -/

namespace FEEC.Fourier

open Tensor Filter Module.End
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {n : ℕ}
  (e : OrthonormalBasis (Fin n) ℝ E) {a b : Fin n → ℝ}

/-- Each neighborhood of a continuous inverse eigenvalue eventually contains a grid eigenvalue. -/
theorem eventually_gridInverse_eigenvalue_near (hab : ∀ i, a i < b i) (k : ℕ)
    (N : ℕ → Fin n → ℕ) (hN : ∀ j i, 0 < N j i) (h : ℕ → ℝ)
    (hmesh : ∀ j i, Ref.meshH (a i) (b i) (N j i) ≤ h j) (hh : Tendsto h atTop (𝓝 0))
    {μ : ℝ} (hμ : HasEigenvalue (boxInverse e hab k).toLinearMap μ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∃ ν : ℝ, HasEigenvalue (gridInverse e hab (hN j) k).toLinearMap ν ∧
      |ν - μ| < ε := by
  obtain ⟨v, hv, hv0⟩ := hμ.exists_hasEigenvector
  have he : boxInverse e hab k v = μ • v := mem_eigenspace_iff.mp hv
  have ht := gridInverse_tendsto_apply e hab k N hN h hmesh hh v
  rw [he] at ht
  filter_upwards [Metric.tendsto_nhds.mp ht _ (mul_pos hε (norm_pos_iff.mpr hv0))] with j hj
  apply exists_eigenvalue_near_of_residual _ (gridInverse_isSymmetric e hab (hN j) k) hε v
  change ‖gridInverse e hab (hN j) k v - μ • v‖ < ε * ‖v‖
  rw [dist_eq_norm] at hj
  exact hj

/-- Every positive Hodge eigenvalue is approximated on all sufficiently fine grids.
The eigenvalue convention is that the solution operator acts by the reciprocal. -/
theorem eventually_grid_hodge_eigenvalue_near (hab : ∀ i, a i < b i) (k : ℕ)
    (N : ℕ → Fin n → ℕ) (hN : ∀ j i, 0 < N j i) (h : ℕ → ℝ)
    (hmesh : ∀ j i, Ref.meshH (a i) (b i) (N j i) ≤ h j) (hh : Tendsto h atTop (𝓝 0))
    {lam : ℝ} (hlam : 0 < lam) (heig : HasEigenvalue (boxInverse e hab k).toLinearMap lam⁻¹)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∃ lh : ℝ, 0 < lh ∧
      HasEigenvalue (gridInverse e hab (hN j) k).toLinearMap lh⁻¹ ∧ |lh - lam| < ε := by
  have hpos : 0 < lam⁻¹ := inv_pos.mpr hlam
  have hi : ContinuousAt (fun x : ℝ ↦ x⁻¹) lam⁻¹ := continuousAt_inv₀ hpos.ne'
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.mp hi ε hε
  filter_upwards [eventually_gridInverse_eigenvalue_near e hab k N hN h hmesh hh heig
    (lt_min hδ hpos)] with j hj
  obtain ⟨ν, hν, hclose⟩ := hj
  have hp : 0 < ν := by linarith only [(abs_lt.mp (lt_min_iff.mp hclose).2).1]
  refine ⟨ν⁻¹, inv_pos.mpr hp, by simpa using hν, ?_⟩
  simpa [Real.dist_eq] using hnear (x := ν) (by simpa [Real.dist_eq] using (lt_min_iff.mp hclose).1)

end FEEC.Fourier
