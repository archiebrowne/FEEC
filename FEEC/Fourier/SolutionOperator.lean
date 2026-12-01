import FEEC.Fourier.Convergence
import FEEC.Hilbert.SolutionOperator

/-! # Continuous and Galerkin solution operators on a box -/

namespace FEEC.Fourier

open Tensor ShortHilbertComplex Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {n : ℕ}
  (e : OrthonormalBasis (Fin n) ℝ E) {a b : Fin n → ℝ}

private theorem boxPoincare (hab : ∀ i, a i < b i) (k : ℕ) :
    ((deRhamComplex (isOpen_box e a b)).segment k).HasPoincareConst
      (exists_poincareConst e hab k).choose :=
  (exists_poincareConst e hab k).choose_spec

/-- Inverse of the Hodge Laplacian in positive degree on a box. -/
noncomputable def boxInverse (hab : ∀ i, a i < b i) (k : ℕ) :
    L2Form (box e a b) (k + 1) →L[ℝ] L2Form (box e a b) (k + 1) :=
  solutionOperator (boxPoincare e hab k)

private theorem gridPoincare (hab : ∀ i, a i < b i) {N : Fin n → ℕ} (hN : ∀ i, 0 < N i)
    (k : ℕ) : ((subcomplex e hab hN).segment k).toShort.HasPoincareConst
      ((exists_poincareConst e hab k).choose * uniformConst n) :=
  ((projection e hab hN).segment k).hasPoincareConst (boxPoincare e hab k)
    (norm_projection_le e hab hN k) (norm_projection_le e hab hN (k + 1))

local instance (hab : ∀ i, a i < b i) {N : Fin n → ℕ} (hN : ∀ i, 0 < N i) (k : ℕ) :
    CompleteSpace ((subcomplex e hab hN).segment k).carrier₀ :=
  inferInstanceAs (CompleteSpace ((subcomplex e hab hN).carrier k))

local instance (hab : ∀ i, a i < b i) {N : Fin n → ℕ} (hN : ∀ i, 0 < N i) (k : ℕ) :
    CompleteSpace ((subcomplex e hab hN).segment k).carrier₁ :=
  inferInstanceAs (CompleteSpace ((subcomplex e hab hN).carrier (k + 1)))

/-- Galerkin inverse acting on the same ambient space as the continuous inverse. -/
noncomputable def gridInverse (hab : ∀ i, a i < b i) {N : Fin n → ℕ} (hN : ∀ i, 0 < N i)
    (k : ℕ) : L2Form (box e a b) (k + 1) →L[ℝ] L2Form (box e a b) (k + 1) :=
  solutionOperator (gridPoincare e hab hN k)

theorem boxInverse_isSymmetric (hab : ∀ i, a i < b i) (k : ℕ) :
    (boxInverse e hab k).toLinearMap.IsSymmetric :=
  solutionOperator_isSymmetric (boxPoincare e hab k)

theorem gridInverse_isSymmetric (hab : ∀ i, a i < b i) {N : Fin n → ℕ}
    (hN : ∀ i, 0 < N i) (k : ℕ) : (gridInverse e hab hN k).toLinearMap.IsSymmetric := by
  unfold gridInverse
  apply solutionOperator_isSymmetric

/-- Each grid inverse has finite rank in the ambient space of square-integrable forms. -/
instance finiteDimensional_range_gridInverse (hab : ∀ i, a i < b i) {N : Fin n → ℕ}
    (hN : ∀ i, 0 < N i) (k : ℕ) :
    FiniteDimensional ℝ (LinearMap.range (gridInverse e hab hN k).toLinearMap) := by
  let W := Submodule.span ℝ
    (Set.range fun p : Idx N (k + 1) ↦ shapeLp e a b N p.1 (fun i ↦ (p.2 i : ℕ)))
  haveI : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  apply Submodule.finiteDimensional_of_le (S₂ := W)
  rintro _ ⟨f, rfl⟩
  obtain ⟨σ, u, p, hs⟩ := exists_isSolution (gridPoincare e hab hN k) f
  change solutionOperator (gridPoincare e hab hN k) f ∈ W
  rw [hs.solutionOperator_apply (gridPoincare e hab hN k)]
  exact (mem_subcomplex_iff e hab hN _ _).mp u.property

/-- Fourier multiplier equation for the inverse, including zero frequency. -/
theorem boxInverse_multiplier (hab : ∀ i, a i < b i) (k : ℕ)
    (f : L2Form (box e a b) (k + 1)) (m : Fin n → ℕ) :
    (‖xi e a b m‖ ^ 2) • coef e a b (boxInverse e hab k f) m = coef e a b f m := by
  obtain ⟨σ, u, p, hs⟩ := exists_isSolution (boxPoincare e hab k) f
  unfold boxInverse
  rw [hs.solutionOperator_apply (boxPoincare e hab k)]
  exact coef_u hab hs m

/-- Strong convergence of the ambient Galerkin inverse on arbitrary refining tensor grids. -/
theorem gridInverse_tendsto_apply (hab : ∀ i, a i < b i) (k : ℕ)
    (N : ℕ → Fin n → ℕ) (hN : ∀ j i, 0 < N j i) (h : ℕ → ℝ)
    (hmesh : ∀ j i, Ref.meshH (a i) (b i) (N j i) ≤ h j) (hh : Tendsto h atTop (𝓝 0))
    (f : L2Form (box e a b) (k + 1)) :
    Tendsto (fun j ↦ gridInverse e hab (hN j) k f) atTop (𝓝 (boxInverse e hab k f)) := by
  obtain ⟨σ, u, p, hs⟩ := exists_isSolution (boxPoincare e hab k) f
  obtain ⟨_, hG⟩ := box_tensor_galerkin e hab k
  choose σh uh ph hsol using fun j ↦ (hG (N j) (hN j) f).1
  have hlim := box_tensor_converges e hab k hs N hN h hmesh hh σh uh ph (fun j ↦ (hsol j).1)
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [Metric.tendsto_nhds.mp hlim ε hε] with j hj
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hj
  rw [dist_comm, dist_eq_norm]
  unfold boxInverse gridInverse
  rw [hs.solutionOperator_apply (boxPoincare e hab k),
    (hsol j).1.solutionOperator_apply (gridPoincare e hab (hN j) k)]
  let S := (deRhamComplex (isOpen_box e a b)).segment k
  change ‖S.ι₁ u - S.ι₁ (uh j)‖ < ε
  rw [← map_sub]
  refine (S.norm_ι₁_le _).trans_lt ?_
  linarith only [hj, norm_nonneg (σ - σh j), norm_nonneg (p - ph j)]

end FEEC.Fourier
