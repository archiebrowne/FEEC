import FEEC.Fourier.Rate

/-!
# Convergence for a fixed `L²` load on a box

Uniform stability allows the rate for test forms to be extended to qualitative convergence
for arbitrary square-integrable loads. The bound is uniform over grids of sufficiently
small cell width for a given load and error tolerance.
-/

namespace FEEC.Fourier

open Filter MeasureTheory Tensor
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {n : ℕ}
  (e : OrthonormalBasis (Fin n) ℝ E) {a b : Fin n → ℝ}

set_option maxHeartbeats 600000 in
-- Elaborating the perturbation estimates requires reducing the dependent Galerkin subspaces.
/-- For any fixed `L²` load and positive tolerance, tensor grids with sufficiently small cell
widths give a mixed Galerkin solution within that tolerance in the sum of graph norms. -/
theorem box_tensor_error_lt_of_mesh_width_le (hab : ∀ i, a i < b i) (k : ℕ)
    {f : L2Form (box e a b) (k + 1)} {σ : HΛ (box e a b) k}
    {u p : HΛ (box e a b) (k + 1)}
    (hs : ((deRhamComplex (isOpen_box e a b)).segment k).IsSolution f σ u p)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (N : Fin n → ℕ) (hN : ∀ i, 0 < N i),
      (∀ i, Ref.meshH (a i) (b i) (N i) ≤ δ) →
      ∀ (σh : (subcomplex e hab hN).carrier k) (uh ph : (subcomplex e hab hN).carrier (k + 1)),
        ((subcomplex e hab hN).segment k).toShort.IsSolution f σh uh ph →
        ‖σ - σh‖ + ‖u - uh‖ + ‖p - ph‖ < ε := by
  obtain ⟨c, hc⟩ := exists_poincareConst e hab k
  obtain ⟨_, hGalerkin⟩ := box_tensor_galerkin e hab k
  obtain ⟨C, hRate⟩ := box_tensor_rate e hab k
  let K := stabilityConst c + stabilityConst (c * uniformConst n)
  have hK : 0 < K := add_pos (stabilityConst_pos _) (stabilityConst_pos _)
  have htol : 0 < ε / (2 * K) := div_pos hε (by positivity)
  have hdense : Dense (Set.range (testFormsToLp (box e a b) (k + 1))) :=
    denseRange_testFormsToLp (isOpen_box e a b)
  obtain ⟨_, ⟨φ, rfl⟩, hfg⟩ := hdense.exists_dist_lt f htol
  rw [dist_eq_norm] at hfg
  change ‖f - φ.2.toLp‖ < ε / (2 * K) at hfg
  have hperturb : K * ‖f - φ.2.toLp‖ < ε / 2 := by
    rw [lt_div_iff₀ (by positivity : 0 < 2 * K)] at hfg
    rw [mul_comm ‖f - φ.2.toLp‖, two_mul, add_mul] at hfg
    linarith only [hfg]
  obtain ⟨σφ, uφ, pφ, hsφ⟩ := ShortHilbertComplex.exists_isSolution hc φ.2.toLp
  have hcontinuous := (hs.sub hsφ).norm_le hc
  let A := ‖φ.2.toLp‖ + ∑ i, Real.sqrt
    (∫ x in box e a b, ‖Covector.ofAlt (fderiv ℝ φ.1 x (e i))‖ ^ 2)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  let R := max C 0 * A + 1
  have hR : 0 < R := by dsimp only [R]; positivity
  let δ := ε / (2 * R)
  have hδ : 0 < δ := div_pos hε (by positivity)
  refine ⟨δ, hδ, fun N hN hmesh σh uh ph hsh ↦ ?_⟩
  obtain ⟨σφh, uφh, pφh, hsφh, -, -⟩ := (hGalerkin N hN φ.2.toLp).1
  have hπ := norm_projection_le e hab hN
  have hch := ((projection e hab hN).segment k).hasPoincareConst hc (hπ k) (hπ (k + 1))
  have : CompleteSpace ((subcomplex e hab hN).segment k).carrier₀ :=
    inferInstanceAs (CompleteSpace ((subcomplex e hab hN).carrier k))
  have : CompleteSpace ((subcomplex e hab hN).segment k).carrier₁ :=
    inferInstanceAs (CompleteSpace ((subcomplex e hab hN).carrier (k + 1)))
  have hdiscrete :
      ‖(σφh : HΛ (box e a b) k) - σh‖ +
        ‖(uφh : HΛ (box e a b) (k + 1)) - uh‖ +
        ‖(pφh : HΛ (box e a b) (k + 1)) - ph‖ ≤
      stabilityConst (c * uniformConst n) * ‖f - φ.2.toLp‖ := by
    have hbound := (hsφh.sub hsh).norm_le hch
    rw [norm_sub_rev φ.2.toLp f] at hbound
    exact hbound
  have htest : ‖σφ - σφh‖ + ‖uφ - uφh‖ + ‖pφ - pφh‖ ≤ ε / 2 := by
    have hC : C * A ≤ R :=
      (mul_le_mul_of_nonneg_right (le_max_left C 0) hA).trans (le_add_of_nonneg_right zero_le_one)
    calc
      _ ≤ C * δ * A := hRate N hN δ hmesh φ.1 φ.2 σφ uφ pφ hsφ σφh uφh pφh hsφh
      _ = (C * A) * δ := by ring
      _ ≤ R * δ := mul_le_mul_of_nonneg_right hC hδ.le
      _ = ε / 2 := by dsimp only [δ]; field_simp [ne_of_gt hR]
  have hσ := dist_triangle4 σ σφ (σφh : HΛ (box e a b) k) (σh : HΛ (box e a b) k)
  have hu := dist_triangle4 u uφ (uφh : HΛ (box e a b) (k + 1)) (uh : HΛ (box e a b) (k + 1))
  have hp := dist_triangle4 p pφ (pφh : HΛ (box e a b) (k + 1)) (ph : HΛ (box e a b) (k + 1))
  simp only [dist_eq_norm] at hσ hu hp
  simp only [K, add_mul] at hperturb
  linarith only [hσ, hu, hp, hcontinuous, hdiscrete, htest, hperturb]

/-- For every fixed `L²` load, the mixed Galerkin solutions on tensor grids converge
in the sum of graph norms as the cell widths tend to zero. -/
theorem box_tensor_converges (hab : ∀ i, a i < b i) (k : ℕ)
    {f : L2Form (box e a b) (k + 1)} {σ : HΛ (box e a b) k}
    {u p : HΛ (box e a b) (k + 1)}
    (hs : ((deRhamComplex (isOpen_box e a b)).segment k).IsSolution f σ u p)
    (N : ℕ → Fin n → ℕ) (hN : ∀ j i, 0 < N j i) (h : ℕ → ℝ)
    (hmesh : ∀ j i, Ref.meshH (a i) (b i) (N j i) ≤ h j)
    (hh : Tendsto h atTop (𝓝 0))
    (σh : ∀ j, (subcomplex e hab (hN j)).carrier k)
    (uh ph : ∀ j, (subcomplex e hab (hN j)).carrier (k + 1))
    (hsh : ∀ j,
      ((subcomplex e hab (hN j)).segment k).toShort.IsSolution f (σh j) (uh j) (ph j)) :
    Tendsto (fun j ↦ ‖σ - σh j‖ + ‖u - uh j‖ + ‖p - ph j‖) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ, herror⟩ := box_tensor_error_lt_of_mesh_width_le e hab k hs hε
  filter_upwards [Metric.tendsto_nhds.mp hh δ hδ] with j hj
  have hj' : h j < δ := lt_of_le_of_lt (le_abs_self _) (by simpa [Real.dist_eq] using hj)
  have hbound := herror (N j) (hN j) (fun i ↦ (hmesh j i).trans hj'.le)
    (σh j) (uh j) (ph j) (hsh j)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  exact hbound

end FEEC.Fourier
