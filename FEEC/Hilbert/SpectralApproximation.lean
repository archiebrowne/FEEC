import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! # Eigenvalue detection from the residual of a finite-rank symmetric operator -/

namespace FEEC

open Module.End

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A residual smaller than `ε * ‖v‖` detects an actual eigenvalue within `ε`. -/
theorem exists_eigenvalue_near_of_residual (T : V →ₗ[ℝ] V) (hT : T.IsSymmetric)
    [FiniteDimensional ℝ (LinearMap.range T)] {μ ε : ℝ} (hε : 0 < ε) (v : V)
    (hv : ‖T v - μ • v‖ < ε * ‖v‖) :
    ∃ ν : ℝ, HasEigenvalue T ν ∧ |ν - μ| < ε := by
  classical
  let W := LinearMap.range T ⊔ Submodule.span ℝ ({v} : Set V)
  have hvW : v ∈ W := (le_sup_right : Submodule.span ℝ ({v} : Set V) ≤ W) (Submodule.subset_span (Set.mem_singleton v))
  let w : W := ⟨v, hvW⟩
  let A := T.restrict (p := W) (fun x _ ↦ (le_sup_left : LinearMap.range T ≤ W) (LinearMap.mem_range_self T x))
  have hA : A.IsSymmetric := fun x y ↦ hT x y
  let B := hA.eigenvectorBasis rfl
  let ν := hA.eigenvalues rfl
  have heig (i) : T ((B i : W) : V) = ν i • ((B i : W) : V) :=
    congrArg Subtype.val (hA.apply_eigenvectorBasis rfl i)
  by_contra! h
  have hgap (i) : ε ≤ |ν i - μ| := by
    apply h
    exact hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.mpr (heig i),
      fun hi ↦ (B.orthonormal.ne_zero i) (Subtype.ext hi)⟩
  have hc (i) : inner ℝ (B i) (A w - μ • w) = (ν i - μ) * inner ℝ (B i) w := by
    rw [inner_sub_right, ← hA, hA.apply_eigenvectorBasis rfl, real_inner_smul_left,
      real_inner_smul_right, sub_mul]
    rfl
  have hs : ε ^ 2 * ‖w‖ ^ 2 ≤ ‖A w - μ • w‖ ^ 2 := by
    rw [← B.sum_sq_inner_right w, ← B.sum_sq_inner_right (A w - μ • w), Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [hc, mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    simpa [sq_abs] using pow_le_pow_left₀ hε.le (hgap i) 2
  change ε ^ 2 * ‖v‖ ^ 2 ≤ ‖T v - μ • v‖ ^ 2 at hs
  nlinarith only [hs, mul_self_lt_mul_self (norm_nonneg _) hv]

end FEEC
