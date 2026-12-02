/-
Dimension bounds for constant and trimmed linear polynomial forms.
-/
import FEEC.DeRham.BasisCovector
import FEEC.DeRham.Polynomial

/-!
# Dimension of `𝓟₁⁻Λᵏ`

* `finrank_alt_le`: alternating `k`-forms on an `n`-dimensional space have dimension at most
  `C(n, k)` (they are determined by their values on increasing tuples of basis vectors).
* `finrank_homogeneousForms_zero_le`: homogeneous forms of degree `0` are constant.
* `finrank_polyFormsMinus_zero_le`: `dim 𝓟₁⁻Λᵏ ≤ C(n, k) + C(n, k+1) = C(n+1, k+1)`.
-/

namespace FEEC

open Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {k : ℕ}

theorem finrank_alt_le (k : ℕ) :
    finrank ℝ (E [⋀^Fin k]→L[ℝ] ℝ) ≤ (finrank ℝ E).choose k := by
  sorry

theorem eq_const_of_mem_homogeneousForms_zero {ω : E → E [⋀^Fin k]→L[ℝ] ℝ}
    (hω : ω ∈ homogeneousForms E 0 k) : ω = fun _ => ω 0 := by
  sorry

instance finiteDimensional_homogeneousForms_zero (k : ℕ) :
    FiniteDimensional ℝ (homogeneousForms E 0 k) := by
  sorry

instance finiteDimensional_polyFormsMinus_zero (k : ℕ) :
    FiniteDimensional ℝ (polyFormsMinus E 0 k) := by
  sorry

theorem finrank_homogeneousForms_zero_le (k : ℕ) :
    finrank ℝ (homogeneousForms E 0 k) ≤ (finrank ℝ E).choose k := by
  sorry

/-- **`dim 𝓟₁⁻Λᵏ ≤ C(n+1, k+1)`.** -/
theorem finrank_polyFormsMinus_zero_le (k : ℕ) :
    finrank ℝ (polyFormsMinus E 0 k) ≤ (finrank ℝ E + 1).choose (k + 1) := by
  sorry

end FEEC
