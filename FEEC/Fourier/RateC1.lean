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
  sorry

end Fourier

end FEEC
