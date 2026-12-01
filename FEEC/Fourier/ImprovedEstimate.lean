/-
Improved L² error estimates and operator-norm convergence of the Galerkin inverse on a box.
-/
import FEEC.Fourier.ImprovedSigma
import FEEC.Fourier.ImprovedDu

/-!
# Improved `L²` estimates on a box

For every `L²` load `f` of positive degree, the Galerkin errors satisfy
`‖σ − σh‖ + ‖d(u − uh)‖ + ‖u − uh‖ ≤ C h ‖f‖` in `L²`, with `C` independent of the grid.
Consequently `‖boxInverse − gridInverse‖ ≤ C h` (`Fourier.exists_norm_inverse_sub_le`).
See `docs/plan/09-norm-convergence.md` for the argument.
-/

namespace FEEC

namespace Fourier

open MeasureTheory Tensor

local notation "⟪" x ", " y "⟫" => inner ℝ x y

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {n : ℕ}
  (e : OrthonormalBasis (Fin n) ℝ E) {a b : Fin n → ℝ}

/-- **Improved `L²` estimate for `u`.** -/
theorem exists_u_error_le (hab : ∀ i, a i < b i) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (N : Fin n → ℕ) (hN : ∀ i, 0 < N i) (h : ℝ)
      (_ : ∀ i, Ref.meshH (a i) (b i) (N i) ≤ h) (f : L2Form (box e a b) (k + 1))
      (σ : HΛ (box e a b) k) (u p : HΛ (box e a b) (k + 1))
      (_ : ((deRhamComplex (isOpen_box e a b)).segment k).IsSolution f σ u p)
      (σh : (subcomplex e hab hN).carrier k) (uh ph : (subcomplex e hab hN).carrier (k + 1))
      (_ : ((subcomplex e hab hN).segment k).toShort.IsSolution f σh uh ph),
      ‖HΛ.toL2 u - HΛ.toL2 (uh : HΛ (box e a b) (k + 1))‖ ≤ C * h * ‖f‖ := by
  sorry

/-- **Operator-norm convergence of the Galerkin inverse**, with rate `h`. -/
theorem exists_norm_inverse_sub_le (hab : ∀ i, a i < b i) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (N : Fin n → ℕ) (hN : ∀ i, 0 < N i) (h : ℝ)
      (_ : ∀ i, Ref.meshH (a i) (b i) (N i) ≤ h),
      ‖boxInverse e hab k - gridInverse e hab hN k‖ ≤ C * h := by
  sorry

end Fourier

end FEEC
