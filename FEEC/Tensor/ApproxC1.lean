/-
Approximation by the tensor-product projection for C¹ functions and forms.
-/
import FEEC.Fourier.CosineH1

namespace FEEC

namespace Tensor

open MeasureTheory

local notation "⟪" x ", " y "⟫" => inner ℝ x y

/-- **Scalar approximation estimate for `C¹` functions** (no boundary condition). -/
theorem exists_approx_C1 (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] (e : OrthonormalBasis (Fin n) ℝ E)
      (a b : Fin n → ℝ) (N : Fin n → ℕ) (_ : ∀ i, a i < b i) (_ : ∀ i, 0 < N i) (h : ℝ)
      (_ : ∀ i, Ref.meshH (a i) (b i) (N i) ≤ h) (s : Fin n → Bool) (G : E → ℝ)
      (_ : ContDiff ℝ 1 G),
      ∫ x in box e a b, (G x - quasiP e a b N s G x) ^ 2 ≤
        C * h ^ 2 * ∑ i, ∫ x in box e a b, (fderiv ℝ G x (e i)) ^ 2 := by
  sorry

/-- **Approximation estimate for `C¹` forms** (no boundary condition). -/
theorem exists_approx_C1_form (n k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] (e : OrthonormalBasis (Fin n) ℝ E)
      (a b : Fin n → ℝ) (N : Fin n → ℕ) (hab : ∀ i, a i < b i) (hN : ∀ i, 0 < N i) (h : ℝ)
      (_ : ∀ i, Ref.meshH (a i) (b i) (N i) ≤ h)
      (g : E → E [⋀^Fin k]→L[ℝ] ℝ) (hg : ContDiff ℝ 1 g),
      ‖(memLp_of_continuous_box e a b (Covector.ofAlt.continuous.comp hg.continuous)).toLp _ -
          (deRhamComplex (isOpen_box e a b)).dualOp (shapeH (e := e) hab hN)
            (dualL (e := e) hab hN) (fun k => ((k.factorial : ℝ))⁻¹) k
            ((memLp_of_continuous_box e a b
              (Covector.ofAlt.continuous.comp hg.continuous)).toLp _)‖ ^ 2 ≤
        C * h ^ 2 * ∑ i, ∫ x in box e a b, ‖Covector.ofAlt (fderiv ℝ g x (e i))‖ ^ 2 := by
  sorry

end Tensor

end FEEC
