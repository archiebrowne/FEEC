/-
Integration by parts on a box against a sine factor.
-/
import FEEC.Fourier.TrigDensity

namespace FEEC

namespace Fourier

open MeasureTheory

local notation "⟪" x ", " y "⟫" => inner ℝ x y

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {n : ℕ}

/-- **Integration by parts on a box** in direction `i` against a trigonometric product whose
`i`-th factor is a sine: no boundary condition on `G` is needed. -/
theorem integral_box_fderiv_mul_trigProd (e : OrthonormalBasis (Fin n) ℝ E) {a b : Fin n → ℝ}
    (hab : ∀ i, a i < b i) {G : E → ℝ} (hG : ContDiff ℝ 1 G) (s : Fin n → Bool) (i : Fin n)
    (hs : s i = false) (m : Fin n → ℕ) :
    ∫ x in box e a b, fderiv ℝ G x (e i) * trigProd e a b (Function.update s i true) m x =
      -(freq (a i) (b i) (m i) * ∫ x in box e a b, G x * trigProd e a b s m x) := by
  sorry

end Fourier

end FEEC
