/-
The coexact part of a load in HΛ has Fourier H¹-seminorm controlled by its derivative.
-/
import FEEC.Fourier.RegularityL2

namespace FEEC

namespace Fourier

open MeasureTheory Tensor

local notation "⟪" x ", " y "⟫" => inner ℝ x y

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {n : ℕ}
  {e : OrthonormalBasis (Fin n) ℝ E} {a b : Fin n → ℝ}

/-- If the load lies in `HΛ`, the coexact part `f − dσ` of the solution has
`Nsq (f − dσ) ≤ ‖df‖²`. -/
theorem summable_nTerm_coexact_and_le (hab : ∀ i, a i < b i) {k : ℕ}
    (F : HΛ (box e a b) (k + 1)) {σ : HΛ (box e a b) k} {u p : HΛ (box e a b) (k + 1)}
    (hs : ((deRhamComplex (isOpen_box e a b)).segment k).IsSolution (HΛ.toL2 F) σ u p) :
    Summable (nTerm e a b (HΛ.toL2 F - HΛ.toL2 (HΛ.d σ))) ∧
      Nsq e a b (HΛ.toL2 F - HΛ.toL2 (HΛ.d σ)) ≤ ‖HΛ.toL2 (HΛ.d F)‖ ^ 2 := by
  sorry

end Fourier

end FEEC
