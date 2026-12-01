/-
Regularity statements valid for arbitrary square-integrable loads.
-/
import FEEC.Fourier.Regularity
import FEEC.Fourier.Synthesis

/-!
# Regularity for `L²` loads

* `Fourier.exists_regularity_L2`: for every `L²` load, `Nsq u + Nsq du ≤ C ‖f‖²`.
* `Fourier.Nsq_le_of_perp`: an element of `HΛ` orthogonal to `ker d` has
  `Nsq y ≤ ‖dy‖²`.
* `Fourier.exists_dual_of_perp`: for `z ⟂ ker d` there is `r` with `‖z‖² = ⟪dz, dr⟫` and
  `Nsq (dr) ≤ ‖z‖²`.
-/

namespace FEEC

namespace Fourier

open MeasureTheory Tensor

local notation "⟪" x ", " y "⟫" => inner ℝ x y

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {n : ℕ}
  {e : OrthonormalBasis (Fin n) ℝ E} {a b : Fin n → ℝ}

theorem exists_regularity_L2 (hab : ∀ i, a i < b i) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (f : L2Form (box e a b) (k + 1)) (σ : HΛ (box e a b) k) (u p : HΛ (box e a b) (k + 1)),
      ((deRhamComplex (isOpen_box e a b)).segment k).IsSolution f σ u p →
      Summable (nTerm e a b (HΛ.toL2 u)) ∧ Summable (nTerm e a b (HΛ.toL2 (HΛ.d u))) ∧
      Nsq e a b (HΛ.toL2 u) + Nsq e a b (HΛ.toL2 (HΛ.d u)) ≤ C * ‖f‖ ^ 2 := by
  sorry

theorem Nsq_le_of_perp (hab : ∀ i, a i < b i) {j : ℕ} {y : HΛ (box e a b) j}
    (hy : y ∈ (LinearMap.ker (HΛ.d : HΛ (box e a b) j →L[ℝ] HΛ (box e a b) (j + 1)).toLinearMap)ᗮ) :
    Summable (nTerm e a b (HΛ.toL2 y)) ∧
      Nsq e a b (HΛ.toL2 y) ≤ ‖HΛ.toL2 (HΛ.d y)‖ ^ 2 := by
  sorry

theorem exists_dual_of_perp (hab : ∀ i, a i < b i) {j : ℕ} {z : HΛ (box e a b) j}
    (hz : z ∈ (LinearMap.ker (HΛ.d : HΛ (box e a b) j →L[ℝ] HΛ (box e a b) (j + 1)).toLinearMap)ᗮ) :
    ∃ r : HΛ (box e a b) j,
      ‖HΛ.toL2 z‖ ^ 2 = ⟪HΛ.toL2 (HΛ.d z), HΛ.toL2 (HΛ.d r)⟫ ∧
      Summable (nTerm e a b (HΛ.toL2 (HΛ.d r))) ∧
      Nsq e a b (HΛ.toL2 (HΛ.d r)) ≤ ‖HΛ.toL2 z‖ ^ 2 := by
  sorry

end Fourier

end FEEC
