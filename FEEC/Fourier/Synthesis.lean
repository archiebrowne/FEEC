/-
Fourier synthesis of elements of HΛ on a box.
-/
import FEEC.Fourier.EigenDeriv
import FEEC.Fourier.Parseval

/-!
# Fourier synthesis in `HΛ`

An allowed coefficient family with `∑ N_m (1 + |ξ_m|²) ‖c_m‖² < ∞` is the coefficient family of
an element of `HΛ` (`Fourier.exists_HΛ_of_coef`): the partial sums of `synthH m (c m)` are
Cauchy in the graph norm.
-/

namespace FEEC

namespace Fourier

open MeasureTheory Tensor

local notation "⟪" x ", " y "⟫" => inner ℝ x y

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {n : ℕ}
  {e : OrthonormalBasis (Fin n) ℝ E} {a b : Fin n → ℝ} {j : ℕ}

theorem exists_HΛ_of_coef (hab : ∀ i, a i < b i) (c : (Fin n → ℕ) → Covector E j)
    (hc : ∀ m, allow e m (c m) = c m)
    (hs : Summable fun m => normProd a b m * (1 + ‖xi e a b m‖ ^ 2) * ‖c m‖ ^ 2) :
    ∃ r : HΛ (box e a b) j, ∀ m, coef e a b (HΛ.toL2 r) m = c m := by
  sorry

end Fourier

end FEEC
