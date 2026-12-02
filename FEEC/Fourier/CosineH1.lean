/-
Cosine series of C¹ functions on a box converge in H¹.
-/
import FEEC.Fourier.BoxIBP
import FEEC.Tensor.Approx

/-!
# Cosine series converge in `H¹`

For a `C¹` function `G` on `E`, the cosine expansion of `G` on the box converges in `L²(box)`,
and its termwise `i`-th derivative — the expansion of `∂ᵢ G` with a sine in direction `i` —
converges to `∂ᵢ G` in `L²(box)`. No boundary condition on `G` is needed.
-/

namespace FEEC

namespace Fourier

open MeasureTheory Tensor

local notation "⟪" x ", " y "⟫" => inner ℝ x y

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {n : ℕ}

/-- The all-cosine pattern. -/
def cosPat (n : ℕ) : Fin n → Bool := fun _ => false

/-- The cosine coefficient of `G`. -/
noncomputable def cosCoef (e : OrthonormalBasis (Fin n) ℝ E) (a b : Fin n → ℝ) (G : E → ℝ)
    (m : Fin n → ℕ) : ℝ :=
  (∫ x in box e a b, G x * trigProd e a b (cosPat n) m x) / normProd a b m

/-- The partial sum of the cosine series over a finite set of frequencies. -/
noncomputable def cosSum (e : OrthonormalBasis (Fin n) ℝ E) (a b : Fin n → ℝ) (G : E → ℝ)
    (M : Finset (Fin n → ℕ)) (x : E) : ℝ :=
  ∑ m ∈ M, cosCoef e a b G m * trigProd e a b (cosPat n) m x

theorem contDiff_cosSum (e : OrthonormalBasis (Fin n) ℝ E) (a b : Fin n → ℝ) (G : E → ℝ)
    (M : Finset (Fin n → ℕ)) : ContDiff ℝ 1 (cosSum e a b G M) := by
  sorry

theorem cosSum_mem_span (e : OrthonormalBasis (Fin n) ℝ E) (a b : Fin n → ℝ) (G : E → ℝ)
    (M : Finset (Fin n → ℕ)) :
    cosSum e a b G M ∈ Submodule.span ℝ
      (Set.range fun p : (Fin n → Bool) × (Fin n → ℕ) => trigProd e a b p.1 p.2) := by
  sorry

/-- **`L²` convergence of the cosine series.** -/
theorem tendsto_cosSum (e : OrthonormalBasis (Fin n) ℝ E) {a b : Fin n → ℝ}
    (hab : ∀ i, a i < b i) {G : E → ℝ} (hG : ContDiff ℝ 1 G) :
    Filter.Tendsto (fun M => ∫ x in box e a b, (G x - cosSum e a b G M x) ^ 2)
      Filter.atTop (nhds 0) := by
  sorry

/-- **`L²` convergence of the differentiated cosine series.** -/
theorem tendsto_fderiv_cosSum (e : OrthonormalBasis (Fin n) ℝ E) {a b : Fin n → ℝ}
    (hab : ∀ i, a i < b i) {G : E → ℝ} (hG : ContDiff ℝ 1 G) (i : Fin n) :
    Filter.Tendsto (fun M => ∫ x in box e a b,
        (fderiv ℝ G x (e i) - fderiv ℝ (cosSum e a b G M) x (e i)) ^ 2)
      Filter.atTop (nhds 0) := by
  sorry

end Fourier

end FEEC
