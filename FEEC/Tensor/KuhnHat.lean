/-
Hat functions of the Kuhn (Freudenthal) triangulation of a tensor grid.
-/
import FEEC.DeRham.WeakWhitney
import FEEC.Tensor.BoxIntegral
import FEEC.Tensor.Ref1D

/-!
# Kuhn hat functions

The Kuhn triangulation splits each cell of the tensor grid of a box into `n!` simplices, one for
each ordering of the coordinates. In grid units `tᵢ = (⟪eᵢ, x⟫ − aᵢ)/hᵢ`, the hat function of
the node `z` is

`λ_z = max(0, 1 − max⁺ᵢ (tᵢ − zᵢ) − max⁺ᵢ (zᵢ − tᵢ))`, where `max⁺ v = max(0, maxᵢ vᵢ)`.

It is the continuous piecewise-linear function on the Kuhn triangulation with value `δ_{zz'}`
at the node `z'`. It is Lipschitz and affine near every point off the hyperplanes
`tᵢ ∈ ℤ` and `tᵢ − tⱼ ∈ ℤ`. The hats of the grid nodes sum to `1` on the box.
-/

namespace FEEC

namespace Tensor

open MeasureTheory

local notation "⟪" x ", " y "⟫" => inner ℝ x y

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {n : ℕ}

/-- `max(0, maxᵢ vᵢ)`. -/
noncomputable def posMax (v : Fin n → ℝ) : ℝ :=
  ((Finset.univ.sup fun i => (v i).toNNReal : NNReal) : ℝ)

/-- The grid coordinate `(⟪eᵢ, x⟫ − aᵢ)/hᵢ`. -/
noncomputable def gridCoord (e : OrthonormalBasis (Fin n) ℝ E) (a b : Fin n → ℝ)
    (N : Fin n → ℕ) (i : Fin n) (x : E) : ℝ :=
  Ref.coord (a i) (b i) (N i) ⟪e i, x⟫

/-- The nodes of the grid. -/
abbrev Node (N : Fin n → ℕ) : Type := (i : Fin n) → Fin (N i + 1)

/-- The Kuhn hat function of a node. -/
noncomputable def kuhnHat (e : OrthonormalBasis (Fin n) ℝ E) (a b : Fin n → ℝ)
    (N : Fin n → ℕ) (z : Node N) (x : E) : ℝ :=
  max 0 (1 - posMax (fun i => gridCoord e a b N i x - (z i : ℝ)) -
    posMax (fun i => (z i : ℝ) - gridCoord e a b N i x))

theorem isBounded_box (e : OrthonormalBasis (Fin n) ℝ E) (a b : Fin n → ℝ) :
    Bornology.IsBounded (box e a b) := by
  sorry

variable {e : OrthonormalBasis (Fin n) ℝ E} {a b : Fin n → ℝ} {N : Fin n → ℕ}

theorem kuhnHat_nonneg (z : Node N) (x : E) : 0 ≤ kuhnHat e a b N z x := le_max_left _ _

theorem isPiecewiseAffine_kuhnHat (hab : ∀ i, a i < b i) (hN : ∀ i, 0 < N i) (z : Node N) :
    IsPiecewiseAffine (kuhnHat e a b N z) := by
  sorry

/-- The value at a node. -/
theorem kuhnHat_node (z z' : Node N) (x : E) (hx : ∀ i, gridCoord e a b N i x = z' i) :
    kuhnHat e a b N z x = if z = z' then 1 else 0 := by
  sorry

/-- **Partition of unity** on the box. -/
theorem sum_kuhnHat (hab : ∀ i, a i < b i) (hN : ∀ i, 0 < N i) {x : E}
    (hx : x ∈ box e a b) : ∑ z : Node N, kuhnHat e a b N z x = 1 := by
  sorry

/-- The hats are jointly affine near almost every point of the box, so their gradients sum to
zero almost everywhere on the box. -/
theorem ae_sum_gradF_kuhnHat (hab : ∀ i, a i < b i) (hN : ∀ i, 0 < N i) :
    ∀ᵐ x ∂(volume.restrict (box e a b)), ∑ z : Node N, gradF (kuhnHat e a b N z) x = 0 := by
  sorry

end Tensor

end FEEC
