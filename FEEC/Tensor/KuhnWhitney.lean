/-
Global Whitney forms on the Kuhn triangulation of a box, as a subcomplex of the L² de Rham
complex.
-/
import FEEC.Tensor.KuhnHat
import FEEC.Discrete.Complex

/-!
# Whitney forms on the Kuhn triangulation

For a tuple `τ` of `k + 1` grid nodes, `kuhnH τ ∈ HΛᵏ(box)` is the class of `wForm` of the hats
`λ_{τ₀}, …, λ_{τ_k}`. This is the global Whitney form of `τ` up to the factor `k!`. It vanishes
unless the nodes span a simplex of the triangulation.

* `kuhnH_d`: `d (kuhnH τ) = (k + 1) ∑_z kuhnH (z, τ₀, …, τ_k)`, from the partition of unity.
* `kuhnSubcomplex`: the spans of the `kuhnH τ` form a finite-dimensional subcomplex of the `L²`
  de Rham complex of the box: the lowest-order Whitney elements on the Kuhn triangulation.
-/

namespace FEEC

namespace Tensor

open MeasureTheory

local notation "⟪" x ", " y "⟫" => inner ℝ x y

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {n : ℕ}
  (e : OrthonormalBasis (Fin n) ℝ E) {a b : Fin n → ℝ} {N : Fin n → ℕ}

/-- The global Whitney form of a tuple of nodes, as an element of `HΛᵏ`. -/
noncomputable def kuhnH (hab : ∀ i, a i < b i) (hN : ∀ i, 0 < N i) (k : ℕ)
    (τ : Fin (k + 1) → Node N) : HΛ (box e a b) k :=
  ⟨WithLp.toLp 2 ((memLp_wForm (Ω := box e a b) (isBounded_box e a b)
      (fun j => isPiecewiseAffine_kuhnHat (e := e) hab hN (τ j))).toLp _,
    ((k : ℝ) + 1) • (memLp_dForm (Ω := box e a b) (isBounded_box e a b)
      (fun j => isPiecewiseAffine_kuhnHat (e := e) hab hN (τ j))).toLp _),
    hasWeakExtDeriv_wForm (isOpen_box e a b) (isBounded_box e a b)
      (fun j => isPiecewiseAffine_kuhnHat (e := e) hab hN (τ j))⟩

/-- **The derivative of a global Whitney form.** -/
theorem kuhnH_d (hab : ∀ i, a i < b i) (hN : ∀ i, 0 < N i) (k : ℕ) (τ : Fin (k + 1) → Node N) :
    HΛ.d (kuhnH e hab hN k τ) =
      ((k : ℝ) + 1) • ∑ z : Node N, kuhnH e hab hN (k + 1) (Fin.cons z τ) := by
  sorry

/-- **The Whitney elements of the Kuhn triangulation form a subcomplex.** -/
noncomputable def kuhnSubcomplex (hab : ∀ i, a i < b i) (hN : ∀ i, 0 < N i) :
    (deRhamComplex (isOpen_box e a b)).Subcomplex where
  carrier k := Submodule.span ℝ (Set.range (kuhnH e hab hN k))
  map_d k u hu := by
    sorry

instance (hab : ∀ i, a i < b i) (hN : ∀ i, 0 < N i) (k : ℕ) :
    FiniteDimensional ℝ ((kuhnSubcomplex e hab hN).carrier k) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

end Tensor

end FEEC
