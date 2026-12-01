/-
A gap estimate between a discrete orthogonal complement and the continuous one.
-/
import Mathlib

/-!
# Gap lemma

Let `Z` be a closed subspace of a Hilbert space `V`, `Vh` a subspace and `π` a projection onto
`Vh` mapping `Z` into `Z`. If `x ∈ Vh` is orthogonal to `Z ∩ Vh`, then its component in `Z` is
controlled by the projection error of its component orthogonal to `Z`:
`‖P_Z x‖ ≤ ‖π y − y‖` with `y = x − P_Z x` (Arnold–Falk–Winther 2010, §3.4).
-/

namespace FEEC

local notation "⟪" x ", " y "⟫" => inner ℝ x y

/-- **Gap lemma.** -/
theorem norm_starProjection_le_of_perp {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (Z : Submodule ℝ V) [Z.HasOrthogonalProjection]
    (Vh : Submodule ℝ V) (π : V →L[ℝ] V) (hmem : ∀ v, π v ∈ Vh)
    (hid : ∀ v ∈ Vh, π v = v) (hZ : ∀ z ∈ Z, π z ∈ Z) {x : V} (hx : x ∈ Vh)
    (hperp : ∀ z ∈ Z, z ∈ Vh → ⟪x, z⟫ = 0) :
    ‖Z.starProjection x‖ ≤ ‖π (x - Z.starProjection x) - (x - Z.starProjection x)‖ := by
  sorry

end FEEC
