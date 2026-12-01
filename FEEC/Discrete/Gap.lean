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
  set p := Z.starProjection x with hp
  set y := x - p with hy
  have hpZ : p ∈ Z := Submodule.starProjection_apply_mem Z x
  have hyZ : y ∈ Zᗮ := Submodule.sub_starProjection_mem_orthogonal x
  have hxy : x - y = p := by rw [hy]; abel
  have hπx : π x = x := hid x hx
  have hπ : π (x - y) = x - π y := by rw [map_sub, hπx]
  have hwZ : x - π y ∈ Z := by rw [← hπ, hxy]; exact hZ p hpZ
  have hwV : x - π y ∈ Vh := by rw [← hπ]; exact hmem _
  have h1 : ⟪x, x - π y⟫ = 0 := hperp _ hwZ hwV
  have h2 : ⟪y, x - π y⟫ = 0 := by
    rw [real_inner_comm]; exact Submodule.inner_right_of_mem_orthogonal hwZ hyZ
  have h3 : ⟪p, x - π y⟫ = 0 := by
    have : p = x - y := hxy.symm
    rw [this, inner_sub_left, h1, h2]; simp
  have h4 : p - (x - π y) = π y - y := by rw [hy]; abel
  have h5 : ⟪p, p⟫ = ⟪p, π y - y⟫ := by
    rw [← h4, inner_sub_right, h3]; simp
  rcases eq_or_ne p 0 with h0 | h0
  · rw [h0]; simp
  · have hpos : 0 < ‖p‖ := norm_pos_iff.mpr h0
    have : ‖p‖ * ‖p‖ ≤ ‖p‖ * ‖π y - y‖ := by
      calc ‖p‖ * ‖p‖ = ⟪p, p⟫ := (real_inner_self_eq_norm_mul_norm p).symm
        _ = ⟪p, π y - y⟫ := h5
        _ ≤ ‖p‖ * ‖π y - y‖ := real_inner_le_norm _ _
    exact le_of_mul_le_mul_left this hpos

end FEEC
