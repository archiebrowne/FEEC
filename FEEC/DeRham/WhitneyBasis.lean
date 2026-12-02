/-
Whitney forms are a basis of the trimmed linear forms; unisolvence of the face degrees of
freedom.
-/
import FEEC.DeRham.WhitneyDOF
import FEEC.DeRham.Dimension

/-!
# Unisolvence of Whitney forms

For a simplex given by an affine basis `b` of an `n`-dimensional space:

* `Simplex.span_whitney`: the Whitney forms of the `k`-faces span `𝓟₁⁻Λᵏ`.
* `Simplex.eq_sum_whitney`: **interpolation formula** — every `ω ∈ 𝓟₁⁻Λᵏ` is
  `∑_σ (ℓ_σ ω / k!) φ_σ`, where `ℓ_σ ω` evaluates `ω` at the first vertex of `σ` on the edge
  vectors of `σ`.
* `Simplex.eq_zero_of_dof_eq_zero`: **unisolvence** — a form in `𝓟₁⁻Λᵏ` whose face degrees of
  freedom vanish is zero.
* `Simplex.apply_face_eq`: the trace of a form in `𝓟₁⁻Λᵏ` on a `k`-face is constant.
-/

namespace FEEC

namespace Simplex

open Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} (b : AffineBasis (Fin (n + 1)) ℝ E)

/-- The face degree of freedom: evaluation at the first vertex on the edge vectors. -/
noncomputable def dof (k : ℕ) (σ : Fin (k + 1) → Fin (n + 1))
    (ω : E → E [⋀^Fin k]→L[ℝ] ℝ) : ℝ :=
  ω (b (σ 0)) (fun l => b (σ l.succ) - b (σ 0))

/-- **Whitney forms span `𝓟₁⁻Λᵏ`.** -/
theorem span_whitney (k : ℕ) :
    Submodule.span ℝ (Set.range fun τ : {τ : Fin (k + 1) → Fin (n + 1) // StrictMono τ} =>
      whitney b k τ.1) = polyFormsMinus E 0 k := by
  sorry

/-- **Interpolation formula.** -/
theorem eq_sum_whitney {k : ℕ} {ω : E → E [⋀^Fin k]→L[ℝ] ℝ}
    (hω : ω ∈ polyFormsMinus E 0 k) :
    ω = ∑ σ : {σ : Fin (k + 1) → Fin (n + 1) // StrictMono σ},
      (dof b k σ.1 ω / (k.factorial : ℝ)) • whitney b k σ.1 := by
  sorry

/-- **Unisolvence of the face degrees of freedom.** -/
theorem eq_zero_of_dof_eq_zero {k : ℕ} {ω : E → E [⋀^Fin k]→L[ℝ] ℝ}
    (hω : ω ∈ polyFormsMinus E 0 k)
    (h : ∀ σ : Fin (k + 1) → Fin (n + 1), StrictMono σ → dof b k σ ω = 0) : ω = 0 := by
  sorry

/-- Traces of trimmed linear forms on `k`-faces are constant. -/
theorem apply_face_eq {k : ℕ} {ω : E → E [⋀^Fin k]→L[ℝ] ℝ}
    (hω : ω ∈ polyFormsMinus E 0 k) {σ : Fin (k + 1) → Fin (n + 1)} (hσ : StrictMono σ)
    {x : E} (hx : ∀ i, i ∉ Set.range σ → b.coord i x = 0) :
    ω x (fun l => b (σ l.succ) - b (σ 0)) = dof b k σ ω := by
  sorry

end Simplex

end FEEC
