/-
Whitney forms on a simplex.
-/
import FEEC.DeRham.BasisCovector
import FEEC.DeRham.Polynomial

/-!
# Whitney forms on a simplex

Let `b : AffineBasis (Fin (n + 1)) ℝ E` be the vertices of a simplex in a Euclidean space `E`.
The barycentric coordinates are `λᵢ = b.coord i` and `gᵢ` is the gradient of `λᵢ`. For a tuple
`τ : Fin (k + 1) → Fin (n + 1)` the **Whitney form** is

`φ_τ = k! ∑ⱼ (−1)ʲ λ_{τⱼ} g_{τ₀} ∧ ⋯ ĝ_{τⱼ} ⋯ ∧ g_{τₖ}`.

## Main results

* `Simplex.extDeriv_whitney`: `dφ_τ = (k+1)! g_{τ₀} ∧ ⋯ ∧ g_{τₖ}`.
* `Simplex.whitney_mem_polyFormsMinus`: `φ_τ ∈ 𝓟₁⁻Λᵏ`.
* `Simplex.whitney_apply_face`: **duality with the face degrees of freedom**. On the affine hull
  of the face `σ`, `φ_τ` evaluated on the edge vectors of `σ` is `k!` if `σ = τ` and `0`
  otherwise (strictly increasing `σ, τ`).
* `Simplex.linearIndependent_whitney`.
-/

namespace FEEC

namespace Simplex

local notation "⟪" x ", " y "⟫" => inner ℝ x y

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The exterior product `v₀♭ ∧ ⋯ ∧ v_{k−1}♭` of the covectors dual to a family of vectors. -/
noncomputable def wedgeVec : (k : ℕ) → (Fin k → E) → E [⋀^Fin k]→L[ℝ] ℝ
  | 0, _ => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (1 : ℝ)
  | k + 1, v => wedgeLeft (v 0) (wedgeVec k (Fin.tail v))

/-- `wedgeVec` evaluates to a Gram determinant. -/
theorem wedgeVec_apply {k : ℕ} (v w : Fin k → E) :
    wedgeVec k v w = (Matrix.of fun i j => ⟪v i, w j⟫).det := by
  sorry

theorem dxT_eq_wedgeVec {n k : ℕ} (e : OrthonormalBasis (Fin n) ℝ E) (T : Fin k → Fin n) :
    dxT e k T = wedgeVec k (fun l => e (T l)) := by
  sorry

variable {n : ℕ} (b : AffineBasis (Fin (n + 1)) ℝ E)

/-- The gradient of the `i`-th barycentric coordinate. -/
noncomputable def grad (i : Fin (n + 1)) : E :=
  (InnerProductSpace.toDual ℝ E).symm (LinearMap.toContinuousLinearMap (b.coord i).linear)

theorem inner_grad (i : Fin (n + 1)) (v : E) : ⟪grad b i, v⟫ = (b.coord i).linear v := by
  sorry

/-- The Whitney form of the tuple `τ`. -/
noncomputable def whitney (k : ℕ) (τ : Fin (k + 1) → Fin (n + 1)) :
    E → E [⋀^Fin k]→L[ℝ] ℝ :=
  fun x => (k.factorial : ℝ) • ∑ j : Fin (k + 1),
    ((-1 : ℝ) ^ (j : ℕ) * b.coord (τ j) x) • wedgeVec k (fun l => grad b (τ (j.succAbove l)))

theorem contDiff_whitney (k : ℕ) (τ : Fin (k + 1) → Fin (n + 1)) :
    ContDiff ℝ (⊤ : ℕ∞) (whitney b k τ) := by
  sorry

/-- **The exterior derivative of a Whitney form.** -/
theorem extDeriv_whitney (k : ℕ) (τ : Fin (k + 1) → Fin (n + 1)) (x : E) :
    extDeriv (whitney b k τ) x =
      (((k + 1).factorial : ℝ)) • wedgeVec (k + 1) (fun l => grad b (τ l)) := by
  sorry

/-- **Whitney forms are trimmed linear forms**: `φ_τ ∈ 𝓟₁⁻Λᵏ`. -/
theorem whitney_mem_polyFormsMinus (k : ℕ) (τ : Fin (k + 1) → Fin (n + 1)) :
    whitney b k τ ∈ polyFormsMinus E 0 k := by
  sorry

end Simplex

end FEEC
