/-
Weak exterior derivatives of Whitney-type forms built from piecewise affine Lipschitz functions.
-/
import FEEC.DeRham.WhitneySimplex
import FEEC.DeRham.L2Complex

/-!
# Whitney-type forms of piecewise affine functions

Let `f₀, …, f_k : E → ℝ` be Lipschitz and **locally affine off a null set** `Z`. With
`gⱼ x` the gradient of `fⱼ` at `x` (`0` where `fⱼ` is not differentiable), put

* `wForm f x = ∑ⱼ (−1)ʲ fⱼ(x) g₀ ∧ ⋯ ĝⱼ ⋯ ∧ g_k`,
* `dForm f x = g₀ ∧ ⋯ ∧ g_k`.

On any bounded open `Ω`, the class of `wForm f` has weak exterior derivative
`(k + 1) • [dForm f]` (`hasWeakExtDeriv_wForm`). This is the classical identity
`d(∑ⱼ (−1)ʲ fⱼ df₀ ∧ ⋯) = (k + 1) df₀ ∧ ⋯ ∧ df_k`, transferred by mollification. The mollified
gradients converge almost everywhere, because mollifying an affine function changes nothing
locally, and they stay bounded by the Lipschitz constants.
-/

namespace FEEC

open MeasureTheory Simplex

local notation "⟪" x ", " y "⟫" => inner ℝ x y

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {k : ℕ}

/-- The gradient of a function, `0` where it is not differentiable. -/
noncomputable def gradF (f : E → ℝ) (x : E) : E :=
  (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f x)

/-- The Whitney-type form `∑ⱼ (−1)ʲ fⱼ g₀ ∧ ⋯ ĝⱼ ⋯ ∧ g_k`. -/
noncomputable def wForm (f : Fin (k + 1) → E → ℝ) (x : E) : E [⋀^Fin k]→L[ℝ] ℝ :=
  ∑ j : Fin (k + 1), ((-1 : ℝ) ^ (j : ℕ) * f j x) •
    wedgeVec k (fun l => gradF (f (j.succAbove l)) x)

/-- The form `g₀ ∧ ⋯ ∧ g_k`. -/
noncomputable def dForm (f : Fin (k + 1) → E → ℝ) (x : E) : E [⋀^Fin (k + 1)]→L[ℝ] ℝ :=
  wedgeVec (k + 1) (fun l => gradF (f l) x)

/-- `f` is Lipschitz and locally affine off a null set. -/
structure IsPiecewiseAffine (f : E → ℝ) : Prop where
  lipschitz : ∃ K, LipschitzWith K f
  locallyAffine : ∃ Z : Set E, volume Z = 0 ∧ ∀ x ∉ Z, ∃ r > 0, ∃ (L : E →L[ℝ] ℝ) (c : ℝ),
    ∀ y ∈ Metric.ball x r, f y = L y + c

variable {Ω : Set E}

theorem memLp_wForm (hb : Bornology.IsBounded Ω) {f : Fin (k + 1) → E → ℝ}
    (hf : ∀ j, IsPiecewiseAffine (f j)) :
    MemLp (fun x => Covector.ofAlt (wForm f x)) 2 (volume.restrict Ω) := by
  sorry

theorem memLp_dForm (hb : Bornology.IsBounded Ω) {f : Fin (k + 1) → E → ℝ}
    (hf : ∀ j, IsPiecewiseAffine (f j)) :
    MemLp (fun x => Covector.ofAlt (dForm f x)) 2 (volume.restrict Ω) := by
  sorry

/-- **Weak exterior derivative of a Whitney-type form.** -/
theorem hasWeakExtDeriv_wForm (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {f : Fin (k + 1) → E → ℝ} (hf : ∀ j, IsPiecewiseAffine (f j)) :
    HasWeakExtDeriv ((memLp_wForm hb hf).toLp _ : L2Form Ω k)
      (((k : ℝ) + 1) • (memLp_dForm hb hf).toLp _) := by
  sorry

end FEEC
