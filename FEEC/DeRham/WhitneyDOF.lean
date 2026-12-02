/-
Face degrees of freedom of Whitney forms on a simplex.
-/
import FEEC.DeRham.WhitneySimplex

namespace FEEC

namespace Simplex

local notation "⟪" x ", " y "⟫" => inner ℝ x y

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} (b : AffineBasis (Fin (n + 1)) ℝ E)

/-- **Duality with the face degrees of freedom.** -/
theorem whitney_apply_face {k : ℕ} {σ τ : Fin (k + 1) → Fin (n + 1)} (hσ : StrictMono σ)
    (hτ : StrictMono τ) {x : E} (hx : ∀ i, i ∉ Set.range σ → b.coord i x = 0) :
    whitney b k τ x (fun l => b (σ l.succ) - b (σ 0)) =
      if σ = τ then (k.factorial : ℝ) else 0 := by
  sorry

/-- **Whitney forms of distinct faces are linearly independent.** -/
theorem linearIndependent_whitney (k : ℕ) :
    LinearIndependent ℝ
      (fun τ : {τ : Fin (k + 1) → Fin (n + 1) // StrictMono τ} => whitney b k τ.1) := by
  sorry

end Simplex

end FEEC
