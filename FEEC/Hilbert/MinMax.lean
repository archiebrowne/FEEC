/-
Min–max values of bounded symmetric operators and their Lipschitz dependence.
-/
import Mathlib

/-!
# Min–max values

For a bounded operator `A` on a real inner product space, the `i`-th min–max value is
`λ_i(A) = sup_{dim S = i+1} inf_{x ∈ S, ‖x‖ = 1} ⟪A x, x⟫`. For a compact positive symmetric
operator these are its positive eigenvalues in decreasing order, counted with multiplicity
(Courant–Fischer). We only need: `|λ_i(A) − λ_i(B)| ≤ ‖A − B‖` (`FEEC.abs_minimax_sub_le`).
-/

namespace FEEC

local notation "⟪" x ", " y "⟫" => inner ℝ x y

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The Rayleigh-quotient infimum of `A` on a subspace. -/
noncomputable def rayleighInf (A : H →L[ℝ] H) (S : Submodule ℝ H) : ℝ :=
  ⨅ x : {x : S // ‖(x : H)‖ = 1}, ⟪A x, x⟫

/-- The `i`-th min–max value of `A`. -/
noncomputable def minimax (A : H →L[ℝ] H) (i : ℕ) : ℝ :=
  ⨆ S : {S : Submodule ℝ H // Module.finrank ℝ S = i + 1}, rayleighInf A S

private lemma sphere_nonempty (S : Submodule ℝ H) (i : ℕ) (h : Module.finrank ℝ S = i + 1) :
    Nonempty {x : S // ‖(x : H)‖ = 1} := by
  have hpos : 0 < Module.finrank ℝ S := by omega
  haveI : Module.Finite ℝ S := Module.finite_of_finrank_pos hpos
  haveI : Nontrivial S := Module.finrank_pos_iff.mp hpos
  obtain ⟨x, hx⟩ := exists_ne (0 : S)
  have hn : ‖(x : H)‖ ≠ 0 := by simpa using hx
  refine ⟨⟨(‖(x : H)‖⁻¹) • x, ?_⟩⟩
  simp [norm_smul, hn]

private lemma rq_abs_le (A : H →L[ℝ] H) (x : H) (hx : ‖x‖ = 1) : |⟪A x, x⟫| ≤ ‖A‖ := by
  calc |⟪A x, x⟫| ≤ ‖A x‖ * ‖x‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖A‖ * ‖x‖ * ‖x‖ := by gcongr; exact A.le_opNorm x
    _ = ‖A‖ := by simp [hx]

private lemma rayleighInf_le (A : H →L[ℝ] H) (S : Submodule ℝ H)
    (x : {x : S // ‖(x : H)‖ = 1}) : rayleighInf A S ≤ ⟪A x, x⟫ := by
  refine ciInf_le ⟨-‖A‖, ?_⟩ x
  rintro _ ⟨y, rfl⟩
  have := rq_abs_le A (y.1 : H) y.2
  have := neg_abs_le (⟪A y, y⟫)
  show -‖A‖ ≤ ⟪A y, y⟫
  linarith

private lemma rayleighInf_le_norm (A : H →L[ℝ] H) (S : Submodule ℝ H) (i : ℕ)
    (h : Module.finrank ℝ S = i + 1) : rayleighInf A S ≤ ‖A‖ := by
  obtain ⟨x⟩ := sphere_nonempty S i h
  have := rq_abs_le A (x.1 : H) x.2
  have := le_abs_self (⟪A x, x⟫)
  have := rayleighInf_le A S x
  linarith

private lemma rayleighInf_sub_le (A B : H →L[ℝ] H) (S : Submodule ℝ H) (i : ℕ)
    (h : Module.finrank ℝ S = i + 1) : rayleighInf B S - ‖A - B‖ ≤ rayleighInf A S := by
  obtain ⟨x0⟩ := sphere_nonempty S i h
  have key : ∀ x : {x : S // ‖(x : H)‖ = 1}, rayleighInf B S - ‖A - B‖ ≤ ⟪A x, x⟫ := by
    intro x
    have h1 := rayleighInf_le B S x
    have h2 := rq_abs_le (A - B) (x.1 : H) x.2
    have h3 : ⟪(A - B) x, x⟫ = ⟪A x, x⟫ - ⟪B x, x⟫ := by
      simp [sub_apply, inner_sub_left]
    have := neg_abs_le (⟪(A - B) x, x⟫)
    have := le_abs_self (⟪(A - B) x, x⟫)
    linarith
  haveI : Nonempty {x : S // ‖(x : H)‖ = 1} := ⟨x0⟩
  exact le_ciInf key

private lemma minimax_sub_le (A B : H →L[ℝ] H) (i : ℕ) :
    minimax B i - ‖A - B‖ ≤ minimax A i := by
  by_cases hE : Nonempty {S : Submodule ℝ H // Module.finrank ℝ S = i + 1}
  · have hbdd : BddAbove (Set.range fun S : {S : Submodule ℝ H // Module.finrank ℝ S = i + 1} =>
        rayleighInf A S) := ⟨‖A‖, by
      rintro _ ⟨S, rfl⟩
      exact rayleighInf_le_norm A S i S.2⟩
    have : minimax B i ≤ minimax A i + ‖A - B‖ := by
      refine ciSup_le fun S => ?_
      have h1 := rayleighInf_sub_le A B S i S.2
      have h2 : rayleighInf A S ≤ minimax A i := le_ciSup hbdd S
      linarith
    linarith
  · rw [not_nonempty_iff] at hE
    simp [minimax, Real.iSup_of_isEmpty]

/-- **Weyl's inequality**: min–max values depend `1`-Lipschitz on the operator. -/
theorem abs_minimax_sub_le (A B : H →L[ℝ] H) (i : ℕ) :
    |minimax A i - minimax B i| ≤ ‖A - B‖ := by
  have h1 := minimax_sub_le A B i
  have h2 := minimax_sub_le B A i
  rw [norm_sub_rev] at h2
  rw [abs_sub_le_iff]
  constructor <;> linarith

end FEEC
