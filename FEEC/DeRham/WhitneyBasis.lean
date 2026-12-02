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


private lemma wb_card (n k : ℕ) :
    Fintype.card {τ : Fin (k + 1) → Fin (n + 1) // StrictMono τ} = (n + 1).choose (k + 1) := by
  classical
  have : Fintype.card {τ : Fin (k + 1) → Fin (n + 1) // StrictMono τ} =
      Fintype.card {s : Finset (Fin (n + 1)) // s.card = k + 1} := by
    refine Fintype.card_congr (Equiv.ofBijective
      (fun τ => ⟨Finset.univ.image τ.1, by
        rw [Finset.card_image_of_injective _ τ.2.injective]; simp⟩) ⟨?_, ?_⟩)
    · intro τ₁ τ₂ h
      have h' : Finset.univ.image τ₁.1 = Finset.univ.image τ₂.1 := congrArg Subtype.val h
      apply Subtype.ext
      have e1 := Finset.orderEmbOfFin_unique (s := Finset.univ.image τ₁.1)
        (h := by rw [Finset.card_image_of_injective _ τ₁.2.injective]; simp)
        (f := τ₁.1) (by simp) τ₁.2
      have e2 := Finset.orderEmbOfFin_unique (s := Finset.univ.image τ₁.1)
        (h := by rw [Finset.card_image_of_injective _ τ₁.2.injective]; simp)
        (f := τ₂.1) (by simp [h']) τ₂.2
      rw [e1, e2]
    · intro s
      refine ⟨⟨s.1.orderEmbOfFin s.2, (s.1.orderEmbOfFin s.2).strictMono⟩, ?_⟩
      apply Subtype.ext
      simp only
      rw [← Finset.coe_inj]
      simp [Finset.coe_image]
  rw [this]
  simp


private lemma wb_finrank (b : AffineBasis (Fin (n + 1)) ℝ E) : finrank ℝ E = n := by
  have := AffineBasis.card_eq_finrank_add_one b
  simp at this
  omega

private lemma wb_eval {k : ℕ} (c : {τ : Fin (k + 1) → Fin (n + 1) // StrictMono τ} → ℝ)
    {σ : Fin (k + 1) → Fin (n + 1)} (hσ : StrictMono σ) {x : E}
    (hx : ∀ i, i ∉ Set.range σ → b.coord i x = 0) :
    (∑ τ : {τ : Fin (k + 1) → Fin (n + 1) // StrictMono τ}, c τ • whitney b k τ.1) x
      (fun l => b (σ l.succ) - b (σ 0)) = (k.factorial : ℝ) * c ⟨σ, hσ⟩ := by
  classical
  simp only [Finset.sum_apply, Pi.smul_apply, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single ⟨σ, hσ⟩]
  · rw [whitney_apply_face b hσ hσ hx]; simp [mul_comm]
  · intro τ _ hne
    rw [whitney_apply_face b hσ τ.2 hx, if_neg]
    · simp
    · intro h; exact hne (Subtype.ext h.symm)
  · simp

/-- **Whitney forms span `𝓟₁⁻Λᵏ`.** -/
theorem span_whitney (k : ℕ) :
    Submodule.span ℝ (Set.range fun τ : {τ : Fin (k + 1) → Fin (n + 1) // StrictMono τ} =>
      whitney b k τ.1) = polyFormsMinus E 0 k := by
  apply Submodule.eq_of_le_of_finrank_le
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨τ, rfl⟩
    exact whitney_mem_polyFormsMinus b k τ.1
  · rw [finrank_span_eq_card (linearIndependent_whitney b k), wb_card]
    have := finrank_polyFormsMinus_zero_le (E := E) k
    rwa [wb_finrank b] at this

/-- **Interpolation formula.** -/
theorem eq_sum_whitney {k : ℕ} {ω : E → E [⋀^Fin k]→L[ℝ] ℝ}
    (hω : ω ∈ polyFormsMinus E 0 k) :
    ω = ∑ σ : {σ : Fin (k + 1) → Fin (n + 1) // StrictMono σ},
      (dof b k σ.1 ω / (k.factorial : ℝ)) • whitney b k σ.1 := by
  have hω' : ω ∈ Submodule.span ℝ (Set.range fun τ : {τ : Fin (k + 1) → Fin (n + 1) //
      StrictMono τ} => whitney b k τ.1) := by rwa [span_whitney]
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hω'
  have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hcoef : ∀ σ : {σ : Fin (k + 1) → Fin (n + 1) // StrictMono σ},
      c σ = dof b k σ.1 ω / (k.factorial : ℝ) := by
    intro σ
    have h := wb_eval b c σ.2 (x := b (σ.1 0)) (by
      intro i hi
      rw [b.coord_apply, if_neg]
      rintro rfl
      exact hi ⟨0, rfl⟩)
    rw [hc] at h
    rw [eq_div_iff hk, mul_comm, ← h]
    rfl
  conv_lhs => rw [← hc]
  exact Finset.sum_congr rfl fun σ _ => by rw [hcoef σ]

/-- **Unisolvence of the face degrees of freedom.** -/
theorem eq_zero_of_dof_eq_zero {k : ℕ} {ω : E → E [⋀^Fin k]→L[ℝ] ℝ}
    (hω : ω ∈ polyFormsMinus E 0 k)
    (h : ∀ σ : Fin (k + 1) → Fin (n + 1), StrictMono σ → dof b k σ ω = 0) : ω = 0 := by
  rw [eq_sum_whitney b hω]
  exact Finset.sum_eq_zero fun σ _ => by simp [h σ.1 σ.2]

/-- Traces of trimmed linear forms on `k`-faces are constant. -/
theorem apply_face_eq {k : ℕ} {ω : E → E [⋀^Fin k]→L[ℝ] ℝ}
    (hω : ω ∈ polyFormsMinus E 0 k) {σ : Fin (k + 1) → Fin (n + 1)} (hσ : StrictMono σ)
    {x : E} (hx : ∀ i, i ∉ Set.range σ → b.coord i x = 0) :
    ω x (fun l => b (σ l.succ) - b (σ 0)) = dof b k σ ω := by
  have hω' : ω ∈ Submodule.span ℝ (Set.range fun τ : {τ : Fin (k + 1) → Fin (n + 1) //
      StrictMono τ} => whitney b k τ.1) := by rwa [span_whitney]
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hω'
  have h1 := wb_eval b c hσ hx
  have h2 := wb_eval b c hσ (x := b (σ 0)) (by
    intro i hi
    rw [b.coord_apply, if_neg]
    rintro rfl
    exact hi ⟨0, rfl⟩)
  rw [hc] at h1 h2
  exact h1.trans h2.symm

end Simplex

end FEEC
