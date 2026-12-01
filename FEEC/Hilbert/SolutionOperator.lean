import FEEC.Hilbert.HodgeLaplace

/-! # The solution operator of the mixed Hodge Laplacian -/

namespace FEEC.ShortHilbertComplex

local notation "⟪" x ", " y "⟫" => inner ℝ x y

variable {W₀ W₁ W₂ V₀ V₁ : Type*}
  [NormedAddCommGroup W₀] [InnerProductSpace ℝ W₀]
  [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁]
  [NormedAddCommGroup W₂] [InnerProductSpace ℝ W₂]
  [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀]
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁]
  {S : ShortHilbertComplex W₀ W₁ W₂ V₀ V₁}

/-- Testing two mixed solutions against each other gives the energy pairing. -/
theorem IsSolution.inner_load {f g : W₁} {σ τ : V₀} {u v p q : V₁}
    (hf : S.IsSolution f σ u p) (hg : S.IsSolution g τ v q) :
    ⟪f, S.ι₁ v⟫ = ⟪S.ι₀ σ, S.ι₀ τ⟫ + ⟪S.d₁ u, S.d₁ v⟫ := by
  have h := hg.eq₀ σ
  rw [real_inner_comm (S.ι₀ σ) (S.ι₀ τ)] at h
  have hp := hg.eq₂ p hf.harmonic
  rw [real_inner_comm (S.ι₁ p) (S.ι₁ v)] at hp
  linarith only [hf.eq₁ v, h, hp]

theorem IsSolution.reciprocity {f g : W₁} {σ τ : V₀} {u v p q : V₁}
    (hf : S.IsSolution f σ u p) (hg : S.IsSolution g τ v q) :
    ⟪S.ι₁ u, g⟫ = ⟪f, S.ι₁ v⟫ := by
  rw [real_inner_comm g (S.ι₁ u), hg.inner_load hf, hf.inner_load hg,
    real_inner_comm (S.ι₀ σ) (S.ι₀ τ), real_inner_comm (S.d₁ u) (S.d₁ v)]

variable [CompleteSpace V₀] [CompleteSpace V₁]

private theorem exists_middle {c : ℝ} (hc : S.HasPoincareConst c) (f : W₁) :
    ∃ u, ∃ σ p, S.IsSolution f σ u p := by
  obtain ⟨σ, u, p, hs⟩ := exists_isSolution hc f
  exact ⟨u, σ, p, hs⟩

/-- The bounded map taking an ambient load to the ambient middle component of its solution. -/
noncomputable def solutionOperator {c : ℝ} (hc : S.HasPoincareConst c) : W₁ →L[ℝ] W₁ := by
  let u (f : W₁) := (exists_middle hc f).choose
  let T (f : W₁) := S.ι₁ (u f)
  have symm (f g : W₁) : ⟪T f, g⟫ = ⟪f, T g⟫ := by
    obtain ⟨σ, p, hf⟩ := (exists_middle hc f).choose_spec
    obtain ⟨τ, q, hg⟩ := (exists_middle hc g).choose_spec
    change ⟪S.ι₁ (exists_middle hc f).choose, g⟫ = ⟪f, S.ι₁ (exists_middle hc g).choose⟫
    exact hf.reciprocity hg
  let L : W₁ →ₗ[ℝ] W₁ :=
    { toFun := T
      map_add' := fun f g ↦ by
        apply ext_inner_right ℝ
        intro z
        simp only [inner_add_left, symm]
      map_smul' := fun a f ↦ by
        apply ext_inner_right ℝ
        intro z
        simp only [RingHom.id_apply, real_inner_smul_left, symm] }
  apply L.mkContinuous (stabilityConst c)
  intro f
  obtain ⟨σ, p, hf⟩ := (exists_middle hc f).choose_spec
  exact (S.norm_ι₁_le _).trans (by linarith only [hf.norm_le hc, norm_nonneg σ, norm_nonneg p])

/-- Evaluation of the solution operator on any mixed solution. -/
theorem IsSolution.solutionOperator_apply {c : ℝ} (hc : S.HasPoincareConst c)
    {f : W₁} {σ : V₀} {u p : V₁} (hf : S.IsSolution f σ u p) :
    solutionOperator hc f = S.ι₁ u := by
  obtain ⟨τ, q, hg⟩ := (exists_middle hc f).choose_spec
  exact congrArg S.ι₁ (hg.unique hc hf).2.1

/-- Reciprocity of the ambient solution operator. -/
theorem solutionOperator_isSymmetric {c : ℝ} (hc : S.HasPoincareConst c) :
    (solutionOperator hc).toLinearMap.IsSymmetric := by
  intro f g
  obtain ⟨σ, u, p, hf⟩ := exists_isSolution hc f
  obtain ⟨τ, v, q, hg⟩ := exists_isSolution hc g
  rw [ContinuousLinearMap.coe_coe, hf.solutionOperator_apply hc, hg.solutionOperator_apply hc]
  exact hf.reciprocity hg

/-- The quadratic form of the solution operator is nonnegative. -/
theorem solutionOperator_nonneg {c : ℝ} (hc : S.HasPoincareConst c) (f : W₁) :
    0 ≤ ⟪f, solutionOperator hc f⟫ := by
  obtain ⟨σ, u, p, hf⟩ := exists_isSolution hc f
  rw [hf.solutionOperator_apply hc, hf.inner_load hf]
  exact add_nonneg (real_inner_self_nonneg) (real_inner_self_nonneg)

end FEEC.ShortHilbertComplex
