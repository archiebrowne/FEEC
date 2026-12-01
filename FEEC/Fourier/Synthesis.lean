/-
Fourier synthesis of elements of HΛ on a box.
-/
import FEEC.Fourier.EigenDeriv
import FEEC.Fourier.Parseval

/-!
# Fourier synthesis in `HΛ`

An allowed coefficient family with `∑ N_m (1 + |ξ_m|²) ‖c_m‖² < ∞` is the coefficient family of
an element of `HΛ` (`Fourier.exists_HΛ_of_coef`): the partial sums of `synthH m (c m)` are
Cauchy in the graph norm.
-/

namespace FEEC

namespace Fourier

open MeasureTheory Tensor

local notation "⟪" x ", " y "⟫" => inner ℝ x y

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {n : ℕ}
  {e : OrthonormalBasis (Fin n) ℝ E} {a b : Fin n → ℝ} {j : ℕ}

theorem allow_allow (hab : ∀ i, a i < b i) (m : Fin n → ℕ) (β : Covector E j) :
    allow e m (allow e m β) = allow e m β := by
  have h1 := allow_coef hab (synth e a b m β) m
  rwa [coef_synth hab, if_pos rfl] at h1

theorem inner_allow_comm (hab : ∀ i, a i < b i) (m : Fin n → ℕ) (α β : Covector E j) :
    ⟪allow e m α, β⟫ = ⟪allow e m β, α⟫ := by
  have h1 := inner_synth_synth (e := e) (a := a) (b := b) hab m m α β
  have h2 := inner_synth_synth (e := e) (a := a) (b := b) hab m m β α
  rw [if_pos rfl] at h1 h2
  rw [real_inner_comm] at h2
  have hN := (normProd_pos (a := a) (b := b) hab m).ne'
  exact mul_left_cancel₀ hN (h1.symm.trans h2)

theorem inner_allow_le (hab : ∀ i, a i < b i) (m : Fin n → ℕ) (β : Covector E j) :
    ⟪allow e m β, β⟫ ≤ ‖β‖ ^ 2 := by
  have h1 : ⟪allow e m β, β⟫ = ‖allow e m β‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => rw [← allow_allow (e := e) (a := a) (b := b) hab m β]
    rw [inner_allow_comm hab]
  have h2 := norm_sub_sq_real β (allow e m β)
  rw [real_inner_comm, h1] at h2
  nlinarith [sq_nonneg ‖β - allow e m β‖]

theorem inner_synthH (hab : ∀ i, a i < b i) (m m' : Fin n → ℕ) (α β : Covector E j) :
    ⟪synthH e a b hab m α, synthH e a b hab m' β⟫ =
      if m = m' then normProd a b m * (⟪allow e m α, β⟫ +
        ⟪allow e m (cwedge (xi e a b m) α), cwedge (xi e a b m') β⟫) else 0 := by
  show ⟪WithLp.toLp 2 (synth e a b m α, synth e a b m (cwedge (xi e a b m) α)),
    WithLp.toLp 2 (synth e a b m' β, synth e a b m' (cwedge (xi e a b m') β))⟫ = _
  rw [WithLp.prod_inner_apply]
  simp only [inner_synth_synth hab]
  by_cases h : m = m'
  · subst h; simp [mul_add]
  · simp [h]

theorem norm_sq_synthH_le (hab : ∀ i, a i < b i) (m : Fin n → ℕ) (α : Covector E j)
    (hα : allow e m α = α) :
    ‖synthH e a b hab m α‖ ^ 2 ≤ normProd a b m * (1 + ‖xi e a b m‖ ^ 2) * ‖α‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_synthH hab, if_pos rfl, hα, real_inner_self_eq_norm_sq]
  have hN := (normProd_pos (a := a) (b := b) hab m).le
  have h1 := inner_allow_le (e := e) (a := a) (b := b) hab m (cwedge (xi e a b m) α)
  have h2 := norm_cwedge_le (xi e a b m) α
  have h3 : ‖cwedge (xi e a b m) α‖ ^ 2 ≤ (‖xi e a b m‖ * ‖α‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h2 2
  have : normProd a b m * (‖α‖ ^ 2 + ⟪allow e m (cwedge (xi e a b m) α),
      cwedge (xi e a b m) α⟫) ≤ normProd a b m * (‖α‖ ^ 2 + (‖xi e a b m‖ * ‖α‖) ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hN
  calc _ ≤ _ := this
    _ = _ := by ring

theorem exists_HΛ_of_coef (hab : ∀ i, a i < b i) (c : (Fin n → ℕ) → Covector E j)
    (hc : ∀ m, allow e m (c m) = c m)
    (hs : Summable fun m => normProd a b m * (1 + ‖xi e a b m‖ ^ 2) * ‖c m‖ ^ 2) :
    ∃ r : HΛ (box e a b) j, ∀ m, coef e a b (HΛ.toL2 r) m = c m := by
  classical
  let f : (Fin n → ℕ) → HΛ (box e a b) j := fun m => synthH e a b hab m (c m)
  let F : (Fin n → ℕ) → WithLp 2 (L2Form (box e a b) j × L2Form (box e a b) (j + 1)) :=
    fun m => (f m : _)
  let V : (Fin n → ℕ) → Submodule ℝ (WithLp 2 (L2Form (box e a b) j × L2Form (box e a b) (j + 1))) :=
    fun m => ℝ ∙ F m
  have hV : OrthogonalFamily ℝ (fun m => V m) (fun m => (V m).subtypeₗᵢ) := by
    rw [orthogonalFamily_iff_pairwise]
    intro m m' hne
    simp only [Function.onFun, V]
    rw [Submodule.isOrtho_span]
    simp only [Set.mem_singleton_iff, forall_eq]
    have := inner_synthH (e := e) hab m m' (c m) (c m')
    rw [if_neg hne] at this
    exact this
  let g : ∀ m, V m := fun m => ⟨F m, Submodule.mem_span_singleton_self _⟩
  have hsum := (OrthogonalFamily.summable_iff_norm_sq_summable hV g).2 (by
      refine Summable.of_nonneg_of_le (fun m => sq_nonneg _) (fun m => ?_) hs
      exact norm_sq_synthH_le hab m (c m) (hc m))
  obtain ⟨r0, hr0⟩ : ∃ r, HasSum F r := ⟨_, hsum.hasSum⟩
  have hmem : r0 ∈ HΛ (box e a b) j :=
    isClosed_HΛ.mem_of_tendsto hr0 (Filter.Eventually.of_forall fun s =>
      sum_mem fun m _ => (f m).2)
  let r : HΛ (box e a b) j := ⟨r0, hmem⟩
  have hr : HasSum f r := by
    unfold HasSum at hr0 ⊢
    rw [tendsto_subtype_rng]
    simpa using hr0
  refine ⟨r, fun m => ?_⟩
  refine ext_inner_right ℝ fun β => ?_
  have hN := (normProd_pos (a := a) (b := b) hab m).ne'
  have h1 : HasSum (fun m' => ⟪synth e a b m' (c m'), synth e a b m β⟫)
      ⟪HΛ.toL2 r, synth e a b m β⟫ := by
    have := (innerSL ℝ (synth e a b m β)).hasSum ((HΛ.toL2).hasSum hr)
    simpa [real_inner_comm (synth e a b m β), f, synthH, HΛ.toL2] using this
  have h2 : (fun m' => ⟪synth e a b m' (c m'), synth e a b m β⟫) =
      fun m' => if m' = m then normProd a b m * ⟪c m, β⟫ else 0 := by
    funext m'
    rw [inner_synth_synth hab]
    by_cases hm : m' = m
    · subst hm; simp [hc]
    · simp [hm]
  rw [h2] at h1
  have h3 := h1.unique (hasSum_ite_eq m _)
  rw [inner_synth hab] at h3
  exact mul_left_cancel₀ hN h3

end Fourier

end FEEC
