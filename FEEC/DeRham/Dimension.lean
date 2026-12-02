/-
Dimension bounds for constant and trimmed linear polynomial forms.
-/
import FEEC.DeRham.BasisCovector
import FEEC.DeRham.Polynomial

/-!
# Dimension of `𝓟₁⁻Λᵏ`

* `finrank_alt_le`: alternating `k`-forms on an `n`-dimensional space have dimension at most
  `C(n, k)` (they are determined by their values on increasing tuples of basis vectors).
* `finrank_homogeneousForms_zero_le`: homogeneous forms of degree `0` are constant.
* `finrank_polyFormsMinus_zero_le`: `dim 𝓟₁⁻Λᵏ ≤ C(n, k) + C(n, k+1) = C(n+1, k+1)`.
-/

namespace FEEC

open Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {k : ℕ}

theorem dim_dxT_apply {n : ℕ} (e : OrthonormalBasis (Fin n) ℝ E) :
    ∀ (k : ℕ) (T : Fin k → Fin n) (w : Fin k → E),
      dxT e k T w = (Matrix.of fun i j => inner ℝ (e (T i)) (w j)).det
  | 0, T, w => by simp [dxT]
  | k + 1, T, w => by
    rw [dxT_succ, wedgeLeft_apply, Matrix.det_succ_row_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dim_dxT_apply e k]
    simp only [Matrix.of_apply]
    rw [mul_assoc]
    rfl

theorem dim_dxT_perm {n : ℕ} (e : OrthonormalBasis (Fin n) ℝ E) (T : Fin k → Fin n)
    (σ : Equiv.Perm (Fin k)) :
    dxT e k (T ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℝ) • dxT e k T := by
  ext w
  rw [dim_dxT_apply, ContinuousAlternatingMap.smul_apply, dim_dxT_apply, smul_eq_mul]
  have := Matrix.det_permute σ (Matrix.of fun i j => inner ℝ (e (T i)) (w j))
  simp only [Matrix.submatrix] at this
  rw [← this]
  simp

theorem dim_card_strictMono (n k : ℕ) :
    Fintype.card {T : Fin k → Fin n // StrictMono T} ≤ n.choose k := by
  classical
  rw [Fintype.card_subtype]
  calc _ ≤ (Finset.powersetCard k (Finset.univ : Finset (Fin n))).card := ?_
    _ = n.choose k := by simp
  refine Finset.card_le_card_of_injOn (fun T => Finset.univ.image T) ?_ ?_
  · intro T hT
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hT
    simp only [Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    rw [Finset.card_image_of_injective _ hT.injective]; simp
  · intro T hT T' hT' h
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hT hT'
    have : Set.range T = Set.range T' := by
      have := congrArg (fun s : Finset (Fin n) => (s : Set (Fin n))) h
      simpa using this
    exact (hT.range_inj hT').1 this

theorem finrank_alt_le (k : ℕ) :
    finrank ℝ (E [⋀^Fin k]→L[ℝ] ℝ) ≤ (finrank ℝ E).choose k := by
  classical
  set e := stdBasis E
  set S : Set (E [⋀^Fin k]→L[ℝ] ℝ) := Set.range
    (fun T : {T : Fin k → Fin (finrank ℝ E) // StrictMono T} => dxT e k T.1) with hS
  have hmem : ∀ T : Fin k → Fin (finrank ℝ E), dxT e k T ∈ Submodule.span ℝ S := by
    intro T
    by_cases hT : Function.Injective T
    · set σ := Tuple.sort T
      have hmono : StrictMono (T ∘ σ) :=
        (Tuple.monotone_sort T).strictMono_of_injective (hT.comp σ.injective)
      have h1 : dxT e k (T ∘ σ) ∈ Submodule.span ℝ S :=
        Submodule.subset_span ⟨⟨T ∘ σ, hmono⟩, rfl⟩
      have h2 := dim_dxT_perm e T σ
      have h3 : dxT e k T = ((Equiv.Perm.sign σ : ℤ) : ℝ) • dxT e k (T ∘ σ) := by
        rw [h2, smul_smul]
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [h3]; exact Submodule.smul_mem _ _ h1
    · rw [dxT_eq_zero_of_not_injective e hT]; exact Submodule.zero_mem _
  have hspan : Submodule.span ℝ S = ⊤ := by
    rw [eq_top_iff]
    intro α _
    rw [← sum_inner_dxT_smul e α]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun T _ => Submodule.smul_mem _ _ (hmem T))
  calc finrank ℝ (E [⋀^Fin k]→L[ℝ] ℝ) = finrank ℝ (Submodule.span ℝ S) := by
        rw [hspan]; exact (finrank_top ℝ _).symm
    _ ≤ Fintype.card {T : Fin k → Fin (finrank ℝ E) // StrictMono T} :=
        finrank_range_le_card _
    _ ≤ _ := dim_card_strictMono _ _

theorem eq_const_of_mem_homogeneousForms_zero {ω : E → E [⋀^Fin k]→L[ℝ] ℝ}
    (hω : ω ∈ homogeneousForms E 0 k) : ω = fun _ => ω 0 := by
  funext x
  have := hω.2 0 x
  simpa using this.symm

/-- Evaluation at `0` on constant forms. -/
noncomputable def dim_ev (k : ℕ) : homogeneousForms E 0 k →ₗ[ℝ] (E [⋀^Fin k]→L[ℝ] ℝ) where
  toFun ω := ω.1 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem dim_ev_injective (k : ℕ) : Function.Injective (dim_ev (E := E) k) := by
  intro a b h
  apply Subtype.ext
  rw [eq_const_of_mem_homogeneousForms_zero a.2, eq_const_of_mem_homogeneousForms_zero b.2]
  exact congrArg (fun c => fun _ : E => c) h

instance finiteDimensional_homogeneousForms_zero (k : ℕ) :
    FiniteDimensional ℝ (homogeneousForms E 0 k) :=
  Module.Finite.of_injective (dim_ev k) (dim_ev_injective k)

theorem dim_polyForms_zero (k : ℕ) :
    polyForms E 0 k = homogeneousForms E 0 k := by
  unfold polyForms
  refine le_antisymm (iSup_le fun j => ?_) (le_iSup (fun j : Fin (0 + 1) => homogeneousForms E (j : ℕ) k) 0)
  have : (j : ℕ) = 0 := by omega
  rw [this]

instance finiteDimensional_polyFormsMinus_zero (k : ℕ) :
    FiniteDimensional ℝ (polyFormsMinus E 0 k) := by
  unfold polyFormsMinus
  rw [dim_polyForms_zero]
  infer_instance

theorem finrank_homogeneousForms_zero_le (k : ℕ) :
    finrank ℝ (homogeneousForms E 0 k) ≤ (finrank ℝ E).choose k :=
  (LinearMap.finrank_le_finrank_of_injective (dim_ev_injective k)).trans (finrank_alt_le k)

/-- **`dim 𝓟₁⁻Λᵏ ≤ C(n+1, k+1)`.** -/
theorem finrank_polyFormsMinus_zero_le (k : ℕ) :
    finrank ℝ (polyFormsMinus E 0 k) ≤ (finrank ℝ E + 1).choose (k + 1) := by
  unfold polyFormsMinus
  rw [dim_polyForms_zero]
  refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans ?_
  rw [Nat.choose_succ_succ]
  exact add_le_add (finrank_homogeneousForms_zero_le k)
    ((Submodule.finrank_map_le _ _).trans (finrank_homogeneousForms_zero_le (k + 1)))

end FEEC
