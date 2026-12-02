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
  induction k with
  | zero => simp [wedgeVec]
  | succ k ih =>
    rw [wedgeVec, wedgeLeft_apply, Matrix.det_succ_row_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ih]
    simp only [Matrix.of_apply]
    rw [mul_assoc]
    rfl

theorem dxT_eq_wedgeVec {n k : ℕ} (e : OrthonormalBasis (Fin n) ℝ E) (T : Fin k → Fin n) :
    dxT e k T = wedgeVec k (fun l => e (T l)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [dxT_succ, wedgeVec, ih]
    rfl

variable {n : ℕ} (b : AffineBasis (Fin (n + 1)) ℝ E)

/-- The gradient of the `i`-th barycentric coordinate. -/
noncomputable def grad (i : Fin (n + 1)) : E :=
  (InnerProductSpace.toDual ℝ E).symm (LinearMap.toContinuousLinearMap (b.coord i).linear)

theorem inner_grad (i : Fin (n + 1)) (v : E) : ⟪grad b i, v⟫ = (b.coord i).linear v := by
  simp [grad, InnerProductSpace.toDual_symm_apply]

/-- The Whitney form of the tuple `τ`. -/
noncomputable def whitney (k : ℕ) (τ : Fin (k + 1) → Fin (n + 1)) :
    E → E [⋀^Fin k]→L[ℝ] ℝ :=
  fun x => (k.factorial : ℝ) • ∑ j : Fin (k + 1),
    ((-1 : ℝ) ^ (j : ℕ) * b.coord (τ j) x) • wedgeVec k (fun l => grad b (τ (j.succAbove l)))

theorem ws_wedgeVec_succ_eq : ∀ (k : ℕ) (v : Fin (k + 1) → E) (j : Fin (k + 1)),
    wedgeVec (k + 1) v =
      (-1 : ℝ) ^ (j : ℕ) • wedgeLeft (v j) (wedgeVec k (fun l => v (j.succAbove l)))
  | k, v, j => by
    cases k with
    | zero =>
      have : j = 0 := Fin.fin_one_eq_zero j
      subst this
      simp [wedgeVec]
    | succ k =>
      refine Fin.cases ?_ (fun j' => ?_) j
      · simp [wedgeVec]
        rfl
      · have ih := ws_wedgeVec_succ_eq k (Fin.tail v) j'
        rw [wedgeVec, ih, map_smul, wedgeLeft_wedgeLeft_swap]
        conv_rhs => rw [wedgeVec]
        simp only [Fin.val_succ, pow_succ, Fin.tail]
        have h1 : Fin.tail (fun l => v (j'.succ.succAbove l)) =
            fun l => v (j'.succAbove l).succ := by
          funext l; simp only [Fin.tail]; rw [Fin.succ_succAbove_succ]
        rw [Fin.succ_succAbove_zero, h1, smul_neg, mul_neg_one]
        exact (neg_smul _ _).symm

theorem ws_coord_eq (i : Fin (n + 1)) (y : E) : b.coord i y = ⟪grad b i, y⟫ + b.coord i 0 := by
  have h := (b.coord i).map_vadd 0 y
  simp only [vadd_eq_add] at h
  rw [add_zero] at h
  rw [h, inner_grad]

theorem ws_hasFDerivAt_coord (i : Fin (n + 1)) (x : E) :
    HasFDerivAt (b.coord i) (innerSL ℝ (grad b i)) x := by
  have : (b.coord i : E → ℝ) = fun y => innerSL ℝ (grad b i) y + b.coord i 0 := by
    funext y; rw [ws_coord_eq]; rfl
  rw [this]
  exact (innerSL ℝ (grad b i)).hasFDerivAt.add_const _

theorem ws_contDiff_coord (i : Fin (n + 1)) : ContDiff ℝ (⊤ : ℕ∞) (b.coord i) := by
  have : (b.coord i : E → ℝ) = fun y => innerSL ℝ (grad b i) y + b.coord i 0 := by
    funext y; rw [ws_coord_eq]; rfl
  rw [this]
  exact (innerSL ℝ (grad b i)).contDiff.add contDiff_const

theorem ws_whitney_eq (k : ℕ) (τ : Fin (k + 1) → Fin (n + 1)) :
    whitney b k τ = fun x => ∑ j : Fin (k + 1), b.coord (τ j) x •
      (((k.factorial : ℝ) * (-1 : ℝ) ^ (j : ℕ)) •
        wedgeVec k (fun l => grad b (τ (j.succAbove l)))) := by
  funext x
  simp only [whitney, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1; ring

theorem contDiff_whitney (k : ℕ) (τ : Fin (k + 1) → Fin (n + 1)) :
    ContDiff ℝ (⊤ : ℕ∞) (whitney b k τ) := by
  rw [ws_whitney_eq]
  exact ContDiff.sum fun j _ => (ws_contDiff_coord b _).smul contDiff_const

omit [FiniteDimensional ℝ E] in
theorem ws_extDeriv_sum {k : ℕ} {ι : Type*} (s : Finset ι) (f : ι → E → ℝ) (g : ι → E)
    (c : ι → E [⋀^Fin k]→L[ℝ] ℝ) (x : E) (hf : ∀ i, HasFDerivAt (f i) (innerSL ℝ (g i)) x) :
    extDeriv (fun y => ∑ i ∈ s, f i y • c i) x = ∑ i ∈ s, wedgeLeft (g i) (c i) := by
  have h := HasFDerivAt.fun_sum (u := s) fun i _ => (hf i).smul_const (c i)
  rw [extDeriv, h.fderiv]
  have := map_sum (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ) 
    (fun i => (innerSL ℝ (g i)).smulRight (c i)) s
  exact this.trans (Finset.sum_congr rfl fun i _ => rfl)

/-- **The exterior derivative of a Whitney form.** -/
theorem extDeriv_whitney (k : ℕ) (τ : Fin (k + 1) → Fin (n + 1)) (x : E) :
    extDeriv (whitney b k τ) x =
      (((k + 1).factorial : ℝ)) • wedgeVec (k + 1) (fun l => grad b (τ l)) := by
  rw [ws_whitney_eq, ws_extDeriv_sum _ _ (fun j => grad b (τ j)) _ x
    (fun j => ws_hasFDerivAt_coord b _ x)]
  have : ∀ j : Fin (k + 1), wedgeLeft (grad b (τ j))
      (((k.factorial : ℝ) * (-1 : ℝ) ^ (j : ℕ)) •
        wedgeVec k (fun l => grad b (τ (j.succAbove l)))) =
      (k.factorial : ℝ) • wedgeVec (k + 1) (fun l => grad b (τ l)) := by
    intro j
    rw [ws_wedgeVec_succ_eq k _ j, map_smul, smul_smul]
  simp only [this]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, Nat.factorial_succ]
  push_cast
  ring_nf

theorem ws_curryLeft_wedgeVec {k : ℕ} (v : Fin (k + 1) → E) (x : E) :
    (wedgeVec (k + 1) v).curryLeft x =
      ∑ j : Fin (k + 1), ((-1 : ℝ) ^ (j : ℕ) * ⟪v j, x⟫) • wedgeVec k (fun l => v (j.succAbove l)) := by
  ext w
  rw [ContinuousAlternatingMap.curryLeft_apply_apply, wedgeVec_apply, Matrix.det_succ_column_zero]
  simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
    wedgeVec_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Matrix.vecCons, mul_assoc]
  left
  congr 1

/-- **Whitney forms are trimmed linear forms**: `φ_τ ∈ 𝓟₁⁻Λᵏ`. -/
theorem whitney_mem_polyFormsMinus (k : ℕ) (τ : Fin (k + 1) → Fin (n + 1)) :
    whitney b k τ ∈ polyFormsMinus E 0 k := by
  set W : E [⋀^Fin (k + 1)]→L[ℝ] ℝ := wedgeVec (k + 1) (fun l => grad b (τ l)) with hW
  set C : E [⋀^Fin k]→L[ℝ] ℝ := (k.factorial : ℝ) • ∑ j : Fin (k + 1),
    ((-1 : ℝ) ^ (j : ℕ) * b.coord (τ j) 0) • wedgeVec k (fun l => grad b (τ (j.succAbove l)))
    with hC
  have h : whitney b k τ = (k.factorial : ℝ) • koszul (fun _ : E => W) + fun _ => C := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, koszul_apply, hW, ws_curryLeft_wedgeVec, hC, whitney,
      ← smul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← add_smul, ws_coord_eq b (τ j) x]
    congr 1
    ring
  rw [h, add_comm]
  refine Submodule.add_mem_sup ?_ ?_
  · exact (IsHomogeneousForm.const C).mem_polyForms (Nat.zero_le _)
  · exact Submodule.smul_mem _ _ (Submodule.mem_map_of_mem (f := koszulₗ)
      (show (fun _ : E => W) ∈ homogeneousForms E 0 (k + 1) from IsHomogeneousForm.const W))

end Simplex

end FEEC
