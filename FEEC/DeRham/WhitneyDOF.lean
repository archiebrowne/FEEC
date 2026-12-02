/-
Face degrees of freedom of Whitney forms on a simplex.
-/
import FEEC.DeRham.WhitneySimplex

namespace FEEC

namespace Simplex

local notation "⟪" x ", " y "⟫" => inner ℝ x y

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} (b : AffineBasis (Fin (n + 1)) ℝ E)


open Matrix in
private lemma wd_det_aux {k : ℕ} (μ : Fin (k + 1) → ℝ) (hμ : ∑ i, μ i = 1) :
    (Matrix.of fun i : Fin (k + 1) => (Fin.cons (μ i) (fun l : Fin k =>
      (if i = l.succ then (1 : ℝ) else 0) - (if i = 0 then 1 else 0)) :
        Fin (k + 1) → ℝ)).det = 1 := by
  set B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := Matrix.of fun i : Fin (k + 1) =>
    (Fin.cons (μ i) (fun l : Fin k =>
      (if i = l.succ then (1 : ℝ) else 0) - (if i = 0 then 1 else 0)) :
        Fin (k + 1) → ℝ) with hB
  have h1 := det_updateRow_sum B 0 (fun _ => 1)
  have h2 : (∑ i, ((fun _ => (1 : ℝ)) i) • B i) = Pi.single 0 1 := by
    have hrow : ∀ i, B i = (Fin.cons (μ i) (fun l : Fin k =>
        (if i = l.succ then (1 : ℝ) else 0) - (if i = 0 then 1 else 0)) :
        Fin (k + 1) → ℝ) := fun i => rfl
    simp only [hrow]
    ext m
    refine Fin.cases ?_ (fun l => ?_) m
    · simp [hB, hμ, Finset.sum_apply]
    · simp [hB, Finset.sum_apply, Finset.sum_sub_distrib, Fin.succ_ne_zero, Finset.sum_ite_eq]
  rw [h2] at h1
  simp only [one_smul] at h1
  rw [← h1, det_succ_row_zero, Fin.sum_univ_succ]
  have h3 : ((B.updateRow 0 (Pi.single 0 1)).submatrix Fin.succ Fin.succ) = 1 := by
    ext i l
    simp [hB, Matrix.one_apply, Fin.succ_ne_zero]
  have h4 : ∀ j : Fin k, (B.updateRow 0 (Pi.single 0 1)) 0 j.succ = 0 := by
    intro j; simp [Pi.single_apply, Fin.succ_ne_zero]
  simp [h3, h4]

open Matrix in
private lemma wd_whitney_eq_det {k : ℕ} (τ : Fin (k + 1) → Fin (n + 1)) (x : E)
    (w : Fin k → E) :
    whitney b k τ x w = (k.factorial : ℝ) * (Matrix.of fun i : Fin (k + 1) =>
      (Fin.cons (b.coord (τ i) x) (fun l : Fin k => (b.coord (τ i)).linear (w l)) :
        Fin (k + 1) → ℝ)).det := by
  rw [det_succ_column_zero]
  simp only [whitney, ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sum_apply,
    wedgeVec_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [inner_grad, Matrix.submatrix]

/-- **Duality with the face degrees of freedom.** -/
theorem whitney_apply_face {k : ℕ} {σ τ : Fin (k + 1) → Fin (n + 1)} (hσ : StrictMono σ)
    (hτ : StrictMono τ) {x : E} (hx : ∀ i, i ∉ Set.range σ → b.coord i x = 0) :
    whitney b k τ x (fun l => b (σ l.succ) - b (σ 0)) =
      if σ = τ then (k.factorial : ℝ) else 0 := by
  classical
  have hvert : ∀ i j, b.coord i (b j) = if i = j then (1 : ℝ) else 0 := fun i j =>
    b.coord_apply i j
  have lin : ∀ i p q, (b.coord i).linear (b p - b q) = b.coord i (b p) - b.coord i (b q) := by
    intro i p q
    rw [← vsub_eq_sub, AffineMap.linearMap_vsub]
    rfl
  rw [wd_whitney_eq_det]
  split_ifs with h
  · subst h
    have hsum : ∑ i, b.coord (σ i) x = 1 := by
      rw [← b.sum_coord_apply_eq_one x]
      rw [← Finset.sum_image (f := fun i => b.coord i x) (s := Finset.univ) (g := σ)
        (fun a _ b' _ hab => hσ.injective hab)]
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hx i ?_
      rintro ⟨a, rfl⟩
      exact hi (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    refine Eq.trans (congrArg (fun d => (k.factorial : ℝ) * d) ?_)
      ((congrArg (fun d => (k.factorial : ℝ) * d) (wd_det_aux (fun i => b.coord (σ i) x) hsum)).trans
        (mul_one _))
    congr 1
    ext i m
    refine Fin.cases ?_ (fun l => ?_) m
    · simp
    · simp only [Matrix.of_apply, Fin.cons_succ, lin, hvert, hσ.injective.eq_iff]
  · obtain ⟨j₀, hj₀⟩ : ∃ j₀, τ j₀ ∉ Set.range σ := by
      by_contra hcon
      push Not at hcon
      apply h
      have hsub : Finset.univ.image τ ⊆ Finset.univ.image σ := by
        intro a ha
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 ha
        obtain ⟨m, hm⟩ := hcon j
        exact Finset.mem_image.2 ⟨m, Finset.mem_univ _, hm⟩
      have hcard : (Finset.univ.image σ).card ≤ (Finset.univ.image τ).card := by
        rw [Finset.card_image_of_injective _ hσ.injective,
          Finset.card_image_of_injective _ hτ.injective]
      have heq := Finset.eq_of_subset_of_card_le hsub hcard
      have hr : Set.range σ = Set.range τ := by
        ext a
        have := Finset.ext_iff.1 heq a
        simpa using this.symm
      exact (hσ.range_inj hτ).1 hr
    have hlam : ∀ q, q ∈ Set.range σ → b.coord (τ j₀) (b q) = 0 := by
      rintro q ⟨m, rfl⟩
      rw [hvert, if_neg]
      intro hh
      exact hj₀ ⟨m, hh.symm⟩
    rw [Matrix.det_eq_zero_of_row_eq_zero j₀, mul_zero]
    intro m
    refine Fin.cases ?_ (fun l => ?_) m
    · simp [hx _ hj₀]
    · simp only [Matrix.of_apply, Fin.cons_succ, lin, hlam _ ⟨_, rfl⟩, sub_self]

/-- **Whitney forms of distinct faces are linearly independent.** -/
theorem linearIndependent_whitney (k : ℕ) :
    LinearIndependent ℝ
      (fun τ : {τ : Fin (k + 1) → Fin (n + 1) // StrictMono τ} => whitney b k τ.1) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  have h1 := congrArg (fun F => F (b (i.1 0)) (fun l : Fin k => b (i.1 l.succ) - b (i.1 0))) hg
  simp only [Finset.sum_apply, Pi.smul_apply, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, Pi.zero_apply]  at h1
  have hx : ∀ j, j ∉ Set.range i.1 → b.coord j (b (i.1 0)) = 0 := by
    intro j hj
    rw [b.coord_apply, if_neg]
    rintro rfl
    exact hj ⟨0, rfl⟩
  rw [Finset.sum_eq_single_of_mem i hi] at h1
  · rw [whitney_apply_face b i.2 i.2 hx, if_pos rfl] at h1
    have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
    exact (mul_eq_zero.1 h1).resolve_right hk
  · intro τ _ hne
    rw [whitney_apply_face b i.2 τ.2 hx, if_neg, mul_zero]
    intro h
    exact hne (Subtype.ext h.symm)

end Simplex

end FEEC
