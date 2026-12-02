/-
Hat functions of the Kuhn (Freudenthal) triangulation of a tensor grid.
-/
import FEEC.DeRham.WeakWhitney
import FEEC.Tensor.BoxIntegral
import FEEC.Tensor.Ref1D

/-!
# Kuhn hat functions

The Kuhn triangulation splits each cell of the tensor grid of a box into `n!` simplices, one for
each ordering of the coordinates. In grid units `tᵢ = (⟪eᵢ, x⟫ − aᵢ)/hᵢ`, the hat function of
the node `z` is

`λ_z = max(0, 1 − max⁺ᵢ (tᵢ − zᵢ) − max⁺ᵢ (zᵢ − tᵢ))`, where `max⁺ v = max(0, maxᵢ vᵢ)`.

It is the continuous piecewise-linear function on the Kuhn triangulation with value `δ_{zz'}`
at the node `z'`. It is Lipschitz and affine near every point off the hyperplanes
`tᵢ ∈ ℤ` and `tᵢ − tⱼ ∈ ℤ`. The hats of the grid nodes sum to `1` on the box.
-/

namespace FEEC

namespace Tensor

open MeasureTheory

local notation "⟪" x ", " y "⟫" => inner ℝ x y

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {n : ℕ}

/-- `max(0, maxᵢ vᵢ)`. -/
noncomputable def posMax (v : Fin n → ℝ) : ℝ :=
  ((Finset.univ.sup fun i => (v i).toNNReal : NNReal) : ℝ)

/-- The grid coordinate `(⟪eᵢ, x⟫ − aᵢ)/hᵢ`. -/
noncomputable def gridCoord (e : OrthonormalBasis (Fin n) ℝ E) (a b : Fin n → ℝ)
    (N : Fin n → ℕ) (i : Fin n) (x : E) : ℝ :=
  Ref.coord (a i) (b i) (N i) ⟪e i, x⟫

/-- The nodes of the grid. -/
abbrev Node (N : Fin n → ℕ) : Type := (i : Fin n) → Fin (N i + 1)

/-- The Kuhn hat function of a node. -/
noncomputable def kuhnHat (e : OrthonormalBasis (Fin n) ℝ E) (a b : Fin n → ℝ)
    (N : Fin n → ℕ) (z : Node N) (x : E) : ℝ :=
  max 0 (1 - posMax (fun i => gridCoord e a b N i x - (z i : ℝ)) -
    posMax (fun i => (z i : ℝ) - gridCoord e a b N i x))

theorem isBounded_box (e : OrthonormalBasis (Fin n) ℝ E) (a b : Fin n → ℝ) :
    Bornology.IsBounded (box e a b) := by
  have hc : IsCompact ((fun c : Fin n → ℝ => ∑ i, c i • e i) ''
      Set.univ.pi fun i => Set.Icc (a i) (b i)) :=
    (isCompact_univ_pi fun i => isCompact_Icc).image (by fun_prop)
  refine hc.isBounded.subset fun x hx => ?_
  exact ⟨fun i => ⟪e i, x⟫, fun i _ => ⟨(hx i).1.le, (hx i).2.le⟩, e.sum_repr' x⟩

variable {e : OrthonormalBasis (Fin n) ℝ E} {a b : Fin n → ℝ} {N : Fin n → ℕ}

open Filter Topology

theorem kh_posMax_nonneg (v : Fin n → ℝ) : 0 ≤ posMax v := NNReal.coe_nonneg _

theorem kh_le_posMax (v : Fin n → ℝ) (i : Fin n) : v i ≤ posMax v := by
  have h : (v i).toNNReal ≤ Finset.univ.sup fun i => (v i).toNNReal :=
    Finset.le_sup (f := fun i => (v i).toNNReal) (Finset.mem_univ i)
  have h2 : ((v i).toNNReal : ℝ) ≤ posMax v := by exact_mod_cast h
  exact (Real.le_coe_toNNReal _).trans h2

theorem kh_posMax_eq_zero {v : Fin n → ℝ} (h : ∀ i, v i ≤ 0) : posMax v = 0 := by
  unfold posMax
  have : (Finset.univ.sup fun i => (v i).toNNReal) = ⊥ :=
    (Finset.sup_eq_bot_iff _ _).2 fun i _ => by
      simp [Real.toNNReal_of_nonpos (h i)]
  simp [this]

theorem kh_posMax_eq {v : Fin n → ℝ} (i : Fin n) (h0 : 0 ≤ v i) (h : ∀ j, v j ≤ v i) :
    posMax v = v i := by
  apply le_antisymm
  · have : (Finset.univ.sup fun j => (v j).toNNReal) ≤ (v i).toNNReal :=
      Finset.sup_le fun j _ => Real.toNNReal_le_toNNReal (h j)
    have := NNReal.coe_le_coe.2 this
    rw [Real.coe_toNNReal _ h0] at this
    exact this
  · exact kh_le_posMax v i

theorem kh_posMax_cases (v : Fin n → ℝ) : posMax v = 0 ∨ ∃ i, posMax v = v i := by
  by_cases hp : ∃ i, 0 < v i
  · obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ v
      (by obtain ⟨i, hi⟩ := hp; exact ⟨i, Finset.mem_univ _⟩)
    obtain ⟨i, hi⟩ := hp
    exact Or.inr ⟨i0, kh_posMax_eq i0 (hi.le.trans (hi0 i (Finset.mem_univ _)))
      fun j => hi0 j (Finset.mem_univ _)⟩
  · push_neg at hp
    exact Or.inl (kh_posMax_eq_zero hp)

theorem kh_posMax_lip (d d' : Fin n → ℝ) : posMax d ≤ posMax d' + ‖d - d'‖ := by
  rcases kh_posMax_cases d with h | ⟨i, hi⟩
  · rw [h]; linarith [kh_posMax_nonneg d', norm_nonneg (d - d')]
  · rw [hi]
    have h1 : d i - d' i ≤ ‖d - d'‖ := by
      have := norm_le_pi_norm (d - d') i
      simpa using (le_abs_self _).trans this
    linarith [kh_le_posMax d' i]

theorem kh_abs_posMax_sub (d d' : Fin n → ℝ) : |posMax d - posMax d'| ≤ ‖d - d'‖ := by
  rw [abs_le]
  have h1 := kh_posMax_lip d d'
  have h2 := kh_posMax_lip d' d
  rw [norm_sub_rev] at h2
  constructor <;> linarith

theorem kh_abs_max0 (x y : ℝ) : |max 0 x - max 0 y| ≤ |x - y| := by
  rw [abs_le]
  simp only [max_def]
  split_ifs <;> constructor <;> linarith [abs_nonneg (x - y), neg_abs_le (x - y), le_abs_self (x - y)]

theorem kh_abs_lam_sub (d d' : Fin n → ℝ) :
    |max 0 (1 - posMax d - posMax (-d)) - max 0 (1 - posMax d' - posMax (-d'))| ≤
      2 * ‖d - d'‖ := by
  refine (kh_abs_max0 _ _).trans ?_
  have h1 := kh_abs_posMax_sub d d'
  have h2 := kh_abs_posMax_sub (-d) (-d')
  have : ‖-d - -d'‖ = ‖d - d'‖ := by rw [← norm_neg]; congr 1; abel
  rw [this] at h2
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem kh_posMax_loc {d0 : Fin n → ℝ} (h0 : ∀ i, d0 i ≠ 0)
    (h1 : ∀ i j, i ≠ j → d0 i ≠ d0 j) :
    ∃ ℓ : (Fin n → ℝ) →L[ℝ] ℝ, ∀ᶠ d in 𝓝 d0, posMax d = ℓ d := by
  by_cases hp : ∃ i, 0 < d0 i
  · obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ d0
      (by obtain ⟨i, hi⟩ := hp; exact ⟨i, Finset.mem_univ _⟩)
    have hpos : 0 < d0 i0 := by
      obtain ⟨i, hi⟩ := hp; exact hi.trans_le (hi0 i (Finset.mem_univ _))
    have hlt : ∀ j, j ≠ i0 → d0 j < d0 i0 := fun j hj =>
      lt_of_le_of_ne (hi0 j (Finset.mem_univ _)) (h1 j i0 hj)
    refine ⟨ContinuousLinearMap.proj i0, ?_⟩
    have e1 : ∀ᶠ d in 𝓝 d0, 0 < d i0 :=
      (continuous_apply i0).continuousAt.eventually (lt_mem_nhds hpos)
    have e2 : ∀ᶠ d in 𝓝 d0, ∀ j, j ≠ i0 → d j < d i0 := by
      refine Filter.eventually_all.2 fun j => ?_
      by_cases hj : j = i0
      · exact Filter.Eventually.of_forall fun d h => absurd hj h
      · have : ∀ᶠ d in 𝓝 d0, d j < d i0 :=
          (continuous_apply j).continuousAt.eventually_lt (continuous_apply i0).continuousAt
            (hlt j hj)
        exact this.mono fun d hd _ => hd
    filter_upwards [e1, e2] with d hd1 hd2
    rw [kh_posMax_eq i0 hd1.le fun j => by
      by_cases hj : j = i0
      · rw [hj]
      · exact (hd2 j hj).le]
    simp
  · push_neg at hp
    refine ⟨0, ?_⟩
    have : ∀ᶠ d in 𝓝 d0, ∀ i, d i < 0 := by
      refine Filter.eventually_all.2 fun i => ?_
      exact (continuous_apply i).continuousAt.eventually (gt_mem_nhds
        (lt_of_le_of_ne (hp i) (h0 i)))
    filter_upwards [this] with d hd
    rw [kh_posMax_eq_zero fun i => (hd i).le]
    simp

theorem kh_lam_loc {d0 : Fin n → ℝ} (h0 : ∀ i, d0 i ≠ 0) (h1 : ∀ i j, i ≠ j → d0 i ≠ d0 j)
    (h2 : ∀ i, d0 i ≠ 1) (h3 : ∀ i, d0 i ≠ -1) (h4 : ∀ i j, i ≠ j → d0 i - d0 j ≠ 1) :
    ∃ (ℓ : (Fin n → ℝ) →L[ℝ] ℝ) (c : ℝ), ∀ᶠ d in 𝓝 d0,
      max 0 (1 - posMax d - posMax (-d)) = ℓ d + c := by
  obtain ⟨ℓ1, hℓ1⟩ := kh_posMax_loc h0 h1
  obtain ⟨ℓ2, hℓ2⟩ := kh_posMax_loc (d0 := -d0) (fun i => by simpa using h0 i)
    (fun i j hij => by simpa using h1 i j hij)
  have hℓ2' : ∀ᶠ d in 𝓝 d0, posMax (-d) = ℓ2 (-d) := (continuous_neg.tendsto d0).eventually hℓ2
  have hA : 1 - ℓ1 d0 + ℓ2 d0 ≠ 0 := by
    have e1 := hℓ1.self_of_nhds
    have e2 := hℓ2.self_of_nhds
    have e3 : 1 - ℓ1 d0 + ℓ2 d0 = 1 - posMax d0 - posMax (-d0) := by
      rw [e1, e2, map_neg]; ring
    rw [e3]
    rcases kh_posMax_cases d0 with hp | ⟨i, hi⟩ <;> rcases kh_posMax_cases (-d0) with hq | ⟨j, hj⟩
    · rw [hp, hq]; norm_num
    · rw [hp, hj]; simp only [Pi.neg_apply]; intro h; apply h3 j; linarith
    · rw [hq, hi]; intro h; apply h2 i; linarith
    · rw [hi, hj]; simp only [Pi.neg_apply]
      by_cases hij : i = j
      · subst hij; norm_num
      · intro h; apply h4 i j hij; linarith
  have hev : ∀ᶠ d in 𝓝 d0, max 0 (1 - posMax d - posMax (-d)) = max 0 (1 - ℓ1 d + ℓ2 d) := by
    filter_upwards [hℓ1, hℓ2'] with d a b
    rw [a, b, map_neg, sub_neg_eq_add]
  have hg : Continuous fun d : Fin n → ℝ => 1 - ℓ1 d + ℓ2 d := by fun_prop
  rcases lt_or_gt_of_ne hA with hneg | hpos
  · refine ⟨0, 0, ?_⟩
    have : ∀ᶠ d in 𝓝 d0, 1 - ℓ1 d + ℓ2 d < 0 := hg.continuousAt.eventually (gt_mem_nhds hneg)
    filter_upwards [hev, this] with d a b
    rw [a, max_eq_left b.le]; simp
  · refine ⟨ℓ2 - ℓ1, 1, ?_⟩
    have : ∀ᶠ d in 𝓝 d0, 0 < 1 - ℓ1 d + ℓ2 d := hg.continuousAt.eventually (lt_mem_nhds hpos)
    filter_upwards [hev, this] with d a b
    rw [a, max_eq_right b.le]; simp; ring

theorem kh_null_plane (v : E) (hv : v ≠ 0) (c : ℝ) : volume {x : E | ⟪v, x⟫ = c} = 0 := by
  have hvv : ⟪v, v⟫ ≠ 0 := by simpa using hv
  have hne : (ℝ ∙ v)ᗮ ≠ ⊤ := by
    intro h
    have : v ∈ (ℝ ∙ v)ᗮ := h ▸ Submodule.mem_top
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at this
    exact hvv this
  have h0 := Measure.addHaar_submodule volume _ hne
  have : {x : E | ⟪v, x⟫ = c} = (fun x => x + (-(c / ⟪v, v⟫)) • v) ⁻¹' ((ℝ ∙ v)ᗮ : Set E) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_preimage, SetLike.mem_coe,
      Submodule.mem_orthogonal_singleton_iff_inner_right, inner_add_right, inner_smul_right]
    field_simp
    constructor <;> intro h <;> linarith
  rw [this, measure_preimage_add_right]; exact h0

/-- The exceptional set: `tᵢ ∈ ℤ` or `tᵢ − tⱼ ∈ ℤ`. -/
def kh_Z (e : OrthonormalBasis (Fin n) ℝ E) (a b : Fin n → ℝ) (N : Fin n → ℕ) : Set E :=
  {x | (∃ i, ∃ m : ℤ, gridCoord e a b N i x = m) ∨
    ∃ i j, i ≠ j ∧ ∃ m : ℤ, gridCoord e a b N i x - gridCoord e a b N j x = m}

variable (e a b N) in
/-- the linear part of `x ↦ (tᵢ)ᵢ`. -/
noncomputable def kh_A : E →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i => (Ref.meshH (a i) (b i) (N i))⁻¹ • innerSL ℝ (e i)

theorem kh_A_apply (y : E) (i : Fin n) :
    kh_A e a b N y i = (Ref.meshH (a i) (b i) (N i))⁻¹ * ⟪e i, y⟫ := by
  simp [kh_A]

theorem kh_T_eq (z : Node N) (y : E) :
    (fun i => gridCoord e a b N i y - (z i : ℝ)) =
      kh_A e a b N y + fun i => -a i / Ref.meshH (a i) (b i) (N i) - (z i : ℝ) := by
  funext i
  simp only [gridCoord, Ref.coord, Pi.add_apply, kh_A_apply]
  ring

theorem kh_volume_Z (hab : ∀ i, a i < b i) (hN : ∀ i, 0 < N i) :
    volume (kh_Z e a b N) = 0 := by
  have hh : ∀ i, Ref.meshH (a i) (b i) (N i) ≠ 0 := fun i => (Ref.meshH_pos (hab i) (hN i)).ne'
  have h1 : ∀ (i : Fin n) (m : ℤ), volume {x : E | gridCoord e a b N i x = m} = 0 := by
    intro i m
    have hv : (Ref.meshH (a i) (b i) (N i))⁻¹ • e i ≠ 0 :=
      smul_ne_zero (inv_ne_zero (hh i)) (e.orthonormal.ne_zero i)
    refine measure_mono_null (fun x hx => ?_)
      (kh_null_plane _ hv (m + a i / Ref.meshH (a i) (b i) (N i)))
    simp only [Set.mem_setOf_eq, gridCoord, Ref.coord] at hx ⊢
    rw [inner_smul_left]
    simp only [conj_trivial]
    simp only [sub_div, div_eq_inv_mul] at hx ⊢
    linarith
  have h2 : ∀ (i j : Fin n), i ≠ j → ∀ (m : ℤ),
      volume {x : E | gridCoord e a b N i x - gridCoord e a b N j x = m} = 0 := by
    intro i j hij m
    have hv : (Ref.meshH (a i) (b i) (N i))⁻¹ • e i - (Ref.meshH (a j) (b j) (N j))⁻¹ • e j
        ≠ 0 := by
      intro h
      have := congrArg (fun w => ⟪e i, w⟫) h
      simp [inner_sub_right, inner_smul_right, e.orthonormal.inner_eq_zero hij, hh i] at this
    refine measure_mono_null (fun x hx => ?_)
      (kh_null_plane _ hv (m + a i / Ref.meshH (a i) (b i) (N i)
        - a j / Ref.meshH (a j) (b j) (N j)))
    simp only [Set.mem_setOf_eq, gridCoord, Ref.coord] at hx ⊢
    rw [inner_sub_left, inner_smul_left, inner_smul_left]
    simp only [conj_trivial]
    simp only [div_eq_inv_mul, mul_sub] at hx ⊢
    linarith
  have hsub : kh_Z e a b N ⊆ (⋃ i, ⋃ m : ℤ, {x : E | gridCoord e a b N i x = m}) ∪
      ⋃ i, ⋃ j, ⋃ (_ : i ≠ j), ⋃ m : ℤ,
        {x : E | gridCoord e a b N i x - gridCoord e a b N j x = m} := by
    rintro x (⟨i, m, hm⟩ | ⟨i, j, hij, m, hm⟩)
    · exact Or.inl (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨m, hm⟩⟩)
    · exact Or.inr (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨j, Set.mem_iUnion.2 ⟨hij,
        Set.mem_iUnion.2 ⟨m, hm⟩⟩⟩⟩)
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · exact measure_iUnion_null fun i => measure_iUnion_null fun m => h1 i m
  · exact measure_iUnion_null fun i => measure_iUnion_null fun j =>
      measure_iUnion_null fun hij => measure_iUnion_null fun m => h2 i j hij m

theorem kh_eq_lam (z : Node N) (y : E) :
    kuhnHat e a b N z y = max 0 (1 - posMax (fun i => gridCoord e a b N i y - (z i : ℝ)) -
      posMax (-fun i => gridCoord e a b N i y - (z i : ℝ))) := by
  unfold kuhnHat
  congr 3
  funext i
  simp

theorem kh_lipschitz (z : Node N) : ∃ K, LipschitzWith K (kuhnHat e a b N z) := by
  refine ⟨2 * ‖kh_A e a b N‖₊, LipschitzWith.of_dist_le_mul fun y y' => ?_⟩
  simp only [Real.dist_eq]
  rw [kh_eq_lam, kh_eq_lam, kh_T_eq, kh_T_eq]
  refine (kh_abs_lam_sub _ _).trans ?_
  have : ‖(kh_A e a b N y + fun i => -a i / Ref.meshH (a i) (b i) (N i) - (z i : ℝ)) -
      (kh_A e a b N y' + fun i => -a i / Ref.meshH (a i) (b i) (N i) - (z i : ℝ))‖ ≤
      ‖kh_A e a b N‖ * ‖y - y'‖ := by
    rw [add_sub_add_right_eq_sub, ← map_sub]
    exact (kh_A e a b N).le_opNorm _
  rw [dist_eq_norm]
  push_cast
  nlinarith [this]

theorem kh_locAff (hab : ∀ i, a i < b i) (hN : ∀ i, 0 < N i) (z : Node N) {x : E}
    (hx : x ∉ kh_Z e a b N) :
    ∃ (L : E →L[ℝ] ℝ) (c : ℝ), ∀ᶠ y in 𝓝 x, kuhnHat e a b N z y = L y + c := by
  have hTc : Continuous fun y : E => fun i => gridCoord e a b N i y - (z i : ℝ) := by
    refine continuous_pi fun i => ?_
    simp only [gridCoord, Ref.coord]; fun_prop
  have hint : ∀ i, ∀ m : ℤ, gridCoord e a b N i x ≠ m := fun i m h => hx (Or.inl ⟨i, m, h⟩)
  have hint2 : ∀ i j, i ≠ j → ∀ m : ℤ, gridCoord e a b N i x - gridCoord e a b N j x ≠ m :=
    fun i j hij m h => hx (Or.inr ⟨i, j, hij, m, h⟩)
  obtain ⟨ℓ, c, hℓ⟩ := kh_lam_loc (d0 := fun i => gridCoord e a b N i x - (z i : ℝ))
    (fun i h => hint i ((z i : ℕ) : ℤ) (by push_cast; linarith))
    (fun i j hij h => hint2 i j hij (((z i : ℕ) : ℤ) - ((z j : ℕ) : ℤ)) (by push_cast; linarith))
    (fun i h => hint i (((z i : ℕ) : ℤ) + 1) (by push_cast; linarith))
    (fun i h => hint i (((z i : ℕ) : ℤ) - 1) (by push_cast; linarith))
    (fun i j hij h => hint2 i j hij (1 + ((z i : ℕ) : ℤ) - ((z j : ℕ) : ℤ))
      (by push_cast; linarith))
  refine ⟨ℓ.comp (kh_A e a b N),
    ℓ (fun i => -a i / Ref.meshH (a i) (b i) (N i) - (z i : ℝ)) + c, ?_⟩
  filter_upwards [hTc.continuousAt.eventually hℓ] with y hy
  rw [kh_eq_lam]
  refine hy.trans ?_
  rw [kh_T_eq, map_add]
  simp only [ContinuousLinearMap.comp_apply]
  ring

theorem kuhnHat_nonneg (z : Node N) (x : E) : 0 ≤ kuhnHat e a b N z x := le_max_left _ _

theorem isPiecewiseAffine_kuhnHat (hab : ∀ i, a i < b i) (hN : ∀ i, 0 < N i) (z : Node N) :
    IsPiecewiseAffine (kuhnHat e a b N z) := by
  refine ⟨kh_lipschitz z, kh_Z e a b N, kh_volume_Z hab hN, fun x hx => ?_⟩
  obtain ⟨L, c, h⟩ := kh_locAff hab hN z hx
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 h
  exact ⟨r, hr, L, c, hb⟩


/-- `max(0, maxᵢ∈J vᵢ)`. -/
noncomputable def kh_P (J : Finset (Fin n)) (f : Fin n → ℝ) : ℝ :=
  ((J.sup fun i => (f i).toNNReal : NNReal) : ℝ)

theorem kh_P_insert {k : Fin n} {J : Finset (Fin n)} (f : Fin n → ℝ) :
    kh_P (insert k J) f = max (max (f k) 0) (kh_P J f) := by
  unfold kh_P
  rw [Finset.sup_insert, NNReal.coe_max, Real.coe_toNNReal']

theorem kh_P_congr {J : Finset (Fin n)} {f g : Fin n → ℝ} (h : ∀ i ∈ J, f i = g i) :
    kh_P J f = kh_P J g := by
  unfold kh_P
  congr 1
  exact Finset.sup_congr rfl fun i hi => by rw [h i hi]

theorem kh_P_nonneg (J : Finset (Fin n)) (f : Fin n → ℝ) : 0 ≤ kh_P J f := NNReal.coe_nonneg _

theorem kh_P_univ (f : Fin n → ℝ) : kh_P Finset.univ f = posMax f := rfl

theorem kh_key (p q v : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    max 0 (1 - max (max (v - 0) 0) p - max (max (0 - v) 0) q) +
      max 0 (1 - max (max (v - 1) 0) p - max (max (1 - v) 0) q) = max 0 (1 - p - q) := by
  have e1 : max (max (v - 0) 0) p = max v p := by rw [sub_zero, max_eq_left hv0]
  have e2 : max (max (0 - v) 0) q = q := by
    rw [zero_sub, max_eq_right (show -v ≤ 0 by linarith), max_eq_right hq]
  have e3 : max (max (v - 1) 0) p = p := by
    rw [max_eq_right (show v - 1 ≤ 0 by linarith), max_eq_right hp]
  have e4 : max (max (1 - v) 0) q = max (1 - v) q := by rw [max_eq_left (show (0:ℝ) ≤ 1 - v by linarith)]
  rw [e1, e2, e3, e4]
  simp only [max_def]
  split_ifs <;> linarith

/-- The combinatorial identity behind the partition of unity. -/
theorem kh_sum_powerset (u : Fin n → ℝ) (hu0 : ∀ i, 0 ≤ u i) (hu1 : ∀ i, u i ≤ 1)
    (J : Finset (Fin n)) :
    ∑ S ∈ J.powerset, max 0 (1 - kh_P J (fun i => u i - if i ∈ S then 1 else 0) -
      kh_P J (fun i => (if i ∈ S then 1 else 0) - u i)) = 1 := by
  induction J using Finset.induction_on with
  | empty => simp [kh_P]
  | insert k J hk ih =>
    rw [Finset.sum_powerset_insert hk]
    refine Eq.trans ?_ ih
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hSJ := Finset.mem_powerset.1 hS
    have hkS : k ∉ S := fun h => hk (hSJ h)
    have hk1 : k ∈ insert k S := Finset.mem_insert_self _ _
    have c1 : kh_P J (fun i => u i - if i ∈ insert k S then 1 else 0) =
        kh_P J (fun i => u i - if i ∈ S then 1 else 0) :=
      kh_P_congr fun i hi => by
        have : i ≠ k := fun h => hk (h ▸ hi)
        simp [this]
    have c2 : kh_P J (fun i => (if i ∈ insert k S then 1 else 0) - u i) =
        kh_P J (fun i => (if i ∈ S then 1 else 0) - u i) :=
      kh_P_congr fun i hi => by
        have : i ≠ k := fun h => hk (h ▸ hi)
        simp [this]
    simp only [kh_P_insert]
    rw [c1, c2]
    simp only [if_pos hk1, if_neg hkS]
    have hp := kh_P_nonneg J (fun i => u i - if i ∈ S then 1 else 0)
    have hq := kh_P_nonneg J (fun i => (if i ∈ S then 1 else 0) - u i)
    generalize kh_P J (fun i => u i - if i ∈ S then 1 else 0) = p at *
    generalize kh_P J (fun i => (if i ∈ S then 1 else 0) - u i) = q at *
    exact kh_key p q (u k) hp hq (hu0 k) (hu1 k)

theorem kh_sum_hat (hab : ∀ i, a i < b i) (hN : ∀ i, 0 < N i) {x : E}
    (hx : x ∈ box e a b) : ∑ z : Node N, kuhnHat e a b N z x = 1 := by
  have ht : ∀ i, 0 < gridCoord e a b N i x ∧ gridCoord e a b N i x < N i := fun i =>
    ⟨(Ref.coord_mem_Ioo (hab i) (hN i) (hx i)).1, (Ref.coord_mem_Ioo (hab i) (hN i) (hx i)).2⟩
  set t : Fin n → ℝ := fun i => gridCoord e a b N i x with htdef
  set c : Fin n → ℕ := fun i => ⌊t i⌋₊ with hcdef
  have hc : ∀ i, c i < N i := fun i => (Nat.floor_lt (ht i).1.le).2 (ht i).2
  have hc1 : ∀ i, (c i : ℝ) ≤ t i := fun i => Nat.floor_le (ht i).1.le
  have hc2 : ∀ i, t i < c i + 1 := fun i => Nat.lt_floor_add_one _
  let zS : Finset (Fin n) → Node N := fun S i =>
    ⟨c i + if i ∈ S then 1 else 0, by have := hc i; split_ifs <;> omega⟩
  have hzS : ∀ S i, ((zS S i : ℕ) : ℝ) = c i + if i ∈ S then 1 else 0 := by
    intro S i
    simp only [zS]
    split_ifs <;> simp
  have hkh : ∀ S, kuhnHat e a b N (zS S) x = max 0 (1 -
      kh_P Finset.univ (fun i => (t i - c i) - if i ∈ S then 1 else 0) -
      kh_P Finset.univ (fun i => (if i ∈ S then 1 else 0) - (t i - c i))) := by
    intro S
    have e1 : (fun i => gridCoord e a b N i x - (zS S i : ℝ)) =
        fun i => (t i - c i) - if i ∈ S then 1 else 0 := by
      funext i; rw [hzS]; simp only [htdef]; ring
    have e2 : (fun i => (zS S i : ℝ) - gridCoord e a b N i x) =
        fun i => (if i ∈ S then 1 else 0) - (t i - c i) := by
      funext i; rw [hzS]; simp only [htdef]; ring
    unfold kuhnHat
    rw [e1, e2]
    rfl
  have hu : ∀ i, 0 ≤ t i - c i ∧ t i - c i ≤ 1 := fun i =>
    ⟨by linarith [hc1 i], by linarith [hc2 i]⟩
  have hsumS : ∑ S : Finset (Fin n), kuhnHat e a b N (zS S) x = 1 := by
    simp_rw [hkh]
    have := kh_sum_powerset (fun i => t i - c i) (fun i => (hu i).1) (fun i => (hu i).2)
      Finset.univ
    rwa [Finset.powerset_univ] at this
  have hinj : Function.Injective zS := by
    intro S S' h
    ext i
    have := congrArg (fun z : Node N => (z i : ℕ)) h
    simp only [zS] at this
    by_cases h1 : i ∈ S <;> by_cases h2 : i ∈ S' <;> simp_all
  have hsupp : ∀ z : Node N, z ∉ Finset.univ.image zS → kuhnHat e a b N z x = 0 := by
    intro z hz
    by_contra hne
    have hpos : 0 < 1 - posMax (fun i => gridCoord e a b N i x - (z i : ℝ)) -
        posMax (fun i => (z i : ℝ) - gridCoord e a b N i x) := by
      by_contra hle
      push Not at hle
      exact hne (max_eq_left hle)
    apply hz
    have hb : ∀ i, (c i : ℝ) ≤ z i ∧ (z i : ℝ) ≤ c i + 1 := by
      intro i
      have h1 := kh_le_posMax (fun i => gridCoord e a b N i x - (z i : ℝ)) i
      have h2 := kh_le_posMax (fun i => (z i : ℝ) - gridCoord e a b N i x) i
      have h3 := kh_posMax_nonneg (fun i => gridCoord e a b N i x - (z i : ℝ))
      have h4 := kh_posMax_nonneg (fun i => (z i : ℝ) - gridCoord e a b N i x)
      have h5 : (z i : ℝ) < c i + 2 := by linarith [hc2 i]
      have h6 : (c i : ℝ) - 1 < z i := by linarith [hc1 i]
      have h5' : (z i : ℕ) < c i + 2 := by exact_mod_cast h5
      have h6' : c i < (z i : ℕ) + 1 := by
        have : ((c i : ℕ) : ℝ) < z i + 1 := by linarith
        exact_mod_cast this
      have : c i ≤ (z i : ℕ) := by omega
      have h7 : (z i : ℕ) ≤ c i + 1 := by omega
      exact ⟨by exact_mod_cast this, by exact_mod_cast h7⟩
    refine Finset.mem_image.2 ⟨Finset.univ.filter fun i => (z i : ℕ) = c i + 1,
      Finset.mem_univ _, ?_⟩
    funext i
    apply Fin.ext
    have h1 : (c i : ℝ) ≤ z i := (hb i).1
    have h2 : (z i : ℝ) ≤ c i + 1 := (hb i).2
    have h1' : c i ≤ (z i : ℕ) := by exact_mod_cast h1
    have h2' : (z i : ℕ) ≤ c i + 1 := by exact_mod_cast h2
    simp only [zS, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h <;> omega
  calc ∑ z : Node N, kuhnHat e a b N z x = ∑ z ∈ Finset.univ.image zS, kuhnHat e a b N z x :=
        (Finset.sum_subset (Finset.subset_univ _) (fun z _ hz => hsupp z hz)).symm
    _ = ∑ S : Finset (Fin n), kuhnHat e a b N (zS S) x :=
        Finset.sum_image fun S _ S' _ h => hinj h
    _ = 1 := hsumS

/-- The value at a node. -/
theorem kuhnHat_node (z z' : Node N) (x : E) (hx : ∀ i, gridCoord e a b N i x = z' i) :
    kuhnHat e a b N z x = if z = z' then 1 else 0 := by
  simp only [kuhnHat, hx]
  split_ifs with h
  · subst h
    have h0 : posMax (fun i => (z i : ℝ) - z i) = 0 := kh_posMax_eq_zero fun i => by simp
    rw [h0]
    norm_num
  · obtain ⟨i, hi⟩ : ∃ i, z i ≠ z' i := by
      by_contra hc
      push Not at hc
      exact h (funext hc)
    have hne : (z i : ℕ) ≠ z' i := fun h => hi (Fin.ext h)
    apply max_eq_left
    have h1 := kh_le_posMax (fun i => (z' i : ℝ) - z i) i
    have h2 := kh_le_posMax (fun i => (z i : ℝ) - z' i) i
    have h3 := kh_posMax_nonneg (fun i => (z' i : ℝ) - z i)
    have h4 := kh_posMax_nonneg (fun i => (z i : ℝ) - z' i)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : ((z i : ℕ) : ℝ) + 1 ≤ z' i := by exact_mod_cast hlt
      linarith
    · have : ((z' i : ℕ) : ℝ) + 1 ≤ z i := by exact_mod_cast hgt
      linarith

/-- **Partition of unity** on the box. -/
theorem sum_kuhnHat (hab : ∀ i, a i < b i) (hN : ∀ i, 0 < N i) {x : E}
    (hx : x ∈ box e a b) : ∑ z : Node N, kuhnHat e a b N z x = 1 :=
  kh_sum_hat hab hN hx

/-- The hats are jointly affine near almost every point of the box, so their gradients sum to
zero almost everywhere on the box. -/
theorem ae_sum_gradF_kuhnHat (hab : ∀ i, a i < b i) (hN : ∀ i, 0 < N i) :
    ∀ᵐ x ∂(volume.restrict (box e a b)), ∑ z : Node N, gradF (kuhnHat e a b N z) x = 0 := by
  have hZ := kh_volume_Z (e := e) (a := a) (b := b) (N := N) hab hN
  have h1 : ∀ᵐ x ∂(volume.restrict (box e a b)), x ∈ box e a b :=
    ae_restrict_mem (isOpen_box e a b).measurableSet
  have h2 : ∀ᵐ x ∂(volume.restrict (box e a b)), x ∉ kh_Z e a b N :=
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hZ)
  filter_upwards [h1, h2] with x hxb hxZ
  have hloc : ∀ z : Node N, ∃ (L : E →L[ℝ] ℝ) (c : ℝ),
      ∀ᶠ y in 𝓝 x, kuhnHat e a b N z y = L y + c := fun z => kh_locAff hab hN z hxZ
  choose L c hLc using hloc
  have hHas : ∀ z, HasFDerivAt (kuhnHat e a b N z) (L z) x := fun z =>
    ((L z).hasFDerivAt.add_const (c z)).congr_of_eventuallyEq (hLc z)
  have hone : ∀ᶠ y in 𝓝 x, ∑ z, kuhnHat e a b N z y = 1 := by
    have := (isOpen_box e a b).mem_nhds hxb
    filter_upwards [this] with y hy
    exact sum_kuhnHat hab hN hy
  have hsum : HasFDerivAt (fun y => ∑ z, kuhnHat e a b N z y) (∑ z, L z) x :=
    HasFDerivAt.fun_sum fun z _ => hHas z
  have hconst : HasFDerivAt (fun y => ∑ z, kuhnHat e a b N z y) (0 : E →L[ℝ] ℝ) x :=
    (hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq hone
  have hL0 : ∑ z, L z = 0 := hsum.unique hconst
  simp only [gradF, (hHas _).fderiv]
  rw [← map_sum, hL0, map_zero]

end Tensor

end FEEC
