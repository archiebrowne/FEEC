/-
Improved L² estimate for σ on a box.
-/
import FEEC.Fourier.ImprovedSetup

namespace FEEC

namespace Fourier

open MeasureTheory Tensor

local notation "⟪" x ", " y "⟫" => inner ℝ x y

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {n : ℕ}
  (e : OrthonormalBasis (Fin n) ℝ E) {a b : Fin n → ℝ}

section Aux

variable {e}

theorem HΛ_norm_sq {Ω : Set E} {j : ℕ} (w : HΛ Ω j) :
    ‖w‖ ^ 2 = ‖HΛ.toL2 w‖ ^ 2 + ‖HΛ.toL2 (HΛ.d w)‖ ^ 2 := by
  change ‖w.1‖ ^ 2 = _
  rw [WithLp.prod_norm_sq_eq_of_L2]
  rfl

theorem norm_toL2_le {Ω : Set E} {j : ℕ} (w : HΛ Ω j) : ‖HΛ.toL2 w‖ ≤ ‖w‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [HΛ_norm_sq w]; nlinarith [sq_nonneg ‖HΛ.toL2 (HΛ.d w)‖]

theorem norm_toL2_d_le {Ω : Set E} {j : ℕ} (w : HΛ Ω j) : ‖HΛ.toL2 (HΛ.d w)‖ ≤ ‖w‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [HΛ_norm_sq w]; nlinarith [sq_nonneg ‖HΛ.toL2 w‖]

theorem norm_eq_of_d_eq_zero {Ω : Set E} {j : ℕ} (w : HΛ Ω j) (hw : HΛ.d w = 0) :
    ‖w‖ = ‖HΛ.toL2 w‖ := by
  have := HΛ_norm_sq w
  simp only [hw, map_zero, norm_zero] at this
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by simpa using this)

theorem proj_d_comm (hab : ∀ i, a i < b i) {N : Fin n → ℕ} (hN : ∀ i, 0 < N i) (j : ℕ)
    (w : HΛ (box e a b) j) :
    HΛ.d ((projection e hab hN).π j w) = (projection e hab hN).π (j + 1) (HΛ.d w) :=
  ((projection e hab hN).comm j w).symm

set_option maxHeartbeats 400000 in
theorem proj_d_eq_zero (hab : ∀ i, a i < b i) {N : Fin n → ℕ} (hN : ∀ i, 0 < N i) (j : ℕ)
    (w : HΛ (box e a b) j) (hw : HΛ.d w = 0) :
    HΛ.d ((projection e hab hN).π j w) = 0 := by
  have h1 := ((projection e hab hN).comm j w)
  have h0 : (projection e hab hN).π (j + 1) (HΛ.d w) = 0 := by
    rw [hw, map_zero]
  exact h1.symm.trans h0

theorem exists_split_gap {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] (Z : Submodule ℝ V) (hZc : IsClosed (Z : Set V))
    (Vh : Submodule ℝ V) (π : V →L[ℝ] V) (hmem : ∀ v, π v ∈ Vh)
    (hid : ∀ v ∈ Vh, π v = v) (hZ : ∀ z ∈ Z, π z ∈ Z) {x : V} (hx : x ∈ Vh)
    (hperp : ∀ z ∈ Z, z ∈ Vh → ⟪x, z⟫ = 0) :
    ∃ P y : V, x = y + P ∧ P ∈ Z ∧ y ∈ Zᗮ ∧ ‖P‖ ≤ ‖π y - y‖ := by
  haveI : CompleteSpace Z := hZc.completeSpace_coe
  refine ⟨Z.starProjection x, x - Z.starProjection x, by abel,
    Submodule.starProjection_apply_mem Z x, Submodule.sub_starProjection_mem_orthogonal x, ?_⟩
  exact norm_starProjection_le_of_perp Z Vh π hmem hid hZ hx hperp

set_option maxHeartbeats 400000 in
theorem split_sigmah (hab : ∀ i, a i < b i) {N : Fin n → ℕ} (hN : ∀ i, 0 < N i) {k : ℕ}
    (x : HΛ (box e a b) k) (hxV : x ∈ (subcomplex e hab hN).carrier k)
    (hperp : ∀ τ : (subcomplex e hab hN).carrier k, HΛ.d (τ : HΛ (box e a b) k) = 0 →
      ⟪x, (τ : HΛ (box e a b) k)⟫ = 0) :
    ∃ P y : HΛ (box e a b) k, HΛ.d P = 0 ∧ y ∈ (LinearMap.ker
      (HΛ.d : HΛ (box e a b) k →L[ℝ] HΛ (box e a b) (k + 1)).toLinearMap)ᗮ ∧
      HΛ.d y = HΛ.d x ∧ x = y + P ∧
      ‖P‖ ≤ ‖HΛ.toL2 y - HΛ.toL2 ((projection e hab hN).π k y)‖ := by
  obtain ⟨Z, hZ⟩ : ∃ Z : Submodule ℝ (HΛ (box e a b) k), Z =
    LinearMap.ker (HΛ.d : HΛ (box e a b) k →L[ℝ] HΛ (box e a b) (k + 1)).toLinearMap :=
    ⟨_, rfl⟩
  have hZc : IsClosed (Z : Set (HΛ (box e a b) k)) := by
    rw [hZ]
    exact ContinuousLinearMap.isClosed_ker (HΛ.d : HΛ (box e a b) k →L[ℝ] HΛ (box e a b) (k + 1))
  have hmemZ : ∀ z, z ∈ Z ↔ HΛ.d z = 0 := fun z => by simp [hZ]
  have hZπ : ∀ z ∈ Z, (projection e hab hN).π k z ∈ Z := fun z hz =>
    (hmemZ _).2 (proj_d_eq_zero hab hN k z ((hmemZ z).1 hz))
  obtain ⟨P, y, hxy, hPZ, hyperp, hgap⟩ :=
    exists_split_gap Z hZc ((subcomplex e hab hN).carrier k) ((projection e hab hN).π k)
      ((projection e hab hN).π_mem k) ((projection e hab hN).π_id k) hZπ hxV
      (fun z hz hzV => hperp ⟨z, hzV⟩ ((hmemZ z).1 hz))
  have hdP : HΛ.d P = 0 := (hmemZ _).1 hPZ
  have hdy : HΛ.d y = HΛ.d x := by
    have h2 : HΛ.d x = HΛ.d y + HΛ.d P := by
      rw [hxy]
      exact (HΛ.d : HΛ (box e a b) k →L[ℝ] HΛ (box e a b) (k + 1)).map_add y P
    rw [h2, hdP, add_zero]
  have hdxV : HΛ.d x ∈ (subcomplex e hab hN).carrier (k + 1) :=
    (subcomplex e hab hN).map_d k x hxV
  have hd0 : HΛ.d ((projection e hab hN).π k y - y) = 0 := by
    rw [map_sub, proj_d_comm hab hN k y, hdy, (projection e hab hN).π_id (k + 1) _ hdxV, sub_self]
  refine ⟨P, y, hdP, by rw [← hZ]; exact hyperp, hdy, hxy, ?_⟩
  rw [norm_eq_of_d_eq_zero _ hd0, map_sub, norm_sub_rev] at hgap
  exact hgap

theorem approx_perp (hab : ∀ i, a i < b i) {N : Fin n → ℕ} (hN : ∀ i, 0 < N i) {j : ℕ}
    (CA h : ℝ) (hCA0 : 0 ≤ CA)
    (hCA : ∀ w : HΛ (box e a b) j, Summable (nTerm e a b (HΛ.toL2 w)) →
      ‖HΛ.toL2 w - HΛ.toL2 ((projection e hab hN).π j w)‖ ≤
        CA * |h| * Real.sqrt (Nsq e a b (HΛ.toL2 w)))
    (y : HΛ (box e a b) j) (hy : y ∈ (LinearMap.ker
      (HΛ.d : HΛ (box e a b) j →L[ℝ] HΛ (box e a b) (j + 1)).toLinearMap)ᗮ) :
    ‖HΛ.toL2 y - HΛ.toL2 ((projection e hab hN).π j y)‖ ≤ CA * |h| * ‖HΛ.toL2 (HΛ.d y)‖ := by
  obtain ⟨hsum, hNsq⟩ := Nsq_le_of_perp hab hy
  refine (hCA y hsum).trans ?_
  gcongr
  refine (Real.sqrt_le_sqrt hNsq).trans ?_
  rw [Real.sqrt_sq (norm_nonneg _)]

set_option maxHeartbeats 400000 in
theorem dual_bound (hab : ∀ i, a i < b i) {N : Fin n → ℕ} (hN : ∀ i, 0 < N i) {k : ℕ}
    (CB h : ℝ) (hCB0 : 0 ≤ CB)
    (hCB : ∀ w : HΛ (box e a b) (k + 1), Summable (nTerm e a b (HΛ.toL2 w)) →
      ‖HΛ.toL2 w - HΛ.toL2 ((projection e hab hN).π (k + 1) w)‖ ≤
        CB * |h| * Real.sqrt (Nsq e a b (HΛ.toL2 w)))
    (z : HΛ (box e a b) k) (hz : z ∈ (LinearMap.ker
      (HΛ.d : HΛ (box e a b) k →L[ℝ] HΛ (box e a b) (k + 1)).toLinearMap)ᗮ)
    (horth : ∀ v ∈ (subcomplex e hab hN).carrier (k + 1), HΛ.d v = 0 →
      ⟪HΛ.toL2 (HΛ.d z), HΛ.toL2 v⟫ = 0) :
    ‖HΛ.toL2 z‖ ≤ CB * |h| * ‖HΛ.toL2 (HΛ.d z)‖ := by
  obtain ⟨r, hr1, hr2, hr3⟩ := exists_dual_of_perp hab hz
  have hdr : HΛ.d ((projection e hab hN).π (k + 1) (HΛ.d r)) = 0 := by
    exact proj_d_eq_zero hab hN (k + 1) (HΛ.d r) ((deRhamComplex (isOpen_box e a b)).d_d k r)
  have hB := horth _ ((projection e hab hN).π_mem (k + 1) (HΛ.d r)) hdr
  have happ2 := hCB (HΛ.d r) hr2
  have hsq2 : Real.sqrt (Nsq e a b (HΛ.toL2 (HΛ.d r))) ≤ ‖HΛ.toL2 z‖ := by
    refine (Real.sqrt_le_sqrt hr3).trans ?_
    rw [Real.sqrt_sq (norm_nonneg _)]
  have hz2 : ‖HΛ.toL2 z‖ ^ 2 ≤
      ‖HΛ.toL2 (HΛ.d z)‖ * (CB * |h| * ‖HΛ.toL2 z‖) := by
    calc ‖HΛ.toL2 z‖ ^ 2 = ⟪HΛ.toL2 (HΛ.d z), HΛ.toL2 (HΛ.d r)⟫ := hr1
      _ = ⟪HΛ.toL2 (HΛ.d z), HΛ.toL2 (HΛ.d r) -
            HΛ.toL2 ((projection e hab hN).π (k + 1) (HΛ.d r))⟫ := by
        rw [inner_sub_right, hB, sub_zero]
      _ ≤ ‖HΛ.toL2 (HΛ.d z)‖ * ‖HΛ.toL2 (HΛ.d r) -
            HΛ.toL2 ((projection e hab hN).π (k + 1) (HΛ.d r))‖ := real_inner_le_norm _ _
      _ ≤ ‖HΛ.toL2 (HΛ.d z)‖ * (CB * |h| * ‖HΛ.toL2 z‖) := by
        gcongr
        exact happ2.trans (by gcongr)
  rcases (norm_nonneg (HΛ.toL2 z)).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · nlinarith

set_option maxHeartbeats 400000 in
theorem exists_sigma_error_aux (hab : ∀ i, a i < b i) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (N : Fin n → ℕ) (hN : ∀ i, 0 < N i) (h : ℝ)
      (_ : ∀ i, Ref.meshH (a i) (b i) (N i) ≤ h) (f : L2Form (box e a b) (k + 1))
      (σ : HΛ (box e a b) k) (u p : HΛ (box e a b) (k + 1))
      (_ : ((deRhamComplex (isOpen_box e a b)).segment k).IsSolution f σ u p)
      (σh : (subcomplex e hab hN).carrier k) (uh ph : (subcomplex e hab hN).carrier (k + 1))
      (_ : ((subcomplex e hab hN).segment k).toShort.IsSolution f σh uh ph),
      ‖HΛ.toL2 σ - HΛ.toL2 (σh : HΛ (box e a b) k)‖ ≤ C * |h| * ‖f‖ := by
  obtain ⟨CS, hCS0, hCS⟩ := exists_stability (e := e) hab k
  obtain ⟨CA, hCA0, hCA⟩ := exists_approx_HΛ (e := e) hab k
  obtain ⟨CB, hCB0, hCB⟩ := exists_approx_HΛ (e := e) hab (k + 1)
  refine ⟨CA * CS + 2 * CB * CS, by positivity, ?_⟩
  intro N hN h hh f σ u p hs σh uh ph hsh
  obtain ⟨hS1, hS2⟩ := hCS N hN f σ u p hs σh uh ph hsh
  have hσ : ‖σ‖ ≤ CS * ‖f‖ := by linarith [norm_nonneg u]
  have hσh : ‖(σh : HΛ (box e a b) k)‖ ≤ CS * ‖f‖ := by
    linarith [norm_nonneg (uh : HΛ (box e a b) (k + 1))]
  obtain ⟨P, y, hdP, hyK, hdy, hxy, hP⟩ := split_sigmah hab hN (σh : HΛ (box e a b) k) σh.2
    (fun τ hτ => sigmah_perp hsh τ hτ)
  have hP1 : ‖P‖ ≤ CA * CS * (|h| * ‖f‖) := by
    have h1 := approx_perp hab hN CA h hCA0 (fun w hw => hCA N hN h hh w hw) y hyK
    have h2 : ‖HΛ.toL2 (HΛ.d y)‖ ≤ CS * ‖f‖ := by
      rw [hdy]; exact (norm_toL2_d_le _).trans hσh
    calc ‖P‖ ≤ _ := hP
      _ ≤ _ := h1
      _ ≤ CA * |h| * (CS * ‖f‖) := by gcongr
      _ = CA * CS * (|h| * ‖f‖) := by ring
  have hzperp : σ - y ∈ (LinearMap.ker
      (HΛ.d : HΛ (box e a b) k →L[ℝ] HΛ (box e a b) (k + 1)).toLinearMap)ᗮ :=
    Submodule.sub_mem _ (sigma_mem_perp hs) hyK
  have hdz : HΛ.toL2 (HΛ.d (σ - y)) =
      HΛ.toL2 (HΛ.d σ) - HΛ.toL2 (HΛ.d (σh : HΛ (box e a b) k)) := by
    rw [map_sub, map_sub, hdy]
  have hz3 := dual_bound hab hN CB h hCB0 (fun w hw => hCB N hN h hh w hw) (σ - y) hzperp
    (fun v hv hdv => by
      have hB := error_eq_B hs hsh ⟨v, hv⟩
      simp only [hdv, map_zero, inner_zero_right, add_zero] at hB
      rw [hdz]; exact hB)
  have hdzn : ‖HΛ.toL2 (HΛ.d (σ - y))‖ ≤ 2 * (CS * ‖f‖) := by
    rw [hdz]
    refine (norm_sub_le _ _).trans ?_
    have h1 := (norm_toL2_d_le σ).trans hσ
    have h2 := (norm_toL2_d_le (σh : HΛ (box e a b) k)).trans hσh
    linarith
  have hfin : HΛ.toL2 σ - HΛ.toL2 (σh : HΛ (box e a b) k) =
      HΛ.toL2 (σ - y) - HΛ.toL2 P := by
    rw [map_sub, hxy, map_add]; abel
  rw [hfin]
  refine (norm_sub_le _ _).trans ?_
  have h3 := norm_toL2_le P
  have h4 : ‖HΛ.toL2 (σ - y)‖ ≤ CB * |h| * (2 * (CS * ‖f‖)) :=
    hz3.trans (by gcongr)
  nlinarith

end Aux

/-- **Improved estimate for `σ`.** -/
theorem exists_sigma_error_le (hab : ∀ i, a i < b i) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (N : Fin n → ℕ) (hN : ∀ i, 0 < N i) (h : ℝ)
      (_ : ∀ i, Ref.meshH (a i) (b i) (N i) ≤ h) (f : L2Form (box e a b) (k + 1))
      (σ : HΛ (box e a b) k) (u p : HΛ (box e a b) (k + 1))
      (_ : ((deRhamComplex (isOpen_box e a b)).segment k).IsSolution f σ u p)
      (σh : (subcomplex e hab hN).carrier k) (uh ph : (subcomplex e hab hN).carrier (k + 1))
      (_ : ((subcomplex e hab hN).segment k).toShort.IsSolution f σh uh ph),
      ‖HΛ.toL2 σ - HΛ.toL2 (σh : HΛ (box e a b) k)‖ ≤ C * h * ‖f‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_sigma_error_aux (e := e) hab k
  by_cases hn : n = 0
  · refine ⟨0, le_rfl, ?_⟩
    intro N hN h hh f σ u p hs σh uh ph hsh
    have := hC N hN 0 (fun i => absurd i.2 (by omega)) f σ u p hs σh uh ph hsh
    simpa using this
  · refine ⟨C, hC0, ?_⟩
    intro N hN h hh f σ u p hs σh uh ph hsh
    have hpos : 0 < h := by
      have hn' : 0 < n := Nat.pos_of_ne_zero hn
      exact lt_of_lt_of_le (Ref.meshH_pos (hab ⟨0, hn'⟩) (hN ⟨0, hn'⟩)) (hh ⟨0, hn'⟩)
    have := hC N hN h hh f σ u p hs σh uh ph hsh
    rwa [abs_of_pos hpos] at this

end Fourier

end FEEC
