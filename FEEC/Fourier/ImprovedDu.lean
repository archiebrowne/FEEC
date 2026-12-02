/-
Improved estimate for du on a box.
-/
import FEEC.Fourier.ImprovedSetup

namespace FEEC

namespace Fourier

open MeasureTheory Tensor

local notation "⟪" x ", " y "⟫" => inner ℝ x y

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {n : ℕ}
  (e : OrthonormalBasis (Fin n) ℝ E) {a b : Fin n → ℝ}


section Helpers

variable {e} {j : ℕ}

theorem du_HΛ_norm_sq (x : HΛ (box e a b) j) :
    ‖x‖ ^ 2 = ‖HΛ.toL2 x‖ ^ 2 + ‖HΛ.toL2 (HΛ.d x)‖ ^ 2 := by
  have : ‖x‖ = ‖(x : WithLp 2 (L2Form (box e a b) j × L2Form (box e a b) (j + 1)))‖ := rfl
  rw [this, WithLp.prod_norm_sq_eq_of_L2]
  rfl

theorem du_HΛ_inner (x y : HΛ (box e a b) j) :
    ⟪x, y⟫ = ⟪HΛ.toL2 x, HΛ.toL2 y⟫ + ⟪HΛ.toL2 (HΛ.d x), HΛ.toL2 (HΛ.d y)⟫ := by
  rw [Submodule.coe_inner, WithLp.prod_inner_apply]
  rfl

theorem du_norm_toL2_le (x : HΛ (box e a b) j) : ‖HΛ.toL2 x‖ ≤ ‖x‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [du_HΛ_norm_sq]; nlinarith [sq_nonneg ‖HΛ.toL2 (HΛ.d x)‖]

theorem du_norm_toL2_d_le (x : HΛ (box e a b) j) : ‖HΛ.toL2 (HΛ.d x)‖ ≤ ‖x‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [du_HΛ_norm_sq]; nlinarith [sq_nonneg ‖HΛ.toL2 x‖]

theorem du_norm_eq_toL2 {x : HΛ (box e a b) j} (hx : HΛ.d x = 0) : ‖x‖ = ‖HΛ.toL2 x‖ := by
  have := du_HΛ_norm_sq x
  rw [hx] at this
  simp only [map_zero, norm_zero] at this
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  simpa using this

theorem du_HΛ_d_d (x : HΛ (box e a b) j) : HΛ.d (HΛ.d x) = 0 :=
  (deRhamComplex (isOpen_box e a b)).d_d j x

theorem du_Nsq_eq_zero (hn : n = 0) (w : L2Form (box e a b) j) : Nsq e a b w = 0 := by
  subst hn
  simp [Nsq, nTerm, xi]

end Helpers

section Core

variable {e} {hab : ∀ i, a i < b i} {N : Fin n → ℕ} {hN : ∀ i, 0 < N i}

theorem du_fd_carrier (j : ℕ) : FiniteDimensional ℝ ((subcomplex e hab hN).carrier j) := by
  show FiniteDimensional ℝ (Submodule.span ℝ (Set.range (shapeH (e := e) hab hN j)))
  exact FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

theorem du_completeSpace_ker_aux {j : ℕ} {Z : Submodule ℝ (HΛ (box e a b) j)} (hZ : Z = LinearMap.ker
    (HΛ.d : HΛ (box e a b) j →L[ℝ] HΛ (box e a b) (j + 1)).toLinearMap) : CompleteSpace Z := by
  subst hZ
  exact (ContinuousLinearMap.isClosed_ker
    (HΛ.d : HΛ (box e a b) j →L[ℝ] _)).completeSpace_coe

theorem du_completeSpace_inf_aux {j : ℕ} (Z : Submodule ℝ (HΛ (box e a b) j)) :
    CompleteSpace ↥(Z ⊓ (subcomplex e hab hN).carrier j) := by
  haveI : FiniteDimensional ℝ ((subcomplex e hab hN).carrier j) := du_fd_carrier j
  haveI : FiniteDimensional ℝ ↥(Z ⊓ (subcomplex e hab hN).carrier j) :=
    Submodule.finiteDimensional_inf_right _ _
  exact FiniteDimensional.complete ℝ _

theorem du_sub_proj_mem (k : ℕ)
    (π : (deRhamComplex (isOpen_box e a b)).CochainProjection (subcomplex e hab hN))
    (u uh : HΛ (box e a b) (k + 1)) (huh : uh ∈ (subcomplex e hab hN).carrier (k + 1)) :
    π.π (k + 1) u - uh ∈ (subcomplex e hab hN).carrier (k + 1) :=
  Submodule.sub_mem _ (π.π_mem (k + 1) u) huh

theorem du_real_aux (a b D S ε Q : ℝ) (hε : 0 ≤ ε) (hS : 0 ≤ S) (hQ : 0 ≤ Q) (hD : 0 ≤ D)
    (h : a + (b + D ^ 2) = 0) (ha : |a| ≤ S * (ε * D)) (hb : |b| ≤ Q * D) :
    D ≤ ε * S + Q := by
  have h1 := (abs_le.1 ha).1
  have h2 := (abs_le.1 hb).1
  have h3 : D ^ 2 ≤ (ε * S + Q) * D := by nlinarith
  by_cases hDz : D = 0
  · rw [hDz]; positivity
  · have hpos : 0 < D := lt_of_le_of_ne hD (Ne.symm hDz)
    nlinarith

theorem du_mem_ker {j : ℕ} (x : HΛ (box e a b) j) :
    x ∈ LinearMap.ker (HΛ.d : HΛ (box e a b) j →L[ℝ] HΛ (box e a b) (j + 1)).toLinearMap ↔
      HΛ.d x = 0 := LinearMap.mem_ker

theorem du_d_sub {j : ℕ} (x y : HΛ (box e a b) j) : HΛ.d (x - y) = HΛ.d x - HΛ.d y :=
  (HΛ.d : HΛ (box e a b) j →L[ℝ] _).map_sub x y

theorem du_comm (k : ℕ)
    (π : (deRhamComplex (isOpen_box e a b)).CochainProjection (subcomplex e hab hN))
    (x : HΛ (box e a b) (k + 1)) :
    HΛ.d (π.π (k + 1) x) = π.π (k + 1 + 1) (HΛ.d x) := (π.comm (k + 1) x).symm

set_option maxHeartbeats 400000 in
theorem du_inner_bound (k : ℕ)
    (π : (deRhamComplex (isOpen_box e a b)).CochainProjection (subcomplex e hab hN))
    (ε : ℝ) (s w : HΛ (box e a b) (k + 1)) (hwV : w ∈ ((subcomplex e hab hN).carrier (k + 1)))
    (hs : HΛ.d s = 0)
    (hsB : ∀ v ∈ ((subcomplex e hab hN).carrier (k + 1)), HΛ.d v = 0 → ⟪HΛ.toL2 s, HΛ.toL2 v⟫ = 0)
    (hgap : ∀ y ∈ (LinearMap.ker
        (HΛ.d : HΛ (box e a b) (k + 1) →L[ℝ] HΛ (box e a b) (k + 1 + 1)).toLinearMap)ᗮ,
      HΛ.d y ∈ (subcomplex e hab hN).carrier (k + 1 + 1) →
      ‖y - π.π (k + 1) y‖ ≤ ε * ‖HΛ.toL2 (HΛ.d y)‖) :
    |⟪HΛ.toL2 s, HΛ.toL2 w⟫| ≤ ‖HΛ.toL2 s‖ * (ε * ‖HΛ.toL2 (HΛ.d w)‖) := by
  obtain ⟨Z, hZ⟩ : ∃ Z : Submodule ℝ (HΛ (box e a b) (k + 1)), Z = LinearMap.ker
    (HΛ.d : HΛ (box e a b) (k + 1) →L[ℝ] HΛ (box e a b) (k + 1 + 1)).toLinearMap := ⟨_, rfl⟩
  haveI : CompleteSpace Z := du_completeSpace_ker_aux hZ
  haveI : CompleteSpace ↥(Z ⊓ ((subcomplex e hab hN).carrier (k + 1))) := du_completeSpace_inf_aux Z
  have hmemZ : ∀ x, x ∈ Z ↔ HΛ.d x = 0 := fun x => by rw [hZ]; exact du_mem_ker x
  obtain ⟨D, hD⟩ : ∃ D, D = ‖HΛ.toL2 (HΛ.d w)‖ := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : HΛ (box e a b) (k + 1) →L[ℝ] HΛ (box e a b) (k + 1),
      P = (Z ⊓ ((subcomplex e hab hN).carrier (k + 1))).starProjection := ⟨_, rfl⟩
  have hPmem : P w ∈ Z ⊓ ((subcomplex e hab hN).carrier (k + 1)) := by
    rw [hP]; exact Submodule.starProjection_apply_mem _ _
  have hPZ : HΛ.d (P w) = 0 := (hmemZ _).1 hPmem.1
  have hw'V : w - P w ∈ ((subcomplex e hab hN).carrier (k + 1)) := Submodule.sub_mem _ hwV hPmem.2
  have hdw' : HΛ.d (w - P w) = HΛ.d w := by rw [du_d_sub, hPZ, sub_zero]
  have hperp : ∀ z ∈ Z, z ∈ ((subcomplex e hab hN).carrier (k + 1)) → ⟪w - P w, z⟫ = 0 := by
    intro z hz hzV
    rw [real_inner_comm]
    have h := Submodule.sub_starProjection_mem_orthogonal (K := Z ⊓ ((subcomplex e hab hN).carrier (k + 1))) w
    rw [← hP] at h
    exact (Submodule.mem_orthogonal _ _).1 h z ⟨hz, hzV⟩
  have hZπ : ∀ z ∈ Z, π.π (k + 1) z ∈ Z := by
    intro z hz
    rw [hmemZ, du_comm k π, (hmemZ _).1 hz, (π.π (k + 1 + 1)).map_zero]
  obtain ⟨R, hR⟩ : ∃ R, R = Z.starProjection (w - P w) := ⟨_, rfl⟩
  have hG := norm_starProjection_le_of_perp Z ((subcomplex e hab hN).carrier (k + 1)) (π.π (k + 1)) (π.π_mem _) (π.π_id _) hZπ
    hw'V hperp
  rw [← hR] at hG
  have hRZ : R ∈ Z := by rw [hR]; exact Submodule.starProjection_apply_mem Z _
  obtain ⟨y, hy⟩ : ∃ y, y = (w - P w) - R := ⟨_, rfl⟩
  have hyperp : y ∈ Zᗮ := by
    rw [hy, hR]; exact Submodule.sub_starProjection_mem_orthogonal _
  have hdy : HΛ.d y = HΛ.d w := by
    rw [hy, du_d_sub, (hmemZ _).1 hRZ, sub_zero, hdw']
  have hgy := hgap y (hZ ▸ hyperp) (by
    rw [hdy]
    exact (subcomplex e hab hN).map_d (k + 1) w hwV)
  rw [hdy, ← hD] at hgy
  have hZP : ‖R‖ ≤ ε * D := by
    refine hG.trans ?_
    rw [hy] at hgy
    rw [norm_sub_rev]; exact hgy
  have hsP : ⟪HΛ.toL2 s, HΛ.toL2 (P w)⟫ = 0 := hsB (P w) hPmem.2 hPZ
  have hsy : ⟪HΛ.toL2 s, HΛ.toL2 y⟫ = 0 := by
    have h1 : ⟪s, y⟫ = 0 :=
      (Submodule.mem_orthogonal _ _).1 hyperp s ((hmemZ _).2 hs)
    rw [du_HΛ_inner, hs] at h1
    simpa using h1
  have hsw : ⟪HΛ.toL2 s, HΛ.toL2 w⟫ = ⟪HΛ.toL2 s, HΛ.toL2 R⟫ := by
    have : w = P w + y + R := by rw [hy]; abel
    conv_lhs => rw [this]
    rw [map_add, map_add, inner_add_right, inner_add_right, hsP, hsy]; ring
  rw [hsw, ← hD]
  refine (abs_real_inner_le_norm _ _).trans ?_
  exact mul_le_mul_of_nonneg_left ((du_norm_toL2_le _).trans hZP) (norm_nonneg _)

set_option maxHeartbeats 400000 in
theorem du_core_du (k : ℕ)
    (π : (deRhamComplex (isOpen_box e a b)).CochainProjection (subcomplex e hab hN))
    (ε Q : ℝ) (hε : 0 ≤ ε)
    (s u uh : HΛ (box e a b) (k + 1)) (huh : uh ∈ (subcomplex e hab hN).carrier (k + 1))
    (hs : HΛ.d s = 0)
    (hB : ∀ v ∈ (subcomplex e hab hN).carrier (k + 1),
      ⟪HΛ.toL2 s, HΛ.toL2 v⟫ + ⟪HΛ.toL2 (HΛ.d (u - uh)), HΛ.toL2 (HΛ.d v)⟫ = 0)
    (hgap : ∀ y ∈ (LinearMap.ker
        (HΛ.d : HΛ (box e a b) (k + 1) →L[ℝ] HΛ (box e a b) (k + 1 + 1)).toLinearMap)ᗮ,
      HΛ.d y ∈ (subcomplex e hab hN).carrier (k + 1 + 1) →
      ‖y - π.π (k + 1) y‖ ≤ ε * ‖HΛ.toL2 (HΛ.d y)‖)
    (hQ : ‖HΛ.toL2 (HΛ.d u - π.π (k + 1 + 1) (HΛ.d u))‖ ≤ Q) :
    ‖HΛ.toL2 (HΛ.d (u - uh))‖ ≤ 2 * Q + ε * ‖HΛ.toL2 s‖ := by
  obtain ⟨w, hw⟩ : ∃ w, w = π.π (k + 1) u - uh := ⟨_, rfl⟩
  have hwV : w ∈ ((subcomplex e hab hN).carrier (k + 1)) := by
    rw [hw]; exact du_sub_proj_mem k π u uh huh
  have hdw : HΛ.d w = π.π (k + 1 + 1) (HΛ.d u) - HΛ.d uh := by
    rw [hw, du_d_sub, du_comm k π]
  have hdeu : HΛ.toL2 (HΛ.d (u - uh)) =
      HΛ.toL2 (HΛ.d u - π.π (k + 1 + 1) (HΛ.d u)) + HΛ.toL2 (HΛ.d w) := by
    have h2 : HΛ.d (u - uh) = (HΛ.d u - π.π (k + 1 + 1) (HΛ.d u)) + HΛ.d w :=
      (du_d_sub u uh).trans ((sub_add_sub_cancel _ (π.π (k + 1 + 1) (HΛ.d u)) _).symm.trans
        (congrArg (fun z => (HΛ.d u - π.π (k + 1 + 1) (HΛ.d u)) + z) hdw.symm))
    rw [h2]
    exact (HΛ.toL2 : HΛ (box e a b) (k + 1 + 1) →L[ℝ] _).map_add _ _
  have hsB : ∀ v ∈ ((subcomplex e hab hN).carrier (k + 1)), HΛ.d v = 0 → ⟪HΛ.toL2 s, HΛ.toL2 v⟫ = 0 := by
    intro v hv hv0
    have := hB v hv
    rw [hv0, (HΛ.toL2 : HΛ (box e a b) (k + 1 + 1) →L[ℝ] _).map_zero, inner_zero_right,
      add_zero] at this
    exact this
  have hsw' := du_inner_bound k π ε s w hwV hs hsB hgap
  obtain ⟨D, hD⟩ : ∃ D, D = ‖HΛ.toL2 (HΛ.d w)‖ := ⟨_, rfl⟩
  rw [← hD] at hsw'
  have hqw : |⟪HΛ.toL2 (HΛ.d u - π.π (k + 1 + 1) (HΛ.d u)), HΛ.toL2 (HΛ.d w)⟫| ≤ Q * D := by
    rw [hD]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hQ (norm_nonneg _))
  have hBw := hB w hwV
  rw [hdeu, inner_add_left, real_inner_self_eq_norm_sq, ← hD] at hBw
  have hQ0 : 0 ≤ Q := (norm_nonneg _).trans hQ
  have hD0 : 0 ≤ D := by rw [hD]; exact norm_nonneg _
  have hDle := du_real_aux _ _ D _ ε Q hε (norm_nonneg _) hQ0 hD0 hBw hsw' hqw
  rw [hdeu]
  refine (norm_add_le _ _).trans ?_
  rw [← hD]
  calc _ ≤ Q + (ε * ‖HΛ.toL2 s‖ + Q) := add_le_add hQ hDle
    _ = 2 * Q + ε * ‖HΛ.toL2 s‖ := by ring

end Core

section Main

variable {e} {hab : ∀ i, a i < b i} {N : Fin n → ℕ} {hN : ∀ i, 0 < N i}

theorem du_gap (k : ℕ) (r C1 : ℝ) (hr : 0 ≤ r) (hC1 : 0 ≤ C1)
    (happ : ∀ w : HΛ (box e a b) (k + 1), Summable (nTerm e a b (HΛ.toL2 w)) →
      ‖HΛ.toL2 w - HΛ.toL2 ((projection e hab hN).π (k + 1) w)‖ ≤
        C1 * r * Real.sqrt (Nsq e a b (HΛ.toL2 w))) :
    ∀ y ∈ (LinearMap.ker
        (HΛ.d : HΛ (box e a b) (k + 1) →L[ℝ] HΛ (box e a b) (k + 1 + 1)).toLinearMap)ᗮ,
      HΛ.d y ∈ (subcomplex e hab hN).carrier (k + 1 + 1) →
      ‖y - (projection e hab hN).π (k + 1) y‖ ≤ C1 * r * ‖HΛ.toL2 (HΛ.d y)‖ := by
  intro y hy hdy
  obtain ⟨hsum, hNsq⟩ := Nsq_le_of_perp hab hy
  have h0 : HΛ.d (y - (projection e hab hN).π (k + 1) y) = 0 := by
    rw [du_d_sub, du_comm k (projection e hab hN), (projection e hab hN).π_id (k + 1 + 1) _ hdy,
      sub_self]
  rw [du_norm_eq_toL2 h0, (HΛ.toL2 : HΛ (box e a b) (k + 1) →L[ℝ] _).map_sub]
  refine (happ y hsum).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC1 hr)
  exact Real.sqrt_le_iff.2 ⟨norm_nonneg _, hNsq⟩

theorem du_Q (k : ℕ) (r C2 CR : ℝ) (hr : 0 ≤ r) (hC2 : 0 ≤ C2) (hCR : 0 ≤ CR)
    (f : ℝ) (hf : 0 ≤ f) (u : HΛ (box e a b) (k + 1))
    (happ : ∀ w : HΛ (box e a b) (k + 1 + 1), Summable (nTerm e a b (HΛ.toL2 w)) →
      ‖HΛ.toL2 w - HΛ.toL2 ((projection e hab hN).π (k + 1 + 1) w)‖ ≤
        C2 * r * Real.sqrt (Nsq e a b (HΛ.toL2 w)))
    (hsum : Summable (nTerm e a b (HΛ.toL2 (HΛ.d u))))
    (hu0 : 0 ≤ Nsq e a b (HΛ.toL2 u))
    (hNsq : Nsq e a b (HΛ.toL2 u) + Nsq e a b (HΛ.toL2 (HΛ.d u)) ≤ CR * f ^ 2) :
    ‖HΛ.toL2 (HΛ.d u - (projection e hab hN).π (k + 1 + 1) (HΛ.d u))‖ ≤
      C2 * r * Real.sqrt CR * f := by
  rw [(HΛ.toL2 : HΛ (box e a b) (k + 1 + 1) →L[ℝ] _).map_sub]
  refine (happ _ hsum).trans ?_
  rw [mul_assoc (C2 * r)]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC2 hr)
  rw [← Real.sqrt_sq hf, ← Real.sqrt_mul hCR]
  exact Real.sqrt_le_sqrt (by linarith)

set_option maxHeartbeats 400000 in
theorem du_main (k : ℕ) (C1 C2 CR CS r : ℝ) (hr : 0 ≤ r) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    (hCR : 0 ≤ CR)
    (happ1 : ∀ w : HΛ (box e a b) (k + 1), Summable (nTerm e a b (HΛ.toL2 w)) →
      ‖HΛ.toL2 w - HΛ.toL2 ((projection e hab hN).π (k + 1) w)‖ ≤
        C1 * r * Real.sqrt (Nsq e a b (HΛ.toL2 w)))
    (happ2 : ∀ w : HΛ (box e a b) (k + 1 + 1), Summable (nTerm e a b (HΛ.toL2 w)) →
      ‖HΛ.toL2 w - HΛ.toL2 ((projection e hab hN).π (k + 1 + 1) w)‖ ≤
        C2 * r * Real.sqrt (Nsq e a b (HΛ.toL2 w)))
    (f : L2Form (box e a b) (k + 1)) (σ : HΛ (box e a b) k) (u p : HΛ (box e a b) (k + 1))
    (hs : ((deRhamComplex (isOpen_box e a b)).segment k).IsSolution f σ u p)
    (σh : (subcomplex e hab hN).carrier k) (uh ph : (subcomplex e hab hN).carrier (k + 1))
    (hsh : ((subcomplex e hab hN).segment k).toShort.IsSolution f σh uh ph)
    (hreg : Summable (nTerm e a b (HΛ.toL2 (HΛ.d u))) ∧
      Nsq e a b (HΛ.toL2 u) + Nsq e a b (HΛ.toL2 (HΛ.d u)) ≤ CR * ‖f‖ ^ 2)
    (hstab : ‖σ‖ + ‖u‖ ≤ CS * ‖f‖ ∧
      ‖(σh : HΛ (box e a b) k)‖ + ‖(uh : HΛ (box e a b) (k + 1))‖ ≤ CS * ‖f‖) :
    ‖HΛ.toL2 (HΛ.d u) - HΛ.toL2 (HΛ.d (uh : HΛ (box e a b) (k + 1)))‖ ≤
      (2 * C1 * CS + 2 * C2 * Real.sqrt CR) * r * ‖f‖ := by
  have hu0 : 0 ≤ Nsq e a b (HΛ.toL2 u) := by
    refine tsum_nonneg fun m => ?_
    unfold nTerm
    have := normProd_pos hab m
    positivity
  have hQ := du_Q k r C2 CR hr hC2 hCR ‖f‖ (norm_nonneg _) u happ2 hreg.1 hu0 hreg.2
  have hgap := du_gap k r C1 hr hC1 happ1
  have hσ := du_HΛ_d_d (σ - (σh : HΛ (box e a b) k))
  have hS : HΛ.toL2 (HΛ.d (σ - (σh : HΛ (box e a b) k))) =
      HΛ.toL2 (HΛ.d σ) - HΛ.toL2 (HΛ.d (σh : HΛ (box e a b) k)) := by
    rw [du_d_sub]; exact (HΛ.toL2 : HΛ (box e a b) (k + 1) →L[ℝ] _).map_sub _ _
  have hU : HΛ.toL2 (HΛ.d (u - (uh : HΛ (box e a b) (k + 1)))) =
      HΛ.toL2 (HΛ.d u) - HΛ.toL2 (HΛ.d (uh : HΛ (box e a b) (k + 1))) := by
    rw [du_d_sub]; exact (HΛ.toL2 : HΛ (box e a b) (k + 1 + 1) →L[ℝ] _).map_sub _ _
  have hB : ∀ v ∈ (subcomplex e hab hN).carrier (k + 1),
      ⟪HΛ.toL2 (HΛ.d (σ - (σh : HΛ (box e a b) k))), HΛ.toL2 v⟫ +
        ⟪HΛ.toL2 (HΛ.d (u - (uh : HΛ (box e a b) (k + 1)))), HΛ.toL2 (HΛ.d v)⟫ = 0 := by
    intro v hv
    rw [hS, hU]
    exact error_eq_B hs hsh ⟨v, hv⟩
  have hcore := du_core_du k (projection e hab hN) (C1 * r) (C2 * r * Real.sqrt CR * ‖f‖)
    (mul_nonneg hC1 hr) (HΛ.d (σ - (σh : HΛ (box e a b) k))) u
    (uh : HΛ (box e a b) (k + 1)) uh.2 hσ hB hgap hQ
  have hs1 : ‖HΛ.toL2 (HΛ.d (σ - (σh : HΛ (box e a b) k)))‖ ≤ 2 * CS * ‖f‖ := by
    refine (du_norm_toL2_d_le _).trans ((norm_sub_le _ _).trans ?_)
    have h1 : ‖σ‖ ≤ CS * ‖f‖ := by linarith [hstab.1, norm_nonneg u]
    have h2 : ‖(σh : HΛ (box e a b) k)‖ ≤ CS * ‖f‖ := by
      linarith [hstab.2, norm_nonneg (uh : HΛ (box e a b) (k + 1))]
    linarith
  rw [← hU]
  calc _ ≤ 2 * (C2 * r * Real.sqrt CR * ‖f‖) + C1 * r * (2 * CS * ‖f‖) :=
        hcore.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hs1 (mul_nonneg hC1 hr)))
    _ = _ := by ring

end Main

set_option maxHeartbeats 400000 in
/-- **Improved estimate for `du`.** -/
theorem exists_du_error_le (hab : ∀ i, a i < b i) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (N : Fin n → ℕ) (hN : ∀ i, 0 < N i) (h : ℝ)
      (_ : ∀ i, Ref.meshH (a i) (b i) (N i) ≤ h) (f : L2Form (box e a b) (k + 1))
      (σ : HΛ (box e a b) k) (u p : HΛ (box e a b) (k + 1))
      (_ : ((deRhamComplex (isOpen_box e a b)).segment k).IsSolution f σ u p)
      (σh : (subcomplex e hab hN).carrier k) (uh ph : (subcomplex e hab hN).carrier (k + 1))
      (_ : ((subcomplex e hab hN).segment k).toShort.IsSolution f σh uh ph),
      ‖HΛ.toL2 (HΛ.d u) - HΛ.toL2 (HΛ.d (uh : HΛ (box e a b) (k + 1)))‖ ≤ C * h * ‖f‖ := by
  obtain ⟨C1, hC1, happ1⟩ := exists_approx_HΛ (e := e) hab (k + 1)
  obtain ⟨C2, hC2, happ2⟩ := exists_approx_HΛ (e := e) hab (k + 1 + 1)
  obtain ⟨CR, hCR, hreg⟩ := exists_regularity_L2 (e := e) hab k
  obtain ⟨CS, hCS, hstab⟩ := exists_stability (e := e) hab k
  refine ⟨if 0 < n then 2 * C1 * CS + 2 * C2 * Real.sqrt CR else 0, ?_, ?_⟩
  · split_ifs <;> positivity
  intro N hN h hh f σ u p hs σh uh ph hsh
  by_cases hn : 0 < n
  · have hhpos : 0 < h :=
      lt_of_lt_of_le (Ref.meshH_pos (hab ⟨0, hn⟩) (hN ⟨0, hn⟩)) (hh ⟨0, hn⟩)
    rw [if_pos hn]
    have := du_main k C1 C2 CR CS h hhpos.le hC1 hC2 hCR
      (fun w hw => by simpa [abs_of_pos hhpos] using happ1 N hN h hh w hw)
      (fun w hw => by simpa [abs_of_pos hhpos] using happ2 N hN h hh w hw)
      f σ u p hs σh uh ph hsh ⟨(hreg f σ u p hs).2.1, (hreg f σ u p hs).2.2⟩
      (hstab N hN f σ u p hs σh uh ph hsh)
    exact this
  · have hn0 : n = 0 := by omega
    rw [if_neg hn]
    have := du_main k C1 C2 CR CS 0 le_rfl hC1 hC2 hCR
      (fun w hw => by
        have := happ1 N hN h hh w hw
        rw [du_Nsq_eq_zero hn0] at this
        simpa using this)
      (fun w hw => by
        have := happ2 N hN h hh w hw
        rw [du_Nsq_eq_zero hn0] at this
        simpa using this)
      f σ u p hs σh uh ph hsh ⟨(hreg f σ u p hs).2.1, (hreg f σ u p hs).2.2⟩
      (hstab N hN f σ u p hs σh uh ph hsh)
    simpa using this

end Fourier

end FEEC
