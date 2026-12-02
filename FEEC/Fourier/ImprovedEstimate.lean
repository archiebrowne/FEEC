/-
Improved L² error estimates and operator-norm convergence of the Galerkin inverse on a box.
-/
import FEEC.Fourier.ImprovedSigma
import FEEC.Fourier.ImprovedDu

/-!
# Improved `L²` estimates on a box

For every `L²` load `f` of positive degree, the Galerkin errors satisfy
`‖σ − σh‖ + ‖d(u − uh)‖ + ‖u − uh‖ ≤ C h ‖f‖` in `L²`, with `C` independent of the grid.
Consequently `‖boxInverse − gridInverse‖ ≤ C h` (`Fourier.exists_norm_inverse_sub_le`).
See `docs/plan/09-norm-convergence.md` for the argument.
-/

namespace FEEC

namespace Fourier

open MeasureTheory Tensor

local notation "⟪" x ", " y "⟫" => inner ℝ x y

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {n : ℕ}
  (e : OrthonormalBasis (Fin n) ℝ E) {a b : Fin n → ℝ}

theorem est_inner {Ω : Set E} {j : ℕ} (x y : HΛ Ω j) :
    ⟪x, y⟫ = ⟪HΛ.toL2 x, HΛ.toL2 y⟫ + ⟪HΛ.toL2 (HΛ.d x), HΛ.toL2 (HΛ.d y)⟫ := by
  rw [Submodule.coe_inner, WithLp.prod_inner_apply]
  rfl

theorem est_norm_sq {Ω : Set E} {j : ℕ} (x : HΛ Ω j) :
    ‖x‖ ^ 2 = ‖HΛ.toL2 x‖ ^ 2 + ‖HΛ.toL2 (HΛ.d x)‖ ^ 2 := by
  have : ‖x‖ = ‖(x : WithLp 2 (L2Form Ω j × L2Form Ω (j + 1)))‖ := rfl
  rw [this, WithLp.prod_norm_sq_eq_of_L2]
  rfl

theorem est_norm_toL2_le {Ω : Set E} {j : ℕ} (x : HΛ Ω j) : ‖HΛ.toL2 x‖ ≤ ‖x‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [est_norm_sq]; nlinarith [sq_nonneg ‖HΛ.toL2 (HΛ.d x)‖]

theorem est_norm_eq_toL2 {Ω : Set E} {j : ℕ} {x : HΛ Ω j} (hx : HΛ.d x = 0) :
    ‖x‖ = ‖HΛ.toL2 x‖ := by
  have := est_norm_sq x
  rw [hx] at this
  simp only [ContinuousLinearMap.map_zero, norm_zero] at this
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  simpa using this

theorem est_Nsq_nonneg (hab : ∀ i, a i < b i) {j : ℕ} (w : L2Form (box e a b) j) :
    0 ≤ Nsq e a b w :=
  tsum_nonneg fun m => by
    have := normProd_pos hab m
    unfold nTerm
    positivity

theorem est_sqrt_Nsq_le (hab : ∀ i, a i < b i) {j : ℕ} (w : L2Form (box e a b) j) (C f : ℝ)
    (hC : 0 ≤ C) (hf : 0 ≤ f) (hw : Nsq e a b w ≤ C * f ^ 2) :
    Real.sqrt (Nsq e a b w) ≤ Real.sqrt C * f := by
  calc Real.sqrt (Nsq e a b w) ≤ Real.sqrt (C * f ^ 2) := Real.sqrt_le_sqrt hw
    _ = Real.sqrt C * f := by rw [Real.sqrt_mul hC, Real.sqrt_sq hf]

theorem est_quad {x A : ℝ} (hx : 0 ≤ x) (hA : 0 ≤ A) (h : x ^ 2 ≤ A * x) : x ≤ A := by
  by_contra hc
  push_neg at hc
  nlinarith


theorem est_harm {k : ℕ} (Vh : Submodule ℝ (HΛ (box e a b) (k + 1)))
    (Cpot Q0 Es : ℝ) (hCpot : 0 ≤ Cpot)
    (u y uh w zh : HΛ (box e a b) (k + 1)) (eσ : L2Form (box e a b) k)
    (hQ0 : ‖HΛ.toL2 u - HΛ.toL2 y‖ ≤ Q0) (hEs : ‖eσ‖ ≤ Es)
    (hwe : HΛ.toL2 w = (HΛ.toL2 y - HΛ.toL2 u) + (HΛ.toL2 u - HΛ.toL2 uh))
    (hzhV : zh ∈ Vh) (hzhd : HΛ.d zh = 0)
    (hort : ⟪w - zh, zh⟫ = 0)
    (hpot : ∀ z ∈ Vh, HΛ.d z = 0 → ∃ ρ : HΛ (box e a b) k, HΛ.d ρ = z ∧
      ‖ρ‖ ≤ Cpot * ‖z‖ ∧ ⟪eσ, HΛ.toL2 ρ⟫ = ⟪HΛ.toL2 (HΛ.d ρ), HΛ.toL2 u - HΛ.toL2 uh⟫) :
    ‖HΛ.toL2 zh‖ ≤ Q0 + Cpot * Es := by
  obtain ⟨ρ, hρd, hρn, hρA⟩ := hpot zh hzhV hzhd
  have hnz : ‖zh‖ = ‖HΛ.toL2 zh‖ := est_norm_eq_toL2 hzhd
  rw [est_inner, hzhd, ContinuousLinearMap.map_zero, inner_zero_right, add_zero] at hort
  have h1 : ⟪HΛ.toL2 zh, HΛ.toL2 zh⟫ = ⟪HΛ.toL2 w, HΛ.toL2 zh⟫ := by
    have : HΛ.toL2 (w - zh) = HΛ.toL2 w - HΛ.toL2 zh := ContinuousLinearMap.map_sub _ _ _
    rw [this, inner_sub_left] at hort
    linarith
  have h2 : ⟪HΛ.toL2 w, HΛ.toL2 zh⟫ =
      ⟪HΛ.toL2 y - HΛ.toL2 u, HΛ.toL2 zh⟫ + ⟪eσ, HΛ.toL2 ρ⟫ := by
    rw [hwe, inner_add_left, hρA, hρd, real_inner_comm (HΛ.toL2 (zh)) (HΛ.toL2 u - HΛ.toL2 uh)]
  have h3 : ⟪HΛ.toL2 y - HΛ.toL2 u, HΛ.toL2 zh⟫ ≤ Q0 * ‖HΛ.toL2 zh‖ := by
    refine (real_inner_le_norm _ _).trans ?_
    rw [norm_sub_rev]
    exact mul_le_mul_of_nonneg_right hQ0 (norm_nonneg _)
  have hE0 : 0 ≤ Es := (norm_nonneg _).trans hEs
  have h4 : ⟪eσ, HΛ.toL2 ρ⟫ ≤ Es * (Cpot * ‖HΛ.toL2 zh‖) := by
    refine (real_inner_le_norm _ _).trans ?_
    calc ‖eσ‖ * ‖HΛ.toL2 ρ‖ ≤ Es * ‖ρ‖ :=
          mul_le_mul hEs (est_norm_toL2_le ρ) (norm_nonneg _) hE0
      _ ≤ Es * (Cpot * ‖HΛ.toL2 zh‖) := by
          apply mul_le_mul_of_nonneg_left _ hE0
          rw [← hnz]; exact hρn
  have hself : ‖HΛ.toL2 zh‖ ^ 2 ≤ (Q0 + Cpot * Es) * ‖HΛ.toL2 zh‖ := by
    have : ⟪HΛ.toL2 zh, HΛ.toL2 zh⟫ = ‖HΛ.toL2 zh‖ ^ 2 := real_inner_self_eq_norm_sq _
    nlinarith
  exact est_quad (norm_nonneg _) (by
      have := (norm_nonneg _).trans hQ0
      positivity) hself

theorem est_dw {k : ℕ} (Q1 Dd : ℝ) (u y uh w zh : HΛ (box e a b) (k + 1))
    (hQ1 : ‖HΛ.toL2 (HΛ.d u) - HΛ.toL2 (HΛ.d y)‖ ≤ Q1)
    (hDd : ‖HΛ.toL2 (HΛ.d u) - HΛ.toL2 (HΛ.d uh)‖ ≤ Dd)
    (hw : w = y - uh) (hPZ : HΛ.d zh = 0) :
    ‖HΛ.toL2 (HΛ.d (w - zh))‖ ≤ Q1 + Dd := by
  have hdw' : HΛ.d (w - zh) = HΛ.d y - HΛ.d uh := by
    have a1 : HΛ.d (w - zh) = HΛ.d w - HΛ.d zh := ContinuousLinearMap.map_sub _ _ _
    have a2 : HΛ.d w = HΛ.d y - HΛ.d uh := by
      rw [hw]; exact ContinuousLinearMap.map_sub _ _ _
    rw [a1, a2, hPZ, sub_zero]
  have e1 : HΛ.toL2 (HΛ.d y - HΛ.d uh) = HΛ.toL2 (HΛ.d y) - HΛ.toL2 (HΛ.d uh) :=
    ContinuousLinearMap.map_sub _ _ _
  have hh : HΛ.toL2 (HΛ.d (w - zh)) =
      (HΛ.toL2 (HΛ.d u) - HΛ.toL2 (HΛ.d uh)) - (HΛ.toL2 (HΛ.d u) - HΛ.toL2 (HΛ.d y)) :=
    (congrArg HΛ.toL2 hdw').trans (e1.trans (by abel))
  refine (congrArg norm hh).trans_le ((norm_sub_le _ _).trans ?_)
  linarith

theorem est_core {k : ℕ} (Vh : Submodule ℝ (HΛ (box e a b) (k + 1))) [FiniteDimensional ℝ Vh]
    (Cp Cpot Q0 Q1 Dd Es : ℝ) (hCp : 0 ≤ Cp) (hCpot : 0 ≤ Cpot)
    (u y uh : HΛ (box e a b) (k + 1)) (eσ : L2Form (box e a b) k)
    (hy : y ∈ Vh) (huh : uh ∈ Vh)
    (hQ0 : ‖HΛ.toL2 u - HΛ.toL2 y‖ ≤ Q0)
    (hQ1 : ‖HΛ.toL2 (HΛ.d u) - HΛ.toL2 (HΛ.d y)‖ ≤ Q1)
    (hDd : ‖HΛ.toL2 (HΛ.d u) - HΛ.toL2 (HΛ.d uh)‖ ≤ Dd)
    (hEs : ‖eσ‖ ≤ Es)
    (hpoin : ∀ w ∈ Vh, (∀ z ∈ Vh, HΛ.d z = 0 → ⟪w, z⟫ = 0) →
      ‖w‖ ≤ Cp * ‖HΛ.toL2 (HΛ.d w)‖)
    (hpot : ∀ z ∈ Vh, HΛ.d z = 0 → ∃ ρ : HΛ (box e a b) k, HΛ.d ρ = z ∧
      ‖ρ‖ ≤ Cpot * ‖z‖ ∧ ⟪eσ, HΛ.toL2 ρ⟫ = ⟪HΛ.toL2 (HΛ.d ρ), HΛ.toL2 u - HΛ.toL2 uh⟫) :
    ‖HΛ.toL2 u - HΛ.toL2 uh‖ ≤ 2 * Q0 + Cp * (Q1 + Dd) + Cpot * Es := by
  obtain ⟨Z, hmemZ⟩ : ∃ Z : Submodule ℝ (HΛ (box e a b) (k + 1)),
      ∀ x, x ∈ Z ↔ HΛ.d x = 0 :=
    ⟨LinearMap.ker (HΛ.d : HΛ (box e a b) (k + 1) →L[ℝ] HΛ (box e a b) (k + 1 + 1)).toLinearMap,
      fun x => LinearMap.mem_ker⟩
  haveI : FiniteDimensional ℝ ↥(Z ⊓ Vh) := Submodule.finiteDimensional_inf_right _ _
  haveI : (Z ⊓ Vh).HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace _
  obtain ⟨w, hw⟩ : ∃ w, w = y - uh := ⟨_, rfl⟩
  have hwV : w ∈ Vh := hw ▸ Vh.sub_mem hy huh
  obtain ⟨zh, hzhM, hzhperp⟩ : ∃ zh ∈ Z ⊓ Vh, w - zh ∈ (Z ⊓ Vh)ᗮ :=
    ⟨_, Submodule.starProjection_apply_mem _ _, Submodule.sub_starProjection_mem_orthogonal w⟩
  have hPZ : HΛ.d zh = 0 := (hmemZ _).1 hzhM.1
  have hw'V : w - zh ∈ Vh := Vh.sub_mem hwV hzhM.2
  have hdnorm : ‖HΛ.toL2 (HΛ.d (w - zh))‖ ≤ Q1 + Dd := est_dw e Q1 Dd u y uh w zh hQ1 hDd hw hPZ
  have hperp : ∀ z ∈ Vh, HΛ.d z = 0 → ⟪w - zh, z⟫ = 0 := by
    intro z hzV hz
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).1 hzhperp z ⟨(hmemZ z).2 hz, hzV⟩
  have hPoin := hpoin (w - zh) hw'V hperp
  have hw'bound : ‖HΛ.toL2 (w - zh)‖ ≤ Cp * (Q1 + Dd) :=
    (est_norm_toL2_le _).trans (hPoin.trans (mul_le_mul_of_nonneg_left hdnorm hCp))
  have hzhV : zh ∈ Vh := hzhM.2
  have hzhd : HΛ.d zh = 0 := hPZ
  have hort : ⟪w - zh, zh⟫ = 0 := hperp zh hzhV hzhd
  have e2 : HΛ.toL2 w = HΛ.toL2 y - HΛ.toL2 uh :=
    (congrArg HΛ.toL2 hw).trans (ContinuousLinearMap.map_sub _ _ _)
  have hwe : HΛ.toL2 w = (HΛ.toL2 y - HΛ.toL2 u) + (HΛ.toL2 u - HΛ.toL2 uh) :=
    e2.trans (by abel)
  have hzhb := est_harm e Vh Cpot Q0 Es hCpot u y uh w zh eσ hQ0 hEs hwe hzhV hzhd hort hpot
  have hsplit : HΛ.toL2 u - HΛ.toL2 uh =
      (HΛ.toL2 u - HΛ.toL2 y) + HΛ.toL2 (w - zh) + HΛ.toL2 zh := by
    have e3 : HΛ.toL2 (w - zh) = HΛ.toL2 w - HΛ.toL2 zh := ContinuousLinearMap.map_sub _ _ _
    rw [e3, e2]; abel
  have n1 := norm_add_le (HΛ.toL2 u - HΛ.toL2 y + HΛ.toL2 (w - zh)) (HΛ.toL2 zh)
  have n2 := norm_add_le (HΛ.toL2 u - HΛ.toL2 y) (HΛ.toL2 (w - zh))
  have n3 := congrArg norm hsplit
  linarith

theorem estFD (hab : ∀ i, a i < b i) {N : Fin n → ℕ} (hN : ∀ i, 0 < N i) (k : ℕ) :
    FiniteDimensional ℝ ((subcomplex e hab hN).carrier k) := by
  show FiniteDimensional ℝ (Submodule.span ℝ (Set.range (shapeH (e := e) hab hN k)))
  exact FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

theorem est_approx_j (hab : ∀ i, a i < b i) (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (N : Fin n → ℕ) (hN : ∀ i, 0 < N i) (h : ℝ) (_ : 0 ≤ h)
      (_ : ∀ i, Ref.meshH (a i) (b i) (N i) ≤ h) (w : HΛ (box e a b) j)
      (_ : Summable (nTerm e a b (HΛ.toL2 w))),
      ‖HΛ.toL2 w - HΛ.toL2 ((projection e hab hN).π j w)‖ ≤
        C * h * Real.sqrt (Nsq e a b (HΛ.toL2 w)) := by
  obtain ⟨C, hC0, hC⟩ := exists_approx_HΛ (e := e) hab j
  refine ⟨C, hC0, fun N hN h h0 hh w hw => ?_⟩
  have := hC N hN h hh w hw
  rwa [abs_of_nonneg h0] at this

theorem est_mono (A B h f R S : ℝ) (hA : 0 ≤ A) (hAB : A ≤ B) (hh : 0 ≤ h) (hf : 0 ≤ f)
    (hR : 0 ≤ R) (hS : S ≤ R * f) : A * h * S ≤ B * R * (h * f) :=
  calc A * h * S ≤ A * h * (R * f) := mul_le_mul_of_nonneg_left hS (mul_nonneg hA hh)
    _ = A * (R * (h * f)) := by ring
    _ ≤ B * (R * (h * f)) := mul_le_mul_of_nonneg_right hAB (by positivity)
    _ = B * R * (h * f) := by ring

theorem est_approx (hab : ∀ i, a i < b i) (k : ℕ) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (N : Fin n → ℕ) (hN : ∀ i, 0 < N i) (h : ℝ) (_ : 0 ≤ h)
      (_ : ∀ i, Ref.meshH (a i) (b i) (N i) ≤ h) (f : L2Form (box e a b) (k + 1))
      (σ : HΛ (box e a b) k) (u p : HΛ (box e a b) (k + 1))
      (_ : ((deRhamComplex (isOpen_box e a b)).segment k).IsSolution f σ u p),
      ‖HΛ.toL2 u - HΛ.toL2 ((projection e hab hN).π (k + 1) u)‖ ≤ A * (h * ‖f‖) ∧
      ‖HΛ.toL2 (HΛ.d u) - HΛ.toL2 (HΛ.d ((projection e hab hN).π (k + 1) u))‖ ≤
        A * (h * ‖f‖) := by
  obtain ⟨Cr, hCr0, hCr⟩ := exists_regularity_L2 (e := e) hab k
  obtain ⟨A1, hA10, hA1⟩ := est_approx_j (e := e) hab (k + 1)
  obtain ⟨A2, hA20, hA2⟩ := est_approx_j (e := e) hab (k + 1 + 1)
  refine ⟨(A1 + A2) * Real.sqrt Cr, mul_nonneg (add_nonneg hA10 hA20) (Real.sqrt_nonneg _), ?_⟩
  intro N hN h h0 hh f σ u p hs
  obtain ⟨hs1, hs2, hreg⟩ := hCr f σ u p hs
  have hf0 := norm_nonneg f
  have hR0 := Real.sqrt_nonneg Cr
  have hNu : Real.sqrt (Nsq e a b (HΛ.toL2 u)) ≤ Real.sqrt Cr * ‖f‖ :=
    est_sqrt_Nsq_le e hab _ Cr ‖f‖ hCr0 hf0
      (by linarith [est_Nsq_nonneg (e := e) hab (HΛ.toL2 (HΛ.d u))])
  have hNdu : Real.sqrt (Nsq e a b (HΛ.toL2 (HΛ.d u))) ≤ Real.sqrt Cr * ‖f‖ :=
    est_sqrt_Nsq_le e hab _ Cr ‖f‖ hCr0 hf0
      (by linarith [est_Nsq_nonneg (e := e) hab (HΛ.toL2 u)])
  constructor
  · have := hA1 N hN h h0 hh u hs1
    exact this.trans (est_mono _ _ _ _ _ _ hA10 (by linarith) h0 hf0 hR0 hNu)
  · have hdy : HΛ.d ((projection e hab hN).π (k + 1) u) =
        (projection e hab hN).π (k + 1 + 1) (HΛ.d u) :=
      ((projection e hab hN).comm (k + 1) u).symm
    rw [hdy]
    have := hA2 N hN h h0 hh (HΛ.d u) hs2
    exact this.trans (est_mono _ _ _ _ _ _ hA20 (by linarith) h0 hf0 hR0 hNdu)

theorem est_pot (hab : ∀ i, a i < b i) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (N : Fin n → ℕ) (hN : ∀ i, 0 < N i) (f : L2Form (box e a b) (k + 1))
      (σ : HΛ (box e a b) k) (u p : HΛ (box e a b) (k + 1))
      (_ : ((deRhamComplex (isOpen_box e a b)).segment k).IsSolution f σ u p)
      (σh : (subcomplex e hab hN).carrier k) (uh ph : (subcomplex e hab hN).carrier (k + 1))
      (_ : ((subcomplex e hab hN).segment k).toShort.IsSolution f σh uh ph),
      ∀ z ∈ (subcomplex e hab hN).carrier (k + 1), HΛ.d z = 0 →
        ∃ ρ : HΛ (box e a b) k, HΛ.d ρ = z ∧ ‖ρ‖ ≤ C * ‖z‖ ∧
          ⟪HΛ.toL2 σ - HΛ.toL2 (σh : HΛ (box e a b) k), HΛ.toL2 ρ⟫ =
            ⟪HΛ.toL2 (HΛ.d ρ), HΛ.toL2 u - HΛ.toL2 (uh : HΛ (box e a b) (k + 1))⟫ := by
  obtain ⟨C, hC0, hC⟩ := exists_discrete_potential (e := e) hab k
  refine ⟨C, hC0, fun N hN f σ u p hs σh uh ph hsh z hz hdz => ?_⟩
  obtain ⟨ρ, hρd, hρn⟩ := hC N hN ⟨z, hz⟩ hdz
  exact ⟨(ρ : HΛ (box e a b) k), hρd, hρn, error_eq_A hs hsh ρ⟩

theorem est_poin (hab : ∀ i, a i < b i) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (N : Fin n → ℕ) (hN : ∀ i, 0 < N i), ∀ w ∈ (subcomplex e hab hN).carrier (k + 1),
      (∀ z ∈ (subcomplex e hab hN).carrier (k + 1), HΛ.d z = 0 → ⟪w, z⟫ = 0) →
      ‖w‖ ≤ C * ‖HΛ.toL2 (HΛ.d w)‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_discrete_poincare (e := e) hab (k + 1)
  exact ⟨C, hC0, fun N hN w hw hperp => hC N hN ⟨w, hw⟩ (fun z hz => hperp z z.2 hz)⟩

theorem est_SD (hab : ∀ i, a i < b i) (k : ℕ) : ∃ S : ℝ, 0 ≤ S ∧
    ∀ (N : Fin n → ℕ) (hN : ∀ i, 0 < N i) (h : ℝ) (_ : 0 ≤ h)
      (_ : ∀ i, Ref.meshH (a i) (b i) (N i) ≤ h) (f : L2Form (box e a b) (k + 1))
      (σ : HΛ (box e a b) k) (u p : HΛ (box e a b) (k + 1))
      (_ : ((deRhamComplex (isOpen_box e a b)).segment k).IsSolution f σ u p)
      (σh : (subcomplex e hab hN).carrier k) (uh ph : (subcomplex e hab hN).carrier (k + 1))
      (_ : ((subcomplex e hab hN).segment k).toShort.IsSolution f σh uh ph),
      ‖HΛ.toL2 σ - HΛ.toL2 (σh : HΛ (box e a b) k)‖ ≤ S * h * ‖f‖ ∧
      ‖HΛ.toL2 (HΛ.d u) - HΛ.toL2 (HΛ.d (uh : HΛ (box e a b) (k + 1)))‖ ≤ S * h * ‖f‖ := by
  obtain ⟨Cs, hCs0, hCs⟩ := exists_sigma_error_le (e := e) hab k
  obtain ⟨Cd, hCd0, hCd⟩ := exists_du_error_le (e := e) hab k
  refine ⟨Cs + Cd, add_nonneg hCs0 hCd0, fun N hN h h0 hh f σ u p hs σh uh ph hsh => ?_⟩
  have hM : 0 ≤ h * ‖f‖ := mul_nonneg h0 (norm_nonneg _)
  have h1 := hCs N hN h hh f σ u p hs σh uh ph hsh
  have h2 := hCd N hN h hh f σ u p hs σh uh ph hsh
  constructor
  · refine h1.trans ?_
    nlinarith [mul_nonneg hCd0 hM]
  · refine h2.trans ?_
    nlinarith [mul_nonneg hCs0 hM]

set_option maxHeartbeats 400000 in
theorem est_PP (hab : ∀ i, a i < b i) (k : ℕ) : ∃ P : ℝ, 0 ≤ P ∧
    (∀ (N : Fin n → ℕ) (hN : ∀ i, 0 < N i) (f : L2Form (box e a b) (k + 1))
      (σ : HΛ (box e a b) k) (u p : HΛ (box e a b) (k + 1))
      (_ : ((deRhamComplex (isOpen_box e a b)).segment k).IsSolution f σ u p)
      (σh : (subcomplex e hab hN).carrier k) (uh ph : (subcomplex e hab hN).carrier (k + 1))
      (_ : ((subcomplex e hab hN).segment k).toShort.IsSolution f σh uh ph),
      ∀ z ∈ (subcomplex e hab hN).carrier (k + 1), HΛ.d z = 0 →
        ∃ ρ : HΛ (box e a b) k, HΛ.d ρ = z ∧ ‖ρ‖ ≤ P * ‖z‖ ∧
          ⟪HΛ.toL2 σ - HΛ.toL2 (σh : HΛ (box e a b) k), HΛ.toL2 ρ⟫ =
            ⟪HΛ.toL2 (HΛ.d ρ), HΛ.toL2 u - HΛ.toL2 (uh : HΛ (box e a b) (k + 1))⟫) ∧
    (∀ (N : Fin n → ℕ) (hN : ∀ i, 0 < N i), ∀ w ∈ (subcomplex e hab hN).carrier (k + 1),
      (∀ z ∈ (subcomplex e hab hN).carrier (k + 1), HΛ.d z = 0 → ⟪w, z⟫ = 0) →
      ‖w‖ ≤ P * ‖HΛ.toL2 (HΛ.d w)‖) := by
  obtain ⟨C1, h10, h1⟩ := est_pot (e := e) hab k
  obtain ⟨C2, h20, h2⟩ := est_poin (e := e) hab k
  refine ⟨C1 + C2, add_nonneg h10 h20, ?_, ?_⟩
  · intro N hN f σ u p hs σh uh ph hsh z hz hdz
    obtain ⟨ρ, hρd, hρn, hρA⟩ := h1 N hN f σ u p hs σh uh ph hsh z hz hdz
    refine ⟨ρ, hρd, hρn.trans ?_, hρA⟩
    nlinarith [mul_nonneg h20 (norm_nonneg z)]
  · intro N hN w hw hperp
    refine (h2 N hN w hw hperp).trans ?_
    nlinarith [mul_nonneg h10 (norm_nonneg (HΛ.toL2 (HΛ.d w)))]

set_option maxHeartbeats 400000 in
theorem u_error_aux (hab : ∀ i, a i < b i) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (N : Fin n → ℕ) (hN : ∀ i, 0 < N i) (h : ℝ) (_ : 0 ≤ h)
      (_ : ∀ i, Ref.meshH (a i) (b i) (N i) ≤ h) (f : L2Form (box e a b) (k + 1))
      (σ : HΛ (box e a b) k) (u p : HΛ (box e a b) (k + 1))
      (_ : ((deRhamComplex (isOpen_box e a b)).segment k).IsSolution f σ u p)
      (σh : (subcomplex e hab hN).carrier k) (uh ph : (subcomplex e hab hN).carrier (k + 1))
      (_ : ((subcomplex e hab hN).segment k).toShort.IsSolution f σh uh ph),
      ‖HΛ.toL2 u - HΛ.toL2 (uh : HΛ (box e a b) (k + 1))‖ ≤ C * h * ‖f‖ := by
  obtain ⟨S, hS0, hS⟩ := est_SD (e := e) hab k
  obtain ⟨A, hA0, hA⟩ := est_approx (e := e) hab k
  obtain ⟨P, hP0, hPot, hPoin⟩ := est_PP (e := e) hab k
  refine ⟨2 * A + P * (A + S) + P * S, by positivity, ?_⟩
  intro N hN h h0 hh f σ u p hs σh uh ph hsh
  obtain ⟨hQ0, hQ1⟩ := hA N hN h h0 hh f σ u p hs
  obtain ⟨hEs, hDd⟩ := hS N hN h h0 hh f σ u p hs σh uh ph hsh
  haveI : FiniteDimensional ℝ ((subcomplex e hab hN).carrier (k + 1)) := estFD e hab hN (k + 1)
  have hres := est_core e ((subcomplex e hab hN).carrier (k + 1)) P P (A * (h * ‖f‖))
    (A * (h * ‖f‖)) (S * h * ‖f‖) (S * h * ‖f‖) hP0 hP0 u
    ((projection e hab hN).π (k + 1) u) (uh : HΛ (box e a b) (k + 1))
    (HΛ.toL2 σ - HΛ.toL2 (σh : HΛ (box e a b) k))
    ((projection e hab hN).π_mem (k + 1) u) uh.2 hQ0 hQ1 hDd hEs
    (fun w hw hperp => hPoin N hN w hw hperp)
    (fun z hz hdz => hPot N hN f σ u p hs σh uh ph hsh z hz hdz)
  refine hres.trans (le_of_eq ?_)
  ring

/-- **Improved `L²` estimate for `u`.** -/
theorem exists_u_error_le (hab : ∀ i, a i < b i) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (N : Fin n → ℕ) (hN : ∀ i, 0 < N i) (h : ℝ)
      (_ : ∀ i, Ref.meshH (a i) (b i) (N i) ≤ h) (f : L2Form (box e a b) (k + 1))
      (σ : HΛ (box e a b) k) (u p : HΛ (box e a b) (k + 1))
      (_ : ((deRhamComplex (isOpen_box e a b)).segment k).IsSolution f σ u p)
      (σh : (subcomplex e hab hN).carrier k) (uh ph : (subcomplex e hab hN).carrier (k + 1))
      (_ : ((subcomplex e hab hN).segment k).toShort.IsSolution f σh uh ph),
      ‖HΛ.toL2 u - HΛ.toL2 (uh : HΛ (box e a b) (k + 1))‖ ≤ C * h * ‖f‖ := by
  obtain ⟨C, hC0, hC⟩ := u_error_aux (e := e) hab k
  by_cases hn : n = 0
  · refine ⟨0, le_rfl, ?_⟩
    intro N hN h hh f σ u p hs σh uh ph hsh
    have := hC N hN 0 le_rfl (fun i => absurd i.2 (by omega)) f σ u p hs σh uh ph hsh
    simpa using this
  · refine ⟨C, hC0, ?_⟩
    intro N hN h hh f σ u p hs σh uh ph hsh
    have hn' : 0 < n := Nat.pos_of_ne_zero hn
    have hpos : 0 < h :=
      lt_of_lt_of_le (Ref.meshH_pos (hab ⟨0, hn'⟩) (hN ⟨0, hn'⟩)) (hh ⟨0, hn'⟩)
    exact hC N hN h hpos.le hh f σ u p hs σh uh ph hsh

local instance estCS1 (hab : ∀ i, a i < b i) {N : Fin n → ℕ} (hN : ∀ i, 0 < N i) (k : ℕ) :
    CompleteSpace ((subcomplex e hab hN).segment k).carrier₀ :=
  inferInstanceAs (CompleteSpace ((subcomplex e hab hN).carrier k))

local instance estCS2 (hab : ∀ i, a i < b i) {N : Fin n → ℕ} (hN : ∀ i, 0 < N i) (k : ℕ) :
    CompleteSpace ((subcomplex e hab hN).segment k).carrier₁ :=
  inferInstanceAs (CompleteSpace ((subcomplex e hab hN).carrier (k + 1)))

theorem est_inverse_apply (hab : ∀ i, a i < b i) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (N : Fin n → ℕ) (hN : ∀ i, 0 < N i) (h : ℝ)
      (_ : ∀ i, Ref.meshH (a i) (b i) (N i) ≤ h) (f : L2Form (box e a b) (k + 1)),
      ‖(boxInverse e hab k - gridInverse e hab hN k) f‖ ≤ C * h * ‖f‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_u_error_le (e := e) hab k
  refine ⟨C, hC0, fun N hN h hh f => ?_⟩
  have hbox := (exists_poincareConst e hab k).choose_spec
  have hgrid : ((subcomplex e hab hN).segment k).toShort.HasPoincareConst
      ((exists_poincareConst e hab k).choose * uniformConst n) :=
    ((projection e hab hN).segment k).hasPoincareConst hbox
      (norm_projection_le e hab hN k) (norm_projection_le e hab hN (k + 1))
  obtain ⟨σ, u, p, hs⟩ := ShortHilbertComplex.exists_isSolution hbox f
  obtain ⟨σh, uh, ph, hsh⟩ := ShortHilbertComplex.exists_isSolution hgrid f
  have h1 : boxInverse e hab k f = HΛ.toL2 u := hs.solutionOperator_apply hbox
  have h2 : gridInverse e hab hN k f = HΛ.toL2 (uh : HΛ (box e a b) (k + 1)) :=
    hsh.solutionOperator_apply hgrid
  have h3 : (boxInverse e hab k - gridInverse e hab hN k) f =
      HΛ.toL2 u - HΛ.toL2 (uh : HΛ (box e a b) (k + 1)) := by
    rw [ContinuousLinearMap.sub_apply, h1, h2]
  rw [h3]
  exact hC N hN h hh f σ u p hs σh uh ph hsh

/-- **Operator-norm convergence of the Galerkin inverse**, with rate `h`. -/
theorem exists_norm_inverse_sub_le (hab : ∀ i, a i < b i) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (N : Fin n → ℕ) (hN : ∀ i, 0 < N i) (h : ℝ)
      (_ : ∀ i, Ref.meshH (a i) (b i) (N i) ≤ h),
      ‖boxInverse e hab k - gridInverse e hab hN k‖ ≤ C * h := by
  obtain ⟨C, hC0, hC⟩ := est_inverse_apply (e := e) hab k
  by_cases hn : n = 0
  · refine ⟨0, le_rfl, fun N hN h hh => ?_⟩
    refine ContinuousLinearMap.opNorm_le_bound _ (by simp) fun f => ?_
    have := hC N hN 0 (fun i => absurd i.2 (by omega)) f
    simpa using this
  · refine ⟨C, hC0, fun N hN h hh => ?_⟩
    have hn' : 0 < n := Nat.pos_of_ne_zero hn
    have hpos : 0 < h :=
      lt_of_lt_of_le (Ref.meshH_pos (hab ⟨0, hn'⟩) (hN ⟨0, hn'⟩)) (hh ⟨0, hn'⟩)
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC0 hpos.le) fun f => ?_
    have := hC N hN h hh f
    linarith [this]

end Fourier

end FEEC
