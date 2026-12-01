/-
Error equations and auxiliary facts for the improved estimates on a box.
-/
import FEEC.Fourier.RegularityL2
import FEEC.Fourier.SeriesApprox
import FEEC.Fourier.SolutionOperator
import FEEC.Discrete.Gap

namespace FEEC

namespace Fourier

open MeasureTheory Tensor

local notation "⟪" x ", " y "⟫" => inner ℝ x y

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {n : ℕ}
  {e : OrthonormalBasis (Fin n) ℝ E} {a b : Fin n → ℝ} {k : ℕ}

/-- Closed forms of positive degree on a box are exact. -/
theorem exact_box (hab : ∀ i, a i < b i) (z : HΛ (box e a b) (k + 1)) (hz : HΛ.d z = 0) :
    ∃ τ : HΛ (box e a b) k, HΛ.d τ = z := by
  refine exists_d_eq_of_hasWeakExtDeriv_zero e hab z ?_
  have := HΛ.hasWeakExtDeriv z
  rw [hz] at this
  simpa using this

local instance (hab : ∀ i, a i < b i) {N : Fin n → ℕ} (hN : ∀ i, 0 < N i) (k : ℕ) :
    CompleteSpace ((subcomplex e hab hN).segment k).carrier₀ :=
  inferInstanceAs (CompleteSpace ((subcomplex e hab hN).carrier k))

local instance (hab : ∀ i, a i < b i) {N : Fin n → ℕ} (hN : ∀ i, 0 < N i) (k : ℕ) :
    CompleteSpace ((subcomplex e hab hN).segment k).carrier₁ :=
  inferInstanceAs (CompleteSpace ((subcomplex e hab hN).carrier (k + 1)))

section Solutions

variable {hab : ∀ i, a i < b i} {N : Fin n → ℕ} {hN : ∀ i, 0 < N i}
  {f : L2Form (box e a b) (k + 1)} {σ : HΛ (box e a b) k} {u p : HΛ (box e a b) (k + 1)}
  {σh : (subcomplex e hab hN).carrier k} {uh ph : (subcomplex e hab hN).carrier (k + 1)}

theorem sigma_mem_perp
    (hs : ((deRhamComplex (isOpen_box e a b)).segment k).IsSolution f σ u p) :
    σ ∈ (LinearMap.ker
      (HΛ.d : HΛ (box e a b) k →L[ℝ] HΛ (box e a b) (k + 1)).toLinearMap)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro τ hτ
  have hτ' : HΛ.d τ = 0 := hτ
  have h0 : ⟪HΛ.toL2 σ, HΛ.toL2 τ⟫ - ⟪HΛ.toL2 (HΛ.d τ), HΛ.toL2 u⟫ = 0 := hs.eq₀ τ
  have h1 := (deRhamComplex (isOpen_box e a b)).inner_eq k τ σ
  have h2 : HΛ.toL2 (HΛ.d τ) = 0 := by rw [hτ']; simp
  have h3 : ⟪τ, σ⟫ = ⟪HΛ.toL2 τ, HΛ.toL2 σ⟫ + ⟪HΛ.toL2 (HΛ.d τ), HΛ.toL2 (HΛ.d σ)⟫ := h1
  rw [h3, h2]
  rw [h2] at h0
  simp only [inner_zero_left, sub_zero, add_zero] at h0 ⊢
  rw [real_inner_comm]; exact h0

theorem p_eq_zero (hab : ∀ i, a i < b i)
    (hs : ((deRhamComplex (isOpen_box e a b)).segment k).IsSolution f σ u p) : p = 0 := by
  exact harmonic_eq_zero e hab k p hs.harmonic

theorem ph_eq_zero
    (hsh : ((subcomplex e hab hN).segment k).toShort.IsSolution f σh uh ph) : ph = 0 := by
  have hh := (((subcomplex e hab hN).segment k).toShort.mem_harmonic_iff).1 hsh.harmonic
  obtain ⟨hd, horth⟩ := hh
  have hd' : HΛ.d (ph : HΛ (box e a b) (k + 1)) = 0 := by
    have : HΛ.toL2 (HΛ.d (ph : HΛ (box e a b) (k + 1))) = 0 := hd
    exact HΛ.toL2_injective (isOpen_box e a b) (by rw [this]; simp)
  obtain ⟨ρ, hρ⟩ := exact_box hab (ph : HΛ (box e a b) (k + 1)) hd'
  have hπ := (projection e hab hN).comm k ρ
  have hπid := (projection e hab hN).π_id (k + 1) _ ph.2
  have hdd : HΛ.d ((projection e hab hN).π k ρ) = (ph : HΛ (box e a b) (k + 1)) := by
    have h1 : (deRhamComplex (isOpen_box e a b)).d k ((projection e hab hN).π k ρ) =
        (projection e hab hN).π (k + 1) ((deRhamComplex (isOpen_box e a b)).d k ρ) := hπ.symm
    rw [show (deRhamComplex (isOpen_box e a b)).d k ((projection e hab hN).π k ρ) =
      HΛ.d ((projection e hab hN).π k ρ) from rfl] at h1
    rw [h1, show (deRhamComplex (isOpen_box e a b)).d k ρ = HΛ.d ρ from rfl, hρ, hπid]
  have := horth ⟨(projection e hab hN).π k ρ, (projection e hab hN).π_mem k ρ⟩
  have h5 : ⟪HΛ.toL2 (ph : HΛ (box e a b) (k + 1)), HΛ.toL2 (ph : HΛ (box e a b) (k + 1))⟫ = 0 := by
    refine Eq.trans ?_ this
    show _ = ⟪HΛ.toL2 (ph : HΛ (box e a b) (k + 1)),
      HΛ.toL2 (HΛ.d ((projection e hab hN).π k ρ))⟫
    rw [hdd]
  have h6 : HΛ.toL2 (ph : HΛ (box e a b) (k + 1)) = 0 := inner_self_eq_zero.1 h5
  have h7 : (ph : HΛ (box e a b) (k + 1)) = 0 := by
    apply HΛ.toL2_injective (isOpen_box e a b)
    refine h6.trans ?_
    exact (ContinuousLinearMap.map_zero (HΛ.toL2 : HΛ (box e a b) (k + 1) →L[ℝ] _)).symm
  exact Subtype.ext h7

theorem sigmah_perp
    (hsh : ((subcomplex e hab hN).segment k).toShort.IsSolution f σh uh ph)
    (τ : (subcomplex e hab hN).carrier k) (hτ : HΛ.d (τ : HΛ (box e a b) k) = 0) :
    ⟪(σh : HΛ (box e a b) k), (τ : HΛ (box e a b) k)⟫ = 0 := by
  have h0 : ⟪HΛ.toL2 (σh : HΛ (box e a b) k), HΛ.toL2 (τ : HΛ (box e a b) k)⟫ -
      ⟪HΛ.toL2 (HΛ.d (τ : HΛ (box e a b) k)), HΛ.toL2 (uh : HΛ (box e a b) (k + 1))⟫ = 0 :=
    hsh.eq₀ τ
  have h1 := (deRhamComplex (isOpen_box e a b)).inner_eq k (σh : HΛ (box e a b) k)
    (τ : HΛ (box e a b) k)
  have h2 : HΛ.toL2 (HΛ.d (τ : HΛ (box e a b) k)) = 0 := by rw [hτ]; simp
  have h3 : ⟪(σh : HΛ (box e a b) k), (τ : HΛ (box e a b) k)⟫ =
      ⟪HΛ.toL2 (σh : HΛ (box e a b) k), HΛ.toL2 (τ : HΛ (box e a b) k)⟫ +
      ⟪HΛ.toL2 (HΛ.d (σh : HΛ (box e a b) k)), HΛ.toL2 (HΛ.d (τ : HΛ (box e a b) k))⟫ := h1
  rw [h3, h2]
  rw [h2] at h0
  simp only [inner_zero_left, inner_zero_right, sub_zero, add_zero] at h0 ⊢
  exact h0

/-- Error equation (A). -/
theorem error_eq_A
    (hs : ((deRhamComplex (isOpen_box e a b)).segment k).IsSolution f σ u p)
    (hsh : ((subcomplex e hab hN).segment k).toShort.IsSolution f σh uh ph)
    (τ : (subcomplex e hab hN).carrier k) :
    ⟪HΛ.toL2 σ - HΛ.toL2 (σh : HΛ (box e a b) k), HΛ.toL2 (τ : HΛ (box e a b) k)⟫ =
      ⟪HΛ.toL2 (HΛ.d (τ : HΛ (box e a b) k)),
        HΛ.toL2 u - HΛ.toL2 (uh : HΛ (box e a b) (k + 1))⟫ := by
  have h0 : ⟪HΛ.toL2 σ, HΛ.toL2 (τ : HΛ (box e a b) k)⟫ -
      ⟪HΛ.toL2 (HΛ.d (τ : HΛ (box e a b) k)), HΛ.toL2 u⟫ = 0 := hs.eq₀ (τ : HΛ (box e a b) k)
  have h1 : ⟪HΛ.toL2 (σh : HΛ (box e a b) k), HΛ.toL2 (τ : HΛ (box e a b) k)⟫ -
      ⟪HΛ.toL2 (HΛ.d (τ : HΛ (box e a b) k)), HΛ.toL2 (uh : HΛ (box e a b) (k + 1))⟫ = 0 :=
    hsh.eq₀ τ
  rw [inner_sub_left, inner_sub_right]
  linarith

/-- Error equation (B). -/
theorem error_eq_B
    (hs : ((deRhamComplex (isOpen_box e a b)).segment k).IsSolution f σ u p)
    (hsh : ((subcomplex e hab hN).segment k).toShort.IsSolution f σh uh ph)
    (v : (subcomplex e hab hN).carrier (k + 1)) :
    ⟪HΛ.toL2 (HΛ.d σ) - HΛ.toL2 (HΛ.d (σh : HΛ (box e a b) k)),
        HΛ.toL2 (v : HΛ (box e a b) (k + 1))⟫ +
      ⟪HΛ.toL2 (HΛ.d u) - HΛ.toL2 (HΛ.d (uh : HΛ (box e a b) (k + 1))),
        HΛ.toL2 (HΛ.d (v : HΛ (box e a b) (k + 1)))⟫ = 0 := by
  have hp : p = 0 := p_eq_zero hab hs
  have hph : ph = 0 := ph_eq_zero hsh
  have h0 := hs.eq₁ (v : HΛ (box e a b) (k + 1))
  have h1 := hsh.eq₁ v
  have e0 : ⟪HΛ.toL2 (HΛ.d σ), HΛ.toL2 (v : HΛ (box e a b) (k + 1))⟫ +
      ⟪HΛ.toL2 (HΛ.d u), HΛ.toL2 (HΛ.d (v : HΛ (box e a b) (k + 1)))⟫ +
      ⟪HΛ.toL2 p, HΛ.toL2 (v : HΛ (box e a b) (k + 1))⟫ = ⟪f, HΛ.toL2 (v : HΛ (box e a b) (k + 1))⟫ := h0
  have e1 : ⟪HΛ.toL2 (HΛ.d (σh : HΛ (box e a b) k)), HΛ.toL2 (v : HΛ (box e a b) (k + 1))⟫ +
      ⟪HΛ.toL2 (HΛ.d (uh : HΛ (box e a b) (k + 1))), HΛ.toL2 (HΛ.d (v : HΛ (box e a b) (k + 1)))⟫ +
      ⟪HΛ.toL2 (ph : HΛ (box e a b) (k + 1)), HΛ.toL2 (v : HΛ (box e a b) (k + 1))⟫ =
        ⟪f, HΛ.toL2 (v : HΛ (box e a b) (k + 1))⟫ := h1
  have hp0 : HΛ.toL2 p = 0 := by rw [hp]; simp
  have hph0 : HΛ.toL2 (ph : HΛ (box e a b) (k + 1)) = 0 := by rw [hph]; simp
  have hz0 : ⟪HΛ.toL2 p, HΛ.toL2 (v : HΛ (box e a b) (k + 1))⟫ = 0 := by
    rw [hp0, inner_zero_left]
  have hz1 : ⟪HΛ.toL2 (ph : HΛ (box e a b) (k + 1)), HΛ.toL2 (v : HΛ (box e a b) (k + 1))⟫ = 0 := by
    rw [hph0, inner_zero_left]
  rw [inner_sub_left, inner_sub_left]
  linear_combination e0 - e1 - hz0 + hz1

end Solutions

/-- Uniform stability of continuous and discrete solutions. -/
theorem exists_stability (hab : ∀ i, a i < b i) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (N : Fin n → ℕ) (hN : ∀ i, 0 < N i) (f : L2Form (box e a b) (k + 1))
      (σ : HΛ (box e a b) k) (u p : HΛ (box e a b) (k + 1))
      (_ : ((deRhamComplex (isOpen_box e a b)).segment k).IsSolution f σ u p)
      (σh : (subcomplex e hab hN).carrier k) (uh ph : (subcomplex e hab hN).carrier (k + 1))
      (_ : ((subcomplex e hab hN).segment k).toShort.IsSolution f σh uh ph),
      ‖σ‖ + ‖u‖ ≤ C * ‖f‖ ∧
        ‖(σh : HΛ (box e a b) k)‖ + ‖(uh : HΛ (box e a b) (k + 1))‖ ≤ C * ‖f‖ := by
  obtain ⟨c, hc⟩ := exists_poincareConst e hab k
  refine ⟨max (stabilityConst c) (stabilityConst (c * uniformConst n)),
    le_max_of_le_left (stabilityConst_pos c).le, fun N hN f σ u p hs σh uh ph hsh => ?_⟩
  have hgrid : ((subcomplex e hab hN).segment k).toShort.HasPoincareConst (c * uniformConst n) :=
    ((projection e hab hN).segment k).hasPoincareConst hc
      (norm_projection_le e hab hN k) (norm_projection_le e hab hN (k + 1))
  have h1 := hs.norm_le hc
  have h2 := hsh.norm_le hgrid
  have hf := norm_nonneg f
  have m1 : stabilityConst c * ‖f‖ ≤ max (stabilityConst c) (stabilityConst (c * uniformConst n)) * ‖f‖ :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hf
  have m2 : stabilityConst (c * uniformConst n) * ‖f‖ ≤
      max (stabilityConst c) (stabilityConst (c * uniformConst n)) * ‖f‖ :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hf
  have hpn := norm_nonneg p
  have hphn := norm_nonneg (ph : HΛ (box e a b) (k + 1))
  constructor
  · linarith
  · have : ‖(σh : HΛ (box e a b) k)‖ + ‖(uh : HΛ (box e a b) (k + 1))‖ +
        ‖(ph : HΛ (box e a b) (k + 1))‖ ≤ stabilityConst (c * uniformConst n) * ‖f‖ := h2
    linarith

/-- Approximation by the cochain projection, in terms of the Fourier seminorm. -/
theorem exists_approx_HΛ (hab : ∀ i, a i < b i) (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (N : Fin n → ℕ) (hN : ∀ i, 0 < N i) (h : ℝ)
      (_ : ∀ i, Ref.meshH (a i) (b i) (N i) ≤ h) (w : HΛ (box e a b) j)
      (_ : Summable (nTerm e a b (HΛ.toL2 w))),
      ‖HΛ.toL2 w - HΛ.toL2 ((projection e hab hN).π j w)‖ ≤
        C * |h| * Real.sqrt (Nsq e a b (HΛ.toL2 w)) := by
  obtain ⟨C, hC0, hC⟩ := exists_approx_series n j
  refine ⟨Real.sqrt C, Real.sqrt_nonneg _, fun N hN h hh w hw => ?_⟩
  have hπ : HΛ.toL2 ((projection e hab hN).π j w) =
      (deRhamComplex (isOpen_box e a b)).dualOp (shapeH (e := e) hab hN)
        (dualL (e := e) hab hN) (fun k => ((k.factorial : ℝ))⁻¹) j (HΛ.toL2 w) :=
    (deRhamComplex (isOpen_box e a b)).ι_dualProj _ _ _ j w
  rw [hπ]
  have h1 := hC e a b N hab hN h hh (HΛ.toL2 w) hw
  have hh2 : 0 ≤ C * h ^ 2 := mul_nonneg hC0 (sq_nonneg h)
  calc ‖HΛ.toL2 w - (deRhamComplex (isOpen_box e a b)).dualOp (shapeH (e := e) hab hN)
        (dualL (e := e) hab hN) (fun k => ((k.factorial : ℝ))⁻¹) j (HΛ.toL2 w)‖
      = Real.sqrt (‖HΛ.toL2 w - (deRhamComplex (isOpen_box e a b)).dualOp (shapeH (e := e) hab hN)
        (dualL (e := e) hab hN) (fun k => ((k.factorial : ℝ))⁻¹) j (HΛ.toL2 w)‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (C * h ^ 2 * Nsq e a b (HΛ.toL2 w)) := Real.sqrt_le_sqrt h1
    _ = Real.sqrt C * |h| * Real.sqrt (Nsq e a b (HΛ.toL2 w)) := by
        rw [Real.sqrt_mul hh2, Real.sqrt_mul hC0, Real.sqrt_sq_eq_abs]

/-- Discrete exactness with bounded potentials: a discrete cocycle of positive degree is `d`
of a discrete form with comparable norm. -/
theorem exists_discrete_potential (hab : ∀ i, a i < b i) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (N : Fin n → ℕ) (hN : ∀ i, 0 < N i) (z : (subcomplex e hab hN).carrier (k + 1)),
      HΛ.d (z : HΛ (box e a b) (k + 1)) = 0 →
      ∃ ρ : (subcomplex e hab hN).carrier k,
        HΛ.d (ρ : HΛ (box e a b) k) = (z : HΛ (box e a b) (k + 1)) ∧ ‖(ρ : HΛ (box e a b) k)‖ ≤ C * ‖(z : HΛ (box e a b) (k + 1))‖ := by
  obtain ⟨c, hc⟩ := exists_poincareConst e hab k
  refine ⟨c * uniformConst n, mul_nonneg hc.nonneg (uniformConst_nonneg n), fun N hN z hz => ?_⟩
  obtain ⟨τ, hτ⟩ := exact_box hab (z : HΛ (box e a b) (k + 1)) hz
  have hb : (z : HΛ (box e a b) (k + 1)) ∈
      ((deRhamComplex (isOpen_box e a b)).segment k).coboundaries := ⟨τ, hτ⟩
  obtain ⟨ρ₀, hρ₀, hn⟩ := hc.exists_potential hb
  refine ⟨⟨(projection e hab hN).π k ρ₀, (projection e hab hN).π_mem k ρ₀⟩, ?_, ?_⟩
  · have h1 : (deRhamComplex (isOpen_box e a b)).d k ((projection e hab hN).π k ρ₀) =
        (projection e hab hN).π (k + 1) ((deRhamComplex (isOpen_box e a b)).d k ρ₀) :=
      ((projection e hab hN).comm k ρ₀).symm
    change (deRhamComplex (isOpen_box e a b)).d k ((projection e hab hN).π k ρ₀) = _
    rw [h1]
    have : (deRhamComplex (isOpen_box e a b)).d k ρ₀ = (z : HΛ (box e a b) (k + 1)) := hρ₀
    rw [this]
    exact (projection e hab hN).π_id (k + 1) _ z.2
  · change ‖(projection e hab hN).π k ρ₀‖ ≤ _
    calc ‖(projection e hab hN).π k ρ₀‖ ≤ ‖(projection e hab hN).π k‖ * ‖ρ₀‖ :=
          ((projection e hab hN).π k).le_opNorm _
      _ ≤ uniformConst n * (c * ‖(z : HΛ (box e a b) (k + 1))‖) :=
          mul_le_mul (norm_projection_le e hab hN k) hn (norm_nonneg _) (uniformConst_nonneg n)
      _ = c * uniformConst n * ‖(z : HΛ (box e a b) (k + 1))‖ := by ring

/-- Discrete Poincaré inequality, uniform in the grid. -/
theorem exists_discrete_poincare (hab : ∀ i, a i < b i) (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (N : Fin n → ℕ) (hN : ∀ i, 0 < N i) (w : (subcomplex e hab hN).carrier j),
      (∀ z : (subcomplex e hab hN).carrier j, HΛ.d (z : HΛ (box e a b) j) = 0 →
        ⟪(w : HΛ (box e a b) j), (z : HΛ (box e a b) j)⟫ = 0) →
      ‖(w : HΛ (box e a b) j)‖ ≤ C * ‖HΛ.toL2 (HΛ.d (w : HΛ (box e a b) j))‖ := by
  obtain ⟨c, hc⟩ := exists_poincareConst e hab j
  refine ⟨c * uniformConst n, mul_nonneg hc.nonneg (uniformConst_nonneg n), fun N hN w hw => ?_⟩
  have hgrid : ((subcomplex e hab hN).segment j).toShort.HasPoincareConst (c * uniformConst n) :=
    ((projection e hab hN).segment j).hasPoincareConst hc
      (norm_projection_le e hab hN j) (norm_projection_le e hab hN (j + 1))
  have h1 := hgrid.le₀ w ((Submodule.mem_orthogonal _ _).2 (by
    intro u hu
    have hu' : HΛ.d (u : HΛ (box e a b) j) = 0 := by
      have := (ShortHilbertComplex.mem_cocycles₀ (S := ((subcomplex e hab hN).segment j).toShort)).1 hu
      exact congrArg Subtype.val this
    exact (real_inner_comm (w : HΛ (box e a b) j) (u : HΛ (box e a b) j)).trans (hw u hu')))
  have h2 := ((subcomplex e hab hN).segment j).toShort.norm_ι₁_d₀ w
  have h3 : ‖(w : HΛ (box e a b) j)‖ ≤ c * uniformConst n * ‖((subcomplex e hab hN).segment j).toShort.d₀ w‖ := h1
  rw [← h2] at h3
  exact h3

end Fourier

end FEEC
