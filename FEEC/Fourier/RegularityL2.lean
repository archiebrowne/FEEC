/-
Regularity statements valid for arbitrary square-integrable loads.
-/
import FEEC.Fourier.Regularity
import FEEC.Fourier.Synthesis

/-!
# Regularity for `L²` loads

* `Fourier.exists_regularity_L2`: for every `L²` load, `Nsq u + Nsq du ≤ C ‖f‖²`.
* `Fourier.Nsq_le_of_perp`: an element of `HΛ` orthogonal to `ker d` has
  `Nsq y ≤ ‖dy‖²`.
* `Fourier.exists_dual_of_perp`: for `z ⟂ ker d` there is `r` with `‖z‖² = ⟪dz, dr⟫` and
  `Nsq (dr) ≤ ‖z‖²`.
-/

namespace FEEC

namespace Fourier

open MeasureTheory Tensor

local notation "⟪" x ", " y "⟫" => inner ℝ x y

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {n : ℕ}
  {e : OrthonormalBasis (Fin n) ℝ E} {a b : Fin n → ℝ}

theorem cwedge_smul (v : E) (t : ℝ) (α : Covector E k) :
    cwedge v (t • α) = t • cwedge v α := by
  simp only [cwedge, Covector.toAlt, map_smul]

theorem cwedge_zero_right (v : E) : cwedge v (0 : Covector E k) = 0 := by
  have := norm_cwedge_le v (0 : Covector E k)
  simpa using this

theorem cwedge_zero_left (α : Covector E k) : cwedge (0 : E) α = 0 := by
  have := norm_cwedge_le (0 : E) α
  simpa using this

theorem ccontr_zero (v : E) : ccontr v (0 : Covector E (k + 1)) = 0 := by
  have := norm_ccontr_le v (0 : Covector E (k + 1))
  simpa using this

theorem cwedge_cwedge_self (v : E) (α : Covector E k) :
    cwedge v (cwedge v α) = 0 := by
  unfold cwedge
  rw [Covector.toAlt_ofAlt, wedgeLeft_wedgeLeft_self]
  simp

theorem xi_zero : xi e a b (0 : Fin n → ℕ) = 0 := by
  simp [xi, freq]

/-- Orthogonality to `ker d` forces the coefficient to be orthogonal to `ker (ξ ∧ ·)`. -/
theorem perp_coef_orth (hab : ∀ i, a i < b i) {j : ℕ} {y : HΛ (box e a b) j}
    (hy : y ∈ (LinearMap.ker (HΛ.d : HΛ (box e a b) j →L[ℝ] HΛ (box e a b) (j + 1)).toLinearMap)ᗮ)
    (m : Fin n → ℕ) (β : Covector E j) (hβ : cwedge (xi e a b m) β = 0) :
    ⟪coef e a b (HΛ.toL2 y) m, β⟫ = 0 := by
  have h0 : synth e a b m (0 : Covector E (j + 1)) = 0 := by simp [synth]
  have hk : synthH e a b hab m β ∈
      LinearMap.ker (HΛ.d : HΛ (box e a b) j →L[ℝ] HΛ (box e a b) (j + 1)).toLinearMap := by
    rw [LinearMap.mem_ker]
    refine Subtype.ext ?_
    show (WithLp.toLp 2 ((synthH e a b hab m β).1.snd, 0) :
      WithLp 2 (L2Form (box e a b) (j + 1) × L2Form (box e a b) (j + 1 + 1))) = 0
    have : (synthH e a b hab m β).1.snd = 0 := by
      show synth e a b m (cwedge (xi e a b m) β) = 0
      rw [hβ, h0]
    rw [this]; rfl
  have h1 := (Submodule.mem_orthogonal _ _).1 hy _ hk
  have h2 : ⟪synthH e a b hab m β, y⟫ =
      ⟪synth e a b m β, HΛ.toL2 y⟫ + ⟪synth e a b m (cwedge (xi e a b m) β), HΛ.toL2 (HΛ.d y)⟫ :=
    by
      rw [Submodule.coe_inner]
      exact WithLp.prod_inner_apply _ _
  rw [h2, hβ, h0, inner_zero_left, add_zero, real_inner_comm, inner_synth hab] at h1
  rcases mul_eq_zero.1 h1 with h | h
  · exact absurd h (normProd_pos hab m).ne'
  · exact h

theorem perp_coef (hab : ∀ i, a i < b i) {j : ℕ} {y : HΛ (box e a b) j}
    (hy : y ∈ (LinearMap.ker (HΛ.d : HΛ (box e a b) j →L[ℝ] HΛ (box e a b) (j + 1)).toLinearMap)ᗮ)
    (m : Fin n → ℕ) :
    ‖cwedge (xi e a b m) (coef e a b (HΛ.toL2 y) m)‖ ^ 2 =
      ‖xi e a b m‖ ^ 2 * ‖coef e a b (HΛ.toL2 y) m‖ ^ 2 ∧
    (‖xi e a b m‖ = 0 → coef e a b (HΛ.toL2 y) m = 0) := by
  set v := coef e a b (HΛ.toL2 y) m with hv
  set ξ := xi e a b m
  by_cases hξ : ‖ξ‖ = 0
  · have hξ0 : ξ = 0 := norm_eq_zero.1 hξ
    have hv0 : v = 0 := by
      have := perp_coef_orth hab hy m v (by
        show cwedge ξ v = 0
        rw [hξ0]; exact cwedge_zero_left _)
      exact inner_self_eq_zero.1 this
    refine ⟨?_, fun _ => hv0⟩
    rw [hξ, hv0, cwedge_zero_right]; simp
  · refine ⟨?_, fun h => absurd h hξ⟩
    have hpos : 0 < ‖ξ‖ ^ 2 := by positivity
    set δ := ccontr ξ (cwedge ξ v)
    have h1 : cwedge ξ δ = (‖ξ‖ ^ 2) • cwedge ξ v := by
      have := ccontr_cwedge_add ξ (cwedge ξ v)
      rw [cwedge_cwedge_self] at this
      rw [ccontr_zero, zero_add] at this
      exact this
    have h2 : cwedge ξ ((‖ξ‖ ^ 2) • v - δ) = 0 := by
      have : cwedge ξ ((‖ξ‖ ^ 2) • v - δ) = (‖ξ‖ ^ 2) • cwedge ξ v - cwedge ξ δ := by
        simp only [cwedge, Covector.toAlt, map_sub, map_smul]
      rw [this, h1, sub_self]
    have h3 := perp_coef_orth hab hy m _ h2
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at h3
    have h4 : ⟪v, δ⟫ = ‖cwedge ξ v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_cwedge]
    rw [h4] at h3
    linarith

theorem hasSum_inner_coef (hab : ∀ i, a i < b i) {k : ℕ} (w v : L2Form (box e a b) k) :
    HasSum (fun m => normProd a b m * ⟪coef e a b w m, coef e a b v m⟫) ⟪w, v⟫ := by
  have := (innerSL ℝ w).hasSum (hasSum_synth_coef hab v)
  simpa [inner_synth hab] using this

theorem aux_inv {x c₀ : ℝ} (hc : 0 < c₀) (hx : c₀ ≤ x) :
    (1 + x ^ 2) * ((x ^ 2)⁻¹) ^ 2 ≤ 1 / c₀ ^ 4 + 1 / c₀ ^ 2 := by
  have hx0 : 0 < x := hc.trans_le hx
  have : (1 + x ^ 2) * ((x ^ 2)⁻¹) ^ 2 = (x ^ 4)⁻¹ + (x ^ 2)⁻¹ := by field_simp
  rw [this, one_div, one_div]
  gcongr

theorem exists_regularity_L2 (hab : ∀ i, a i < b i) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (f : L2Form (box e a b) (k + 1)) (σ : HΛ (box e a b) k) (u p : HΛ (box e a b) (k + 1)),
      ((deRhamComplex (isOpen_box e a b)).segment k).IsSolution f σ u p →
      Summable (nTerm e a b (HΛ.toL2 u)) ∧ Summable (nTerm e a b (HΛ.toL2 (HΛ.d u))) ∧
      Nsq e a b (HΛ.toL2 u) + Nsq e a b (HΛ.toL2 (HΛ.d u)) ≤ C * ‖f‖ ^ 2 := by
  obtain ⟨c, hc, hxi⟩ := exists_norm_xi_ge (e := e) (a := a) (b := b) hab
  refine ⟨1 + 1 / c ^ 2, by positivity, ?_⟩
  intro f σ u p h
  have hN := normProd_pos hab
  have hP := hasSum_norm_sq_coef (e := e) hab f
  set F : (Fin n → ℕ) → ℝ := fun m => normProd a b m * ‖coef e a b f m‖ ^ 2 with hF
  have hFs : Summable F := hP.summable
  have pt : ∀ m, nTerm e a b (HΛ.toL2 u) m ≤ (1 / c ^ 2) * F m ∧
      nTerm e a b (HΛ.toL2 (HΛ.d u)) m ≤ F m := by
    intro m
    have hu := coef_u hab h m
    have hσ := coef_sigma hab h m
    have hxc : c ≤ ‖xi e a b m‖ ∨ ‖coef e a b (HΛ.toL2 u) m‖ = 0 := by
      by_cases hm : m = 0
      · right; subst hm; rw [coef_zero_freq hab]; simp
      · left; exact hxi m hm
    have hφ : ‖coef e a b f m‖ = ‖xi e a b m‖ ^ 2 * ‖coef e a b (HΛ.toL2 u) m‖ := by
      rw [← hu, norm_smul]; simp
    obtain ⟨b1, b2, b3, b4⟩ := aux_bounds (norm_nonneg _) (norm_nonneg (coef e a b (HΛ.toL2 σ) m))
      (norm_nonneg (coef e a b (HΛ.toL2 (HΛ.d σ)) m)) (norm_nonneg (coef e a b (HΛ.toL2 (HΛ.d u)) m))
      (norm_nonneg (coef e a b (HΛ.toL2 u) m)) hφ hc hxc
      (by rw [hσ]; exact norm_ccontr_le _ _)
      (by rw [coef_d hab]; exact norm_cwedge_le _ _)
      (by rw [coef_d hab]; exact norm_cwedge_le _ _)
    have hNm := hN m
    refine ⟨?_, ?_⟩
    · unfold nTerm; simp only [hF]
      calc _ = normProd a b m * (‖xi e a b m‖ ^ 2 * ‖coef e a b (HΛ.toL2 u) m‖ ^ 2) := by ring
        _ ≤ normProd a b m * ((1 / c ^ 2) * ‖coef e a b f m‖ ^ 2) :=
            mul_le_mul_of_nonneg_left b3 hNm.le
        _ = _ := by ring
    · unfold nTerm; simp only [hF]
      calc _ = normProd a b m * (‖xi e a b m‖ ^ 2 * ‖coef e a b (HΛ.toL2 (HΛ.d u)) m‖ ^ 2) := by
            ring
        _ ≤ _ := mul_le_mul_of_nonneg_left b4 hNm.le
  have nn : ∀ (w : L2Form (box e a b) (k + 1)) m, 0 ≤ nTerm e a b w m := fun w m => by
    unfold nTerm; have := hN m; positivity
  have nn'' : ∀ (w : L2Form (box e a b) (k + 2)) m, 0 ≤ nTerm e a b w m := fun w m => by
    unfold nTerm; have := hN m; positivity
  have s3 : Summable (nTerm e a b (HΛ.toL2 u)) :=
    Summable.of_nonneg_of_le (nn _) (fun m => (pt m).1) (hFs.mul_left _)
  have s4 : Summable (nTerm e a b (HΛ.toL2 (HΛ.d u))) :=
    Summable.of_nonneg_of_le (nn'' _) (fun m => (pt m).2) hFs
  refine ⟨s3, s4, ?_⟩
  have t3 : Nsq e a b (HΛ.toL2 u) ≤ (1 / c ^ 2) * ‖f‖ ^ 2 := by
    rw [← hP.tsum_eq, ← tsum_mul_left]
    exact Summable.tsum_le_tsum (fun m => (pt m).1) s3 (hFs.mul_left _)
  have t4 : Nsq e a b (HΛ.toL2 (HΛ.d u)) ≤ ‖f‖ ^ 2 := by
    rw [← hP.tsum_eq]; exact Summable.tsum_le_tsum (fun m => (pt m).2) s4 hFs
  nlinarith

theorem Nsq_le_of_perp (hab : ∀ i, a i < b i) {j : ℕ} {y : HΛ (box e a b) j}
    (hy : y ∈ (LinearMap.ker (HΛ.d : HΛ (box e a b) j →L[ℝ] HΛ (box e a b) (j + 1)).toLinearMap)ᗮ) :
    Summable (nTerm e a b (HΛ.toL2 y)) ∧
      Nsq e a b (HΛ.toL2 y) ≤ ‖HΛ.toL2 (HΛ.d y)‖ ^ 2 := by
  have hP := hasSum_norm_sq_coef (e := e) hab (HΛ.toL2 (HΛ.d y))
  have heq : nTerm e a b (HΛ.toL2 y) =
      fun m => normProd a b m * ‖coef e a b (HΛ.toL2 (HΛ.d y)) m‖ ^ 2 := by
    funext m
    rw [coef_d hab, (perp_coef hab hy m).1]
    unfold nTerm; ring
  rw [← heq] at hP
  exact ⟨hP.summable, le_of_eq hP.tsum_eq⟩

theorem exists_dual_of_perp (hab : ∀ i, a i < b i) {j : ℕ} {z : HΛ (box e a b) j}
    (hz : z ∈ (LinearMap.ker (HΛ.d : HΛ (box e a b) j →L[ℝ] HΛ (box e a b) (j + 1)).toLinearMap)ᗮ) :
    ∃ r : HΛ (box e a b) j,
      ‖HΛ.toL2 z‖ ^ 2 = ⟪HΛ.toL2 (HΛ.d z), HΛ.toL2 (HΛ.d r)⟫ ∧
      Summable (nTerm e a b (HΛ.toL2 (HΛ.d r))) ∧
      Nsq e a b (HΛ.toL2 (HΛ.d r)) ≤ ‖HΛ.toL2 z‖ ^ 2 := by
  obtain ⟨c₀, hc₀, hxi⟩ := exists_norm_xi_ge (e := e) (a := a) (b := b) hab
  have hN := normProd_pos hab
  obtain ⟨c, hcdef⟩ : ∃ c : (Fin n → ℕ) → Covector E j,
      ∀ m, c m = ((‖xi e a b m‖ ^ 2)⁻¹) • coef e a b (HΛ.toL2 z) m := ⟨_, fun _ => rfl⟩
  have hcallow : ∀ m, allow e m (c m) = c m := by
    intro m
    rw [hcdef, ← allowL_apply, map_smul, allowL_apply, allow_coef hab]
  have hP := hasSum_norm_sq_coef (e := e) hab (HΛ.toL2 z)
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 1 / c₀ ^ 4 + 1 / c₀ ^ 2 := ⟨_, rfl⟩
  have hcn : ∀ m, ‖c m‖ = (‖xi e a b m‖ ^ 2)⁻¹ * ‖coef e a b (HΛ.toL2 z) m‖ := by
    intro m
    rw [hcdef, norm_smul]; simp
  have hs : Summable fun m => normProd a b m * (1 + ‖xi e a b m‖ ^ 2) * ‖c m‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun m => by have := hN m; positivity) (fun m => ?_)
      (hP.summable.mul_left K)
    by_cases hm : m = 0
    · subst hm
      have : ‖xi e a b (0 : Fin n → ℕ)‖ = 0 := by rw [xi_zero]; simp
      rw [hcn, this]
      have := hN 0
      have hK0 : 0 ≤ K := by rw [hK]; positivity
      simp
      positivity
    · have hx := hxi m hm
      have h1 := hK ▸ aux_inv hc₀ hx
      rw [hcn, mul_pow]
      have hNm := hN m
      calc normProd a b m * (1 + ‖xi e a b m‖ ^ 2) *
            (((‖xi e a b m‖ ^ 2)⁻¹) ^ 2 * ‖coef e a b (HΛ.toL2 z) m‖ ^ 2)
          = normProd a b m * ((1 + ‖xi e a b m‖ ^ 2) * ((‖xi e a b m‖ ^ 2)⁻¹) ^ 2) *
              ‖coef e a b (HΛ.toL2 z) m‖ ^ 2 := by ring
        _ ≤ normProd a b m * K * ‖coef e a b (HΛ.toL2 z) m‖ ^ 2 := by gcongr
        _ = _ := by ring
  obtain ⟨r, hr⟩ := exists_HΛ_of_coef hab c hcallow hs
  have hcw : ∀ m, cwedge (xi e a b m) (c m) =
      ((‖xi e a b m‖ ^ 2)⁻¹) • cwedge (xi e a b m) (coef e a b (HΛ.toL2 z) m) := by
    intro m; rw [hcdef]; exact cwedge_smul _ _ _
  have hdr : ∀ m, coef e a b (HΛ.toL2 (HΛ.d r)) m = cwedge (xi e a b m) (c m) := by
    intro m; rw [coef_d hab, hr]
  have hdz : ∀ m, coef e a b (HΛ.toL2 (HΛ.d z)) m =
      cwedge (xi e a b m) (coef e a b (HΛ.toL2 z) m) := fun m => coef_d hab z m
  have hid : ∀ m, normProd a b m * ⟪coef e a b (HΛ.toL2 (HΛ.d z)) m,
      coef e a b (HΛ.toL2 (HΛ.d r)) m⟫ = normProd a b m * ‖coef e a b (HΛ.toL2 z) m‖ ^ 2 := by
    intro m
    rw [hdr, hdz, hcw, real_inner_smul_right, real_inner_self_eq_norm_sq]
    obtain ⟨h1, h2⟩ := perp_coef hab hz m
    by_cases hx : ‖xi e a b m‖ = 0
    · rw [h2 hx, cwedge_zero_right]; simp
    · rw [h1]; field_simp
  have hS := hasSum_inner_coef hab (HΛ.toL2 (HΛ.d z)) (HΛ.toL2 (HΛ.d r))
  simp only [hid] at hS
  have heq : ‖HΛ.toL2 z‖ ^ 2 = ⟪HΛ.toL2 (HΛ.d z), HΛ.toL2 (HΛ.d r)⟫ := hP.unique hS
  refine ⟨r, heq, ?_⟩
  have pt : ∀ m, nTerm e a b (HΛ.toL2 (HΛ.d r)) m ≤
      normProd a b m * ‖coef e a b (HΛ.toL2 z) m‖ ^ 2 := by
    intro m
    unfold nTerm
    rw [hdr, hcw, norm_smul]
    obtain ⟨h1, h2⟩ := perp_coef hab hz m
    have hNm := hN m
    by_cases hx : ‖xi e a b m‖ = 0
    · rw [hx]; simp; positivity
    · have hx2 : ‖xi e a b m‖ ^ 2 ≠ 0 := by positivity
      rw [mul_pow, h1]
      simp only [norm_inv, norm_pow, norm_norm]
      have : normProd a b m * ‖xi e a b m‖ ^ 2 *
          ((((‖xi e a b m‖ ^ 2)⁻¹) ^ 2) * (‖xi e a b m‖ ^ 2 * ‖coef e a b (HΛ.toL2 z) m‖ ^ 2)) =
          normProd a b m * ‖coef e a b (HΛ.toL2 z) m‖ ^ 2 := by field_simp
      linarith
  have s : Summable (nTerm e a b (HΛ.toL2 (HΛ.d r))) :=
    Summable.of_nonneg_of_le (fun m => by unfold nTerm; have := hN m; positivity) pt hP.summable
  refine ⟨s, ?_⟩
  rw [← hP.tsum_eq]
  exact Summable.tsum_le_tsum pt s hP.summable

end Fourier

end FEEC
