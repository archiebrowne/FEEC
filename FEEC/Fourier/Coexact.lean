/-
The coexact part of a load in HΛ has Fourier H¹-seminorm controlled by its derivative.
-/
import FEEC.Fourier.RegularityL2

namespace FEEC

namespace Fourier

open MeasureTheory Tensor

local notation "⟪" x ", " y "⟫" => inner ℝ x y

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {n : ℕ}
  {e : OrthonormalBasis (Fin n) ℝ E} {a b : Fin n → ℝ}

theorem coef_sub (w v : L2Form (box e a b) k) (m : Fin n → ℕ) :
    coef e a b (w - v) m = coef e a b w m - coef e a b v m := by
  unfold coef
  simp only [inner_sub_left, sub_div, sub_smul, Finset.sum_sub_distrib, smul_sub]

theorem cwedge_sub (v : E) (α β : Covector E k) :
    cwedge v (α - β) = cwedge v α - cwedge v β := by
  unfold cwedge
  simp only [Covector.toAlt, map_sub]

theorem ccontr_ccontr_self (v : E) (β : Covector E (k + 2)) :
    ccontr v (ccontr v β) = 0 := by
  unfold ccontr
  rw [Covector.toAlt_ofAlt, curryLeft_curryLeft_self, map_zero]

/-- If the load lies in `HΛ`, the coexact part `f − dσ` of the solution has
`Nsq (f − dσ) ≤ ‖df‖²`. -/
theorem summable_nTerm_coexact_and_le (hab : ∀ i, a i < b i) {k : ℕ}
    (F : HΛ (box e a b) (k + 1)) {σ : HΛ (box e a b) k} {u p : HΛ (box e a b) (k + 1)}
    (hs : ((deRhamComplex (isOpen_box e a b)).segment k).IsSolution (HΛ.toL2 F) σ u p) :
    Summable (nTerm e a b (HΛ.toL2 F - HΛ.toL2 (HΛ.d σ))) ∧
      Nsq e a b (HΛ.toL2 F - HΛ.toL2 (HΛ.d σ)) ≤ ‖HΛ.toL2 (HΛ.d F)‖ ^ 2 := by
  have hN := normProd_pos hab
  have key : ∀ m, nTerm e a b (HΛ.toL2 F - HΛ.toL2 (HΛ.d σ)) m =
      normProd a b m * ‖coef e a b (HΛ.toL2 (HΛ.d F)) m‖ ^ 2 := by
    intro m
    set ξ := xi e a b m
    set û := coef e a b (HΛ.toL2 u) m
    have hfF : coef e a b (HΛ.toL2 F) m = (‖ξ‖ ^ 2) • û := (coef_u hab hs m).symm
    have hg0 : coef e a b (HΛ.toL2 F - HΛ.toL2 (HΛ.d σ)) m =
        coef e a b (HΛ.toL2 F) m - cwedge ξ (ccontr ξ û) := by
      rw [coef_sub, coef_d hab, coef_sigma hab hs]
    have hg : coef e a b (HΛ.toL2 F - HΛ.toL2 (HΛ.d σ)) m =
        ccontr ξ (cwedge ξ û) := by
      rw [hg0, hfF, ← ccontr_cwedge_add ξ û]; abel
    have h2 : cwedge ξ (coef e a b (HΛ.toL2 F - HΛ.toL2 (HΛ.d σ)) m) =
        coef e a b (HΛ.toL2 (HΛ.d F)) m := by
      rw [hg0, cwedge_sub, cwedge_cwedge_self, sub_zero, coef_d hab]
    have h3 := norm_sq_cwedge_add ξ (coef e a b (HΛ.toL2 F - HΛ.toL2 (HΛ.d σ)) m)
    rw [hg, ccontr_ccontr_self, norm_zero, ← hg, h2] at h3
    unfold nTerm
    rw [mul_assoc, ← h3]
    ring
  have hs' := hasSum_norm_sq_coef hab (HΛ.toL2 (HΛ.d F))
  have hs'' : HasSum (nTerm e a b (HΛ.toL2 F - HΛ.toL2 (HΛ.d σ))) (‖HΛ.toL2 (HΛ.d F)‖ ^ 2) := by
    convert hs' using 1
    funext m; exact key m
  exact ⟨hs''.summable, by unfold Nsq; rw [hs''.tsum_eq]⟩

end Fourier

end FEEC
