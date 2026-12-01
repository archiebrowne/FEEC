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

section Solutions

variable {hab : ∀ i, a i < b i} {N : Fin n → ℕ} {hN : ∀ i, 0 < N i}
  {f : L2Form (box e a b) (k + 1)} {σ : HΛ (box e a b) k} {u p : HΛ (box e a b) (k + 1)}
  {σh : (subcomplex e hab hN).carrier k} {uh ph : (subcomplex e hab hN).carrier (k + 1)}

theorem sigma_mem_perp
    (hs : ((deRhamComplex (isOpen_box e a b)).segment k).IsSolution f σ u p) :
    σ ∈ (LinearMap.ker
      (HΛ.d : HΛ (box e a b) k →L[ℝ] HΛ (box e a b) (k + 1)).toLinearMap)ᗮ := by
  sorry

theorem p_eq_zero (hab : ∀ i, a i < b i)
    (hs : ((deRhamComplex (isOpen_box e a b)).segment k).IsSolution f σ u p) : p = 0 := by
  sorry

theorem ph_eq_zero
    (hsh : ((subcomplex e hab hN).segment k).toShort.IsSolution f σh uh ph) : ph = 0 := by
  sorry

theorem sigmah_perp
    (hsh : ((subcomplex e hab hN).segment k).toShort.IsSolution f σh uh ph)
    (τ : (subcomplex e hab hN).carrier k) (hτ : HΛ.d (τ : HΛ (box e a b) k) = 0) :
    ⟪(σh : HΛ (box e a b) k), (τ : HΛ (box e a b) k)⟫ = 0 := by
  sorry

/-- Error equation (A). -/
theorem error_eq_A
    (hs : ((deRhamComplex (isOpen_box e a b)).segment k).IsSolution f σ u p)
    (hsh : ((subcomplex e hab hN).segment k).toShort.IsSolution f σh uh ph)
    (τ : (subcomplex e hab hN).carrier k) :
    ⟪HΛ.toL2 σ - HΛ.toL2 (σh : HΛ (box e a b) k), HΛ.toL2 (τ : HΛ (box e a b) k)⟫ =
      ⟪HΛ.toL2 (HΛ.d (τ : HΛ (box e a b) k)),
        HΛ.toL2 u - HΛ.toL2 (uh : HΛ (box e a b) (k + 1))⟫ := by
  sorry

/-- Error equation (B). -/
theorem error_eq_B
    (hs : ((deRhamComplex (isOpen_box e a b)).segment k).IsSolution f σ u p)
    (hsh : ((subcomplex e hab hN).segment k).toShort.IsSolution f σh uh ph)
    (v : (subcomplex e hab hN).carrier (k + 1)) :
    ⟪HΛ.toL2 (HΛ.d σ) - HΛ.toL2 (HΛ.d (σh : HΛ (box e a b) k)),
        HΛ.toL2 (v : HΛ (box e a b) (k + 1))⟫ +
      ⟪HΛ.toL2 (HΛ.d u) - HΛ.toL2 (HΛ.d (uh : HΛ (box e a b) (k + 1))),
        HΛ.toL2 (HΛ.d (v : HΛ (box e a b) (k + 1)))⟫ = 0 := by
  sorry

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
  sorry

/-- Approximation by the cochain projection, in terms of the Fourier seminorm. -/
theorem exists_approx_HΛ (hab : ∀ i, a i < b i) (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (N : Fin n → ℕ) (hN : ∀ i, 0 < N i) (h : ℝ)
      (_ : ∀ i, Ref.meshH (a i) (b i) (N i) ≤ h) (w : HΛ (box e a b) j)
      (_ : Summable (nTerm e a b (HΛ.toL2 w))),
      ‖HΛ.toL2 w - HΛ.toL2 ((projection e hab hN).π j w)‖ ≤
        C * |h| * Real.sqrt (Nsq e a b (HΛ.toL2 w)) := by
  sorry

/-- Discrete exactness with bounded potentials: a discrete cocycle of positive degree is `d`
of a discrete form with comparable norm. -/
theorem exists_discrete_potential (hab : ∀ i, a i < b i) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (N : Fin n → ℕ) (hN : ∀ i, 0 < N i) (z : (subcomplex e hab hN).carrier (k + 1)),
      HΛ.d (z : HΛ (box e a b) (k + 1)) = 0 →
      ∃ ρ : (subcomplex e hab hN).carrier k,
        HΛ.d (ρ : HΛ (box e a b) k) = (z : HΛ (box e a b) (k + 1)) ∧ ‖(ρ : HΛ (box e a b) k)‖ ≤ C * ‖(z : HΛ (box e a b) (k + 1))‖ := by
  sorry

/-- Discrete Poincaré inequality, uniform in the grid. -/
theorem exists_discrete_poincare (hab : ∀ i, a i < b i) (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (N : Fin n → ℕ) (hN : ∀ i, 0 < N i) (w : (subcomplex e hab hN).carrier j),
      (∀ z : (subcomplex e hab hN).carrier j, HΛ.d (z : HΛ (box e a b) j) = 0 →
        ⟪(w : HΛ (box e a b) j), (z : HΛ (box e a b) j)⟫ = 0) →
      ‖(w : HΛ (box e a b) j)‖ ≤ C * ‖HΛ.toL2 (HΛ.d (w : HΛ (box e a b) j))‖ := by
  sorry

end Fourier

end FEEC
