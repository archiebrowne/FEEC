/-
A smoothing operator on a box that commutes with the exterior derivative.
-/
import FEEC.DeRham.WeakWhitney
import FEEC.Tensor.KuhnHat

/-!
# Commuting smoothing on a box

Let `c` be the centre of the box `Ω = box e a b`, and fix `0 < r` smaller than every
half-width. For `0 < s < 1` and `‖y‖ ≤ 1`, the affine map
`Φ_{s,y}(x) = c + (1 − s)(x − c) + s r y` sends the closed box into the open box. Let `ρ` be a
fixed smooth bump on the unit ball with integral one. Define

`R_s ω (x) = ∫ ρ(y) (Φ_{s,y}^* ω)(x) dy = (1 − s)ᵏ ∫ ρ(y) ω(Φ_{s,y} x) dy`

(with `ω` extended by zero outside the box).

## Main results

* `contDiff_smoothOp`: `R_s ω` is smooth on all of `E`.
* `exists_norm_smoothOp_le`: `‖R_s ω‖_{L²(Ω)} ≤ C ‖ω‖`, uniformly in `s ∈ (0, 1/2]`.
* `extDeriv_smoothOp`: **`d R_s = R_s d`** on `HΛ(Ω)`, at every point of the closed box.
* `tendsto_smoothOp`: `R_s ω → ω` in `L²(Ω)` as `s → 0⁺`.
* `exists_smooth_near`: **smooth forms are dense in `HΛ(Ω)`**.
-/

namespace FEEC

open MeasureTheory Filter Topology

local notation "⟪" x ", " y "⟫" => inner ℝ x y

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {n : ℕ}
  (e : OrthonormalBasis (Fin n) ℝ E) (a b : Fin n → ℝ) {k : ℕ}

/-- The centre of the box. -/
noncomputable def boxCenter : E := ∑ i, ((a i + b i) / 2) • e i

/-- The shrink-and-translate map `Φ_{s,y}(x) = c + (1 − s)(x − c) + s r y`. -/
noncomputable def shrinkMap (r s : ℝ) (y x : E) : E :=
  boxCenter e a b + (1 - s) • (x - boxCenter e a b) + (s * r) • y

/-- A fixed smooth bump on the unit ball with integral one. -/
noncomputable def unitBump : E → ℝ :=
  (⟨1 / 2, 1, by norm_num, by norm_num⟩ : ContDiffBump (0 : E)).normed volume

/-- The smoothing operator `R_s`. -/
noncomputable def smoothOp (r s : ℝ) (ω : L2Form (box e a b) k) (x : E) : Covector E k :=
  ∫ y, unitBump y • ((1 - s) ^ k • (box e a b).indicator (⇑ω) (shrinkMap e a b r s y x))

variable {e a b}

theorem shrinkMap_mem_box (hab : ∀ i, a i < b i) {r s : ℝ} (hr : 0 < r)
    (hrw : ∀ i, r < (b i - a i) / 2) (hs0 : 0 < s) (hs1 : s < 1) {y x : E} (hy : ‖y‖ ≤ 1)
    (hx : x ∈ closure (box e a b)) : shrinkMap e a b r s y x ∈ box e a b := by
  sorry

theorem contDiff_smoothOp (hab : ∀ i, a i < b i) {r s : ℝ} (hr : 0 < r)
    (hrw : ∀ i, r < (b i - a i) / 2) (hs0 : 0 < s) (hs1 : s < 1)
    (ω : L2Form (box e a b) k) : ContDiff ℝ (⊤ : ℕ∞) (smoothOp e a b r s ω) := by
  sorry

theorem memLp_smoothOp (hab : ∀ i, a i < b i) {r s : ℝ} (hr : 0 < r)
    (hrw : ∀ i, r < (b i - a i) / 2) (hs0 : 0 < s) (hs1 : s < 1)
    (ω : L2Form (box e a b) k) :
    MemLp (smoothOp e a b r s ω) 2 (volume.restrict (box e a b)) := by
  sorry

/-- **Uniform `L²` bound.** -/
theorem exists_norm_smoothOp_le (hab : ∀ i, a i < b i) {r : ℝ} (hr : 0 < r)
    (hrw : ∀ i, r < (b i - a i) / 2) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1 / 2) (ω : L2Form (box e a b) k),
      ‖(memLp_smoothOp hab hr hrw hs0 (by linarith) ω).toLp _‖ ≤ C * ‖ω‖ := by
  sorry

/-- **Smoothing commutes with the exterior derivative.** -/
theorem extDeriv_smoothOp (hab : ∀ i, a i < b i) {r s : ℝ} (hr : 0 < r)
    (hrw : ∀ i, r < (b i - a i) / 2) (hs0 : 0 < s) (hs1 : s < 1)
    (p : HΛ (box e a b) k) {x : E} (hx : x ∈ closure (box e a b)) :
    Covector.ofAlt (extDeriv (fun z => (smoothOp e a b r s (HΛ.toL2 p) z).toAlt) x) =
      smoothOp e a b r s (HΛ.toL2 (HΛ.d p)) x := by
  sorry

/-- **`R_s ω → ω` in `L²`.** -/
theorem tendsto_smoothOp (hab : ∀ i, a i < b i) {r : ℝ} (hr : 0 < r)
    (hrw : ∀ i, r < (b i - a i) / 2) (ω : L2Form (box e a b) k) :
    Tendsto (fun s : ℝ => if h : 0 < s ∧ s < 1 then
        (memLp_smoothOp hab hr hrw h.1 h.2 ω).toLp _ else ω) (𝓝[>] 0) (𝓝 ω) := by
  sorry

/-- **Smooth forms are dense in `HΛ` of a box.** -/
theorem exists_smooth_near (hab : ∀ i, a i < b i) (p : HΛ (box e a b) k) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (ω : E → E [⋀^Fin k]→L[ℝ] ℝ) (hω : ContDiff ℝ (⊤ : ℕ∞) ω)
      (hdω : Continuous (extDeriv ω)),
      ‖(memLp_ofAlt_of_continuous (isOpen_box e a b) (Tensor.isBounded_box e a b) hω.continuous).toLp _ -
          HΛ.toL2 p‖ +
        ‖(memLp_ofAlt_of_continuous (isOpen_box e a b) (Tensor.isBounded_box e a b)
            hdω).toLp _ -
          HΛ.toL2 (HΛ.d p)‖ < ε := by
  sorry

end FEEC
