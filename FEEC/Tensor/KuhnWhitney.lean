/-
Global Whitney forms on the Kuhn triangulation of a box, as a subcomplex of the L² de Rham
complex.
-/
import FEEC.Tensor.KuhnHat
import FEEC.Discrete.Complex

/-!
# Whitney forms on the Kuhn triangulation

For a tuple `τ` of `k + 1` grid nodes, `kuhnH τ ∈ HΛᵏ(box)` is the class of `wForm` of the hats
`λ_{τ₀}, …, λ_{τ_k}`. This is the global Whitney form of `τ` up to the factor `k!`. It vanishes
unless the nodes span a simplex of the triangulation.

* `kuhnH_d`: `d (kuhnH τ) = (k + 1) ∑_z kuhnH (z, τ₀, …, τ_k)`, from the partition of unity.
* `kuhnSubcomplex`: the spans of the `kuhnH τ` form a finite-dimensional subcomplex of the `L²`
  de Rham complex of the box: the lowest-order Whitney elements on the Kuhn triangulation.
-/

namespace FEEC

namespace Tensor

open MeasureTheory Simplex

local notation "⟪" x ", " y "⟫" => inner ℝ x y

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {n : ℕ}
  (e : OrthonormalBasis (Fin n) ℝ E) {a b : Fin n → ℝ} {N : Fin n → ℕ}


theorem kw_toLp_sum {α F : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup F]
    {ι : Type*} (s : Finset ι) (f : ι → α → F) (hf : ∀ i, MemLp (f i) 2 μ) :
    ∑ i ∈ s, (hf i).toLp (f i) = (memLp_finsetSum' s (fun i _ => hf i)).toLp _ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [← MemLp.toLp_zero (MemLp.zero : MemLp (0 : α → F) 2 μ)]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih, ← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (by simp [Finset.sum_insert ha])

theorem kw_wedgeLeft_sum {ι : Type*} (s : Finset ι) (g : ι → E) {m : ℕ}
    (α : E [⋀^Fin m]→L[ℝ] ℝ) :
    ∑ z ∈ s, wedgeLeft (g z) α = wedgeLeft (∑ z ∈ s, g z) α := by
  ext v
  simp only [ContinuousAlternatingMap.sum_apply, wedgeLeft_apply, sum_inner, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]

theorem kw_wedgeLeft_zero {m : ℕ} (α : E [⋀^Fin m]→L[ℝ] ℝ) : wedgeLeft (0 : E) α = 0 := by
  ext v; simp [wedgeLeft_apply]

theorem kw_sum_dForm {ι : Type*} (s : Finset ι) (p : ι → E → ℝ) {k : ℕ}
    (μ : Fin (k + 1) → E → ℝ) (x : E) (h2 : ∑ z ∈ s, gradF (p z) x = 0) :
    ∑ z ∈ s, dForm (Fin.cons (p z) μ : Fin (k + 2) → E → ℝ) x = 0 := by
  have key : ∀ z, dForm (Fin.cons (p z) μ : Fin (k + 2) → E → ℝ) x =
      wedgeLeft (gradF (p z) x) (wedgeVec (k + 1) (fun l => gradF (μ l) x)) := by
    intro z
    rw [dForm, wedgeVec]
    congr 2
  simp_rw [key]
  rw [kw_wedgeLeft_sum, h2, kw_wedgeLeft_zero]

theorem kw_sum_wForm {ι : Type*} (s : Finset ι) (p : ι → E → ℝ) {k : ℕ}
    (μ : Fin (k + 1) → E → ℝ) (x : E) (h1 : ∑ z ∈ s, p z x = 1)
    (h2 : ∑ z ∈ s, gradF (p z) x = 0) :
    ∑ z ∈ s, wForm (Fin.cons (p z) μ : Fin (k + 2) → E → ℝ) x = dForm μ x := by
  have key : ∀ z, wForm (Fin.cons (p z) μ : Fin (k + 2) → E → ℝ) x =
      p z x • dForm μ x + ∑ i : Fin (k + 1), ((-1 : ℝ) ^ ((i : ℕ) + 1) * μ i x) •
        wedgeLeft (gradF (p z) x) (wedgeVec k (fun l => gradF (μ (i.succAbove l)) x)) := by
    intro z
    rw [wForm, Fin.sum_univ_succ]
    congr 1
    · simp [dForm]
    · refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      have : (fun l => gradF ((Fin.cons (p z) μ : Fin (k + 2) → E → ℝ) (i.succ.succAbove l)) x) =
          Fin.cons (gradF (p z) x) (fun l => gradF (μ (i.succAbove l)) x) := by
        funext l
        refine Fin.cases ?_ (fun l => ?_) l
        · simp
        · simp [Fin.succ_succAbove_succ]
      rw [this, wedgeVec]
      simp
  simp_rw [key]
  rw [Finset.sum_add_distrib, ← Finset.sum_smul, h1, one_smul, Finset.sum_comm]
  convert add_zero _
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Finset.smul_sum, kw_wedgeLeft_sum, h2]
  have : wedgeLeft (0 : E) (wedgeVec k fun l => gradF (μ (i.succAbove l)) x) = 0 := by
    ext v; simp [wedgeLeft_apply]
  rw [this, smul_zero]

/-- The global Whitney form of a tuple of nodes, as an element of `HΛᵏ`. -/
noncomputable def kuhnH (hab : ∀ i, a i < b i) (hN : ∀ i, 0 < N i) (k : ℕ)
    (τ : Fin (k + 1) → Node N) : HΛ (box e a b) k :=
  ⟨WithLp.toLp 2 ((memLp_wForm (Ω := box e a b) (isBounded_box e a b)
      (fun j => isPiecewiseAffine_kuhnHat (e := e) hab hN (τ j))).toLp _,
    ((k : ℝ) + 1) • (memLp_dForm (Ω := box e a b) (isBounded_box e a b)
      (fun j => isPiecewiseAffine_kuhnHat (e := e) hab hN (τ j))).toLp _),
    hasWeakExtDeriv_wForm (isOpen_box e a b) (isBounded_box e a b)
      (fun j => isPiecewiseAffine_kuhnHat (e := e) hab hN (τ j))⟩

/-- **The derivative of a global Whitney form.** -/
theorem kuhnH_d (hab : ∀ i, a i < b i) (hN : ∀ i, 0 < N i) (k : ℕ) (τ : Fin (k + 1) → Node N) :
    HΛ.d (kuhnH e hab hN k τ) =
      ((k : ℝ) + 1) • ∑ z : Node N, kuhnH e hab hN (k + 1) (Fin.cons z τ) := by
  have hfst : ∀ (s : Finset (Node N)) (p : Node N → HΛ (box e a b) (k + 1)),
      (↑(∑ z ∈ s, p z) : WithLp 2 (L2Form (box e a b) (k + 1) × L2Form (box e a b) (k + 1 + 1))).fst
        = ∑ z ∈ s, (p z).1.fst := by
    intro s p
    rw [Submodule.coe_sum]
    exact map_sum (WithLp.fstL 2 ℝ (L2Form (box e a b) (k + 1))
      (L2Form (box e a b) (k + 1 + 1))) _ s
  have hsnd : ∀ (s : Finset (Node N)) (p : Node N → HΛ (box e a b) (k + 1)),
      (↑(∑ z ∈ s, p z) : WithLp 2 (L2Form (box e a b) (k + 1) × L2Form (box e a b) (k + 1 + 1))).snd
        = ∑ z ∈ s, (p z).1.snd := by
    intro s p
    rw [Submodule.coe_sum]
    exact map_sum (WithLp.sndL 2 ℝ (L2Form (box e a b) (k + 1))
      (L2Form (box e a b) (k + 1 + 1))) _ s
  have hM : ∀ j, IsPiecewiseAffine (kuhnHat e a b N (τ j)) :=
    fun j => isPiecewiseAffine_kuhnHat (e := e) hab hN (τ j)
  have hM' : ∀ z : Node N, ∀ j, IsPiecewiseAffine (kuhnHat e a b N ((Fin.cons z τ : Fin (k + 2) → Node N) j)) :=
    fun z j => isPiecewiseAffine_kuhnHat (e := e) hab hN _
  have hd1 : ∀ u : HΛ (box e a b) k, (HΛ.d u).1.fst = u.1.snd := fun _ => rfl
  have hd2 : ∀ u : HΛ (box e a b) k, (HΛ.d u).1.snd = 0 := fun _ => rfl
  have hs1 : ∀ (c : ℝ) (q : HΛ (box e a b) (k + 1)), (c • q).1.fst = c • q.1.fst :=
    fun _ _ => rfl
  have hs2 : ∀ (c : ℝ) (q : HΛ (box e a b) (k + 1)), (c • q).1.snd = c • q.1.snd :=
    fun _ _ => rfl
  have hk1 : ∀ {m : ℕ} (σ : Fin (m + 1) → Node N), (kuhnH e hab hN m σ).1.fst =
      (memLp_wForm (Ω := box e a b) (isBounded_box e a b)
        (fun j => isPiecewiseAffine_kuhnHat (e := e) hab hN (σ j))).toLp _ := fun _ => rfl
  have hk2 : ∀ {m : ℕ} (σ : Fin (m + 1) → Node N), (kuhnH e hab hN m σ).1.snd =
      ((m : ℝ) + 1) • (memLp_dForm (Ω := box e a b) (isBounded_box e a b)
        (fun j => isPiecewiseAffine_kuhnHat (e := e) hab hN (σ j))).toLp _ := fun _ => rfl
  have hc : ∀ z : Node N, (fun j => kuhnHat e a b N ((Fin.cons z τ : Fin (k + 2) → Node N) j)) =
      (Fin.cons (kuhnHat e a b N z) (fun j => kuhnHat e a b N (τ j)) :
        Fin (k + 2) → E → ℝ) := by
    intro z; funext j; refine Fin.cases ?_ (fun l => ?_) j <;> simp
  have hμ : MeasurableSet (box e a b) := (isOpen_box e a b).measurableSet
  refine Subtype.ext (withLp_prod_ext ?_ ?_)
  · rw [hd1, hs1, hfst, hk2]
    simp only [hk1]
    rw [kw_toLp_sum]
    congr 1
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [ae_sum_gradF_kuhnHat (e := e) hab hN, ae_restrict_mem hμ] with x hx hxm
    rw [Finset.sum_apply, ← map_sum]
    congr 1
    simp_rw [hc]
    exact (kw_sum_wForm Finset.univ (kuhnHat e a b N) (fun j => kuhnHat e a b N (τ j)) x
      (sum_kuhnHat hab hN hxm) hx).symm
  · rw [hd2, hs2, hsnd]
    simp only [hk2]
    simp_rw [← Finset.smul_sum]
    rw [kw_toLp_sum]
    have : (memLp_finsetSum' Finset.univ fun z _ => memLp_dForm (Ω := box e a b)
        (isBounded_box e a b) (fun j => isPiecewiseAffine_kuhnHat (e := e) hab hN
          ((Fin.cons z τ : Fin (k + 2) → Node N) j))).toLp _ = 0 := by
      refine (MemLp.toLp_congr _ MemLp.zero ?_).trans (MemLp.toLp_zero _)
      filter_upwards [ae_sum_gradF_kuhnHat (e := e) hab hN] with x hx
      rw [Finset.sum_apply, ← map_sum]
      simp_rw [hc]
      rw [kw_sum_dForm Finset.univ (kuhnHat e a b N) _ x hx]
      simp
    rw [this]
    simp

/-- **The Whitney elements of the Kuhn triangulation form a subcomplex.** -/
noncomputable def kuhnSubcomplex (hab : ∀ i, a i < b i) (hN : ∀ i, 0 < N i) :
    (deRhamComplex (isOpen_box e a b)).Subcomplex where
  carrier k := Submodule.span ℝ (Set.range (kuhnH e hab hN k))
  map_d k u hu := by
    change HΛ.d u ∈ Submodule.span ℝ (Set.range (kuhnH e hab hN (k + 1)))
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨τ, rfl⟩ := hx
      rw [kuhnH_d]
      exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun z _ => Submodule.subset_span ⟨_, rfl⟩)
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

instance (hab : ∀ i, a i < b i) (hN : ∀ i, 0 < N i) (k : ℕ) :
    FiniteDimensional ℝ ((kuhnSubcomplex e hab hN).carrier k) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

end Tensor

end FEEC
