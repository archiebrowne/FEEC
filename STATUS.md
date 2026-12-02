# Status

`lake build` succeeds. There is no `sorry`, no `axiom` and no `native_decide` in the
library; the headline theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.
About 5500 lines of Lean on Mathlib v4.35.0. Headline statements are collected in
`FEEC/Main.lean`; the fully unconditional end-to-end result is
`FEEC.Interval.interval_mixed_convergence` in `FEEC/Interval/Convergence.lean`.

## What is proved

| File | Content | Arnold |
|------|---------|--------|
| `Hilbert/InfSup.lean` | Babuška–Nečas for symmetric forms | — |
| `Hilbert/ShortComplex.lean` | three-term Hilbert complexes; `𝔷`, `𝔅`, `𝔥`; Hodge decomposition and its uniqueness; `𝔥 ≃ 𝔷 ⧸ 𝔅` | §4.1–4.2, Thm 4.5 |
| `Hilbert/Poincare.lean` | Poincaré inequality from closed range; closedness of `𝔅`; bounded potentials; finite-dimensional case | Thm 4.6 |
| `Hilbert/HodgeLaplace.lean` | mixed weak formulation; a priori estimate with explicit constant `stabilityConst c = 18 max(c,1)²`; existence and uniqueness | §4.4, Thm 4.8–4.9 |
| `Hilbert/Complex.lean` | `ℕ`-indexed `HilbertComplex`, its segments, closed complexes | §4.1 |
| `Discrete/Subcomplex.lean` | subcomplexes, bounded cochain projections, discrete Poincaré inequality (`c · K`) | §5.2, Thm 5.3 |
| `Discrete/Harmonic.lean` | gap between harmonic and discrete harmonic forms | Thm 5.2 |
| `Discrete/ErrorEstimate.lean` | stability of the Galerkin method; quasi-optimal error estimate with explicit `errorConst c K` | Thm 5.4, 5.5 |
| `Discrete/Complex.lean` | subcomplexes and cochain projections of `ℕ`-indexed complexes | §5.2 |
| `DeRham/Koszul.lean` | Koszul operator, `κ² = 0`, homotopy formula `(dκ + κd)ω = (k+1)ω + Dω(x)x` | §7.2 |
| `DeRham/Homogeneous.lean` | `𝓗ᵣΛᵏ`, Euler identity, `(dκ + κd)ω = (r+k)ω`, exactness, independence of degrees | §7.1–7.2, Thm 7.1 |
| `DeRham/Polynomial.lean` | `𝓟ᵣΛᵏ`, `𝓟ᵣ⁻Λᵏ`, inclusions, exactness of both polynomial de Rham complexes | §7.2–7.3 |
| `DeRham/Covector.lean` | Euclidean inner product on `k`-covectors | §6.1 |
| `DeRham/Codifferential.lean` | codifferential `δ`, `δ² = 0`, test forms | §6.2 |
| `DeRham/L2Complex.lean` | weak exterior derivative, its uniqueness, `HΛᵏ(Ω)`; **the `L²` de Rham complex is a `HilbertComplex`** | §6.2 |
| `DeRham/Classical.lean` | `δ` is the formal adjoint of `d`; `C¹` forms have weak `d` = `extDeriv`; polynomial forms lie in `HΛᵏ(Ω)` for bounded `Ω` | §6.2 |
| `DeRham/Whitney.lean` | smooth forms in `HΛᵏ(Ω)` on bounded open `Ω`; `𝓟ᵣΛ` and `𝓟ᵣ⁻Λ` as `Subcomplex`es of the `L²` de Rham complex; Whitney forms `𝓟₁⁻Λᵏ` are finite-dimensional, their Galerkin problem is well posed, and the Whitney complex has no discrete harmonic forms in positive degree | §7.2–7.4 |
| `Discrete/Lift.lean` | lifting a bounded projection through a surjective `d`: a cochain projection one degree down with norm `≤ 1 + c_P` | — |
| `Interval/Scalar.lean` | weak derivatives on `(a,b)`, primitives, du Bois-Reymond, `u = c + ∫ₐˣ u′`, meshes, piecewise constants, `‖u − s‖ ≤ h‖u′‖` | — |
| `Interval/Bridge.lean` | `L²Λ⁰, L²Λ¹` of an interval are isometric to `L²(a,b)`; weak `d` = weak derivative; no forms of degree `≥ 2` | §6.2 |
| `Interval/Convergence.lean` | **end-to-end in 1D with no hypotheses**: the interval's de Rham complex is closed; mesh subcomplex (continuous `P₁` / `P₀`); cochain projection bounded uniformly in the mesh; quasi-optimality; `O(h)` convergence of the mixed method for `−u″ = f` | Thm 5.5 instantiated |

## Deviations from the plan / things to know

* **Error estimate needs `0 ≤ μ`.** The statement first drafted without it is false
  (if `𝔥 = 0` the hypothesis on `μ` is vacuous). The hypothesis is now explicit.
* **Homogeneous forms are defined by smoothness + homogeneity**
  (`ω (t • x) = t ^ r • ω x` for all real `t`), not as polynomials in coordinates. Such maps
  are exactly the homogeneous polynomial forms, but that equivalence is not proved, and there
  are no dimension counts.
* `polyFormsMinus E r k` is Arnold's `𝓟⁻ᵣ₊₁Λᵏ` (index shift).
* `IsGenSolution.norm_le` in `HodgeLaplace.lean` uses `set_option maxHeartbeats 1600000`;
  it should be split into smaller lemmas. `whitney_harmonic_eq_bot` uses 400000.
* Linter warnings (unused simp arguments, deprecated names, long lines) have not been cleaned.

## What "unconditional" covers

`interval_mixed_convergence`: for every mesh `M` of `(a,b)` and data `f = ⋆φ`, `φ ∈ H¹`,
`‖σ − σh‖_{H¹} + ‖u − uh‖_{L²} + ‖p − ph‖ ≤ C · M.size · ‖φ‖_{H¹}` with `C` depending only on
`(a,b)`. Existence of both solutions is `exists_isSolution` / `exists_discrete_isSolution`.
This is one space dimension, lowest order, the 1-form (Dirichlet mixed) problem only. In
dimension `n ≥ 2` bounded cochain projections remain hypotheses; closedness is proved on
boxes (next section).

## The `L²` Poincaré lemma on a box (plan: `docs/plan/05-poincare-lemma.md`)

For `Ω = box e a b = {x | ∀ i, aᵢ < ⟪eᵢ, x⟫ < bᵢ}` (`e` an orthonormal basis of `E`,
`aᵢ < bᵢ`), in any dimension and every degree, all in `DeRham/PoincareLemma.lean`:

* `exists_hasWeakExtDeriv_of_closed`: every weakly closed `ω ∈ L²Λᵏ⁺¹(Ω)` is `dη` with
  `‖η‖ ≤ C‖ω‖`.
* `boxComplex_isClosed`: the `L²` de Rham complex of `Ω` is closed.
* `box_harmonic_eq_bot`: no harmonic forms of degree `≥ 1`.
* `box_hodgeLaplace_wellPosed`: the Hodge Laplace problem at level `k + 1` is well posed
  with no hypothesis (and `p = 0`).

Supporting files: `Wedge.lean` (exterior multiplication by a covector, anticommutation with
contraction), `LineIntegral.lean`, `LineG.lean`, `LineL2.lean` (integrals along lines,
compactly supported antiderivatives, an `L²` bound), `TestForm.lean`, `BoxHomotopy.lean`
(the identity `δS + Sδ = 1 − Q` in one direction), `BoxBounds.lean`, `BoxDecomp.lean`
(every test form of positive degree is `δψ + χ` with `‖χ‖ ≤ C‖δφ‖`).

Limits: boxes only, not general star-shaped or Lipschitz domains. The level-0 problem
(`segmentZero`) is covered by closedness through the general theorem
`hodgeLaplace_wellPosed_zero`, but is not restated for boxes, and `ker d` on `HΛ⁰` is not
identified with the constants. The Poincaré constant is not explicit.

## Tensor-product finite elements on a box (plan: `docs/plan/06-tensor-fem.md`)

`Tensor/Main.lean`, `box_tensor_galerkin`: for a box `Ω = box e a b` in any dimension `n`,
any degree `k + 1`, there is `C` (depending on the box and `k`, **not on the mesh**) such
that for every tensor-product grid (`N i ≥ 1` equal cells in direction `i`) and every
`f ∈ L²Λᵏ⁺¹(Ω)`, the Galerkin problem for the Hodge Laplacian in the tensor-product Whitney
spaces `Q₁⁻Λ` (`Tensor.subcomplex`; lowest-order Raviart–Thomas on boxes for `k = n − 1`)
has a unique solution with `‖σh‖ + ‖uh‖ + ‖ph‖ ≤ C‖f‖`, and
`‖σ − σh‖ + ‖u − uh‖ + ‖p − ph‖ ≤ C (‖σ − τ‖ + ‖u − v‖)` for all discrete `τ`, `v`.
No hypothesis: closedness is the Poincaré lemma on the box, and the bounded cochain projection
`Tensor.projection` is constructed (`exists_norm_projection_le`: bound depends only on `n`).

Ingredients: `Discrete/DualSystem.lean` (cochain projections from biorthogonal shape/dual
families), `DeRham/BasisCovector.lean` (adjointness of `∧` and `⌟`, basis covectors,
resolution of the identity), `Tensor/Ref1D*.lean` (1D hats, cell indicators, smooth dual
functions, biorthogonality, Schur sums), `Tensor/BoxIntegral.lean`, `Tensor/Schur.lean`,
`Tensor/WeakDeriv.lean` (integration by parts for Lipschitz factors), `Tensor/Forms*.lean`,
`Tensor/Projection*.lean`.

Limits: uniform (per-direction) grids only; no convergence *rate* (needs an approximation
estimate for smooth solutions and elliptic regularity on the box); `box_tensor_galerkin`
uses `maxHeartbeats 400000`.

## Convergence rate on a box (plan: `docs/plan/07-rate.md`)

`Fourier/Rate.lean`, `box_tensor_rate`: in the setting of `box_tensor_galerkin` (any
dimension, any degree `k + 1`), there is `C` depending only on the box and `k` such that for
every tensor-product grid with cell sizes `≤ h` and every **test form** `φ` (data `f = φ`)

  `‖σ − σh‖ + ‖u − uh‖ + ‖p − ph‖ ≤ C h (‖φ‖ + ∑ᵢ ‖∂ᵢ φ‖)`.

No hypothesis. Route: Part G's quasi-optimality with `τ = πσ`, `v = πu`; an approximation
estimate `‖w − πw‖ ≤ C h N(w)` for a Fourier `H¹`-seminorm `N` (`SeriesApprox`,
`Tensor/Approx*`, `CoordSchur`, `Ref1DApprox`); regularity of the solution in Fourier
coefficients (`Regularity`, using `û = f̂/|ξ|²`); `N(φ) ≤ ∑ᵢ ‖∂ᵢφ‖` (`Data`). The Fourier
analysis uses real cosine/sine eigenforms with the natural boundary conditions
(`Trig1D`, `TrigDensity` — completeness via Stone–Weierstrass, `Eigenforms`, `Parseval`), and
integration by parts against eigenforms for arbitrary `w ∈ HΛ` (`EigenDeriv`, cutoff +
dominated convergence). No Sobolev spaces are used.

Limits: data must be smooth with compact support in the box (the bound extends to its
`H¹`-closure by continuity, not formalised; general `H¹` data would need Neumann-data
regularity); uniform grids; `key_estimate` in `Rate.lean` uses `maxHeartbeats 400000`.

## Operator-norm and spectral convergence on a box (plan: `docs/plan/09-norm-convergence.md`)

For every `L²` load of positive degree, the Galerkin errors satisfy
`‖σ − σh‖ + ‖d(u − uh)‖ + ‖u − uh‖ ≤ C h ‖f‖` in `L²` (`ImprovedSigma`, `ImprovedDu`,
`ImprovedEstimate`), so `‖boxInverse − gridInverse‖ ≤ C h`
(`Fourier.exists_norm_inverse_sub_le`). Consequences (`Fourier/Spectral.lean`):
`exists_abs_minimax_sub_le` (min–max values — the eigenvalues of the inverse in decreasing
order with multiplicity — converge uniformly in the index with rate `h`) and
`no_spurious_modes`. Ingredients: a gap lemma (`Discrete/Gap.lean`), Fourier synthesis in
`HΛ`, regularity for `L²` loads and for elements orthogonal to `ker d` (`RegularityL2`),
Weyl's inequality for min–max values (`Hilbert/MinMax.lean`).

Limits: the identification of min–max values with the ordered eigenvalues (Courant–Fischer
for compact operators) is not formalised; several helper lemmas in the improved-estimate
files use `maxHeartbeats 400000`.

## Rate for `C¹` loads (plan: `docs/plan/10-h1-rate.md`)

`Fourier/RateC1.lean`, `box_tensor_rate_C1`: the `O(h)` bound
`‖σ − σh‖ + ‖u − uh‖ + ‖p − ph‖ ≤ C h (‖f‖ + ∑ᵢ ‖∂ᵢ φ‖)` holds for every load `f = [φ]` with
`φ` a `C¹` form on `E` — no compact support or boundary condition. The only new error term,
`‖d(σ − σh)‖`, is split into the projection error of `f` (physical-space approximation for
`C¹` forms, `Tensor/ApproxC1.lean`, via `H¹` convergence of cosine series, `CosineH1`, and
integration by parts on the box against sine factors, `BoxIBP`) and of the coexact part
`f − dσ`, whose Fourier seminorm equals `‖df‖²` (`Coexact`).

Limits: extending to all of `H¹(box)` by density is not formalised; several helpers in
`RateC1.lean` and the main theorem use `maxHeartbeats 400000`.

## Whitney forms on a simplex (I.4 milestone M1; plan: `docs/plan/11-simplicial-whitney.md`)

`DeRham/WhitneySimplex.lean`, `DeRham/WhitneyDOF.lean`: for a simplex given by an affine basis,
the barycentric Whitney forms `φ_τ = k! ∑ⱼ (−1)ʲ λ_{τⱼ} dλ_{τ₀} ∧ ⋯ ∧ dλ_{τₖ}` (`dλⱼ` omitted
in the `j`-th term) satisfy `dφ_τ = (k+1)! dλ_{τ₀} ∧ ⋯ ∧ dλ_{τₖ}`, lie in `𝓟₁⁻Λᵏ`, are dual to
the face degrees of freedom (`whitney_apply_face`: evaluation on the edge vectors of a face,
which equals `k!` times the face integral since traces are constant), and are linearly
independent. **M2 done** (`DeRham/Dimension.lean`, `DeRham/WhitneyBasis.lean`):
`dim 𝓟₁⁻Λᵏ ≤ C(n+1,k+1)`, so the Whitney forms are a basis of `𝓟₁⁻Λᵏ` (`span_whitney`), with
the interpolation formula `ω = ∑_σ (ℓ_σ ω / k!) φ_σ` (`eq_sum_whitney`), unisolvence of the face
degrees of freedom (`eq_zero_of_dof_eq_zero`), and constant traces on `k`-faces. **M3 done** (`DeRham/WeakWhitney.lean`, `Tensor/KuhnHat.lean`,
`Tensor/KuhnWhitney.lean`): Whitney-type forms of Lipschitz, a.e. locally affine functions
have weak derivative `(k+1) df₀ ∧ ⋯ ∧ df_k` (by mollification); the Kuhn triangulation's hat
functions (closed form) are such functions and a partition of unity; the global Whitney forms
span a finite-dimensional **subcomplex of the `L²` de Rham complex of the box**
(`kuhnSubcomplex`). **M4a done** (`DeRham/Smoothing*.lean`): a smoothing operator on the box
(`R_s ω = ∫ ρ(y) Φ_{s,y}^* ω dy`, shrink-and-translate pullbacks) that is smooth, uniformly
`L²`-bounded, commutes with `d` on `HΛ` (`extDeriv_smoothOp`) and converges to the identity;
corollary **smooth forms are dense in `HΛ(box)`** (`exists_smooth_near`). Not yet: the rest of the
commuting
projections (M4), convergence (M5).

## Not done (see `docs/plan/00-overview.md`)

* Closedness of the `L²` de Rham complex on domains other than boxes (star-shaped,
  Lipschitz): there `deRham_hodgeLaplace_wellPosed` still takes it as a hypothesis.
* Simplicial meshes and non-uniform grids; inter-element continuity, degrees of freedom,
  unisolvence, and the construction
  of bounded cochain projections: existence of a cochain projection is a hypothesis of the
  uniform stability and error estimate theorems, so these are not yet instantiated for a
  concrete finite element space. `DeRham/Whitney.lean` treats a single element (a bounded
  open set); Whitney forms are the space `𝓟₁⁻Λᵏ`, not the barycentric formula (Mathlib has
  no wedge product of continuous alternating maps).
* Improved error estimates (Arnold Thm 5.6), eigenvalue problems, the adjoint `d*` and the
  strong form of the Hodge Laplacian.
