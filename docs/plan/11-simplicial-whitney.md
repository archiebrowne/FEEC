# Part L — Whitney elements on simplicial meshes (roadmap for I.4)

[Part I.4](08-next-steps.md) is a multi-session project. It is split into milestones that
each end in a compiled, `sorry`-free result.

## M1 — Whitney forms on one simplex (`DeRham/WhitneySimplex.lean`) — done

Data: an affine basis `b : AffineBasis (Fin (n + 1)) ℝ E`, so the vertices span the
simplex. `λᵢ = b.coord i` are the barycentric coordinates and `gᵢ` the gradient of `λᵢ`.

* `wedgeVec v = v₀♭ ∧ ⋯ ∧ v_{k−1}♭`, with
  `wedgeVec v w = det [⟪vᵢ, wⱼ⟫]`.
* The Whitney form of a tuple `τ : Fin (k+1) → Fin (n+1)`:
  `φ_τ = k! ∑ⱼ (−1)ʲ λ_{τⱼ} g_{τ₀} ∧ ⋯ ĝ_{τⱼ} ⋯ ∧ g_{τₖ}`.
* `dφ_τ = (k+1)! g_{τ₀} ∧ ⋯ ∧ g_{τₖ}`, and `φ_τ ∈ 𝓟₁⁻Λᵏ` (= `polyFormsMinus E 0 k`).
  Proof of membership: `φ_τ = k! κ(g_τ) + (constant form)`, where `κ` is the Koszul
  operator; the constant arises from re-centring `κ` from the vertex to the origin.
* **Degrees of freedom without integration.** For strictly increasing `σ, τ` and any `x` on
  the affine hull of the face `σ`, `φ_τ(x)(v_{σ₁} − v_{σ₀}, …, v_{σₖ} − v_{σ₀}) = k! [σ = τ]`.
  * If `τ ⊄ σ`, some `λ_{τⱼ}` vanishes on the face and `g_{τⱼ}` annihilates its tangent
    vectors.
  * If `σ = τ`, each term is a determinant equal to `1`, and `∑ λ = 1` on the face.

  So the trace of `φ_τ` on a `k`-face is constant, and these evaluations are `k!` times
  the face integrals.
* Linear independence of `{φ_τ : τ strictly increasing}`.

## M2 — Unisolvence — done

`{φ_τ}` spans `𝓟₁⁻Λᵏ`. Route: `dim 𝓟₁⁻Λᵏ = C(n,k) + C(n,k+1) = C(n+1,k+1)`.
* `κ` is injective on `𝓗₀Λᵏ⁺¹`.
* Degrees separate `𝓟₀` from `κ𝓗₀`.
* Constant `k`-forms have dimension `C(n,k)`.

Combined with M1's independence this gives a basis and unisolvence of the face degrees of
freedom.

## M3 — A simplicial mesh of a box and the global Whitney spaces

**Refined route (in progress).** No Stokes theorem and no cell-by-cell argument:
* `DeRham/WeakWhitney.lean`: for Lipschitz functions that are affine near every point off a
  null set, the class of `∑ⱼ (−1)ʲ fⱼ dfₖ…` has weak derivative `(k+1) df₀ ∧ ⋯ ∧ df_k`. Proof:
  mollify; the classical identity holds for the mollified functions; their gradients converge
  a.e. (mollifying an affine function is the identity locally) and are bounded by the
  Lipschitz constants.
* `Tensor/KuhnHat.lean`: closed form of the Kuhn hats,
  `λ_z = max(0, 1 − max⁺(t − z) − max⁺(z − t))`. They are piecewise affine off the hyperplanes
  `tᵢ ∈ ℤ`, `tᵢ − tⱼ ∈ ℤ`, and form a partition of unity.
* `Tensor/KuhnWhitney.lean`: the global space is the span over **all** tuples of nodes. Tuples
  that are not simplices give zero. Then `d φ_τ = (k+1) ∑_z φ_{(z,τ)}`, by the partition of
  unity and `∑_z dλ_z = 0`.

Original outline:

* Kuhn (Freudenthal) triangulation of the tensor grid of Part G: each cell is split into `n!`
  simplices by the orderings of the coordinates.
* Global barycentric functions are the piecewise-linear hats `λ_v`, which are Lipschitz.
* Global Whitney forms use the same formula with the hats; they are piecewise smooth.
* Weak derivative: `d(λ dλ₁ ∧ ⋯) = dλ ∧ dλ₁ ∧ ⋯` holds weakly for Lipschitz piecewise-linear
  `λ`. Prove it cell by cell with integration by parts, as in `Tensor/WeakDeriv.lean`.
* The spans form a subcomplex of `HΛ` (`dφ_τ` is a combination of the `φ` of cofaces).

## M4 — Commuting projection

A dual system in the sense of `Discrete/DualSystem.lean`: smooth dual forms `Ψ_σ`
biorthogonal to `φ_τ`, with `δΨ` in the span of `Ψ`. Candidates:
* mollified face currents, made biorthogonal by inverting on the discrete space
  (Christiansen–Winther);
* a tensor-style construction adapted to the Kuhn triangulation.

The uniform `L²` bound is by a Schur test, as in Part G.

## M5 — Galerkin convergence on simplicial meshes

Apply `galerkin_error_estimate` with the box closedness theorem. Rates follow from an
approximation estimate for the M4 projection, as in Parts H and J.
