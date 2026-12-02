# Part K — The `O(h)` rate for `C¹` loads with no boundary condition

This refines [Part I.3](08-next-steps.md). The rate of [Part H](07-rate.md) assumed the load
is smooth with compact support in the box. Here the load `f = [φ]` is the class of any `C¹`
form `φ` on `E`, with no condition at the boundary.

**Goal** (`Fourier/RateC1.lean`).
`‖σ − σh‖ + ‖u − uh‖ + ‖p − ph‖ ≤ C h (‖φ‖ + ∑ᵢ ‖∂ᵢ φ‖)`, with `HΛ` norms on the left and
`L²(box)` norms on the right.

Passing to all of `H¹` by density would need an extension or density theorem for `H¹` of the
box. That is not attempted.

## Reduction

By [Part J](09-norm-convergence.md), `‖σ − σh‖_{L²}`, `‖d(u − uh)‖` and `‖u − uh‖` are each
`≤ C h ‖f‖`. Also `p = ph = 0`. The remaining term is `‖d(σ − σh)‖`.

* (B) with `v ∈ dV_h` gives `d(σ − σh) ⟂ dV_h`, so
  `‖d(σ − σh)‖ ≤ ‖dσ − d τh‖` for every discrete `τh`. Take `τh = πσ`; then
  `d(πσ) = π dσ`, so the bound is `‖dσ − π dσ‖` with `π` the `L²` operator `dualOp`.
* Split `dσ = f − g`, where `g = f − dσ` is the coexact part.
  * In Fourier coefficients `ĝ = ξ ⌟ (ξ ∧ û)`, so `ξ ⌟ ĝ = 0` and `ξ ∧ ĝ = ξ ∧ f̂`.
    Hence `|ξ| ‖ĝ‖ = ‖ξ ∧ f̂‖`.
  * If `f ∈ HΛ` then `ξ ∧ f̂` is the coefficient of `df`, and
    `Nsq g = ∑ N ‖(df)^‖² = ‖df‖²` (`Fourier/Coexact.lean`).
* `‖dσ − π dσ‖ ≤ ‖f − π f‖ + ‖g − π g‖`. The approximation estimate bounds
  `‖g − π g‖ ≤ C h ‖df‖`.
* `‖f − π f‖ ≤ C h (∑ᵢ ‖∂ᵢ φ‖²)^{1/2}` is the physical-space approximation estimate for
  `C¹` forms (`Tensor/ApproxC1.lean`). It is proved below.
* For `C¹` `φ`, `[φ] ∈ HΛ` with `d[φ] = [extDeriv φ]` by `hasWeakExtDeriv_of_contDiff`, and
  `‖extDeriv φ‖ ≤ C ∑ ‖∂ᵢ φ‖`.

## Approximation for `C¹` functions

The existing estimate `Tensor.exists_approx_trig` is for trigonometric polynomials. Extend it
by density in the `H¹(box)` seminorm, using **cosine series**.

* **Box integration by parts** (`Fourier/BoxIBP.lean`). If `s i = false` then
  `∫_box ∂ᵢG · trigProd (s[i := true]) m = −freqᵢ ∫_box G · trigProd s m`.
  This holds for every `C¹` function `G` with no boundary condition, because the sine factor
  vanishes on the faces `xᵢ = aᵢ, bᵢ`. Proof: Fubini through `coordEquiv` and the
  fundamental theorem of calculus in direction `i`.
* **Cosine series converge in `H¹`** (`Fourier/CosineH1.lean`).
  * The partial sums of the cosine expansion of `G` converge to `G` in `L²`. This uses
    orthogonality and completeness (`TrigDensity`).
  * By box integration by parts, the `i`-th derivatives of the partial sums are the partial
    sums of the expansion of `∂ᵢ G` in the pattern with a sine in direction `i`. They
    converge to `∂ᵢ G`.
* Pass to the limit in `exists_approx_trig` (`quasiP` is `L²`-continuous) to get the scalar
  estimate. The form estimate follows as in `Tensor/Approx.lean`, componentwise.
