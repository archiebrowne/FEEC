# Part J — Operator-norm convergence of the Galerkin inverse on a box

This refines [Part I.2](08-next-steps.md). Setting: a box `Ω`, positive degree `k + 1`,
continuous solution `(σ, u, p)` and grid solution `(σh, uh, ph)` for a load
`f ∈ L²Λᵏ⁺¹`. Both harmonic parts vanish. Write `e_σ = σ − σh`, `e_u = u − uh`, `π` for the
tensor cochain projection (`‖π‖ ≤ K`), and `‖·‖` for `L²` norms unless marked `V`.

**Goal.** `‖u − uh‖ ≤ C h ‖f‖` for every `f ∈ L²`, with `C` depending only on the box and `k`.
Equivalently `‖K − K_h‖ ≤ C h` (`K = boxInverse`, `K_h = gridInverse`). Then: no spurious
modes, and convergence of the min–max eigenvalues with multiplicity.

## Ingredients

* **Error equations** (Galerkin orthogonality), for discrete `τ ∈ V_hᵏ`, `v ∈ V_hᵏ⁺¹`:
  (A) `⟪e_σ, τ⟫ = ⟪dτ, e_u⟫`, (B) `⟪de_σ, v⟫ + ⟪de_u, dv⟫ = 0`.
  Also `σ ⟂ ker d` and `σh ⟂ ker d ∩ V_h` (first equations with `dτ = 0`).
* **Gap lemma** (`Discrete/Gap.lean`, abstract). `Z ⊆ V` closed, `π` a projection onto
  `V_h` mapping `Z` into `Z`. If `x ∈ V_h` and `x ⟂ Z ∩ V_h`, then
  `‖P_Z x‖ ≤ ‖(I − π)(x − P_Z x)‖`.
  *Proof.* `y = x − P_Z x`, so `x − y ∈ Z` and `x − πy = π(x − y) ∈ Z ∩ V_h`.
  Then `⟪x − y, x − πy⟫ = 0`, so `‖x − y‖² = ⟪x − y, πy − y⟫`.
* **Regularity for `L²` loads** (`Fourier/RegularityL2.lean`).
  (R1) `Nsq u + Nsq du ≤ C ‖f‖²`. This follows from `û = f̂/|ξ|²` and needs no smoothness
  of `f`.
  (R2) If `y ⟂_V ker d` then `Nsq y ≤ ‖dy‖²`. In each frequency, `ŷ` lies in the range of
  `ξ ⌟`, so `|ξ| ‖ŷ‖ = ‖ξ ∧ ŷ‖`.
  (R3) Dual element: if `z ⟂_V ker d` there is `r ∈ HΛ` with `‖z‖² = ⟪dz, dr⟫` and
  `Nsq dr ≤ ‖z‖²`. Take `r̂ = ẑ/|ξ|²`; this needs Fourier synthesis in `HΛ`
  (`Fourier/Synthesis.lean`).
  Together with the approximation estimate, `‖w − πw‖ ≤ C h √(Nsq w)`.

## The three estimates (`Fourier/ImprovedEstimate.lean`)

(a) **`‖e_σ‖ ≤ C h ‖f‖`.**
1. Let `σ̃ = P_{(ker d)⟂} σh`. By the gap lemma and `d(πσ̃ − σ̃) = 0`,
   `‖σh − σ̃‖ ≤ ‖(I−π)σ̃‖ ≤ C h ‖dσh‖`, using (R2).
2. `z = σ − σ̃ ⟂ ker d`, `dz = de_σ`, and `de_σ ⟂ dV_h` by (B) with `v = dτ`.
3. With `r` from (R3): `‖z‖² = ⟪dz, dr − π dr⟫ ≤ ‖dz‖ C h ‖z‖`.

(b) **`‖de_u‖ ≤ C h ‖f‖`.**
1. Let `w = πu − uh`, `w' = w − P_{ker d ∩ V_h} w`, and `y' = P_{(ker d)⟂} w'`.
2. `‖dw‖² = ⟪d(πu − u), dw⟫ − ⟪de_σ, w⟫` by (B).
3. `de_σ ⟂ ker d ∩ V_h` by (B), so `⟪de_σ, w⟫ = ⟪de_σ, w' − y'⟫`.
4. The gap lemma and (R2) give `‖w' − y'‖ ≤ C h ‖dw‖`.
5. Hence `‖dw‖ ≤ ‖(I−π)du‖ + C h ‖de_σ‖`, and `de_u = (I−π)du + dw`.

(c) **`‖e_u‖ ≤ C h ‖f‖`.**
1. `e_u = (u − πu) − w`, with `w = z_h + w'`.
2. By discrete Poincaré, `‖w'‖ ≤ c ‖dw‖`.
3. `z_h ∈ ker d ∩ V_h` equals `dπρ` with `‖πρ‖_V ≤ K c ‖z_h‖`. This uses the continuous
   Poincaré lemma on the box and `π d = d π`.
4. By (A), `‖z_h‖ ≤ ‖u − πu‖ + K c ‖e_σ‖`.

## Spectral consequences (`Fourier/Spectral.lean`)

* `‖K − K_h‖ ≤ C h`.
* **No spurious modes.** If `K_{h_j}` has eigenvalue `ν_j → ν > 0`, then `ν` is an
  eigenvalue of `K`. Take unit eigenvectors; compactness of `K` and norm convergence give a
  convergent subsequence.
* **Min–max values.** For bounded symmetric `A`, put
  `λ_i(A) = sup_{dim S = i+1} inf_{x ∈ S, ‖x‖ = 1} ⟪Ax, x⟫`. Then
  `|λ_i(A) − λ_i(B)| ≤ ‖A − B‖`, so `|λ_i(K) − λ_i(K_h)| ≤ C h` uniformly in `i`.
