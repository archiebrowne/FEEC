# Part I — Convergence for $L^2$ loads and next FEEC milestones

[Part G](06-tensor-fem.md) gives uniform Galerkin stability for $L^2$ loads on a box.
[Part H](07-rate.md) gives a first-order rate for smooth, compactly supported loads.
The first milestone below combines these results. The later milestones extend either the
approximation theory or the class of meshes.

## I.1 Convergence for a fixed $L^2$ load

The epsilon-delta and sequence statements are in
[`Fourier/Convergence.lean`](../../FEEC/Fourier/Convergence.lean).

Fix a box $\Omega$, a positive form degree $k+1$, and a load
$f\in L^2\Lambda^{k+1}(\Omega)$. For a sequence of the tensor grids from Part G, let $h_j$
be an upper bound on every coordinate cell width in grid $j$, with $h_j\to 0$.
The mixed Galerkin solutions converge to the continuous solution in the graph norms:

$$
\|\sigma-\sigma_j\|_{H\Lambda}
+\|u-u_j\|_{H\Lambda}
+\|p-p_j\|_{H\Lambda}\longrightarrow 0.
$$

Prove an epsilon-delta bound uniform over grids of sufficiently small width, then derive the
sequence statement. Keep the solution predicates and graph norms used in the existing rate
theorem so callers can use the result with solutions they already have.

1. Prove that the image of the test forms is a dense subspace of $L^2\Lambda^{k+1}$.
   Its orthogonal complement vanishes by
   [the fundamental lemma for test forms](../../FEEC/DeRham/L2Complex.lean#L82).
2. Subtract the mixed equations for two loads on the same complex. The difference is a
   solution for the difference of the loads, so stability bounds the change in the graph
   norms. Apply this both to the [continuous box problem](../../FEEC/DeRham/PoincareLemma.lean#L150)
   and to the [discrete problem](../../FEEC/Tensor/Main.lean#L128) with a mesh-independent
   constant.
3. Given an error tolerance, approximate $f$ by one test form $\phi$ in $L^2$.
   Insert the continuous and discrete solutions for $\phi$ into the triangle inequality.
   Make the two load perturbations small by density and stability. For this fixed $\phi$,
   make the remaining error small by [the $O(h)$ rate](../../FEEC/Fourier/Rate.lean#L141).

## I.2 Eigenvalue convergence on boxes

Done: see [09-norm-convergence.md](09-norm-convergence.md).

Define the continuous and discrete solution operators $Kf=u$ and $K_hf=u_h$ on the
common ambient $L^2$ space. Prove self-adjointness and positivity from the mixed equations.
Use [the Fourier multiplier identity](../../FEEC/Fourier/Regularity.lean#L61) and
[Parseval](../../FEEC/Fourier/Parseval.lean#L201) to approximate $K$ in operator norm by
finite-frequency truncations. In positive degree the zero-frequency block vanishes.

The main new estimate is $\|K-K_h\|_{L^2\to L^2}\to 0$. Prove the portion of the improved
FEEC estimate needed for that limit. The
[ambient $L^2$ projection bound](../../FEEC/Tensor/ProjectionBound.lean#L217) is already
available. Use the approximation of finite Fourier sums and uniform boundedness to get
strong convergence of the projections on $L^2$, then use compactness to obtain the
uniform approximation estimates needed for the solution operators. Apply spectral
approximation to prove convergence of the ordered positive eigenvalues, with multiplicity,
of the mixed Hodge Laplacian. [Arnold–Falk–Winther, §§3.5–3.6](https://arxiv.org/abs/0906.4325)

## I.3 An $H^1$ load estimate

Done for $C^1$ loads: see [10-h1-rate.md](10-h1-rate.md). Density in $H^1$ remains.

First extend the rate by continuity to the $H^1$-closure of the test forms. For general
$H^1$ loads, a constant top-degree form on an interval gives a test case. Its weighted
sine sum diverges, so the load estimate from Part H needs a different proof.

In the mixed equations write $d\sigma=f-g$, where $g$ is the coexact component of $f$.
Use [the Fourier coefficient identities](../../FEEC/Fourier/Regularity.lean) to show
$\xi_m\mathbin{\lrcorner}\widehat g(m)=0$ and $dg=df$. The wedge–contraction identity
then controls the weighted seminorm of $g$ by $\|df\|_{L^2}$.
The remaining approximation term is the projection error of $f$ itself. Generalise the
[physical-space tensor estimate](../../FEEC/Tensor/Approx.lean#L253) from Fourier sums
to smooth forms on the closed box, then pass to ordinary $H^1$ by density.

## I.4 Whitney elements on simplicial meshes

Start with a quasi-uniform family of triangulations of a fixed box. The existing
[box closedness theorem](../../FEEC/DeRham/PoincareLemma.lean#L108) supplies the continuous
part of the Galerkin argument.

1. On a reference simplex, define pullbacks to oriented faces and the face-integral degrees
   of freedom. Identify the barycentric Whitney basis with the existing
   [trimmed polynomial space](../../FEEC/DeRham/Polynomial.lean) and prove unisolvence.
2. Use Stokes to prove commutation of the face interpolant on smooth inputs. Assemble the
   discrete spaces by matching tangential traces. Prove that interior face terms cancel in
   the elementwise weak derivative, giving a subcomplex of $H\Lambda$.
3. Smooth before applying the face interpolant. Prove mesh-uniform $L^2$ bounds and invert
   the smoothed interpolant on the discrete space to obtain a commuting projection.
   Apply the existing Galerkin estimate. [Christiansen–Winther](https://doi.org/10.1090/S0025-5718-07-02081-9)

Once this is in place, more general domains require their own closedness and regularity
theorems. Regularised Poincaré operators give a route on star-shaped domains and then on
bounded Lipschitz domains. [Costabel–McIntosh](https://arxiv.org/abs/0808.2614)
