[↑ Back to table of contents](../../README.md#table-of-contents)

**Chapter 2.4 navigation:** **2.4.1–2.4.67. Infinite-dimensional spectral theory** · [2.4.68–2.4.79. Ammann–Beenker geometry and the compact crossing](ammann-beenker-geometry.md) · [2.4.80–2.4.98. Single-edge control and spectral splitting](single-edge-control.md) · [2.4.99–2.4.111. Coordinated quantum control and spectral protection](coordinated-quantum-control.md)

<details>
<summary>Contents of this document</summary>

- [2.4.1. Square-summable states and the natural operator domain](#41-square-summable-states-and-the-natural-operator-domain)
- [2.4.2. Density of the natural operator domain](#42-density-of-the-natural-operator-domain)
- [2.4.3. Point eigenvalues and positivity](#43-point-eigenvalues-and-positivity)
- [2.4.4. A sufficient growth condition for summable spectral levels](#44-a-sufficient-growth-condition-for-summable-spectral-levels)
- [2.4.5. Power-law growth: the critical exponent one half](#45-power-law-growth-the-critical-exponent-one-half)
- [2.4.6. Geometric interactions acting on infinite square-summable states](#46-geometric-interactions-acting-on-infinite-square-summable-states)
- [2.4.7. Combining infinite onsite energies, interactions, and perturbations](#47-combining-infinite-onsite-energies-interactions-and-perturbations)
- [2.4.8. Countably infinite geometric interactions with summable weights](#48-countably-infinite-geometric-interactions-with-summable-weights)
- [2.4.9. Bounded-degree local interactions from infinite matching families](#49-bounded-degree-local-interactions-from-infinite-matching-families)
- [2.4.10. Lower bounds on point eigenvalues of infinite local operators](#410-lower-bounds-on-point-eigenvalues-of-infinite-local-operators)
- [2.4.11. Stable spectral lower bounds under signed bounded perturbations](#411-stable-spectral-lower-bounds-under-signed-bounded-perturbations)
- [2.4.12. Coercive energy and residual gap for infinite local operators](#412-coercive-energy-and-residual-gap-for-infinite-local-operators)
- [2.4.13. Graph-norm control for infinite local operators](#413-graph-norm-control-for-infinite-local-operators)
- [2.4.14. Closed graphs of the onsite and full infinite local operators](#414-closed-graphs-of-the-onsite-and-full-infinite-local-operators)
- [2.4.15. Explicit adjoint characterization and self-adjointness criterion](#415-explicit-adjoint-characterization-and-self-adjointness-criterion)
- [2.4.16. Solving a real shifted onsite resolvent equation](#416-solving-a-real-shifted-onsite-resolvent-equation)
- [2.4.17. Finite low-energy sectors under a proper onsite potential](#417-finite-low-energy-sectors-under-a-proper-onsite-potential)
- [2.4.18. Compact resolvent of a proper onsite potential](#418-compact-resolvent-of-a-proper-onsite-potential)
- [2.4.19. The bounded onsite resolvent is the shifted inverse on its natural domain](#419-the-bounded-onsite-resolvent-is-the-shifted-inverse-on-its-natural-domain)
- [2.4.20. Compact resolvent under small bounded interactions and perturbations](#420-compact-resolvent-under-small-bounded-interactions-and-perturbations)
- [2.4.21. Quantitative compact-resolvent bounds and sufficiently negative shifts](#421-quantitative-compact-resolvent-bounds-and-sufficiently-negative-shifts)
- [2.4.22. Self-adjoint onsite and infinite local operators in Mathlib's partial-operator API](#422-self-adjoint-onsite-and-infinite-local-operators-in-mathlibs-partial-operator-api)
- [2.4.23. Compact self-adjoint resolvents and their eigenspaces](#423-compact-self-adjoint-resolvents-and-their-eigenspaces)
- [2.4.24. Eigenpair correspondence between the compact resolvent and the full operator](#424-eigenpair-correspondence-between-the-compact-resolvent-and-the-full-operator)
- [2.4.25. Finite multiplicity and orthogonality of full local eigenvectors](#425-finite-multiplicity-and-orthogonality-of-full-local-eigenvectors)
- [2.4.26. Fredholm spectral exhaustion for the nonzero local resolvent spectrum](#426-fredholm-spectral-exhaustion-for-the-nonzero-local-resolvent-spectrum)
- [2.4.27. Completeness of genuine eigenvectors of the full infinite local operator](#427-completeness-of-genuine-eigenvectors-of-the-full-infinite-local-operator)
- [2.4.28. A resolvent-norm exclusion zone for full-operator eigenvalues](#428-a-resolvent-norm-exclusion-zone-for-full-operator-eigenvalues)
- [2.4.29. Isolation of nonzero points in the compact resolvent spectrum](#429-isolation-of-nonzero-points-in-the-compact-resolvent-spectrum)
- [2.4.30. Isolation and local finiteness of genuine full-operator eigenvalues](#430-isolation-and-local-finiteness-of-genuine-full-operator-eigenvalues)
- [2.4.31. Countability and a complete (unordered) listing of full-operator eigenvalues](#431-countability-and-a-complete-unordered-listing-of-full-operator-eigenvalues)
- [2.4.32. The full real bounded-inverse spectrum on the natural domain](#432-the-full-real-bounded-inverse-spectrum-on-the-natural-domain)
- [2.4.33. Countable eigenvalue enumeration with eigenspace multiplicity tags](#433-countable-eigenvalue-enumeration-with-eigenspace-multiplicity-tags)
- [2.4.34. Positive geometric multiplicity and exact tagged-spectrum coverage](#434-positive-geometric-multiplicity-and-exact-tagged-spectrum-coverage)
- [2.4.35. Completeness indexed by the full real bounded-inverse spectrum](#435-completeness-indexed-by-the-full-real-bounded-inverse-spectrum)
- [2.4.36. Ordered finite spectral windows with exact multiplicity tags](#436-ordered-finite-spectral-windows-with-exact-multiplicity-tags)
- [2.4.37. Globally ordered infinite spectrum with exact geometric multiplicities](#437-globally-ordered-infinite-spectrum-with-exact-geometric-multiplicities)
- [2.4.38. Divergence to +∞ of the globally ordered full real spectrum](#438-divergence-to--of-the-globally-ordered-full-real-spectrum)
- [2.4.39. Variational comparison and uniform real spectral gap for the full operator](#439-variational-comparison-and-uniform-real-spectral-gap-for-the-full-operator)
- [2.4.40. Low-energy coordinate injection and eigenspace multiplicity counting](#440-low-energy-coordinate-injection-and-eigenspace-multiplicity-counting)
- [2.4.41. Simultaneous spectral subspaces on the natural domain](#441-simultaneous-spectral-subspaces-on-the-natural-domain)
- [2.4.42. Quantitative finite-sector observation and closedness](#442-quantitative-finite-sector-observation-and-closedness)
- [2.4.43. Total low-energy counting with the original multiplicities](#443-total-low-energy-counting-with-the-original-multiplicities)
- [2.4.44. Complete eigenbases with exact multiplicity tags](#444-complete-eigenbases-with-exact-multiplicity-tags)
- [2.4.45. A variational characterization of the ordered levels](#445-a-variational-characterization-of-the-ordered-levels)
- [2.4.46. Ordered onsite comparison and finite-sector response](#446-ordered-onsite-comparison-and-finite-sector-response)
- [2.4.47. Existence and operator hypotheses along the perturbation](#447-existence-and-operator-hypotheses-along-the-perturbation)
- [2.4.48. Full-spectrum summability and a controlled positive family](#448-full-spectrum-summability-and-a-controlled-positive-family)
- [2.4.49. Full spectral products with exact geometric zero multiplicities](#449-full-spectral-products-with-exact-geometric-zero-multiplicities)
- [2.4.50. Algebraic identities for indexed spectral points](#450-algebraic-identities-for-indexed-spectral-points)
- [2.4.51. Matching the variational levels to exact geometric zero orders](#451-matching-the-variational-levels-to-exact-geometric-zero-orders)
- [2.4.52. Effective finite-sector displacement of full-product zeros](#452-effective-finite-sector-displacement-of-full-product-zeros)
- [2.4.53. Ordered windows certified by neighboring levels](#453-ordered-windows-certified-by-neighboring-levels)
- [2.4.54. Counting exact analytic orders on the complex line](#454-counting-exact-analytic-orders-on-the-complex-line)
- [2.4.55. Small symmetric bounded errors: ordered levels, gap and summability](#455-small-symmetric-bounded-errors-ordered-levels-gap-and-summability)
- [2.4.56. Full spectral zero-cluster certificates under operator error](#456-full-spectral-zero-cluster-certificates-under-operator-error)
- [2.4.57. Sorted onsite enumeration from properness](#457-sorted-onsite-enumeration-from-properness)
- [2.4.58. Positive-interaction gaps, summability and sharper spectral response](#458-positive-interaction-gaps-summability-and-sharper-spectral-response)
- [2.4.59. Sharpened full-product zero response for positive interactions](#459-sharpened-full-product-zero-response-for-positive-interactions)
- [2.4.60. Local zero certificates from scalar boundary error](#460-local-zero-certificates-from-scalar-boundary-error)
- [2.4.61. Explicit inverse-square tail errors for canonical products](#461-explicit-inverse-square-tail-errors-for-canonical-products)
- [2.4.62. Scalar approximation at full spectral zeros](#462-scalar-approximation-at-full-spectral-zeros)
- [2.4.63. Finite disk zero counts and the argument principle](#463-finite-disk-zero-counts-and-the-argument-principle)
- [2.4.64. Rouché conservation and exact local multiplicity](#464-rouché-conservation-and-exact-local-multiplicity)
- [2.4.65. Exact approximation counts at full spectral zeros](#465-exact-approximation-counts-at-full-spectral-zeros)
- [2.4.66. Numerical tail rates and finite-factor lower certificates](#466-numerical-tail-rates-and-finite-factor-lower-certificates)
- [2.4.67. A numerical certificate for the complete linear onsite spectrum](#467-a-numerical-certificate-for-the-complete-linear-onsite-spectrum)

</details>

<a id="4-infinite-dimensional-geometric-operators-and-spectral-theory"></a>

<a id="6-infinite-dimensional-geometric-operators-and-spectral-theory"></a>

## 2.4. Infinite-dimensional operators and spectral theory

<a id="41-square-summable-states-and-the-natural-operator-domain"></a>

<a id="61-square-summable-states-and-the-natural-operator-domain"></a>

### 2.4.1. Square-summable states and the natural operator domain

[↑ Back to table of contents](../../README.md#table-of-contents)

The next Lean module, **[`SpectralGeometry/InfiniteOnsite.lean`](../../SpectralGeometry/InfiniteOnsite.lean)**, begins the transition from finite matrices to an arbitrary, possibly infinite, set of tiles `T`.

A state now belongs to the real Hilbert space of square-summable tile amplitudes:

```math
\ell^2(T)=\left\{\psi:T\to\mathbb R:
\sum_{t\in T}|\psi(t)|^2<\infty\right\}.
```

There is an essential distinction from the finite case: a potential `V(t)` may grow without bound, so even when `\psi\in\ell^2(T)`, the pointwise product `V(t)\psi(t)` need not lie in `\ell^2(T)`. An operator must therefore have a **specified domain**. For the onsite (diagonal) contribution we choose its natural multiplication domain:

```math
D(V)=\left\{\psi\in\ell^2(T):t\mapsto V(t)\psi(t)\in\ell^2(T)\right\},
\qquad (M_V\psi)(t)=V(t)\psi(t).
```

The new Lean file proves that `D(V)` is a real **linear subspace**, constructs `M_V:D(V)\to\ell^2(T)` as a linear map, checks its value on each tile, and proves that when `V(t)\ge0`, each local energy contribution `\psi(t)(M_V\psi)(t)` is nonnegative. These facts require neither a finite number of tiles nor a bounded potential.

**Scope of this first infinite result:** only the individual-energy contribution is built here. The pair-interaction Laplacian `L_w` and the perturbation `\varepsilon P` are not yet included **in this first module**; §§2.4.6–2.4.9 subsequently construct infinite interactions. The density of `D(V)` is addressed in §2.4.2; §§2.4.20–2.4.30 establish conditional self-adjointness, compact resolvent, finite eigenspace dimension, and isolation and local finiteness of the full operator's genuine real eigenvalues. These later theorems require additional hypotheses and do not follow merely from defining the domain; conditional multiplicity-aware ordering and qualitative divergence of the full real spectrum are subsequently proved in §§2.4.37–2.4.38; quantitative indexed comparison and sufficient inverse-square summability are proved under the additional hypotheses in §§2.4.46–2.4.48.

<a id="42-density-of-the-natural-operator-domain"></a>

<a id="62-density-of-the-natural-operator-domain"></a>

### 2.4.2. Density of the natural operator domain

[↑ Back to table of contents](../../README.md#table-of-contents)

The new Lean module **[`SpectralGeometry/InfiniteOnsiteDensity.lean`](../../SpectralGeometry/InfiniteOnsiteDensity.lean)** establishes that the natural domain `D(V)` introduced in the previous section is **dense in `\ell^2(T)`**, even when the potential `V(t)` is unbounded and the set of tiles is infinite.

**The idea is simple:** switch on amplitudes at only finitely many tiles and leave all other amplitudes equal to zero. Every such finite-support configuration belongs to `D(V)`, because multiplying its finitely many nonzero amplitudes by real numbers `V(t)` still leaves finitely many nonzero amplitudes.

Any square-summable configuration can be approximated arbitrarily closely (in the `\ell^2` norm) by these finite-support configurations. Consequently:

```math
\overline{D(V)}=\ell^2(T).
```

This does **not** say `D(V)=\ell^2(T)`. It says every square-summable state can be approximated as accurately as desired by states on which the onsite operator is well-defined. Mathlib's convergent sum of `lp.single` states supplies the approximation theorem.

**Why it matters:** density is a crucial prerequisite for the Hilbert-space theory of adjoint and self-adjoint unbounded operators. It does *not*, by itself, establish self-adjointness, compact resolvent, a discrete infinite spectrum, or spectral summability. The infinite interaction operator and perturbation are constructed in later modules (§§2.4.6–2.4.9), not as consequences of density alone.

<a id="43-point-eigenvalues-and-positivity"></a>

<a id="63-point-eigenvalues-and-positivity"></a>

### 2.4.3. Point eigenvalues and positivity

[↑ Back to table of contents](../../README.md#table-of-contents)

The Lean module **[`SpectralGeometry/InfiniteOnsiteEigenvalues.lean`](../../SpectralGeometry/InfiniteOnsiteEigenvalues.lean)** studies which eigenvalues the densely defined multiplication operator `M_V` can have on an infinite tiling. No bound on `V` and no finiteness of the tile set are assumed.

**In simple terms:** suppose a nonzero state `ψ` is an eigenstate with eigenvalue `λ`. At each tile, the eigenvalue equation says

```math
V(t)\psi(t)=\lambda\psi(t).
```

Therefore, wherever the amplitude `ψ(t)` is nonzero, we must have **`λ=V(t)`**. Conversely, the amplitude must vanish at every tile where `V(t)\ne\lambda`. So a possible eigenstate is supported entirely on tiles with the same onsite energy. This is a property of the *diagonal* infinite operator, not a statement about the full interacting system.

The file formalizes this support restriction and two consequences:

- If every onsite energy satisfies `V(t)>0`, then **every eigenvalue with a nonzero eigenstate is strictly positive**: `λ>0`.
- If all energies satisfy the uniform lower bound `V(t)\ge c`, then every such eigenvalue satisfies `λ\ge c`.

**Scope and important limitation:** these are results about the *point spectrum* of the infinite onsite multiplication operator. They do not prove that the operator is self-adjoint, that every `V(t)` occurs as an eigenvalue, that the entire spectrum is positive or discrete, or that the inverse-square eigenvalue series converges. The subsequent §§2.4.6–2.4.9 construct interactions and bounded perturbations, while §§2.4.20–2.4.30 prove further conditional results for the full geometric operator `H_\varepsilon`, culminating in isolation and local finiteness of genuine real eigenvalues.

<a id="44-a-sufficient-growth-condition-for-summable-spectral-levels"></a>

<a id="64-a-sufficient-growth-condition-for-summable-spectral-levels"></a>

### 2.4.4. A sufficient growth condition for summable spectral levels

[↑ Back to table of contents](../../README.md#table-of-contents)

The Lean module **[`SpectralGeometry/InfiniteOnsiteSummability.lean`](../../SpectralGeometry/InfiniteOnsiteSummability.lean)** provides the next connection between an *infinite* diagonal geometric operator and the already formalized canonical product.

Suppose the tiles have been indexed by natural numbers, and assume their onsite energies grow at least linearly with this index:

```math
V(n)\ge n+1,\qquad n=0,1,2,\ldots.
```

Then each energy is positive, and the new theorem proves the crucial **inverse-square summability**:

```math
\sum_{n=0}^{\infty}\frac{1}{V(n)^2}<\infty.
```

**Why?** The inverse squares are nonnegative and bounded term by term by `1/(n+1)^2`, whose series is convergent. This makes `q_n=V(n)` an admissible sequence for the canonical-product results already checked in `CanonicalProduct.lean`. The new Lean file also proves that **each `V(n)` is a genuine eigenvalue of the diagonal onsite operator**, using a single-tile state as its eigenvector.

**Important limitations:** the linear growth condition is *assumed*, **not** derived from Penrose or any other tiling geometry. It depends on the chosen indexing and is sufficient rather than necessary. The result concerns the diagonal onsite operator alone; it does not establish self-adjointness, compact resolvent, or spectral estimates for the full interacting and perturbed operator `H_\varepsilon`. Nor does canonical-product admissibility identify the resulting zeros with those of the Riemann zeta function.

<a id="45-power-law-growth-the-critical-exponent-one-half"></a>

<a id="65-power-law-growth-the-critical-exponent-one-half"></a>

### 2.4.5. Power-law growth: the critical exponent one half

[↑ Back to table of contents](../../README.md#table-of-contents)

The Lean module **[`SpectralGeometry/InfiniteOnsitePowerGrowth.lean`](../../SpectralGeometry/InfiniteOnsitePowerGrowth.lean)** improves the linear-growth hypothesis in §2.4.4.

For tiles indexed by the natural numbers, assume the **onsite levels obey**

```math
V(n)\ge (n+1)^\alpha,\qquad \alpha>\frac12.
```

Even though the growth may be *slower than linear*, the formalized comparison with a convergent `p`-series proves

```math
\sum_{n=0}^\infty\frac{1}{V(n)^2}<\infty.
```

The file proves that these levels are positive and form an `Admissible` sequence for the already-verified canonical-product theory. **The threshold is sharp for exact power-law levels**: for `V(n)=(n+1)^α`, the same sum diverges when `α≤1/2`. Thus the theorem separates the *sufficient growth condition* from the critical boundary, rather than imposing linear growth unnecessarily.

**Scope:** indexing the tiles and assuming this lower bound are external modeling choices here; no Penrose, Pinwheel, or other aperiodic tiling has been proved to generate the prescribed growth. The converse divergence applies only to the exact power-law example, not to all sequences satisfying a weak lower bound. These are statements about the diagonal onsite spectrum and its analytic product, **not** self-adjointness or compact resolvent for the full interacting operator and **not** an identification with the Riemann zeta zeros.

<a id="46-geometric-interactions-acting-on-infinite-square-summable-states"></a>

<a id="66-geometric-interactions-acting-on-infinite-square-summable-states"></a>

### 2.4.6. Geometric interactions acting on infinite square-summable states

[↑ Back to table of contents](../../README.md#table-of-contents)

The Lean module **[`SpectralGeometry/InfiniteFiniteEdgeInteraction.lean`](../../SpectralGeometry/InfiniteFiniteEdgeInteraction.lean)** introduces genuine pairwise interaction operators on the infinite Hilbert space `ℓ²(T)`. For an edge joining tiles `a` and `b` with weight `w≥0`, its action is

```math
L_{a,b}\psi = w(\psi(a)-\psi(b))(\delta_a-\delta_b).
```

This state remains square-summable even when `T` is infinite: only two coordinates can be affected. Its exact quadratic energy is

```math
\langle \psi,L_{a,b}\psi\rangle
 = w(\psi(a)-\psi(b))^2\ge0.
```

The module proves that the edge operator is linear and symmetric, and that **any finite collection of these geometric edges** gives a well-defined symmetric, nonnegative interaction on infinite `ℓ²(T)`.

**Precise scope:** the ambient set of tiles may be infinite, but the number of active interaction edges in this first construction is **finite**. The genuinely infinite-edge Laplacian requires a convergence or uniform-weight hypothesis, addressed by later constructions in §§2.4.8–2.4.9. This finite-edge theorem does not model every edge of a particular Penrose or other aperiodic tiling.

<a id="47-combining-infinite-onsite-energies-interactions-and-perturbations"></a>

<a id="67-combining-infinite-onsite-energies-interactions-and-perturbations"></a>

### 2.4.7. Combining infinite onsite energies, interactions, and perturbations

[↑ Back to table of contents](../../README.md#table-of-contents)

The Lean module **[`SpectralGeometry/InfiniteBoundedPerturbation.lean`](../../SpectralGeometry/InfiniteBoundedPerturbation.lean)** combines the existing potentially unbounded onsite operator `M_V` with the finite-edge interaction operator and an **everywhere-defined bounded linear** perturbation `P`:

```math
H_\varepsilon\psi = M_V\psi+L_{E,w}\psi+\varepsilon P\psi,
\qquad \psi\in D(V).
```

All terms map the same state into `ℓ²(T)`; hence their sum is defined on the existing dense onsite domain `D(V)`. Lean formalizes the **exact decomposition of the full quadratic energy**. Assuming `V(t)≥0`, nonnegative active edge weights, `\langle\psi,P\psi\rangle≥0` and `\varepsilon≥0`, the combined energy is nonnegative. The combined operator is also symmetric if the perturbation is symmetric.

**Crucial distinction:** positivity *does* survive an operator sum when the three quadratic forms are well-defined and nonnegative on a shared domain (and the perturbation has the correct sign). However, **self-adjointness, compact resolvent, discrete spectrum, strict positivity and inverse-square spectral summability do not follow automatically from these componentwise hypotheses**. The `V(n)` growth results in §§2.4.4–2.4.5 concern the diagonal operator. Sections 2.4.46–2.4.48 now transfer their sufficient summability conditions to full interacting levels with explicit ordering, properness and positive-gap hypotheses.

<a id="48-countably-infinite-geometric-interactions-with-summable-weights"></a>

<a id="68-countably-infinite-geometric-interactions-with-summable-weights"></a>

### 2.4.8. Countably infinite geometric interactions with summable weights

[↑ Back to table of contents](../../README.md#table-of-contents)

The Lean module **[`SpectralGeometry/InfiniteSummableEdgeInteraction.lean`](../../SpectralGeometry/InfiniteSummableEdgeInteraction.lean)** removes the *finite number of edges* restriction in §§2.4.6–2.4.7 under a rigorous, explicit convergence hypothesis.

Suppose geometric edges are enumerated by natural numbers, with endpoints `(a_n,b_n)` and real weights `w_n`. Assume **absolute summability**:

```math
\sum_{n=0}^\infty |w_n|<\infty.
```

The edge vector is `v_n=δ_{a_n}-δ_{b_n}`. Since `||v_n||≤2`, each rank-one edge operator has norm at most `4|w_n|`. Therefore the **infinite series of operators converges in operator norm**, defining a bounded linear operator on all of `ℓ²(T)`:

```math
L_w=\sum_{n=0}^\infty w_n\lvert v_n\rangle\langle v_n\rvert.
```

If in addition every `w_n≥0`, the module proves the infinite operator is **symmetric and has nonnegative, finite quadratic energy** on every square-summable state. Lean also proves that the combined `M_V+L_w+εP` on the **original dense domain `D(V)`** is symmetric under symmetric `P` and nonnegative when `V≥0`, `w≥0`, `ε≥0`, and the bounded perturbation `P` has nonnegative quadratic energy.

**What is not claimed:** this is a sufficient `ℓ¹` condition on the *entire* edge list, not yet a bounded-degree local graph condition. Infinite tilings with uniformly bounded non-decaying weights typically have infinitely many edges and do not satisfy `∑|w_n|<∞`. The matching-family construction in §2.4.9 addresses a different infinite-edge model; the subsequent §§2.4.20–2.4.22 prove compact resolvent and self-adjointness for that model under explicit hypotheses. This summable-edge module alone establishes neither those results nor full-spectrum inverse-square summability.

<a id="49-bounded-degree-local-interactions-from-infinite-matching-families"></a>

<a id="69-bounded-degree-local-interactions-from-infinite-matching-families"></a>

### 2.4.9. Bounded-degree local interactions from infinite matching families

[↑ Back to table of contents](../../README.md#table-of-contents)

The Lean modules **[`SpectralGeometry/InfiniteLocalMatching.lean`](../../SpectralGeometry/InfiniteLocalMatching.lean)** and **[`SpectralGeometry/InfiniteLocalBoundedDegree.lean`](../../SpectralGeometry/InfiniteLocalBoundedDegree.lean)** introduce a genuinely infinite set of interacting edges without imposing the global summability of their weights.

In this *matching-colorable* model, each of the `D` colors specifies an involutive bijection `σᵢ:T≃T`; it connects every tile to at most one tile of that color. Thus every tile has at most `D` candidate neighbors. The color has a single nonnegative constant weight `wᵢ≤W`. The corresponding matching operator acts by

```math
(L_i\psi)(t)=\psi(t)-\psi(\sigma_i(t)),
\quad
L_w=\sum_{i=1}^{D} w_iL_i.
```

Even though each color may cover infinitely many edges of fixed nonzero weight, `L_w` acts on all of `ℓ²(T)`. The formalized results show that the norm satisfies

```math
\|L_w\|\le 2DW,
```

that all nonnegative matching weights give **nonnegative, finite quadratic energy**, and that involutive matchings make the operator **symmetric**. The same module combines `L_w` with the possibly unbounded onsite operator and a bounded perturbation on their common dense domain `D(V)`, obtaining conditional positivity and symmetry of the *total* operator.

**Scope:** this is an important subclass of uniformly bounded-degree graphs: those described by finitely many involutive matching permutations with a constant weight per color. We have **not** proved that arbitrary locally finite graphs (including a specific Penrose adjacency graph) have been represented this way; tile-dependent edge weights and general graph decompositions require additional work. Symmetry and positivity still do **not** establish self-adjointness, compact resolvent, or inverse-square summability of the full spectrum.

<a id="410-lower-bounds-on-point-eigenvalues-of-infinite-local-operators"></a>

<a id="610-lower-bounds-on-point-eigenvalues-of-infinite-local-operators"></a>

### 2.4.10. Lower bounds on point eigenvalues of infinite local operators

[↑ Back to table of contents](../../README.md#table-of-contents)

The Lean module **[`SpectralGeometry/InfiniteLocalEigenvalueBounds.lean`](../../SpectralGeometry/InfiniteLocalEigenvalueBounds.lean)** studies point eigenvalues of the **full infinite local matching model** introduced in §2.4.9, including the unbounded onsite term, infinitely many local interactions (represented by finitely many involutive matching colors), and a bounded perturbation.

Suppose the onsite potential is nonnegative (`V(t)≥0`), the matching weights are nonnegative (`wᵢ≥0`), and the bounded perturbation `P` has nonnegative quadratic energy. For `ε≥0`, every nonzero eigenstate of the combined operator has a **nonnegative eigenvalue**:

```math
H_\varepsilon\psi=\lambda\psi,\quad\psi\ne0
\quad\Longrightarrow\quad \lambda\ge0.
```

The proof uses the nonnegative total quadratic energy established in §2.4.9 and the eigenvector identity `⟨ψ,Hεψ⟩=λ‖ψ‖²`. It does **not** presuppose an eigenbasis or a discrete spectrum.

A particularly transparent way to obtain a **strict positive lower bound** is a uniform scalar (identity) perturbation `P=I`. With `V≥0` and `wᵢ≥0`, any existing point eigenvalue obeys, for **every real** `ε`,

```math
H_\varepsilon=M_V+L_w+\varepsilon I,\qquad
H_\varepsilon\psi=\lambda\psi,\ \psi\ne0
\quad\Longrightarrow\quad \lambda\ge\varepsilon.
```

Indeed, the onsite and interaction quadratic energies are nonnegative, so `(λ-ε)‖ψ‖²≥0`. If `ε>0`, every point eigenvalue is **strictly positive**. This bound holds without absolute summability of all edge weights and without bounding `V` from above.

**Scope:** these theorems constrain eigenvalues *if nonzero eigenvectors exist*; they do not by themselves establish spectral completeness or exclude continuous spectrum. Subsequent §§2.4.20–2.4.30 prove conditional self-adjointness and compact resolvent, density of genuine eigenvectors, and isolation and bounded-interval finiteness of distinct real eigenvalues. Section 2.4.32 subsequently establishes the real bounded-inverse spectral-mapping theorem for the unbounded operator; complex-spectrum formalization remains open. Section 2.4.48 proves sufficient full-spectrum inverse-square summability and admissibility for the existing canonical product.

<a id="411-stable-spectral-lower-bounds-under-signed-bounded-perturbations"></a>

<a id="611-stable-spectral-lower-bounds-under-signed-bounded-perturbations"></a>

### 2.4.11. Stable spectral lower bounds under signed bounded perturbations

[↑ Back to table of contents](../../README.md#table-of-contents)

The Lean module **[`SpectralGeometry/InfiniteLocalSignedPerturbationGap.lean`](../../SpectralGeometry/InfiniteLocalSignedPerturbationGap.lean)** extends §2.4.10 to a **bounded perturbation of arbitrary sign**. We no longer assume that its quadratic energy is nonnegative, nor that the coupling parameter is positive.

For a bounded real-linear perturbation `P` and a square-summable state `ψ`, the operator norm controls its quadratic energy:

```math
\left|\langle\psi,P\psi\rangle\right|
\le \|P\|\,\|\psi\|^2.
```

Assume nonnegative onsite energies `V(t)≥0` and nonnegative matching weights `wᵢ≥0`. Whenever a **nonzero** state in the natural onsite domain is a real eigenvector of the full operator `H_ε=M_V+L_w+εP`, Lean now proves:

```math
H_\varepsilon\psi=\lambda\psi,\quad \psi\ne 0
\quad\Longrightarrow\quad
\lambda\ge -|\varepsilon|\,\|P\|.
```

Thus an arbitrary signed bounded perturbation can lower a **real point eigenvalue** by at most `|ε|‖P‖` relative to the zero lower bound supplied by the nonnegative onsite-plus-matching quadratic energy.

To obtain a positive gap, the file also defines the independently shifted operator

```math
H_{\varepsilon,m}=M_V+L_w+\varepsilon P+mI.
```

Every real point eigenvalue obeys the **quantitative lower bound**

```math
\lambda\ge m-|\varepsilon|\,\|P\|.
```

In particular, when `m>|ε|‖P‖`, **every existing real point eigenvalue is strictly positive**. This generalizes the identity-only shift of §2.4.10: `P` may now be a non-positive or nonsymmetric bounded operator, and `ε` may have either sign.

**Precise scope:** these are estimates on **real point eigenvalues**, assuming a nonzero eigenvector exists. Without symmetry of `P`, no claim that the operator has only real spectrum is made. The theorems do **not** establish self-adjointness, the existence of eigenvalues, compact resolvent, absence of continuous spectrum, discreteness, or the inverse-square summability needed for the canonical product.

<a id="412-coercive-energy-and-residual-gap-for-infinite-local-operators"></a>

<a id="612-coercive-energy-and-residual-gap-for-infinite-local-operators"></a>

### 2.4.12. Coercive energy and residual gap for infinite local operators

[↑ Back to table of contents](../../README.md#table-of-contents)

The Lean module **[`SpectralGeometry/InfiniteLocalCoerciveGap.lean`](../../SpectralGeometry/InfiniteLocalCoerciveGap.lean)** strengthens the point-eigenvalue results of §§2.4.10–2.4.11. Instead of making a statement only **if an eigenvector exists**, it proves a bound on **every state in the natural domain** `D(V)` of the complete infinite local matching operator.

Continue to assume nonnegative onsite energies `V(t)≥0` and nonnegative constant matching weights `wᵢ≥0`. Let `P` be an arbitrary bounded real-linear perturbation, with no positivity or symmetry assumption, and let `ε,m∈ℝ`. For

```math
H_{\varepsilon,m}=M_V+L_w+\varepsilon P+mI
```

the formalized **quadratic-form lower bound** is

```math
\langle\psi,H_{\varepsilon,m}\psi\rangle
\ge \left(m-|\varepsilon|\|P\|\right)\|\psi\|^2
\qquad(\psi\in D(V)).
```

Set `g=m-|ε|‖P‖`. For **every real** trial spectral parameter `a`, Lean also proves the quantitative **residual norm bound**

```math
\left\|(H_{\varepsilon,m}-aI)\psi\right\|
\ge (g-a)\|\psi\|
\qquad(\psi\in D(V)).
```

If `a<g`, the right-hand coefficient is strictly positive. Therefore the equation `Hψ=aψ` has **only the zero solution**. Even more strongly, for every unit-norm domain state we have `‖Hψ-aψ‖≥g-a>0`: there cannot be a sequence of normalized domain states whose residual tends to zero at such a real `a`.

**Why this advances the project:** §2.4.11 controlled only real point eigenvalues. The new estimate controls *all* admissible states and excludes both exact and approximate real eigenvectors below an explicit threshold, without assuming a discrete spectral decomposition.

**Essential limitation:** injectivity and a lower norm bound for `H-aI` do **not** by themselves prove surjectivity or an everywhere-defined inverse. Without appropriate self-adjointness or further range arguments, we do not claim `a` is outside the full spectrum or that there is a compact resolvent. Neither a complete real spectrum, eigenvalue existence, spectral discreteness, inverse-square summability, nor any geometric model of a particular aperiodic tiling has yet been established by this module.

<a id="413-graph-norm-control-for-infinite-local-operators"></a>

<a id="613-graph-norm-control-for-infinite-local-operators"></a>

### 2.4.13. Graph-norm control for infinite local operators

[↑ Back to table of contents](../../README.md#table-of-contents)

The Lean module **[`SpectralGeometry/InfiniteLocalGraphNorm.lean`](../../SpectralGeometry/InfiniteLocalGraphNorm.lean)** prepares the next analytic question, **closedness** of the full operator on its natural domain, by quantifying how the unbounded onsite operator and its bounded local corrections compare.

Write, as before,

```math
H_{\varepsilon,m}=M_V+L_w+\varepsilon P+mI,\qquad
\psi\in D(V).
```

Although the onsite energy `V` may be unbounded, the infinite matching Laplacian `L_w` is a bounded operator on all of `ℓ²(T)`, as is `P`. Let

```math
C=\|L_w\|+|\varepsilon|\|P\|+|m|.
```

Lean proves that the full operator differs from the onsite operator by a **uniformly bounded correction**:

```math
\|(H_{\varepsilon,m}-M_V)\psi\|\le C\|\psi\|.
```

The resulting two-sided **graph estimates** are:

```math
\|H_{\varepsilon,m}\psi\|\le\|M_V\psi\|+C\|\psi\|,
\qquad
\|M_V\psi\|\le\|H_{\varepsilon,m}\psi\|+C\|\psi\|.
```

For `D` matching colors with nonnegative weights `wᵢ≤W` and `W≥0`, the earlier geometric estimate `‖L_w‖≤2DW` gives the explicit bound

```math
\|M_V\psi\|\le\|H_{\varepsilon,m}\psi\|
+(2DW+|\varepsilon|\|P\|+|m|)\|\psi\|.
```

**Interpretation:** the bounded interactions and perturbations cannot change the size of the unbounded part in an uncontrolled way. The natural domain stays `D(V)`, and the graph measurements of `M_V` and `H_{\varepsilon,m}` control one another quantitatively. These statements require no positivity assumption on `V`, and no positivity or symmetry assumption on `P`.

**Scope:** this module establishes explicit norm comparisons, not closedness, self-adjointness, surjectivity, compact resolvent, discreteness of spectrum, or eigenvalue summability. Closedness of the natural onsite operator and of its boundedly perturbed counterpart is established separately in §2.4.14.

<a id="414-closed-graphs-of-the-onsite-and-full-infinite-local-operators"></a>

<a id="614-closed-graphs-of-the-onsite-and-full-infinite-local-operators"></a>

### 2.4.14. Closed graphs of the onsite and full infinite local operators

[↑ Back to table of contents](../../README.md#table-of-contents)

The Lean module **[`SpectralGeometry/InfiniteLocalClosedGraph.lean`](../../SpectralGeometry/InfiniteLocalClosedGraph.lean)** establishes a first genuine **closed-operator** property, building on the graph-norm estimates of §2.4.13.

The onsite operator `M_V` is multiplication by an arbitrary real onsite potential `V(t)`, possibly unbounded. Its natural domain is

```math
D(V)=\{\psi\in\ell^2(T): V\psi\in\ell^2(T)\}.
```

The module proves that the graph

```math
G(M_V)=\{(\psi,M_V\psi):\psi\in D(V)\}
\subseteq\ell^2(T)\times\ell^2(T)
```

is **closed**. Informally, whenever the inputs `ψₙ` converge in `ℓ²` and their outputs `M_V ψₙ` also converge in `ℓ²`, the limiting input is still in the natural domain, and the limiting output equals the onsite operator applied to it. The proof identifies the graph with the coordinatewise equations `η(t)=V(t)ψ(t)`; each coordinate evaluation on `ℓ²` is continuous, so these simultaneous equations define a closed set.

The interaction Laplacian built from finitely many matching colors is a **bounded** operator, as is any bounded linear perturbation `P` and the identity shift. Therefore, for

```math
H_{\varepsilon,m}=M_V+L_w+\varepsilon P+mI
\quad\text{on }D(V),
```

the graph `G(H_{\varepsilon,m})` is also **closed**. The proof is explicit: subtracting the bounded correction `B=L_w+εP+mI` from the output of a graph pair reduces it to a pair in `G(M_V)`. This subtraction is continuous.

No nonnegativity of `V`, matching weights or `P` is needed for closedness, and no symmetry of `P` is assumed. The matching-family representation remains the same special class of infinite local interactions as in §2.4.9.

**Scope:** closedness is **not the same as self-adjointness**. This module alone does not establish an adjoint equality, a bounded or compact resolvent, spectral discreteness, or inverse-square summability. Self-adjointness is subsequently proved in §2.4.22, compact resolvent under explicit hypotheses in §§2.4.20–2.4.21, and isolation and local finiteness of genuine real eigenvalues in §§2.4.29–2.4.30. Full real bounded-inverse spectral mapping is subsequently established in §2.4.32; a complex-spectrum extension remains open, while §2.4.48 proves sufficient full-spectrum inverse-square summability under its additional hypotheses.

<a id="415-explicit-adjoint-characterization-and-self-adjointness-criterion"></a>

<a id="615-explicit-adjoint-characterization-and-self-adjointness-criterion"></a>

### 2.4.15. Explicit adjoint characterization and self-adjointness criterion

[↑ Back to table of contents](../../README.md#table-of-contents)

The Lean module **[`SpectralGeometry/InfiniteLocalAdjointCharacterization.lean`](../../SpectralGeometry/InfiniteLocalAdjointCharacterization.lean)** begins the self-adjointness stage by characterizing **exactly which input-output pairs satisfy the adjoint pairing identity** for the densely defined operator on its natural domain `D(V)`.

For a real Hilbert-space operator `A`, a pair of square-summable states `(η,χ)` is an *adjoint pair* when

```math
\langle A\varphi,\eta\rangle=\langle\varphi,\chi\rangle
\quad\text{for every }\varphi\in D(V).
```

The module first shows that, for onsite multiplication `M_V` by an arbitrary real potential (even if unbounded), this identity holds **if and only if** `η∈D(V)` and `χ=M_Vη`. The key proof tests the identity on states concentrated on a single tile, forcing the coordinatewise equation `χ(t)=V(t)η(t)`. Because `χ∈ℓ²`, this also forces `η` into the natural onsite domain. The reverse implication uses the previously proved symmetry of onsite multiplication.

For the **complete infinite local matching operator**

```math
H_{\varepsilon,m}=M_V+L_w+\varepsilon P+mI
```

the analogous characterization is established assuming **involutive matching permutations** and **a symmetric bounded perturbation `P`**. Under these conditions its bounded correction `B=L_w+εP+mI` is symmetric, so an adjoint-pair identity for `H` reduces to one for `M_V` with output `χ-Bη`. The result is

```math
\bigl[\ \langle H\varphi,\eta\rangle
=\langle\varphi,\chi\rangle\ \ \forall\varphi\in D(V)\ \bigr]
\iff
\bigl[\ \eta\in D(V),\ \chi=H\eta\ \bigr].
```

Combined with the independently formalized **density of `D(V)`** (§2.4.2) and **closedness** (§2.4.14), this is a mathematically explicit **adjoint-domain equality**, the defining substance of self-adjointness for these real densely defined operators. Unlike symmetry alone, it excludes additional adjoint-domain states.

**Technical scope:** the proof states the full adjoint-pair characterization directly rather than packaging it as a Mathlib `UnboundedLinearOperator`/`IsSelfAdjoint` API instance. This does **not** establish compact resolvent, discrete spectrum, eigenvalue existence, inverse-square summability, or a particular tiling graph. The conclusion for the full operator requires the symmetry hypotheses on the matching permutations and `P`; it is not asserted for arbitrary nonsymmetric perturbations.

<a id="416-solving-a-real-shifted-onsite-resolvent-equation"></a>

<a id="616-solving-a-real-shifted-onsite-resolvent-equation"></a>

### 2.4.16. Solving a real shifted onsite resolvent equation

[↑ Back to table of contents](../../README.md#table-of-contents)

The Lean module **[`SpectralGeometry/InfiniteOnsiteResolvent.lean`](../../SpectralGeometry/InfiniteOnsiteResolvent.lean)** starts the constructive resolvent program. §2.4.15 established an explicit adjoint-pair characterization for the onsite and symmetric interacting operators; here we obtain **existence and uniqueness** of solutions to a shifted onsite operator equation, rather than only spectral inequalities or adjoint information.

Take an arbitrary real onsite potential `V:T→ℝ`, which may be unbounded above, and a real parameter `a` such that **every onsite energy is at least one unit above** `a`:

```math
V(t)-a\ge 1\qquad\text{for all tiles }t.
```

For **every** input `f∈ℓ²(T)`, Lean proves there exists exactly one `ψ∈D(V)` solving

```math
(M_V-aI)\psi=f,\qquad
\psi(t)=\frac{f(t)}{V(t)-a}.
```

The proof shows that the coordinatewise inverse gives a square-summable state because `|(V(t)-a)^{-1}|≤1`. It then checks that `Vψ=f+aψ` is square-summable, so the solution lies in the **natural unbounded onsite domain**. A separate injectivity argument proves that distinct domain states cannot have the same image, giving bijectivity.

**What this establishes:** the shifted **onsite** operator `M_V-aI : D(V)→ℓ²(T)` is a bijection under the explicit unit-gap assumption, with a concrete coordinate formula for its inverse. This is a genuine solvability statement, stronger than merely excluding real point eigenvalues.

**Relation to subsequent results:** this module establishes bijectivity and the coordinate formula, but does not itself package the inverse as a continuous linear map. The bounded inverse and its compactness are established in §§2.4.18–2.4.19. Sections 2.4.20–2.4.21 subsequently prove two-sided invertibility of a shifted **interacting** operator and compactness of its resolvent under explicit hypotheses; §§2.4.29–2.4.30 establish isolation and local finiteness of genuine real eigenvalues. Section 2.4.32 establishes spectral mapping for the full real bounded-inverse spectrum. Its complex extension remains open (§5.2). Section 2.4.70 applies the real operator theory to the octagonal vertex graph. Sufficient full-spectrum inverse-square summability is proved separately in §2.4.48. The one-unit condition is a convenient sufficient hypothesis, not a necessary one.

<a id="417-finite-low-energy-sectors-under-a-proper-onsite-potential"></a>

<a id="617-finite-low-energy-sectors-under-a-proper-onsite-potential"></a>

### 2.4.17. Finite low-energy sectors under a proper onsite potential

[↑ Back to table of contents](../../README.md#table-of-contents)

The Lean module **[`SpectralGeometry/InfiniteOnsiteFiniteLowEnergy.lean`](../../SpectralGeometry/InfiniteOnsiteFiniteLowEnergy.lean)** makes explicit an important growth hypothesis for the *diagonal onsite operator* `M_V`: for any fixed energy threshold `R`, there are only finitely many tiles with `V(t)≤R`.

Lean proves two consequences on the natural onsite domain: any genuine point eigenvector with real eigenvalue `λ≤R` can be nonzero only on those finitely many low-energy tiles, and only finitely many **distinct onsite point eigenvalues** can lie at or below `R`. These follow from the previously proved coordinate identity `λ=V(t)` whenever an eigenvector is nonzero at tile `t`.

The hypothesis of finite low-energy sublevel sets is a precise form of *onsite potential growth at infinity*. It is additional to previous results and is **not claimed for an arbitrary potential or automatically for a particular geometric tiling**.

**Important scope:** these results concern `M_V`, **not the fully interacting operator** `H=M_V+L_w+εP+mI`. On their own they do not prove compact resolvent, spectral discreteness, inverse-square summability, or eigenvalue existence for an arbitrary potential. The finite-rank approximation and compact onsite resolvent are proved in §2.4.18 under the additional unit-gap assumption. A compact resolvent for the **interacting** operator is subsequently proved in §§2.4.20–2.4.21, and local finiteness of genuine real eigenvalues in §2.4.30. Quantitative onsite comparison and sufficient inverse-square summability for the interacting spectrum are proved in §§2.4.46–2.4.48 under explicit additional hypotheses.

<a id="418-compact-resolvent-of-a-proper-onsite-potential"></a>

<a id="618-compact-resolvent-of-a-proper-onsite-potential"></a>

### 2.4.18. Compact resolvent of a proper onsite potential

[↑ Back to table of contents](../../README.md#table-of-contents)

The Lean module **[`SpectralGeometry/InfiniteOnsiteCompactResolvent.lean`](../../SpectralGeometry/InfiniteOnsiteCompactResolvent.lean)** packages the inverse of the shifted diagonal onsite operator as a continuous linear map on real `ℓ²(T)`. It then uses the finite-low-energy property of §2.4.17 to prove compactness.

Fix a real shift `a` and assume both the **uniform gap** `V(t)-a≥1` for every tile and **properness of the onsite potential**: every sublevel set `{t | V(t)≤R}` is finite. The inverse furnished by §2.4.16 acts coordinatewise as

```math
(R_a f)(t)=\frac{f(t)}{V(t)-a}.
```

For each natural number `n`, truncate to the finite set `S_n={t | V(t)≤a+n+1}`. The corresponding operator `R_{a,n}` has finite rank and is compact, while the discarded coefficients satisfy the explicit operator-norm estimate

```math
\|R_a-R_{a,n}\|\le \frac{1}{n+1}.
```

The finite truncations thus converge to `R_a` in operator norm. Since compact operators are closed under operator-norm limits, **`R_a` is compact**.

**Scope:** this is a compact-resolvent theorem only for diagonal onsite multiplication under an additional, explicitly assumed growth condition. It does not prove compactness of the full interacting and perturbed operator, any property of an actual aperiodic tiling, or inverse-square summability of the resulting eigenvalues. Compact resolvent by itself is insufficient to guarantee the summability required for the canonical product.

<a id="419-the-bounded-onsite-resolvent-is-the-shifted-inverse-on-its-natural-domain"></a>

<a id="619-the-bounded-onsite-resolvent-is-the-shifted-inverse-on-its-natural-domain"></a>

### 2.4.19. The bounded onsite resolvent is the shifted inverse on its natural domain

[↑ Back to table of contents](../../README.md#table-of-contents)

The Lean module **[`SpectralGeometry/InfiniteOnsiteResolventIdentity.lean`](../../SpectralGeometry/InfiniteOnsiteResolventIdentity.lean)** connects the bounded continuous resolvent constructed in §2.4.18 to the unbounded onsite multiplication operator of §2.4.1 and the bijectivity theorem of §2.4.16.

Under the unit-gap hypothesis `1≤V(t)-a`, let `R_a` be the coordinatewise bounded operator from §2.4.18. Lean proves that **for every** `f∈ℓ²(T)` the state `R_a f` belongs to the natural domain `D(V)` and satisfies

```math
R_a f\in D(V),\qquad (M_V-aI)(R_a f)=f.
```

Conversely, **for every** `ψ∈D(V)`, Lean proves the other inverse identity:

```math
R_a\bigl((M_V-aI)\psi\bigr)=\psi.
```

Thus the bounded continuous map is explicitly shown to be the **two-sided inverse of the shifted onsite operator on its actual natural domain**, rather than merely a map with the expected coordinate formula. Combined with §2.4.18, proper onsite potential growth makes this genuine inverse compact.

**Scope:** this completes the onsite inverse-identification argument without introducing any new potential-growth hypothesis. By itself it does **not** establish invertibility or compact resolvent of the full interacting operator `H=M_V+L_w+εP+mI`; those conditional results are subsequently proved in §§2.4.20–2.4.21.

<a id="420-compact-resolvent-under-small-bounded-interactions-and-perturbations"></a>

<a id="620-compact-resolvent-under-small-bounded-interactions-and-perturbations"></a>

### 2.4.20. Compact resolvent under small bounded interactions and perturbations

[↑ Back to table of contents](../../README.md#table-of-contents)

The Lean module **[`SpectralGeometry/InfiniteLocalCompactResolvent.lean`](../../SpectralGeometry/InfiniteLocalCompactResolvent.lean)** transfers the compact onsite resolvent of §§2.4.18–2.4.19 to an operator with a bounded correction. Let `B:ℓ²(T)→ℓ²(T)` be a continuous linear map and let

```math
H=M_V+B\quad\text{on }D(V),\qquad
R_a=(M_V-aI)^{-1}.
```

Assume the unit gap `V(t)-a≥1`, finite onsite sublevel sets as in §2.4.18, and the quantitative **smallness condition** `‖B R_a‖<1`. Neumann-series invertibility of `I+B R_a` provides

```math
(H-aI)^{-1}=R_a(I+B R_a)^{-1}.
```

The module constructs this expression as a continuous linear map, shows that its outputs belong to `D(V)`, proves both inverse identities for the **full** shifted operator, and proves its compactness by composition with the compact onsite resolvent.

The result applies to any bounded correction satisfying the stated condition, in particular to the finite-color matching-family interaction with a bounded controlled perturbation encoded by `B=L_w+εP+mI`. It does **not** claim that `‖B R_a‖<1` holds automatically for arbitrary coupling strengths or at an arbitrary spectral shift. Compactness alone does not imply the quantitative inverse-square eigenvalue estimate. The subsequent §§2.4.23–2.4.30 derive spectral completeness, finite-dimensional eigenspaces, and isolation and local finiteness of genuine real eigenvalues under additional hypotheses; the complete **real** spectral mapping is subsequently proved in §2.4.32, while a complex-spectrum extension remains open, while §2.4.48 proves sufficient full-spectrum inverse-square summability under its additional hypotheses.

<a id="421-quantitative-compact-resolvent-bounds-and-sufficiently-negative-shifts"></a>

<a id="621-quantitative-compact-resolvent-bounds-and-sufficiently-negative-shifts"></a>

### 2.4.21. Quantitative compact-resolvent bounds and sufficiently negative shifts

[↑ Back to table of contents](../../README.md#table-of-contents)

The Lean module **[`SpectralGeometry/InfiniteLocalCompactResolventBounds.lean`](../../SpectralGeometry/InfiniteLocalCompactResolventBounds.lean)** strengthens the conditional compact-inverse theorem of §2.4.20. If a positive gap `δ` satisfies `V(t)-a≥δ>0` and the earlier unit-gap condition holds, it establishes the **operator norm estimate**

```math
\|R_a\|\le\delta^{-1}.
```

For any bounded correction `B` with `‖B‖<δ`, the product estimate implies `‖B R_a‖<1`; consequently, the inverse of `M_V+B-aI` exists on the natural onsite domain and is compact under the same finite-sublevel hypothesis as §2.4.18.

**No global smallness assumption is needed to find one resolvent point.** If `V(t)≥v₀` for all tiles, then choosing `δ=‖B‖+1` and `a=v₀-δ` supplies a real shift with compact inverse for *any fixed bounded B*. This proves existence of **some sufficiently negative real resolvent point**, not invertibility at all spectral parameters.

For the finite-color matching-family model from §2.4.9, with `D` matching colors and weights `0≤wᵢ≤W`, the formalized geometric bound is

```math
\|L_w+\varepsilon P+mI\|
 \le 2DW+|\varepsilon|\,\|P\|+|m|.
```

Thus `V(t)-a≥δ≥1` and `δ>2DW+|ε|‖P‖+|m|` suffice for the compact shifted inverse of the actual local matching operator via its already-proved bounded-correction identity. Neither symmetry of `P` nor a fixed small coupling is required for this existence result. With the additional symmetry assumptions, §2.4.22 proves self-adjointness, §2.4.27 proves density of genuine eigenvectors, and §§2.4.29–2.4.30 establish isolation and local finiteness of distinct real eigenvalues. Full real bounded-inverse spectral mapping is subsequently proved in §2.4.32. Conditional ordering with exact geometric multiplicities and qualitative divergence are subsequently established in §§2.4.36–2.4.38. The complex-spectrum extension remains an open P2 objective. Quantitative ordered-level comparison and sufficient inverse-square summability are proved under the additional hypotheses in §§2.4.44–2.4.48.

<a id="422-self-adjoint-onsite-and-infinite-local-operators-in-mathlibs-partial-operator-api"></a>

<a id="622-self-adjoint-onsite-and-infinite-local-operators-in-mathlibs-partial-operator-api"></a>

### 2.4.22. Self-adjoint onsite and infinite local operators in Mathlib's partial-operator API

[↑ Back to table of contents](../../README.md#table-of-contents)

The Lean module **[`SpectralGeometry/InfiniteLocalSelfAdjointPMap.lean`](../../SpectralGeometry/InfiniteLocalSelfAdjointPMap.lean)** bridges the explicit natural-domain operators and adjoint-pair characterizations of §§2.4.14–2.4.15 to Mathlib's **`LinearPMap`** type for partially defined (potentially unbounded) linear operators.

The module first packages onsite multiplication `M_V` as a `LinearPMap` with domain `D(V)`. It then combines density of `D(V)` with the previously proved adjoint-pair equivalence to establish

```math
M_V^*=M_V
```

in the precise sense of Mathlib's `IsSelfAdjoint` predicate for `LinearPMap`. Thus the conclusion is no longer solely an explicit characterization of possible adjoint pairs.

For the complete infinite local matching operator

```math
H_{\varepsilon,m}=M_V+L_w+\varepsilon P+mI
\quad\text{on }D(V),
```

the same argument proves `IsSelfAdjoint` for its `LinearPMap` representation when each matching permutation is involutive and the bounded perturbation `P` is symmetric. A reusable graph-and-pairing lemma identifies the adjoint graph with the original graph, using Mathlib's `LinearPMap.adjoint_graph_eq_graph_adjoint`. **The actual domain remains `D(V)`; it is not silently replaced by all of `ℓ²(T)`.**

**Scope:** this establishes the operator-theoretic interface needed before applying later spectral results. It requires the stated symmetry assumptions for the full local operator and makes no claim about compactness without the properness/gap hypotheses of §§2.4.20–2.4.21. The later §2.4.25 proves finite-dimensional full-operator eigenspaces under compact-resolvent hypotheses, while §2.4.29 proves isolation of nonzero real spectral points of the compact bounded resolvent. Section 2.4.30 subsequently establishes isolation and bounded-interval finiteness for **genuine full-operator real eigenvalues**. Section 2.4.32 subsequently characterizes the complete **real bounded-inverse spectrum** on the natural domain. Conditional multiplicity-aware ordering and qualitative divergence are proved later (§§2.4.36–2.4.38); the complex-spectrum extension remains open. Quantitative ordered-level comparison and sufficient inverse-square summability are proved under the additional hypotheses in §§2.4.44–2.4.48.

<a id="423-compact-self-adjoint-resolvents-and-their-eigenspaces"></a>

<a id="623-compact-self-adjoint-resolvents-and-their-eigenspaces"></a>

### 2.4.23. Compact self-adjoint resolvents and their eigenspaces

[↑ Back to table of contents](../../README.md#table-of-contents)

The Lean module **[`SpectralGeometry/InfiniteLocalResolventSpectrum.lean`](../../SpectralGeometry/InfiniteLocalResolventSpectrum.lean)** begins the P2 spectral stage by applying Mathlib's compact self-adjoint spectral results to the **bounded resolvent** of the interacting operator. Let `H=M_V+B` on the natural domain `D(V)`; assume the shifted inverse `R_a=(H-aI)⁻¹` is constructed as in §§2.4.20–2.4.21, and that the bounded correction `B` is symmetric.

The new module proves that `R_a` is self-adjoint as a continuous linear map, using the two inverse identities from §2.4.20 and symmetry on `D(V)`. Under the finite-sublevel hypothesis on `V`, `R_a` is also compact. Mathlib's compact-operator results then imply:

- **Finite eigenspace dimension:** for every nonzero real eigenvalue `μ` of `R_a`, its eigenspace is finite-dimensional.
- **Spectral totality:** the orthogonal complement of the supremum of all eigenspaces of `R_a` is zero. Equivalently, their linear span is dense in the real Hilbert space.
- **Local matching specialization:** if each matching permutation is involutive and the bounded perturbation `P` is symmetric, the corrected geometric resolvent is self-adjoint whenever the explicit Neumann condition is satisfied. The gap bounds of §2.4.21 provide sufficient conditions for its existence.

**Important distinction:** these are formalized properties of the **compact bounded resolvent**. Section 2.4.24 separately transfers nonzero resolvent eigenpairs to eigenpairs of the unbounded operator `H` via `λ=a+μ⁻¹`; §2.4.29 subsequently proves isolation of nonzero real spectral points of the compact resolvent. Section 2.4.30 also isolates genuine full-operator real eigenvalues and proves that only finitely many distinct eigenvalues occur in each bounded interval. The complete **real bounded-inverse spectrum** is subsequently characterized in §2.4.32. Later §§2.4.36–2.4.38 establish conditional multiplicity-aware ordering and qualitative divergence for the full real spectrum. A full complex-spectrum extension remains open. Sections 2.4.46–2.4.48 prove quantitative onsite comparison and sufficient full-spectrum inverse-square summability under their additional hypotheses.

<a id="424-eigenpair-correspondence-between-the-compact-resolvent-and-the-full-operator"></a>

<a id="624-eigenpair-correspondence-between-the-compact-resolvent-and-the-full-operator"></a>

### 2.4.24. Eigenpair correspondence between the compact resolvent and the full operator

[↑ Back to table of contents](../../README.md#table-of-contents)

The Lean module **[`SpectralGeometry/InfiniteLocalEigenpairCorrespondence.lean`](../../SpectralGeometry/InfiniteLocalEigenpairCorrespondence.lean)** connects the spectral statements about the **bounded** resolvent in §2.4.23 to genuine eigenvectors of the **unbounded** geometric operator on its natural domain. Let `R_a=(M_V+B-aI)⁻¹` denote the two-sided inverse constructed in §2.4.20, with its original norm-smallness and unit-gap hypotheses. For each **nonzero** real `μ` and state `f∈ℓ²(T)`, Lean proves the equivalence

```math
R_a f=\mu f\quad\Longleftrightarrow\quad
\exists\,\psi\in D(V):\ \psi=f,\quad
(M_V+B-aI)\psi=\mu^{-1}f.
```

In the forward direction, the domain witness is constructed explicitly from the resolvent applied to `μ⁻¹ f`. Consequently, every resolvent eigenvector with nonzero eigenvalue belongs to the natural domain. Conversely, the already formalized left-inverse identity recovers the bounded-resolvent eigenvector equation.

For the complete finite-color matching operator `H=M_V+L_w+εP+mI`, the corresponding Lean theorem gives

```math
R_a f=\mu f\quad\Longleftrightarrow\quad
\exists\,\psi\in D(V):\ \psi=f,\quad
H\psi=(a+\mu^{-1})f.
```

An additional formulation starts with an arbitrary real `λ≠a` and uses `μ=(λ-a)⁻¹`. For nonzero `f`, these are genuine eigenpairs. The correspondence itself is algebraic and does **not** require the bounded correction to be symmetric; the compact self-adjoint spectral conclusions of §2.4.23 still require their own properness and symmetry hypotheses.

**Scope:** the eigenpair correspondence at a fixed resolvent shift is now formalized. Subsequent §2.4.30 transfers resolvent isolation to the full operator's **real point spectrum**, including finiteness of distinct eigenvalues on bounded intervals. The subsequent §2.4.32 identifies the full **real bounded-inverse spectrum** of the unbounded operator. Conditional ordering with exact multiplicities and qualitative divergence are established in §§2.4.36–2.4.38. The complex-resolvent interface remains open (§5.2). Quantitative comparison and sufficient full-spectrum summability are proved under the additional hypotheses in §§2.4.44–2.4.48.

<a id="425-finite-multiplicity-and-orthogonality-of-full-local-eigenvectors"></a>

<a id="625-finite-multiplicity-and-orthogonality-of-full-local-eigenvectors"></a>

### 2.4.25. Finite multiplicity and orthogonality of full local eigenvectors

[↑ Back to table of contents](../../README.md#table-of-contents)

The Lean module **[`SpectralGeometry/InfiniteLocalFullEigenspaces.lean`](../../SpectralGeometry/InfiniteLocalFullEigenspaces.lean)** transfers the finite-dimensional eigenspace result of §2.4.23 from the compact bounded resolvent to the **unbounded full local operator**, using the eigenpair correspondence of §2.4.24. For a spectral parameter `a` where the inverse exists, each real eigenvalue `λ≠a` has a well-defined full eigenspace, realized by the resolvent eigenspace at `(λ-a)⁻¹`.

The module identifies membership in this submodule with the actual domain-restricted eigenvalue equation for `H=M_V+L_w+εP+mI` on `D(V)`. Assuming finite sublevel sets for the onsite potential and the existing resolvent smallness condition, it proves that **each such full eigenspace is finite-dimensional**. It also shows that `a` itself cannot be an eigenvalue, because the full shifted operator has a two-sided inverse. Thus the finite-multiplicity statement covers all real eigenvalues of `H`.

Under involutive matching permutations and symmetry of the bounded perturbation `P`, eigenvectors corresponding to **different real eigenvalues are orthogonal**. This orthogonality theorem is an operator-symmetry consequence and does not need the extra compactness hypotheses.

**Scope:** finite-dimensional eigenspaces and orthogonality alone do not imply isolation. Section 2.4.30 uses the additional compact-resolvent spectral isolation from §2.4.29 to establish isolation and bounded-interval finiteness of **genuine full-operator eigenvalues**. Section 2.4.32 later identifies the full **real bounded-inverse spectrum** with the point spectrum under explicit hypotheses, and §2.4.33 introduces unordered multiplicity tags. Conditional ordered enumeration with exact multiplicities is established in §§2.4.36–2.4.37 and divergence in §2.4.38. The complex-resolvent interface remains open (§5.2). Quantitative comparison and sufficient full-spectrum summability are proved under the additional hypotheses in §§2.4.44–2.4.48.

<a id="426-fredholm-spectral-exhaustion-for-the-nonzero-local-resolvent-spectrum"></a>

<a id="626-fredholm-spectral-exhaustion-for-the-nonzero-local-resolvent-spectrum"></a>

### 2.4.26. Fredholm spectral exhaustion for the nonzero local resolvent spectrum

[↑ Back to table of contents](../../README.md#table-of-contents)

The Lean module **[`SpectralGeometry/InfiniteLocalFredholmSpectralExhaustion.lean`](../../SpectralGeometry/InfiniteLocalFredholmSpectralExhaustion.lean)** makes a first rigorous spectral-exhaustion statement using Mathlib's **Fredholm alternative for compact operators**. Let `H=M_V+L_w+εP+mI` on its natural domain `D(V)`, and suppose the resolvent `R_a=(H-aI)⁻¹` exists and is compact under the already formalized onsite-gap, finite-sublevel and Neumann-smallness hypotheses.

For every real `μ≠0`, the module proves the following equivalence, where the spectrum on the left is the standard **bounded-operator spectrum in Mathlib**:

```math
\mu\in\sigma(R_a)
\quad\Longleftrightarrow\quad
\exists\,\psi\in D(V)\setminus\{0\}:
H\psi=(a+\mu^{-1})\psi.
```

Equivalently, for a real parameter `λ≠a`, the transformed value `(λ-a)⁻¹` belongs to the resolvent spectrum **if and only if** `λ` admits a nonzero eigenvector of the unbounded full local operator. The forward implication uses Fredholm's alternative; the reverse implication uses the two-sided inverse and the eigenpair correspondence from §2.4.24. **No symmetry hypothesis is needed** for this compact-operator spectral-point/eigenpair equivalence.

**Precise scope:** the proof exhausts the **nonzero spectrum of the compact bounded resolvent**, not the full spectrum of the unbounded `LinearPMap` by a separate spectral-mapping theorem. The special point `0` of the compact resolvent spectrum is deliberately excluded from this correspondence. Section 2.4.29 subsequently proves that the nonzero real spectral points of the compact resolvent are isolated and that zero is their only possible accumulation point. Section 2.4.30 further isolates the actual full-operator real eigenvalues and rules out finite accumulation. Section 2.4.32 subsequently characterizes the complete **real bounded-inverse spectrum** on the natural domain. Conditional ordered enumeration with exact multiplicities is established in §§2.4.36–2.4.37 and divergence in §2.4.38. The complex-resolvent interface remains open (§5.2). Quantitative comparison and sufficient full-spectrum summability are proved under the additional hypotheses in §§2.4.44–2.4.48.

<a id="427-completeness-of-genuine-eigenvectors-of-the-full-infinite-local-operator"></a>

<a id="627-completeness-of-genuine-eigenvectors-of-the-full-infinite-local-operator"></a>

### 2.4.27. Completeness of genuine eigenvectors of the full infinite local operator

[↑ Back to table of contents](../../README.md#table-of-contents)

The Lean module **[`SpectralGeometry/InfiniteLocalFullEigenvectorsComplete.lean`](../../SpectralGeometry/InfiniteLocalFullEigenvectorsComplete.lean)** proves the strong **eigenvector completeness** consequence of compact self-adjoint resolvent for the *unbounded full matching-family operator* `H=M_V+L_w+εP+mI` on its unchanged natural domain `D(V)`.

First, the resolvent `R_a=(H-aI)⁻¹` has **trivial kernel**, because its constructed natural-domain solution satisfies the explicit right-inverse equation (§2.4.20). Thus its zero eigenspace is the zero subspace, and the complete compact self-adjoint spectral theorem from §2.4.23 implies that the eigenspaces of `R_a` with **nonzero** real eigenvalues alone span a dense subspace of `ℓ²(T)`.

Second, by the eigenpair correspondence of §2.4.24, every nonzero resolvent eigenvalue `μ` gives a real full-operator eigenvalue `λ=a+μ⁻¹` and exactly the same eigenspace, now interpreted as natural-domain eigenvectors. Lean proves that the orthogonal complement of the supremum of these **actual full local eigenspaces**, indexed by real `λ≠a`, is `⊥`. Equivalently, the linear span of all such full-operator eigenvectors is dense in the Hilbert space.

This result requires the existing compactness conditions (onsite finite sublevels, the unit gap and the Neumann smallness condition), involutive matchings and symmetry of the bounded perturbation. It is stronger than merely stating that the resolvent has complete eigenvectors; it directly packages the genuine unbounded operator's natural-domain eigenvectors as a total family.

**Scope:** the complete eigenvector family need not yet be enumerated or ordered. Dense eigenvector span alone does **not** establish that finite full-operator eigenvalues are isolated, that there are no finite spectral accumulation points, or any spectral growth or inverse-square summability estimate. Section 2.4.30 subsequently establishes isolation and no finite accumulation for genuine real eigenvalues. Conditional ordering with exact multiplicities and qualitative divergence are established in §§2.4.36–2.4.38. Quantitative comparison and sufficient full-spectrum inverse-square summability are proved under the additional hypotheses in §§2.4.44–2.4.48.

<a id="428-a-resolvent-norm-exclusion-zone-for-full-operator-eigenvalues"></a>

<a id="628-a-resolvent-norm-exclusion-zone-for-full-operator-eigenvalues"></a>

### 2.4.28. A resolvent-norm exclusion zone for full-operator eigenvalues

[↑ Back to table of contents](../../README.md#table-of-contents)

The Lean module **[`SpectralGeometry/InfiniteLocalResolventNormGap.lean`](../../SpectralGeometry/InfiniteLocalResolventNormGap.lean)** adds a quantitative consequence of the Fredholm spectral correspondence from §2.4.26. Fix a real shift `a` for which the full matching-family operator `H` has a bounded compact resolvent `R_a=(H-aI)⁻¹`, under the same onsite gap, finite-sublevel and Neumann-smallness assumptions as before.

If a nonzero state in the natural domain is a full-operator eigenvector at a real eigenvalue `λ≠a`, the reciprocal `(λ-a)⁻¹` belongs to the spectrum of the bounded resolvent (§2.4.26). Mathlib's norm bound on the spectrum therefore gives

```math
\left|\frac{1}{\lambda-a}\right|\le\|R_a\|\,\|I\|.
```

The module also formalizes the contrapositive: whenever `λ≠a` and `|(λ-a)⁻¹|>‖R_a‖‖I‖`, every natural-domain solution of `Hψ=λψ` is zero. Here `I` is the identity operator on `ℓ²(T)`. Its norm is one on a nonzero Hilbert space; the Lean statement retains the factor `‖I‖` to avoid requiring a nontrivial-space instance when the tile type can be empty. This excludes genuine eigenvalues from a quantitative neighborhood of the **chosen resolvent shift**. It does not require the symmetry assumptions used for self-adjoint spectral completeness.

**Precise scope:** the result isolates the selected resolvent shift from point eigenvalues with an explicit norm test. It does **not** prove that each full-operator eigenvalue is isolated from other eigenvalues, that the entire unbounded spectrum is exhausted by eigenvalues, that the spectrum can be ordered, or that inverse-square summability holds. Section 2.4.30 subsequently establishes isolation and bounded-interval finiteness for genuine full-operator real eigenvalues, and §2.4.32 identifies the complete **real bounded-inverse spectrum**. Conditional ordered enumeration with exact multiplicities and qualitative divergence are established in §§2.4.36–2.4.38. The complex-resolvent interface remains open (§5.2); sufficient full-spectrum summability is proved separately in §2.4.48.

<a id="429-isolation-of-nonzero-points-in-the-compact-resolvent-spectrum"></a>

<a id="629-isolation-of-nonzero-points-in-the-compact-resolvent-spectrum"></a>

### 2.4.29. Isolation of nonzero points in the compact resolvent spectrum

[↑ Back to table of contents](../../README.md#table-of-contents)

The Lean module **[`SpectralGeometry/InfiniteLocalResolventSpectralIsolation.lean`](../../SpectralGeometry/InfiniteLocalResolventSpectralIsolation.lean)** establishes the P2 isolation result for the **bounded compact resolvent**. Assume the onsite gap, finite onsite sublevel sets, and Neumann-smallness condition already used for `R_a=(H-aI)⁻¹`. Assume also that the bounded correction is symmetric, making `R_a` self-adjoint.

The key intermediate result says that for each `δ>0` there are **only finitely many distinct real spectral values** satisfying `|μ|≥δ`:

```math
\#\{\mu\in\sigma_{\mathbb R}(R_a):|\mu|\ge\delta\}<\infty
\qquad(\delta>0).
```

The proof uses compactness: an infinite family of distinct eigenvalues bounded away from zero would produce infinitely many orthogonal unit eigenvectors, whose images under the compact operator remain uniformly separated, contradicting sequential compactness. Fredholm's alternative turns the eigenvalue statement into one about the full **real bounded-operator spectrum**.

Consequently, **every nonzero real spectral point is isolated**. More precisely, if `μ≠0` and `μ∈σ_ℝ(R_a)`, there exists `r>0` such that

```math
\nu\in\sigma_{\mathbb R}(R_a),\quad |\nu-\mu|<r
\quad\Longrightarrow\quad \nu=\mu.
```

In particular, **zero is the only possible accumulation point** of the real spectrum of the compact resolvent. The module does not require a nonempty tile type or an infinite-dimensional Hilbert space.

**Scope:** this finishes the bounded-resolvent isolation milestone. The following §2.4.30 transfers it via `λ=a+μ⁻¹` to **genuine real eigenvalues** of the unbounded operator. The subsequent §2.4.32 establishes real bounded-inverse spectral mapping on the natural domain; conditional ordering with exact multiplicities and qualitative divergence are established in §§2.4.36–2.4.38. The complex-resolvent interface remains open (§5.2); the quantitative observation, comparison and finite-sector response results are proved in §§2.4.41–2.4.48.

<a id="430-isolation-and-local-finiteness-of-genuine-full-operator-eigenvalues"></a>

<a id="630-isolation-and-local-finiteness-of-genuine-full-operator-eigenvalues"></a>

### 2.4.30. Isolation and local finiteness of genuine full-operator eigenvalues

[↑ Back to table of contents](../../README.md#table-of-contents)

The Lean module **[`SpectralGeometry/InfiniteLocalFullEigenvalueIsolation.lean`](../../SpectralGeometry/InfiniteLocalFullEigenvalueIsolation.lean)** transfers the compact-resolvent spectral results of §2.4.29 to the actual **real point spectrum** of the unbounded matching-family operator `H=M_V+L_w+εP+mI` on its unchanged natural domain `D(V)`.

Write `Eig(H)` for the set of real parameters `λ` for which there is a **nonzero** `ψ∈D(V)` with `Hψ=λψ`. Under the earlier unit onsite gap at `a`, finite onsite sublevel sets, Neumann smallness, involutive matchings, and symmetry of `P`, the module proves:

- **Pointwise isolation:** for each `λ∈Eig(H)`, there exists `r>0` such that every `ν∈Eig(H)` with `|ν−λ|<r` satisfies `ν=λ`. Unlike §2.4.28, this concerns *every* genuine eigenvalue, not just the selected shift.
- **Finiteness in bounded intervals:** for every `M≥0`, the set `{λ∈Eig(H) : |λ|≤M}` is finite. Thus distinct genuine real eigenvalues have **no finite accumulation point**, even at a real parameter that is not itself an eigenvalue.

The transfer uses the existing equivalence `λ∈Eig(H) ↔ (λ−a)⁻¹∈σ_ℝ(R_a)` for `λ≠a` (§2.4.26). The already-checked two-sided inverse excludes `a` as an eigenvalue (§2.4.25). Continuity and injectivity of `λ↦(λ−a)⁻¹` yield isolation, while bounded `|λ|` ensures the corresponding resolvent spectral parameters remain uniformly away from zero, so §2.4.29 gives finiteness.

**Precise scope:** these results by themselves identify properties of the **real point spectrum**; the subsequent §2.4.32 defines and characterizes the full **real bounded-inverse spectrum** on the same natural domain. Local finiteness counts **distinct eigenvalues**, not multiplicities. The next §2.4.31 proves countability and constructs a complete, possibly repeating listing of these real eigenvalues when nonempty. Ordered enumeration **with exact geometric multiplicities** and qualitative divergence are proved separately in §§2.4.36–2.4.38. Quantitative eigenvalue comparison and sufficient inverse-square summability are proved under the additional hypotheses in §§2.4.44–2.4.48.

<a id="431-countability-and-a-complete-unordered-listing-of-full-operator-eigenvalues"></a>

<a id="631-countability-and-a-complete-unordered-listing-of-full-operator-eigenvalues"></a>

### 2.4.31. Countability and a complete (unordered) listing of full-operator eigenvalues

[↑ Back to table of contents](../../README.md#table-of-contents)

The Lean module **[`SpectralGeometry/InfiniteLocalFullEigenvalueEnumeration.lean`](../../SpectralGeometry/InfiniteLocalFullEigenvalueEnumeration.lean)** builds on the bounded-interval finiteness theorem from §2.4.30. Under the same explicit compact self-adjoint resolvent hypotheses (onsite gap, finite onsite sublevel sets, Neumann-small correction, involutive matchings, and symmetric perturbation), the set `Eig(H)` of **genuine real eigenvalues of the full operator on `D(V)`** is **countable**:

```math
\operatorname{Eig}(H)=\bigcup_{n\in\mathbb N}
\{\lambda\in\operatorname{Eig}(H):|\lambda|\le n\},
\qquad
\#\{\lambda\in\operatorname{Eig}(H):|\lambda|\le n\}<\infty.
```

If `Eig(H)` is **nonempty**, Lean also constructs a sequence `e : ℕ → ℝ` whose range is **exactly** `Eig(H)`. This works whether the underlying tile type or the point spectrum is finite or infinite: **repetitions are allowed** in the sequence, so a finite nonempty point spectrum is handled correctly. No eigenvalue-existence assertion is made for arbitrary tile types; an empty point spectrum is countable but has no real-valued sequence with exactly that range.

**Scope:** this is a full *set-theoretic listing* of the real **point spectrum**, not a classification of the whole unbounded `LinearPMap` spectrum. The sequence is not asserted increasing or injective and **does not record eigenspace multiplicities**. The project has already proved finite-dimensional eigenspaces (§2.4.25). The following §2.4.32 formalizes the **full real bounded-inverse spectral mapping** on the natural domain; conditional ordering **with exact geometric multiplicities** and qualitative divergence are proved later in §§2.4.36–2.4.38, while the complex-spectrum extension remains open (§5.2). Quantitative eigenvalue growth and inverse-square summability do not follow from countability alone; §§2.4.44–2.4.48 supply the necessary variational bridge and sufficient growth/positivity hypotheses.

<a id="432-the-full-real-bounded-inverse-spectrum-on-the-natural-domain"></a>

<a id="632-the-full-real-bounded-inverse-spectrum-on-the-natural-domain"></a>

### 2.4.32. The full real bounded-inverse spectrum on the natural domain

[↑ Back to table of contents](../../README.md#table-of-contents)

The Lean module **[`SpectralGeometry/InfiniteLocalFullRealResolvent.lean`](../../SpectralGeometry/InfiniteLocalFullRealResolvent.lean)** goes beyond eigenpair correspondence (§2.4.26) and constructs actual bounded inverse operators for **arbitrary real spectral shifts** of `H=M_V+B` with the original domain `D(V)`. Here `B` is any bounded real-linear correction; the existing matching-family model is recovered by taking `B=L_w+εP+mI`.

Define a real *regular point* `b` by the existence of a bounded linear `Q_b : ℓ²(T) → ℓ²(T)` satisfying all three conditions: every `Q_b f` lies in `D(V)`, `(H-bI)Q_b f=f` for every input `f`, and `Q_b(H-bI)ψ=ψ` for every `ψ∈D(V)`. The **full real bounded-inverse spectrum** is the complement of this regular-point set. This is a definition based on two-sided bounded invertibility, **not a renaming of the eigenvalue set**.

Suppose a real shift `a` has the previously checked bounded inverse `R_a=(H-aI)⁻¹`, under the unit-gap and Neumann-smallness assumptions, and the onsite potential has finite sublevel sets so `R_a` is compact. On the natural domain Lean proves

```math
(H-bI)=(I-(b-a)R_a)(H-aI).
```

Whenever `I-(b-a)R_a` is invertible in the bounded-operator algebra, a new inverse exists:

```math
Q_b=R_a\,(I-(b-a)R_a)^{-1}.
```

It maps back into `D(V)` and satisfies **both** inverse identities. Compactness and Fredholm's alternative then establish, for `b≠a`, the precise equivalence

```math
b\in\sigma_{\mathrm{real}}(H)
\quad\Longleftrightarrow\quad
(b-a)^{-1}\in\sigma_{\mathbb R}(R_a).
```

The known shift `a` itself lies in the regular set. Unlike §2.4.26, the left-hand notion concerns **failure of a bounded inverse for the entire shifted unbounded operator**, including surjectivity and the original domain condition; it is not limited to a nonzero eigenpair test.

For the **actual matching-family operator** `H=M_V+L_w+εP+mI`, combining this mapping with the earlier compact-operator Fredholm theorem (§2.4.26) also proves **real spectral exhaustion**:

```math
b\in\sigma_{\mathrm{real}}(H)
\quad\Longleftrightarrow\quad
\exists\,\psi\in D(V)\setminus\{0\}:H\psi=b\psi.
```

This includes `b=a`, excluded from both sides by the previously checked inverse. The statement requires compactness of the shifted resolvent, but **not self-adjointness**: it rules out additional real bounded-inverse spectral points that are not eigenvalues under these hypotheses.

**Precise scope:** this is a complete **real bounded-inverse spectral mapping** theorem for the natural-domain operator, under the explicit compact-resolvent assumptions. The project has not yet formalized the analogous full **complex** spectrum or a Mathlib-native spectrum API for unbounded `LinearPMap` operators. Conditional ordering **with exact geometric multiplicities** and qualitative divergence are established later in §§2.4.36–2.4.38; §2.4.39 also proves a positive real spectral gap under explicit assumptions. Quantitative ordered-eigenvalue comparison and sufficient inverse-square summability are proved under the additional hypotheses in §§2.4.44–2.4.48.

<a id="433-countable-eigenvalue-enumeration-with-eigenspace-multiplicity-tags"></a>

<a id="633-countable-eigenvalue-enumeration-with-eigenspace-multiplicity-tags"></a>

### 2.4.33. Countable eigenvalue enumeration with eigenspace multiplicity tags

[↑ Back to table of contents](../../README.md#table-of-contents)

The Lean module **[`SpectralGeometry/InfiniteLocalFullEigenvalueMultiplicity.lean`](../../SpectralGeometry/InfiniteLocalFullEigenvalueMultiplicity.lean)** extends the unordered real point-spectrum listing in §2.4.31. It defines the **geometric multiplicity** `m(λ)` as the finite rank of the full eigenspace from §2.4.25 when `λ ≠ a`; the known regular resolvent shift `a` is assigned multiplicity zero. Finite dimensionality depends on the stated properness and compact-resolvent hypotheses.

The module then defines the **multiplicity-tagged real point spectrum** as pairs `(λ, k)` such that `λ` is a genuine eigenvalue and `k < m(λ)`. Under the existing symmetry and compactness assumptions it proves that this tagged set is **countable**, and, **if nonempty**, has a sequence with exactly that set as its range.

**Precise limit:** a range-exact sequence may repeat the same tag arbitrarily; it is **not** an injective or ordered enumeration. The next §2.4.34 proves the missing positive-multiplicity and exact-coverage statements. Multiplicity-aware global ordering is established separately in §2.4.37 and qualitative divergence in §2.4.38; quantitative onsite comparison and sufficient inverse-square summability for the full interacting operator are proved under the additional hypotheses in §§2.4.44–2.4.48.

<a id="434-positive-geometric-multiplicity-and-exact-tagged-spectrum-coverage"></a>

<a id="634-positive-geometric-multiplicity-and-exact-tagged-spectrum-coverage"></a>

### 2.4.34. Positive geometric multiplicity and exact tagged-spectrum coverage

[↑ Back to table of contents](../../README.md#table-of-contents)

The Lean module **[`SpectralGeometry/InfiniteLocalFullEigenvalueMultiplicityCoverage.lean`](../../SpectralGeometry/InfiniteLocalFullEigenvalueMultiplicityCoverage.lean)** resolves the next P2 milestone following §2.4.33, using the existing full-operator eigenspaces and compact-resolvent hypotheses (§§2.4.24–2.4.25).

For the full natural-domain matching-family operator `H = M_V + L_w + εP + mI` and the §2.4.33 multiplicity `m(λ)`, it proves the **equivalence**:

```math
\lambda\in\operatorname{Eig}(H)\quad\Longleftrightarrow\quad m(\lambda)>0.
```

The proof separately treats the known resolvent shift `a`, which is excluded from the point spectrum by the existing two-sided inverse and has multiplicity zero. For every `λ ≠ a`, the eigenspace membership theorem (§2.4.25) equates a genuine nonzero natural-domain eigenvector with a nonzero vector in the corresponding finite-dimensional submodule; the finite-dimensional `finrank` criterion then yields `m(λ)>0`. **No symmetry assumption is needed for this equivalence** beyond the explicit hypotheses needed to construct the compact resolvent and the finite-dimensional eigenspaces.

Writing `Tags(H) = {(λ,k) : λ ∈ Eig(H), k < m(λ)}`, the module additionally proves

```math
\lambda\in\operatorname{Eig}(H)
\quad\Longleftrightarrow\quad
\exists k\in\mathbb N:(\lambda,k)\in\operatorname{Tags}(H),
\qquad
\operatorname{fst}(\operatorname{Tags}(H))=\operatorname{Eig}(H).
```

These are **unconditional in spectrum nonemptiness**: they also hold when both sets are empty. Together with §2.4.33, the tagged set is countable under the stated symmetry and compactness hypotheses and covers every genuine real eigenvalue.

**Scope:** these theorems concern the real point spectrum and its finite geometric eigenspace dimensions. This module does **not itself** build an injective, increasing, multiplicity-aware eigenvalue sequence; §2.4.37 subsequently constructs one under explicit lower-bound and infinitude hypotheses, and §2.4.38 proves qualitative divergence. No result about the full complex unbounded spectrum, quantitative eigenvalue comparison, full-operator inverse-square summability or a concrete aperiodic tiling follows here.

<a id="435-completeness-indexed-by-the-full-real-bounded-inverse-spectrum"></a>

<a id="635-completeness-indexed-by-the-full-real-bounded-inverse-spectrum"></a>

### 2.4.35. Completeness indexed by the full real bounded-inverse spectrum

[↑ Back to table of contents](../../README.md#table-of-contents)

The Lean module **[`SpectralGeometry/InfiniteLocalFullRealSpectralCompleteness.lean`](../../SpectralGeometry/InfiniteLocalFullRealSpectralCompleteness.lean)** closes the **real self-adjoint completeness alternative** in the P2 spectral-notion/completeness milestone, combining the earlier eigenspace totality (§2.4.27), intrinsic real bounded-inverse spectrum (§2.4.32), and positive geometric multiplicity (§2.4.34).

With the previously defined complete real bounded-inverse spectrum `σ_real(H)` and geometric multiplicity `m(λ)`, it proves

```math
\lambda\in\sigma_{\mathrm{real}}(H)\quad\Longleftrightarrow\quad m(\lambda)>0,
\qquad
\sigma_{\mathrm{real}}(H)
=\operatorname{fst}(\operatorname{Tags}(H)).
```

These two exact spectral identities require the same onsite-gap, properness and resolvent-smallness hypotheses as the preceding real spectral-exhaustion and multiplicity results, but **not** self-adjointness.

For the full matching-family operator with an **additional symmetric bounded correction** (involutive matchings and a symmetric `P`), Mathlib's compact self-adjoint resolvent theorem also yields a **spectrally indexed completeness statement**. If `E_\lambda` denotes the genuine full eigenspace at `λ`, then

```math
\left(\bigvee_{\lambda\in\sigma_{\mathrm{real}}(H)}E_\lambda\right)^\perp
=\{0\}.
```

The Lean version explicitly excludes the designated resolvent shift `a` in its index type; the previously proved two-sided inverse shows `a\notin\sigma_{\mathrm{real}}(H)`, so **no real spectral point is discarded**. The proof removes regular parameters from the dense family of §2.4.27 by showing their full eigenspaces are trivial; it then transfers density to the family indexed solely by actual real spectral points. This is **density of the linear span**, not a claim that the algebraic span is closed.

**Limitations:** these are results for the **real** bounded-inverse spectrum of the actual natural-domain operator, not a formal complex spectral theorem or a naturally indexed eigenbasis. Conditional ordering with exact multiplicities is established in §§2.4.36–2.4.37 and qualitative divergence in §2.4.38. Sections 2.4.44–2.4.48 subsequently construct complete tagged eigenbases and prove quantitative comparison, finite-sector spectral response and sufficient full-spectrum inverse-square summability. The complex-resolvent interface for the analytic response program remains open in §5.2.

<a id="436-ordered-finite-spectral-windows-with-exact-multiplicity-tags"></a>

<a id="636-ordered-finite-spectral-windows-with-exact-multiplicity-tags"></a>

### 2.4.36. Ordered finite spectral windows with exact multiplicity tags

[↑ Back to table of contents](../../README.md#table-of-contents)

The Lean module **[`SpectralGeometry/InfiniteLocalFullOrderedMultiplicityWindows.lean`](../../SpectralGeometry/InfiniteLocalFullOrderedMultiplicityWindows.lean)** begins the P2 milestone of ordered enumeration by combining **local finiteness of distinct eigenvalues** (§2.4.30) with **finite geometric eigenspace dimensions and exact tag coverage** (§§2.4.33–2.4.34).

For any radius `M ≥ 0`, it proves that the set

```math
T_M=\{(\lambda,k):\lambda\in\operatorname{Eig}(H),\
|\lambda|\le M,\ 0\le k<m(\lambda)\}
```

is **finite** under the same explicit onsite gap, properness, resolvent-smallness, and symmetry hypotheses as the local-finiteness theorem. The finite-fiber argument itself needs no symmetry: it uses the finite number of distinct eigenvalues in the window and the finite rank of each eigenspace.

More strongly, Lean constructs a **finite list** whose members are **exactly** the tags in `T_M`, **without repetitions**, ordered by lexicographic order: first by increasing `λ`, then by increasing copy index `k` when eigenvalues coincide. This preserves exactly the admissible multiplicity labels of each included eigenvalue; arbitrary duplicate entries are excluded by the proof's `Nodup` condition.

A separate theorem handles an **entire finite real point spectrum**, yielding a globally sorted finite tagged list, including the empty-spectrum case. This is conditional on finiteness of the real point spectrum; it is not a claim that every infinite tiling has only finitely many eigenvalues.

**Precise limit:** the ordered lists are finite on each bounded window or on an already finite spectrum. The module does **not** yet construct a coherent, globally indexed `ℕ → ℝ` eigenvalue sequence for an **infinite** spectrum, prove that the global spectrum is bounded below, or establish `λₙ → +∞`. The global infinite-spectrum enumeration under explicit lower-bound and infinitude hypotheses is subsequently proved in §2.4.37, and qualitative divergence to `+∞` in §2.4.38. Quantitative onsite comparison and sufficient inverse-square summability are proved under the additional hypotheses in §§2.4.44–2.4.48; the complex-spectrum interface remains open (§5.2).

<a id="437-globally-ordered-infinite-spectrum-with-exact-geometric-multiplicities"></a>

<a id="637-globally-ordered-infinite-spectrum-with-exact-geometric-multiplicities"></a>

### 2.4.37. Globally ordered infinite spectrum with exact geometric multiplicities

[↑ Back to table of contents](../../README.md#table-of-contents)

The Lean module **[`SpectralGeometry/InfiniteLocalFullGlobalOrderedEnumeration.lean`](../../SpectralGeometry/InfiniteLocalFullGlobalOrderedEnumeration.lean)** completes the **global-infinite enumeration** subgoal of P2, extending the finite ordered windows of §2.4.36.

First, it proves a general order-theoretic lemma: **every infinite linear order in which every strict initial segment is finite has a strictly increasing, surjective sequence indexed by ℕ**. The argument assigns to each element its finite number of predecessors; these ranks form an infinite subset of ℕ, whose canonical increasing enumeration can be pulled back injectively and surjectively to the original order.

For the full interacting matching-family operator, assume the previous onsite-gap, finite onsite-sublevel, resolvent-smallness and symmetry hypotheses. In addition, explicitly assume **a real lower bound** `L` for every genuine eigenvalue and **infinitude of the multiplicity-tag set**. Under these hypotheses, each lexicographic initial segment of the tagged spectrum is finite: any preceding tag has eigenvalue in the bounded interval from `L` up to the selected eigenvalue, and §2.4.36 controls every bounded spectral window *including multiplicities*.

Lean then constructs a **globally strictly increasing sequence of tags**:

```math
t:\mathbb{N}\to\operatorname{Tags}(H),\qquad
t_0<_{\rm lex}t_1<_{\rm lex}\cdots,\qquad
\{t_n:n\in\mathbb N\}=\operatorname{Tags}(H).
```

Writing `λₙ=(t_n)_1` yields a **nondecreasing sequence of real full-operator eigenvalues**. More precisely, the formalized exact-multiplicity assertion ensures

```math
\exists!\,n\in\mathbb{N}:\ t_n=(\lambda,k)
\quad\Longleftrightarrow\quad
\lambda\in\operatorname{Eig}(H)\ \land\ 0\le k<m(\lambda).
```

Consequently each real eigenvalue occurs precisely as often as its **finite geometric eigenspace dimension**, rather than merely being included in an unordered set-theoretic range. This does not follow from countability alone; the key additional ingredients are local finiteness, lower boundedness, and infinitude.

**Precise scope:** the hypotheses of lower boundedness and infinite spectrum are explicit, not inferred for all possible geometric models. Empty and finite spectra are handled separately by §2.4.36. The theorem concerns the *real* full interacting point/bounded-inverse spectrum, not the unformalized complex spectrum. **Divergence `λₙ→+∞` is proved in §2.4.38; quantitative comparison with onsite levels and sufficient inverse-square summability are proved under the additional hypotheses in §§2.4.44–2.4.48.** Sections 2.4.68–2.4.70 verify the hypotheses for the octagonal vertex graph. A proof of its aperiodicity remains open (§5.5).

<a id="438-divergence-to--of-the-globally-ordered-full-real-spectrum"></a>

<a id="638-divergence-to--of-the-globally-ordered-full-real-spectrum"></a>

### 2.4.38. Divergence to +∞ of the globally ordered full real spectrum

[↑ Back to table of contents](../../README.md#table-of-contents)

The Lean module **[`SpectralGeometry/InfiniteLocalFullOrderedEigenvalueDivergence.lean`](../../SpectralGeometry/InfiniteLocalFullOrderedEigenvalueDivergence.lean)** completes the divergence milestone in P2 after the exact multiplicity-aware global enumeration of §2.4.37.

First, an abstract filter lemma proves that a real sequence `f : ℕ → ℝ` converges to `+∞` whenever, for every real `B`, only finitely many indices satisfy `f(n) < B`. The proof uses the equality of the cofinite filter and `atTop` on the natural numbers; monotonicity is not required by this standalone criterion.

For the **full interacting matching-family operator**, suppose the onsite gap, finite onsite-sublevel, resolvent-smallness, and symmetry assumptions of §§2.4.30–2.4.37 hold. Additionally, assume a **uniform real lower bound** on all genuine eigenvalues and take an **injective global enumeration of the exact multiplicity tags** from §2.4.37. For any threshold `B`, all indexed tags below `B` lie in a bounded window of radius `|L|+|B|`. Section 2.4.36 proves that this window contains finitely many tags, **counting geometric multiplicities**. Injectivity of the tag enumeration therefore gives a finite set of such indices.

Lean establishes the full limit in the filter formulation:

```math
\operatorname{Tendsto}(\lambda_n,\operatorname{atTop},\operatorname{atTop}),
\qquad \lambda_n=(t_n)_1,
```

equivalently, `λₙ → +∞`. It also proves an existence theorem combining a **strictly increasing, range-exact global enumeration of tags** with divergence of the projected real eigenvalues. With §2.4.37, each eigenvalue is represented **exactly as many times as its finite geometric eigenspace dimension**.

**Scope:** the assumptions that the tagged spectrum is infinite and the real eigenvalues are bounded below are explicit and are **not** established here for every geometric potential. A limit of `+∞` is a **qualitative** result: it does not imply a polynomial growth rate, a positive spectral gap, or `∑ₙ λₙ⁻² < ∞`. Sections 2.4.44–2.4.48 now prove sufficient quantitative comparison and summability conditions for the full operator. They also derive infinite tag sets from infinite site types in the proper symmetric setting. These conclusions concern the real spectrum. Section 2.4.70 constructs the ordered spectrum for the octagonal vertex graph.

<a id="439-variational-comparison-and-uniform-real-spectral-gap-for-the-full-operator"></a>

<a id="639-variational-comparison-and-uniform-real-spectral-gap-for-the-full-operator"></a>

### 2.4.39. Variational comparison and uniform real spectral gap for the full operator

[↑ Back to table of contents](../../README.md#table-of-contents)

The Lean module **[`SpectralGeometry/InfiniteLocalFullVariationalComparison.lean`](../../SpectralGeometry/InfiniteLocalFullVariationalComparison.lean)** begins the quantitative P2 comparison program using the actual **full interacting operator** `H = M_V + B`, where `B=L_w+\varepsilon P+mI` is bounded and the possibly unbounded multiplication operator `M_V` retains its natural domain `D(V)`.

**Quadratic-form comparison.** For every state `ψ ∈ D(V)`, the full quadratic energy differs from the onsite quadratic energy by at most

```math
\big|\langle\psi,H\psi\rangle-\langle\psi,M_V\psi\rangle\big|
\le \|B\|\,\|\psi\|^2.
```

In particular, `\langle\psi,M_V\psi\rangle-\|B\|\|\psi\|^2
\le\langle\psi,H\psi\rangle
\le\langle\psi,M_V\psi\rangle+\|B\|\|\psi\|^2`. This uses the **norm of the total correction**, not only the norm of `P`. It holds on the common domain **without** symmetry or positivity assumptions on `B`.

**Full real spectrum, not just point eigenvalues.** If `V(t)\ge c` for every tile, the onsite quadratic form is at least `c\|\psi\|^2`. Hence every genuine real eigenvalue of `H` satisfies `\lambda\ge c-\|B\|`. Under the previously verified compact-resolvent/real spectral-exhaustion hypotheses (§2.4.32), this bound extends to the **entire real bounded-inverse spectrum**, not only eigenvectors selected in advance. In particular, the sufficient condition `c>\|B\|` yields the **uniform positive real spectral gap** `\lambda\ge c-\|B\|>0`.

**Scope and subsequent use:** this module proves the variational **form inequality**. The multiplicity-aware min–max principle and its bridge to the §2.4.37 enumeration are now proved in §§2.4.44–2.4.45, yielding the index-wise comparison `\lambda_n(H)\ge\lambda_n(M_V)-\|B\|` in §2.4.46. Sufficient full-spectrum summability is derived in §2.4.48 with additional growth and positivity hypotheses. Section 2.4.70 applies the comparison to the octagonal graph. The complex-spectrum interface remains a separate goal (§5.2).

<a id="440-low-energy-coordinate-injection-and-eigenspace-multiplicity-counting"></a>

<a id="640-low-energy-coordinate-injection-and-eigenspace-multiplicity-counting"></a>

### 2.4.40. Low-energy coordinate injection and eigenspace multiplicity counting

[↑ Back to table of contents](../../README.md#table-of-contents)

The Lean module **[`SpectralGeometry/InfiniteLocalFullLowEnergyCounting.lean`](../../SpectralGeometry/InfiniteLocalFullLowEnergyCounting.lean)** advances the P2 min–max/counting program using the **full natural-domain interacting operator** `H=M_V+B` and the sharp variational estimate from §2.4.39.

For any real threshold `R` and any `ψ∈D(V)` that vanishes on every tile where `V(t)<R`, it proves the high-energy quadratic-form bound

```math
\langle\psi,H\psi\rangle\ge (R-\|B\|)\,\|\psi\|^2.
```

Consequently, every **nonzero** eigenvector of `H` with `\lambda<R-\|B\|` must have a **nonzero coordinate** on some tile of onsite energy `V(t)<R`. Under the properness hypothesis, all such tiles belong to the **finite onsite sector** `F_R=\{t:V(t)\le R\}`.

**Stronger eigenspace result:** for a fixed `\lambda<R-\|B\|` distinct from the regular resolvent shift `a`, restriction of vectors in its full finite-dimensional eigenspace `E_\lambda(H)` to the coordinates in `F_R` is an **injective linear map** into `\mathbb{R}^{F_R}`. Thus the geometric multiplicity satisfies

```math
m_H(\lambda)=\dim E_\lambda(H)\le \#\{t:V(t)\le R\}.
```

This last theorem controls the **dimension of a complete eigenspace** rather than only detecting one eigenvector. It holds without requiring a global indexed onsite-eigenvalue sequence or a new complex-spectrum construction.

**Scope and subsequent strengthening:** the inequality above applies to *one eigenspace at a time* and cannot simply be summed over distinct eigenvalues. Sections 2.4.41–2.4.43 now control the **direct sum of all low-energy eigenspaces** using symmetry, orthogonality and one dimension comparison with the finite onsite sector. Sections 2.4.44–2.4.48 prove the ordered-level comparison, finite-sector response and sufficient interacting inverse-square summability. These are separate source results; this section records the foundational single-eigenspace theorem. The explicit vertex-graph application is proved in §§2.4.68–2.4.72; global tiling coverage and aperiodicity remain open (§5.5).

<a id="441-simultaneous-spectral-subspaces-on-the-natural-domain"></a>

<a id="641-simultaneous-spectral-subspaces-on-the-natural-domain"></a>

### 2.4.41. Simultaneous spectral subspaces on the natural domain

[↑ Back to table of contents](../../README.md#table-of-contents)

[DomainSpectralSubspace.lean](../../SpectralGeometry/DomainSpectralSubspace.lean)
defines `domainEigenspace` as the actual kernel of $A-\lambda I$ inside a
specified domain $d$, and `domainLowSpectralSubspace` as the span of **all**
eigenspaces with level at most $E$. For a symmetric domain operator,
`domainLowSpectralSubspace_energy_le` proves
$\langle x,Ax\rangle\le E\|x\|^2$ on this entire span. The proof groups
vectors by distinct levels and uses orthogonality, including arbitrary
combinations of vectors from different eigenspaces. No compactness or
finite-dimensionality is assumed in this abstract lemma.

<a id="442-quantitative-finite-sector-observation-and-closedness"></a>

<a id="642-quantitative-finite-sector-observation-and-closedness"></a>

### 2.4.42. Quantitative finite-sector observation and closedness

[↑ Back to table of contents](../../README.md#table-of-contents)

[InfiniteLowEnergyObservation.lean](../../SpectralGeometry/InfiniteLowEnergyObservation.lean)
constructs the symmetric positive coordinate contraction `finiteSectorProjection`
and the natural-domain operator `onsitePlusBounded`.
For $V\ge v_0$, finite $F$ and $V(t)\ge R$ outside $F$, it proves
```math
\langle x,Hx\rangle\ge(R-\|B\|)\|x\|^2-(R-v_0)\|P_Fx\|^2.
```
`onsitePlusBounded_lowSpectral_observation` combines this with §2.4.41:
```math
\frac{R-\|B\|-E}{R-v_0}\|x\|^2\le\|P_Fx\|^2,\qquad R>v_0.
```
Symmetry of $B$ is required for the spectral-subspace step. If
$E<R-\|B\|$, restriction is injective and the module **derives** finite
dimensionality, the bound $\dim L_E\le\#F$, and closedness of its image in
the ambient Hilbert space. Thus taking the closed low-energy eigenvector span
adds no vectors and does not lose the natural-domain condition. Properness
supplies $F=F_R$; the reusable form argument only needs the displayed finite
sector hypothesis. It covers finite, empty and infinite site types.

<a id="443-total-low-energy-counting-with-the-original-multiplicities"></a>

<a id="643-total-low-energy-counting-with-the-original-multiplicities"></a>

### 2.4.43. Total low-energy counting with the original multiplicities

[↑ Back to table of contents](../../README.md#table-of-contents)

[InfiniteLowEnergyCounting.lean](../../SpectralGeometry/InfiniteLowEnergyCounting.lean)
injects the direct sum of any finite family of distinct low eigenspaces into
the common observed subspace. It bounds the **sum of their dimensions once**,
not by adding separate upper bounds from §2.4.40.

[InfiniteLocalFullSpectralObservation.lean](../../SpectralGeometry/InfiniteLocalFullSpectralObservation.lean)
identifies these domain eigenspaces with the existing resolvent eigenspaces.
`infiniteLocalMatching_full_total_lowEnergy_count` constructs a finite set
whose membership is exactly $\lambda\in\sigma_{\rm real}(H)$ and
$\lambda<R-\|B\|$, and proves
```math
\sum_{\lambda<R-\|B\|}m_H(\lambda)\le\#F_R.
```
The multiplicity is the original `infiniteLocalMatchingFullMultiplicity`.
This bridge assumes properness, the unit shifted onsite gap, the small
resolvent-correction bound, involutive matchings and symmetric $P$.
The shift is excluded using its proved resolvent property. The finite set may
be empty; no infinite enumeration is needed for this count.

<a id="444-complete-eigenbases-with-exact-multiplicity-tags"></a>

<a id="644-complete-eigenbases-with-exact-multiplicity-tags"></a>

### 2.4.44. Complete eigenbases with exact multiplicity tags

[↑ Back to table of contents](../../README.md#table-of-contents)

[DomainEigenbasis.lean](../../SpectralGeometry/DomainEigenbasis.lean) records a
complete Hilbert basis of genuine eigenvectors in the specified domain.
`hasSum_energy` derives the energy expansion from symmetry and Parseval
applied to $x$ and $Ax$, without postulating an unbounded-operator expansion.

[InfiniteLocalFullEigenbasis.lean](../../SpectralGeometry/InfiniteLocalFullEigenbasis.lean)
constructs such a basis from the existing complete finite-dimensional
resolvent eigenspaces. `infiniteLocalMatching_full_exists_tagEigenbasis`
uses exactly the original multiplicity tags, also for finite or empty spaces.
`infiniteLocalMatching_full_exists_domainEigenbasis` reindexes it along any
exact strictly increasing tag enumeration from §2.4.37. Repeated eigenvalues
therefore have exactly their original number of orthonormal slots.
`infiniteLocalMatching_full_tags_infinite` derives infinitude of the tag set
from an infinite site type and completeness; it does not infer infinitude
from compactness alone. All these matching results retain the explicit
resolvent, properness and symmetry hypotheses.

<a id="445-a-variational-characterization-of-the-ordered-levels"></a>

<a id="645-a-variational-characterization-of-the-ordered-levels"></a>

### 2.4.45. A variational characterization of the ordered levels

[↑ Back to table of contents](../../README.md#table-of-contents)

[OrderedVariationalPrinciple.lean](../../SpectralGeometry/OrderedVariationalPrinciple.lean)
proves `DomainEigenbasis.eigenvalue_le_iff_trial`: for a symmetric domain
operator with a complete eigenbasis and monotone levels,
$\lambda_n\le E$ exactly when there is an injective trial map
$\mathbb R^{n+1}\to d$ whose Rayleigh numerators are at most $E\|x\|^2$.
The first $n+1$ basis vectors give one direction; a dimension argument against
the first $n$ coordinates gives the other.

`ordered_eigenvalues_affine_le` transfers any common-domain form inequality
$\alpha A+\beta I\le K$, $\alpha\ge0$, to
$\alpha\lambda_n(A)+\beta\le\lambda_n(K)$. The zero-coefficient case is
included. `DomainEigenbasis.ordered_levels_unique` proves independence from
basis choices inside repeated eigenspaces. The infinite sequence interface
requires actual complete $\mathbb N$-indexed eigenbases; it makes no infinite
listing claim for finite or empty spaces.

<a id="446-ordered-onsite-comparison-and-finite-sector-response"></a>

<a id="646-ordered-onsite-comparison-and-finite-sector-response"></a>

### 2.4.46. Ordered onsite comparison and finite-sector response

[↑ Back to table of contents](../../README.md#table-of-contents)

[InfiniteOrderedSpectralControl.lean](../../SpectralGeometry/InfiniteOrderedSpectralControl.lean)
constructs the onsite eigenbasis from an explicit bijection $e:\mathbb N\simeq T$.
If $v_n=V(e(n))$ is monotone, `onsitePlusBounded_ordered_comparison` proves
```math
v_n-\|B\|\le\lambda_n(H)\le v_n+\|B\|.
```
`infiniteLocalMatching_full_ordered_comparison` applies this directly to the
existing exact matching-spectrum tag enumeration. The site bijection and its
onsite ordering are explicit inputs of this API. Section 2.4.57 now constructs
such a bijection from properness on infinite site types; this is a classical
existence proof, not an executable numerical sorting algorithm.
For a nonnegative interaction $L$ and signed correction $Q$, the lower bound
improves to $v_n-\|Q\|$; a wholly nonnegative correction gives $v_n$.

`finiteSector_ordered_response` proves
```math
\frac{R-\|B\|-E}{R-v_0}\,\tau
\le\lambda_n(H+\tau P_F)-\lambda_n(H)\le\tau
```
for $V\ge v_0$, $R>v_0$, finite $F$ with $V\ge R$ outside $F$,
$\lambda_n(H)\le E$ and $0\le\tau\le R-v_0$. It assumes symmetric $B$
and actual monotone complete eigenbases of both operators on the **same**
natural domain. Section 2.4.47 supplies their existence in the infinite proper
setting. For $E<R-\|B\|$ the lower response coefficient is positive.
The proof uses the affine comparison with $\alpha=1-\tau/(R-v_0)$,
including the endpoint $\alpha=0$. It never assumes simple eigenvalues,
differentiable eigenvalue branches or an absence of crossings.
Section 2.4.58 proves the stronger coefficient $(R-E)/(R-v_0)$ when the whole
bounded interaction is nonnegative, using its sharper sector form bound.

<a id="447-existence-and-operator-hypotheses-along-the-perturbation"></a>

<a id="647-existence-and-operator-hypotheses-along-the-perturbation"></a>

### 2.4.47. Existence and operator hypotheses along the perturbation

[↑ Back to table of contents](../../README.md#table-of-contents)

[InfiniteOrderedSpectralExistence.lean](../../SpectralGeometry/InfiniteOrderedSpectralExistence.lean)
embeds a generic bounded correction into the existing matching construction
with zero matching colors. `onsitePlusBoundedPMap_isSelfAdjoint` proves genuine
self-adjointness on the unchanged natural domain for symmetric $B$.

For an infinite site type, proper $V$ and a global onsite lower bound,
`onsitePlusBounded_exists_orderedEigenbasis` derives a complete monotone
infinite eigenbasis: it chooses a sufficiently negative compact-resolvent
shift, proves the spectral lower bound and uses §2.4.44 to establish infinite
tags before invoking §2.4.37. `finiteSector_exists_orderedEigenbasis` proves
existence for every real perturbation parameter. Boundedness, symmetry,
properness and the natural domain persist; positivity is an additional result
for nonnegative parameters in §2.4.48. Finite and empty cases are handled by
the tag-basis and observation/counting results, not by this infinite listing.

<a id="448-full-spectrum-summability-and-a-controlled-positive-family"></a>

<a id="648-full-spectrum-summability-and-a-controlled-positive-family"></a>

### 2.4.48. Full-spectrum summability and a controlled positive family

[↑ Back to table of contents](../../README.md#table-of-contents)

[InfiniteFullSpectralSummability.lean](../../SpectralGeometry/InfiniteFullSpectralSummability.lean)
proves that a bounded lower error preserves inverse-square summability for
levels tending to infinity. Properness gives divergence along an injective
site listing. Thus `onsitePlusBounded_ordered_positive_summable` transfers
onsite summability to the complete full spectrum under §2.4.46's explicit
ordered bijection and eigenbasis assumptions. A separate bound
$V\ge v_0>\|B\|$ gives the uniform positive gap $v_0-\|B\|$.

`onsitePlusBounded_powerGrowth_positive_summable` instantiates this with the
existing sufficient growth $V(k)\ge(k+1)^\alpha$, $\alpha>1/2$, on sites
indexed by $\mathbb N$; these original labels need not already be sorted.
Other onsite criteria, including §2.4.4, enter through the general transfer.
The gap assumption is not inferred from growth or compactness.
The additional positive-interaction package in §2.4.58 instead retains the
onsite gap $v_0>0$, without requiring $v_0>\|B\|$; it uses §2.4.57 to obtain
the sorted onsite bijection rather than accepting one as an input.

`finiteSector_preserves_gap_summability` preserves any supplied positive
baseline gap and inverse-square summability for every $\tau\ge0$.
`finiteSector_preserves_compact_shift` provides a compact shifted inverse for
every real $\tau$; the chosen shift may depend on $\tau$.
`finiteSector_controlled_summable_family` combines the existence theorem,
the sufficient baseline gap/summability criterion and the response bound on
the entire interval $0\le\tau\le R-v_0$. It does not assume the perturbed
eigenbases or perturbed summability as input.

`fullSpectrum_admissible_of_positive_summable` connects these full levels to
the existing canonical-product predicate. Sections 2.2.4 and 2.4.49 now supply
entire holomorphy and exact zero orders from that input. The indexed
finite-sector zero-response theorem is proved in §2.4.52. Section 2.4.55 now
preserves a positive gap and summability for symmetric bounded errors of
either sign whose norm is smaller than the supplied gap. Sections 2.4.71–2.4.72
prove summability and construct the full products for the octagonal graph.
Relative determinants and extensions beyond the stated error bound remain open.

<a id="449-full-spectral-products-with-exact-geometric-zero-multiplicities"></a>

<a id="649-full-spectral-products-with-exact-geometric-zero-multiplicities"></a>

### 2.4.49. Full spectral products with exact geometric zero multiplicities

[↑ Back to table of contents](../../README.md#table-of-contents)

[InfiniteFullSpectralProduct.lean](../../SpectralGeometry/InfiniteFullSpectralProduct.lean)
connects the analytic results of §2.2.4 to the existing full operator and its
original geometric multiplicities $m_H(r)$. The enumeration is exactly the
strictly increasing sequence of tags $(\lambda,k)$ from §2.4.37, with
$0\le k<m_H(\lambda)$. `infiniteLocalMatching_full_sequence_levelMultiplicity`
proves that the fiber over each real level has cardinality $m_H(r)$, including
zero outside the spectrum. This uses exact tag coverage and injectivity,
rather than an arbitrary repeating enumeration.

`infiniteLocalMatching_full_product_entire_exact_zeros` proves entire
holomorphy and
```math
D_H(s)=0\quad\Longleftrightarrow\quad
\exists\lambda\in\sigma_{\mathrm{real}}(H),\quad
s=c+d\lambda\ \text{or}\ s=c-d\lambda.
```
At each positive level, including levels outside the spectrum, it also proves
```math
\operatorname{ord}_{c\pm dr}D_H=m_H(r)\quad(r>0).
```
Its hypotheses retain the natural-domain operator, finite onsite sublevel
sets, a real shift $a$ with $V-a\ge1$, the Neumann bound
$\|B R_a^{\mathrm{on}}\|<1$, an exact infinite tag sequence, admissibility of
its positive levels and $d\ne0$. Admissibility follows from positive levels
and inverse-square summability. The analytic bridge itself needs no additional
symmetry assumption once these spectral data are supplied; the existing
self-adjoint existence theorems justify the sequence in the symmetric setting.

`infiniteLocalMatching_full_product_admissible_of_onsite` obtains the required
admissibility for this very tag sequence from involutive matching colors,
symmetric $P$, $V\ge v_0>\|B\|$, properness, an explicitly sorted site bijection
and onsite inverse-square summability. It constructs the domain eigenbasis via
§2.4.44 and reuses §2.4.48's transfer. Together these theorems instantiate the exact
zero result for the interacting spectrum without assuming its summability in
that application. The onsite growth criteria feed this general input.

The theorem concerns the full **real bounded-inverse spectrum** already
identified with genuine natural-domain eigenvalues. It is not a new complex
operator spectrum theorem. The supplied infinite sequence is justified by
§§2.4.37 and 2.4.47 under their lower-bound, symmetry and infinitude hypotheses;
finite/empty spectral cases remain separate. Repeated levels are allowed and
produce the exact original geometric multiplicity at each paired zero.
Normalization and symmetry use the same arbitrary fixed $c,d$ throughout a
family. The formal indexed zero-displacement estimate is now proved in §2.4.52;
the concrete geometric instantiation is proved in §2.4.72.


<a id="450-algebraic-identities-for-indexed-spectral-points"></a>

<a id="650-algebraic-identities-for-indexed-spectral-points"></a>

### 2.4.50. Algebraic identities for indexed spectral points

[↑ Back to table of contents](../../README.md#table-of-contents)

[IndexedSpectralPoints.lean](../../SpectralGeometry/IndexedSpectralPoints.lean)
defines the points $z_n^+ = c+d\lambda_n$ and $z_n^- = c-d\lambda_n$
for a real sequence, a fixed complex center $c$, and a fixed direction $d$.
The two subtraction lemmas give exactly
$
z_n^\pm(\tau)-z_n^\pm(0)
=\pm d\,(\lambda_n(H_\tau)-\lambda_n(H)),
$
with the real difference cast into the complex numbers. The norm lemmas first
give $|d|\,|\lambda_n(H_\tau)-\lambda_n(H)|$. Only after an ordered
nonnegative response is established does
`indexedSpectralPoints_norm_bounds` remove the real absolute value.
`indexedSpectralPoints_ne` proves that a positive lower response, a
strictly positive parameter and $d\ne0$ exclude stationary *indexed*
points. It does not claim disjoint zero sets at different parameters.

<a id="451-matching-the-variational-levels-to-exact-geometric-zero-orders"></a>

<a id="651-matching-the-variational-levels-to-exact-geometric-zero-orders"></a>

### 2.4.51. Matching the variational levels to exact geometric zero orders

[↑ Back to table of contents](../../README.md#table-of-contents)

[OrderedSpectralProductBridge.lean](../../SpectralGeometry/OrderedSpectralProductBridge.lean)
bridges the two distinct spectral APIs. The min-max and response results use
arbitrary monotone complete `DomainEigenbasis` sequences. In contrast, the
exact order theorem of §2.4.49 uses a strictly increasing enumeration of *all*
geometric multiplicity tags. `onsitePlusBounded_ordered_eq_exact_tag_levels`
constructs the latter explicitly using zero matching colors, a sufficiently
negative resolvent shift, infinite sites, properness, symmetry and the
existing lower-bound and tag-infinitude proofs. It then applies
`DomainEigenbasis.ordered_levels_unique` to identify the sequences
index by index. It does not assume that the existential ordered-basis
theorem itself supplies tag coverage.

`HasExactFullSpectralProduct` records entire differentiability, the exact
two-sided zero set given by the real spectrum of the actual operator, and
zero orders equal to the original full geometric multiplicities at every
positive level. Its witnessing shift and Neumann bound are allowed to depend
on the bounded correction.
`onsitePlusBounded_hasExactFullSpectralProduct` establishes this predicate
from the complete ordered basis, positivity and inverse-square summability,
using §2.4.49; `indexedSpectralPoints_product_zeros` identifies both indexed
points as actual zeros. Each operator receives its own multiplicity function;
no invariance of multiplicities under perturbation is asserted.

<a id="452-effective-finite-sector-displacement-of-full-product-zeros"></a>

<a id="652-effective-finite-sector-displacement-of-full-product-zeros"></a>

### 2.4.52. Effective finite-sector displacement of full-product zeros

[↑ Back to table of contents](../../README.md#table-of-contents)

[FiniteSectorZeroResponse.lean](../../SpectralGeometry/FiniteSectorZeroResponse.lean)
proves `finiteSector_fullProducts_indexedZeroResponse` for infinitely many
sites with a symmetric bounded correction, proper onsite potential,
an explicitly monotone onsite bijection, onsite inverse-square summability,
$V\ge v_0>\|B\|$, $v_0<R$, a finite set $F$ with $V\ge R$ outside it,
and $E<R-\|B\|$. For each $0\le\tau\le R-v_0$, it constructs a monotone
complete ordered sequence of the actual operator
$H_\tau=M_V+B+\tau P_F$ on the same natural domain. Both its product and the
baseline product have the exact real zero sets and geometric orders of their
respective operators. With the *same* fixed $c,d\in\mathbb C$, $d\ne0$, for
each index with $\lambda_n(H)\le E$ it proves
$
|d|\,\frac{R-\|B\|-E}{R-v_0}\,\tau
\le |z_n^\pm(\tau)-z_n^\pm(0)|\le |d|\,\tau.
$
The oriented complex differences and the four zero identities are included
in the conclusion. For $\tau>0$ each indexed point changes position relative
to its baseline index. The proof invokes the already verified
`finiteSector_controlled_summable_family` and gap/summability preservation,
not an assumed response estimate or a new condition
$v_0>\|B+\tau P_F\|$. Both interval endpoints are included. The theorem
does not assert that the energy window is nonempty, rule out zero collisions
between *different* indices and parameter values, or select a global
eigenvector family depending on $\tau$. The concrete Ammann–Beenker
full-product response is proved in §2.4.72 using the positive-interaction
framework of §§2.4.58–2.4.59, which preserves the onsite gap. Relative
determinants and certified finite-patch approximation remain open.
Small signed-error stability and separated zero-window
certificates are proved in §§2.4.53–2.4.56 under their additional norm and
boundary-margin hypotheses. They do not restrict the positive-response
interval already verified in this section.

<a id="453-ordered-windows-certified-by-neighboring-levels"></a>

<a id="653-ordered-windows-certified-by-neighboring-levels"></a>

### 2.4.53. Ordered windows certified by neighboring levels

[↑ Back to table of contents](../../README.md#table-of-contents)

[OrderedSpectralWindow.lean](../../SpectralGeometry/OrderedSpectralWindow.lean)
defines `OrderedGapCertificate q δ t k` using only the two inequalities
$q_{k-1}+\delta<t$ (when $k>0$) and $t+\delta<q_k$.
For monotone reference levels and an all-index bound
$|\mu_i-q_i|\le\delta$, `orderedGapCertificate_separates` proves that every
index below $k$ is strictly below $t$ and every remaining index is strictly
above it. Boundary exclusion is a conclusion, not an assumption about the
unknown perturbed levels.

`orderedWindow_indices_iff` combines two cuts to identify the complete
window index set with `Finset.Ico m n`. `orderedWindow_finite_card` proves
its finiteness and cardinality $n-m$. A cut before the first index and an
empty index block are included. No separation is required between the
levels inside the block.

<a id="454-counting-exact-analytic-orders-on-the-complex-line"></a>

<a id="654-counting-exact-analytic-orders-on-the-complex-line"></a>

### 2.4.54. Counting exact analytic orders on the complex line

[↑ Back to table of contents](../../README.md#table-of-contents)

[CanonicalProductClusterCount.lean](../../SpectralGeometry/CanonicalProductClusterCount.lean)
proves `canonicalProduct_cluster_order_sum`: the sum of analytic orders over
the distinct levels of a finite, level-saturated index set is its cardinality.
Saturation means every copy of an included level is present; it is derived
for the certified window, so repeated levels are not partially counted.
The proof reuses §2.2.4's exact order theorem and a finite fiber decomposition.

`canonicalProduct_certified_window` constructs `CertifiedCanonicalWindow`
from the reference cuts, the level-error bound, admissibility of the compared
sequence, $d\ne0$ and a positive lower window endpoint. It records the exact
indices, the complete zero set on each closed reflected segment, and the
order sum. `spectralWindowZeros` is the finite set of distinct complex roots.
The methods `mem_zeros_iff`, `complex_order_sum` and `boundary_ne_zero` prove
that these are all segment zeros, that their analytic orders sum to $n-m$,
and that both endpoints are zero-free for $a\le b$. Injectivity of the signed
affine coordinate is proved explicitly before changing the order sum from
real levels to complex points. Empty windows and repeated levels are covered.

<a id="455-small-symmetric-bounded-errors-ordered-levels-gap-and-summability"></a>

<a id="655-small-symmetric-bounded-errors-ordered-levels-gap-and-summability"></a>

### 2.4.55. Small symmetric bounded errors: ordered levels, gap and summability

[↑ Back to table of contents](../../README.md#table-of-contents)

[InfiniteBoundedSpectralStability.lean](../../SpectralGeometry/InfiniteBoundedSpectralStability.lean)
proves `onsitePlusBounded_ordered_perturbation_bound` for symmetric bounded
$B,K$ and actual complete monotone domain eigenbases of $M_V+B$ and
$M_V+B+K$ on the same natural domain:
```math
|\lambda_i(M_V+B+K)-\lambda_i(M_V+B)|\le\|K\|.
```
The proof derives a two-sided quadratic-form comparison and invokes the
existing variational theorem. It permits either sign and infinite rank of
$K$, and does not assume simple eigenvalues.

`positive_invSq_summable_of_small_error` shows that a supplied baseline gap
$q_i\ge\gamma$ and inverse-square summability persist under
$\mu_i\ge q_i-\delta$, $0\le\delta<\gamma$. The new gap is
$\gamma-\delta>0$. Its proof compares $\mu_i$ to
$((\gamma-\delta)/\gamma)q_i$; no separate growth or summability hypothesis
is imposed on the perturbed sequence.
`onsitePlusBounded_small_error_preserves_summability` applies this to the
actual operator error. This abstract lemma accepts any proved baseline gap;
§2.4.56 uses the sufficient gap $v_0-\|B\|$ from the existing onsite transfer.

<a id="456-full-spectral-zero-cluster-certificates-under-operator-error"></a>

<a id="656-full-spectral-zero-cluster-certificates-under-operator-error"></a>

### 2.4.56. Full spectral zero-cluster certificates under operator error

[↑ Back to table of contents](../../README.md#table-of-contents)

[InfiniteFullSpectralCluster.lean](../../SpectralGeometry/InfiniteFullSpectralCluster.lean)
proves `onsitePlusBounded_exists_certified_zero_clusters`. It assumes infinitely
many sites, symmetric bounded $B,K$, $V\ge v_0$, proper onsite sublevel sets,
a supplied sorted onsite bijection, onsite inverse-square summability,
$\|K\|\le\eta<v_0-\|B\|$, and fixed $c,d$ with $d\ne0$.

The theorem derives both complete ordered spectra, their lower gaps,
admissibility and `HasExactFullSpectralProduct` for their respective actual
operators. Existence and the original geometric multiplicity identification
come from §§2.4.47 and 2.4.51; the witnessing compact-resolvent shifts may differ.
It proves the all-index level error and the two signed zero-displacement
bounds $|d|\eta$. Each positive energy window with the two reference cut
certificates receives `CertifiedCanonicalWindow` for **both** products,
hence the same total geometric zero multiplicity on each signed segment.

The theorem does not assume the perturbed spectrum, its summability, the
level error or the zero count as input. The boundary margins are independent
finite inequalities to verify in an application. Multiplicities inside a
window may change; their total is conserved. This is an infinite-operator
certificate for a bounded common-domain discrepancy. It does not yet supply
an error estimate for a finite patch, a contour theorem for arbitrary
analytic approximants, or an instantiation for the proposed tiling.

<a id="457-sorted-onsite-enumeration-from-properness"></a>

<a id="657-sorted-onsite-enumeration-from-properness"></a>

### 2.4.57. Sorted onsite enumeration from properness

[↑ Back to table of contents](../../README.md#table-of-contents)

[InfiniteOnsiteOrderedEnumeration.lean](../../SpectralGeometry/InfiniteOnsiteOrderedEnumeration.lean)
proves `infiniteOnsite_exists_monotone_equiv`. If the site type is infinite
and every onsite sublevel $\{t:V(t)\le R\}$ is finite, then there exists a
bijection $e:\mathbb N\simeq T$ with $n\mapsto V(e(n))$ nondecreasing.
All sites at repeated energies are retained. No countability hypothesis,
injectivity of $V$, supplied enumeration or additional lower bound is needed
for this ordering theorem.

The proof orders sites lexicographically by their energies and a classical
injective cardinal-valued tie breaker. Every predecessor set lies in a finite
onsite sublevel, so the enumeration theorem of §2.4.37 applies. This supplies
the ordering input of the existing comparison and growth-transfer APIs.
It is a noncomputable existence construction; it does not yet provide a
numerical sorting procedure. The infinite-site hypothesis is explicit:
finite and empty spaces are not represented by repeating sites indefinitely.

<a id="458-positive-interaction-gaps-summability-and-sharper-spectral-response"></a>

<a id="658-positive-interaction-gaps-summability-and-sharper-spectral-response"></a>

### 2.4.58. Positive-interaction gaps, summability and sharper spectral response

[↑ Back to table of contents](../../README.md#table-of-contents)

[InfinitePositiveSpectralControl.lean](../../SpectralGeometry/InfinitePositiveSpectralControl.lean)
proves `onsitePlusNonneg_ordered_positive_summable`. Assume symmetric bounded
$B$ with $\langle x,Bx\rangle\ge0$, $V\ge v_0>0$, finite onsite sublevels,
onsite inverse-square summability and infinitely many sites. For an actual
monotone complete eigenbasis of $H=M_V+B$ on $D(V)$, it proves
```math
\lambda_n(H)\ge v_0>0,
\qquad \sum_n\lambda_n(H)^{-2}<\infty.
```
The sorted onsite bijection comes from §2.4.57, and the existing positive
comparison $\lambda_n(H)\ge V(e(n))$ gives a termwise inverse-square bound.
The eigenbasis is supplied by §2.4.47. No smallness condition on $\|B\|$ is
required. `infiniteLocalMatching_exists_positive_summable_spectrum` derives
the complete ordered spectrum, gap and summability for the existing finite
family of involutive matchings with nonnegative weights. Its weights need
not be small; this corollary does not construct a named tiling.

`onsitePlusNonneg_sector_form_bound` proves
```math
H\ge R I-(R-v_0)P_F
```
on the natural domain when $V\ge R$ outside the finite set $F$.
`finiteSector_ordered_response_of_form_bound` first treats a general proved
sector inequality $H\ge A I-DP_F$, $D>0$. The resulting
`finiteSector_ordered_response_of_nonneg` gives
```math
\frac{R-E}{R-v_0}\,\tau
\le\lambda_n(H+\tau P_F)-\lambda_n(H)\le\tau,
\quad \lambda_n(H)\le E,\quad 0\le\tau\le R-v_0.
```
Here $R>v_0$, and the lower coefficient is positive for $E<R$.
The proof uses the same domain-aware variational principle as §2.4.46,
including multiplicities, crossings and both parameter endpoints.

`finiteSector_nonneg_controlled_summable_family` constructs the perturbed
ordered spectra for every $\tau\ge0$, preserves the gap $v_0$ and
inverse-square summability, and proves monotonicity of every ordered level.
The displayed quantitative response is restricted to $\tau\le R-v_0$.
Self-adjointness and compact shifted inverses follow from the existing
properness and symmetry theorems on the unchanged natural domain; the shift
may depend on $\tau$. No perturbed eigenbasis or perturbed summability is
assumed. This is an infinite-sequence result and does not assert that any
level lies in the selected low-energy window.

<a id="459-sharpened-full-product-zero-response-for-positive-interactions"></a>

<a id="659-sharpened-full-product-zero-response-for-positive-interactions"></a>

### 2.4.59. Sharpened full-product zero response for positive interactions

[↑ Back to table of contents](../../README.md#table-of-contents)

[PositiveFiniteSectorZeroResponse.lean](../../SpectralGeometry/PositiveFiniteSectorZeroResponse.lean)
proves `finiteSector_nonneg_fullProducts_indexedZeroResponse`. Under §2.4.58's
positive-interaction, properness and onsite summability hypotheses, it
constructs both ordered spectra and `HasExactFullSpectralProduct` for the
actual original and perturbed operators. Fixed $c,d$ with $d\ne0$ give
```math
|d|\frac{R-E}{R-v_0}\,\tau
\le |z_n^\pm(\tau)-z_n^\pm(0)|\le |d|\tau,
\quad \lambda_n(H)\le E<R,\quad 0\le\tau\le R-v_0.
```
The theorem also proves that these points are zeros of their respective
products, the oriented difference identities, and movement of each selected
indexed zero for $\tau>0$. Exact analytic orders are the geometric
multiplicities of each product's own operator. A supplied onsite ordering,
simple eigenvalues and $v_0>\|B\|$ are not hypotheses of this application.

For $v_0=1$, $R=5$, $E=3$, the coefficient is $1/2$. Sections 2.4.68–2.4.70
now construct the centered octagonal vertex set, matching interaction and
finite sector, and prove $\lambda_8(H)\le3$ from nine distinct central sites.
Sections 2.4.71–2.4.72 now prove its inverse-square summability and exact
full-product application, with a nonempty nine-level window. The abstract theorem itself does not assume or prove window
nonemptiness, and does not exclude common zero locations arising from
different indices at different parameters. Relative products and certified
finite-patch approximation remain separate obligations.

<a id="460-local-zero-certificates-from-scalar-boundary-error"></a>

<a id="660-local-zero-certificates-from-scalar-boundary-error"></a>

### 2.4.60. Local zero certificates from scalar boundary error

[↑ Back to table of contents](../../README.md#table-of-contents)

[AnalyticZeroLocalization.lean](../../SpectralGeometry/AnalyticZeroLocalization.lean)
defines `LocalAnalyticZeroControl f a m ρ C`. It records $m>0$,
$\rho,C>0$, analyticity on a neighborhood of the closed disk, exact order
$\operatorname{ord}_a f=m$, and
$C|z-a|^m\le|f(z)|$ throughout that disk.
`exists_localAnalyticZeroControl` derives these data from analyticity at
$a$ and finite positive zero order. It extracts the nonvanishing analytic
cofactor and uses continuity to obtain its positive lower bound. Thus
existence of the constants is proved, although their numerical values
remain to be certified in an application.

`LocalAnalyticZeroControl.zero_iff` proves that the reference disk isolates
the distinct zero $a$. `analytic_error_le_on_closedBall` extends a uniform
boundary error to the closed disk by the maximum modulus principle.
`LocalAnalyticZeroControl.approximation` assumes an approximant analytic
near the closed disk, a boundary error at most $\varepsilon\ge0$ and
$2\varepsilon<C\rho^m$. It proves existence of an interior zero, exclusion
of boundary zeros, and
```math
g(z)=0,\quad |z-a|\le\rho
\quad\Longrightarrow\quad |z-a|^m\le\varepsilon/C.
```
The existence proof applies the maximum principle to the inverse under a
contradictory zero-free hypothesis. `zero_distance_le` writes the bound as
$(\varepsilon/C)^{1/m}$; `approximation_ne_zero_of_norm_gt` gives the
complementary zero-exclusion test wherever the reference modulus exceeds
the certified error. These statements do not count the approximating
zeros, assume that they are simple, or keep them on a real affine line.
Section 2.4.64 adds exact counting under the weaker smallness condition
$\varepsilon<C\rho^m$, without changing these earlier statements.

<a id="461-explicit-inverse-square-tail-errors-for-canonical-products"></a>

<a id="661-explicit-inverse-square-tail-errors-for-canonical-products"></a>

### 2.4.61. Explicit inverse-square tail errors for canonical products

[↑ Back to table of contents](../../README.md#table-of-contents)

[CanonicalProductApproximation.lean](../../SpectralGeometry/CanonicalProductApproximation.lean)
defines `canonicalPartialProduct` and `canonicalProductApproximationError`.
For positive $q_n$, summable inverse squares, a finite cutoff $N$, and a
squared affine-coordinate bound $A$, `canonicalProduct_partial_error_le`
proves the uniform estimate of §2.2.6:
```math
|D_q(z)-P_N(z)|\le E_N(A),\qquad
E_N(A)=e^{AS}(e^{AT_N}-1),\quad
S=\sum_nq_n^{-2},\quad T_N=\sum_{k\ge0}q_{k+N}^{-2}.
```
`tprod_one_add_truncation_error` first proves the underlying estimate for
any complex product with a summable norm majorant. It splits the initial
product from its tail and passes finite exponential bounds to the limit.
It never divides by the initial product, so the bound includes its zeros
and the empty product at $N=0$.

`canonicalProductApproximationError_tendsto_zero` proves $E_N(A)\to0$ for
fixed $A$. `canonicalProductApproximationError_le_of_bounds` replaces
$S,T_N$ by independently verified upper bounds, giving an error budget
with no infinite sums in its conclusion.
`canonicalProduct_approximation_error_add` adds a certified error $\eta$
between an arbitrary approximant and $P_N$. A computable convergence rate
still requires a computable tail bound. No finite-volume spectrum is
identified with this truncation of the fixed full sequence. Section 2.4.66
adds the numerical bounds $S\le2$, $T_N\le1/N$ and $E_N(A)\le324/N$
under the stated linear growth and coordinate restrictions.

<a id="462-scalar-approximation-at-full-spectral-zeros"></a>

<a id="662-scalar-approximation-at-full-spectral-zeros"></a>

### 2.4.62. Scalar approximation at full spectral zeros

[↑ Back to table of contents](../../README.md#table-of-contents)

[FullSpectralZeroLocalization.lean](../../SpectralGeometry/FullSpectralZeroLocalization.lean)
connects the preceding certificates to the existing exact divisor.
`canonicalProduct_exists_local_zero_control` obtains local control at
each signed indexed zero, with exponent `levelMultiplicity q (q i)`.
`HasExactFullSpectralProduct.local_zero_controls` instead states that
exponent directly as the actual operator's geometric multiplicity, using
the compact-resolvent witness already belonging to that full product.
The order is not supplied independently of the spectral divisor.

`LocalAnalyticZeroControl.canonical_approximation` combines the local
certificate with §2.4.61's tail error and an independently bounded analytic
approximation to the finite product. For a disk about $a$, it proves the
affine-coordinate bound
```math
A=\left(\frac{|a-c|+\rho}{|d|}\right)^2
```
and uses $\varepsilon=E_N(A)+\eta$ in the condition
$2\varepsilon<C\rho^m$. Its conclusion includes an interior zero, the
power location bound for every zero in the disk, and a zero-free boundary.

`onsitePlusNonneg_exists_scalar_zero_control` constructs the required
ordered full spectrum, complete natural-domain eigenbasis, positivity,
inverse-square summability, exact full product and local zero controls.
It assumes infinitely many sites, symmetric nonnegative bounded $B$,
$V\ge v_0>0$, proper onsite sublevels, onsite inverse-square summability,
and fixed $c,d$ with $d\ne0$. It reuses §§2.4.47, 2.4.51 and 2.4.58, including
their self-adjointness and compact-resolvent construction on $D(V)$.
No smallness of $\|B\|$, simple eigenvalues or supplied onsite ordering
is required. Finite and empty spectra are not padded into an infinite
sequence; the local analytic lemmas themselves do not require an
infinite-dimensional operator.

The arbitrary approximant need not be a spectral product, share the
paired symmetry, or have its zeros on the prescribed line. The theorem
certifies persistence and local location, not equality of total zero
multiplicity, an index matching, or a finite-patch error. Section 2.4.65 adds
the exact disk count using the same local controls and tail budget.
Section 2.4.67 supplies numerical cofactor and tail bounds for a worked
linear onsite model. For the explicit octagonal graph, §2.4.72 proves the
full-product indexed zero response. A model-specific local approximation
certificate with numerical cofactor/radius bounds and a truncation cutoff
remains to be supplied (§5.5).

<a id="463-finite-disk-zero-counts-and-the-argument-principle"></a>

<a id="663-finite-disk-zero-counts-and-the-argument-principle"></a>

### 2.4.63. Finite disk zero counts and the argument principle

[↑ Back to table of contents](../../README.md#table-of-contents)

[AnalyticDiskZeroCount.lean](../../SpectralGeometry/AnalyticDiskZeroCount.lean)
defines `analyticDiskZeroSet` as the finite support of the divisor on a
closed disk and `analyticDiskZeroCount` as the sum of its natural-valued
orders. The interpretation requires $R>0$, analyticity on a neighborhood
of $\overline B(c,R)$ and a zero-free boundary. Under these hypotheses,
`analyticOrderAt_ne_top_on_disk` excludes infinite analytic orders,
`analyticDisk_divisor_order` identifies every divisor entry with the
actual analytic order, and `mem_analyticDiskZeroSet_iff` identifies the
finite support with **all** interior zeros. Thus no infinite-order point
or boundary zero is silently discarded by the total definition.

`analytic_disk_factorization` extracts all these zeros with their orders
and an analytic cofactor that is nonzero on the closed disk. Equality holds
as an analytic germ at every point of the disk, including its boundary.
`analytic_disk_argument_principle` then proves
```math
\oint_{|z-c|=R}\frac{f'(z)}{f(z)}\,dz
 = 2\pi i\,N_f(c,R),
\qquad N_f(c,R)=\sum_{z\in B(c,R):f(z)=0}\operatorname{ord}_z f.
```
The proof integrates the finite sum of pole terms from the factorization;
the nonvanishing cofactor contributes zero by Cauchy's theorem. The circle
has its usual positive orientation. The disk may contain no zeros, one
multiple zero, or several zeros. The zero function and radius-zero disks
are excluded by the explicit hypotheses; arbitrary contours and a
meromorphic zeros-minus-poles formula are not claimed.

<a id="464-rouché-conservation-and-exact-local-multiplicity"></a>

<a id="664-rouché-conservation-and-exact-local-multiplicity"></a>

### 2.4.64. Rouché conservation and exact local multiplicity

[↑ Back to table of contents](../../README.md#table-of-contents)

[AnalyticRouche.lean](../../SpectralGeometry/AnalyticRouche.lean) proves
`analytic_disk_rouche`: for $R>0$ and $f,g$ analytic near the closed disk,
```math
|g(z)-f(z)|<|f(z)|\quad (|z-c|=R)
\quad\Longrightarrow\quad N_g(c,R)=N_f(c,R).
```
`rouche_boundary_nonzero` proves the two boundary zero exclusions. On the
boundary $g/f$ lies in the open unit disk about $1$, so its principal
logarithm is defined analytically there. Integrating its derivative proves
`rouche_logDeriv_integral_eq`; §2.4.63 converts that equality into the exact
natural-valued counts. No homotopy invariant, zero-count equality or
simple-root condition is supplied as an assumption.

`LocalAnalyticZeroControl.zero_count` identifies the reference count with
$m$. `LocalAnalyticZeroControl.approximation_zero_count` combines this with
a uniform boundary error $\le\varepsilon<C\rho^m$ and proves
simultaneously: count $m$, a zero-free boundary, and
$|z-a|^m\le\varepsilon/C$ for every approximating zero in the closed disk.
The distance estimate of §2.4.60 remains available. The reference order
satisfies $m>0$; the general disk theorem also handles empty zero sets.
Approximating zeros may split, have different individual orders, and
leave the prescribed affine line. Conservation concerns their total order.

<a id="465-exact-approximation-counts-at-full-spectral-zeros"></a>

<a id="665-exact-approximation-counts-at-full-spectral-zeros"></a>

### 2.4.65. Exact approximation counts at full spectral zeros

[↑ Back to table of contents](../../README.md#table-of-contents)

[FullSpectralZeroCounts.lean](../../SpectralGeometry/FullSpectralZeroCounts.lean)
reuses the local controls of §2.4.62 and the explicit tail of §2.4.61.
`LocalAnalyticZeroControl.canonical_approximation_zero_count` proves the
exact count, boundary exclusion and the power bound from
```math
\sup_{|z-a|=\rho}|g(z)-P_N(z)|\le\eta,
\qquad E_N(A)+\eta<C\rho^m,
\qquad A=\left(\frac{|a-c|+\rho}{|d|}\right)^2.
```
It requires positive $q_n$, summable inverse squares, the local control,
and analyticity of $g$ near the closed disk. The approximant need not be
another spectral product. `eventually_partial_zero_count` proves that
all sufficiently long partial products have count $m$ and a zero-free
boundary; this general theorem's threshold index is existential.
Section 2.4.67 supplies a sufficient numerical cutoff for the linear onsite
example, using §2.4.66's additional growth and lower-bound estimates.

`canonicalProduct_exists_local_counting_control` constructs these local
controls at each signed indexed zero of an admissible product with
$d\ne0$, with count `levelMultiplicity q (q i)`.
`HasExactFullSpectralProduct.local_counting_controls` identifies the count
directly with the **original operator's geometric eigenspace dimension**,
using the same compact-resolvent witness as the exact-product interface.
Its spectral hypotheses are inherited from §§2.4.49, 2.4.51 and 2.4.62; the
positive-interaction construction in §2.4.62 supplies an instance on the
natural domain with an infinite ordered spectrum. No new operator gap,
self-adjointness, summability or enumeration assumption is hidden in the
analytic comparison. Finite/empty analytic zero sets are handled by §2.4.64;
no finite spectrum is padded into the infinite spectral construction.

These results supply the disk-counting step of §5.4. Sections 2.4.66–2.4.67
provide numerical data for a worked onsite example. Cofactor/radius
certificates for interacting geometric models and finite-patch
operator/resolvent errors remain to be supplied. Counting on noncircular
contours is outside this interface. The concrete full-product response is documented in §2.4.72.

<a id="466-numerical-tail-rates-and-finite-factor-lower-certificates"></a>

<a id="666-numerical-tail-rates-and-finite-factor-lower-certificates"></a>

### 2.4.66. Numerical tail rates and finite-factor lower certificates

[↑ Back to table of contents](../../README.md#table-of-contents)

[CanonicalProductNumericalBounds.lean](../../SpectralGeometry/CanonicalProductNumericalBounds.lean)
proves, from the explicit lower growth bound $q_n\ge n+1$,
```math
S=\sum_{n\ge0}q_n^{-2}\le2,\qquad
T_N=\sum_{k\ge0}q_{k+N}^{-2}\le\frac1N\quad(N\ge1).
```
`invSq_tail_le_of_linear_growth` uses a telescoping reciprocal comparison
for finite partial sums and passes to the summable limit.
`invSq_sum_le_two_of_linear_growth` adds the first term. The positive
cutoff restriction is explicit; the total series has its separate bound.
`canonicalProductApproximationError_le_linear_rate` then proves
```math
0\le A\le2,\quad N\ge2
\quad\Longrightarrow\quad E_N(A)\le\frac{324}{N}.
```
The constant is conservative: the proof bounds the exponential factors
using verified real inequalities. It does not use floating-point
approximations, an assumed rate, or an expansion of a long partial product.

`norm_tprod_one_add_ge_one_sub_tsum` proves
$|\prod_n(1+u_n)|\ge1-\sum_n|u_n|$ for a summable norm budget at most
one. `canonicalProduct_tail_norm_lower` specializes this to a tail with
inverse-square bound $T$ and $AT\le1$, obtaining modulus at least $1-AT$.
`canonicalProduct_eq_partial_mul_tail` gives the exact factorization even
at zeros of the prefix. `canonicalProduct_lower_of_prefix_tail` combines
a finite-prefix bound $L\le|P_N(z)|$ with that tail to obtain
$L(1-AT)\le|F(z)|$. These are reusable certificates; the bounds on the
finite factors and on the tail must still be proved in each application.

<a id="467-a-numerical-certificate-for-the-complete-linear-onsite-spectrum"></a>

<a id="667-a-numerical-certificate-for-the-complete-linear-onsite-spectrum"></a>

### 2.4.67. A numerical certificate for the complete linear onsite spectrum

[↑ Back to table of contents](../../README.md#table-of-contents)

[LinearOnsiteZeroCertificate.lean](../../SpectralGeometry/LinearOnsiteZeroCertificate.lean)
defines `linearOnsitePotential n = n + 1`. Positivity, inverse-square
summability and properness of all onsite sublevels are proved.
`linearOnsite_hasExactFullSpectralProduct` constructs the complete ordered
eigenbasis and invokes the existing natural-domain spectral bridge for
$H=M_V$ on $\ell^2(\mathbb N)$, with $B=0$. Thus the sequence used in the
certificate is the full spectrum with its geometric multiplicities,
not only a supplied list of point eigenvalues. The domain is $D(V)$;
the existing self-adjointness and compact-resolvent construction applies
with the now verified lower bound and properness. This is an infinite
onsite model, without a geometric tiling or a finite-patch interpretation.

`linearOnsiteCofactor` is the explicit entire function
```math
G(z)=-(z+1)\left(1-\frac{z^2}{4}\right)
       \prod_{k\ge0}\left(1-\frac{z^2}{(k+3)^2}\right).
```
`linearOnsiteCofactor_differentiable` and
`linearOnsite_cofactor_factorization` prove entire holomorphy and
$F(z)=(z-1)G(z)$ everywhere, including at $z=1$.
`linearOnsiteCofactor_norm_lower` proves $|G(z)|\ge1/5$ on the whole
closed disk of radius $1/4$. The proof bounds the two explicit factors
by $7/4$ and $39/64$, and the remaining product by $7/32$ using
$A=25/16$ and $T_2\le1/2$. The center is included in the cofactor bound;
no division by $z-1$ at the zero is used.

`linearOnsite_zero_control` packages radius $\rho=1/4$, constant $C=1/5$
and exact order $m=1$. It therefore isolates the reference zero through
the existing `LocalAnalyticZeroControl` interface.
`linearOnsite_partial_error` proves $|F-P_N|\le1/50$ on the entire
closed disk for every $N\ge16384$.
`linearOnsite_approximation_certificate` assumes only that $g$ is analytic
near this disk and $|g-P_N|\le1/100$ on its boundary, and proves
simultaneously:

- total analytic zero order $N_g(1,1/4)=1$;
- no zero on the circle $|z-1|=1/4$;
- every zero in the closed disk satisfies $|z-1|\le3/20$.

The total error budget is $3/100< C\rho=1/20$. The earlier Rouché and
location results supply these conclusions, with no zero-count assumption
on the approximant. The constants and cutoff are sufficient certificates,
not optimized numerical values.

`linearOnsitePlusNonneg_exists_numerical_tails` also constructs a complete
ordered eigenbasis for $M_V+B$ for every symmetric nonnegative bounded
$B$ on the same space. The existing variational comparison gives
$\lambda_n\ge n+1$; the new theorem then supplies summability,
$T_N\le1/N$ and $E_N(A)\le324/N$ with the same cutoff and coordinate
restrictions as §2.4.66. It does **not** transfer the explicit cofactor,
first-zero location or isolation radius of the $B=0$ example to arbitrary
interactions. Those data still need model-specific certificates.

