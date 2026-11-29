# Spectral Geometry

**A research program in Lean 4 and Mathlib studying how local changes to
operators on infinite geometric graphs affect their energy levels and the
zeros of analytic functions built from those levels, and how localized
states can be isolated and controlled on such graphs.**

[Alessandro Odasso](https://orcid.org/0009-0008-1900-0330), who is not a mathematician, conceived and directs this research to explore the scientific capabilities of large language models. The theorem statements and Lean proof development were generated with OpenAI ChatGPT under his direction, according to his account. Lean and Mathlib provide machine-checked formal proofs; Palomar provides an independent statement-verification framework. No independent human mathematical peer review is claimed.

<a id="detailed-section-index"></a>


## Table of contents

Select a chapter or section to open its heading.

- [1. Research overview and main results](#1-research-overview-and-main-results)
  - [1.1. Exactly two localized crossing states](#11-exactly-two-localized-crossing-states)
  - [1.2. A one-edge change splits two energy levels](#12-a-one-edge-change-splits-two-energy-levels)
  - [1.3. Exact leakage-free quantum state preparation](#13-exact-leakage-free-quantum-state-preparation)
  - [1.4. Spectral protection during coordinated control](#14-spectral-protection-during-coordinated-control)
  - [1.5. Exact protected state preparation with arbitrarily weak controls](#15-exact-protected-state-preparation-with-arbitrarily-weak-controls)
    - [1.5.1. Visual summary of the fifth theorem](#151-visual-summary-of-the-fifth-theorem)
  - [1.6. An isolated double eigenvalue without global confinement](#16-an-isolated-double-eigenvalue-without-global-confinement)
    - [1.6.1. Visual summary of the sixth theorem](#161-visual-summary-of-the-sixth-theorem)
  - [1.7. Exact spatial replication of compact localized eigenstates](#17-exact-spatial-replication-of-compact-localized-eigenstates)
    - [1.7.1. Visual summary of the seventh theorem](#171-visual-summary-of-the-seventh-theorem)
  - [1.8. Exact local completeness and infinite global multiplicity of compact eigenstates](#18-exact-local-completeness-and-infinite-global-multiplicity-of-compact-eigenstates)
    - [1.8.1. Visual summary of the eighth theorem](#181-visual-summary-of-the-eighth-theorem)
  - [1.9. Exact simultaneous leakage-free preparation of localized states](#19-exact-simultaneous-leakage-free-preparation-of-localized-states)
    - [1.9.1. Visual summary of the ninth theorem](#191-visual-summary-of-the-ninth-theorem)
  - [1.10. Sharp gap-free leakage bounds and exact saturation on an infinite Ammann–Beenker graph](#110-sharp-gap-free-leakage-bounds-and-exact-saturation-on-an-infinite-ammannbeenker-graph)
    - [1.10.1. Visual summary of the tenth theorem](#1101-visual-summary-of-the-tenth-theorem)
- [2. Mathematical foundations and verified results](docs/research-program.md#2-mathematical-foundations-and-verified-results)
  - <a id="1-research-program-and-geometric-model"></a>[2.1. Geometric model and mathematical foundations](docs/research-program.md#21-geometric-model-and-mathematical-foundations)
    - <a id="11-the-research-question"></a>[2.1.1. The research question](docs/research-program.md#211-the-research-question)
    - <a id="12-first-substantive-milestone-finite-coordinate-observation"></a>[2.1.2. First substantive milestone: finite-coordinate observation](docs/research-program.md#212-first-substantive-milestone-finite-coordinate-observation)
    - <a id="13-the-operator-and-its-geometric-inputs"></a>[2.1.3. The operator and its geometric inputs](docs/research-program.md#213-the-operator-and-its-geometric-inputs)
    - <a id="14-confinement-observation-and-local-changes"></a>[2.1.4. Confinement, observation and local changes](docs/research-program.md#214-confinement-observation-and-local-changes)
  - <a id="2-canonical-product-and-analytic-foundations"></a>[2.2. Canonical products and analytic foundations](docs/canonical-products.md#22-canonical-products-and-analytic-foundations)
    - <a id="21-verified-analytic-core"></a>[2.2.1. Verified analytic core](docs/canonical-products.md#221-verified-analytic-core)
    - <a id="22-a-common-analytic-coordinate-for-geometric-operators"></a>[2.2.2. A common analytic coordinate for geometric operators](docs/canonical-products.md#222-a-common-analytic-coordinate-for-geometric-operators)
    - <a id="23-target-a-relative-product-for-a-finite-geometric-defect"></a>[2.2.3. Scope of the relative-product problem](docs/canonical-products.md#223-scope-of-the-relative-product-problem)
    - <a id="24-entire-products-exact-zeros-and-their-orders"></a>[2.2.4. Entire products, exact zeros and their orders](docs/canonical-products.md#224-entire-products-exact-zeros-and-their-orders)
    - <a id="25-certified-zero-clusters-from-bounded-operator-error"></a>[2.2.5. Certified zero clusters from bounded operator error](docs/canonical-products.md#225-certified-zero-clusters-from-bounded-operator-error)
    - <a id="26-scalar-approximation-near-a-multiple-spectral-zero"></a>[2.2.6. Scalar approximation near a multiple spectral zero](docs/canonical-products.md#226-scalar-approximation-near-a-multiple-spectral-zero)
  - <a id="3-finite-dimensional-geometric-operators"></a>[2.3. Finite-dimensional geometric operators](docs/finite-dimensional-operators.md#23-finite-dimensional-geometric-operators)
    - <a id="31-symmetry-under-controlled-perturbations"></a>[2.3.1. Symmetry under controlled perturbations](docs/finite-dimensional-operators.md#231-symmetry-under-controlled-perturbations)
    - <a id="32-positivity-under-controlled-perturbations"></a>[2.3.2. Positivity under controlled perturbations](docs/finite-dimensional-operators.md#232-positivity-under-controlled-perturbations)
    - <a id="33-nonnegative-energy-from-geometry"></a>[2.3.3. Nonnegative energy from geometry](docs/finite-dimensional-operators.md#233-nonnegative-energy-from-geometry)
    - <a id="34-strictly-positive-energies-and-eigenvalues"></a>[2.3.4. Strictly positive energies and eigenvalues](docs/finite-dimensional-operators.md#234-strictly-positive-energies-and-eigenvalues)
  - <a id="4-infinite-dimensional-geometric-operators-and-spectral-theory"></a>[2.4. Infinite-dimensional operators and spectral theory](docs/infinite-spectral-theory.md#24-infinite-dimensional-operators-and-spectral-theory)
    - **2.4.1–2.4.15 — Operator domains, interactions and self-adjointness**
      - <a id="41-square-summable-states-and-the-natural-operator-domain"></a>[2.4.1. Square-summable states and the natural operator domain](docs/infinite-spectral-theory.md#241-square-summable-states-and-the-natural-operator-domain)
      - <a id="42-density-of-the-natural-operator-domain"></a>[2.4.2. Density of the natural operator domain](docs/infinite-spectral-theory.md#242-density-of-the-natural-operator-domain)
      - <a id="43-point-eigenvalues-and-positivity"></a>[2.4.3. Point eigenvalues and positivity](docs/infinite-spectral-theory.md#243-point-eigenvalues-and-positivity)
      - <a id="44-a-sufficient-growth-condition-for-summable-spectral-levels"></a>[2.4.4. A sufficient growth condition for summable spectral levels](docs/infinite-spectral-theory.md#244-a-sufficient-growth-condition-for-summable-spectral-levels)
      - <a id="45-power-law-growth-the-critical-exponent-one-half"></a>[2.4.5. Power-law growth: the critical exponent one half](docs/infinite-spectral-theory.md#245-power-law-growth-the-critical-exponent-one-half)
      - <a id="46-geometric-interactions-acting-on-infinite-square-summable-states"></a>[2.4.6. Geometric interactions acting on infinite square-summable states](docs/infinite-spectral-theory.md#246-geometric-interactions-acting-on-infinite-square-summable-states)
      - <a id="47-combining-infinite-onsite-energies-interactions-and-perturbations"></a>[2.4.7. Combining infinite onsite energies, interactions, and perturbations](docs/infinite-spectral-theory.md#247-combining-infinite-onsite-energies-interactions-and-perturbations)
      - <a id="48-countably-infinite-geometric-interactions-with-summable-weights"></a>[2.4.8. Countably infinite geometric interactions with summable weights](docs/infinite-spectral-theory.md#248-countably-infinite-geometric-interactions-with-summable-weights)
      - <a id="49-bounded-degree-local-interactions-from-infinite-matching-families"></a>[2.4.9. Bounded-degree local interactions from infinite matching families](docs/infinite-spectral-theory.md#249-bounded-degree-local-interactions-from-infinite-matching-families)
      - <a id="410-lower-bounds-on-point-eigenvalues-of-infinite-local-operators"></a>[2.4.10. Lower bounds on point eigenvalues of infinite local operators](docs/infinite-spectral-theory.md#2410-lower-bounds-on-point-eigenvalues-of-infinite-local-operators)
      - <a id="411-stable-spectral-lower-bounds-under-signed-bounded-perturbations"></a>[2.4.11. Stable spectral lower bounds under signed bounded perturbations](docs/infinite-spectral-theory.md#2411-stable-spectral-lower-bounds-under-signed-bounded-perturbations)
      - <a id="412-coercive-energy-and-residual-gap-for-infinite-local-operators"></a>[2.4.12. Coercive energy and residual gap for infinite local operators](docs/infinite-spectral-theory.md#2412-coercive-energy-and-residual-gap-for-infinite-local-operators)
      - <a id="413-graph-norm-control-for-infinite-local-operators"></a>[2.4.13. Graph-norm control for infinite local operators](docs/infinite-spectral-theory.md#2413-graph-norm-control-for-infinite-local-operators)
      - <a id="414-closed-graphs-of-the-onsite-and-full-infinite-local-operators"></a>[2.4.14. Closed graphs of the onsite and full infinite local operators](docs/infinite-spectral-theory.md#2414-closed-graphs-of-the-onsite-and-full-infinite-local-operators)
      - <a id="415-explicit-adjoint-characterization-and-self-adjointness-criterion"></a>[2.4.15. Explicit adjoint characterization and self-adjointness criterion](docs/infinite-spectral-theory.md#2415-explicit-adjoint-characterization-and-self-adjointness-criterion)
    - **2.4.16–2.4.39 — Resolvents, eigenvectors and the real spectrum**
      - <a id="416-solving-a-real-shifted-onsite-resolvent-equation"></a>[2.4.16. Solving a real shifted onsite resolvent equation](docs/infinite-spectral-theory.md#2416-solving-a-real-shifted-onsite-resolvent-equation)
      - <a id="417-finite-low-energy-sectors-under-a-proper-onsite-potential"></a>[2.4.17. Finite low-energy sectors under a proper onsite potential](docs/infinite-spectral-theory.md#2417-finite-low-energy-sectors-under-a-proper-onsite-potential)
      - <a id="418-compact-resolvent-of-a-proper-onsite-potential"></a>[2.4.18. Compact resolvent of a proper onsite potential](docs/infinite-spectral-theory.md#2418-compact-resolvent-of-a-proper-onsite-potential)
      - <a id="419-the-bounded-onsite-resolvent-is-the-shifted-inverse-on-its-natural-domain"></a>[2.4.19. The bounded onsite resolvent is the shifted inverse on its natural domain](docs/infinite-spectral-theory.md#2419-the-bounded-onsite-resolvent-is-the-shifted-inverse-on-its-natural-domain)
      - <a id="420-compact-resolvent-under-small-bounded-interactions-and-perturbations"></a>[2.4.20. Compact resolvent under small bounded interactions and perturbations](docs/infinite-spectral-theory.md#2420-compact-resolvent-under-small-bounded-interactions-and-perturbations)
      - <a id="421-quantitative-compact-resolvent-bounds-and-sufficiently-negative-shifts"></a>[2.4.21. Quantitative compact-resolvent bounds and sufficiently negative shifts](docs/infinite-spectral-theory.md#2421-quantitative-compact-resolvent-bounds-and-sufficiently-negative-shifts)
      - <a id="422-self-adjoint-onsite-and-infinite-local-operators-in-mathlibs-partial-operator-api"></a>[2.4.22. Self-adjoint onsite and infinite local operators in Mathlib's partial-operator API](docs/infinite-spectral-theory.md#2422-self-adjoint-onsite-and-infinite-local-operators-in-mathlibs-partial-operator-api)
      - <a id="423-compact-self-adjoint-resolvents-and-their-eigenspaces"></a>[2.4.23. Compact self-adjoint resolvents and their eigenspaces](docs/infinite-spectral-theory.md#2423-compact-self-adjoint-resolvents-and-their-eigenspaces)
      - <a id="424-eigenpair-correspondence-between-the-compact-resolvent-and-the-full-operator"></a>[2.4.24. Eigenpair correspondence between the compact resolvent and the full operator](docs/infinite-spectral-theory.md#2424-eigenpair-correspondence-between-the-compact-resolvent-and-the-full-operator)
      - <a id="425-finite-multiplicity-and-orthogonality-of-full-local-eigenvectors"></a>[2.4.25. Finite multiplicity and orthogonality of full local eigenvectors](docs/infinite-spectral-theory.md#2425-finite-multiplicity-and-orthogonality-of-full-local-eigenvectors)
      - <a id="426-fredholm-spectral-exhaustion-for-the-nonzero-local-resolvent-spectrum"></a>[2.4.26. Fredholm spectral exhaustion for the nonzero local resolvent spectrum](docs/infinite-spectral-theory.md#2426-fredholm-spectral-exhaustion-for-the-nonzero-local-resolvent-spectrum)
      - <a id="427-completeness-of-genuine-eigenvectors-of-the-full-infinite-local-operator"></a>[2.4.27. Completeness of genuine eigenvectors of the full infinite local operator](docs/infinite-spectral-theory.md#2427-completeness-of-genuine-eigenvectors-of-the-full-infinite-local-operator)
      - <a id="428-a-resolvent-norm-exclusion-zone-for-full-operator-eigenvalues"></a>[2.4.28. A resolvent-norm exclusion zone for full-operator eigenvalues](docs/infinite-spectral-theory.md#2428-a-resolvent-norm-exclusion-zone-for-full-operator-eigenvalues)
      - <a id="429-isolation-of-nonzero-points-in-the-compact-resolvent-spectrum"></a>[2.4.29. Isolation of nonzero points in the compact resolvent spectrum](docs/infinite-spectral-theory.md#2429-isolation-of-nonzero-points-in-the-compact-resolvent-spectrum)
      - <a id="430-isolation-and-local-finiteness-of-genuine-full-operator-eigenvalues"></a>[2.4.30. Isolation and local finiteness of genuine full-operator eigenvalues](docs/infinite-spectral-theory.md#2430-isolation-and-local-finiteness-of-genuine-full-operator-eigenvalues)
      - <a id="431-countability-and-a-complete-unordered-listing-of-full-operator-eigenvalues"></a>[2.4.31. Countability and a complete (unordered) listing of full-operator eigenvalues](docs/infinite-spectral-theory.md#2431-countability-and-a-complete-unordered-listing-of-full-operator-eigenvalues)
      - <a id="432-the-full-real-bounded-inverse-spectrum-on-the-natural-domain"></a>[2.4.32. The full real bounded-inverse spectrum on the natural domain](docs/infinite-spectral-theory.md#2432-the-full-real-bounded-inverse-spectrum-on-the-natural-domain)
      - <a id="433-countable-eigenvalue-enumeration-with-eigenspace-multiplicity-tags"></a>[2.4.33. Countable eigenvalue enumeration with eigenspace multiplicity tags](docs/infinite-spectral-theory.md#2433-countable-eigenvalue-enumeration-with-eigenspace-multiplicity-tags)
      - <a id="434-positive-geometric-multiplicity-and-exact-tagged-spectrum-coverage"></a>[2.4.34. Positive geometric multiplicity and exact tagged-spectrum coverage](docs/infinite-spectral-theory.md#2434-positive-geometric-multiplicity-and-exact-tagged-spectrum-coverage)
      - <a id="435-completeness-indexed-by-the-full-real-bounded-inverse-spectrum"></a>[2.4.35. Completeness indexed by the full real bounded-inverse spectrum](docs/infinite-spectral-theory.md#2435-completeness-indexed-by-the-full-real-bounded-inverse-spectrum)
      - <a id="436-ordered-finite-spectral-windows-with-exact-multiplicity-tags"></a>[2.4.36. Ordered finite spectral windows with exact multiplicity tags](docs/infinite-spectral-theory.md#2436-ordered-finite-spectral-windows-with-exact-multiplicity-tags)
      - <a id="437-globally-ordered-infinite-spectrum-with-exact-geometric-multiplicities"></a>[2.4.37. Globally ordered infinite spectrum with exact geometric multiplicities](docs/infinite-spectral-theory.md#2437-globally-ordered-infinite-spectrum-with-exact-geometric-multiplicities)
      - <a id="438-divergence-to--of-the-globally-ordered-full-real-spectrum"></a>[2.4.38. Divergence to +∞ of the globally ordered full real spectrum](docs/infinite-spectral-theory.md#2438-divergence-to--of-the-globally-ordered-full-real-spectrum)
      - <a id="439-variational-comparison-and-uniform-real-spectral-gap-for-the-full-operator"></a>[2.4.39. Variational comparison and uniform real spectral gap for the full operator](docs/infinite-spectral-theory.md#2439-variational-comparison-and-uniform-real-spectral-gap-for-the-full-operator)
    - **2.4.40–2.4.48 — Low-energy observation, variational comparison and summability**
      - <a id="440-low-energy-coordinate-injection-and-eigenspace-multiplicity-counting"></a>[2.4.40. Low-energy coordinate injection and eigenspace multiplicity counting](docs/infinite-spectral-theory.md#2440-low-energy-coordinate-injection-and-eigenspace-multiplicity-counting)
      - <a id="441-simultaneous-spectral-subspaces-on-the-natural-domain"></a>[2.4.41. Simultaneous spectral subspaces on the natural domain](docs/infinite-spectral-theory.md#2441-simultaneous-spectral-subspaces-on-the-natural-domain)
      - <a id="442-quantitative-finite-sector-observation-and-closedness"></a>[2.4.42. Quantitative finite-sector observation and closedness](docs/infinite-spectral-theory.md#2442-quantitative-finite-sector-observation-and-closedness)
      - <a id="443-total-low-energy-counting-with-the-original-multiplicities"></a>[2.4.43. Total low-energy counting with the original multiplicities](docs/infinite-spectral-theory.md#2443-total-low-energy-counting-with-the-original-multiplicities)
      - <a id="444-complete-eigenbases-with-exact-multiplicity-tags"></a>[2.4.44. Complete eigenbases with exact multiplicity tags](docs/infinite-spectral-theory.md#2444-complete-eigenbases-with-exact-multiplicity-tags)
      - <a id="445-a-variational-characterization-of-the-ordered-levels"></a>[2.4.45. A variational characterization of the ordered levels](docs/infinite-spectral-theory.md#2445-a-variational-characterization-of-the-ordered-levels)
      - <a id="62-p2--quantitative-observation-and-control-of-low-energy-levels"></a><a id="446-ordered-onsite-comparison-and-finite-sector-response"></a>[2.4.46. Ordered onsite comparison and finite-sector response](docs/infinite-spectral-theory.md#2446-ordered-onsite-comparison-and-finite-sector-response)
      - <a id="447-existence-and-operator-hypotheses-along-the-perturbation"></a>[2.4.47. Existence and operator hypotheses along the perturbation](docs/infinite-spectral-theory.md#2447-existence-and-operator-hypotheses-along-the-perturbation)
      - <a id="448-full-spectrum-summability-and-a-controlled-positive-family"></a>[2.4.48. Full-spectrum summability and a controlled positive family](docs/infinite-spectral-theory.md#2448-full-spectrum-summability-and-a-controlled-positive-family)
    - **2.4.49–2.4.67 — Canonical spectral products, zero counts and certified approximation**
      - <a id="449-full-spectral-products-with-exact-geometric-zero-multiplicities"></a>[2.4.49. Full spectral products with exact geometric zero multiplicities](docs/infinite-spectral-theory.md#2449-full-spectral-products-with-exact-geometric-zero-multiplicities)
      - <a id="450-algebraic-identities-for-indexed-spectral-points"></a>[2.4.50. Algebraic identities for indexed spectral points](docs/infinite-spectral-theory.md#2450-algebraic-identities-for-indexed-spectral-points)
      - <a id="451-matching-the-variational-levels-to-exact-geometric-zero-orders"></a>[2.4.51. Matching the variational levels to exact geometric zero orders](docs/infinite-spectral-theory.md#2451-matching-the-variational-levels-to-exact-geometric-zero-orders)
      - <a id="452-effective-finite-sector-displacement-of-full-product-zeros"></a>[2.4.52. Effective finite-sector displacement of full-product zeros](docs/infinite-spectral-theory.md#2452-effective-finite-sector-displacement-of-full-product-zeros)
      - <a id="453-ordered-windows-certified-by-neighboring-levels"></a>[2.4.53. Ordered windows certified by neighboring levels](docs/infinite-spectral-theory.md#2453-ordered-windows-certified-by-neighboring-levels)
      - <a id="454-counting-exact-analytic-orders-on-the-complex-line"></a>[2.4.54. Counting exact analytic orders on the complex line](docs/infinite-spectral-theory.md#2454-counting-exact-analytic-orders-on-the-complex-line)
      - <a id="455-small-symmetric-bounded-errors-ordered-levels-gap-and-summability"></a>[2.4.55. Small symmetric bounded errors: ordered levels, gap and summability](docs/infinite-spectral-theory.md#2455-small-symmetric-bounded-errors-ordered-levels-gap-and-summability)
      - <a id="456-full-spectral-zero-cluster-certificates-under-operator-error"></a>[2.4.56. Full spectral zero-cluster certificates under operator error](docs/infinite-spectral-theory.md#2456-full-spectral-zero-cluster-certificates-under-operator-error)
      - <a id="457-sorted-onsite-enumeration-from-properness"></a>[2.4.57. Sorted onsite enumeration from properness](docs/infinite-spectral-theory.md#2457-sorted-onsite-enumeration-from-properness)
      - <a id="458-positive-interaction-gaps-summability-and-sharper-spectral-response"></a>[2.4.58. Positive-interaction gaps, summability and sharper spectral response](docs/infinite-spectral-theory.md#2458-positive-interaction-gaps-summability-and-sharper-spectral-response)
      - <a id="459-sharpened-full-product-zero-response-for-positive-interactions"></a>[2.4.59. Sharpened full-product zero response for positive interactions](docs/infinite-spectral-theory.md#2459-sharpened-full-product-zero-response-for-positive-interactions)
      - <a id="460-local-zero-certificates-from-scalar-boundary-error"></a>[2.4.60. Local zero certificates from scalar boundary error](docs/infinite-spectral-theory.md#2460-local-zero-certificates-from-scalar-boundary-error)
      - <a id="461-explicit-inverse-square-tail-errors-for-canonical-products"></a>[2.4.61. Explicit inverse-square tail errors for canonical products](docs/infinite-spectral-theory.md#2461-explicit-inverse-square-tail-errors-for-canonical-products)
      - <a id="462-scalar-approximation-at-full-spectral-zeros"></a>[2.4.62. Scalar approximation at full spectral zeros](docs/infinite-spectral-theory.md#2462-scalar-approximation-at-full-spectral-zeros)
      - <a id="463-finite-disk-zero-counts-and-the-argument-principle"></a>[2.4.63. Finite disk zero counts and the argument principle](docs/infinite-spectral-theory.md#2463-finite-disk-zero-counts-and-the-argument-principle)
      - <a id="464-rouché-conservation-and-exact-local-multiplicity"></a>[2.4.64. Rouché conservation and exact local multiplicity](docs/infinite-spectral-theory.md#2464-rouché-conservation-and-exact-local-multiplicity)
      - <a id="465-exact-approximation-counts-at-full-spectral-zeros"></a>[2.4.65. Exact approximation counts at full spectral zeros](docs/infinite-spectral-theory.md#2465-exact-approximation-counts-at-full-spectral-zeros)
      - <a id="466-numerical-tail-rates-and-finite-factor-lower-certificates"></a>[2.4.66. Numerical tail rates and finite-factor lower certificates](docs/infinite-spectral-theory.md#2466-numerical-tail-rates-and-finite-factor-lower-certificates)
      - <a id="467-a-numerical-certificate-for-the-complete-linear-onsite-spectrum"></a>[2.4.67. A numerical certificate for the complete linear onsite spectrum](docs/infinite-spectral-theory.md#2467-a-numerical-certificate-for-the-complete-linear-onsite-spectrum)
    - **2.4.68–2.4.73 — Ammann–Beenker graph geometry and geometric spectral products**
      - <a id="468-an-explicit-octagonal-cut-and-project-vertex-set"></a>[2.4.68. An explicit octagonal cut-and-project vertex set](docs/ammann-beenker-geometry.md#2468-an-explicit-octagonal-cut-and-project-vertex-set)
      - <a id="469-exact-neighbors-parity-matchings-and-the-concrete-laplacian"></a>[2.4.69. Exact neighbors, parity matchings and the concrete Laplacian](docs/ammann-beenker-geometry.md#2469-exact-neighbors-parity-matchings-and-the-concrete-laplacian)
      - <a id="470-a-nonempty-nine-level-spectral-response-on-the-vertex-graph"></a>[2.4.70. A nonempty nine-level spectral response on the vertex graph](docs/ammann-beenker-geometry.md#2470-a-nonempty-nine-level-spectral-response-on-the-vertex-graph)
      - <a id="471-planar-vertex-counting-and-geometric-inverse-square-summability"></a>[2.4.71. Planar vertex counting and geometric inverse-square summability](docs/ammann-beenker-geometry.md#2471-planar-vertex-counting-and-geometric-inverse-square-summability)
      - <a id="472-exact-geometric-full-products-and-nine-level-zero-response"></a>[2.4.72. Exact geometric full products and nine-level zero response](docs/ammann-beenker-geometry.md#2472-exact-geometric-full-products-and-nine-level-zero-response)
      - <a id="473-a-radial-gap-and-a-stronger-nine-level-response"></a>[2.4.73. A radial gap and a stronger nine-level response](docs/ammann-beenker-geometry.md#2473-a-radial-gap-and-a-stronger-nine-level-response)
    - **2.4.74–2.4.79 — Compact crossing modes, multiplicity and spectral isolation**
      - <a id="474-compact-eigenvectors-on-the-infinite-natural-domain"></a>[2.4.74. Compact eigenvectors on the infinite natural domain](docs/ammann-beenker-geometry.md#2474-compact-eigenvectors-on-the-infinite-natural-domain)
      - <a id="475-a-ring-crossing-and-a-single-edge-change"></a>[2.4.75. A ring crossing and a single-edge change](docs/ammann-beenker-geometry.md#2475-a-ring-crossing-and-a-single-edge-change)
      - <a id="476-the-exact-central-sector-and-its-boundary"></a>[2.4.76. The exact central sector and its boundary](docs/ammann-beenker-geometry.md#2476-the-exact-central-sector-and-its-boundary)
      - <a id="477-the-central-crossing-kernel-and-centrally-supported-eigenvectors"></a>[2.4.77. The central crossing kernel and centrally supported eigenvectors](docs/ammann-beenker-geometry.md#2477-the-central-crossing-kernel-and-centrally-supported-eigenvectors)
      - <a id="478-central-support-and-exact-multiplicity-of-the-infinite-crossing"></a>[2.4.78. Central support and exact multiplicity of the infinite crossing](docs/ammann-beenker-geometry.md#2478-central-support-and-exact-multiplicity-of-the-infinite-crossing)
      - <a id="479-a-conservative-quantitative-real-spectral-gap-at-the-crossing"></a>[2.4.79. A conservative quantitative real spectral gap at the crossing](docs/ammann-beenker-geometry.md#2479-a-conservative-quantitative-real-spectral-gap-at-the-crossing)
    - **2.4.80–2.4.92 — Single-edge response and conditional dynamical estimates**
      - <a id="480-first-exact-algebraic-results-for-controlling-the-two-compact-modes"></a>[2.4.80. First exact algebraic results for controlling the two compact modes](docs/single-edge-control.md#2480-first-exact-algebraic-results-for-controlling-the-two-compact-modes)
      - <a id="481-exact-qubitleakage-bookkeeping-after-a-temporary-pulse"></a>[2.4.81. Exact qubit/leakage bookkeeping after a temporary pulse](docs/single-edge-control.md#2481-exact-qubitleakage-bookkeeping-after-a-temporary-pulse)
      - <a id="482-uniform-leakage-estimate-conditional-on-a-nearby-invariant-spectral-plane"></a>[2.4.82. Uniform leakage estimate conditional on a nearby invariant spectral plane](docs/single-edge-control.md#2482-uniform-leakage-estimate-conditional-on-a-nearby-invariant-spectral-plane)
      - <a id="483-from-the-certified-1128-gap-to-a-quantitative-bound-on-nearby-eigenvectors"></a>[2.4.83. From the certified 1/128 gap to a quantitative bound on nearby eigenvectors](docs/single-edge-control.md#2483-from-the-certified-1128-gap-to-a-quantitative-bound-on-nearby-eigenvectors)
      - <a id="484-why-spectral-isolation-yields-a-residual-bound-infinite-dimensional-parseval"></a>[2.4.84. Why spectral isolation yields a residual bound: infinite-dimensional Parseval](docs/single-edge-control.md#2484-why-spectral-isolation-yields-a-residual-bound-infinite-dimensional-parseval)
      - <a id="485-uniform-post-pulse-leakage-without-a-perturbed-spectral-projector"></a>[2.4.85. Uniform post-pulse leakage without a perturbed spectral projector](docs/single-edge-control.md#2485-uniform-post-pulse-leakage-without-a-perturbed-spectral-projector)
      - <a id="486-residual-conservation-follows-from-hamiltonian-intertwining"></a>[2.4.86. Residual conservation follows from Hamiltonian intertwining](docs/single-edge-control.md#2486-residual-conservation-follows-from-hamiltonian-intertwining)
      - <a id="487-the-actual-selected-edge-pulse-hamiltonian-is-self-adjoint-on-its-natural-real-domain"></a>[2.4.87. The actual selected-edge pulse Hamiltonian is self-adjoint on its natural real domain](docs/single-edge-control.md#2487-the-actual-selected-edge-pulse-hamiltonian-is-self-adjoint-on-its-natural-real-domain)
      - <a id="488-a-controlled-pulse-followed-by-free-evolution-after-switching-the-edge-off"></a>[2.4.88. A controlled pulse followed by free evolution after switching the edge off](docs/single-edge-control.md#2488-a-controlled-pulse-followed-by-free-evolution-after-switching-the-edge-off)
      - <a id="489-an-exact-complex-phase-schrödinger-trajectory-for-the-dark-mode"></a>[2.4.89. An exact complex-phase Schrödinger trajectory for the dark mode](docs/single-edge-control.md#2489-an-exact-complex-phase-schrödinger-trajectory-for-the-dark-mode)
      - <a id="490-consolidated-verified-control-checkpoint-and-outstanding-dynamics"></a>[2.4.90. Consolidated verified control checkpoint and outstanding dynamics](docs/single-edge-control.md#2490-consolidated-verified-control-checkpoint-and-outstanding-dynamics)
      - <a id="491-verified-bright-amplitude-generator-identity-with-explicit-leakage-forcing"></a>[2.4.91. Verified bright-amplitude generator identity with explicit leakage forcing](docs/single-edge-control.md#2491-verified-bright-amplitude-generator-identity-with-explicit-leakage-forcing)
      - <a id="492-one-new-palomar-candidate-exact-dark-protection-and-bright-feedback"></a><a id="492-earlier-unsubmitted-palomar-candidate-exact-dark-protection-and-bright-feedback"></a>[2.4.92. Earlier, unsubmitted Palomar candidate: exact dark protection and bright feedback](docs/single-edge-control.md#2492-earlier-unsubmitted-palomar-candidate-exact-dark-protection-and-bright-feedback)
    - **2.4.93–2.4.98 — Quantitative single-edge spectral splitting**
      - <a id="493-verified-dark-simplicity-and-a-distinct-perturbed-spectral-level"></a>[2.4.93. Verified dark simplicity and a distinct perturbed spectral level](docs/single-edge-control.md#2493-verified-dark-simplicity-and-a-distinct-perturbed-spectral-level)
      - <a id="494-two-simple-eigenvalues-in-a-certified-perturbed-window"></a>[2.4.94. Two simple eigenvalues in a certified perturbed window](docs/single-edge-control.md#2494-two-simple-eigenvalues-in-a-certified-perturbed-window)
      - <a id="495-bright-amplitude-and-quantitative-exterior-leakage"></a>[2.4.95. Bright amplitude and quantitative exterior leakage](docs/single-edge-control.md#2495-bright-amplitude-and-quantitative-exterior-leakage)
      - <a id="496-a-sharp-quadratic-law-for-the-actual-moving-level"></a>[2.4.96. A sharp quadratic law for the actual moving level](docs/single-edge-control.md#2496-a-sharp-quadratic-law-for-the-actual-moving-level)
      - <a id="497-signed-shift-and-consolidated-infinite-operator-splitting"></a>[2.4.97. Signed shift and consolidated infinite-operator splitting](docs/single-edge-control.md#2497-signed-shift-and-consolidated-infinite-operator-splitting)
      - <a id="498-palomar-candidate-signed-bright-splitting"></a><a id="498-palomar-registration-signed-bright-splitting"></a>[2.4.98. Palomar registration: signed bright splitting](docs/single-edge-control.md#2498-palomar-registration-signed-bright-splitting)
    - **2.4.99–2.4.105 — Exact coordinated quantum-state preparation**
      - <a id="499-coordinated-eight-edge-matching-and-exact-dark-cancellation"></a>[2.4.99. Coordinated eight-edge matching and exact dark cancellation](docs/coordinated-quantum-control.md#2499-coordinated-eight-edge-matching-and-exact-dark-cancellation)
      - <a id="4100-proposed-invariant-plane-and-pauli-algebra-proofs-ci-pending"></a><a id="4100-exact-invariant-plane-control-and-pauli-generator-algebra"></a>[2.4.100. Exact invariant-plane control and Pauli generator algebra](docs/coordinated-quantum-control.md#24100-exact-invariant-plane-control-and-pauli-generator-algebra)
      - <a id="4101-full-lie-generation-and-constructive-two-state-rotations"></a>[2.4.101. Full Lie generation and constructive two-state rotations](docs/coordinated-quantum-control.md#24101-full-lie-generation-and-constructive-two-state-rotations)
      - <a id="4102-exact-natural-domain-schrödinger-trajectories-for-both-control-axes"></a>[2.4.102. Exact natural-domain Schrödinger trajectories for both control axes](docs/coordinated-quantum-control.md#24102-exact-natural-domain-schrödinger-trajectories-for-both-control-axes)
      - <a id="4103-exact-identification-of-physical-pulses-with-pauli-rotations"></a>[2.4.103. Exact identification of physical pulses with Pauli rotations](docs/coordinated-quantum-control.md#24103-exact-identification-of-physical-pulses-with-pauli-rotations)
      - <a id="4104-continuous-three-pulse-protocol-with-exact-zero-leakage"></a>[2.4.104. Continuous three-pulse protocol with exact zero leakage](docs/coordinated-quantum-control.md#24104-continuous-three-pulse-protocol-with-exact-zero-leakage)
      - <a id="4105-exact-arbitrary-target-preparation-from-dark-without-leakage"></a>[2.4.105. Exact arbitrary target preparation from dark without leakage](docs/coordinated-quantum-control.md#24105-exact-arbitrary-target-preparation-from-dark-without-leakage)
    - **2.4.106–2.4.111 — Spectral protection and weak coordinated controls**
      - <a id="4106-sharp-coordinated-control-norms-and-exact-bounded-perturbation"></a>[2.4.106. Sharp coordinated-control norms and exact bounded perturbation](docs/coordinated-quantum-control.md#24106-sharp-coordinated-control-norms-and-exact-bounded-perturbation)
      - <a id="4107-exact-controlled-plane-energies-and-natural-domain-reduction"></a>[2.4.107. Exact controlled plane energies and natural-domain reduction](docs/coordinated-quantum-control.md#24107-exact-controlled-plane-energies-and-natural-domain-reduction)
      - <a id="4108-quantitative-exclusion-of-exterior-real-spectral-levels"></a>[2.4.108. Quantitative exclusion of exterior real spectral levels](docs/coordinated-quantum-control.md#24108-quantitative-exclusion-of-exterior-real-spectral-levels)
      - <a id="4109-consolidated-quantitative-isolation-of-the-controlled-cluster"></a>[2.4.109. Consolidated quantitative isolation of the controlled cluster](docs/coordinated-quantum-control.md#24109-consolidated-quantitative-isolation-of-the-controlled-cluster)
      - <a id="4110-spectral-protection-during-coordinated-control"></a>[2.4.110. Spectral protection during coordinated control](docs/coordinated-quantum-control.md#24110-spectral-protection-during-coordinated-control)
      - <a id="4111-exact-protected-state-preparation-with-arbitrarily-weak-controls"></a>[2.4.111. Exact protected state preparation with arbitrarily weak controls](docs/coordinated-quantum-control.md#24111-exact-protected-state-preparation-with-arbitrarily-weak-controls)
    - **2.4.112–2.4.113 — Bounded plateau and exact spatial recurrence**
      - <a id="4112-bounded-plateau-and-full-real-spectral-isolation"></a>[2.4.112. Bounded plateau and full real spectral isolation](docs/plateau-spectral-isolation.md#24112-bounded-plateau-and-full-real-spectral-isolation)
      - <a id="4113-exact-finite-pattern-recurrence-and-separation"></a>[2.4.113. Exact finite-pattern recurrence and separation](docs/compact-patch-recurrence.md#24113-exact-finite-pattern-recurrence-and-separation)
    - **2.4.114–2.4.118 — Natural remote modes, spatial control and finite-time stability**
      - <a id="4114-exact-energies-and-local-completeness-l93"></a>[2.4.114. Exact energies and local completeness (L9.3)](docs/natural-plateau-architecture.md#24114-exact-energies-and-local-completeness-l93)
      - <a id="4115-infinite-multiplicity-and-limits-of-spectral-isolation-l94"></a>[2.4.115. Infinite multiplicity and limits of spectral isolation (L9.4)](docs/natural-plateau-architecture.md#24115-infinite-multiplicity-and-limits-of-spectral-isolation-l94)
      - <a id="4116-spatially-selective-controls-and-exact-preparation-l95l96"></a>[2.4.116. Spatially selective controls and exact preparation (L9.5–L9.6)](docs/natural-plateau-architecture.md#24116-spatially-selective-controls-and-exact-preparation-l95l96)
      - <a id="4117-free-storage-and-finite-time-stability-l97"></a>[2.4.117. Free storage and finite-time stability (L9.7)](docs/natural-plateau-architecture.md#24117-free-storage-and-finite-time-stability-l97)
      - <a id="4118-arbitrary-finite-architecture-and-remaining-questions-l98"></a>[2.4.118. Arbitrary finite architecture and remaining questions (L9.8)](docs/natural-plateau-architecture.md#24118-arbitrary-finite-architecture-and-remaining-questions-l98)
    - **2.4.119–2.4.123 — Optimal gap-free leakage and exact saturation**
      - [2.4.119. Orthogonal projection and family stability](docs/natural-plateau-architecture.md#24119-orthogonal-projection-and-family-stability)
      - [2.4.120. Piecewise perturbed evolution](docs/natural-plateau-architecture.md#24120-piecewise-perturbed-evolution)
      - [2.4.121. Effective leakage coupling and differential inequality](docs/natural-plateau-architecture.md#24121-effective-leakage-coupling-and-differential-inequality)
      - [2.4.122. Angular comparison and optimal leakage bound](docs/natural-plateau-architecture.md#24122-angular-comparison-and-optimal-leakage-bound)
      - [2.4.123. Exact saturation on the infinite graph](docs/natural-plateau-architecture.md#24123-exact-saturation-on-the-infinite-graph)
- <a id="scientific-audience-and-possible-relevance"></a>[3. Scientific audience and possible relevance](docs/scientific-audience.md#3-scientific-audience-and-possible-relevance)
  - [3.1. Spectral theory and discrete Schrödinger operators](docs/scientific-audience.md#31-spectral-theory-and-discrete-schrödinger-operators)
  - [3.2. Quasicrystals and compact localized states](docs/scientific-audience.md#32-quasicrystals-and-compact-localized-states)
  - [3.3. Wave control and photonic lattices](docs/scientific-audience.md#33-wave-control-and-photonic-lattices)
  - [3.4. Localized spectral defects](docs/scientific-audience.md#34-localized-spectral-defects)
  - [3.5. Spectral graph theory and aperiodic order](docs/scientific-audience.md#35-spectral-graph-theory-and-aperiodic-order)
  - [3.6. Formalized mathematics](docs/scientific-audience.md#36-formalized-mathematics)
- <a id="5-building-and-verification"></a>[4. Building and verification](docs/building-and-verification.md#4-building-and-verification)
  - [4.1. Canonical Lean module catalogue](docs/building-and-verification.md#41-canonical-lean-module-catalogue)
  - [4.2. Lean toolchain and build commands](docs/building-and-verification.md#42-lean-toolchain-and-build-commands)
  - [4.3. Palomar and independent statement verification](docs/building-and-verification.md#43-palomar-and-independent-statement-verification)
    - [4.3.1. Exact multiplicity of the confined crossing](docs/building-and-verification.md#431-exact-multiplicity-of-the-confined-crossing)
    - [4.3.2. Signed spectral splitting under a single-edge perturbation](docs/building-and-verification.md#432-signed-spectral-splitting-under-a-single-edge-perturbation)
    - [4.3.3. Exact leakage-free preparation by coordinated controls](docs/building-and-verification.md#433-exact-leakage-free-preparation-by-coordinated-controls)
    - [4.3.4. Spectral protection during coordinated control](docs/building-and-verification.md#434-spectral-protection-during-coordinated-control)
    - [4.3.5. Exact protected preparation with arbitrarily weak controls](docs/building-and-verification.md#435-exact-protected-preparation-with-arbitrarily-weak-controls)
    - [4.3.6. Isolated double eigenvalue on the bounded plateau](docs/building-and-verification.md#436-isolated-double-eigenvalue-on-the-bounded-plateau)
    - [4.3.7. Exact recurrence and replication of compact modes](docs/building-and-verification.md#437-exact-recurrence-and-replication-of-compact-modes)
    - [4.3.8. Local completeness and infinite spectral multiplicity](docs/natural-plateau-palomar.md#438-local-completeness-and-infinite-spectral-multiplicity)
    - [4.3.9. Exact simultaneous leakage-free preparation](docs/natural-finite-preparation-palomar.md#439-exact-simultaneous-leakage-free-preparation)
    - [4.3.10. Sharp gap-free leakage and exact saturation](docs/natural-optimal-leakage-palomar.md#4310-sharp-gap-free-leakage-and-exact-saturation)
  - [4.4. Human direction and AI-generated mathematics](docs/building-and-verification.md#44-human-direction-and-ai-generated-mathematics)
  - [4.5. Running independent verification](docs/building-and-verification.md#45-running-independent-verification)
- <a id="6-roadmap-proof-status-and-next-steps"></a>[5. Research roadmap and open questions](docs/research-roadmap.md#5-research-roadmap-and-open-questions)
  - <a id="research-tracks-and-current-priority"></a>[5.1. Research tracks and current priority](docs/research-tracks.md#51-research-tracks-and-current-priority)
    - [5.1.1. Current research priority](docs/research-tracks.md#511-current-research-priority)
    - [5.1.2. Track A and Track B](docs/research-tracks.md#512-track-a-and-track-b)
  - <a id="61-p2--spectral-foundations-and-the-complex-resolvent-interface"></a>[5.2. P2 — Spectral foundations and the complex-resolvent interface](docs/research-roadmap.md#52-p2--spectral-foundations-and-the-complex-resolvent-interface)
  - <a id="63-p3--full-spectral-products-and-their-exact-zero-divisors"></a>[5.4. P3 — Full spectral products and their exact zero divisors](docs/research-roadmap.md#54-p3--full-spectral-products-and-their-exact-zero-divisors)
  - <a id="64-p4--a-confined-ammannbeenker-model-and-a-finite-intervention"></a>[5.5. P4 — A confined Ammann–Beenker model and a finite intervention](docs/research-roadmap.md#55-p4--a-confined-ammannbeenker-model-and-a-finite-intervention)
  - <a id="65-local-geometric-defects-and-relative-spectral-products"></a>[5.6. Local geometric defects and relative spectral products](docs/research-roadmap.md#56-local-geometric-defects-and-relative-spectral-products)
    - [5.6.1. Relative determinant identity — open research target](docs/research-roadmap.md#561-relative-determinant-identity--open-research-target)
  - <a id="66-certified-finite-patch-approximation-and-zero-response"></a>[5.7. Certified finite-patch approximation and zero response](docs/research-roadmap.md#57-certified-finite-patch-approximation-and-zero-response)
  - <a id="67-exploratory-objectives-zero-statistics-and-structural-constraints"></a>[5.8. Exploratory objectives: zero statistics and structural constraints](docs/research-roadmap.md#58-exploratory-objectives-zero-statistics-and-structural-constraints)
  - <a id="68-independent-statement-verification-and-research-interest-assessment"></a>[5.9. Independent statement verification and research-interest assessment](docs/research-roadmap.md#59-independent-statement-verification-and-research-interest-assessment)
  - <a id="69-l8a--quantitative-spectral-protection-under-coordinated-controls-open"></a><a id="69-l8a--quantitative-spectral-protection-under-coordinated-controls-verified-refinements-open"></a>[5.10. L8 — Deferred robustness and control refinements](docs/research-roadmap.md#510-l8--deferred-robustness-and-control-refinements)
    - [Dark–bright spectral splitting and control — Lean research roadmap](docs/bright-spectral-splitting-roadmap.md#darkbright-spectral-splitting-and-control--lean-research-roadmap)
  - <a id="610-l9--independently-controllable-spectrally-protected-localized-qubits-open"></a>[5.11. L9 — Independently controllable spectrally protected localized qubits (open)](docs/research-roadmap.md#511-l9--independently-controllable-spectrally-protected-localized-qubits-open)
    - [L9 — Independently controllable spectrally protected localized qubits](docs/multi-qubit-roadmap.md#l9--independently-controllable-spectrally-protected-localized-qubits)
      - [Remaining leakage and robustness questions](docs/multi-qubit-roadmap.md#remaining-leakage-and-robustness-questions)
- <a id="7-research-methodology-and-maintenance-rules"></a>[6. Research methodology and maintenance rules](docs/maintenance-rules.md#6-research-methodology-and-maintenance-rules)
  - [6.1. Scientific record and navigation](docs/maintenance-rules.md#61-scientific-record-and-navigation)
  - [6.2. Roadmap policy: remaining work only](docs/maintenance-rules.md#62-roadmap-policy-remaining-work-only)
  - [6.3. Verification and Palomar packaging](docs/maintenance-rules.md#63-verification-and-palomar-packaging)
  - [6.4. Plain English and scientific documentation](docs/maintenance-rules.md#64-plain-english-and-scientific-documentation)
- [7. References](#7-references)

<a id="executive-summary"></a>

<a id="research-overview-and-main-results"></a>

## 1. Research overview and main results

[↑ Back to table of contents](#table-of-contents)

The following sections present the nine results registered with Palomar, followed by the tenth result on optimal gap-free leakage, verified in Lean and independently compared but not yet registered. The original scientific descriptions of the registered results are preserved to document their scope.

[↑ Back to table of contents](#table-of-contents)

<a id="first-palomar-result--exactly-two-localized-crossing-states"></a>
<a id="exactly-two-localized-crossing-states"></a>

### 1.1. Exactly two localized crossing states

At a particular energy, the network has two localized wave patterns, which we call A and B. An earlier theorem, registered with Palomar on 6 November 2026 as [PALOMAR-2026-11-06-000012 (version 1)](https://palomar-registry.org/entry?id=PALOMAR-2026-11-06-000012&version=1), proved that these two patterns account for all independent states at that energy in the entire infinite network.

Further results proved in Lean establish that, at this special setting, no other real energy level lies within a distance of 1/128 of their common energy.

The exact multiplicity is the registered result; the quantitative baseline gap is a separate Lean-verified theorem.

[↑ Back to table of contents](#table-of-contents)

<a id="second-palomar-result--a-one-edge-change-splits-two-energy-levels-in-an-infinite-ammannbeenker-graph"></a>
<a id="a-one-edge-change-splits-two-energy-levels"></a>

### 1.2. A one-edge change splits two energy levels

One way to change the energies is to change a parameter that affects the first ring of the network. This raises or lowers the energy of A by exactly the parameter change, while leaving the energy of B unchanged. Both patterns remain exact eigenstates of the infinite system, without spreading outside their original localized forms. The spectral gap was proved at the original setting; for sufficiently small changes to this parameter, separation from the other energy levels also follows from the general eigenvalue-stability estimates already established in Lean.

Another way is to change the strength of a single edge connecting the two rings. Here the situation is more subtle. One combination of the original patterns, called the dark state, remains protected at the original energy. The other, called the bright state, responds to the change and interacts with the rest of the infinite network.

The second theorem, separately registered with Palomar on 23 November 2026 as [PALOMAR-2026-11-23-000017 (version 1)](https://palomar-registry.org/entry?id=PALOMAR-2026-11-23-000017&version=1), proves what actually happens in this second case. For a sufficiently small, nonzero edge change, there are exactly two distinct real energy levels represented by eigenvectors in a specified narrow range. One remains fixed, while the other moves upward when the edge is strengthened and downward when it is weakened. Each level has only one independent wave pattern.

The theorem also gives two precise numerical guarantees. The moving energy differs from the original energy plus one quarter of the edge change by no more than 112 times the square of that change. For a normalized wave at the moving energy, the size of the part extending beyond the original two-state space is at most 64 times the square root of 7, multiplied by the absolute size of the edge change.

This means that we can make the external part of the moving wave as small as desired while keeping the two energy levels distinct. These are exact results for the infinite system, not predictions from a simplified two-state model.

What happens if the edge change is temporary? Separate theorems, already proved in Lean, study an edge change applied for a period of time and then switched off. They give a bound on the wave's component outside the original two-state space: no more than 512 times the absolute size of the edge change, multiplied by the initial wave's size. This bound is independent of the duration of the pulse and of the time elapsed after switching it off.

These temporal conclusions are conditional: they assume that the supplied evolution preserves norms, preserves the operator's mathematical domain, and commutes with the relevant Hamiltonian during each stage. A general physical quantum propagator for this unbounded confined Hamiltonian has not yet been constructed. The later bounded plateau model has its own constructed full-space evolution (see [§§2.4.117–2.4.123](docs/natural-plateau-architecture.md)); that construction does not discharge the confined-model obligation.

The results fit together in a natural way. Changing the first-ring parameter offers an exact way to adjust the relative energies of the two original patterns without changing their shapes. Changing the connecting edge produces a genuine energy separation involving a bright-derived state, while the associated spreading into the infinite network can be kept small. The temporal results complement these spectral findings by showing that, under suitable evolution assumptions, the wave remains close to the original two-state space during and after a temporary edge change.

The exact signed spectral-splitting theorem is the second registered result; the baseline gap and conditional pulse bounds are not independently selected as standalone statements in the nine registered selections or the tenth candidate.

[↑ Back to table of contents](#table-of-contents)

<a id="third-result--exact-leakage-free-quantum-state-preparation-on-an-infinite-ammannbeenker-graph"></a>
<a id="exact-leakage-free-quantum-state-preparation"></a>

### 1.3. Exact leakage-free quantum state preparation

We study a particular infinite Ammann–Beenker network, an octagonal mathematical graph with a confining potential. At a special energy it supports two localized wave patterns, A and B. Their normalized sum is called the dark state, and their normalized difference the bright state. The result registered as [PALOMAR-2026-11-06-000012 (version 1)](https://palomar-registry.org/entry?id=PALOMAR-2026-11-06-000012&version=1) proves that the two patterns account for all independent states at the crossing energy, and the result registered as [PALOMAR-2026-11-23-000017 (version 1)](https://palomar-registry.org/entry?id=PALOMAR-2026-11-23-000017&version=1) proves that changing a single edge splits this energy while allowing a small part of the bright-derived wave to spread into the rest of the network.

The third registered theorem asks whether we can prepare any desired mixture of the dark and bright waves without any such spreading. The answer is yes, under two independently adjustable signed real controls. The first changes a common parameter on the eight vertices of the first ring, shifting the energy of A relative to B. The second changes eight genuine edges connecting corresponding sites on the two rings, all by the same amount. These edges are distinct and share no endpoints. Their combined effect leaves the dark state unchanged and shifts the bright energy by twice the edge-strength change. Both controls preserve the original two-state space exactly on the full infinite graph.

The controls change the state in different ways: one mixes the dark and bright amplitudes, while the other changes their relative phase. By applying three consecutive pulses of unit duration (edge control, first-ring control, edge control), we can start with the dark wave and reach any chosen normalized pair of complex dark and bright amplitudes, including the pure bright wave. The final state differs from the desired state only by a common phase of modulus one, which does not change the relative amplitudes or the physical ray. The accumulated phase is given explicitly. The pulse strengths can be chosen from the magnitudes and phases of the desired amplitudes.

The result concerns the actual infinite operator, not a numerical simulation or a two-state approximation. Lean constructs a continuous time-dependent state as two real square-summable graph vectors representing its real and imaginary parts. These vectors lie in the natural domain of the unbounded Hamiltonian at every time and satisfy the coupled full-graph Schrödinger equations during each open pulse interval. The total squared complex norm stays exactly one. The part of each vector outside the original localized two-state space is exactly zero throughout the protocol, including both switching times and the final state. No small-control assumption or pre-existing time-evolution map is required. The Hamiltonian may change discontinuously at the switches, so differentiability at the switching instants is not asserted.

This is an existence theorem for preparation from the dark state in this specified compact plane with independently tunable signed controls. It does not construct a general complex unitary propagator for arbitrary initial data on the infinite graph, prove phase-sensitive equality without a common phase, claim an optimal number of controlled edges, or establish experimental feasibility or originality. The earlier single-edge spectral-splitting theorem is a separate result.

**Palomar registration.** The third result was registered on 25 November 2026 as [PALOMAR-2026-11-25-000001 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-25-000001&version=1). Full Lean verification, independent statement comparison and Challenge renderability passed. The automated editorial review reported no identified problems with the selected statements, their presentation or their research relevance. The first two Palomar registrations remain unchanged. Registration establishes mechanical verification of selected statements, not human peer review, novelty or experimental feasibility.

[↑ Back to table of contents](#table-of-contents)

<a id="spectral-protection-during-coordinated-control"></a>

### 1.4. Spectral protection during coordinated control

An infinite Ammann–Beenker network is a mathematical graph with octagonal geometry. In this particular network, two localized wave patterns share a special energy, as established in [PALOMAR-2026-11-06-000012 (version 1)](https://palomar-registry.org/entry?id=PALOMAR-2026-11-06-000012&version=1). [PALOMAR-2026-11-23-000017 (version 1)](https://palomar-registry.org/entry?id=PALOMAR-2026-11-23-000017&version=1) describes how changing a single edge splits their energy. [PALOMAR-2026-11-25-000001 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-25-000001&version=1) shows how two coordinated controls can prepare any normalized mixture of the two patterns, up to a common phase, without leakage. The present theorem asks whether their energies can also remain separated from all the other energies while those controls are active.

The first control changes a common onsite parameter on eight first-ring vertices by a signed amount δ. The second changes eight distinct inter-ring edges, with no shared endpoints, by a signed amount η. The two localized patterns span a space that both controls preserve exactly. Its two energy levels have midpoint E* + δ/2 + η, where E* is their original common energy, and half-spacing s = √(δ²/4 + η²). Both levels have genuine nonzero eigenvectors of the full infinite operator; they coincide only when both controls vanish. The orthogonal complement is also preserved on the natural operator domain.

At zero control, the certified gap around E* is 1/128. Write ρ = |δ| + 2|η| for the combined control size. The new theorem proves that if ρ/2 + s is less than 1/128, the complete real spectrum contains exactly the two controlled energies in the closed interval between them. Each is separated from every other real spectral energy by at least 1/128 − ρ/2 − s, which is strictly positive. Every eigenvector at either controlled energy lies entirely in the original localized space. The case of coincident energies at zero control is included.

Since s is at most ρ/2, the simpler condition ρ < 1/128 also guarantees protection, with separation at least 1/128 − ρ. This includes either control acting alone, with |δ| < 1/128 or |η| < 1/256, respectively. These bounds are sufficient, not claimed optimal.

The result is proved in Lean for the full infinite operator with its confining potential and natural domain, not for a finite sample or a two-state approximation. It adds a quantitative energy gap to exact geometric decoupling. It provides a foundation for studying imperfect controls, but does not prove noise tolerance, arbitrary-strength protection, experimental feasibility or general quantum dynamics.

The research direction was conceived and directed by Alessandro Odasso, who is not a mathematician. According to the maintainer, AI generated the mathematical proofs and Lean formalizations under his direction. The originality and scientific significance of these results have not yet been independently assessed.

**Palomar registration.** The fourth result was registered on 26 November 2026 as [PALOMAR-2026-11-26-000015 (version 1)](https://palomar-registry.org/entry?id=PALOMAR-2026-11-26-000015&version=1).


[↑ Back to table of contents](#table-of-contents)

<a id="exact-protected-state-preparation-with-arbitrarily-weak-controls"></a>

### 1.5. Exact protected state preparation with arbitrarily weak controls

Can we prepare a chosen quantum state using very weak controls while keeping the two energy levels of its supporting space separated from the rest of an infinite network? For the particular confined Ammann–Beenker graph studied here, the answer is yes.

The first registered result, [PALOMAR-2026-11-06-000012 (version 1)](https://palomar-registry.org/entry?id=PALOMAR-2026-11-06-000012&version=1), establishes exactly two independent localized states at a common energy. A separate Lean theorem certifies a gap of 1/128 from all other real spectral energies at that setting. [PALOMAR-2026-11-23-000017 (version 1)](https://palomar-registry.org/entry?id=PALOMAR-2026-11-23-000017&version=1) shows how changing a single edge splits their energy. [PALOMAR-2026-11-25-000001 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-25-000001&version=1) establishes exact preparation without leakage using two coordinated controls, and [PALOMAR-2026-11-26-000015 (version 1)](https://palomar-registry.org/entry?id=PALOMAR-2026-11-26-000015&version=1) establishes spectral protection for sufficiently weak ideal controls. The new theorem brings exact preparation and spectral protection together.

The dark and bright states are the normalized sum and difference of the two original localized patterns. Starting from the dark state, choose any normalized complex superposition of these states, including either state alone. Also choose any positive control-strength limit ε and any fraction f strictly between zero and one of the certified gap to retain (for example, 99%). The theorem constructs three consecutive pulses of the same finite duration that reach the chosen state exactly up to a common phase of modulus one, which does not change the physical ray.

In each of the first and third pulses, all eight inter-ring edges are changed by a common signed amount, which may differ between the two pulses. The middle pulse changes a common onsite parameter at eight first-ring vertices. By making the pulses longer and reducing their strengths in inverse proportion, we preserve the desired rotation while making the combined control size |δ| + 2|η| at most ε, where δ is the onsite change and η the edge-strength change.

Throughout the protocol the state remains normalized, with exactly zero leakage outside the original two-state space, including at both switching times. In each of the three control settings, each of the two localized energy levels is separated from every real spectral energy outside those levels by at least f/128. Every eigenvector at either level is confined to the original space, and there are no other real spectral energies between them. The two levels may coincide when both controls vanish. The theorem gives an explicit duration and common phase.

This is an exact result for the unbounded Hamiltonian on the full infinite graph, not a two-state approximation or a finite simulation. The constructed state is continuous, its real and imaginary parts lie in the natural operator domain, and it satisfies the full Schrödinger equations on each open pulse interval. Differentiability at the switches is not asserted. The result does not claim a general full-space quantum propagator, arbitrary-target preparation at zero control strength, retention of the entire certified gap, robustness to noise or imperfect coordination, optimal pulse durations, or experimental feasibility.

The substantive proof and all 19 selected candidate propositions passed full Lean verification and independent statement comparison using the Lean default, NanoDa and con-ron kernels. Palomar mechanical verification and Challenge renderability passed, and the automated editorial review identified no blocking problem. Independent human peer review and assessment of novelty are not claimed.

**Palomar registration.** The fifth result was registered on 27 November 2026 as [PALOMAR-2026-11-27-000003 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-27-000003&version=1).

#### 1.5.1. Visual summary of the fifth theorem

<a id="visual-summary-of-the-fifth-theorem"></a>

[↑ Back to table of contents](#table-of-contents)

![Verified protected exact preparation: two compact rings, coordinated controls, quadratic confinement and protected energy levels](docs/figures/protected-exact-preparation.svg)

**Figure.** Schematic illustration of the verified protected exact-preparation protocol.
The central patch shows the actual two eight-site supports and the eight matched
inter-ring edges (magenta); the other central edges are gray and the exterior
neighbors are omitted. The quadratic baseline potential is supplemented by the
fixed crossing correction on the first ring. Three consecutive equal-duration
pulses act on the matched edges, the first-ring onsite values, and the matched
edges again. Pulse heights are illustrative and may be signed or zero. The
instantaneous plane energies shown correspond to each constant control setting;
after switching off the controls both return to the common energy E*.
The certified separation from all other real spectral energies is at least
f/128 in each setting, not the internal level spacing. The state is prepared
exactly from dark up to a common phase, with zero leakage throughout.
No noise robustness or differentiability at switches is asserted.

[↑ Back to table of contents](#table-of-contents)

<a id="an-isolated-double-eigenvalue-without-global-confinement"></a>

### 1.6. An isolated double eigenvalue without global confinement

Can two exactly localized states remain isolated in energy if the potential stops growing away from their center? For the specific infinite Ammann–Beenker graph studied here, the answer is yes. This result replaces the growing radial potential of the earlier theorems with a bounded potential that is constant far from the origin, while retaining the exact two-state degeneracy and a positive certified rest-energy gap.

The graph is defined by projecting admitted points of a four-dimensional integer lattice into the plane, using an octagonal acceptance window. Edges join admitted lattice points differing by a signed coordinate unit vector. The interaction L is the positive graph Laplacian with edge weight 1/16, acting on the real square-summable states of the entire infinite graph. No finite sample or artificial boundary is introduced.

The original onsite potential 1 + r², where r is the distance from the origin, is now truncated to V(r) = min(1 + r², C), with C = 4 + 2√2 (approximately 6.828). A fixed onsite correction of 17/16 + √2 is retained on the eight vertices of the first ring. The resulting Hamiltonian is a bounded self-adjoint operator defined on the whole real Hilbert space. Outside the seventeen vertices of the central sector, the onsite value is exactly C.

Two compact states, A and B, have alternating amplitudes +1 and −1 on their respective eight-site rings and vanish everywhere else. They are orthogonal, each has squared norm eight, and both are exact eigenvectors at E* = 13/4 + √2 (approximately 4.664). The theorem proves that the entire eigenspace at E* has dimension exactly two: every state at that energy is a linear combination of A and B. Moreover, every other energy in the full real spectrum lies at distance at least 1/122 from E*. This excludes not only other eigenvalues but also any non-discrete real spectral energies within the open protected window. The radius is a rigorous lower bound, not a claimed exact gap.

There is a useful comparison with the uniform reference operator C I + L, called the bulk here. Its entire real spectrum lies in [C, C + 1], strictly above E*. The actual Hamiltonian differs from this reference only by a perturbation supported on the central sector, whose range has dimension at most seventeen. The enclosure does not say that the bulk fills the interval or that the full Hamiltonian has no other levels below it.

Why is this interesting? Localized states in an infinite network need not depend on confinement throughout the network. Here a strictly local modification of a uniform background produces an exactly two-dimensional isolated energy space, with a quantitative guarantee valid on the full infinite graph. Unlike the earlier confined model, the proof does not require a compact resolvent or a discrete spectrum. This provides a mathematical starting point for investigating separated localized two-state systems in the same network. It does not yet establish multiple independently controllable qubits, state preparation for the plateau Hamiltonian, noise robustness, or experimental feasibility.

The substantive theorem and its supporting results have passed Lean and Mathlib verification. All 13 selected propositions passed independent Comparator verification using the Lean default, NanoDa and con-ron kernels. Palomar mechanical verification and Challenge renderability passed, and the automated editorial review identified no blocking problem. Neither independent human peer review nor a novelty or priority assessment is claimed.

**Palomar registration.** The sixth result was registered on 27 November 2026 as [PALOMAR-2026-11-27-000042 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-27-000042&version=1).

#### 1.6.1. Visual summary of the sixth theorem

<a id="visual-summary-of-the-sixth-theorem"></a>

[↑ Back to table of contents](#table-of-contents)

![Bounded plateau potential, two compact modes and full real spectral isolation](docs/figures/plateau-isolated-double-eigenvalue.svg)

**Figure.** Exact central ring geometry, capped quadratic onsite baseline and discrete first-ring correction. The central modes share E*, with a certified radius 1/122 free of other real spectral energies. The main energy axis shows the reference bulk enclosure; the protected window is magnified separately. The enclosure does not assert a filled spectrum.

[↑ Back to table of contents](#table-of-contents)

<a id="exact-spatial-replication-of-compact-localized-eigenstates"></a>

### 1.7. Exact spatial replication of compact localized eigenstates

Can the same two localized wave patterns occur arbitrarily many times in one infinite network, without spreading into the rest of it? For the specific octagonal Ammann–Beenker graph studied here, the answer is yes.

The network is built by projecting selected points of a four-dimensional integer lattice into the plane. Its graph Laplacian L assigns the same weight, 1/16, to each edge. Two known compact wave patterns, A and B, live on separate eight-site rings of a central seventeen-vertex patch. Their amplitudes alternate between +1 and −1 and vanish elsewhere. They have exact eigenvalues 3/16 and 1/4, respectively.

The new theorem proves that for any finite number N, we can find N copies of this patch arbitrarily far from the origin and farther apart than any prescribed separation. The copies include the complete surrounding candidate neighborhoods, with both present and absent vertices preserved. These neighborhoods do not overlap. This is possible because certain lattice translations move arbitrarily far in physical space while their displacement in the internal projection tends to zero.

Each copy carries the same two localized waves, with exactly the original amplitudes and eigenvalues. The eigenvector equations hold at every vertex of the infinite graph, even outside the patch, where the contributions cancel. Every copied wave has squared norm eight. The two waves in each copy, and all waves in different copies, are mutually orthogonal. Thus the construction gives 2N nonzero, mutually orthogonal compact eigenvectors on a single infinite graph. No artificial boundary, numerical approximation or global translation symmetry is assumed.

Why is this interesting? The earlier results established an isolated two-state system at one location. The new result proves that its underlying compact wave patterns can be replicated at arbitrarily many separated locations, providing a geometric and spectral foundation for placing local two-state systems on the same network. It does not yet make them degenerate, individually isolated or independently controllable qubits: the two Laplacian eigenvalues differ. Engineering distinct degenerate rest energies, proving spectral isolation and implementing local control are the next research goals.

Repetitivity of cut-and-project sets and compact localized states are established research topics. This result certifies their concrete combination for the specified graph and Laplacian, not a claim of priority or experimental feasibility. The full 129-module Lean/Mathlib library passed verification, and all 16 selected propositions passed independent comparison using the Lean default, NanoDa and con-ron kernels. Registered on 27 November 2026 as [PALOMAR-2026-11-27-000067 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-27-000067&version=1). No independent human peer review is claimed.

#### 1.7.1. Visual summary of the seventh theorem

<a id="visual-summary-of-the-seventh-theorem"></a>

[↑ Back to table of contents](#table-of-contents)

![Schematic of arbitrarily many separated copies of two compact localized waves, with exact Laplacian eigenvalues and orthogonal supports](docs/figures/recurrent-compact-mode-pairs.svg)

*Figure — Arbitrarily many certified disjoint recurring cells on one infinite graph. The exact ring geometry and signs are retained; positions are schematic. The two shared energies are those of the graph Laplacian alone, not of the plateau Hamiltonian. All 2N modes are mutually orthogonal; no degeneracy, isolation or control is claimed here.*

**Subsequent developments:** The seventh theorem description above is preserved verbatim from its registered package, including its historical research goals. The eighth result (§1.8) establishes local completeness, infinite multiplicity and the obstruction to individual spectral isolation on the natural plateau. The ninth (§1.9) establishes ideal spatially selective finite-family preparation without engineered degeneracy; the tenth candidate (§1.10) establishes sharp gap-free leakage bounds and exact nonlocal saturation. Distinct engineered degenerate rest energies remain a deferred alternative, not a prerequisite for the natural architecture.

[↑ Back to table of contents](#table-of-contents)

<a id="exact-local-completeness-and-infinite-global-multiplicity-of-compact-eigenstates"></a>

### 1.8. Exact local completeness and infinite global multiplicity of compact eigenstates

Can a small region of an infinite network have exactly two localized wave patterns, while the same two energies occur infinitely many times elsewhere? For the Ammann–Beenker graph studied here, the answer is yes.

We use the same infinite octagonal network and bounded Hamiltonian as in the sixth registered result. Its potential is constant outside the original central seventeen-site region, with value C = 4 + 2√2. No new remote wells are added. The seventh result showed that the central geometric pattern can recur arbitrarily far away, including its surrounding candidate vertices.

In each such remote seventeen-site cell, two waves, A and B, have alternating positive and negative amplitudes on separate eight-site rings and vanish everywhere else. Their energies are exactly C + 3/16 and C + 1/4. They are orthogonal and each has squared norm eight. The energy difference is 1/16.

The first new conclusion is local completeness: every nonzero eigenvector supported entirely inside a certified remote cell is a nonzero multiple of A or B, at its corresponding energy. There is no third eigenvector direction confined to those seventeen sites. The proof checks the equations on the infinite graph, including cancellation at exterior neighbors, rather than treating the cell as a disconnected finite network.

The second conclusion is infinite global multiplicity. For any finite number of cells and any prescribed separation, copies can be placed arbitrarily far away with disjoint complete candidate neighborhoods. All copied waves are mutually orthogonal. Hence each of the two energies has an infinite-dimensional eigenspace. The same holds for the uniform graph Laplacian with any constant potential, including zero.

This gives a third conclusion: a single remote cell cannot be spectrally isolated from all other replicas at the same energy. Even a distant orthogonal state can have exactly the same energy. A gap after excluding the entire corresponding eigenspace is a different question: any collective residual bound is at most 1/16, but no positive collective gap has been established. At energies outside the uniform bulk spectrum, the central defect can produce eigenspaces of dimension at most seventeen.

Why is this interesting? Exact local classification does not require global simplicity or isolated energy levels. Geometry distinguishes the cells even when energy alone cannot. The result concerns one specified graph and support class; it does not establish collective spectral isolation, a complete spectrum classification, quantum control or experimental feasibility.

All 150 substantive Lean modules and all 22 selected propositions have passed Lean/Mathlib and independent Comparator checks using the Lean default, NanoDa and con-ron kernels. Registry review and independent human peer review are not claimed.

#### 1.8.1. Visual summary of the eighth theorem

<a id="visual-summary-of-the-eighth-theorem"></a>

[↑ Back to table of contents](#table-of-contents)

![Local completeness in one recurrent cell and infinite multiplicity of the same two energies across remote cells](docs/figures/natural-plateau-local-completeness.svg)

*Figure — The unchanged canonical plateau has one central defect, with the isolated double energy E*, and no additional permanent remote wells. Every certified remote cell has exactly two supported eigenvector directions at E_A = C + 3/16 and E_B = C + 1/4. Both energies have infinite global multiplicity. The 1/16 internal splitting is not a collective gap. Positions are schematic; the bulk interval is an enclosure. See [the eighth result's selected statements](docs/natural-plateau-palomar.md).*

**Palomar registration.** The eighth result, **Exact Local Completeness and Infinite Global Multiplicity of Compact Eigenstates on an Infinite Ammann–Beenker Graph**, was registered on 28 November 2026 as [PALOMAR-2026-11-28-000052 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-28-000052&version=1). The registered formalization and its submitted files are preserved unchanged; the description above is retained verbatim as the pre-registration scientific description. Registration does not establish independent human peer review or scientific novelty.

[↑ Back to table of contents](#table-of-contents)

<a id="exact-simultaneous-leakage-free-preparation-of-localized-states"></a>

### 1.9. Exact simultaneous leakage-free preparation of localized states

Can we prepare different wave patterns at many separated locations of one infinite network at the same time, without any wave escaping its own local two-state space? For the particular Ammann–Beenker graph studied here, the answer is yes.

We use the same bounded Hamiltonian as in the sixth and eighth registered results, with constant potential C = 4 + 2√2 outside its original central region. No new permanent remote wells are introduced. The eighth result proves that certified remote seventeen-site cells carry two compact waves, A and B, at energies C + 3/16 and C + 1/4, and that each energy occurs with infinite multiplicity. An individual cell cannot be isolated in energy from all its replicas.

Nevertheless, ideal spatial controls can distinguish these cells exactly. In each selected cell, one signed control changes the onsite values on its eight first-ring vertices; another changes eight distinct matched edges between its two rings. Their operator norms are one and two before multiplication by their respective strengths. For any finite family whose complete candidate neighborhoods are disjoint, the sum of the local controls acts on each two-state space exactly as that cell's own controls plus the original Hamiltonian. Its orthogonal complement is preserved, and the original central crossing is unchanged. An undriven selected cell follows its known free evolution even while others are driven.

To prepare a state, start in the normalized sum of A and B, called dark. The normalized difference is called bright. Choose any normalized complex pair of dark and bright amplitudes separately in each cell. The theorem constructs three simultaneous unit-duration pulse intervals. The first and third combine an onsite offset of 1/16 with a signed edge control; the middle uses onsite control alone. The offset compensates the natural energy difference. The strengths are chosen independently for each cell.

Each local target is reached exactly up to its own explicitly determined phase of modulus one. Starting with a weighted sum of the normalized dark states, with real weights whose squares sum to one, the resulting full-network state is continuous, has unit squared norm and remains in the selected direct sum throughout, including switching times. Both real and imaginary components satisfy the full infinite-graph Schrödinger equations with one common Hamiltonian on each open pulse interval. No finite sample or approximate two-state dynamics is used.

The number of selected cells can be arbitrarily large but finite. These are orthogonal subspaces of one single-particle Hilbert space, not a tensor product of independent qubits. The separate endpoint phases can affect relative phases between cells and are not discarded. The theorem does not establish arbitrarily weak controls, collective spectral gaps, noise robustness, optimal resources or experimental feasibility.

All 150 substantive Lean modules and all 27 selected propositions have passed Lean/Mathlib and independent Comparator checks using the Lean default, NanoDa and con-ron kernels. Registry review, independent human peer review and assessment of scientific novelty are not claimed.

#### 1.9.1. Visual summary of the ninth theorem

<a id="visual-summary-of-the-ninth-theorem"></a>

[↑ Back to table of contents](#table-of-contents)

![Simultaneous preparation in arbitrarily many disjoint cells with independent three-interval controls and explicit local endpoint phases](docs/figures/natural-finite-preparation.svg)

*Figure — The rest potential and energy reference are unchanged from theorem 8; driven energies need not equal rest energies. Independently selected onsite and edge-control strengths act on disjoint remote cells during three common unit-time intervals. Each local target has its own retained phase. The central crossing is unchanged, and the normalized weighted direct-sum trajectory has exactly zero leakage throughout. This is not a tensor product. Placements are schematic. See [the ninth result's selected statements](docs/natural-finite-preparation-palomar.md).*

**Palomar registration.** The ninth result, **Exact Simultaneous Leakage-Free State Preparation in Arbitrarily Many Localized Two-State Subspaces of an Infinite Ammann–Beenker Graph**, was registered on 28 November 2026 as [PALOMAR-2026-11-28-000078 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-28-000078&version=1). The registered formalization and its submitted files are preserved unchanged; the description above is retained verbatim as the pre-registration scientific description. Registration does not establish independent human peer review or scientific novelty.

[↑ Back to table of contents](#table-of-contents)

### 1.10. Sharp gap-free leakage bounds and exact saturation on an infinite Ammann–Beenker graph

How fast can a perturbation destroy the localization of a quantum state on an infinite Ammann–Beenker graph? Can that speed actually be reached? For the class of perturbations studied here, both questions now have exact answers.

We use the same bounded Hamiltonian as in the sixth, eighth and ninth registered results. Select any finite family of certified, separated recurrent cells on the unchanged plateau. Each cell has two compact localized modes. Together they define a subspace of the full infinite state space. Start with a normalized state entirely in that subspace. The ideal Hamiltonian may change between successive control intervals, but it preserves the selected subspace on each interval.

Now add a fixed bounded real symmetric perturbation P. It acts on both real and imaginary components of the quantum state. Write Π for the orthogonal projection onto the selected subspace and Q = I − Π for the projection onto its complement. The leakage weight L(t) is the probability outside the selected subspace at elapsed time t; the retained weight is 1 − L(t). Leakage can include other wave patterns inside the same cells. It need not mean spatial escape from their vertices.

Only the part QPΠ of the perturbation couples the selected subspace to its complement. Its operator norm ε = ‖QPΠ‖ is the effective coupling strength, which is no larger than ‖P‖. By constructing the actual full-space evolution and controlling its leakage derivative on every control interval, the proof establishes

    L(t) ≤ sin²(εt),    retained weight ≥ cos²(εt),    when 0 ≤ εt ≤ π/2.

These bounds hold throughout the finite protocol, including switching times. At every elapsed time in that protocol, leakage is at most min(1, ε²t²). If ε is zero, no leakage occurs, even if the perturbation changes the state within the selected subspace. No positive spectral gap is needed.

The final part establishes exact attainability on the infinite graph itself. For any certified remote cell, recurrence supplies another cell beyond any prescribed separation, with disjoint complete candidate neighborhoods. Choose their normalized first-ring modes a and b, which have exactly the same energy C + 3/16, where C = 4 + 2√2. Select only the first cell's two-state subspace. A static symmetric exchange of strength ε > 0 maps a to εb and b to εa, vanishing on their common orthogonal complement. It has rank two, and both its full operator norm and its effective leakage coupling equal ε.

Starting from a, the actual infinite-space evolution under this exchange and the original Hamiltonian has escaped weight exactly sin²(εt) and retained weight exactly cos²(εt) for every t ≥ 0. At π/(2ε), the state is entirely in b, up to a phase. Thus no smaller universal leakage bound is possible on the stated first-quarter-period interval, and complete escape cannot occur sooner at the same effective coupling strength.

The exchange is nonlocal: it directly couples distant modes, rather than representing a nearest-neighbor bond defect. The theorem concerns subspace leakage, not fidelity to a particular target, arbitrary complex self-adjoint perturbations or experimental feasibility. General subspace speed limits have precedents in the literature; the contribution studied here is their exact realization and formal certification on this particular infinite graph.

All 156 substantive Lean modules have passed Lean/Mathlib checking. All 31 selected propositions have passed independent Comparator checking with the Lean default, NanoDa and con-ron kernels. Palomar registry review and registration, independent human peer review and assessment of scientific novelty are not claimed. Sections 2.4.119–2.4.123 of the mathematical foundations chapter give the precise hypotheses, proofs and literature context.

#### 1.10.1. Visual summary of the tenth theorem

[↑ Back to table of contents](#table-of-contents)

![Schematic exchange between equal-energy remote modes and exact sine-squared leakage and cosine-squared retention up to complete transfer](docs/figures/natural-optimal-leakage.svg)

*Figure — Above: a selected two-state cell and a disjoint equal-energy replica, coupled by the nonlocal rank-two exchange P. The circles show only the alternating first-ring mode amplitudes; they are not a drawing of the complete graph. Below: the universal upper bound on leakage and lower bound on retention for 0 ≤ εt ≤ π/2. The explicit exchange attains both curves, reaching complete transfer at εt = π/2. Beyond this time the sine-squared law describes the example, not a universal upper bound. See [the sharp bound](docs/natural-plateau-architecture.md#24122-angular-comparison-and-optimal-leakage-bound) and [the saturation theorem](docs/natural-plateau-architecture.md#24123-exact-saturation-on-the-infinite-graph).*

[↑ Back to table of contents](#table-of-contents)

<a id="references"></a>

<a id="10-references"></a>

## 7. References

[↑ Back to table of contents](#table-of-contents)

These references provide scientific and formalization context.

- M. Ö. Oktel. [Strictly localized states in the octagonal Ammann–Beenker quasicrystal](https://doi.org/10.1103/PhysRevB.104.014204). DOI: `10.1103/PhysRevB.104.014204`.
- M. Röntgen, C. V. Morfonios, P. Schmelcher. [Compact localized states and flat bands from local symmetry partitioning](https://doi.org/10.1103/PhysRevB.97.035161). DOI: `10.1103/PhysRevB.97.035161`.
- James J. Walton. [A characterisation of linear repetitivity for cut and project sets with general polytopal windows](https://doi.org/10.1016/j.indag.2024.03.003). DOI: `10.1016/j.indag.2024.03.003`.
- F. P. M. Beenker. [Algebraic theory of non-periodic tilings of the plane by two simple building blocks: a square and a rhombus](https://pure.tue.nl/ws/files/4269555/253166.pdf).
- [Mathlib4 — Lean mathematical library](https://github.com/leanprover-community/mathlib4).

[↑ Back to table of contents](#table-of-contents)
