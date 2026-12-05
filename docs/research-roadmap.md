## 5. Research roadmap and open questions

[↑ Back to table of contents](../README.md#table-of-contents)

The project has two complementary research tracks based on the same verified geometric and spectral foundations. This chapter lists remaining research milestones, not completed results. See [Chapter 1](../README.md#1-research-overview-and-main-results) and the [canonical Lean module catalogue](building-and-verification.md#41-canonical-lean-module-catalogue) for the scientific record.

**Current priority:** Track B. The author has selected the initial constructive [B11](multi-qubit-roadmap.md#b11--exact-geometry-induced-entanglement) objective as the [current target](work-in-progress.md#21-current-target-theorem), after the completed remote part of [B10](multi-qubit-roadmap.md#b10--tensor-product-quantum-registers). [B1](multi-qubit-roadmap.md#b1--collective-spectral-environment) remains open, deferred relative to this target. [B12](multi-qubit-roadmap.md#b12--inflation-induced-high-fidelity-entangling-gates), B13 and B14 remain prospective follow-on objectives. B1 is a renewed scientific priority, not a prerequisite for B11 or B12. Its purpose is to discover whether spectral separation can supplement geometric invariance and open additional interaction mechanisms. A positive gap, a one-sided gap, a certified absence of isolation, or a rigorous partial result can all inform the next stage. If B1 becomes disproportionate to its expected contribution, proceed to B11 and return to B1 when useful; reassess the order as results emerge under §6.6. B2–B5 remain complementary (B5 is an alternative architecture), Track A is paused, not cancelled, and B6–B9 remain deferred. The deterministic part of B3.1.2 is consolidated in [§1.12](../README.md#112-quantitative-availability-of-protected-cells-on-an-infinite-ammannbeenker-graph); its statistical extension remains open. The exact leakage characterization is consolidated in [§1.13](../README.md#113-exact-leakage-coupling-and-local-cancellation-on-an-infinite-ammannbeenker-graph). Exact finite-support protection is consolidated in [§1.11](../README.md#111-exact-protection-against-localized-defects-on-an-infinite-ammannbeenker-graph). [B3.1.5](multi-qubit-roadmap.md#b315--geometry-induced-protection-under-quasiperiodic-perturbations) remains a prospective quadratic internal-space coupling law and finite-radius estimate. The two-qubit foundations and exact product preparation are consolidated in [§1.14](../README.md#114-exact-two-qubit-product-state-preparation-without-leakage-on-an-infinite-ammannbeenker-graph); the [fifteenth theorem](../README.md#115-exact-product-state-preparation-of-arbitrarily-large-finite-quantum-registers-on-an-infinite-ammannbeenker-graph) establishes the arbitrary finite register. Optional central-cell inclusion remains open. The designated B11 target is limited to the explicit nonmonotone radial construction and the exact tunable phase pulse; other B11 obligations remain open. Within [B11](multi-qubit-roadmap.md#b11--exact-geometry-induced-entanglement), the agreed initial scientific objective is a phase-only, continuously tunable entangling pulse for two already certified remote cells, preserving all four logical occupation probabilities and exact localization throughout. Investigate platform-independent sufficient interaction conditions constrained by physically motivated mechanisms, without assuming that a change to the original one-particle operator alone creates a two-particle interaction. Other milestones remain prospective and subject to the research workflow. Existing identifiers A1–A6, B1–B9 (including their sub-milestones) and C1–C3 remain stable; new identifiers B10–B14 do not impose a mandatory execution order. Select targets in accordance with [§6.5](maintenance-rules.md#65-scientific-significance-and-mathematical-distinctiveness).

- [5.1. Track A — Spectral geometry and analytic zeros](research-tracks.md#51-track-a--spectral-geometry-and-analytic-zeros)
- [5.2. Track B — Localized modes and coherent control](multi-qubit-roadmap.md#52-track-b--localized-modes-and-coherent-control)
- [Shared work (A + B)](#shared-work-a--b)

### Shared work (A + B)

[↑ Back to table of contents](../README.md#table-of-contents)

These activities support both tracks when needed; they are not a third research track. The original confined model and the bounded plateau have distinct operator and domain obligations.

#### C1 — Complex operator foundation

**Conditional.** Required by A1 and, where applicable, B6.

- [ ] Construct the required complexification of the confined operator and its natural domain, and relate it to the verified real spectral data. Reuse this foundation where applicable to Track B's confined propagator; it does not block the already verified bounded plateau dynamics.

#### C2 — Conditional geometric refinements

**Conditional.** Undertake only where an application requires these properties.

- [ ] Prove a uniform vertex-separation estimate if needed for sharper
  geometric estimates; it is not a prerequisite for the established
  summability and full-product application.
- [ ] Formalize global rotational symmetry, polygonal tiling coverage and
  aperiodicity when these properties are part of a claimed application.
  The present spectral theorem is about the explicitly defined graph.

#### C3 — Independent verification and scientific assessment

**Ongoing, not a proof obligation.** Registry acceptance and mechanical verification do not establish mathematical novelty or experimental relevance.

- [ ] Compare the precise results of both tracks with the relevant specialist literature and obtain independent expert assessment of interest and novelty. For Track B this includes the confined multiplicity-two crossing, the natural finite-family architecture and the completed sharp gap-free leakage, finite-support protection, quantitative protected-cell availability and exact local leakage-coupling results, including precedents for subspace speed limits, compact-mode recurrence, local cancellation and the specific infinite-graph realization. In particular, assess the graph-dependent 40-edge characterization and the different 17- and 5-dimensional cancellation spaces separately from the general Gram and variance identities. For the fourteenth and fifteenth theorems and B10–B14, assess standard noninteracting many-particle lifting separately from model-specific register preparation, diagonal interaction classification, bipartite logical observables, cut-and-project Fourier approximation, optical-cavity and altermagnetic mechanisms, and Ammann-bar pair geometry. For B1, assess the finite-patch spectral certification methods of Hege, Moscolari and Teufel (2022 and 2024/2025), distinguishing a direct algorithmic application from a new graph-specific spectral result, a new certified isolation or non-isolation criterion, and a Lean formalization of the certification method. Do not equate one-particle spectral computability with a decision procedure for the general interacting many-body gap problem. Compare periodic alternatives and resource assumptions; these are prospective literature and significance assessments, not evidence of novelty. Do not claim priority or hardware feasibility from formal verification alone.

Keep proof checking, independent comparison, registry review and independent human scientific assessment distinct under [§6.3](maintenance-rules.md#63-verification-and-palomar-packaging) and [§6.5](maintenance-rules.md#65-scientific-significance-and-mathematical-distinctiveness).
