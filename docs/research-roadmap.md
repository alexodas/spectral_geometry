## 5. Research roadmap and open questions

[↑ Back to table of contents](../README.md#table-of-contents)

The project has two complementary research tracks based on the same verified geometric and spectral foundations. This chapter lists remaining research milestones, not completed results. See [Chapter 1](../README.md#1-research-overview-and-main-results) and the [canonical Lean module catalogue](building-and-verification.md#41-canonical-lean-module-catalogue) for the scientific record.

**Current priority:** Track B. The remote finite register of [B10](multi-qubit-roadmap.md#b10--tensor-product-quantum-registers) and the initial exact radial entanglement objective of [B11](multi-qubit-roadmap.md#b11--exact-geometry-induced-entanglement) are consolidated in the fifteenth and [sixteenth theorem](../README.md#116-exact-phase-controlled-entanglement-through-radial-interactions-on-an-infinite-ammannbeenker-graph), respectively. The parallel identical-pair objective of B11 is consolidated in the [seventeenth theorem](../README.md#117-exact-simultaneous-preparation-of-arbitrarily-many-independent-identical-entangled-pairs-without-leakage-on-an-infinite-ammannbeenker-graph). The author-designated local-unitary part of [B11.1](multi-qubit-roadmap.md#b111--interaction-classification-and-obstructions) is consolidated as the [eighteenth theorem](../README.md#118-exact-independent-single-qubit-unitary-control-in-arbitrarily-large-quantum-registers-including-entangled-states-without-leakage-on-an-infinite-ammannbeenker-graph). Exact arbitrary two-qubit pure-state preparation remains a complementary application, not a prerequisite for universal computation. The subsequent central objectives are [B13](multi-qubit-roadmap.md#b13--geometric-pairing-and-selective-coupling), selective entangling gates on a connected logical interaction graph, and [B14](multi-qubit-roadmap.md#b14--scalable-interacting-quantum-architecture), ideal universal circuit implementation and readout. The optional laboratory-frame ray-return extension and independent scientific assessment remain open. No new proof target has been designated; the other directions remain prospective. Remaining B11 questions also concern general interaction classification, monotone obstructions, radial resolution and physically motivated alternative interactions. [B1](multi-qubit-roadmap.md#b1--collective-spectral-environment) remains open, having been deferred for theorem 16; a positive gap, one-sided gap, certified absence of isolation or rigorous partial result can inform the next stage. [B12](multi-qubit-roadmap.md#b12--inflation-induced-high-fidelity-entangling-gates), B13 and B14 remain prospective. B2–B5 remain complementary (B5 is an alternative architecture), Track A is paused, not cancelled, and B6–B9 remain deferred. The deterministic part of B3.1.2 is consolidated in [§1.12](../README.md#112-quantitative-availability-of-protected-cells-on-an-infinite-ammannbeenker-graph); its statistical extension remains open. The exact leakage characterization is consolidated in [§1.13](../README.md#113-exact-leakage-coupling-and-local-cancellation-on-an-infinite-ammannbeenker-graph). Exact finite-support protection is consolidated in [§1.11](../README.md#111-exact-protection-against-localized-defects-on-an-infinite-ammannbeenker-graph). [B3.1.5](multi-qubit-roadmap.md#b315--geometry-induced-protection-under-quasiperiodic-perturbations) remains a prospective quadratic internal-space coupling law and finite-radius estimate. Optional central-cell inclusion remains open. Existing identifiers and priorities are preserved; the sequence is not mandatory and the author selects the next objective in accordance with [§6.5](maintenance-rules.md#65-scientific-significance-and-mathematical-distinctiveness).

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

- [ ] Compare the precise results of both tracks with the relevant specialist literature and obtain independent expert assessment of interest and novelty. For Track B this includes the confined multiplicity-two crossing, the natural finite-family architecture and the completed sharp gap-free leakage, finite-support protection, quantitative protected-cell availability and exact local leakage-coupling results, including precedents for subspace speed limits, compact-mode recurrence, local cancellation and the specific infinite-graph realization. In particular, assess the graph-dependent 40-edge characterization and the different 17- and 5-dimensional cancellation spaces separately from the general Gram and variance identities. For the fourteenth through eighteenth theorems and remaining B10–B14, assess standard noninteracting many-particle lifting and controlled-phase dynamics separately from model-specific register preparation and the proved radial parity decoder and exact repeated-motif parallel preparation. Assess the eighteenth theorem's concrete selective all-input unitary control, exact all-time invariance and uniform local resources separately from standard Euler synthesis and tensor lifting. Assess the known-state redundancy mechanism separately from fault tolerance. Compare the latter with periodic bipartite parity, designed isotropic potentials and cut-and-project arithmetic. Evaluate prospective diagonal interaction classification, cut-and-project Fourier approximation, optical-cavity and other mediated mechanisms, and Ammann-bar pair geometry. For B1, assess the finite-patch spectral certification methods of Hege, Moscolari and Teufel (2022 and 2024/2025), distinguishing a direct algorithmic application from a new graph-specific spectral result, a new certified isolation or non-isolation criterion, and a Lean formalization of the certification method. Do not equate one-particle spectral computability with a decision procedure for the general interacting many-body gap problem. Compare periodic alternatives and resource assumptions; these are prospective literature and significance assessments, not evidence of novelty. Do not claim priority or hardware feasibility from formal verification alone.

Keep proof checking, independent comparison, registry review and independent human scientific assessment distinct under [§6.3](maintenance-rules.md#63-verification-and-palomar-packaging) and [§6.5](maintenance-rules.md#65-scientific-significance-and-mathematical-distinctiveness).
