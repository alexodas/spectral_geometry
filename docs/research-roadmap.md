## 5. Research roadmap and open questions

[↑ Back to table of contents](../README.md#table-of-contents)

The project has two complementary research tracks based on the same verified geometric and spectral foundations. This chapter lists remaining research milestones, not completed results. See [Chapter 1](../README.md#1-research-overview-and-main-results) and the [canonical Lean module catalogue](building-and-verification.md#41-canonical-lean-module-catalogue) for the scientific record.

**Current priority:** Track B (B1–B5). Track A is paused, not cancelled; B6–B9 are deferred. The designated deterministic target [B3.1.2](work-in-progress.md#21-current-target-theorem), quantitative availability of protected cells, has been attained and is retained in Chapter 2 pending author-directed consolidation. Its statistical extension remains open; no new mathematical target has been designated. Exact finite-support protection is consolidated in [§1.11](../README.md#111-exact-protection-against-localized-defects-on-an-infinite-ammannbeenker-graph). Other research objectives remain open. Milestone identifiers A1–A6, B1–B9 (including B3.1, B3.1.2–B3.1.7 and B5.1–B5.6) and C1–C3 remain stable and do not prescribe an execution order. Select targets in accordance with [§6.5](maintenance-rules.md#65-scientific-significance-and-mathematical-distinctiveness).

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

- [ ] Compare the precise results of both tracks with the relevant specialist literature and obtain independent expert assessment of interest and novelty. For Track B this includes the confined multiplicity-two crossing, the natural finite-family architecture and the completed sharp gap-free leakage and exact finite-support protection results, including precedents for subspace speed limits, compact-mode recurrence and the specific infinite-graph realization. Do not claim priority or hardware feasibility from formal verification alone.

Keep proof checking, independent comparison, registry review and independent human scientific assessment distinct under [§6.3](maintenance-rules.md#63-verification-and-palomar-packaging) and [§6.5](maintenance-rules.md#65-scientific-significance-and-mathematical-distinctiveness).
