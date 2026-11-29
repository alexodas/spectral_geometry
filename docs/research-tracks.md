<a id="research-tracks-and-current-priority"></a>

<a id="81-research-tracks-and-current-priority"></a>

## 5.1. Research tracks and current priority

[↑ Back to table of contents](../README.md#table-of-contents)

The project has **two complementary research tracks**, not a replacement
of its original goals:

<a id="current-research-priority"></a>

<a id="811-current-research-priority"></a>

### 5.1.1. Current research priority

[↑ Back to table of contents](../README.md#table-of-contents)

**Current research priority:** Track B, specifically the [L9 multi-qubit
architecture roadmap](multi-qubit-roadmap.md). The priority optimal gap-free leakage question has been resolved in Lean; see [the optimal gap-free leakage result](../README.md#110-sharp-gap-free-leakage-bounds-and-exact-saturation-on-an-infinite-ammannbeenker-graph). The [tenth candidate](natural-optimal-leakage-palomar.md) passed independent comparison; final documentation review precedes submission. Track A is paused, not
cancelled; all its verified results and open objectives are retained.
L6 and imperfect-control refinements L8b–L8e are deferred while L9 is explored.

<a id="research-track-comparison"></a>

<a id="812-track-a-and-track-b"></a>

### 5.1.2. Track A and Track B

[↑ Back to table of contents](../README.md#table-of-contents)

| Track | Question | Status and next steps |
| --- | --- | --- |
| **A — Spectral geometry and analytic zeros (original program)** | How do local changes affect the full infinite-operator spectrum and the zeros of its canonical products? | **Paused.** Extensive formal results (see §§5.2–5.5 and the Lean module catalogue); open cofactor and isolation certificates, relative determinant identities, certified finite-patch estimates and exploratory zero statistics (§§5.4, 5.6–5.8). |
| **B — Localized modes and coherent control (emergent program)** | Can graph controls manipulate compact localized states of the same infinite Hamiltonian? | **Current program.** Exact crossing, splitting, preparation and protection are documented in [the graph geometry and exact crossing results](../README.md#11-exactly-two-localized-crossing-states), [the signed spectral splitting result](../README.md#12-a-one-edge-change-splits-two-energy-levels) and [the coordinated preparation and protection results](../README.md#13-exact-leakage-free-quantum-state-preparation); bounded plateau and recurrence in [the bounded plateau result](../README.md#16-an-isolated-double-eigenvalue-without-global-confinement) and [the compact-mode recurrence result](../README.md#17-exact-spatial-replication-of-compact-localized-eigenstates); natural remote architecture in [the natural remote architecture and preparation results](../README.md#18-exact-local-completeness-and-infinite-global-multiplicity-of-compact-eigenstates). The gap-free leakage bound and exact nonlocal saturation are Lean-verified ([the optimal gap-free leakage result](../README.md#110-sharp-gap-free-leakage-bounds-and-exact-saturation-on-an-infinite-ammannbeenker-graph)). Open questions: collective gaps, weak remote controls, local perturbations and long-time robustness; see [§§5.10–5.11](research-roadmap.md). The original L6 objective and engineered architecture remain deferred. |

Track B emerged from the verified graph geometry and spectral splitting,
but quantum control is **not a prerequisite** for completing Track A.
The nine registered results are summarized in [Chapter 1](../README.md#1-research-overview-and-main-results); the scientific record and module catalogue provide the detailed verification scope. The newer optimal leakage result passed Lean and independent Comparator checking for all 31 selected propositions, but is not yet registered.
See the [localized-mode control roadmap](bright-spectral-splitting-roadmap.md)
and the preserved [single-edge research note](edge-control-reachability.md).
The detailed Lean-module catalogue and all existing theorem descriptions
remain accessible from the [main table of contents](../README.md#table-of-contents).

