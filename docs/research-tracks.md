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
architecture roadmap](multi-qubit-roadmap.md). The priority optimal gap-free leakage question has been resolved in Lean; see [§2.4.119](natural-plateau-architecture.md#4119-bounded-orthogonal-projection-for-finite-families). The immediate task is documentation review and assessment of a prospective independent selection. Track A is paused, not
cancelled; all its verified results and open objectives are retained.
L6 and imperfect-control refinements L8b–L8e are deferred while L9 is explored.

<a id="research-track-comparison"></a>

<a id="812-track-a-and-track-b"></a>

### 5.1.2. Track A and Track B

[↑ Back to table of contents](../README.md#table-of-contents)

| Track | Question | Status and next steps |
| --- | --- | --- |
| **A — Spectral geometry and analytic zeros (original program)** | How do local changes affect the full infinite-operator spectrum and the zeros of its canonical products? | **Paused.** Extensive formal results (§§2.2–2.4, 5.2–5.5); open cofactor and isolation certificates, relative determinant identities, certified finite-patch estimates and exploratory zero statistics (§§5.4, 5.6–5.8). |
| **B — Localized modes and coherent control (emergent program)** | Can local graph controls manipulate the dark/bright states of the same infinite Hamiltonian? | L1–L5 verified; L5 registered. **L7 registered.** **L7a complete** (§§2.4.99–2.4.100); **L7b complete at the algebraic level** (§§2.4.100–2.4.101): exact matrix, full Lie generation and constructive Euler state reachability. **L7c.1–4 complete for compact-plane preparation** (§§2.4.102–2.4.105): exact single-axis trajectories, phase-weighted rotations, continuous three-pulse dynamics and arbitrary normalized target preparation from dark up to global phase, with zero leakage at all times. General full-space dynamics for the original unbounded confined model remain open; bounded plateau evolution is now constructed (§2.4.117). **L8a.1 is verified** (§2.4.106): exact control norms and bounded decomposition. **L8a.2 is verified** (§2.4.107): exact plane energies and natural-domain reduction. **L8a.3 is verified** (§2.4.108): quantitative exterior exclusion in the full real spectrum. **L8a.4 is verified** (§2.4.109): explicit positive cluster isolation under small ideal controls. **Centered spectral protection is registered** (§2.4.110): a larger sufficient control region and stronger gap. **Exact protected preparation with arbitrarily weak controls is registered** (§2.4.111); all 19 selected propositions passed independent comparison. Further refinements and robustness questions remain open (§5.10); **L9.1 is registered** (§2.4.112): bounded plateau, exact double eigenvalue, full real gap ≥ 1/122 and finite-rank defect; all 13 selected propositions passed independent comparison. Registered on 27 November 2026 as [PALOMAR-2026-11-27-000042 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-27-000042&version=1). **L9 remains the active research priority** (§5.11); L9.2 recurrence and exact orthogonal compact-mode replication are Lean-verified, independently compared and registered (§2.4.113; [PALOMAR-2026-11-27-000067 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-27-000067&version=1)); L9.3 exact local completeness of the natural nondegenerate A/B pairs on the existing plateau is Lean-verified for the seventeen-site recurrent cells. L9.4 infinite multiplicity and the obstruction to individual gaps, L9.5 spatially selective reduction, L9.6 simultaneous exact preparation for arbitrary finite families and L9.7 bounded evolution with finite-time leakage and retention estimates are Lean-verified ([§§2.4.114–2.4.118](natural-plateau-architecture.md)). All 22 selected propositions of the [eighth result](natural-plateau-palomar.md), covering L9.3–L9.4, passed independent comparison; registered as [PALOMAR-2026-11-28-000052 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-28-000052&version=1). The [ninth registered result](natural-finite-preparation-palomar.md) selects the verified finite-family preparation and exact spatial controls; all 27 selected propositions passed independent comparison, and the result is registered as [PALOMAR-2026-11-28-000078 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-28-000078&version=1). The bounded finite-family projection and complement algebra, norm budget, contractions, exact range, ideal-Hamiltonian commutation and constant-Hamiltonian finite-family quadratic leakage and retention are Lean-verified ([§2.4.119](natural-plateau-architecture.md#4119-bounded-orthogonal-projection-for-finite-families)); recursive piecewise evolution, matching, local continuity, weight conservation and cumulative quadratic leakage and retention on every segment are also Lean-verified; continuous global time gluing with open-interval equations is also Lean-verified; global uniqueness and cumulative stability are also Lean-verified. The effective escape block, norm contraction and exact leakage flux are Lean-verified; the effective absolute differential inequality on every open protocol interval is also Lean-verified. Exact zero-coupling confinement and finite-family specialization are also Lean-verified. The angular comparison, sharp sinusoidal leakage bound and exact saturation on the infinite graph by a bounded static real symmetric exchange are Lean-verified (§2.4.119). Local-perturbation saturation and arbitrary complex self-adjoint extensions are open. Collective spectral gaps, weak-control refinements and long-time robustness remain open. The engineered distinct degenerate energies remain a deferred alternative. The original **L6** single-edge approximate control is kept for later. |

Track B emerged from the verified graph geometry and spectral splitting,
but quantum control is **not a prerequisite** for completing Track A.
L7 now proves exact normalized target preparation from dark under coordinated controls; the distinct L6 single-edge approximate preparation theorem remains open.
L8a's static protection objective is verified (§§2.4.106–2.4.110), including a stronger centered estimate. The spectral-protection result passed independent statement verification and was registered on 26 November 2026 as [PALOMAR-2026-11-26-000015 (version 1)](https://palomar-registry.org/entry?id=PALOMAR-2026-11-26-000015&version=1). Variable-duration preparation with simultaneous energetic protection is Lean-verified and independently compared (§2.4.111). Registered on 27 November 2026 as [PALOMAR-2026-11-27-000003 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-27-000003&version=1). Palomar mechanical verification and Challenge renderability passed, and the automated editorial review identified no blocking problem. Further refinements and imperfect controls remain research directions (§5.10).
See the [localized-mode control roadmap](bright-spectral-splitting-roadmap.md)
and the preserved [single-edge research note](edge-control-reachability.md).
The detailed Lean-module catalogue and all existing theorem descriptions
remain accessible from the [main table of contents](../README.md#table-of-contents).

