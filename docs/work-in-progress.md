## 2. Work in progress

[↑ Back to table of contents](../README.md#table-of-contents)

This is a temporary chapter in which we accumulate the intermediate mathematical steps needed to reach the theorem currently designated by the author as the research target. Follow the [research workflow in §6.6](maintenance-rules.md#66-research-workflow). Each step should explain its purpose, assumptions, precise conclusion, dependencies and verification status. Distinguish conjectures and incomplete arguments from Lean-verified results.

When the target theorem has been established and verified, retain the acquired results here until the author explicitly requests that they be summarized in Chapter 1. Preserve the mathematical results and their references.

### 2.1. Current target theorem

**Designated research target — Track B, B3.1.1–B3.1.2.** The author has selected [B3.1.1 — Exact protection against localized defects](multi-qubit-roadmap.md#b311--exact-protection-against-localized-defects) and [B3.1.2 — Quantitative availability of protected cells](multi-qubit-roadmap.md#b312--quantitative-availability-of-protected-cells) for the current research cycle.

**Scientific question.** Can exact spatial recurrence of the two compact modes on the unchanged canonical Ammann–Beenker plateau be used not only to avoid localized defects, but also to guarantee quantitatively the availability of protected two-state systems in bounded regions?

**Provisional theorem target — Exact and quantitative protection against localized defects.** Work with the canonical bounded plateau and a fixed bounded real symmetric perturbation supported on finitely many vertices or edges (including both endpoints of each perturbed edge). No perturbation-smallness assumption, additional static wells or positive spectral gap is intended.

- **B3.1.1:** Seek a proof that arbitrarily large finite families of separated recurrent cells can be selected outside the affected support, that the perturbation annihilates their full direct-sum plane and that this plane has exactly zero leakage throughout admissible ideal dynamics with the perturbation present, for arbitrary finite durations. Specify locality and separation assumptions; investigate compact or spatially decaying perturbations as complementary approximate-protection questions, not as exact annihilation claims.
- **B3.1.2:** For a certified disjoint family of N(R) cells in a physical disk of radius R, seek the lower bound max(0, N(R) − m) for the number unaffected by onsite defects on m vertices, with an appropriate endpoint or incidence bound for edge defects. Establish explicit recurrence or packing estimates for N(R), with a precise region and boundary convention. Investigate conditions on defect number, density and placement that guarantee a positive density of selectable protected cells; do not assume such a density from qualitative recurrence alone.

**Dependencies and assessment.** Reuse the seventh theorem's exact recurrence, the eighth theorem's remote plateau planes, the ninth theorem's finite-family reducing dynamics and the tenth theorem's leakage estimates where applicable. Following [§6.5](maintenance-rules.md#65-scientific-significance-and-mathematical-distinctiveness), examine the relevant literature before formalization and reassess which quantitative conclusions go beyond generic locality and known patch-frequency results. The intended contribution is a geometric availability and robustness result, not just the elementary avoidance of finitely supported defects. No claim of novelty, registry eligibility or successful verification is made at this stage.

**Status:** designated, not yet proved or formalized. The precise theorem statement and strength of the quantitative estimates remain research targets. B3.1.3–B3.1.7 remain prospective objectives outside the current designated scope.

### 2.2. Intermediate steps

No steps recorded yet.
