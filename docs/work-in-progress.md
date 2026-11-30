## 2. Work in progress

[↑ Back to table of contents](../README.md#table-of-contents)

This chapter records the current author-designated research target and its intermediate mathematical results, following [§6.6](maintenance-rules.md#66-research-workflow).

### 2.1. Current target theorem

**Designated research target — B3.1.3 only: Exact characterization of leakage coupling.** See [the roadmap](multi-qubit-roadmap.md#b313--exact-characterization-of-leakage-coupling). The deterministic B3.1.2 result is consolidated in [§1.12](../README.md#112-quantitative-availability-of-protected-cells-on-an-infinite-ammannbeenker-graph); its [proof record](natural-quantitative-protected-cells.md) preserves the seven previous development steps.

**Scientific question.** Can we compute exactly how a bounded local or distributed perturbation couples a certified two-state cell to its orthogonal exterior, even when the perturbation acts on the active ring vertices? The eleventh and twelfth results avoid finite defects; here the goal is to characterize coupling when avoidance is not available. This provides the foundation for the prospective B3.1.5 finite-radius geometry-induced protection law.

**Provisional theorem — onsite coupling.** Use the actual infinite graph, unchanged bounded plateau, and a certified remote recurrent center j with two disjoint eight-vertex rings A_j and B_j. Let a_j,b_j denote the normalized compact modes (absolute amplitude 1/√8 on their respective rings); Π_j is their orthogonal-plane projection and Q_j = I−Π_j. For a bounded real function p on the vertices let P be multiplication by p, acting on both real and imaginary components. Prove the exact operator-norm identity

```math
\|Q_jP\Pi_j\|=\max\left\{\sqrt{\frac18\sum_{v\in A_j}(p(v)-\bar p_{A_j})^2},\sqrt{\frac18\sum_{v\in B_j}(p(v)-\bar p_{B_j})^2}\right\},\qquad
\bar p_S=\frac18\sum_{v\in S}p(v).
```

Characterize zero coupling if and only if p is constant separately on the two active rings, with no restriction outside them. The two constants may differ. Zero leakage does not imply unchanged ideal dynamics: the compressed operator can generate phase errors. No finite spatial support or spectral-gap assumption is required for this proposed identity.

**Provisional theorem — general local coupling and edges.** For a bounded real symmetric P, define r_A=Q_j P a_j and r_B=Q_j P b_j. Establish that the squared coupling norm is the largest eigenvalue of the positive semidefinite two-by-two Gram matrix of r_A,r_B, with the explicit candidate formula

```math
\varepsilon_j^2=\frac{\|r_A\|^2+\|r_B\|^2+
\sqrt{(\|r_A\|^2-\|r_B\|^2)^2+4\langle r_A,r_B\rangle^2}}{2}.
```

Derive residuals and necessary and sufficient zero-coupling constraints for concrete bounded symmetric edge perturbations, using actual adjacency and exterior cancellation. Specify whether each model changes adjacency hopping or weighted Laplacian terms (including diagonal changes); they are not interchangeable. Investigate sharp local estimates for simultaneous onsite and edge changes. Distinguish the generic rank-two algebra from the graph-specific constraints; do not infer a separate research-paper contribution from the generic identity alone.

**Dependencies and intended development.** Reuse the compact-mode normalization, translated ring geometry, actual family projections and complements, and theorem 10's leakage coupling. Planned checkpoints: (1) normalized support and projection action; (2) residuals and Gram formula for a bounded map; (3) onsite variance identity and iff characterization; (4) concrete edge residuals and cancellation conditions; (5) combined perturbation estimates and scope assessment. These are planned steps, not completed results. Preserve actual proof details in §2.2 as work progresses.

**Scientific context.** [Oktel (2021)](https://doi.org/10.1103/PhysRevB.104.014204) provides localized-state and perpendicular-space context for the octagonal vertex tight-binding model; [Koivusalo and Walton (2022)](https://doi.org/10.1090/tran/8633) provide background for cut-and-project recurrence. The generic projection and Gram calculations are supporting mathematics. The specific ring and edge constraints are intended to support the [subsequent B3.1.5 geometry-induced protection target](multi-qubit-roadmap.md#b315--geometry-induced-protection-under-quasiperiodic-perturbations), where the exact coupling may lead to a sharp spatial scaling law. A comprehensive novelty assessment remains open.

**Status:** designated by the author; no new Lean proof has been started or verified. B3.1.5 and the other unresolved milestones are not designated for formalization in this cycle.

### 2.2. Intermediate steps

None yet. Record each acquired result, its mathematical scope, dependencies and verification status here in accordance with §6.6.
