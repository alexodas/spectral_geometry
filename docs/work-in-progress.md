## 2. Work in progress

[↑ Back to table of contents](../README.md#table-of-contents)

This is a temporary chapter in which we accumulate the intermediate mathematical steps needed to reach the theorem currently designated by the author as the research target. Follow the [research workflow in §6.6](maintenance-rules.md#66-research-workflow). Each step should explain its purpose, assumptions, precise conclusion, dependencies and verification status. Distinguish conjectures and incomplete arguments from Lean-verified results.

When the target theorem has been established and verified, retain the acquired results here until the author explicitly requests that they be summarized in Chapter 1. Preserve the mathematical results and their references.

### 2.1. Current target theorem

**Designated research target — Track B, B3.1.2 only.** The author has selected [B3.1.2 — Quantitative availability of protected cells](multi-qubit-roadmap.md#b312--quantitative-availability-of-protected-cells) as the next research target.

**Scientific question.** The [eleventh theorem](../README.md#111-exact-protection-against-localized-defects-on-an-infinite-ammannbeenker-graph) guarantees arbitrarily many exactly protected recurrent cells outside any finite defect set, but gives no bound on how far one must search. Can we quantify how many protected cells are available within a specified finite physical region of the unchanged Ammann–Beenker graph?

**Provisional theorem target — Quantitative availability of protected cells.** Let N(R) denote the cardinality of a specified family of certified remote cells in a physical disk of radius R, with a precise boundary convention and disjoint complete candidate neighborhoods. Let F be a finite set of defect vertices, and consider fixed bounded real symmetric perturbations supported on F in the sense P = D_F P D_F, where D_F is the coordinate projection onto F. For an edge defect, include both endpoints in F.

- Establish a finite-family counting bound: if m defect vertices can meet the selected cells, seek at least max(0, N(R) − m) cells avoiding F. For edge defects, investigate endpoint counts and sharper incidence bounds where justified. Use the eleventh theorem to connect avoidance to exact dynamical protection of the surviving family.
- Investigate quantitative recurrence and packing for the actual cut-and-project geometry. Seek a lower bound on the number of selectable certified cells in a disk, or an explicit upper bound on a sufficient search radius for a prescribed number and separation of cells. Distinguish center counts from disjoint selectable families, and specify all boundary and geometric hypotheses.
- Determine under what explicit assumptions on the number, density and spatial distribution of defects a positive density of unaffected selectable cells survives. Treat adversarial and statistical assumptions separately. Do not infer a recurrence rate or positive density from the qualitative replication theorem alone.

**Dependencies and assessment.** Reuse exact recurrence, the natural plateau modes, ideal finite-family control, and the eleventh theorem's exact finite-support immunity. The elementary counting estimate is a starting point, not a claim of scientific novelty. Compare quantitative geometric consequences with the relevant literature under [§6.5](maintenance-rules.md#65-scientific-significance-and-mathematical-distinctiveness) before investing in formalization. The eventual theorem statement and feasible quantitative conclusions remain to be determined; any material revision requires the author's agreement.

**Status:** designated research target; no new result has yet been proved or formalized. B3.1.3–B3.1.7 and other open objectives remain outside the current target.

### 2.2. Intermediate steps

No steps recorded yet.
