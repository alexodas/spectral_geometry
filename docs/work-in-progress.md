## 2. Work in progress

[↑ Back to table of contents](../README.md#table-of-contents)

This is a temporary chapter in which we accumulate the intermediate mathematical steps needed to reach the theorem currently designated by the author as the research target. Follow the [research workflow in §6.6](maintenance-rules.md#66-research-workflow). Each step should explain its purpose, assumptions, precise conclusion, dependencies and verification status. Distinguish conjectures and incomplete arguments from Lean-verified results.

When the target theorem has been established and verified, retain the acquired results here until the author explicitly requests that they be summarized in Chapter 1. Preserve the mathematical results and their references.

### 2.1. Current target theorem

**Designated research target — Track B, B3.1.1 only.** The author has selected [B3.1.1 — Exact protection against localized defects](multi-qubit-roadmap.md#b311--exact-protection-against-localized-defects) as the sole target of the current research cycle.

**Scientific question.** Can exact spatial recurrence of the compact modes on the unchanged canonical Ammann–Beenker plateau guarantee exact immunity to a fixed localized defect, including during ideal spatially selective control protocols?

**Provisional theorem target — Exact protection against localized defects.** Work with a fixed bounded real symmetric perturbation P whose spatial support is contained in a finite vertex set F, including both endpoints of any perturbed edges. A candidate precise locality condition is P = D_F P D_F, where D_F is the coordinate projection onto F. Finite operator rank alone is not a spatial locality condition. No perturbation-smallness assumption, additional static wells or positive spectral gap is intended.

- Seek arbitrarily large finite families of certified, separated recurrent cells whose full mode supports avoid F. Establish the precise geometric and locality assumptions.
- Prove that P annihilates the selected direct-sum plane, so that PΠ_S = 0 and the effective leakage coupling Q_S PΠ_S vanishes.
- Seek exact invariance and zero leakage for every initially supported state throughout any admissible finite piecewise-constant ideal control protocol with P present. As a stronger intended conclusion, show that the perturbed and unperturbed trajectories coincide, including at switching times, rather than merely remaining in the same plane. This would preserve the ideal preparation protocol and its phases.

**Dependencies and assessment.** Reuse the seventh theorem's exact recurrence, the eighth theorem's remote plateau planes, the ninth theorem's finite-family reducing dynamics and the tenth theorem's zero-coupling result where applicable. Assess the relevant literature and mathematical distinctiveness under [§6.5](maintenance-rules.md#65-scientific-significance-and-mathematical-distinctiveness). No claim of novelty, registry eligibility or successful verification is made at this stage.

**Status:** designated, not yet proved or formalized. First pursue exact finite-support protection; extensions to compact or spatially decaying perturbations remain complementary open questions within B3.1.1. B3.1.2 (quantitative spatial availability) and B3.1.3–B3.1.7 remain in the roadmap but are outside the current designated target. Review the acquired results before authorizing a subsequent target.

### 2.2. Intermediate steps

**B3.1.1 — First formalization checkpoint (verification pending).** A candidate Lean development is in [`AmmannBeenkerNaturalLocalDefectProtection.lean`](../SpectralGeometry/AmmannBeenkerNaturalLocalDefectProtection.lean). It uses the previously verified coordinate projection, exact recurrence and finite-family dynamics to pursue the following intermediate results:

- Finite spatial support of a perturbation and annihilation on vectors vanishing on the defect set.
- Exact avoidance of the finite defect region by recurrent cells, and annihilation of the entire selected family projection, uniformly for perturbations with that support.
- Zero effective coupling, followed by equality of the ideal and perturbed switched trajectories using the existing uniqueness theorem.

These are candidate formal statements and proof scripts, not yet acquired Lean-verified results. Their verification status must be updated only after the required checks succeed. No quantitative spatial-density result, compact-perturbation extension or scientific novelty is claimed.
