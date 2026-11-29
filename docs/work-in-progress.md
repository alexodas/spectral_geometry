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

**Status:** the designated exact finite-support protection target is established and Lean/Mathlib-verified, including equality of the perturbed and ideal trajectories. See §2.2 for the acquired results. Extensions to compact or spatially decaying perturbations remain complementary open questions within B3.1.1. B3.1.2 (quantitative spatial availability) and B3.1.3–B3.1.7 remain in the roadmap but are outside the current designated target. Review the acquired results before authorizing a subsequent target.

### 2.2. Intermediate steps

**B3.1.1 — Acquired results: exact finite-support defect protection**

All eight theorem declarations below are proved in [`AmmannBeenkerNaturalLocalDefectProtection.lean`](../SpectralGeometry/AmmannBeenkerNaturalLocalDefectProtection.lean). The full 157-module Lean/Mathlib library passed verification, and the existing tenth-result Comparator selection and packaging checks passed. The new declarations have not been independently compared by Comparator or registered in the Palomar Registry.

**Step 1 — Finite spatial support and annihilation.** For a finite set F of vertices, let D_F be the existing bounded coordinate projection (`finiteSectorProjection F`). The definition `naturalLocalizedDefect F P` requires P x = D_F(P(D_F x)) for every real Hilbert vector x, equivalently P = D_F P D_F. This is a condition on spatial support rather than on operator rank. The theorem `naturalLocalizedDefect_zero_of_vanish` proves that P x = 0 whenever x vanishes on F. The abstract locality condition covers onsite defects and edge modifications confined to F, including both endpoints; the new module does not separately construct each possible microscopic defect operator. Symmetry is required for the Hamiltonian dynamics, not for this annihilation lemma.

**Step 2 — Geometric avoidance.** If every defect vertex has physical norm at most R, a certified recurrent cell whose center has norm strictly greater than R + 2 cannot intersect F, since every vertex of the translated central patch lies within distance two of its center. The theorem `naturalRemoteCell_avoids_defect_of_far` establishes this with the actual cut-and-project coordinates. The theorem `naturalLocalizedDefect_zero_of_cell_avoids` then proves that P annihilates every translated finite state on such a cell, using the existing support and recurrence certificates.

**Step 3 — Arbitrarily large protected families.** The theorem `naturalLocalizedDefect_family_annihilation` proves PΠ_S = 0 for the full selected direct sum, where Π_S is the existing finite-family projection. The theorem `exact_recurrent_natural_defect_free_families` establishes the existence of a family S of any prescribed finite cardinality N, beyond any prescribed center radius and with any prescribed nonnegative mutual separation, with complete candidate neighborhoods disjoint, remote plateau certification, and each full cell avoiding F. In the proof, the sum of the norms of the vertices in F is a finite upper bound for their norms; the previous exact recurrence theorem is applied beyond that bound plus two. The selection depends on F and the prescribed geometric requirements, not on the coefficients of P: the same S annihilates **every** bounded real perturbation satisfying the locality condition for that F, including perturbations of arbitrarily large norm. No positive spectral gap is assumed. This is an existence statement, not a quantitative estimate for the smallest radius containing N protected cells.

**Step 4 — Zero effective coupling.** The theorem `naturalLeakageCoupling_eq_zero_of_annihilation` proves Q_S PΠ_S = 0 from PΠ_S = 0. The existing tenth theorem's zero-coupling result therefore gives exact invariance and zero leakage for initially selected states under admissible finite piecewise-constant symmetric Hamiltonians preserving the selected plane.

**Step 5 — Exact dynamical immunity.** The theorem `naturalPiecewiseTrajectory_eq_ideal_of_annihilation` strengthens zero leakage to equality of the full real/imaginary trajectories with and without P. It uses symmetry, the commutation of the ideal interval Hamiltonians with Π_S, and PΠ_S = 0. The ideal trajectory remains in the selected plane and hence satisfies the perturbed equations on every open interval. The existing uniqueness theorem, with continuity and common initial data, identifies the two trajectories throughout the closed protocol interval, including switches. The theorem `naturalPiecewiseFamily_local_defect_protection` specializes this conclusion to the actual canonical plateau and its finite-family onsite and matching-edge controls. For all initially selected real and imaginary components, all such finite protocols with nonnegative durations, and every elapsed time in the protocol,

    ψ_P(t) = ψ_0(t),    L(t) = 0.

For normalized initial data this also means unit retention and exact preservation of the ideal controlled state, including its phases. The result applies to arbitrary finite protocol durations, not only short times or weak perturbations. It concerns a direct sum in one single-particle Hilbert space, not a tensor product of physical qubits.

**Scope and next assessment.** The exact finite-support objective of B3.1.1 is achieved. Finite-rank operators without finite spatial support, compact or decaying perturbations, and distributed defects are not covered by this exact immunity statement. Quantitative spatial availability (B3.1.2) and all later sub-milestones remain open and outside the current designated target. The mathematical and scientific record remains here pending the author's explicit consolidation decision. Scientific novelty and independent human assessment remain open under §6.5.
