[↑ Back to theorem 11](../README.md#111-exact-protection-against-localized-defects-on-an-infinite-ammannbeenker-graph) · [↑ Back to table of contents](../README.md#table-of-contents)

# 4.3.11. Exact protection against localized defects

Can a local defect disturb an infinite network without affecting the preparation and storage of selected localized states? For the Ammann–Beenker graph studied here, the answer is yes.

We use the unchanged bounded plateau Hamiltonian. Each certified remote seventeen-vertex cell carries two compact waves, A and B, which vanish outside their two eight-vertex rings. The seventh and eighth theorems guarantee arbitrarily many separated copies of these cells. The ninth establishes ideal spatially selective control of finite families.

Now add a fixed bounded real symmetric perturbation P, acting on both real and imaginary components, confined to a finite set F of vertices. This includes changes to onsite energies and edges with both endpoints in F. No upper bound on the strength of P is prescribed.

The new theorem proves that, for any finite number N, we can select N certified cells with disjoint complete neighborhoods, beyond any prescribed radius and with any prescribed separation, all avoiding F. If the defect vertices lie within radius R, a cell centered beyond R + 2 cannot meet them. The same selected family works for every perturbation supported on F, regardless of its coefficients.

Write Π for the projection onto the selected two-state spaces together. The perturbation annihilates this entire space: PΠ = 0. Consequently, the tenth theorem's effective leakage coupling is zero. More strongly, for any initially supported state and any finite piecewise-constant ideal control protocol of the ninth theorem's type, the full perturbed and ideal trajectories agree:

    ψ_P(t) = ψ_0(t),    L(t) = 0.

This holds throughout the protocol, including switching times, without a positive spectral gap or additional static wells. For normalized states, retention is exactly one and the ideal preparation and storage, including phases, are unchanged.

The result does not cover distributed defects, guarantee a supply of protected cells within a fixed finite region, or establish physical qubit feasibility. All 157 substantive Lean modules passed Lean/Mathlib checking. All 30 selected propositions passed independent Comparator checking using the Lean default, NanoDa and con-ron kernels. This theorem is formally proved but is not registered in the Palomar Registry. Scientific novelty and independent human peer review are not claimed.

## Selected statements

The standalone Mathlib-only Challenge selects 30 propositions, including all eight new theorems and supporting previously proved concrete geometry, plateau and dynamics certificates. It has 754 physical lines and 34,192 UTF-8 bytes, within the hard limits but above the preferred review size. The substantive Lean module passed full checking, and all 30 selected propositions passed independent Comparator checking using the Lean default, NanoDa and con-ron kernels. Definitions have no proof holes.

| Lean declaration | Substantive module | Mathematical meaning |
| --- | --- | --- |
| `admitted_zero` | [AmmannBeenkerCutProject](../SpectralGeometry/AmmannBeenkerCutProject.lean) | The origin is admitted by the explicit octagonal acceptance window. |
| `finite_norm_sublevel` | [AmmannBeenkerCutProject](../SpectralGeometry/AmmannBeenkerCutProject.lean) | Every bounded physical-radius region contains only finitely many admitted vertices, so the central sector is finite. |
| `mate_involutive` | [AmmannBeenkerGraph](../SpectralGeometry/AmmannBeenkerGraph.lean) | Each signed parity matching is an involution, defining the concrete weighted graph Laplacian. |
| `canonicalPlateauHeight_ge_five` | [AmmannBeenkerPlateauOperator](../SpectralGeometry/AmmannBeenkerPlateauOperator.lean) | The canonical plateau height is at least five, in particular positive. |
| `plateauPotential_normalized_norm_le` | [AmmannBeenkerPlateauOperator](../SpectralGeometry/AmmannBeenkerPlateauOperator.lean) | For any height at least one, the normalized clipped onsite potential has absolute value at most one, giving a bounded onsite operator. |
| `centralLift_admitted` | [AmmannBeenkerCentralPatch](../SpectralGeometry/AmmannBeenkerCentralPatch.lean) | All seventeen specified central lattice lifts are admitted vertices. |
| `centralPatch_card` | [AmmannBeenkerCentralPatch](../SpectralGeometry/AmmannBeenkerCentralPatch.lean) | The original central patch contains exactly seventeen distinct vertices. |
| `translatedCompactA_eigenvector` | [AmmannBeenkerTranslatedModes](../SpectralGeometry/AmmannBeenkerTranslatedModes.lean) | In every exactly recurrent translate, the first-ring compact wave satisfies the full graph Laplacian eigenvector equation at 3/16. |
| `translatedCompactB_eigenvector` | [AmmannBeenkerTranslatedModes](../SpectralGeometry/AmmannBeenkerTranslatedModes.lean) | In every exactly recurrent translate, the second-ring compact wave satisfies the full graph Laplacian eigenvector equation at 1/4. |
| `canonicalPlateau_eq_bulk_of_exterior_support` | [AmmannBeenkerNaturalPlateauPairs](../SpectralGeometry/AmmannBeenkerNaturalPlateauPairs.lean) | For any state vanishing on the central sector, the canonical plateau operator agrees with the uniform bulk operator. |
| `naturalPlateauPair_eigenvectors` | [AmmannBeenkerNaturalPlateauPairs](../SpectralGeometry/AmmannBeenkerNaturalPlateauPairs.lean) | On each recurrent remote cell with center norm greater than four, both translated compact waves are actual plateau eigenvectors at C+3/16 and C+1/4. |
| `exact_recurrent_natural_plateau_pairs` | [AmmannBeenkerNaturalPlateauPairs](../SpectralGeometry/AmmannBeenkerNaturalPlateauPairs.lean) | For every finite cardinality and prescribed radius and nonnegative separation, there exists a family of recurrent remote pairs with disjoint complete candidate neighborhoods, the stated energies, squared norms eight and all pairwise orthogonality. |
| `naturalFamilyHamiltonian_isSelfAdjoint` | [AmmannBeenkerNaturalControlSelectivity](../SpectralGeometry/AmmannBeenkerNaturalControlSelectivity.lean) | Every ideal spatially controlled family Hamiltonian is self-adjoint. |
| `naturalFamilyProjection_symmetric` | [AmmannBeenkerNaturalFamilyProjection](../SpectralGeometry/AmmannBeenkerNaturalFamilyProjection.lean) | The finite-family projection is symmetric. |
| `naturalFamilyProjection_idempotent` | [AmmannBeenkerNaturalFamilyProjection](../SpectralGeometry/AmmannBeenkerNaturalFamilyProjection.lean) | Disjoint recurrent cell planes give an idempotent projection. |
| `naturalFamilyProjection_commute` | [AmmannBeenkerNaturalFamilyProjection](../SpectralGeometry/AmmannBeenkerNaturalFamilyProjection.lean) | The actual spatially controlled ideal Hamiltonians commute with the family projection. |
| `naturalBoundedEvolution_solvesAt` | [AmmannBeenkerNaturalBoundedEvolution](../SpectralGeometry/AmmannBeenkerNaturalBoundedEvolution.lean) | The actual operator exponential satisfies the full real/imaginary Schrödinger equations. |
| `naturalBoundedEvolution_weight` | [AmmannBeenkerNaturalBoundedEvolution](../SpectralGeometry/AmmannBeenkerNaturalBoundedEvolution.lean) | The bounded symmetric evolution preserves physical squared norm. |
| `naturalPiecewiseTrajectory_continuous` | [AmmannBeenkerNaturalPiecewiseEvolution](../SpectralGeometry/AmmannBeenkerNaturalPiecewiseEvolution.lean) | The finite switched trajectory is globally continuous. |
| `naturalPiecewiseTrajectory_solvesAt` | [AmmannBeenkerNaturalPiecewiseEvolution](../SpectralGeometry/AmmannBeenkerNaturalPiecewiseEvolution.lean) | The trajectory solves the actual full-space equations on every open interval. |
| `naturalPiecewiseTrajectory_weight` | [AmmannBeenkerNaturalPiecewiseEvolution](../SpectralGeometry/AmmannBeenkerNaturalPiecewiseEvolution.lean) | The physical weight is conserved over the entire protocol. |
| `naturalPiecewiseTrajectory_zero_coupling` | [AmmannBeenkerNaturalLeakageCoupling](../SpectralGeometry/AmmannBeenkerNaturalLeakageCoupling.lean) | Zero effective coupling implies exact confinement. |
| `naturalLocalizedDefect_zero_of_vanish` | [AmmannBeenkerNaturalLocalDefectProtection](../SpectralGeometry/AmmannBeenkerNaturalLocalDefectProtection.lean) | A perturbation confined to F annihilates every vector vanishing on F. |
| `naturalRemoteCell_avoids_defect_of_far` | [AmmannBeenkerNaturalLocalDefectProtection](../SpectralGeometry/AmmannBeenkerNaturalLocalDefectProtection.lean) | A recurrent cell centered beyond the defect radius plus two avoids F. |
| `naturalLocalizedDefect_zero_of_cell_avoids` | [AmmannBeenkerNaturalLocalDefectProtection](../SpectralGeometry/AmmannBeenkerNaturalLocalDefectProtection.lean) | Such a perturbation annihilates every translated finite state on a certified cell avoiding F. |
| `naturalLocalizedDefect_family_annihilation` | [AmmannBeenkerNaturalLocalDefectProtection](../SpectralGeometry/AmmannBeenkerNaturalLocalDefectProtection.lean) | The perturbation annihilates the full finite-family projection. |
| `exact_recurrent_natural_defect_free_families` | [AmmannBeenkerNaturalLocalDefectProtection](../SpectralGeometry/AmmannBeenkerNaturalLocalDefectProtection.lean) | For any finite F, finite cardinality, prescribed center radius and nonnegative mutual separation, a disjoint recurrent family avoiding F exists, uniformly for all bounded perturbations supported on F. |
| `naturalLeakageCoupling_eq_zero_of_annihilation` | [AmmannBeenkerNaturalLocalDefectProtection](../SpectralGeometry/AmmannBeenkerNaturalLocalDefectProtection.lean) | Annihilation of the selected projection gives zero effective leakage coupling. |
| `naturalPiecewiseTrajectory_eq_ideal_of_annihilation` | [AmmannBeenkerNaturalLocalDefectProtection](../SpectralGeometry/AmmannBeenkerNaturalLocalDefectProtection.lean) | For finite switched ideal symmetric Hamiltonians preserving the selected plane, the perturbed and ideal trajectories coincide throughout the closed protocol interval if the perturbation annihilates the plane. |
| `naturalPiecewiseFamily_local_defect_protection` | [AmmannBeenkerNaturalLocalDefectProtection](../SpectralGeometry/AmmannBeenkerNaturalLocalDefectProtection.lean) | For the actual canonical plateau and finite-family local controls, perturbed and ideal trajectories coincide and leakage vanishes throughout the finite protocol. |

## Proof development and verified statements

All eight theorem declarations below are proved in [`AmmannBeenkerNaturalLocalDefectProtection.lean`](../SpectralGeometry/AmmannBeenkerNaturalLocalDefectProtection.lean). The full 157-module Lean/Mathlib library and all 30 selected propositions, including the eight new theorems, passed full checking and independent Comparator verification. The result is not registered in the Palomar Registry.

**Step 1 — Finite spatial support and annihilation.** For a finite set F of vertices, let D_F be the existing bounded coordinate projection (`finiteSectorProjection F`). The definition `naturalLocalizedDefect F P` requires P x = D_F(P(D_F x)) for every real Hilbert vector x, equivalently P = D_F P D_F. This is a condition on spatial support rather than on operator rank. The theorem `naturalLocalizedDefect_zero_of_vanish` proves that P x = 0 whenever x vanishes on F. The abstract locality condition covers onsite defects and edge modifications confined to F, including both endpoints; the new module does not separately construct each possible microscopic defect operator. Symmetry is required for the Hamiltonian dynamics, not for this annihilation lemma.

**Step 2 — Geometric avoidance.** If every defect vertex has physical norm at most R, a certified recurrent cell whose center has norm strictly greater than R + 2 cannot intersect F, since every vertex of the translated central patch lies within distance two of its center. The theorem `naturalRemoteCell_avoids_defect_of_far` establishes this with the actual cut-and-project coordinates. The theorem `naturalLocalizedDefect_zero_of_cell_avoids` then proves that P annihilates every translated finite state on such a cell, using the existing support and recurrence certificates.

**Step 3 — Arbitrarily large protected families.** The theorem `naturalLocalizedDefect_family_annihilation` proves PΠ_S = 0 for the full selected direct sum, where Π_S is the existing finite-family projection. The theorem `exact_recurrent_natural_defect_free_families` establishes the existence of a family S of any prescribed finite cardinality N, beyond any prescribed center radius and with any prescribed nonnegative mutual separation, with complete candidate neighborhoods disjoint, remote plateau certification, and each full cell avoiding F. In the proof, the sum of the norms of the vertices in F is a finite upper bound for their norms; the previous exact recurrence theorem is applied beyond that bound plus two. The selection depends on F and the prescribed geometric requirements, not on the coefficients of P: the same S annihilates **every** bounded real perturbation satisfying the locality condition for that F, including perturbations of arbitrarily large norm. No positive spectral gap is assumed. This is an existence statement, not a quantitative estimate for the smallest radius containing N protected cells.

**Step 4 — Zero effective coupling.** The theorem `naturalLeakageCoupling_eq_zero_of_annihilation` proves Q_S PΠ_S = 0 from PΠ_S = 0. The existing tenth theorem's zero-coupling result therefore gives exact invariance and zero leakage for initially selected states under admissible finite piecewise-constant symmetric Hamiltonians preserving the selected plane.

**Step 5 — Exact dynamical immunity.** The theorem `naturalPiecewiseTrajectory_eq_ideal_of_annihilation` strengthens zero leakage to equality of the full real/imaginary trajectories with and without P. It uses symmetry, the commutation of the ideal interval Hamiltonians with Π_S, and PΠ_S = 0. The ideal trajectory remains in the selected plane and hence satisfies the perturbed equations on every open interval. The existing uniqueness theorem, with continuity and common initial data, identifies the two trajectories throughout the closed protocol interval, including switches. The theorem `naturalPiecewiseFamily_local_defect_protection` specializes this conclusion to the actual canonical plateau and its finite-family onsite and matching-edge controls. For all initially selected real and imaginary components, all such finite protocols with nonnegative durations, and every elapsed time in the protocol,

    ψ_P(t) = ψ_0(t),    L(t) = 0.

For normalized initial data this also means unit retention and exact preservation of the ideal controlled state, including its phases. The result applies to arbitrary finite protocol durations, not only short times or weak perturbations. It concerns a direct sum in one single-particle Hilbert space, not a tensor product of physical qubits.

## Scope and remaining questions

The exact finite-support objective is established. Finite-rank operators without finite spatial support, compact or decaying perturbations, and distributed defects are not covered by this exact immunity statement. Quantitative spatial availability is open under [B3.1.2](multi-qubit-roadmap.md#b312--quantitative-availability-of-protected-cells); approximate extensions remain open under [B3 — Storage and perturbation refinements](multi-qubit-roadmap.md#b3--storage-and-perturbation-refinements). Scientific novelty and independent human assessment remain open under [§6.5](maintenance-rules.md#65-scientific-significance-and-mathematical-distinctiveness).

[↑ Back to table of contents](../README.md#table-of-contents)

## Package and verification

- [Challenge.lean](../palomar/natural-local-defect-protection/Challenge.lean)
- [Solution.lean](../palomar/natural-local-defect-protection/Solution.lean)
- [Comparator](../palomar/natural-local-defect-protection/comparator.json)
- [Formalization metadata](../palomar/natural-local-defect-protection/formalization.yaml)

The eleven predecessor snapshots are preserved. The present candidate has not been submitted or registered. Its independent comparison passed; registry submission and review are separate.
