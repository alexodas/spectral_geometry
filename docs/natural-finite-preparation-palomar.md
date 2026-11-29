[↑ Back to table of contents](../README.md#table-of-contents) · [Detailed control results, §§2.4.116 and 2.4.118](chapter2_old/natural-plateau-architecture.md)

<a id="ninth-palomar-candidate--simultaneous-finite-family-preparation"></a>

<a id="ninth-registered-result--simultaneous-finite-family-preparation"></a>

<a id="24125-exact-simultaneous-leakage-free-preparation-ninth-registered-result"></a>

<a id="24125-exact-simultaneous-leakage-free-preparation"></a>

# 4.3.9. Exact simultaneous leakage-free preparation

**Registration status:** [PALOMAR-2026-11-28-000078 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-28-000078&version=1). The following scientific description is preserved verbatim from the submitted package, including its historical pre-registration wording.

Can we prepare different wave patterns at many separated locations of one infinite network at the same time, without any wave escaping its own local two-state space? For the particular Ammann–Beenker graph studied here, the answer is yes.

We use the same bounded Hamiltonian as in the sixth and eighth registered results, with constant potential C = 4 + 2√2 outside its original central region. No new permanent remote wells are introduced. The eighth result proves that certified remote seventeen-site cells carry two compact waves, A and B, at energies C + 3/16 and C + 1/4, and that each energy occurs with infinite multiplicity. An individual cell cannot be isolated in energy from all its replicas.

Nevertheless, ideal spatial controls can distinguish these cells exactly. In each selected cell, one signed control changes the onsite values on its eight first-ring vertices; another changes eight distinct matched edges between its two rings. Their operator norms are one and two before multiplication by their respective strengths. For any finite family whose complete candidate neighborhoods are disjoint, the sum of the local controls acts on each two-state space exactly as that cell's own controls plus the original Hamiltonian. Its orthogonal complement is preserved, and the original central crossing is unchanged. An undriven selected cell follows its known free evolution even while others are driven.

To prepare a state, start in the normalized sum of A and B, called dark. The normalized difference is called bright. Choose any normalized complex pair of dark and bright amplitudes separately in each cell. The theorem constructs three simultaneous unit-duration pulse intervals. The first and third combine an onsite offset of 1/16 with a signed edge control; the middle uses onsite control alone. The offset compensates the natural energy difference. The strengths are chosen independently for each cell.

Each local target is reached exactly up to its own explicitly determined phase of modulus one. Starting with a weighted sum of the normalized dark states, with real weights whose squares sum to one, the resulting full-network state is continuous, has unit squared norm and remains in the selected direct sum throughout, including switching times. Both real and imaginary components satisfy the full infinite-graph Schrödinger equations with one common Hamiltonian on each open pulse interval. No finite sample or approximate two-state dynamics is used.

The number of selected cells can be arbitrarily large but finite. These are orthogonal subspaces of one single-particle Hilbert space, not a tensor product of independent qubits. The separate endpoint phases can affect relative phases between cells and are not discarded. The theorem does not establish arbitrarily weak controls, collective spectral gaps, noise robustness, optimal resources or experimental feasibility.

All 150 substantive Lean modules and all 27 selected propositions have passed Lean/Mathlib and independent Comparator checks using the Lean default, NanoDa and con-ron kernels. Registry review, independent human peer review and assessment of scientific novelty are not claimed.

## Selected statements

The standalone Mathlib-only Challenge selects 27 propositions, including concrete geometric and operator certificates. Full Lean verification of the 150-module library and independent comparison of all 27 selected propositions have passed. The Challenge has 699 lines and 32,926 UTF-8 bytes. No definition holes are used.

| Lean declaration | Substantive module | Mathematical meaning |
|---|---|---|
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
| `naturalRemoteCell_card` | [AmmannBeenkerNaturalRemoteCompleteness](../SpectralGeometry/AmmannBeenkerNaturalRemoteCompleteness.lean) | Every exactly recurrent translated central cell contains seventeen vertices. |
| `naturalRemoteRing_adjacent` | [AmmannBeenkerNaturalRemoteControls](../SpectralGeometry/AmmannBeenkerNaturalRemoteControls.lean) | For a certified recurrent cell, the corresponding first- and second-ring vertices are adjacent in the actual graph. |
| `naturalRemoteRing_matching` | [AmmannBeenkerNaturalRemoteControls](../SpectralGeometry/AmmannBeenkerNaturalRemoteControls.lean) | For distinct ring indices the selected edges have distinct endpoints; the eight edges form a matching. |
| `naturalFamilyHamiltonian_isSelfAdjoint` | [AmmannBeenkerNaturalControlSelectivity](../SpectralGeometry/AmmannBeenkerNaturalControlSelectivity.lean) | For arbitrary finite S and real control coefficients, the bounded family Hamiltonian is self-adjoint. |
| `naturalFamilyHamiltonian_pair_action` | [AmmannBeenkerNaturalControlSelectivity](../SpectralGeometry/AmmannBeenkerNaturalControlSelectivity.lean) | Under the remote recurrence and complete disjointness hypotheses, the entire family Hamiltonian acts on each selected A/B plane by its own exact two-by-two matrix, independent of other selected controls. |
| `naturalFamilyHamiltonian_central_action` | [AmmannBeenkerNaturalControlSelectivity](../SpectralGeometry/AmmannBeenkerNaturalControlSelectivity.lean) | Under the remote recurrence hypotheses, the original central plane retains its scalar crossing energy for all family control coefficients. |
| `naturalFamilyHamiltonian_remote_complement` | [AmmannBeenkerNaturalControlSelectivity](../SpectralGeometry/AmmannBeenkerNaturalControlSelectivity.lean) | Under the family certification hypotheses, vectors orthogonal to both compact modes of a selected cell stay orthogonal after applying the family Hamiltonian. |
| `naturalFamilyHamiltonian_central_complement` | [AmmannBeenkerNaturalControlSelectivity](../SpectralGeometry/AmmannBeenkerNaturalControlSelectivity.lean) | Under the remote recurrence hypotheses, the orthogonal complement of the original central plane is invariant under the family Hamiltonian. |
| `naturalRemoteMatching_opNorm` | [AmmannBeenkerNaturalControlNorms](../SpectralGeometry/AmmannBeenkerNaturalControlNorms.lean) | The unscaled eight-edge matching control on a recurrent cell has operator norm exactly two. |
| `naturalRemoteOnsite_opNorm` | [AmmannBeenkerNaturalControlNorms](../SpectralGeometry/AmmannBeenkerNaturalControlNorms.lean) | The unscaled first-ring onsite control on a recurrent cell has operator norm exactly one. |
| `naturalRemotePerturbation_norm_le` | [AmmannBeenkerNaturalControlNorms](../SpectralGeometry/AmmannBeenkerNaturalControlNorms.lean) | For signed strengths δ and η the norm of their combined local perturbation is at most \|δ\|+2\|η\|. |
| `naturalProtocol_exact_preparation` | [AmmannBeenkerNaturalExactPreparation](../SpectralGeometry/AmmannBeenkerNaturalExactPreparation.lean) | For a certified remote cell and any normalized complex target, three unit-duration pulses from dark produce the target up to a specified unit phase, with continuous norm-one supported trajectories satisfying the local full-space equations on the open intervals. |
| `naturalFamily_spectator_solvesAt` | [AmmannBeenkerNaturalFamilyDynamics](../SpectralGeometry/AmmannBeenkerNaturalFamilyDynamics.lean) | A selected cell with both its own control coefficients zero follows its exact free evolution under the common family Hamiltonian, even when other cells are driven. |
| `naturalFinite_weight` | [AmmannBeenkerNaturalFinitePreparation](../SpectralGeometry/AmmannBeenkerNaturalFinitePreparation.lean) | The squared norm of the real and imaginary weighted finite-family state equals the sum of the squared real weights times the corresponding local state weights under the family certification hypotheses. |
| `naturalFinite_exact_preparation` | [AmmannBeenkerNaturalFinitePreparation](../SpectralGeometry/AmmannBeenkerNaturalFinitePreparation.lean) | For any certified finite disjoint family, real weights with squared sum one and independently normalized complex targets, one shared three-interval protocol reaches every local target up to its explicit individual phase. The full trajectories start in the weighted dark sum, are continuous, have norm one, vanish outside the union and satisfy the full family equations on each open interval. |

## Scope and protocol

The central result is `naturalFinite_exact_preparation` for a certified finite set S, arbitrary real weights c with sum of squares one, and separately normalized complex targets. The preceding recurrence theorem supplies such families of arbitrary finite cardinality. The common Hamiltonian is the original plateau plus a finite sum of independently signed local perturbations. On each cell the exact A/B matrix is [[E_A+δ+η, −η], [−η, E_B+η]]. The intervals use (δ,η)=(1/16,p), (1/16−2t,0), (1/16,q), with parameters indexed by the cell and 0≤t≤π/2. The final local phase is exp(i(−3(C+1/4)+t−p−q)). The actual full-space real and imaginary trajectories are weighted sums, with total norm one, supported in the selected direct sum; their equations hold on the open intervals and continuity holds at the switches. The individual phases are retained, not replaced by a single phase of the global direct-sum vector.

## Package and verification

- [Challenge.lean](../palomar/natural-finite-preparation/Challenge.lean)
- [Solution.lean](../palomar/natural-finite-preparation/Solution.lean)
- [Comparator](../palomar/natural-finite-preparation/comparator.json)
- [Formalization metadata](../palomar/natural-finite-preparation/formalization.yaml)

All nine registered results and all predecessor packages remain unchanged. The ninth result was registered on 28 November 2026 as [PALOMAR-2026-11-28-000078 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-28-000078&version=1). Full Lean and independent Comparator checks passed for the submitted selection. The description above is preserved verbatim; no submitted artifact has been changed. The Challenge is within the official hard limits but exceeds the preferred review surface (300 lines and 32 KiB). The concrete geometry, bounded operator, controls and full trajectories are retained explicitly rather than abstracted away. See the [official submission guidelines](https://palomar-registry.org/how-to-submit) and [maintenance policy](maintenance-rules.md).
