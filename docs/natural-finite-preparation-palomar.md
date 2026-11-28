[← Main README](../README.md) · [Detailed control results, §§4.116 and 4.118](natural-plateau-architecture.md)

# Ninth Palomar candidate — simultaneous finite-family preparation

Can we prepare different wave patterns at many separated locations of one infinite network at the same time, without any wave escaping its own local two-state space? For the particular Ammann–Beenker graph studied here, the answer is yes.

We use the same bounded Hamiltonian as in the sixth and eighth registered results, with constant potential C = 4 + 2√2 outside its original central region. No new permanent remote wells are introduced. The eighth result proves that certified remote seventeen-site cells carry two compact waves, A and B, at energies C + 3/16 and C + 1/4, and that each energy occurs with infinite multiplicity. An individual cell cannot be isolated in energy from all its replicas.

Nevertheless, ideal spatial controls can distinguish these cells exactly. In each selected cell, one signed control changes the onsite values on its eight first-ring vertices; another changes eight distinct matched edges between its two rings. Their operator norms are one and two before multiplication by their respective strengths. For any finite family whose complete candidate neighborhoods are disjoint, the sum of the local controls acts on each two-state space exactly as that cell's own controls plus the original Hamiltonian. Its orthogonal complement is preserved, and the original central crossing is unchanged. An undriven selected cell follows its known free evolution even while others are driven.

To prepare a state, start in the normalized sum of A and B, called dark. The normalized difference is called bright. Choose any normalized complex pair of dark and bright amplitudes separately in each cell. The theorem constructs three simultaneous unit-duration pulse intervals. The first and third combine an onsite offset of 1/16 with a signed edge control; the middle uses onsite control alone. The offset compensates the natural energy difference. The strengths are chosen independently for each cell.

Each local target is reached exactly up to its own explicitly determined phase of modulus one. Starting with a weighted sum of the normalized dark states, with real weights whose squares sum to one, the resulting full-network state is continuous, has unit squared norm and remains in the selected direct sum throughout, including switching times. Both real and imaginary components satisfy the full infinite-graph Schrödinger equations with one common Hamiltonian on each open pulse interval. No finite sample or approximate two-state dynamics is used.

The number of selected cells can be arbitrarily large but finite. These are orthogonal subspaces of one single-particle Hilbert space, not a tensor product of independent qubits. The separate endpoint phases can affect relative phases between cells and are not discarded. The theorem does not establish arbitrarily weak controls, collective spectral gaps, noise robustness, optimal resources or experimental feasibility.

The mathematical proofs are formalized in Lean 4 and Mathlib. Independent statement verification, registry review and assessment of scientific novelty are distinct from the substantive proof.

## Selected statements

The standalone Mathlib-only Challenge selects 27 propositions, including concrete geometric and operator certificates. The substantive proofs are already in the 150-module library; the new independent Comparator selection is pending. The Challenge has 699 lines and 32,926 UTF-8 bytes. No definition holes are used.

| Lean declaration | Substantive module |
|---|---|
| `admitted_zero` | [AmmannBeenkerCutProject](../SpectralGeometry/AmmannBeenkerCutProject.lean) |
| `finite_norm_sublevel` | [AmmannBeenkerCutProject](../SpectralGeometry/AmmannBeenkerCutProject.lean) |
| `mate_involutive` | [AmmannBeenkerGraph](../SpectralGeometry/AmmannBeenkerGraph.lean) |
| `canonicalPlateauHeight_ge_five` | [AmmannBeenkerPlateauOperator](../SpectralGeometry/AmmannBeenkerPlateauOperator.lean) |
| `plateauPotential_normalized_norm_le` | [AmmannBeenkerPlateauOperator](../SpectralGeometry/AmmannBeenkerPlateauOperator.lean) |
| `centralLift_admitted` | [AmmannBeenkerCentralPatch](../SpectralGeometry/AmmannBeenkerCentralPatch.lean) |
| `centralPatch_card` | [AmmannBeenkerCentralPatch](../SpectralGeometry/AmmannBeenkerCentralPatch.lean) |
| `translatedCompactA_eigenvector` | [AmmannBeenkerTranslatedModes](../SpectralGeometry/AmmannBeenkerTranslatedModes.lean) |
| `translatedCompactB_eigenvector` | [AmmannBeenkerTranslatedModes](../SpectralGeometry/AmmannBeenkerTranslatedModes.lean) |
| `canonicalPlateau_eq_bulk_of_exterior_support` | [AmmannBeenkerNaturalPlateauPairs](../SpectralGeometry/AmmannBeenkerNaturalPlateauPairs.lean) |
| `naturalPlateauPair_eigenvectors` | [AmmannBeenkerNaturalPlateauPairs](../SpectralGeometry/AmmannBeenkerNaturalPlateauPairs.lean) |
| `exact_recurrent_natural_plateau_pairs` | [AmmannBeenkerNaturalPlateauPairs](../SpectralGeometry/AmmannBeenkerNaturalPlateauPairs.lean) |
| `naturalRemoteCell_card` | [AmmannBeenkerNaturalRemoteCompleteness](../SpectralGeometry/AmmannBeenkerNaturalRemoteCompleteness.lean) |
| `naturalRemoteRing_adjacent` | [AmmannBeenkerNaturalRemoteControls](../SpectralGeometry/AmmannBeenkerNaturalRemoteControls.lean) |
| `naturalRemoteRing_matching` | [AmmannBeenkerNaturalRemoteControls](../SpectralGeometry/AmmannBeenkerNaturalRemoteControls.lean) |
| `naturalFamilyHamiltonian_isSelfAdjoint` | [AmmannBeenkerNaturalControlSelectivity](../SpectralGeometry/AmmannBeenkerNaturalControlSelectivity.lean) |
| `naturalFamilyHamiltonian_pair_action` | [AmmannBeenkerNaturalControlSelectivity](../SpectralGeometry/AmmannBeenkerNaturalControlSelectivity.lean) |
| `naturalFamilyHamiltonian_central_action` | [AmmannBeenkerNaturalControlSelectivity](../SpectralGeometry/AmmannBeenkerNaturalControlSelectivity.lean) |
| `naturalFamilyHamiltonian_remote_complement` | [AmmannBeenkerNaturalControlSelectivity](../SpectralGeometry/AmmannBeenkerNaturalControlSelectivity.lean) |
| `naturalFamilyHamiltonian_central_complement` | [AmmannBeenkerNaturalControlSelectivity](../SpectralGeometry/AmmannBeenkerNaturalControlSelectivity.lean) |
| `naturalRemoteMatching_opNorm` | [AmmannBeenkerNaturalControlNorms](../SpectralGeometry/AmmannBeenkerNaturalControlNorms.lean) |
| `naturalRemoteOnsite_opNorm` | [AmmannBeenkerNaturalControlNorms](../SpectralGeometry/AmmannBeenkerNaturalControlNorms.lean) |
| `naturalRemotePerturbation_norm_le` | [AmmannBeenkerNaturalControlNorms](../SpectralGeometry/AmmannBeenkerNaturalControlNorms.lean) |
| `naturalProtocol_exact_preparation` | [AmmannBeenkerNaturalExactPreparation](../SpectralGeometry/AmmannBeenkerNaturalExactPreparation.lean) |
| `naturalFamily_spectator_solvesAt` | [AmmannBeenkerNaturalFamilyDynamics](../SpectralGeometry/AmmannBeenkerNaturalFamilyDynamics.lean) |
| `naturalFinite_weight` | [AmmannBeenkerNaturalFinitePreparation](../SpectralGeometry/AmmannBeenkerNaturalFinitePreparation.lean) |
| `naturalFinite_exact_preparation` | [AmmannBeenkerNaturalFinitePreparation](../SpectralGeometry/AmmannBeenkerNaturalFinitePreparation.lean) |

## Scope and protocol

The central result is `naturalFinite_exact_preparation` for a certified finite set S, arbitrary real weights c with sum of squares one, and separately normalized complex targets. The preceding recurrence theorem supplies such families of arbitrary finite cardinality. The common Hamiltonian is the original plateau plus a finite sum of independently signed local perturbations. On each cell the exact A/B matrix is [[E_A+δ+η, −η], [−η, E_B+η]]. The intervals use (δ,η)=(1/16,p), (1/16−2t,0), (1/16,q), with parameters indexed by the cell and 0≤t≤π/2. The final local phase is exp(i(−3(C+1/4)+t−p−q)). The actual full-space real and imaginary trajectories are weighted sums, with total norm one, supported in the selected direct sum; their equations hold on the open intervals and continuity holds at the switches. The individual phases are retained, not replaced by a single phase of the global direct-sum vector.

## Package and verification

- [Challenge.lean](../palomar/natural-finite-preparation/Challenge.lean)
- [Solution.lean](../palomar/natural-finite-preparation/Solution.lean)
- [Comparator](../palomar/natural-finite-preparation/comparator.json)
- [Formalization metadata](../palomar/natural-finite-preparation/formalization.yaml)

The earlier eight registered results and all predecessor packages remain unchanged. The ninth candidate is not registered. Verification of this selection must succeed before claiming independent comparison. See [maintenance policy](maintenance-rules.md).
