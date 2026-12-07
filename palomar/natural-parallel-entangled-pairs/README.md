# Exact simultaneous preparation of arbitrarily many independent identical entangled pairs without leakage on an Infinite Ammann–Beenker Graph

Consolidated theorem 17; formally proved and independently compared. Not submitted to the Palomar Registry.

## Executive summary

**One pulse, arbitrarily many identical entangled pairs, and no leakage.** On the same infinite Ammann–Beenker graph, the seventeenth theorem proves that any positive finite number N of mutually independent two-qubit pairs can be prepared simultaneously by a single distance-dependent interaction.

Each qubit is stored in two compact wave patterns, A and B, in a small cell. Start with one particle in each of 2N cells, in the equal positive superposition of its two modes. Choose one certified pair of cells and repeat its entire geometry by translation. The copies are far enough apart that the interaction between different pairs is exactly zero. The interaction acts on every particle pair, not just on the intended partners.

A single continuous, bounded radial interaction from theorem 16 is used everywhere. Its positive strength J and its finite range are fixed independently of N. In units where the reduced Planck constant ℏ = 1, each pair has the same concurrence (a measure of pure two-qubit entanglement) at elapsed time t:

C(t) = |sin(2 J t)|.

For any desired concurrence c between zero and one, use the common pulse duration

T(c) = arcsin(c) / (2 J).

This duration is independent of N. At every time, the full logical state is the tensor product of N identical pure pair states. Each pair has the same complex amplitudes and relative phases as an isolated pair; equality of concurrence alone is not the result. Each of its four logical probabilities remains 1/4. The state stays normalized, with exactly one particle in every cell and zero leakage. The result holds for distinguishable particles, identical bosons and identical fermions in the cell-labelled encoding.

**Why it matters.** The geometry provides an exact mechanism for preparing redundant copies of a known entangled quantum resource without individual pair control, unwanted coupling between copies or an assumed collective spectral gap. This is not cloning an unknown state, quantum error correction or a guarantee of experimental robustness. The occupied physical region and particle count must grow; the theorem does not prove hardware feasibility or superiority over periodic architectures.

All 201 substantive Lean modules and all 45 selected statements passed full Lean/Mathlib and independent Comparator verification, respectively, including Lean default, NanoDa and con-ron. Registry registration and independent human scientific assessment remain separate.

## Selected statements

The standalone Challenge uses concrete definitions and imports only Mathlib. The Solution imports the substantive proof. The 45 selected declarations include the auxiliary propositions required by concrete definitions, the radial law, exact motif recurrence, cross-pair zero interaction, the full-space additive spectral action and factorized phases, and the final certificate theorem with complete state, occupation, exchange and target-concurrence properties.

| Lean declaration | Source module |
| --- | --- |
| `admitted_zero` | `AmmannBeenkerCutProject` |
| `mate_involutive` | `AmmannBeenkerGraph` |
| `canonicalPlateauHeight_ge_five` | `AmmannBeenkerPlateauOperator` |
| `plateauPotential_normalized_norm_le` | `AmmannBeenkerPlateauOperator` |
| `centralLift_admitted` | `AmmannBeenkerCentralPatch` |
| `registerL2_summable_sq` | `AmmannBeenkerTensorRegisterHilbert` |
| `registerL2_mem_of_sq` | `AmmannBeenkerTensorRegisterHilbert` |
| `registerSlice_add` | `AmmannBeenkerTensorRegisterHilbert` |
| `registerSlice_smul` | `AmmannBeenkerTensorRegisterHilbert` |
| `registerAssemble_mem` | `AmmannBeenkerTensorRegisterHilbert` |
| `registerProduct_summable` | `AmmannBeenkerTensorRegisterHilbert` |
| `registerRight_summable` | `AmmannBeenkerTensorRegisterHilbert` |
| `registerRightLinear_bound` | `AmmannBeenkerTensorRegisterHilbert` |
| `registerSwap_mem` | `AmmannBeenkerTensorRegisterHamiltonian` |
| `registerSwap_norm` | `AmmannBeenkerTensorRegisterHamiltonian` |
| `registerRe_mem` | `AmmannBeenkerTensorRegisterComplexification` |
| `registerIm_mem` | `AmmannBeenkerTensorRegisterComplexification` |
| `registerJoin_mem` | `AmmannBeenkerTensorRegisterComplexification` |
| `registerRe_add` | `AmmannBeenkerTensorRegisterComplexification` |
| `registerIm_add` | `AmmannBeenkerTensorRegisterComplexification` |
| `registerRe_smul` | `AmmannBeenkerTensorRegisterComplexification` |
| `registerIm_smul` | `AmmannBeenkerTensorRegisterComplexification` |
| `registerComplexLinear_bound` | `AmmannBeenkerTensorRegisterComplexification` |
| `radialDecoder_exact` | `AmmannBeenkerRadialParity` |
| `registerDiagonal_mem` | `AmmannBeenkerRadialInteraction` |
| `registerDiagonalLinear_bound` | `AmmannBeenkerRadialInteraction` |
| `radialInteractionProfile_continuous` | `AmmannBeenkerRadialInteraction` |
| `radialInteractionProfile_zero` | `AmmannBeenkerRadialInteraction` |
| `radialPairWeight_bound` | `AmmannBeenkerRadialInteraction` |
| `registerCoordinates_leftInverse` | `AmmannBeenkerFiniteRegisterOccupation` |
| `registerCoordinates_rightInverse` | `AmmannBeenkerFiniteRegisterOccupation` |
| `registerRelabel_mem` | `AmmannBeenkerFiniteRegisterPermutations` |
| `registerRelabel_add` | `AmmannBeenkerFiniteRegisterPermutations` |
| `registerRelabel_smul` | `AmmannBeenkerFiniteRegisterPermutations` |
| `registerRelabelLinear_bound` | `AmmannBeenkerFiniteRegisterPermutations` |
| `registerFiniteExchange_eigen` | `AmmannBeenkerFiniteRegisterExchange` |
| `parallelFinitePattern_separated` | `AmmannBeenkerParallelPairGeometry` |
| `parallelPairFamily_crossWeight_zero` | `AmmannBeenkerParallelPairGeometry` |
| `naturalParallelPairFamily_exists` | `AmmannBeenkerParallelPairGeometry` |
| `parallelRadialWeight_relabel` | `AmmannBeenkerParallelPairGeometry` |
| `parallelRegisterWeight_bound` | `AmmannBeenkerParallelPairGeometry` |
| `parallelPairFamily_weight_on_support` | `AmmannBeenkerParallelPairGeometry` |
| `naturalParallelRadialHamiltonian_basis` | `AmmannBeenkerParallelPairGeometry` |
| `naturalParallelRadialPropagator_factorizedPhase` | `AmmannBeenkerParallelPairGeometry` |
| `naturalParallelPairs_exact_preparation` | `AmmannBeenkerParallelPairGeometry` |

All 45 selected statements passed independent comparison using Lean default, NanoDa and con-ron. See [Complete mathematical proof record](../../docs/natural-parallel-entangled-pairs.md) and [verification instructions](../../docs/building-and-verification.md).
