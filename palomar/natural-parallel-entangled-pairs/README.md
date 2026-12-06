# Exact simultaneous preparation of arbitrarily many independent identical entangled pairs without leakage

Research candidate B11; no consolidation or registry submission is asserted.

## Executive summary

**Can a single radial interaction prepare any positive finite number of identical, mutually independent entangled pairs on the same infinite Ammann–Beenker graph, without leakage?** Fix one certified ordered pair of remote cells on the canonical graph. Let N be any positive integer. Exact recurrence of the complete two-cell motif gives N translated copies with 2N distinct cells, disjoint complete candidate neighborhoods and no radial coupling between different copies.

Let D₀ be the physical distance between the seed cell centers in unit-edge coordinates, R = D₀ + 4 and L = √(R² + 1). The interaction W is the continuous bounded radial law of the preceding two-cell result. For distance d, put s = d², λ = 1 + √2, κ = πλ²/2 and θ = 2π/λ². Its energy is

W(d) = J max(0, min(1, R² + 1 − s)) max(−1, min(1, 3 cos(κs + θ))),

where J > 0 is the strength. W vanishes for d ≥ L. The seed fixes R and L before N is specified, and the cells can be chosen before J and the desired concurrence c ∈ [0,1].

For m = 2N particles, the full bounded self-adjoint Hamiltonian on the square-summable complex configuration space ℓ²(Vᵐ), where V is the admitted vertex set, is the sum of the same canonical one-particle Hamiltonian in each coordinate and the radial energy for every unordered pair of distinct coordinates. No cross-pair term is deleted by hand. The initial state is the normalized product of the compact dark modes, one per cell. Each pair starts in an equal positive superposition of the four normalized logical ring products AA, AB, BA and BB.

For a logical word b, let bᵢ be its two-mode label in pair i and E(bᵢ) the sum of its two free ring energies and the seed's signed radial logical weight. On every encoded basis vector the total energy is Σᵢ E(bᵢ). At every real time t the actual full-space propagator has the coefficient array

A(b,t) = ∏ᵢ [exp(−itE(bᵢ))/2].

Thus in the cell-labelled logical factors the state is the tensor product of N identical pure pair states. Each isolated physical pair has exactly those same complex coefficients, including the free phases. The normalized bosonic and fermionic exchange encodings have identical measured coefficients. The paths stay normalized in their encoded spaces with exactly one particle in each cell throughout. The ordered encoded plane and its orthogonal complement are invariant under the Hamiltonian.

The common pure-state logical concurrence is |sin(2Jt)|. For any prescribed c ∈ [0,1], choose the single global pulse duration T(c) = arcsin(c)/(2J), using units ℏ = 1. This lies between zero and π/(4J). The strength, range and duration do not grow with N, although the occupied physical region and particle count do. No collective spectral gap is assumed.

The result concerns the specified dark initial state and exact model, not preparation from arbitrary initial states, arbitrary entangled-state synthesis, noise robustness, physical implementation, a fixed finite apparatus, or a priority claim. Independence concerns cell-mode logical factors, not identical-particle labels. The substantive proof is the repository's Lean development. The assembled theorem has passed full Lean/Mathlib verification; independent Comparator checking and independent human scientific assessment are separate.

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

Independent comparison is pending. See [Chapter 2](../../docs/work-in-progress.md) and [verification instructions](../../docs/building-and-verification.md).
