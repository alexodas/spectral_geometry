# Exact independent single-qubit unitary control in arbitrarily large quantum registers, including entangled states, without leakage on an infinite Ammann–Beenker graph

Research candidate 18 (B11.1). Not yet registered or consolidated.

## Executive summary

**One selected qubit, an arbitrary unitary gate, and no leakage.** On the same infinite Ammann–Beenker graph, any positive finite number N of certified remote cells with mutually disjoint complete candidate neighborhoods can form a quantum register, with one particle in each cell. Each qubit is stored in two compact normalized ring modes; their normalized sum and difference define the dark and bright basis.

For a prescribed two-by-two complex unitary matrix U (U†U = I, where † is conjugate transpose and I is identity) and a selected cell j, three consecutive unit-duration pulses of the existing signed onsite and matched-edge controls implement U on that cell and identity on every spectator in the interaction picture, up to a single input-independent complex phase z of modulus one. The radial interaction is off. Write E for the isometric logical encoding, G(t) for the actual controlled full-space propagator at elapsed time t, Fₙ(t) for the tensor product of the N natural free local propagators, and Uⱼ for U on factor j and identity elsewhere. In units ℏ = 1, the exact endpoint identity is

G(3) E = z E Fₙ(3) Uⱼ,    |z| = 1.

Here ℏ is the reduced Planck constant. This is an identity on the entire encoded space, not merely preparation from a known product state. The same pulses work for every complex superposition, including inputs already entangled across cells, and for distinguishable particles, identical bosons and identical fermions in the corresponding normalized exchange encodings. The physical norm and the encoded space are preserved at all times including switches, with exactly one particle in each occupied cell.

The controls address one cell, at most eight onsite sites and eight matched graph edges. The three pulse intervals and two control channels are fixed independently of N. In the model's normalized units, the onsite magnitude is at most 1/16 + π and the matching magnitude at most π. The real one-particle perturbation operator norm is at most 1/16 + 2π in each interval. These are sufficient uniform local bounds, not an optimal schedule or a uniform bound on the total many-particle Hamiltonian.

**Why it matters.** Earlier results prepared known states and independent entangled pairs. The present construction instead realizes a prescribed local operator on unknown encoded inputs, with exact spectator drift compensation in the interaction picture and without assuming a collective spectral gap. It uses the unchanged canonical bounded plateau and ideal signed local controls. It does not establish a stationary spectator in the laboratory frame, arbitrarily weak remote controls, selective entanglers in a general register, universal computation, robustness, experimental feasibility or superiority over periodic or disconnected architectures. The geometric realization, rather than the standard Euler decomposition or tensor lifting, is the specific mathematical contribution.

## Selected statements

The standalone Challenge imports only Mathlib and contains concrete definitions of the infinite graph, local controls, physical propagator, register encodings and gate action. The Solution imports the substantive verified library. The 49 selected declarations cover auxiliary propositions, certified recurrence and register dimensions, the exact all-input gate, single occupation and local resource bounds. The full 208-module source library has passed Lean/Mathlib checking, and all 49 selected statements passed independent Comparator verification using Lean default, NanoDa and con-ron. Registry review and independent human scientific assessment remain outstanding.

| Lean declaration | Source module |
| --- | --- |
| `admitted_zero` | `AmmannBeenkerCutProject` |
| `mate_involutive` | `AmmannBeenkerGraph` |
| `canonicalPlateauHeight_ge_five` | `AmmannBeenkerPlateauOperator` |
| `plateauPotential_normalized_norm_le` | `AmmannBeenkerPlateauOperator` |
| `centralLift_admitted` | `AmmannBeenkerCentralPatch` |
| `exact_recurrent_natural_plateau_pairs` | `AmmannBeenkerNaturalPlateauPairs` |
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
| `registerNonemptyHamiltonian_bound` | `AmmannBeenkerFiniteRegisterInduction` |
| `registerNonemptyHamiltonian_selfAdjoint` | `AmmannBeenkerFiniteRegisterInduction` |
| `registerNonemptyProduct_inner` | `AmmannBeenkerFiniteRegisterBasis` |
| `naturalFiniteRegisterPlane_dimension` | `AmmannBeenkerFiniteRegisterBasis` |
| `registerCoordinates_leftInverse` | `AmmannBeenkerFiniteRegisterOccupation` |
| `registerCoordinates_rightInverse` | `AmmannBeenkerFiniteRegisterOccupation` |
| `registerNonemptyProduct_apply` | `AmmannBeenkerFiniteRegisterOccupation` |
| `registerRelabel_mem` | `AmmannBeenkerFiniteRegisterPermutations` |
| `registerRelabel_apply` | `AmmannBeenkerFiniteRegisterPermutations` |
| `registerRelabel_norm` | `AmmannBeenkerFiniteRegisterPermutations` |
| `registerRelabel_add` | `AmmannBeenkerFiniteRegisterPermutations` |
| `registerRelabel_smul` | `AmmannBeenkerFiniteRegisterPermutations` |
| `registerRelabelLinear_bound` | `AmmannBeenkerFiniteRegisterPermutations` |
| `registerFiniteExchange_eigen` | `AmmannBeenkerFiniteRegisterExchange` |
| `naturalFiniteExchange_inner` | `AmmannBeenkerFiniteRegisterExchange` |
| `naturalFiniteExchangePlane_dimension` | `AmmannBeenkerFiniteRegisterExchange` |
| `naturalFreeMatrix_unitary` | `AmmannBeenkerNaturalUnitaryDrift` |
| `naturalSelectedGateFactor_spectator` | `AmmannBeenkerFiniteRegisterInteractionFrame` |
| `naturalSelectedGateVector_mem` | `AmmannBeenkerFiniteRegisterInteractionFrame` |
| `naturalSelectedRegister_allStatistics_gate_bounded` | `AmmannBeenkerFiniteRegisterGateResources` |
| `naturalSelectedExchangeProtocol_occupation` | `AmmannBeenkerFiniteRegisterExchangeGate` |
| `naturalSelectedRegisterProtocol_occupation` | `AmmannBeenkerFiniteRegisterExchangeGate` |
| `naturalSelectedFamily_single` | `AmmannBeenkerFiniteRegisterGateResources` |
| `naturalSelectedSupport_bound` | `AmmannBeenkerFiniteRegisterGateResources` |
| `naturalSelectedPulse_resource_bounds` | `AmmannBeenkerFiniteRegisterGateResources` |

The fourteen predecessor registry records are listed individually in [formalization.yaml](formalization.yaml). See [Chapter 2](../../docs/work-in-progress.md) for the mathematical development.
