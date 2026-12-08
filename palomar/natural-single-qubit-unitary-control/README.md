# Exact independent single-qubit unitary control in arbitrarily large quantum registers, including entangled states, without leakage on an infinite Ammann–Beenker graph

Consolidated theorem 18 (B11.1); formally proved, independently compared and registered on 8 December 2026 as [PALOMAR-2026-12-08-000027 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-08-000027&version=1). The submitted executive summary and metadata are preserved verbatim.

## Executive summary

**Choose one qubit, perform any desired quantum gate on it, and leave the rest of the register undisturbed relative to its natural evolution.** The eighteenth theorem proves that this is possible exactly, on the same connected infinite Ammann–Beenker graph, for a register containing any finite number of qubits. It works even when the qubits are already entangled and their joint state is unknown.

Each qubit is stored in two compact wave patterns in a small cell, with one particle per cell. The cells are certified translated copies of the same local geometry, with disjoint complete neighborhoods. Earlier theorems established how to prepare known quantum states and generate entanglement. The new result is about controlling information that is already present: the same chosen operation works for every possible input state.

To act on one selected qubit, switch off the interaction between particles and apply three successive local control pulses of equal unit duration. The controls change onsite energies and the weights of eight matched edges only in the chosen cell. They need no adjustment elsewhere. The other qubits continue their known free evolution. When that evolution is factored out, the result is precisely the desired single-qubit unitary operation and identity on all other qubits, up to one common global phase. At every instant, including the switches between pulses, the state stays inside the logical space: leakage is exactly zero, the norm is conserved, and each occupied cell still contains exactly one particle. This holds for distinguishable particles, identical bosons and identical fermions in the cell-labelled encoding.

**Why it matters.** A quantum computer must manipulate an unknown state, not just prepare a known one. This result supplies the complete single-qubit part of that capability in our geometric model. The number of addressed sites (at most eight), matched edges (at most eight), control channels (two), pulse intervals (three), total duration and sufficient local control strengths are independent of register size. Exact invariance of the logical space, not an assumed collective spectral gap, prevents leakage. The result uses ideal signed controls on the unchanged bounded plateau; it does not establish robustness to control errors, hardware feasibility, an infinite-particle register or universal quantum computation. Selective entangling gates on a connected logical interaction graph remain a separate objective.

## Selected statements

The standalone Challenge imports only Mathlib and contains concrete definitions of the infinite graph, local controls, physical propagator, register encodings and gate action. The Solution imports the substantive verified library. The 49 selected declarations cover auxiliary propositions, certified recurrence and register dimensions, the exact all-input gate, single occupation and local resource bounds. The full 208-module source library has passed Lean/Mathlib checking, and all 49 selected statements passed independent Comparator verification using Lean default, NanoDa and con-ron. The result is registered; independent human scientific assessment remains outstanding. The metadata records the historical submission state.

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

The fourteen predecessor registry records are listed individually in [formalization.yaml](formalization.yaml). See [Theorem 18](../../README.md#118-exact-independent-single-qubit-unitary-control-in-arbitrarily-large-quantum-registers-including-entangled-states-without-leakage-on-an-infinite-ammannbeenker-graph) and the [complete mathematical proof record](../../docs/natural-single-qubit-unitary-control.md) for the mathematical development.
