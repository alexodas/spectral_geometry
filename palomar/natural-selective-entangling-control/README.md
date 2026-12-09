# Exact programmable all-to-all two-qubit entangling control in arbitrarily large finite quantum registers without leakage on an infinite Ammann–Beenker graph

**Research candidate — not consolidated, not submitted.** The root README remains the canonical consolidated scientific record. The current proof narrative is in [Chapter 2](../../docs/work-in-progress.md).

## Executive summary

**Choose any two qubits in an already occupied finite register and apply an exact programmable entangling gate without losing encoded information.** B13 establishes, on the same infinite Ammann–Beenker graph and unchanged canonical plateau, arbitrary-angle ZZ, controlled-Z and both directed controlled-NOT gates on every certified finite family of distinct remote cells with disjoint complete neighborhoods. There is one particle per cell, with two compact ring modes encoding a qubit. The result holds for arbitrary coherent inputs, including pre-existing entanglement, for distinguishable particles, identical bosons and identical fermions in the cell-labelled encoding.

Fix J > 0 and a radial interaction profile covering the occupied family. For a chosen pair and angle, four nonnegative radial intervals with total duration π/J are interleaved with four local three-unit blocks for ZZ or CZ, or five for CNOT including an initial Hadamard. Only the two chosen cells are individually addressed. In the common free interaction frame the endpoint is exactly the requested logical gate, up to a single input-independent unit scalar. Every entry of the spectator reduced density matrix is unchanged at the endpoint, including correlations among spectators; finite mixtures are covered. The chronological path is continuous at the switches and solves the actual full-space Schrödinger equation away from them. Throughout the path the encoded plane, norm and unique occupation are preserved in all three statistics. At fixed J the total durations are 12 + π/J and 15 + π/J, respectively. The full-space interaction operator norm is at most |J|N(N−1)/2 for N occupied cells; the covering range can grow with the register diameter.

**Scope.** The proof uses established compact modes, parity-dependent bounded radial interactions and signed finite-duration local controls on the unchanged graph. It establishes an all-input gate rather than preparation of a known state. Standard selective recoupling, Hadamard/CZ identities and universality are not novelty claims. There is no claim of optimality, constant total control cost, hardware feasibility, fault tolerance, robustness, a laboratory-frame ray-return wait or an arbitrary finite-circuit synthesis theorem. The main formal statements passed Lean/Mathlib checking; independent comparison and scientific assessment must be reported separately. B13 is an author-designated research candidate, not yet consolidated or registered.

## Selected statements

- `SpectralGeometry.AmmannBeenker.admitted_zero`
- `SpectralGeometry.AmmannBeenker.mate_involutive`
- `SpectralGeometry.AmmannBeenker.canonicalPlateauHeight_ge_five`
- `SpectralGeometry.AmmannBeenker.plateauPotential_normalized_norm_le`
- `SpectralGeometry.AmmannBeenker.centralLift_admitted`
- `SpectralGeometry.AmmannBeenker.exact_recurrent_natural_plateau_pairs`
- `SpectralGeometry.AmmannBeenker.registerL2_summable_sq`
- `SpectralGeometry.AmmannBeenker.registerL2_mem_of_sq`
- `SpectralGeometry.AmmannBeenker.registerSlice_add`
- `SpectralGeometry.AmmannBeenker.registerSlice_smul`
- `SpectralGeometry.AmmannBeenker.registerAssemble_mem`
- `SpectralGeometry.AmmannBeenker.registerProduct_summable`
- `SpectralGeometry.AmmannBeenker.registerRight_summable`
- `SpectralGeometry.AmmannBeenker.registerRightLinear_bound`
- `SpectralGeometry.AmmannBeenker.registerSwap_mem`
- `SpectralGeometry.AmmannBeenker.registerSwap_norm`
- `SpectralGeometry.AmmannBeenker.registerRe_mem`
- `SpectralGeometry.AmmannBeenker.registerIm_mem`
- `SpectralGeometry.AmmannBeenker.registerJoin_mem`
- `SpectralGeometry.AmmannBeenker.registerRe_add`
- `SpectralGeometry.AmmannBeenker.registerIm_add`
- `SpectralGeometry.AmmannBeenker.registerRe_smul`
- `SpectralGeometry.AmmannBeenker.registerIm_smul`
- `SpectralGeometry.AmmannBeenker.registerComplexLinear_bound`
- `SpectralGeometry.AmmannBeenker.registerNonemptyHamiltonian_bound`
- `SpectralGeometry.AmmannBeenker.registerNonemptyHamiltonian_selfAdjoint`
- `SpectralGeometry.AmmannBeenker.registerNonemptyProduct_inner`
- `SpectralGeometry.AmmannBeenker.naturalFiniteRegisterPlane_dimension`
- `SpectralGeometry.AmmannBeenker.registerCoordinates_leftInverse`
- `SpectralGeometry.AmmannBeenker.registerCoordinates_rightInverse`
- `SpectralGeometry.AmmannBeenker.registerNonemptyProduct_apply`
- `SpectralGeometry.AmmannBeenker.registerRelabel_mem`
- `SpectralGeometry.AmmannBeenker.registerRelabel_apply`
- `SpectralGeometry.AmmannBeenker.registerRelabel_norm`
- `SpectralGeometry.AmmannBeenker.registerRelabel_add`
- `SpectralGeometry.AmmannBeenker.registerRelabel_smul`
- `SpectralGeometry.AmmannBeenker.registerRelabelLinear_bound`
- `SpectralGeometry.AmmannBeenker.registerFiniteExchange_eigen`
- `SpectralGeometry.AmmannBeenker.naturalFiniteExchange_inner`
- `SpectralGeometry.AmmannBeenker.naturalFiniteExchangePlane_dimension`
- `SpectralGeometry.AmmannBeenker.naturalFreeMatrix_unitary`
- `SpectralGeometry.AmmannBeenker.naturalSelectedGateFactor_spectator`
- `SpectralGeometry.AmmannBeenker.naturalSelectedGateVector_mem`
- `SpectralGeometry.AmmannBeenker.naturalSelectedRegister_allStatistics_gate_bounded`
- `SpectralGeometry.AmmannBeenker.naturalSelectedExchangeProtocol_occupation`
- `SpectralGeometry.AmmannBeenker.naturalSelectedRegisterProtocol_occupation`
- `SpectralGeometry.AmmannBeenker.naturalSelectedFamily_single`
- `SpectralGeometry.AmmannBeenker.naturalSelectedSupport_bound`
- `SpectralGeometry.AmmannBeenker.naturalSelectedPulse_resource_bounds`
- `SpectralGeometry.AmmannBeenker.radialDecoder_exact`
- `SpectralGeometry.AmmannBeenker.registerDiagonal_mem`
- `SpectralGeometry.AmmannBeenker.registerDiagonalLinear_bound`
- `SpectralGeometry.AmmannBeenker.radialInteractionProfile_continuous`
- `SpectralGeometry.AmmannBeenker.radialInteractionProfile_zero`
- `SpectralGeometry.AmmannBeenker.radialPairWeight_bound`
- `SpectralGeometry.AmmannBeenker.parallelRadialWeight_relabel`
- `SpectralGeometry.AmmannBeenker.parallelRegisterWeight_bound`
- `SpectralGeometry.AmmannBeenker.naturalFiniteRegister_certified_exists`
- `SpectralGeometry.AmmannBeenker.finiteRegisterRadialRange_ge`
- `SpectralGeometry.AmmannBeenker.finiteRegisterRadialWeight_on_support`
- `SpectralGeometry.AmmannBeenker.finiteRegisterRadialInteraction_basis`
- `SpectralGeometry.AmmannBeenker.naturalFiniteRadialHamiltonian_basis`
- `SpectralGeometry.AmmannBeenker.naturalFiniteRadialHamiltonian_orthogonal_invariant`
- `SpectralGeometry.AmmannBeenker.naturalFiniteRadialPropagator_relative`
- `SpectralGeometry.AmmannBeenker.finiteRegisterEcho_energy`
- `SpectralGeometry.AmmannBeenker.finiteRegisterEcho_selectivePhase`
- `SpectralGeometry.AmmannBeenker.finiteRegisterEcho_arbitraryAngle`
- `SpectralGeometry.AmmannBeenker.finiteRegisterEchoClockMatrix_unitary`
- `SpectralGeometry.AmmannBeenker.finiteRegisterEchoClockMatrix_intertwine`
- `SpectralGeometry.AmmannBeenker.naturalFiniteEchoClockFlip_block`
- `SpectralGeometry.AmmannBeenker.naturalFiniteEcho_programmableEndpoint`
- `SpectralGeometry.AmmannBeenker.finiteRegisterEchoCZ_phase_identity`
- `SpectralGeometry.AmmannBeenker.naturalFiniteEcho_CZEndpoint`
- `SpectralGeometry.AmmannBeenker.finiteRegisterEchoCNOT_coefficient`
- `SpectralGeometry.AmmannBeenker.finiteRegisterEchoHadamardBlock_exists`
- `SpectralGeometry.AmmannBeenker.finiteRegisterEchoCNOTFinalBlock_exists`
- `SpectralGeometry.AmmannBeenker.naturalFiniteEcho_CNOTEndpoint`
- `SpectralGeometry.AmmannBeenker.finiteRegisterEchoZZ_spectatorDensity`
- `SpectralGeometry.AmmannBeenker.finiteRegisterEchoCZ_spectatorDensity`
- `SpectralGeometry.AmmannBeenker.finiteRegisterEchoCNOT_spectatorDensity`
- `SpectralGeometry.AmmannBeenker.finiteRegisterEchoZZ_spectatorDensity_mixture`
- `SpectralGeometry.AmmannBeenker.finiteRegisterEchoCZ_spectatorDensity_mixture`
- `SpectralGeometry.AmmannBeenker.finiteRegisterEchoCNOT_spectatorDensity_mixture`
- `SpectralGeometry.AmmannBeenker.naturalFiniteEcho_programmableSpectatorEndpoint`
- `SpectralGeometry.AmmannBeenker.naturalFiniteEcho_CZSpectatorEndpoint`
- `SpectralGeometry.AmmannBeenker.naturalFiniteEcho_CNOTSpectatorEndpoint`
- `SpectralGeometry.AmmannBeenker.finiteRegisterEchoProgramPath_certificate`
- `SpectralGeometry.AmmannBeenker.finiteRegisterEchoControlProgramPath_certificate`
- `SpectralGeometry.AmmannBeenker.finiteRegisterEchoCNOTProgramPath_certificate`
- `SpectralGeometry.AmmannBeenker.naturalFiniteEcho_ZZCertified`
- `SpectralGeometry.AmmannBeenker.naturalFiniteEcho_CZCertified`
- `SpectralGeometry.AmmannBeenker.naturalFiniteEcho_CNOTCertified`
- `SpectralGeometry.AmmannBeenker.naturalFiniteEcho_allToAll`
- `SpectralGeometry.AmmannBeenker.naturalFiniteEcho_arbitrarilyLarge_allToAll`
- `SpectralGeometry.AmmannBeenker.finiteRegisterRadialWeight_pairCount_bound`
- `SpectralGeometry.AmmannBeenker.finiteRegisterRadialInteraction_pairCount_bound`

## Verification

The 96 selected statements include inherited dependencies, physical radial action, gate endpoints, chronological path certificates, spectator density and the unified all-to-all result. The Challenge imports only Mathlib; the Solution imports the substantive B13 module. Run from the repository root:

```sh
lake build B13Challenge B13Solution
bash scripts/verify-comparator.sh palomar/natural-selective-entangling-control/comparator.json
ruby scripts/validate-formalization.rb palomar/natural-selective-entangling-control/formalization.yaml
```

Full Lean verification passed before this package relocation. Independent comparison is pending. The current Challenge is a research comparison of 2182 lines and exceeds Palomar's 1,000-line/100-KiB Challenge limits. Reduction and re-verification are required before submission; no registry readiness is claimed. Historical packages and metadata remain unchanged.
