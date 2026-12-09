# Exact programmable all-to-all two-qubit entangling control in arbitrarily large finite quantum registers without leakage on an infinite Ammann–Beenker graph

**Research candidate — not consolidated, not submitted.** The root README remains the canonical consolidated scientific record. The current proof narrative is in [Chapter 2](../../docs/work-in-progress.md).

## Executive summary

**Choose any two qubits in an already occupied finite register and apply an exact programmable entangling gate without losing encoded information.** B13 establishes, on the same infinite Ammann–Beenker graph and unchanged canonical plateau, arbitrary-angle ZZ, controlled-Z and both directed controlled-NOT gates on every certified finite family of distinct remote cells with disjoint complete neighborhoods. There is one particle per cell, with two compact ring modes encoding a qubit. The result holds for arbitrary coherent inputs, including pre-existing entanglement, for distinguishable particles, identical bosons and identical fermions in the cell-labelled encoding.

Fix J > 0 and a radial interaction profile covering the occupied family. For a chosen pair and angle, four nonnegative radial intervals with total duration π/J are interleaved with four local three-unit blocks for ZZ or CZ, or five for CNOT including an initial Hadamard. Only the two chosen cells are individually addressed. In the common free interaction frame the endpoint is exactly the requested logical gate, up to a single input-independent unit scalar. Every entry of the spectator reduced density matrix is unchanged at the endpoint, including correlations among spectators; finite mixtures are covered. The chronological path is continuous at the switches and solves the actual full-space Schrödinger equation away from them. Throughout the path the encoded plane, norm and unique occupation are preserved in all three statistics. At fixed J the total durations are 12 + π/J and 15 + π/J, respectively. The full-space interaction operator norm is at most |J|N(N−1)/2 for N occupied cells; the covering range can grow with the register diameter.

**Scope.** The proof uses established compact modes, parity-dependent bounded radial interactions and signed finite-duration local controls on the unchanged graph. It establishes an all-input gate rather than preparation of a known state. Standard selective recoupling, Hadamard/CZ identities and universality are not novelty claims. There is no claim of optimality, constant total control cost, hardware feasibility, fault tolerance, robustness, a laboratory-frame ray-return wait or an arbitrary finite-circuit synthesis theorem. The main formal statements passed Lean/Mathlib checking and the full 96-statement independent Comparator with Lean, NanoDa and con-ron. The compact 41-statement Challenge also passed independent comparison with all three kernels; scientific assessment remains separate. B13 is an author-designated research candidate, not yet consolidated or registered.

## Selected statements

- `SpectralGeometry.AmmannBeenker.admitted_zero`
- `SpectralGeometry.AmmannBeenker.mate_involutive`
- `SpectralGeometry.AmmannBeenker.canonicalPlateauHeight_ge_five`
- `SpectralGeometry.AmmannBeenker.plateauPotential_normalized_norm_le`
- `SpectralGeometry.AmmannBeenker.centralLift_admitted`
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
- `SpectralGeometry.AmmannBeenker.registerCoordinates_leftInverse`
- `SpectralGeometry.AmmannBeenker.registerCoordinates_rightInverse`
- `SpectralGeometry.AmmannBeenker.registerRelabel_mem`
- `SpectralGeometry.AmmannBeenker.registerRelabel_add`
- `SpectralGeometry.AmmannBeenker.registerRelabel_smul`
- `SpectralGeometry.AmmannBeenker.registerRelabelLinear_bound`
- `SpectralGeometry.AmmannBeenker.naturalSelectedFamily_single`
- `SpectralGeometry.AmmannBeenker.naturalSelectedSupport_bound`
- `SpectralGeometry.AmmannBeenker.naturalSelectedPulse_resource_bounds`
- `SpectralGeometry.AmmannBeenker.registerDiagonal_mem`
- `SpectralGeometry.AmmannBeenker.registerDiagonalLinear_bound`
- `SpectralGeometry.AmmannBeenker.parallelRegisterWeight_bound`
- `SpectralGeometry.AmmannBeenker.finiteRegisterEchoZZ_spectatorDensity_mixture`
- `SpectralGeometry.AmmannBeenker.finiteRegisterEchoCZ_spectatorDensity_mixture`
- `SpectralGeometry.AmmannBeenker.finiteRegisterEchoCNOT_spectatorDensity_mixture`
- `SpectralGeometry.AmmannBeenker.naturalFiniteEcho_allToAll`
- `SpectralGeometry.AmmannBeenker.naturalFiniteEcho_arbitrarilyLarge_allToAll`
- `SpectralGeometry.AmmannBeenker.finiteRegisterRadialInteraction_pairCount_bound`

## Verification

The 41 selected statements include concrete definition dependencies, the unified all-to-all and arbitrary-size certificates, spectator mixtures and local/global resource bounds. The unchanged certificate definitions include the concrete trajectories, Hamiltonians, endpoints, norm and occupation properties. The Challenge imports only Mathlib; the Solution imports the substantive B13 module. Run from the repository root:

```sh
lake build B13Challenge B13Solution
bash scripts/verify-comparator.sh palomar/natural-selective-entangling-control/comparator.json
ruby scripts/validate-formalization.rb palomar/natural-selective-entangling-control/formalization.yaml
```

Full Lean verification passed. The full 96-statement research Comparator passed with Lean, NanoDa and con-ron at [`ff3855f`](https://github.com/alexodas/spectral_geometry/actions/runs/48209122411). Its exact Challenge, Solution and configuration are preserved in the [immutable verified snapshot](https://github.com/alexodas/spectral_geometry/tree/ff3855f089c2ff54a6708db91d61740fd93dfb92/palomar/natural-selective-entangling-control). A compact Challenge selecting 41 statements has been prepared; it preserves the unified all-to-all and arbitrary-size statements, physical paths, all three statistics, spectator density and mixtures, and local/global resource bounds. Its independent comparison passed with Lean default, NanoDa and con-ron at [`f4e8f9c`](https://github.com/alexodas/spectral_geometry/actions/runs/48211242264).

The compact Challenge has 959 lines and 64053 UTF-8 bytes, within both stated registry size limits. No submission readiness or scientific novelty is claimed until the final audit passes. Historical packages and metadata remain unchanged.
