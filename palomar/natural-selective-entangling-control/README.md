# Exact programmable all-to-all two-qubit entangling control in arbitrarily large finite quantum registers without leakage on an infinite Ammann–Beenker graph

**Consolidated theorem 19 — not submitted or registered.** The [root scientific record](../../README.md#119-exact-programmable-all-to-all-two-qubit-entangling-control-in-arbitrarily-large-finite-quantum-registers-without-leakage-on-an-infinite-ammannbeenker-graph) is canonical; the [complete mathematical proof record](../../docs/natural-selective-entangling-control.md) links the seven detailed accounts.

## Executive summary

**Can any two qubits in a large, already occupied quantum register be coupled selectively, without losing encoded information or disturbing the remaining qubits at the end of the gate?** This theorem gives an exact affirmative answer in an ideal Hamiltonian model on a fixed infinite Ammann–Beenker graph. The graph is obtained by projecting selected points of a four-dimensional integer lattice into the plane. Its bounded one-particle Hamiltonian has a constant onsite potential away from a fixed central region. A qubit is encoded by two orthogonal compact wave modes, A and B, supported on two disjoint eight-vertex rings of a recurrent cell. No new permanent confinement wells are introduced.

**Exact programmable gates.** For every integer N ≥ 2 and every certified family of N distinct remote cells with disjoint complete candidate neighborhoods, place one particle in each cell. Certification means that the admitted centers have physical distance greater than four from the origin, in units of graph edge length, and that translations preserve admission and exclusion throughout the complete candidate neighborhoods. Such families exist for every finite N ≥ 2 with any prescribed nonnegative minimum separation and any prescribed lower bound on remoteness. The logical space has complex dimension 2ᴺ, with basis labels 0 = A and 1 = B. Fix a positive interaction strength J in normalized energy units and the specifically constructed continuous, bounded, globally switchable, finite-range radial two-body profile that covers the register, before choosing a gate. The profile uses a cutoff parameter equal to the register diameter plus four, where the diameter is the maximum distance between occupied cell centers in units of graph edge length. The result does not hold for an arbitrary radial interaction merely satisfying these regularity and range conditions. For any two distinct cells a and b, the theorem constructs a finite physical control schedule implementing an arbitrary-angle ZZ gate exp(−iφ ZₐZᵦ), controlled-Z (CZ), or controlled-NOT (CNOT) in either direction. Here φ is any real angle, i is the imaginary unit, exp denotes the matrix exponential, and Z is the diagonal matrix with entries +1 and −1 acting on the indicated logical factor. CZ changes the sign of the joint basis state 11 only; CNOT flips its target bit when its control bit is 1.

**How selectivity is achieved.** The radial interaction depends only on physical particle separation and decodes the product of integer-lift parity signs on the occupied supports. It therefore generates exact diagonal couplings between every occupied pair. Four nonnegative radial intervals are interleaved with finite-duration local operations on only the two selected cells. Sign conjugation and exact phase cancellation remove the net unwanted interactions up to one global phase. The radial interaction is switched off during local operations, which use signed changes of onsite energies and weights of existing matched edges. The total normalized gate duration, with the reduced Planck constant ℏ set to one, is 12 + π/J for ZZ or CZ and 15 + π/J for either directed CNOT. At fixed J these times are independent of N, but the radial range can grow with the register diameter and the full-space interaction operator norm is at most JN(N−1)/2.

**Preservation of quantum information.** The same schedule implements the chosen gate on every encoded input, including unknown and already entangled states, in the frame that removes the known free evolution, up to a single input-independent complex phase of modulus one. It works for distinguishable particles, identical bosons and identical fermions, with logical qubits labelled by cells. The actual full-space evolution is continuous, satisfies the Schrödinger equation between switching instants, preserves the norm and encoded space at every time, and maintains exactly one particle in each cell. Thus leakage, the probability of leaving the encoded space, is identically zero throughout. The entire reduced density matrix of the remaining qubits is unchanged at the endpoint in the free interaction frame, including their mutual correlations; finite mixtures are also covered. This is not a claim that spectators remain stationary during the gate.

**Scientific scope and verification.** The contribution is the exact realization of selective recoupling by the specified geometry-dependent radial interaction and finite-duration controls on the actual infinite graph, without assuming a collective spectral gap or replacing the physical Hamiltonian by an effective logical matrix. General recoupling and elementary gate identities are established mathematics. The interaction is a designed, nonmonotone ideal law, not a derived material force. Hardware feasibility, robustness, optimality, arbitrary finite-circuit synthesis and independent scientific novelty assessment remain open. The 209-module Lean/Mathlib library passed proof checking; independent comparison of both the 96-statement research selection and the 41-statement compact Challenge passed with Lean default, NanoDa and con-ron. The mathematical development was generated by AI under the maintainer's research direction; independent human peer review is not claimed.

## Selected statements

- `SpectralGeometry.AmmannBeenker.admitted_zero` — The zero integer lift lies in the acceptance window.
- `SpectralGeometry.AmmannBeenker.mate_involutive` — Each colored graph neighbor matching is an involution.
- `SpectralGeometry.AmmannBeenker.canonicalPlateauHeight_ge_five` — The fixed canonical plateau height is at least five.
- `SpectralGeometry.AmmannBeenker.plateauPotential_normalized_norm_le` — The normalized bounded plateau onsite multiplier has pointwise norm at most one under the stated height hypothesis.
- `SpectralGeometry.AmmannBeenker.centralLift_admitted` — Every member of the seventeen-lift central patch is admitted.
- `SpectralGeometry.AmmannBeenker.registerL2_summable_sq` — The squared magnitudes of a register Hilbert-space vector form a summable family.
- `SpectralGeometry.AmmannBeenker.registerL2_mem_of_sq` — A complex coordinate function with summable squared magnitudes belongs to the register ℓ² space.
- `SpectralGeometry.AmmannBeenker.registerSlice_add` — Coordinate slicing is additive.
- `SpectralGeometry.AmmannBeenker.registerSlice_smul` — Coordinate slicing respects complex scalar multiplication.
- `SpectralGeometry.AmmannBeenker.registerAssemble_mem` — For a family of square-summable slices, if the sum of their squared ℓ² norms over the entire slice index set is finite, then the assembled coordinate function belongs to ℓ² on the product index set.
- `SpectralGeometry.AmmannBeenker.registerProduct_summable` — Tensor-product coordinate functions have summable squared magnitudes.
- `SpectralGeometry.AmmannBeenker.registerRight_summable` — Applying a bounded right-factor operator to slices preserves the required summability.
- `SpectralGeometry.AmmannBeenker.registerRightLinear_bound` — The lifted right-factor linear operator obeys its operator-norm bound.
- `SpectralGeometry.AmmannBeenker.registerSwap_mem` — Swapping coordinate factors preserves ℓ² membership.
- `SpectralGeometry.AmmannBeenker.registerSwap_norm` — Swapping tensor coordinates preserves norm.
- `SpectralGeometry.AmmannBeenker.registerRe_mem` — The real component of a complex register vector is square summable.
- `SpectralGeometry.AmmannBeenker.registerIm_mem` — The imaginary component of a complex register vector is square summable.
- `SpectralGeometry.AmmannBeenker.registerJoin_mem` — Joining real and imaginary square-summable components yields a complex ℓ² vector.
- `SpectralGeometry.AmmannBeenker.registerRe_add` — Taking real parts respects addition.
- `SpectralGeometry.AmmannBeenker.registerIm_add` — Taking imaginary parts respects addition.
- `SpectralGeometry.AmmannBeenker.registerRe_smul` — The real component of complex scaling obeys the standard real/imaginary formula.
- `SpectralGeometry.AmmannBeenker.registerIm_smul` — The imaginary component of complex scaling obeys the standard real/imaginary formula.
- `SpectralGeometry.AmmannBeenker.registerComplexLinear_bound` — Complexification of the bounded real linear operator satisfies its norm estimate.
- `SpectralGeometry.AmmannBeenker.registerCoordinates_leftInverse` — The coordinate tuple map followed by its inverse returns the original nested coordinate.
- `SpectralGeometry.AmmannBeenker.registerCoordinates_rightInverse` — The inverse coordinate map followed by the tuple map returns the original finite tuple.
- `SpectralGeometry.AmmannBeenker.registerRelabel_mem` — Relabeling coordinates along an equivalence preserves square summability.
- `SpectralGeometry.AmmannBeenker.registerRelabel_add` — Coordinate relabeling is additive.
- `SpectralGeometry.AmmannBeenker.registerRelabel_smul` — Coordinate relabeling respects complex scaling.
- `SpectralGeometry.AmmannBeenker.registerRelabelLinear_bound` — The coordinate relabeling linear map has the stated norm bound.
- `SpectralGeometry.AmmannBeenker.naturalSelectedFamily_single` — A single selected cell in the family leaves precisely one local perturbation of the canonical plateau Hamiltonian.
- `SpectralGeometry.AmmannBeenker.naturalSelectedSupport_bound` — At most eight onsite sites are used, and the eight indexed matching edges are actual graph adjacencies.
- `SpectralGeometry.AmmannBeenker.naturalSelectedPulse_resource_bounds` — The three unit-time pulses obey uniform signed amplitude and one-particle perturbation norm bounds.
- `SpectralGeometry.AmmannBeenker.registerDiagonal_mem` — A uniformly bounded real multiplier sends a register ℓ² vector to an ℓ² vector.
- `SpectralGeometry.AmmannBeenker.registerDiagonalLinear_bound` — The diagonal multiplication operator is bounded by the supplied nonnegative uniform multiplier bound.
- `SpectralGeometry.AmmannBeenker.parallelRegisterWeight_bound` — The original radial multiplier is bounded by |J|N²/2, sufficient to construct the full-space operator.
- `SpectralGeometry.AmmannBeenker.finiteRegisterEchoZZ_spectatorDensity_mixture` — The spectator density matrix is unchanged by the arbitrary-angle ZZ endpoint for finite linear combinations of pure-state density matrices.
- `SpectralGeometry.AmmannBeenker.finiteRegisterEchoCZ_spectatorDensity_mixture` — The corresponding finite-mixture identity holds for CZ.
- `SpectralGeometry.AmmannBeenker.finiteRegisterEchoCNOT_spectatorDensity_mixture` — The corresponding finite-mixture identity holds for directed CNOT.
- `SpectralGeometry.AmmannBeenker.naturalFiniteEcho_allToAll` — Every certified finite register admits arbitrary-angle ZZ, CZ and both directed CNOT schedules for every distinct pair and positive J, with the concrete all-time path and all-input gate certificates.
- `SpectralGeometry.AmmannBeenker.naturalFiniteEcho_arbitrarilyLarge_allToAll` — For every N = n+1 and prescribed remoteness and nonnegative separation, a certified family of exactly N cells exists with dimension 2ᴺ in all three encodings and the all-to-all gate property.
- `SpectralGeometry.AmmannBeenker.finiteRegisterRadialInteraction_pairCount_bound` — The actual full-space radial operator norm is at most |J|N(N−1)/2, including configurations outside the encoded subspace.

## Verification

The 41 selected statements include concrete definition dependencies, the unified all-to-all and arbitrary-size certificates, spectator mixtures and local/global resource bounds. The unchanged certificate definitions include the concrete trajectories, Hamiltonians, endpoints, norm and occupation properties. The Challenge imports only Mathlib; the Solution imports the substantive module for theorem 19. Run from the repository root:

```sh
lake build B13Challenge B13Solution
bash scripts/verify-comparator.sh palomar/natural-selective-entangling-control/comparator.json
ruby scripts/validate-formalization.rb palomar/natural-selective-entangling-control/formalization.yaml
```

Full Lean verification passed. The full 96-statement research Comparator passed with Lean, NanoDa and con-ron at [`ff3855f`](https://github.com/alexodas/spectral_geometry/actions/runs/48209122411). Its exact Challenge, Solution and configuration are preserved in the [immutable verified snapshot](https://github.com/alexodas/spectral_geometry/tree/ff3855f089c2ff54a6708db91d61740fd93dfb92/palomar/natural-selective-entangling-control). A compact Challenge selecting 41 statements has been prepared; it preserves the unified all-to-all and arbitrary-size statements, physical paths, all three statistics, spectator density and mixtures, and local/global resource bounds. Its independent comparison passed with Lean default, NanoDa and con-ron at [`f4e8f9c`](https://github.com/alexodas/spectral_geometry/actions/runs/48211242264).

The compact Challenge has 959 lines and 64053 UTF-8 bytes, within both stated registry size limits. The internal scientific and documentation audit has been completed; Palomar intake and registry review have not occurred, and independent scientific novelty assessment remains open. Historical packages and metadata remain unchanged.

## Internal scientific and documentation audit

The full Lean proof and both independent Comparator selections have passed. The compact Challenge contains concrete cut-and-project graph definitions, the canonical plateau and localized ring states, the diagonal multiplier and physical propagators, the three timed program types, the chronological path and gate certificates, and the arbitrary-size existence statement. The 41 selected declaration-to-source-module mappings were checked against actual declarations. The compact selection has nine principal gate/resource/mixture results and 32 inherited supporting statements. The complete 96-statement research snapshot is preserved above.

The cancellation identity is an exact diagonal sign-conjugation identity, not an instantaneous-pulse or average-Hamiltonian approximation. Established selective recoupling and generic gate synthesis are background; the specific contribution is the exact full-space realization with finite-duration local controls and occupation invariance in the graph model. The positive radial strength and globally switchable designed profile are assumptions of the ideal control model, not a derived material interaction. Constant duration at fixed strength does not imply constant physical cost: range and resolution depend on geometry, and the full-space interaction norm can grow quadratically. Spectator preservation is at the endpoint relative to free evolution, not every intermediate instant. Circuit composition, optional final free wait, physical robustness and independent priority or significance assessment remain open.

The current [Palomar submission guidelines](https://palomar-registry.org/how-to-submit) allow explicit package metadata and Comparator paths with a root Lake project. The Challenge satisfies the hard 1,000-line and 100-KiB limits, although it exceeds the preferred review surface of 300 lines and 32 KiB. It imports only Mathlib; the Solution imports the substantive proof module; the permitted axioms are propext, Quot.sound and Classical.choice. The local packaging checks are not an actual registry intake or review. The author subsequently authorized consolidation as theorem 19; submission and registration remain separate.
