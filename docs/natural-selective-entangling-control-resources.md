# Theorem 19 — Quantitative resources and physical limitations

[↑ Back to theorem 19](../README.md#119-exact-programmable-all-to-all-two-qubit-entangling-control-in-arbitrarily-large-finite-quantum-registers-without-leakage-on-an-infinite-ammannbeenker-graph) · [Proof record](natural-selective-entangling-control.md) · [Table of contents](../README.md#table-of-contents)

## Sufficient quantitative bounds

Each local block has three unit-duration pulses with signed matched-edge coefficients p and q, and a middle rotation parameter θ satisfying |p|, |q| ≤ π and 0 ≤ θ ≤ π/2. The corresponding onsite coefficients are 1/16, 1/16 − 2θ and 1/16. Only the two selected cells are individually addressed. The theorem 18 resource lemmas `naturalSelectedFamily_single`, `naturalSelectedSupport_bound` and `naturalSelectedPulse_resource_bounds` give at most eight onsite sites and eight existing matched edges for a single addressed cell, and a one-particle perturbation norm at most 1/16 + 2π in the normalized units. The fixed global radial range covers the occupied family and may increase with its diameter. The sharper norm bound |J|M, where M = N(N−1)/2 is the number of unordered pairs, follows by deleting the zero diagonal terms and bounding each remaining pair by |J|, including on configurations outside the encoded space. The new `finiteRegisterRadialInteraction_pairCount_bound` certificate identifies the original multiplication operator with the same operator constructed using the sharper bound. It is kernel-verified. Thus constant gate duration at fixed J is not a claim of constant total control cost or optimality.

An optional free wait to a multiple of 32π (the period associated with the free logical energy difference 1/16) could give a laboratory-frame ray-return endpoint if that property is separately proved; it is not required for the stated interaction-frame theorem. Common-clock composition for arbitrary finite circuits, measurement, hardware synthesis, noise and fault tolerance are separate objectives. Exact refocusing and general universality are established ideas; the nineteenth theorem's model-specific contribution is their realization using the actual graph parity interaction and bounded finite-duration controls with all-time logical invariance. Formal checking alone is not evidence of scientific priority or experimental feasibility.

| Resource | ZZ or CZ | Directed CNOT |
| --- | --- | --- |
| Global radial intervals | 4 | 4 |
| Local three-unit blocks | 4 | 5 |
| Elementary local intervals | 12 | 15 |
| Individually addressed cells | 2 | 2 |
| Total radial duration | π/J | π/J |
| Total time in normalized units | 12 + π/J | 15 + π/J |

In each local block the first and last matched-edge amplitudes satisfy |p|, |q| ≤ π and the middle onsite magnitude is at most 1/16 + π. The bound 1/16 + 2π is for the added real one-particle operator, not the complete N-particle Hamiltonian. At any one time only one of the chosen cells is locally addressed, with at most eight onsite vertices and eight existing matched edges. The global radial Hamiltonian uses all particle pairs while it is on. The bound |J|N(N−1)/2 is an upper bound on the norm of the added full-space interaction and need not be attained.

The cutoff parameter R equals the diameter of the register plus four; the profile vanishes at distances at least √(R²+1). The physical profile oscillates as a function of squared distance. Neither a fixed finite range independent of N, a uniform physical distance resolution nor a uniform total energy cost follows. The time formula assumes ideal switching with no additional overhead and fixed J. A local block uses three actual unit intervals, not a delta-function pulse. An optional laboratory-frame free wait and finite-circuit synthesis remain separate problems.

[↑ Back to theorem 19](../README.md#119-exact-programmable-all-to-all-two-qubit-entangling-control-in-arbitrarily-large-finite-quantum-registers-without-leakage-on-an-infinite-ammannbeenker-graph) · [Proof record](natural-selective-entangling-control.md) · [Table of contents](../README.md#table-of-contents)
