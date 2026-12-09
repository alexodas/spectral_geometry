# Theorem 19 — Leakage, statistics and spectator quantum information

[↑ Back to theorem 19](../README.md#119-exact-programmable-all-to-all-two-qubit-entangling-control-in-arbitrarily-large-finite-quantum-registers-without-leakage-on-an-infinite-ammannbeenker-graph) · [Proof record](natural-selective-entangling-control.md) · [Table of contents](../README.md#table-of-contents)

## Encoded space, all-time invariance and occupation

Let K be the logical tensor product of N two-dimensional cell spaces, and let E be the ordered, normalized symmetric or normalized antisymmetric isometric encoding into the full N-particle space. The encoded subspace E(K) is invariant under every physical segment. The radial restriction is diagonal and self-adjoint, so its orthogonal complement is invariant as well. The three local pulse operators have the same invariance and preserve norm by the established local-control theorem. Composition of these maps preserves membership and norm at every elapsed time, including every switch. For a normalized input, the probability of finding amplitude outside E(K) is exactly zero. In every physical configuration with nonzero amplitude there is exactly one particle coordinate in each occupied cell. This is a support statement, not just an expectation value.

Particle permutations commute with the physical operators, including the radial multiplier. The exchange map is isometric on the ordered encoded subspace because disjoint cell supports make the coordinate-permuted sectors orthogonal. Symmetrizing or antisymmetrizing does not change the logical cell labels. These facts identify the same encoded amplitudes and the same phase in the three statistics.

## Complete spectator reduced density matrix

For the spectator subsystem, denote the selected pair's bits by p ∈ {0,1}², the spectator word by u, and the complete logical amplitude by c(p,u). In the common free interaction frame the spectator reduced density matrix is

ρ(u,v) = Σₚ c(p,u) conjugate(c(p,v)),

where the sum traces out the selected pair and u,v run over every spectator word. ZZ and CZ multiply each amplitude by a unit-modulus factor depending only on p and the input-independent global phase; those factors cancel in every density entry. CNOT instead permutes p by an involution, leaving the sum unchanged after reindexing. These arguments preserve every matrix entry, not only probabilities, and hold without separability or normalization assumptions. Linearity extends them to finite mixtures. The formal coefficient-to-physical-vector identities connect the density statement to the actual endpoints in the three encodings.

Formal anchors: `finiteRegisterEchoSpectatorDensity`, `finiteRegisterEchoZZ_spectatorDensity`, `finiteRegisterEchoCZ_spectatorDensity`, `finiteRegisterEchoCNOT_spectatorDensity`, their mixture declarations, `naturalFiniteEcho_programmableSpectatorEndpoint`, `naturalFiniteEcho_CZSpectatorEndpoint`, and `naturalFiniteEcho_CNOTSpectatorEndpoint`. The spectator density equality is an endpoint statement relative to free evolution, not an assertion that the spectators are dynamically unchanged throughout the protocol. Preservation of the pair-versus-rest Schmidt coefficients for pure states is the mathematical consequence of the local-on-pair endpoint; a separate Schmidt-spectrum declaration has not been added.

For a pure input, the equality of the spectator reduced density matrix implies that its eigenvalues and thus the Schmidt coefficients across the selected-pair/rest bipartition are unchanged. This follows from the endpoint unitary acting only on the pair; it is not an additional separately formalized Schmidt-spectrum theorem. For mixed inputs, the finite linear-combination identities imply the density statement for ordinary finite mixtures with nonnegative weights summing to one. The formal matrix equality is more general than diagonal probabilities and does not assume normalization. It concerns cell-labelled logical factors in the common free interaction frame, not unlabelled particles or stationary laboratory-frame spectators. Temporary spectator interactions and changes to correlations involving the selected pair are allowed.

## Path and endpoint certificates

The full chronological, exchange, norm and occupation statements are collected in `FiniteRegisterEchoPathCertificate`, and the all-input endpoint and reduced-density identity in `FiniteRegisterEchoGateCertificate`. Both appear in the ZZ, CZ and CNOT certificates in [the Lean module](../SpectralGeometry/AmmannBeenkerFiniteRegisterRadial.lean).

[↑ Back to theorem 19](../README.md#119-exact-programmable-all-to-all-two-qubit-entangling-control-in-arbitrarily-large-finite-quantum-registers-without-leakage-on-an-infinite-ammannbeenker-graph) · [Proof record](natural-selective-entangling-control.md) · [Table of contents](../README.md#table-of-contents)
