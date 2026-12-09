# Theorem 19 — Mathematical model and certified registers

[↑ Back to theorem 19](../README.md#119-exact-programmable-all-to-all-two-qubit-entangling-control-in-arbitrarily-large-finite-quantum-registers-without-leakage-on-an-infinite-ammannbeenker-graph) · [Proof record](natural-selective-entangling-control.md) · [Table of contents](../README.md#table-of-contents)

## Geometry and physical assumptions

The graph has vertex set V consisting of admitted integer lifts in ℤ⁴, where ℤ denotes the integers. Their physical positions are given by the fixed cut-and-project map of theorem 7; graph edges are the existing colored nearest-neighbor matchings. The formal model is the centered admitted-vertex graph, not an arbitrary tiling realization. The one-particle Hamiltonian is the canonical bounded plateau Hamiltonian, with height C = 4 + 2√2 in normalized energy units. The two orthogonal unit-norm ring states A and B have energies C + 3/16 and C + 1/4, respectively. Their disjoint eight-site supports lie within physical distance two of the cell center, in units of the graph edge length.

A finite family is certified by the complete candidate neighborhood recurrence test. In the formal declarations, S is a finite set of eligible centers, v is an injective map from the N cell indices into S, and n is the natural number N−1. For the existence theorem S has exactly N members. The hypotheses on S require remoteness strictly greater than four, preservation of admission/exclusion under translation of every candidate lift, and disjointness of all translated candidate neighborhoods as sets of lifts, including the excluded lifts. The existence theorem permits any real prescribed lower bound on distance from the origin and any nonnegative prescribed lower bound on pair separation, both strict. The register is finite and already occupied. This is not a limit involving infinitely many particles.

The full ordered space consists of square-summable complex amplitudes on Vᴺ. The logical space K is the tensor product of N copies of ℂ², where ℂ denotes the complex numbers. Each basis word assigns A or B to every cell, and its physical vector is the product of those normalized ring states. The three encodings are isometries on K, meaning that inner products are preserved. In the symmetric and antisymmetric cases the particle-coordinate permutations are summed with normalization 1/√(N!), where N! is the factorial of N; the fermionic sum includes the sign of each permutation. Distinct ordered sectors are orthogonal because the cells are disjoint.

See the [finite-register proof](natural-finite-register-preparation.md), [radial interaction proof](natural-radial-entanglement.md) and [local-control proof](natural-single-qubit-unitary-control.md) for the established model and foundations.

## Exact gate statement and quantifier order

**Verified theorem.** For every integer N ≥ 2 and every certified family of N distinct remote cells with mutually disjoint complete candidate neighborhoods, use the same infinite graph, unchanged canonical bounded plateau and established compact modes A and B. Here certification means that each admitted center has physical norm strictly greater than four in unit-edge coordinates, its integer-lift translation preserves admission and exclusion on every member of centralRecurrenceLifts (the finite complete candidate neighborhood), and any two translated candidate neighborhoods are disjoint as sets of lattice lifts, including excluded candidates. Choose an injective enumeration of the occupied centers; the existence statement provides exactly N centers, arbitrarily remote and with any prescribed nonnegative minimum separation. Use one particle per cell. The logical space K is the tensor product of N copies of the two-dimensional complex space, with dimension 2ᴺ and logical basis 0 = A and 1 = B. Let E denote any of the three isometric encodings of K in the full N-particle Hilbert space: ordered (distinguishable particles), normalized symmetric (identical bosons), or normalized antisymmetric (identical fermions).

Fix a positive radial strength J in the normalized energy units, and choose one finite-range radial profile from theorem 16 covering every occupied pair, before selecting a gate. Keep the profile, cells, particles and permanent Hamiltonian fixed for all subsequent selections. The interaction can be switched globally on or off; local gates use only the existing signed onsite and matched-edge controls of theorem 18, with the radial interaction off.

For any distinct cell indices a and b and any real angle φ, the theorem establishes a finite control schedule depending on the chosen pair and angle but not on the input state. Write Z = diag(1,−1) in the A/B basis, with Zₐ and Zᵦ denoting its action on the corresponding logical factors and identity elsewhere. The target unitary is

Vₐᵦ(φ) = exp(−iφ ZₐZᵦ),

where i is the imaginary unit and exp denotes the matrix exponential. Let Fₙ(t) be the tensor product of N copies of the known free one-qubit propagator at elapsed time t, G(t) the actual switched full-space propagator, and T the total duration. The operator identity on K established by the individual gate certificates is

G(T) E = z E Fₙ(T) Vₐᵦ(φ),    |z| = 1,

with one input-independent complex phase z. The same schedule works in all three encodings. The schedule preserves the norm, the encoded space E(K), and exactly one particle in each occupied cell at every time, including the switches between controls. No collective spectral gap, new permanent wells, particle motion between cells, or measurements during the gate are assumed.

For CZ and CNOT the rightmost gate in the same equation is replaced by the corresponding two-cell logical operator. Let Fₙ(t) denote the N-fold free logical propagator, with the subscript referring to N, and E any one of the three encodings. The actual physical free propagator is the exponential of the sum of the unchanged one-particle Hamiltonians over coordinates. Its restriction to the logical space is E Fₙ(t). The global radial interaction is a bounded real diagonal multiplier, the same on every coordinate pair and invariant under permutations. Radial and local intervals never overlap. All choices of the gate schedule and complex scalar precede the input and statistics quantifiers.

## Unified formal statement and arbitrary size

The new `FiniteRegisterEchoPathCertificate` collects initial and final identities, continuity, full-space differential equation, exchange equivariance, all-time encoded-plane membership, norm and occupation for the concrete chronological path. The `FiniteRegisterEchoGateCertificate` collects the physical ordered and exchange endpoint identities and the spectator density equality on the same program. `FiniteRegisterEchoZZCertified`, `FiniteRegisterEchoCZCertified` and `FiniteRegisterEchoCNOTCertified` give the particular schedule witnesses, phase, duration and certificates.

The two principal declarations for a future consolidated statement are:

- `naturalFiniteEcho_allToAll`: for every certified family, for every distinct ordered pair and every J > 0, the arbitrary-angle ZZ, CZ and both directed CNOT certificates exist. The geometry is fixed before gate selection and the schedules and scalar phases are fixed before arbitrary inputs and statistics.
- `naturalFiniteEcho_arbitrarilyLarge_allToAll`: for every N = n+1 and prescribed remoteness and nonnegative separation, the established recurrence yields a certified family of N cells on the same infinite graph. Its logical dimension is 2ᴺ in each encoding and it satisfies the all-to-all property. For N ≥ 2 the pair quantification is nonvacuous.

The existence and dimension dependencies are the established finite-register results of theorems 15 and 18, in particular `naturalFiniteRegister_certified_exists`, `naturalFiniteRegisterPlane_dimension` and `naturalFiniteExchangePlane_dimension`. The new gate construction does not introduce another graph, confinement well, collective gap, or effective-only dynamics.

The finite-register existence and dimension declarations are in the [existence module](../SpectralGeometry/AmmannBeenkerFiniteRegisterExistence.lean), [basis module](../SpectralGeometry/AmmannBeenkerFiniteRegisterBasis.lean) and [exchange module](../SpectralGeometry/AmmannBeenkerFiniteRegisterExchange.lean). The principal declarations of theorem 19 are in [AmmannBeenkerFiniteRegisterRadial.lean](../SpectralGeometry/AmmannBeenkerFiniteRegisterRadial.lean).

[↑ Back to theorem 19](../README.md#119-exact-programmable-all-to-all-two-qubit-entangling-control-in-arbitrarily-large-finite-quantum-registers-without-leakage-on-an-infinite-ammannbeenker-graph) · [Proof record](natural-selective-entangling-control.md) · [Table of contents](../README.md#table-of-contents)
