## 2. Work in progress

[↑ Back to table of contents](../README.md#table-of-contents)

### 2.1. Current target theorem

**Author-designated research target — B13 (candidate nineteenth theorem).**

**Exact programmable all-to-all two-qubit entangling control in arbitrarily large finite quantum registers without leakage on an infinite Ammann–Beenker graph.**

**Scientific question.** Can we choose any two qubits in an already occupied quantum register, apply an exact entangling operation to them, and preserve the quantum information stored in all the other qubits? The [eighteenth theorem](../README.md#118-exact-independent-single-qubit-unitary-control-in-arbitrarily-large-quantum-registers-including-entangled-states-without-leakage-on-an-infinite-ammannbeenker-graph) supplies arbitrary independent one-qubit operations, even on entangled inputs. The [sixteenth theorem](../README.md#116-exact-phase-controlled-entanglement-through-radial-interactions-on-an-infinite-ammannbeenker-graph) supplies a distance-dependent entangling interaction for an isolated pair; the [seventeenth](../README.md#117-exact-simultaneous-preparation-of-arbitrarily-many-independent-identical-entangled-pairs-without-leakage-on-an-infinite-ammannbeenker-graph) supplies parallel independent pairs. Neither establishes programmable pair selection in an occupied register with arbitrary pre-existing correlations. The new objective is an operation on the entire logical space, not preparation of a particular known state.

**Candidate theorem (unified formal statement kernel-verified; not consolidated).** For every integer N ≥ 2 and every certified family of N distinct remote cells with mutually disjoint complete candidate neighborhoods, use the same infinite graph, unchanged canonical bounded plateau and established compact modes A and B. Use one particle per cell. The logical space K is the tensor product of N copies of the two-dimensional complex space, with dimension 2ᴺ and logical basis 0 = A and 1 = B. Let E denote any of the three isometric encodings of K in the full N-particle Hilbert space: ordered (distinguishable particles), normalized symmetric (identical bosons), or normalized antisymmetric (identical fermions).

Fix a positive radial strength J in the normalized energy units, and choose one finite-range radial profile from theorem 16 covering every occupied pair, before selecting a gate. Keep the profile, cells, particles and permanent Hamiltonian fixed for all subsequent selections. The interaction can be switched globally on or off; local gates use only the existing signed onsite and matched-edge controls of theorem 18, with the radial interaction off.

For any distinct cell indices a and b and any real angle φ, the candidate asserts a finite control schedule depending on the chosen pair and angle but not on the input state. Write Z = diag(1,−1) in the A/B basis, with Zₐ and Zᵦ denoting its action on the corresponding logical factors and identity elsewhere. The target unitary is

Vₐᵦ(φ) = exp(−iφ ZₐZᵦ),

where i is the imaginary unit and exp denotes the matrix exponential. Let Fₙ(t) be the tensor product of N copies of the known free one-qubit propagator at elapsed time t, G(t) the actual switched full-space propagator, and T the total duration. The operator identity on K established by the individual gate certificates is

G(T) E = z E Fₙ(T) Vₐᵦ(φ),    |z| = 1,

with one input-independent complex phase z. The same schedule must work in all three encodings. Require exact norm conservation, zero leakage from E(K), and exactly one particle in each occupied cell at every time, including the switches between controls. No collective spectral gap, new permanent wells, particle motion between cells, or measurements during the gate are assumed.

**Preservation of stored quantum information.** The target is identity on the complete spectator subsystem in the free interaction picture at the endpoint. Its reduced density operator must therefore be unchanged, including every correlation among spectators. The entanglement across the bipartition consisting of the selected pair and the remaining register is preserved; individual correlations crossing this partition may change. The selected pair may already be entangled with other cells. Temporary interactions among spectators during the sequence are permitted, but no leakage is permitted at any time. This is not a claim that every input acquires pairwise entanglement or that an arbitrary prescribed final concurrence is compatible with every unknown input.

**Explicit universality milestone.** The same candidate theorem includes the controlled-Z gate CZ, with diagonal entries (1,1,1,−1) on the selected pair, and both directed controlled-NOT gates CNOT. For logical bits x and y, CNOT with the first bit as control maps |x,y⟩ to |x,x⊕y⟩, where ⊕ means addition modulo two. For φ = π/4, local phase corrections convert Vₐᵦ(φ) into CZ; Hadamard operations on the target convert CZ into CNOT. These corrections and their composition with the radial gate and all free phases are verified in the component certificates in §2.2. A connected controllable edge set is the minimum sufficient milestone for the subsequent universality proof. The preferred stronger target permits direct selection of every pair. A separate [B14](multi-qubit-roadmap.md#b14--scalable-interacting-quantum-architecture) theorem will address exact implementation of arbitrary finite circuits and the subsequent readout model.

**Resource bounds.** The component certificates use four global radial intervals and four local unitary blocks for the arbitrary-angle gate and CZ, and four radial intervals and five local blocks for CNOT, with only the two selected cells individually addressed. Each local block has three unit-duration control intervals by theorem 18. At fixed J, the total duration is 12 + π/J for the arbitrary-angle gate and CZ, and 15 + π/J for CNOT, in normalized time units. The schedule lengths and durations are kernel-verified in the component certificates; they are sufficient bounds, not optimal bounds. Retain the conservative full-period variant and unfused local corrections as alternatives. The radial range depends on the register diameter and the total interaction norm can grow quadratically with N. No constant physical cost, fixed range independent of N, robustness, priority or experimental feasibility is claimed.

**Scientific context.** Exact selective recoupling and universal gate synthesis are established ideas; see [Leung, Chuang, Yamaguchi and Yamamoto (2000)](https://arxiv.org/abs/quant-ph/9904100), [Vandersypen and Chuang (2005)](https://doi.org/10.1103/RevModPhys.76.1037), and [Barenco et al. (1995)](https://doi.org/10.1103/PhysRevA.52.3457). The proposed model-specific contribution is the realization of exact programmable selection on the actual infinite Ammann–Beenker graph through the radial parity certificate and finite-duration local gates, with all-time logical invariance and explicit resources. Standard cancellation algebra and universality are not novelty claims. Further specialist comparison and independent scientific assessment remain open. See [B13](multi-qubit-roadmap.md#b13--geometric-pairing-and-selective-coupling) for complementary geometry and resource investigations.

### 2.2. Intermediate steps

**Current verification status.** The individual physical gate, trajectory and spectator-density certificates have passed the full Lean/Mathlib proof check and proof-hole audit. The unified B13 statement has also passed the full Lean/Mathlib proof check and proof-hole audit. The sharper full-space radial interaction norm estimate has passed the full Lean/Mathlib proof check and proof-hole audit. The final statement/resource audit remains open; the full Mathlib-only B13 Comparator passed for 96 selected statements with Lean, NanoDa and con-ron ([CI 48209122411](https://github.com/alexodas/spectral_geometry/actions/runs/48209122411)). The [dedicated candidate package](../palomar/natural-selective-entangling-control/) contains a compact 959-line, 64,053-byte Challenge within the stated source-size limits; all 41 selected statements passed independent comparison with Lean default, NanoDa and con-ron ([CI 48211242264](https://github.com/alexodas/spectral_geometry/actions/runs/48211242264)); the original verified snapshot is preserved. No consolidation, Palomar submission, independent novelty judgment or experimental validation is claimed. The technical verification record is maintained in [Chapter 4](building-and-verification.md#41-canonical-lean-module-catalogue).

**Step 1 — Global radial interaction on the complete finite register (kernel-verified).** Let N be the number of cells, vᵢ their centers, D the maximum center distance in unit-edge coordinates, and R = D + 4. The same radial profile from theorem 16 is used on every unordered particle pair. Its cutoff is one throughout the occupied ring supports: each ring site is at distance at most two from its center, so the distance between two occupied sites is at most R. The zero cutoff is √(R² + 1). The range is determined by the family of cells, not by the selected pair, angle, input or statistics.

On the Boolean ring basis, a word b assigns a bit bᵢ to each occupied cell. Write σᵢ ∈ {−1,+1} for the integer-lift parity of its center, Zᵢ for the diagonal logical operator with eigenvalues +1 on A and −1 on B, and J > 0 for the radial strength. The logical restriction of the physical interaction is

H = J Σᵢ<ⱼ σᵢσⱼ ZᵢZⱼ.

Indeed theorem 16 gives radial weight J σᵢσⱼ ζ(bᵢ)ζ(bⱼ) on a nonzero ring-word configuration, where ζ(0) = −1 and ζ(1) = +1. The two sign reversals relative to Z cancel. The physical multiplier is half the sum over ordered unequal coordinates, hence counts each unordered pair exactly once. Outside the support of the word the eigenvector identity is trivial. Including the established free energies ε(0) = C + 3/16 and ε(1) = C + 1/4, with C the common plateau energy, the total word energy is

E(b) = Σᵢ ε(bᵢ) + (J/2) Σᵢ Σⱼ≠ᵢ σᵢσⱼ ζ(bᵢ)ζ(bⱼ).

The actual bounded self-adjoint many-particle Hamiltonian of theorem 17, `naturalParallelRadialHamiltonian`, acts diagonally on these words without the independent-pair separation hypothesis. The logical span is invariant, its orthogonal complement is invariant by self-adjointness, and linearity gives the same phase law for every coherent input. The permutation-invariant interaction commutes with the normalized exchange maps. This proves encoded-plane and norm conservation and single occupation in each statistics sector during each radial segment.

Formal anchors in [AmmannBeenkerFiniteRegisterRadial.lean](../SpectralGeometry/AmmannBeenkerFiniteRegisterRadial.lean): `finiteRegisterRadialRange`, `finiteRegisterRadialWeight_on_support`, `finiteRegisterRadialInteraction_basis`, `naturalFiniteRadialHamiltonian_basis`, `naturalFiniteRadialHamiltonian_orthogonal_invariant`, `naturalFiniteRadialPropagator_mem_norm`, `naturalFiniteRadialExchange_mem_norm`, and `naturalFiniteRadialPropagator_relative`.

**Step 2 — Exact cancellation and arbitrary angle (kernel-verified).** Select two distinct indices a and b. Let Xₐ and Xᵦ be the logical inversions on these factors and identity elsewhere. Define Hₐ = Xₐ H Xₐ, Hᵦ = Xᵦ H Xᵦ and Hₐᵦ = XₐXᵦ H XᵦXₐ. All are diagonal and commute. Reversing the selected signs gives

H − Hₐ + Hₐᵦ − Hᵦ = 4J σₐσᵦ ZₐZᵦ.

Set Q = π/(2J). For any real target angle φ choose τ in [0, π/(4J)) by reducing σₐσᵦ φ modulo π and dividing the representative by 4J. Equivalently, 4J σₐσᵦ τ agrees with φ modulo π. A change of angle by an integer multiple of π contributes only a global scalar.

| Radial interval | Duration | Subsequent local operation for ZZ |
| --- | --- | --- |
| 1 | τ | Xₐ |
| 2 | Q − τ | Xᵦ |
| 3 | τ | Xₐ |
| 4 | Q − τ | Xᵦ |

The toggled interaction exponents sum to

τ(H − Hₐ + Hₐᵦ − Hᵦ) + Q(Hₐ + Hᵦ).

Mixed selected/spectator terms cancel. In the second term the selected pair and every spectator-only pair have coefficients of magnitude π. Since their logical eigenvalues are signs, each contributes the same scalar −1. With N−2 spectator cells, the residual scalar is (−1) raised to 1 + (N−2)(N−3)/2. Here the spectator-pair count is zero when there are fewer than two spectators. This count includes N = 2 and N = 3. The four durations are nonnegative, including possible zero intervals, and sum to 2Q = π/J. The resulting interaction-picture operator is exp(−iφ ZₐZᵦ) times one word-independent unit scalar. No instantaneous pulses, negative times or negative radial strength are used.

Formal anchors: `finiteRegisterEcho_energy`, `finiteRegisterEchoResidual_globalPhase`, `finiteRegisterEcho_energy_short`, `finiteRegisterEcho_selectivePhase`, `finiteRegisterEcho_arbitraryAngle`. The longer full-period construction with π/J instead of Q is a historical fallback, not needed by the verified schedule.

**Step 3 — Finite-duration physical gate composition (kernel-verified).** Let F(s) be the established one-cell free matrix at elapsed time s. For an intended interaction-picture local gate U, request the unitary F(s) U F(s)† from theorem 18. The intertwining identity

(F(s) U F(s)†) F(s) = F(s) U

restores the common free clock. The local gate lasts three time units and advances this clock by three. Radial blocks commute with the free propagator on the logical basis, and advance the same clock by their own duration. In the dark/bright coefficient basis, the logical ring inversion is the diagonal matrix diag(1,−1); the change between these bases is proved using the actual ring states. The bounded pulse parameters are chosen before the input coefficients and work in all three statistics. Each of the four physical local maps contributes a single unit scalar; multiplying these by the radial scalar gives the input-independent overall phase.

The eight-block chronological path uses the physical radial Hamiltonian on radial segments and the three established local Hamiltonians on each local segment, never both at once. The endpoint is the actual composition of the full-space propagators. The initial identity, endpoint identity, continuity at all switches (also for zero radial durations), Schrödinger derivative away from the 15 potential switch times, exchange equivariance, logical-plane and norm preservation, and unique occupation are formalized. These claims hold for every input in the appropriate encoded space; the differential equation itself holds on the full physical space. Total duration is 12 + π/J.

Formal anchors: `finiteRegisterEchoClockMatrix_unitary`, `finiteRegisterEchoClockMatrix_intertwine`, `naturalFiniteEchoClockFlip_block`, `finiteRegisterEchoSequence`, `naturalFiniteEcho_programmableEndpoint`, `finiteRegisterEchoProgramPath`, `finiteRegisterEchoProgramHamiltonian`, `finiteRegisterEchoProgramSwitches`, and the corresponding `Path_initial`, `Path_final`, `Path_continuous`, `Path_deriv`, `Path_exchange`, `Path_mem_norm`, `Path_exchange_mem_norm`, `Path_occupation` and `Path_exchange_occupation` declarations.

**Step 4 — Controlled-Z, directed controlled-NOT and spectator consequences (kernel-verified).** Let S† = diag(1,−i) in the ring basis and Hᴴ = [[1,1],[1,−1]]/√2 be Hadamard. For the selected pair,

S†ₐ S†ᵦ exp(−iπ ZₐZᵦ/4) = exp(−iπ/4) CZₐᵦ.

The phase corrections are incorporated into the last inversion on each selected cell. Each column in the following table denotes one chronological local block; the four radial intervals occur immediately before Xₐ, Xᵦ and the two final local operations.

| Gate | Initial block | After radial 1 | After radial 2 | After radial 3 | After radial 4 | Duration |
| --- | --- | --- | --- | --- | --- | --- |
| ZZ(φ) | — | Xₐ | Xᵦ | Xₐ | Xᵦ | 12 + π/J |
| CZ | — | Xₐ | Xᵦ | S†ₐXₐ | S†ᵦXᵦ | 12 + π/J |
| CNOT a→b | Hᴴᵦ | Xₐ | Xᵦ | S†ₐXₐ | HᴴᵦS†ᵦXᵦ | 15 + π/J |

For CZ and CNOT the radial duration is programmed at φ = π/4. The fused matrices are unitary and are each requested as one bounded local block, not as multiple successive blocks. All four subsequent local blocks of CNOT have the common clock shifted by three. The two Hadamard output components interfere exactly, giving CNOTₐ→ᵦ = Hᴴᵦ CZₐᵦ Hᴴᵦ, with logical action (x,y) ↦ (x,x⊕y). Interchanging a and b gives the reverse direction. Both endpoints are established for all coherent coefficients and all statistics. The CZ path uses the same eight-block structure; the nine-block CNOT path prepends the initial Hadamard to its time-shifted suffix. Its continuity, physical equation away from 18 potential switch times, exchange equivariance and all-time invariance, norm and occupation are also established.

Formal anchors: `finiteRegisterEchoCZ_phase_identity`, `naturalFiniteEcho_CZEndpoint`, `finiteRegisterEchoHadamardBlock_exists`, `finiteRegisterEchoCNOTFinalBlock_exists`, `finiteRegisterEchoCNOT_interference`, `naturalFiniteEcho_CNOTEndpoint`, the `finiteRegisterEchoControlProgramPath` and `finiteRegisterEchoCNOTProgramPath` families and their corresponding Hamiltonians and switch lists.

For the spectator subsystem, denote the selected pair's bits by p ∈ {0,1}², the spectator word by u, and the complete logical amplitude by c(p,u). In the common free interaction frame the spectator reduced density matrix is

ρ(u,v) = Σₚ c(p,u) conjugate(c(p,v)),

where the sum traces out the selected pair and u,v run over every spectator word. ZZ and CZ multiply each amplitude by a unit-modulus factor depending only on p and the input-independent global phase; those factors cancel in every density entry. CNOT instead permutes p by an involution, leaving the sum unchanged after reindexing. These arguments preserve every matrix entry, not only probabilities, and hold without separability or normalization assumptions. Linearity extends them to finite mixtures. The formal coefficient-to-physical-vector identities connect the density statement to the actual endpoints in the three encodings.

Formal anchors: `finiteRegisterEchoSpectatorDensity`, `finiteRegisterEchoZZ_spectatorDensity`, `finiteRegisterEchoCZ_spectatorDensity`, `finiteRegisterEchoCNOT_spectatorDensity`, their mixture declarations, `naturalFiniteEcho_programmableSpectatorEndpoint`, `naturalFiniteEcho_CZSpectatorEndpoint`, and `naturalFiniteEcho_CNOTSpectatorEndpoint`. The spectator density equality is an endpoint statement relative to free evolution, not an assertion that the spectators are dynamically unchanged throughout the protocol. Preservation of the pair-versus-rest Schmidt coefficients for pure states is the mathematical consequence of the local-on-pair endpoint; a separate Schmidt-spectrum declaration has not been added.

**Step 5 — Unified statement and arbitrary size (kernel-verified).** The new `FiniteRegisterEchoPathCertificate` collects initial and final identities, continuity, full-space differential equation, exchange equivariance, all-time encoded-plane membership, norm and occupation for the concrete chronological path. The `FiniteRegisterEchoGateCertificate` collects the physical ordered and exchange endpoint identities and the spectator density equality on the same program. `FiniteRegisterEchoZZCertified`, `FiniteRegisterEchoCZCertified` and `FiniteRegisterEchoCNOTCertified` give the particular schedule witnesses, phase, duration and certificates.

The two principal declarations for a future consolidated statement are:

- `naturalFiniteEcho_allToAll`: for every certified family, for every distinct ordered pair and every J > 0, the arbitrary-angle ZZ, CZ and both directed CNOT certificates exist. The geometry is fixed before gate selection and the schedules and scalar phases are fixed before arbitrary inputs and statistics.
- `naturalFiniteEcho_arbitrarilyLarge_allToAll`: for every N = n+1 and prescribed remoteness and nonnegative separation, the established recurrence yields a certified family of N cells on the same infinite graph. Its logical dimension is 2ᴺ in each encoding and it satisfies the all-to-all property. For N ≥ 2 the pair quantification is nonvacuous.

The existence and dimension dependencies are the established finite-register results of theorems 15 and 18, in particular `naturalFiniteRegister_certified_exists`, `naturalFiniteRegisterPlane_dimension` and `naturalFiniteExchangePlane_dimension`. The new gate construction does not introduce another graph, confinement well, collective gap, or effective-only dynamics.

**Step 6 — Resources, scope and outstanding audit.** Each local block has three unit-duration pulses with |p|, |q| ≤ π and 0 ≤ θ ≤ π/2. Only the two selected cells are individually addressed. The theorem 18 resource lemmas `naturalSelectedFamily_single`, `naturalSelectedSupport_bound` and `naturalSelectedPulse_resource_bounds` give at most eight onsite sites and eight existing matched edges for a single addressed cell, and a one-particle perturbation norm at most 1/16 + 2π in the normalized units. The fixed global radial range covers the occupied family and may increase with its diameter. The sharper norm bound |J|M, where M = N(N−1)/2 is the number of unordered pairs, follows by deleting the zero diagonal terms and bounding each remaining pair by |J|, including on configurations outside the encoded space. The new `finiteRegisterRadialInteraction_pairCount_bound` certificate identifies the original multiplication operator with the same operator constructed using the sharper bound. It is kernel-verified. Thus constant gate duration at fixed J is not a claim of constant total control cost or optimality.

An optional free wait to a multiple of 32π could give a laboratory-frame ray-return endpoint if that property is separately proved; it is not required for the stated interaction-frame theorem. The circuit-level common-clock composition of B14, measurement, hardware synthesis, noise and fault tolerance are separate objectives. Exact refocusing and general universality are established ideas; B13's model-specific contribution is their realization using the actual graph parity interaction and bounded finite-duration controls with all-time logical invariance. Formal checking alone is not evidence of scientific priority or experimental feasibility.

**Record for eventual consolidation.** Preserve the assumptions, quantifier order, exact physical endpoint and spectator statements, explicit control schedules, path and resource scope, formal anchors, and the distinction between verified mathematics and open scientific assessment when transferring the result to Chapter 1 or its linked proof record. With both independent Comparators passed, reconcile Chapters 4 and 5, and perform the full documentation and scientific-scope audit required by [Chapter 6](maintenance-rules.md#66-research-workflow). The author alone decides whether and when to consolidate. Until that explicit decision, this remains B13 in Chapter 2; no change to Chapter 1, historical theorem records or Palomar packages is implied.

[↑ Back to table of contents](../README.md#table-of-contents)
