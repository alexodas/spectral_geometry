## 2. Work in progress

[↑ Back to table of contents](../README.md#table-of-contents)

### 2.1. Current target theorem

**Author-designated research target — B13 (candidate nineteenth theorem).**

**Exact programmable all-to-all two-qubit entangling control in arbitrarily large finite quantum registers without leakage on an infinite Ammann–Beenker graph.**

**Scientific question.** Can we choose any two qubits in an already occupied quantum register, apply an exact entangling operation to them, and preserve the quantum information stored in all the other qubits? The [eighteenth theorem](../README.md#118-exact-independent-single-qubit-unitary-control-in-arbitrarily-large-quantum-registers-including-entangled-states-without-leakage-on-an-infinite-ammannbeenker-graph) supplies arbitrary independent one-qubit operations, even on entangled inputs. The [sixteenth theorem](../README.md#116-exact-phase-controlled-entanglement-through-radial-interactions-on-an-infinite-ammannbeenker-graph) supplies a distance-dependent entangling interaction for an isolated pair; the [seventeenth](../README.md#117-exact-simultaneous-preparation-of-arbitrarily-many-independent-identical-entangled-pairs-without-leakage-on-an-infinite-ammannbeenker-graph) supplies parallel independent pairs. Neither establishes programmable pair selection in an occupied register with arbitrary pre-existing correlations. The new objective is an operation on the entire logical space, not preparation of a particular known state.

**Proposed theorem (not yet proved).** For every integer N ≥ 2 and every certified family of N distinct remote cells with mutually disjoint complete candidate neighborhoods, use the same infinite graph, unchanged canonical bounded plateau and established compact modes A and B. Use one particle per cell. The logical space K is the tensor product of N copies of the two-dimensional complex space, with dimension 2ᴺ and logical basis 0 = A and 1 = B. Let E denote any of the three isometric encodings of K in the full N-particle Hilbert space: ordered (distinguishable particles), normalized symmetric (identical bosons), or normalized antisymmetric (identical fermions).

Fix a positive radial strength J in the normalized energy units, and choose one finite-range radial profile from theorem 16 covering every occupied pair, before selecting a gate. Keep the profile, cells, particles and permanent Hamiltonian fixed for all subsequent selections. The interaction can be switched globally on or off; local gates use only the existing signed onsite and matched-edge controls of theorem 18, with the radial interaction off.

For any distinct cell indices a and b and any real angle φ, seek a finite control schedule depending on the chosen pair and angle but not on the input state. Write Z = diag(1,−1) in the A/B basis, with Zₐ and Zᵦ denoting its action on the corresponding logical factors and identity elsewhere. The target unitary is

Vₐᵦ(φ) = exp(−iφ ZₐZᵦ),

where i is the imaginary unit and exp denotes the matrix exponential. Let Fₙ(t) be the tensor product of N copies of the known free one-qubit propagator at elapsed time t, G(t) the actual switched full-space propagator, and T the total duration. The desired operator identity on K is

G(T) E = z E Fₙ(T) Vₐᵦ(φ),    |z| = 1,

with one input-independent complex phase z. The same schedule must work in all three encodings. Require exact norm conservation, zero leakage from E(K), and exactly one particle in each occupied cell at every time, including the switches between controls. No collective spectral gap, new permanent wells, particle motion between cells, or measurements during the gate are assumed.

**Preservation of stored quantum information.** The target is identity on the complete spectator subsystem in the free interaction picture at the endpoint. Its reduced density operator must therefore be unchanged, including every correlation among spectators. The entanglement across the bipartition consisting of the selected pair and the remaining register is preserved; individual correlations crossing this partition may change. The selected pair may already be entangled with other cells. Temporary interactions among spectators during the sequence are permitted, but no leakage is permitted at any time. This is not a claim that every input acquires pairwise entanglement or that an arbitrary prescribed final concurrence is compatible with every unknown input.

**Explicit universality milestone.** In the same proposed theorem, obtain the controlled-Z gate CZ, with diagonal entries (1,1,1,−1) on the selected pair, and both directed controlled-NOT gates CNOT. For logical bits x and y, CNOT with the first bit as control maps |x,y⟩ to |x,x⊕y⟩, where ⊕ means addition modulo two. For φ = π/4, local phase corrections convert Vₐᵦ(φ) into CZ; Hadamard operations on the target convert CZ into CNOT. These one-qubit corrections are covered by theorem 18, but their composition with the radial gate and all free phases must be justified. A connected controllable edge set is the minimum sufficient milestone for the subsequent universality proof. The preferred stronger target permits direct selection of every pair. A separate [B14](multi-qubit-roadmap.md#b14--scalable-interacting-quantum-architecture) theorem will address exact implementation of arbitrary finite circuits and the subsequent readout model.

**Candidate resource bounds.** Seek four global radial intervals and four local unitary blocks for the arbitrary-angle gate and CZ, and four radial intervals and five local blocks for CNOT, with only the two selected cells individually addressed. Each local block has three unit-duration control intervals by theorem 18. At fixed J, the shorter candidate total duration is 12 + π/J for the arbitrary-angle gate and CZ, and 15 + π/J for CNOT, in normalized time units. These are sufficient target bounds, not established or optimal bounds. Retain the conservative full-period variant and unfused local corrections as alternatives. The radial range depends on the register diameter and the total interaction norm can grow quadratically with N. No constant physical cost, fixed range independent of N, robustness, priority or experimental feasibility is claimed.

**Scientific context.** Exact selective recoupling and universal gate synthesis are established ideas; see [Leung, Chuang, Yamaguchi and Yamamoto (2000)](https://arxiv.org/abs/quant-ph/9904100), [Vandersypen and Chuang (2005)](https://doi.org/10.1103/RevModPhys.76.1037), and [Barenco et al. (1995)](https://doi.org/10.1103/PhysRevA.52.3457). The proposed model-specific contribution is the realization of exact programmable selection on the actual infinite Ammann–Beenker graph through the radial parity certificate and finite-duration local gates, with all-time logical invariance and explicit resources. Standard cancellation algebra and universality are not novelty claims. Further specialist comparison and independent scientific assessment remain open. See [B13](multi-qubit-roadmap.md#b13--geometric-pairing-and-selective-coupling) for complementary geometry and resource investigations.

### 2.2. Intermediate steps

**Status: first intermediate result kernel-verified; four-interval cancellation algebra submitted for checking.** The following steps define the active proof program. The global radial basis and coherent-input phase law passed the full Lean/Mathlib check at commit `10352b57` ([CI run 48175969930](https://github.com/alexodas/spectral_geometry/actions/runs/48175969930)). The new cancellation declarations remain pending. Earlier verified theorems are dependencies; the selective gate itself remains a proof obligation.

**Step 1 — Global radial interaction on the complete finite register.** Let D be the maximum distance between occupied cell centers in unit-edge coordinates. The support radius bound of two from theorem 16 suggests the cutoff parameter R = D + 4 and the zero cutoff L = √(R² + 1). The interaction is the same bounded real symmetric distance multiplication term for every unordered pair of particle coordinates. Extend the full-space construction of theorem 17 to any certified occupied family, without its independent-pair separation hypothesis. Prove bounded self-adjointness, diagonal action on each logical ring-basis vector, exact reducing-space invariance, and exchange symmetry. Theorem 16's parity identity suggests the logical interaction

H = J Σₐ<ᵦ σₐσᵦ ZₐZᵦ,

where the sum is over all unordered pairs of distinct cell indices, and σₐ is the center's integer-lift parity sign (+1 or −1). The known free logical Hamiltonian is diagonal in the A/B basis and hence commutes with H. Show that this is the actual restriction of the full physical interaction, not a separately postulated logical model.

**Mathematical reduction (first intermediate result).** For a nonempty finite family of centers, take R to be the maximum of the pair ranges ‖position(vᵢ) − position(vⱼ)‖ + 4, including i = j. This equals D + 4. Every occupied ring site is at distance at most two from its center, so the triangle inequality gives distance at most R for every pair of occupied coordinates. The cutoff is therefore one on the support of every ring word. Theorem 16 gives radial weight J σᵢσⱼ ζ(bᵢ)ζ(bⱼ) there, where b is the Boolean ring word and ζ(0) = −1, ζ(1) = +1. Since ζ is the negative of the Z eigenvalue, both minus signs cancel in each pair product.

Use the actual operator `naturalParallelRadialHamiltonian` of theorem 17, not a new effective Hamiltonian. Its real bounded multiplier is half the sum over ordered unequal coordinates. On a nonzero configuration of the ring-word product, every individual ring amplitude is nonzero, so each summand is exactly its logical weight. On a zero configuration the multiplier equation holds trivially. Thus the product is an eigenvector with energy

E(b) = Σᵢ ε(bᵢ) + (J/2) Σᵢ Σⱼ≠ᵢ σᵢσⱼ ζ(bᵢ)ζ(bⱼ),

where ε(0) = C + 3/16 and ε(1) = C + 1/4 are the established free energies. Each unordered pair is counted exactly once. The existing bounded self-adjointness and permutation identities of theorem 17 apply unchanged, regardless of pair isolation. The finite ring span is invariant; self-adjointness makes its orthogonal complement invariant. The canonical exponential multiplies each basis word by exp(−it E(b)), and linearity gives this same phase law for arbitrary coherent coefficients. In particular no product-input assumption is needed.

The new source [AmmannBeenkerFiniteRegisterRadial.lean](../SpectralGeometry/AmmannBeenkerFiniteRegisterRadial.lean) encodes the maximum range, configuration-level equality, physical interaction eigenvector identity, total Hamiltonian eigenvector identity, ordered-span invariance and superposition phase law. These declarations passed the full Lean/Mathlib kernel check, including the audit for proof holes, at commit `10352b57`. The existing permutation and occupation lemmas will be combined explicitly with the new basis law in the next development; the sharper JM full-space norm estimate and the switched selective gate are still to be formalized. No independent statement comparison or registry submission is claimed for B13.

**Step 2 — Exact cancellation algebra.** Let X be the matrix exchanging A and B. Its local versions Xₐ and Xᵦ reverse the sign of Z on their respective factors. Define Hₐ = Xₐ H Xₐ, Hᵦ = Xᵦ H Xᵦ, and Hₐᵦ = XₐXᵦ H XᵦXₐ. These candidate operators are diagonal and commute. The preliminary algebra gives

H − Hₐ + Hₐᵦ − Hᵦ = 4J σₐσᵦ ZₐZᵦ.

The same Lean module now states the Boolean-word flip sign identity, the signed coefficient identity, the complementary-duration coefficient identity and the exact sum of the four toggled word energies (`finiteRegisterEcho_energy`). The coefficient is 4τ−2Q on either ordering of the selected pair, 2Q on spectator-only pairs and zero on mixed pairs. These new declarations are awaiting CI; reducing their residual phase to a word-independent scalar and implementing the actual finite-duration switches remain separate obligations.

If M = N(N−1)/2 is the number of unordered pairs, the eigenvalues of H/J are sums of M signs. They are integers of the same parity as M. Thus P = π/J is a candidate period up to the scalar (−1)ᴹ. A complementary duration P − τ realizes the inverse of duration τ on the logical space up to this scalar. For a shorter schedule set Q = π/(2J). Choose τ in [0,π/(4J)) so that 4J σₐσᵦ τ agrees with φ modulo π; adding π changes the target only by a global scalar.

| Radial interval | Shorter candidate duration | Subsequent local operation |
| --- | --- | --- |
| 1 | τ | Xₐ |
| 2 | Q − τ | Xᵦ |
| 3 | τ | Xₐ |
| 4 | Q − τ | Xᵦ |

The four conjugated radial exponents sum to τ(H − Hₐ + Hₐᵦ − Hᵦ) + Q(Hₐ + Hᵦ). In the second term the selected-to-spectator interactions cancel. The selected pair and each remaining spectator pair have coefficients of magnitude π. Their exponentials are −1, so their product is a common scalar. The proposed net operation is Vₐᵦ(φ) up to phase, with no residual spectator interaction. This algebra is preliminary; prove it for every N, including N = 2 and N = 3. The full-period fallback substitutes P for Q. No instantaneous pulses, negative times or negative radial strength are required by either candidate. The zero-angle case may be a no-op.

**Step 3 — Finite-duration physical gate composition.** Prove the relation between the local gate's elapsed-time convention and the common interaction picture. If a local block starts at time s and the desired interaction-picture gate is U, request F(s) U F(s)† from theorem 18, where F(s) is the one-qubit free propagator and † is its adjoint. This compensates the free drift at the beginning of the block. The radial intervals commute with the free propagator on the logical space. Convert between A/B and dark/bright bases explicitly, compose the actual full-space maps and track the single scalar phase. Prove the proposed endpoint identity and all-time invariance, occupation and norm conservation for arbitrary encoded inputs and all three statistics. Do not infer this from state-preparation results.

**Step 4 — Controlled-Z, controlled-NOT and spectator consequences.** For φ = π/4, write Rₐ = exp(iπ Zₐ/4), Rᵦ = exp(iπ Zᵦ/4). The candidate identity is CZₐᵦ = exp(−iπ/4) Rₐ Rᵦ Vₐᵦ(π/4). Let Hᴴ be the one-qubit Hadamard matrix [[1,1],[1,−1]]/√2, and Hᴴᵦ its action on the target. Then CNOTₐ→ᵦ = Hᴴᵦ CZₐᵦ Hᴴᵦ. Establish these identities and their physical realizations, including reverse orientation. Derive spectator reduced-state invariance and preservation of the pair-versus-rest Schmidt coefficients from the exact operator identity. Investigate fusing Rₐ into the third local inversion and Rᵦ (with a final Hadamard if needed) into the fourth; prepend one Hadamard for CNOT. This may reach the proposed resource bounds without addressing spectators.

**Step 5 — Resource and scope assessment.** Prove the schedule durations, nonnegative intervals, control support and strengths, fixed profile for all gate selections and the bound JM for the norm of the global radial interaction. Keep global coverage and spatial resolution distinct from local addressing and gate time. The optional laboratory-frame endpoint can be obtained by a final free wait to a multiple of 32π if the free ray-return property is proved. The B14 circuit theorem, measurement, hardware synthesis, noise and fault tolerance remain separate objectives.

[↑ Back to table of contents](../README.md#table-of-contents)
