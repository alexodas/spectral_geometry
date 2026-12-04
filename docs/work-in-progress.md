## 2. Work in progress

[↑ Back to table of contents](../README.md#table-of-contents)

This chapter records the current author-designated research target and its intermediate mathematical results, following [§6.6](maintenance-rules.md#66-research-workflow).

### 2.1. Current target theorem

**Author-designated target: B10.1–B10.3 — Exact noninteracting tensor-product registers on the infinite Ammann–Beenker graph.** The author approved pursuing B10 on 4 December 2026. B10.4 (including the central cell) is optional and does not block the remote-cell theorem.

**Scientific motivation.** The [ninth result](../README.md#19-exact-simultaneous-leakage-free-preparation-of-localized-states) prepares independent local states in a single-particle direct sum of dimension 2N. The intended new result concerns N excitations, one per certified remote cell, and a computational space of dimension 2^N. It uses exactly the existing bounded plateau and its spatially selective controls, without adding permanent remote wells, assuming a positive collective gap, or introducing interparticle interactions.

**Proposed theorem (not yet formally verified).** For every positive finite N and prescribed minimum separation, choose N certified remote cells with disjoint complete candidate neighborhoods, using the established recurrence and replication results. Let K_j be their complex two-dimensional compact planes in the complex square-summable one-particle space H, and let h(t) be the common bounded self-adjoint piecewise-constant one-particle Hamiltonian of theorem 9. On the N-particle space H^{⊗N}, define the noninteracting Hamiltonian as the sum of h(t) acting on each tensor factor. Prove:

- The full-space Hamiltonian is bounded self-adjoint on each interval, and its finite switched evolution is well-defined, norm-preserving and continuous.
- The encoded space ⊗_j K_j has dimension 2^N and is reducing for every ideal control interval. For identical bosons or fermions, construct a normalized isometric embedding into the appropriate permutation-symmetric or antisymmetric sector with one excitation per cell.
- Starting with one dark state per cell, the three common pulse intervals of theorem 9 prepare every normalized product of local targets exactly, up to one global phase (the product of the local phases). The complete trajectory stays in the encoded space with unit norm and exactly zero leakage, including switching times. Occupation of each selected cell is preserved. Local A/B measurement probabilities factor on product inputs.
- For N=2, the encoded space has dimension four; the general result should preserve the three unit-duration pulse intervals, while the number of addressed sites and edges grows with N.

These are prospective conclusions, not a new established result. Distinguish product-state preparation from arbitrary entangled-state preparation, arbitrary logical unitaries, interaction gates, protection against perturbations and experimental feasibility. The noninteracting model cannot generate logical entanglement from a product input.

**Initial literature assessment (§6.5).** Oktel, [Strictly localized states in the octagonal Ammann–Beenker quasicrystal](https://doi.org/10.1103/PhysRevB.104.014204) (2021), establishes relevant precedents for compact modes in the octagonal geometry; its vertex tight-binding model must not be identified with the present weighted Laplacian and plateau. The sum of one-body Hamiltonians and factorized noninteracting evolution are standard (see [Fitzpatrick, Non-interacting Particles](https://phys.libretexts.org/Bookshelves/Quantum_Mechanics/Introductory_Quantum_Mechanics_%28Fitzpatrick%29/05%3A_Multi-Particle_Systems/5.02%3A_Non-interacting_Particles)). Wiseman and Vaccaro, [Entanglement of indistinguishable particles shared between two parties](https://doi.org/10.1103/PhysRevLett.91.097902) (2003), distinguishes particle and mode entanglement; the proposed logical factors refer to occupied local mode spaces, not labels of identical particles. Oktel's [Mott transition and correlation effects on strictly localized states in an octagonal quasicrystal](https://doi.org/10.1103/hxhj-7tvt) provides additional context for interactions and is not evidence that the present noninteracting construction remains protected with interactions. The prospective graph-specific contribution is arbitrarily many compact, exactly and simultaneously addressable encoded systems on this same infinite connected graph, under its concrete controls. The general tensor lifting and exchange symmetrization themselves are not novelty claims. Comparison with periodic and disconnected alternatives and independent specialist assessment remain open.

### 2.2. Intermediate steps

#### B10.1–B10.3 — Preliminary mathematical derivation of the register lifting

**Status: mathematical derivation for formalization, not Lean/Comparator verified.** See [the detailed working proof](b10-tensor-register-working-proof.md). It isolates the complexification and full-space operator obligations, derives an explicit coordinate-space construction, the normalized exchange-sector embedding and the product-phase preparation formula. These arguments must still be translated into Lean and checked against the exact existing definitions. No B10 checkbox is completed and no new result is consolidated.

The existing Lean declarations `naturalFamilyHamiltonian_agrees_state`, `naturalFamilySolvesAt_of_local` and `naturalFinite_exact_preparation` are the starting point; they concern the one-particle operator and must not be reported as many-particle theorems.

#### First Lean result — finite logical coefficient algebra

**Status: Lean/Mathlib verified in the complete 174-module build; independent Comparator verification has not been performed for B10.** The [module](../SpectralGeometry/AmmannBeenkerTensorRegisterAlgebra.lean) gives statements and proof scripts for the number of logical bit-string labels, factorization of local endpoint phases into one unit-modulus global phase, factorization of squared coefficient moduli and normalization of the four two-qubit product coefficients. These are finite coefficient identities, not a proof of the physical-space encoding, the full many-particle Hamiltonian or its evolution.

#### Second Lean result — full two-coordinate Hilbert space and one coordinate action

**Status: Lean/Mathlib verified in the complete 175-module build; independent Comparator verification has not been performed for B10.** The [module](../SpectralGeometry/AmmannBeenkerTensorRegisterHilbert.lean) defines the complex square-summable space on ordered vertex pairs. It constructs slices and their assembly with an exact squared-norm identity, product waves with multiplicative squared norms, and a continuous linear operator acting on the second coordinate for arbitrary full-space vectors, with bound ‖h‖ and the expected action on product waves. These are not merely logical coefficient calculations. No B10 roadmap checkbox is yet complete.

#### Third Lean result — bounded self-adjoint noninteracting pair Hamiltonian

**Status: Lean/Mathlib verified in the complete 176-module build; independent Comparator verification has not been performed for B10.** The [module](../SpectralGeometry/AmmannBeenkerTensorRegisterHamiltonian.lean) constructs isometric coordinate exchange, the slice inner-product identity, the first-coordinate action by conjugation, and the sum of both coordinate actions. Its theorems identify the action on product waves, bound the operator norm by twice the one-particle norm, prove self-adjointness for a self-adjoint complex one-particle operator, and show that coordinate exchange commutes with the sum. All statements refer to the full complex square-summable pair space, not a compression. The complexification of the actual real plateau Hamiltonians, encoded-space dimension/reduction, normalized exchange-sector embeddings and evolution remain separate obligations. 

#### Fourth Lean result — complexification and the actual controlled pair Hamiltonian

**Status: Lean/Mathlib verified in the complete 177-module build; independent Comparator verification has not been performed for B10.** The [module](../SpectralGeometry/AmmannBeenkerTensorRegisterComplexification.lean) connects the existing real square-summable space to complex square-summable amplitudes by pointwise real/imaginary decomposition and reconstruction. The results give the exact physical squared-norm identity, complex linearity and boundedness of the real operator's extension, and the real and imaginary parts of the Hermitian product. Real symmetry yields complex self-adjointness. In particular `naturalComplexFamilyHamiltonian` is exactly the complexification of `naturalFamilyHamiltonian`, and `naturalPairHamiltonian` is its noninteracting pair lift, with a bound twice the original real operator norm. This supplies the intended full-space operator for each of the existing control intervals. The derivative correspondence, full-space evolution, encoded-space dimension/reduction and exchange-sector embeddings are still open. No B10 checkbox is completed.

#### Fifth Lean candidate — actual four-dimensional ordered-pair computational plane

**Status: proof scripts written; Lean/Mathlib checking pending.** The [new module](../SpectralGeometry/AmmannBeenkerTensorRegisterPairPlane.lean) supplies the full-space product inner-product identity and bilinearity, embeds the two verified unit ring modes of each cell into the complex space, and defines the computational plane as the span of their four actual product waves. The candidate results prove orthonormality, complex dimension four, and invariance of the entire span under the actual common pair Hamiltonian, using the existing controlled ring action (not merely a finite matrix postulate). The geometric one-per-cell support and normalized bosonic/fermionic embeddings, reduction of the orthogonal complement, derivative correspondence and complete evolution still require formalization. No B10 checkbox is completed.

The previous target B3.1.3 remains consolidated as [the thirteenth theorem](../README.md#113-exact-leakage-coupling-and-local-cancellation-on-an-infinite-ammannbeenker-graph), with its [mathematical proof record](natural-exact-leakage-coupling-proof.md) preserved.
