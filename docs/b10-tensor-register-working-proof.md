# B10 — Working mathematical proof of the noninteracting register lifting

[Back to Chapter 2](work-in-progress.md#22-intermediate-steps)

**Status:** mathematical working derivation, preserved as context. The two-particle construction (B10.1 and B10.2) is now formally proved, independently compared and consolidated in [the fourteenth theorem](../README.md#114-exact-two-qubit-product-state-preparation-without-leakage-on-an-infinite-ammannbeenker-graph) and its [proof record](natural-two-qubit-preparation.md). The arbitrary finite-N extension is proved and independently compared in [the fifteenth theorem](../README.md#115-exact-product-state-preparation-of-arbitrarily-large-finite-quantum-registers-on-an-infinite-ammannbeenker-graph) and its [proof record](natural-finite-register-preparation.md). Optional central-cell inclusion (B10.4) remains open. The argument below records the original derivation; the proof record states the precise verified scope. No new static remote wells or positive collective gap are used.

## 1. One-particle complexification and the common controls

Let V be the actual admitted vertex set, and H_R = ℓ²(V, ℝ). The real bounded symmetric plateau Hamiltonian and each finite-family controlled Hamiltonian h_R are the existing operators on H_R. Their complexification on H = ℓ²(V, ℂ) is defined by h(x+iy)=h_R x+i h_R y. The real and imaginary parts are square summable, and

    ‖h(x+iy)‖² = ‖h_R x‖² + ‖h_R y‖² ≤ ‖h_R‖² ‖x+iy‖².

Equality of operator norms follows by restricting to real inputs. Complex linearity follows by expanding real and imaginary parts; real symmetry implies complex symmetry by expanding the Hermitian inner product. Since h is bounded on the entire space, symmetry implies self-adjointness. The existing real-pair Schrödinger equations r'=h_R i, i'=-h_R r translate to iψ'=hψ with ψ=r+i i (the second i denotes the imaginary component). The identification of the real pair with a complex ℓ² vector is a real-linear isometry, hence carries derivatives and continuity to the complex space.

Fix N≥1, and use the previously proved geometric recurrence to choose certified remote centers with disjoint complete candidate neighborhoods and prescribed separation. Their normalized A/B modes are orthonormal, including between cells. Set K_j to their complex span, with dark and bright as the equivalent orthonormal basis. The prior real reducing-plane identities extend complex-linearly to each K_j. In particular every h used in the three common pulse intervals preserves each K_j, not merely their sum. The underlying real declarations include `naturalFamilyHamiltonian_agrees_state`, `naturalFamilySolvesAt_of_local` and `naturalFinite_exact_preparation`.

**Lean obligations:** identify complex ℓ² with the existing real-pair representation and lift the exact bounded symmetric operator; show that the geometric hypotheses give complex orthonormality and reduction. Recover the local trajectories under the common Hamiltonian, not under unrelated single-cell Hamiltonians.

## 2. B10.1 — Full-space N-particle operator

Use H_N = ℓ²(V^N, ℂ), with ordered coordinates at this stage. For each coordinate j and each fixed tuple of all other coordinates, the remaining slice is a one-particle ℓ² vector. Define h_j by applying h to every such slice. This avoids dependence on an abstract Hilbert tensor completion API.

By nonnegative-sum interchange the squared norms of all slices sum to the squared norm of the original vector. Hence the resulting slices assemble into a square-summable vector and

    ‖h_j Ψ‖² ≤ ‖h‖² ‖Ψ‖².

Linearity is pointwise. Symmetry follows by summing the one-particle inner-product identity over slices; absolute convergence is justified by Cauchy–Schwarz and the slice norm estimate. Thus each h_j is bounded self-adjoint. The finite sum H_N = Σ_j h_j is bounded self-adjoint with norm ≤ N‖h‖. For N=2 it is precisely the coordinate realization of h⊗I + I⊗h.

For product functions define T(f_1,…,f_N)(v_1,…,v_N)=∏_j f_j(v_j). Iterated nonnegative sums give ‖T(f_1,…,f_N)‖=∏_j ‖f_j‖. The inner product of two product functions is the product of their inner products (absolute convergence by Cauchy–Schwarz). The finite linear combinations of coordinate delta products contain all finitely supported vectors and are dense; this proves the standard Hilbert tensor product interpretation. Each coordinate action agrees with replacing the corresponding factor by h f_j. In particular different coordinate actions commute on products, hence on the entire space by boundedness and density.

On an open pulse interval the full evolution is exp(−it H_N), defined by the norm-convergent exponential series for the bounded operator. Its inverse and adjoint are exp(it H_N); these identities follow from the exponential product law and self-adjointness, so it is unitary. Its norm derivative is −iH_N exp(−it H_N). For the three intervals with Hamiltonians H_{N,1}, H_{N,2}, H_{N,3}, concatenate these exponentials with local time starting from the endpoint of the preceding interval. This gives a continuous trajectory on [0,3], unitary at each time and differentiable on the open intervals. The derivatives at switches are not asserted. Boundedness puts every vector in the operator domain.

**Lean obligations:** implement slices, norm and inner-product factorization and density or an equivalent Hilbert tensor construction; establish full-space exponential dynamics (or an equivalent bounded real-pair evolution with proved complex interpretation).

## 3. Encoded computational space, reduction and occupation

For each cell use its normalized A/B basis e_{j,0}, e_{j,1}. For every bit string b in {0,1}^N let E_b=T(e_{1,b_1},…,e_{N,b_N}). By the product inner-product identity this is an orthonormal family of exactly 2^N vectors. Its span is the tensor computational space K. It is finite-dimensional and closed. Since h preserves every K_j, the coordinate replacement identity gives H_N K ⊆ K. Self-adjointness implies that K^⊥ is also invariant; therefore the exponentials preserve K, including through switches.

Each E_b vanishes unless coordinate j lies in the support of cell j. Those supports are disjoint. Thus every encoded vector has one coordinate in each selected cell (and no others). This support statement follows for the entire span, including entangled encoded vectors, not only products. For distinguishable excitations the associated cell occupation observables have value one on K. For identical excitations use the symmetric count of coordinates in each cell below.

## 4. Identical-particle sectors: normalized encoding

For each permutation σ of N coordinates define U_σ as the unitary coordinate permutation (choose the convention making σ↦U_σ a representation). It commutes with H_N because every coordinate has the same one-particle h and the terms in the sum are permuted. The same holds for the full switched evolution. Distinct permutations of K have orthogonal ranges: their supports lie in disjoint ordered products of the cell supports, since some coordinate is assigned to different disjoint cells.

For either character χ(σ)=1 (bosons) or χ(σ)=sgn(σ) (fermions) define

    J_χ Ψ = (1/√(N!)) Σ_σ χ(σ) U_σ Ψ,    Ψ ∈ K.

For any Ψ,Φ in K, orthogonality of the different permuted ranges gives

    ⟨J_χ Ψ,J_χ Φ⟩ = (1/N!) Σ_σ ⟨Ψ,Φ⟩ = ⟨Ψ,Φ⟩.

Thus J_χ is an isometry, not the unnormalized symmetrization map. Reindexing the permutation sum proves U_τ J_χ Ψ=χ(τ)J_χ Ψ. For N=2 this is (Ψ±U_swap Ψ)/√2. The image has dimension 2^N, intertwines each restricted Hamiltonian and evolution, and lies in the appropriate exchange sector.

Every permuted support contains one coordinate in each of the selected cell supports, so the permutation-invariant occupation count for each cell equals one on the image. No labels of physical identical particles are used as logical factors. An arbitrary vector in the full one-particle-per-cell spatial sector need not belong to the encoded space: other local modes may exist. Here we claim only the explicitly encoded 2^N-dimensional subspace.

**Lean obligations:** construct the permutation representation, show exact orthogonality of permuted encoded spaces, verify normalization and equivariance, dimension, occupation and invariance in both sectors.

## 5. B10.2–B10.3 — Exact simultaneous product preparation

For each cell choose a normalized complex target φ_j=a_j D_j+b_j B_j in its dark/bright basis, where |a_j|²+|b_j|²=1. The existing theorem 9 controls provide a continuous local trajectory ψ_j(t), in K_j, with

    ψ_j(0)=D_j,    ψ_j(3)=z_j φ_j,    |z_j|=1,

unit norm, and iψ'_j=h ψ_j on each open interval of the common pulse schedule. The local equations under the common operator follow from its verified action on each plane. The same controls are used for every coordinate; no independently chosen many-particle Hamiltonian is introduced.

Set Ψ(t)=T(ψ_1(t),…,ψ_N(t)). The product map is continuous multilinear by the product norm identity. Its derivative on open intervals is the sum with one differentiated factor at a time (the usual continuous multilinear product rule, or prove by telescoping the difference quotient and bounding all higher-order terms). This and the coordinate action give iΨ'=H_N Ψ. It coincides with the full-space switched evolution: on each interval, multiplying by exp(itH_N) gives a zero derivative, hence a constant; continuity identifies initial values at the switches.

The product norm identity yields ‖Ψ(t)‖=1 at every time. It lies in K throughout. At the endpoint,

    Ψ(3)=(∏_j z_j) T(φ_1,…,φ_N),

and the phase product has modulus one. In contrast to relative phases between components of the single-particle direct sum, the local phase factors here combine into one genuine global phase. Applying J_χ gives the same statements in both identical-particle sectors. The final state is not asserted to equal the target vector without the common phase.

For A/B readout the encoded orthonormal basis E_b (or J_χ E_b) defines the logical measurement. The probability of string b in a normalized product is ∏_j |⟨e_{j,b_j},φ_j⟩|² by the inner-product identity; summing over other bits gives the local marginal because each local state is normalized. Thus these outcomes are independent for product inputs, not for general entangled vectors.

For N=2 the basis has four vectors; for general N it has 2^N. Noninteracting product evolution cannot create logical entanglement from a product state. The proof does not give arbitrary logical unitaries from state preparation alone. All three common intervals have length one in the established units; addressing requires eight onsite vertices and eight matched edges per remote cell, hence at most 8N distinct sites and 8N distinct edges for the specified controls. Their strengths depend on the target. Spatial resources, preparation/loading, readout, coherence, physical interactions and robustness are separate questions; no advantage over periodic or disconnected registers is established.

**Lean obligations:** connect the previously proved local trajectories to the full-space product map; prove continuity, the derivative identity, norm, endpoint phase, exchange-sector compatibility and measurement probabilities with the formalized Hilbert-space definitions. These obligations have been verified for arbitrary positive finite N in the fifteenth theorem; see its proof record for the formal declarations.

## 6. Scope and remaining work

The derivation is for the bounded plateau only, with the established finite spatially selective control family and no interactions. It does not construct an unbounded confined propagator, assume a collective spectral gap, or claim protection of logical phase against perturbations. B10.4 is optional and requires a separate compatibility/scheduling argument for the central cell. Central-cell inclusion remains in [B10.4](multi-qubit-roadmap.md#b104--optional-central-cell-inclusion). Scientific context for the established two-particle result is recorded in its [proof record](natural-two-qubit-preparation.md#scientific-context); broader significance assessment remains open under [C3](research-roadmap.md#c3--independent-verification-and-scientific-assessment).
