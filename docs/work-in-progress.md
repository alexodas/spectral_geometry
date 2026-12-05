## 2. Work in progress

[↑ Back to table of contents](../README.md#table-of-contents)

This chapter records the current author-designated research target and its intermediate mathematical results, following [§6.6](maintenance-rules.md#66-research-workflow).

### 2.1. Current target theorem

**Author-designated target: Exact Phase-Controlled Entanglement through Radial Interactions on an Infinite Ammann–Beenker Graph.**

**Status:** selected; not yet proved or mechanically verified. This is the initial constructive objective of [B11](multi-qubit-roadmap.md#b11--exact-geometry-induced-entanglement), principally the explicit radial parity decoder in [B11.2](multi-qubit-roadmap.md#b112--parity-and-degree-as-logical-observables) and the necessary diagonal invariance and phase analysis in B11.1. It is not the entirety of B11. The author chose this objective before B1, which remains open and is not a prerequisite.

**Scientific motivation.** The [fifteenth theorem](../README.md#115-exact-product-state-preparation-of-arbitrarily-large-finite-quantum-registers-on-an-infinite-ammannbeenker-graph) establishes independently preparable localized qubits on the actual infinite graph. Its noninteracting Hamiltonian cannot entangle the two cell-labelled logical factors. Can one explicitly specified, bounded, continuous, finite-range interaction depending only on the physical distance between the particles generate a tunable nonlocal phase, without addressing individual vertices or changing the graph or its one-particle plateau Hamiltonian? This would connect the arithmetic of the cut-and-project vertex model to a full-space interacting quantum evolution. No particular experimental platform is assumed.

**Proposed theorem.** Take any two distinct certified remote cells satisfying the recurrence, remoteness and complete candidate-neighborhood disjointness hypotheses already used in the finite-register theorem. Each cell has the normalized compact ring modes A and B. Use the actual two-particle Hilbert space, with the original free generator H_0=h⊗I+I⊗h and its four-dimensional ordered encoded plane spanned by AA, AB, BA, BB. Set ℏ=1. The balanced product input is ψ_+=(AA+AB+BA+BB)/2, available from the previous preparation theorem up to a common phase.

Seek an explicit real, continuous, bounded radial profile of finite range, with a strength J>0 and range parameter chosen to cover the cross distances of the two ring supports. The proposed signed interaction is multiplication by
```
W(v,w) = J χ_R(d²) sat(3 cos(κ d² + θ)),
d = |position(v) − position(w)|,
λ = 1 + sqrt(2), κ = π λ²/2, θ = 2π/λ²,
sat(x) = max(-1, min(1,x)),
χ_R(t) = max(0, min(1,R²+1−t))   (t ≥ 0).
```
Choose R at least the maximum cross distance of the selected supports (center distance plus four is sufficient). Thus χ_R=1 on the encoded supports and vanishes at and beyond distance sqrt(R²+1). The fixed oscillatory part is independent of the selected cells and target concurrence; the finite range can depend on their separation.

The central candidate arithmetic identity is that the uncut saturated profile equals S(v)S(w) on all admitted vertex pairs, where S(v)=(-1)^(Σ_i v.val_i) is the lift parity. This must be proved using the actual projection and inflation definitions and bounded internal difference window, not assumed as an interaction table. Each ring has constant parity, with opposite parities for A and B. Consequently the proposed four interaction energies are (u,−u,−u,u), with u=±J according to the two center parities.

Prove the following for the specified full-space Hamiltonian H_0+W, including the original free phases:

- Bounded self-adjointness, exchange symmetry and exact reduction by the encoded plane; the pulse is full-space unitary dynamics rather than a postulated four-dimensional gate.
- For every prescribed concurrence c in [0,1], a single constant interaction pulse of duration T=arcsin(c)/(2J) reaches a pure encoded state of concurrence c. Establish C(t)=|sin(2Jt)| for the balanced input (concurrence of normalized coefficients z_AA,z_AB,z_BA,z_BB is 2|z_AA z_BB−z_AB z_BA|). In particular c=1 gives maximal logical entanglement. Include c=0 and the switch-off endpoint.
- At every time of the pulse, unit norm, exact encoded membership, one particle per cell and each of the four logical mode probabilities exactly 1/4. The same logical result must hold in the homogeneous bosonic and fermionic exchange sectors, using their cell-labelled encoding and the previously established exchange isometry; exchange correlations alone are not the entanglement claim.
- The interaction must be explicit, distance-only and nonmonotone, with no additional one-body wells, graph changes, individual vertex addressing or collective spectral gap assumption. A nonnegative version by an affine shift before cutoff may be treated as a corollary if convenient.

**Scope and dependencies.** Reuse the certified compact eigenvectors, finite ring supports, complex two-particle Hilbert-space operators, exchange and occupation results from the fourteenth and fifteenth theorems, and existing cut-and-project norm/inflation and internal-window identities. First prove the radial parity decoder, then the bounded multiplication operator and its action on the four modes, then the exact full-space pulse and logical concurrence. The no-go theorem for monotone interactions, quantitative resolution/time bounds, closest-pair optimization, approximate and mediated interactions, arbitrary two-qubit state preparation, pair selectivity in larger registers and spectral isolation are separate open roadmap objectives, not requirements of this target. No claim is made that the proposed radial law is a naturally occurring force or that it can be physically synthesized.

**Literature and expected contribution.** [Wootters (1998)](https://doi.org/10.1103/PhysRevLett.80.2245) supplies the standard concurrence framework; controlled-phase dynamics is not itself a new result (see also [Hybrid optimization schemes for quantum control (2015)](https://doi.org/10.1140/epjqt/s40507-015-0034-0)). [Oktel (2021)](https://doi.org/10.1103/PhysRevB.104.014204) studies localized states in the octagonal quasicrystal; [Baake and Grimm, Aperiodic Order, Vol. 1, Chapter 6](https://www.cambridge.org/core/books/abs/aperiodic-order/inflation-tilings/C478304B57B9800951B2DD773BFB0446) provides the established inflation setting. [Barkan, Diamant and Lifshitz (2011)](https://doi.org/10.1103/PhysRevB.83.172201) and [Barkan, Engel and Lifshitz (2014)](https://doi.org/10.1103/PhysRevLett.113.098304) study designed isotropic pair potentials for soft-matter ordering, not this quantum gate. [Laser-Painted Cavity-Mediated Interactions in a Quantum Gas (2024)](https://doi.org/10.1103/PRXQuantum.5.040332) motivates engineered interaction profiles without establishing this specific radial law. The expected graph-specific contribution is the exact extraction of bipartite parity from physical distance using a single explicit saturated profile and its realization as leakage-free tunable entanglement on the previously verified compact register. Contrast with the simpler square-lattice parity decoder cos(πd²); no general advantage over periodic architectures or priority claim is implied. The literature comparison is preliminary and remains open under C3 and §6.5.

The completed finite-register result remains consolidated in its [mathematical proof record](natural-finite-register-preparation.md).

### 2.2. Intermediate steps

#### Step 1 — The arithmetic radial decoder

**Status: Lean/Mathlib verified; independent comparison not yet performed.** The first module is [AmmannBeenkerRadialParity.lean](../SpectralGeometry/AmmannBeenkerRadialParity.lean). Define lift parity by the integer coordinate sum modulo two. Adding or subtracting lifts multiplies their signs, and one inflation preserves the sign. Since every integer square has the same parity as the integer, the inflated squared-coordinate sum has the parity of the original lift. For a difference n of admitted lifts, the already proved internal-window bound and triangle inequality give ||internal n||² < 8. The joint norm identity applied after inflation yields

(1+2α)² ||physical n||² + (1−2α)² ||internal n||² = 2m,

where m is the integer squared-coordinate sum of the inflated lift. Thus the proposed radial cosine phase equals mπ plus the residual x = π(1−2α)²(4−||internal n||²)/2. The residual is bounded in absolute value by 3π/8, and cos(x) is at least 1/3. Saturating three times the cosine therefore gives exactly the parity sign of n.

The declaration `radialDecoder_exact` expresses this equality for every pair of actual vertices, with no restriction to a selected finite patch. Its supporting declarations include `radialParity_add`, `radialParity_sub`, `radialParity_inflate`, `radialInflatedSquareSum_mod_two`, `radial_internal_difference_sq_lt_eight`, `radial_inflated_norm_identity`, `radial_phase_residual_bound`, `radial_cos_residual_lower` and the bounded continuous profile `radialDecoder`. The implementation uses (1−2α)², algebraically equal to λ⁻². No interaction operator or entangling dynamics is claimed at this stage. The arithmetic declarations in this step passed the full Lean/Mathlib proof check.

#### Step 2 — Full-space finite-range interaction

**Status: Lean/Mathlib verified; independent comparison not yet performed.** [AmmannBeenkerRadialInteraction.lean](../SpectralGeometry/AmmannBeenkerRadialInteraction.lean) constructs a generic bounded real diagonal multiplier on complex square-summable states (`registerDiagonal`). Its operator norm is bounded by the uniform coefficient bound and its real coefficients imply self-adjointness. The explicit cutoff χ_R(t)=max(0,min(1,R²+1−t)) is one for t≤R² and zero for t≥R²+1. The coefficient Jχ_R(t)radialDecoder(t) is continuous and bounded in modulus by |J|. By Step 1, for two actual vertices within the chosen range the coefficient equals J times their relative parity. The resulting `radialPairInteraction` acts on the entire complex ℓ²(Vertex × Vertex), not a logical matrix. The verified declarations establish the norm bound, self-adjointness and commutation with particle exchange, as well as these latter two properties for `naturalRadialPairHamiltonian`, the sum with the existing uncontrolled pair Hamiltonian. This is a genuine two-body addition; it does not change the one-body graph or its static plateau. Invariance of the compact modes and the entangling pulse remain subsequent obligations.

#### Step 3 — Exact diagonal action on the encoded modes

**Status: Lean/Mathlib verified; independent comparison not yet performed.** [AmmannBeenkerRadialEncodedAction.lean](../SpectralGeometry/AmmannBeenkerRadialEncodedAction.lean) proves that the first and second compact rings have respectively negative and positive relative lift parity, with the center parity multiplying both signs after translation. Using the existing exact support statements for the normalized compact waves, the verified `radialRegisterRing_support_parity` gives that identity on every vertex where a ring wave is nonzero. The radius-two central patch bound yields a sufficient cutoff radius R=||position v−position w||+4, valid for every cross-cell configuration. Thus `radialPairInteraction_basis` states that the full-space radial interaction acts by the four real scalars u,−u,−u,u, with u=J S(v)S(w). The uncontrolled canonical plateau still has its original ring energies E_A=C+3/16 and E_B=C+1/4. The verified `naturalRadialPairHamiltonian_basis` combines these free energies and the radial scalars, without omitting free phases. The four-dimensional computational span and its orthogonal complement are invariant under the resulting Hamiltonian, as proved by the invariance declarations. This step does not yet establish the time evolution or concurrence; the next step must derive them from this full-space action.

#### Step 4a — Full-space phase evolution and fixed logical probabilities

**Status: proof implementation submitted for checking; not yet Lean/Mathlib verified.** [AmmannBeenkerRadialPhaseEvolution.lean](../SpectralGeometry/AmmannBeenkerRadialPhaseEvolution.lean) implements the eigenvector exponential identity by the operator exponential series. For the balanced input (one half times the sum of the four orthonormal pair modes), `radialOrderedPath` is the canonical full-space propagator of the interacting Hamiltonian. Its proposed expansion has coefficient exp(−i E_p t)/2 on each mode p, with E_p the full logical energy from Step 3. The candidate results establish the actual measured modal amplitudes via orthonormality, probability 1/4 for every mode at every real time, unit norm, exact encoded-plane membership and zero amplitude outside the ordered cross-cell support. The phase formula is not a separately postulated gate. Concurrence, the adjustable pulse duration, the preparation identity for the balanced input and the exchange-sector conclusions remain to be established.

The previous mathematical development is preserved in the linked proof record of theorem 15.
