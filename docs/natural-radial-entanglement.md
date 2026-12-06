# Exact Phase-Controlled Entanglement through Radial Interactions on an Infinite Ammann–Beenker Graph

[↑ Back to §1.16](../README.md#116-exact-phase-controlled-entanglement-through-radial-interactions-on-an-infinite-ammannbeenker-graph) · [Table of contents](../README.md#table-of-contents)

The executive summary below is preserved verbatim from the submitted package, including its historical pre-registration wording. See [current registration and verification status](#verification-and-reproducibility).

## Executive summary

**Can two spatially separated qubits become entangled without changing their occupation probabilities or allowing their states to spread through the network?** The sixteenth theorem gives an exact affirmative answer for a specified interaction on the infinite Ammann–Beenker graph.

The preceding theorem established arbitrarily large finite registers of localized qubits, but only independent product-state preparation. Here we select any two certified remote cells with disjoint complete neighborhoods. Each cell has two normalized compact modes, A and B, on separate rings of eight vertices. One excitation occupies each cell. The initial state is the product of the two normalized dark modes. Let |AA⟩ denote the state in which both cells occupy mode A, and similarly for the other three mode pairs. The balanced initial state ψ₀ is

ψ₀ = (|AA⟩ + |AB⟩ + |BA⟩ + |BB⟩) / 2.

Each of the four logical measurement outcomes has probability 1/4.

The new ingredient is a genuine two-body interaction depending only on the physical distance d between particles, measured in units of the graph's edge length. It is not a change to the original one-particle hopping or potential. The interaction is real, bounded, continuous and of finite range.

Let s = d² be the squared distance, and λ = 1 + √2 the inflation factor. Define the two constants κ = π λ² / 2 and θ = 2π / λ². The saturation function clips any real input x to the interval from −1 to +1:

sat(x) = max(−1, min(1, x)).

The uncut radial decoder F is

F(s) = sat(3 cos(κ s + θ)).

Choose R equal to the distance between the cell centers plus four, sufficient to cover their cross-cell configurations. The range cutoff χ is

χ(s) = max(0, min(1, R² + 1 − s)).

For a positive interaction strength J, the final interaction energy is simply

**W(d) = J χ(d²) F(d²).**

Its magnitude is at most J, and it vanishes at and beyond distance √(R² + 1).

The key mathematical result is that the uncut saturated cosine recovers the product of the integer-lift parity signs on **every actual vertex pair**. One inflation step and the bounded internal-space window make this exact distance decoder possible. The A and B rings have opposite relative parity. Thus the four logical modes AA, AB, BA and BB receive interaction energies (u, −u, −u, u), where u = ±J is determined by the product of the two center parity signs. The original additive free energies remain present.

The actual self-adjoint Hamiltonian on complex square-summable two-particle states preserves the computational space. Throughout the pulse, each logical probability stays exactly 1/4, the state has unit norm, and leakage is zero. The four coefficients change only by phases. In units where the reduced Planck constant ℏ = 1, the pure-state logical concurrence C(t), a standard measure of two-qubit entanglement at elapsed time t, is exactly

**C(t) = |sin(2 J t)|.**

For a prescribed concurrence c between zero (a product state) and one (maximal entanglement), choose the pulse duration T(c) as

**T(c) = arcsin(c) / (2 J).**

A single constant pulse of this duration reaches exactly the requested concurrence. The maximum is achieved at T(1) = π / (4 J). Positive concurrence excludes any ordered product of one-particle states. The same logical result holds for two identical bosons or two identical fermions, using the cell-labelled exchange encodings. One excitation remains in each cell.

**Scientific significance.** The result connects cut-and-project geometry to exact entanglement generation in a connected infinite network of compact modes, without an assumed collective spectral gap, new confining wells or individual vertex addressing during this pulse. The specific contribution is the radial parity decoder and its full-space realization; the abstract controlled-phase mechanism is standard. This is an ideal signed, nonmonotone interaction, not a naturally occurring force or demonstrated hardware. Pair selectivity in a larger occupied register, general gate control, robustness, resource scaling and advantages over periodic architectures remain open.

All 200 substantive Lean modules and all 54 selected statements passed Lean/Mathlib and independent Comparator verification, respectively, including Lean default, NanoDa and con-ron. Registry registration, independent human peer review and assessment of scientific novelty are separate and have not been completed.

## Mathematical scope and dependencies

The theorem uses the actual admitted-vertex graph, canonical plateau, normalized remote compact modes and ordered and exchange encodings established in the previous results. The exact hypotheses are remoteness of both centers beyond radius four, recurrence of the complete candidate neighborhood at each center, disjointness of all translated candidate-neighborhood lifts, positive interaction strength and target concurrence in [0,1]. Existence of eligible pairs at arbitrarily prescribed separation and remoteness follows from the earlier recurrence theorem `exact_recurrent_natural_plateau_pairs` with N=2. The principal declaration `naturalRadialPair_exact_entanglement` takes the certified centers as hypotheses rather than asserting a new geometric existence theorem.

**Author-designated target: Exact Phase-Controlled Entanglement through Radial Interactions on an Infinite Ammann–Beenker Graph.**

**Historical research specification.** The author designated the initial constructive B11 objective before the proof; the completed result is now consolidated in Chapter 1. The following preserves the original scientific question, hypotheses, scope and literature context. Statements of intended results are historical objectives, not unresolved claims.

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

## Proof development

### Step 1 — The arithmetic radial decoder

**Status: Lean/Mathlib verified; selected statements independently compared.** The first module is [AmmannBeenkerRadialParity.lean](../SpectralGeometry/AmmannBeenkerRadialParity.lean). Define lift parity by the integer coordinate sum modulo two. Adding or subtracting lifts multiplies their signs, and one inflation preserves the sign. Since every integer square has the same parity as the integer, the inflated squared-coordinate sum has the parity of the original lift. For a difference n of admitted lifts, the already proved internal-window bound and triangle inequality give ‖internal n‖² < 8. With α = √2 / 2, the joint norm identity applied after inflation yields

(1 + 2α)² ‖physical n‖² + (1 − 2α)² ‖internal n‖² = 2 m,

where m is the integer squared-coordinate sum of the inflated lift. Thus the proposed radial cosine phase equals m π plus the residual x = π (1 − 2α)² (4 − ‖internal n‖²) / 2. The residual is bounded in absolute value by 3π/8, and cos(x) is at least 1/3. Saturating three times the cosine therefore gives exactly the parity sign of n.

The declaration `radialDecoder_exact` expresses this equality for every pair of actual vertices, with no restriction to a selected finite patch. Its supporting declarations include `radialParity_add`, `radialParity_sub`, `radialParity_inflate`, `radialInflatedSquareSum_mod_two`, `radial_internal_difference_sq_lt_eight`, `radial_inflated_norm_identity`, `radial_phase_residual_bound`, `radial_cos_residual_lower` and the bounded continuous profile `radialDecoder`. The implementation uses (1−2α)², algebraically equal to λ⁻². This arithmetic identity is independent of the interaction operator and dynamics proved below. The arithmetic declarations in this step passed the full Lean/Mathlib proof check.

### Step 2 — Full-space finite-range interaction

**Status: Lean/Mathlib verified; selected statements independently compared.** [AmmannBeenkerRadialInteraction.lean](../SpectralGeometry/AmmannBeenkerRadialInteraction.lean) constructs a generic bounded real diagonal multiplier on complex square-summable states (`registerDiagonal`). Its operator norm is bounded by the uniform coefficient bound and its real coefficients imply self-adjointness. The explicit cutoff χ_R(t)=max(0,min(1,R²+1−t)) is one for t≤R² and zero for t≥R²+1. The coefficient Jχ_R(t)radialDecoder(t) is continuous and bounded in modulus by |J|. By Step 1, for two actual vertices within the chosen range the coefficient equals J times their relative parity. The resulting `radialPairInteraction` acts on the entire complex ℓ²(Vertex × Vertex), not a logical matrix. The verified declarations establish the norm bound, self-adjointness and commutation with particle exchange, as well as these latter two properties for `naturalRadialPairHamiltonian`, the sum with the existing uncontrolled pair Hamiltonian. This is a genuine two-body addition; it does not change the one-body graph or its static plateau. The subsequent results establish the compact-mode invariance and pulse.

### Step 3 — Exact diagonal action on the encoded modes

**Status: Lean/Mathlib verified; selected statements independently compared.** [AmmannBeenkerRadialEncodedAction.lean](../SpectralGeometry/AmmannBeenkerRadialEncodedAction.lean) proves that the first and second compact rings have respectively negative and positive relative lift parity, with the center parity multiplying both signs after translation. Using the existing exact support statements for the normalized compact waves, the verified `radialRegisterRing_support_parity` gives that identity on every vertex where a ring wave is nonzero. The radius-two central patch bound yields a sufficient cutoff radius R=||position v−position w||+4, valid for every cross-cell configuration. Thus `radialPairInteraction_basis` states that the full-space radial interaction acts by the four real scalars u,−u,−u,u, with u=J S(v)S(w). The uncontrolled canonical plateau still has its original ring energies E_A=C+3/16 and E_B=C+1/4. The verified `naturalRadialPairHamiltonian_basis` combines these free energies and the radial scalars, without omitting free phases. The four-dimensional computational span and its orthogonal complement are invariant under the resulting Hamiltonian, as proved by the invariance declarations. The following steps derive time evolution and concurrence from this full-space action.

### Step 4a — Full-space phase evolution and fixed logical probabilities

**Status: Lean/Mathlib verified; selected statements independently compared.** [AmmannBeenkerRadialPhaseEvolution.lean](../SpectralGeometry/AmmannBeenkerRadialPhaseEvolution.lean) implements the eigenvector exponential identity by the operator exponential series. For the balanced input (one half times the sum of the four orthonormal pair modes), `radialOrderedPath` is the canonical full-space propagator of the interacting Hamiltonian. Its verified expansion has coefficient exp(−i E_p t)/2 on each mode p, with E_p the full logical energy from Step 3. The verified results establish the actual measured modal amplitudes via orthonormality, probability 1/4 for every mode at every real time, unit norm, exact encoded-plane membership and zero amplitude outside the ordered cross-cell support. The phase formula is not a separately postulated gate. Concurrence, the adjustable pulse duration, the preparation identity for the balanced input and the exchange-sector conclusions are established in Steps 4b and 5.

### Step 4b — Logical concurrence and pulse duration

**Status: Lean/Mathlib verified; selected statements independently compared.** [AmmannBeenkerRadialConcurrence.lean](../SpectralGeometry/AmmannBeenkerRadialConcurrence.lean) defines the standard pure-state concurrence of the cell-labelled coefficient matrix as twice the modulus of its determinant. The coefficients are the measured inner products with the four orthonormal modes. The verified identity `radialOrderedPath_concurrence` is C(t)=|sin(2Jt)| for all real t. In the determinant, the two phase products have energies e+2u and e−2u, where e=2(E_A+E_B) and u=J S(v)S(w). The common phase exp(−iet) has modulus one, and the difference of the remaining opposite phases has modulus 2|sin(2ut)|. The parity signs drop out of the absolute value. For J>0 and c in [0,1], the verified duration T=arcsin(c)/(2J) belongs to [0,π/(4J)] and achieves C(T)=c, including the two endpoints. The verified input identity `radialBalancedInput_initial` connects the balanced four-mode expansion to the previous product of normalized dark modes. These results concern logical entanglement, not a change of occupation probabilities. Exchange-sector dynamics and the final combined theorem are established in Step 5.

### Step 5 — Exchange sectors and the combined pulse theorem

**Status: Lean/Mathlib verified; selected statements independently compared.** [AmmannBeenkerRadialEntanglement.lean](../SpectralGeometry/AmmannBeenkerRadialEntanglement.lean) implements the extension to homogeneous identical particles. The full interacting generator commutes with the exchange map, and its exponential intertwines the ordered and exchange-encoded paths by the convergent operator series. The earlier disjoint-cell exchange isometry then gives the same four measured logical coefficients, unit norm, exact encoded membership, exchange symmetry and one excitation per cell. The verified `radialExchangePath_concurrence` gives the same C(t) in both exchange sectors. The verified `radialOrderedPath_not_product` additionally excludes every ordered product of one-particle waves whenever the prescribed concurrence is positive. The combined declaration `naturalRadialPair_exact_entanglement` takes any two certified remote cells with disjoint complete neighborhoods, any positive strength and any target concurrence in [0,1], and collects the initial states, duration bounds, endpoint concurrence and all-time invariants for the three encodings. The endpoint is the state at switch-off; subsequent free drift is not part of this statement. This does not claim a hardware implementation, mixed particle species, control selectivity in a larger register, or novelty of the abstract controlled-phase gate. The author authorized consolidation after successful Lean and Comparator verification; independent scientific assessment remains open.

## Selected statements

All 54 statements below passed independent Comparator comparison using the Lean default, NanoDa and con-ron kernels. The preceding mathematical development includes other supporting declarations not individually selected for comparison.

| Lean declaration (namespace SpectralGeometry.AmmannBeenker) | Source module |
| --- | --- |
| `admitted_zero` | [AmmannBeenkerCutProject.lean](../SpectralGeometry/AmmannBeenkerCutProject.lean) |
| `mate_involutive` | [AmmannBeenkerGraph.lean](../SpectralGeometry/AmmannBeenkerGraph.lean) |
| `canonicalPlateauHeight_ge_five` | [AmmannBeenkerPlateauOperator.lean](../SpectralGeometry/AmmannBeenkerPlateauOperator.lean) |
| `plateauPotential_normalized_norm_le` | [AmmannBeenkerPlateauOperator.lean](../SpectralGeometry/AmmannBeenkerPlateauOperator.lean) |
| `centralLift_admitted` | [AmmannBeenkerCentralPatch.lean](../SpectralGeometry/AmmannBeenkerCentralPatch.lean) |
| `exact_recurrent_natural_plateau_pairs` | [AmmannBeenkerNaturalPlateauPairs.lean](../SpectralGeometry/AmmannBeenkerNaturalPlateauPairs.lean) |
| `registerL2_summable_sq` | [AmmannBeenkerTensorRegisterHilbert.lean](../SpectralGeometry/AmmannBeenkerTensorRegisterHilbert.lean) |
| `registerL2_mem_of_sq` | [AmmannBeenkerTensorRegisterHilbert.lean](../SpectralGeometry/AmmannBeenkerTensorRegisterHilbert.lean) |
| `registerSlice_add` | [AmmannBeenkerTensorRegisterHilbert.lean](../SpectralGeometry/AmmannBeenkerTensorRegisterHilbert.lean) |
| `registerSlice_smul` | [AmmannBeenkerTensorRegisterHilbert.lean](../SpectralGeometry/AmmannBeenkerTensorRegisterHilbert.lean) |
| `registerAssemble_mem` | [AmmannBeenkerTensorRegisterHilbert.lean](../SpectralGeometry/AmmannBeenkerTensorRegisterHilbert.lean) |
| `registerProduct_summable` | [AmmannBeenkerTensorRegisterHilbert.lean](../SpectralGeometry/AmmannBeenkerTensorRegisterHilbert.lean) |
| `registerRight_summable` | [AmmannBeenkerTensorRegisterHilbert.lean](../SpectralGeometry/AmmannBeenkerTensorRegisterHilbert.lean) |
| `registerRightLinear_bound` | [AmmannBeenkerTensorRegisterHilbert.lean](../SpectralGeometry/AmmannBeenkerTensorRegisterHilbert.lean) |
| `registerSwap_mem` | [AmmannBeenkerTensorRegisterHamiltonian.lean](../SpectralGeometry/AmmannBeenkerTensorRegisterHamiltonian.lean) |
| `registerSwap_norm` | [AmmannBeenkerTensorRegisterHamiltonian.lean](../SpectralGeometry/AmmannBeenkerTensorRegisterHamiltonian.lean) |
| `registerRe_mem` | [AmmannBeenkerTensorRegisterComplexification.lean](../SpectralGeometry/AmmannBeenkerTensorRegisterComplexification.lean) |
| `registerIm_mem` | [AmmannBeenkerTensorRegisterComplexification.lean](../SpectralGeometry/AmmannBeenkerTensorRegisterComplexification.lean) |
| `registerJoin_mem` | [AmmannBeenkerTensorRegisterComplexification.lean](../SpectralGeometry/AmmannBeenkerTensorRegisterComplexification.lean) |
| `registerRe_add` | [AmmannBeenkerTensorRegisterComplexification.lean](../SpectralGeometry/AmmannBeenkerTensorRegisterComplexification.lean) |
| `registerIm_add` | [AmmannBeenkerTensorRegisterComplexification.lean](../SpectralGeometry/AmmannBeenkerTensorRegisterComplexification.lean) |
| `registerRe_smul` | [AmmannBeenkerTensorRegisterComplexification.lean](../SpectralGeometry/AmmannBeenkerTensorRegisterComplexification.lean) |
| `registerIm_smul` | [AmmannBeenkerTensorRegisterComplexification.lean](../SpectralGeometry/AmmannBeenkerTensorRegisterComplexification.lean) |
| `registerComplexLinear_bound` | [AmmannBeenkerTensorRegisterComplexification.lean](../SpectralGeometry/AmmannBeenkerTensorRegisterComplexification.lean) |
| `naturalPairBasis_orthonormal` | [AmmannBeenkerTensorRegisterPairPlane.lean](../SpectralGeometry/AmmannBeenkerTensorRegisterPairPlane.lean) |
| `naturalPairPlane_dimension` | [AmmannBeenkerTensorRegisterPairPlane.lean](../SpectralGeometry/AmmannBeenkerTensorRegisterPairPlane.lean) |
| `naturalExchangeBasis_orthonormal` | [AmmannBeenkerTensorRegisterExchange.lean](../SpectralGeometry/AmmannBeenkerTensorRegisterExchange.lean) |
| `naturalExchangePlane_dimension` | [AmmannBeenkerTensorRegisterExchange.lean](../SpectralGeometry/AmmannBeenkerTensorRegisterExchange.lean) |
| `radialParity_cases` | [AmmannBeenkerRadialParity.lean](../SpectralGeometry/AmmannBeenkerRadialParity.lean) |
| `radialDecoder_bounds` | [AmmannBeenkerRadialParity.lean](../SpectralGeometry/AmmannBeenkerRadialParity.lean) |
| `radialDecoder_continuous` | [AmmannBeenkerRadialParity.lean](../SpectralGeometry/AmmannBeenkerRadialParity.lean) |
| `radialDecoder_exact` | [AmmannBeenkerRadialParity.lean](../SpectralGeometry/AmmannBeenkerRadialParity.lean) |
| `registerDiagonal_mem` | [AmmannBeenkerRadialInteraction.lean](../SpectralGeometry/AmmannBeenkerRadialInteraction.lean) |
| `registerDiagonalLinear_bound` | [AmmannBeenkerRadialInteraction.lean](../SpectralGeometry/AmmannBeenkerRadialInteraction.lean) |
| `radialInteractionProfile_continuous` | [AmmannBeenkerRadialInteraction.lean](../SpectralGeometry/AmmannBeenkerRadialInteraction.lean) |
| `radialInteractionProfile_zero` | [AmmannBeenkerRadialInteraction.lean](../SpectralGeometry/AmmannBeenkerRadialInteraction.lean) |
| `radialPairWeight_bound` | [AmmannBeenkerRadialInteraction.lean](../SpectralGeometry/AmmannBeenkerRadialInteraction.lean) |
| `radialPairInteraction_apply` | [AmmannBeenkerRadialInteraction.lean](../SpectralGeometry/AmmannBeenkerRadialInteraction.lean) |
| `radialPairInteraction_bound` | [AmmannBeenkerRadialInteraction.lean](../SpectralGeometry/AmmannBeenkerRadialInteraction.lean) |
| `naturalRadialPairHamiltonian_selfAdjoint` | [AmmannBeenkerRadialInteraction.lean](../SpectralGeometry/AmmannBeenkerRadialInteraction.lean) |
| `naturalRadialPairHamiltonian_swap` | [AmmannBeenkerRadialInteraction.lean](../SpectralGeometry/AmmannBeenkerRadialInteraction.lean) |
| `radialRegisterRing_support_parity` | [AmmannBeenkerRadialEncodedAction.lean](../SpectralGeometry/AmmannBeenkerRadialEncodedAction.lean) |
| `radialCellRange_covers` | [AmmannBeenkerRadialEncodedAction.lean](../SpectralGeometry/AmmannBeenkerRadialEncodedAction.lean) |
| `radialPairInteraction_basis` | [AmmannBeenkerRadialEncodedAction.lean](../SpectralGeometry/AmmannBeenkerRadialEncodedAction.lean) |
| `naturalRadialPairHamiltonian_basis` | [AmmannBeenkerRadialEncodedAction.lean](../SpectralGeometry/AmmannBeenkerRadialEncodedAction.lean) |
| `naturalRadialPairPlane_orthogonal_invariant` | [AmmannBeenkerRadialEncodedAction.lean](../SpectralGeometry/AmmannBeenkerRadialEncodedAction.lean) |
| `radialOrderedPath_expansion` | [AmmannBeenkerRadialPhaseEvolution.lean](../SpectralGeometry/AmmannBeenkerRadialPhaseEvolution.lean) |
| `radialOrderedPath_probability` | [AmmannBeenkerRadialPhaseEvolution.lean](../SpectralGeometry/AmmannBeenkerRadialPhaseEvolution.lean) |
| `radialOrderedPath_concurrence` | [AmmannBeenkerRadialConcurrence.lean](../SpectralGeometry/AmmannBeenkerRadialConcurrence.lean) |
| `radialPulseDuration_exact` | [AmmannBeenkerRadialConcurrence.lean](../SpectralGeometry/AmmannBeenkerRadialConcurrence.lean) |
| `radialBalancedInput_initial` | [AmmannBeenkerRadialConcurrence.lean](../SpectralGeometry/AmmannBeenkerRadialConcurrence.lean) |
| `radialExchange_propagator` | [AmmannBeenkerRadialEntanglement.lean](../SpectralGeometry/AmmannBeenkerRadialEntanglement.lean) |
| `radialExchangePath_concurrence` | [AmmannBeenkerRadialEntanglement.lean](../SpectralGeometry/AmmannBeenkerRadialEntanglement.lean) |
| `naturalRadialPair_exact_entanglement` | [AmmannBeenkerRadialEntanglement.lean](../SpectralGeometry/AmmannBeenkerRadialEntanglement.lean) |

## Verification and reproducibility

- [Challenge](../palomar/natural-radial-entanglement/Palomar16Challenge.lean): independent Mathlib-only statement specification with concrete model definitions.
- [Solution](../palomar/natural-radial-entanglement/Palomar16Solution.lean): imports the substantive verified theorem.
- [Comparator configuration](../palomar/natural-radial-entanglement/comparator.json) and [metadata snapshot](../palomar/natural-radial-entanglement/formalization.yaml).
- [Canonical module catalogue and verification commands](building-and-verification.md#4-building-and-verification).

The full 200-module library passed Lean/Mathlib verification. The 54 selected statements passed independent comparison.

**Palomar registration.** The sixteenth result was registered on 6 December 2026 as [PALOMAR-2026-12-06-000024 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-06-000024&version=1). The executive summary is preserved verbatim from the submitted package, including its historical pre-registration wording. Registration does not establish independent human peer review, scientific novelty or experimental feasibility.

[↑ Back to §1.16](../README.md#116-exact-phase-controlled-entanglement-through-radial-interactions-on-an-infinite-ammannbeenker-graph)
