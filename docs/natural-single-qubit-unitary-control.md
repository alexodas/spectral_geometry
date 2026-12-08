# Exact independent single-qubit unitary control in arbitrarily large quantum registers, including entangled states, without leakage on an infinite Ammann–Beenker graph

[↑ Back to table of contents](../README.md#table-of-contents) · [Theorem 18](../README.md#118-exact-independent-single-qubit-unitary-control-in-arbitrarily-large-quantum-registers-including-entangled-states-without-leakage-on-an-infinite-ammannbeenker-graph) · [Verification package](../palomar/natural-single-qubit-unitary-control/)

## Executive summary

**Choose one qubit, perform any desired quantum gate on it, and leave the rest of the register undisturbed relative to its natural evolution.** The eighteenth theorem proves that this is possible exactly, on the same connected infinite Ammann–Beenker graph, for a register containing any finite number of qubits. It works even when the qubits are already entangled and their joint state is unknown.

Each qubit is stored in two compact wave patterns in a small cell, with one particle per cell. The cells are certified translated copies of the same local geometry, with disjoint complete neighborhoods. Earlier theorems established how to prepare known quantum states and generate entanglement. The new result is about controlling information that is already present: the same chosen operation works for every possible input state.

To act on one selected qubit, switch off the interaction between particles and apply three successive local control pulses of equal unit duration. The controls change onsite energies and the weights of eight matched edges only in the chosen cell. They need no adjustment elsewhere. The other qubits continue their known free evolution. When that evolution is factored out, the result is precisely the desired single-qubit unitary operation and identity on all other qubits, up to one common global phase. At every instant, including the switches between pulses, the state stays inside the logical space: leakage is exactly zero, the norm is conserved, and each occupied cell still contains exactly one particle. This holds for distinguishable particles, identical bosons and identical fermions in the cell-labelled encoding.

**Why it matters.** A quantum computer must manipulate an unknown state, not just prepare a known one. This result supplies the complete single-qubit part of that capability in our geometric model. The number of addressed sites (at most eight), matched edges (at most eight), control channels (two), pulse intervals (three), total duration and sufficient local control strengths are independent of register size. Exact invariance of the logical space, not an assumed collective spectral gap, prevents leakage. The result uses ideal signed controls on the unchanged bounded plateau; it does not establish robustness to control errors, hardware feasibility, an infinite-particle register or universal quantum computation. Selective entangling gates on a connected logical interaction graph remain a separate objective.

## Mathematical scope and dependencies

**Original author-designated B11.1 local-unitary target — now consolidated.** The separate interaction-classification questions and optional laboratory-frame extension remain open.

**Scientific question.** Can we apply a prescribed unitary gate to one occupied cell without knowing the state of the register, including when that cell is entangled with the others? The fifteenth theorem supplies the register and product-state preparation, but preparation of one known vector does not imply a gate on every vector. The result concerns the entire logical operator. It uses the unchanged canonical bounded plateau, the existing signed onsite and matching controls, and zero radial interaction during the local gate.

**Verified core statement.** For every positive integer N and every certified family of N remote cells with mutually disjoint complete candidate neighborhoods, let K be the logical space (ℂ²)⊗ᴺ. The local orthonormal basis is dark and bright, the normalized sum and difference of the two compact ring modes. Write E for any of the three isometric embeddings of K into the full complex N-particle Hilbert space: ordered (distinguishable particles), normalized symmetric (identical bosons), or normalized antisymmetric (identical fermions). The ordered physical Hilbert space is ℓ²(Vᴺ; ℂ), with V the vertex set of the infinite graph; the other two spaces are its exchange-symmetry sectors. The fifteenth theorem supplies these encodings and certified families of arbitrary finite size and prescribed minimum separation.

Choose any cell j and any two-dimensional unitary matrix U, meaning U†U = I, where † denotes conjugate transpose and I is the identity on the corresponding space. Let Uⱼ denote U on factor j and identity on every other factor. Let Fₙ(t) be the free logical propagator of the N occupied cells for elapsed time t, defined in Step 3 below. There exists a piecewise-constant control schedule, depending on U and j but not on the input vector, with three unit-duration intervals, no controls on other cells and no radial interaction. If G(t) is its actual full-space unitary propagator, the endpoint satisfies the following identity of linear maps on K:

G(3) E = z E Fₙ(3) Uⱼ,    |z| = 1.

Here z is a single complex scalar, independent of the logical input, and |·| is complex modulus. Equivalently, E† G(3) E in the interaction picture, obtained by multiplying on the left by Fₙ(3)†, is z Uⱼ. At every elapsed time t in [0,3], G(t) E maps K into E(K), preserves the Hilbert-space norm, and every configuration with nonzero amplitude has exactly one particle in each selected cell. This includes switches and all complex superpositions, including multipartite entangled states. Use the same physical controls for all three encodings. No positive collective spectral gap or new permanent well is required.

The three-interval construction has explicit resource bounds independent of N. A laboratory-frame alternative with spectators returning to their initial logical rays at a common fixed elapsed time is an optional extension, not part of the verified core. The local gate alone does not create entanglement across any partition of cells; it can change joint amplitudes and correlations while preserving the Schmidt coefficients across every such partition.

**Scientific context and assessment.** Arbitrary single-qubit rotations, Euler decomposition and controllability are standard: see [Barenco et al. (1995)](https://doi.org/10.1103/PhysRevA.52.3457) and [Altafini (2002)](https://arxiv.org/abs/quant-ph/0110147). The former also establishes the standard universality role of single-qubit gates and CNOT; the latter studies finite-dimensional unitary controllability. Neither supplies our full-space geometric realization. The local-mode interpretation for identical particles is related to [Wiseman and Vaccaro (2003)](https://doi.org/10.1103/PhysRevLett.91.097902). [Oktel (2021)](https://doi.org/10.1103/PhysRevB.104.014204) studies localized states in a different octagonal tight-binding model. These sources motivate the distinction between standard control and the specific exact realization here. The expected contribution is a constructive, gap-free gate on the actual infinite connected graph, with finite local resources and an input-independent identity for arbitrary occupied register sizes. It is not a new general Euler decomposition, a claim of priority, an experimental demonstration, or proof of an advantage over periodic or disconnected architectures. The targeted comparison also includes [Röntgen et al. (2019)](https://doi.org/10.1103/PhysRevLett.123.080504) on compact-state storage and transfer and [An Exact Approach to Elimination of Leakage in a Qubit Embedded in a Three-level System (2019)](https://doi.org/10.1038/s41598-019-47479-9). These are relevant precedents in other settings. Independent human scientific assessment and priority remain open under C3.

The subsequent complementary application is arbitrary pure two-qubit state preparation using the radial pulse and local gates. It is not a prerequisite for universality. B13 requires selective entangling gates on a connected logical interaction graph; B14 requires circuit composition and readout. Mathematical universality, experimental realization, decoherence protection and fault tolerance are distinct.

## Proof construction

**Step 1 — Existing exact local generators (previously verified ingredients).** Work in units with ℏ = 1 and with the time and energy normalization of the earlier protocols. Let C = 4 + 2√2 be the canonical plateau energy, and E₀ = C + 1/4. The normalized A and B modes in each certified remote cell have rest energies E₀ − 1/16 and E₀ respectively. Let δ and η be the signed real strengths of the existing first-ring onsite and eight-edge matching controls. The theorem `naturalFamilyHamiltonian_pair_action` in [AmmannBeenkerNaturalControlSelectivity.lean](../SpectralGeometry/AmmannBeenkerNaturalControlSelectivity.lean) gives the actual restriction to the A/B plane:

h(δ,η) = [[E₀ − 1/16 + δ + η, −η], [−η, E₀ + η]].

Each bracketed pair is a row of this two-by-two matrix. Other cells' controls vanish on this plane. The unscaled onsite and matching operators have operator norms one and two, respectively; see `naturalRemoteOnsite_opNorm` and `naturalRemoteMatching_opNorm` in [AmmannBeenkerNaturalControlNorms.lean](../SpectralGeometry/AmmannBeenkerNaturalControlNorms.lean). They address eight first-ring vertices and eight distinct matched edges.

In the dark/bright basis let X = [[0,1],[1,0]] and Z = [[1,0],[0,−1]] be Pauli matrices, and define d = δ − 1/16. The same restriction becomes

h(δ,η) = (E₀ + d/2 + η) I + (d/2) X − η Z.

The free restriction is h₀ = h(0,0) = (E₀ − 1/32) I − X/32. The scalar term is retained in the physical evolution. The existing matrix identities `naturalXAxisMatrix_rotation`, `naturalZAxisMatrix_rotation` and `naturalProtocolMatrix_rotation` in [AmmannBeenkerNaturalExactPreparation.lean](../SpectralGeometry/AmmannBeenkerNaturalExactPreparation.lean) give the rotation matrices and common phase. In particular `naturalProtocol_final_rotation` already acts on an arbitrary initial complex coefficient pair; the earlier reachability theorem specializes this to dark. No new complex hopping, abstract logical generator or permanent onsite modification is introduced.

**Step 2 — Full local unitary synthesis (verified).** Define Rₓ(θ) = exp(iθX) and R_z(p) = exp(ipZ), where i is the imaginary unit and exp denotes the matrix exponential. These are the project's signed half-angle convention, not the usual negative full-angle convention. For real p, θ, q, use the following target-cell settings; all spectator settings are zero throughout.

| Elapsed time | Onsite δ | Matching η |
| --- | --- | --- |
| 0 to 1 | 1/16 | p |
| 1 to 2 | 1/16 − 2θ | 0 |
| 2 to 3 | 1/16 | q |

The propagator on the target plane at the end is

L = exp(iφ) R_z(q) Rₓ(θ) R_z(p),

where φ = −3E₀ + θ − p − q is the common real phase angle. This follows from the existing endpoint matrix identity (rightmost factor acts first).

Let W be any desired two-dimensional unitary matrix. Its determinant has modulus one, so choose a unit scalar u with u² = det W. Then S = u⁻¹ W is special unitary (unitary with determinant one). Write its first column as (a,b), with complex coefficients satisfying |a|² + |b|² = 1. Orthogonality of columns and determinant one force its second column to be (−conj(b), conj(a)), where conj means complex conjugation. Thus the first column now determines the entire special-unitary matrix, not just its output ray.

Choose θ in [0,π/2] with cos θ = |a| and sin θ = |b|. Choose real arguments α and β in [−π,π] such that a = |a| exp(iα) and b = i |b| exp(iβ). If the corresponding coefficient is zero its angle may be chosen as zero. Set p = (α + β)/2 and q = (α − β)/2. Direct multiplication shows that R_z(q) Rₓ(θ) R_z(p) has first column (cos θ exp(i(p+q)), i sin θ exp(i(p−q))) = (a,b). Each factor is special unitary, hence the whole matrix equals S by the second-column identity. Therefore L = exp(iφ) u⁻¹ W, with one common phase independent of input. The choices satisfy |p| ≤ π, |q| ≤ π and 0 ≤ θ ≤ π/2. The determinant-one uniqueness and bounded Euler choices are verified in `coordinatedSpecialUnitary_columns`, `coordinatedEuler_reaches_specialUnitary_bounded` and `naturalProtocolMatrix_reaches_unitary_bounded`. The physical full-space bridge is verified in Steps 3–5.

**Step 3 — Free drift and operator identity (verified; optional laboratory-frame extension unverified).** Let F(t) = exp(−it h₀) on one logical qubit. Define Fₙ(t) = F(t)⊗…⊗F(t), with N factors. On each spectator the exact restriction is h₀ even while the target is driven, by the verified selectivity theorem and `naturalFamily_spectator_solvesAt` in [AmmannBeenkerNaturalFamilyDynamics.lean](../SpectralGeometry/AmmannBeenkerNaturalFamilyDynamics.lean).

To implement U in the interaction picture at elapsed time 3, choose W = F(3) U in Step 2. This order matters. Then L = z F(3) U with z the phase from Step 2. The tensor product of local endpoint matrices is exactly z Fₙ(3) Uⱼ. Thus multiplying by the inverse free logical evolution removes all spectator phases, not just their common scalar part. The same settings are independent of every spectator's state. At a different circuit start time the interaction-picture convention must be reset or conjugated by the known free evolution.

A useful laboratory-frame alternative has no spectator controls at all: append a free waiting interval of duration 32π − 3 after the three pulses. The relative free ring phase is exp(−it/16), so F(32π) is a scalar times I. The total logical endpoint is therefore Uⱼ up to one global phase at T = 32π. This is a fixed-time ray return, not a claim that the spectator state is stationary during the gate. It uses the natural drift rather than an extra control. This optional waiting extension has not been separately formalized; it is not needed for the verified interaction-frame identity.

**Step 4 — Lift to the entire finite register (verified).** On ℓ²(Vᴺ; ℂ), each interval uses the sum of the same controlled one-particle Hamiltonian acting in every coordinate, with the radial term identically zero. This is the actual bounded self-adjoint operator from theorem 15, not a newly postulated finite matrix. Each local plane is invariant by selectivity. Products of the two orthonormal ring modes form a basis of the ordered encoded space. The sum of coordinate operators preserves their span; bounded self-adjointness preserves its orthogonal complement. See `naturalFiniteRegisterPlane_invariant` and the general reducing-plane results in [AmmannBeenkerFiniteRegisterInvariant.lean](../SpectralGeometry/AmmannBeenkerFiniteRegisterInvariant.lean).

For an elementary tensor, the tensor product of the local propagators satisfies the full-space Schrödinger equation on each open interval by the product derivative rule and has the prescribed initial tensor. The uniqueness theorem identifies it with the canonical full-space evolution. Linearity then gives the same operator identity on every basis combination, not merely on product inputs. This is the essential extension to arbitrary entangled states. The bounded exponential preserves the encoded plane at every intermediate time; compositions are continuous at switches. The physical norm is conserved. Support in the disjoint-cell product gives exactly one particle per cell in every configuration of nonzero amplitude. Reuse [AmmannBeenkerFiniteRegisterInduction.lean](../SpectralGeometry/AmmannBeenkerFiniteRegisterInduction.lean), [AmmannBeenkerFiniteRegisterBasis.lean](../SpectralGeometry/AmmannBeenkerFiniteRegisterBasis.lean), [AmmannBeenkerFiniteRegisterPreparation.lean](../SpectralGeometry/AmmannBeenkerFiniteRegisterPreparation.lean) and [AmmannBeenkerFiniteRegisterOccupation.lean](../SpectralGeometry/AmmannBeenkerFiniteRegisterOccupation.lean). The ordered all-input endpoint and all-time statements are verified in `naturalSelectedRegister_operator_identity_bounded`.

**Step 5 — Exchange sectors (verified).** The identical one-particle Hamiltonian on every coordinate commutes with particle permutations. The existing normalized symmetric and antisymmetric sums define isometries on the ordered encoded plane because different permuted occupied-cell sectors are orthogonal. Their intertwining with the Hamiltonian extends to each bounded exponential by its power series, and hence to the switched propagator. Applying these maps to the ordered operator identity proves the same identity and input-independent phase for bosons and fermions. Their images retain dimension 2ᴺ, norm and exactly one particle per cell at every time. Use [AmmannBeenkerFiniteRegisterExchange.lean](../SpectralGeometry/AmmannBeenkerFiniteRegisterExchange.lean), [AmmannBeenkerFiniteRegisterIntertwining.lean](../SpectralGeometry/AmmannBeenkerFiniteRegisterIntertwining.lean) and [AmmannBeenkerFiniteRegisterExchangePreparation.lean](../SpectralGeometry/AmmannBeenkerFiniteRegisterExchangePreparation.lean). This is cell-mode control, not selection by particle identity. No claim is made for mixed species or the optional central cell.

**Step 6 — Resource bounds and limitations (verified local bounds).** The explicit choices above give three unit intervals, at most eight onsite sites and eight matched edges on one selected cell, and at most two nonzero control channels in any interval. All other control coefficients vanish. The physical one-particle perturbation P = δR + ηM, with R the unscaled onsite and M the unscaled matching operator, satisfies

‖P‖ ≤ |δ| + 2|η| ≤ 1/16 + 2π

in all three intervals, where ‖·‖ is operator norm. In the middle interval use η = 0 and |δ| ≤ 1/16 + π. In the first and third use δ = 1/16 and |η| ≤ π. These are sufficient uniform bounds in the project's units, not optimal values. The duration, per-cell amplitude, number of intervals and number of physically addressed sites and edges are independent of N. The optional fixed free wait adds no addressed sites or edges. The full N-particle sum has a general norm bound proportional to N; no uniform full-space many-particle norm, total energy or fixed-size addressable apparatus is claimed. On the ordered logical space only the target perturbation acts, so its restricted norm is also bounded by the local bound. Address selection and total occupied region are separate resources. The fixed compensation 1/16 means this construction does not establish arbitrarily weak remote controls. Signed ideal controls, precise matching and switching, and complete suppression of the radial interaction are assumptions of the verified gate. Leakage freedom does not imply robustness to deviations from these assumptions, to decoherence or to loss.



## Formal proof structure and verification

The seven new substantive modules are listed in the [canonical catalogue](building-and-verification.md#41-canonical-lean-module-catalogue). The Euler and drift modules establish exact full-matrix synthesis with bounded angle choices and the free reference. The finite-register modules prove canonical switched-propagator factorization, arbitrary coherent expansion, the selected and spectator endpoint, the full free-reference identity, exchange intertwining, occupation and local resource certification. These results apply to the previously verified recurrence and arbitrary finite-register encodings, not a new abstract Hamiltonian.

The full 208-module Lean/Mathlib library passed kernel checking. The standalone Challenge imports only Mathlib; its 49 selected statements passed independent Comparator verification using Lean default, NanoDa and con-ron. The optional fixed free-wait laboratory-frame schedule is a mathematical extension sketch, not among the verified claims. The verified result and the limits of the targeted literature assessment are recorded in [§1.18](../README.md#118-exact-independent-single-qubit-unitary-control-in-arbitrarily-large-quantum-registers-including-entangled-states-without-leakage-on-an-infinite-ammannbeenker-graph).

**Palomar registration.** The eighteenth result was registered on 8 December 2026 as [PALOMAR-2026-12-08-000027 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-08-000027&version=1). Registration does not establish independent human peer review, scientific novelty or experimental feasibility. The submitted executive summary and metadata are preserved verbatim.

## Selected statements

| Lean declaration | Source module | Mathematical role |
| --- | --- | --- |
| `admitted_zero` | `AmmannBeenkerCutProject` | admitted zero |
| `mate_involutive` | `AmmannBeenkerGraph` | mate involutive |
| `canonicalPlateauHeight_ge_five` | `AmmannBeenkerPlateauOperator` | canonicalPlateauHeight ge five |
| `plateauPotential_normalized_norm_le` | `AmmannBeenkerPlateauOperator` | plateauPotential normalized norm le |
| `centralLift_admitted` | `AmmannBeenkerCentralPatch` | centralLift admitted |
| `exact_recurrent_natural_plateau_pairs` | `AmmannBeenkerNaturalPlateauPairs` | exact recurrent natural plateau pairs |
| `registerL2_summable_sq` | `AmmannBeenkerTensorRegisterHilbert` | registerL2 summable sq |
| `registerL2_mem_of_sq` | `AmmannBeenkerTensorRegisterHilbert` | registerL2 mem of sq |
| `registerSlice_add` | `AmmannBeenkerTensorRegisterHilbert` | registerSlice add |
| `registerSlice_smul` | `AmmannBeenkerTensorRegisterHilbert` | registerSlice smul |
| `registerAssemble_mem` | `AmmannBeenkerTensorRegisterHilbert` | registerAssemble mem |
| `registerProduct_summable` | `AmmannBeenkerTensorRegisterHilbert` | registerProduct summable |
| `registerRight_summable` | `AmmannBeenkerTensorRegisterHilbert` | registerRight summable |
| `registerRightLinear_bound` | `AmmannBeenkerTensorRegisterHilbert` | registerRightLinear bound |
| `registerSwap_mem` | `AmmannBeenkerTensorRegisterHamiltonian` | registerSwap mem |
| `registerSwap_norm` | `AmmannBeenkerTensorRegisterHamiltonian` | registerSwap norm |
| `registerRe_mem` | `AmmannBeenkerTensorRegisterComplexification` | registerRe mem |
| `registerIm_mem` | `AmmannBeenkerTensorRegisterComplexification` | registerIm mem |
| `registerJoin_mem` | `AmmannBeenkerTensorRegisterComplexification` | registerJoin mem |
| `registerRe_add` | `AmmannBeenkerTensorRegisterComplexification` | registerRe add |
| `registerIm_add` | `AmmannBeenkerTensorRegisterComplexification` | registerIm add |
| `registerRe_smul` | `AmmannBeenkerTensorRegisterComplexification` | registerRe smul |
| `registerIm_smul` | `AmmannBeenkerTensorRegisterComplexification` | registerIm smul |
| `registerComplexLinear_bound` | `AmmannBeenkerTensorRegisterComplexification` | registerComplexLinear bound |
| `registerNonemptyHamiltonian_bound` | `AmmannBeenkerFiniteRegisterInduction` | registerNonemptyHamiltonian bound |
| `registerNonemptyHamiltonian_selfAdjoint` | `AmmannBeenkerFiniteRegisterInduction` | registerNonemptyHamiltonian selfAdjoint |
| `registerNonemptyProduct_inner` | `AmmannBeenkerFiniteRegisterBasis` | registerNonemptyProduct inner |
| `naturalFiniteRegisterPlane_dimension` | `AmmannBeenkerFiniteRegisterBasis` | naturalFiniteRegisterPlane dimension |
| `registerCoordinates_leftInverse` | `AmmannBeenkerFiniteRegisterOccupation` | registerCoordinates leftInverse |
| `registerCoordinates_rightInverse` | `AmmannBeenkerFiniteRegisterOccupation` | registerCoordinates rightInverse |
| `registerNonemptyProduct_apply` | `AmmannBeenkerFiniteRegisterOccupation` | registerNonemptyProduct apply |
| `registerRelabel_mem` | `AmmannBeenkerFiniteRegisterPermutations` | registerRelabel mem |
| `registerRelabel_apply` | `AmmannBeenkerFiniteRegisterPermutations` | registerRelabel apply |
| `registerRelabel_norm` | `AmmannBeenkerFiniteRegisterPermutations` | registerRelabel norm |
| `registerRelabel_add` | `AmmannBeenkerFiniteRegisterPermutations` | Named linearity or boundedness certificate of the full-space relabeling operator. |
| `registerRelabel_smul` | `AmmannBeenkerFiniteRegisterPermutations` | Named linearity or boundedness certificate of the full-space relabeling operator. |
| `registerRelabelLinear_bound` | `AmmannBeenkerFiniteRegisterPermutations` | Named linearity or boundedness certificate of the full-space relabeling operator. |
| `registerFiniteExchange_eigen` | `AmmannBeenkerFiniteRegisterExchange` | registerFiniteExchange eigen |
| `naturalFiniteExchange_inner` | `AmmannBeenkerFiniteRegisterExchange` | naturalFiniteExchange inner |
| `naturalFiniteExchangePlane_dimension` | `AmmannBeenkerFiniteRegisterExchange` | naturalFiniteExchangePlane dimension |
| `naturalFreeMatrix_unitary` | `AmmannBeenkerNaturalUnitaryDrift` | The actual natural free matrix is unitary at every time. |
| `naturalSelectedGateFactor_spectator` | `AmmannBeenkerFiniteRegisterInteractionFrame` | The gate-only action is identity on every non-addressed cell. |
| `naturalSelectedGateVector_mem` | `AmmannBeenkerFiniteRegisterInteractionFrame` | The ideal gate-only output lies in the encoded plane. |
| `naturalSelectedRegister_allStatistics_gate_bounded` | `AmmannBeenkerFiniteRegisterGateResources` | All-input gate identity, bounded pulse parameters, invariant encoded planes and norm conservation in all three particle statistics. |
| `naturalSelectedExchangeProtocol_occupation` | `AmmannBeenkerFiniteRegisterExchangeGate` | Every nonzero exchange-encoded configuration has exactly one particle per cell throughout the protocol. |
| `naturalSelectedRegisterProtocol_occupation` | `AmmannBeenkerFiniteRegisterExchangeGate` | Every nonzero ordered-register configuration has exactly one particle per cell throughout the protocol. |
| `naturalSelectedFamily_single` | `AmmannBeenkerFiniteRegisterGateResources` | All spectator controls vanish as operators; the family Hamiltonian is the unchanged plateau plus a single cell perturbation. |
| `naturalSelectedSupport_bound` | `AmmannBeenkerFiniteRegisterGateResources` | At most eight onsite vertices and eight indexed actual matched graph edges. |
| `naturalSelectedPulse_resource_bounds` | `AmmannBeenkerFiniteRegisterGateResources` | Explicit uniform signed amplitude and real one-particle operator norm bounds. |

[↑ Back to table of contents](../README.md#table-of-contents)
