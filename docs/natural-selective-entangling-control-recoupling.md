# Theorem 19 — Exact radial interaction and selective recoupling

[↑ Back to theorem 19](../README.md#119-exact-programmable-all-to-all-two-qubit-entangling-control-in-arbitrarily-large-finite-quantum-registers-without-leakage-on-an-infinite-ammannbeenker-graph) · [Proof record](natural-selective-entangling-control.md) · [Table of contents](../README.md#table-of-contents)

## The exact distance-dependent multiplier

Let α = √2/2. For squared distance t ≥ 0 between two graph sites in unit-edge coordinates, define the parity decoder d(t) and cutoff k(R,t), with R ≥ 0 the covering parameter:

d(t) = max(−1, min(1, 3 cos(κt + β))),

κ = π(1 + 2α)²/2,    β = 2π(1 − 2α)²,

k(R,t) = max(0, min(1, R² + 1 − t)).

Here max and min select the larger and smaller of their real arguments. The real interaction energy of a pair is J k(R,t)d(t), with J > 0 in normalized energy units. Theorem 16 proves that for admitted sites the decoder at their squared distance is exactly the product of their integer-lift parities. The cutoff is one for t ≤ R² and zero for t ≥ R² + 1; the amplitude of the multiplier is at most J everywhere. This is a deliberately structured nonmonotone profile, not a microscopic interaction derived from a material. The [theorem 16 proof](natural-radial-entanglement.md) gives the arithmetic.

For a physical ordered configuration of N particle coordinates, use half the sum over all ordered unequal coordinate indices of the same pair energy. This counts every unordered pair once, is permutation invariant, and is a real bounded multiplication operator on the full square-summable coordinate space. Its sum with the free Hamiltonian is bounded self-adjoint. The theorem 17 operator is reused without imposing independent-pair separation.

## Logical restriction on the complete register

Let N be the number of cells, vᵢ their centers, D the maximum center distance in unit-edge coordinates, and R = D + 4 the cutoff parameter. This D denotes a register diameter, not the prescribed minimum separation used in the existence statement. The same radial profile from theorem 16 is used on every unordered particle pair. Its cutoff is one throughout the occupied ring supports: each ring site is at distance at most two from its center, so the distance between two occupied sites is at most R. The zero cutoff is √(R² + 1). The range is determined by the family of cells, not by the selected pair, angle, input or statistics.

On the Boolean ring basis, a word b assigns a bit bᵢ to each occupied cell. Write σᵢ = (−1) raised to the sum of the four integer coordinates of the center lift vᵢ, taking values in {−1,+1}, for its lift parity, Zᵢ for the diagonal logical operator with eigenvalues +1 on A and −1 on B, and J > 0 for the radial strength. The logical restriction of the physical interaction is

H = J Σᵢ<ⱼ σᵢσⱼ ZᵢZⱼ.

Here the sum ranges over unordered pairs of distinct occupied cell indices.

Indeed theorem 16 gives radial weight J σᵢσⱼ ζ(bᵢ)ζ(bⱼ) on a nonzero ring-word configuration, where ζ(0) = −1 and ζ(1) = +1. The two sign reversals relative to Z cancel. The physical multiplier is half the sum over ordered unequal coordinates, hence counts each unordered pair exactly once. Outside the support of the word the eigenvector identity is trivial. Including the established free energies ε(0) = C + 3/16 and ε(1) = C + 1/4, with C the common plateau energy, the total word energy is

E(b) = Σᵢ ε(bᵢ) + (J/2) Σᵢ Σⱼ≠ᵢ σᵢσⱼ ζ(bᵢ)ζ(bⱼ).

The actual bounded self-adjoint many-particle Hamiltonian of theorem 17, `naturalParallelRadialHamiltonian`, acts diagonally on these words without the independent-pair separation hypothesis. The logical span is invariant, its orthogonal complement is invariant by self-adjointness, and linearity gives the same phase law for every coherent input. The permutation-invariant interaction commutes with the normalized exchange maps. This proves encoded-plane and norm conservation and single occupation in each statistics sector during each radial segment.

Formal anchors in [AmmannBeenkerFiniteRegisterRadial.lean](../SpectralGeometry/AmmannBeenkerFiniteRegisterRadial.lean): `finiteRegisterRadialRange`, `finiteRegisterRadialWeight_on_support`, `finiteRegisterRadialInteraction_basis`, `naturalFiniteRadialHamiltonian_basis`, `naturalFiniteRadialHamiltonian_orthogonal_invariant`, `naturalFiniteRadialPropagator_mem_norm`, `naturalFiniteRadialExchange_mem_norm`, and `naturalFiniteRadialPropagator_relative`.

## Four-interval cancellation

Select two distinct indices a and b. Let Xₐ and Xᵦ be the logical inversions on these factors and identity elsewhere. Define Hₐ = Xₐ H Xₐ, Hᵦ = Xᵦ H Xᵦ and Hₐᵦ = XₐXᵦ H XᵦXₐ. All are diagonal and commute. Reversing the selected signs gives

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

Formal anchors: `finiteRegisterEcho_energy`, `finiteRegisterEchoResidual_globalPhase`, `finiteRegisterEcho_energy_short`, `finiteRegisterEcho_selectivePhase`, `finiteRegisterEcho_arbitraryAngle`. The longer full-period construction with π/J instead of Q is a historical fallback, not needed by the verified schedule and not a separate certificate claimed here.

The table describes toggling of the logical interaction, not reversal of the physical Hamiltonian. For the spectator-only pairs the sum of toggled signs equals 2Q; for mixed pairs it is zero; for the selected pair it is 4τ−2Q. The selected pair coefficient gives the desired phase and the term −2JQ contributes the common scalar −1. The spectator factors each give −1 independently of the input word. The modulo-π adjustment of the requested angle also contributes only a scalar. The four physical inversions return the bit labels to their initial values; their actual free phases are handled by the [finite-duration construction](natural-selective-entangling-control-physical-controls.md).

[↑ Back to theorem 19](../README.md#119-exact-programmable-all-to-all-two-qubit-entangling-control-in-arbitrarily-large-finite-quantum-registers-without-leakage-on-an-infinite-ammannbeenker-graph) · [Proof record](natural-selective-entangling-control.md) · [Table of contents](../README.md#table-of-contents)
