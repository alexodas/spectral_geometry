# Theorem 19 — Controlled-Z and directed controlled-NOT

[↑ Back to theorem 19](../README.md#119-exact-programmable-all-to-all-two-qubit-entangling-control-in-arbitrarily-large-finite-quantum-registers-without-leakage-on-an-infinite-ammannbeenker-graph) · [Proof record](natural-selective-entangling-control.md) · [Table of contents](../README.md#table-of-contents)

## Fused phase corrections and both directions of CNOT

Let S† = diag(1,−i) in the ring basis and Hᴴ = [[1,1],[1,−1]]/√2 be Hadamard. For the selected pair,

S†ₐ S†ᵦ exp(−iπ ZₐZᵦ/4) = exp(−iπ/4) CZₐᵦ.

The phase corrections are incorporated into the last inversion on each selected cell. Each column in the following table denotes one chronological local block; the four radial intervals occur immediately before Xₐ, Xᵦ and the two final local operations.

| Gate | Initial block | After radial 1 | After radial 2 | After radial 3 | After radial 4 | Duration |
| --- | --- | --- | --- | --- | --- | --- |
| ZZ(φ) | — | Xₐ | Xᵦ | Xₐ | Xᵦ | 12 + π/J |
| CZ | — | Xₐ | Xᵦ | S†ₐXₐ | S†ᵦXᵦ | 12 + π/J |
| CNOT a→b | Hᴴᵦ | Xₐ | Xᵦ | S†ₐXₐ | HᴴᵦS†ᵦXᵦ | 15 + π/J |

For CZ and CNOT the radial duration is programmed at φ = π/4. The fused matrices are unitary and are each requested as one bounded local block, not as multiple successive blocks. All four subsequent local blocks of CNOT have the common clock shifted by three. The two Hadamard output components interfere exactly, giving CNOTₐ→ᵦ = Hᴴᵦ CZₐᵦ Hᴴᵦ, with logical action (x,y) ↦ (x,x⊕y). Interchanging a and b gives the reverse direction. Both endpoints are established for all coherent coefficients and all statistics. The CZ path uses the same eight-block structure; the nine-block CNOT path prepends the initial Hadamard to its time-shifted suffix. Its continuity, physical equation away from 18 potential switch times, exchange equivariance and all-time invariance, norm and occupation are also established.

Formal anchors: `finiteRegisterEchoCZ_phase_identity`, `naturalFiniteEcho_CZEndpoint`, `finiteRegisterEchoHadamardBlock_exists`, `finiteRegisterEchoCNOTFinalBlock_exists`, `finiteRegisterEchoCNOT_interference`, `naturalFiniteEcho_CNOTEndpoint`, the `finiteRegisterEchoControlProgramPath` and `finiteRegisterEchoCNOTProgramPath` families and their corresponding Hamiltonians and switch lists.



Here the Hadamard matrix acts in the A/B ring basis, and the notation Hᴴ distinguishes this matrix from the interaction Hamiltonian. The phase gate S† is diagonal; it commutes with the final radial interval and with the inversion on the other selected cell. The phase corrections are therefore incorporated into the third and fourth local blocks without changing the radial timing. The last CNOT block is the product Hᴴ S† X on the target, with the rightmost factor acting first, synthesized as one local unitary. A Hadamard on the target precedes the whole CZ construction. Each local block uses its actual absolute start time in the clock compensation.

The formal `finiteRegisterEchoCNOT_coefficient` identity accounts for the two interfering Hadamard components, and `finiteRegisterEchoCNOTWord` implements the bit permutation. The same schedule parameters work for arbitrary coherent coefficients and all three statistics. These are entangling *operations*, not a claim that every possible input becomes entangled.

[↑ Back to theorem 19](../README.md#119-exact-programmable-all-to-all-two-qubit-entangling-control-in-arbitrarily-large-finite-quantum-registers-without-leakage-on-an-infinite-ammannbeenker-graph) · [Proof record](natural-selective-entangling-control.md) · [Table of contents](../README.md#table-of-contents)
