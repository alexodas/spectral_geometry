# Exact Finite Quantum Register Preparation on an Infinite Ammann–Beenker Graph

[Back to Chapter 2](work-in-progress.md#22-intermediate-steps)

**Status:** B10.3 candidate; Lean/Mathlib verified, independent comparison pending. Not consolidated or submitted.

## Executive summary

The fourteenth theorem established exact product-state preparation for two noninteracting excitations on the infinite Ammann–Beenker graph. B10.3 extends that construction to every positive finite number N of qubits.

For every N and every prescribed remoteness and nonnegative minimum separation, the existing recurrence theorem supplies N distinct certified remote cells with disjoint complete neighborhoods. These cells can be chosen before the logical target is specified. Each cell has two compact orthonormal local ring modes. The full state space is the complex square-summable space on N ordered graph coordinates, and its actual bounded self-adjoint Hamiltonian is the sum of the same controlled one-particle Hamiltonian acting on each coordinate.

The ordered computational space has dimension 2^N and is reducing. Normalized trivial-character and sign-character permutation sums embed it isometrically into the bosonic and fermionic sectors. Both images have dimension 2^N and reduce the actual Hamiltonian. Every nonzero configuration in all three computational spaces contains exactly one excitation in each selected physical cell. The qubits are associated with cells, not particle labels.

Starting from the product of the local dark states, three common unit-duration control intervals prepare any independently prescribed normalized local product target, up to one global phase. The same controls and phase work in both exchange encodings. The canonical full-space evolution has unit norm and zero leakage throughout the protocol, including the switches. Logical ring-measurement probabilities factor for product inputs. The result uses the actual recurrent weighted graph and no new permanent remote wells or assumed collective spectral gap.

The noninteracting tensor and permutation constructions are standard. The model-specific contribution is the exact arbitrary-finite-size realization with the established local modes, common controls and geometric recurrence. The number of addressed sites and edges grows with N, and arbitrary entangled-state preparation, entangling gates, interactions, robustness to arbitrary defects, scalability advantages and experimental realization are not established. Mixed-species registers and central-cell inclusion are not claimed.

All 194 substantive modules have passed Lean/Mathlib verification. Independent Comparator verification of the candidate is pending, as are independent human peer review and assessment of scientific novelty.

## Mathematical scope

The main declaration is [`naturalTensorRegister_finite_exact_preparation`](../SpectralGeometry/AmmannBeenkerFiniteRegisterExistence.lean). It uses N = n+1 and chooses the geometry independently of target coefficients. The reducing-plane, exchange symmetry and probability declarations are in the ten B10.3 modules listed in [Chapter 4](building-and-verification.md). The full proof development and scope are retained in [Chapter 2](work-in-progress.md#22-intermediate-steps).

The independent Challenge uses the concrete geometry and bounded operators, with theorem placeholders only, and the Solution imports the substantive verified proof. See [Comparator configuration](../palomar/natural-finite-register-preparation/comparator.json). The selected statements include necessary witnesses used in definitions. Independent comparison is not yet a verification result.
