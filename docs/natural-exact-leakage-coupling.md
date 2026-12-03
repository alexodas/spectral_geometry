# 4.3.13. Exact leakage coupling and local cancellation

**Registration status:** Registered in the Palomar Registry on 3 December 2026 — [PALOMAR-2026-12-03-000037 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000037&version=1). The scientific description below is preserved verbatim from the deposited package, including its historical pre-registration wording. Registration does not imply independent human peer review or a priority claim.

What happens when a perturbation acts directly on a localized quantum state, rather than being avoided by choosing a distant cell? On the infinite Ammann–Beenker graph studied here, the strength of the resulting coupling to unwanted states can be calculated exactly.

We use the unchanged bounded plateau Hamiltonian and any certified remote recurrent cell. Its two compact modes, a and b, occupy disjoint rings of eight vertices each, with alternating signs and absolute amplitude 1/√8. Let Π project onto their two-dimensional space and Q = I − Π project onto everything orthogonal to it. For a fixed bounded real perturbation P, the leakage coupling is ε = ‖QPΠ‖. Write r_A = QPa and r_B = QPb for the two residual waves. If U = ‖r_A‖², V = ‖r_B‖² and W = ⟨r_A,r_B⟩, then

    ε² = (U + V + √((U − V)² + 4W²))/2.

This identity holds for any bounded real linear map P. For real symmetric perturbations it supplies the effective coupling in the tenth theorem's gap-free dynamical bound.

First consider a bounded onsite change p, which changes the energy assigned to each vertex. The coupling is exactly the larger of the two population standard deviations of p on the rings. It vanishes precisely when p is constant on each ring separately; the constants may differ, and p may take arbitrary bounded values elsewhere. Even a perturbation that acts throughout the infinite graph can therefore have zero coupling on a particular cell.

Next consider signed symmetric changes to nearest-neighbor edge weights. The exact neighborhood relevant to the two modes contains 25 vertices and 40 incident edges. Number the ring vertices cyclically by i modulo eight, with sign s_i = (−1)^i. Write u_i for the center-to-A edge; v_i and w_i for the edges from B_i to A_i and A_(i+1); and x_i and y_i for the edges from the exterior vertex X_i to B_i and B_(i+1). For pure hopping, zero coupling requires the alternating sum of the u_i to vanish, the v_i to be constant, the w_i to be constant independently, and x_i = y_i for each i. These constraints leave **17 independent real parameters out of 40**. For a weighted Laplacian, changing an edge also changes its endpoint diagonal energies. The u_i must additionally be constant and the common exterior weights must alternate between two values. Exactly **5 independent parameters out of 40** remain. Every local array is realizable by a bounded symmetric edge function on the actual infinite graph.

For simultaneous onsite and edge changes the theorem also gives the exact residuals and Gram entries in terms of these forty weights and the sixteen effective onsite values. In the Laplacian convention the effective onsite value includes the signed weighted degree. The two effective diagonals must be constant separately for zero coupling, together with the hopping cancellation conditions above. Onsite compensation can correct those diagonal conditions, but cannot eliminate a failed center, cross-ring or exterior cancellation. The exact coupling lies between √max(U,V) and √(U+V); a further bound separates the diagonal standard deviations from the hopping residual norms.

**Why this matters.** Rather than requiring the perturbation to be small everywhere or absent from the cell, this theorem identifies which local variations actually cause leakage and which cancel exactly. It turns a norm on an infinite state space into an explicit calculation on a certified finite neighborhood, without truncating the operator or assuming a spectral gap. In combination with the tenth theorem, the computed ε bounds leakage by sin²(εt) for 0 ≤ εt ≤ π/2 under its finite switched-protocol hypotheses. This provides a concrete basis for selecting cells under distributed perturbations and designing compensating changes. The rank-two identity and variance calculation are general mathematics; the complete 40-edge characterization and the distinct 17- and 5-dimensional cancellation spaces concern the particular Ammann–Beenker geometry.

**Intended scientific audience.** Researchers in spectral graph theory and discrete Schrödinger operators can use the explicit local kernel classification to study invariant compact subspaces. Researchers on quasicrystals and compact localized states can compare cancellation under hopping disorder with cancellation under weighted Laplacian changes. Mathematical physicists studying subspace leakage and coherent control can use the exact coupling as an input to finite-time bounds, rather than a global perturbation norm. These are plausible research uses, not evidence of experimental feasibility or independent scientific endorsement.

The result concerns leakage from one selected plane, not fidelity, phase preservation, collective protection for arbitrary cell families, general complex perturbations or experimental feasibility. All 173 substantive Lean modules have passed the full Lean/Mathlib proof check. All 31 selected propositions passed independent Comparator verification using the Lean default, NanoDa and con-ron kernels. This theorem is formally proved and independently compared but is not registered in the Palomar Registry; no independent human peer review or scientific priority claim is made.

## Selected statements

The selection includes the following supporting certificates, so that the concrete definitions can be compared without accepting unverified auxiliary proof terms.

- [`admitted_zero`](../SpectralGeometry/AmmannBeenkerCutProject.lean) — The origin is an admitted vertex of the concrete graph.
- [`finite_norm_sublevel`](../SpectralGeometry/AmmannBeenkerCutProject.lean) — The bounded physical-radius vertex sets are finite.
- [`mate_involutive`](../SpectralGeometry/AmmannBeenkerGraph.lean) — The matching for each graph color is an involution.
- [`centralLift_admitted`](../SpectralGeometry/AmmannBeenkerCentralPatch.lean) — Each of the seventeen central lifts is admitted.
- [`centralPatch_card`](../SpectralGeometry/AmmannBeenkerCentralPatch.lean) — The central patch contains seventeen distinct vertices.
- [`naturalOnsite_normalized_bound`](../SpectralGeometry/AmmannBeenkerNaturalOnsiteCoupling.lean) — The normalized onsite multiplier satisfies the contraction bound.
- [`naturalOuterLift_admitted`](../SpectralGeometry/AmmannBeenkerNaturalRingNeighborhood.lean) — Each of the eight exterior lifts is admitted.
- [`naturalEdgeColorWeight_bound`](../SpectralGeometry/AmmannBeenkerNaturalWeightedEdges.lean) — The color weights obey the global bound, including missing partners.
- [`naturalCenterSum_add`](../SpectralGeometry/AmmannBeenkerNaturalEdgeCancellationAlgebra.lean) — The alternating center sum is additive.
- [`naturalCenterSum_smul`](../SpectralGeometry/AmmannBeenkerNaturalEdgeCancellationAlgebra.lean) — The alternating center sum is homogeneous.
- [`naturalRealizedEdgeBound_pos`](../SpectralGeometry/AmmannBeenkerNaturalEdgeRealization.lean) — The realization bound is strictly positive.
- [`naturalRealizedEdgeWeights_edge_bound`](../SpectralGeometry/AmmannBeenkerNaturalEdgeRealization.lean) — The realized edge function satisfies the prescribed bound on actual edges.

The main statements are:

- [`naturalRemoteUnitAB_orthonormal`](../SpectralGeometry/AmmannBeenkerNaturalRingProjection.lean) — The two normalized compact modes are orthonormal.
- [`naturalRemoteLeakageCoupling_gram`](../SpectralGeometry/AmmannBeenkerNaturalGramCoupling.lean) — Exact full-space norm squared from the Gram matrix of the two residual waves.
- [`naturalRemoteBoundedOnsite_coupling`](../SpectralGeometry/AmmannBeenkerNaturalOnsiteCoupling.lean) — Exact maximum population standard deviation for bounded real onsite multiplication.
- [`naturalRemoteBoundedOnsite_zero_iff`](../SpectralGeometry/AmmannBeenkerNaturalOnsiteCoupling.lean) — Separate ring constancy is necessary and sufficient for zero onsite coupling.
- [`naturalRemoteRingNeighborhood_card`](../SpectralGeometry/AmmannBeenkerNaturalRingNeighborhood.lean) — The relevant actual translated neighborhood has 25 distinct vertices.
- [`naturalRemoteIncidentEdges_card`](../SpectralGeometry/AmmannBeenkerNaturalEdgeResiduals.lean) — Exactly 40 incident edges in the certified oriented enumeration.
- [`naturalIncidentWeights_finrank`](../SpectralGeometry/AmmannBeenkerNaturalEdgeCancellationAlgebra.lean) — The full incident-weight array has real dimension 40.
- [`naturalAdjacencyCancellation_finrank`](../SpectralGeometry/AmmannBeenkerNaturalEdgeCancellationAlgebra.lean) — The local adjacency cancellation space has real dimension 17.
- [`naturalLaplacianCancellation_finrank`](../SpectralGeometry/AmmannBeenkerNaturalEdgeCancellationAlgebra.lean) — The local Laplacian cancellation space has real dimension 5.
- [`naturalRemoteWeighted_cancellation_iff`](../SpectralGeometry/AmmannBeenkerNaturalEdgeTable.lean) — General symmetric signed diagonal-hopping law: zero coupling iff both effective diagonals are constant and the independent hopping constraints hold.
- [`naturalRemotePureAdjacency_cancellation_iff`](../SpectralGeometry/AmmannBeenkerNaturalEdgeTable.lean) — Complete zero test for bounded symmetric weighted adjacency.
- [`naturalRemotePureLaplacian_cancellation_iff`](../SpectralGeometry/AmmannBeenkerNaturalEdgeRealization.lean) — Complete zero test for bounded symmetric weighted Laplacian.
- [`naturalReadIncidentWeights_surjective`](../SpectralGeometry/AmmannBeenkerNaturalEdgeRealization.lean) — Any arbitrary forty-coordinate array is realized by a globally bounded symmetric function on actual edges.
- [`naturalRealizedAdjacency_zero_iff`](../SpectralGeometry/AmmannBeenkerNaturalEdgeRealization.lean) — The adjacency cancellation submodule is exactly the zero-coupling locus of concrete realized edge weights.
- [`naturalRealizedLaplacian_zero_iff`](../SpectralGeometry/AmmannBeenkerNaturalEdgeRealization.lean) — The Laplacian cancellation submodule is exactly the zero-coupling locus of concrete realized edge weights.
- [`naturalRemoteCombinedAdjacency_coupling_sq`](../SpectralGeometry/AmmannBeenkerNaturalJointCoupling.lean) — Explicit joint Gram formula for bounded onsite addition and symmetric weighted adjacency.
- [`naturalRemoteCombinedLaplacian_coupling_sq`](../SpectralGeometry/AmmannBeenkerNaturalJointCoupling.lean) — Explicit joint Gram formula for bounded onsite addition and symmetric weighted Laplacian.
- [`naturalRemoteJoint_bounds`](../SpectralGeometry/AmmannBeenkerNaturalJointCoupling.lean) — The largest Gram diagonal and Gram trace bound the exact squared coupling.
- [`naturalRemoteJoint_triangle`](../SpectralGeometry/AmmannBeenkerNaturalJointCoupling.lean) — Local diagonal standard-deviation and independent hopping budgets bound the exact coupling for either signed hopping convention.

The full development, including the exact residual table and its proofs, is preserved in the [detailed mathematical proof record](natural-exact-leakage-coupling-proof.md). The [candidate package](../palomar/natural-exact-leakage-coupling/) contains the independent statements, solution entry point, Comparator configuration and metadata. All 31 selected propositions passed independent Comparator verification using the Lean default, NanoDa and con-ron kernels.
