# Detailed proof record — thirteenth theorem

[← Main result](../README.md#113-exact-leakage-coupling-and-local-cancellation-on-an-infinite-ammannbeenker-graph)

This preserves the mathematical development authorized for consolidation. Section numbering is retained for reference to the original research chapter.

### 2.1. Current target theorem

**Consolidated target — B3.1.3: Exact characterization of leakage coupling.** The deterministic B3.1.2 result is consolidated in [§1.12](../README.md#112-quantitative-availability-of-protected-cells-on-an-infinite-ammannbeenker-graph); its [proof record](natural-quantitative-protected-cells.md) preserves the seven previous development steps.

**Scientific question.** Can we compute exactly how a bounded local or distributed perturbation couples a certified two-state cell to its orthogonal exterior, even when the perturbation acts on the active ring vertices? The eleventh and twelfth results avoid finite defects; here the goal is to characterize coupling when avoidance is not available. This provides the foundation for the prospective B3.1.5 finite-radius geometry-induced protection law.

**Provisional theorem — onsite coupling.** Use the actual infinite graph, unchanged bounded plateau, and a certified remote recurrent center j with two disjoint eight-vertex rings A_j and B_j. Let a_j,b_j denote the normalized compact modes (absolute amplitude 1/√8 on their respective rings); Π_j is their orthogonal-plane projection and Q_j = I−Π_j. For a bounded real function p on the vertices let P be multiplication by p, acting on both real and imaginary components. Prove the exact operator-norm identity

```math
\|Q_jP\Pi_j\|=\max\left\{\sqrt{\frac18\sum_{v\in A_j}(p(v)-\bar p_{A_j})^2},\sqrt{\frac18\sum_{v\in B_j}(p(v)-\bar p_{B_j})^2}\right\},\qquad
\bar p_S=\frac18\sum_{v\in S}p(v).
```

Characterize zero coupling if and only if p is constant separately on the two active rings, with no restriction outside them. The two constants may differ. Zero leakage does not imply unchanged ideal dynamics: the compressed operator can generate phase errors. No finite spatial support or spectral-gap assumption is required for this proposed identity.

**Provisional theorem — general local coupling and edges.** For a bounded real symmetric P, define r_A=Q_j P a_j and r_B=Q_j P b_j. Establish that the squared coupling norm is the largest eigenvalue of the positive semidefinite two-by-two Gram matrix of r_A,r_B, with the explicit candidate formula

```math
\varepsilon_j^2=\frac{\|r_A\|^2+\|r_B\|^2+
\sqrt{(\|r_A\|^2-\|r_B\|^2)^2+4\langle r_A,r_B\rangle^2}}{2}.
```

Derive residuals and necessary and sufficient zero-coupling constraints for concrete bounded symmetric edge perturbations, using actual adjacency and exterior cancellation. Specify whether each model changes adjacency hopping or weighted Laplacian terms (including diagonal changes); they are not interchangeable. Investigate sharp local estimates for simultaneous onsite and edge changes. Distinguish the generic rank-two algebra from the graph-specific constraints; do not infer a separate research-paper contribution from the generic identity alone.

**Dependencies and intended development.** Reuse the compact-mode normalization, translated ring geometry, actual family projections and complements, and theorem 10's leakage coupling. Planned checkpoints: (1) normalized support and projection action; (2) residuals and Gram formula for a bounded map; (3) onsite variance identity and iff characterization; (4) concrete edge residuals and cancellation conditions; (5) combined perturbation estimates and scope assessment. These are planned steps, not completed results. Preserve actual proof details in §2.2 as work progresses.

**Scientific context.** [Oktel (2021)](https://doi.org/10.1103/PhysRevB.104.014204) provides localized-state and perpendicular-space context for the octagonal vertex tight-binding model; [Koivusalo and Walton (2022)](https://doi.org/10.1090/tran/8633) provide background for cut-and-project recurrence. The generic projection and Gram calculations are supporting mathematics. The specific ring and edge constraints are intended to support the [subsequent B3.1.5 geometry-induced protection target](multi-qubit-roadmap.md#b315--geometry-induced-protection-under-quasiperiodic-perturbations), where the exact coupling may lead to a sharp spatial scaling law. A comprehensive novelty assessment remains open.

**Status:** designated by the author; mathematical derivations are recorded in §2.2. All five mathematical checkpoints (normalized ring basis and residual expansion, exact Gram norm and simultaneous residual-vanishing criterion, exact onsite variance and independent constancy criterion, concrete edge characterization and realization, and explicit joint coupling and estimates) have passed the full Lean proof check. Scientific scope assessment and the auxiliary single-edge and matched-family checks remain to be completed; the latter are recorded mathematically but are not yet separate Lean declarations. B3.1.5 and the other unresolved milestones are not designated for formalization in this cycle.

### 2.2. Intermediate steps

The following is the mathematical account of the designated target, with the five mathematical checkpoints formalized against the actual Lean definitions and verified by the full project build. The auxiliary examples in §2.2.5 remain mathematical checks rather than separate Lean declarations. None of the new statements has been independently compared. The cited existing declarations are already part of the verified library; they are dependencies, not certificates for these new conclusions.

#### 2.2.1. Normalized ring modes and the actual projection

Fix an admitted remote center with lattice lift t, physical norm greater than 4, and the certified recurrence condition on centralRecurrenceLifts. Index the two translated rings by i modulo eight, writing A_i and B_i for their vertices and s_i=(-1)^i. The modes a and b are the translated compact A and B states divided by the square root of eight. Each has value s_i/√8 on its own ring and zero elsewhere. Translation preserves distinctness, supports and the signs. The already verified inner-product identities give unit norms and mutual orthogonality.

The existing naturalRemoteProjection is defined in the dark/bright basis. Its two unit vectors are exactly (a+b)/√2 and (a−b)/√2. Expanding the rank-one terms and cancelling the cross terms therefore gives the same projection in the ring basis:

$
\Pi x=\langle a,x\rangle a+\langle b,x\rangle b,\qquad Qx=x-\Pi x.
$

This identification is necessary: the coupling must use the actual operator of theorem 10, not a separately postulated plane. Use translatedCompact_inner_products, translateFiniteState_apply_supported, translateFiniteState_nonzero, natural_patchTranslate_injective_on, naturalRemoteDarkBright_orthonormal, naturalRemoteProjection_apply and naturalProjectionComplement_apply. The coordinate sign claims follow from the eight terms of compactA and compactB and the translated finite-state formula. The finite-support inner-product lemma inner_eq_sum_of_finite_support supplies the finite sums below.

**Lean-verified checkpoint:** [`AmmannBeenkerNaturalRingProjection.lean`](../SpectralGeometry/AmmannBeenkerNaturalRingProjection.lean) reuses the already established `naturalExchangeUnitA` and introduces `naturalRemoteUnitB`. It proves `naturalRemoteUnitAB_orthonormal`, `naturalRemoteProjection_unitAB`, `naturalSingletonProjection_unitAB`, the two alternating ring-coordinate identities and the two off-ring vanishing identities. The recurrence condition is sufficient for the normalized coordinate and orthonormality results; the change of basis itself is algebraic. The complete project build and source-coverage and proof-hole audits have passed.

#### 2.2.2. Exact rank-two coupling for any bounded real map

Let P be a bounded real linear map (symmetry is not needed for this algebraic step), r_A=QPa, r_B=QPb, and U=‖r_A‖², V=‖r_B‖², W=⟨r_A,r_B⟩. For x in the full Hilbert space, QPΠx=⟨a,x⟩r_A+⟨b,x⟩r_B. Its squared norm is the quadratic form Uc²+2Wcd+Vd² with c=⟨a,x⟩, d=⟨b,x⟩. Orthogonal projection gives c²+d²≤‖x‖²; conversely every pair with c²+d²=1 is realized by the unit vector ca+db. Thus the full operator norm squared is the largest Rayleigh quotient of the two-by-two Gram matrix, not a finite-volume approximation.

Writing Δ=√((U−V)²+4W²), the two real roots of the characteristic polynomial are (U+V±Δ)/2. The matrix is positive semidefinite because its quadratic form is a squared norm. Alternatively, the upper Rayleigh bound follows directly from Cauchy–Schwarz applied to (U−V,2W) and (c²−d²,2cd); the latter has norm c²+d². The maximum is attained by a unit eigenvector (if Δ=0, every unit pair attains it). The zero-coupling case is included. Hence

$
\|QP\Pi\|^2=\frac{U+V+\sqrt{(U-V)^2+4W^2}}2.
$

In particular, coupling is zero exactly when both residuals vanish. If P is symmetric, invariance of the plane also implies reduction of its orthogonal complement. Use naturalLeakageCoupling_apply, the complement budget and norm estimates in AmmannBeenkerNaturalFamilyProjection, and naturalLeakageCoupling_zero_commute. A formal proof can use this elementary two-variable calculation, avoiding a new infinite-dimensional spectral theorem. The first algebraic reduction is implemented as `naturalRemoteLeakageCoupling_unitAB` in the same new module (Lean-verified); the exact norm calculation is implemented in [`AmmannBeenkerNaturalGramCoupling.lean`](../SpectralGeometry/AmmannBeenkerNaturalGramCoupling.lean), and has passed the full Lean proof check. The scalar lemma `naturalGramTop_quadratic_le` proves the upper bound by completing a square. The lemma `naturalGramTop_attained` exhibits the nonzero coefficient pair (W, λ−U) when λ−U is positive, or (1,0) otherwise. This handles all degenerate cases without dividing by a coefficient. The operator-norm argument `naturalRankTwo_norm_sq` uses Bessel's inequality and the attaining pair in the full Hilbert space. The specialization `naturalRemoteLeakageCoupling_gram` uses the actual projection and bounded leakage map, and `naturalRemoteLeakageCoupling_zero_iff` gives the simultaneous vanishing criterion. These declarations have passed the full Lean proof check, including the source-coverage and proof-hole audits. The proof holds for arbitrary bounded real linear maps; symmetry is needed only for the subsequent dynamical interpretation.

#### 2.2.3. Onsite variance and exact zero-coupling criterion

For a bounded real multiplication function p, define the ring averages μ_A and μ_B. Because the supports are disjoint, the cross inner products of a with Pb and b with Pa vanish. The diagonal inner products are μ_A and μ_B since each nonzero amplitude has squared magnitude 1/8. Consequently r_A=(p−μ_A)a and r_B=(p−μ_B)b, with disjoint supports. Their Gram cross term is zero and their squared norms are exactly the population variances of the eight values on their respective rings. The rank-two formula gives the proposed maximum-standard-deviation identity, including both zero variances.

Each variance is a sum of nonnegative squares. It is zero exactly when every value on its ring equals that ring's average. Thus zero coupling is equivalent to independent constancy on the two rings, not global constancy or finite support. The compressed perturbation is diagonal in the ring basis with entries μ_A and μ_B. The two entries can differ, producing an internal relative-phase error despite zero exterior-plane leakage. This uses the same normalized amplitudes and finite-support inner-product identity as step 1. The calculation itself does not require a spectral gap. The Lean implementation in [`AmmannBeenkerNaturalOnsiteCoupling.lean`](../SpectralGeometry/AmmannBeenkerNaturalOnsiteCoupling.lean) has passed the full Lean proof check, including the source-coverage and proof-hole audits. It constructs `naturalOnsiteMultiplier` by scaling the existing full-space diagonal contraction using any strictly positive bound M on |p| (including the identically zero function); it proves its pointwise action and real symmetry. The finite-ring inner product reduction uses injectivity and the verified finite-support lemma. The verified declarations `naturalRemoteOnsite_residual_apply` and `naturalRemoteOnsite_residual_gram` give the coordinate residuals and their orthogonal Gram entries; `naturalRemoteBoundedOnsite_coupling` and `naturalRemoteBoundedOnsite_zero_iff` specialize the exact norm and independent constancy statements to the concrete bounded multiplier. The general versions assume the coordinate action of an arbitrary bounded map, so equivalent realizations are covered.

#### 2.2.4. Concrete nearest-neighbor geometry and signed edge residuals

The following specialization uses signed real changes of weights on actual graph edges, with a uniform bound, and an optional bounded onsite term p. A positive hopping coefficient means an addition to adjacency, while a positive Laplacian coefficient means an addition to the weighted difference operator. These are distinct models.

The actual central lifts have first ring e_i, the eight signed coordinate unit vectors in cyclic physical order, and second ring e_i+e_{i+1}, indices modulo eight. Let O be the center, and let X_i be the vertex with lift e_i+e_{i+1}+e_{i+2}, translated by t. These eight lifts are distinct from each other and the seventeen-site patch. Before translation their internal coordinates have absolute coordinate values of either 1−α in both coordinates, or 0 and 2α−1, where α=√2/2. Both types satisfy all four strict octagonal window inequalities (1/2<α<1 suffices). X_i is adjacent to B_i and B_{i+1} by a signed coordinate unit step. The two exterior neighbors X_{i−1}, X_i exhaust the exterior neighbors of B_i by secondRing_outside_neighbor_count. The complete first-ring adjacency is already given by adjacent_firstRing_iff, and secondRing_inside_neighbors gives the inner neighbors of B_i. All these vertices and steps are preserved under the certified translation, using central_recurrence_neighbors_exact.

Therefore the edges incident to either active ring are precisely the following 40 distinct edges (eight of each type):

| Edge | Signed change |
| --- | --- |
| O — A_i | u_i |
| A_i — B_i | v_i |
| A_{i+1} — B_i | w_i |
| B_i — X_i | x_i |
| B_{i+1} — X_i | y_i |

Other edges cannot act on either input mode; their coefficients are unrestricted subject to boundedness. The 25 vertices O, A_i, B_i, X_i are the support needed for the residual calculation. They are not an artificial finite graph or an invariant exterior truncation.

For clarity combine the two models by writing h=+1 for adjacency hopping and h=−1 for the weighted Laplacian. Write k_A(i), k_B(i) for the actual diagonal additions on the active rings. In the adjacency model these are p(A_i), p(B_i). In the Laplacian model they include the incident signed weight sums:

$
\begin{aligned}
k_A(i)&=p(A_i)+u_i+v_i+w_{i-1},\\
k_B(i)&=p(B_i)+v_i+w_i+x_i+y_{i-1}.
\end{aligned}
$

These signs follow from the Laplacian term q_{vw}(f(v)−f(w)), rather than from a hopping term q_{vw}f(w). The coefficients here are the actual added operator weights, not changes divided by the baseline weight 1/16. If a model uses that factor, include it in the coefficients.

Define d_i=v_i−w_i, e'_i=v_i−w_{i-1}, their common mean m=(Σ_i d_i)/8=(Σ_i e'_i)/8, z=Σ_i s_i u_i, and f_i=x_i−y_i. Let A'_i=k_A(i)−mean(k_A) and B'_i=k_B(i)−mean(k_B), and let D_i=d_i−m, E_i=e'_i−m. Directly multiplying the two alternating modes by P and subtracting the orthogonal projection gives:

| Vertex | √8 r_A | √8 r_B |
| --- | --- | --- |
| O | h z | 0 |
| A_i | s_i A'_i | h s_i E_i |
| B_i | h s_i D_i | s_i B'_i |
| X_i | 0 | h s_i f_i |
| All other vertices | 0 | 0 |

For example, the B_i coordinate of Pa is h s_i(v_i−w_i)/√8 because the adjacent first-ring signs are opposite; projecting onto b removes precisely the mean m. The X_i coordinate of Pb has the analogous exterior cancellation. The center coordinate of Pa is the signed sum z. This verifies why cancellation at exterior neighbors is an essential part of the characterization.

The geometric part is implemented and Lean-verified in [`AmmannBeenkerNaturalRingNeighborhood.lean`](../SpectralGeometry/AmmannBeenkerNaturalRingNeighborhood.lean). The full project build, source-coverage audit and proof-hole audit have passed. It explicitly enumerates the eight exterior lifts, proves admission, injectivity, and exterior location, and identifies the two exterior neighbors using the existing certified count. The declarations `naturalRemoteFirstRing_neighbors` and `naturalRemoteSecondRing_neighbors` state the complete translated neighbor lists; the 25-vertex cardinality and injectivity of translation on this finite neighborhood are also implemented. The bounded weighted-edge construction is implemented and Lean-verified in [`AmmannBeenkerNaturalWeightedEdges.lean`](../SpectralGeometry/AmmannBeenkerNaturalWeightedEdges.lean). The full project build, source-coverage audit and proof-hole audit have passed. For each of the eight involutive matching colors the multiplier is q(v,mate(v)) on an actual edge and zero at a missing partner. Composing with the isometric reindexing gives hopping; composing with the matching difference gives the weighted Laplacian. The resulting signed real operators `naturalWeightedAdjacency` and `naturalWeightedLaplacian` have their exact neighbor-sum coordinate actions, operator-norm bounds 8M and 16M, and symmetry under endpoint equality of weights established. No summability over edges is assumed, and the bound on q is needed only for actual adjacent vertices. The support-agreement lemmas show that the full-space action depends only on the incident edge coefficients of the supported state. The exact incident-edge enumeration and finite scalar residual evaluation are implemented and Lean-verified in [`AmmannBeenkerNaturalEdgeResiduals.lean`](../SpectralGeometry/AmmannBeenkerNaturalEdgeResiduals.lean). The full project build, source-coverage audit and proof-hole audit have passed. The incident list orients each first-ring edge from A and each exterior second-ring edge from B, obtaining 24+16=40 without double counting; coverage, local translation and absence of reversed duplicates are included. For an input ring R write s_R(w) for its unnormalized alternating amplitude and F_R(w)=k(w)s_R(w)+h Σ_{z∼w}q(w,z)s_R(z). Define the signed response average m_S(F_R)=Σ_i s_i F_R(S_i)/8 for S=A,B. The scalar residual is G_R(w)=F_R(w)−m_A(F_R)s_A(w)−m_B(F_R)s_B(w); `naturalRemoteWeighted_residual_apply` identifies it with √8 times the actual residual on every graph vertex. The verified declarations `naturalRemoteWeighted_coupling_zero_iff` and `naturalRemoteWeighted_coupling_sq` reduce the zero-coupling test and all three Gram entries exactly to the certified 25-vertex neighborhood, with no truncation of the operator. Coordinate laws are included for both weighted-edge conventions, with or without onsite additions. The identification of the closed five-family expressions with the actual graph response is implemented and Lean-verified in [`AmmannBeenkerNaturalEdgeTable.lean`](../SpectralGeometry/AmmannBeenkerNaturalEdgeTable.lean). The full project build, source-coverage audit and proof-hole audit have passed. It proves all relevant ring-neighbor membership equivalences, converts neighbor sums to sums over ring indices, extracts the actual five families of signed weights, and computes the two projected scalar response columns at the center, both rings and the exterior sites. The verified declarations `naturalRingResidual_table` and `naturalRemoteWeighted_cancellation_iff` identify the table and its independent constraints with the full-space coupling, including the pure adjacency specialization. The effective weighted degree identities and realization of arbitrary local coefficient arrays are implemented and Lean-verified in [`AmmannBeenkerNaturalEdgeRealization.lean`](../SpectralGeometry/AmmannBeenkerNaturalEdgeRealization.lean). The full project build, source-coverage audit and proof-hole audit have passed. The verified declarations `naturalWeightedDegree_ringA` and `naturalWeightedDegree_ringB` evaluate the signed degree on the two rings, and `naturalRemotePureLaplacian_cancellation_iff` specializes the actual full-space criterion. The five-family edge indexing is proved adjacent, injective and free of reversed duplicates. The extension `naturalRealizedEdgeWeights` sums each coefficient against the indicator of its unordered edge, so it is symmetric and zero away from the listed edges; its positive global bound is one plus the sum of absolute coefficients. The readback theorem recovers the complete arbitrary array, and the verified declarations `naturalRealizedAdjacency_zero_iff` and `naturalRealizedLaplacian_zero_iff` identify the two local cancellation subspaces with the arrays giving zero coupling for their concrete full-space realizations. The explicit joint Gram entries and combined estimates are Lean-verified in the module described in §2.2.5.

#### 2.2.5. Exact joint coupling, zero constraints and scope

With the preceding notation, the exact Gram entries are

$
\begin{aligned}
8U&=\sum_i(A'_i)^2+\sum_i D_i^2+z^2,\\
8V&=\sum_i(B'_i)^2+\sum_i E_i^2+\sum_i f_i^2,\\
8W&=h\sum_i(A'_iE_i+D_iB'_i).
\end{aligned}
$

Substitution in the rank-two formula yields the exact coupling for simultaneous onsite and nearest-neighbor changes. In particular it includes constructive or destructive interference in the off-diagonal Gram entry. The on-ring diagonal deviations and the cross-ring/exterior deviations of each individual residual have disjoint support, so they cannot cancel within that residual. Writing g_A²=(ΣD_i²+z²)/8 and g_B²=(ΣE_i²+Σf_i²)/8, we get U=var(k_A)+g_A², V=var(k_B)+g_B². The exact formula implies

$
\max(U,V)\leq\varepsilon^2\leq U+V,\qquad
\varepsilon\leq\max(\sqrt{\operatorname{var}(k_A)},\sqrt{\operatorname{var}(k_B)})+\max(g_A,g_B).
$

The first lower bound is attained when W=0, as in pure hopping; the trace upper bound is attained when the two residuals are linearly dependent (including the case that one is zero). The last inequality follows by splitting the coupling into its diagonal and hopping parts; no claim is made that this triangle estimate is optimal for every prescribed local budget. The joint calculation is implemented and Lean-verified in [`AmmannBeenkerNaturalJointCoupling.lean`](../SpectralGeometry/AmmannBeenkerNaturalJointCoupling.lean). The full project build, source-coverage audit and proof-hole audit have passed. The verified declarations `naturalRemoteNeighborhood_sum` and `naturalRemoteJoint_gram_entries` decompose the actual neighborhood into its four disjoint groups and compute the three Gram entries using the verified residual table. The two concrete operator conventions with bounded onsite additions are included as specializations of `naturalRemoteJoint_coupling_sq`. The diagonal and trace inequalities and their scalar Gram equality criteria follow from the positive Gram determinant. The exact pure hopping budget and the additive split of the leakage map give `naturalRemoteJoint_triangle` for a bounded effective diagonal. The exact Gram expression is preferable whenever the local data are known.

All the residuals vanish exactly if k_A and k_B are separately constant, z=0, D_i=E_i=0 for all i, and x_i=y_i for all i. The equations D_i=E_i=0 say v_i−w_i=v_i−w_{i−1}=m. Subtraction makes all w_i equal around the cyclic ring, and then all v_i equal. Conversely these constants make D_i=E_i=0. Thus the exact constraints for the actual geometry are:

- The two internal edge families have separately constant weights (not necessarily equal).
- The eight center-edge changes have vanishing alternating sum.
- At each X_i the two incident changes from the active second ring agree; their common value may depend on i.
- The effective onsite additions k_A and k_B are separately constant, with the appropriate definition for each model.

In pure adjacency hopping the last condition holds automatically. Among the 40 incident signed coefficients the zero-coupling subspace then has dimension 7+2+8=17: seven center degrees of freedom, two internal constants and eight exterior pair values. In a pure weighted Laplacian, the first-ring diagonal condition forces u_i to be constant, and the second-ring diagonal condition forces x_i+x_{i−1} constant after setting y_i=x_i. On the even cycle this means x_i=x_{i−2}, allowing two alternating exterior values. The pure-Laplacian zero-coupling subspace consequently has dimension 1+2+2=5. The alternating center condition is automatic in this case. These dimensions count only the 40 incident edges, with no restrictions on other edges. The algebraic classification is implemented and Lean-verified in [`AmmannBeenkerNaturalEdgeCancellationAlgebra.lean`](../SpectralGeometry/AmmannBeenkerNaturalEdgeCancellationAlgebra.lean). The full project build, source-coverage audit and proof-hole audit have passed. The type `NaturalIncidentWeights` indexes the five families by Fin 5 and their eight entries by Fin 8. The verified declarations `naturalEdgeTableZero_iff`, `naturalPureAdjacencyTableZero_iff` and `naturalPureLaplacianTableZero_iff` characterize exactly the zeros of the scalar residual table. The pure-model constraint subspaces are defined explicitly, and `naturalAdjacencyCancellationEquiv` and `naturalLaplacianCancellationEquiv` give linear equivalences to real coordinate spaces of dimensions 17 and 5, respectively. Their inverse maps read the independent weights from the constrained array. The finrank statements follow from these equivalences rather than a numerical matrix rank. The table is now identified with the actual weighted graph residuals by the verified declarations in `AmmannBeenkerNaturalEdgeTable.lean`. The pure adjacency criterion is also Lean-verified. The pure Laplacian specialization and the realization of arbitrary local coefficient arrays by globally bounded symmetric edge weights are Lean-verified in the realization module above. Together with the already verified linear equivalences, these identify the dimensions as those of realizable local coefficient spaces, not of the unrestricted infinite set of edge functions.

For simultaneous onsite and edge changes, diagonal compensation by onsite terms can restore the two diagonal constancy conditions in the Laplacian case, but cannot repair a nonzero center or exterior cancellation residual or nonconstant cross-ring differences. As a local check, a single nonzero center edge of weight q has coupling |q|/√8 in pure hopping; in the pure Laplacian its squared coupling is (7/64+1/8)q²=15q²/64. This follows from the one nonzero diagonal entry and the center residual, with r_B=0. An equal-weight matched family on the eight A_i—B_i edges has zero coupling in either model, consistent with the previously proved coordinated controls.

**Dynamical scope and scientific assessment.** For the bounded real symmetric class under the hypotheses of theorem 10, the computed coupling can be inserted directly into its finite-protocol sine-squared bound on the first-quarter interval. No collective gap or extra well is used. Zero coupling is not equality of the perturbed and ideal trajectories unless the compressed action is also appropriate. The Gram and onsite calculations are general Hilbert-space facts; the graph-dependent result is the complete local weighted-edge characterization and the different admissible cancellation spaces for the hopping and Laplacian conventions. Broader finite-range interactions not restricted to actual nearest-neighbor graph edges are covered by the abstract residual formula but not by this 40-edge classification. The prospective internal-space perturbation law in B3.1.5 is deliberately not developed in this cycle. The literature already identified in §2.1 provides context, but no priority or novelty claim follows from these calculations.

**Verification status:** Mathematical derivations recorded for all five planned checkpoints; the normalized ring basis and residual expansion are Lean-verified by the full project build. All 31 selected propositions in the candidate package have passed independent Comparator verification using the Lean default, NanoDa and con-ron kernels. The exact Gram norm and zero-coupling criterion are also Lean-verified by the full project build. The onsite variance and zero-coupling characterization are also Lean-verified by the full project build. The exterior neighborhood enumeration, 25-vertex cardinality and full translated neighbor lists are Lean-verified by the full project build. The full-space weighted-edge operators, action, norm bounds, symmetry and support agreement are Lean-verified by the full project build. The exact incident-edge count, finite scalar residual identities, finite Gram formula and necessary-and-sufficient finite zero test are Lean-verified by the full project build. The independent cancellation constraints and linear dimension calculations (17 and 5 out of 40) for the five-family residual table are Lean-verified by the full project build. The identification of the table with the actual graph response and the corresponding full-space cancellation criterion, including pure adjacency, are Lean-verified by the full project build. The pure Laplacian specialization and arbitrary local coefficient realization are Lean-verified by the full project build. The explicit joint Gram formula and combined estimates are Lean-verified by the full project build. The remaining scope assessment and the auxiliary single-edge and matched-family checks are recorded mathematically; the latter are not yet separate Lean declarations.
