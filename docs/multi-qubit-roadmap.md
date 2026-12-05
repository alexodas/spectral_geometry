### 5.2. Track B — Localized modes and coherent control

[↑ Back to table of contents](../README.md#table-of-contents) · [Chapter 5](research-roadmap.md#5-research-roadmap-and-open-questions)

**Status: active; preferred sequence B10 → B1 → B11 → B12 → B13 → B14, with B2–B5 complementary and B6–B9 deferred.** Can one connected infinite Ammann–Beenker graph support a scalable register of independently preparable localized qubits and, eventually, selectively entangling gates? The preferred architecture retains the unchanged bounded plateau and its central isolated double eigenvalue. The ninth theorem established the direct-sum single-particle planes; the [fourteenth theorem](../README.md#114-exact-two-qubit-product-state-preparation-without-leakage-on-an-infinite-ammannbeenker-graph) constructs an actual noninteracting two-excitation tensor register with one excitation per cell. The [fifteenth theorem](../README.md#115-exact-product-state-preparation-of-arbitrarily-large-finite-quantum-registers-on-an-infinite-ammannbeenker-graph) proves the arbitrary finite register with exact product preparation. Start with remote cells and consider the central cell separately. Do not add remote static wells unless a necessary objective fails on the natural architecture.

The deterministic part of B3.1.2 is consolidated in [§1.12](../README.md#112-quantitative-availability-of-protected-cells-on-an-infinite-ammannbeenker-graph). The statistical extension remains unresolved. The local leakage characterization is consolidated in [§1.13](../README.md#113-exact-leakage-coupling-and-local-cancellation-on-an-infinite-ammannbeenker-graph). The remote finite-register result is consolidated in Chapter 1. B10.4 is optional; the next research target awaits author designation. B3.1.5 remains a prospective geometry-induced protection theorem; protection and spectral refinements remain open. B4 is secondary and B5 an alternative architecture decision. The [tenth result](natural-optimal-leakage-palomar.md) is formally proved and independently compared but not registered in the Palomar Registry. Scientific assessment belongs to [C3](research-roadmap.md#c3--independent-verification-and-scientific-assessment).

**Priority program — Tensor-product registers, collective spectral environment and interacting cells**

The remote-register objective of B10 is complete; preferably investigate B1 before B11, subject to author designation. B12 follows if its assumptions admit a meaningful physical interpretation; B13 and B14 are subsequent objectives. This is a preferred research order, not a chain of mathematical prerequisites. B10 and the geometry-based gates in B11–B12 do not require a positive collective gap. B1 could provide an additional protection mechanism or rule out a proposed one, and could suggest useful mediated interactions. If spectral isolation is absent, remains inconclusive, or takes disproportionate effort, document the acquired results and proceed to B11, returning to B1 as appropriate. Reassess targets with the author as research progresses. Remaining milestones are prospective and await author designation. Each stage should have a standalone mathematical statement and a compact verification package. Do not prescribe future theorem numbers or assume every milestone merits a separate registry entry.

#### B10 — Tensor-product quantum registers

**First priority.** The [ninth result](../README.md#19-exact-simultaneous-leakage-free-preparation-of-localized-states) proves independent reducing-plane dynamics in a single-particle direct sum. The [fourteenth result](../README.md#114-exact-two-qubit-product-state-preparation-without-leakage-on-an-infinite-ammannbeenker-graph) proves that lift for two excitations. The [fifteenth theorem](../README.md#115-exact-product-state-preparation-of-arbitrarily-large-finite-quantum-registers-on-an-infinite-ammannbeenker-graph) establishes that extension. Optional central-cell inclusion remains open; comparison of resource requirements with periodic and disconnected architectures belongs to [C3](research-roadmap.md#c3--independent-verification-and-scientific-assessment). A standard many-particle lifting is not itself a novelty claim; the model-specific consequence is the availability of arbitrarily many independently preparable, compact encoded systems in one connected graph.

##### B10.4 — Optional central-cell inclusion

- [ ] Investigate adding the original isolated central doublet to the N remote cells, yielding N+1 encoded qubits and dimension 2^(N+1). Verify that central and remote controls mutually preserve the relevant planes, and justify an explicit joint schedule (sequential scheduling suffices unless simultaneity is claimed). The known remote controls preserve the central crossing, but that alone does not establish a combined preparation theorem. Do not delay the remote-only result for this optional extension.

#### B1 — Collective spectral environment

**Renewed priority after B10, preferably before B11.** The same two natural energies have infinite multiplicity. Individual selected-cell residual gaps are ruled out. For isolation of either full eigenspace at its own energy, the other known eigenvalue gives an upper bound of 1/16 on a possible gap. This does not impose that upper bound on the distance from the *union* of the two eigenvalues to the remaining spectrum. No positive collective gap has been proved. The exact internal splitting 1/16 is already established and is not a spectral gap. Exact local reducing planes already give ideal invariance without an individual gap.

A promising methodological lead is Hege, Moscolari and Teufel, [Finding spectral gaps in quasicrystals (2022)](https://arxiv.org/abs/2205.10622) ([Phys. Rev. B 106, 155140](https://doi.org/10.1103/PhysRevB.106.155140)), which certifies gaps for a Hofstadter Hamiltonian on the Ammann–Beenker tiling, and their [Computing the spectrum and pseudospectrum of infinite-volume operators from local patches (2024, revised 2025)](https://arxiv.org/abs/2403.19055), especially the finite-patch inclusion and spectral-exclusion bounds in Sections 4–5 and the normal-operator algorithm in Section 7. These works motivate a rigorous approach to the project's bounded, nonmagnetic, one-particle Laplacian. Their computed gaps are not results about our Hamiltonian. Spectral approximation with certified error does not by itself decide whether a prescribed spectral point is isolated, and finite local complexity alone does not resolve general many-body spectral-gap undecidability.

- [ ] **B1.1 — Applicability and operator conventions.** Check the hypotheses of the finite-patch theory on the actual projected vertex set: uniform separation, quantitative local counting, finite interaction range, boundedness and self-adjointness, finite local complexity of the weighted operator, and effective access to its local patterns. Start with the uniform positive graph Laplacian L with weight 1/16 and the bulk H_bulk = C I + L. The diagonal is degree/16 + C, not a constant even on the plateau. Keep the pure adjacency, magnetic and topological models distinct. Use existing recurrence, window, degree and matching certificates where applicable; prove the missing hypotheses, including any needed C2 refinements. Study the full canonical H_C and its finite-rank central defect separately.
- [ ] **B1.2 — Certified local pattern atlas.** For a chosen patch radius and boundary collar, use the physical-distance bound and bounded internal window differences to enumerate a finite set of possible integer displacements. Partition the admissible center window by translated window boundaries, and certify every realized membership pattern and the complete neighbor data needed for diagonal degrees and boundary hopping. Determine how to handle boundary strata and excluded lifts using the exact window inequalities and boundary-avoidance results. Existing finite-pattern recurrence proves repetition of an admitted pattern, not completeness of an arbitrary-radius atlas. Investigate inflation, Ammann lines and symmetry reduction for efficiency, with exact justification; do not infer an exhaustive atlas from a single large numerical patch.
- [ ] **B1.3 — Spectral inclusion and exclusion certificates.** Adapt the finite-patch estimates to the exact operator normalization. Use local residuals for inclusion and certified lower singular-value or coercivity bounds, with boundary terms and justified invertibility, for exclusion. A finite Dirichlet matrix by itself is not a spectral certificate for the infinite graph. First explore tractable radii and energy windows numerically; then convert promising results to exact or interval-arithmetic certificates with rigorous rounding and truncation margins, and verify the sufficient inequalities in Lean. Aim for two-sided spectral enclosures with explicit error and reproducible finite data; do not assume that the full general algorithm must be formalized before a useful special-case certificate is possible. The known enclosure [C,C+1] is not evidence that the spectrum fills that interval.
- [ ] **B1.4 — Isolation of the remote energies.** Determine whether E_A = C+3/16 and E_B = C+1/4 are isolated eigenvalues of infinite multiplicity, one-sided accumulation points or embedded in other spectral components. Search separately below, between and above these energies, and distinguish separation of either full eigenspace from separation of the two-energy cluster. A certificate for a closed interval strictly away from an eigenvalue does not exclude spectral points arbitrarily close to it. For a stronger isolation certificate, investigate a direct full-space inequality (H_bulk−E I)^4 ≥ g²(H_bulk−E I)^2 for g>0: by spectral calculus this would exclude 0<|s−E|<g for spectral values s. For the two-energy cluster, investigate the analogous inequality for p(H_bulk) with p(t)=(t−E_A)(t−E_B), translating any resulting polynomial bound into energy distances on the known bounded spectral enclosure. The polynomial operators have finite range, but their exact kernels can make ordinary strict-margin tests insufficient; establish the required coercivity, positivity or analytic factorization rigorously. Conversely, to show non-isolation seek verified spectral values approaching E from outside the target set, or normalized approximate modes in the complement of the full target eigenspace(s) with residual tending to zero. A sequence of copies of the already known compact modes is not such a certificate. Permit rigorous one-sided gaps or partial interval exclusions as useful results even if isolation is unresolved.
- [ ] **B1.5 — Transfer to the canonical plateau with its central defect.** Verify the exact finite support of H_C−H_bulk and establish the appropriate essential-spectrum invariance. A compact perturbation may add discrete eigenvalues inside a bulk gap, so do not simply transfer every bulk gap to H_C. In a certified bulk resolvent interval, investigate finite-dimensional defect compression, a Green-matrix or Schur-complement argument (using A1/C1 interfaces only where appropriate), and validated exclusion of defect eigenvalues. At the target energies, where the bulk resolvent is singular, use the corresponding reducing spaces and a separate argument for isolation or non-isolation. Distinguish the full remote-energy eigenspaces from the span of selected cells; a collective gap cannot by itself suppress resonant mixing among cells of the same energy.
- [ ] **B1.6 — Consequences for two-particle dynamics and gates.** After B10, investigate the spectrum of the noninteracting two-particle sum, in the appropriate exchange sector when particles are identical. In the distinguishable model, justify the spectral sum rule and account for all sums involving target and exterior energies; the logical energies are 2E_A, E_A+E_B and 2E_B. A one-particle gap need not give a two-particle gap, because different energies can sum to the same value. Exact exchange/occupation restrictions and unwanted equal-energy states must also be considered. If a positive separation is available on an appropriate invariant complement, determine its scope, whether controls preserve it, and whether it can bound leakage or support a physically motivated mediated interaction, a controlled effective Hamiltonian, or a virtual-transition gate. Prove any perturbative remainder, time-dependent estimate and logical phase/fidelity claim; do not assume that small coupling or a large gap alone proves a useful entangling gate. Compare these possibilities with the gap-free exact and approximate routes in B11 and B12.

The intended output is model-specific, rigorously justified spectral information, not a predetermined positive-gap theorem. A proof of non-isolation or an obstruction to protection can be equally useful for choosing the interaction architecture. Keep the investigation proportionate and do not make B11 dependent on resolving every spectral question.

#### B11 — Exact geometry-induced entanglement

**Next entanglement objective after B10 and, preferably, an initial B1 investigation.** No positive gap is required for the exact geometrically invariant interaction. Work initially with just two remote cells, one excitation per cell. The noninteracting lifted dynamics cannot generate entanglement from a product state. Add a specified bounded self-adjoint two-particle interaction W to the full infinite-graph Hamiltonian; the plateau and original hopping remain unchanged. The aim is to preserve the encoded space while creating a genuinely nonlocal logical operation. If B1 yields useful spectral certificates, examine gap-assisted or mediated alternatives as well; do not require a gap for the parity and degree constructions.

**Initial scientific objective — Phase-controlled entanglement with fixed occupation probabilities.** Start from two certified disjoint remote cells of the fifteenth theorem, with one particle per cell, and prepare the balanced product state (A_1+B_1)⊗(A_2+B_2)/2 using the established controls. Seek a simple, preferably spatially selective interaction pulse on the full two-particle Hilbert space, with the original plateau and graph retained. During the entire pulse require unit norm, exact membership in the four-dimensional encoded space (including one particle per cell) and each of the four logical measurement probabilities AA, AB, BA and BB equal to 1/4. The intended endpoint is a pure encoded state with any prescribed concurrence c in [0,1], controlled by pulse duration or strength. In particular c=1 gives a maximally entangled pair. It is not necessary to control arbitrary four-component probability distributions, prepare every pure two-qubit state, or change only one individual phase: the invariant nonlocal combination of the four phases suffices. For identical particles formulate the objective using the two cell-labelled logical factors in the appropriate exchange sector, not particle-label entanglement due to symmetrization alone.

- [ ] Determine physically motivated sufficient conditions for such an interaction, without choosing a particular particle species or experimental platform at the outset. Compare contact, finite-range density-density, distance-dependent and mediated interactions, and spatial profiles respecting the two ring geometries. Prefer few independent controls, finite or selective spatial support and an explicit resource/range estimate when attainable. A potential or hopping change in the noninteracting one-particle Hamiltonian alone still gives a sum of independent generators; a genuine two-body term or justified effective mechanism is required. Distinguish sufficient conditions in an ideal Hamiltonian from their microscopic derivation and experimental feasibility.
- [ ] For an exactly diagonal invariant encoded interaction with block energies w_AA, w_AB, w_BA, w_BB, establish the full-space pulse evolution, including the additive free energies and any local phases. The candidate concurrence for the balanced input is |sin(ΔT/2)|, where Δ = w_AA + w_BB − w_AB − w_BA and ℏ = 1. For Δ ≠ 0, investigate the explicit choice T = 2 arcsin(c)/|Δ|, yielding any c in [0,1] with fixed logical probabilities. Verify switching, full-space normalization, reducing-space invariance and occupation, and the same logical conclusions for homogeneous identical bosons and fermions when the interaction is exchange symmetric.
- [ ] Study the actual geometry of pairs of certified cells and the range and uniformity of candidate interactions; close spacing is not established by the arbitrary-separation existence theorem. Compare logical phase generation with exterior coupling, using the exact within-block residual where applicable. If exact all-time preservation is physically restrictive, retain it as the ideal objective and assess the separate approximate route in B12 (including logical probability deviations, leakage and entanglement fidelity), or an endpoint-return protocol only after author agreement on a material change in scope.

The initial objective is a prospective roadmap refinement, not a designated target theorem or a claim that the required interaction has been constructed. Assess literature, physical assumptions and graph-specific mathematical distinctiveness under C3 and §6.5 before designation.

##### B11.1 — Interaction classification and obstructions

- [ ] If full local gate control is needed, prove arbitrary single-qubit unitaries using the restricted generators or an explicit Euler construction; the fourteenth theorem establishes product-state preparation, not arbitrary logical unitaries.

- [ ] For a real diagonal position interaction W(v,w), derive the exact compression and residual on the four normalized products A_1A_2, A_1B_2, B_1A_2, B_1B_2. Each has 64 equal-modulus entries on a disjoint support block. The candidate exact coupling is the maximum of the four within-block standard deviations. Exact invariance should be equivalent to W being constant separately on the four blocks. For identical particles use the exchange-symmetric interaction and the corresponding two-cell encoded sector.
- [ ] Write the four block constants w_AA, w_AB, w_BA, w_BB. For diagonal encoded evolution the nonlocal phase rate is determined by Δ = w_AA + w_BB − w_AB − w_BA. Establish the criterion Δ ≠ 0 for an entangling evolution at suitable times, the locally equivalent controlled-phase gate at |Δ|T = π (units ℏ = 1), and an explicit maximally entangled output from balanced product inputs. Separate all-time invariance from possible endpoint-only leakage cancellation.
- [ ] Test ordinary contact, nearest-neighbor and strictly monotone radial interactions. Contact is zero on disjoint supports; a nonzero constant on a 64-pair block would require complete cross adjacency for a first-neighbor interaction, conflicting with the existing degree and internal-neighbor constraints. Prove the obstruction with precise assumptions, and do not generalize it to mediated or non-diagonal interactions. For monotone radial interactions justify nonconstant pair distances. Investigate minimum interaction range for nontrivial exact block constants.

- [ ] Strengthen the radial obstruction to non-strictly monotone functions of physical pair distance, including plateaus and monotone cutoffs. Candidate geometric lemma: for two translated certified cells with center distance d > 2 in unit-edge coordinates, the closed interval from the smallest to the largest pair distance in each of AA, AB, BA and BB contains d. To prove this, use antipodal symmetry and the fact that the support function of an eight-point regular ring of radius r is at least r cos(π/8) in every direction. For radii r,s in {1, sqrt(2+sqrt(2))}, choose opposite extreme projections so that the offset difference has longitudinal component at most −(r+s)cos(π/8) and norm at most r+s; the squared-distance comparison follows from d > (r+s)/(2 cos(π/8)), whose largest threshold is 2. The antipodal pair gives a distance at least d. Verify these statements for the actual projected rings and certified cells rather than treating this sketch as a proved result. If exact block invariance forces a monotone radial function to be constant on each of the four distance intervals, their common point forces the four constants to coincide and Δ=0. This would rule out a nontrivial entangling pulse of this specific diagonal, distance-only, all-time-invariant kind, not all radial interactions or approximate, mediated, non-diagonal or endpoint-return protocols.

- [ ] **Candidate quantitative monotone obstruction.** Under the same center-distance hypothesis d>2, partition the 64 pairs in each support block into eight orbits of simultaneous octagonal rotation (eight pairs per orbit). The offset differences rotate together and have norm at most 2r_B; in each orbit at least one pair distance is at most d by the projection estimate above, while at least four are at least d by antipodal symmetry. Zero offset differences cause no difficulty. Verify the orbit argument for the actual rings. For a monotone radial interaction, each block therefore has at least 1/8 of its values on each side of the common reference w(d), with at least 1/2 on one side. Using the block mean m and standard deviation σ, a one-sided fraction p of values on the opposite side of the reference from m implies |m−w(d)|≤sqrt((1−p)/p)σ. For a nondecreasing or nonincreasing profile, use the resulting directional bounds (1 and sqrt(7)) and the two positive and two negative terms of Δ_mean=m_AA+m_BB−m_AB−m_BA to investigate |Δ_mean|≤2(1+sqrt(7)) max σ, and the balanced-input residual bound |Δ_mean|≤8 ||(I−P)W ψ_bal||. These would be quantitative obstructions to simultaneously large compressed entangling strength and small instantaneous exterior coupling; they are not lower bounds on actual leakage probability at a gate endpoint, and do not rule out gap-assisted, weak, time-dependent or refocusing protocols.

##### B11.2 — Parity and degree as logical observables

- [ ] Define the parent-lattice parity S(v) = (−1)^(n_0+n_1+n_2+n_3) for the actual lift n of a vertex. Verify that every edge reverses parity and that each eight-site ring has constant parity, with opposite parities on A and B. On the local encoded space S is a signed logical Z, with the sign determined by the center. This parity is not the alternating sign of the compact mode amplitudes.
- [ ] For W = J S ⊗ S, J ≠ 0, prove bounded self-adjointness, exact encoded invariance, zero leakage throughout the gate, and maximal entanglement at T = π/(4|J|) up to local phases. Account for the known free evolution and arbitrary center parities. The symmetric interaction is compatible with the identical-particle sectors. This is an ideal nonlocal interaction, not an assertion that the original one-particle graph implements it.
- [ ] Consider the alternative degree observable D (multiplication by vertex degree), with DA = 3A and DB = 4B on remote rings. Compare J D ⊗ D, or a centered/rescaled degree observable, with parity coupling. Assess whether either has a credible physical implementation. A static one-body parity or degree field alone does not entangle particles.
- [ ] As a finite-range mathematical alternative, exploit the exact squared distances a + b√2 of lattice displacements, where a is the sum of squared integer coordinates and its parity is the relative vertex parity. For a fixed finite physical range the bounded internal differences give finitely many displacement lifts. Investigate a bounded radial interpolation taking the required parity values on these distances, with explicit cutoff and pair support. Such an engineered profile is not a generic monotone force; quantify required resolution and do not claim physical realization.

- [ ] **Candidate exact distance-only interaction with quantitative radial resolution.** For a displacement n=v.val−w.val expand the actual physical and internal norms as t=||physical n||²=a+b sqrt(2), t'=||internal n||²=a−b sqrt(2), with integers a=Σ n_i² and b=n_0(n_1−n_3)+n_2(n_1+n_3). Then (−1)^a=S(v)S(w). Reuse `internal_norm_sq_lt_two` and the triangle inequality to obtain 0≤t'<8 for differences of admitted vertices. For two distinct squared distances t_1,t_2, the nonzero integer algebraic norm (t_1−t_2)(t'_1−t'_2) has absolute value at least one, while |t'_1−t'_2|<8; thus the candidate uniform separation |t_1−t_2|>1/8 follows. Prove these facts and finite enumeration of realized distances within any cutoff using `joint_norm_identity` and bounded internal differences. For any finite required interaction range R, interpolate the parity values ±1 linearly on the finite set of squared distances t≤R², extend with bounded values on [0,∞) and fall to zero at R²+1 (include the zero-distance value). Seek a bounded continuous kernel G_R(t) with Lipschitz constant at most 16 in squared-distance coordinates, exactly equal to S(v)S(w) on all admitted pairs at distance ≤R and zero beyond sqrt(R²+1). The radial kernel J G_R(d²) is exchange symmetric and selectively reproduces the ideal parity interaction on any chosen cell pair whose maximum cross distance is within R (d_centers+2r_B suffices). Prove the corresponding exact logical pulse without claiming global parity equality past the cutoff or hardware feasibility. Translate the bound to physical distance (at most 32 sqrt(R²+1) for the normalized kernel), assess the number of distance levels and spatial resolution as R grows, and compare with ordinary periodic lattices. The construction is an engineered nonmonotone distance-only interaction, not a natural monotone force.

- [ ] **Candidate saturated-cosine distance decoder (one inflation step, no distance enumeration).** Let λ=1+sqrt(2), t=d², t'=||internal(v.val−w.val)||², κ=πλ²/2 and θ=2π/λ². The preceding arithmetic gives 0≤t'<8 and a_1=(λ²t+λ^(−2)t')/2=Σ_i (inflate(v.val−w.val))_i², with (−1)^a_1=S(v)S(w). Hence cos(κt+θ)=S(v)S(w) cos(θ−πλ^(−2)t'/2), where the absolute residual phase is at most θ. Since θ<3π/8 and cos(3π/8)>1/3, investigate the exact identity sat(3 cos(κt+θ))=S(v)S(w) on every admitted pair, where sat(x)=max(−1,min(1,x)). Verify in Lean using the existing inflation, joint-norm and internal-window identities and integer parity preservation. This would give a single explicit continuous bounded radial law rather than a separate interpolation for each finite distance set. A smooth saturation with the same plateau property is an optional refinement; no analyticity or microscopic realizability is asserted.
- [ ] Apply a continuous radial cutoff equal to one throughout the maximum cross-pair distance of the selected cells, with an explicit finite transition region; prove the full two-particle phase-only pulse on the original encoded space, with fixed probabilities, zero leakage, exchange symmetry and any prescribed concurrence. For a nonnegative interaction use (1+sat(3 cos(κt+θ)))/2 before applying the cutoff; for strength J>0 this yields block energies 0 or J and |Δ|=2J, so alternating physical attraction and repulsion is not required. The signed version has |Δ|=4|J|. Spatially global switching is sufficient for the two-particle objective, not for selective gates in a larger occupied register.
- [ ] Quantify robustness and limitations of the decoder: the uncut signed profile is globally 3κ-Lipschitz in squared-distance coordinates, and its exact plateau values persist under a squared-distance error |δt|< (arccos(1/3)−θ)/κ, provided the cutoff remains one (candidate uniform margin about 0.0167 in unit-edge squared coordinates). Translate this to physical-distance and coordinate tolerances for a finite range; distinguish robustness of the evaluated interaction from stability of the graph, one-body Hamiltonian and compact-mode eigenvectors under geometric disorder. A uniform squared-distance margin is not a uniform physical-distance margin for arbitrarily distant cells. Compare simplicity of the formula, finite interaction range, amplitude, derivative and increasingly rapid radial oscillation in physical distance against the earlier exact interpolation and B12 approximation. Investigate whether a physical mediated or nonlinear response can approximate this saturated profile with a certified error, and retain ordinary monotone-force obstructions.
- [ ] For C3/§6.5 assess the distance decoder against established cut-and-project arithmetic, parity addressing on periodic bipartite lattices (e.g. cos(πd²) on the unit square lattice) and designed isotropic pair potentials. [Barkan, Diamant and Lifshitz (2011)](https://doi.org/10.1103/PhysRevB.83.172201) and [Moving beyond the constraints of chemistry via crystal structure discovery with isotropic multiwell pair potentials (2021)](https://doi.org/10.1073/pnas.2024034118) motivate radial potential design in a different setting; neither supplies this specific quantum interaction or establishes its novelty or experimental feasibility. A possible standalone first target would combine the monotone obstruction and the explicit nonmonotone decoder with the tunable two-cell phase pulse; author designation is still required.

##### B11.3 — Ring-selective spatial response and minimal interaction construction

**Prospective initial result.** A first standalone theorem may combine the classification and geometric obstruction in B11.1 with a constructive sufficient condition here, without completing B11.2, B11.4 or the entire B11 program. Select the precise target only after literature and significance assessment and explicit author designation under §6.6.

- [ ] Use the verified physical ring radii r_A=1 and r_B=sqrt(2+sqrt(2)). Investigate a bounded, spatially selective response f on the full vertex set, taking constant values a_j and b_j on the two rings of cell j, with a_j≠b_j for both cells. For example, define locally radial profiles around the two centers with cutoffs or disjoint neighborhoods that do not alter the values on either ring. Do not silently use an unbounded global quadratic field or assume two overlapping profiles preserve the ring values.
- [ ] For an exchange-symmetric effective density-density interaction W(v,w)=J f(v) f(w), with real nonzero J, verify the full-space self-adjoint operator, exact encoded invariance, and the nonlocal phase rate Δ=J(a_1−b_1)(a_2−b_2). Alternatively use separate bounded profiles f_1,f_2 with disjoint supports and symmetrized cross coupling J(f_1(v)f_2(w)+f_2(v)f_1(w)). Seek any prescribed concurrence with one pulse and all four probabilities fixed at 1/4. Compare spatial selectivity, interaction range and required controls; these specified two-body terms are sufficient conditions to investigate, not consequences of independent one-body potentials.
- [ ] Examine identical quadratic radial responses on the certified rings (a_j=1, b_j=2+sqrt(2)), with an appropriate bounded extension. The candidate phase rate is Δ=(3+2sqrt(2))J. Check how a simpler normalized, smooth or finite-support profile affects coupling strengths and resources. The appearance of the inflation factor 1+sqrt(2) in the contrast does not itself establish a quasiperiodic advantage. Compare with analogous concentric-ring architectures and periodic graphs.
- [ ] Assess physical motivations for spatially patterned interaction strengths, including [Laser-Painted Cavity-Mediated Interactions in a Quantum Gas (2024)](https://doi.org/10.1103/PRXQuantum.5.040332). Distinguish the assumed separable effective interaction from the experimentally available interaction kernels, mediator dynamics and limitations. No implementation on the Ammann–Beenker graph is established by this precedent.

##### B11.4 — Optional dynamical mediator and closed-cycle entangling pulse

**Later, conditional development.** Do not require a dynamical mediator for the initial two-body interaction classification and construction.

- [ ] Investigate an auxiliary common oscillator whose coupling to the particles depends on their ring-selective spatial responses, rather than a particle-specific internal spin. A candidate ideal Hamiltonian is H_free + ω b†b + (g_1 F_1 + g_2 F_2)⊗(b+b†), with real coupling constants, commuting logical response observables F_j, ω>0 and ℏ=1. Here b is the oscillator annihilation operator, not a ring response. Specify the full Hilbert space, exchange symmetry, appropriate domains and self-adjointness, initial mediator state and pulse switching. Derive, rather than assume, the closed-cycle propagator and the nonlocal phase arising from the cross term of the squared collective response.
- [ ] Seek exact return of the mediator to its freely evolved initial state (up to a common phase) at a full oscillator period, while preserving the particles' encoded subspace, occupation and all four logical probabilities throughout. Permit transient particle–mediator entanglement: the reduced two-qubit state need not remain pure during the pulse. At the endpoint prove factorization from the mediator, pure encoded output and tunable concurrence through coupling strengths or a justified closed-cycle schedule; changing the duration arbitrarily may prevent closure.
- [ ] Compare the construction with [Leibfried et al., geometric two-ion phase gate (2003)](https://doi.org/10.1038/nature01492) and the spatially patterned interactions above. Identify whether the actual ring geometry contributes something beyond the standard geometric-phase mechanism; analyze residual displacement, dissipation and imperfect response separately if claimed. Treat this as a physically motivated ideal model, not an experimentally validated apparatus or a change to the original graph.

#### B12 — Inflation-induced high-fidelity entangling gates

**Prospective graph-dependent objective.** Replace the ideal parity interaction by a spatially oscillating field and quantify gate error using the arithmetic of the verified cut-and-project model. A candidate for a controlled approximation exists independently of whether B11's exact ideal interaction is physically available. Any verified spectral protection from B1 is an optional additional tool, not a premise of the gap-free error bounds. Combine geometric invariance, arithmetic approximation and energetic protection only when the hypotheses of each mechanism are established.

##### B12.1 — Uniform physical-space approximation of parity

For the project's exact projections x = (physical n).(re,im), y = (internal n).(re,im), a preliminary explicit choice is q = π(1/2, 1/2 + 1/√2) and q_perp = π(1/2, −1/2 + 1/√2). Substitution into the existing projection formulas gives q·x + q_perp·y = π Σ n_i. The existing integer inflation map has coordinate-sum change 2(n_1+n_2), so it preserves parity. Its physical and internal multipliers are λ = 1+√2 and μ = 1−√2. These algebraic observations are preliminary roadmap material, not new verified declarations.

- [ ] Verify the explicit vectors, parity identity, inflation and window bound formally using the existing cut-and-project definitions. For k ≥ 0 investigate f_k(v) = cos(λ^k q·x(v)) and the identity f_k(v) = S(v) cos(μ^k q_perp·y(v)). If M bounds |q_perp·y| throughout the actual acceptance window, derive the uniform estimate δ_k = sup_v |f_k(v)−S(v)| ≤ (M²/2) λ^(−2k), using 1−cos z ≤ z²/2. Supply explicit constants; no numerical truncation of the graph is needed.
- [ ] Investigate whether a simpler bounded-frequency or multi-mode field, exact on selected finite supports, is possible; distinguish this from uniform approximation on the whole graph. Compare the arithmetic construction with ordinary periodic checkerboard addressing, where an exact parity field can already exist.

- [ ] **Alternative distance-only inflation approximation.** Rather than separately modulating each particle's response, use the squared-distance arithmetic from B11.2. For t=||physical n||² and t'=||internal n||² of a vertex displacement, the existing inflation map scales t by λ² and t' by λ^(−2), where λ=1+sqrt(2), and preserves the parity of Σ n_i. Write a_k=(λ^(2k)t+λ^(−2k)t')/2=Σ_i (inflate^k n)_i². The proposed radial kernel F_k(d)=cos((π/2)λ^(2k)d²) then satisfies F_k(d)=(−1)^a_k cos((π/2)λ^(−2k)t'). Since t'<8, the candidate uniform error from the parity product S(v)S(w) is ε_k≤min(2,8π² λ^(−4k)). Verify this on the actual graph using `physical_inflate`, `internal_inflate`, `joint_norm_identity`, the parity identity and the internal window bound. The radial cosine requires no cell-specific spatial addressing but is an assumed oscillatory two-particle interaction. With W_k(v,w)=J F_k(d(v,w)), the prospective operator norm error is |J|ε_k and at T=π/(4|J|) the state-vector error is ≤π ε_k/4; investigate leakage and infidelity ≤min(1,(π ε_k/4)²), with asymptotic O(λ^(−8k)), and an endpoint entanglement estimate. If a finite-range cutoff is used, compare with the ideal kernel only where the reference encoded evolution has support, using a justified Duhamel estimate rather than a false global operator-norm comparison. Quantify the growing spatial frequency (local phase derivative π λ^(2k)d), range, coherence and achievable coupling; compare with the earlier one-body spatial-profile product construction, and with exact radial interpolation. Faster formal error decay in k does not imply a better accuracy-resource tradeoff.

##### B12.2 — Quantitative full-space gate accuracy

- [ ] For the specified two-body multiplication interaction W_k = J f_k ⊗ f_k, use |f_k| ≤ 1 and |S| = 1 to prove ||W_k−J S⊗S|| ≤ 2|J|δ_k. Establish the required complex bounded-propagator estimate on the full two-particle space, or an equivalent exact finite-support/residual argument with justified full-space control. For T = π/(4|J|) in units ℏ = 1, the candidate uniform state-vector error on [0,T] is ≤ πδ_k/2, giving leakage probability and pure-state infidelity ≤ min(1, π²δ_k²/4), hence O(λ^(−4k)). Bound errors for arbitrary encoded inputs relative to the same ideal evolution, including local phases; a leakage bound alone does not control the logical gate. Prove an appropriate entanglement guarantee for a specified product input at the gate endpoint, accounting for possible leakage rather than assuming a pure two-qubit output.
- [ ] Reuse theorem 10 where its assumptions are applicable, rather than transferring a one-particle real-symmetric theorem automatically. Investigate whether the two-particle diagonal classification of B11.1 yields sharper bounds. Keep exact invariance, approximate all-time leakage, logical fidelity and endpoint entanglement distinct.

##### B12.3 — Physical interaction and resource assessment

- [ ] Assess whether a shared optical cavity or another quantized mediator could supply the proposed separable density-density coupling. Distinguish an assumed effective two-body Hamiltonian from its microscopic derivation, single-particle self-energy terms, mediator dynamics, dissipation and approximation errors. [Landig et al. (2016)](https://doi.org/10.1038/nature17409) is a precedent for cavity-mediated long-range interactions, not evidence for the specific proposed coupling.
- [ ] Quantify spatial wave number λ^k||q||, minimum wavelength, achievable J, gate duration and errors. The candidate error scaling holds at fixed nonzero J in the ideal effective model; it does not guarantee arbitrary accuracy with bounded physical bandwidth, power, spatial resolution or coherence time. Consider exact finite-support addressing or approximate finite-range alternatives if the high-frequency mechanism is impractical.
- [ ] Investigate [Hong et al. (2026)](https://arxiv.org/abs/2610.18441) and [Unconventional Altermagnetism in Quasicrystals (2026)](https://doi.org/10.1103/hx9n-v1yg) as motivations for parity-sensitive physical responses. Their magnetic models do not supply a verified orbital two-particle entangling interaction on this graph. Compare with ordinary bipartite lattices and assess mathematical distinctiveness under C3 before claiming a quasiperiodic advantage.

#### B13 — Geometric pairing and selective coupling

- [ ] Establish explicit lower and upper center separations for a pair of certified disjoint remote cells with a specified interaction range, not just arbitrary minimum separation. A first candidate uses theorem 12's covering radius 68 and two targets at separation D+136+ε: selected centers have separation greater than D and at most D+272+ε, subject to eligibility and remoteness. Seek sharper actual finite-pattern pair certificates. For finite defects, translate an entire certified pair pattern away from the defect; do not assume that arbitrary distributed disorder admits a sufficiently close healthy pair.
- [ ] Study Ammann bars, subperiods and inflation as tools for identifying repeated pair or corridor patterns, their density and orientations. Compare with [Fernique and Porrier (2025)](https://doi.org/10.46298/DMTCS.10764) and [Substitutions of vertex configuration of Ammann–Beenker tiling in framework of Ammann lines (2022)](https://doi.org/10.1088/1674-1056/ac5981). Check applicability to the actual acceptance window; the bars are geometric markers, not physical bonds or automatic mediators.
- [ ] A global parity or cavity interaction may act on every occupied cell. Study pair-selective activation or refocusing using local logical inversions, explicitly accounting for nonzero pulse durations, simultaneous interactions, free phases, mediator and spectator errors. Do not infer selective gates from the two-particle result. Relate pair availability and noise to B3.1.4–B3.1.7.

#### B14 — Scalable interacting quantum architecture

- [ ] Combine verified local gates with selective entangling gates on a connected logical interaction graph. Establish which arbitrary finite registers admit the needed gate schedules and error guarantees. Only then assess computational universality, keeping state preparation distinct from universal gate control.
- [ ] Extend the existing protection analysis to encoded many-particle states, logical phase and mixing errors, correlated noise and realistic interaction imperfections. Distinguish static bounded Hamiltonian errors from open-system dissipation and loss. A full many-body gap or fault tolerance is not implied by the one-particle results.
- [ ] Assess register and memory applications independently of universality: preparation, loading, readout, coherence, physical area, number of independent controls, interaction range and gate time. Compare with periodic or physically disconnected registers under equal resource and perturbation assumptions. Preserve the unchanged plateau as the preferred architecture unless a specific obstruction justifies revisiting B5.

**B2–B5 — Complementary control, protection and architecture objectives**

#### B2 — Control strength and protection refinements

Ideal independent spatial addressing and finite-family reduction are proved. Energy selectivity is not required for those ideal protocols; what remains is quantitative refinement under spectral or nonideal constraints.

- [ ] Assess control strengths and any attainable protection against rigorously certified spectral bounds; analyze departures from ideal spatial selectivity.

**Weak-control preparation.** Exact simultaneous finite-family preparation is proved with the natural rest drift included. Arbitrarily weak controls on the remote pairs are not established.

- [ ] Investigate arbitrary weakness of controls, pulse durations and any attainable spectral protection separately. Do not transfer the fifth registered theorem's prescribed gap fraction without proving appropriate hypotheses.

#### B3 — Storage and perturbation refinements

Ideal free evolution and bounded finite-time perturbation estimates are proved. The [tenth result](../README.md#110-sharp-gap-free-leakage-bounds-and-exact-saturation-on-an-infinite-ammannbeenker-graph) establishes sharp gap-free bounds and exact nonlocal saturation. The [thirteenth result](../README.md#113-exact-leakage-coupling-and-local-cancellation-on-an-infinite-ammannbeenker-graph) establishes the exact single-cell coupling for bounded onsite and symmetric nearest-neighbor perturbations. Remaining questions concern practical storage strategies, selection under distributed perturbations, distance-dependent transfer, target-state fidelity and long-time robustness. These questions remain relevant to B10–B14; zero leakage is not by itself protection of quantum information. Extending the formalization from real symmetric maps acting on both components to arbitrary complex self-adjoint perturbations also remains open.

Ideal free storage already preserves the plane and norm, with known relative phase rotation at frequency 1/16 and ray return after 32π. Reuse these exact results.

- [ ] If needed, develop active refocusing, phase compensation or other storage protocols beyond the known free evolution. Compare the uniform-zero-potential model with the canonical plateau for the proposed storage protocol, retaining the central defect distinction.
- [ ] Use the verified single-cell coupling characterization to investigate distributed onsite disorder, correlated edge perturbations, imperfect addressing and mixing among equal-energy replicas; determine whether stronger distance-dependent bounds, target-state fidelity estimates or long-time bounds hold.
- [ ] Extend the gap-free leakage analysis to arbitrary complex self-adjoint perturbations, distinguishing this extension from the verified real symmetric class.
- [ ] Investigate extensions of the [eleventh theorem](../README.md#111-exact-protection-against-localized-defects-on-an-infinite-ammannbeenker-graph) to compact or spatially decaying perturbations, distinguishing exact from approximate protection. This is a separate open refinement, not part of the consolidated deterministic B3.1.2 result.
- [ ] Identify concrete obstructions, and only then consider the smallest additional static local intervention that resolves them. A plateau or a tuned well is not assumed necessary for remote control.

##### B3.1 — Cell selection under distributed perturbations

The exact finite-support case is established in [§1.11](../README.md#111-exact-protection-against-localized-defects-on-an-infinite-ammannbeenker-graph); the remaining questions are prospective objectives. Can the freedom to choose among recurrent remote cells improve protection against a fixed perturbation, without changing the canonical plateau, adding static wells or assuming a positive spectral gap?

For a certified cell j, let Π_j project onto its two-state plane and Q_j = I − Π_j. For a fixed bounded real symmetric perturbation P, define ε_j = ‖Q_j P Π_j‖. The tenth theorem bounds leakage in terms of ε_j. The eleventh theorem establishes ε_j = 0 through cell selection for finite spatial support, but not for general distributed perturbations. Seek conditions under which, for every δ > 0, a recurrent cell j exists with ε_j < δ. For a prescribed finite separated family of N cells, investigate quantitative bounds on min_j ε_j as N increases; a fixed finite family need not permit arbitrarily small coupling.

The sub-milestones below range from basic protection mechanisms and obstructions to a possible quantitative geometric protection theorem. The remaining checklist items are open research targets, not verified statements. The deterministic part of B3.1.2 is consolidated in Chapter 1; its statistical extension and B3.1.4–B3.1.7 remain prospective. The exact local coupling characterization is consolidated in Chapter 1. The remaining milestone numbering indicates logical organization, not a mandatory execution order. A complementary scientific prospect is to connect the internal geometry of recurrent cells to quantitative spatial availability and dynamical protection for fixed, distributed perturbations, particularly in B3.1.5–B3.1.6. Assess the literature before claiming a distinct contribution; a result need not be specific to this graph to be meaningful, but a new formalization alone does not establish novelty.

###### B3.1.2 — Quantitative availability of protected cells

**Deterministic part consolidated.** See [the twelfth theorem](../README.md#112-quantitative-availability-of-protected-cells-on-an-infinite-ammannbeenker-graph) and its [proof record](natural-quantitative-protected-cells.md).

- [ ] Statistical extension: specify a finite-region random-defect model and investigate a precise probabilistic or expectation guarantee for the number of surviving disjoint selectable cells. Distinguish the deterministic adversarial bound from probabilistic assumptions. The elementary independent onsite-defect observation in the proof record is not a formal stochastic theorem. This residual objective has not been separately designated for formalization.

###### B3.1.4 — Obstructions and limits of cell selection

**Negative results are part of the objective.**

- [ ] Construct or rule out admissible bounded distributed perturbations for which every eligible recurrent cell has ε_j bounded below by the same positive constant. Examine onsite and finite-range edge classes separately.
- [ ] Distinguish selection after fixing P from guarantees uniform over a perturbation class. Specify which conditions are necessary, sufficient or sharp; infinite recurrence alone must not be treated as a proof of small coupling.
- [ ] For explicitly specified stochastic disorder, investigate small-coupling probabilities, dependence between cell neighborhoods and quantitative bounds for the minimum over N separated cells. Compare with elementary extreme-value estimates for independent samples; seek additional consequences specific to the graph rather than assuming they exist.

###### B3.1.5 — Geometry-induced protection under quasiperiodic perturbations

**Prospective theorem — Sharp geometry-induced protection against distributed quasiperiodic perturbations.** Unlike the finite-support avoidance in the eleventh and twelfth results, the aim is to select cells on which a fixed bounded perturbation acts directly, without adding wells or assuming a positive spectral gap. Use the unchanged canonical plateau, the actual cut-and-project graph and the [exact leakage coupling](../README.md#113-exact-leakage-coupling-and-local-cancellation-on-an-infinite-ammannbeenker-graph). This is a proposed future theorem, not the current proof target.

**Concrete quadratic internal-space model.** Let v_perp be the internal projection of a vertex, u_j the internal projection of a certified remote cell center, and a a fixed nonzero real coefficient. Consider the onsite multiplication p(v) = a‖v_perp‖² on the bounded acceptance window. The perturbation need not decay at large physical distances. The working conjecture is the exact local identity

```math
\varepsilon_j=\sqrt{2}|a|\,\|u_j\|.
```

- [ ] Verify equal internal offset lengths within each eight-vertex ring, vanishing first moments and isotropic second moments using the actual central lifts. The preliminary candidate squared radii are 1 and 2−√2; derive both variances via the thirteenth theorem and justify which gives the maximum. Establish boundedness and nondecay of the fixed perturbation and distinguish leakage from the generally nonzero compressed action and phase error. In particular, if the proposed ring radii are correct, the difference of the mean onsite shifts is a(√2−1), independent of the selected center. Verify this possible obstruction to fidelity under cell selection. Investigate the two criteria ||Q_j P Π_j|| and min_c ||Π_j P Π_j−cΠ_j|| jointly, not only exterior leakage. Compare physically motivated fixed distributed perturbations with generic stochastic and periodic baselines.
- [ ] Define eligible centers precisely: admitted vertices with physical norm greater than 4, preserving admission and exclusion throughout centralRecurrenceLifts. Reuse the verified internal stability margin 3/50 near zero from theorem 12. Establish eligibility of the inflation sequence before taking minima; no assertion that all internal parameters are eligible.

**Sharp finite-radius law (candidate).** Let ε_min(R) be the minimum over eligible remote centers in the closed origin-centered physical disk of radius R, provided this finite set is nonempty. Investigate the two-sided estimate

```math
\frac{\sqrt{2}|a|}{R}\leq\varepsilon_{\min}(R)\leq\frac{(2+\sqrt{2})|a|}{R}.
```

- [ ] Establish a precise sufficient threshold for R. Prove the arithmetic lower bound ‖physical n‖‖internal n‖ ≥ 1 for nonzero lattice lifts n using the algebraic norm of the conjugate squared norms, rather than assuming a Diophantine estimate.
- [ ] Investigate the upper bound using the verified inflation map on a unit basis lift, with physical expansion λ = 1+√2 and internal contraction λ⁻¹. The candidate sequence has physical radius λ^k and internal norm λ⁻ᵏ; test k ≥ 4 against remoteness and the certified margin. If verified, the lower bound is attained at those radii, and choosing λ^k ≤ R < λ^(k+1) gives the proposed upper constant. Do not claim the upper constant is optimal without a proof.
- [ ] Derive finite-time leakage guarantees from theorem 10 for the actual distributed perturbation and ideal cell controls, respecting the time range of the sharp sine-squared bound. Separate exterior leakage, phase shifts, and fidelity with an unperturbed target. No arbitrary-time or exact immunity claim follows from a small nonzero coupling.
- [ ] Investigate shifted quadratic models p(v)=a‖v_perp−w‖² only under explicit acceptance-region and inhomogeneous approximation hypotheses; do not transfer the homogeneous arithmetic lower bound automatically. Retain the wider question p(v)=f(v_perp), stability under meaningful perturbation classes, and correlated edge perturbations as later refinements.

**Scientific assessment.** [Oktel (2021)](https://doi.org/10.1103/PhysRevB.104.014204) classifies localized states and their frequencies in the vertex tight-binding model through perpendicular-space images; [Koivusalo and Walton (2022)](https://doi.org/10.1090/tran/8633) establish general cut-and-project repetitivity results. Neither patch recurrence nor the generic projection identity is itself a novelty claim. The prospective contribution is the explicit coupling law and matching finite-radius scaling for a directly acting nondecaying perturbation of this concrete graph. A specialist priority assessment remains open. Link finite-radius estimates to B3.1.6, obstruction analysis to B3.1.4, and later simultaneous family protection to B3.1.7.

###### B3.1.6 — Geometric abundance of protected cells

**Quantitative scientific target.** For eligible cell centers x_j and tolerance δ > 0, define N_δ(R) as the number of certified centers in a physical disk of radius R with ε_j ≤ δ. Distinguish this count from the size of a pairwise separated subfamily. Investigate whether

```math
\lim_{R\to\infty}\frac{N_\delta(R)}{\pi R^2}=\rho(\delta)
```

exists and how ρ(δ) behaves as δ decreases to zero.

- [ ] Relate N_δ(R) to the internal acceptance region for the full certified patch and the sublevel set of the coupling derived in B3.1.5. Prove or justify the required equidistribution, regularity of boundaries and normalization of density for the actual cut-and-project lattice; known patch-frequency results may be reusable but are not yet certified here.
- [ ] Seek a graph-specific formula or sharp asymptotic for ρ(δ), including a possible positive power law ρ(δ) ∼ c δ^α under explicit nondegeneracy and geometric hypotheses. Determine the constants and exponent rather than postulating them. Account for cases in which the sublevel set is empty or zero-coupling cells have positive density.
- [ ] Investigate finite-radius error or recurrence bounds and the resulting estimates for the smallest accessible coupling within a prescribed spatial region. An asymptotic density at fixed δ does not by itself give a finite-radius rate as δ tends to zero. Quantify how many cells with prescribed separation can actually be selected.
- [ ] Assess whether the derived quantitative protection law supplies a substantive geometric, spectral or dynamical contribution beyond known patch frequencies, generic projection estimates and statistical selection, following [C3](research-roadmap.md#c3--independent-verification-and-scientific-assessment) and [§6.5](maintenance-rules.md#65-scientific-significance-and-mathematical-distinctiveness).

###### B3.1.7 — Arbitrary finite families of protected localized systems

**Dynamical consequence.** Combine any established cell-selection estimates with the ninth and tenth results.

- [ ] Seek explicit sufficient conditions under which, for every finite N, finite protocol duration T and positive leakage tolerance η, N suitably separated certified cells can be selected for the same fixed perturbation, with their full direct-sum plane admitting leakage at most η throughout the ideal control protocol with the perturbation present.
- [ ] Bound the effective coupling for the full selected projection, rather than assuming individual-cell bounds automatically control it. For onsite or sufficiently separated finite-range perturbations, investigate disjointness of the residual supports; otherwise control their interactions explicitly.
- [ ] Translate the coupling bound into finite-time retention using the tenth theorem, with quantitative dependence on spatial availability, N, T and η. Bound within-family mixing and target-state fidelity separately if claimed; small exterior leakage alone does not guarantee the desired prepared state. Do not infer arbitrary-time approximate protection, tensor-product qubits or hardware feasibility.

#### B4 — Larger compact-support geometry

The seventeen-site classification is complete. The remaining geometry task concerns larger supports.

- [ ] As a secondary geometry question, enumerate the next graph-distance shells and their full degrees, then test for other compact modes with exact boundary cancellation. A uniform degree alone does not establish an eigenvector. Treat exploratory calculations as unverified until proved.

#### B5 — Architecture decision and research assessment

Arbitrary finite direct-sum preparation is registered as the ninth result. Scientific assessment remains separate from proof verification.

- [ ] Compare the natural nondegenerate architecture against the alternative engineered architecture below, based on proved results rather than assumed requirements. If an essential objective fails, investigate minimal modifications before pursuing distinct degenerate rest energies.
See [C3](research-roadmap.md#c3--independent-verification-and-scientific-assessment) for shared scientific assessment.

**Alternative engineered degenerate rest energies (deferred)**

The alternative engineered construction remains an unresolved conditional branch, not an active sequence. Its individual spectral isolation and stationary-ray storage targets are stronger and different from exact local addressing in the natural plateau. Pursue this route if the natural architecture proves insufficient for the chosen application, not by default.

![Conceptual energy diagram of two individually protected localized qubits below the bulk spectral enclosure](figures/alternative-protected-pairs.svg)

*Figure — Alternative engineered target, not yet proved: two degenerate pairs at distinct rest energies below the bulk enclosure, with individual positive spectral windows. This is not the energy diagram of the current natural plateau pairs.*

##### B5.1 — Two degenerate pairs at distinct rest energies

- [ ] Construct central and remote pairs with disjoint support and
  energies E_0 ≠ E_1. For a translated A/B patch, a candidate onsite
  assignment on the two rings is E_j−3/16 and E_j−1/4, respectively.
  Prove the full eigenvector equations, not just compressed ones.
- [ ] Explore choosing E_j below C with appropriate local wells and
  exterior barriers; keeping a pure plateau without local tuning
  cannot in general produce the desired distinct degenerate pairs.
- [ ] Preserve the original central energy E_0 = 13/4 + sqrt(2)
  if possible. The chosen construction must be justified, not assumed.

##### B5.2 — Individual full-spectrum isolation

- [ ] For each pair P_j prove exact dimension two of the eigenspace
  at E_j and an explicit positive lower bound g_j on the distance
  from E_j to the spectrum of the restriction to P_j's orthogonal
  complement, including all other pairs and the bulk.
- [ ] Develop a bounded-inverse or coercive/residual estimate with
  surjectivity justified by self-adjointness; excluding eigenvectors
  alone is insufficient when essential spectrum is possible.
- [ ] First try isolated finite defects below the bulk enclosure,
  finite-block certificates and controlled exterior coupling
  (e.g. a Schur complement or a suitable barrier estimate).
  Prove that unwanted defect states do not enter the chosen windows.
  If this fails, revise the potential or patch construction rather
  than presupposing the gap. Internal bulk gaps are a later option.

##### B5.3 — Independent local controls

- [ ] Transfer each first-ring onsite control R_j and eight-edge
  matching M_j to the verified translated patch, and prove the
  exact reducing-plane action and operator norm estimates.
- [ ] Prove each control annihilates every other encoded plane and
  that the full family of planes and common exterior reduce all
  ideal Hamiltonians. Spatial disjointness alone is not sufficient
  unless the complete operator action is checked.
- [ ] Derive explicit joint control budgets guaranteeing separation
  of each active pair from the other pairs and full exterior,
  for concurrent as well as sequential settings if attainable.

##### B5.4 — Protected arbitrary-target preparation

- [ ] Transfer the three-pulse Euler construction to each pair,
  starting from its dark state and reaching any normalized complex
  target up to a local common phase.
- [ ] Prove exact normalization, continuous full-space trajectories,
  Schrödinger equations on open pulse intervals and zero leakage
  throughout, including switches. Establish a schedule with
  arbitrarily weak controls and any prescribed fraction strictly
  between zero and one of each certified gap retained.
- [ ] Show that preparing one encoded plane leaves the other
  encoded rays unchanged. If simultaneous preparation is proved,
  distinguish relative phases between different planes from
  phases internal to each plane. A sequential schedule suffices
  for the first milestone.

##### B5.5 — Switch-off and storage

- [ ] Prove that both levels of each pair coincide again at E_j
  when its ideal controls are off, with no residual control.
- [ ] Prove that each prepared ray is stationary under the rest
  Hamiltonian, up to exp(−i E_j t). Different E_j can generate
  relative phases between planes in a global direct-sum state.
  This is ideal storage, not a noise-resilience theorem.

##### B5.6 — Arbitrary finite architecture

- [ ] Extend the construction and full-spectrum certificates to
  any finite N, with explicit patch placement, rest energies,
  potentials, gaps and control budgets.
- [ ] Consolidate the exact two-pair result first, then generalize
  only after all assumptions are discharged on the actual graph.
  Reuse the existing Lean proofs where applicable; verify new
  results with full Lean/Mathlib checks and independent statement
  comparison before considering a separate registry candidate.
- [ ] Assess related literature and independent research interest;
  do not infer novelty from formal verification.

**B6–B9 — Deferred confined-control research**

The original confined operator requires a separate full-space complex evolution and natural-domain analysis. Do not transfer compact-resolvent hypotheses to the bounded model.

- [B6 — Full-space dynamics](bright-spectral-splitting-roadmap.md#b6--full-space-dynamics)
- [B7 — Single-edge approximate control (deferred)](bright-spectral-splitting-roadmap.md#b7--single-edge-approximate-control-deferred)
- [B8 — Minimal-control questions (optional)](bright-spectral-splitting-roadmap.md#b8--minimal-control-questions-optional)
- [B9 — Deferred imperfect-control robustness](bright-spectral-splitting-roadmap.md#b9--deferred-imperfect-control-robustness)

[↑ Back to table of contents](../README.md#table-of-contents)
