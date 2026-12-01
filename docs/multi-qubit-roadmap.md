### 5.2. Track B — Localized modes and coherent control

[↑ Back to table of contents](../README.md#table-of-contents) · [Chapter 5](research-roadmap.md#5-research-roadmap-and-open-questions)

**Status: active; B10–B12 are the new priority sequence, B13–B14 subsequent, B1–B5 retained as complementary objectives and B6–B9 deferred.** Can one connected infinite Ammann–Beenker graph support a scalable register of independently preparable localized qubits and, eventually, selectively entangling gates? The preferred architecture retains the unchanged bounded plateau and its central isolated double eigenvalue. The verified recurrent remote planes form a direct sum in the single-particle space. A tensor-product register requires an explicit many-excitation model, initially noninteracting, with one excitation per cell; it is not already established by theorem 9. Start with remote cells and consider the central cell separately. Do not add remote static wells unless a necessary objective fails on the natural architecture.

The deterministic part of B3.1.2 is consolidated in [§1.12](../README.md#112-quantitative-availability-of-protected-cells-on-an-infinite-ammannbeenker-graph). The statistical extension remains unresolved. The local leakage characterization is consolidated in [§1.13](../README.md#113-exact-leakage-coupling-and-local-cancellation-on-an-infinite-ammannbeenker-graph). No new target has been designated. B3.1.5 remains a prospective geometry-induced protection theorem; protection and spectral refinements remain open. B4 is secondary and B5 an alternative architecture decision. The [tenth result](natural-optimal-leakage-palomar.md) is formally proved and independently compared but not registered in the Palomar Registry. Scientific assessment belongs to [C3](research-roadmap.md#c3--independent-verification-and-scientific-assessment).

**B10–B14 — Priority program: tensor-product registers and interacting cells**

The proposed order is B10 first, followed by B11 and, if its assumptions admit a meaningful physical interpretation, B12. B13 and B14 are subsequent objectives. These are prospective milestones, not designated proof targets or established Lean results. Each stage should have a standalone mathematical statement and a compact verification package. Do not prescribe future theorem numbers or assume every milestone merits a separate registry entry.

#### B10 — Tensor-product quantum registers

**First priority.** The [ninth result](../README.md#19-exact-simultaneous-leakage-free-preparation-of-localized-states) proves independent reducing-plane dynamics in a single-particle direct sum. The new objective is to lift that dynamics to genuine tensor-product registers on the same connected infinite graph, with one excitation per selected cell, no interparticle interaction, no new static remote wells and no assumed collective spectral gap. A standard many-particle lifting is not itself a novelty claim; the model-specific consequence is the availability of arbitrarily many independently preparable, compact encoded systems in one connected graph.

##### B10.1 — Two-particle operator on the infinite graph

- [ ] Define the complex square-summable state space on ordered vertex pairs, or an equivalent Hilbert tensor product, and the bounded self-adjoint operator H(t) ⊗ I + I ⊗ H(t), where H(t) is exactly the common piecewise-constant one-particle Hamiltonian of theorem 9. Justify boundedness, symmetry, normalization and the full-space dynamics on open pulse intervals and at switching times. A real-pair representation is acceptable if the complex interpretation is proved. Do not substitute an unnormalized sum of single-particle waves for a two-particle state.
- [ ] Use the two certified disjoint remote planes K_1 and K_2 to identify the four-dimensional computational space K_1 ⊗ K_2. For indistinguishable particles, construct the normalized symmetric or antisymmetric embedding into the appropriate fixed-number sector (equivalently, one excitation in each orthogonal local mode space). Explain why this encoded tensor factorization survives indistinguishability, without assigning physical particle labels.

##### B10.2 — Exact two-qubit preparation

- [ ] Lift the existing simultaneous three-pulse construction to two excitations, starting with one normalized dark state in each cell. Prove exact preparation of every normalized product target, up to a common global phase, continuous full-space evolution, unit norm, and zero leakage from the four-dimensional space at every time. Show that one excitation remains in each cell throughout. Establish the corresponding local A/B measurement probabilities and independent joint probabilities on product states; do not claim independent outcomes on entangled states.
- [ ] Distinguish preparation of arbitrary product states from arbitrary two-qubit states or arbitrary single-qubit unitaries. If full local gate control is needed for B11, prove it by the restricted generators or an explicit Euler construction rather than inferring it solely from state preparation.

##### B10.3 — Arbitrary finite quantum register

- [ ] Generalize the noninteracting construction to every finite N using the square-summable space on V^N or an equivalent tensor product. The common Hamiltonian is the sum of N lifted one-particle terms. Use the existing recurrence and disjoint-neighborhood certificates. Identify an isometric encoded space of dimension 2^N, including the symmetric or antisymmetric version as appropriate; prove exact simultaneous arbitrary product-state preparation and occupation preservation. State explicitly that entangling operations are not supplied by this Hamiltonian.
- [ ] Preserve the three common pulse intervals when justified by theorem 9. Resource accounting must distinguish fixed protocol duration from the number of addressed sites and edges, which grows with N, and from the physical size needed to place the cells. Compare with physically disconnected registers and periodic flat-band architectures; no cost or quasiperiodic advantage is assumed.

##### B10.4 — Optional central-cell inclusion

- [ ] Investigate adding the original isolated central doublet to the N remote cells, yielding N+1 encoded qubits and dimension 2^(N+1). Verify that central and remote controls mutually preserve the relevant planes, and justify an explicit joint schedule (sequential scheduling suffices unless simultaneity is claimed). The known remote controls preserve the central crossing, but that alone does not establish a combined preparation theorem. Do not delay the remote-only result for this optional extension.

#### B11 — Exact geometry-induced entanglement

**Second priority after the two-qubit foundation.** Work initially with just two remote cells, one excitation per cell. The noninteracting lifted dynamics cannot generate entanglement from a product state. Add a specified bounded self-adjoint two-particle interaction W to the full infinite-graph Hamiltonian; the plateau and original hopping remain unchanged. The aim is to preserve the encoded space while creating a genuinely nonlocal logical operation.

##### B11.1 — Interaction classification and obstructions

- [ ] For a real diagonal position interaction W(v,w), derive the exact compression and residual on the four normalized products A_1A_2, A_1B_2, B_1A_2, B_1B_2. Each has 64 equal-modulus entries on a disjoint support block. The candidate exact coupling is the maximum of the four within-block standard deviations. Exact invariance should be equivalent to W being constant separately on the four blocks. For identical particles use the exchange-symmetric interaction and the corresponding two-cell encoded sector.
- [ ] Write the four block constants w_AA, w_AB, w_BA, w_BB. For diagonal encoded evolution the nonlocal phase rate is determined by Δ = w_AA + w_BB − w_AB − w_BA. Establish the criterion Δ ≠ 0 for an entangling evolution at suitable times, the locally equivalent controlled-phase gate at |Δ|T = π (units ℏ = 1), and an explicit maximally entangled output from balanced product inputs. Separate all-time invariance from possible endpoint-only leakage cancellation.
- [ ] Test ordinary contact, nearest-neighbor and strictly monotone radial interactions. Contact is zero on disjoint supports; a nonzero constant on a 64-pair block would require complete cross adjacency for a first-neighbor interaction, conflicting with the existing degree and internal-neighbor constraints. Prove the obstruction with precise assumptions, and do not generalize it to mediated or non-diagonal interactions. For monotone radial interactions justify nonconstant pair distances. Investigate minimum interaction range for nontrivial exact block constants.

##### B11.2 — Parity and degree as logical observables

- [ ] Define the parent-lattice parity S(v) = (−1)^(n_0+n_1+n_2+n_3) for the actual lift n of a vertex. Verify that every edge reverses parity and that each eight-site ring has constant parity, with opposite parities on A and B. On the local encoded space S is a signed logical Z, with the sign determined by the center. This parity is not the alternating sign of the compact mode amplitudes.
- [ ] For W = J S ⊗ S, J ≠ 0, prove bounded self-adjointness, exact encoded invariance, zero leakage throughout the gate, and maximal entanglement at T = π/(4|J|) up to local phases. Account for the known free evolution and arbitrary center parities. The symmetric interaction is compatible with the identical-particle sectors. This is an ideal nonlocal interaction, not an assertion that the original one-particle graph implements it.
- [ ] Consider the alternative degree observable D (multiplication by vertex degree), with DA = 3A and DB = 4B on remote rings. Compare J D ⊗ D, or a centered/rescaled degree observable, with parity coupling. Assess whether either has a credible physical implementation. A static one-body parity or degree field alone does not entangle particles.
- [ ] As a finite-range mathematical alternative, exploit the exact squared distances a + b√2 of lattice displacements, where a is the sum of squared integer coordinates and its parity is the relative vertex parity. For a fixed finite physical range the bounded internal differences give finitely many displacement lifts. Investigate a bounded radial interpolation taking the required parity values on these distances, with explicit cutoff and pair support. Such an engineered profile is not a generic monotone force; quantify required resolution and do not claim physical realization.

#### B12 — Inflation-induced high-fidelity entangling gates

**Prospective graph-dependent objective.** Replace the ideal parity interaction by a spatially oscillating field and quantify gate error using the arithmetic of the verified cut-and-project model. A candidate for a controlled approximation exists independently of whether B11's exact ideal interaction is physically available.

##### B12.1 — Uniform physical-space approximation of parity

For the project's exact projections x = (physical n).(re,im), y = (internal n).(re,im), a preliminary explicit choice is q = π(1/2, 1/2 + 1/√2) and q_perp = π(1/2, −1/2 + 1/√2). Substitution into the existing projection formulas gives q·x + q_perp·y = π Σ n_i. The existing integer inflation map has coordinate-sum change 2(n_1+n_2), so it preserves parity. Its physical and internal multipliers are λ = 1+√2 and μ = 1−√2. These algebraic observations are preliminary roadmap material, not new verified declarations.

- [ ] Verify the explicit vectors, parity identity, inflation and window bound formally using the existing cut-and-project definitions. For k ≥ 0 investigate f_k(v) = cos(λ^k q·x(v)) and the identity f_k(v) = S(v) cos(μ^k q_perp·y(v)). If M bounds |q_perp·y| throughout the actual acceptance window, derive the uniform estimate δ_k = sup_v |f_k(v)−S(v)| ≤ (M²/2) λ^(−2k), using 1−cos z ≤ z²/2. Supply explicit constants; no numerical truncation of the graph is needed.
- [ ] Investigate whether a simpler bounded-frequency or multi-mode field, exact on selected finite supports, is possible; distinguish this from uniform approximation on the whole graph. Compare the arithmetic construction with ordinary periodic checkerboard addressing, where an exact parity field can already exist.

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

**B1–B5 — Complementary spectral, protection and architecture objectives**

#### B1 — Collective spectral environment

The same two natural energies have infinite multiplicity. Individual residual gaps are ruled out, and any collective residual bound is at most 1/16. No positive collective gap has been proved.

The exact internal splitting 1/16 is already established and is not a spectral gap.

- [ ] Determine whether E_A and E_B are isolated spectral points of infinite multiplicity, embedded or accumulation points; investigate gaps between or around them and the distance to the spectrum outside their **full** eigenspaces. No positive collective gap is assumed.
- [ ] Study the uniform bulk L and C I + L, the full canonical H_C and the finite-rank central defect separately. Establish any required essential-spectrum or bounded-inverse claims rigorously; the enclosure [C,C+1] does not imply an interval of spectrum or absence of internal gaps.
- [ ] Where appropriate, use exact local residuals, rigorous finite-region bounds, and full-space estimates with justified invertibility. Numerical spectra can guide conjectures but cannot certify absence of spectrum on the infinite graph.
Exact local reducing planes already give ideal invariance without an individual gap.

- [ ] If a positive collective gap is established, determine its scope, whether controls preserve it, and what additional protection it gives beyond the proved geometric invariance.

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
