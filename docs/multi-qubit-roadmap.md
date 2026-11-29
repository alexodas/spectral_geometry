### 5.2. Track B — Localized modes and coherent control

[↑ Back to table of contents](../README.md#table-of-contents) · [Chapter 5](research-roadmap.md#5-research-roadmap-and-open-questions)

**Status: active (B1–B5); B6–B9 deferred.** Can compact localized states of the same infinite graph be prepared, addressed and protected? The natural architecture uses recurrent two-state planes on the unchanged bounded plateau; the central isolated double eigenvalue remains unchanged. These planes form a direct sum in a single-particle space, not a tensor product. Do not add remote static wells unless a necessary objective fails on the natural architecture.

The current designated target is [B3.1.1–B3.1.2](work-in-progress.md#21-current-target-theorem). B1, B2 and the other B3 refinements remain open; B4 is secondary and B5 is an architecture decision. The [tenth result](natural-optimal-leakage-palomar.md) is formally proved and independently compared but not registered in the Palomar Registry. Scientific assessment belongs to [C3](research-roadmap.md#c3--independent-verification-and-scientific-assessment).

**B1–B5 — Natural bounded-plateau architecture**

#### B1 — Collective spectral environment

**B1 — Collective spectral environment.** The same two natural energies have infinite multiplicity. Individual residual gaps are ruled out, and any collective residual bound is at most 1/16. No positive collective gap has been proved.

The exact internal splitting 1/16 is already established and is not a spectral gap.

- [ ] Determine whether E_A and E_B are isolated spectral points of infinite multiplicity, embedded or accumulation points; investigate gaps between or around them and the distance to the spectrum outside their **full** eigenspaces. No positive collective gap is assumed.
- [ ] Study the uniform bulk L and C I + L, the full canonical H_C and the finite-rank central defect separately. Establish any required essential-spectrum or bounded-inverse claims rigorously; the enclosure [C,C+1] does not imply an interval of spectrum or absence of internal gaps.
- [ ] Where appropriate, use exact local residuals, rigorous finite-region bounds, and full-space estimates with justified invertibility. Numerical spectra can guide conjectures but cannot certify absence of spectrum on the infinite graph.
Exact local reducing planes already give ideal invariance without an individual gap.

- [ ] If a positive collective gap is established, determine its scope, whether controls preserve it, and what additional protection it gives beyond the proved geometric invariance.

#### B2 — Control strength and protection refinements

**B2 — Control strength and protection.** Ideal independent spatial addressing and finite-family reduction are proved. Energy selectivity is not required for those ideal protocols; what remains is quantitative refinement under spectral or nonideal constraints.

- [ ] Assess control strengths and any attainable protection against rigorously certified spectral bounds; analyze departures from ideal spatial selectivity.

**Weak-control preparation.** Exact simultaneous finite-family preparation is proved with the natural rest drift included. Arbitrarily weak controls on the remote pairs are not established.

- [ ] Investigate arbitrary weakness of controls, pulse durations and any attainable spectral protection separately. Do not transfer the fifth registered theorem's prescribed gap fraction without proving appropriate hypotheses.

#### B3 — Storage and perturbation refinements

**B3 — Storage and robustness.** Ideal free evolution and bounded finite-time perturbation estimates are proved. The [tenth result](../README.md#110-sharp-gap-free-leakage-bounds-and-exact-saturation-on-an-infinite-ammannbeenker-graph) establishes sharp gap-free bounds and exact nonlocal saturation. The remaining mathematical questions concern practical storage strategies, physically restricted onsite and edge perturbations, distance-dependent transfer, target-state fidelity and long-time robustness. Extending the formalization from real symmetric maps acting on both components to arbitrary complex self-adjoint perturbations also remains open.

Ideal free storage already preserves the plane and norm, with known relative phase rotation at frequency 1/16 and ray return after 32π. Reuse these exact results.

- [ ] If needed, develop active refocusing, phase compensation or other storage protocols beyond the known free evolution. Compare the uniform-zero-potential model with the canonical plateau for the proposed storage protocol, retaining the central defect distinction.
- [ ] Investigate concrete onsite disorder, edge perturbations, imperfect addressing and mixing among equal-energy replicas; determine whether stronger local or distance-dependent bounds, target-state fidelity estimates or long-time bounds hold.
- [ ] Extend the gap-free leakage analysis to arbitrary complex self-adjoint perturbations, distinguishing this extension from the verified real symmetric class.
- [ ] Identify concrete obstructions, and only then consider the smallest additional static local intervention that resolves them. A plateau or a tuned well is not assumed necessary for remote control.

##### B3.1 — Cell selection under distributed perturbations

**Current research scope: B3.1.1–B3.1.2.** The remaining sub-milestones are prospective objectives. Can the freedom to choose among recurrent remote cells improve protection against a fixed perturbation, without changing the canonical plateau, adding static wells or assuming a positive spectral gap?

For a certified cell j, let Π_j project onto its two-state plane and Q_j = I − Π_j. For a fixed bounded real symmetric perturbation P, define ε_j = ‖Q_j P Π_j‖. The tenth theorem gives the leakage bound in terms of ε_j; it does not establish that this quantity can be made small by choosing a cell. Seek conditions under which, for every δ > 0, a recurrent cell j exists with ε_j < δ. For a prescribed finite separated family of N cells, investigate quantitative bounds on min_j ε_j as N increases; a fixed finite family need not permit arbitrarily small coupling.

**Research program.** The sub-milestones below range from basic protection mechanisms and obstructions to a possible quantitative geometric protection theorem. They are open research targets, not verified statements. B3.1.1–B3.1.2 are the designated scope of the current research cycle, not separate theorem candidates. Their numbering indicates logical organization, not a mandatory execution order. The main scientific prospect is to connect the internal geometry of recurrent cells to quantitative spatial availability and dynamical protection for fixed, distributed perturbations, particularly in B3.1.5–B3.1.6. Assess the literature before claiming a distinct contribution; a result need not be specific to this graph to be meaningful, but a new formalization alone does not establish novelty.

###### B3.1.1 — Exact protection against localized defects

**Foundation.** For a fixed bounded real symmetric perturbation supported on finitely many vertices or edges, use the established exact recurrence and spatial separation to seek arbitrarily many cells whose two-state supports avoid the defect region (including both endpoints of perturbed edges).

- [ ] Prove that the perturbation annihilates each selected plane and their finite direct sum; derive exact invariance and zero leakage for all times under the corresponding ideal dynamics with this fixed perturbation. No smallness assumption or positive spectral gap should be required. Distinguish this exact annihilation case from perturbations that merely preserve the plane but change its internal evolution.
- [ ] Establish the precise locality and separation assumptions. Investigate the extension to compact perturbations or perturbations decaying away from a finite region, distinguishing exact from approximate protection. These are useful baseline results, not by themselves a claim of scientific novelty.

###### B3.1.2 — Quantitative availability of protected cells

**From existence to spatial availability.** Let N(R) count a specified family of certified cells with pairwise disjoint supports in a physical disk of radius R (with a stated boundary convention). Investigate how many of them can remain protected after local defects are introduced.

- [ ] For onsite defects at m vertices, prove the elementary lower bound max(0, N(R) − m) on the number of unaffected cells. For edge defects, count the relevant endpoints or derive sharper bounds from the actual incidence geometry.
- [ ] Establish quantitative recurrence or packing estimates for the certified cells within a finite region; do not infer positive density or a recurrence rate from the existing arbitrary-distance replication theorem alone.
- [ ] Investigate conditions on the number, density and spatial distribution of defects under which a positive density of unaffected cells survives. Distinguish adversarial placement from statistical assumptions and individual-cell counts from disjoint selectable families.

###### B3.1.3 — Exact characterization of leakage coupling

**Local structure.** Exploit the two disjoint eight-vertex rings A_j and B_j, whose normalized compact modes have constant absolute amplitude 1/√8. For a real onsite multiplication perturbation p, the proposed identity is

```math
\varepsilon_j=\max\left\{\sqrt{\frac18\sum_{v\in A_j}(p(v)-\bar p_{A_j})^2},\sqrt{\frac18\sum_{v\in B_j}(p(v)-\bar p_{B_j})^2}\right\},
\qquad \bar p_S=\frac18\sum_{v\in S}p(v).
```

- [ ] Derive and formally verify this identity using the exact normalized modes and orthogonal projections. Characterize zero leakage coupling by constancy of p separately on each ring, allowing different constants on the two rings and arbitrary values outside their supports. Keep internal relative-phase errors distinct from leakage.
- [ ] For bounded symmetric finite-range edge perturbations, derive the two residual vectors Q_j P a_j and Q_j P b_j for the normalized modes a_j, b_j, using the actual edges, exterior neighborhoods and cancellation identities. Investigate the exact coupling through the largest eigenvalue of their two-by-two Gram matrix and characterize the local linear constraints for zero coupling.
- [ ] Seek sharp local estimates for combined onsite and edge perturbations. Identify which features follow from generic projection algebra and which require the particular graph geometry.

###### B3.1.4 — Obstructions and limits of cell selection

**Negative results are part of the objective.**

- [ ] Construct or rule out admissible bounded distributed perturbations for which every eligible recurrent cell has ε_j bounded below by the same positive constant. Examine onsite and finite-range edge classes separately.
- [ ] Distinguish selection after fixing P from guarantees uniform over a perturbation class. Specify which conditions are necessary, sufficient or sharp; infinite recurrence alone must not be treated as a proof of small coupling.
- [ ] For explicitly specified stochastic disorder, investigate small-coupling probabilities, dependence between cell neighborhoods and quantitative bounds for the minimum over N separated cells. Compare with elementary extreme-value estimates for independent samples; seek additional consequences specific to the graph rather than assuming they exist.

###### B3.1.5 — Geometry-induced protection under quasiperiodic perturbations

**Promising geometric direction.** Consider fixed nondecaying distributed onsite perturbations defined by p(v) = f(v_perp), where v_perp is the internal projection in the four-dimensional cut-and-project construction. Specify boundedness on the acceptance window, the allowed functions f, and the internal parameters for which the complete certified cell neighborhood recurs.

- [ ] Derive the dependence of the local coupling on the internal coordinate of the cell center using B3.1.3. Characterize internal parameters that yield zero or small coupling and prove that they can be approached by admissible recurrent cells. Establish the relevant patch acceptance region, rather than assuming every internal parameter is eligible.
- [ ] As a concrete candidate, investigate f(u) = a‖u − w‖² on the bounded internal window. Check whether each ring's internal offsets have equal lengths and suitable moment identities, and whether the necessary symmetry point lies in the admissible patch region. If so, derive the exact dependence of ε_j on the displacement from that point; otherwise identify the obstruction or a better justified perturbation class.
- [ ] Seek results stable under a meaningful class of perturbations, not merely a specially tuned example. Where possible extend to correlated onsite and edge perturbations respecting the cut-and-project structure. Compare with periodic lattices and other recurrent geometries to identify the actual mathematical distinction.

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

**B4 — Larger-support geometry.** The seventeen-site classification is complete. The remaining geometry task concerns larger supports.

- [ ] As a secondary geometry question, enumerate the next graph-distance shells and their full degrees, then test for other compact modes with exact boundary cancellation. A uniform degree alone does not establish an eigenvector. Treat exploratory calculations as unverified until proved.

#### B5 — Architecture decision and research assessment

**B5 — Architecture decision.** Arbitrary finite direct-sum preparation is registered as the ninth result. Scientific assessment remains separate from proof verification.

- [ ] Compare the natural nondegenerate architecture against the alternative engineered architecture below, based on proved results rather than assumed requirements. If an essential objective fails, investigate minimal modifications before pursuing distinct degenerate rest energies.
See [C3](research-roadmap.md#c3--independent-verification-and-scientific-assessment) for shared scientific assessment.

**Alternative engineered degenerate rest energies (deferred)**

**B5 — Deferred conditional branch, not an active sequence.** The alternative engineered construction remains an unresolved conditional branch. Its individual spectral isolation and stationary-ray storage targets are stronger and different from exact local addressing in the natural plateau. Pursue this route if the natural architecture proves insufficient for the chosen application, not by default.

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
