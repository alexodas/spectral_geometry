[↑ Back to table of contents](../README.md#table-of-contents) · [Research roadmap §5.11](research-roadmap.md#511-b1b5--natural-localized-state-architecture-current-direction) · [Track B roadmap](bright-spectral-splitting-roadmap.md)

# B1–B5 — Detailed bounded-plateau roadmap

**Track B — active research direction on the bounded plateau.** The optimal gap-free leakage proof program is complete; the next theorem has not yet been designated. The [tenth result](natural-optimal-leakage-palomar.md) is formally proved and independently compared but not registered in the Palomar Registry. Investigate how far the unchanged canonical plateau can support independently addressable localized two-state systems without additional static remote wells. Collective spectral protection and robustness are open; an individual gap from equal-energy replicas is impossible. The proved architecture is a direct sum of orthogonal subspaces of a single-particle space, not a tensor product. See [the bounded plateau result](../README.md#16-an-isolated-double-eigenvalue-without-global-confinement), [the compact-mode recurrence result](../README.md#17-exact-spatial-replication-of-compact-localized-eigenstates) and [the natural remote architecture and subsequent results](../README.md#18-exact-local-completeness-and-infinite-global-multiplicity-of-compact-eigenstates) for completed results. Track A remains paused and the confined-control objectives B6–B9 remain deferred. The next-step identifiers B1–B5 refer to the [general roadmap](research-roadmap.md#5-research-roadmap-and-open-questions).

## B3 — Remaining leakage and robustness questions

The priority leakage proof program is complete; see the verified results in [the optimal gap-free leakage result](../README.md#110-sharp-gap-free-leakage-bounds-and-exact-saturation-on-an-infinite-ammannbeenker-graph). The remaining mathematical questions concern physically restricted onsite and edge perturbations, distance-dependent transfer, target-state fidelity and long-time robustness (see B3 below). The exact saturating exchange is nonlocal. Extending the formalization to arbitrary complex self-adjoint perturbations rather than real symmetric maps acting on both components is also open. The tenth result is formally proved and independently compared but not registered in the Palomar Registry.

## Motivation and target architecture

Prioritize natural nondegenerate remote pairs on the existing plateau. Do not require engineered degeneracy unless a necessary objective cannot be met by the natural architecture. The central isolated double eigenvalue remains unchanged. The central plateau construction and exact recurrence are completed and documented in [the bounded plateau result](../README.md#16-an-isolated-double-eigenvalue-without-global-confinement), [the compact-mode recurrence result](../README.md#17-exact-spatial-replication-of-compact-localized-eigenstates), not in the active checklist.

## B1 — Collective spectral environment

**B1 — Collective spectral environment.** The same two natural energies have infinite multiplicity. Individual residual gaps are ruled out, and any collective residual bound is at most 1/16. No positive collective gap has been proved.

The exact internal splitting 1/16 is already established and is not a spectral gap.

- [ ] Determine whether E_A and E_B are isolated spectral points of infinite multiplicity, embedded or accumulation points; investigate gaps between or around them and the distance to the spectrum outside their **full** eigenspaces. No positive collective gap is assumed.
- [ ] Study the uniform bulk L and C I + L, the full canonical H_C and the finite-rank central defect separately. Establish any required essential-spectrum or bounded-inverse claims rigorously; the enclosure [C,C+1] does not imply an interval of spectrum or absence of internal gaps.
- [ ] Where appropriate, use exact local residuals, rigorous finite-region bounds, and full-space estimates with justified invertibility. Numerical spectra can guide conjectures but cannot certify absence of spectrum on the infinite graph.
Exact local reducing planes already give ideal invariance without an individual gap.

- [ ] If a positive collective gap is established, determine its scope, whether controls preserve it, and what additional protection it gives beyond the proved geometric invariance.

## B2 — Control strength and protection refinements

**B2 — Control strength and protection.** Ideal independent spatial addressing and finite-family reduction are proved. Energy selectivity is not required for those ideal protocols; what remains is quantitative refinement under spectral or nonideal constraints.

- [ ] Assess control strengths and any attainable protection against rigorously certified spectral bounds; analyze departures from ideal spatial selectivity.

## B2 — Weak-control preparation refinements

**B2 (continued) — Weak-control preparation.** Exact simultaneous finite-family preparation is proved with the natural rest drift included. Arbitrarily weak controls on the remote pairs are not established.

- [ ] Investigate arbitrary weakness of controls, pulse durations and any attainable spectral protection separately. Do not transfer the fifth registered theorem's prescribed gap fraction without proving appropriate hypotheses.

## B3 — Storage and perturbation refinements

**B3 — Storage and robustness.** Ideal free evolution and bounded finite-time perturbation estimates are proved. The sharp gap-free bounds and their nonlocal saturation are established in the scientific chapter. The remaining complementary questions concern practical mathematical storage strategies and stronger robustness.

Ideal free storage already preserves the plane and norm, with known relative phase rotation at frequency 1/16 and ray return after 32π. Reuse these exact results.

- [ ] If needed, develop active refocusing, phase compensation or other storage protocols beyond the known free evolution. Compare the uniform-zero-potential model with the canonical plateau for the proposed storage protocol, retaining the central defect distinction.
- [ ] Investigate concrete onsite disorder, edge perturbations, imperfect addressing and mixing among equal-energy replicas; determine whether stronger local or distance-dependent bounds, target-state fidelity estimates or long-time bounds hold.
- [ ] Extend the gap-free leakage analysis to arbitrary complex self-adjoint perturbations, distinguishing this extension from the verified real symmetric class.
- [ ] Identify concrete obstructions, and only then consider the smallest additional static local intervention that resolves them. A plateau or a tuned well is not assumed necessary for remote control.

### B3.1 — Cell selection under distributed perturbations

**Possible milestone within B3; not yet designated as the next theorem.** Can the freedom to choose among recurrent remote cells improve protection against a fixed perturbation, without changing the canonical plateau, adding static wells or assuming a positive spectral gap?

For a certified cell j, let Π_j project onto its two-state plane and Q_j = I − Π_j. For a fixed bounded real symmetric perturbation P, define ε_j = ‖Q_j P Π_j‖. The tenth theorem gives the leakage bound in terms of ε_j; it does not establish that this quantity can be made small by choosing a cell. Seek conditions under which, for every δ > 0, a recurrent cell j exists with ε_j < δ. For a prescribed finite separated family of N cells, investigate quantitative bounds on min_j ε_j as N increases; a fixed finite family need not permit arbitrarily small coupling.

- [ ] Start with bounded distributed onsite disorder and bounded symmetric finite-range edge perturbations, keeping the perturbation fixed before selecting the cell. Derive local expressions or sharp estimates for ε_j from the actual compact ring modes, their neighborhoods and boundary cancellation.
- [ ] Identify deterministic conditions and, where appropriate, explicitly specified stochastic assumptions that permit arbitrarily small coupling, together with quantitative finite-family estimates and counterexamples where every eligible cell has coupling bounded away from zero. Distinguish selecting a cell for a fixed perturbation from uniform guarantees over a perturbation class.
- [ ] Seek a substantive consequence of the Ammann–Beenker geometry and exact recurrence beyond generic Hilbert-space projection bounds, compact perturbations or the elementary avoidance of finite-support defects. Compare with relevant literature under C3 before asserting novelty.
- [ ] Translate any established coupling estimates into finite-time leakage and retention guarantees using the tenth theorem. Keep leakage distinct from internal phase errors and target-state fidelity; do not infer physical qubit implementation or long-time protection.

## B4 — Larger compact-support geometry

**B4 — Larger-support geometry.** The seventeen-site classification is complete. The remaining geometry task concerns larger supports.

- [ ] As a secondary geometry question, enumerate the next graph-distance shells and their full degrees, then test for other compact modes with exact boundary cancellation. A uniform degree alone does not establish an eigenvector. Treat exploratory calculations as unverified until proved.

## B5 — Architecture decision and research assessment

**B5 — Architecture decision.** Arbitrary finite direct-sum preparation is registered as the ninth result. Scientific assessment remains separate from proof verification.

- [ ] Compare the natural nondegenerate architecture against the alternative engineered architecture below, based on proved results rather than assumed requirements. If an essential objective fails, investigate minimal modifications before pursuing distinct degenerate rest energies.
- [ ] **C3 (shared scientific assessment).** Examine related literature and assess the [ninth registered result](natural-finite-preparation-palomar.md) and [tenth independently compared result](natural-optimal-leakage-palomar.md), including precedents for subspace speed limits and the specific infinite-graph realization, without claiming priority or hardware feasibility. See the common assessment obligations in [§5.9](research-roadmap.md#59-c3--independent-verification-and-scientific-assessment).

## B5 — Alternative engineered degenerate rest energies (deferred)

**B5 — Deferred conditional branch, not an active sequence.** The alternative engineered construction remains an unresolved conditional branch. Its individual spectral isolation and stationary-ray storage targets are stronger and different from exact local addressing in the natural plateau. Pursue this route if the natural architecture proves insufficient for the chosen application, not by default.

![Conceptual energy diagram of two individually protected localized qubits below the bulk spectral enclosure](figures/alternative-protected-pairs.svg)

*Figure — Alternative engineered target, not yet proved: two degenerate pairs at distinct rest energies below the bulk enclosure, with individual positive spectral windows. This is not the energy diagram of the current natural plateau pairs.*

### B5.1 — Two degenerate pairs at distinct rest energies

- [ ] Construct central and remote pairs with disjoint support and
  energies E_0 ≠ E_1. For a translated A/B patch, a candidate onsite
  assignment on the two rings is E_j−3/16 and E_j−1/4, respectively.
  Prove the full eigenvector equations, not just compressed ones.
- [ ] Explore choosing E_j below C with appropriate local wells and
  exterior barriers; keeping a pure plateau without local tuning
  cannot in general produce the desired distinct degenerate pairs.
- [ ] Preserve the original central energy E_0 = 13/4 + sqrt(2)
  if possible. The chosen construction must be justified, not assumed.

### B5.2 — Individual full-spectrum isolation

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

### B5.3 — Independent local controls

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

### B5.4 — Protected arbitrary-target preparation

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

### B5.5 — Switch-off and storage

- [ ] Prove that both levels of each pair coincide again at E_j
  when its ideal controls are off, with no residual control.
- [ ] Prove that each prepared ray is stationary under the rest
  Hamiltonian, up to exp(−i E_j t). Different E_j can generate
  relative phases between planes in a global direct-sum state.
  This is ideal storage, not a noise-resilience theorem.

### B5.6 — Arbitrary finite architecture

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

## Working order and boundaries

Subject to a separate research-priority decision, consider B1, then B2–B3; B3.1 is a possible specific milestone within B3. Pursue B4 as a secondary question. B5 is an architecture decision rather than a default construction program. Revisit the engineered route only if a necessary requirement fails on the natural plateau. Do not transfer compact-resolvent hypotheses from the confined model to the bounded model, or equate direct-sum systems with tensor-product qubits.
