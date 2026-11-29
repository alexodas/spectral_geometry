[↑ Back to table of contents](../README.md#table-of-contents) · [Research roadmap §5.11](research-roadmap.md#511-l9--independently-controllable-spectrally-protected-localized-qubits-open) · [Track B roadmap](bright-spectral-splitting-roadmap.md) · [Historical L9 roadmap](multi-qubit-roadmap-history.md)

# L9 — Independently controllable spectrally protected localized qubits

**Track B — active research direction on the bounded plateau.** The optimal gap-free leakage proof program is complete; the next theorem has not yet been designated. The [tenth candidate](natural-optimal-leakage-palomar.md) passed independent comparison; final documentation review precedes submission. Investigate how far the unchanged canonical plateau can support independently addressable localized two-state systems without additional static remote wells. Collective spectral protection and robustness are open; an individual gap from equal-energy replicas is impossible. The proved architecture is a direct sum of orthogonal subspaces of a single-particle space, not a tensor product. See [the bounded plateau result](../README.md#16-an-isolated-double-eigenvalue-without-global-confinement), [the compact-mode recurrence result](../README.md#17-exact-spatial-replication-of-compact-localized-eigenstates) and [the natural remote architecture and subsequent results](../README.md#18-exact-local-completeness-and-infinite-global-multiplicity-of-compact-eigenstates) for completed results. The original Track A, L6 and L8b–L8e objectives remain paused or deferred. The current next-step identifiers B1–B5 refer to the [general roadmap](research-roadmap.md#5-research-roadmap-and-open-questions); the L9 section numbers retain their historical meaning.

<a id="priority-research-question--optimal-gap-free-leakage"></a>

## Remaining leakage and robustness questions

The priority leakage proof program is complete; see the verified results in [the optimal gap-free leakage result](../README.md#110-sharp-gap-free-leakage-bounds-and-exact-saturation-on-an-infinite-ammannbeenker-graph). The remaining mathematical questions concern physically restricted onsite and edge perturbations, distance-dependent transfer, target-state fidelity and long-time robustness (see L9.7 below). The exact saturating exchange is nonlocal. Extending the formalization to arbitrary complex self-adjoint perturbations rather than real symmetric maps acting on both components is also open. The tenth candidate passed independent comparison; registry review and registration remain outstanding.

## Motivation and target architecture

Prioritize natural nondegenerate remote pairs on the existing plateau. Do not require engineered degeneracy unless a necessary objective cannot be met by the natural architecture. The central isolated double eigenvalue remains unchanged. L9.1 and L9.2 are completed and retained in [the bounded plateau result](../README.md#16-an-isolated-double-eigenvalue-without-global-confinement), [the compact-mode recurrence result](../README.md#17-exact-spatial-replication-of-compact-localized-eigenstates) and the historical roadmap, not in the active checklist.

<a id="l93--natural-plateau-pairs-exact-energies-and-local-completeness"></a>

## L9.3 — Larger compact-support geometry

**B4 — Larger-support geometry.** The seventeen-site classification is complete. The remaining geometry task concerns larger supports.

- [ ] As a secondary geometry question, enumerate the next graph-distance shells and their full degrees, then test for other compact modes with exact boundary cancellation. A uniform degree alone does not establish an eigenvector. Treat exploratory calculations as unverified until proved.

<a id="l94--spectral-environment-and-the-limits-of-protection"></a>

## L9.4 — Collective spectral environment

**B1 — Collective spectral environment.** The same two natural energies have infinite multiplicity. Individual residual gaps are ruled out, and any collective residual bound is at most 1/16. No positive collective gap has been proved.

The exact internal splitting 1/16 is already established and is not a spectral gap.

- [ ] Determine whether E_A and E_B are isolated spectral points of infinite multiplicity, embedded or accumulation points; investigate gaps between or around them and the distance to the spectrum outside their **full** eigenspaces. No positive collective gap is assumed.
- [ ] Study the uniform bulk L and C I + L, the full canonical H_C and the finite-rank central defect separately. Establish any required essential-spectrum or bounded-inverse claims rigorously; the enclosure [C,C+1] does not imply an interval of spectrum or absence of internal gaps.
- [ ] Where appropriate, use exact local residuals, rigorous finite-region bounds, and full-space estimates with justified invertibility. Numerical spectra can guide conjectures but cannot certify absence of spectrum on the infinite graph.
Exact local reducing planes already give ideal invariance without an individual gap.

- [ ] If a positive collective gap is established, determine its scope, whether controls preserve it, and what additional protection it gives beyond the proved geometric invariance.

<a id="l95--local-addressing-without-additional-static-wells"></a>

## L9.5 — Control strength and protection refinements

**B2 — Control strength and protection.** Ideal independent spatial addressing and finite-family reduction are proved. Energy selectivity is not required for those ideal protocols; what remains is quantitative refinement under spectral or nonideal constraints.

- [ ] Assess control strengths and any attainable protection against rigorously certified spectral bounds; analyze departures from ideal spatial selectivity.

<a id="l96--exact-preparation-under-the-natural-energy-splitting"></a>

## L9.6 — Weak-control preparation refinements

**B2 (continued) — Weak-control preparation.** Exact simultaneous finite-family preparation is proved with the natural rest drift included. Arbitrarily weak controls on the remote pairs are not established.

- [ ] Investigate arbitrary weakness of controls, pulse durations and any attainable spectral protection separately. Do not transfer the fifth registered theorem's prescribed gap fraction without proving appropriate hypotheses.

<a id="l97--free-evolution-storage-and-perturbations"></a>

## L9.7 — Storage and perturbation refinements

**B3 — Storage and robustness.** Ideal free evolution and bounded finite-time perturbation estimates are proved. The sharp gap-free bounds and their nonlocal saturation are established in the scientific chapter. The remaining complementary questions concern practical mathematical storage strategies and stronger robustness.

Ideal free storage already preserves the plane and norm, with known relative phase rotation at frequency 1/16 and ray return after 32π. Reuse these exact results.

- [ ] If needed, develop active refocusing, phase compensation or other storage protocols beyond the known free evolution. Compare the uniform-zero-potential model with the canonical plateau for the proposed storage protocol, retaining the central defect distinction.
- [ ] Investigate concrete onsite disorder, edge perturbations, imperfect addressing and mixing among equal-energy replicas; determine whether stronger local or distance-dependent bounds, target-state fidelity estimates or long-time bounds hold.
- [ ] Extend the gap-free leakage analysis to arbitrary complex self-adjoint perturbations, distinguishing this extension from the verified real symmetric class.
- [ ] Identify concrete obstructions, and only then consider the smallest additional static local intervention that resolves them. A plateau or a tuned well is not assumed necessary for remote control.

<a id="l98--arbitrary-finite-natural-architecture-and-decision-point"></a>

## L9.8 — Architecture decision and research assessment

**B5 — Architecture decision.** Arbitrary finite direct-sum preparation is registered as the ninth result. Scientific assessment remains separate from proof verification.

- [ ] Compare the natural nondegenerate architecture against the alternative engineered architecture below, based on proved results rather than assumed requirements. If an essential objective fails, investigate minimal modifications before pursuing distinct degenerate rest energies.
- [ ] **C3 (shared scientific assessment).** Examine related literature and assess the [ninth registered result](natural-finite-preparation-palomar.md) and [tenth independently compared result](natural-optimal-leakage-palomar.md), including precedents for subspace speed limits and the specific infinite-graph realization, without claiming priority or hardware feasibility. See the common assessment obligations in [§5.9](research-roadmap.md#59-independent-statement-verification-and-research-interest-assessment).

## Alternative architecture — engineered degenerate rest energies (deferred)

**B5 — Deferred conditional branch, not an active sequence.** The previous L9.3–L9.8 proposal is retained here in full. Its individual spectral isolation and stationary-ray storage targets are stronger and different from exact local addressing in the natural plateau. Pursue this route if the natural architecture proves insufficient for the chosen application, not by default.

![Conceptual energy diagram of two individually protected localized qubits below the bulk spectral enclosure](figures/l9-two-protected-qubits.svg)

*Figure — Alternative engineered target, not yet proved: two degenerate pairs at distinct rest energies below the bulk enclosure, with individual positive spectral windows. This is not the energy diagram of the current natural plateau pairs.*

### Alternative L9.3 — Two degenerate pairs at distinct rest energies

- [ ] Construct central and remote pairs with disjoint support and
  energies E_0 ≠ E_1. For a translated A/B patch, a candidate onsite
  assignment on the two rings is E_j−3/16 and E_j−1/4, respectively.
  Prove the full eigenvector equations, not just compressed ones.
- [ ] Explore choosing E_j below C with appropriate local wells and
  exterior barriers; keeping a pure plateau without local tuning
  cannot in general produce the desired distinct degenerate pairs.
- [ ] Preserve the original central energy E_0 = 13/4 + sqrt(2)
  if possible. The chosen construction must be justified, not assumed.

### Alternative L9.4 — Individual full-spectrum isolation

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

### Alternative L9.5 — Independent local controls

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

### Alternative L9.6 — Protected arbitrary-target preparation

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

### Alternative L9.7 — Switch-off and storage

- [ ] Prove that both levels of each pair coincide again at E_j
  when its ideal controls are off, with no residual control.
- [ ] Prove that each prepared ray is stationary under the rest
  Hamiltonian, up to exp(−i E_j t). Different E_j can generate
  relative phases between planes in a global direct-sum state.
  This is ideal storage, not a noise-resilience theorem.

### Alternative L9.8 — Arbitrary finite architecture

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

After the documentation review, and subject to a separate research-priority decision, consider B1, then B2–B3; pursue B4 as a secondary question. B5 is an architecture decision rather than a default construction program. Revisit the engineered route only if a necessary requirement fails on the natural plateau. Do not transfer compact-resolvent hypotheses from the confined model to the bounded model, or equate direct-sum systems with tensor-product qubits.

## Historical references

<a id="l91--bounded-plateau-model"></a>

[L9.1 — Bounded plateau model (completed)](multi-qubit-roadmap-history.md#l91--bounded-plateau-model)

<a id="l92--recurrence-of-compact-mode-patches"></a>

[L9.2 — Recurrence of compact-mode patches (completed)](multi-qubit-roadmap-history.md#l92--recurrence-of-compact-mode-patches)

The [complete historical roadmap](multi-qubit-roadmap-history.md) preserves all earlier results, figures, and checklists.
