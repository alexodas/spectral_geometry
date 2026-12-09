> **Historical record — not an active roadmap.** Chapter and section numbers in this archive use the original numbering; links to current scientific chapters retain compatible anchors. This preserves the earlier cumulative document, including completed checklists and the historical wording of research goals. For current objectives, see [the active roadmap](multi-qubit-roadmap.md).

[↑ Back to table of contents](../README.md#table-of-contents) · [Track B roadmap](bright-spectral-splitting-roadmap.md) · [Research roadmap §6.10](research-roadmap-history.md#610-l9--independently-controllable-spectrally-protected-localized-qubits-open)

# L9 — Independently controllable spectrally protected localized qubits

**Status: active research; L9.1 bounded plateau isolation registered; L9.2 compact-mode replication registered; natural finite direct-sum architecture and bounded finite-time stability Lean-verified; collective spectral protection and robustness questions open.** This is the active Track B
direction. Track A (spectral geometry and analytic zeros), the original
L6 single-edge approximate preparation, and L8b–L8e imperfect-control
research are preserved but deferred. All seven Palomar registrations and
the original confined Hamiltonian remain unchanged.

## Motivation and target architecture

The fifth registered result, [PALOMAR-2026-11-27-000003 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-27-000003&version=1),
establishes exact preparation from dark with arbitrarily weak ideal
controls, zero leakage and a prescribed fraction of the certified gap
on the original infinite confined graph (§4.111).

The immediate goal is to understand how far the **existing canonical plateau Hamiltonian** can take us without adding any new static onsite correction in a remote cell. The original tuned central pair, with its verified isolated double eigenvalue and gap, is preserved. In the constant exterior, the recurrent A/B configurations instead offer natural two-level systems with distinct energies. The subsequent verified natural architecture analyzes these directly, without making each remote pair statically degenerate.

The initial targets of one and two well-separated remote cells have been extended to arbitrary finite certified families of independently addressable two-state planes, with exact simultaneous preparation. The full spectral and robustness targets remain open. Orthogonal subspaces of a single-particle Hilbert space form a direct sum, not an N-qubit tensor product. Neither entanglement, a uniform protection gap as N grows, nor experimental feasibility is asserted.

The earlier engineered architecture with distinct degenerate rest energies is retained below as an alternative, not a prerequisite. The current analysis does not change the seven registered results.

## L9.1 — Bounded plateau model

- [x] Introduce a separate bounded onsite potential
  V_R(x) = 1 + min(|p(x)|², R²), with plateau C = 1 + R²,
  preserving the original definitions and the central first-ring
  crossing correction t* = 17/16 + sqrt(2).
- [x] Choose R large enough to preserve both central compact-mode
  equations; distinguish preservation of those eigenvectors from
  preservation of the original exact multiplicity and gap.
- [x] Prove boundedness, symmetry/self-adjointness on the full real
  Hilbert space and equality of the natural domain with the entire space.
- [x] Prove real bounded-inverse spectral isolation of the crossing,
  without assuming compact resolvent or eigenvalue exhaustion.
  Complexification is a separate extension if needed.
- [x] Establish the bulk enclosure sigma(C I + B) ⊆ [C,C+1] using the
  verified positivity and norm bound of the interaction B. Prove the
  appropriate finite-rank perturbation/essential-spectrum statements
  if needed; do not assume that the bulk fills the interval or is
  absolutely continuous.

**Verified foundation.** [`AmmannBeenkerPlateauOperator.lean`](../SpectralGeometry/AmmannBeenkerPlateauOperator.lean)
constructs the bounded self-adjoint real Hamiltonian for every height
C >= 1. The canonical height C = 4 + 4 alpha (alpha = sqrt(2)/2)
preserves the original potential on all seventeen central vertices
and is exactly constant everywhere else. The operator norm is at most
C + 1 + |t*|. The verified
[`AmmannBeenkerPlateauCrossing.lean`](../SpectralGeometry/AmmannBeenkerPlateauCrossing.lean)
transfers the original full-space action on centrally supported states
for C >= 5 and preserves both independent compact eigenvectors at
crossingEnergy. The verified module
[`AmmannBeenkerPlateauResidual.lean`](../SpectralGeometry/AmmannBeenkerPlateauResidual.lean),
uses the central 1/24 bound, exterior barrier 2 and boundary coupling
1/4 to derive ||x|| <= 122 ||(H_C - E*)x|| for orthogonal states on
the old dense natural domain when C >= canonicalPlateauHeight.
The verified [`AmmannBeenkerPlateauMultiplicity.lean`](../SpectralGeometry/AmmannBeenkerPlateauMultiplicity.lean)
extends this bound to the entire Hilbert space using density and
continuity of the compact projection, then identifies the full
crossing eigenspace with the two-dimensional compact plane.
The full-space estimate and exact geometric multiplicity two are now
Lean-verified. The verified modules
[`BoundedSelfAdjointInverse.lean`](../SpectralGeometry/BoundedSelfAdjointInverse.lean)
and [`AmmannBeenkerPlateauSpectrum.lean`](../SpectralGeometry/AmmannBeenkerPlateauSpectrum.lean)
use closed range, self-adjointness and the reducing compact projection
to obtain bounded invertibility of the regularized residual and
exclude every different real spectral energy at distance < 1/122.
These full real spectral results are Lean-verified. The verified
[`AmmannBeenkerPlateauBulk.lean`](../SpectralGeometry/AmmannBeenkerPlateauBulk.lean)
proves the uniform bulk enclosure, finite-rank defect of rank at most
17 and a bundled isolated-double-eigenvalue theorem. No claim about the exact essential spectrum is made.

The sixth registered result focuses on the concrete
bounded plateau model, exact double eigenvalue, full real spectral
gap and finite-rank bulk comparison. Aim for the Registry's preferred
300-line / 32 KiB Challenge review surface using standalone concrete
coordinate definitions; the hard limits are 1,000 lines / 100 KiB.
The standalone Challenge contains 281 lines and 12547 UTF-8 bytes. All 13 selected propositions passed independent Comparator verification with the Lean default, NanoDa and con-ron kernels. Palomar mechanical verification and Challenge renderability passed, and the automated editorial review identified no blocking problem. Registered on 27 November 2026 as [PALOMAR-2026-11-27-000042 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-27-000042&version=1). All earlier registered packages remain unchanged.

## L9.2 — Recurrence of compact-mode patches

**Verified recurrence and finite separation (§4.113).** [`AmmannBeenkerPatchRecurrence.lean`](../SpectralGeometry/AmmannBeenkerPatchRecurrence.lean) proves exact boundary avoidance, eventual preservation of all admission and exclusion decisions in any finite lift set, and arbitrary finite families of remote mutually separated centers with disjoint translated lift sets. Full Lean verification and independent comparison of the seventh registered result passed. The concrete two-step candidate neighborhood and full neighbor correspondence in [`AmmannBeenkerPatchNeighborhood.lean`](../SpectralGeometry/AmmannBeenkerPatchNeighborhood.lean) are now Lean-verified. Full-graph compact-mode transfer is Lean-verified in [`AmmannBeenkerTranslatedModes.lean`](../SpectralGeometry/AmmannBeenkerTranslatedModes.lean); preservation of inner products and the bundled finite family theorem are Lean-verified in [`AmmannBeenkerReplicatedPairs.lean`](../SpectralGeometry/AmmannBeenkerReplicatedPairs.lean).

- [x] Prove recurrence for the exact cut-and-project window and lattice
  coordinates of the implemented graph, for any finite lift set.
- [x] Prove arbitrary finite families with separated centers and disjoint
  complete translated lift sets.
- [x] Certify the concrete candidate neighborhood pattern, including all
  neighboring sites required for cancellation and control.
- [x] Construct arbitrarily many mutually separated translated
  patches outside a prescribed radius, with disjoint supports and
  control neighborhoods. A finite patch illustration is not a proof.
- [x] Transfer the full-space compact-mode equations
  L a_j = (3/16) a_j and L b_j = (1/4) b_j.
- [x] Certify preservation of orthogonality and squared norms 8. On a uniform plateau their verified energies
  are C+3/16 and C+1/4, respectively, not a degenerate pair.
  Infinite multiplicity at both energies is now Lean-verified (L9.4).

The bundled theorem `exact_recurrent_compact_mode_pairs` certifies 2N mutually orthogonal nonzero compact eigenvectors with disjoint complete candidate neighborhoods for arbitrary finite N. All 16 selected propositions passed independent comparison with the Lean default, NanoDa and con-ron kernels; the seventh result is registered as [PALOMAR-2026-11-27-000067 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-27-000067&version=1).

## L9.3 — Natural plateau pairs: exact energies and local completeness

**Core L9.3 verified: transfer and exact local classification on the actual remote plateau.** Keep the canonical Hamiltonian from §4.112 fixed: H_C = L + V_eff, where V_eff includes the original first-ring correction and equals C = 4 + 2 sqrt(2) off the central seventeen-site sector. L = (D - A)/16, with D the full graph degree diagonal and A the adjacency matrix. No remote wells or additional static onsite terms are introduced.

The registered L9.2 theorem gives A/B compact eigenvectors a_j, b_j of L at 3/16 and 1/4, respectively, with squared norms eight and pairwise orthogonality. Whenever a translated patch is disjoint from the central defect, multiplication by V_eff on its supported vectors is exactly multiplication by C. Thus the following identities are direct mathematical consequences of the existing results, now consolidated in Lean-verified declarations (not separately registered):

```math
H_C a_j=(C+3/16)a_j,\qquad H_C b_j=(C+1/4)b_j.
```

Here E_A = C + 3/16 and E_B = C + 1/4 are independent of j, and E_B - E_A = 1/16. In a globally uniform model C I + L, changing C only shifts the spectrum and contributes a common dynamical phase; C = 0 gives L itself. The canonical H_C is different from C I + L at its central defect, which must be included in any global spectral or dynamical argument.

- [x] Formalize the full-space transfer to the canonical plateau and exact orthogonality for arbitrary finite families outside the defect. Preserve the central pair at E*. The new [`AmmannBeenkerNaturalPlateauPairs.lean`](../SpectralGeometry/AmmannBeenkerNaturalPlateauPairs.lean) implements the exterior-support annihilation of the defect, exact bulk agreement, energy shift, radius-four separation and the bundled finite-family theorem `exact_recurrent_natural_plateau_pairs`. Full Lean verification passed (130 modules); the 16 previously selected Comparator propositions also passed.
- [x] Classify the supported eigenvectors on the exact seventeen-site cell, using the full degree diagonal, its finite interior block, and all exterior cancellation equations. Equivalently, for a supported eigenvector x, require both the interior eigenvalue equation and zero boundary coupling. Do not infer completeness from the finite principal block alone. The new [AmmannBeenkerNaturalCellCompleteness.lean](../SpectralGeometry/AmmannBeenkerNaturalCellCompleteness.lean) implements the eight exterior witnesses, alternating amplitude constraints, and classification at every real energy for the original cell under L. Full Lean verification passed (131 modules). Reverse translation and remote plateau classification are implemented in [AmmannBeenkerNaturalRemoteCompleteness.lean](../SpectralGeometry/AmmannBeenkerNaturalRemoteCompleteness.lean), with full Lean verification passed (132 modules).
- [x] Determine whether the only supported eigenvectors, across all energies, are scalar multiples of A or B, and whether each supported eigenspace at E_A or E_B has dimension one. If true, their span is exactly the two-dimensional space generated by eigenvectors supported in the cell. This is not an eigenspace of multiplicity two at a single energy. For the original cell under L, Lean now proves that every nonzero supported eigenvector is a nonzero scalar multiple of A at 3/16 or B at 1/4; no other energy or direction is possible. The classification for the actual remote plateau is also Lean-verified.
- [x] Transfer the classification to all exact recurrent patches via the existing neighborhood equivalence. Record the scope explicitly: support inside this cell is not the same as localization in a larger region or the dimension of a full-graph eigenspace.
- [ ] As a secondary geometry question, enumerate the next graph-distance shells and their full degrees, then test for other compact modes with exact boundary cancellation. A uniform degree alone does not establish an eigenvector. Treat exploratory calculations as unverified until proved.

## L9.4 — Spectral environment and the limits of protection

- [x] Formalize the consequence of arbitrary finite orthogonal replicas: each of E_A and E_B has infinite-dimensional eigenspace in the full canonical plateau operator and in the uniform bulk (at the corresponding energies). The new [AmmannBeenkerNaturalMultiplicity.lean](../SpectralGeometry/AmmannBeenkerNaturalMultiplicity.lean) proves infinite-dimensionality for both full eigenspaces of the actual plateau and any uniform bulk (including zero height); full Lean verification passed (133 modules). In particular, no individual remote two-state plane can have a positive full-spectrum separation from its entire orthogonal complement: that complement contains other eigenvectors at both energies. 
- [x] Certify explicit orthogonal partners for every prescribed recurring cell, at arbitrary separation, and the impossibility of a positive residual lower bound on the entire complement at either natural energy. Implemented in [AmmannBeenkerNaturalIsolationObstruction.lean](../SpectralGeometry/AmmannBeenkerNaturalIsolationObstruction.lean), full Lean verification passed (134 modules). Collective isolation of the full eigenspaces is not excluded.
- [x] Establish exact uniform spectral translation and equivalence of collective residual bounds at the shifted energy; bound any canonical collective residual gap by 1/16 using the other full eigenspace. Proved in [AmmannBeenkerNaturalCollectiveSpectrum.lean](../SpectralGeometry/AmmannBeenkerNaturalCollectiveSpectrum.lean), full Lean verification passed (135 modules). A positive lower bound or a proof of accumulation remains open.
- [ ] Distinguish the exact internal level splitting 1/16 from spectral gaps. Determine whether E_A and E_B are isolated spectral points of infinite multiplicity, embedded or accumulation points; investigate gaps between or around them and the distance to the spectrum outside their **full** eigenspaces. No positive collective gap is assumed.
- [x] Certify that every canonical plateau eigenspace at a real bulk resolvent energy has dimension at most the rank of the central defect, hence at most seventeen; in particular every infinite-dimensional plateau eigenspace lies at a bulk spectral point. Proved in [AmmannBeenkerNaturalDefectComparison.lean](../SpectralGeometry/AmmannBeenkerNaturalDefectComparison.lean), full Lean verification passed (136 modules). This does not identify the essential spectrum or resolve gaps inside the enclosure.
- [ ] Study the uniform bulk L and C I + L, the full canonical H_C and the finite-rank central defect separately. Establish any required essential-spectrum or bounded-inverse claims rigorously; the enclosure [C,C+1] does not imply an interval of spectrum or absence of internal gaps.
- [ ] Where appropriate, use exact local residuals, rigorous finite-region bounds, and full-space estimates with justified invertibility. Numerical spectra can guide conjectures but cannot certify absence of spectrum on the infinite graph.
- [ ] Identify what protection is available through exact local reducing planes even if a global gap is impossible for an individual cell. If a collective spectral gap exists, determine its scope and whether controls preserve it.

## L9.5 — Local addressing without additional static wells

**Core ideal selectivity verified; refinements open.** The unresolved collective spectral gap question in L9.4 is retained, not assumed or declared solved. Ideal exact control has been established independently of it. The translated first-ring onsite projection and eight matched-edge corrections, geometry, and exact full-space two-mode action are Lean-verified in [AmmannBeenkerNaturalRemoteControls.lean](../SpectralGeometry/AmmannBeenkerNaturalRemoteControls.lean) (137 modules). The spatial selectivity, independently weighted finite-family operator and reducing-complement statements are Lean-verified in [AmmannBeenkerNaturalControlSelectivity.lean](../SpectralGeometry/AmmannBeenkerNaturalControlSelectivity.lean) (138 modules). Sharp control norms and exact drift compensation are Lean-verified in [AmmannBeenkerNaturalControlNorms.lean](../SpectralGeometry/AmmannBeenkerNaturalControlNorms.lean) (139 modules).

- [x] Translate the existing first-ring onsite control R_j and eight-edge matching control M_j to a remote recurrent cell. Prove the exact full-space actions, boundedness, norms and reducing-plane identities on the normalized A/B basis, including boundary and exterior action.
- [x] Derive the local driven two-state matrix with its nondegenerate rest drift diag(E_A,E_B): [[E_A+δ+η,−η],[−η,E_B+η]], verified on the full real Hilbert space.
- [x] Check independently whether the available controls generate the required two-state rotations; the compensated rotation identities and arbitrary target reachability from dark are Lean-verified.
- [x] Prove that local controls on one cell annihilate every other selected plane, including the central plane when the neighborhoods are disjoint. Prove joint reduction of the chosen finite family and its common orthogonal complement, with exact selectivity even when different cells share the same energies.
- [ ] Determine whether energy-selective addressing is unnecessary under ideal spatially local controls; assess control strengths against any spectral bounds that can actually be certified.

## L9.6 — Exact preparation under the natural energy splitting

**Core finite-family preparation verified; weak-control refinements open.** [AmmannBeenkerNaturalPairDynamics.lean](../SpectralGeometry/AmmannBeenkerNaturalPairDynamics.lean) certifies exact bounded-operator real/imaginary Schroedinger trajectories for free evolution, pure onsite detuning and compensated inter-ring pulses, with normalization, support and relative phase identities (140 modules). The continuous three-pulse protocol, its support, conserved norm and differential equations on the three open intervals are Lean-verified in [AmmannBeenkerNaturalPulseComposition.lean](../SpectralGeometry/AmmannBeenkerNaturalPulseComposition.lean) (141 modules). The actual compensated rotation matrices, their phase-retaining endpoint and the bundled arbitrary normalized target preparation theorem from dark are Lean-verified in [AmmannBeenkerNaturalExactPreparation.lean](../SpectralGeometry/AmmannBeenkerNaturalExactPreparation.lean) (142 modules). The common-Hamiltonian trajectory lifting, exact spectator dynamics and sums of independently driven trajectories are Lean-verified in [AmmannBeenkerNaturalFamilyDynamics.lean](../SpectralGeometry/AmmannBeenkerNaturalFamilyDynamics.lean) (143 modules). [AmmannBeenkerNaturalTwoCellPreparation.lean](../SpectralGeometry/AmmannBeenkerNaturalTwoCellPreparation.lean) certifies normalized weighted two-cell simultaneous preparation with independent local phases and a common Hamiltonian (144 modules). [AmmannBeenkerNaturalFinitePreparation.lean](../SpectralGeometry/AmmannBeenkerNaturalFinitePreparation.lean) certifies the finite-family extension by orthogonal norm accounting and finite sums of solutions (145 modules). The compensated route is not an arbitrarily weak control protocol.

- [x] Construct a rigorous protocol reaching any normalized complex superposition in one remote A/B plane from a specified initial state, up to global phase, with the 1/16 drift included.
- [x] Prove normalization, continuous full-space trajectories, the Schrödinger equations on open pulse intervals and exactly zero leakage, including switching times.
- [ ] Investigate arbitrary weakness of controls, pulse durations and any attainable spectral protection separately. Do not transfer the fifth registered theorem's prescribed gap fraction without proving appropriate hypotheses.
- [x] Demonstrate preparation of one plane while other selected cells undergo only their known free evolution, at the level of the common-Hamiltonian equations. Two independent driven trajectories admit a certified simultaneous three-interval preparation; sequential schedules are not required for this result.

## L9.7 — Free evolution, storage and perturbations

**Core storage and finite-time stability verified; long-time robustness open.** [AmmannBeenkerNaturalStorage.lean](../SpectralGeometry/AmmannBeenkerNaturalStorage.lean) certifies free evolution in the same coordinates as preparation, a continuous preparation-to-storage trajectory with the actual unperturbed Hamiltonian after the last switch, and exact return of the prepared ray after a relative period of 32*pi (146 modules). [AmmannBeenkerNaturalDynamicalStability.lean](../SpectralGeometry/AmmannBeenkerNaturalDynamicalStability.lean) certifies conservation for symmetric bounded dynamics and a conditional gap-independent squared-distance estimate 2*||P||*time (147 modules). [AmmannBeenkerNaturalQuadraticStability.lean](../SpectralGeometry/AmmannBeenkerNaturalQuadraticStability.lean) certifies the stronger estimate ||P||²*time² via a regularized square-root comparison (148 modules). [AmmannBeenkerNaturalLeakage.lean](../SpectralGeometry/AmmannBeenkerNaturalLeakage.lean) implements the exact remote-plane projection, nearest-plane identity and conditional quadratic leakage and retained-weight bounds, now Lean-verified (149 modules). [AmmannBeenkerNaturalBoundedEvolution.lean](../SpectralGeometry/AmmannBeenkerNaturalBoundedEvolution.lean) implements the full bounded evolution by an operator exponential on the product of real Hilbert spaces, and the corresponding leakage and retention bounds for the constructed perturbed solution, now Lean-verified (150 modules). No uniform-in-time disorder protection is inferred. Completion still requires concrete replica-mixing and local-error examples, a uniform-zero-potential comparison, and a justified assessment of static interventions.

- [x] With controls off, derive the exact evolution in a remote plane: its A/B amplitudes acquire phases exp(-i E_A t) and exp(-i E_B t). The relative phase rotates at angular frequency 1/16 in units with hbar = 1. There is no spreading under exact rest evolution, but a general superposition is not a stationary ray.
- [ ] Study known-phase tracking, refocusing or other storage strategies if needed. Compare the uniform-zero-potential model with the canonical plateau, retaining the central defect distinction.
- [x] Distinguish exact ideal invariance from perturbation robustness; construct full bounded evolution and prove finite-time squared leakage and retained-weight bounds for arbitrary bounded symmetric static perturbations, including those not respecting local reduction.
- [ ] Investigate concrete onsite disorder, edge perturbations, imperfect addressing and mixing among equal-energy replicas; determine whether stronger or long-time bounds hold.
- [ ] Identify concrete obstructions, and only then consider the smallest additional static local intervention that resolves them. A plateau or a tuned well is not assumed necessary for remote control.

## L9.8 — Arbitrary finite natural architecture and decision point

- [x] Extend verified local classification, ideal control and exact preparation to arbitrary finite certified disjoint families on the same fixed canonical plateau. The normalized weighted direct-sum protocol preserves the whole support union and solves one common Hamiltonian on each pulse interval. No spectral gap or uniform-in-N control budget is asserted.
- [ ] Compare the natural nondegenerate architecture against the alternative engineered architecture below, based on proved results rather than assumed requirements. If an essential objective fails, investigate minimal modifications before pursuing distinct degenerate rest energies.
- [x] Consolidate full Lean checking of the current 150-module library.
- [x] Prepare the [eighth candidate](natural-plateau-palomar.md) standalone Challenge and 22-statement selection for L9.3–L9.4 local completeness and global multiplicity/obstruction.
- [x] Independently compare the new 22-statement selection with the Lean default, NanoDa and con-ron kernels.
- [ ] Complete registry review and examine related literature without claiming priority or hardware feasibility.

## Alternative architecture — engineered degenerate rest energies (deferred)

The previous L9.3–L9.8 proposal is retained here in full. Its individual spectral isolation and stationary-ray storage targets are stronger and different from exact local addressing in the natural plateau. Pursue this route if the natural architecture proves insufficient for the chosen application, not by default.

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

L9.1 and L9.2 are registered and remain unchanged. L9.3's core transfer and exact local completeness on the seventeen-site cell are Lean-verified; larger-support geometry remains exploratory. L9.4 has established infinite multiplicity and the individual isolation obstruction; collective spectral environment questions remain active. L9.5–L9.8 have established exact selective controls, finite simultaneous preparation and bounded storage stability; weak controls, concrete error mixing and architecture assessment remain active. No individual gap from equal-energy replicas can exist on the unmodified plateau. A collective gap, exact selective control and robustness are separate questions. The earlier tuned-defect architecture is deferred as an alternative. Track A's compact-resolvent and summability infrastructure is preserved; do not transfer those hypotheses to the bounded model without proof. All 150 modules are Lean-verified. The seventh-result selection passed Comparator; all 22 propositions in the eighth-candidate L9.3–L9.4 selection passed independent comparison; registry review is pending. See [§§4.114–4.118](chapter2_old/natural-plateau-architecture.md) for the detailed results.

## Historical natural-plateau development milestones

The following chronology was moved from §2.4.113 to keep the scientific treatment canonical. Verification and candidate wording describe the successive development checkpoints, not present registry status. The ninth selection is now registered as [PALOMAR-2026-11-28-000078 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-28-000078&version=1). See [§§2.4.114–2.4.123](chapter2_old/natural-plateau-architecture.md) for the current scientific record.

**L9.3 progress — natural plateau transfer (Lean-verified).** The module [AmmannBeenkerNaturalPlateauPairs.lean](../SpectralGeometry/AmmannBeenkerNaturalPlateauPairs.lean) proves that the canonical central defect vanishes on exterior-supported states, and that the actual Hamiltonian agrees with the uniform bulk on such states. Any translated central support with center at norm greater than four is disjoint from the central defect. The bundled theorem `exact_recurrent_natural_plateau_pairs` gives arbitrary finite families on the actual canonical plateau, with exact energies C+3/16 and C+1/4, separation 1/16, and the same complete neighborhood disjointness and inner products as the seventh result. The full 130-module build passed, as did comparison of the existing 16 selected propositions. At that milestone the new L9.3 statements had not yet been selected; the later eighth selection passed independent comparison and is registered (see [eighth result](natural-plateau-palomar.md)). Local completeness and the obstruction to individual spectral isolation from identical-energy replicas are proved in the subsequent modules.


**L9.3 progress — original-cell completeness (Lean-verified).** [AmmannBeenkerNaturalCellCompleteness.lean](../SpectralGeometry/AmmannBeenkerNaturalCellCompleteness.lean) proves the eight exterior witness equations from the actual graph, retaining the full degrees of the seventeen central sites. The zero exterior amplitudes force alternating B-ring coordinates; the interior equations imply zero central amplitude and alternating A-ring coordinates. If a and b are the corresponding coefficients and c is a real Laplacian eigenvalue, then (3−16c)a=0 and (4−16c)b=0. The theorem `naturalCell_supported_eigenvector_classification` proves every nonzero full-graph eigenvector supported in the original cell is a nonzero scalar multiple of A at 3/16 or B at 1/4. This excludes additional eigenvector directions at any real energy for this support, but says nothing about larger supports or the full eigenspaces. The 131-module Lean build and existing Comparator passed. The remote transfer module has also passed verification.


**L9.3 progress — exact remote plateau completeness (Lean-verified).** The module [AmmannBeenkerNaturalRemoteCompleteness.lean](../SpectralGeometry/AmmannBeenkerNaturalRemoteCompleteness.lean) defines the translated seventeen-site cell, proves it has exactly seventeen vertices and is disjoint from the central defect when the center norm exceeds four, and constructs a supported preimage of every remote-supported state. The reverse transfer of the full Laplacian equation includes the exterior neighbors. The theorem `naturalRemoteCell_plateau_classification` proves that every nonzero eigenvector of the actual canonical plateau supported within any such recurrent cell is a nonzero multiple of A at C+3/16 or B at C+1/4. Together with the verified orthogonal nonzero modes, this identifies exactly two local eigenvector directions and one direction at each energy; it does not assert full-graph simplicity or exclude larger supported states. All 132 modules passed full Lean checking and the previous 16 Comparator propositions passed. At that checkpoint only the previous selection had been compared; the later eighth candidate includes this classification and passed independent comparison. That selection was subsequently registered as [PALOMAR-2026-11-28-000052 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-28-000052&version=1). The subsequent L9.4 results establish infinite multiplicity and an individual isolation obstruction; collective gaps remain open.


**L9.4 progress — infinite global multiplicity (Lean-verified).** The module [AmmannBeenkerNaturalMultiplicity.lean](../SpectralGeometry/AmmannBeenkerNaturalMultiplicity.lean) proves that arbitrary finite orthogonal eigenfamilies of squared norm eight contradict finite-dimensionality of the full eigenspace. Applying this to the verified recurrent modes yields `canonicalPlateau_natural_eigenspaces_infinite` for both energies of the actual canonical Hamiltonian and `plateauBulk_natural_eigenspaces_infinite` for every constant height C, including zero. This does not decide whether the two spectral points are isolated from other energies. The full 133-module Lean build passed, and the 16 previously selected propositions passed independent comparison. At that milestone the new statements were not yet selected; the later eighth selection passed independent comparison and is registered. The explicit equal-energy orthogonal-partner obstruction has passed verification.


**L9.4 progress — individual isolation obstruction (Lean-verified).** [AmmannBeenkerNaturalIsolationObstruction.lean](../SpectralGeometry/AmmannBeenkerNaturalIsolationObstruction.lean) extends any prescribed recurring center by a recurrent cell beyond an arbitrary radius and distance with disjoint complete candidate patterns. Both natural energies admit nonzero eigenvectors orthogonal to both original directions. The theorem `naturalPlateauPair_no_individual_residual_gap` excludes every strictly positive residual lower bound on that plane's entire orthogonal complement, at either energy. The full 134-module build and previous 16 Comparator propositions passed. This is not a statement about isolation from distinct spectral energies after removing the entire corresponding eigenspace. The uniform spectral shift and collective residual upper bound have passed verification.


**L9.4 progress — uniform shift and collective residual upper bound (Lean-verified).** [AmmannBeenkerNaturalCollectiveSpectrum.lean](../SpectralGeometry/AmmannBeenkerNaturalCollectiveSpectrum.lean) proves exact equality of the bounded residuals of C I + L at C+e and L at e, the corresponding real-spectrum membership equivalence, and equivalence of collective residual bounds on the orthogonal complement of the entire eigenspace. Distinct-energy eigenvectors of a self-adjoint operator are orthogonal; applying this to the other natural level bounds any collective residual lower bound for either canonical natural energy by 1/16. The full 135-module Lean build and previous 16 Comparator propositions passed. No positive collective gap or accumulation result is established. The finite-defect comparison of eigenspace dimensions at bulk resolvent energies has passed Lean verification. A uniform onsite shift should not be confused with a change from the graph Laplacian to a pure adjacency Hamiltonian; the latter is a distinct prospective research direction.


**L9.4 progress — finite-defect dimension bound (Lean-verified).** [AmmannBeenkerNaturalDefectComparison.lean](../SpectralGeometry/AmmannBeenkerNaturalDefectComparison.lean) proves that at any real energy outside the uniform bulk spectrum, application of the central defect is injective on the canonical plateau eigenspace. Its dimension is bounded by the defect rank, hence by seventeen. Consequently any infinite-dimensional canonical plateau eigenspace occurs at a bulk spectral energy. The full 136-module Lean build and previous 16 Comparator propositions passed. Collective gaps and essential-spectrum equality remain unresolved; the subsequent L9.5 local addressing results do not assume either. The translated onsite and matched-edge controls and full-space driven action have passed verification.


**L9.5 progress — exact remote controls (Lean-verified).** [AmmannBeenkerNaturalRemoteControls.lean](../SpectralGeometry/AmmannBeenkerNaturalRemoteControls.lean) proves that the translated eight pairs are actual edges with disjoint endpoints, transports their rank-one Laplacian corrections by finite-state translation, and verifies the onsite projection on both compact modes. The full-space driven matrix has diagonal entries E_A+δ+η and E_B+η and equal off-diagonal entries −η. Thus the plane is invariant for arbitrary real strengths without assuming a positive collective gap. The 137-module Lean build and previous 16 Comparator propositions passed. The finite-family selectivity and reducing-complement module passed Lean verification. Time-dependent evolution, exact preparation and finite-time stability are established in the subsequent L9.6–L9.7 modules; long-time robustness remains open.


**L9.5 progress — spatial selectivity (Lean-verified).** [AmmannBeenkerNaturalControlSelectivity.lean](../SpectralGeometry/AmmannBeenkerNaturalControlSelectivity.lean) proves that the onsite and edge controls annihilate all states vanishing on the controlled cell. For finite families of disjoint recurring cells, independently signed simultaneous controls give exactly the local driven action on each selected plane and the unchanged central crossing action. The full operator is self-adjoint and each selected plane and the central plane have invariant orthogonal complements. The 138-module Lean build and previous 16 Comparator propositions passed. Sharp local norms and the exact compensation δ=1/16+d of the natural splitting passed Lean verification. This compensation is a control during a pulse, not a static well; it does not establish arbitrarily weak preparation or any collective gap.


**L9.5 progress — sharp norms and compensated drift (Lean-verified).** [AmmannBeenkerNaturalControlNorms.lean](../SpectralGeometry/AmmannBeenkerNaturalControlNorms.lean) certifies M²=2M, the exact operator norms of R and M (1 and 2), and the bound |δ|+2|η| on their combined perturbation. Detuning δ=1/16+d recovers the old degenerate matrix structure at the new common energy C+1/4. The full 139-module Lean build and previous 16 Comparator propositions passed. The subsequent L9.6 modules establish free and driven complex coefficient trajectories through the actual bounded Hamiltonian, with normalized remote dark/bright vectors, and exact arbitrary target preparation from dark. Arbitrarily weak control remains open.


**L9.6 progress — free and driven pair dynamics (Lean-verified).** [AmmannBeenkerNaturalPairDynamics.lean](../SpectralGeometry/AmmannBeenkerNaturalPairDynamics.lean) proves the actual bounded-Hamiltonian Schroedinger equations in the real/imaginary representation for free evolution, pure detuning and compensated matching pulses. It verifies the normalization of the remote dark/bright basis, norm conservation, exterior zero amplitudes and the relative free phase at angular frequency 1/16. The 140-module build and previous 16 Comparator propositions passed. The continuous compensated three-pulse composition passed Lean verification; its physical energy is C+1/4 and the controls are (1/16,p), (1/16−2t,0), (1/16,q) on successive unit intervals. The clamped trajectory is not asserted to satisfy the free equation before or after the protocol; the subsequent modules establish target reachability and finite-time stability; arbitrary weakness and long-time robustness remain separate tasks.


**L9.6 progress — continuous compensated pulse protocol (Lean-verified).** [AmmannBeenkerNaturalPulseComposition.lean](../SpectralGeometry/AmmannBeenkerNaturalPulseComposition.lean) certifies the continuous concatenation of three pulses on the remote normalized dark/bright basis, the preserved norm and zero exterior amplitudes at every time, including the switching instants, and the actual bounded-Hamiltonian differential equations on each open segment. The full 141-module build and previous 16 Comparator propositions passed. [AmmannBeenkerNaturalExactPreparation.lean](../SpectralGeometry/AmmannBeenkerNaturalExactPreparation.lean) implements the exact rotation matrices and their physical common phase, and bundles arbitrary normalized target preparation from the remote dark state with the previously proved trajectory properties. This module passed Lean verification. No claim of arbitrary weakness, collective spectral protection, or preparation from arbitrary initial data is made.


**L9.6 progress — arbitrary remote preparation (Lean-verified).** [AmmannBeenkerNaturalExactPreparation.lean](../SpectralGeometry/AmmannBeenkerNaturalExactPreparation.lean) proves exact preparation from the normalized remote dark direction to every normalized complex dark/bright pair, up to the explicit unit phase exp(i(-3(C+1/4)+t-p-q)), retaining the actual bounded-Hamiltonian equations, continuity, unit norm and zero exterior amplitudes. The 142-module build and previous 16 Comparator propositions passed. The new [AmmannBeenkerNaturalFamilyDynamics.lean](../SpectralGeometry/AmmannBeenkerNaturalFamilyDynamics.lean) module implements lifting of local solutions to the common finite-family Hamiltonian, exact free spectator evolution under arbitrary controls elsewhere and linear superposition of two trajectories. Full Lean verification passed. The subsequent bundled preparation results provide explicit schedules and norm accounting for the orthogonal direct sum, not a tensor-product construction. Arbitrarily weak preparation and collective spectral gaps remain open.


**L9.6 progress — common family dynamics (Lean-verified).** [AmmannBeenkerNaturalFamilyDynamics.lean](../SpectralGeometry/AmmannBeenkerNaturalFamilyDynamics.lean) verifies lifting of independent local equations to the same full Hamiltonian, exact free evolution of spectators with zero local controls, and addition of driven and spectator trajectories or two driven trajectories. The 143-module build and previous 16 Comparator propositions passed. The new [AmmannBeenkerNaturalTwoCellPreparation.lean](../SpectralGeometry/AmmannBeenkerNaturalTwoCellPreparation.lean) implements simultaneous preparation of two normalized local targets using the same three unit-duration intervals, with a normalized weighted direct sum (c²+d²=1), independent retained scalar phases, continuity, zero exterior amplitude outside the union and actual common-Hamiltonian equations. Full Lean verification passed. The phases are not asserted to be a single global phase of the combined state. This is not a tensor-product register or an entangling protocol.


**L9.6 progress — two-cell preparation (Lean-verified).** The full 144-module build and previous 16 Comparator propositions passed. [AmmannBeenkerNaturalTwoCellPreparation.lean](../SpectralGeometry/AmmannBeenkerNaturalTwoCellPreparation.lean) proves simultaneous normalized weighted preparation of two independently specified local targets, with distinct retained phases, the actual common-Hamiltonian equations and zero exterior amplitude. The finite-family extension in [AmmannBeenkerNaturalFinitePreparation.lean](../SpectralGeometry/AmmannBeenkerNaturalFinitePreparation.lean) uses arbitrary real weights c with sum of squares one and independent normalized local targets on a certified disjoint recurring family. The new module passed Lean verification. The three common unit-duration intervals are independent of the number of cells, not a bound on the total control resources. No tensor-product register, arbitrary weak preparation or collective gap is claimed.


**L9.6 progress — finite simultaneous preparation (Lean-verified).** [AmmannBeenkerNaturalFinitePreparation.lean](../SpectralGeometry/AmmannBeenkerNaturalFinitePreparation.lean) proves simultaneous local target preparation on arbitrary finite certified disjoint families, with the weighted norm one, zero exterior amplitudes, continuous trajectories and exact common-Hamiltonian equations on three unit-duration intervals. The 145-module build and previous 16 Comparator propositions passed. L9.7 begins with [AmmannBeenkerNaturalStorage.lean](../SpectralGeometry/AmmannBeenkerNaturalStorage.lean), implementing a continuous extension of preparation by free evolution, explicit physical phases and return up to a scalar phase after 32*pi, with norm and support preserved. Full Lean verification passed; ideal storage is not robustness to perturbations.


**L9.7 progress — ideal storage (Lean-verified).** The 146-module build and previous 16 Comparator propositions passed. [AmmannBeenkerNaturalStorage.lean](../SpectralGeometry/AmmannBeenkerNaturalStorage.lean) certifies the continuous switch from preparation to free evolution and return to the same local ray after 32*pi. [AmmannBeenkerNaturalDynamicalStability.lean](../SpectralGeometry/AmmannBeenkerNaturalDynamicalStability.lean) implements a first conservative finite-time squared state-distance bound 2*||P||*time for symmetric bounded errors, conditional on existence of the perturbed solution with the same initial state. The ideal storage solution is constructed explicitly. No collective gap or uniform-in-time protection is assumed. Full Lean verification passed; the subsequent quadratic stability and leakage modules sharpen this result.


**L9.7 progress — first dynamical stability bound (Lean-verified).** The 147-module build and previous 16 Comparator propositions passed. The conditional estimate 2*||P||*time in [AmmannBeenkerNaturalDynamicalStability.lean](../SpectralGeometry/AmmannBeenkerNaturalDynamicalStability.lean) requires no spectral isolation. [AmmannBeenkerNaturalQuadraticStability.lean](../SpectralGeometry/AmmannBeenkerNaturalQuadraticStability.lean) implements the stronger small-time squared distance estimate ||P||²*time² via the differential inequality for the full-state error and positive regularization of its square root. Full Lean verification passed. Existence is an explicit hypothesis of this intermediate theorem and is discharged for the constructed bounded evolution below; no time-uniform protection or collective gap is asserted.


**L9.7 progress — quadratic stability (Lean-verified).** The full 148-module build and previous 16 Comparator propositions passed. [AmmannBeenkerNaturalQuadraticStability.lean](../SpectralGeometry/AmmannBeenkerNaturalQuadraticStability.lean) certifies the conditional squared distance bound ||P||²*time² without spectral isolation. The new [AmmannBeenkerNaturalLeakage.lean](../SpectralGeometry/AmmannBeenkerNaturalLeakage.lean) implements the orthogonal remote dark/bright projection, its idempotence and nearest-plane identity, the exact total weight budget and the corresponding conditional quadratic off-plane leakage bound with retained weight at least 1-||P||²*time². Full Lean verification passed. Leakage includes noncompact-mode directions inside the cell, not only amplitudes outside its vertices. The subsequent bounded evolution constructs a perturbed solution; uniform-in-time protection and collective gaps remain open.


**L9.7 progress — full bounded evolution (Lean-verified).** The retained-weight proof in [AmmannBeenkerNaturalLeakage.lean](../SpectralGeometry/AmmannBeenkerNaturalLeakage.lean) uses the symmetry of the plateau Hamiltonian. [AmmannBeenkerNaturalBoundedEvolution.lean](../SpectralGeometry/AmmannBeenkerNaturalBoundedEvolution.lean) constructs the actual perturbed solution from the exponential of the bounded real block generator (r,i) -> (H i,-H r), on the full infinite product space. It implements the initial condition, derivative, full equations, norm conservation and leakage/retention bounds for this constructed solution. The full 150-module library passed Lean verification and the existing Comparator passed. At that milestone the new L9.3–L9.8 statements had not yet undergone independent comparison; the later eighth L9.3–L9.4 selection passed and is registered as [PALOMAR-2026-11-28-000052 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-28-000052&version=1). The L9.5–L9.8 results are outside that selection; the ninth candidate separately selects exact control and finite-family preparation, and all 27 selected propositions passed independent comparison. No uniform spectral protection or collective gap is claimed. A thematic account of these developments, with theorem names and precise limitations, is available in [§§2.4.114–2.4.118](chapter2_old/natural-plateau-architecture.md).


## B13 — Historical selective-coupling proposal and completed development checklist

> Historical material archived after both B13 Comparators passed. It is not an active proof program. The acquired result is recorded in Chapter 2; only unresolved complementary questions remain in the active roadmap.


**Author-designated current research target toward in-principle universal quantum computation — exact programmable all-to-all two-qubit entangling control (candidate nineteenth theorem).** The precise proposed theorem and active proof program are recorded in [Chapter 2](work-in-progress.md#21-current-target-theorem). The unified all-to-all gate, trajectory, spectator and arbitrary-size statement is kernel-verified; the sharper radial norm certificate is kernel-verified; the full 96-statement Comparator passed with Lean, NanoDa and con-ron ([CI](https://github.com/alexodas/spectral_geometry/actions/runs/48209122411)); the compact 41-statement Challenge also passed ([CI](https://github.com/alexodas/spectral_geometry/actions/runs/48211242264)) and the final scope audit remains open, and B13 is not consolidated. The initial mathematical reduction to the global diagonal interaction is developed in Chapter 2, with the initial Lean module kernel-verified at [`10352b57`](https://github.com/alexodas/spectral_geometry/actions/runs/48175969930). Four-interval word-energy identities passed at [`2eeca56`](https://github.com/alexodas/spectral_geometry/actions/runs/48177111409). Word-independent complementary residual-phase factorization passed at [`3cf0db3`](https://github.com/alexodas/spectral_geometry/actions/runs/48178682741). The exact selective word-phase identity passed at [`818450e`](https://github.com/alexodas/spectral_geometry/actions/runs/48179781851). Arbitrary-angle programming and radial timing passed at [`82452cd`](https://github.com/alexodas/spectral_geometry/actions/runs/48180558700). Physical radial segment certificates and free-reference factorization passed at [`5740784`](https://github.com/alexodas/spectral_geometry/actions/runs/48182558265). Common-clock local matrix identities passed at [`8cb31fc`](https://github.com/alexodas/spectral_geometry/actions/runs/48184379693). Physical clock-corrected local block passed at [`172aada`](https://github.com/alexodas/spectral_geometry/actions/runs/48185423069). Eight-block full-space endpoint composition passed at [`2129448`](https://github.com/alexodas/spectral_geometry/actions/runs/48186209698). Arbitrary-angle physical endpoint existence in all statistics passed at [`afff08e`](https://github.com/alexodas/spectral_geometry/actions/runs/48186901495). The complete switched-path membership, norm and occupation certificates passed at [`0e1f486`](https://github.com/alexodas/spectral_geometry/actions/runs/48187743786). Continuity and physical segment equations passed at [`7deac0d`](https://github.com/alexodas/spectral_geometry/actions/runs/48189210014). Reduced spectator density preservation passed at [`8ab669e`](https://github.com/alexodas/spectral_geometry/actions/runs/48190185226). The fused CZ local block and phase identity passed at [`960489e`](https://github.com/alexodas/spectral_geometry/actions/runs/48192506437). The physical CZ endpoint and reusable control trajectories passed at [`81b1726`](https://github.com/alexodas/spectral_geometry/actions/runs/48194457044). Hadamard and fused terminal CNOT algebra passed at [`9310b9f`](https://github.com/alexodas/spectral_geometry/actions/runs/48196231851). Synchronized physical local superposition blocks passed at [`9aa3ee7`](https://github.com/alexodas/spectral_geometry/actions/runs/48196974797). Complete directed CNOT endpoint passed at [`b5f4941`](https://github.com/alexodas/spectral_geometry/actions/runs/48198270948). Full chronological CNOT trajectory passed at [`db53dfd`](https://github.com/alexodas/spectral_geometry/actions/runs/48198934978). CZ and CNOT spectator-density consequences passed at [`b672bbc`](https://github.com/alexodas/spectral_geometry/actions/runs/48199520902). Unified B13 statement passed at [`f948e87`](https://github.com/alexodas/spectral_geometry/actions/runs/48200887055); sharper radial norm certificate passed at [`a8e8a6b`](https://github.com/alexodas/spectral_geometry/actions/runs/48201943905); both independent Comparators passed (96 research statements, 41 compact statements; [compact CI](https://github.com/alexodas/spectral_geometry/actions/runs/48211242264)); final scientific-scope audit remains open. Prioritize a constructive selective gate on a fixed occupied finite register, using only the existing bounded plateau, the radial parity decoder of theorem 16, and the finite-duration local gates of theorem 18. The minimum milestone for the universality route is a selective CZ (controlled-Z) or CNOT (controlled-NOT) gate on a connected controllable edge set. Retain the stronger arbitrary-angle, all-to-all target because the same cancellation identity appears to give it without additional intervals. Include explicit CZ and both directed CNOT consequences in the same proposed theorem rather than leaving them implicit. The connected-edge objective remains a sufficient fallback. Arbitrary two-qubit pure-state preparation, closest-pair optimization and fixed-range geometry are complementary, not prerequisites for this first ideal universality route.

**Proposed target.** For every integer N ≥ 2 and every certified family of N distinct remote cells with mutually disjoint complete neighborhoods, choose a single radial profile covering the register, then keep the cells, particles and profile fixed when selecting a pair or a gate angle. For any two different cell indices i and j and any real angle φ, seek a finite schedule that implements the logical operation exp(−iφ Zᵢ Zⱼ) and identity on all other factors, relative to their known free evolution, up to a single input-independent global phase. In this expression the i in the exponential is the imaginary unit, whereas the subscripts label the selected cells; Z = diag(1,−1) in the A/B ring basis, and Zᵢ and Zⱼ act on the respective logical factors. The operation must work on every encoded input, including unknown multipartite entangled states, in ordered, bosonic and fermionic encodings. Require exact norm conservation, zero leakage and exactly one particle in each occupied cell at every time, including switches. At the endpoint the entire spectator subsystem must have its original reduced density operator in the free interaction picture; thus all spectator-spectator correlations are preserved. The entanglement across the bipartition consisting of the selected pair versus the remaining register is preserved by a unitary on the pair, although individual correlations crossing that partition may change. Intermediate spectator correlations need not be stationary. No prescribed final pair concurrence for every unknown input is claimed.

**Candidate construction — four radial intervals and four local inversions (preliminary mathematical reasoning, not formally verified).** Let D be the largest center-to-center distance among the N cells, in unit-edge coordinates. The existing ring-support radius bound of two suggests using the theorem 16 cutoff parameter R = D + 4, with zero cutoff L = √(R² + 1). Then all cross-cell occupied support distances are within the region where the cutoff is one. Keep the positive interaction strength J fixed independently of N. The proposed full-space Hamiltonian during a radial interval is the sum of the unchanged one-particle Hamiltonians and the same bounded symmetric multiplication interaction for every unordered pair of particle coordinates. Extend the pairwise block-constant argument of theorem 16 and the many-coordinate operator machinery of theorem 17 to arbitrary occupied cells; no interpair-separation condition is needed for this route.

In the A/B logical basis, the candidate interaction restriction is H = J Σₐ<ᵦ σₐσᵦ ZₐZᵦ, where a,b label cells and σₐ ∈ {−1,+1} is the center's integer-lift parity. Each Zₐ is Z on factor a and identity elsewhere. The two opposite ring parities differ by a common minus sign from this Z convention, which cancels in each product. The free logical Hamiltonian is diagonal in the same basis (the A and B energies differ by 1/16), so it commutes with H. Every eigenvalue of H/J is a sum of M = N(N−1)/2 signs, and therefore an integer of the same parity as M. Consequently P = π/J is a candidate common period up to the scalar (−1)ᴹ; P = 2π/J gives a strict period and is an alternative if simpler to formalize. This periodicity concerns the encoded interaction, not the full physical operator outside the encoded subspace.

Let X exchange A and B, and Xᵢ and Xⱼ be its logical actions on the selected cells. Conjugation by X reverses Z on that factor. Define Hᵢ = Xᵢ H Xᵢ, Hⱼ = Xⱼ H Xⱼ, and Hᵢⱼ = XᵢXⱼ H XⱼXᵢ. These four diagonal operators commute. Their signed sum is

H − Hᵢ + Hᵢⱼ − Hⱼ = 4J σᵢσⱼ ZᵢZⱼ.

Use the following chronological sequence, with the radial interaction switched completely off during every local gate and the local controls off during every radial interval:

| Radial interval | Duration | Subsequent local operation in the free interaction picture |
| --- | --- | --- |
| 1 | τ | Xᵢ |
| 2 | P − τ | Xⱼ |
| 3 | τ | Xᵢ |
| 4 | P − τ | Xⱼ |

Here 0 ≤ τ < P and the angle is selected so that 4J σᵢσⱼ τ agrees with φ modulo π (an additional π changes only the global phase). In particular one can seek τ in [0,π/(4J)). The accumulated local inversions return to identity. Since the conjugated interactions commute and a complementary period gives the inverse on the logical space up to a scalar, the candidate net interaction-picture evolution is exactly exp(−iφ ZᵢZⱼ), not a first-order average-Hamiltonian approximation or a limit of instantaneous pulses. The zero-angle case may use a no-op.

**Refined shorter candidate — cancellation of the two complementary intervals jointly.** The above full-period schedule is a conservative fallback. It is not necessary for either complementary interval to give an inverse by itself. Set Q = π/(2J) and replace both occurrences of P − τ in the table by Q − τ, leaving the other two intervals and all four local inversions unchanged. This is admissible for the proposed range 0 ≤ τ < π/(4J). The four conjugated radial exponents now sum to

τ(H − Hᵢ + Hᵢⱼ − Hⱼ) + Q(Hᵢ + Hⱼ).

The first term is the desired 4J σᵢσⱼ τ ZᵢZⱼ. In Hᵢ + Hⱼ, all interactions connecting a selected cell to a spectator cancel; the selected pair has coefficient −2J σᵢσⱼ, and every spectator-spectator pair has coefficient +2J σₐσᵦ. Multiplication by Q therefore gives an integer multiple of π on every A/B basis vector. Its exponential is the same scalar (−1)ᵐ on the entire logical space, where m = 1 + (N−2)(N−3)/2 is the number of the remaining pair terms (one selected pair and all spectator pairs; for N = 2 or 3 the spectator contribution is zero). Here the exponential is exp(−i Q(Hᵢ + Hⱼ)). All terms commute exactly. The two shorter complementary intervals thus jointly supply the required scalar even when Q is not itself a logical period up to phase. This does not assume a shorter period for the full physical Hamiltonian. For the nontrivial gate the radial duration becomes 2Q = π/J, and the total duration becomes 12 + π/J, independent of N at fixed J. Establish this identity generally and formally; retain the full-period schedule if the shorter variant adds undue formal complexity. No optimality claim is made.

**Finite pulse durations and composition.** This is a required part of the proof, not an instantaneous-pulse assumption. Let F(t) denote the one-qubit free logical propagator and Fₙ(t) its N-fold tensor product. Theorem 18 supplies, in a three-unit-duration interval, an arbitrary local U with physical endpoint z Fₙ(3) U on the encoded space. If the local interval starts at elapsed time s, choose its requested gate on the addressed cell to be F(s) X F(s)†, where † denotes adjoint; this yields exactly X in the common interaction picture measured from the beginning of the whole schedule. The remaining factors undergo only their free evolution during that local interval. The radial intervals commute with the free propagator in the A/B basis. Prove these statements by composing the actual full-space maps and carrying all phases through, including the basis conversion from theorem 18's dark/bright convention. Seek the endpoint identity G(T) E = z E Fₙ(T) exp(−iφ ZᵢZⱼ), with G the actual physical propagator, E any of the three isometric logical encodings, T the total elapsed time, and |z| = 1. An optional laboratory-frame version can append a free wait to the next multiple of 32π, the common free ray-return period; it is not necessary for the interaction-frame theorem.

- [ ] Extend the full-space radial Hamiltonian to arbitrary finite registers, establish bounded self-adjointness, diagonal action on every ring-basis vector, reducing-space invariance and exchange symmetry; derive the same identity on every superposition and certify the common logical period.
- [ ] Prove the four-interval cancellation algebra with arbitrary center parity, nonnegative durations, the full finite-duration local inversions and phase compensation. Verify the single schedule works for all initial vectors and all three statistics. Establish occupation and norm conservation throughout every interval.
- [ ] Derive the endpoint spectator reduced-state identity and preservation of the pair-versus-rest Schmidt coefficients, or explicitly state these as consequences of the verified operator identity. For the universality milestone, specialize φ = π/4 and define logical 0 = A and 1 = B. Write V = exp(−iπ ZᵢZⱼ/4), and Rₐ = exp(iπ Zₐ/4) for a selected index a. Prove the exact identity CZᵢⱼ = exp(−iπ/4) Rᵢ Rⱼ V, where CZ is diag(1,1,1,−1) on the selected pair. Define the Hadamard matrix Hᴴ = [[1,1],[1,−1]]/√2 (distinct from the interaction H) and its local action Hᴴⱼ. Then CNOTᵢ→ⱼ = Hᴴⱼ CZᵢⱼ Hᴴⱼ, taking a basis input |a,b⟩ to |a,a⊕b⟩, where a,b are logical bits and ⊕ is addition modulo two. Both control-target orientations are available by choosing the target of Hadamard. Prove the full-space CZ and CNOT identities on every encoded input, with the same all-time invariance, single occupation and spectator endpoint guarantees. Neither gate is required to produce entanglement on every input. The simpler nonoptimized implementation adds two local phase gates for CZ and two Hadamard gates for CNOT. For a sharper candidate, in the common interaction picture Rᵢ commutes with the final radial interval and the last Xⱼ. It can therefore be absorbed into the third local inversion, replacing Xᵢ by Rᵢ Xᵢ. Replace the final Xⱼ by Rⱼ Xⱼ for CZ or Hᴴⱼ Rⱼ Xⱼ for CNOT, and for CNOT prepend one Hᴴⱼ before the first radial interval. Theorem 18 supplies each combined one-qubit unitary in three time units; account for the actual start time of every block. This suggests four radial and four local blocks for CZ, and four radial and five local blocks for CNOT (including either orientation), with no addressed spectators. Prove the fused-block schedule before claiming these stronger resource bounds.
- [ ] Prove resource bounds: at most four global radial intervals and four local gates (twelve unit-duration local-control intervals), addressing only the two selected cells. For the shorter joint-cancellation schedule the candidate total duration is T = 12 + π/J, independent of N at fixed J, with the existing local amplitude bounds. The conservative full-period fallback has T = 12 + 2π/J. With the proposed local-gate fusion, CZ has the same duration as the general entangling primitive and CNOT has duration 15 + π/J (or 15 + 2π/J for the fallback), excluding any optional final free wait. Verify each bound for its stated schedule; do not identify a local gate block with one of its three elementary control intervals. This is a sufficient schedule, not an optimality claim. The single radial profile's range depends on D and its spatial oscillations may require finer resolution for distant cells. The total many-particle interaction norm is bounded by JM and may grow quadratically in N; global interaction coverage and switching are ideal resources. Do not equate constant pulse count or duration with constant physical cost, fixed range, error robustness or experimental feasibility.
- [ ] Compare the exact construction with established selective recoupling, including [Leung, Chuang, Yamaguchi and Yamamoto (2000)](https://arxiv.org/abs/quant-ph/9904100) and [Vandersypen and Chuang, NMR techniques for quantum control and computation](https://doi.org/10.1103/RevModPhys.76.1037). Distinguish the standard sign-conjugation algebra from the proposed exact recurrence and full-space finite-duration realization on this graph. Do not claim priority for the four-interval schedule without a more extensive comparison. Analyze finite-range connected architectures, geometry-specific resolution bounds and perturbation sensitivity separately.

