[← Main README and table of contents](../README.md) · [Research roadmap §6.10](research-roadmap.md#610-l9--independently-controllable-spectrally-protected-localized-qubits-open) · [Track B roadmap](bright-spectral-splitting-roadmap.md) · [Historical L9 roadmap](multi-qubit-roadmap-history.md)

# L9 — Independently controllable spectrally protected localized qubits

**Active priority: optimal gap-free leakage.** Investigate how far the unchanged canonical plateau can support independently addressable localized two-state systems without additional static remote wells. Collective spectral protection and robustness are open; an individual gap from equal-energy replicas is impossible. The proved architecture is a direct sum of orthogonal subspaces of a single-particle space, not a tensor product. See [§4.112](plateau-spectral-isolation.md), [§4.113](compact-patch-recurrence.md) and [§§4.114–4.118](natural-plateau-architecture.md) and [verified milestones](verified-milestones.md) for completed results. The original Track A, L6 and L8b–L8e objectives remain paused or deferred.

## Priority research question — optimal gap-free leakage

**How fast can a perturbation destroy the localization of quantum states on an infinite Ammann–Beenker graph, and can this limit actually be reached?**

The verified single-cell storage theorem in [§4.117](natural-plateau-architecture.md#4117-free-storage-and-finite-time-stability-l97) is the starting point, not a new task. Keep the quadratic estimate in the scientific record; defer any standalone Palomar submission of that estimate while investigating a stronger result. The following are proposed proof obligations, not Lean-verified conclusions.

### Proof sequence, in dependency order

1. [ ] **Finite-family stability.** For any finite certified family F with pairwise disjoint complete candidate neighborhoods, construct the orthogonal projection Π onto the direct sum S of its normalized dark/bright planes; set Q = I − Π. Prove the projection identities, norm/weight accounting and invariance under the canonical plateau and ideal family controls. Extend the existing quadratic leakage and retention estimates to normalized initial states in S under bounded symmetric static perturbations P. Leakage from S is distinct from transfer between selected cells.
2. [ ] **Stability throughout preparation.** Construct the actual perturbed full-space evolution for a piecewise-constant bounded self-adjoint ideal Hamiltonian K(s) that preserves S (in particular the three simultaneous pulse intervals). Prove matching and continuity at switches, conservation of total weight and the leakage estimate over the entire protocol, not just subsequent storage. The existing real/imaginary block-exponential construction is a possible starting point; a full complex-Hilbert-space interface is not assumed.
3. [ ] **Identify the effective leakage strength.** Replace the full norm ‖P‖ by ε = ‖QPΠ‖, the norm of the part coupling selected planes to their complement. Derive the leakage differential inequality for L(s) = ‖Qψ(s)‖², namely |L'(s)| ≤ 2ε√(L(s)(1−L(s))) on the open constant-Hamiltonian intervals. Prove that ε = 0 implies exact confinement even if the perturbation changes phases and amplitudes inside S. A bound on leakage alone is not a bound on target-state fidelity.
4. [ ] **Prove the sharp gap-free bound.** For 0 ≤ s ≤ T and εs ≤ π/2, aim for L(s) ≤ sin²(εs) and retained weight ≥ cos²(εs). For all s in [0,T], aim for L(s) ≤ min(1, ε²s²) ≤ ‖P‖²s². Justify comparison at L=0 and L=1, at switching times and when ε=0; do not divide by a vanishing square root. No spectral gap is assumed.
5. [ ] **Certify saturation on the actual infinite graph.** Use two certified disjoint recurrent cells c and c′, with normalized orthogonal A modes a and a′ at the same energy C+3/16. Select only c in F. For ε>0 construct the bounded symmetric rank-two operator P = ε(|a′⟩⟨a| + |a⟩⟨a′|), prove ‖P‖ = ‖QPΠ‖ = ε and verify its full-space evolution with K=H_C and initial a. Aim to prove L(s)=sin²(εs) for all s≥0, including complete transfer at π/(2ε). The example would certify sharpness for unrestricted bounded static perturbations, not necessarily for local physical defects.

### Planned proof architecture

This is the technical working plan for the five open steps above. It records the proposed mathematical route, not additional proved theorems. Keep general Hilbert-space arguments separate from the concrete graph certificates, and reuse the existing real/imaginary representation of complex states. In the current formalization, the underlying operators act on the real Hilbert space `TileHilbert Vertex`; a complex state is represented by a pair (r,i) with physical squared norm ‖r‖²+‖i‖². The product Banach norm used to construct the exponential is not this physical Hilbert norm. The planned claims concern bounded real symmetric operators acting on both components; extending them to arbitrary complex self-adjoint operators is a separate obligation, not an automatic consequence.

#### Step 1 — Projection and constant-Hamiltonian stability

- Construct a continuous real linear map for the single-cell projection using the two normalized dark/bright vectors D_v and B_v:
  
      Π_v x = ⟨D_v,x⟩D_v + ⟨B_v,x⟩B_v.
  
  Reuse `naturalRemotePart`, `naturalRemoteDarkBright_orthonormal` and `naturalRemotePart_idempotent`. Make the linearity and boundedness explicit so that operator composition and operator norms are available.
- For a certified finite set F, define Π_F = ∑_{v∈F} Π_v and Q_F = I−Π_F. Reuse `naturalTwoState_cross_inner` and the recurrence/disjointness hypotheses to prove Π_vΠ_w=0 for distinct cells. Establish Π_F²=Π_F, symmetry, Q_F²=Q_F, Π_F Q_F=Q_F Π_F=0, Π_F+Q_F=I, orthogonality and the squared-norm budget. Both operator norms are at most one, including the empty-family case. Characterize the range of Π_F exactly as the span of the selected dark/bright planes, not as the space of all states supported on their cells.
- Prove commutation with the actual canonical plateau and every ideal family Hamiltonian using `naturalFamilyHamiltonian_pair_action`, `naturalFamilyHamiltonian_remote_complement` and symmetry. Verify commutation on the full space, not just on the selected basis. An abstract symmetric bounded K commuting with Π_F can then be used in the general dynamical lemmas.
- For normalized initial data fixed by Π_F in both components, construct the ideal and perturbed trajectories using `naturalBoundedEvolution`. Prove that the ideal trajectory stays in the range (for example by commuting the projection with the generator exponential, or by uniqueness of the projected solution). Apply `naturalTrajectory_error_quadratic_le` and the nearest-plane inequality to obtain the finite-family constant-K leakage bound ‖P‖²t² and retained weight at least 1−‖P‖²t². This should hold for arbitrary normalized states in the selected direct sum, not only weighted dark preparations.

#### Step 2 — Constructed piecewise dynamics

- Use a finite time partition 0=t₀<t₁<…<t_m=T, with a bounded symmetric ideal Hamiltonian K_j on each interval and a fixed bounded symmetric perturbation P. Require every K_j to commute with Π_F. Construct the endpoints recursively using `naturalBoundedEvolution (K_j + P)`, then evaluate each segment at elapsed time t−t_j from its own starting state. The three unit-duration preparation intervals are the concrete application, not the only permitted schedule.
- Prove matching at switches using `naturalBoundedEvolution_initial`, continuity across the finite partition, the full real/imaginary equations on open intervals, and conservation of the physical weight on each closed segment. Use `naturalBoundedEvolution_deriv`, `naturalBoundedEvolution_solvesAt` and `naturalBoundedEvolution_weight`. The Hamiltonian need not be continuous at switches, and differentiability of the state there is not asserted.
- Establish uniqueness on each interval by applying the zero derivative of the squared weight to the difference of two solutions with the same initial data, then propagate uniqueness across the partition. Prefer interval-local lemmas accepting continuity on the closed interval and differentiability only on its interior; do not use a global differentiability hypothesis at a switch.
- Extend the quadratic bound to the complete controlled trajectory, using a piecewise comparison of the error norm or an interval-local regularized square-root estimate. Do not restart the leakage bound from zero at every switch: the elapsed-time budget must include the previous intervals. Keep the constructed solution theorem separate from the conditional scalar comparison lemma, so the latter can be reused in Steps 3–4.

#### Step 3 — Effective coupling and the leakage differential inequality

Use Π=Π_F and Q=I−Π. The four blocks ΠPΠ, ΠPQ, QPΠ and QPQ describe internal dynamics, return to the selected space, escape from it and external dynamics respectively. Only the off-diagonal blocks directly change the weight in the selected subspace. Let B=QPΠ and ε=‖B‖; prove 0≤ε≤‖P‖ using the contraction properties of Π and Q.

For a normalized perturbed trajectory (r(t),i(t)), define

    L(t) = ‖Q r(t)‖² + ‖Q i(t)‖²,
    R(t) = ‖Π r(t)‖² + ‖Π i(t)‖² = 1−L(t).

On each open segment, use r′=(K+P)i and i′=−(K+P)r, with KΠ=ΠK. Differentiate the squared norms. Symmetry and commutation cancel the K terms and the QPQ terms; the remaining identity is

    L′(t) = 2(⟨Q r(t), B Π i(t)⟩ − ⟨Q i(t), B Π r(t)⟩).

Apply the operator norm inequality, Cauchy–Schwarz in the real Hilbert space, then Cauchy–Schwarz for the two nonnegative component norms. This yields

    |L′(t)| ≤ 2ε √(L(t) R(t)) = 2ε √(L(t)(1−L(t))).

Prove this identity and inequality for abstract orthogonal bounded projections before applying them to the concrete family. The existing derivative lemmas in `NaturalDynamicalStability` and `NaturalQuadraticStability` are useful templates. If ε=0, the derivative vanishes on every open interval; continuity at switches and L(0)=0 imply exact confinement throughout. This is not a guarantee of preparation fidelity or preservation of the population of each cell.

#### Step 4 — Regularized angular comparison

Direct differentiation of arcsin√L fails at L=0 or L=1. For δ>0, use instead

    θ_δ(t) = arcsin √((L(t)+δ)/(1+2δ)).

Since 0≤L≤1, the square-root argument is strictly between zero and one. On each open interval, prove the chain-rule formula

    |θ_δ′(t)| = |L′(t)| / (2√((L(t)+δ)(1−L(t)+δ))).

The denominator is positive. The identity

    (L+δ)(1−L+δ) = L(1−L)+δ+δ²

and the Step 3 differential inequality give |θ_δ′(t)|≤ε, without division by a possibly zero unregularized factor. Apply the mean-value inequality on each closed segment, including a possibly partial last segment, using continuity at its endpoints and differentiability on its interior. Sum the increments to get θ_δ(t)−θ_δ(0)≤εt. Pass to the limit δ→0 through positive values by continuity of sqrt and arcsin on their relevant domains, with L(0)=0. The intended result is

    arcsin √L(t) ≤ εt.

Use monotonicity of sin on [0,π/2] to derive L(t)≤sin²(εt) for εt≤π/2, and use the weight budget to derive R(t)≥cos²(εt). Combining sin x≤x on this interval with L≤1 and π/2>1 proves the all-time quadratic/trivial envelope min(1,ε²t²). Do not extend the sine-squared upper bound beyond εt=π/2. The zero-coupling case can also be handled directly by Step 3.

Reuse the style of `naturalQuadratic_comparison` (regularization and the convex-interval mean-value estimate) rather than assuming its existing global differentiability hypotheses hold across switches. Check the actual pinned Mathlib chain-rule, inverse-trigonometric and continuity lemmas before choosing the final Lean statement. This scalar comparison is the highest technical-risk part of the plan; it has not been formalized.

#### Step 5 — Exact saturation by equal-energy replicas

Obtain two distinct certified remote cells c,c′ with complete candidate neighborhoods disjoint, using `exact_recurrent_natural_plateau_pairs`. Let a and a′ be their normalized A modes (divide the translated compact modes by √8), with common energy E=C+3/16. Select only c in F, so Πa=a, Qa′=a′ and Πa′=0. Prove these identities from Step 1 and the known orthogonality.

For ε>0 define the real continuous linear map

    P x = ε(⟨a,x⟩a′ + ⟨a′,x⟩a).

Prove symmetry, Pa=εa′, Pa′=εa, vanishing on the orthogonal complement of span{a,a′}, and range exactly that two-dimensional span. Use the orthogonal norm budget to bound ‖P x‖≤ε‖x‖; evaluation on a proves the reverse operator-norm inequality and also ‖QPΠ‖=ε. The rank claim must be proved, not inferred merely from a two-term definition.

The restriction of H_C+P to span{a,a′} has equal diagonal entries E and off-diagonal entries ε. Propose the explicit complex trajectory

    ψ(t)=exp(−iEt)(cos(εt)a − i sin(εt)a′).

Expand it into real and imaginary components, verify the full-space Schrödinger equations using the actual eigenvector equations and the action of P, verify the normalized initial condition, and identify it with the constructed bounded evolution via uniqueness. Then L(t)=sin²(εt) for all t≥0 and complete transfer occurs at π/(2ε). Equality holds in the sharp bound throughout its guaranteed interval; the formula for this particular trajectory remains valid afterwards, but is not a universal all-time upper bound.

The saturating operator is bounded and static but directly couples two spatially separated modes. It is not claimed to be a nearest-neighbor or finite-range physical defect. The general speed bound may already be known; the explicit graph realization and exact formal proof are the focus here.

#### Proposed module boundaries and verification sequence

Names are provisional; split or combine modules if the proof dependencies warrant it. Keep substantive general lemmas reusable rather than duplicating them for every family size.

| Planned module (prefix `AmmannBeenkerNatural`) | Responsibility and dependencies |
| --- | --- |
| `FamilyProjection` | Bounded projections, finite orthogonal sums, range, commutation; reuse the existing leakage and control-selectivity results. |
| `FamilyStability` | Constant-Hamiltonian finite-family quadratic estimate; use FamilyProjection and the existing bounded evolution. |
| `PiecewiseEvolution` | Finite schedules, actual solutions, uniqueness, switch continuity, norm conservation and cumulative quadratic stability. |
| `LeakageCoupling` | Abstract block cancellation and effective-norm differential inequality; apply to the finite-family projection and piecewise dynamics. |
| `SharpLeakage` | General regularized scalar comparison and sharp controlled leakage/retention theorem. |
| `LeakageSaturation` | Concrete equal-energy pair, rank-two perturbation, exact norm and saturating full-space trajectory. |

The projection and saturation algebra can reuse the previous finite-rank and orthogonality proofs. The switch construction and norm estimates carry moderate implementation risk. The scalar comparison, particularly inverse-trigonometric chain rules and the limit at the endpoints, should receive focused attention. These are anticipated technical risks, not evidence of a mathematical failure.

Work incrementally: verify each new substantive module with the pinned Lean/Mathlib environment, update the aggregate imports and §5 module catalogue, and only after successful verification move the corresponding result into the scientific chapter and Verified milestones. Reduce the active roadmap to remaining obligations as steps are completed. Keep the current Palomar packages and root submission files unchanged during mathematical development. The stronger result is only a prospective single submission after all five steps; assess statement selection, Challenge size and official Palomar guidelines at that later stage. Before any merge follow the full documentation review in [Chapter 7](maintenance-rules.md).

**Physical interpretation and limits.** The leakage coupling can represent imperfections in site energies or bond strengths; a large perturbation preserving S may still change its internal state. The proposed saturation example couples spatially separated compact modes directly, so it need not be a realistic local perturbation. After the general result, investigate genuinely local diagonal disorder and edge changes, distance-dependent transfer, state fidelity and long-time behavior. Retain the collective-gap and weak-control questions below; neither is a prerequisite for this gap-free program.

**Literature context.** Compare the planned result with Sergio Albeverio and Alexander K. Motovilov, [Quantum speed limits for time evolution of a system subspace](https://arxiv.org/abs/2011.02778) and [Optimal bounds on the speed of subspace evolution](https://arxiv.org/abs/2111.05677). The general subspace speed limit is not claimed as new. The concrete graph saturation, exact formalization and physically restricted perturbation classes are the scientific questions to assess. Any future registry selection is conditional on completed proofs, independent comparison and scope assessment.

## Motivation and target architecture

Prioritize natural nondegenerate remote pairs on the existing plateau. Do not require engineered degeneracy unless a necessary objective cannot be met by the natural architecture. The central isolated double eigenvalue remains unchanged. L9.1 and L9.2 are completed and retained in [§4.112](plateau-spectral-isolation.md), [§4.113](compact-patch-recurrence.md) and the historical roadmap, not in the active checklist.

<a id="l93--natural-plateau-pairs-exact-energies-and-local-completeness"></a>

## L9.3 — Larger compact-support geometry

The seventeen-site classification is complete. The remaining geometry task concerns larger supports.

- [ ] As a secondary geometry question, enumerate the next graph-distance shells and their full degrees, then test for other compact modes with exact boundary cancellation. A uniform degree alone does not establish an eigenvector. Treat exploratory calculations as unverified until proved.

<a id="l94--spectral-environment-and-the-limits-of-protection"></a>

## L9.4 — Collective spectral environment

The same two natural energies have infinite multiplicity. Individual residual gaps are ruled out, and any collective residual bound is at most 1/16. No positive collective gap has been proved.

- [ ] Distinguish the exact internal level splitting 1/16 from spectral gaps. Determine whether E_A and E_B are isolated spectral points of infinite multiplicity, embedded or accumulation points; investigate gaps between or around them and the distance to the spectrum outside their **full** eigenspaces. No positive collective gap is assumed.
- [ ] Study the uniform bulk L and C I + L, the full canonical H_C and the finite-rank central defect separately. Establish any required essential-spectrum or bounded-inverse claims rigorously; the enclosure [C,C+1] does not imply an interval of spectrum or absence of internal gaps.
- [ ] Where appropriate, use exact local residuals, rigorous finite-region bounds, and full-space estimates with justified invertibility. Numerical spectra can guide conjectures but cannot certify absence of spectrum on the infinite graph.
- [ ] Identify what protection is available through exact local reducing planes even if a global gap is impossible for an individual cell. If a collective spectral gap exists, determine its scope and whether controls preserve it.

<a id="l95--local-addressing-without-additional-static-wells"></a>

## L9.5 — Control strength and protection refinements

Ideal independent spatial addressing and finite-family reduction are proved. Energy selectivity is not required for those ideal protocols; what remains is quantitative refinement under spectral or nonideal constraints.

- [ ] Assess control strengths and any attainable protection against rigorously certified spectral bounds; analyze departures from ideal spatial selectivity.

<a id="l96--exact-preparation-under-the-natural-energy-splitting"></a>

## L9.6 — Weak-control preparation refinements

Exact simultaneous finite-family preparation is proved with the natural rest drift included. Arbitrarily weak controls on the remote pairs are not established.

- [ ] Investigate arbitrary weakness of controls, pulse durations and any attainable spectral protection separately. Do not transfer the fifth registered theorem's prescribed gap fraction without proving appropriate hypotheses.

<a id="l97--free-evolution-storage-and-perturbations"></a>

## L9.7 — Storage and perturbation refinements

Ideal free evolution and bounded finite-time perturbation estimates are proved. The priority proof sequence above addresses the sharp gap-free bounds. The remaining complementary questions concern practical mathematical storage strategies and stronger robustness.

- [ ] Study known-phase tracking, refocusing or other storage strategies if needed. Compare the uniform-zero-potential model with the canonical plateau, retaining the central defect distinction.
- [ ] Investigate concrete onsite disorder, edge perturbations, imperfect addressing and mixing among equal-energy replicas; determine whether stronger or long-time bounds hold.
- [ ] Identify concrete obstructions, and only then consider the smallest additional static local intervention that resolves them. A plateau or a tuned well is not assumed necessary for remote control.

<a id="l98--arbitrary-finite-natural-architecture-and-decision-point"></a>

## L9.8 — Architecture decision and research assessment

Arbitrary finite direct-sum preparation is proved. Registry review and scientific assessment are separate from proof verification.

- [ ] Compare the natural nondegenerate architecture against the alternative engineered architecture below, based on proved results rather than assumed requirements. If an essential objective fails, investigate minimal modifications before pursuing distinct degenerate rest energies.
- [ ] Complete registry review of the independently compared [ninth candidate](natural-finite-preparation-palomar.md) and examine related literature without claiming priority or hardware feasibility.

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

Prioritize L9.4, then weak controls and robustness in L9.5–L9.7; pursue larger-support geometry as a secondary question. Revisit the engineered route only if a necessary requirement fails on the natural plateau. Do not transfer compact-resolvent hypotheses from the confined model to the bounded model, or equate direct-sum systems with tensor-product qubits.

## Historical references

<a id="l91--bounded-plateau-model"></a>

[L9.1 — Bounded plateau model (completed)](multi-qubit-roadmap-history.md#l91--bounded-plateau-model)

<a id="l92--recurrence-of-compact-mode-patches"></a>

[L9.2 — Recurrence of compact-mode patches (completed)](multi-qubit-roadmap-history.md#l92--recurrence-of-compact-mode-patches)

The [complete historical roadmap](multi-qubit-roadmap-history.md) preserves all earlier results, figures, and checklists.
