[↑ Back to table of contents](../README.md#table-of-contents) · [Historical roadmap](research-roadmap-history.md)

<a id="6-roadmap-proof-status-and-next-steps"></a>

<a id="8-research-roadmap-and-current-priorities"></a>

## 5. Research roadmap and open questions

[↑ Back to table of contents](../README.md#table-of-contents)

**Current priority:** Track B / L9. The optimal gap-free leakage proof is complete and independently compared; documentation review, submission and registry review remain separate steps. The next mathematical target has not yet been designated by the author. Track A is paused; the original L6 and L8b–L8e programs are deferred, not abandoned.

This is a roadmap of remaining work, not a catalogue of completed results. See [Chapter 1](../README.md#1-research-overview-and-main-results), the [archived mathematical foundations and verified results](chapter2_old/README.md), and the [module catalogue](building-and-verification.md#41-canonical-lean-module-catalogue) for the scientific record. Section numbers are retained for continuity; §5.3 is reserved for a completed former objective.

**Open work by research track**

| Scope | Status | Remaining objectives |
| --- | --- | --- |
| **Track A — Spectral geometry and analytic zeros** | Paused | [§5.2 Complex resolvent](#52-p2--spectral-foundations-and-the-complex-resolvent-interface), [§5.4 Products and zero certificates](#54-p3--full-spectral-products-and-their-exact-zero-divisors), [§5.5 P4 (Track A part)](#55-p4--a-confined-ammannbeenker-model-and-a-finite-intervention), [§5.6 Relative determinant](#56-local-geometric-defects-and-relative-spectral-products), [§5.7 Finite patches](#57-certified-finite-patch-approximation-and-zero-response), [§5.8 Zero statistics](#58-exploratory-objectives-zero-statistics-and-structural-constraints). |
| **Track B — Localized modes and coherent control** | L9 active; L6 and L8 deferred | [§5.11 Natural remote architecture](#511-l9--independently-controllable-spectrally-protected-localized-qubits-open); deferred [§5.5 Confined dynamics and L6 (Track B part)](#55-p4--a-confined-ammannbeenker-model-and-a-finite-intervention) and [§5.10 Imperfect controls](#510-l8--deferred-robustness-and-control-refinements). |
| **Common foundations and assessment (A + B)** | Conditional or ongoing, according to each application | [§5.2 Shared complex operator foundation](#52-p2--spectral-foundations-and-the-complex-resolvent-interface), [§5.5 Shared geometric refinements](#55-p4--a-confined-ammannbeenker-model-and-a-finite-intervention), [§5.9 Verification and scientific assessment](#59-independent-statement-verification-and-research-interest-assessment). |

The shared foundations are not a third track and do not impose new prerequisites on either program. In particular, the bounded plateau dynamics in Track B do not resolve the confined complex-resolvent problem in Track A; Track A need not wait for quantum-control results.

**Immediate decision point (Track B).** Complete the documentation and verification review of the [tenth candidate](natural-optimal-leakage-palomar.md), which has passed independent comparison but is not registered. Then choose the next mathematical target separately. The [L9 roadmap](multi-qubit-roadmap.md) suggests collective spectral questions (L9.4), followed by control and robustness refinements (L9.5–L9.7), subject to that decision. No positive collective gap, local optimal bound or long-time robustness is assumed.

<a id="81-research-tracks-and-current-priority"></a>

<a id="51-research-tracks-and-current-priority"></a>

**Research tracks and current priority**

[↑ Back to table of contents](../README.md#table-of-contents)

See [research tracks and current priority](research-tracks.md) for the comparison of Track A and Track B and the immediate research question.

<a id="61-p2--spectral-foundations-and-the-complex-resolvent-interface"></a>

<a id="82-p2--spectral-foundations-and-the-complex-resolvent-interface"></a>

### 5.2. P2 — Spectral foundations and the complex-resolvent interface

[↑ Back to table of contents](../README.md#table-of-contents)

**Paused — primarily Track A, with a shared operator foundation.** The real spectral foundations are established in [the infinite-dimensional spectral theory modules](building-and-verification.md#41-canonical-lean-module-catalogue). The remaining interface is complex, on the original confined natural domain.

**Common foundation (A + B):**

- [ ] Construct the required complexification of the confined operator and its natural domain, and relate it to the verified real spectral data. Reuse this foundation where applicable to Track B's confined propagator; it does not block the already verified bounded plateau dynamics.

**Track A — complex resolvent:**

- [ ] Construct the complex shifted inverse on that natural domain.
- [ ] Prove the resolvent identities, analyticity and compression facts
  needed to define $G_S(z)$. The real completeness theorem is not by
  itself this complex-resolvent interface.

<a id="63-p3--full-spectral-products-and-their-exact-zero-divisors"></a>

<a id="84-p3--full-spectral-products-and-their-exact-zero-divisors"></a>

### 5.4. P3 — Full spectral products and their exact zero divisors

[↑ Back to table of contents](../README.md#table-of-contents)

**Paused — Track A.** The full products and zero-counting results are documented in [the canonical product and certified zero-counting modules](building-and-verification.md#41-canonical-lean-module-catalogue). Only the following refinements remain.

- [ ] Derive numerical cofactor and isolation-radius certificates for
  this interacting geometric product. The linear onsite constants cannot
  be transferred unchanged to it.
- [ ] Extend counting to noncircular contours if an application needs
  them. This does not block §5.5. Finite-patch error certificates remain
  the separate task of §5.7.

<a id="64-p4--a-confined-ammannbeenker-model-and-a-finite-intervention"></a>

<a id="85-p4--a-confined-ammannbeenker-model-and-a-finite-intervention"></a>

### 5.5. P4 — A confined Ammann–Beenker model and a finite intervention

[↑ Back to table of contents](../README.md#table-of-contents)

**Mixed scope — Track A paused; Track B confined dynamics and L6 deferred; shared geometry conditional.** The concrete graph, compact crossing and coordinated preparation are documented in [Chapter 1](../README.md#1-research-overview-and-main-results). The original confined operator and the bounded plateau are different models. The latter's verified evolution does not discharge the former's complex-dynamics obligations.

**Track A — analytic and quantitative spectral certificates (paused):**

- [ ] Derive an isolation radius and a nonzero analytic-cofactor lower
  certificate for a specified geometric spectral level or cluster.
  Account for multiplicity; do not assume simple spectrum.
- [ ] Combine these data with a quantitative spectral-tail bound to
  certify a finite-product cutoff and exact disk zero count (§5.4).
  The constants of the worked linear onsite example do not automatically apply here.

**Track B — confined dynamics and original single-edge program L6 (deferred):**

- [ ] Construct a general full complex Hilbert-space unitary propagator for the confined natural-domain Hamiltonian, using the shared foundation of §5.2 where applicable. Prove natural-domain invariance and generator commutation. Define the time-dependent single-edge control and switch-on/off sequence with a well-defined infinite operator and domain.
- [ ] Establish the conserved dark-state occupation for edge-only time-dependent dynamics and characterize the interaction of bright and compact-mode amplitudes with exterior modes.
- [ ] Apply the proved conditional leakage estimates to the constructed evolution. Starting from one compact mode, test a weak edge pulse followed by restoration of the edge and ring-parameter detuning. Certify nontrivial bright mixing, target amplitudes, relative phase, preparation error and leakage; determine the reachability and resource limitations. See the [single-edge research note](edge-control-reachability.md) and [specialized L6/L7/L8 roadmap](bright-spectral-splitting-roadmap.md).

**Common geometric refinements (A + B, only if needed):**

- [ ] Prove a uniform vertex-separation estimate if needed for sharper
  geometric estimates; it is not a prerequisite for the established
  summability and full-product application.
- [ ] Formalize global rotational symmetry, polygonal tiling coverage and
  aperiodicity when these properties are part of a claimed application.
  The present spectral theorem is about the explicitly defined graph.

The literature comparison and expert assessment of the confined crossing belong to the common scientific assessment in [§5.9](#59-independent-statement-verification-and-research-interest-assessment).

<a id="65-local-geometric-defects-and-relative-spectral-products"></a>

<a id="86-local-geometric-defects-and-relative-spectral-products"></a>

### 5.6. Local geometric defects and relative spectral products

[↑ Back to table of contents](../README.md#table-of-contents)

**Paused — Track A.** The relative determinant and its geometric application remain open.

<a id="43-target-a-relative-product-for-a-finite-geometric-defect"></a>

#### 5.6.1. Relative determinant identity — open research target

[↑ Back to table of contents](../README.md#table-of-contents)

Suppose the self-adjoint operators $H$ and
```math
H'=H+\iota_S K\iota_S^*
```
have a strictly positive spectral gap, compact resolvent and inverse-square-summable
ordered spectra. Here $S$ is finite, $\iota_S$ is coordinate insertion and
$K$ is a finite Hermitian matrix (real symmetric in the real model).

After constructing the necessary complex resolvent interface, define the
finite Green matrix and perturbation determinant
```math
G_S(z)=\iota_S^*(H-zI)^{-1}\iota_S,
\qquad
\Delta_S(z)=\det(I+K G_S(z)).
```

The proposed identity to establish is
```math
\frac{F_{H'}(z)}{F_H(z)}
=\frac{\Delta_S(z)\Delta_S(-z)}{\Delta_S(0)^2}.
```

It must be stated away from the original spectrum, with nonvanishing
normalization at zero and a meromorphic interpretation accounting for common
zeros, poles and multiplicities. **This identity is a research target, not a
theorem currently verified in this repository.**

The determinant has finite size, but its Green-matrix entries still depend on
the infinite operator. Certified finite-patch approximation is therefore part
of the intended result, rather than a consequence of the determinant's size.
The framework of finite-rank perturbation determinants is classical; see,
for example, [Golinskii, Spectra of infinite graphs with tails](https://doi.org/10.1080/03081087.2016.1155529).
The verified indexed zero-displacement inequality compares the products'
zeros without a relative determinant; it does not establish the proposed
identity or approximate a determinant. Any originality claim must concern a
precisely identified geometric or quantitative contribution beyond that
framework.

**Remaining proof obligations:**

- [ ] Specify the allowed changes of site energies or couplings and
  prove their finite-support operator representation. If a geometric
  move changes the site set, construct and justify the identification
  used for the two Hilbert spaces.
- [ ] Verify self-adjointness, a strictly positive gap, compact resolvent
  and the summability assumptions for both operators.
- [ ] Construct the complex Green matrix using the interface of §5.2.
  Prove the determinant identity and its normalization, with an explicit
  common domain and meromorphic continuation statement.
- [ ] Track the difference of zero multiplicities through the relative
  identity, including shared zeros and pole cancellations.
- [ ] Relate finite-coordinate observation to the visibility of low
  eigenspaces in the compressed resolvent. Prove any residue-rank or
  nonvanishing statement that is used; do not assume that restriction
  injectivity already supplies the entire determinant theorem.
- [ ] Apply the result to an explicitly verified intervention or geometric
  change in the concrete model. State the resulting information about
  zero response with its actual parameter and energy range.

<a id="66-certified-finite-patch-approximation-and-zero-response"></a>

<a id="87-certified-finite-patch-approximation-and-zero-response"></a>

### 5.7. Certified finite-patch approximation and zero response

[↑ Back to table of contents](../README.md#table-of-contents)

**Paused — Track A.** The objective is a certified approximation to the infinite operator, not merely a finite numerical spectrum.

- [ ] Define a finite-patch operator with explicit boundary conditions and
  its embedded resolvent. Preserve the distinction between truncating a
  fixed confined operator and changing the infinite-volume model.
- [ ] Bound the error of the Green matrix on specified compact sets away
  from spectral poles. Derive any exponential buffer estimate from
  verified locality and barrier assumptions, with explicit constants;
  do not assume a universal exponential rate.
- [ ] Propagate the matrix error to the relative determinant and the
  analytic products, controlling their normalizations. The absolute
  scalar tail budget and the verified linear-growth tail rate are
  available for a fixed spectral sequence; deriving the required data
  from a finite-patch matrix remains to be justified. The worked numerical
  onsite certificate for the linear-growth example does not supply such a matrix error.
- [ ] Certify zero counts in contours and intervals for the finite-patch
  approximation, with multiplicities. The bounded common-domain operator
  spectral zero-cluster certificate is available only after a compatible error bound
  has been proved; it does not identify a finite matrix with the infinite
  operator. The scalar approximation and disk zero-count theorems supply local location estimates with
  exponent $1/m$ and exact counts with multiplicities on disks under a
  strict scalar boundary error. A finite-patch application must still
  construct that error certificate and its boundary margins. Counts on
  noncircular contours and the required finite-patch error bounds remain
  open.
- [ ] Make the resulting error bounds small relative to the spectral
  scale of the proposed application. In statistical comparisons, fix the
  unfolding independently and control its amplification of spectral error.
- [ ] Produce a worked finite certificate for the concrete geometric
  application, separating proved error bounds from numerical evidence.

<a id="67-exploratory-objectives-zero-statistics-and-structural-constraints"></a>

<a id="88-exploratory-objectives-zero-statistics-and-structural-constraints"></a>

### 5.8. Exploratory objectives: zero statistics and structural constraints

[↑ Back to table of contents](../README.md#table-of-contents)

**Exploratory / paused — Track A.** These questions are independent of the established exact zero locations.

- [ ] Define the energy windows, symmetry sectors, normalization and
  averaging procedure for the zero statistics being compared.
- [ ] Investigate whether a specified model or geometric family has local
  correlations approaching a random-matrix law. A CUE/GUE bulk comparison
  targets the sine-kernel process after unfolding, not merely the
  mean density of zeros or one matching histogram.
- [ ] Analyze the operator's symmetry class. The current real model does
  not automatically provide unitary-class statistics; any magnetic
  extension requires complex couplings, verified self-adjointness and
  analysis of residual symmetries.
- [ ] Treat convergence of pair correlations, convergence of all local
  correlations and evidence from finite spectra as different claims.
  None follows from the prescribed line or from the relative-product
  identity.
- [ ] Define an analytically meaningful object from an independently
  specified geometric construction without encoding a desired zero line
  in its factors or an affine coordinate. Investigate whether a proved
  structural mechanism then forces its zeros onto a line.

<a id="68-independent-statement-verification-and-research-interest-assessment"></a>

<a id="89-independent-statement-verification-and-research-interest-assessment"></a>

### 5.9. Independent statement verification and research-interest assessment

[↑ Back to table of contents](../README.md#table-of-contents)

**Common to Track A and Track B — ongoing assessment.** Registry acceptance and mechanical verification do not establish mathematical novelty or experimental relevance.

- [ ] Compare the precise results of both tracks with the relevant specialist literature and obtain independent expert assessment of interest and novelty. For Track B this includes the confined multiplicity-two crossing, the natural finite-family architecture and the completed sharp gap-free leakage result.
- [ ] Keep proof checking, independent comparison of selected statements, registry review and human scientific assessment distinct for each result.

The outstanding scalar cofactor and finite-patch certificates are mathematical work in Track A (§§5.4, 5.6 and 5.7), not independent-verification obligations.

<a id="69-l8a--quantitative-spectral-protection-under-coordinated-controls-verified-refinements-open"></a>

<a id="69-l8a--quantitative-spectral-protection-under-coordinated-controls-open"></a>

<a id="69-l8--deferred-robustness-and-control-refinements"></a>

<a id="810-l8--deferred-robustness-and-control-refinements"></a>

### 5.10. L8 — Deferred robustness and control refinements

[↑ Back to table of contents](../README.md#table-of-contents)

**Deferred — Track B.** Ideal spectral protection and arbitrarily weak protected preparation are completed in [the protected preparation results](../README.md#15-exact-protected-state-preparation-with-arbitrarily-weak-controls). Future L8b–L8e concern nonuniform control errors, leakage, preparation fidelity and robust pulse design; see the [specialized control roadmap](bright-spectral-splitting-roadmap.md).

- [ ] Investigate nonuniform and imperfect coordinated controls, with quantitative leakage, target-state fidelity and robust pulse design. Seek stronger bounds only under additional hypotheses specific to the confined control model; the bounded plateau's sharp universal gap-free result is already proved and is not an open L8 task.

<a id="610-l9--independently-controllable-spectrally-protected-localized-qubits-open"></a>

<a id="811-l9--independently-controllable-spectrally-protected-localized-qubits-open"></a>

### 5.11. L9 — Independently controllable spectrally protected localized qubits (open)

[↑ Back to table of contents](../README.md#table-of-contents)

**Active research direction — Track B; next theorem not yet designated.** The remaining scientific program is to determine the spectral and robustness limits of the natural remote two-state architecture on the unchanged canonical plateau. See [the natural remote architecture and subsequent results](../README.md#18-exact-local-completeness-and-infinite-global-multiplicity-of-compact-eigenstates) for the established results and the [L9 roadmap](multi-qubit-roadmap.md) for the detailed open tasks.

- [ ] Assess stronger bounds for genuinely local onsite or edge perturbations, distance-dependent transfer, target-state fidelity, long-time robustness and extension to arbitrary complex self-adjoint perturbations; see the [L9 roadmap](multi-qubit-roadmap.md).
- [ ] Determine whether the full eigenspaces at the two natural energies have positive collective gaps, or whether other spectral energies accumulate there. An individual residual gap against equal-energy replicas is impossible.
- [ ] Investigate arbitrarily weak spatial controls, variable pulse durations and any collective protection that can actually be proved.
- [ ] Study larger supported modes, concrete disorder, mixing of equal-energy replicas, refocusing and long-time robustness.
- [ ] Assess the natural direct-sum architecture against the deferred alternative of engineered distinct degenerate energies; do not assume tensor-product qubits or add static wells without a demonstrated need.
- [ ] Assess related literature and the research significance of the completed leakage result. The ninth result is registered and the tenth candidate passed independent comparison; registry review and registration are still outstanding.

<a id="historical-references"></a>
<a id="812-historical-references"></a>
<a id="62-p2--quantitative-observation-and-control-of-low-energy-levels"></a>
<a id="512-historical-references"></a>

