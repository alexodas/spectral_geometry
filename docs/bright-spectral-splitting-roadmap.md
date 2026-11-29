# Dark–bright spectral splitting and control — Lean research roadmap

[↑ Back to table of contents](../README.md#table-of-contents) · [General roadmap](research-roadmap.md) · [Active L9 roadmap](multi-qubit-roadmap.md) · [Historical control roadmap](bright-spectral-splitting-roadmap-history.md)

**Track B — deferred confined-control research (L6, L7 extensions and L8b–L8e).** L9 is the current Track B program; its optimal gap-free leakage proof is complete. See the [L9 roadmap](multi-qubit-roadmap.md) for remaining objectives. The completed L1–L5 splitting, L7 exact preparation and L8a ideal protection are recorded in [the signed spectral splitting result](../README.md#12-a-one-edge-change-splits-two-energy-levels) and [the coordinated preparation and protection results](../README.md#13-exact-leakage-free-quantum-state-preparation). This roadmap retains only unresolved refinements and the original L6 path. The current next-step identifiers are B6–B9 in the [general roadmap](research-roadmap.md#5-research-roadmap-and-open-questions); the L labels retain their historical meaning. General full-space dynamics for the unbounded confined model are distinct from the now-proved bounded plateau evolution.

<a id="6-l7--exact-two-mode-preparation-without-leakage-verified"></a>

<a id="6-l7--remaining-full-space-dynamics-and-minimal-control-questions"></a>

## L7 — Remaining full-space dynamics and minimal-control questions

The exact plane preparation theorem is complete. The following extensions remain.

- [ ] **B6.** Construct the general complex Hilbert-space model and unitary
      full-space propagators for the original confined Hamiltonian; distinguish
      explicit plane trajectories from evolution for arbitrary infinite-space
      initial data. Reuse the shared complexification in [§5.2](research-roadmap.md#52-p2--spectral-foundations-and-the-complex-resolvent-interface) where applicable; see [§5.5](research-roadmap.md#55-p4--a-confined-ammannbeenker-model-and-a-finite-intervention) for the consolidated confined-dynamics objective.
- [ ] **B8 (optional).** Determine whether fewer than eight edges
      can realize a nontrivial exact phase control. No minimality claim
      is made yet.

<a id="7-preserved-original-direction-l6--single-edge-approximate-control-deferred-not-cancelled"></a>

## Preserved original direction: L6 — single-edge approximate control (DEFERRED, NOT CANCELLED)

**B7 — Single-edge reachability.** The original single-edge and ring-parameter protocol is a distinct objective. The [research note](edge-control-reachability.md#an-obstruction-to-edge-only-state-preparation) establishes the static common dark eigenvector identity and documents the conditional complex conservation argument. Formalize the dynamical dark-occupation constraint for the actual evolution and certify controlled bright mixing; conditional leakage estimates are not a propagator theorem.

- [ ] Use B6 to construct the actual one-edge switch-on/off sequences and formalize dark occupation conservation under admissible edge-only time dependence.
- [ ] Give a precise target-state preparation theorem with controlled
      phases and amplitudes, stated in a norm or fidelity metric and
      with explicit pulse-strength/length dependence.
- [ ] Prove the leakage/error budget for the complete finite pulse
      sequence, including any residual state after restoring the
      unperturbed Hamiltonian.
- [ ] Compare L6 versus L7: number of independently changed edges,
      admissible control strengths, pulse cost and leakage. Neither
      exact controllability for L6 nor an optimality assertion for L7
      is presently established.

<a id="8-l8--robustness-of-the-embedded-qubit-open"></a>

<a id="8-l8--deferred-imperfect-control-robustness"></a>

## L8 — Deferred imperfect-control robustness

<a id="l8a--quantitative-spectral-protection-under-coordinated-controls-verified-refinements-open"></a>

- [ ] **B9.** Develop bounds for nonuniform control errors and leakage, preparation fidelity, and robust pulse design (L8b–L8e) in the confined control model. Distinguish sufficient static protection from dynamical robustness; seek sharper bounds under additional relevant hypotheses. The completed bounded-plateau gap-free leakage theorem is not an outstanding L8 objective.

## Historical references

<a id="1-established-starting-point"></a>

[1. Established starting point](bright-spectral-splitting-roadmap-history.md#1-established-starting-point)

<a id="2-quantitative-real-point-spectrum-splitting-l1l5-verified"></a>

[2. Quantitative real point-spectrum splitting: L1–L5 verified](bright-spectral-splitting-roadmap-history.md#2-quantitative-real-point-spectrum-splitting-l1l5-verified)

<a id="3-proof-milestones-ordered-by-dependency"></a>

[3. Proof milestones, ordered by dependency](bright-spectral-splitting-roadmap-history.md#3-proof-milestones-ordered-by-dependency)

<a id="4-efficient-lean-development-sequence"></a>

[4. Efficient Lean development sequence](bright-spectral-splitting-roadmap-history.md#4-efficient-lean-development-sequence)

<a id="5-l5-palomar-candidate-editorial-feedback-and-correction"></a>

[5. L5 Palomar candidate, editorial feedback and correction](bright-spectral-splitting-roadmap-history.md#5-l5-palomar-candidate-editorial-feedback-and-correction)

<a id="l7a--exact-invariant-plane-algebra-complete"></a>

[L7a — exact invariant-plane algebra (COMPLETE)](bright-spectral-splitting-roadmap-history.md#l7a--exact-invariant-plane-algebra-complete)

<a id="l7b--exact-effective-controls-and-reachability-algebra-complete-algebraically"></a>

[L7b — exact effective controls and reachability algebra (COMPLETE ALGEBRAICALLY)](bright-spectral-splitting-roadmap-history.md#l7b--exact-effective-controls-and-reachability-algebra-complete-algebraically)

<a id="l7c--exact-complex-compact-plane-preparation-verified"></a>

[L7c — exact complex compact-plane preparation (VERIFIED)](bright-spectral-splitting-roadmap-history.md#l7c--exact-complex-compact-plane-preparation-verified)

The historical document preserves the complete earlier proof milestones, candidate feedback, corrections, and registrations.
