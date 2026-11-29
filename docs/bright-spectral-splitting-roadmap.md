# B6–B9 — Detailed confined-control roadmap (deferred)

[↑ Back to table of contents](../README.md#table-of-contents) · [General roadmap](research-roadmap.md) · [Active bounded-plateau roadmap](multi-qubit-roadmap.md)

**Track B — deferred confined-control research (B6–B9).** The current direction is B1–B5 on the bounded plateau; its optimal gap-free leakage proof is complete. See the [bounded-plateau roadmap](multi-qubit-roadmap.md) for remaining objectives. The completed signed splitting, exact coordinated preparation and ideal spectral protection are recorded in [the signed spectral splitting result](../README.md#12-a-one-edge-change-splits-two-energy-levels) and [the coordinated preparation and protection results](../README.md#13-exact-leakage-free-quantum-state-preparation). This roadmap retains only unresolved refinements, including the original single-edge objective. General full-space dynamics for the unbounded confined model are distinct from the now-proved bounded plateau evolution.

## B6 — Full-space dynamics

The exact plane preparation theorem is complete. The following extensions remain.

- [ ] **B6.** Construct the general complex Hilbert-space model and unitary
      full-space propagators for the original confined Hamiltonian; distinguish
      explicit plane trajectories from evolution for arbitrary infinite-space
      initial data. Reuse the shared complexification in [§5.2](research-roadmap.md#52-a1-and-c1--complex-resolvent-and-shared-operator-foundations) where applicable; see [§5.5](research-roadmap.md#55-a2-b6b7-and-c2--confined-model-certificates-dynamics-and-geometry) for the consolidated confined-dynamics objective.

## B7 — Single-edge approximate control (deferred)

**B7 — Single-edge reachability.** The original single-edge and ring-parameter protocol is a distinct objective. The static common dark eigenvector identity is established; the conditional complex conservation argument is known, but has not been formalized for the actual time-dependent evolution. Formalize the dynamical dark-occupation constraint for the actual evolution and certify controlled bright mixing; conditional leakage estimates are not a propagator theorem.

- [ ] Use B6 to construct the actual one-edge switch-on/off sequences and formalize dark occupation conservation under admissible edge-only time dependence.
- [ ] Give a precise target-state preparation theorem with controlled
      phases and amplitudes, stated in a norm or fidelity metric and
      with explicit pulse-strength/length dependence.
- [ ] Prove the leakage/error budget for the complete finite pulse
      sequence, including any residual state after restoring the
      unperturbed Hamiltonian.
- [ ] Compare single-edge versus coordinated control: number of independently changed edges,
      admissible control strengths, pulse cost and leakage. Neither
      exact controllability for single-edge control nor an optimality assertion for coordinated control
      is presently established.

## B8 — Minimal-control questions (optional)

- [ ] **B8 (optional).** Determine whether fewer than eight edges
      can realize a nontrivial exact phase control. No minimality claim
      is made yet.

## B9 — Deferred imperfect-control robustness

- [ ] **B9.** Develop bounds for nonuniform control errors and leakage, preparation fidelity, and robust pulse design in the confined control model. Distinguish sufficient static protection from dynamical robustness; seek sharper bounds under additional relevant hypotheses. The completed bounded-plateau gap-free leakage theorem is not an outstanding B9 objective.
