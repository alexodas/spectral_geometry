# B6–B9 — Detailed confined-control roadmap (deferred)

[↑ Back to table of contents](../README.md#table-of-contents) · [Track B](multi-qubit-roadmap.md#52-track-b--localized-modes-and-coherent-control)

**Status: deferred.** General complex full-space dynamics for the original unbounded confined Hamiltonian are distinct from the verified bounded plateau evolution. The existing exact plane preparation, signed splitting and spectral protection are documented in Chapter 1.

#### B6 — Full-space dynamics

The exact plane preparation theorem is complete. The following extensions remain.

- [ ] Construct a general full complex Hilbert-space unitary propagator for the confined natural-domain Hamiltonian, using [C1](research-roadmap.md#c1--complex-operator-foundation) where applicable. Prove natural-domain invariance and generator commutation; distinguish explicit plane trajectories from evolution for arbitrary infinite-space initial data. Define the time-dependent single-edge control and switch-on/off sequence with a well-defined infinite operator and domain.

#### B7 — Single-edge approximate control (deferred)

**B7 — Single-edge reachability.** The original single-edge and ring-parameter protocol is a distinct objective. The static common dark eigenvector identity is established; the conditional complex conservation argument is known, but has not been formalized for the actual time-dependent evolution. Formalize the dynamical dark-occupation constraint for the actual evolution and certify controlled bright mixing; conditional leakage estimates are not a propagator theorem.

- [ ] Use B6 to construct the actual one-edge switch-on/off sequences and formalize dark occupation conservation under admissible edge-only time dependence.
- [ ] Apply the proved conditional leakage estimates to the constructed evolution. Starting from one compact mode, test a weak edge pulse followed by restoration of the edge and ring-parameter detuning. Certify nontrivial bright mixing, target amplitudes, relative phase, preparation error and leakage; determine reachability and resource limitations.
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

#### B8 — Minimal-control questions (optional)

- [ ] **B8 (optional).** Determine whether fewer than eight edges
      can realize a nontrivial exact phase control. No minimality claim
      is made yet.

#### B9 — Deferred imperfect-control robustness

- [ ] **B9.** Develop bounds for nonuniform control errors and leakage, preparation fidelity, and robust pulse design in the confined control model. Distinguish sufficient static protection from dynamical robustness; seek sharper bounds under additional relevant hypotheses. The completed bounded-plateau gap-free leakage theorem is not an outstanding B9 objective.
