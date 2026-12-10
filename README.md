# Spectral Geometry

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24012128.svg)](https://doi.org/10.5281/zenodo.24012128)

**A research program in Lean 4 and Mathlib studying how local changes to
operators on infinite geometric graphs affect their energy levels and the
zeros of analytic functions built from those levels, and how localized
states can be isolated and controlled on such graphs.**

[Alessandro Odasso](https://orcid.org/0009-0008-1900-0330), who is not a mathematician, conceived and directs this research to explore the scientific capabilities of large language models. The theorem statements and Lean proof development were generated with OpenAI ChatGPT under his direction, according to his account. Lean and Mathlib provide machine-checked formal proofs; Palomar provides an independent statement-verification framework. No independent human mathematical peer review is claimed.

## Table of contents

Select a chapter or section to open its heading.

- [1. Research overview and main results](#1-research-overview-and-main-results)
  - [1.1. Exactly two localized crossing states](#11-exactly-two-localized-crossing-states)
    - [1.1.1. Visual summary of the first theorem](#111-visual-summary-of-the-first-theorem)
  - [1.2. A one-edge change splits two energy levels](#12-a-one-edge-change-splits-two-energy-levels)
    - [1.2.1. Visual summary of the second theorem](#121-visual-summary-of-the-second-theorem)
  - [1.3. Exact leakage-free quantum state preparation](#13-exact-leakage-free-quantum-state-preparation)
    - [1.3.1. Visual summary of the third theorem](#131-visual-summary-of-the-third-theorem)
  - [1.4. Spectral protection during coordinated control](#14-spectral-protection-during-coordinated-control)
    - [1.4.1. Visual summary of the fourth theorem](#141-visual-summary-of-the-fourth-theorem)
  - [1.5. Exact protected state preparation with arbitrarily weak controls](#15-exact-protected-state-preparation-with-arbitrarily-weak-controls)
    - [1.5.1. Visual summary of the fifth theorem](#151-visual-summary-of-the-fifth-theorem)
  - [1.6. An isolated double eigenvalue without global confinement](#16-an-isolated-double-eigenvalue-without-global-confinement)
    - [1.6.1. Visual summary of the sixth theorem](#161-visual-summary-of-the-sixth-theorem)
  - [1.7. Exact spatial replication of compact localized eigenstates](#17-exact-spatial-replication-of-compact-localized-eigenstates)
    - [1.7.1. Visual summary of the seventh theorem](#171-visual-summary-of-the-seventh-theorem)
  - [1.8. Exact local completeness and infinite global multiplicity of compact eigenstates](#18-exact-local-completeness-and-infinite-global-multiplicity-of-compact-eigenstates)
    - [1.8.1. Visual summary of the eighth theorem](#181-visual-summary-of-the-eighth-theorem)
  - [1.9. Exact simultaneous leakage-free preparation of localized states](#19-exact-simultaneous-leakage-free-preparation-of-localized-states)
    - [1.9.1. Visual summary of the ninth theorem](#191-visual-summary-of-the-ninth-theorem)
  - [1.10. Sharp gap-free leakage bounds and exact saturation on an infinite Ammann–Beenker graph](#110-sharp-gap-free-leakage-bounds-and-exact-saturation-on-an-infinite-ammannbeenker-graph)
    - [1.10.1. Visual summary of the tenth theorem](#1101-visual-summary-of-the-tenth-theorem)
  - [1.11. Exact protection against localized defects on an infinite Ammann–Beenker graph](#111-exact-protection-against-localized-defects-on-an-infinite-ammannbeenker-graph)
    - [1.11.1. Visual summary of the eleventh theorem](#1111-visual-summary-of-the-eleventh-theorem)
  - [1.12. Quantitative availability of protected cells on an infinite Ammann–Beenker graph](#112-quantitative-availability-of-protected-cells-on-an-infinite-ammannbeenker-graph)
    - [1.12.1. Visual summary of the twelfth theorem](#1121-visual-summary-of-the-twelfth-theorem)
  - [1.13. Exact leakage coupling and local cancellation on an infinite Ammann–Beenker graph](#113-exact-leakage-coupling-and-local-cancellation-on-an-infinite-ammannbeenker-graph)
    - [1.13.1. Visual summary of the thirteenth theorem](#1131-visual-summary-of-the-thirteenth-theorem)
  - [1.14. Exact Two-Qubit Product-State Preparation without Leakage on an Infinite Ammann–Beenker Graph](#114-exact-two-qubit-product-state-preparation-without-leakage-on-an-infinite-ammannbeenker-graph)
    - [1.14.1. Visual summary of the fourteenth theorem](#1141-visual-summary-of-the-fourteenth-theorem)
  - [1.15. Exact Product-State Preparation of Arbitrarily Large Finite Quantum Registers on an Infinite Ammann–Beenker Graph](#115-exact-product-state-preparation-of-arbitrarily-large-finite-quantum-registers-on-an-infinite-ammannbeenker-graph)
    - [1.15.1. Visual summary of the fifteenth theorem](#1151-visual-summary-of-the-fifteenth-theorem)
  - [1.16. Exact Phase-Controlled Entanglement through Radial Interactions on an Infinite Ammann–Beenker Graph](#116-exact-phase-controlled-entanglement-through-radial-interactions-on-an-infinite-ammannbeenker-graph)
    - [1.16.1. From independent qubits to an interacting pair](#1161-from-independent-qubits-to-an-interacting-pair)
    - [1.16.2. Why physical distance reveals parity](#1162-why-physical-distance-reveals-parity)
    - [1.16.3. Changing entanglement without changing probabilities](#1163-changing-entanglement-without-changing-probabilities)
    - [1.16.4. Why this result matters](#1164-why-this-result-matters)
  - [1.17. Exact simultaneous preparation of arbitrarily many independent identical entangled pairs without leakage on an Infinite Ammann–Beenker Graph](#117-exact-simultaneous-preparation-of-arbitrarily-many-independent-identical-entangled-pairs-without-leakage-on-an-infinite-ammannbeenker-graph)
    - [1.17.1. From one entangled pair to many](#1171-from-one-entangled-pair-to-many)
    - [1.17.2. One radial law, fixed before the number of pairs](#1172-one-radial-law-fixed-before-the-number-of-pairs)
    - [1.17.3. Identical states, not just identical entanglement](#1173-identical-states-not-just-identical-entanglement)
    - [1.17.4. No leakage and identical-particle encodings](#1174-no-leakage-and-identical-particle-encodings)
    - [1.17.5. Why this result matters](#1175-why-this-result-matters)
  - [1.18. Exact independent single-qubit unitary control in arbitrarily large quantum registers, including entangled states, without leakage on an infinite Ammann–Beenker graph](#118-exact-independent-single-qubit-unitary-control-in-arbitrarily-large-quantum-registers-including-entangled-states-without-leakage-on-an-infinite-ammannbeenker-graph)
    - [1.18.1. From state preparation to a quantum gate](#1181-from-state-preparation-to-a-quantum-gate)
    - [1.18.2. Three local pulses on the actual graph](#1182-three-local-pulses-on-the-actual-graph)
    - [1.18.3. An exact gate on every input](#1183-an-exact-gate-on-every-input)
    - [1.18.4. No leakage, including entangled states](#1184-no-leakage-including-entangled-states)
    - [1.18.5. Resources, significance and limits](#1185-resources-significance-and-limits)
  - [1.19. Exact programmable all-to-all two-qubit entangling control in arbitrarily large finite quantum registers without leakage on an infinite Ammann–Beenker graph](#119-exact-programmable-all-to-all-two-qubit-entangling-control-in-arbitrarily-large-finite-quantum-registers-without-leakage-on-an-infinite-ammannbeenker-graph)
    - [1.19.1. From preparation to programmable control](#1191-from-preparation-to-programmable-control)
    - [1.19.2. Exact statement and physical model](#1192-exact-statement-and-physical-model)
    - [1.19.3. How the unwanted interactions cancel](#1193-how-the-unwanted-interactions-cancel)
    - [1.19.4. Finite-duration gates on the actual graph](#1194-finite-duration-gates-on-the-actual-graph)
    - [1.19.5. Quantum information and quantitative resources](#1195-quantum-information-and-quantitative-resources)
    - [1.19.6. Why this result matters](#1196-why-this-result-matters)
    - [1.19.7. Visual summary of the nineteenth theorem](#1197-visual-summary-of-the-nineteenth-theorem)
- [2. Work in progress](docs/work-in-progress.md#2-work-in-progress)
  - [2.1. Current target theorem](docs/work-in-progress.md#21-current-target-theorem)
  - [2.2. Intermediate steps](docs/work-in-progress.md#22-intermediate-steps)
- [3. Scientific audience and possible relevance](docs/scientific-audience.md#3-scientific-audience-and-possible-relevance)
  - [3.1. Spectral theory and discrete Schrödinger operators](docs/scientific-audience.md#31-spectral-theory-and-discrete-schrödinger-operators)
  - [3.2. Quasicrystals and compact localized states](docs/scientific-audience.md#32-quasicrystals-and-compact-localized-states)
  - [3.3. Wave control and photonic lattices](docs/scientific-audience.md#33-wave-control-and-photonic-lattices)
  - [3.4. Localized spectral defects](docs/scientific-audience.md#34-localized-spectral-defects)
  - [3.5. Spectral graph theory and aperiodic order](docs/scientific-audience.md#35-spectral-graph-theory-and-aperiodic-order)
  - [3.6. Formalized mathematics](docs/scientific-audience.md#36-formalized-mathematics)
  - [3.7. Quantum information and localized quantum registers](docs/scientific-audience.md#37-quantum-information-and-localized-quantum-registers)
- [4. Building and verification](docs/building-and-verification.md#4-building-and-verification)
  - [4.1. Canonical Lean module catalogue](docs/building-and-verification.md#41-canonical-lean-module-catalogue)
  - [4.2. Lean toolchain and build commands](docs/building-and-verification.md#42-lean-toolchain-and-build-commands)
  - [4.3. Palomar and independent statement verification](docs/building-and-verification.md#43-palomar-and-independent-statement-verification)
    - [4.3.1. Exact multiplicity of the confined crossing](docs/building-and-verification.md#431-exact-multiplicity-of-the-confined-crossing)
    - [4.3.2. Signed spectral splitting under a single-edge perturbation](docs/building-and-verification.md#432-signed-spectral-splitting-under-a-single-edge-perturbation)
    - [4.3.3. Exact leakage-free preparation by coordinated controls](docs/building-and-verification.md#433-exact-leakage-free-preparation-by-coordinated-controls)
    - [4.3.4. Spectral protection during coordinated control](docs/building-and-verification.md#434-spectral-protection-during-coordinated-control)
    - [4.3.5. Exact protected preparation with arbitrarily weak controls](docs/building-and-verification.md#435-exact-protected-preparation-with-arbitrarily-weak-controls)
    - [4.3.6. Isolated double eigenvalue on the bounded plateau](docs/building-and-verification.md#436-isolated-double-eigenvalue-on-the-bounded-plateau)
    - [4.3.7. Exact recurrence and replication of compact modes](docs/building-and-verification.md#437-exact-recurrence-and-replication-of-compact-modes)
    - [4.3.8. Local completeness and infinite spectral multiplicity](docs/building-and-verification.md#438-local-completeness-and-infinite-spectral-multiplicity)
    - [4.3.9. Exact simultaneous leakage-free preparation](docs/building-and-verification.md#439-exact-simultaneous-leakage-free-preparation)
    - [4.3.10. Sharp gap-free leakage and exact saturation](docs/building-and-verification.md#4310-sharp-gap-free-leakage-and-exact-saturation)
    - [4.3.11. Exact protection against localized defects](docs/building-and-verification.md#4311-exact-protection-against-localized-defects)
    - [4.3.12. Quantitative availability of protected cells](docs/building-and-verification.md#4312-quantitative-availability-of-protected-cells)
    - [4.3.13. Exact leakage coupling and local cancellation](docs/building-and-verification.md#4313-exact-leakage-coupling-and-local-cancellation)
    - [4.3.14. Exact two-qubit product-state preparation](docs/building-and-verification.md#4314-exact-two-qubit-product-state-preparation)
    - [4.3.15. Exact finite-register product-state preparation](docs/building-and-verification.md#4315-exact-finite-register-product-state-preparation)
    - [4.3.16. Exact radial phase-controlled entanglement](docs/building-and-verification.md#4316-exact-radial-phase-controlled-entanglement)
    - [4.3.17. Exact simultaneous preparation of identical entangled pairs](docs/building-and-verification.md#4317-exact-simultaneous-preparation-of-identical-entangled-pairs)
    - [4.3.18. Exact independent single-qubit unitary control](docs/building-and-verification.md#4318-exact-independent-single-qubit-unitary-control)
    - [4.3.19. Exact programmable all-to-all two-qubit entangling control](docs/building-and-verification.md#4319-exact-programmable-all-to-all-two-qubit-entangling-control)
  - [4.4. Human direction and AI-generated mathematics](docs/building-and-verification.md#44-human-direction-and-ai-generated-mathematics)
  - [4.5. Running independent verification](docs/building-and-verification.md#45-running-independent-verification)
- [5. Research roadmap and open questions](docs/research-roadmap.md#5-research-roadmap-and-open-questions)
  - [5.1. Track A — Spectral geometry and analytic zeros](docs/research-tracks.md#51-track-a--spectral-geometry-and-analytic-zeros)
    - [A1 — Complex resolvent and Green-matrix interface](docs/research-tracks.md#a1--complex-resolvent-and-green-matrix-interface)
    - [A2 — Quantitative spectral-product and zero certificates](docs/research-tracks.md#a2--quantitative-spectral-product-and-zero-certificates)
    - [A3 — Local geometric defects and relative spectral products](docs/research-tracks.md#a3--local-geometric-defects-and-relative-spectral-products)
    - [A4 — Certified finite-patch approximation and zero response](docs/research-tracks.md#a4--certified-finite-patch-approximation-and-zero-response)
    - [A5 — Zero statistics and symmetry classes](docs/research-tracks.md#a5--zero-statistics-and-symmetry-classes)
    - [A6 — Structural zero constraints](docs/research-tracks.md#a6--structural-zero-constraints)
  - [5.2. Track B — Localized modes and coherent control](docs/multi-qubit-roadmap.md#52-track-b--localized-modes-and-coherent-control)
    - [B10 — Tensor-product quantum registers](docs/multi-qubit-roadmap.md#b10--tensor-product-quantum-registers)
      - [B10.4 — Optional central-cell inclusion](docs/multi-qubit-roadmap.md#b104--optional-central-cell-inclusion)
    - [B11 — Exact geometry-induced entanglement](docs/multi-qubit-roadmap.md#b11--exact-geometry-induced-entanglement)
      - [B11.1 — Interaction classification and obstructions](docs/multi-qubit-roadmap.md#b111--interaction-classification-and-obstructions)
      - [B11.2 — Parity and degree as logical observables](docs/multi-qubit-roadmap.md#b112--parity-and-degree-as-logical-observables)
      - [B11.3 — Ring-selective spatial response and minimal interaction construction](docs/multi-qubit-roadmap.md#b113--ring-selective-spatial-response-and-minimal-interaction-construction)
      - [B11.4 — Optional dynamical mediator and closed-cycle entangling pulse](docs/multi-qubit-roadmap.md#b114--optional-dynamical-mediator-and-closed-cycle-entangling-pulse)
    - [B12 — Inflation-induced high-fidelity entangling gates](docs/multi-qubit-roadmap.md#b12--inflation-induced-high-fidelity-entangling-gates)
      - [B12.1 — Uniform physical-space approximation of parity](docs/multi-qubit-roadmap.md#b121--uniform-physical-space-approximation-of-parity)
      - [B12.2 — Quantitative full-space gate accuracy](docs/multi-qubit-roadmap.md#b122--quantitative-full-space-gate-accuracy)
      - [B12.3 — Physical interaction and resource assessment](docs/multi-qubit-roadmap.md#b123--physical-interaction-and-resource-assessment)
    - [B13 — Geometric pairing and selective coupling](docs/multi-qubit-roadmap.md#b13--geometric-pairing-and-selective-coupling)
    - [B14 — Scalable interacting quantum architecture](docs/multi-qubit-roadmap.md#b14--scalable-interacting-quantum-architecture)
    - [B1 — Collective spectral environment](docs/multi-qubit-roadmap.md#b1--collective-spectral-environment)
    - [B2 — Control strength and protection refinements](docs/multi-qubit-roadmap.md#b2--control-strength-and-protection-refinements)
    - [B3 — Storage and perturbation refinements](docs/multi-qubit-roadmap.md#b3--storage-and-perturbation-refinements)
      - [B3.1 — Cell selection under distributed perturbations](docs/multi-qubit-roadmap.md#b31--cell-selection-under-distributed-perturbations)
        - [B3.1.2 — Quantitative availability of protected cells](docs/multi-qubit-roadmap.md#b312--quantitative-availability-of-protected-cells)
        - [B3.1.4 — Obstructions and limits of cell selection](docs/multi-qubit-roadmap.md#b314--obstructions-and-limits-of-cell-selection)
        - [B3.1.5 — Geometry-induced protection under quasiperiodic perturbations](docs/multi-qubit-roadmap.md#b315--geometry-induced-protection-under-quasiperiodic-perturbations)
        - [B3.1.6 — Geometric abundance of protected cells](docs/multi-qubit-roadmap.md#b316--geometric-abundance-of-protected-cells)
        - [B3.1.7 — Arbitrary finite families of protected localized systems](docs/multi-qubit-roadmap.md#b317--arbitrary-finite-families-of-protected-localized-systems)
    - [B4 — Larger compact-support geometry](docs/multi-qubit-roadmap.md#b4--larger-compact-support-geometry)
    - [B5 — Architecture decision and research assessment](docs/multi-qubit-roadmap.md#b5--architecture-decision-and-research-assessment)
      - [B5.1 — Two degenerate pairs at distinct rest energies](docs/multi-qubit-roadmap.md#b51--two-degenerate-pairs-at-distinct-rest-energies)
      - [B5.2 — Individual full-spectrum isolation](docs/multi-qubit-roadmap.md#b52--individual-full-spectrum-isolation)
      - [B5.3 — Independent local controls](docs/multi-qubit-roadmap.md#b53--independent-local-controls)
      - [B5.4 — Protected arbitrary-target preparation](docs/multi-qubit-roadmap.md#b54--protected-arbitrary-target-preparation)
      - [B5.5 — Switch-off and storage](docs/multi-qubit-roadmap.md#b55--switch-off-and-storage)
      - [B5.6 — Arbitrary finite architecture](docs/multi-qubit-roadmap.md#b56--arbitrary-finite-architecture)
    - [B6 — Full-space dynamics](docs/bright-spectral-splitting-roadmap.md#b6--full-space-dynamics)
    - [B7 — Single-edge approximate control (deferred)](docs/bright-spectral-splitting-roadmap.md#b7--single-edge-approximate-control-deferred)
    - [B8 — Minimal-control questions (optional)](docs/bright-spectral-splitting-roadmap.md#b8--minimal-control-questions-optional)
    - [B9 — Deferred imperfect-control robustness](docs/bright-spectral-splitting-roadmap.md#b9--deferred-imperfect-control-robustness)
  - [Shared work (A + B)](docs/research-roadmap.md#shared-work-a--b)
    - [C1 — Complex operator foundation](docs/research-roadmap.md#c1--complex-operator-foundation)
    - [C2 — Conditional geometric refinements](docs/research-roadmap.md#c2--conditional-geometric-refinements)
    - [C3 — Independent verification and scientific assessment](docs/research-roadmap.md#c3--independent-verification-and-scientific-assessment)
- [6. Research methodology and maintenance rules](docs/maintenance-rules.md#6-research-methodology-and-maintenance-rules)
  - [6.1. Scientific record and navigation](docs/maintenance-rules.md#61-scientific-record-and-navigation)
  - [6.2. Roadmap policy: remaining work only](docs/maintenance-rules.md#62-roadmap-policy-remaining-work-only)
  - [6.3. Verification and Palomar packaging](docs/maintenance-rules.md#63-verification-and-palomar-packaging)
  - [6.4. Plain English and scientific documentation](docs/maintenance-rules.md#64-plain-english-and-scientific-documentation)
  - [6.5. Scientific significance and mathematical distinctiveness](docs/maintenance-rules.md#65-scientific-significance-and-mathematical-distinctiveness)
  - [6.6. Research workflow](docs/maintenance-rules.md#66-research-workflow)
- [7. References](#7-references)

## 1. Research overview and main results

[↑ Back to table of contents](#table-of-contents)

The following sections present the nineteen main results of this ongoing research project, sixteen of which have been registered in the Palomar Registry. Registration notes distinguish current registration status from preserved historical pre-registration descriptions. Historical theorem summaries describe their own scope at consolidation; subsequent theorems resolve some of their former open objectives.

[↑ Back to table of contents](#table-of-contents)

### 1.1. Exactly two localized crossing states

At a particular energy, the network has two localized wave patterns, which we call A and B. An earlier theorem, registered with Palomar on 6 November 2026 as [PALOMAR-2026-11-06-000012 (version 1)](https://palomar-registry.org/entry?id=PALOMAR-2026-11-06-000012&version=1), proved that these two patterns account for all independent states at that energy in the entire infinite network.

Further results proved in Lean establish that, at this special setting, no other real energy level lies within a distance of 1/128 of their common energy.

The exact multiplicity is the registered result; the quantitative baseline gap is a separate Lean-verified theorem.

[↑ Back to table of contents](#table-of-contents)

#### 1.1.1. Visual summary of the first theorem

[↑ Back to table of contents](#table-of-contents)

![Exact multiplicity of the compact crossing](docs/figures/theorem-01-compact-crossing.svg)

*Figure — Actual central seventeen-site geometry with the two eight-site supports A and B. Exterior vertices are omitted. The entire eigenspace at the crossing has dimension two. The baseline gap is a separate Lean-verified result.*

[↑ Back to table of contents](#table-of-contents)

### 1.2. A one-edge change splits two energy levels

One way to change the energies is to change a parameter that affects the first ring of the network. This raises or lowers the energy of A by exactly the parameter change, while leaving the energy of B unchanged. Both patterns remain exact eigenstates of the infinite system, without spreading outside their original localized forms. The spectral gap was proved at the original setting; for sufficiently small changes to this parameter, separation from the other energy levels also follows from the general eigenvalue-stability estimates already established in Lean.

Another way is to change the strength of a single edge connecting the two rings. Here the situation is more subtle. One combination of the original patterns, called the dark state, remains protected at the original energy. The other, called the bright state, responds to the change and interacts with the rest of the infinite network.

The second theorem, separately registered with Palomar on 23 November 2026 as [PALOMAR-2026-11-23-000017 (version 1)](https://palomar-registry.org/entry?id=PALOMAR-2026-11-23-000017&version=1), proves what actually happens in this second case. For a sufficiently small, nonzero edge change, there are exactly two distinct real energy levels represented by eigenvectors in a specified narrow range. One remains fixed, while the other moves upward when the edge is strengthened and downward when it is weakened. Each level has only one independent wave pattern.

The theorem also gives two precise numerical guarantees. The moving energy differs from the original energy plus one quarter of the edge change by no more than 112 times the square of that change. For a normalized wave at the moving energy, the size of the part extending beyond the original two-state space is at most 64 times the square root of 7, multiplied by the absolute size of the edge change.

This means that we can make the external part of the moving wave as small as desired while keeping the two energy levels distinct. These are exact results for the infinite system, not predictions from a simplified two-state model.

What happens if the edge change is temporary? Separate theorems, already proved in Lean, study an edge change applied for a period of time and then switched off. They give a bound on the wave's component outside the original two-state space: no more than 512 times the absolute size of the edge change, multiplied by the initial wave's size. This bound is independent of the duration of the pulse and of the time elapsed after switching it off.

These temporal conclusions are conditional: they assume that the supplied evolution preserves norms, preserves the operator's mathematical domain, and commutes with the relevant Hamiltonian during each stage. A general physical quantum propagator has not yet been constructed in this formalization.

The results fit together in a natural way. Changing the first-ring parameter offers an exact way to adjust the relative energies of the two original patterns without changing their shapes. Changing the connecting edge produces a genuine energy separation involving a bright-derived state, while the associated spreading into the infinite network can be kept small. The temporal results complement these spectral findings by showing that, under suitable evolution assumptions, the wave remains close to the original two-state space during and after a temporary edge change.

The exact signed spectral-splitting theorem is the second registered result; the baseline gap and conditional pulse bounds are not independently selected as standalone statements.

[↑ Back to table of contents](#table-of-contents)

#### 1.2.1. Visual summary of the second theorem

[↑ Back to table of contents](#table-of-contents)

![Signed splitting under a single-edge change](docs/figures/theorem-02-single-edge-splitting.svg)

*Figure — The changed edge is highlighted. The dark energy remains fixed and the bright-derived level moves with the sign of the change. The dashed line is the linear approximation, not an exact eigenvalue curve. The displayed bounds hold under the small-change hypotheses.*

[↑ Back to table of contents](#table-of-contents)

### 1.3. Exact leakage-free quantum state preparation

We study a particular infinite Ammann–Beenker network, an octagonal mathematical graph with a confining potential. At a special energy it supports two localized wave patterns, A and B. Their normalized sum is called the dark state, and their normalized difference the bright state. The result registered as [PALOMAR-2026-11-06-000012 (version 1)](https://palomar-registry.org/entry?id=PALOMAR-2026-11-06-000012&version=1) proves that the two patterns account for all independent states at the crossing energy, and the result registered as [PALOMAR-2026-11-23-000017 (version 1)](https://palomar-registry.org/entry?id=PALOMAR-2026-11-23-000017&version=1) proves that changing a single edge splits this energy while allowing a small part of the bright-derived wave to spread into the rest of the network.

The third registered theorem asks whether we can prepare any desired mixture of the dark and bright waves without any such spreading. The answer is yes, under two independently adjustable signed real controls. The first changes a common parameter on the eight vertices of the first ring, shifting the energy of A relative to B. The second changes eight genuine edges connecting corresponding sites on the two rings, all by the same amount. These edges are distinct and share no endpoints. Their combined effect leaves the dark state unchanged and shifts the bright energy by twice the edge-strength change. Both controls preserve the original two-state space exactly on the full infinite graph.

The controls change the state in different ways: one mixes the dark and bright amplitudes, while the other changes their relative phase. By applying three consecutive pulses of unit duration (edge control, first-ring control, edge control), we can start with the dark wave and reach any chosen normalized pair of complex dark and bright amplitudes, including the pure bright wave. The final state differs from the desired state only by a common phase of modulus one, which does not change the relative amplitudes or the physical ray. The accumulated phase is given explicitly. The pulse strengths can be chosen from the magnitudes and phases of the desired amplitudes.

The result concerns the actual infinite operator, not a numerical simulation or a two-state approximation. Lean constructs a continuous time-dependent state as two real square-summable graph vectors representing its real and imaginary parts. These vectors lie in the natural domain of the unbounded Hamiltonian at every time and satisfy the coupled full-graph Schrödinger equations during each open pulse interval. The total squared complex norm stays exactly one. The part of each vector outside the original localized two-state space is exactly zero throughout the protocol, including both switching times and the final state. No small-control assumption or pre-existing time-evolution map is required. The Hamiltonian may change discontinuously at the switches, so differentiability at the switching instants is not asserted.

This is an existence theorem for preparation from the dark state in this specified compact plane with independently tunable signed controls. It does not construct a general complex unitary propagator for arbitrary initial data on the infinite graph, prove phase-sensitive equality without a common phase, claim an optimal number of controlled edges, or establish experimental feasibility or originality. The earlier single-edge spectral-splitting theorem is a separate result.

**Palomar registration.** The third result was registered on 25 November 2026 as [PALOMAR-2026-11-25-000001 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-25-000001&version=1). Full Lean verification, independent statement comparison and Challenge renderability passed. The automated editorial review reported no identified problems with the selected statements, their presentation or their research relevance. The first two Palomar registrations remain unchanged. Registration establishes mechanical verification of selected statements, not human peer review, novelty or experimental feasibility.

[↑ Back to table of contents](#table-of-contents)

#### 1.3.1. Visual summary of the third theorem

[↑ Back to table of contents](#table-of-contents)

![Exact leakage-free state preparation](docs/figures/theorem-03-exact-preparation.svg)

*Figure — Eight matched edges and eight first-ring onsite sites provide distinct controls. Three consecutive unit-duration pulses prepare any normalized target from dark, up to a common phase, with zero leakage throughout.*

[↑ Back to table of contents](#table-of-contents)

### 1.4. Spectral protection during coordinated control

An infinite Ammann–Beenker network is a mathematical graph with octagonal geometry. In this particular network, two localized wave patterns share a special energy, as established in [PALOMAR-2026-11-06-000012 (version 1)](https://palomar-registry.org/entry?id=PALOMAR-2026-11-06-000012&version=1). [PALOMAR-2026-11-23-000017 (version 1)](https://palomar-registry.org/entry?id=PALOMAR-2026-11-23-000017&version=1) describes how changing a single edge splits their energy. [PALOMAR-2026-11-25-000001 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-25-000001&version=1) shows how two coordinated controls can prepare any normalized mixture of the two patterns, up to a common phase, without leakage. The present theorem asks whether their energies can also remain separated from all the other energies while those controls are active.

The first control changes a common onsite parameter on eight first-ring vertices by a signed amount δ. The second changes eight distinct inter-ring edges, with no shared endpoints, by a signed amount η. The two localized patterns span a space that both controls preserve exactly. Its two energy levels have midpoint E* + δ/2 + η, where E* is their original common energy, and half-spacing s = √(δ²/4 + η²). Both levels have genuine nonzero eigenvectors of the full infinite operator; they coincide only when both controls vanish. The orthogonal complement is also preserved on the natural operator domain.

At zero control, the certified gap around E* is 1/128. Write ρ = |δ| + 2|η| for the combined control size. The new theorem proves that if ρ/2 + s is less than 1/128, the complete real spectrum contains exactly the two controlled energies in the closed interval between them. Each is separated from every other real spectral energy by at least 1/128 − ρ/2 − s, which is strictly positive. Every eigenvector at either controlled energy lies entirely in the original localized space. The case of coincident energies at zero control is included.

Since s is at most ρ/2, the simpler condition ρ < 1/128 also guarantees protection, with separation at least 1/128 − ρ. This includes either control acting alone, with |δ| < 1/128 or |η| < 1/256, respectively. These bounds are sufficient, not claimed optimal.

The result is proved in Lean for the full infinite operator with its confining potential and natural domain, not for a finite sample or a two-state approximation. It adds a quantitative energy gap to exact geometric decoupling. It provides a foundation for studying imperfect controls, but does not prove noise tolerance, arbitrary-strength protection, experimental feasibility or general quantum dynamics.

The research direction was conceived and directed by Alessandro Odasso, who is not a mathematician. According to the maintainer, AI generated the mathematical proofs and Lean formalizations under his direction. The originality and scientific significance of these results have not yet been independently assessed.

**Palomar registration.** The fourth result was registered on 26 November 2026 as [PALOMAR-2026-11-26-000015 (version 1)](https://palomar-registry.org/entry?id=PALOMAR-2026-11-26-000015&version=1).


[↑ Back to table of contents](#table-of-contents)

#### 1.4.1. Visual summary of the fourth theorem

[↑ Back to table of contents](#table-of-contents)

![Spectral protection during coordinated control](docs/figures/theorem-04-spectral-protection.svg)

*Figure — The compact plane is preserved. Under the sufficient control-size condition, the two exact energies are separated from the real spectrum outside the pair by the displayed positive lower bound. The diagram does not specify the exterior spectral distribution.*

**Scope clarification:** The certified spectral separation concerns the two controlled energy levels relative to the rest of the spectrum, not their mutual separation. Their mutual spacing is 2s and may vanish at zero control.

[↑ Back to table of contents](#table-of-contents)

### 1.5. Exact protected state preparation with arbitrarily weak controls

Can we prepare a chosen quantum state using very weak controls while keeping the two energy levels of its supporting space separated from the rest of an infinite network? For the particular confined Ammann–Beenker graph studied here, the answer is yes.

The first registered result, [PALOMAR-2026-11-06-000012 (version 1)](https://palomar-registry.org/entry?id=PALOMAR-2026-11-06-000012&version=1), establishes exactly two independent localized states at a common energy. A separate Lean theorem certifies a gap of 1/128 from all other real spectral energies at that setting. [PALOMAR-2026-11-23-000017 (version 1)](https://palomar-registry.org/entry?id=PALOMAR-2026-11-23-000017&version=1) shows how changing a single edge splits their energy. [PALOMAR-2026-11-25-000001 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-25-000001&version=1) establishes exact preparation without leakage using two coordinated controls, and [PALOMAR-2026-11-26-000015 (version 1)](https://palomar-registry.org/entry?id=PALOMAR-2026-11-26-000015&version=1) establishes spectral protection for sufficiently weak ideal controls. The new theorem brings exact preparation and spectral protection together.

The dark and bright states are the normalized sum and difference of the two original localized patterns. Starting from the dark state, choose any normalized complex superposition of these states, including either state alone. Also choose any positive control-strength limit ε and any fraction f strictly between zero and one of the certified gap to retain (for example, 99%). The theorem constructs three consecutive pulses of the same finite duration that reach the chosen state exactly up to a common phase of modulus one, which does not change the physical ray.

In each of the first and third pulses, all eight inter-ring edges are changed by a common signed amount, which may differ between the two pulses. The middle pulse changes a common onsite parameter at eight first-ring vertices. By making the pulses longer and reducing their strengths in inverse proportion, we preserve the desired rotation while making the combined control size |δ| + 2|η| at most ε, where δ is the onsite change and η the edge-strength change.

Throughout the protocol the state remains normalized, with exactly zero leakage outside the original two-state space, including at both switching times. In each of the three control settings, each of the two localized energy levels is separated from every real spectral energy outside those levels by at least f/128. Every eigenvector at either level is confined to the original space, and there are no other real spectral energies between them. The two levels may coincide when both controls vanish. The theorem gives an explicit duration and common phase.

This is an exact result for the unbounded Hamiltonian on the full infinite graph, not a two-state approximation or a finite simulation. The constructed state is continuous, its real and imaginary parts lie in the natural operator domain, and it satisfies the full Schrödinger equations on each open pulse interval. Differentiability at the switches is not asserted. The result does not claim a general full-space quantum propagator, arbitrary-target preparation at zero control strength, retention of the entire certified gap, robustness to noise or imperfect coordination, optimal pulse durations, or experimental feasibility.

The substantive proof and all 19 selected candidate propositions passed full Lean verification and independent statement comparison using the Lean default, NanoDa and con-ron kernels. Palomar mechanical verification and Challenge renderability passed, and the automated editorial review identified no blocking problem. Independent human peer review and assessment of novelty are not claimed.

**Palomar registration.** The fifth result was registered on 27 November 2026 as [PALOMAR-2026-11-27-000003 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-27-000003&version=1).

#### 1.5.1. Visual summary of the fifth theorem

[↑ Back to table of contents](#table-of-contents)

![Protected preparation with arbitrarily weak controls](docs/figures/theorem-05-weak-protected-preparation.svg)

*Figure — Longer pulses with inversely reduced amplitudes retain the same target preparation while meeting any positive strength budget and preserving the prescribed fraction of the certified gap. Pulse heights are illustrative and may be signed or zero.*

[↑ Back to table of contents](#table-of-contents)

### 1.6. An isolated double eigenvalue without global confinement

Can two exactly localized states remain isolated in energy if the potential stops growing away from their center? For the specific infinite Ammann–Beenker graph studied here, the answer is yes. This result replaces the growing radial potential of the earlier theorems with a bounded potential that is constant far from the origin, while retaining the exact two-state degeneracy and a positive certified rest-energy gap.

The graph is defined by projecting admitted points of a four-dimensional integer lattice into the plane, using an octagonal acceptance window. Edges join admitted lattice points differing by a signed coordinate unit vector. The interaction L is the positive graph Laplacian with edge weight 1/16, acting on the real square-summable states of the entire infinite graph. No finite sample or artificial boundary is introduced.

The original onsite potential 1 + r², where r is the distance from the origin, is now truncated to V(r) = min(1 + r², C), with C = 4 + 2√2 (approximately 6.828). A fixed onsite correction of 17/16 + √2 is retained on the eight vertices of the first ring. The resulting Hamiltonian is a bounded self-adjoint operator defined on the whole real Hilbert space. Outside the seventeen vertices of the central sector, the onsite value is exactly C.

Two compact states, A and B, have alternating amplitudes +1 and −1 on their respective eight-site rings and vanish everywhere else. They are orthogonal, each has squared norm eight, and both are exact eigenvectors at E* = 13/4 + √2 (approximately 4.664). The theorem proves that the entire eigenspace at E* has dimension exactly two: every state at that energy is a linear combination of A and B. Moreover, every other energy in the full real spectrum lies at distance at least 1/122 from E*. This excludes not only other eigenvalues but also any non-discrete real spectral energies within the open protected window. The radius is a rigorous lower bound, not a claimed exact gap.

There is a useful comparison with the uniform reference operator C I + L, called the bulk here. Its entire real spectrum lies in [C, C + 1], strictly above E*. The actual Hamiltonian differs from this reference only by a perturbation supported on the central sector, whose range has dimension at most seventeen. The enclosure does not say that the bulk fills the interval or that the full Hamiltonian has no other levels below it.

Why is this interesting? Localized states in an infinite network need not depend on confinement throughout the network. Here a strictly local modification of a uniform background produces an exactly two-dimensional isolated energy space, with a quantitative guarantee valid on the full infinite graph. Unlike the earlier confined model, the proof does not require a compact resolvent or a discrete spectrum. This provides a mathematical starting point for investigating separated localized two-state systems in the same network. It does not yet establish multiple independently controllable qubits, state preparation for the plateau Hamiltonian, noise robustness, or experimental feasibility.

The substantive theorem and its supporting results have passed Lean and Mathlib verification. All 13 selected propositions passed independent Comparator verification using the Lean default, NanoDa and con-ron kernels. Palomar mechanical verification and Challenge renderability passed, and the automated editorial review identified no blocking problem. Neither independent human peer review nor a novelty or priority assessment is claimed.

**Palomar registration.** The sixth result was registered on 27 November 2026 as [PALOMAR-2026-11-27-000042 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-27-000042&version=1).

#### 1.6.1. Visual summary of the sixth theorem

[↑ Back to table of contents](#table-of-contents)

![An isolated double eigenvalue on the bounded plateau](docs/figures/theorem-06-bounded-plateau.svg)

*Figure — The capped radial potential and fixed central correction retain the isolated central double eigenvalue. N remote regions on the constant exterior are schematic; their compact eigenstates are not classified by this theorem. The bulk enclosure is not a filled spectrum, and the central gap is magnified.*

**Subsequent developments:** The eighth and ninth results establish local completeness, infinite spectral multiplicity and exact simultaneous preparation in separated cells of the same bounded plateau model. The tenth result establishes sharp gap-free leakage bounds and exact nonlocal saturation. These results extend the scope of the sixth theorem. The [fourteenth theorem](#114-exact-two-qubit-product-state-preparation-without-leakage-on-an-infinite-ammannbeenker-graph) subsequently constructs a genuine noninteracting two-qubit register on the same bounded plateau, with exact product-state preparation and zero leakage. That noninteracting result does not establish entangling gates or experimental feasibility. The [fifteenth theorem](#115-exact-product-state-preparation-of-arbitrarily-large-finite-quantum-registers-on-an-infinite-ammannbeenker-graph) extends product preparation to arbitrary finite registers, and the [sixteenth theorem](#116-exact-phase-controlled-entanglement-through-radial-interactions-on-an-infinite-ammannbeenker-graph) establishes an exact interacting two-cell phase pulse; experimental realization remains open.

[↑ Back to table of contents](#table-of-contents)

### 1.7. Exact spatial replication of compact localized eigenstates

Can the same two localized wave patterns occur arbitrarily many times in one infinite network, without spreading into the rest of it? For the specific octagonal Ammann–Beenker graph studied here, the answer is yes.

The network is built by projecting selected points of a four-dimensional integer lattice into the plane. Its graph Laplacian L assigns the same weight, 1/16, to each edge. Two known compact wave patterns, A and B, live on separate eight-site rings of a central seventeen-vertex patch. Their amplitudes alternate between +1 and −1 and vanish elsewhere. They have exact eigenvalues 3/16 and 1/4, respectively.

The new theorem proves that for any finite number N, we can find N copies of this patch arbitrarily far from the origin and farther apart than any prescribed separation. The copies include the complete surrounding candidate neighborhoods, with both present and absent vertices preserved. These neighborhoods do not overlap. This is possible because certain lattice translations move arbitrarily far in physical space while their displacement in the internal projection tends to zero.

Each copy carries the same two localized waves, with exactly the original amplitudes and eigenvalues. The eigenvector equations hold at every vertex of the infinite graph, even outside the patch, where the contributions cancel. Every copied wave has squared norm eight. The two waves in each copy, and all waves in different copies, are mutually orthogonal. Thus the construction gives 2N nonzero, mutually orthogonal compact eigenvectors on a single infinite graph. No artificial boundary, numerical approximation or global translation symmetry is assumed.

Why is this interesting? The earlier results established an isolated two-state system at one location. The new result proves that its underlying compact wave patterns can be replicated at arbitrarily many separated locations, providing a geometric and spectral foundation for placing local two-state systems on the same network. It does not yet make them degenerate, individually isolated or independently controllable qubits: the two Laplacian eigenvalues differ. Engineering distinct degenerate rest energies, proving spectral isolation and implementing local control are the next research goals.

Repetitivity of cut-and-project sets and compact localized states are established research topics. This result certifies their concrete combination for the specified graph and Laplacian, not a claim of priority or experimental feasibility. The full 129-module Lean/Mathlib library passed verification, and all 16 selected propositions passed independent comparison using the Lean default, NanoDa and con-ron kernels. Registered on 27 November 2026 as [PALOMAR-2026-11-27-000067 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-27-000067&version=1). No independent human peer review is claimed.

#### 1.7.1. Visual summary of the seventh theorem

[↑ Back to table of contents](#table-of-contents)

![Exact spatial replication of compact modes](docs/figures/theorem-07-compact-replication.svg)

*Figure — The central reference patch and arbitrarily many separated remote copies have the same compact Laplacian modes at 3/16 and 1/4. Locations are schematic. This theorem concerns L alone, not the plateau Hamiltonian, and establishes no remote degeneracy or control.*

**Subsequent developments:** The seventh theorem description above is preserved verbatim from its registered package, including its historical research goals. The eighth result (§1.8) establishes local completeness, infinite multiplicity and the obstruction to individual spectral isolation on the natural plateau. The ninth (§1.9) establishes ideal spatially selective finite-family preparation without engineered degeneracy; the tenth result (§1.10) establishes sharp gap-free leakage bounds and exact nonlocal saturation. Distinct engineered degenerate rest energies remain a deferred alternative, not a prerequisite for the natural architecture.

[↑ Back to table of contents](#table-of-contents)

### 1.8. Exact local completeness and infinite global multiplicity of compact eigenstates

Can a small region of an infinite network have exactly two localized wave patterns, while the same two energies occur infinitely many times elsewhere? For the Ammann–Beenker graph studied here, the answer is yes.

We use the same infinite octagonal network and bounded Hamiltonian as in the sixth registered result. Its potential is constant outside the original central seventeen-site region, with value C = 4 + 2√2. No new remote wells are added. The seventh result showed that the central geometric pattern can recur arbitrarily far away, including its surrounding candidate vertices.

In each such remote seventeen-site cell, two waves, A and B, have alternating positive and negative amplitudes on separate eight-site rings and vanish everywhere else. Their energies are exactly C + 3/16 and C + 1/4. They are orthogonal and each has squared norm eight. The energy difference is 1/16.

The first new conclusion is local completeness: every nonzero eigenvector supported entirely inside a certified remote cell is a nonzero multiple of A or B, at its corresponding energy. There is no third eigenvector direction confined to those seventeen sites. The proof checks the equations on the infinite graph, including cancellation at exterior neighbors, rather than treating the cell as a disconnected finite network.

The second conclusion is infinite global multiplicity. For any finite number of cells and any prescribed separation, copies can be placed arbitrarily far away with disjoint complete candidate neighborhoods. All copied waves are mutually orthogonal. Hence each of the two energies has an infinite-dimensional eigenspace. The same holds for the uniform graph Laplacian with any constant potential, including zero.

This gives a third conclusion: a single remote cell cannot be spectrally isolated from all other replicas at the same energy. Even a distant orthogonal state can have exactly the same energy. A gap after excluding the entire corresponding eigenspace is a different question: any collective residual bound is at most 1/16, but no positive collective gap has been established. At energies outside the uniform bulk spectrum, the central defect can produce eigenspaces of dimension at most seventeen.

Why is this interesting? Exact local classification does not require global simplicity or isolated energy levels. Geometry distinguishes the cells even when energy alone cannot. The result concerns one specified graph and support class; it does not establish collective spectral isolation, a complete spectrum classification, quantum control or experimental feasibility.

All 150 substantive Lean modules and all 22 selected propositions have passed Lean/Mathlib and independent Comparator checks using the Lean default, NanoDa and con-ron kernels. Registry review and independent human peer review are not claimed.

#### 1.8.1. Visual summary of the eighth theorem

[↑ Back to table of contents](#table-of-contents)

![Local completeness and infinite global multiplicity](docs/figures/theorem-08-local-completeness.svg)

*Figure — The central isolated double energy remains distinct from the two natural remote plateau energies. Each of N certified separated cells has exactly two supported eigenvector directions; arbitrary finite replication establishes infinite global multiplicity. The internal splitting is not a collective gap. See [the eighth result's selected statements](docs/natural-plateau-palomar.md).*

**Palomar registration.** The eighth result, **Exact Local Completeness and Infinite Global Multiplicity of Compact Eigenstates on an Infinite Ammann–Beenker Graph**, was registered on 28 November 2026 as [PALOMAR-2026-11-28-000052 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-28-000052&version=1). The registered formalization and its submitted files are preserved unchanged; the description above is retained verbatim as the pre-registration scientific description. Registration does not establish independent human peer review or scientific novelty.

[↑ Back to table of contents](#table-of-contents)

### 1.9. Exact simultaneous leakage-free preparation of localized states

Can we prepare different wave patterns at many separated locations of one infinite network at the same time, without any wave escaping its own local two-state space? For the particular Ammann–Beenker graph studied here, the answer is yes.

We use the same bounded Hamiltonian as in the sixth and eighth registered results, with constant potential C = 4 + 2√2 outside its original central region. No new permanent remote wells are introduced. The eighth result proves that certified remote seventeen-site cells carry two compact waves, A and B, at energies C + 3/16 and C + 1/4, and that each energy occurs with infinite multiplicity. An individual cell cannot be isolated in energy from all its replicas.

Nevertheless, ideal spatial controls can distinguish these cells exactly. In each selected cell, one signed control changes the onsite values on its eight first-ring vertices; another changes eight distinct matched edges between its two rings. Their operator norms are one and two before multiplication by their respective strengths. For any finite family whose complete candidate neighborhoods are disjoint, the sum of the local controls acts on each two-state space exactly as that cell's own controls plus the original Hamiltonian. Its orthogonal complement is preserved, and the original central crossing is unchanged. An undriven selected cell follows its known free evolution even while others are driven.

To prepare a state, start in the normalized sum of A and B, called dark. The normalized difference is called bright. Choose any normalized complex pair of dark and bright amplitudes separately in each cell. The theorem constructs three simultaneous unit-duration pulse intervals. The first and third combine an onsite offset of 1/16 with a signed edge control; the middle uses onsite control alone. The offset compensates the natural energy difference. The strengths are chosen independently for each cell.

Each local target is reached exactly up to its own explicitly determined phase of modulus one. Starting with a weighted sum of the normalized dark states, with real weights whose squares sum to one, the resulting full-network state is continuous, has unit squared norm and remains in the selected direct sum throughout, including switching times. Both real and imaginary components satisfy the full infinite-graph Schrödinger equations with one common Hamiltonian on each open pulse interval. No finite sample or approximate two-state dynamics is used.

The number of selected cells can be arbitrarily large but finite. These are orthogonal subspaces of one single-particle Hilbert space, not a tensor product of independent qubits. The separate endpoint phases can affect relative phases between cells and are not discarded. The theorem does not establish arbitrarily weak controls, collective spectral gaps, noise robustness, optimal resources or experimental feasibility.

All 150 substantive Lean modules and all 27 selected propositions have passed Lean/Mathlib and independent Comparator checks using the Lean default, NanoDa and con-ron kernels. Registry review, independent human peer review and assessment of scientific novelty are not claimed.

#### 1.9.1. Visual summary of the ninth theorem

[↑ Back to table of contents](#table-of-contents)

![Simultaneous exact preparation in N remote cells](docs/figures/theorem-09-simultaneous-preparation.svg)

*Figure — The central crossing is unchanged. In each of N certified disjoint remote cells, independently chosen strengths act over three common unit intervals; local endpoint phases are retained. The normalized weighted direct sum has zero leakage throughout, not tensor-product dynamics. See [the ninth result's selected statements](docs/natural-finite-preparation-palomar.md).*

**Palomar registration.** The ninth result, **Exact Simultaneous Leakage-Free State Preparation in Arbitrarily Many Localized Two-State Subspaces of an Infinite Ammann–Beenker Graph**, was registered on 28 November 2026 as [PALOMAR-2026-11-28-000078 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-28-000078&version=1). The registered formalization and its submitted files are preserved unchanged; the description above is retained verbatim as the pre-registration scientific description. Registration does not establish independent human peer review or scientific novelty.

[↑ Back to table of contents](#table-of-contents)

### 1.10. Sharp gap-free leakage bounds and exact saturation on an infinite Ammann–Beenker graph

How fast can a perturbation destroy the localization of a quantum state on an infinite Ammann–Beenker graph? Can that speed actually be reached? For the class of perturbations studied here, both questions now have exact answers.

We use the same bounded Hamiltonian as in the sixth, eighth and ninth registered results. Select any finite family of certified, separated recurrent cells on the unchanged plateau. Each cell has two compact localized modes. Together they define a subspace of the full infinite state space. Start with a normalized state entirely in that subspace. The ideal Hamiltonian may change between successive control intervals, but it preserves the selected subspace on each interval.

Now add a fixed bounded real symmetric perturbation P. It acts on both real and imaginary components of the quantum state. Write Π for the orthogonal projection onto the selected subspace and Q = I − Π for the projection onto its complement. The leakage weight L(t) is the probability outside the selected subspace at elapsed time t; the retained weight is 1 − L(t). Leakage can include other wave patterns inside the same cells. It need not mean spatial escape from their vertices.

Only the part QPΠ of the perturbation couples the selected subspace to its complement. Its operator norm ε = ‖QPΠ‖ is the effective coupling strength, which is no larger than ‖P‖. By constructing the actual full-space evolution and controlling its leakage derivative on every control interval, the proof establishes

L(t) ≤ sin²(ε t),    retained weight ≥ cos²(ε t),    when 0 ≤ ε t ≤ π / 2.

These bounds hold throughout the finite protocol, including switching times. At every elapsed time in that protocol, leakage is at most min(1, ε² t²). If ε is zero, no leakage occurs, even if the perturbation changes the state within the selected subspace. No positive spectral gap is needed.

The final part establishes exact attainability on the infinite graph itself. For any certified remote cell, recurrence supplies another cell beyond any prescribed separation, with disjoint complete candidate neighborhoods. Choose their normalized first-ring modes a and b, which have exactly the same energy C + 3/16, where C = 4 + 2√2. Select only the first cell's two-state subspace. A static symmetric exchange of strength ε > 0 maps a to εb and b to εa, vanishing on their common orthogonal complement. It has rank two, and both its full operator norm and its effective leakage coupling equal ε.

Starting from a, the actual infinite-space evolution under this exchange and the original Hamiltonian has escaped weight exactly sin²(ε t) and retained weight exactly cos²(ε t) for every t ≥ 0. At π / (2 ε), the state is entirely in b, up to a phase. Thus no smaller universal leakage bound is possible on the stated first-quarter-period interval, and complete escape cannot occur sooner at the same effective coupling strength.

The exchange is nonlocal: it directly couples distant modes, rather than representing a nearest-neighbor bond defect. The theorem concerns subspace leakage, not fidelity to a particular target, arbitrary complex self-adjoint perturbations or experimental feasibility. General subspace speed limits have precedents in the literature; the contribution studied here is their exact realization and formal certification on this particular infinite graph.

All 156 substantive Lean modules have passed Lean/Mathlib checking. All 31 selected propositions have passed independent Comparator checking with the Lean default, NanoDa and con-ron kernels. This theorem is formally proved but is not registered in the Palomar Registry. Independent human peer review and assessment of scientific novelty are not claimed. The formalized statements and their proofs are identified in the tenth result's verification record and the corresponding Lean source modules.

#### 1.10.1. Visual summary of the tenth theorem

[↑ Back to table of contents](#table-of-contents)

![Sharp gap-free leakage and exact saturation](docs/figures/theorem-10-sharp-leakage.svg)

*Figure — The saturation example couples two equal-energy first-ring modes by a nonlocal rank-two exchange, leaving the central modes unchanged in that example. The sine-squared leakage upper bound and cosine-squared retention lower bound apply on the displayed interval, and both are attained by the example. See [the selected mathematical statements](docs/natural-optimal-leakage-palomar.md#selected-statements).*

**Scope clarification:** The leakage and retention bounds concern finite piecewise-constant protocols: the ideal bounded Hamiltonian is constant on each control interval and may change at switching times. It preserves the selected subspace on every interval, and the same fixed bounded real symmetric perturbation acts throughout the protocol. The trajectory is continuous at the switches; arbitrary continuously time-dependent Hamiltonians or time-dependent perturbations are not covered by this formalization.

[↑ Back to table of contents](#table-of-contents)

### 1.11. Exact protection against localized defects on an infinite Ammann–Beenker graph

Can a local defect disturb an infinite network without affecting the preparation and storage of selected localized states? For the Ammann–Beenker graph studied here, the answer is yes.

We use the unchanged bounded plateau Hamiltonian. Each certified remote seventeen-vertex cell carries two compact waves, A and B, which vanish outside their two eight-vertex rings. The seventh and eighth theorems guarantee arbitrarily many separated copies of these cells. The ninth establishes ideal spatially selective control of finite families.

Now add a fixed bounded real symmetric perturbation P, acting on both real and imaginary components, confined to a finite set F of vertices. This includes changes to onsite energies and edges with both endpoints in F. No upper bound on the strength of P is prescribed.

The new theorem proves that, for any finite number N, we can select N certified cells with disjoint complete neighborhoods, beyond any prescribed radius and with any prescribed separation, all avoiding F. If the defect vertices lie within radius R, a cell centered beyond R + 2 cannot meet them. The same selected family works for every perturbation supported on F, regardless of its coefficients.

Write Π for the projection onto the selected two-state spaces together. The perturbation annihilates this entire space: PΠ = 0. Consequently, the tenth theorem's effective leakage coupling is zero. More strongly, for any initially supported state and any finite piecewise-constant ideal control protocol of the ninth theorem's type, the full perturbed and ideal trajectories agree:

ψ(P; t) = ψ₀(t),    L(t) = 0.

This holds throughout the protocol, including switching times, without a positive spectral gap or additional static wells. For normalized states, retention is exactly one and the ideal preparation and storage, including phases, are unchanged.

The result does not cover distributed defects, guarantee a supply of protected cells within a fixed finite region, or establish physical qubit feasibility. All 157 substantive Lean modules passed Lean/Mathlib checking. All 30 selected propositions passed independent Comparator checking using the Lean default, NanoDa and con-ron kernels. This theorem is formally proved but is not registered in the Palomar Registry. Scientific novelty and independent human peer review are not claimed.

#### 1.11.1. Visual summary of the eleventh theorem

[↑ Back to table of contents](#table-of-contents) · [Proof details and Lean declarations](docs/natural-local-defect-protection.md)

![Exact protection against localized defects](docs/figures/theorem-11-local-defect-protection.svg)

*Figure — A finite defect region and four illustrative selected cells outside it. Any finite number of separated certified cells can be selected; their positions are schematic, not a finite-sample simulation.*

[↑ Back to table of contents](#table-of-contents)

### 1.12. Quantitative availability of protected cells on an infinite Ammann–Beenker graph

**Registration status:** Registered in the Palomar Registry on 30 November 2026 — [PALOMAR-2026-11-30-000037 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-30-000037&version=1). The scientific description below preserves the deposited mathematical content and historical pre-registration wording, with notation-only editorial updates. The original description remains verbatim in its Palomar package. Registration does not imply independent human peer review or a priority claim.

The eleventh theorem showed that arbitrarily many protected cells can be found on the infinite Ammann–Beenker graph, away from any finite set of defects. It did not tell us how large a region must be searched. The twelfth theorem answers this quantitative question: how many cells can we guarantee inside a prescribed finite region, even when defects occur throughout that region?

The same graph, bounded plateau Hamiltonian and ideal controls are used. Each certified remote seventeen-vertex cell carries two compact localized modes. To select cells safely, we need more than disjoint mode supports: we require their complete two-step candidate neighborhoods to be disjoint. These include the lattice sites whose admission or exclusion certifies the local geometry.

**Why the geometry matters.** The graph is quasiperiodic, so ordinary periodic translations cannot be used to replicate a cell. The proof works with the four-dimensional lattice from which the graph is projected. A small displacement in the internal projection preserves the complete local pattern, including the excluded sites. We certify a displacement margin of 3/50 by checking the actual octagonal window inequalities. Four applications of the inflation map then yield a uniform physical recurrence radius of 68, in units of the graph edge length. In other words, every point in the plane lies within distance 68 of a certified recurring center. A separated square grid of target points can therefore be used to select many cells without assuming that their centers themselves form a periodic grid.

**The quantitative guarantee.** Let R ≥ 145 be the radius of a closed disk about the origin, and D ≥ 0 the required minimum center separation. Let m(R) count a finite set of defective onsite vertices inside the disk, and e(R) count a finite set of defective graph edges with at least one endpoint inside it. The theorem guarantees a selectable family T satisfying

|T| ≥ max(0, ⌊(R − 145) / [2 (145 + D)]⌋² − m(R) − e(R)).

Every complete candidate neighborhood lies inside the disk; centers are separated by more than D. Each defective vertex can invalidate at most one selected cell. The neighborhood geometry also prevents a graph edge from joining two distinct selected cells, so each defective edge costs at most one cell, not two. Overlapping defects may cost less.

For a finite support of m vertices, a sufficient search radius for N protected cells is at most

145 + 2 (145 + D) (√(N + m) + 1).

For example, when D = 0 and R ≥ 870, a local vertex-defect count at most R² / 672800 guarantees at least R² / 672800 protected cells. These conservative bounds establish quadratic growth in the available count and a positive lower density under a sufficiently small adversarial defect budget; no statistical independence is assumed.

**Exact protection.** The perturbation is fixed, bounded and real symmetric, and supported on the union of the specified onsite vertices and edge endpoints. On the selected space it vanishes. For any initially supported state and any allowed finite piecewise-constant ideal control, the perturbed trajectory equals the ideal one, including phases, with zero leakage. There is no prescribed strength bound on the perturbation and no additional spectral-gap requirement.

**Why this is interesting.** A qualitative existence result becomes an explicit resource guarantee in a finite region of an aperiodic graph. The result connects the actual acceptance-window arithmetic to the number of independently selectable localized two-state spaces that can be controlled despite known spatial defects. General linear repetitivity and localized states in octagonal quasicrystals have established precedents; the particular certified constants and their connection to exact controlled dynamics are the focus here. This is not a claim of optimal packing, protection of a cell hit by a defect, arbitrary infinite-support noise immunity, or physical qubit feasibility.

The six new substantive modules and the complete 163-module build passed Lean/Mathlib checking. All 27 selected propositions passed independent Comparator verification using the Lean default, NanoDa and con-ron kernels. This theorem is formally proved and independently compared but is not registered in the Palomar Registry. Scientific priority and independent human peer review are not claimed.

#### 1.12.1. Visual summary of the twelfth theorem

[↑ Back to table of contents](#table-of-contents) · [Proof details and Lean declarations](docs/natural-quantitative-protected-cells.md)

![Quantitative availability of protected cells](docs/figures/theorem-12-quantitative-protected-cells.svg)

*Figure — A schematic of uniform recurrence, separated packing, and removal of cells meeting finite defects. The grid represents sampling targets, not periodicity of the Ammann–Beenker graph. Locations and sizes are illustrative, not a numerical tiling or an optimal packing.*

[↑ Back to table of contents](#table-of-contents)

### 1.13. Exact leakage coupling and local cancellation on an infinite Ammann–Beenker graph

**Registration status:** Registered in the Palomar Registry on 3 December 2026 — [PALOMAR-2026-12-03-000037 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000037&version=1). The scientific description below preserves the deposited mathematical content and historical pre-registration wording, with notation-only editorial updates. The original description remains verbatim in its Palomar package. Registration does not imply independent human peer review or a priority claim.

What happens when a perturbation acts directly on a localized quantum state, rather than being avoided by choosing a distant cell? On the infinite Ammann–Beenker graph studied here, the strength of the resulting coupling to unwanted states can be calculated exactly.

We use the unchanged bounded plateau Hamiltonian and any certified remote recurrent cell. Its two compact modes, a and b, occupy disjoint rings of eight vertices each, with alternating signs and absolute amplitude 1/√8. Let Π project onto their two-dimensional space and Q = I − Π project onto everything orthogonal to it. For a fixed bounded real perturbation P, the leakage coupling is ε = ‖QPΠ‖. Write r(A) = QPa and r(B) = QPb for the two residual waves. If U = ‖r(A)‖², V = ‖r(B)‖² and W = ⟨r(A), r(B)⟩, then

ε² = (U + V + √((U − V)² + 4 W²)) / 2.

This identity holds for any bounded real linear map P. For real symmetric perturbations it supplies the effective coupling in the tenth theorem's gap-free dynamical bound.

First consider a bounded onsite change p, which changes the energy assigned to each vertex. The coupling is exactly the larger of the two population standard deviations of p on the rings. It vanishes precisely when p is constant on each ring separately; the constants may differ, and p may take arbitrary bounded values elsewhere. Even a perturbation that acts throughout the infinite graph can therefore have zero coupling on a particular cell.

Next consider signed symmetric changes to nearest-neighbor edge weights. The exact neighborhood relevant to the two modes contains 25 vertices and 40 incident edges. Number the ring vertices cyclically by i modulo eight, with sign sᵢ = (−1)ⁱ. Write uᵢ for the center-to-A edge; vᵢ and wᵢ for the edges from Bᵢ to Aᵢ and Aᵢ₊₁; and xᵢ and yᵢ for the edges from the exterior vertex Xᵢ to Bᵢ and Bᵢ₊₁. For pure hopping, zero coupling requires the alternating sum of the uᵢ to vanish, the vᵢ to be constant, the wᵢ to be constant independently, and xᵢ = yᵢ for each i. These constraints leave **17 independent real parameters out of 40**. For a weighted Laplacian, changing an edge also changes its endpoint diagonal energies. The uᵢ must additionally be constant and the common exterior weights must alternate between two values. Exactly **5 independent parameters out of 40** remain. Every local array is realizable by a bounded symmetric edge function on the actual infinite graph.

For simultaneous onsite and edge changes the theorem also gives the exact residuals and Gram entries in terms of these forty weights and the sixteen effective onsite values. In the Laplacian convention the effective onsite value includes the signed weighted degree. The two effective diagonals must be constant separately for zero coupling, together with the hopping cancellation conditions above. Onsite compensation can correct those diagonal conditions, but cannot eliminate a failed center, cross-ring or exterior cancellation. The exact coupling lies between √(max(U, V)) and √(U + V); a further bound separates the diagonal standard deviations from the hopping residual norms.

**Why this matters.** Rather than requiring the perturbation to be small everywhere or absent from the cell, this theorem identifies which local variations actually cause leakage and which cancel exactly. It turns a norm on an infinite state space into an explicit calculation on a certified finite neighborhood, without truncating the operator or assuming a spectral gap. In combination with the tenth theorem, the computed ε bounds leakage by sin²(ε t) for 0 ≤ ε t ≤ π / 2 under its finite switched-protocol hypotheses. This provides a concrete basis for selecting cells under distributed perturbations and designing compensating changes. The rank-two identity and variance calculation are general mathematics; the complete 40-edge characterization and the distinct 17- and 5-dimensional cancellation spaces concern the particular Ammann–Beenker geometry.

**Intended scientific audience.** Researchers in spectral graph theory and discrete Schrödinger operators can use the explicit local kernel classification to study invariant compact subspaces. Researchers on quasicrystals and compact localized states can compare cancellation under hopping disorder with cancellation under weighted Laplacian changes. Mathematical physicists studying subspace leakage and coherent control can use the exact coupling as an input to finite-time bounds, rather than a global perturbation norm. These are plausible research uses, not evidence of experimental feasibility or independent scientific endorsement.

The result concerns leakage from one selected plane, not fidelity, phase preservation, collective protection for arbitrary cell families, general complex perturbations or experimental feasibility. All 173 substantive Lean modules have passed the full Lean/Mathlib proof check. All 31 selected propositions passed independent Comparator verification using the Lean default, NanoDa and con-ron kernels. This theorem is formally proved and independently compared but is not registered in the Palomar Registry; no independent human peer review or scientific priority claim is made.

#### 1.13.1. Visual summary of the thirteenth theorem

[↑ Back to table of contents](#table-of-contents)

![Exact 25-site neighborhood and cancellation conditions](docs/figures/theorem-13-exact-leakage-coupling.svg)

*Figure — The actual projected geometry of the two compact rings and their eight exterior neighbors. The five edge families account for all 40 incident edges. The alternating amplitudes permit exact cancellation; the residual table and the effective diagonal determine the full-space coupling. See [the complete mathematical account and selected statements](docs/natural-exact-leakage-coupling.md).*

[↑ Back to table of contents](#table-of-contents)

### 1.14. Exact Two-Qubit Product-State Preparation without Leakage on an Infinite Ammann–Beenker Graph

The ninth theorem showed that several localized two-state systems on an infinite Ammann–Beenker graph can be controlled independently and simultaneously. However, those systems belonged to a single-particle state space. They formed a direct sum, not a quantum register.

The fourteenth theorem takes the next step: it constructs a genuine two-qubit register on the same infinite graph.

Each selected cell contains two compact localized modes supported on two rings of eight vertices. Two remote cells are chosen so that their complete local neighborhoods are disjoint and their geometry is certified by the recurrence results established earlier.

One excitation is placed in each cell. The two local two-dimensional spaces now form a four-dimensional computational space. The full Hamiltonian is the sum of the same controlled one-particle Hamiltonian acting on each of the two coordinates.

**The result.** Starting with both cells in their normalized dark states, three common control intervals prepare any prescribed normalized product state:

(a |0⟩ + b |1⟩) ⊗ (c |0⟩ + d |1⟩),

up to a single global phase, where the coefficients are complex and satisfy

|a|² + |b|² = |c|² + |d|² = 1.

Throughout the evolution, the state remains normalized and entirely within the four-dimensional computational space. Leakage is exactly zero, including at the switching times. The evolution is that generated by the actual Hamiltonian on the full infinite state space, not by an independently assumed four-dimensional matrix.

The same construction works for two identical bosons or two identical fermions. The logical qubits correspond to occupied local mode spaces rather than to individual particle labels. Exactly one excitation remains in each cell, and joint ring-measurement probabilities factor into the corresponding local probabilities.

**Why this is interesting.** The previous results established the existence, replication, independent control and protection of localized states. This theorem connects those results to the mathematical structure of a quantum register. It shows that two spatially separated qubits can coexist and be prepared independently within one connected quasiperiodic graph, without additional permanent confining potentials or an assumed spectral gap.

The general theory of noninteracting particles is standard. The specific contribution is its exact realization using the recurrent compact modes and spatially selective controls of this infinite geometric model.

The result concerns noninteracting excitations and product-state preparation. It does not establish entangling gates, universal quantum computation or experimental fault tolerance. It provides a rigorous foundation for investigating larger registers and controlled interactions between localized qubits.

The complete mathematical development has passed Lean 4 and Mathlib verification, covering 184 substantive modules. All 47 selected statements passed independent comparison using the Lean default, NanoDa and con-ron kernels. Independent human peer review and assessment of scientific novelty remain open.

[↑ Back to table of contents](#table-of-contents) · [Mathematical proof record and Lean declarations](docs/natural-two-qubit-preparation.md)

#### 1.14.1. Visual summary of the fourteenth theorem

[↑ Back to table of contents](#table-of-contents)

![Exact two-qubit preparation: two recurrent cells, three shared pulse intervals, and the invariant four-dimensional computational space](docs/figures/theorem-14-two-qubit-preparation.svg)

*Figure — Two selected remote cells, shown with their local ring geometry and exterior neighbors. The intervening graph and separation are schematic, not a finite-sample simulation. Both local dark states evolve under the same three time intervals with independently chosen local control settings. The normalized product stays in the four-dimensional computational space with exactly zero leakage, also in the symmetric and antisymmetric encodings.*

**Palomar registration.** The fourteenth result was registered on 4 December 2026 as [PALOMAR-2026-12-04-000089 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-04-000089&version=1). Registration does not establish independent human peer review or scientific novelty.

[↑ Back to table of contents](#table-of-contents)

### 1.15. Exact Product-State Preparation of Arbitrarily Large Finite Quantum Registers on an Infinite Ammann–Beenker Graph

Can the two-qubit register of the fourteenth theorem be extended to a hundred qubits, a thousand, or any larger finite number, without changing the underlying infinite graph? This theorem shows that it can, within the ideal noninteracting model.

The Ammann–Beenker graph contains repeated local patterns. For any positive integer N, we can choose N remote cells with the same certified local geometry and with any prescribed minimum separation. Each cell has two compact modes on rings of eight vertices. Together they define one logical qubit. The cells can be selected before we decide which quantum states to prepare.

Place one excitation in each cell. The N local two-dimensional spaces combine to form a computational space of dimension 2ᴺ. The actual Hamiltonian acts on the full infinite state space of N particles and is the sum of the same controlled one-particle Hamiltonian on each particle coordinate. There are no interactions between particles and no new permanent confining potentials.

**The result.** Starting with every cell in its dark state, we can prepare any independently prescribed normalized product of local qubit states, up to one global phase:

exp(i φ) ⊗[j = 1,…,N] (aⱼ |0⟩ + bⱼ |1⟩),    |aⱼ|² + |bⱼ|² = 1.

Here the logical basis is the normalized dark and bright pair in each cell. The same three unit-duration control intervals work for every finite N; the control strengths are chosen separately for each cell. Throughout the evolution, including the switching times, the state remains normalized and entirely in the computational space. Leakage is exactly zero. The result requires no collective spectral gap and is not obtained by replacing the infinite graph with a finite matrix.

The theorem applies to distinguishable particles, identical bosons and identical fermions, using the appropriate exchange symmetry. In all three cases the computational space has dimension 2ᴺ, and exactly one excitation remains in each selected cell. The logical qubits belong to the occupied cell modes, not to individual particle labels. For product inputs, joint ring-measurement probabilities factor into local probabilities.

**Why this may be useful.** The result shows that exact spatially selective preparation is not limited to two cells. It gives a mathematical model of a distributed quantum register in one connected quasiperiodic network, where many local states can be prepared at once without spreading into unwanted modes. This may help researchers investigate localized quantum memories, parallel state initialization and future interactions between encoded qubits. The general noninteracting tensor and exchange constructions are standard; the specific contribution is their exact realization through the certified recurring modes and controls of this graph.

Three common time intervals do not mean constant physical cost: the number of addressed sites and edges grows with N, and the required spatial extent also grows. The theorem does not prove entangling gates, arbitrary entangled-state preparation, general gate control, robustness to arbitrary perturbations, or an advantage over periodic or disconnected architectures. It is not a hardware demonstration. Mixed particle species and inclusion of the original central cell are separate questions.

All 194 substantive Lean modules have passed Lean/Mathlib verification. All 46 selected statements passed independent Comparator verification using the Lean default, NanoDa and con-ron kernels. Registry registration, independent human peer review and assessment of scientific novelty remain separate; this result has not been submitted to the Palomar Registry.

[↑ Back to table of contents](#table-of-contents) · [Mathematical proof record and Lean declarations](docs/natural-finite-register-preparation.md)

#### 1.15.1. Visual summary of the fifteenth theorem

[↑ Back to table of contents](#table-of-contents)

![Many remote cells, one excitation and two local ring modes per cell](docs/figures/theorem-15-distributed-register.svg)

*Figure 1 — A schematic placement of arbitrarily many remote cells in the same connected infinite graph. Each highlighted local neighborhood uses the two-ring geometry; the intervening connections and positions are illustrative, not a computed tiling or a packing bound.*

![Three common control intervals for arbitrary finite product preparation](docs/figures/theorem-15-common-pulses.svg)

*Figure 2 — All cells share three time intervals with independently selected local settings. The ordered, bosonic and fermionic encodings retain unit norm, dimension 2ᴺ and one excitation per cell. The protocol prepares product states, not entangling gates.*

[↑ Back to table of contents](#table-of-contents)

### 1.16. Exact Phase-Controlled Entanglement through Radial Interactions on an Infinite Ammann–Beenker Graph

**Can two spatially separated qubits become entangled without changing their occupation probabilities or allowing their states to spread through the network?** The sixteenth theorem gives an exact affirmative answer for a specified interaction on the infinite Ammann–Beenker graph.

The preceding theorem established arbitrarily large finite registers of localized qubits, but only independent product-state preparation. Here we select any two certified remote cells with disjoint complete neighborhoods. Each cell has two normalized compact modes, A and B, on separate rings of eight vertices. One excitation occupies each cell. The initial state is the product of the two normalized dark modes. Let |AA⟩ denote the state in which both cells occupy mode A, and similarly for the other three mode pairs. The balanced initial state ψ₀ is

ψ₀ = (|AA⟩ + |AB⟩ + |BA⟩ + |BB⟩) / 2.

Each of the four logical measurement outcomes has probability 1/4.

The new ingredient is a genuine two-body interaction depending only on the physical distance d between particles, measured in units of the graph's edge length. It is not a change to the original one-particle hopping or potential. The interaction is real, bounded, continuous and of finite range.

Let s = d² be the squared distance, and λ = 1 + √2 the inflation factor. Define the two constants κ = π λ² / 2 and θ = 2π / λ². The saturation function clips any real input x to the interval from −1 to +1:

sat(x) = max(−1, min(1, x)).

The uncut radial decoder F is

F(s) = sat(3 cos(κ s + θ)).

Choose R equal to the distance between the cell centers plus four, sufficient to cover their cross-cell configurations. The range cutoff χ is

χ(s) = max(0, min(1, R² + 1 − s)).

For a positive interaction strength J, the final interaction energy is simply

**W(d) = J χ(d²) F(d²).**

Its magnitude is at most J, and it vanishes at and beyond distance √(R² + 1).

The key mathematical result is that the uncut saturated cosine recovers the product of the integer-lift parity signs on **every actual vertex pair**. One inflation step and the bounded internal-space window make this exact distance decoder possible. The A and B rings have opposite relative parity. Thus the four logical modes AA, AB, BA and BB receive interaction energies (u, −u, −u, u), where u = ±J is determined by the product of the two center parity signs. The original additive free energies remain present.

The actual self-adjoint Hamiltonian on complex square-summable two-particle states preserves the computational space. Throughout the pulse, each logical probability stays exactly 1/4, the state has unit norm, and leakage is zero. The four coefficients change only by phases. In units where the reduced Planck constant ℏ = 1, the pure-state logical concurrence C(t), a standard measure of two-qubit entanglement at elapsed time t, is exactly

**C(t) = |sin(2 J t)|.**

For a prescribed concurrence c between zero (a product state) and one (maximal entanglement), choose the pulse duration T(c) as

**T(c) = arcsin(c) / (2 J).**

A single constant pulse of this duration reaches exactly the requested concurrence. The maximum is achieved at T(1) = π / (4 J). Positive concurrence excludes any ordered product of one-particle states. The same logical result holds for two identical bosons or two identical fermions, using the cell-labelled exchange encodings. One excitation remains in each cell.

**Scientific significance.** The result connects cut-and-project geometry to exact entanglement generation in a connected infinite network of compact modes, without an assumed collective spectral gap, new confining wells or individual vertex addressing during this pulse. The specific contribution is the radial parity decoder and its full-space realization; the abstract controlled-phase mechanism is standard. This is an ideal signed, nonmonotone interaction, not a naturally occurring force or demonstrated hardware. Pair selectivity in a larger occupied register, general gate control, robustness, resource scaling and advantages over periodic architectures remain open.

All 200 substantive Lean modules and all 54 selected statements passed Lean/Mathlib and independent Comparator verification, respectively, including Lean default, NanoDa and con-ron. Registry registration, independent human peer review and assessment of scientific novelty are separate and have not been completed.

#### 1.16.1. From independent qubits to an interacting pair

[↑ Back to table of contents](#table-of-contents)

The [fifteenth theorem](#115-exact-product-state-preparation-of-arbitrarily-large-finite-quantum-registers-on-an-infinite-ammannbeenker-graph) allows the cells to be chosen before specifying their local states, with any prescribed minimum separation and remoteness. The present theorem applies to any such pair, with the established recurrence and disjoint-neighborhood certificates. It is not restricted to a numerically selected finite patch.

A quantum state has both amplitudes and phases. A measurement in the ring basis reveals the squared magnitudes of its coefficients, not all their phases. Initially the four amplitudes are equal and real. The state factors into two independent local superpositions. An interaction can alter the joint phases without redistributing the four probabilities. The question is whether this is possible on the actual infinite graph rather than in a logical matrix chosen in advance.

![Two certified compact-mode cells and their distance-dependent interaction](docs/figures/theorem-16-interacting-cells.svg)

*Figure 1 — The central vertex and two eight-site rings of each translated cell are drawn with their projected local geometry. The separation and intervening graph are schematic. Colors distinguish the two relative lift parities, not the signs of the alternating wave amplitudes. The distance law acts on every pair configuration, not only the illustrated pair of vertices.*

The uncontrolled two-particle Hamiltonian is the sum of the same original one-particle Hamiltonian on both coordinates. Such a sum cannot entangle a product of the two localized factors. Adding a real multiplication operator on the full pair-coordinate space changes that situation. Its value at a pair of vertices is an interaction energy, not a probability and not a new edge of the one-particle graph.

#### 1.16.2. Why physical distance reveals parity

[↑ Back to table of contents](#table-of-contents)

Every vertex in our cut-and-project model has a four-integer lift. It has a physical position in the plane and an internal-space position constrained to an octagonal window. Give each vertex v a parity sign S(v) according to its four-integer lift (n₀, n₁, n₂, n₃):

S(v) = (−1)ⁿ, where n = n₀ + n₁ + n₂ + n₃.

An even sum gives +1 and an odd sum gives −1. The inner ring has relative sign −1 and the outer ring +1; translating a cell multiplies both signs by the sign of its center. This parity is distinct from the alternating wave amplitudes on either ring.

The remarkable point is that the parity product of two vertices can be recovered using only their distance. Let s = d² be the squared physical distance of a displacement between two actual vertices v and w, and s′ its squared internal-space distance. The internal-window certificate gives 0 ≤ s′ < 8. Inflation multiplies the physical distance by λ = 1 + √2 and the magnitude of the internal distance by 1 / λ. The joint norm identity gives

λ² s + λ⁻² s′ = 2 m,

where m is the integer sum of squares of the inflated displacement coordinates. The parity of m equals the parity of the original displacement. Using the constants κ and θ defined above, the cosine phase can be written as

κ s + θ = m π + x,

where x = π (4 − s′) / (2 λ²) is the residual phase. The bound |x| ≤ 3π / 8 implies cos(x) ≥ 1/3. Therefore the cosine has the correct parity sign and a magnitude of at least 1/3. Multiplying by three and saturating at ±1 removes the residual exactly:

**F(d²) = S(v) S(w).**

This equality holds for all admitted vertex pairs, before applying the range cutoff.

![Continuous saturated cosine and the arithmetic parity certificate](docs/figures/theorem-16-radial-decoder.svg)

*Figure 2 — The continuous uncut decoder as a function of squared distance. Its plateaus return ±1 at all realized vertex-pair distances; the intermediate portions belong to the continuous extension. The inset shows the bounded residual phase about an even or odd multiple of π. The finite-range cutoff is applied separately.*

This is a geometry-specific identity, not an assumption that all points of the plane have integer parity. Nor is it necessary to enumerate a finite list of pair distances. The same oscillatory expression works on the entire vertex set. The cutoff permits a finite interaction range adapted to the chosen pair.

On each of the four ring-pair supports the resulting interaction is constant. Hence each compact product is an eigenvector of the actual interacting Hamiltonian. Since the operator is bounded and self-adjoint, the four-dimensional span and its orthogonal complement are invariant. No component escapes to other modes during the ideal pulse, even though no collective spectral isolation is assumed.

#### 1.16.3. Changing entanglement without changing probabilities

[↑ Back to table of contents](#table-of-contents)

Let ε(A) and ε(B) denote the original one-particle ring energies. Write E(AA), E(AB), E(BA) and E(BB) for the corresponding full two-particle energies, including the interaction. They are the sums shown below.

| Logical mode | Original free energy | Interaction energy |
| --- | --- | --- |
| AA | 2 ε(A) | u |
| AB | ε(A) + ε(B) | −u |
| BA | ε(A) + ε(B) | −u |
| BB | 2 ε(B) | u |

Each coefficient of the balanced input acquires its own complex phase of unit magnitude. Its probability therefore stays at 1/4. The phases cannot in general be attributed to independent evolutions of the two cells: the following nonlocal energy difference, denoted Δ, is nonzero for J > 0.

Δ = E(AA) + E(BB) − E(AB) − E(BA) = 4 u.

For a normalized pure two-qubit state ψ, write z₁, z₂, z₃ and z₄ for the complex coefficients of AA, AB, BA and BB, respectively. Their squared magnitudes sum to one. The standard concurrence is

C(ψ) = 2 |z₁ z₄ − z₂ z₃|.

It vanishes for a product and equals one for a maximally entangled pair. The two products in that determinant have a common free phase and opposite interaction phases. The common phase has modulus one and drops out; the remaining phase difference yields the exact sine law in the executive summary.

![Exact concurrence and invariant measurement probabilities during one pulse](docs/figures/theorem-16-phase-pulse.svg)

*Figure 3 — Analytic evolution on the first increasing branch, with horizontal axis J t. At J t = 0 the state is a product; at J t = π / 4 it is maximally entangled. All four ring-basis probabilities coincide at 1/4, while the leakage probability is zero. An intermediate target fixes the switch-off time by the inverse sine formula. The curves are exact expressions, not simulation data.*

**Palomar registration.** The sixteenth result was registered on 6 December 2026 as [PALOMAR-2026-12-06-000024 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-06-000024&version=1). The executive summary is preserved verbatim from the submitted package, including its historical pre-registration wording. Registration does not establish independent human peer review, scientific novelty or experimental feasibility.

The fact that the joint ring probabilities remain equal does not contradict entanglement. Those probabilities alone do not characterize a pure quantum state. The phases determine the nonzero determinant, so correlations can be revealed in other local measurement bases. The theorem does not require either particle to leave its cell or the two particles to exchange positions.

For identical particles, the labels of coordinates are not logical qubit labels. The disjoint cell supports supply normalized symmetric and antisymmetric encodings of the same four-dimensional logical space. The interaction commutes with particle exchange, as does its full propagator. Inner products between the encoded modes and the evolving state are the same in these encodings as in the ordered description. The concurrence here is therefore entanglement of the two occupied cell-mode factors, not merely a consequence of symmetrization or antisymmetrization.

#### 1.16.4. Why this result matters

[↑ Back to table of contents](#table-of-contents)

The earlier results supplied spatially repeated compact states and exact independent initialization. This theorem adds the missing nonlocal operation for a pair. It shows how arithmetic information hidden in a quasiperiodic geometry can become an exact logical interaction without destroying localization. A mathematical design of an interacting distributed register can therefore begin with two certified compact qubits and a single controllable duration, rather than assuming a four-state gate from the outset.

The distinctive result is not the sine law alone: controlled-phase gates are established quantum information theory. It is the proof that a concrete continuous distance-dependent law produces exactly the required relative parity on this infinite cut-and-project graph, together with the verified full-space dynamics.

There are substantial limits. Increasing the separation requires increasing the cutoff range; the oscillation of the decoder as a function of physical distance becomes more rapid at large distances. The result does not guarantee feasible spatial resolution, microscopic synthesis, arbitrary entangled-state preparation, general local unitaries, immunity to geometric disorder or selective coupling among many simultaneously occupied cells. The signed nonmonotone radial interaction is a specified ideal Hamiltonian term. Establishing physically accessible interactions and comparing resource costs with periodic architectures are open scientific tasks.

**Entanglement control at a glance**

**Operation and target: preparation of one pair.** Starts with two qubits in a specified separable (non-entangled) product state and generates entanglement by a joint interaction. It is not an arbitrary-input gate theorem.

To compare the entanglement results, distinguish the probabilities of the four fixed ring-basis outcomes AA, AB, BA and BB from the two Schmidt probabilities of an independent pure pair. In suitable orthonormal local bases a pure pair can be written as α|00⟩ + β|11⟩, where the complex amplitudes α and β satisfy |α|² + |β|² = 1. Its concurrence is C = 2|αβ|. The Schmidt probabilities |α|² and |β|² are determined by C up to interchange. Their relative phase can be absorbed into the local basis; the phase-control entries below concern actual relative phases in specified logical bases, not a phase convention.

| Property | Control established by this theorem |
| --- | --- |
| Degree of entanglement | **Any value.** The pulse duration selects any concurrence from zero to one for the balanced product input. |
| Amplitudes and probabilities (α, β) | **Fixed in the ring basis:** all four outcome probabilities remain 1/4. The two Schmidt probabilities are tunable through the concurrence, but they are not independent of it and do not imply arbitrary preparation of α and β in a fixed logical basis. |
| Relative phases | **Partially free.** One pulse duration controls the nonlocal phase; the other phases follow the known free evolution. The nonlocal phase and concurrence are linked, not independently programmable. |

[↑ Back to table of contents](#table-of-contents) · [Complete mathematical proof record and selected Lean declarations](docs/natural-radial-entanglement.md) · [Independent verification package](palomar/natural-radial-entanglement/)

### 1.17. Exact simultaneous preparation of arbitrarily many independent identical entangled pairs without leakage on an Infinite Ammann–Beenker Graph

**One pulse, arbitrarily many identical entangled pairs, and no leakage.** On the same infinite Ammann–Beenker graph, the seventeenth theorem proves that any positive finite number N of mutually independent two-qubit pairs can be prepared simultaneously by a single distance-dependent interaction.

Each qubit is stored in two compact wave patterns, A and B, in a small cell. Start with one particle in each of 2N cells, in the equal positive superposition of its two modes. Choose one certified pair of cells and repeat its entire geometry by translation. The copies are far enough apart that the interaction between different pairs is exactly zero. The interaction acts on every particle pair, not just on the intended partners.

A single continuous, bounded radial interaction from theorem 16 is used everywhere. Its positive strength J and its finite range are fixed independently of N. In units where the reduced Planck constant ℏ = 1, each pair has the same concurrence (a measure of pure two-qubit entanglement) at elapsed time t:

C(t) = |sin(2 J t)|.

For any desired concurrence c between zero and one, use the common pulse duration

T(c) = arcsin(c) / (2 J).

This duration is independent of N. At every time, the full logical state is the tensor product of N identical pure pair states. Each pair has the same complex amplitudes and relative phases as an isolated pair; equality of concurrence alone is not the result. Each of its four logical probabilities remains 1/4. The state stays normalized, with exactly one particle in every cell and zero leakage. The result holds for distinguishable particles, identical bosons and identical fermions in the cell-labelled encoding.

**Why it matters.** The geometry provides an exact mechanism for preparing redundant copies of a known entangled quantum resource without individual pair control, unwanted coupling between copies or an assumed collective spectral gap. This is not cloning an unknown state, quantum error correction or a guarantee of experimental robustness. The occupied physical region and particle count must grow; the theorem does not prove hardware feasibility or superiority over periodic architectures.

#### 1.17.1. From one entangled pair to many

[↑ Back to table of contents](#table-of-contents)

The [fifteenth theorem](#115-exact-product-state-preparation-of-arbitrarily-large-finite-quantum-registers-on-an-infinite-ammannbeenker-graph) gives a register containing as many independently preparable compact qubits as desired. The [sixteenth theorem](#116-exact-phase-controlled-entanglement-through-radial-interactions-on-an-infinite-ammannbeenker-graph) adds an interaction that entangles two such qubits. The new problem is different: can one interaction act on many pairs at once without disturbing one pair through another?

A cell is a certified translated copy of the central compact-mode pattern. It contains two orthogonal normalized states A and B, each supported on a separate eight-vertex ring. Their dark superposition, (A + B)/√2, is a specified normalized starting state. Outside those rings the amplitudes vanish exactly. All cells used here are remote, meaning their centers have physical norm greater than four in unit-edge coordinates, and their full candidate neighborhoods obey the earlier exact recurrence certificate.

Choose two distinct certified cells as a reference pair, or seed. Both centers and every candidate site in their complete neighborhoods form one finite motif. A candidate site may be admitted to the graph or excluded by the internal-space acceptance window. Translating only the visible rings would not guarantee that the surrounding hopping geometry remains unchanged. The proof therefore repeats the entire candidate motif, preserving both admission and exclusion.

The exact finite-pattern recurrence theorem supplies any finite number N of such translations. They may be chosen so that all copied cells are remote, all 2N complete candidate neighborhoods are disjoint, and the distance between any two candidate sites in different pairs exceeds a fixed cutoff L. The two cells of each copy are translated by the same displacement. Their relative integer lift, their physical separation and the product of their parity signs remain identical to those of the seed.

![Repeated certified two-cell motifs and exact cross-pair separation](docs/figures/theorem-17-pair-replication.svg)

*Figure 1 — Schematic geometry, not a numerically certified placement. Each pair is a translated copy of the same two-cell motif. Inside a copy the interaction is active; every cross-copy candidate distance exceeds L. The surrounding graph remains one connected infinite graph. No boundary or new confining well separates the copies.*

#### 1.17.2. One radial law, fixed before the number of pairs

[↑ Back to table of contents](#table-of-contents)

Let D₀ be the distance between the two seed centers, measured in units of the edge length. Every occupied ring site is at distance at most two from its center. Therefore any two particles in the intended pair are at distance at most D₀ + 4. Set

R = D₀ + 4,    L = √(R² + 1).

Here R is the radius through which the radial cutoff is one; L is the radius at and beyond which it is zero. Both are fixed by the seed, before N is specified.

Reuse the exact interaction from theorem 16. For a distance d, let s = d², λ = 1 + √2, κ = πλ²/2 and θ = 2π/λ². Let sat(x) = max(−1, min(1, x)) clip a real number x to the interval [−1,1]. Define the cutoff χ(s) = max(0, min(1, R² + 1 − s)). For positive energy scale J the interaction energy is

W(d) = J χ(d²) sat(3 cos(κd² + θ)).

The magnitude of W never exceeds J, and W(d) is zero for d ≥ L. The exact parity decoder of theorem 16 means that for actual vertex pairs with d ≤ R the energy is precisely J or −J. Which sign occurs depends on the product of their lift parities, not on any separate cell addressing. Each copy of the seed has the same relative parity. Thus every intended pair receives the same logical energies, while the interaction between particles belonging to distinct copies is exactly zero on the encoded supports.

This statement concerns the actual interaction law, not an instruction to switch off selected entries of an effective logical Hamiltonian. All particles are subject to the same law everywhere.

Let V denote the graph's vertex set, m = 2N the particle number, and H₀ the canonical bounded one-particle Hamiltonian on complex square-summable vertex states. Write x = (x₁,…,xₘ) for a configuration of m vertices. The full Hamiltonian H on complex square-summable functions of x is

H = Σᵢ H₀⁽ⁱ⁾ + M_g,    g(x) = Σ_{i<j} W(d(xᵢ,xⱼ)).

The first sum runs over the m particles, with H₀⁽ⁱ⁾ acting on coordinate i. The second runs over every unordered pair of different coordinate indices, with d the physical distance; M_g multiplies the configuration amplitude by the real number g(x). The operator is bounded and self-adjoint for each finite m. A direct bound is m‖H₀‖ + m(m−1)J/2, where ‖H₀‖ is its operator norm. The formal certificate also supplies the slightly looser bound m‖H₀‖ + m²J/2. Neither bound is independent of N.

#### 1.17.3. Identical states, not just identical entanglement

[↑ Back to table of contents](#table-of-contents)

For each pair the four normalized logical states are AA, AB, BA and BB, naming the selected modes in its first and second cell. The initial dark product has coefficient 1/2 on each of these four states. This is the actual compact dark input, not a separately assumed logical state. No additional preparation pulse is required from that input.

Let C₀ = 4 + 2√2 be the canonical plateau energy. The free ring energies are ε_A = C₀ + 3/16 and ε_B = C₀ + 1/4. Write u = ±J for the common signed interaction coefficient determined by the product of the seed center parities. The total energy E(q) of a logical pair basis state q is:

| Pair state q | Total energy E(q) |
| --- | --- |
| AA | 2ε_A + u |
| AB | ε_A + ε_B − u |
| BA | ε_A + ε_B − u |
| BB | 2ε_B + u |

For every logical word b specifying a mode in each of the 2N cells, write qᵢ for its two mode labels in pair i. The corresponding full ring-product basis state is an exact eigenstate of H with energy Σᵢ E(qᵢ). This is because all the one-particle terms are additive, the interaction is constant on each compact ring-product support, and every interpair term vanishes there.

The finite computational space is the span of these 4ᴺ orthonormal basis states. It is invariant under H, as is its orthogonal complement. Consequently the full exponential evolution, exp(−itH) in units ℏ = 1, preserves the computational space. The complex coefficient of a pair state q at elapsed time t is

a(q,t) = exp(−it E(q))/2.

If ψ(t) denotes the normalized two-qubit state with those four coefficients, then the joint logical state Ψ_N(t) is exactly

**Ψ_N(t) = ψ(t) ⊗ ψ(t) ⊗ … ⊗ ψ(t) (N factors).**

The tensor product means that the coefficient for any word b is the product ∏ᵢ a(qᵢ,t). A bijection between the 2N Boolean mode labels and the N ordered two-mode labels is part of the formal certificate. All pair amplitudes, including their free phases, agree with the corresponding isolated-pair trajectory. There is no additional interpair phase or entanglement. Within each pair, the phases generally cannot be split into two independent one-qubit phases.

![Identical phase trajectories and a shared pulse](docs/figures/theorem-17-parallel-pulse.svg)

*Figure 2 — The same global pulse produces the same two-qubit state in every copy. The curves are the exact common concurrence C(t) = sin(2Jt) on the first increasing branch, not simulation data. The four logical probabilities stay at 1/4 and the leakage probability is zero.*

For a normalized pure two-qubit state the concurrence is twice the absolute value of the determinant of its two-by-two coefficient array. Substitution of the four coefficients above gives C(t) = |sin(2Jt)|. Thus any specified c in [0,1] is obtained with T(c) = arcsin(c)/(2J), where arcsin is the inverse sine on [0,π/2] for inputs in [0,1]. T(0) = 0 leaves a product state; T(1) = π/(4J) yields maximal entanglement. Every pair reaches the same target at the same time. The result is exact for every real time during the constant Hamiltonian evolution; the preparation pulse uses the indicated nonnegative interval.

#### 1.17.4. No leakage and identical-particle encodings

[↑ Back to table of contents](#table-of-contents)

Leakage means amplitude outside the chosen logical space. Exact invariance and unitary evolution imply that its probability is zero at all times. Every nonzero configuration has exactly one particle in each selected cell. This is stronger than conservation of the expected particle count in a cell.

For identical particles, the labels of coordinates do not label physically distinguishable qubits. The logical labels are the occupied cells. The ordered description has one coordinate assigned to each cell. The bosonic and fermionic descriptions are obtained by summing all m! coordinate permutations with equal coefficients 1/√(m!) for bosons, or with each coefficient multiplied by the permutation sign for fermions. The disjoint cell supports make the ordered sectors orthogonal. Therefore this map preserves inner products on the encoded space.

The same radial law and free Hamiltonian commute with particle permutations. Their exponential commutes with the exchange encoding too. Consequently the actual normalized bosonic and fermionic paths retain exactly the same cell-labelled logical amplitudes, the same tensor factorization and one particle per cell. The entanglement measured here concerns the two occupied cell-mode factors; it is not merely the correlation introduced by identical-particle exchange symmetry.

#### 1.17.5. Why this result matters

[↑ Back to table of contents](#table-of-contents)

![Resource scaling and redundancy of independent pair states](docs/figures/theorem-17-redundancy.svg)

*Figure 3 — Increasing N increases particle number and spatial coverage, not the strength, range or duration of the specified radial pulse. The repeated states are independent copies of a known quantum resource; they do not form an error-correcting code.*

**Palomar registration.** The seventeenth result was registered on 7 December 2026 as [PALOMAR-2026-12-07-000025 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-07-000025&version=1). Registration does not establish independent human peer review, scientific novelty or experimental feasibility.

The theorem supplies an exact redundancy mechanism: rather than preparing one known entangled pair and then repeating the operation serially, one can prepare any finite number of identical, mutually independent resources at once. The repeated geometry makes the same radial law act in the same way on every intended pair, without individual pair controls during the entangling interval. This may provide a mathematical starting point for distributed entangled-resource preparation and for studying the use of spare copies. Standard parallel controlled-phase gates are known, including [Levine et al. (2019)](https://doi.org/10.1103/PhysRevLett.123.170503) and [Evered et al. (2023)](https://doi.org/10.1038/s41586-023-06481-y). The specific contribution here is an exact realization on the connected infinite cut-and-project graph, using complete motif recurrence, one finite-range radial decoder and full-space invariant dynamics.

The strength J, the cutoff L and T(c) are independent of N for a fixed seed and target c. This does not imply a fixed apparatus or constant total energy cost. At least 2N particles must be supplied, the region occupied by the cells grows, and the global control must cover it. The theorem establishes only arbitrary finite N, not an infinite-particle evolution. It assumes the specified compact initial states and the ideal radial interaction. No collective spectral gap, noise immunity, fault tolerance, cloning of unknown states, arbitrary two-qubit state synthesis or superiority to periodic lattices follows. Quantitative placement, microscopic interaction design and independent scientific assessment remain open.

**Entanglement control at a glance**

**Operation and target: parallel preparation of many pairs.** Starts with a specified separable product of all qubits and generates identical entangled pairs simultaneously, independently of one another.

| Property | Control established by this theorem |
| --- | --- |
| Degree of entanglement | **Any common value.** A single pulse selects any concurrence from zero to one, simultaneously for every pair. Different target concurrences for different pairs are not established. |
| Amplitudes and probabilities (α, β) | **Fixed in the ring basis:** the four probabilities are 1/4 in every pair. The two Schmidt probabilities can vary with the common concurrence but are identical across all pairs; they cannot be independently assigned to different pairs by this protocol. |
| Relative phases | **Partially free and common.** The pulse controls the same nonlocal phase in every pair; each pair follows the same full complex trajectory. No independent phase programming across pairs is established. |

The pairs are mutually independent throughout the pulse, even though their individual states are identical.

[↑ Back to table of contents](#table-of-contents) · [Complete mathematical proof record and selected Lean declarations](docs/natural-parallel-entangled-pairs.md) · [Independent verification package](palomar/natural-parallel-entangled-pairs/)

### 1.18. Exact independent single-qubit unitary control in arbitrarily large quantum registers, including entangled states, without leakage on an infinite Ammann–Beenker graph

**Choose one qubit, perform any desired quantum gate on it, and leave the rest of the register undisturbed relative to its natural evolution.** The eighteenth theorem proves that this is possible exactly, on the same connected infinite Ammann–Beenker graph, for a register containing any finite number of qubits. It works even when the qubits are already entangled and their joint state is unknown.

Each qubit is stored in two compact wave patterns in a small cell, with one particle per cell. The cells are certified translated copies of the same local geometry, with disjoint complete neighborhoods. Earlier theorems established how to prepare known quantum states and generate entanglement. The new result is about controlling information that is already present: the same chosen operation works for every possible input state.

To act on one selected qubit, switch off the interaction between particles and apply three successive local control pulses of equal unit duration. The controls change onsite energies and the weights of eight matched edges only in the chosen cell. They need no adjustment elsewhere. The other qubits continue their known free evolution. When that evolution is factored out, the result is precisely the desired single-qubit unitary operation and identity on all other qubits, up to one common global phase. At every instant, including the switches between pulses, the state stays inside the logical space: leakage is exactly zero, the norm is conserved, and each occupied cell still contains exactly one particle. This holds for distinguishable particles, identical bosons and identical fermions in the cell-labelled encoding.

**Why it matters.** A quantum computer must manipulate an unknown state, not just prepare a known one. This result supplies the complete single-qubit part of that capability in our geometric model. The number of addressed sites (at most eight), matched edges (at most eight), control channels (two), pulse intervals (three), total duration and sufficient local control strengths are independent of register size. Exact invariance of the logical space, not an assumed collective spectral gap, prevents leakage. The result uses ideal signed controls on the unchanged bounded plateau; it does not establish robustness to control errors, hardware feasibility, an infinite-particle register or universal quantum computation. Selective entangling gates on a connected logical interaction graph remain a separate objective.

#### 1.18.1. From state preparation to a quantum gate

[↑ Back to table of contents](#table-of-contents)

A quantum bit, or qubit, can be in a combination of two orthogonal states, with complex coefficients that contain both probabilities and phases. A register of N qubits can also be entangled: its joint state need not be a product of N separate states. The [fifteenth theorem](#115-exact-product-state-preparation-of-arbitrarily-large-finite-quantum-registers-on-an-infinite-ammannbeenker-graph) prepares arbitrary finite product states. The [sixteenth](#116-exact-phase-controlled-entanglement-through-radial-interactions-on-an-infinite-ammannbeenker-graph) and [seventeenth](#117-exact-simultaneous-preparation-of-arbitrarily-many-independent-identical-entangled-pairs-without-leakage-on-an-infinite-ammannbeenker-graph) theorems generate entanglement. None of these preparation results alone guarantees that a chosen gate acts correctly on every unknown, already occupied register state.

The new theorem starts with the same natural bounded Hamiltonian on the infinite connected graph. Its remote onsite plateau has energy C = 4 + 2√2 in the model's normalized units. There are no additional permanent wells. The earlier exact recurrence theorem supplies as many certified remote cells as desired, with centers at physical distance greater than four from the origin in unit-edge coordinates and mutually disjoint complete candidate neighborhoods. The recurrence certificate checks both admitted and excluded lattice lifts in the neighborhoods, not only the visible rings.

Each cell has two normalized compact modes A and B on its two separate eight-vertex rings. Their amplitudes vanish outside those supports. Write D = (A + B)/√2 and Bᵣ = (A − B)/√2 for the dark and bright modes, respectively. These form another orthonormal basis of the same two-dimensional logical space. The gate matrix below uses this dark/bright basis; a change of basis to A/B is just a fixed change of logical coordinates.

![Selective control of one certified cell](docs/figures/theorem-18-selective-cell.svg)

*Figure 1 — Schematic placement, not a numerically certified set of cell centers. Only the selected cell receives onsite and matched-edge controls. The other occupied cells remain part of the same connected infinite graph. The enlarged ring diagram identifies the two control channels; exterior vertices and unmodified edges are omitted from the enlargement.*

The theorem applies to every positive finite N and any selected cell in any such certified family. No assumption is made that the initial logical state is a product, that its coefficients are known, or that its entanglement has a particular form. The interaction between particles used in the earlier radial entanglement theorems is set to zero throughout this gate.

#### 1.18.2. Three local pulses on the actual graph

[↑ Back to table of contents](#table-of-contents)

A gate must arise from the actual physical model, not an arbitrary two-by-two matrix simply declared to act inside a cell. In each certified cell, the free energies of A and B are C + 3/16 and C + 1/4. The difference is 1/16. Let E₀ = C + 1/4, δ be the signed change of onsite energy on the first ring, and η be the signed change of the eight matched edge weights. The exact restriction of the real one-particle Hamiltonian to the normalized A/B basis is

h(δ, η) = [[E₀ − 1/16 + δ + η, −η], [−η, E₀ + η]].

Each bracketed pair is a row of this matrix. The exterior coupling vanishes exactly for these controls. Other cells' controls have no effect on this plane. In the dark/bright basis, introduce the two Pauli matrices X = [[0, 1], [1, 0]] and Z = [[1, 0], [0, −1]], and let I be the two-dimensional identity matrix. With d = δ − 1/16, the same restriction is

h(δ, η) = (E₀ + d/2 + η) I + (d/2) X − η Z.

The scalar term is retained in the phase of the physical evolution. The free logical Hamiltonian is h₀ = h(0, 0) = (E₀ − 1/32) I − X/32. The two controls therefore provide rotations about two different axes, not merely a change of one relative phase.

Use units with the reduced Planck constant ℏ = 1. Choose three real numbers p, θ and q, and apply the following settings only to the selected cell:

| Elapsed time | Onsite strength δ | Matching strength η |
| --- | --- | --- |
| 0–1 | 1/16 | p |
| 1–2 | 1/16 − 2θ | 0 |
| 2–3 | 1/16 | q |

![Three successive local pulses](docs/figures/theorem-18-three-pulses.svg)

*Figure 2 — The signed control settings in the three consecutive unit-duration intervals. The target's exact rotation axes are Z, X and Z, in this order; the scalar energy phases are accounted for separately. Every spectator has zero control settings throughout.*

Let i denote the imaginary unit. The rotations are Rₓ(θ) = exp(iθX) and R_z(s) = exp(isZ) for real s, where exp is the matrix exponential. The physical endpoint on the target plane is exactly

L = exp(iφ) R_z(q) Rₓ(θ) R_z(p),    φ = −3E₀ + θ − p − q.

Here L is the two-dimensional target propagator and φ is its real scalar phase angle. The rightmost factor acts first. This is the usual two-axis Euler construction with a signed half-angle convention. The new step is to realize it by the actual finite-support onsite and edge operators of the infinite graph.

For every two-dimensional unitary matrix W, its determinant has modulus one. Removing a scalar phase gives a determinant-one unitary matrix. Its first column determines its second column uniquely, and the three rotations can realize that first column exactly. Thus they realize the whole matrix W up to one scalar of modulus one, not only its effect on a particular starting vector. The proof constructs angles satisfying |p| ≤ π, |q| ≤ π and 0 ≤ θ ≤ π/2, where |·| is absolute value for real numbers.

#### 1.18.3. An exact gate on every input

[↑ Back to table of contents](#table-of-contents)

Let U be the desired unitary gate, so U†U = I, where † means conjugate transpose. Let j be the selected cell. Write Uⱼ for the tensor product operator that applies U to factor j and identity to every other factor. A tensor product acts on all factors of the joint register, even when the input is entangled. Define F(t) = exp(−it h₀) for the free evolution of one logical qubit at time t. Let Fₙ(t) be the tensor product of N copies of F(t); the subscript refers to the register size N.

All spectators evolve according to F(t), not according to identity in the laboratory frame. To implement U relative to the free evolution, synthesize W = F(3)U by the preceding three pulses. The order of these matrices matters: the resulting target matrix is z F(3)U, with a complex scalar z of modulus one. The other factors have their unmodified free evolution F(3).

Let K = (ℂ²)⊗ᴺ be the logical space, of dimension 2ᴺ, where ℂ denotes the complex numbers. Let E be its isometric encoding into the full N-particle Hilbert space, so it preserves inner products and norms. For distinguishable particles the full space is ℓ²(Vᴺ; ℂ), the square-summable complex amplitudes on ordered N-tuples of vertices of the infinite graph V. For identical particles use the corresponding normalized symmetric or antisymmetric encoding. Let G(t) denote the actual switched full-space unitary propagator generated by the sum of the same controlled one-particle Hamiltonian in every particle coordinate.

**The exact operator identity is**

G(3) E = z E Fₙ(3) Uⱼ,    |z| = 1.

The equality holds as a map on every vector of K. The numbers p, θ, q and z are chosen before the input is specified; they depend on the target gate, not on the unknown state. Multiplying the logical endpoint on the left by Fₙ(3)† gives precisely z Uⱼ. This is called the interaction picture: it compares the actual evolution with the known natural free evolution. A common global phase has no effect on the probabilities of measurements on this register. This does not imply that a controlled version of U is insensitive to relative phases.

The equation is an operator identity, rather than a statement about one desired output. Its proof identifies the product of local trajectories with the canonical full-space propagator, then uses linearity on the full ring-product basis. There is no assumption of independent input coefficients or independent measurements.

#### 1.18.4. No leakage, including entangled states

[↑ Back to table of contents](#table-of-contents)

For a simple example, take two qubits, and use 0 and 1 to denote the dark and bright modes. Consider the entangled state (|00⟩ + |11⟩)/√2. Here |ab⟩ denotes the product of mode a in the first cell and mode b in the second. The logical X gate exchanges 0 and 1 on the first qubit. In the interaction picture the output is (|10⟩ + |01⟩)/√2, up to the common global phase. Both amplitudes are changed coherently by the same operation. The second qubit has not been separately driven, and the state is still entangled. The example is an illustration of the general identity, not an extra assumption about the input.

![Local gate acting coherently on an entangled state](docs/figures/theorem-18-entangled-input.svg)

*Figure 3 — A local X gate on the first qubit changes the joint correlations while leaving the second qubit's logical operation equal to identity, in the interaction picture. The displayed example is maximally entangled before and after the gate. The theorem covers every complex superposition, not just these two states.*

Leakage means amplitude outside the encoded logical space. For every time t in the interval [0, 3], the actual evolution maps E(K) into E(K), and preserves the physical norm of every input. Hence the leakage probability is exactly zero, even during each pulse and at both switching times, not merely at the endpoint. Moreover, every particle configuration with nonzero amplitude has exactly one particle in each selected cell. This is stronger than conservation of an average particle number.

For identical particles, the qubits are labelled by cells rather than by particle identities. The Hamiltonian commutes with particle permutations. The normalized symmetric sum for bosons and antisymmetric sum for fermions give isometric encodings because the occupied cell sectors are disjoint. The same full-space evolution intertwines with these encodings, so the operator identity, norm preservation and occupation property hold in all three cases, using the same pulse settings and the same common phase.

Local unitary operations preserve the entanglement across any partition of cells, although they may change the joint state, its phases and the correlations seen by a particular measurement. The present gate is not an entangling gate: the radial interaction is off.

#### 1.18.5. Resources, significance and limits

[↑ Back to table of contents](#table-of-contents)

The local resource bounds are explicit and independent of N:

| Resource for one gate | Sufficient bound |
| --- | --- |
| Addressed cells | 1 |
| Onsite vertices | At most 8 |
| Matched graph edges | At most 8 |
| Independent signed control channels | 2 |
| Pulse intervals and total duration | 3 intervals, 3 time units |
| Onsite magnitude | 1/16 + π |
| Matching magnitude | π |
| Real one-particle perturbation norm | 1/16 + 2π |

The last row bounds the operator norm, meaning the greatest amplification of a unit vector by the added real one-particle operator. The unscaled onsite and matching operators have norms one and two, respectively. The middle pulse has zero matching strength, while the first and third have onsite strength 1/16. These sufficient bounds follow for the very same pulse parameters that realize the requested gate. They are not optimality claims.

The result separates local gate cost from register construction. A larger register requires more particles, more occupied space and the ability to select any of its cells. A fixed-size apparatus, a uniform bound on the total N-particle Hamiltonian, arbitrarily weak remote controls or a particular experimental switching technology do not follow. Exact invariance does not itself guarantee stability against imprecise controls, residual interactions, noise, decoherence or loss. Spectators are undisturbed relative to their free evolution, not stationary in the laboratory frame. An optional fixed free waiting interval to obtain laboratory-frame ray return is a separate, not yet formally verified extension.

The mathematical significance is not that arbitrary one-qubit gates exist in abstract quantum mechanics. Euler synthesis and finite-dimensional controllability are standard; see [Barenco et al. (1995)](https://doi.org/10.1103/PhysRevA.52.3457) and [Altafini (2002)](https://arxiv.org/abs/quant-ph/0110147). [Oktel (2021)](https://doi.org/10.1103/PhysRevB.104.014204) studies compact localization in a different octagonal tight-binding model. [Röntgen et al. (2019)](https://doi.org/10.1103/PhysRevLett.123.080504) develop compact-state generation, storage and transfer in networks, and [An Exact Approach to Elimination of Leakage in a Qubit Embedded in a Three-level System (2019)](https://doi.org/10.1038/s41598-019-47479-9) studies exact leakage elimination in a different control setting. The contribution here is the concrete full-space realization of a selective all-input local gate on the unchanged connected infinite Ammann–Beenker graph, with exact all-time invariance, arbitrary finite register sizes, all three statistics and uniform local resources. The targeted literature comparison does not establish scientific priority or superiority over periodic or disconnected architectures.

This marks the transition from preparing quantum information to manipulating it. Together with theorem 15 it supplies initialization and arbitrary single-qubit gates. The radial results provide entangling resources. The subsequent [nineteenth theorem](#119-exact-programmable-all-to-all-two-qubit-entangling-control-in-arbitrarily-large-finite-quantum-registers-without-leakage-on-an-infinite-ammannbeenker-graph) establishes independently selectable entangling gates on any occupied pair in the ideal covering-range model. Arbitrary finite-circuit composition and readout remain separate open objectives, as do fault tolerance and experimental realization.

**Formal verification and registration status.** The full 208-module Lean/Mathlib library has passed proof checking without proof holes in the substantive source. All 49 selected statements have passed independent Comparator verification using Lean default, NanoDa and con-ron. The Mathlib-only Challenge includes the concrete graph, controls, full propagators and logical encodings. The main gate declaration is `naturalSelectedRegister_allStatistics_gate_bounded`; separate verified declarations establish occupation, single-cell reduction and resource bounds. The result is consolidated here on the author's authorization. Independent human scientific assessment has not yet been completed.

**Palomar registration.** The eighteenth result was registered on 8 December 2026 as [PALOMAR-2026-12-08-000027 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-08-000027&version=1). Registration does not establish independent human peer review, scientific novelty or experimental feasibility. The submitted executive summary and metadata are preserved verbatim.

**Entanglement control at a glance**

**Operation and target: arbitrary local control of ONE selected qubit.** The selected qubit may belong to a pair or be correlated with a larger register. The input may be arbitrary, unknown, separable or already entangled. The gate acts on that qubit alone; every other qubit, including its partner in a pair, receives the identity operation relative to its free evolution at the endpoint.

| Property | Control established by this theorem |
| --- | --- |
| Degree of entanglement | **Fixed by the input.** An arbitrary unitary on one selected qubit preserves entanglement across every partition of the cells. In particular it cannot change the concurrence of a pure pair or create entanglement from a product input. |
| Amplitudes and probabilities (α, β) | **Partially free in the fixed logical basis.** Local rotations can redistribute joint measurement probabilities, subject to the input and the unchanged reduced state of the undriven qubit in the free interaction frame. For a pure pair, the two Schmidt probabilities remain fixed (up to interchange); their product cannot be changed by this gate. |
| Relative phases | **Freely programmable locally, not globally.** The selected qubit admits any one-qubit unitary, including any relative phase rotation in a chosen local basis. For a known pure pair this can set the relative phase between its Schmidt terms. Arbitrary independent phases of all four joint logical coefficients do not follow. |

The same local control applies to any selected qubit of an arbitrary finite register, including one containing many entangled pairs. An isolated pure pair remains independent of the other pairs; these controls do not make initially identical Schmidt probabilities different.

[↑ Back to table of contents](#table-of-contents) · [Complete mathematical proof record and selected Lean declarations](docs/natural-single-qubit-unitary-control.md) · [Independent verification package](palomar/natural-single-qubit-unitary-control/)

### 1.19. Exact programmable all-to-all two-qubit entangling control in arbitrarily large finite quantum registers without leakage on an infinite Ammann–Beenker graph

**Can any two qubits in a large, already occupied quantum register be coupled selectively, without losing encoded information or disturbing the remaining qubits at the end of the gate?** This theorem gives an exact affirmative answer in an ideal Hamiltonian model on a fixed infinite Ammann–Beenker graph. The graph is obtained by projecting selected points of a four-dimensional integer lattice into the plane. Its bounded one-particle Hamiltonian has a constant onsite potential away from a fixed central region. A qubit is encoded by two orthogonal compact wave modes, A and B, supported on two disjoint eight-vertex rings of a recurrent cell. No new permanent confinement wells are introduced.

**Exact programmable gates.** For every integer N ≥ 2 and every certified family of N distinct remote cells with disjoint complete candidate neighborhoods, place one particle in each cell. Certification means that the admitted centers have physical distance greater than four from the origin, in units of graph edge length, and that translations preserve admission and exclusion throughout the complete candidate neighborhoods. Such families exist for every finite N ≥ 2 with any prescribed nonnegative minimum separation and any prescribed lower bound on remoteness. The logical space has complex dimension 2ᴺ, with basis labels 0 = A and 1 = B. Fix a positive interaction strength J in normalized energy units and the specifically constructed continuous, bounded, globally switchable, finite-range radial two-body profile that covers the register, before choosing a gate. The profile uses a cutoff parameter equal to the register diameter plus four, where the diameter is the maximum distance between occupied cell centers in units of graph edge length. The result does not hold for an arbitrary radial interaction merely satisfying these regularity and range conditions. For any two distinct cells a and b, the theorem constructs a finite physical control schedule implementing an arbitrary-angle ZZ gate exp(−iφ ZₐZᵦ), controlled-Z (CZ), or controlled-NOT (CNOT) in either direction. Here φ is any real angle, i is the imaginary unit, exp denotes the matrix exponential, and Z is the diagonal matrix with entries +1 and −1 acting on the indicated logical factor. CZ changes the sign of the joint basis state 11 only; CNOT flips its target bit when its control bit is 1.

**How selectivity is achieved.** The radial interaction depends only on physical particle separation and decodes the product of integer-lift parity signs on the occupied supports. It therefore generates exact diagonal couplings between every occupied pair. Four nonnegative radial intervals are interleaved with finite-duration local operations on only the two selected cells. Sign conjugation and exact phase cancellation remove the net unwanted interactions up to one global phase. The radial interaction is switched off during local operations, which use signed changes of onsite energies and weights of existing matched edges. The total normalized gate duration, with the reduced Planck constant ℏ set to one, is 12 + π/J for ZZ or CZ and 15 + π/J for either directed CNOT. At fixed J these times are independent of N, but the radial range can grow with the register diameter and the full-space interaction operator norm is at most JN(N−1)/2.

**Preservation of quantum information.** The same schedule implements the chosen gate on every encoded input, including unknown and already entangled states, in the frame that removes the known free evolution, up to a single input-independent complex phase of modulus one. It works for distinguishable particles, identical bosons and identical fermions, with logical qubits labelled by cells. The actual full-space evolution is continuous, satisfies the Schrödinger equation between switching instants, preserves the norm and encoded space at every time, and maintains exactly one particle in each cell. Thus leakage, the probability of leaving the encoded space, is identically zero throughout. The entire reduced density matrix of the remaining qubits is unchanged at the endpoint in the free interaction frame, including their mutual correlations; finite mixtures are also covered. This is not a claim that spectators remain stationary during the gate.

**Scientific scope and verification.** The contribution is the exact realization of selective recoupling by the specified geometry-dependent radial interaction and finite-duration controls on the actual infinite graph, without assuming a collective spectral gap or replacing the physical Hamiltonian by an effective logical matrix. General recoupling and elementary gate identities are established mathematics. The interaction is a designed, nonmonotone ideal law, not a derived material force. Hardware feasibility, robustness, optimality, arbitrary finite-circuit synthesis and independent scientific novelty assessment remain open. The 209-module Lean/Mathlib library passed proof checking; independent comparison of both the 96-statement research selection and the 41-statement compact Challenge passed with Lean default, NanoDa and con-ron. The mathematical development was generated by AI under the maintainer's research direction; independent human peer review is not claimed.

#### 1.19.1. From preparation to programmable control

[↑ Back to table of contents](#table-of-contents)

The earlier results explain how to build a quantum register without replacing the graph or adding a separate permanent well for each qubit. The [fifteenth theorem](#115-exact-product-state-preparation-of-arbitrarily-large-finite-quantum-registers-on-an-infinite-ammannbeenker-graph) prepares finite product states. The [sixteenth](#116-exact-phase-controlled-entanglement-through-radial-interactions-on-an-infinite-ammannbeenker-graph) and [seventeenth](#117-exact-simultaneous-preparation-of-arbitrarily-many-independent-identical-entangled-pairs-without-leakage-on-an-infinite-ammannbeenker-graph) generate entangled pairs. The [eighteenth](#118-exact-independent-single-qubit-unitary-control-in-arbitrarily-large-quantum-registers-including-entangled-states-without-leakage-on-an-infinite-ammannbeenker-graph) acts on any one qubit even when the input is entangled. None of those results alone can choose any two already occupied cells and apply a joint gate to them while leaving every other logical factor unchanged.

A global interaction usually couples many pairs at once. The difficulty is to keep the desired two-qubit action and cancel the unwanted actions without moving the particles, measuring the state or controlling each spectator separately. The nineteenth theorem answers this question for the ideal bounded Hamiltonian model on the fixed graph.

#### 1.19.2. Exact statement and physical model

[↑ Back to table of contents](#table-of-contents)

Choose any integer N ≥ 2 and a certified family of N distinct remote cells. Each cell has the same two normalized compact ring modes A and B, which are the logical states 0 and 1. The finite family satisfies the exact recurrence test on the complete candidate neighborhoods and pairwise disjointness, as stated above. Such families exist with any prescribed remoteness and nonnegative minimum separation. Let K be the tensor product of N copies of ℂ², where ℂ denotes the complex numbers. Its dimension is 2ᴺ. Let E denote any of the three isometric encodings of K in the physical N-particle Hilbert space: ordered (distinguishable particles), normalized symmetric (bosons) or normalized antisymmetric (fermions). An isometric encoding preserves inner products and norms.

Let a and b denote two different cell indices, J > 0 the strength of the fixed covering radial interaction, and φ any real target angle. Write Z = diag(1,−1) in the A/B basis, meaning that Z multiplies A by +1 and B by −1. The operators Zₐ and Zᵦ act on the respective cells and as identity elsewhere. The requested logical gate is

Vₐᵦ(φ) = exp(−iφ ZₐZᵦ),

where i denotes the imaginary unit and exp is the matrix exponential. Let Fₙ(t) be the tensor product of N copies of the known one-cell free propagator at elapsed time t (the subscript refers to the register size), and G(t) the actual chronological physical propagator. The theorem gives a finite control schedule and a complex scalar z such that, at total duration T,

G(T) E = z E Fₙ(T) Vₐᵦ(φ),    |z| = 1.

The same schedule and scalar work for every input and all three encodings. The absolute value of a complex scalar is its modulus. The equality is between maps on all of K, not just one prepared state. It holds also for the controlled-Z gate (CZ) and either direction of controlled-NOT (CNOT), with the corresponding gate replacing Vₐᵦ(φ). At all times G(t) preserves E(K), norm and exactly one particle in each cell. The path is continuous at the switches and obeys the actual Schrödinger equation away from them.

[Mathematical model, exact hypotheses, quantifiers and existence proof](docs/natural-selective-entangling-control-model.md)

#### 1.19.3. How the unwanted interactions cancel

[↑ Back to table of contents](#table-of-contents)

Let D be the largest physical distance between the occupied centers in unit-edge coordinates. The radial cutoff parameter R = D + 4 covers every occupied ring site pair because each support lies within distance two of its center. The radial profile is fixed before a pair or angle is chosen. It vanishes at physical distances at least √(R² + 1), is bounded in magnitude by J and has the exact parity values established in theorem 16.

Write σⱼ for the parity of the integer lift of center j: +1 for an even sum of its four coordinates and −1 for an odd sum. On the logical space the global interaction is the diagonal operator

H = J Σⱼ<ₖ σⱼσₖ ZⱼZₖ,

where the sum is over unordered distinct cell pairs j,k. Thus there are N(N−1)/2 terms. The physical multiplier on the full coordinate space is half the sum over ordered unequal particle coordinates. Its restriction is exactly H, not an approximate effective interaction.

Let X exchange A and B, with Xₐ and Xᵦ acting on the selected cells. Conjugation by X reverses the sign of Z. Define the three diagonal operators Hₐ = XₐHXₐ, Hᵦ = XᵦHXᵦ and Hₐᵦ = XₐXᵦHXᵦXₐ. All four commute, and

H − Hₐ + Hₐᵦ − Hᵦ = 4J σₐσᵦ ZₐZᵦ.

Each undesired pair cancels in this signed combination. However, the physical intervals must be nonnegative and use the same positive J. Set Q = π/(2J), and choose τ in the interval [0, π/(4J)) so that 4Jσₐσᵦτ equals φ modulo π. Such a choice exists for every real φ, because a shift by an integer multiple of π changes the logical exponential only by a global scalar.

| Radial interval | Duration | Subsequent local operation |
| --- | --- | --- |
| 1 | τ | Xₐ |
| 2 | Q − τ | Xᵦ |
| 3 | τ | Xₐ |
| 4 | Q − τ | Xᵦ |

After the four inversions the logical labels return to their starting values. The accumulated exponent contains the desired signed combination multiplied by τ, plus Q(Hₐ + Hᵦ). In that extra term, the mixed selected/spectator couplings cancel. The selected pair and every spectator-only pair have coefficients of magnitude π, and their exponentials are the scalar −1 on every basis word. The extra term therefore gives only one input-independent phase. The radial duration is 2Q = π/J, and the result is exact for every superposition.

[Complete distance decoder and cancellation proof](docs/natural-selective-entangling-control-recoupling.md)

#### 1.19.4. Finite-duration gates on the actual graph

[↑ Back to table of contents](#table-of-contents)

The inversions in the table are not instantaneous pulses. Each local block uses the three unit-duration controls of theorem 18 with the radial interaction switched off. Suppose a block begins at time s and is intended to perform a one-cell unitary U relative to the free evolution from time zero. If F(s) denotes the free one-cell matrix and † its conjugate transpose, request the unitary F(s) U F(s)†. Its product with F(s) equals F(s)U. The local block advances the free clock by three time units; the diagonal radial intervals advance it by their durations. This gives the common free reference in the exact endpoint equation. The actual Hamiltonian acts on the entire physical space during each block.

For CZ, let S† = diag(1,−i) be the local phase correction. At φ = π/4, the identity

S†ₐ S†ᵦ Vₐᵦ(π/4) = exp(−iπ/4) CZₐᵦ

holds, where CZ multiplies the logical word 11 by −1 and leaves 00, 01 and 10 unchanged. Incorporate S† into the last inversion on each selected cell. For CNOT, let W = [[1,1],[1,−1]]/√2 be the Hadamard matrix, with bracketed pairs denoting rows. Apply W to the target cell before CZ and again after it. This maps |x,y⟩ to |x,x⊕y⟩, where x,y are logical bits and ⊕ means addition modulo two. Fuse the final Hadamard and phase correction with the last inversion into a single local block. Reversing the selected cell roles implements the other direction of CNOT.

| Gate | Radial intervals | Local blocks | Total normalized time |
| --- | ---: | ---: | --- |
| ZZ, any angle | 4 | 4 | 12 + π/J |
| CZ | 4 | 4 | 12 + π/J |
| CNOT, either direction | 4 | 5 | 15 + π/J |

The same concrete schedules produce the verified physical trajectories, not merely logical matrix identities. Only the two chosen cells are individually addressed.

[Physical controls and full chronological paths](docs/natural-selective-entangling-control-physical-controls.md) · [Exact CZ and directed CNOT proofs](docs/natural-selective-entangling-control-logical-gates.md)

#### 1.19.5. Quantum information and quantitative resources

[↑ Back to table of contents](#table-of-contents)

Leakage means amplitude outside E(K). Every radial and local segment preserves this subspace and norm. Consequently the leakage probability of a normalized input is zero throughout the gate, including at the switches. Every nonzero particle configuration has exactly one particle in each cell. For identical particles, the qubits are labelled by cells rather than by individual particle identities; permutation symmetry supplies the same isometric logical evolution.

The spectator subsystem consists of all cells except a and b. In the free interaction picture, the endpoint acts as identity on that subsystem. For a logical pure input with amplitudes c(p,u), where p denotes the two selected bits and u a spectator word, its reduced density matrix has entries

ρ(u,v) = Σₚ c(p,u) conjugate(c(p,v)),

where v is another spectator word and the sum is over the four selected bit pairs. For ZZ and CZ, the pair-dependent unit phases cancel in every entry; for CNOT the sum is simply reindexed. This also covers finite mixtures. All spectator correlations are preserved at the endpoint, not necessarily throughout the intermediate interactions. For pure inputs, the entanglement across the selected pair versus the remaining cells is preserved; correlations involving individual selected cells may change.

Each three-unit local block addresses at most eight onsite sites and eight existing matched edges in one cell. The sufficient added one-particle perturbation norm is 1/16 + 2π. The full-space radial interaction norm is bounded by |J|N(N−1)/2, including configurations outside the encoded subspace. A fixed J gives constant pulse count and gate duration, not constant total physical resources: the covering range may grow with register diameter and the radial profile is ideal and nonmonotone.

[Leakage, statistics and spectator information](docs/natural-selective-entangling-control-information-preservation.md) · [Quantitative resources and limitations](docs/natural-selective-entangling-control-resources.md)

#### 1.19.6. Why this result matters

[↑ Back to table of contents](#table-of-contents)

The result completes a major step from preparing quantum states to manipulating stored quantum information. A pair gate on an unknown, possibly entangled register must act on the entire logical space, not merely on one known input. The theorem supplies that capability for every distinct pair, on the same connected infinite graph, with finite physical control durations and exact all-time logical invariance. Together with theorem 18 it supplies arbitrary one-qubit gates and the two-qubit primitives used in standard universal gate sets. Direct all-to-all selection avoids logical routing in this ideal covering-range model. A separate common-clock composition theorem for arbitrary finite circuits, and a readout model, remain open.

Selective recoupling, Hadamard identities and abstract universality are established methods; see [Leung et al. (2000)](https://arxiv.org/abs/quant-ph/9904100), [Vandersypen and Chuang (2005)](https://doi.org/10.1103/RevModPhys.76.1037) and [Barenco et al. (1995)](https://doi.org/10.1103/PhysRevA.52.3457). The contribution is their specific exact realization using the recurrent compact cells and parity-dependent physical interaction, with the same schedule for every input and statistics. It is not a demonstration of a natural material interaction, error tolerance, optimality, scientific priority or hardware feasibility.

**Formal verification.** The 209-module library passed Lean/Mathlib checking without substantive proof holes; both the 96-statement research selection and the 41-statement compact Comparator passed with Lean default, NanoDa and con-ron. The compact Challenge satisfies the required line and byte limits. The theorem is consolidated on the author's authorization. Independent scientific assessment is still needed.

[Scientific context, scope and formal verification](docs/natural-selective-entangling-control-verification.md) · [Complete proof record and selected Lean declarations](docs/natural-selective-entangling-control.md) · [Independent verification package](palomar/natural-selective-entangling-control/)

#### 1.19.7. Visual summary of the nineteenth theorem

[↑ Back to table of contents](#table-of-contents)

![Certified remote cells and two-ring encoding](docs/figures/theorem-19-register.svg)

*Figure 1 — Schematic finite register on a fixed connected infinite graph. Each cell encodes one qubit using two disjoint compact ring modes. The positions are illustrative, not certified coordinates.*

![Global interactions and net selected pair](docs/figures/theorem-19-pair-selection.svg)

*Figure 2 — The global radial interval couples every occupied pair; the completed control sequence retains only the selected logical interaction, up to a global phase. Dashed logical links are not new physical graph edges.*

![Exact cancellation of selected, mixed and spectator terms](docs/figures/theorem-19-cancellation.svg)

*Figure 3 — The four toggled signs and nonnegative durations yield 4τ−2Q for the chosen pair, zero for mixed pairs and 2Q for spectator pairs. With Q = π/(2J), the complementary terms contribute only global phases.*

![Chronological radial and finite-duration local control blocks](docs/figures/theorem-19-schedule.svg)

*Figure 4 — Block order is chronological. Widths are schematic, not to scale; τ may be zero. Every local block consists of three unit-duration physical pulses; the radial interaction is off during each of them.*

![ZZ, CZ and directed CNOT gate constructions](docs/figures/theorem-19-gates.svg)

*Figure 5 — Phase corrections are fused with the final inversions. CNOT adds an initial Hadamard and fuses its final Hadamard with the last local block; no extra instantaneous operations are assumed.*

![All-time logical invariance and endpoint spectator preservation](docs/figures/theorem-19-preservation.svg)

*Figure 6 — The physical path stays in the encoded subspace at every time and preserves unique occupation. At the endpoint the entire spectator reduced density matrix is unchanged in the free interaction frame; intermediate spectator evolution need not be stationary.*

**Entanglement control at a glance**

**Operation and target: joint control of TWO selected qubits.** Select any two distinct qubits in the occupied register, whether initially separable or already entangled. The gate acts on both logical factors jointly (programmable ZZ, CZ or either directed CNOT), not merely on one member of a pair. It can change their mutual entanglement, while the remaining qubits receive identity relative to their free evolution at the endpoint. This is not yet a theorem of arbitrary two-qubit unitary synthesis.

| Property | Control established by this theorem |
| --- | --- |
| Degree of entanglement | **Any value for a suitable input, with pair selection.** On a balanced product of two A/B superpositions, the programmable ZZ angle φ gives concurrence C = abs(sin(2φ)), where abs denotes absolute value. Thus any value from zero to one is attainable on the selected pair. This is a consequence of the proved gate, not a guarantee of arbitrary concurrence from every fixed input. |
| Amplitudes and probabilities (α, β) | **Input-dependent, not fully programmable by a single gate.** ZZ and CZ preserve the four ring-basis probabilities; CNOT permutes them. Unlike local unitaries, these gates can change Schmidt probabilities. For example, CNOT maps (α\|0⟩ + β\|1⟩) ⊗ \|0⟩ to α\|00⟩ + β\|11⟩, up to free evolution and global phase, so arbitrary normalized α and β are possible if supplied in the input. Arbitrary output amplitudes from a fixed input are not established by this theorem alone. |
| Relative phases | **Partially free, selectively programmable.** ZZ supplies an arbitrary nonlocal phase angle on the chosen pair; CZ and CNOT are fixed logical gates. Arbitrary independent joint phases require additional control; combining these gates with the local unitaries of theorem 18 is a separate synthesis objective. |

These statements describe an independent pure two-qubit pair when using concurrence or Schmidt probabilities. The gate itself also applies to inputs correlated with spectators, for which the selected pair need not be pure. Spectator information is preserved at the endpoint in the free interaction frame; simultaneous independent programming of many different entangled pair states is not established by this theorem alone.

**Palomar registration.** The nineteenth result was registered on 10 December 2026 as [PALOMAR-2026-12-10-000050 (version 1)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-10-000050&version=1). The submitted executive summary and metadata are preserved verbatim. Registration does not establish independent human peer review, scientific novelty or experimental feasibility.

[↑ Back to table of contents](#table-of-contents) · [Complete proof record](docs/natural-selective-entangling-control.md)

## 7. References

[↑ Back to table of contents](#table-of-contents)

These references provide scientific and formalization context.

- M. Ö. Oktel. [Strictly localized states in the octagonal Ammann–Beenker quasicrystal](https://doi.org/10.1103/PhysRevB.104.014204). DOI: `10.1103/PhysRevB.104.014204`.
- M. Röntgen, C. V. Morfonios, P. Schmelcher. [Compact localized states and flat bands from local symmetry partitioning](https://doi.org/10.1103/PhysRevB.97.035161). DOI: `10.1103/PhysRevB.97.035161`.
- H. Koivusalo, J. Walton. [Cut and project sets with polytopal window II: Linear repetitivity](https://doi.org/10.1090/tran/8633). DOI: `10.1090/tran/8633`.
- James J. Walton. [A characterisation of linear repetitivity for cut and project sets with general polytopal windows](https://doi.org/10.1016/j.indag.2024.03.003). DOI: `10.1016/j.indag.2024.03.003`.
- F. P. M. Beenker. [Algebraic theory of non-periodic tilings of the plane by two simple building blocks: a square and a rhombus](https://pure.tue.nl/ws/files/4269555/253166.pdf).
- S. Albeverio, A. K. Motovilov. [Quantum speed limits for time evolution of a system subspace](https://arxiv.org/abs/2011.02778). arXiv:2011.02778.
- S. Albeverio, A. K. Motovilov. [Optimal bounds on the speed of subspace evolution](https://arxiv.org/abs/2111.05677). arXiv:2111.05677.
- H. M. Wiseman, J. A. Vaccaro. [Entanglement of indistinguishable particles shared between two parties](https://doi.org/10.1103/PhysRevLett.91.097902). DOI: `10.1103/PhysRevLett.91.097902`.
- W. K. Wootters. [Entanglement of Formation of an Arbitrary State of Two Qubits](https://doi.org/10.1103/PhysRevLett.80.2245). DOI: `10.1103/PhysRevLett.80.2245`.
- K. Barkan, H. Diamant, R. Lifshitz. [Stability of quasicrystals composed of soft isotropic particles](https://doi.org/10.1103/PhysRevB.83.172201).
- K. Barkan, M. Engel, R. Lifshitz. [Controlled Self-Assembly of Periodic and Aperiodic Cluster Crystals](https://doi.org/10.1103/PhysRevLett.113.098304).
- H. Levine et al. [Parallel Implementation of High-Fidelity Multiqubit Gates with Neutral Atoms](https://doi.org/10.1103/PhysRevLett.123.170503).
- S. J. Evered et al. [High-fidelity parallel entangling gates on a neutral-atom quantum computer](https://doi.org/10.1038/s41586-023-06481-y).
- A. Barenco et al. [Elementary gates for quantum computation](https://doi.org/10.1103/PhysRevA.52.3457).
- C. Altafini. [Controllability of quantum mechanical systems by root space decomposition of su(N)](https://arxiv.org/abs/quant-ph/0110147).
- M. Röntgen et al. [Quantum Network Transfer and Storage with Compact Localized States Induced by Local Symmetries](https://doi.org/10.1103/PhysRevLett.123.080504).
- [An Exact Approach to Elimination of Leakage in a Qubit Embedded in a Three-level System](https://doi.org/10.1038/s41598-019-47479-9).
- D. Leung, I. L. Chuang, F. Yamaguchi, Y. Yamamoto. [Efficient implementation of selective recoupling in heteronuclear spin systems using Hadamard matrices](https://arxiv.org/abs/quant-ph/9904100).
- D. Leung. [Simulation and reversal of n-qubit Hamiltonians using Hadamard matrices](https://arxiv.org/abs/quant-ph/0107041).
- L. M. K. Vandersypen, I. L. Chuang. [NMR techniques for quantum control and computation](https://doi.org/10.1103/RevModPhys.76.1037).
- [Mathlib4 — Lean mathematical library](https://github.com/leanprover-community/mathlib4).

[↑ Back to table of contents](#table-of-contents)
