# Theorem 19 — Scientific context and formal verification

[↑ Back to theorem 19](../README.md#119-exact-programmable-all-to-all-two-qubit-entangling-control-in-arbitrarily-large-finite-quantum-registers-without-leakage-on-an-infinite-ammannbeenker-graph) · [Proof record](natural-selective-entangling-control.md) · [Table of contents](../README.md#table-of-contents)

## Scientific context and internal audit

## Scientific audit conclusion

 The scope is a family of ideal, explicitly switchable bounded Hamiltonians on the fixed centered graph, not an arbitrary Ammann–Beenker realization or a laboratory implementation. The radial decoder is a deliberately structured nonmonotone interaction; the theorem does not show that a natural material supplies it. The finite register is occupied before the gate, not a simultaneous limit of infinitely many particles. At fixed J the pulse count is independent of N, but the radial range, resolution requirements and full-space norm are not asserted to be uniformly bounded as N grows. The two principal statements quantify schedules before all input coefficients and statistics. The pure-state Schmidt consequence is explanatory, whereas the density entry and finite linear-combination identities are explicit Lean theorems. The model-specific conjunction is a substantive extension of the earlier pair and single-cell results; no independent priority or significance assessment has been completed.



Selective recoupling and refocusing of diagonal spin interactions are established ideas. See [Leung, Chuang, Yamaguchi and Yamamoto (2000)](https://arxiv.org/abs/quant-ph/9904100), [Leung (2002)](https://arxiv.org/abs/quant-ph/0107041), [Vandersypen and Chuang (2005)](https://doi.org/10.1103/RevModPhys.76.1037) and [Barenco et al. (1995)](https://doi.org/10.1103/PhysRevA.52.3457). Compact localized states in related network and quasicrystal models are also established, for example [Oktel (2021)](https://doi.org/10.1103/PhysRevB.104.014204) and [Röntgen et al. (2019)](https://doi.org/10.1103/PhysRevLett.123.080504). The scientific question is the exact full-space realization of selectable two-qubit operations using the particular graph, its recurring compact modes and its radial parity decoder, not a claim that these general methods are new.

## Formal verification

The full 209-module substantive Lean/Mathlib library passed kernel checking and the proof-hole audit. The original 96-statement research Challenge and the compact 41-statement Challenge passed independent Comparator using Lean default, NanoDa and con-ron. The latter is Mathlib-only, has 959 lines and 64,053 UTF-8 bytes, and retains the unified all-to-all statements and the necessary concrete model definitions. Its selected statements include the full-space radial norm estimate, uniform local resources and finite spectator mixtures. The [candidate package README](../palomar/natural-selective-entangling-control/README.md#selected-statements) lists every selected declaration and its interpretation. The [canonical proof module](../SpectralGeometry/AmmannBeenkerFiniteRegisterRadial.lean) contains the substantive proofs. The [verification chapter](building-and-verification.md#4319-exact-programmable-all-to-all-two-qubit-entangling-control) records the two verified snapshots and reproducible commands.

The result is consolidated at the author's request. Palomar submission and registration are separate; neither is claimed. Independent expert scientific assessment remains open. See [the roadmap](multi-qubit-roadmap.md#b13--geometric-pairing-and-selective-coupling) for fixed-range, robustness and geometry questions. Arbitrary finite-circuit composition remains prospective and no new research target has been designated.

[↑ Back to theorem 19](../README.md#119-exact-programmable-all-to-all-two-qubit-entangling-control-in-arbitrarily-large-finite-quantum-registers-without-leakage-on-an-infinite-ammannbeenker-graph) · [Proof record](natural-selective-entangling-control.md) · [Table of contents](../README.md#table-of-contents)
