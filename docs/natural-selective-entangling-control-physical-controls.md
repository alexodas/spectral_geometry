# Theorem 19 — Finite-duration physical controls and chronological paths

[↑ Back to theorem 19](../README.md#119-exact-programmable-all-to-all-two-qubit-entangling-control-in-arbitrarily-large-finite-quantum-registers-without-leakage-on-an-infinite-ammannbeenker-graph) · [Proof record](natural-selective-entangling-control.md) · [Table of contents](../README.md#table-of-contents)

## Local control blocks and the common clock

Let F(s) be the established one-cell free matrix at elapsed time s. For an intended interaction-picture local gate U, request the unitary F(s) U F(s)† from theorem 18. The intertwining identity

(F(s) U F(s)†) F(s) = F(s) U

restores the common free clock. The local gate lasts three time units and advances this clock by three. Radial blocks commute with the free propagator on the logical basis, and advance the same clock by their own duration. In the dark/bright coefficient basis, the logical ring inversion is the diagonal matrix diag(1,−1); the change between these bases is proved using the actual ring states. The bounded pulse parameters are chosen before the input coefficients and work in all three statistics. Each of the four physical local maps contributes a single unit scalar; multiplying these by the radial scalar gives the input-independent overall phase.

The eight-block chronological path uses the physical radial Hamiltonian on radial segments and the three established local Hamiltonians on each local segment, never both at once. The endpoint is the actual composition of the full-space propagators. The initial identity, endpoint identity, continuity at all switches (also for zero radial durations), Schrödinger derivative away from the 15 potential switch times, exchange equivariance, logical-plane and norm preservation, and unique occupation are formalized. These claims hold for every input in the appropriate encoded space; the differential equation itself holds on the full physical space. Total duration is 12 + π/J.

Formal anchors: `finiteRegisterEchoClockMatrix_unitary`, `finiteRegisterEchoClockMatrix_intertwine`, `naturalFiniteEchoClockFlip_block`, `finiteRegisterEchoSequence`, `naturalFiniteEcho_programmableEndpoint`, `finiteRegisterEchoProgramPath`, `finiteRegisterEchoProgramHamiltonian`, `finiteRegisterEchoProgramSwitches`, and `finiteRegisterEchoProgramPath_initial`, `finiteRegisterEchoProgramPath_final`, `finiteRegisterEchoProgramPath_continuous`, `finiteRegisterEchoProgramPath_deriv`, `finiteRegisterEchoProgramPath_exchange`, `finiteRegisterEchoProgramPath_mem_norm`, `finiteRegisterEchoProgramPath_exchange_mem_norm`, `finiteRegisterEchoProgramPath_occupation` and `finiteRegisterEchoProgramPath_exchange_occupation`.

To specify the local physical Hamiltonians, let h₀ be the unchanged bounded one-particle Hamiltonian, and let δ and η be the signed onsite and matched-edge strengths on one addressed cell. In each block the three successive unit-duration settings are (δ,η) = (1/16,p), (1/16−2θ,0), (1/16,q), with p,θ,q real. The other cells have both strengths zero. The many-particle Hamiltonian is the sum of these controlled one-particle operators in each coordinate, with the radial interaction switched off. The local parameters obey the bounds in the [resource record](natural-selective-entangling-control-resources.md). Theorem 18 supplies these finite-time unitaries, not ideal instantaneous sign flips.

## Actual chronological path

For an input physical vector g, define the state recursively from each segment endpoint. If a segment starts at absolute time s and uses bounded self-adjoint Hamiltonian Hₛ, its state at time t in that segment is exp(−i(t−s)Hₛ) applied to the preceding endpoint; i denotes the imaginary unit. Each three-unit local block itself consists of three such segments. The full path G(t)g is obtained by concatenation, including radial intervals of length zero. The start of the next segment equals the end of the preceding one because exp(0) is identity. Away from the finite switch list, the actual Schrödinger derivative is

d(G(t)g)/dt = −i H(t) G(t)g,

where H(t) is the corresponding physical full-space Hamiltonian. At the switches the theorem asserts continuity, not differentiability of a discontinuously changed Hamiltonian.

The ZZ and CZ schedules have four radial intervals and twelve unit local intervals, with at most fifteen interior switching times. The CNOT schedule prepends one three-interval local block and has at most eighteen interior switching times. Repeated times caused by zero durations are permitted. These concrete paths, Hamiltonians and switch lists enter the formal certificates, rather than abstract witnesses of an unspecified evolution.

The reusable control path has the same structure as the ZZ path, with general local block data; CNOT uses the time-shifted suffix. Formal anchors: `finiteRegisterEchoControlProgramPath_certificate`, `finiteRegisterEchoCNOTProgramPath_certificate`, `finiteRegisterEchoProgramPath_certificate`, and the corresponding `finiteRegisterEchoControlProgramHamiltonian` and `finiteRegisterEchoCNOTProgramHamiltonian`. See [the full Lean module](../SpectralGeometry/AmmannBeenkerFiniteRegisterRadial.lean).

[↑ Back to theorem 19](../README.md#119-exact-programmable-all-to-all-two-qubit-entangling-control-in-arbitrarily-large-finite-quantum-registers-without-leakage-on-an-infinite-ammannbeenker-graph) · [Proof record](natural-selective-entangling-control.md) · [Table of contents](../README.md#table-of-contents)
