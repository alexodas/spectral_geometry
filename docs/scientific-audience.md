<a id="scientific-audience-and-possible-relevance"></a>

## 3. Scientific audience and possible relevance

[↑ Back to table of contents](../README.md#table-of-contents)

The results concern one explicitly defined **infinite Ammann–Beenker graph**, with two distinct onsite models: the original confined Hamiltonian and the bounded plateau Hamiltonian (§2.4.112). The seventh registered result concerns their shared graph Laplacian, independently of the onsite potential (§2.4.113). The eighth registered result concerns the natural remote eigenstates of the unchanged canonical plateau, with exact local completeness and infinite global multiplicity (§§2.4.114–2.4.115); its 22 selected propositions passed independent comparison, and it is registered as [PALOMAR-2026-11-28-000052 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-28-000052&version=1). The [ninth registered result](natural-finite-preparation-palomar.md) selects exact spatial control and simultaneous leakage-free preparation on this same plateau; all 27 selected propositions passed independent comparison, and the result is registered as [PALOMAR-2026-11-28-000078 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-28-000078&version=1). The later gap-free leakage bound and exact saturation are Lean-verified (§§2.4.119–2.4.123); the [tenth candidate](natural-optimal-leakage-palomar.md) passed independent comparison of 31 selected propositions but is not yet registered. Their value is not that dark states, localized waves or single-edge perturbations are new ideas, but that several spectral statements have been proved for the complete infinite operator rather than inferred from a finite sample.

<a id="spectral-theory-audience"></a>

### 3.1. Spectral theory and discrete Schrödinger operators

[↑ Back to table of contents](../README.md#table-of-contents)

**Mathematicians studying spectral theory and discrete Schrödinger operators** may be interested in the exact two-dimensional crossing eigenspace, the certified real spectral gap, and the response to a rank-one edge change. The signed single-edge theorem (§2.4.97) identifies the two nearby simple eigenvalues, the direction of the moving level, a quadratic energy-error bound and a bound on the moving eigenvector's exterior component. For the different coordinated controls, §§2.4.107–2.4.110 identify the two exact plane energies and establish a quantitative separation from the complete exterior real spectrum under explicit sufficient control bounds.
<a id="quasicrystal-audience"></a>

### 3.2. Quasicrystals and compact localized states

[↑ Back to table of contents](../README.md#table-of-contents)

**Researchers on quasicrystals, compact localized states and flat bands** may find the contrast between two interventions useful. Changing the first-ring parameter shifts one compact mode's energy exactly while preserving both mode shapes. Changing the connecting edge instead protects the dark combination but gives the bright-derived state a controlled coupling to the rest of the infinite network. The original localized patterns themselves were known before this formalization. The coordinated matching (§§2.4.99–2.4.100) supplies a distinct bounded symmetric intervention that preserves the whole two-mode plane exactly.
<a id="wave-control-audience"></a>

### 3.3. Wave control and photonic lattices

[↑ Back to table of contents](../README.md#table-of-contents)

**Theorists working on wave control, photonic lattices or coupled-resonator networks** may find the temporary-edge results relevant as a mathematical starting point. The proved duration-independent leakage estimates require supplied norm-preserving, domain-preserving evolutions that intertwine their respective Hamiltonians. These conditional single-edge bounds do not establish a general physical propagator or the L6 preparation theorem. The distinct coordinated-control theorem (§2.4.105) constructs three unit-duration pulses preparing any normalized target from dark up to a common phase, with exact zero leakage throughout. The centered spectral theorem (§2.4.110) additionally guarantees static isolation for sufficiently weak ideal controls. The subsequent theorem (§2.4.111) establishes exact preparation with arbitrarily weak controls and a prescribed fraction of the certified baseline gap through longer pulses. This is a mathematical result for ideal coordination, not an experimental or noise-robustness claim.
<a id="spectral-defect-audience"></a>

### 3.4. Localized spectral defects

[↑ Back to table of contents](../README.md#table-of-contents)

**Researchers on localized spectral defects** may be interested in the bounded plateau theorem (§2.4.112): exact double eigenvalue and full real spectral gap at least 1/122 without relying on compact resolvent, plus a finite-rank comparison with a uniform reference bulk. The precise essential spectrum and positive collective spectral gaps remain open. Exact spatially selective control and simultaneous preparation for arbitrary finite certified disjoint families have since been proved on this plateau (§§2.4.116–2.4.118), without assuming individual spectral isolation or adding remote static wells. The bounded evolution results also give finite-time leakage and retention estimates, not long-time robustness. The sharp bound of §§2.4.119–2.4.123 uses only the effective escape coupling ε = ‖QPΠ‖, not a spectral gap: leakage is at most sin²(εt) for 0 ≤ εt ≤ π/2, with an exact nonlocal saturating exchange between arbitrarily separated equal-energy recurrent modes. This may interest researchers in subspace quantum speed limits and localization stability. General subspace speed limits have literature precedents; the specific infinite-graph realization and its formal certificates are the focus. The saturating exchange is not a nearest-neighbor perturbation, and retained subspace weight does not establish target fidelity or long-time robustness.
<a id="spectral-graph-audience"></a>

### 3.5. Spectral graph theory and aperiodic order

[↑ Back to table of contents](../README.md#table-of-contents)

**Researchers on spectral graph theory and aperiodic order** may be interested in the exact recurrence theorem (§2.4.113): for any finite N, one infinite graph contains N arbitrarily remote, mutually separated copies of the compact-mode pair, with disjoint complete candidate neighborhoods, exact eigenvalues 3/16 and 1/4, and 2N mutually orthogonal nonzero states. This connects explicit cut-and-project arithmetic to exact full-graph spectral cancellation. It does not establish global translation symmetry, a relative-density rate, or a degenerate and independently protected multi-pair system. The subsequent eighth registered result proves exact seventeen-site local completeness and infinite global multiplicity at both natural plateau energies; no single remote plane can have a positive residual gap against all states orthogonal to it. The compact modes and general repetitivity are known research topics; the precise formalized combination is the result to assess.
<a id="formalized-mathematics-audience"></a>

### 3.6. Formalized mathematics

[↑ Back to table of contents](../README.md#table-of-contents)

**Researchers in formalized mathematics** may be interested in how natural domains of unbounded operators, complete real eigenbases, explicit spectral gaps and quantitative perturbation estimates are handled in Lean 4 and Mathlib.

These are **plausible research audiences**, not evidence of originality, practical usefulness or scientific impact. Independent expert evaluation and comparison with the specialist literature are still needed.

