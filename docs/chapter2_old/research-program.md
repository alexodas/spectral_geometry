[↑ Back to table of contents](../../README.md#table-of-contents)

<details>
<summary>Contents of this document</summary>

- [2.1.1. The research question](#11-the-research-question)
- [2.1.2. First substantive milestone: finite-coordinate observation](#12-first-substantive-milestone-finite-coordinate-observation)
- [2.1.3. The operator and its geometric inputs](#13-the-operator-and-its-geometric-inputs)
- [2.1.4. Confinement, observation and local changes](#14-confinement-observation-and-local-changes)

</details>

## 2. Mathematical foundations and verified results

[↑ Back to table of contents](../../README.md#table-of-contents)

This chapter contains the mathematical definitions, established results and their precise scopes. Remaining research objectives are collected in [Chapter 5](../research-roadmap.md#5-research-roadmap-and-open-questions).

**Reading guide.** Sections 2.1–2.3 introduce the geometric model, canonical products and finite-dimensional operators. Section 2.4 develops the infinite-dimensional theory in three thematic stages, with the established theorem numbers retained for stable references:

| Mathematical stage | Sections | Content |
| --- | --- | --- |
| General foundations and analytic spectral theory | [2.4.1–2.4.67](infinite-spectral-theory.md) | Domains, interactions, resolvents, real spectral theory, variational estimates and canonical products. |
| Concrete confined Ammann–Beenker model | [2.4.68–2.4.79](ammann-beenker-geometry.md), [2.4.80–2.4.98](single-edge-control.md), [2.4.99–2.4.111](coordinated-quantum-control.md) | Graph geometry, compact crossing, single-edge splitting, exact coordinated preparation and spectral protection. |
| Bounded plateau and recurrent remote states | [2.4.112](plateau-spectral-isolation.md), [2.4.113](compact-patch-recurrence.md), [2.4.114–2.4.123](natural-plateau-architecture.md) | Bounded spectral isolation, recurrence, local completeness, global multiplicity, exact spatial control, finite-time stability and optimal gap-free leakage. |

The [historical chapter index](README.md#historical-chapter-index) subdivides these stages by topic. For the current research target, see [Work in progress](../work-in-progress.md#2-work-in-progress). The ten independent statement selections and their Palomar status are organized separately in [§4.3](../building-and-verification.md#43-palomar-and-independent-statement-verification). Historical verification notes in Chapter 2 retain their original context; they are not additional registered results.

<a id="1-research-program-and-geometric-model"></a>

<a id="2-research-program-and-geometric-model"></a>

## 2.1. Geometric model and mathematical foundations

<a id="11-the-research-question"></a>

<a id="21-the-research-question"></a>

### 2.1.1. The research question

[↑ Back to table of contents](../../README.md#table-of-contents)

How can a local change in an infinite geometric system be detected in an
analytic function whose zeros record its spectrum? Which finite sets of sites
observe low-energy modes, how do perturbations on those sites move the
corresponding levels, and with what error can finite patches certify that
response?

The program studies these questions for an operator with a confining onsite
potential, bounded local interactions and controlled perturbations. It then
transports the spectral information to a normalized canonical product on a
fixed complex line. The concrete application uses the centered octagonal
cut-and-project vertex graph (§§2.4.68–2.4.79). The complementary localized-mode program establishes exact spectral splitting and coordinated control for the confined model (§§2.4.80–2.4.111), isolation for a bounded plateau model (§2.4.112), and arbitrary finite disjoint replication of compact Laplacian eigenstates on the same graph (§2.4.113). The subsequent natural plateau results (§§2.4.114–2.4.118) establish exact local completeness, infinite multiplicity and the obstruction to individual spectral isolation, spatially selective ideal preparation for arbitrary finite disjoint families, and full bounded evolution with finite-time leakage bounds. The subsequent sharp gap-free leakage theorem (§§2.4.119–2.4.123) bounds leakage by sin²(εt) for 0 ≤ εt ≤ π/2, with ε = ‖QPΠ‖, and proves exact saturation by a bounded real symmetric static nonlocal exchange between arbitrarily separated equal-energy replicas. Its tenth candidate passed independent comparison of all 31 selected propositions; registry review and registration remain outstanding. Collective spectral gaps, arbitrarily weak remote controls, stronger bounds for restricted local perturbations and long-time robustness remain open; the verified architecture is a direct sum, not a tensor product. The spectral proofs use its
verified vertex and edge geometry. Polygonal tiling coverage and aperiodicity
remain open (§5.5).

The concrete Ammann–Beenker results may interest researchers in
spectral theory, localization on quasiperiodic networks, wave control and
formal verification. The [scientific audience and possible relevance](../scientific-audience.md#3-scientific-audience-and-possible-relevance)
section explains what each community might find useful and which
conclusions are not yet established. The broader analytic-product part
of the program may also interest specialists in entire functions
associated with operator spectra.

<a id="12-first-substantive-milestone-finite-coordinate-observation"></a>

<a id="22-first-substantive-milestone-finite-coordinate-observation"></a>

### 2.1.2. First substantive milestone: finite-coordinate observation

[↑ Back to table of contents](../../README.md#table-of-contents)

Let
```math
H=M_V+B,\qquad
D(V)=\{\psi\in\ell^2(T):V\psi\in\ell^2(T)\},
\qquad
F_R=\{t\in T:V(t)\le R\}.
```

Here the real Hilbert space of sites may be infinite, the potential may be
unbounded, and the full correction $B$ is bounded. Under the precise
properness and resolvent hypotheses in §2.4.40, the proved theorem gives
```math
\lambda<R-\|B\|,\qquad \lambda\ne a
\quad\Longrightarrow\quad
\dim E_\lambda(H)\le \#F_R.
```

Its central construction is an injective linear restriction map
```math
E_\lambda(H)\longrightarrow\mathbb R^{F_R},
\qquad \psi\longmapsto\psi|_{F_R}.
```

Thus two vectors in the same fixed-eigenvalue eigenspace that agree on $F_R$
agree everywhere. The result observes the entire eigenspace, not merely one
chosen eigenvector. It concerns geometric multiplicity and does not require
the bounded correction to be symmetric.

The foundational Lean declaration is
[SpectralGeometry.infiniteLocalMatching_full_eigenspace_finrank_le_lowEnergyTiles](../../SpectralGeometry/InfiniteLocalFullLowEnergyCounting.lean).
It assumes finite onsite sublevel sets, a real shift $a$ with
$V(t)-a\ge1$, the onsite resolvent $R_a^{\mathrm{on}}=(M_V-aI)^{-1}$,
the bound $\|B R_a^{\mathrm{on}}\|<1$, and the displayed restrictions on
$\lambda$. Its eigenspace is represented through the equivalent eigenspace
of the full compact shifted inverse; the source development connects that
representation to natural-domain eigenvectors.

The proof uses a quadratic-form obstruction: a vector vanishing on all sites
with $V(t)<R$ has energy at least $(R-\|B\|)\|\psi\|^2$. This is
incompatible with a nonzero eigenvector below that threshold. Applied to the
kernel of restriction, the obstruction gives injectivity and the dimension
bound.

**Role in the research program.** The theorem identifies a finite observation
sector for each sufficiently low eigenspace. Under the additional symmetry
and lower-bound assumptions, §§2.4.41–2.4.43 now prove quantitative observation of
the whole low-energy spectral subspace and a total count with multiplicities.
The variational bridge of §§2.4.44–2.4.46 turns that form inequality into
$\kappa\tau\le\lambda_n(H+\tau P_{F_R})-\lambda_n(H)\le\tau$
for the levels and parameter interval specified in [§2.4.46](infinite-spectral-theory.md#2446-ordered-onsite-comparison-and-finite-sector-response) and [§2.4.47](infinite-spectral-theory.md#2447-existence-and-operator-hypotheses-along-the-perturbation), including repeated
levels. Section 2.4.48 transfers onsite summability to the positive full spectrum
and preserves it along this intervention. Section 2.4.49 now turns the exact
full spectral enumeration into an entire product whose zeros have precisely
the geometric eigenspace multiplicities. Sections 2.4.50–2.4.52 now transfer this response to the actual indexed zeros of
the two entire full spectral products, with fixed affine data and the correct
operator-specific geometric orders. Sections 2.4.53–2.4.56 now certify the total
zero multiplicity in a separated window under a small symmetric bounded
operator error. They derive all-index error bounds and use finite neighboring
level checks at the window boundaries. Sections 2.4.57–2.4.59 construct the onsite
ordering from properness and prove a stronger positive-interaction family:
the gap remains $v_0>0$, and the response coefficient becomes
$(R-E)/(R-v_0)$, with no interaction-norm penalty. Sections 2.4.60–2.4.62 add a
different kind of certificate: scalar approximation near a zero of order
$m$ preserves at least one nearby zero and bounds every zero in the certified
disk at the scale $\varepsilon^{1/m}$. The full product's geometric
multiplicities supply $m$, and inverse-square tails supply explicit product
truncation errors. Sections 2.4.63–2.4.65 now prove the disk argument principle
and Rouché's theorem, upgrading the local certificate to exactly $m$ zeros
counted with multiplicity under $\varepsilon<C\rho^m$. The approximant may
split a multiple zero. The conserved count is the original operator's
geometric multiplicity. Sections 2.4.66–2.4.67 now turn this into a numerical
worked certificate for onsite multiplication by $n+1$: radius $1/4$,
cofactor lower bound $1/5$, and a sufficient finite-product cutoff $16384$,
including a nonzero additional approximation-error budget. The same
quantitative tail estimates apply to its full spectrum with a symmetric
nonnegative bounded interaction, while the explicit cofactor and radius
are proved for the onsite model. Sections 2.4.68–2.4.70 now construct the
octagonal cut-and-project vertex graph and prove a concrete response for
its first nine ordered levels. Sections 2.4.71–2.4.72 use the geometric counting
and summability estimates to prove how the corresponding product zeros move.
For $0\le\tau\le4$, every level of $H$ and $H_\tau$ is at least one.
In either product, the order of a zero equals the geometric multiplicity of
the corresponding eigenvalue for that product's operator.

The concrete full-product response of §2.4.72 uses these source results under
its verified geometric hypotheses. They do not provide a numerical reconstruction
algorithm or independent control of several zeros. The relative
determinant identity in §5.6 is a separate proof obligation; it does not follow
from this theorem alone.

This is the first substantive observation milestone of the program, supported by
the operator-theoretic results catalogued in §§2.3–2.4. Its position in the program
does not assert mathematical priority, a new proof technique or an independent
research-interest assessment. The proof mechanism is a standard
quadratic-form and restriction argument. The first registered Palomar
result is documented in §2.4.78; the historical unsubmitted generator-response proposal is described in §2.4.92. The active tenth candidate and its provenance are documented in [the selected statements](../natural-optimal-leakage-palomar.md) and [formalization.yaml](../../formalization.yaml); independent scientific assessment remains open (§5.9).

<a id="13-the-operator-and-its-geometric-inputs"></a>

<a id="23-the-operator-and-its-geometric-inputs"></a>

### 2.1.3. The operator and its geometric inputs

[↑ Back to table of contents](../../README.md#table-of-contents)

The proposed geometric family is
```math
H_\varepsilon=M_V+L_w+\varepsilon P,
```
with action, whenever the geometric interaction is defined,
```math
(H_\varepsilon\psi)(t)
=V(t)\psi(t)
+\sum_{u\ne t}w(t,u)\bigl(\psi(t)-\psi(u)\bigr)
+\varepsilon(P\psi)(t).
```

The potential $V(t)$ assigns an onsite energy. The weights describe
interactions between sites, and $P$ is a bounded controlled perturbation.
For symmetric nonnegative weights, the interaction is a graph Laplacian.
The amplitude $\psi(t)$ belongs to a state of the entire system; it is not
a prescribed eigenfunction or an intrinsic energy of an individual tile.

The Lean type named Tile is an abstract site type. In a concrete application
its elements may be tiles or vertices of a tiling; that choice must be stated.
The Ammann–Beenker application in §5.5 uses vertices. Geometric rules determine
the potential and the couplings before the spectrum is studied.

For a finite patch the construction has matrix form
```math
H_\varepsilon
=\operatorname{diag}\!\left(V_i+\sum_jw_{ij}\right)-W+\varepsilon P.
```
For infinitely many sites it acts on the natural multiplication domain
$D(V)$, with bounded corrections added on that same domain.

The formalized infinite local interaction uses finitely many matching colors:
each involutive permutation $\sigma_i$ pairs a site with at most one neighbor
of color $i$, with a constant weight for that color. Under
$0\le w_i\le W$,
```math
L_w=\sum_{i=1}^{D}w_i(I-U_{\sigma_i}),
\qquad \|L_w\|\le2DW.
```
A named tiling must be represented by such matchings, or the framework must
first be extended with a proved alternative. The existing modules do not
already establish a representation theorem for every bounded-degree graph.

<a id="14-confinement-observation-and-local-changes"></a>

<a id="24-confinement-observation-and-local-changes"></a>

### 2.1.4. Confinement, observation and local changes

[↑ Back to table of contents](../../README.md#table-of-contents)

Finite onsite sublevel sets are a genuine growth assumption. On a
finite-local-complexity tiling, a potential determined only by a finite set of
local tile types takes finitely many values and cannot by itself supply that
assumption on infinitely many sites. On the octagonal graph, the chosen
potential is $V(v)=1+|p(v)|^2$, where $p(v)$ is the physical position.
Each bounded disk contains finitely many vertices, so the onsite sublevels
are finite (§§2.4.68, 2.4.70).

Raising the onsite energies by $\tau$ on $F_R$ gives the operator
```math
H_\tau=H+\tau P_{F_R},\qquad \tau\ge0.
```
On the octagonal graph, $F_5=\{v:|p(v)|\le2\}$ is the radius-two sector.
For this intervention, §2.4.72 compares the zeros of the full spectral products
of $H$ and $H_\tau$ using a common center, direction and normalization.
Perturbing just the eight neighbors of the origin produces the crossing of
§2.4.78, with the conservative real spectral isolation proved in §2.4.79.
Changing the weight of the edge specified in §2.4.75 leaves the sum of
the two compact modes at the crossing energy.

For a more general local change, the relative-product program in §5.6
requires a proof that the operator difference has the form $\iota_S K\iota_S^*$
on a finite set $S$. A change of site sets also requires identifying the two
Hilbert spaces.

