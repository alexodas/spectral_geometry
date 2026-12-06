### 5.1. Track A — Spectral geometry and analytic zeros

[↑ Back to table of contents](../README.md#table-of-contents) · [Chapter 5](research-roadmap.md#5-research-roadmap-and-open-questions)

**Status: paused.** This is the original analytic program. How do local changes affect the full spectrum of the infinite confined operator and zeros of its canonical products? The program uses [C1](research-roadmap.md#c1--complex-operator-foundation) and [C2](research-roadmap.md#c2--conditional-geometric-refinements) when needed, but does not depend on quantum-control results from Track B.

#### A1 — Complex resolvent and Green-matrix interface

**Depends on C1.** Construct the complex interface on the original confined natural domain; the real spectral foundations are already established. Let V be the admitted vertex set, and let ℋ = ℓ²(V; ℂ) be the Hilbert space of complex square-summable vertex states. Write H for the intended complex confined Hamiltonian on its natural domain, z for a complex spectral parameter, and I for the identity on ℋ. For a finite set S of vertices, let ιₛ insert a vector in ℂˢ into ℋ by extending it by zero outside S; its Hilbert-space adjoint ιₛ* restricts a state to S. The intended Green matrix Gₛ(z) is the compression of the shifted inverse (H − z I)⁻¹ to these coordinates, defined when z belongs to the resolvent set of H (the set where that inverse exists as a bounded operator on ℋ). The complex construction remains a research objective.

- [ ] Construct the complex shifted inverse on that natural domain.
- [ ] Prove the resolvent identities, analyticity and compression facts
  needed to define Gₛ(z). The real completeness theorem is not by
  itself this complex-resolvent interface.

#### A2 — Quantitative spectral-product and zero certificates

The full products and zero-counting results are documented in the [canonical module catalogue](building-and-verification.md#41-canonical-lean-module-catalogue). Only the following refinements remain.

- [ ] Derive numerical cofactor and isolation-radius certificates for
  this interacting geometric product. The linear onsite constants cannot
  be transferred unchanged to it.
- [ ] Extend counting to noncircular contours if an application needs
  them. Finite-patch error certificates remain
  the separate task of A4.
- [ ] Apply the cofactor and isolation-radius refinements above to a specified geometric spectral level or cluster. Account for multiplicity; do not assume simple spectrum. For the confined crossing, the conservative isolation radius 1/128 is already certified; reuse it if that is the selected level rather than re-proving isolation. The remaining task there is the numerical nonzero cofactor lower certificate and its combination with a quantitative spectral-tail bound to certify a finite-product cutoff and exact disk zero count. The constants of the worked linear onsite example do not automatically apply here.

#### A3 — Local geometric defects and relative spectral products

The relative determinant and its geometric application remain open. The target uses A1 and C1.

Use the complex vertex Hilbert space ℋ and finite-coordinate insertion ιₛ from A1. Suppose the self-adjoint confined Hamiltonians H and H′, acting on the same natural domain in ℋ, are related by

H′ = H + ιₛ K ιₛ*,

where K is a Hermitian matrix acting on the finite-dimensional coordinate space ℂˢ (real symmetric in the real model), and ιₛ* is the adjoint of insertion, namely restriction to S. Assume that both operators have spectra bounded below by a strictly positive number, compact resolvent and inverse-square-summable ordered eigenvalues counted with multiplicity.

After constructing the necessary complex resolvent interface, define the finite Green matrix for every complex parameter z in the resolvent set of H:

Gₛ(z) = ιₛ* (H − z I)⁻¹ ιₛ.

Here I denotes the identity on ℋ, and the inverse is the bounded resolvent mapping into the natural domain of H. Define the perturbation determinant on the same set by

Δₛ(z) = det(I + K Gₛ(z)),

where I now denotes the identity on ℂˢ and det is the ordinary finite-dimensional determinant.

For either operator T = H or T = H′, write Eₙ(T) for its positive ordered eigenvalues, indexed by nonnegative integers n and repeated according to multiplicity. Inverse-square summability means that the sum of 1 / Eₙ(T)² over all n is finite. Define its normalized paired canonical spectral product by

F(T; z) = ∏ (1 − z² / Eₙ(T)²),

where the product runs over all n and z is the complex spectral coordinate before any affine change of variables. This is the existing canonical-product convention with center zero and direction one, so F(T; 0) = 1.

The proposed identity to establish is

F(H′; z) / F(H; z) = [Δₛ(z) Δₛ(−z)] / Δₛ(0)².

The initial common domain consists of those complex z for which both z and −z lie in the resolvent set of H and F(H; z) is nonzero. The proof must justify Δₛ(0) ≠ 0 and the meromorphic interpretation accounting for common zeros, poles and multiplicities. **This identity is a research target, not a theorem currently verified in this repository.**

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
- [ ] Construct the complex Green matrix using the interface of A1.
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

#### A4 — Certified finite-patch approximation and zero response

The objective is a certified approximation to the infinite operator, not merely a finite numerical spectrum. Uses A1–A3 as applicable.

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
  exponent 1 / m, where m is the multiplicity of the reference zero, and exact counts with multiplicities on disks under a
  strict scalar boundary error. A finite-patch application must still
  construct that error certificate and its boundary margins. Counts on
  noncircular contours and the required finite-patch error bounds remain
  open.
- [ ] Make the resulting error bounds small relative to the spectral
  scale of the proposed application. In statistical comparisons, fix the
  unfolding independently and control its amplification of spectral error.
- [ ] Produce a worked finite certificate for the concrete geometric
  application, separating proved error bounds from numerical evidence.

#### A5 — Zero statistics and symmetry classes

**Exploratory.** These questions are independent of the established exact zero locations.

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
Treat convergence of pair correlations, convergence of all local correlations and evidence from finite spectra as different claims. This is a methodological boundary, not a separate theorem to prove. None follows from the prescribed line or from the relative-product identity.

#### A6 — Structural zero constraints

**Exploratory.**

- [ ] Define an analytically meaningful object from an independently
  specified geometric construction without encoding a desired zero line
  in its factors or an affine coordinate. Investigate whether a proved
  structural mechanism then forces its zeros onto a line.

[↑ Back to table of contents](../README.md#table-of-contents)
