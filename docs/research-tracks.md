### 5.1. Track A — Spectral geometry and analytic zeros

[↑ Back to table of contents](../README.md#table-of-contents) · [Chapter 5](research-roadmap.md#5-research-roadmap-and-open-questions)

**Status: paused.** This is the original analytic program. How do local changes affect the full spectrum of the infinite confined operator and zeros of its canonical products? The program uses [C1](research-roadmap.md#c1--complex-operator-foundation) and [C2](research-roadmap.md#c2--conditional-geometric-refinements) when needed, but does not depend on quantum-control results from Track B.

#### A1 — Complex resolvent and Green-matrix interface

**Depends on C1.** Construct the complex interface on the original confined natural domain; the real spectral foundations are already established.

- [ ] Construct the complex shifted inverse on that natural domain.
- [ ] Prove the resolvent identities, analyticity and compression facts
  needed to define $G_S(z)$. The real completeness theorem is not by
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
