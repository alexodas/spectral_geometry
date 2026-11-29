[↑ Back to table of contents](../README.md#table-of-contents) · [Detailed scientific results](chapter2_old/natural-plateau-architecture.md#24119-orthogonal-projection-and-family-stability)

<a id="tenth-palomar-candidate--optimal-gap-free-leakage-and-exact-saturation"></a>

<a id="24126-sharp-gap-free-leakage-and-exact-saturation-tenth-palomar-candidate"></a>

<a id="24126-sharp-gap-free-leakage-and-exact-saturation"></a>

# 4.3.10. Sharp gap-free leakage and exact saturation

How fast can a perturbation destroy the localization of a quantum state on an infinite Ammann–Beenker graph? Can that speed actually be reached? For the class of perturbations studied here, both questions now have exact answers.

We use the same bounded Hamiltonian as in the sixth, eighth and ninth registered results. Select any finite family of certified, separated recurrent cells on the unchanged plateau. Each cell has two compact localized modes. Together they define a subspace of the full infinite state space. Start with a normalized state entirely in that subspace. The ideal Hamiltonian may change between successive control intervals, but it preserves the selected subspace on each interval.

Now add a fixed bounded real symmetric perturbation P. It acts on both real and imaginary components of the quantum state. Write Π for the orthogonal projection onto the selected subspace and Q = I − Π for the projection onto its complement. The leakage weight L(t) is the probability outside the selected subspace at elapsed time t; the retained weight is 1 − L(t). Leakage can include other wave patterns inside the same cells. It need not mean spatial escape from their vertices.

Only the part QPΠ of the perturbation couples the selected subspace to its complement. Its operator norm ε = ‖QPΠ‖ is the effective coupling strength, which is no larger than ‖P‖. By constructing the actual full-space evolution and controlling its leakage derivative on every control interval, the proof establishes

    L(t) ≤ sin²(εt),    retained weight ≥ cos²(εt),    when 0 ≤ εt ≤ π/2.

These bounds hold throughout the finite protocol, including switching times. At every elapsed time in that protocol, leakage is at most min(1, ε²t²). If ε is zero, no leakage occurs, even if the perturbation changes the state within the selected subspace. No positive spectral gap is needed.

The final part establishes exact attainability on the infinite graph itself. For any certified remote cell, recurrence supplies another cell beyond any prescribed separation, with disjoint complete candidate neighborhoods. Choose their normalized first-ring modes a and b, which have exactly the same energy C + 3/16, where C = 4 + 2√2. Select only the first cell's two-state subspace. A static symmetric exchange of strength ε > 0 maps a to εb and b to εa, vanishing on their common orthogonal complement. It has rank two, and both its full operator norm and its effective leakage coupling equal ε.

Starting from a, the actual infinite-space evolution under this exchange and the original Hamiltonian has escaped weight exactly sin²(εt) and retained weight exactly cos²(εt) for every t ≥ 0. At π/(2ε), the state is entirely in b, up to a phase. Thus no smaller universal leakage bound is possible on the stated first-quarter-period interval, and complete escape cannot occur sooner at the same effective coupling strength.

The exchange is nonlocal: it directly couples distant modes, rather than representing a nearest-neighbor bond defect. The theorem concerns subspace leakage, not fidelity to a particular target, arbitrary complex self-adjoint perturbations or experimental feasibility. General subspace speed limits have precedents in the literature; the contribution studied here is their exact realization and formal certification on this particular infinite graph.

All 156 substantive Lean modules have passed Lean/Mathlib checking. All 31 selected propositions have passed independent Comparator checking with the Lean default, NanoDa and con-ron kernels. Palomar registry review and registration, independent human peer review and assessment of scientific novelty are not claimed. Sections 2.4.119–2.4.123 of the mathematical foundations chapter give the precise hypotheses, proofs and literature context.

## Selected statements

The independent selection contains 31 propositions. All model and trajectory definitions in Challenge are concrete; only theorem proofs are omitted. The Challenge has 815 lines and 37,470 UTF-8 bytes, within the hard limits but above the preferred review surface. All 31 selected propositions passed independent comparison using the Lean default, NanoDa and con-ron kernels.

| Lean declaration | Substantive module | Mathematical meaning |
| --- | --- | --- |
| `admitted_zero` | [AmmannBeenkerCutProject](../SpectralGeometry/AmmannBeenkerCutProject.lean) | The origin is admitted by the explicit octagonal acceptance window. |
| `finite_norm_sublevel` | [AmmannBeenkerCutProject](../SpectralGeometry/AmmannBeenkerCutProject.lean) | Every bounded physical-radius region contains only finitely many admitted vertices, so the central sector is finite. |
| `mate_involutive` | [AmmannBeenkerGraph](../SpectralGeometry/AmmannBeenkerGraph.lean) | Each signed parity matching is an involution, defining the concrete weighted graph Laplacian. |
| `canonicalPlateauHeight_ge_five` | [AmmannBeenkerPlateauOperator](../SpectralGeometry/AmmannBeenkerPlateauOperator.lean) | The canonical plateau height is at least five, in particular positive. |
| `plateauPotential_normalized_norm_le` | [AmmannBeenkerPlateauOperator](../SpectralGeometry/AmmannBeenkerPlateauOperator.lean) | For any height at least one, the normalized clipped onsite potential has absolute value at most one, giving a bounded onsite operator. |
| `centralLift_admitted` | [AmmannBeenkerCentralPatch](../SpectralGeometry/AmmannBeenkerCentralPatch.lean) | All seventeen specified central lattice lifts are admitted vertices. |
| `centralPatch_card` | [AmmannBeenkerCentralPatch](../SpectralGeometry/AmmannBeenkerCentralPatch.lean) | The original central patch contains exactly seventeen distinct vertices. |
| `translatedCompactA_eigenvector` | [AmmannBeenkerTranslatedModes](../SpectralGeometry/AmmannBeenkerTranslatedModes.lean) | In every exactly recurrent translate, the first-ring compact wave satisfies the full graph Laplacian eigenvector equation at 3/16. |
| `translatedCompactB_eigenvector` | [AmmannBeenkerTranslatedModes](../SpectralGeometry/AmmannBeenkerTranslatedModes.lean) | In every exactly recurrent translate, the second-ring compact wave satisfies the full graph Laplacian eigenvector equation at 1/4. |
| `canonicalPlateau_eq_bulk_of_exterior_support` | [AmmannBeenkerNaturalPlateauPairs](../SpectralGeometry/AmmannBeenkerNaturalPlateauPairs.lean) | For any state vanishing on the central sector, the canonical plateau operator agrees with the uniform bulk operator. |
| `naturalPlateauPair_eigenvectors` | [AmmannBeenkerNaturalPlateauPairs](../SpectralGeometry/AmmannBeenkerNaturalPlateauPairs.lean) | On each recurrent remote cell with center norm greater than four, both translated compact waves are actual plateau eigenvectors at C+3/16 and C+1/4. |
| `exact_recurrent_natural_plateau_pairs` | [AmmannBeenkerNaturalPlateauPairs](../SpectralGeometry/AmmannBeenkerNaturalPlateauPairs.lean) | For every finite cardinality and prescribed radius and nonnegative separation, there exists a family of recurrent remote pairs with disjoint complete candidate neighborhoods, the stated energies, squared norms eight and all pairwise orthogonality. |
| `naturalFamilyHamiltonian_isSelfAdjoint` | [AmmannBeenkerNaturalControlSelectivity](../SpectralGeometry/AmmannBeenkerNaturalControlSelectivity.lean) | Every ideal spatially controlled family Hamiltonian is self-adjoint. |
| `naturalFamilyProjection_symmetric` | [AmmannBeenkerNaturalFamilyProjection](../SpectralGeometry/AmmannBeenkerNaturalFamilyProjection.lean) | The finite-family projection is symmetric. |
| `naturalFamilyProjection_idempotent` | [AmmannBeenkerNaturalFamilyProjection](../SpectralGeometry/AmmannBeenkerNaturalFamilyProjection.lean) | Disjoint recurrent cell planes give an idempotent projection. |
| `naturalFamilyProjection_commute` | [AmmannBeenkerNaturalFamilyProjection](../SpectralGeometry/AmmannBeenkerNaturalFamilyProjection.lean) | The actual spatially controlled ideal Hamiltonians commute with the family projection. |
| `naturalBoundedEvolution_solvesAt` | [AmmannBeenkerNaturalBoundedEvolution](../SpectralGeometry/AmmannBeenkerNaturalBoundedEvolution.lean) | The actual operator exponential satisfies the full real/imaginary Schrödinger equations. |
| `naturalBoundedEvolution_weight` | [AmmannBeenkerNaturalBoundedEvolution](../SpectralGeometry/AmmannBeenkerNaturalBoundedEvolution.lean) | The bounded symmetric evolution preserves physical squared norm. |
| `naturalPiecewiseTrajectory_continuous` | [AmmannBeenkerNaturalPiecewiseEvolution](../SpectralGeometry/AmmannBeenkerNaturalPiecewiseEvolution.lean) | The finite switched trajectory is globally continuous. |
| `naturalPiecewiseTrajectory_solvesAt` | [AmmannBeenkerNaturalPiecewiseEvolution](../SpectralGeometry/AmmannBeenkerNaturalPiecewiseEvolution.lean) | The trajectory solves the actual full-space equations on every open interval. |
| `naturalPiecewiseTrajectory_weight` | [AmmannBeenkerNaturalPiecewiseEvolution](../SpectralGeometry/AmmannBeenkerNaturalPiecewiseEvolution.lean) | The physical weight is conserved over the entire protocol. |
| `naturalLeakageCoupling_norm_le` | [AmmannBeenkerNaturalLeakageCoupling](../SpectralGeometry/AmmannBeenkerNaturalLeakageCoupling.lean) | The effective escape coupling is bounded by the full perturbation norm. |
| `naturalPiecewiseTrajectory_leakage_deriv_bound` | [AmmannBeenkerNaturalLeakageCoupling](../SpectralGeometry/AmmannBeenkerNaturalLeakageCoupling.lean) | The absolute leakage derivative is controlled by the effective coupling on every open interval. |
| `naturalPiecewiseTrajectory_zero_coupling` | [AmmannBeenkerNaturalLeakageCoupling](../SpectralGeometry/AmmannBeenkerNaturalLeakageCoupling.lean) | Zero effective coupling implies exact confinement. |
| `naturalPiecewiseTrajectory_angle_increment` | [AmmannBeenkerNaturalSharpLeakage](../SpectralGeometry/AmmannBeenkerNaturalSharpLeakage.lean) | The cumulative angular increment is bounded by effective coupling times elapsed time. |
| `naturalPiecewiseTrajectory_sharp_leakage_and_retention` | [AmmannBeenkerNaturalSharpLeakage](../SpectralGeometry/AmmannBeenkerNaturalSharpLeakage.lean) | The sharp sine-squared leakage upper bound and cosine-squared retention lower bound hold through the first quarter-period, with a quadratic envelope throughout the finite protocol. |
| `naturalLeakageExchange_range_iff` | [AmmannBeenkerNaturalLeakageSaturation](../SpectralGeometry/AmmannBeenkerNaturalLeakageSaturation.lean) | The exchange image is exactly the span of two orthogonal unit modes for positive coupling. |
| `naturalExchange_singleton_projection` | [AmmannBeenkerNaturalLeakageSaturation](../SpectralGeometry/AmmannBeenkerNaturalLeakageSaturation.lean) | The selected cell projection is symmetric, idempotent and commutes with the canonical Hamiltonian. |
| `naturalExchange_recurrent_partner` | [AmmannBeenkerNaturalLeakageSaturation](../SpectralGeometry/AmmannBeenkerNaturalLeakageSaturation.lean) | An arbitrarily separated disjoint equal-energy replica exists, with exact full and effective exchange norms. |
| `naturalExchangeTrajectory_eq_evolution` | [AmmannBeenkerNaturalLeakageSaturation](../SpectralGeometry/AmmannBeenkerNaturalLeakageSaturation.lean) | The explicit two-mode trajectory equals the actual infinite-space bounded evolution. |
| `naturalExchange_exact_saturation` | [AmmannBeenkerNaturalLeakageSaturation](../SpectralGeometry/AmmannBeenkerNaturalLeakageSaturation.lean) | The concrete graph attains the sine-squared leakage and cosine-squared retention for all nonnegative times, including complete transfer at pi/(2 epsilon). |

## Package and verification

- [Challenge.lean](../palomar/natural-optimal-leakage/Challenge.lean)
- [Solution.lean](../palomar/natural-optimal-leakage/Solution.lean)
- [Comparator](../palomar/natural-optimal-leakage/comparator.json)
- [Formalization metadata](../palomar/natural-optimal-leakage/formalization.yaml)

The preceding nine registered packages remain unchanged. The new selection has not yet been registered. See the [official submission guidelines](https://palomar-registry.org/how-to-submit) and [maintenance policy](maintenance-rules.md).

[↑ Back to table of contents](../README.md#table-of-contents)
