<a id="5-building-and-verification"></a>

<a id="7-building-and-verification"></a>

## 4. Building and verification

<a id="lean-module-catalogue"></a>

<a id="71-canonical-lean-module-catalogue"></a>

### 4.1. Canonical Lean module catalogue

[↑ Back to table of contents](../README.md#table-of-contents)

The canonical import list is maintained in [`SpectralGeometry.lean`](../SpectralGeometry.lean). It imports **156 Lean modules**: eleven analytic and window modules, four finite-dimensional geometry modules, and one hundred and forty-one infinite geometry/operator/spectral modules (including domain-generic interfaces). The original 118-module library and all seven L9 plateau modules are Lean-verified; all 13 selected propositions of the sixth registered result passed independent statement comparison. The L9.2 recurrence module is Lean-verified, including finite families of disjoint lift patterns (§2.4.113); the concrete candidate-neighborhood module is also Lean-verified (§2.4.113). The translated-mode module is Lean-verified, including full-graph eigenvector transfer. The replicated-pair module and the bundled L9.2 theorem are Lean-verified (§2.4.113). All 16 selected propositions of the seventh registered result passed independent statement comparison ([PALOMAR-2026-11-27-000067 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-27-000067&version=1)). The L9.3 natural plateau transfer module has passed full Lean verification; the 130-module library passed the build and all 16 previously selected Comparator propositions. The local completeness module is Lean-verified (131 modules); the reverse translation and remote plateau classification module passed full Lean verification (132 modules). The global multiplicity module passed full Lean verification (133 modules). The individual isolation obstruction module passed full Lean verification (134 modules). The uniform spectrum shift and collective residual bound module passed full Lean verification (135 modules). The finite-defect eigenspace comparison module passed full Lean verification (136 modules). The remote onsite and matched-edge controls module passed full Lean verification (137 modules). The spatial selectivity and family reduction module passed full Lean verification (138 modules). The sharp remote control norms and compensated drift module passed full Lean verification (139 modules). The bounded natural pair dynamics module passed full Lean verification (140 modules). The continuous compensated remote pulse composition module passed full Lean verification (141 modules). The arbitrary normalized remote target preparation module passed full Lean verification (142 modules). The common family Hamiltonian dynamics module passed full Lean verification (143 modules). The simultaneous weighted two-cell preparation module passed full Lean verification (144 modules). The finite-family simultaneous preparation module passed full Lean verification (145 modules). The preparation-to-free-storage continuation and exact relative-period return module passed full Lean verification (146 modules). The gap-independent finite-time dynamical stability module passed full Lean verification (147 modules). The quadratic finite-time error estimate module passed full Lean verification (148 modules). The remote orthogonal leakage and retained-weight bound module and the full bounded evolution module are Lean-verified. All 150 modules passed full Lean checking and the existing 16 selected Comparator propositions passed. All 22 propositions selected for the eighth registered result (L9.3–L9.4) passed independent comparison using the Lean default, NanoDa and con-ron kernels. The L9.5–L9.8 control and stability results are Lean-verified but are outside that selection; the ninth registered result separately selects the control and finite-family preparation results, and all 27 selected propositions passed independent comparison; see [§§2.4.114–2.4.118](chapter2_old/natural-plateau-architecture.md). The finite-family projection module passed full Lean verification (151 modules); the unchanged ninth selection also passed all 27 independent comparisons. See [§§2.4.119–2.4.123](chapter2_old/natural-plateau-architecture.md#24119-orthogonal-projection-and-family-stability). The finite-family constant-Hamiltonian stability module passed full Lean verification (152 modules), including the constructed quadratic leakage and retention theorem; these statements were outside the ninth selection. The recursive piecewise bounded evolution module passed full Lean checking (153 modules), including local continuity, matching, physical weight conservation, cumulative distance, leakage and retention bounds, and a continuous globally indexed finite trajectory with exact segment agreement and open-interval equations, closed-interval and global uniqueness, and global cumulative leakage and retention. The effective leakage coupling module passed full Lean checking (154 modules), including the escape-block norm bound, exact flux identity, retained/leakage weight budget and effective absolute differential inequality on each open interval of the global protocol, exact zero-coupling confinement and the finite-family specialization. The sharp leakage module passed full Lean checking (155 modules), including endpoint-safe angular comparison, sine-squared leakage, cosine-squared retention and the all-time effective quadratic/trivial envelope. The exchange saturation module passed full Lean checking (156 modules), including symmetry, exact exchange action, range, perturbation norm, escape-block norm, concrete equal-energy recurrent partners at arbitrary separation, exact full-space exchange dynamics and saturation of the sinusoidal leakage bound. The tenth candidate's 31 selected propositions passed independent comparison with the Lean default, NanoDa and con-ron kernels. The registered 129-module baseline remains unchanged. The original fourteen bright generator lemmas and the fifteenth bundled theorem are distinct from the later spectral-level results in §2.4.93.

- **Analytic core, indexed points and certified windows (11):**
  - [`CanonicalProduct.lean`](../SpectralGeometry/CanonicalProduct.lean)
  - [`CanonicalProductAnalytic.lean`](../SpectralGeometry/CanonicalProductAnalytic.lean)
  - [`CanonicalProductZeroOrder.lean`](../SpectralGeometry/CanonicalProductZeroOrder.lean)
  - [`IndexedSpectralPoints.lean`](../SpectralGeometry/IndexedSpectralPoints.lean)
  - [`OrderedSpectralWindow.lean`](../SpectralGeometry/OrderedSpectralWindow.lean)
  - [`CanonicalProductClusterCount.lean`](../SpectralGeometry/CanonicalProductClusterCount.lean)
  - [`AnalyticZeroLocalization.lean`](../SpectralGeometry/AnalyticZeroLocalization.lean)
  - [`CanonicalProductApproximation.lean`](../SpectralGeometry/CanonicalProductApproximation.lean)
  - [`AnalyticDiskZeroCount.lean`](../SpectralGeometry/AnalyticDiskZeroCount.lean)
  - [`AnalyticRouche.lean`](../SpectralGeometry/AnalyticRouche.lean)
  - [`CanonicalProductNumericalBounds.lean`](../SpectralGeometry/CanonicalProductNumericalBounds.lean)
- **Finite-dimensional geometry (4):**
  - [`FinitePerturbation.lean`](../SpectralGeometry/FinitePerturbation.lean)
  - [`FinitePositiveEnergy.lean`](../SpectralGeometry/FinitePositiveEnergy.lean)
  - [`FiniteGeometricEnergy.lean`](../SpectralGeometry/FiniteGeometricEnergy.lean)
  - [`FiniteStrictPositivity.lean`](../SpectralGeometry/FiniteStrictPositivity.lean)
- **Onsite foundations, growth and summability (6):**
  - [`InfiniteOnsite.lean`](../SpectralGeometry/InfiniteOnsite.lean)
  - [`InfiniteOnsiteDensity.lean`](../SpectralGeometry/InfiniteOnsiteDensity.lean)
  - [`InfiniteOnsiteEigenvalues.lean`](../SpectralGeometry/InfiniteOnsiteEigenvalues.lean)
  - [`InfiniteOnsiteSummability.lean`](../SpectralGeometry/InfiniteOnsiteSummability.lean)
  - [`InfiniteOnsitePowerGrowth.lean`](../SpectralGeometry/InfiniteOnsitePowerGrowth.lean)
  - [`InfiniteOnsiteOrderedEnumeration.lean`](../SpectralGeometry/InfiniteOnsiteOrderedEnumeration.lean)
- **Infinite interactions and local-operator estimates (11):**
  - [`InfiniteFiniteEdgeInteraction.lean`](../SpectralGeometry/InfiniteFiniteEdgeInteraction.lean)
  - [`InfiniteBoundedPerturbation.lean`](../SpectralGeometry/InfiniteBoundedPerturbation.lean)
  - [`InfiniteSummableEdgeInteraction.lean`](../SpectralGeometry/InfiniteSummableEdgeInteraction.lean)
  - [`InfiniteLocalMatching.lean`](../SpectralGeometry/InfiniteLocalMatching.lean)
  - [`InfiniteLocalBoundedDegree.lean`](../SpectralGeometry/InfiniteLocalBoundedDegree.lean)
  - [`InfiniteLocalEigenvalueBounds.lean`](../SpectralGeometry/InfiniteLocalEigenvalueBounds.lean)
  - [`InfiniteLocalSignedPerturbationGap.lean`](../SpectralGeometry/InfiniteLocalSignedPerturbationGap.lean)
  - [`InfiniteLocalCoerciveGap.lean`](../SpectralGeometry/InfiniteLocalCoerciveGap.lean)
  - [`InfiniteLocalGraphNorm.lean`](../SpectralGeometry/InfiniteLocalGraphNorm.lean)
  - [`InfiniteLocalClosedGraph.lean`](../SpectralGeometry/InfiniteLocalClosedGraph.lean)
  - [`InfiniteLocalAdjointCharacterization.lean`](../SpectralGeometry/InfiniteLocalAdjointCharacterization.lean)
- **Onsite resolvents and compactness (4):**
  - [`InfiniteOnsiteResolvent.lean`](../SpectralGeometry/InfiniteOnsiteResolvent.lean)
  - [`InfiniteOnsiteFiniteLowEnergy.lean`](../SpectralGeometry/InfiniteOnsiteFiniteLowEnergy.lean)
  - [`InfiniteOnsiteCompactResolvent.lean`](../SpectralGeometry/InfiniteOnsiteCompactResolvent.lean)
  - [`InfiniteOnsiteResolventIdentity.lean`](../SpectralGeometry/InfiniteOnsiteResolventIdentity.lean)
- **Interacting resolvents and spectral results (21):**
  - [`InfiniteLocalCompactResolvent.lean`](../SpectralGeometry/InfiniteLocalCompactResolvent.lean)
  - [`InfiniteLocalCompactResolventBounds.lean`](../SpectralGeometry/InfiniteLocalCompactResolventBounds.lean)
  - [`InfiniteLocalSelfAdjointPMap.lean`](../SpectralGeometry/InfiniteLocalSelfAdjointPMap.lean)
  - [`InfiniteLocalResolventSpectrum.lean`](../SpectralGeometry/InfiniteLocalResolventSpectrum.lean)
  - [`InfiniteLocalEigenpairCorrespondence.lean`](../SpectralGeometry/InfiniteLocalEigenpairCorrespondence.lean)
  - [`InfiniteLocalFullEigenspaces.lean`](../SpectralGeometry/InfiniteLocalFullEigenspaces.lean)
  - [`InfiniteLocalFredholmSpectralExhaustion.lean`](../SpectralGeometry/InfiniteLocalFredholmSpectralExhaustion.lean)
  - [`InfiniteLocalFullEigenvectorsComplete.lean`](../SpectralGeometry/InfiniteLocalFullEigenvectorsComplete.lean)
  - [`InfiniteLocalResolventNormGap.lean`](../SpectralGeometry/InfiniteLocalResolventNormGap.lean)
  - [`InfiniteLocalResolventSpectralIsolation.lean`](../SpectralGeometry/InfiniteLocalResolventSpectralIsolation.lean)
  - [`InfiniteLocalFullEigenvalueIsolation.lean`](../SpectralGeometry/InfiniteLocalFullEigenvalueIsolation.lean)
  - [`InfiniteLocalFullEigenvalueEnumeration.lean`](../SpectralGeometry/InfiniteLocalFullEigenvalueEnumeration.lean)
  - [`InfiniteLocalFullRealResolvent.lean`](../SpectralGeometry/InfiniteLocalFullRealResolvent.lean)
  - [`InfiniteLocalFullEigenvalueMultiplicity.lean`](../SpectralGeometry/InfiniteLocalFullEigenvalueMultiplicity.lean)
  - [`InfiniteLocalFullEigenvalueMultiplicityCoverage.lean`](../SpectralGeometry/InfiniteLocalFullEigenvalueMultiplicityCoverage.lean)
  - [`InfiniteLocalFullRealSpectralCompleteness.lean`](../SpectralGeometry/InfiniteLocalFullRealSpectralCompleteness.lean)
  - [`InfiniteLocalFullOrderedMultiplicityWindows.lean`](../SpectralGeometry/InfiniteLocalFullOrderedMultiplicityWindows.lean)
  - [`InfiniteLocalFullGlobalOrderedEnumeration.lean`](../SpectralGeometry/InfiniteLocalFullGlobalOrderedEnumeration.lean)
  - [`InfiniteLocalFullOrderedEigenvalueDivergence.lean`](../SpectralGeometry/InfiniteLocalFullOrderedEigenvalueDivergence.lean)
  - [`InfiniteLocalFullVariationalComparison.lean`](../SpectralGeometry/InfiniteLocalFullVariationalComparison.lean)
  - [`InfiniteLocalFullLowEnergyCounting.lean`](../SpectralGeometry/InfiniteLocalFullLowEnergyCounting.lean)

- **Simultaneous observation, variational control and full summability (12):**
  - [`DomainSpectralSubspace.lean`](../SpectralGeometry/DomainSpectralSubspace.lean)
  - [`InfiniteLowEnergyObservation.lean`](../SpectralGeometry/InfiniteLowEnergyObservation.lean)
  - [`InfiniteLowEnergyCounting.lean`](../SpectralGeometry/InfiniteLowEnergyCounting.lean)
  - [`InfiniteLocalFullSpectralObservation.lean`](../SpectralGeometry/InfiniteLocalFullSpectralObservation.lean)
  - [`DomainEigenbasis.lean`](../SpectralGeometry/DomainEigenbasis.lean)
  - [`InfiniteLocalFullEigenbasis.lean`](../SpectralGeometry/InfiniteLocalFullEigenbasis.lean)
  - [`OrderedVariationalPrinciple.lean`](../SpectralGeometry/OrderedVariationalPrinciple.lean)
  - [`OrderedLevelMultiplicityTwo.lean`](../SpectralGeometry/OrderedLevelMultiplicityTwo.lean)
  - [`InfiniteOrderedSpectralControl.lean`](../SpectralGeometry/InfiniteOrderedSpectralControl.lean)
  - [`InfiniteOrderedSpectralExistence.lean`](../SpectralGeometry/InfiniteOrderedSpectralExistence.lean)
  - [`InfiniteFullSpectralSummability.lean`](../SpectralGeometry/InfiniteFullSpectralSummability.lean)
  - [`InfinitePositiveSpectralControl.lean`](../SpectralGeometry/InfinitePositiveSpectralControl.lean)

- **Full spectral products and analytic zero response (7):**
  - [`InfiniteFullSpectralProduct.lean`](../SpectralGeometry/InfiniteFullSpectralProduct.lean)
  - [`OrderedSpectralProductBridge.lean`](../SpectralGeometry/OrderedSpectralProductBridge.lean)
  - [`FiniteSectorZeroResponse.lean`](../SpectralGeometry/FiniteSectorZeroResponse.lean)
  - [`PositiveFiniteSectorZeroResponse.lean`](../SpectralGeometry/PositiveFiniteSectorZeroResponse.lean)
  - [`FullSpectralZeroLocalization.lean`](../SpectralGeometry/FullSpectralZeroLocalization.lean)
  - [`FullSpectralZeroCounts.lean`](../SpectralGeometry/FullSpectralZeroCounts.lean)
  - [`LinearOnsiteZeroCertificate.lean`](../SpectralGeometry/LinearOnsiteZeroCertificate.lean)

- **Explicit octagonal geometry, operators, spectral products and control (78):**
  - [`AmmannBeenkerCutProject.lean`](../SpectralGeometry/AmmannBeenkerCutProject.lean)
  - [`AmmannBeenkerGraph.lean`](../SpectralGeometry/AmmannBeenkerGraph.lean)
  - [`AmmannBeenkerOperator.lean`](../SpectralGeometry/AmmannBeenkerOperator.lean)
  - [`AmmannBeenkerSummability.lean`](../SpectralGeometry/AmmannBeenkerSummability.lean)
  - [`AmmannBeenkerSpectralProducts.lean`](../SpectralGeometry/AmmannBeenkerSpectralProducts.lean)
  - [`AmmannBeenkerRadialGap.lean`](../SpectralGeometry/AmmannBeenkerRadialGap.lean)
  - [`AmmannBeenkerCompactModes.lean`](../SpectralGeometry/AmmannBeenkerCompactModes.lean)
  - [`AmmannBeenkerCompactStates.lean`](../SpectralGeometry/AmmannBeenkerCompactStates.lean)
  - [`AmmannBeenkerCompactCrossing.lean`](../SpectralGeometry/AmmannBeenkerCompactCrossing.lean)
  - [`AmmannBeenkerEdgeControl.lean`](../SpectralGeometry/AmmannBeenkerEdgeControl.lean)
  - [`AmmannBeenkerTwoControlAlgebra.lean`](../SpectralGeometry/AmmannBeenkerTwoControlAlgebra.lean)
  - [`AmmannBeenkerQubitLeakage.lean`](../SpectralGeometry/AmmannBeenkerQubitLeakage.lean)
  - [`QubitLeakagePulseBound.lean`](../SpectralGeometry/QubitLeakagePulseBound.lean)
  - [`DomainEigenbasisGapResidual.lean`](../SpectralGeometry/DomainEigenbasisGapResidual.lean)
  - [`AmmannBeenkerNearCrossingEigenvectors.lean`](../SpectralGeometry/AmmannBeenkerNearCrossingEigenvectors.lean)
  - [`AmmannBeenkerPulseResidualBound.lean`](../SpectralGeometry/AmmannBeenkerPulseResidualBound.lean)
  - [`AmmannBeenkerPulseIntertwining.lean`](../SpectralGeometry/AmmannBeenkerPulseIntertwining.lean)
  - [`AmmannBeenkerPulseSelfAdjoint.lean`](../SpectralGeometry/AmmannBeenkerPulseSelfAdjoint.lean)
  - [`AmmannBeenkerPostpulseSwitchOff.lean`](../SpectralGeometry/AmmannBeenkerPostpulseSwitchOff.lean)
  - [`AmmannBeenkerDarkSchrodinger.lean`](../SpectralGeometry/AmmannBeenkerDarkSchrodinger.lean)
  - [`AmmannBeenkerBrightAmplitude.lean`](../SpectralGeometry/AmmannBeenkerBrightAmplitude.lean) *(14 original generator theorems and one combined Palomar-candidate theorem)*
  - [`AmmannBeenkerBrightSpectralSplitting.lean`](../SpectralGeometry/AmmannBeenkerBrightSpectralSplitting.lean) *(Lean-verified L1–L5, including the signed splitting, simple pair and quantitative exterior/energy bounds; §§2.4.93–2.4.98)*
  - [`AmmannBeenkerCoordinatedRingControl.lean`](../SpectralGeometry/AmmannBeenkerCoordinatedRingControl.lean) *(eleven L7a theorems: matched edges, exact dark cancellation and full-space symmetry; §2.4.99)*
  - [`AmmannBeenkerCoordinatedInvariantPlane.lean`](../SpectralGeometry/AmmannBeenkerCoordinatedInvariantPlane.lean) *(verified L7a completion and exact dark/bright action; §2.4.100; verified L8a.1 exact control norms and bounded decomposition; §2.4.106)*
  - [`AmmannBeenkerCoordinatedLieAlgebra.lean`](../SpectralGeometry/AmmannBeenkerCoordinatedLieAlgebra.lean) *(verified L7b Pauli decomposition and commutators; §2.4.100)*
  - [`AmmannBeenkerCoordinatedLieGeneration.lean`](../SpectralGeometry/AmmannBeenkerCoordinatedLieGeneration.lean) *(full real su(2) generation; §2.4.101)*
  - [`AmmannBeenkerCoordinatedEuler.lean`](../SpectralGeometry/AmmannBeenkerCoordinatedEuler.lean) *(constructive normalized-pair Euler rotations and independent signed generator coefficients; §2.4.101)*
  - [`AmmannBeenkerCoordinatedPairDynamics.lean`](../SpectralGeometry/AmmannBeenkerCoordinatedPairDynamics.lean) *(exact natural-domain complex-component eigenpair trajectories; §2.4.102)*
  - [`AmmannBeenkerCoordinatedAxisDynamics.lean`](../SpectralGeometry/AmmannBeenkerCoordinatedAxisDynamics.lean) *(single-axis Schrödinger equations, norm conservation, zero leakage and full real self-adjointness; §2.4.102; verified L8a.2 exact controlled plane levels and natural-domain reduction; §2.4.107; verified L8a.3 full real spectral exclusion; §2.4.108; verified L8a.4 consolidated positive cluster isolation; §2.4.109; verified centered spectral protection; §2.4.110)*
  - [`AmmannBeenkerCoordinatedRotationDynamics.lean`](../SpectralGeometry/AmmannBeenkerCoordinatedRotationDynamics.lean) *(exact phase-weighted rotation action and embedding into full natural-domain trajectories; §2.4.103)*
  - [`AmmannBeenkerCoordinatedPulseComposition.lean`](../SpectralGeometry/AmmannBeenkerCoordinatedPulseComposition.lean) *(continuous three-pulse trajectory, switch matching, full-domain equations, conserved norm and zero leakage; §2.4.104)*
  - [`AmmannBeenkerCoordinatedExactPreparation.lean`](../SpectralGeometry/AmmannBeenkerCoordinatedExactPreparation.lean) *(exact arbitrary normalized target preparation from dark up to global phase with continuous full-domain zero-leakage dynamics; §2.4.105)*
  - [`AmmannBeenkerCoordinatedVariableDuration.lean`](../SpectralGeometry/AmmannBeenkerCoordinatedVariableDuration.lean) *(exact variable-duration three-pulse dynamics, phase and full-domain equations; §2.4.111)*
  - [`AmmannBeenkerCoordinatedProtectedPreparation.lean`](../SpectralGeometry/AmmannBeenkerCoordinatedProtectedPreparation.lean) *(arbitrarily weak exact preparation with prescribed real spectral gap; §2.4.111)*
  - [`AmmannBeenkerPlateauOperator.lean`](../SpectralGeometry/AmmannBeenkerPlateauOperator.lean) *(L9.1 bounded plateau construction, whole natural domain and self-adjointness; Lean-verified)*
  - [`AmmannBeenkerPlateauCrossing.lean`](../SpectralGeometry/AmmannBeenkerPlateauCrossing.lean) *(L9.1 preservation of the original compact crossing; Lean-verified)*
  - [`AmmannBeenkerPlateauResidual.lean`](../SpectralGeometry/AmmannBeenkerPlateauResidual.lean) *(L9.1 quantitative residual estimate on the old dense domain; Lean-verified)*
  - [`AmmannBeenkerPlateauMultiplicity.lean`](../SpectralGeometry/AmmannBeenkerPlateauMultiplicity.lean) *(L9.1 full-space residual bound and exact geometric multiplicity two; Lean-verified)*
  - [`BoundedSelfAdjointInverse.lean`](../SpectralGeometry/BoundedSelfAdjointInverse.lean) *(bounded invertibility from a uniform lower norm bound; Lean-verified)*
  - [`AmmannBeenkerPlateauSpectrum.lean`](../SpectralGeometry/AmmannBeenkerPlateauSpectrum.lean) *(L9.1 real bounded-operator spectral separation; Lean-verified)*
  - [`AmmannBeenkerPlateauBulk.lean`](../SpectralGeometry/AmmannBeenkerPlateauBulk.lean) *(L9.1 uniform bulk enclosure, finite-rank defect and bundled isolated double eigenvalue; Lean-verified)*
  - [`AmmannBeenkerPatchRecurrence.lean`](../SpectralGeometry/AmmannBeenkerPatchRecurrence.lean) *(L9.2 exact boundary avoidance, finite-pattern recurrence and disjoint finite families; Lean-verified; §2.4.113)*
  - [`AmmannBeenkerPatchNeighborhood.lean`](../SpectralGeometry/AmmannBeenkerPatchNeighborhood.lean) *(L9.2 complete candidate neighborhoods and translated neighbor correspondence; Lean-verified; §2.4.113)*
  - [`AmmannBeenkerTranslatedModes.lean`](../SpectralGeometry/AmmannBeenkerTranslatedModes.lean) *(L9.2 finite state translation and full-graph Laplacian transfer; Lean-verified; §2.4.113)*
  - [`AmmannBeenkerReplicatedPairs.lean`](../SpectralGeometry/AmmannBeenkerReplicatedPairs.lean) *(L9.2 translated inner products and bundled recurrent compact-mode pairs; Lean-verified; §2.4.113)*
  - [`AmmannBeenkerNaturalPlateauPairs.lean`](../SpectralGeometry/AmmannBeenkerNaturalPlateauPairs.lean) *(L9.3 exterior support, canonical plateau energy shift and recurrent pairs; Lean-verified)*
  - [`AmmannBeenkerNaturalCellCompleteness.lean`](../SpectralGeometry/AmmannBeenkerNaturalCellCompleteness.lean) *(L9.3 third-ring exterior cancellation and exact central supported Laplacian classification; Lean-verified)*
  - [`AmmannBeenkerNaturalRemoteCompleteness.lean`](../SpectralGeometry/AmmannBeenkerNaturalRemoteCompleteness.lean) *(L9.3 reverse translation and complete remote plateau classification; Lean-verified)*
  - [`AmmannBeenkerNaturalMultiplicity.lean`](../SpectralGeometry/AmmannBeenkerNaturalMultiplicity.lean) *(L9.4 infinite global eigenspace multiplicity on canonical plateau and uniform bulk; Lean-verified)*
  - [`AmmannBeenkerNaturalIsolationObstruction.lean`](../SpectralGeometry/AmmannBeenkerNaturalIsolationObstruction.lean) *(L9.4 disjoint orthogonal partners and impossibility of individual positive residual gaps; Lean-verified)*
  - [`AmmannBeenkerNaturalCollectiveSpectrum.lean`](../SpectralGeometry/AmmannBeenkerNaturalCollectiveSpectrum.lean) *(L9.4 exact uniform spectrum translation and collective residual upper bound; Lean-verified)*
  - [`AmmannBeenkerNaturalDefectComparison.lean`](../SpectralGeometry/AmmannBeenkerNaturalDefectComparison.lean) *(L9.4 finite-defect eigenspace dimension bound outside the bulk spectrum; Lean-verified)*
  - [`AmmannBeenkerNaturalRemoteControls.lean`](../SpectralGeometry/AmmannBeenkerNaturalRemoteControls.lean) *(L9.5 translated onsite and matched-edge controls and exact driven action; Lean-verified)*
  - [`AmmannBeenkerNaturalControlSelectivity.lean`](../SpectralGeometry/AmmannBeenkerNaturalControlSelectivity.lean) *(L9.5 spatial selectivity, simultaneous finite-family actions and reducing complements; Lean-verified)*
  - [`AmmannBeenkerNaturalControlNorms.lean`](../SpectralGeometry/AmmannBeenkerNaturalControlNorms.lean) *(L9.5 sharp remote operator norms and exact drift compensation; Lean-verified)*
  - [`AmmannBeenkerNaturalPairDynamics.lean`](../SpectralGeometry/AmmannBeenkerNaturalPairDynamics.lean) *(L9.6 full-space free and controlled eigenpair dynamics; Lean-verified)*
  - [`AmmannBeenkerNaturalPulseComposition.lean`](../SpectralGeometry/AmmannBeenkerNaturalPulseComposition.lean) *(L9.6 compensated three-pulse composition, norm, support and actual differential equations; Lean-verified)*
  - [`AmmannBeenkerNaturalExactPreparation.lean`](../SpectralGeometry/AmmannBeenkerNaturalExactPreparation.lean) *(L9.6 arbitrary normalized remote preparation from dark, with explicit scalar phase; Lean-verified)*
  - [`AmmannBeenkerNaturalFamilyDynamics.lean`](../SpectralGeometry/AmmannBeenkerNaturalFamilyDynamics.lean) *(L9.6 actual common-Hamiltonian equations for independent local trajectories and spectators; Lean-verified)*
  - [`AmmannBeenkerNaturalTwoCellPreparation.lean`](../SpectralGeometry/AmmannBeenkerNaturalTwoCellPreparation.lean) *(L9.6 simultaneous normalized weighted direct-sum preparation of two targets; Lean-verified)*
  - [`AmmannBeenkerNaturalFinitePreparation.lean`](../SpectralGeometry/AmmannBeenkerNaturalFinitePreparation.lean) *(L9.6 simultaneous weighted direct-sum preparation of any finite family; Lean-verified)*
  - [`AmmannBeenkerNaturalStorage.lean`](../SpectralGeometry/AmmannBeenkerNaturalStorage.lean) *(L9.7 continuous preparation-to-storage continuation and exact free relative-period return; Lean-verified)*
  - [`AmmannBeenkerNaturalDynamicalStability.lean`](../SpectralGeometry/AmmannBeenkerNaturalDynamicalStability.lean) *(L9.7 conditional gap-independent finite-time squared state-distance bound; Lean-verified)*
  - [`AmmannBeenkerNaturalQuadraticStability.lean`](../SpectralGeometry/AmmannBeenkerNaturalQuadraticStability.lean) *(L9.7 quadratic squared state-distance bound via regularized scalar comparison; Lean-verified)*
  - [`AmmannBeenkerNaturalLeakage.lean`](../SpectralGeometry/AmmannBeenkerNaturalLeakage.lean) *(L9.7 orthogonal remote-plane decomposition and conditional quadratic leakage bound; Lean-verified)*
  - [`AmmannBeenkerNaturalBoundedEvolution.lean`](../SpectralGeometry/AmmannBeenkerNaturalBoundedEvolution.lean) *(L9.7 full bounded evolution by a Banach-algebra exponential and constructed-solution leakage bound; Lean-verified)*
  - [`AmmannBeenkerNaturalFamilyProjection.lean`](../SpectralGeometry/AmmannBeenkerNaturalFamilyProjection.lean) *(L9 optimal gap-free leakage: bounded finite-family projection, symmetry, idempotence, cross-cell annihilation, complement algebra, norm budget, contraction, exact range and full-space ideal-Hamiltonian commutation; Lean-verified)*
  - [`AmmannBeenkerNaturalFamilyStability.lean`](../SpectralGeometry/AmmannBeenkerNaturalFamilyStability.lean) *(L9 optimal gap-free leakage: commuting-map dynamics, exact ideal confinement, constructed finite-family quadratic leakage and retention; Lean-verified)*
  - [`AmmannBeenkerNaturalPiecewiseEvolution.lean`](../SpectralGeometry/AmmannBeenkerNaturalPiecewiseEvolution.lean) *(L9 optimal gap-free leakage: full-space recursive endpoints, matched continuous local segments, differential equations, conserved physical weight, cumulative quadratic leakage and retention, and continuous global time gluing, open-interval equations, uniqueness and global cumulative stability; Lean-verified)*
  - [`AmmannBeenkerNaturalLeakageCoupling.lean`](../SpectralGeometry/AmmannBeenkerNaturalLeakageCoupling.lean) *(L9 optimal gap-free leakage: bounded escape block, norm contraction, complementary decomposition, exact leakage flux, physical weight budget, effective absolute differential bound and exact zero-coupling confinement for finite families; Lean-verified)*
  - [`AmmannBeenkerNaturalSharpLeakage.lean`](../SpectralGeometry/AmmannBeenkerNaturalSharpLeakage.lean) *(L9 gap-free leakage: angular comparison, sine-squared leakage and cosine-squared retention, effective quadratic/trivial envelope; Lean-verified)*
  - [`AmmannBeenkerNaturalLeakageSaturation.lean`](../SpectralGeometry/AmmannBeenkerNaturalLeakageSaturation.lean) *(L9 exact exchange, norm and range certificates, recurrent partners, full-space dynamics and exact saturation; Lean-verified)*
  - [`AmmannBeenkerCentralPatch.lean`](../SpectralGeometry/AmmannBeenkerCentralPatch.lean)
  - [`AmmannBeenkerCentralKernel.lean`](../SpectralGeometry/AmmannBeenkerCentralKernel.lean)
  - [`AmmannBeenkerCrossingMultiplicity.lean`](../SpectralGeometry/AmmannBeenkerCrossingMultiplicity.lean)
  - [`AmmannBeenkerCrossingGapCycle.lean`](../SpectralGeometry/AmmannBeenkerCrossingGapCycle.lean)
  - [`AmmannBeenkerCrossingGapFinite.lean`](../SpectralGeometry/AmmannBeenkerCrossingGapFinite.lean)
  - [`AmmannBeenkerCrossingGapOrthogonality.lean`](../SpectralGeometry/AmmannBeenkerCrossingGapOrthogonality.lean)

- **Bounded spectral errors and full zero-cluster certificates (2):**
  - [`InfiniteBoundedSpectralStability.lean`](../SpectralGeometry/InfiniteBoundedSpectralStability.lean)
  - [`InfiniteFullSpectralCluster.lean`](../SpectralGeometry/InfiniteFullSpectralCluster.lean)

<a id="lean-build-commands"></a>

<a id="72-lean-toolchain-and-build-commands"></a>

### 4.2. Lean toolchain and build commands

[↑ Back to table of contents](../README.md#table-of-contents)

The project uses Lean 4 `v4.35.0` with its corresponding Mathlib version. Every module listed above is imported by the root entry point.

```bash
lake exe cache get
lake build SpectralGeometry Challenge Solution
```

The Lean and Mathlib versions are pinned by `lean-toolchain` and
`lake-manifest.json`. Run `lake update` only when intentionally updating
dependencies, not as part of routine verification. `Challenge.lean`
contains deliberate statement placeholders (`sorry`), and is judged
against the substantive proof modules by Comparator rather than being
treated as an independently proved library.

<a id="palomar-independent-verification"></a>

<a id="73-palomar-and-independent-statement-verification"></a>

### 4.3. Palomar and independent statement verification

[↑ Back to table of contents](../README.md#table-of-contents)

This section records independent statement selections and registration status in the same order as the ten results in Chapter 1. The [archived former Chapter 2](chapter2_old/README.md) gives the mathematical definitions, proofs and scope for these results; registration and packaging details are indexed here. The first seven selections are documented below, with links to their mathematical statements and archived packages where available. The last three have extended statement-by-statement records in separate files. These are verification records, not additional mathematical milestones. Nine results are registered; the tenth is a verified candidate awaiting registry review and registration.

#### 4.3.1. Exact multiplicity of the confined crossing

**Mathematical result:** [Historical mathematical record](chapter2_old/ammann-beenker-geometry.md#2478-central-support-and-exact-multiplicity-of-the-infinite-crossing).

The first registered exact-multiplicity theorem remains attached to its original immutable revision. The selected conclusions include `crossingEigenspace_finrank` and `crossing_eigenvector_representation`, registered on 6 November 2026 as [PALOMAR-2026-11-06-000012 (version 1)](https://palomar-registry.org/entry?id=PALOMAR-2026-11-06-000012&version=1). The separate numerical spectral-gap theorem of §2.4.79 is not part of that independent selection.

#### 4.3.2. Signed spectral splitting under a single-edge perturbation

**Mathematical result:** [Historical mathematical record](chapter2_old/single-edge-control.md#2497-signed-shift-and-consolidated-infinite-operator-splitting).

The second registered signed-splitting
package, with [Comparator](../palomar/signed-bright-splitting/comparator.json),
Challenge, Solution and metadata snapshots, is preserved in
[`palomar/signed-bright-splitting/`](../palomar/signed-bright-splitting/).
It retains [PALOMAR-2026-11-23-000017 (version 1)](https://palomar-registry.org/entry?id=PALOMAR-2026-11-23-000017&version=1).

#### 4.3.3. Exact leakage-free preparation by coordinated controls

**Mathematical result:** [Historical mathematical record](chapter2_old/coordinated-quantum-control.md#24105-exact-arbitrary-target-preparation-from-dark-without-leakage).

The third registered preparation package (§2.4.105) remains preserved in
[`palomar/exact-leakage-free-preparation/`](../palomar/exact-leakage-free-preparation/),
with five supporting model witnesses, three locality certificates and
`coordinatedProtocol_exact_preparation`, nine selected propositions in total.
Its independent comparison passed, including NanoDa and con-ron.
The third result is registered as [PALOMAR-2026-11-25-000001 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-25-000001&version=1).

#### 4.3.4. Spectral protection during coordinated control

**Mathematical result:** [Historical mathematical record](chapter2_old/coordinated-quantum-control.md#24110-spectral-protection-during-coordinated-control).

The fourth registered package (§2.4.110) remains preserved in
[the spectral-protection directory](../palomar/spectral-protection-during-coordinated-control/).
Independent comparison of its 15 selected propositions passed, including
NanoDa and con-ron. The result was registered on 26 November 2026 as
[PALOMAR-2026-11-26-000015 (version 1)](https://palomar-registry.org/entry?id=PALOMAR-2026-11-26-000015&version=1).

#### 4.3.5. Exact protected preparation with arbitrarily weak controls

**Mathematical result:** [Historical mathematical record](chapter2_old/coordinated-quantum-control.md#24111-exact-protected-state-preparation-with-arbitrarily-weak-controls).

The fifth registered package (§2.4.111) remains preserved in
[the protected-preparation directory](../palomar/protected-exact-preparation/).
Its 19 selected propositions passed independent comparison with the Lean
default, NanoDa and con-ron kernels. Palomar mechanical verification and
Challenge renderability passed, and automated editorial review identified
no blocking problem. It was registered on 27 November 2026 as
[PALOMAR-2026-11-27-000003 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-27-000003&version=1).
The original 118-module proof library and registered snapshot are preserved.

#### 4.3.6. Isolated double eigenvalue on the bounded plateau

**Mathematical result:** [Historical mathematical record](chapter2_old/plateau-spectral-isolation.md#24112-bounded-plateau-and-full-real-spectral-isolation).

The sixth registered package describes **Exact Double
Eigenvalue and Spectral Isolation on an Infinite Ammann–Beenker Graph
with a Bounded Plateau Potential** (§2.4.112).
The principal theorem is
`SpectralGeometry.AmmannBeenker.canonicalPlateau_isolated_double_eigenvalue`.
The [Comparator](../palomar/plateau-isolated-double-eigenvalue/comparator.json)
selects 13 propositions, including concrete model certificates,
orthogonality, the uniform full-real-spectrum gap estimate, locality of
the canonical defect, and the bundled isolated-double-eigenvalue theorem.
The Mathlib-only Challenge contains 281 lines and 12,547 UTF-8 bytes
(12.25 KiB), within Palomar's recommended 300 lines and 32 KiB.
All definitions are concrete; only selected propositions have proof
placeholders. Solution publicly imports the substantive proof, not
Challenge. Matching snapshots are in [the sixth registered package](../palomar/plateau-isolated-double-eigenvalue/).
The registered 125-module substantive library is Lean-verified with no
proof holes. All 13 selected propositions passed independent comparison
with the Lean default, NanoDa and con-ron kernels. Palomar mechanical verification and Challenge renderability passed, and the automated editorial review identified no blocking problem.
Registered on 27 November 2026 as [PALOMAR-2026-11-27-000042 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-27-000042&version=1).
The registry record remains attached to the original registered revision; the archived sixth-package metadata records the subsequent registration without changing the statements or proof.

#### 4.3.7. Exact recurrence and replication of compact modes

**Mathematical result:** [Historical mathematical record](chapter2_old/compact-patch-recurrence.md#24113-exact-finite-pattern-recurrence-and-separation).

The preserved seventh registered package describes **Exact Recurrence and Spatial Replication of Compact Localized Eigenstates on an Infinite Ammann–Beenker Graph** (§2.4.113).
The principal theorem is `SpectralGeometry.AmmannBeenker.exact_recurrent_compact_mode_pairs`.
The [seventh registered-result Comparator](../palomar/recurrent-compact-mode-pairs/comparator.json) selects 16 propositions.
The standalone Mathlib-only Challenge contains 289 lines and 13,160 UTF-8 bytes.
The substantive library is Lean-verified. All 16 selected propositions passed independent comparison with the Lean default, NanoDa and con-ron kernels; the seventh result is registered as [PALOMAR-2026-11-27-000067 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-27-000067&version=1).

**Detailed statement selections (continued in separate documents)**

[4.3.8. Local completeness and infinite spectral multiplicity](docs/natural-plateau-palomar.md#438-local-completeness-and-infinite-spectral-multiplicity)

The [eighth registered package](../palomar/natural-plateau-local-completeness/) preserves its unchanged Challenge, Solution, metadata and [Comparator](../palomar/natural-plateau-local-completeness/comparator.json). Its 22 propositions passed independent comparison using the Lean default, NanoDa and con-ron kernels. Registered on 28 November 2026 as [PALOMAR-2026-11-28-000052 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-28-000052&version=1). The registered description and artifacts remain unchanged. See [the eighth selected statements](natural-plateau-palomar.md).

[4.3.9. Exact simultaneous leakage-free preparation](docs/natural-finite-preparation-palomar.md#439-exact-simultaneous-leakage-free-preparation)

The [ninth registered package](../palomar/natural-finite-preparation/) preserves its registered snapshots and its own [Comparator](../palomar/natural-finite-preparation/comparator.json). Its 27 selected propositions include concrete model certificates, exact spatial controls and simultaneous finite-family preparation. The standalone Challenge imports only Mathlib and has 699 physical lines and 32,926 UTF-8 bytes; it is within the hard limits (1,000 lines and 100 KiB) but above the preferred review sizes (300 lines and 32 KiB). The 150-module library passed full Lean verification and all 27 selected propositions passed independent comparison with the Lean default, NanoDa and con-ron kernels. The ninth result is registered as [PALOMAR-2026-11-28-000078 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-28-000078&version=1). The official [submission guidelines](https://palomar-registry.org/how-to-submit) distinguish mandatory limits from recommended review sizes. See [the ninth registered description and selected statements](natural-finite-preparation-palomar.md).

[4.3.10. Sharp gap-free leakage and exact saturation](docs/natural-optimal-leakage-palomar.md#4310-sharp-gap-free-leakage-and-exact-saturation)

**Palomar / independent statement verification.** The active root [Challenge](../Challenge.lean), [Solution](../Solution.lean) and [formalization metadata](../formalization.yaml) describe **Sharp Gap-Free Leakage Bounds and Exact Saturation on an Infinite Ammann-Beenker Graph** (§§2.4.119–2.4.123). The [tenth candidate package](../palomar/natural-optimal-leakage/) preserves matching snapshots and its [Comparator](../palomar/natural-optimal-leakage/comparator.json). It selects 31 propositions; the Mathlib-only Challenge has 815 lines and 37,470 UTF-8 bytes. Full substantive Lean verification and all 31 independent comparisons passed using the Lean default, NanoDa and con-ron kernels. Registry review and registration remain outstanding. See [the tenth selected statements](natural-optimal-leakage-palomar.md).

**Archived intermediate candidate and shared packaging conventions**

The unsubmitted generator-response package remains archived under
[`palomar/dark-bright/`](../palomar/dark-bright/).
No root `comparator.json` exists. Local packaging and verification
checks select the optimal gap-free leakage Comparator explicitly. All previous Comparator configurations and matching snapshots remain unchanged.

Challenge mirrors the source module boundaries when generating auxiliary
proof names: only Lean's module-local auxiliary-proof cache is reset between
blocks. Kernel declarations and the full definition comparison are unchanged.

<a id="human-direction-and-ai-mathematics"></a>

<a id="74-human-direction-and-ai-generated-mathematics"></a>

### 4.4. Human direction and AI-generated mathematics

[↑ Back to table of contents](../README.md#table-of-contents)

**Human direction and AI-generated mathematics:** Alessandro Odasso
conceived and directs the project. He is **not a mathematician**; his
motivation is to investigate the scientific capabilities of large language
models. According to his account, **AI generated the theorem statements,
mathematical proof development and Lean formalizations** under his research
direction. This is intentionally a stronger and more transparent description
than calling the work merely "AI-assisted". It does not imply that Odasso
independently authored the formal mathematics, or that AI-generated claims
were accepted without checking: substantive Lean proofs are verified by
the Lean kernel, and the independently specified Palomar selection requires
its own Comparator verification. Formal correctness does not by itself
establish mathematical novelty or scientific importance. See §2.4.92 and
[formalization.yaml](../formalization.yaml) for the mathematical scope, research
provenance, and intended audiences.

<a id="running-independent-verification"></a>

<a id="75-running-independent-verification"></a>

### 4.5. Running independent verification

[↑ Back to table of contents](../README.md#table-of-contents)

To run the independent statement comparison on a supported Linux runner
with Bubblewrap configured, execute:

```bash
python3 scripts/check-unified-comparator.py
bash scripts/verify-comparator.sh
```

The automated verification workflow first checks the complete Lean library
and then performs packaging, metadata and independent Lean, NanoDa and
con-ron comparison of the **selected** Challenge statements.
Cached pinned dependencies and compiled artifacts speed up verification
without replacing the full build or independent comparison. The workflow
configuration documents the operational details.

