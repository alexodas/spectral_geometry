## 4. Building and verification

### 4.1. Canonical Lean module catalogue

[↑ Back to table of contents](../README.md#table-of-contents)

The canonical import list is maintained in [`SpectralGeometry.lean`](../SpectralGeometry.lean). The consolidated library contains **209 Lean/Mathlib-verified modules**, including ten for theorem 15, six for theorem 16, one for theorem 17, seven for theorem 18 and one for theorem 19. The respective compact independent Comparator selections contain 46, 54, 45, 49 and 41 statements; theorem 19 also passed a 96-statement research selection. Historical verification counts remain unchanged.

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

- **Explicit octagonal geometry, operators, spectral products and control (95):**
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
  - [`AmmannBeenkerBrightAmplitude.lean`](../SpectralGeometry/AmmannBeenkerBrightAmplitude.lean)
  - [`AmmannBeenkerBrightSpectralSplitting.lean`](../SpectralGeometry/AmmannBeenkerBrightSpectralSplitting.lean)
  - [`AmmannBeenkerCoordinatedRingControl.lean`](../SpectralGeometry/AmmannBeenkerCoordinatedRingControl.lean)
  - [`AmmannBeenkerCoordinatedInvariantPlane.lean`](../SpectralGeometry/AmmannBeenkerCoordinatedInvariantPlane.lean)
  - [`AmmannBeenkerCoordinatedLieAlgebra.lean`](../SpectralGeometry/AmmannBeenkerCoordinatedLieAlgebra.lean)
  - [`AmmannBeenkerCoordinatedLieGeneration.lean`](../SpectralGeometry/AmmannBeenkerCoordinatedLieGeneration.lean)
  - [`AmmannBeenkerCoordinatedEuler.lean`](../SpectralGeometry/AmmannBeenkerCoordinatedEuler.lean)
  - [`AmmannBeenkerCoordinatedPairDynamics.lean`](../SpectralGeometry/AmmannBeenkerCoordinatedPairDynamics.lean)
  - [`AmmannBeenkerCoordinatedAxisDynamics.lean`](../SpectralGeometry/AmmannBeenkerCoordinatedAxisDynamics.lean)
  - [`AmmannBeenkerCoordinatedRotationDynamics.lean`](../SpectralGeometry/AmmannBeenkerCoordinatedRotationDynamics.lean)
  - [`AmmannBeenkerCoordinatedPulseComposition.lean`](../SpectralGeometry/AmmannBeenkerCoordinatedPulseComposition.lean)
  - [`AmmannBeenkerCoordinatedExactPreparation.lean`](../SpectralGeometry/AmmannBeenkerCoordinatedExactPreparation.lean)
  - [`AmmannBeenkerCoordinatedVariableDuration.lean`](../SpectralGeometry/AmmannBeenkerCoordinatedVariableDuration.lean)
  - [`AmmannBeenkerCoordinatedProtectedPreparation.lean`](../SpectralGeometry/AmmannBeenkerCoordinatedProtectedPreparation.lean)
  - [`AmmannBeenkerPlateauOperator.lean`](../SpectralGeometry/AmmannBeenkerPlateauOperator.lean)
  - [`AmmannBeenkerPlateauCrossing.lean`](../SpectralGeometry/AmmannBeenkerPlateauCrossing.lean)
  - [`AmmannBeenkerPlateauResidual.lean`](../SpectralGeometry/AmmannBeenkerPlateauResidual.lean)
  - [`AmmannBeenkerPlateauMultiplicity.lean`](../SpectralGeometry/AmmannBeenkerPlateauMultiplicity.lean)
  - [`BoundedSelfAdjointInverse.lean`](../SpectralGeometry/BoundedSelfAdjointInverse.lean)
  - [`AmmannBeenkerPlateauSpectrum.lean`](../SpectralGeometry/AmmannBeenkerPlateauSpectrum.lean)
  - [`AmmannBeenkerPlateauBulk.lean`](../SpectralGeometry/AmmannBeenkerPlateauBulk.lean)
  - [`AmmannBeenkerPatchRecurrence.lean`](../SpectralGeometry/AmmannBeenkerPatchRecurrence.lean)
  - [`AmmannBeenkerPatchNeighborhood.lean`](../SpectralGeometry/AmmannBeenkerPatchNeighborhood.lean)
  - [`AmmannBeenkerQuantitativeRecurrence.lean`](../SpectralGeometry/AmmannBeenkerQuantitativeRecurrence.lean)
  - [`AmmannBeenkerExplicitRecurrenceRadius.lean`](../SpectralGeometry/AmmannBeenkerExplicitRecurrenceRadius.lean)
  - [`AmmannBeenkerTranslatedModes.lean`](../SpectralGeometry/AmmannBeenkerTranslatedModes.lean)
  - [`AmmannBeenkerReplicatedPairs.lean`](../SpectralGeometry/AmmannBeenkerReplicatedPairs.lean)
  - [`AmmannBeenkerNaturalPlateauPairs.lean`](../SpectralGeometry/AmmannBeenkerNaturalPlateauPairs.lean)
  - [`AmmannBeenkerNaturalCellCompleteness.lean`](../SpectralGeometry/AmmannBeenkerNaturalCellCompleteness.lean)
  - [`AmmannBeenkerNaturalRemoteCompleteness.lean`](../SpectralGeometry/AmmannBeenkerNaturalRemoteCompleteness.lean)
  - [`AmmannBeenkerNaturalMultiplicity.lean`](../SpectralGeometry/AmmannBeenkerNaturalMultiplicity.lean)
  - [`AmmannBeenkerNaturalIsolationObstruction.lean`](../SpectralGeometry/AmmannBeenkerNaturalIsolationObstruction.lean)
  - [`AmmannBeenkerNaturalCollectiveSpectrum.lean`](../SpectralGeometry/AmmannBeenkerNaturalCollectiveSpectrum.lean)
  - [`AmmannBeenkerNaturalDefectComparison.lean`](../SpectralGeometry/AmmannBeenkerNaturalDefectComparison.lean)
  - [`AmmannBeenkerNaturalRemoteControls.lean`](../SpectralGeometry/AmmannBeenkerNaturalRemoteControls.lean)
  - [`AmmannBeenkerNaturalControlSelectivity.lean`](../SpectralGeometry/AmmannBeenkerNaturalControlSelectivity.lean)
  - [`AmmannBeenkerNaturalControlNorms.lean`](../SpectralGeometry/AmmannBeenkerNaturalControlNorms.lean)
  - [`AmmannBeenkerNaturalPairDynamics.lean`](../SpectralGeometry/AmmannBeenkerNaturalPairDynamics.lean)
  - [`AmmannBeenkerNaturalPulseComposition.lean`](../SpectralGeometry/AmmannBeenkerNaturalPulseComposition.lean)
  - [`AmmannBeenkerNaturalExactPreparation.lean`](../SpectralGeometry/AmmannBeenkerNaturalExactPreparation.lean)
  - [`AmmannBeenkerNaturalFamilyDynamics.lean`](../SpectralGeometry/AmmannBeenkerNaturalFamilyDynamics.lean)
  - [`AmmannBeenkerNaturalTwoCellPreparation.lean`](../SpectralGeometry/AmmannBeenkerNaturalTwoCellPreparation.lean)
  - [`AmmannBeenkerNaturalFinitePreparation.lean`](../SpectralGeometry/AmmannBeenkerNaturalFinitePreparation.lean)
  - [`AmmannBeenkerNaturalStorage.lean`](../SpectralGeometry/AmmannBeenkerNaturalStorage.lean)
  - [`AmmannBeenkerNaturalDynamicalStability.lean`](../SpectralGeometry/AmmannBeenkerNaturalDynamicalStability.lean)
  - [`AmmannBeenkerNaturalQuadraticStability.lean`](../SpectralGeometry/AmmannBeenkerNaturalQuadraticStability.lean)
  - [`AmmannBeenkerNaturalLeakage.lean`](../SpectralGeometry/AmmannBeenkerNaturalLeakage.lean)
  - [`AmmannBeenkerNaturalBoundedEvolution.lean`](../SpectralGeometry/AmmannBeenkerNaturalBoundedEvolution.lean)
  - [`AmmannBeenkerNaturalFamilyProjection.lean`](../SpectralGeometry/AmmannBeenkerNaturalFamilyProjection.lean)
  - [`AmmannBeenkerNaturalFamilyStability.lean`](../SpectralGeometry/AmmannBeenkerNaturalFamilyStability.lean)
  - [`AmmannBeenkerNaturalPiecewiseEvolution.lean`](../SpectralGeometry/AmmannBeenkerNaturalPiecewiseEvolution.lean)
  - [`AmmannBeenkerNaturalLeakageCoupling.lean`](../SpectralGeometry/AmmannBeenkerNaturalLeakageCoupling.lean)
  - [`AmmannBeenkerNaturalSharpLeakage.lean`](../SpectralGeometry/AmmannBeenkerNaturalSharpLeakage.lean)
  - [`AmmannBeenkerNaturalLeakageSaturation.lean`](../SpectralGeometry/AmmannBeenkerNaturalLeakageSaturation.lean)
  - [`AmmannBeenkerNaturalRingProjection.lean`](../SpectralGeometry/AmmannBeenkerNaturalRingProjection.lean)
  - [`AmmannBeenkerNaturalGramCoupling.lean`](../SpectralGeometry/AmmannBeenkerNaturalGramCoupling.lean)
  - [`AmmannBeenkerNaturalOnsiteCoupling.lean`](../SpectralGeometry/AmmannBeenkerNaturalOnsiteCoupling.lean)
  - [`AmmannBeenkerNaturalRingNeighborhood.lean`](../SpectralGeometry/AmmannBeenkerNaturalRingNeighborhood.lean)
  - [`AmmannBeenkerNaturalWeightedEdges.lean`](../SpectralGeometry/AmmannBeenkerNaturalWeightedEdges.lean)
  - [`AmmannBeenkerNaturalEdgeResiduals.lean`](../SpectralGeometry/AmmannBeenkerNaturalEdgeResiduals.lean)
  - [`AmmannBeenkerNaturalEdgeCancellationAlgebra.lean`](../SpectralGeometry/AmmannBeenkerNaturalEdgeCancellationAlgebra.lean)
  - [`AmmannBeenkerNaturalEdgeTable.lean`](../SpectralGeometry/AmmannBeenkerNaturalEdgeTable.lean)
  - [`AmmannBeenkerNaturalEdgeRealization.lean`](../SpectralGeometry/AmmannBeenkerNaturalEdgeRealization.lean)
  - [`AmmannBeenkerNaturalJointCoupling.lean`](../SpectralGeometry/AmmannBeenkerNaturalJointCoupling.lean)
  - [`AmmannBeenkerNaturalLocalDefectProtection.lean`](../SpectralGeometry/AmmannBeenkerNaturalLocalDefectProtection.lean)
  - [`AmmannBeenkerNaturalProtectedCellCount.lean`](../SpectralGeometry/AmmannBeenkerNaturalProtectedCellCount.lean)
  - [`AmmannBeenkerNaturalProtectedCellPacking.lean`](../SpectralGeometry/AmmannBeenkerNaturalProtectedCellPacking.lean)
  - [`AmmannBeenkerNaturalProtectedCellDensity.lean`](../SpectralGeometry/AmmannBeenkerNaturalProtectedCellDensity.lean)
  - [`AmmannBeenkerNaturalProtectedEdgePacking.lean`](../SpectralGeometry/AmmannBeenkerNaturalProtectedEdgePacking.lean)
  - [`AmmannBeenkerCentralPatch.lean`](../SpectralGeometry/AmmannBeenkerCentralPatch.lean)
  - [`AmmannBeenkerCentralKernel.lean`](../SpectralGeometry/AmmannBeenkerCentralKernel.lean)
  - [`AmmannBeenkerCrossingMultiplicity.lean`](../SpectralGeometry/AmmannBeenkerCrossingMultiplicity.lean)
  - [`AmmannBeenkerCrossingGapCycle.lean`](../SpectralGeometry/AmmannBeenkerCrossingGapCycle.lean)
  - [`AmmannBeenkerCrossingGapFinite.lean`](../SpectralGeometry/AmmannBeenkerCrossingGapFinite.lean)
  - [`AmmannBeenkerCrossingGapOrthogonality.lean`](../SpectralGeometry/AmmannBeenkerCrossingGapOrthogonality.lean)

- **Bounded spectral errors and full zero-cluster certificates (2):**
  - [`InfiniteBoundedSpectralStability.lean`](../SpectralGeometry/InfiniteBoundedSpectralStability.lean)
  - [`InfiniteFullSpectralCluster.lean`](../SpectralGeometry/InfiniteFullSpectralCluster.lean)

- **Two-qubit tensor register (11; consolidated theorem 14):**
  - [`AmmannBeenkerTensorRegisterAlgebra.lean`](../SpectralGeometry/AmmannBeenkerTensorRegisterAlgebra.lean) — Lean/Mathlib verified
  - [`AmmannBeenkerTensorRegisterHilbert.lean`](../SpectralGeometry/AmmannBeenkerTensorRegisterHilbert.lean) — Lean/Mathlib verified
  - [`AmmannBeenkerTensorRegisterHamiltonian.lean`](../SpectralGeometry/AmmannBeenkerTensorRegisterHamiltonian.lean) — Lean/Mathlib verified
  - [`AmmannBeenkerTensorRegisterComplexification.lean`](../SpectralGeometry/AmmannBeenkerTensorRegisterComplexification.lean) — Lean/Mathlib verified
  - [`AmmannBeenkerTensorRegisterPairPlane.lean`](../SpectralGeometry/AmmannBeenkerTensorRegisterPairPlane.lean) — Lean/Mathlib verified
  - [`AmmannBeenkerTensorRegisterExchange.lean`](../SpectralGeometry/AmmannBeenkerTensorRegisterExchange.lean) — Lean/Mathlib verified
  - [`AmmannBeenkerTensorRegisterEvolution.lean`](../SpectralGeometry/AmmannBeenkerTensorRegisterEvolution.lean) — Lean/Mathlib verified
  - [`AmmannBeenkerTensorRegisterProtocol.lean`](../SpectralGeometry/AmmannBeenkerTensorRegisterProtocol.lean) — Lean/Mathlib verified
  - [`AmmannBeenkerTensorRegisterProductDynamics.lean`](../SpectralGeometry/AmmannBeenkerTensorRegisterProductDynamics.lean) — Lean/Mathlib verified
  - [`AmmannBeenkerTensorRegisterLocalTrajectories.lean`](../SpectralGeometry/AmmannBeenkerTensorRegisterLocalTrajectories.lean) — Lean/Mathlib verified
  - [`AmmannBeenkerTensorRegisterExactPreparation.lean`](../SpectralGeometry/AmmannBeenkerTensorRegisterExactPreparation.lean) — Lean/Mathlib verified

- **Arbitrary finite register (10; consolidated theorem 15):**
  - [`AmmannBeenkerFiniteRegisterInduction.lean`](../SpectralGeometry/AmmannBeenkerFiniteRegisterInduction.lean) — recursive full-space operator and product dynamics; Lean/Mathlib verified. See the [mathematical proof record](natural-finite-register-preparation.md#proof-development).
  - [`AmmannBeenkerFiniteRegisterBasis.lean`](../SpectralGeometry/AmmannBeenkerFiniteRegisterBasis.lean) — factorized inner product, product phase, orthonormal basis and dimension; Lean/Mathlib verified.
  - [`AmmannBeenkerFiniteRegisterInvariant.lean`](../SpectralGeometry/AmmannBeenkerFiniteRegisterInvariant.lean) — reducing computational span and actual Hamiltonian invariance; Lean/Mathlib verified.
  - [`AmmannBeenkerFiniteRegisterPreparation.lean`](../SpectralGeometry/AmmannBeenkerFiniteRegisterPreparation.lean) — exact ordered finite-register preparation and canonical evolution; Lean/Mathlib verified.
  - [`AmmannBeenkerFiniteRegisterOccupation.lean`](../SpectralGeometry/AmmannBeenkerFiniteRegisterOccupation.lean) — coordinate equivalence, ordered configuration support, occupation and measurement probabilities; Lean/Mathlib verified.
  - [`AmmannBeenkerFiniteRegisterPermutations.lean`](../SpectralGeometry/AmmannBeenkerFiniteRegisterPermutations.lean) — full-space coordinate permutation operators and orthogonality of distinct permuted planes; Lean/Mathlib verified.
  - [`AmmannBeenkerFiniteRegisterExchange.lean`](../SpectralGeometry/AmmannBeenkerFiniteRegisterExchange.lean) — normalized exchange encodings, character symmetry, isometry and dimension; Lean/Mathlib verified.
  - [`AmmannBeenkerFiniteRegisterIntertwining.lean`](../SpectralGeometry/AmmannBeenkerFiniteRegisterIntertwining.lean) — full-space Hamiltonian commutation with permutations and reducing exchange planes; Lean/Mathlib verified.
  - [`AmmannBeenkerFiniteRegisterExchangePreparation.lean`](../SpectralGeometry/AmmannBeenkerFiniteRegisterExchangePreparation.lean) — full-space propagator intertwining, exact exchange occupation and simultaneous preparation; Lean/Mathlib verified.
  - [`AmmannBeenkerFiniteRegisterExistence.lean`](../SpectralGeometry/AmmannBeenkerFiniteRegisterExistence.lean) — arbitrary-size certified geometry, logical coefficient extension and final exact preparation theorem; Lean/Mathlib verified.

- **Radial phase-controlled entanglement (6; consolidated theorem 16):**
  - [`AmmannBeenkerRadialParity.lean`](../SpectralGeometry/AmmannBeenkerRadialParity.lean) — exact radial parity decoder on actual vertex pairs; Lean/Mathlib verified, selected statements independently compared. See the [mathematical proof record](natural-radial-entanglement.md#proof-development).
  - [`AmmannBeenkerRadialInteraction.lean`](../SpectralGeometry/AmmannBeenkerRadialInteraction.lean) — bounded real diagonal finite-range interaction and exchange symmetry on the full pair Hilbert space; Lean/Mathlib verified, selected statements independently compared.
  - [`AmmannBeenkerRadialEncodedAction.lean`](../SpectralGeometry/AmmannBeenkerRadialEncodedAction.lean) — ring parity, sufficient interaction range, exact logical eigenvalues and reducing plane; Lean/Mathlib verified, selected statements independently compared.
  - [`AmmannBeenkerRadialPhaseEvolution.lean`](../SpectralGeometry/AmmannBeenkerRadialPhaseEvolution.lean) — operator eigenvector exponential, balanced input, exact modal coefficients, probabilities and support; Lean/Mathlib verified, selected statements independently compared.
  - [`AmmannBeenkerRadialConcurrence.lean`](../SpectralGeometry/AmmannBeenkerRadialConcurrence.lean) — pure logical concurrence, prescribed pulse duration and balanced input identity; Lean/Mathlib verified, selected statements independently compared.
  - [`AmmannBeenkerRadialEntanglement.lean`](../SpectralGeometry/AmmannBeenkerRadialEntanglement.lean) — interacting exchange-sector evolution, nonproduct witness and combined exact entanglement theorem; Lean/Mathlib verified, selected statements independently compared.

- **Parallel identical entangled pairs (1; consolidated theorem 17):**
  - [`AmmannBeenkerParallelPairGeometry.lean`](../SpectralGeometry/AmmannBeenkerParallelPairGeometry.lean) — paired finite-pattern recurrence, indexed family existence, fixed cutoff, identical logical energies and cross-pair vanishing (Lean/Mathlib verified); full finite-particle radial Hamiltonian, bounded self-adjointness and exchange intertwining (Lean/Mathlib verified); additive encoded energies, invariance and factorized basis phases (Lean/Mathlib verified); dark-input state expansion, measured amplitudes, exact occupation and exchange evolution (Lean/Mathlib verified); assembled `naturalParallelPairs_exact_preparation` and its certificate (Lean/Mathlib verified; selected statements independently compared). See the [mathematical proof record](natural-parallel-entangled-pairs.md#proof-development).

- **Theorem 18 — Exact independent single-qubit unitary control:**
  - [`AmmannBeenkerNaturalUnitaryEuler.lean`](../SpectralGeometry/AmmannBeenkerNaturalUnitaryEuler.lean) — special-unitary matrix synthesis and physical pulse-matrix identity verified with the 202-module research library; general unitary extension also verified with the 202-module research library.
  - [`AmmannBeenkerNaturalUnitaryDrift.lean`](../SpectralGeometry/AmmannBeenkerNaturalUnitaryDrift.lean) — zero-control free evolution and relative-unitary endpoint verified with the 203-module research library.
  - [`AmmannBeenkerFiniteRegisterUnitaryControl.lean`](../SpectralGeometry/AmmannBeenkerFiniteRegisterUnitaryControl.lean) — all-input factorization and selective ordered-register evolution verified with the 204-module research library.
  - [`AmmannBeenkerFiniteRegisterGate.lean`](../SpectralGeometry/AmmannBeenkerFiniteRegisterGate.lean) — local canonical trajectories and ordered-register endpoint on arbitrary coherent inputs verified with the 205-module research library.
  - [`AmmannBeenkerFiniteRegisterInteractionFrame.lean`](../SpectralGeometry/AmmannBeenkerFiniteRegisterInteractionFrame.lean) — physical free reference and compact ordered endpoint verified with the 206-module research library.
  - [`AmmannBeenkerFiniteRegisterExchangeGate.lean`](../SpectralGeometry/AmmannBeenkerFiniteRegisterExchangeGate.lean) — common selective gate for all three particle statistics and occupation preservation verified with the 207-module research library.
  - [`AmmannBeenkerFiniteRegisterGateResources.lean`](../SpectralGeometry/AmmannBeenkerFiniteRegisterGateResources.lean) — bounded synthesis for all three statistics and uniform local control resources verified with the 208-module consolidated library. The [standalone Palomar candidate for theorem 18](../palomar/natural-single-qubit-unitary-control/README.md) has also passed independent Comparator verification of all 49 selected statements with Lean default, NanoDa and con-ron; consolidated in Chapter 1 and registered as [PALOMAR-2026-12-08-000027 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-08-000027&version=1).

- **Theorem 19 — Exact programmable all-to-all two-qubit entangling control:**
  - [`AmmannBeenkerFiniteRegisterRadial.lean`](../SpectralGeometry/AmmannBeenkerFiniteRegisterRadial.lean) — fixed covering range, exact global radial action on ring words and arbitrary coherent phase law; the initial radial declarations passed full Lean/Mathlib checking at [`10352b57`](https://github.com/alexodas/spectral_geometry/actions/runs/48175969930); four-interval word-energy identities passed at [`2eeca56`](https://github.com/alexodas/spectral_geometry/actions/runs/48177111409); complementary residual-phase factorization passed at [`3cf0db3`](https://github.com/alexodas/spectral_geometry/actions/runs/48178682741); exact selective word-phase identity passed at [`818450e`](https://github.com/alexodas/spectral_geometry/actions/runs/48179781851); arbitrary-angle programming and radial timing passed at [`82452cd`](https://github.com/alexodas/spectral_geometry/actions/runs/48180558700); physical radial segment certificates and free-reference factorization passed at [`5740784`](https://github.com/alexodas/spectral_geometry/actions/runs/48182558265); common-clock local matrix identities passed at [`8cb31fc`](https://github.com/alexodas/spectral_geometry/actions/runs/48184379693); physical clock-corrected local block passed at [`172aada`](https://github.com/alexodas/spectral_geometry/actions/runs/48185423069); eight-block full-space endpoint composition passed at [`2129448`](https://github.com/alexodas/spectral_geometry/actions/runs/48186209698); arbitrary-angle physical endpoint existence in all statistics passed at [`afff08e`](https://github.com/alexodas/spectral_geometry/actions/runs/48186901495); full switched-path membership, norm and occupation passed at [`0e1f486`](https://github.com/alexodas/spectral_geometry/actions/runs/48187743786); continuity and physical segment equations passed at [`7deac0d`](https://github.com/alexodas/spectral_geometry/actions/runs/48189210014); reduced spectator density preservation passed at [`8ab669e`](https://github.com/alexodas/spectral_geometry/actions/runs/48190185226); fused CZ local block and phase identity passed at [`960489e`](https://github.com/alexodas/spectral_geometry/actions/runs/48192506437); physical CZ endpoint and reusable control trajectories passed at [`81b1726`](https://github.com/alexodas/spectral_geometry/actions/runs/48194457044); Hadamard and fused terminal CNOT algebra passed at [`9310b9f`](https://github.com/alexodas/spectral_geometry/actions/runs/48196231851); synchronized physical local superposition blocks passed at [`9aa3ee7`](https://github.com/alexodas/spectral_geometry/actions/runs/48196974797); complete directed CNOT endpoint passed at [`b5f4941`](https://github.com/alexodas/spectral_geometry/actions/runs/48198270948); full chronological CNOT trajectory passed at [`db53dfd`](https://github.com/alexodas/spectral_geometry/actions/runs/48198934978); CZ and CNOT spectator-density consequences passed at [`b672bbc`](https://github.com/alexodas/spectral_geometry/actions/runs/48199520902); unified statement of theorem 19 passed at [`f948e87`](https://github.com/alexodas/spectral_geometry/actions/runs/48200887055); sharper radial norm estimate passed at [`a8e8a6b`](https://github.com/alexodas/spectral_geometry/actions/runs/48201943905); the full 96-statement Comparator for theorem 19 passed with Lean, NanoDa and con-ron at [`ff3855f`](https://github.com/alexodas/spectral_geometry/actions/runs/48209122411); the compact 41-statement Challenge (959 lines, 64,053 bytes) in the [dedicated candidate package](../palomar/natural-selective-entangling-control/) passed with all three kernels at [`f4e8f9c`](https://github.com/alexodas/spectral_geometry/actions/runs/48211242264); internal scientific and documentation audit for theorem 19 complete; consolidated on the author's authorization and registered as [PALOMAR-2026-12-10-000050 (version 1)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-10-000050&version=1); independent scientific assessment remains open. The full verified snapshot is preserved at the immutable commit. See [the consolidated mathematical proof record](natural-selective-entangling-control.md). The historical verification counts for earlier theorems are unchanged.

### 4.2. Lean toolchain and build commands

[↑ Back to table of contents](../README.md#table-of-contents)

The project uses Lean 4 `v4.35.0` with its corresponding Mathlib version. Every module listed above is imported by the root entry point.

```bash
lake exe cache get
lake build SpectralGeometry B13Challenge B13Solution
```

The Lean and Mathlib versions are pinned by `lean-toolchain` and
`lake-manifest.json`. Run `lake update` only when intentionally updating
dependencies, not as part of routine verification. The active `B13Challenge.lean`
contains deliberate statement placeholders (`sorry`), and is judged
against the substantive proof modules by Comparator rather than being
treated as an independently proved library.

### 4.3. Palomar and independent statement verification

[↑ Back to table of contents](../README.md#table-of-contents)

The nineteen results are listed in the same order as in Chapter 1. The first nine, the twelfth through fourteenth, and the sixteenth through nineteenth are registered in the Palomar Registry. The tenth, eleventh and fifteenth are formally proved and independently compared but not registered. Sixteen of the nineteen results are registered.

#### 4.3.1. Exact multiplicity of the confined crossing

[Palomar package](../palomar/compact-crossing-multiplicity/) · [PALOMAR-2026-11-06-000012 (version 1)](https://palomar-registry.org/entry?id=PALOMAR-2026-11-06-000012&version=1).

#### 4.3.2. Signed spectral splitting under a single-edge perturbation

[Palomar package](../palomar/signed-bright-splitting/) · [PALOMAR-2026-11-23-000017 (version 1)](https://palomar-registry.org/entry?id=PALOMAR-2026-11-23-000017&version=1).

#### 4.3.3. Exact leakage-free preparation by coordinated controls

[Palomar package](../palomar/exact-leakage-free-preparation/) · [PALOMAR-2026-11-25-000001 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-25-000001&version=1).

#### 4.3.4. Spectral protection during coordinated control

[Palomar package](../palomar/spectral-protection-during-coordinated-control/) · [PALOMAR-2026-11-26-000015 (version 1)](https://palomar-registry.org/entry?id=PALOMAR-2026-11-26-000015&version=1).

#### 4.3.5. Exact protected preparation with arbitrarily weak controls

[Palomar package](../palomar/protected-exact-preparation/) · [PALOMAR-2026-11-27-000003 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-27-000003&version=1).

#### 4.3.6. Isolated double eigenvalue on the bounded plateau

[Palomar package](../palomar/plateau-isolated-double-eigenvalue/) · [PALOMAR-2026-11-27-000042 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-27-000042&version=1).

#### 4.3.7. Exact recurrence and replication of compact modes

[Palomar package](../palomar/recurrent-compact-mode-pairs/) · [PALOMAR-2026-11-27-000067 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-27-000067&version=1).

#### 4.3.8. Local completeness and infinite spectral multiplicity

[Palomar package](../palomar/natural-plateau-local-completeness/) · [PALOMAR-2026-11-28-000052 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-28-000052&version=1).

#### 4.3.9. Exact simultaneous leakage-free preparation

[Palomar package](../palomar/natural-finite-preparation/) · [PALOMAR-2026-11-28-000078 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-28-000078&version=1).

#### 4.3.10. Sharp gap-free leakage and exact saturation

[Palomar package](../palomar/natural-optimal-leakage/) — formally proved and independently compared; not registered in the Palomar Registry. The historical package's Lake targets are `Palomar10Challenge` and `Palomar10Solution`. Use the package's `comparator.json` and `formalization.yaml` paths from the repository root.

#### 4.3.11. Exact protection against localized defects

[Palomar candidate package](../palomar/natural-local-defect-protection/) · [Selected statements and proof details](natural-local-defect-protection.md#selected-statements) — formally proved and independently compared; not registered in the Palomar Registry. The historical package's Lake targets are `Palomar11Challenge` and `Palomar11Solution`. Use the package's `comparator.json` and `formalization.yaml` paths from the repository root. These historical packages remain available for explicit manual comparison; the current automated Comparator selection is theorem 19; all earlier packages remain preserved.

#### 4.3.12. Quantitative availability of protected cells

[Palomar package](../palomar/natural-quantitative-protected-cells/) · [Selected statements and proof details](natural-quantitative-protected-cells.md#selected-statements) · [PALOMAR-2026-11-30-000037 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-30-000037&version=1) — formally proved, independently compared and registered.

#### 4.3.13. Exact leakage coupling and local cancellation

[Palomar package](../palomar/natural-exact-leakage-coupling/) · [Selected statements and proof details](natural-exact-leakage-coupling.md#selected-statements) · [PALOMAR-2026-12-03-000037 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000037&version=1) — formally proved, independently compared and registered.

#### 4.3.14. Exact two-qubit product-state preparation

[Verification package](../palomar/natural-two-qubit-preparation/) · [Selected statements and proof details](natural-two-qubit-preparation.md#selected-statements) · [PALOMAR-2026-12-04-000089 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-04-000089&version=1) — formally proved, independently compared and registered. The full 184-module library and all 47 selected statements passed Lean/Mathlib and independent comparison using the Lean default, NanoDa and con-ron kernels. The separate Lake modules are `Palomar14Challenge` and `Palomar14Solution`.

#### 4.3.15. Exact finite-register product-state preparation

[Verification package](../palomar/natural-finite-register-preparation/) · [Selected statements and proof details](natural-finite-register-preparation.md#selected-statements) — formally proved and independently compared; not registered. All 194 substantive modules and 46 selected statements passed Lean/Mathlib and independent comparison using the Lean default, NanoDa and con-ron kernels. The separate Lake modules are `Palomar15Challenge` and `Palomar15Solution`.

#### 4.3.16. Exact radial phase-controlled entanglement

[Verification package](../palomar/natural-radial-entanglement/) · [Selected statements and proof details](natural-radial-entanglement.md#selected-statements) · [PALOMAR-2026-12-06-000024 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-06-000024&version=1) — formally proved, independently compared and registered. All 200 substantive modules and 54 selected statements passed Lean/Mathlib and independent comparison using Lean default, NanoDa and con-ron. The separate Lake modules are `Palomar16Challenge` and `Palomar16Solution`.

#### 4.3.17. Exact simultaneous preparation of identical entangled pairs

[Verification package](../palomar/natural-parallel-entangled-pairs/) · [Selected statements and proof details](natural-parallel-entangled-pairs.md#selected-statements) · [PALOMAR-2026-12-07-000025 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-07-000025&version=1) — formally proved, independently compared and registered. All 201 substantive modules and 45 selected statements passed Lean/Mathlib and independent comparison using Lean default, NanoDa and con-ron. The separate Lake modules are `Palomar17Challenge` and `Palomar17Solution`.

#### 4.3.18. Exact independent single-qubit unitary control

[Verification package](../palomar/natural-single-qubit-unitary-control/) · [Selected statements and proof details](natural-single-qubit-unitary-control.md#selected-statements) · [PALOMAR-2026-12-08-000027 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-08-000027&version=1) — formally proved, independently compared and registered. All 208 substantive modules and 49 selected statements passed full Lean/Mathlib and independent comparison using Lean default, NanoDa and con-ron. The separate Lake modules are `Palomar18Challenge` and `Palomar18Solution`.

#### 4.3.19. Exact programmable all-to-all two-qubit entangling control

[Verification package](../palomar/natural-selective-entangling-control/) · [Selected statements and proof details](natural-selective-entangling-control.md#selected-statements) · [PALOMAR-2026-12-10-000050 (version 1)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-10-000050&version=1) — formally proved, independently compared and registered. All 209 substantive modules passed full Lean/Mathlib checking. The [96-statement research Comparator](https://github.com/alexodas/spectral_geometry/actions/runs/48209122411) and [41-statement compact Comparator](https://github.com/alexodas/spectral_geometry/actions/runs/48211242264) passed with Lean default, NanoDa and con-ron. The immutable [extended snapshot](https://github.com/alexodas/spectral_geometry/tree/ff3855f089c2ff54a6708db91d61740fd93dfb92/palomar/natural-selective-entangling-control) and [compact snapshot](https://github.com/alexodas/spectral_geometry/tree/f4e8f9c87c34d50694e454f5f11b6579087c6a57/palomar/natural-selective-entangling-control) preserve both exact selections. The compact Challenge imports Mathlib only, has 959 lines and 64,053 UTF-8 bytes, and uses Lake modules `B13Challenge` and `B13Solution`. The permitted axioms are `propext`, `Quot.sound` and `Classical.choice`. The internal audit passed [its verification run](https://github.com/alexodas/spectral_geometry/actions/runs/48212932307). Independent scientific assessment remains separate from registry registration.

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
establish mathematical novelty or scientific importance.

### 4.5. Running independent verification

[↑ Back to table of contents](../README.md#table-of-contents)

To run the independent statement comparison on a supported Linux runner
with Bubblewrap configured, execute:

```bash
python3 scripts/check-unified-comparator.py
bash scripts/verify-comparator.sh palomar/natural-selective-entangling-control/comparator.json
```

The automated verification workflow checks the complete Lean library and performs packaging, metadata and independent Lean, NanoDa and con-ron comparison of the **selected theorem 19** Challenge statements. The root metadata copy has been removed; each candidate's metadata is canonical in its own package. Comparator-only iterations on the dedicated research branch can reuse a previous successful proof check only when the complete proof inputs are unchanged.
Historical comparison packages are preserved for explicit manual use.
Cached pinned dependencies and compiled artifacts speed up verification
without replacing verification of changed proof inputs or independent comparison. The workflow
configuration documents the operational details.

