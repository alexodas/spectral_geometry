#!/usr/bin/env python3
"""Audit the active Mathlib-only Challenge and per-theorem Palomar configs.

This is a static packaging gate; the full Lean build and Comparator
perform actual kernel checking and independent statement comparison.
The prior unsubmitted dark/bright package is preserved as an archive.
"""
import json
import pathlib
import re
import sys

root = pathlib.Path(__file__).resolve().parent.parent
errors = []
challenge = root / "Challenge.lean"
solution = root / "Solution.lean"
config_path = root / "palomar/natural-exact-leakage-coupling/comparator.json"
archived_config_path = root / "palomar/dark-bright/comparator.json"
try:
    statement = challenge.read_text(encoding="utf-8")
    config = json.loads(config_path.read_text(encoding="utf-8"))
    metadata = json.loads((config_path.parent / "formalization.yaml").read_text(encoding="utf-8"))
    solution_text = solution.read_text(encoding="utf-8")
except (OSError, UnicodeError, ValueError) as error:
    print(f"Comparator packaging error: {error}", file=sys.stderr)
    sys.exit(1)

# Each candidate keeps its Comparator in its own Palomar directory.
# The root Comparator is intentionally absent.
if (root / "comparator.json").exists():
    errors.append("Root comparator.json must not exist")
per_theorem_configs = sorted(path.relative_to(root).as_posix()
    for path in (root / "palomar").glob("*/comparator.json"))
if per_theorem_configs != [
    "palomar/compact-crossing-multiplicity/comparator.json",
    "palomar/dark-bright/comparator.json",
    "palomar/exact-leakage-free-preparation/comparator.json",
    "palomar/natural-exact-leakage-coupling/comparator.json",
    "palomar/natural-finite-preparation/comparator.json",
    "palomar/natural-finite-register-preparation/comparator.json",
    "palomar/natural-local-defect-protection/comparator.json",
    "palomar/natural-optimal-leakage/comparator.json",
    "palomar/natural-parallel-entangled-pairs/comparator.json",
    "palomar/natural-plateau-local-completeness/comparator.json",
    "palomar/natural-quantitative-protected-cells/comparator.json",
    "palomar/natural-radial-entanglement/comparator.json",
    "palomar/natural-selective-entangling-control/comparator.json",
    "palomar/natural-single-qubit-unitary-control/comparator.json",
    "palomar/natural-two-qubit-preparation/comparator.json",
    "palomar/plateau-isolated-double-eigenvalue/comparator.json",
    "palomar/protected-exact-preparation/comparator.json",
    "palomar/recurrent-compact-mode-pairs/comparator.json",
    "palomar/signed-bright-splitting/comparator.json",
    "palomar/spectral-protection-during-coordinated-control/comparator.json",
]:
    errors.append("Expected preserved predecessor Comparators and the active exact-leakage Comparator")
try:
    archived_config = json.loads(archived_config_path.read_text(encoding="utf-8"))
    old_target = "SpectralGeometry.AmmannBeenker.crossingOneEdgeDarkBrightResponse"
    if archived_config.get("theorem_names", [])[-1:] != [old_target]:
        errors.append("Historical dark-bright Comparator target must be preserved")
    if archived_config.get("challenge_module") != "Challenge" or archived_config.get("solution_module") != "Solution":
        errors.append("Historical dark-bright Comparator module names changed")
    if not (root / "palomar/dark-bright/Challenge.lean").is_file():
        errors.append("Historical dark-bright Challenge snapshot is missing")
    if not (root / "palomar/dark-bright/Solution.lean").is_file():
        errors.append("Historical dark-bright Solution snapshot is missing")
except (OSError, UnicodeError, ValueError) as error:
    errors.append(f"Cannot inspect historical Comparator archive: {error}")

# Preserve the exact first registered crossing-multiplicity package.
first = root / "palomar/compact-crossing-multiplicity"
for filename in ("Challenge.lean", "Solution.lean", "formalization.yaml", "comparator.json"):
    if not (first / filename).is_file():
        errors.append(f"Registered first snapshot missing: {filename}")
try:
    first_cfg = json.loads((first / "comparator.json").read_text(encoding="utf-8"))
    if first_cfg.get("theorem_names", []) != [
        "SpectralGeometry.AmmannBeenker.admitted_zero",
        "SpectralGeometry.AmmannBeenker.mate_involutive",
        "SpectralGeometry.AmmannBeenker.centralLift_admitted",
        "SpectralGeometry.AmmannBeenker.crossing_eigenvector_representation",
        "SpectralGeometry.AmmannBeenker.crossingEigenspace_finrank",
    ]:
        errors.append("Registered first theorem selection must be preserved")
    if first_cfg.get("challenge_module") != "Challenge" or first_cfg.get("solution_module") != "Solution":
        errors.append("Registered first Comparator module names changed")
except (OSError, UnicodeError, ValueError) as error:
    errors.append(f"Cannot inspect registered first Comparator: {error}")

if config.get("challenge_module") != "Challenge" or config.get("solution_module") != "Solution":
    errors.append("Comparator must use root Challenge and Solution modules")
namespace = "SpectralGeometry.AmmannBeenker"
proof_module = "SpectralGeometry.AmmannBeenkerNaturalJointCoupling"
# Preserve the previous spectral certificates and select the new preparation statements.
previous_sources = {
    "SpectralGeometry.AmmannBeenker.admitted_zero": "SpectralGeometry.AmmannBeenkerCutProject",
    "SpectralGeometry.AmmannBeenker.mate_involutive": "SpectralGeometry.AmmannBeenkerGraph",
    "SpectralGeometry.AmmannBeenker.compactA_mem_domain": "SpectralGeometry.AmmannBeenkerCompactModes",
    "SpectralGeometry.AmmannBeenker.compactB_mem_domain": "SpectralGeometry.AmmannBeenkerCompactModes",
    "SpectralGeometry.AmmannBeenker.centralLift_admitted": "SpectralGeometry.AmmannBeenkerCentralPatch",
    "SpectralGeometry.AmmannBeenker.coordinatedRingPair_adjacent": "SpectralGeometry.AmmannBeenkerCoordinatedRingControl",
    "SpectralGeometry.AmmannBeenker.coordinatedRing_disjoint": "SpectralGeometry.AmmannBeenkerCoordinatedRingControl",
    "SpectralGeometry.AmmannBeenker.coordinatedRing_matching": "SpectralGeometry.AmmannBeenkerCoordinatedRingControl",
    "SpectralGeometry.AmmannBeenker.coordinatedLevelRadius_eq_zero_iff": "SpectralGeometry.AmmannBeenkerCoordinatedAxisDynamics",
    "SpectralGeometry.AmmannBeenker.coordinatedPlane_eigenvalue_iff": "SpectralGeometry.AmmannBeenkerCoordinatedAxisDynamics",
    "SpectralGeometry.AmmannBeenker.coordinatedHamiltonian_plane_commutes": "SpectralGeometry.AmmannBeenkerCoordinatedAxisDynamics",
    "SpectralGeometry.AmmannBeenker.coordinatedHamiltonian_complement_commutes": "SpectralGeometry.AmmannBeenkerCoordinatedAxisDynamics",
    "SpectralGeometry.AmmannBeenker.coordinatedCluster_centered_condition_of_budget": "SpectralGeometry.AmmannBeenkerCoordinatedAxisDynamics",
    "SpectralGeometry.AmmannBeenker.coordinatedCluster_centered_gap_ge": "SpectralGeometry.AmmannBeenkerCoordinatedAxisDynamics",
    "SpectralGeometry.AmmannBeenker.coordinatedCluster_centered_isolation": "SpectralGeometry.AmmannBeenkerCoordinatedAxisDynamics",
    "SpectralGeometry.AmmannBeenker.coordinatedDurationAngle_scaled": "SpectralGeometry.AmmannBeenkerCoordinatedVariableDuration",
    "SpectralGeometry.AmmannBeenker.coordinatedProtocolStretch_bounds": "SpectralGeometry.AmmannBeenkerCoordinatedProtectedPreparation",
    "SpectralGeometry.AmmannBeenker.coordinatedProtectedSetting_of_budget": "SpectralGeometry.AmmannBeenkerCoordinatedProtectedPreparation",
    "SpectralGeometry.AmmannBeenker.coordinatedProtocol_protected_exact_preparation": "SpectralGeometry.AmmannBeenkerCoordinatedProtectedPreparation",
}

sixth_sources = {
    "SpectralGeometry.AmmannBeenker.admitted_zero": "SpectralGeometry.AmmannBeenkerCutProject",
    "SpectralGeometry.AmmannBeenker.finite_norm_sublevel": "SpectralGeometry.AmmannBeenkerCutProject",
    "SpectralGeometry.AmmannBeenker.mate_involutive": "SpectralGeometry.AmmannBeenkerGraph",
    "SpectralGeometry.AmmannBeenker.canonicalPlateauHeight_ge_five": "SpectralGeometry.AmmannBeenkerPlateauOperator",
    "SpectralGeometry.AmmannBeenker.canonicalPlateauPotential_outside": "SpectralGeometry.AmmannBeenkerPlateauOperator",
    "SpectralGeometry.AmmannBeenker.plateauPotential_normalized_norm_le": "SpectralGeometry.AmmannBeenkerPlateauOperator",
    "SpectralGeometry.AmmannBeenker.sector_card": "SpectralGeometry.AmmannBeenkerCentralPatch",
    "SpectralGeometry.AmmannBeenker.compactA_inner_self": "SpectralGeometry.AmmannBeenkerCompactStates",
    "SpectralGeometry.AmmannBeenker.compactB_inner_self": "SpectralGeometry.AmmannBeenkerCompactStates",
    "SpectralGeometry.AmmannBeenker.compactA_inner_compactB": "SpectralGeometry.AmmannBeenkerCompactStates",
    "SpectralGeometry.AmmannBeenker.plateauHamiltonian_realSpectrum_gap": "SpectralGeometry.AmmannBeenkerPlateauSpectrum",
    "SpectralGeometry.AmmannBeenker.canonicalPlateauDefect_zero_outside": "SpectralGeometry.AmmannBeenkerPlateauBulk",
    "SpectralGeometry.AmmannBeenker.canonicalPlateau_isolated_double_eigenvalue": "SpectralGeometry.AmmannBeenkerPlateauBulk"
}
seventh_sources = {
    "SpectralGeometry.AmmannBeenker.admitted_zero": "SpectralGeometry.AmmannBeenkerCutProject",
    "SpectralGeometry.AmmannBeenker.mate_involutive": "SpectralGeometry.AmmannBeenkerGraph",
    "SpectralGeometry.AmmannBeenker.interaction_apply": "SpectralGeometry.AmmannBeenkerGraph",
    "SpectralGeometry.AmmannBeenker.centralLift_admitted": "SpectralGeometry.AmmannBeenkerCentralPatch",
    "SpectralGeometry.AmmannBeenker.centralPatch_card": "SpectralGeometry.AmmannBeenkerCentralPatch",
    "SpectralGeometry.AmmannBeenker.internal_window_boundary_avoided": "SpectralGeometry.AmmannBeenkerPatchRecurrence",
    "SpectralGeometry.AmmannBeenker.finite_pattern_recurrence": "SpectralGeometry.AmmannBeenkerPatchRecurrence",
    "SpectralGeometry.AmmannBeenker.finite_pattern_disjoint_copies": "SpectralGeometry.AmmannBeenkerPatchRecurrence",
    "SpectralGeometry.AmmannBeenker.central_recurrence_neighbors_exact": "SpectralGeometry.AmmannBeenkerPatchNeighborhood",
    "SpectralGeometry.AmmannBeenker.central_recurrence_disjoint_copies": "SpectralGeometry.AmmannBeenkerPatchNeighborhood",
    "SpectralGeometry.AmmannBeenker.central_translate_eigenvector": "SpectralGeometry.AmmannBeenkerTranslatedModes",
    "SpectralGeometry.AmmannBeenker.translatedCompactA_eigenvector": "SpectralGeometry.AmmannBeenkerTranslatedModes",
    "SpectralGeometry.AmmannBeenker.translatedCompactB_eigenvector": "SpectralGeometry.AmmannBeenkerTranslatedModes",
    "SpectralGeometry.AmmannBeenker.translatedCompact_inner_products": "SpectralGeometry.AmmannBeenkerReplicatedPairs",
    "SpectralGeometry.AmmannBeenker.central_translate_support": "SpectralGeometry.AmmannBeenkerReplicatedPairs",
    "SpectralGeometry.AmmannBeenker.exact_recurrent_compact_mode_pairs": "SpectralGeometry.AmmannBeenkerReplicatedPairs",
}
eighth_sources = {
    "SpectralGeometry.AmmannBeenker.admitted_zero": "SpectralGeometry.AmmannBeenkerCutProject",
    "SpectralGeometry.AmmannBeenker.finite_norm_sublevel": "SpectralGeometry.AmmannBeenkerCutProject",
    "SpectralGeometry.AmmannBeenker.mate_involutive": "SpectralGeometry.AmmannBeenkerGraph",
    "SpectralGeometry.AmmannBeenker.canonicalPlateauHeight_ge_five": "SpectralGeometry.AmmannBeenkerPlateauOperator",
    "SpectralGeometry.AmmannBeenker.plateauPotential_normalized_norm_le": "SpectralGeometry.AmmannBeenkerPlateauOperator",
    "SpectralGeometry.AmmannBeenker.centralLift_admitted": "SpectralGeometry.AmmannBeenkerCentralPatch",
    "SpectralGeometry.AmmannBeenker.centralPatch_card": "SpectralGeometry.AmmannBeenkerCentralPatch",
    "SpectralGeometry.AmmannBeenker.translatedCompactA_eigenvector": "SpectralGeometry.AmmannBeenkerTranslatedModes",
    "SpectralGeometry.AmmannBeenker.translatedCompactB_eigenvector": "SpectralGeometry.AmmannBeenkerTranslatedModes",
    "SpectralGeometry.AmmannBeenker.canonicalPlateau_eq_bulk_of_exterior_support": "SpectralGeometry.AmmannBeenkerNaturalPlateauPairs",
    "SpectralGeometry.AmmannBeenker.naturalPlateauPair_eigenvectors": "SpectralGeometry.AmmannBeenkerNaturalPlateauPairs",
    "SpectralGeometry.AmmannBeenker.exact_recurrent_natural_plateau_pairs": "SpectralGeometry.AmmannBeenkerNaturalPlateauPairs",
    "SpectralGeometry.AmmannBeenker.naturalCell_supported_eigenvector_classification": "SpectralGeometry.AmmannBeenkerNaturalCellCompleteness",
    "SpectralGeometry.AmmannBeenker.naturalRemoteCell_card": "SpectralGeometry.AmmannBeenkerNaturalRemoteCompleteness",
    "SpectralGeometry.AmmannBeenker.naturalRemoteCell_plateau_classification": "SpectralGeometry.AmmannBeenkerNaturalRemoteCompleteness",
    "SpectralGeometry.AmmannBeenker.canonicalPlateau_natural_eigenspaces_infinite": "SpectralGeometry.AmmannBeenkerNaturalMultiplicity",
    "SpectralGeometry.AmmannBeenker.plateauBulk_natural_eigenspaces_infinite": "SpectralGeometry.AmmannBeenkerNaturalMultiplicity",
    "SpectralGeometry.AmmannBeenker.naturalPlateauPair_orthogonal_partners": "SpectralGeometry.AmmannBeenkerNaturalIsolationObstruction",
    "SpectralGeometry.AmmannBeenker.naturalPlateauPair_no_individual_residual_gap": "SpectralGeometry.AmmannBeenkerNaturalIsolationObstruction",
    "SpectralGeometry.AmmannBeenker.plateauBulk_collectiveResidualBound_iff": "SpectralGeometry.AmmannBeenkerNaturalCollectiveSpectrum",
    "SpectralGeometry.AmmannBeenker.canonicalPlateau_collectiveResidualBound_le": "SpectralGeometry.AmmannBeenkerNaturalCollectiveSpectrum",
    "SpectralGeometry.AmmannBeenker.canonicalPlateau_eigenspace_bound_outside_bulk": "SpectralGeometry.AmmannBeenkerNaturalDefectComparison",
}
ninth_sources = {
    "SpectralGeometry.AmmannBeenker.admitted_zero": "SpectralGeometry.AmmannBeenkerCutProject",
    "SpectralGeometry.AmmannBeenker.finite_norm_sublevel": "SpectralGeometry.AmmannBeenkerCutProject",
    "SpectralGeometry.AmmannBeenker.mate_involutive": "SpectralGeometry.AmmannBeenkerGraph",
    "SpectralGeometry.AmmannBeenker.canonicalPlateauHeight_ge_five": "SpectralGeometry.AmmannBeenkerPlateauOperator",
    "SpectralGeometry.AmmannBeenker.plateauPotential_normalized_norm_le": "SpectralGeometry.AmmannBeenkerPlateauOperator",
    "SpectralGeometry.AmmannBeenker.centralLift_admitted": "SpectralGeometry.AmmannBeenkerCentralPatch",
    "SpectralGeometry.AmmannBeenker.centralPatch_card": "SpectralGeometry.AmmannBeenkerCentralPatch",
    "SpectralGeometry.AmmannBeenker.translatedCompactA_eigenvector": "SpectralGeometry.AmmannBeenkerTranslatedModes",
    "SpectralGeometry.AmmannBeenker.translatedCompactB_eigenvector": "SpectralGeometry.AmmannBeenkerTranslatedModes",
    "SpectralGeometry.AmmannBeenker.canonicalPlateau_eq_bulk_of_exterior_support": "SpectralGeometry.AmmannBeenkerNaturalPlateauPairs",
    "SpectralGeometry.AmmannBeenker.naturalPlateauPair_eigenvectors": "SpectralGeometry.AmmannBeenkerNaturalPlateauPairs",
    "SpectralGeometry.AmmannBeenker.exact_recurrent_natural_plateau_pairs": "SpectralGeometry.AmmannBeenkerNaturalPlateauPairs",
    "SpectralGeometry.AmmannBeenker.naturalRemoteCell_card": "SpectralGeometry.AmmannBeenkerNaturalRemoteCompleteness",
    "SpectralGeometry.AmmannBeenker.naturalRemoteRing_adjacent": "SpectralGeometry.AmmannBeenkerNaturalRemoteControls",
    "SpectralGeometry.AmmannBeenker.naturalRemoteRing_matching": "SpectralGeometry.AmmannBeenkerNaturalRemoteControls",
    "SpectralGeometry.AmmannBeenker.naturalFamilyHamiltonian_isSelfAdjoint": "SpectralGeometry.AmmannBeenkerNaturalControlSelectivity",
    "SpectralGeometry.AmmannBeenker.naturalFamilyHamiltonian_pair_action": "SpectralGeometry.AmmannBeenkerNaturalControlSelectivity",
    "SpectralGeometry.AmmannBeenker.naturalFamilyHamiltonian_central_action": "SpectralGeometry.AmmannBeenkerNaturalControlSelectivity",
    "SpectralGeometry.AmmannBeenker.naturalFamilyHamiltonian_remote_complement": "SpectralGeometry.AmmannBeenkerNaturalControlSelectivity",
    "SpectralGeometry.AmmannBeenker.naturalFamilyHamiltonian_central_complement": "SpectralGeometry.AmmannBeenkerNaturalControlSelectivity",
    "SpectralGeometry.AmmannBeenker.naturalRemoteMatching_opNorm": "SpectralGeometry.AmmannBeenkerNaturalControlNorms",
    "SpectralGeometry.AmmannBeenker.naturalRemoteOnsite_opNorm": "SpectralGeometry.AmmannBeenkerNaturalControlNorms",
    "SpectralGeometry.AmmannBeenker.naturalRemotePerturbation_norm_le": "SpectralGeometry.AmmannBeenkerNaturalControlNorms",
    "SpectralGeometry.AmmannBeenker.naturalProtocol_exact_preparation": "SpectralGeometry.AmmannBeenkerNaturalExactPreparation",
    "SpectralGeometry.AmmannBeenker.naturalFamily_spectator_solvesAt": "SpectralGeometry.AmmannBeenkerNaturalFamilyDynamics",
    "SpectralGeometry.AmmannBeenker.naturalFinite_weight": "SpectralGeometry.AmmannBeenkerNaturalFinitePreparation",
    "SpectralGeometry.AmmannBeenker.naturalFinite_exact_preparation": "SpectralGeometry.AmmannBeenkerNaturalFinitePreparation",
}
tenth_sources = {
    "SpectralGeometry.AmmannBeenker.admitted_zero": "SpectralGeometry.AmmannBeenkerCutProject",
    "SpectralGeometry.AmmannBeenker.finite_norm_sublevel": "SpectralGeometry.AmmannBeenkerCutProject",
    "SpectralGeometry.AmmannBeenker.mate_involutive": "SpectralGeometry.AmmannBeenkerGraph",
    "SpectralGeometry.AmmannBeenker.canonicalPlateauHeight_ge_five": "SpectralGeometry.AmmannBeenkerPlateauOperator",
    "SpectralGeometry.AmmannBeenker.plateauPotential_normalized_norm_le": "SpectralGeometry.AmmannBeenkerPlateauOperator",
    "SpectralGeometry.AmmannBeenker.centralLift_admitted": "SpectralGeometry.AmmannBeenkerCentralPatch",
    "SpectralGeometry.AmmannBeenker.centralPatch_card": "SpectralGeometry.AmmannBeenkerCentralPatch",
    "SpectralGeometry.AmmannBeenker.translatedCompactA_eigenvector": "SpectralGeometry.AmmannBeenkerTranslatedModes",
    "SpectralGeometry.AmmannBeenker.translatedCompactB_eigenvector": "SpectralGeometry.AmmannBeenkerTranslatedModes",
    "SpectralGeometry.AmmannBeenker.canonicalPlateau_eq_bulk_of_exterior_support": "SpectralGeometry.AmmannBeenkerNaturalPlateauPairs",
    "SpectralGeometry.AmmannBeenker.naturalPlateauPair_eigenvectors": "SpectralGeometry.AmmannBeenkerNaturalPlateauPairs",
    "SpectralGeometry.AmmannBeenker.exact_recurrent_natural_plateau_pairs": "SpectralGeometry.AmmannBeenkerNaturalPlateauPairs",
    "SpectralGeometry.AmmannBeenker.naturalFamilyHamiltonian_isSelfAdjoint": "SpectralGeometry.AmmannBeenkerNaturalControlSelectivity",
    "SpectralGeometry.AmmannBeenker.naturalFamilyProjection_symmetric": "SpectralGeometry.AmmannBeenkerNaturalFamilyProjection",
    "SpectralGeometry.AmmannBeenker.naturalFamilyProjection_idempotent": "SpectralGeometry.AmmannBeenkerNaturalFamilyProjection",
    "SpectralGeometry.AmmannBeenker.naturalFamilyProjection_commute": "SpectralGeometry.AmmannBeenkerNaturalFamilyProjection",
    "SpectralGeometry.AmmannBeenker.naturalBoundedEvolution_solvesAt": "SpectralGeometry.AmmannBeenkerNaturalBoundedEvolution",
    "SpectralGeometry.AmmannBeenker.naturalBoundedEvolution_weight": "SpectralGeometry.AmmannBeenkerNaturalBoundedEvolution",
    "SpectralGeometry.AmmannBeenker.naturalPiecewiseTrajectory_continuous": "SpectralGeometry.AmmannBeenkerNaturalPiecewiseEvolution",
    "SpectralGeometry.AmmannBeenker.naturalPiecewiseTrajectory_solvesAt": "SpectralGeometry.AmmannBeenkerNaturalPiecewiseEvolution",
    "SpectralGeometry.AmmannBeenker.naturalPiecewiseTrajectory_weight": "SpectralGeometry.AmmannBeenkerNaturalPiecewiseEvolution",
    "SpectralGeometry.AmmannBeenker.naturalLeakageCoupling_norm_le": "SpectralGeometry.AmmannBeenkerNaturalLeakageCoupling",
    "SpectralGeometry.AmmannBeenker.naturalPiecewiseTrajectory_leakage_deriv_bound": "SpectralGeometry.AmmannBeenkerNaturalLeakageCoupling",
    "SpectralGeometry.AmmannBeenker.naturalPiecewiseTrajectory_zero_coupling": "SpectralGeometry.AmmannBeenkerNaturalLeakageCoupling",
    "SpectralGeometry.AmmannBeenker.naturalPiecewiseTrajectory_angle_increment": "SpectralGeometry.AmmannBeenkerNaturalSharpLeakage",
    "SpectralGeometry.AmmannBeenker.naturalPiecewiseTrajectory_sharp_leakage_and_retention": "SpectralGeometry.AmmannBeenkerNaturalSharpLeakage",
    "SpectralGeometry.AmmannBeenker.naturalLeakageExchange_range_iff": "SpectralGeometry.AmmannBeenkerNaturalLeakageSaturation",
    "SpectralGeometry.AmmannBeenker.naturalExchange_singleton_projection": "SpectralGeometry.AmmannBeenkerNaturalLeakageSaturation",
    "SpectralGeometry.AmmannBeenker.naturalExchange_recurrent_partner": "SpectralGeometry.AmmannBeenkerNaturalLeakageSaturation",
    "SpectralGeometry.AmmannBeenker.naturalExchangeTrajectory_eq_evolution": "SpectralGeometry.AmmannBeenkerNaturalLeakageSaturation",
    "SpectralGeometry.AmmannBeenker.naturalExchange_exact_saturation": "SpectralGeometry.AmmannBeenkerNaturalLeakageSaturation"
}
eleventh_sources = {
    "SpectralGeometry.AmmannBeenker.admitted_zero": "SpectralGeometry.AmmannBeenkerCutProject",
    "SpectralGeometry.AmmannBeenker.finite_norm_sublevel": "SpectralGeometry.AmmannBeenkerCutProject",
    "SpectralGeometry.AmmannBeenker.mate_involutive": "SpectralGeometry.AmmannBeenkerGraph",
    "SpectralGeometry.AmmannBeenker.canonicalPlateauHeight_ge_five": "SpectralGeometry.AmmannBeenkerPlateauOperator",
    "SpectralGeometry.AmmannBeenker.plateauPotential_normalized_norm_le": "SpectralGeometry.AmmannBeenkerPlateauOperator",
    "SpectralGeometry.AmmannBeenker.centralLift_admitted": "SpectralGeometry.AmmannBeenkerCentralPatch",
    "SpectralGeometry.AmmannBeenker.centralPatch_card": "SpectralGeometry.AmmannBeenkerCentralPatch",
    "SpectralGeometry.AmmannBeenker.translatedCompactA_eigenvector": "SpectralGeometry.AmmannBeenkerTranslatedModes",
    "SpectralGeometry.AmmannBeenker.translatedCompactB_eigenvector": "SpectralGeometry.AmmannBeenkerTranslatedModes",
    "SpectralGeometry.AmmannBeenker.canonicalPlateau_eq_bulk_of_exterior_support": "SpectralGeometry.AmmannBeenkerNaturalPlateauPairs",
    "SpectralGeometry.AmmannBeenker.naturalPlateauPair_eigenvectors": "SpectralGeometry.AmmannBeenkerNaturalPlateauPairs",
    "SpectralGeometry.AmmannBeenker.exact_recurrent_natural_plateau_pairs": "SpectralGeometry.AmmannBeenkerNaturalPlateauPairs",
    "SpectralGeometry.AmmannBeenker.naturalFamilyHamiltonian_isSelfAdjoint": "SpectralGeometry.AmmannBeenkerNaturalControlSelectivity",
    "SpectralGeometry.AmmannBeenker.naturalFamilyProjection_symmetric": "SpectralGeometry.AmmannBeenkerNaturalFamilyProjection",
    "SpectralGeometry.AmmannBeenker.naturalFamilyProjection_idempotent": "SpectralGeometry.AmmannBeenkerNaturalFamilyProjection",
    "SpectralGeometry.AmmannBeenker.naturalFamilyProjection_commute": "SpectralGeometry.AmmannBeenkerNaturalFamilyProjection",
    "SpectralGeometry.AmmannBeenker.naturalBoundedEvolution_solvesAt": "SpectralGeometry.AmmannBeenkerNaturalBoundedEvolution",
    "SpectralGeometry.AmmannBeenker.naturalBoundedEvolution_weight": "SpectralGeometry.AmmannBeenkerNaturalBoundedEvolution",
    "SpectralGeometry.AmmannBeenker.naturalPiecewiseTrajectory_continuous": "SpectralGeometry.AmmannBeenkerNaturalPiecewiseEvolution",
    "SpectralGeometry.AmmannBeenker.naturalPiecewiseTrajectory_solvesAt": "SpectralGeometry.AmmannBeenkerNaturalPiecewiseEvolution",
    "SpectralGeometry.AmmannBeenker.naturalPiecewiseTrajectory_weight": "SpectralGeometry.AmmannBeenkerNaturalPiecewiseEvolution",
    "SpectralGeometry.AmmannBeenker.naturalPiecewiseTrajectory_zero_coupling": "SpectralGeometry.AmmannBeenkerNaturalLeakageCoupling",
    "SpectralGeometry.AmmannBeenker.naturalLocalizedDefect_zero_of_vanish": "SpectralGeometry.AmmannBeenkerNaturalLocalDefectProtection",
    "SpectralGeometry.AmmannBeenker.naturalRemoteCell_avoids_defect_of_far": "SpectralGeometry.AmmannBeenkerNaturalLocalDefectProtection",
    "SpectralGeometry.AmmannBeenker.naturalLocalizedDefect_zero_of_cell_avoids": "SpectralGeometry.AmmannBeenkerNaturalLocalDefectProtection",
    "SpectralGeometry.AmmannBeenker.naturalLocalizedDefect_family_annihilation": "SpectralGeometry.AmmannBeenkerNaturalLocalDefectProtection",
    "SpectralGeometry.AmmannBeenker.exact_recurrent_natural_defect_free_families": "SpectralGeometry.AmmannBeenkerNaturalLocalDefectProtection",
    "SpectralGeometry.AmmannBeenker.naturalLeakageCoupling_eq_zero_of_annihilation": "SpectralGeometry.AmmannBeenkerNaturalLocalDefectProtection",
    "SpectralGeometry.AmmannBeenker.naturalPiecewiseTrajectory_eq_ideal_of_annihilation": "SpectralGeometry.AmmannBeenkerNaturalLocalDefectProtection",
    "SpectralGeometry.AmmannBeenker.naturalPiecewiseFamily_local_defect_protection": "SpectralGeometry.AmmannBeenkerNaturalLocalDefectProtection",
}
twelfth_sources = {
    "SpectralGeometry.AmmannBeenker.admitted_zero": "SpectralGeometry.AmmannBeenkerCutProject",
    "SpectralGeometry.AmmannBeenker.finite_norm_sublevel": "SpectralGeometry.AmmannBeenkerCutProject",
    "SpectralGeometry.AmmannBeenker.mate_involutive": "SpectralGeometry.AmmannBeenkerGraph",
    "SpectralGeometry.AmmannBeenker.canonicalPlateauHeight_ge_five": "SpectralGeometry.AmmannBeenkerPlateauOperator",
    "SpectralGeometry.AmmannBeenker.plateauPotential_normalized_norm_le": "SpectralGeometry.AmmannBeenkerPlateauOperator",
    "SpectralGeometry.AmmannBeenker.centralLift_admitted": "SpectralGeometry.AmmannBeenkerCentralPatch",
    "SpectralGeometry.AmmannBeenker.centralPatch_card": "SpectralGeometry.AmmannBeenkerCentralPatch",
    "SpectralGeometry.AmmannBeenker.naturalPlateauPair_eigenvectors": "SpectralGeometry.AmmannBeenkerNaturalPlateauPairs",
    "SpectralGeometry.AmmannBeenker.naturalFamilyProjection_idempotent": "SpectralGeometry.AmmannBeenkerNaturalFamilyProjection",
    "SpectralGeometry.AmmannBeenker.naturalFamilyProjection_commute": "SpectralGeometry.AmmannBeenkerNaturalFamilyProjection",
    "SpectralGeometry.AmmannBeenker.naturalPiecewiseFamily_local_defect_protection": "SpectralGeometry.AmmannBeenkerNaturalLocalDefectProtection",
    "SpectralGeometry.AmmannBeenker.physical_internal_lattice_approximation": "SpectralGeometry.AmmannBeenkerQuantitativeRecurrence",
    "SpectralGeometry.AmmannBeenker.quantitative_lattice_approximation": "SpectralGeometry.AmmannBeenkerQuantitativeRecurrence",
    "SpectralGeometry.AmmannBeenker.finite_pattern_uniform_recurrence_of_margin": "SpectralGeometry.AmmannBeenkerQuantitativeRecurrence",
    "SpectralGeometry.AmmannBeenker.centralRecurrenceLifts_internal_margin": "SpectralGeometry.AmmannBeenkerExplicitRecurrenceRadius",
    "SpectralGeometry.AmmannBeenker.centralRecurrenceLifts_uniform_radius_68": "SpectralGeometry.AmmannBeenkerExplicitRecurrenceRadius",
    "SpectralGeometry.AmmannBeenker.centralRecurrenceLifts_physical_bound": "SpectralGeometry.AmmannBeenkerNaturalProtectedCellPacking",
    "SpectralGeometry.AmmannBeenker.natural_recurrent_packing_square": "SpectralGeometry.AmmannBeenkerNaturalProtectedCellPacking",
    "SpectralGeometry.AmmannBeenker.natural_protected_packing_square": "SpectralGeometry.AmmannBeenkerNaturalProtectedCellPacking",
    "SpectralGeometry.AmmannBeenker.natural_protected_capacity_local": "SpectralGeometry.AmmannBeenkerNaturalProtectedCellDensity",
    "SpectralGeometry.AmmannBeenker.natural_protected_capacity_sqrt_radius": "SpectralGeometry.AmmannBeenkerNaturalProtectedCellDensity",
    "SpectralGeometry.AmmannBeenker.natural_protected_quadratic_count": "SpectralGeometry.AmmannBeenkerNaturalProtectedCellDensity",
    "SpectralGeometry.AmmannBeenker.natural_protected_positive_lower_density": "SpectralGeometry.AmmannBeenkerNaturalProtectedCellDensity",
    "SpectralGeometry.AmmannBeenker.naturalRemoteCell_no_cross_edge": "SpectralGeometry.AmmannBeenkerNaturalProtectedEdgePacking",
    "SpectralGeometry.AmmannBeenker.natural_protected_edge_packing_square": "SpectralGeometry.AmmannBeenkerNaturalProtectedEdgePacking",
    "SpectralGeometry.AmmannBeenker.natural_protected_mixed_disk_floor_count": "SpectralGeometry.AmmannBeenkerNaturalProtectedEdgePacking",
    "SpectralGeometry.AmmannBeenker.naturalProtectedFamilyInDisk_piecewise": "SpectralGeometry.AmmannBeenkerNaturalProtectedEdgePacking",
}
expected_sources = {
    "SpectralGeometry.AmmannBeenker.admitted_zero": "SpectralGeometry.AmmannBeenkerCutProject",
    "SpectralGeometry.AmmannBeenker.finite_norm_sublevel": "SpectralGeometry.AmmannBeenkerCutProject",
    "SpectralGeometry.AmmannBeenker.mate_involutive": "SpectralGeometry.AmmannBeenkerGraph",
    "SpectralGeometry.AmmannBeenker.centralLift_admitted": "SpectralGeometry.AmmannBeenkerCentralPatch",
    "SpectralGeometry.AmmannBeenker.centralPatch_card": "SpectralGeometry.AmmannBeenkerCentralPatch",
    "SpectralGeometry.AmmannBeenker.naturalOnsite_normalized_bound": "SpectralGeometry.AmmannBeenkerNaturalOnsiteCoupling",
    "SpectralGeometry.AmmannBeenker.naturalOuterLift_admitted": "SpectralGeometry.AmmannBeenkerNaturalRingNeighborhood",
    "SpectralGeometry.AmmannBeenker.naturalEdgeColorWeight_bound": "SpectralGeometry.AmmannBeenkerNaturalWeightedEdges",
    "SpectralGeometry.AmmannBeenker.naturalCenterSum_add": "SpectralGeometry.AmmannBeenkerNaturalEdgeCancellationAlgebra",
    "SpectralGeometry.AmmannBeenker.naturalCenterSum_smul": "SpectralGeometry.AmmannBeenkerNaturalEdgeCancellationAlgebra",
    "SpectralGeometry.AmmannBeenker.naturalRealizedEdgeBound_pos": "SpectralGeometry.AmmannBeenkerNaturalEdgeRealization",
    "SpectralGeometry.AmmannBeenker.naturalRealizedEdgeWeights_edge_bound": "SpectralGeometry.AmmannBeenkerNaturalEdgeRealization",
    "SpectralGeometry.AmmannBeenker.naturalRemoteUnitAB_orthonormal": "SpectralGeometry.AmmannBeenkerNaturalRingProjection",
    "SpectralGeometry.AmmannBeenker.naturalRemoteLeakageCoupling_gram": "SpectralGeometry.AmmannBeenkerNaturalGramCoupling",
    "SpectralGeometry.AmmannBeenker.naturalRemoteBoundedOnsite_coupling": "SpectralGeometry.AmmannBeenkerNaturalOnsiteCoupling",
    "SpectralGeometry.AmmannBeenker.naturalRemoteBoundedOnsite_zero_iff": "SpectralGeometry.AmmannBeenkerNaturalOnsiteCoupling",
    "SpectralGeometry.AmmannBeenker.naturalRemoteRingNeighborhood_card": "SpectralGeometry.AmmannBeenkerNaturalRingNeighborhood",
    "SpectralGeometry.AmmannBeenker.naturalRemoteIncidentEdges_card": "SpectralGeometry.AmmannBeenkerNaturalEdgeResiduals",
    "SpectralGeometry.AmmannBeenker.naturalIncidentWeights_finrank": "SpectralGeometry.AmmannBeenkerNaturalEdgeCancellationAlgebra",
    "SpectralGeometry.AmmannBeenker.naturalAdjacencyCancellation_finrank": "SpectralGeometry.AmmannBeenkerNaturalEdgeCancellationAlgebra",
    "SpectralGeometry.AmmannBeenker.naturalLaplacianCancellation_finrank": "SpectralGeometry.AmmannBeenkerNaturalEdgeCancellationAlgebra",
    "SpectralGeometry.AmmannBeenker.naturalRemoteWeighted_cancellation_iff": "SpectralGeometry.AmmannBeenkerNaturalEdgeTable",
    "SpectralGeometry.AmmannBeenker.naturalRemotePureAdjacency_cancellation_iff": "SpectralGeometry.AmmannBeenkerNaturalEdgeTable",
    "SpectralGeometry.AmmannBeenker.naturalRemotePureLaplacian_cancellation_iff": "SpectralGeometry.AmmannBeenkerNaturalEdgeRealization",
    "SpectralGeometry.AmmannBeenker.naturalReadIncidentWeights_surjective": "SpectralGeometry.AmmannBeenkerNaturalEdgeRealization",
    "SpectralGeometry.AmmannBeenker.naturalRealizedAdjacency_zero_iff": "SpectralGeometry.AmmannBeenkerNaturalEdgeRealization",
    "SpectralGeometry.AmmannBeenker.naturalRealizedLaplacian_zero_iff": "SpectralGeometry.AmmannBeenkerNaturalEdgeRealization",
    "SpectralGeometry.AmmannBeenker.naturalRemoteCombinedAdjacency_coupling_sq": "SpectralGeometry.AmmannBeenkerNaturalJointCoupling",
    "SpectralGeometry.AmmannBeenker.naturalRemoteCombinedLaplacian_coupling_sq": "SpectralGeometry.AmmannBeenkerNaturalJointCoupling",
    "SpectralGeometry.AmmannBeenker.naturalRemoteJoint_bounds": "SpectralGeometry.AmmannBeenkerNaturalJointCoupling",
    "SpectralGeometry.AmmannBeenker.naturalRemoteJoint_triangle": "SpectralGeometry.AmmannBeenkerNaturalJointCoupling",
}
for filename in ("Challenge.lean", "Solution.lean"):
    if (root / filename).read_bytes() != (config_path.parent / filename).read_bytes():
        errors.append(f"Active root {filename} differs from its candidate snapshot")
registered = root / "palomar/signed-bright-splitting"
for filename in ("Challenge.lean", "Solution.lean", "formalization.yaml", "comparator.json"):
    if not (registered / filename).is_file():
        errors.append(f"Registered L5 snapshot missing: {filename}")
registered_cfg = json.loads((registered / "comparator.json").read_text())
if registered_cfg.get("theorem_names", [])[-1:] != [f"{namespace}.crossing_final_signed_bright_spectral_splitting"]:
    errors.append("Registered L5 target must be preserved")
preparation = root / "palomar/exact-leakage-free-preparation"
for filename in ("Challenge.lean", "Solution.lean", "formalization.yaml", "comparator.json"):
    if not (preparation / filename).is_file():
        errors.append(f"Registered preparation snapshot missing: {filename}")
preparation_cfg = json.loads((preparation / "comparator.json").read_text())
if preparation_cfg.get("theorem_names", [])[-1:] != [f"{namespace}.coordinatedProtocol_exact_preparation"]:
    errors.append("Registered preparation target must be preserved")
protection = root / "palomar/spectral-protection-during-coordinated-control"
for filename in ("Challenge.lean", "Solution.lean", "formalization.yaml", "comparator.json"):
    if not (protection / filename).is_file():
        errors.append(f"Registered protection snapshot missing: {filename}")
protection_cfg = json.loads((protection / "comparator.json").read_text())
if protection_cfg.get("theorem_names", []) != list(previous_sources)[:-4]:
    errors.append("Registered spectral-protection theorem selection must be preserved")
# Notation-only editorial revisions authorized by the project lead.
# Historical candidate metadata and detailed descriptions remain verbatim. Compare the
# visible README against the exact historic description after these explicit substitutions;
# no general whitespace normalization or fuzzy comparison is permitted.
HISTORICAL_FORMULA_DISPLAY = {
    "10": [
        [
            "    L(t) ≤ sin²(εt),    retained weight ≥ cos²(εt),    when 0 ≤ εt ≤ π/2.",
            "L(t) ≤ sin²(ε t),    retained weight ≥ cos²(ε t),    when 0 ≤ ε t ≤ π / 2."
        ],
        [
            "min(1, ε²t²)",
            "min(1, ε² t²)"
        ],
        [
            "sin²(εt)",
            "sin²(ε t)"
        ],
        [
            "cos²(εt)",
            "cos²(ε t)"
        ],
        [
            "π/(2ε)",
            "π / (2 ε)"
        ]
    ],
    "11": [
        [
            "    ψ_P(t) = ψ_0(t),    L(t) = 0.",
            "ψ(P; t) = ψ₀(t),    L(t) = 0."
        ]
    ],
    "12": [
        [
            "$\n|T|\\geq\\max\\left(0,\\left\\lfloor\\frac{R-145}{2(145+D)}\\right\\rfloor^2-m(R)-e(R)\\right).\n$",
            "|T| ≥ max(0, ⌊(R − 145) / [2 (145 + D)]⌋² − m(R) − e(R))."
        ],
        [
            "$\n145+2(145+D)(\\sqrt{N+m}+1).\n$",
            "145 + 2 (145 + D) (√(N + m) + 1)."
        ],
        [
            "R²/672800",
            "R² / 672800"
        ]
    ],
    "13": [
        [
            "r_A",
            "r(A)"
        ],
        [
            "r_B",
            "r(B)"
        ],
        [
            "⟨r(A),r(B)⟩",
            "⟨r(A), r(B)⟩"
        ],
        [
            "    ε² = (U + V + √((U − V)² + 4W²))/2.",
            "ε² = (U + V + √((U − V)² + 4 W²)) / 2."
        ],
        [
            "s_i = (−1)^i",
            "sᵢ = (−1)ⁱ"
        ],
        [
            "u_i",
            "uᵢ"
        ],
        [
            "v_i",
            "vᵢ"
        ],
        [
            "w_i",
            "wᵢ"
        ],
        [
            "B_i",
            "Bᵢ"
        ],
        [
            "A_i",
            "Aᵢ"
        ],
        [
            "A_(i+1)",
            "Aᵢ₊₁"
        ],
        [
            "x_i",
            "xᵢ"
        ],
        [
            "y_i",
            "yᵢ"
        ],
        [
            "X_i",
            "Xᵢ"
        ],
        [
            "B_(i+1)",
            "Bᵢ₊₁"
        ],
        [
            "√max(U,V)",
            "√(max(U, V))"
        ],
        [
            "√(U+V)",
            "√(U + V)"
        ],
        [
            "sin²(εt)",
            "sin²(ε t)"
        ],
        [
            "0 ≤ εt ≤ π/2",
            "0 ≤ ε t ≤ π / 2"
        ]
    ],
    "14": [
        [
            "$\n(a|0\\rangle+b|1\\rangle)\\otimes(c|0\\rangle+d|1\\rangle),\n$",
            "(a |0⟩ + b |1⟩) ⊗ (c |0⟩ + d |1⟩),"
        ],
        [
            "$\n|a|^2+|b|^2=|c|^2+|d|^2=1.\n$",
            "|a|² + |b|² = |c|² + |d|² = 1."
        ]
    ],
    "15": [
        [
            "2^N",
            "2ᴺ"
        ],
        [
            "$\ne^{i\\phi}\\bigotimes_{j=1}^{N}(a_j|0\\rangle+b_j|1\\rangle),\\qquad |a_j|^2+|b_j|^2=1.\n$",
            "exp(i φ) ⊗[j = 1,…,N] (aⱼ |0⟩ + bⱼ |1⟩),    |aⱼ|² + |bⱼ|² = 1."
        ]
    ]
}

def historical_formula_display(number, description):
    for old, new in HISTORICAL_FORMULA_DISPLAY[str(number)]:
        if old not in description:
            errors.append(f"Theorem {number}: historical formula source differs from the authorized notation revision")
        description = description.replace(old, new)
    return description

readme = (root / "README.md").read_text(encoding="utf-8")
previous_summary = readme.split("### 1.4. Spectral protection during coordinated control\n\n", 1)[1].split("\n\nThe research direction was conceived", 1)[0]
if previous_summary != json.loads((protection / "formalization.yaml").read_text())["project"]["description"]:
    errors.append("Registered spectral-protection description must be preserved")
fifth = root / "palomar/protected-exact-preparation"
fifth_cfg = json.loads((fifth / "comparator.json").read_text())
if fifth_cfg.get("theorem_names", []) != list(previous_sources):
    errors.append("Registered fifth theorem selection must be preserved")
fifth_summary = readme.split("### 1.5. Exact protected state preparation with arbitrarily weak controls\n\n", 1)[1].split("\n\n#### 1.5.1. Visual summary of the fifth theorem", 1)[0]
if fifth_summary != json.loads((fifth / "formalization.yaml").read_text())["project"]["description"]:
    errors.append("Registered fifth description must be preserved")
sixth = root / "palomar/plateau-isolated-double-eigenvalue"
for filename in ("Challenge.lean", "Solution.lean", "formalization.yaml", "comparator.json"):
    if not (sixth / filename).is_file():
        errors.append(f"Registered sixth snapshot missing: {filename}")
sixth_cfg = json.loads((sixth / "comparator.json").read_text())
if sixth_cfg.get("theorem_names", []) != list(sixth_sources):
    errors.append("Registered sixth theorem selection must be preserved")
sixth_summary = readme.split("### 1.6. An isolated double eigenvalue without global confinement\n\n", 1)[1].split("\n\n#### 1.6.1. Visual summary of the sixth theorem", 1)[0]
if sixth_summary != json.loads((sixth / "formalization.yaml").read_text())["project"]["description"]:
    errors.append("Registered sixth description must be preserved")
seventh = root / "palomar/recurrent-compact-mode-pairs"
for filename in ("Challenge.lean", "Solution.lean", "formalization.yaml", "comparator.json"):
    if not (seventh / filename).is_file():
        errors.append(f"Registered seventh snapshot missing: {filename}")
seventh_cfg = json.loads((seventh / "comparator.json").read_text())
if seventh_cfg.get("theorem_names", []) != list(seventh_sources):
    errors.append("Registered seventh theorem selection must be preserved")
seventh_summary = readme.split("### 1.7. Exact spatial replication of compact localized eigenstates\n\n", 1)[1].split("\n\n#### 1.7.1. Visual summary of the seventh theorem", 1)[0]
if seventh_summary != json.loads((seventh / "formalization.yaml").read_text())["project"]["description"]:
    errors.append("Registered seventh description must be preserved")
def extract_registered_description(page, titles, label):
    """Extract the verbatim deposited description, not editorial status notes."""
    markers = [f"# {title}\n\n" for title in titles]
    matches = [marker for marker in markers if marker in page]
    if len(matches) != 1 or page.count(matches[0]) != 1:
        errors.append(f"{label}: expected exactly one scientific description heading")
        return None
    body = page.split(matches[0], 1)[1]
    end = "\n\n## Selected statements"
    if body.count(end) != 1:
        errors.append(f"{label}: missing or ambiguous Selected statements boundary")
        return None
    description = body.split(end, 1)[0]
    if description.startswith("**Registration status:**"):
        _, separator, description = description.partition("\n\n")
        if not separator or not description:
            errors.append(f"{label}: missing description after registration note")
            return None
    return description


eighth = root / "palomar/natural-plateau-local-completeness"
for filename in ("Challenge.lean", "Solution.lean", "formalization.yaml", "comparator.json"):
    if not (eighth / filename).is_file():
        errors.append(f"Registered eighth snapshot missing: {filename}")
eighth_cfg = json.loads((eighth / "comparator.json").read_text())
eighth_metadata = json.loads((eighth / "formalization.yaml").read_text())
if eighth_cfg.get("theorem_names", []) != list(eighth_sources):
    errors.append("Registered eighth theorem selection must be preserved")
eighth_page = (root / "docs/natural-plateau-palomar.md").read_text(encoding="utf-8")
summary = extract_registered_description(
    eighth_page,
    ("4.3.8. Local completeness and infinite spectral multiplicity",
     "Eighth Palomar candidate — local completeness and global multiplicity"),
    "Registered eighth document",
)
if summary != eighth_metadata["project"]["description"]:
    errors.append("Registered eighth document description must be preserved")
summary_header = "### 1.8. Exact local completeness and infinite global multiplicity of compact eigenstates\n\n"
summary_end = "\n\n#### 1.8.1. Visual summary of the eighth theorem"
if summary_header not in readme or summary_end not in readme:
    errors.append("Eighth executive summary or figure heading missing")
else:
    executive_summary = readme.split(summary_header, 1)[1].split(summary_end, 1)[0]
    if executive_summary != eighth_metadata["project"]["description"]:
        errors.append("Registered eighth executive summary must be preserved")
ninth = root / "palomar/natural-finite-preparation"
for filename in ("Challenge.lean", "Solution.lean", "formalization.yaml", "comparator.json"):
    if not (ninth / filename).is_file():
        errors.append(f"Registered ninth snapshot missing: {filename}")
ninth_cfg = json.loads((ninth / "comparator.json").read_text())
ninth_metadata = json.loads((ninth / "formalization.yaml").read_text())
if ninth_cfg.get("theorem_names", []) != list(ninth_sources):
    errors.append("Registered ninth theorem selection must be preserved")
candidate = (root / "docs/natural-finite-preparation-palomar.md").read_text(encoding="utf-8")
summary = extract_registered_description(
    candidate,
    ("4.3.9. Exact simultaneous leakage-free preparation",
     "Ninth Palomar candidate — simultaneous finite-family preparation"),
    "Registered ninth document",
)
if summary != ninth_metadata.get("project", {}).get("description"):
    errors.append("Registered ninth description must be preserved")
summary_header = "### 1.9. Exact simultaneous leakage-free preparation of localized states\n\n"
summary_end = "\n\n#### 1.9.1. Visual summary of the ninth theorem"
if summary_header not in readme or summary_end not in readme:
    errors.append("Ninth executive summary or figure heading missing")
else:
    executive_summary = readme.split(summary_header, 1)[1].split(summary_end, 1)[0]
    if executive_summary != ninth_metadata.get("project", {}).get("description"):
        errors.append("Ninth executive summary and formalization description differ")
tenth = root / "palomar/natural-optimal-leakage"
for filename in ("Palomar10Challenge.lean", "Palomar10Solution.lean", "formalization.yaml", "comparator.json"):
    if not (tenth / filename).is_file():
        errors.append(f"Tenth snapshot missing: {filename}")
tenth_cfg = json.loads((tenth / "comparator.json").read_text())
tenth_metadata = json.loads((tenth / "formalization.yaml").read_text())
if (tenth_cfg.get("challenge_module"), tenth_cfg.get("solution_module")) != ("Palomar10Challenge", "Palomar10Solution"):
    errors.append("Tenth candidate must use its own Lake modules")
if [s.get("lean") for s in tenth_metadata.get("alignment", {}).get("statements", [])] != tenth_cfg.get("theorem_names"):
    errors.append("Tenth metadata must align with its Comparator selection")
if tenth_cfg.get("theorem_names", []) != list(tenth_sources):
    errors.append("Tenth theorem selection must be preserved")
tenth_page = (root / "docs/natural-optimal-leakage-palomar.md").read_text(encoding="utf-8")
summary = extract_registered_description(tenth_page, ("4.3.10. Sharp gap-free leakage and exact saturation",), "Tenth document")
if summary != tenth_metadata["project"]["description"]:
    errors.append("Tenth document and metadata description differ")
summary_header = "### 1.10. Sharp gap-free leakage bounds and exact saturation on an infinite Ammann–Beenker graph\n\n"
summary_end = "\n\n#### 1.10.1. Visual summary of the tenth theorem"
if summary_header not in readme or summary_end not in readme:
    errors.append("Tenth executive summary or figure heading missing")
elif readme.split(summary_header, 1)[1].split(summary_end, 1)[0] != historical_formula_display(10, tenth_metadata["project"]["description"]):
    errors.append("Tenth executive summary and metadata description differ")
eleventh = root / "palomar/natural-local-defect-protection"
for filename in ("Palomar11Challenge.lean", "Palomar11Solution.lean", "formalization.yaml", "comparator.json"):
    if not (eleventh / filename).is_file():
        errors.append(f"Eleventh snapshot missing: {filename}")
eleventh_cfg = json.loads((eleventh / "comparator.json").read_text())
eleventh_metadata = json.loads((eleventh / "formalization.yaml").read_text())
if (eleventh_cfg.get("challenge_module"), eleventh_cfg.get("solution_module")) != ("Palomar11Challenge", "Palomar11Solution"):
    errors.append("Eleventh candidate must use its own Lake modules")
if [s.get("lean") for s in eleventh_metadata.get("alignment", {}).get("statements", [])] != eleventh_cfg.get("theorem_names"):
    errors.append("Eleventh metadata must align with its Comparator selection")
if eleventh_cfg.get("theorem_names", []) != list(eleventh_sources):
    errors.append("Eleventh theorem selection must be preserved")
eleventh_page = (root / "docs/natural-local-defect-protection.md").read_text(encoding="utf-8")
summary = extract_registered_description(eleventh_page, ("4.3.11. Exact protection against localized defects",), "Eleventh document")
if summary != eleventh_metadata["project"]["description"]:
    errors.append("Eleventh document and metadata description differ")
summary_header = "### 1.11. Exact protection against localized defects on an infinite Ammann–Beenker graph\n\n"
summary_end = "\n\n#### 1.11.1. Visual summary of the eleventh theorem"
if summary_header not in readme or summary_end not in readme:
    errors.append("Eleventh executive summary or figure heading missing")
elif readme.split(summary_header, 1)[1].split(summary_end, 1)[0] != historical_formula_display(11, eleventh_metadata["project"]["description"]):
    errors.append("Eleventh executive summary and metadata description differ")
twelfth = root / "palomar/natural-quantitative-protected-cells"
for filename in ("Challenge.lean", "Solution.lean", "formalization.yaml", "comparator.json"):
    if not (twelfth / filename).is_file():
        errors.append(f"Twelfth snapshot missing: {filename}")
twelfth_cfg = json.loads((twelfth / "comparator.json").read_text())
twelfth_metadata = json.loads((twelfth / "formalization.yaml").read_text())
if twelfth_cfg.get("theorem_names", []) != list(twelfth_sources):
    errors.append("Twelfth theorem selection must be preserved")
twelfth_page = (root / "docs/natural-quantitative-protected-cells.md").read_text(encoding="utf-8")
summary = extract_registered_description(twelfth_page, ("4.3.12. Quantitative availability of protected cells",), "Twelfth document")
if summary != twelfth_metadata["project"]["description"]:
    errors.append("Twelfth document and metadata description differ")
summary_header = "### 1.12. Quantitative availability of protected cells on an infinite Ammann–Beenker graph\n\n"
summary_end = "\n\n#### 1.12.1. Visual summary of the twelfth theorem"
if summary_header not in readme or summary_end not in readme:
    errors.append("Twelfth executive summary or figure heading missing")
else:
    executive_summary = readme.split(summary_header, 1)[1].split(summary_end, 1)[0]
    if executive_summary.startswith("**Registration status:**"):
        _, separator, executive_summary = executive_summary.partition("\n\n")
        if not separator or not executive_summary:
            errors.append("Twelfth executive summary missing after registration note")
    if executive_summary != historical_formula_display(12, twelfth_metadata["project"]["description"]):
        errors.append("Twelfth executive summary and metadata description differ")
thirteenth_page = (root / "docs/natural-exact-leakage-coupling.md").read_text(encoding="utf-8")
summary = extract_registered_description(thirteenth_page, ("4.3.13. Exact leakage coupling and local cancellation",), "Thirteenth document")
if summary != metadata["project"]["description"]:
    errors.append("Thirteenth document and metadata description differ")
summary_header = "### 1.13. Exact leakage coupling and local cancellation on an infinite Ammann–Beenker graph\n\n"
summary_end = "\n\n#### 1.13.1. Visual summary of the thirteenth theorem"
if summary_header not in readme or summary_end not in readme:
    errors.append("Thirteenth executive summary or figure heading missing")
else:
    executive_summary = readme.split(summary_header, 1)[1].split(summary_end, 1)[0]
    if executive_summary.startswith("**Registration status:**"):
        _, separator, executive_summary = executive_summary.partition("\n\n")
        if not separator or not executive_summary:
            errors.append("Thirteenth executive summary missing after registration note")
    if executive_summary != historical_formula_display(13, metadata["project"]["description"]):
        errors.append("Thirteenth executive summary and metadata description differ")
names = config.get("theorem_names")
if names != list(expected_sources):
    errors.append("Select exact leakage coupling and supporting concrete cancellation certificates")
aligned = metadata.get("alignment", {}).get("statements", [])
if (len(aligned) != len(expected_sources) or
        {s.get("lean"): s.get("module") for s in aligned} != expected_sources):
    errors.append("formalization.yaml must map each Comparator theorem to its proof module")
if metadata.get("status", {}).get("axioms") != config.get("permitted_axioms"):
    errors.append("formalization.yaml and Comparator must report the same permitted axioms")
if config.get("definition_names") != []:
    errors.append("Concrete model definitions must be compared by body, with no definition holes")
for key in ("theorem_names", "definition_names"):
    names = config.get(key)
    if not isinstance(names, list) or not all(isinstance(n, str) for n in names):
        errors.append(f"{key} must be a list of qualified names")
    elif len(names) != len(set(names)) or (key == "theorem_names" and not names):
        errors.append(f"{key} has duplicates or an empty selection")

headers = re.findall(r"^\s*(?:public\s+)?import\s+([^\n]+)", statement, re.MULTILINE)
if headers != ["Mathlib"]:
    errors.append(f"Challenge must import exactly Mathlib, got {headers!r}")
if "import SpectralGeometry" in statement:
    errors.append("Challenge must never import substantive SpectralGeometry proofs")
solution_imports = re.findall(r"^\s*(?:public\s+)?import\s+([^\n]+)", solution_text, re.MULTILINE)
if solution_imports != [proof_module] or f"public import {proof_module}" not in solution_text:
    errors.append(f"Solution must publicly import exactly {proof_module}")
if len(statement.splitlines()) > 1000 or len(statement.encode("utf-8")) > 100 * 1024:
    errors.append("Challenge exceeds Palomar's 1000-line/100-KiB limits")

decls = {"theorem": set(), "definition": set()}
pattern = r"^\s*(?:@\[expose\]\s+)?(?:noncomputable\s+)?(theorem|def|abbrev|structure)\s+([A-Za-z_][A-Za-z0-9_'.]*)"
namespaces = []
for line in statement.splitlines():
    namespace = re.fullmatch(r"namespace\s+([A-Za-z_][A-Za-z0-9_'.]*)", line.strip())
    if namespace:
        namespaces.append(namespace.group(1))
    elif namespaces and line.strip() == "end " + namespaces[-1]:
        namespaces.pop()
    declaration = re.match(pattern, line)
    if declaration:
        kind, name = declaration.groups()
        decls["theorem" if kind == "theorem" else "definition"].add(".".join(namespaces + [name]))
for key, kind in (("theorem_names", "theorem"), ("definition_names", "definition")):
    for name in config.get(key, []) if isinstance(config.get(key), list) else []:
        if name not in decls[kind]:
            errors.append(f"{name}: missing standalone {kind} declaration in Challenge")

files = sorted(path.name for path in root.glob("comparator*.json"))
if files:
    errors.append(f"No root Comparator config is allowed, found {files}")

# Preserve the preceding root Challenge/Solution and independently audit theorem 14.
fourteenth = root / "palomar/natural-two-qubit-preparation"
fourteenth_cfg = json.loads((fourteenth / "comparator.json").read_text(encoding="utf-8"))
fourteenth_metadata = json.loads((fourteenth / "formalization.yaml").read_text(encoding="utf-8"))
fourteenth_challenge = (fourteenth / "Palomar14Challenge.lean").read_text(encoding="utf-8")
fourteenth_solution = (fourteenth / "Palomar14Solution.lean").read_text(encoding="utf-8")

if (fourteenth_cfg.get("challenge_module"), fourteenth_cfg.get("solution_module")) != ("Palomar14Challenge", "Palomar14Solution"):
    errors.append("Theorem 14 must use its own Lake modules")
fourteenth_names = [
    "SpectralGeometry.AmmannBeenker.admitted_zero",
    "SpectralGeometry.AmmannBeenker.finite_norm_sublevel",
    "SpectralGeometry.AmmannBeenker.mate_involutive",
    "SpectralGeometry.AmmannBeenker.centralLift_admitted",
    "SpectralGeometry.AmmannBeenker.exact_recurrent_natural_plateau_pairs",
    "SpectralGeometry.AmmannBeenker.naturalFamilyHamiltonian_pair_action",
    "SpectralGeometry.AmmannBeenker.registerProduct_apply",
    "SpectralGeometry.AmmannBeenker.registerProduct_norm_sq",
    "SpectralGeometry.AmmannBeenker.registerPairHamiltonian_product",
    "SpectralGeometry.AmmannBeenker.naturalPairHamiltonian_selfAdjoint",
    "SpectralGeometry.AmmannBeenker.naturalPairHamiltonian_bound",
    "SpectralGeometry.AmmannBeenker.naturalPairBasis_orthonormal",
    "SpectralGeometry.AmmannBeenker.naturalPairPlane_dimension",
    "SpectralGeometry.AmmannBeenker.naturalExchangeBasis_orthonormal",
    "SpectralGeometry.AmmannBeenker.naturalExchangePlane_dimension",
    "SpectralGeometry.AmmannBeenker.naturalPairProtocol_dynamics",
    "SpectralGeometry.AmmannBeenker.naturalPairPlane_orthogonal_invariant",
    "SpectralGeometry.AmmannBeenker.naturalExchangePlane_orthogonal_invariant",
    "SpectralGeometry.AmmannBeenker.naturalRegisterState_norm_sq",
    "SpectralGeometry.AmmannBeenker.canonicalPlateauHeight_ge_five",
    "SpectralGeometry.AmmannBeenker.plateauPotential_normalized_norm_le",
    "SpectralGeometry.AmmannBeenker.centralPatch_card",
    "SpectralGeometry.AmmannBeenker.canonicalPlateau_eq_bulk_of_exterior_support",
    "SpectralGeometry.AmmannBeenker.naturalPlateauPair_eigenvectors",
    "SpectralGeometry.AmmannBeenker.registerL2_summable_sq",
    "SpectralGeometry.AmmannBeenker.registerL2_norm_sq",
    "SpectralGeometry.AmmannBeenker.registerL2_mem_of_sq",
    "SpectralGeometry.AmmannBeenker.registerSlice_add",
    "SpectralGeometry.AmmannBeenker.registerSlice_smul",
    "SpectralGeometry.AmmannBeenker.registerRight_summable",
    "SpectralGeometry.AmmannBeenker.registerRightLinear_bound",
    "SpectralGeometry.AmmannBeenker.registerSwap_norm",
    "SpectralGeometry.AmmannBeenker.registerReal_summable_sq",
    "SpectralGeometry.AmmannBeenker.registerReal_mem_of_sq",
    "SpectralGeometry.AmmannBeenker.registerComplex_norm_point",
    "SpectralGeometry.AmmannBeenker.registerRe_add",
    "SpectralGeometry.AmmannBeenker.registerIm_add",
    "SpectralGeometry.AmmannBeenker.registerRe_smul",
    "SpectralGeometry.AmmannBeenker.registerIm_smul",
    "SpectralGeometry.AmmannBeenker.registerComplexLinear_bound",
    "SpectralGeometry.AmmannBeenker.registerAssemble_mem",
    "SpectralGeometry.AmmannBeenker.registerProduct_summable",
    "SpectralGeometry.AmmannBeenker.registerSwap_mem",
    "SpectralGeometry.AmmannBeenker.registerRe_mem",
    "SpectralGeometry.AmmannBeenker.registerIm_mem",
    "SpectralGeometry.AmmannBeenker.registerJoin_mem",
    "SpectralGeometry.AmmannBeenker.naturalTensorRegister_two_exact_preparation"
]
if fourteenth_cfg.get("theorem_names") != fourteenth_names or [s.get("lean") for s in fourteenth_metadata.get("alignment", {}).get("statements", [])] != fourteenth_names:
    errors.append("Theorem 14 statement selection or metadata alignment differs")
if fourteenth_cfg.get("definition_names") != [] or fourteenth_cfg.get("permitted_axioms") != fourteenth_metadata.get("status", {}).get("axioms"):
    errors.append("Theorem 14 definitions or permitted axioms mismatch")
if re.findall(r"^\s*(?:public\s+)?import\s+([^\n]+)", fourteenth_challenge, re.MULTILINE) != ["Mathlib"]:
    errors.append("Theorem 14 Challenge must import exactly Mathlib")
if re.findall(r"^\s*(?:public\s+)?import\s+([^\n]+)", fourteenth_solution, re.MULTILINE) != ["SpectralGeometry.AmmannBeenkerTensorRegisterExactPreparation"]:
    errors.append("Theorem 14 Solution import differs")
if len(fourteenth_challenge.splitlines()) > 1000 or len(fourteenth_challenge.encode("utf-8")) > 100 * 1024:
    errors.append("Theorem 14 Challenge exceeds source limits")
for qualified in fourteenth_names:
    if not re.search(r"^theorem " + re.escape(qualified.split(".")[-1]) + r"\b", fourteenth_challenge, re.MULTILINE):
        errors.append("Theorem 14 missing Challenge declaration: " + qualified)
fourteenth_summary = readme.split("### 1.14. Exact Two-Qubit Product-State Preparation without Leakage on an Infinite Ammann–Beenker Graph\n\n", 1)[1].split("\n\n[↑ Back to table of contents]", 1)[0]
fourteenth_proof = (root / "docs/natural-two-qubit-preparation.md").read_text(encoding="utf-8").split("## Executive summary\n\n", 1)[1].split("\n\n## Mathematical assumptions", 1)[0]
if fourteenth_summary != historical_formula_display(14, fourteenth_metadata["project"]["description"]) or fourteenth_proof != fourteenth_metadata["project"]["description"]:
    errors.append("Theorem 14 descriptions differ")

# Independently audit the active B10.3 candidate without changing the historical snapshots.
finite = root / "palomar/natural-finite-register-preparation"
finite_cfg = json.loads((finite / "comparator.json").read_text(encoding="utf-8"))
finite_meta = json.loads((finite / "formalization.yaml").read_text(encoding="utf-8"))
finite_challenge = (finite / "Palomar15Challenge.lean").read_text(encoding="utf-8")
finite_solution = (finite / "Palomar15Solution.lean").read_text(encoding="utf-8")
finite_names = [
    "SpectralGeometry.AmmannBeenker.admitted_zero",
    "SpectralGeometry.AmmannBeenker.mate_involutive",
    "SpectralGeometry.AmmannBeenker.canonicalPlateauHeight_ge_five",
    "SpectralGeometry.AmmannBeenker.plateauPotential_normalized_norm_le",
    "SpectralGeometry.AmmannBeenker.centralLift_admitted",
    "SpectralGeometry.AmmannBeenker.exact_recurrent_natural_plateau_pairs",
    "SpectralGeometry.AmmannBeenker.registerL2_summable_sq",
    "SpectralGeometry.AmmannBeenker.registerL2_mem_of_sq",
    "SpectralGeometry.AmmannBeenker.registerSlice_add",
    "SpectralGeometry.AmmannBeenker.registerSlice_smul",
    "SpectralGeometry.AmmannBeenker.registerAssemble_mem",
    "SpectralGeometry.AmmannBeenker.registerProduct_summable",
    "SpectralGeometry.AmmannBeenker.registerRight_summable",
    "SpectralGeometry.AmmannBeenker.registerRightLinear_bound",
    "SpectralGeometry.AmmannBeenker.registerSwap_mem",
    "SpectralGeometry.AmmannBeenker.registerSwap_norm",
    "SpectralGeometry.AmmannBeenker.registerRe_mem",
    "SpectralGeometry.AmmannBeenker.registerIm_mem",
    "SpectralGeometry.AmmannBeenker.registerJoin_mem",
    "SpectralGeometry.AmmannBeenker.registerRe_add",
    "SpectralGeometry.AmmannBeenker.registerIm_add",
    "SpectralGeometry.AmmannBeenker.registerRe_smul",
    "SpectralGeometry.AmmannBeenker.registerIm_smul",
    "SpectralGeometry.AmmannBeenker.registerComplexLinear_bound",
    "SpectralGeometry.AmmannBeenker.registerNonemptyHamiltonian_bound",
    "SpectralGeometry.AmmannBeenker.registerNonemptyHamiltonian_selfAdjoint",
    "SpectralGeometry.AmmannBeenker.registerNonemptyProduct_inner",
    "SpectralGeometry.AmmannBeenker.naturalFiniteRegisterPlane_dimension",
    "SpectralGeometry.AmmannBeenker.registerCoordinates_leftInverse",
    "SpectralGeometry.AmmannBeenker.registerCoordinates_rightInverse",
    "SpectralGeometry.AmmannBeenker.registerNonemptyProduct_apply",
    "SpectralGeometry.AmmannBeenker.registerRelabel_mem",
    "SpectralGeometry.AmmannBeenker.registerRelabel_apply",
    "SpectralGeometry.AmmannBeenker.registerRelabel_norm",
    "SpectralGeometry.AmmannBeenker.registerRelabel_add",
    "SpectralGeometry.AmmannBeenker.registerRelabel_smul",
    "SpectralGeometry.AmmannBeenker.registerRelabelLinear_bound",
    "SpectralGeometry.AmmannBeenker.registerFiniteExchange_eigen",
    "SpectralGeometry.AmmannBeenker.naturalFiniteExchange_inner",
    "SpectralGeometry.AmmannBeenker.naturalFiniteExchangePlane_dimension",
    "SpectralGeometry.AmmannBeenker.registerPermutation_Hamiltonian",
    "SpectralGeometry.AmmannBeenker.naturalFiniteExchangePlane_orthogonal_invariant",
    "SpectralGeometry.AmmannBeenker.registerFiniteExchange_propagator",
    "SpectralGeometry.AmmannBeenker.naturalFiniteExchange_occupation",
    "SpectralGeometry.AmmannBeenker.naturalFiniteExchange_probability",
    "SpectralGeometry.AmmannBeenker.naturalTensorRegister_finite_exact_preparation"
]
if (finite_cfg.get("challenge_module"), finite_cfg.get("solution_module")) != ("Palomar15Challenge", "Palomar15Solution"):
    errors.append("B10.3 must use its own Lake modules")
if finite_cfg.get("theorem_names") != finite_names or [s.get("lean") for s in finite_meta.get("alignment", {}).get("statements", [])] != finite_names:
    errors.append("B10.3 statement selection or metadata alignment differs")
if finite_cfg.get("definition_names") != [] or finite_cfg.get("permitted_axioms") != finite_meta.get("status", {}).get("axioms"):
    errors.append("B10.3 definitions or permitted axioms mismatch")
if re.findall(r"^\s*(?:public\s+)?import\s+([^\n]+)", finite_challenge, re.MULTILINE) != ["Mathlib"]:
    errors.append("B10.3 Challenge must import exactly Mathlib")
if re.findall(r"^\s*(?:public\s+)?import\s+([^\n]+)", finite_solution, re.MULTILINE) != ["SpectralGeometry.AmmannBeenkerFiniteRegisterExistence"]:
    errors.append("B10.3 Solution import differs")
if len(finite_challenge.splitlines()) > 1000 or len(finite_challenge.encode("utf-8")) > 100 * 1024:
    errors.append("B10.3 Challenge exceeds source limits")
for qualified in finite_names:
    if not re.search(r"^theorem " + re.escape(qualified.split(".")[-1]) + r"\b", finite_challenge, re.MULTILINE):
        errors.append("B10.3 missing Challenge declaration: " + qualified)
finite_summary = (root / "docs/natural-finite-register-preparation.md").read_text(encoding="utf-8").split("## Executive summary\n\n", 1)[1].split("\n\n## Mathematical scope", 1)[0]
if finite_summary != finite_meta["project"]["description"]:
    errors.append("Theorem 15 executive summary and metadata differ")
fifteenth_summary = readme.split("### 1.15. Exact Product-State Preparation of Arbitrarily Large Finite Quantum Registers on an Infinite Ammann–Beenker Graph\n\n", 1)[1].split("\n\n[↑ Back to table of contents]", 1)[0]
if fifteenth_summary != historical_formula_display(15, finite_summary):
    errors.append("Theorem 15 README executive summary and metadata differ")

# Audit the new candidate independently; preserve the preceding snapshots.
radial = root / "palomar/natural-radial-entanglement"
radial_cfg = json.loads((radial / "comparator.json").read_text(encoding="utf-8"))
radial_meta = json.loads((radial / "formalization.yaml").read_text(encoding="utf-8"))
radial_challenge = (radial / "Palomar16Challenge.lean").read_text(encoding="utf-8")
radial_solution = (radial / "Palomar16Solution.lean").read_text(encoding="utf-8")
radial_names = [
    "SpectralGeometry.AmmannBeenker.admitted_zero",
    "SpectralGeometry.AmmannBeenker.mate_involutive",
    "SpectralGeometry.AmmannBeenker.canonicalPlateauHeight_ge_five",
    "SpectralGeometry.AmmannBeenker.plateauPotential_normalized_norm_le",
    "SpectralGeometry.AmmannBeenker.centralLift_admitted",
    "SpectralGeometry.AmmannBeenker.exact_recurrent_natural_plateau_pairs",
    "SpectralGeometry.AmmannBeenker.registerL2_summable_sq",
    "SpectralGeometry.AmmannBeenker.registerL2_mem_of_sq",
    "SpectralGeometry.AmmannBeenker.registerSlice_add",
    "SpectralGeometry.AmmannBeenker.registerSlice_smul",
    "SpectralGeometry.AmmannBeenker.registerAssemble_mem",
    "SpectralGeometry.AmmannBeenker.registerProduct_summable",
    "SpectralGeometry.AmmannBeenker.registerRight_summable",
    "SpectralGeometry.AmmannBeenker.registerRightLinear_bound",
    "SpectralGeometry.AmmannBeenker.registerSwap_mem",
    "SpectralGeometry.AmmannBeenker.registerSwap_norm",
    "SpectralGeometry.AmmannBeenker.registerRe_mem",
    "SpectralGeometry.AmmannBeenker.registerIm_mem",
    "SpectralGeometry.AmmannBeenker.registerJoin_mem",
    "SpectralGeometry.AmmannBeenker.registerRe_add",
    "SpectralGeometry.AmmannBeenker.registerIm_add",
    "SpectralGeometry.AmmannBeenker.registerRe_smul",
    "SpectralGeometry.AmmannBeenker.registerIm_smul",
    "SpectralGeometry.AmmannBeenker.registerComplexLinear_bound",
    "SpectralGeometry.AmmannBeenker.naturalPairBasis_orthonormal",
    "SpectralGeometry.AmmannBeenker.naturalPairPlane_dimension",
    "SpectralGeometry.AmmannBeenker.naturalExchangeBasis_orthonormal",
    "SpectralGeometry.AmmannBeenker.naturalExchangePlane_dimension",
    "SpectralGeometry.AmmannBeenker.radialParity_cases",
    "SpectralGeometry.AmmannBeenker.radialDecoder_bounds",
    "SpectralGeometry.AmmannBeenker.radialDecoder_continuous",
    "SpectralGeometry.AmmannBeenker.radialDecoder_exact",
    "SpectralGeometry.AmmannBeenker.registerDiagonal_mem",
    "SpectralGeometry.AmmannBeenker.registerDiagonalLinear_bound",
    "SpectralGeometry.AmmannBeenker.radialInteractionProfile_continuous",
    "SpectralGeometry.AmmannBeenker.radialInteractionProfile_zero",
    "SpectralGeometry.AmmannBeenker.radialPairWeight_bound",
    "SpectralGeometry.AmmannBeenker.radialPairInteraction_apply",
    "SpectralGeometry.AmmannBeenker.radialPairInteraction_bound",
    "SpectralGeometry.AmmannBeenker.naturalRadialPairHamiltonian_selfAdjoint",
    "SpectralGeometry.AmmannBeenker.naturalRadialPairHamiltonian_swap",
    "SpectralGeometry.AmmannBeenker.radialRegisterRing_support_parity",
    "SpectralGeometry.AmmannBeenker.radialCellRange_covers",
    "SpectralGeometry.AmmannBeenker.radialPairInteraction_basis",
    "SpectralGeometry.AmmannBeenker.naturalRadialPairHamiltonian_basis",
    "SpectralGeometry.AmmannBeenker.naturalRadialPairPlane_orthogonal_invariant",
    "SpectralGeometry.AmmannBeenker.radialOrderedPath_expansion",
    "SpectralGeometry.AmmannBeenker.radialOrderedPath_probability",
    "SpectralGeometry.AmmannBeenker.radialOrderedPath_concurrence",
    "SpectralGeometry.AmmannBeenker.radialPulseDuration_exact",
    "SpectralGeometry.AmmannBeenker.radialBalancedInput_initial",
    "SpectralGeometry.AmmannBeenker.radialExchange_propagator",
    "SpectralGeometry.AmmannBeenker.radialExchangePath_concurrence",
    "SpectralGeometry.AmmannBeenker.naturalRadialPair_exact_entanglement"
]
if (radial_cfg.get("challenge_module"), radial_cfg.get("solution_module")) != ("Palomar16Challenge", "Palomar16Solution"):
    errors.append("Theorem 16 module names differ")
if radial_cfg.get("theorem_names") != radial_names or [s.get("lean") for s in radial_meta.get("alignment", {}).get("statements", [])] != radial_names:
    errors.append("Theorem 16 statement selection or metadata alignment differs")
if radial_cfg.get("definition_names") != [] or radial_cfg.get("permitted_axioms") != radial_meta.get("status", {}).get("axioms"):
    errors.append("Theorem 16 definitions or permitted axioms differ")
if re.findall(r"^\s*(?:public\s+)?import\s+([^\n]+)", radial_challenge, re.MULTILINE) != ["Mathlib"]:
    errors.append("Theorem 16 Challenge must import exactly Mathlib")
if re.findall(r"^\s*(?:public\s+)?import\s+([^\n]+)", radial_solution, re.MULTILINE) != ["SpectralGeometry.AmmannBeenkerRadialEntanglement"]:
    errors.append("Theorem 16 Solution import differs")
if len(radial_challenge.splitlines()) > 1000 or len(radial_challenge.encode("utf-8")) > 100 * 1024:
    errors.append("Theorem 16 Challenge exceeds source limits")
for qualified in radial_names:
    if not re.search(r"^theorem " + re.escape(qualified.split(".")[-1]) + r"\b", radial_challenge, re.MULTILINE):
        errors.append("Theorem 16 missing Challenge declaration: " + qualified)
radial_summary = (root / "docs/natural-radial-entanglement.md").read_text(encoding="utf-8").split("## Executive summary\n\n", 1)[1].split("\n\n## Mathematical scope and dependencies", 1)[0]
radial_readme_summary = readme.split("### 1.16. Exact Phase-Controlled Entanglement through Radial Interactions on an Infinite Ammann–Beenker Graph\n\n", 1)[1].split("\n\n#### 1.16.1.", 1)[0]
if radial_summary != radial_meta["project"]["description"] or radial_readme_summary != radial_summary:
    errors.append("Theorem 16 executive summary, README and metadata differ")


# The consolidated theorem 17 candidate is independent of every historical snapshot.
parallel = root / "palomar/natural-parallel-entangled-pairs"
parallel_cfg = json.loads((parallel / "comparator.json").read_text(encoding="utf-8"))
parallel_meta = json.loads((parallel / "formalization.yaml").read_text(encoding="utf-8"))
parallel_challenge = (parallel / "Palomar17Challenge.lean").read_text(encoding="utf-8")
parallel_solution = (parallel / "Palomar17Solution.lean").read_text(encoding="utf-8")
parallel_names = [
    "SpectralGeometry.AmmannBeenker.admitted_zero",
    "SpectralGeometry.AmmannBeenker.mate_involutive",
    "SpectralGeometry.AmmannBeenker.canonicalPlateauHeight_ge_five",
    "SpectralGeometry.AmmannBeenker.plateauPotential_normalized_norm_le",
    "SpectralGeometry.AmmannBeenker.centralLift_admitted",
    "SpectralGeometry.AmmannBeenker.registerL2_summable_sq",
    "SpectralGeometry.AmmannBeenker.registerL2_mem_of_sq",
    "SpectralGeometry.AmmannBeenker.registerSlice_add",
    "SpectralGeometry.AmmannBeenker.registerSlice_smul",
    "SpectralGeometry.AmmannBeenker.registerAssemble_mem",
    "SpectralGeometry.AmmannBeenker.registerProduct_summable",
    "SpectralGeometry.AmmannBeenker.registerRight_summable",
    "SpectralGeometry.AmmannBeenker.registerRightLinear_bound",
    "SpectralGeometry.AmmannBeenker.registerSwap_mem",
    "SpectralGeometry.AmmannBeenker.registerSwap_norm",
    "SpectralGeometry.AmmannBeenker.registerRe_mem",
    "SpectralGeometry.AmmannBeenker.registerIm_mem",
    "SpectralGeometry.AmmannBeenker.registerJoin_mem",
    "SpectralGeometry.AmmannBeenker.registerRe_add",
    "SpectralGeometry.AmmannBeenker.registerIm_add",
    "SpectralGeometry.AmmannBeenker.registerRe_smul",
    "SpectralGeometry.AmmannBeenker.registerIm_smul",
    "SpectralGeometry.AmmannBeenker.registerComplexLinear_bound",
    "SpectralGeometry.AmmannBeenker.radialDecoder_exact",
    "SpectralGeometry.AmmannBeenker.registerDiagonal_mem",
    "SpectralGeometry.AmmannBeenker.registerDiagonalLinear_bound",
    "SpectralGeometry.AmmannBeenker.radialInteractionProfile_continuous",
    "SpectralGeometry.AmmannBeenker.radialInteractionProfile_zero",
    "SpectralGeometry.AmmannBeenker.radialPairWeight_bound",
    "SpectralGeometry.AmmannBeenker.registerCoordinates_leftInverse",
    "SpectralGeometry.AmmannBeenker.registerCoordinates_rightInverse",
    "SpectralGeometry.AmmannBeenker.registerRelabel_mem",
    "SpectralGeometry.AmmannBeenker.registerRelabel_add",
    "SpectralGeometry.AmmannBeenker.registerRelabel_smul",
    "SpectralGeometry.AmmannBeenker.registerRelabelLinear_bound",
    "SpectralGeometry.AmmannBeenker.registerFiniteExchange_eigen",
    "SpectralGeometry.AmmannBeenker.parallelFinitePattern_separated",
    "SpectralGeometry.AmmannBeenker.parallelPairFamily_crossWeight_zero",
    "SpectralGeometry.AmmannBeenker.naturalParallelPairFamily_exists",
    "SpectralGeometry.AmmannBeenker.parallelRadialWeight_relabel",
    "SpectralGeometry.AmmannBeenker.parallelRegisterWeight_bound",
    "SpectralGeometry.AmmannBeenker.parallelPairFamily_weight_on_support",
    "SpectralGeometry.AmmannBeenker.naturalParallelRadialHamiltonian_basis",
    "SpectralGeometry.AmmannBeenker.naturalParallelRadialPropagator_factorizedPhase",
    "SpectralGeometry.AmmannBeenker.naturalParallelPairs_exact_preparation"
]
if (parallel_cfg.get("challenge_module"), parallel_cfg.get("solution_module")) != ("Palomar17Challenge", "Palomar17Solution"):
    errors.append("B11 must use separate Lake modules")
if parallel_cfg.get("theorem_names") != parallel_names or [s.get("lean") for s in parallel_meta.get("alignment", {}).get("statements", [])] != parallel_names:
    errors.append("B11 selected statements or metadata alignment differs")
if parallel_cfg.get("definition_names") != [] or parallel_cfg.get("permitted_axioms") != ["propext", "Quot.sound", "Classical.choice"] or parallel_cfg.get("permitted_axioms") != parallel_meta.get("status", {}).get("axioms"):
    errors.append("B11 definitions or permitted axioms differ")
if re.findall(r"^\s*(?:public\s+)?import\s+([^\n]+)", parallel_challenge, re.MULTILINE) != ["Mathlib"]:
    errors.append("B11 Challenge must import exactly Mathlib")
if re.findall(r"^\s*(?:public\s+)?import\s+([^\n]+)", parallel_solution, re.MULTILINE) != ["SpectralGeometry.AmmannBeenkerParallelPairGeometry"]:
    errors.append("B11 Solution import differs")
if len(parallel_challenge.splitlines()) > 1000 or len(parallel_challenge.encode("utf-8")) > 100 * 1024:
    errors.append("B11 Challenge exceeds source limits")
for qualified in parallel_names:
    if not re.search(r"^theorem " + re.escape(qualified.split(".")[-1]) + r"\b", parallel_challenge, re.MULTILINE):
        errors.append("B11 missing Challenge declaration: " + qualified)
parallel_summary = (parallel / "README.md").read_text(encoding="utf-8").split("## Executive summary\n\n", 1)[1].split("\n\n## Selected statements", 1)[0]
parallel_readme = readme.split("### 1.17. Exact simultaneous preparation of arbitrarily many independent identical entangled pairs without leakage on an Infinite Ammann–Beenker Graph\n\n", 1)[1].split("\n\n#### 1.17.1.", 1)[0]
parallel_proof = (root / "docs/natural-parallel-entangled-pairs.md").read_text(encoding="utf-8").split("## Executive summary\n\n", 1)[1].split("\n\n## Mathematical scope and dependencies", 1)[0]
if parallel_summary != parallel_meta["project"]["description"] or parallel_readme != parallel_summary or parallel_proof != parallel_summary:
    errors.append("Theorem 17 executive summary, proof record, package and metadata differ")
# A registered result must not reference its own registry ID as a predecessor.
# Restrict predecessor IDs to Chapter 1 before theorem 17, preserving the
# submitted metadata even when later registrations are added.
prior_readme, parallel_section = readme.split("### 1.17. ", 1)
registered_ids = set(re.findall(r"PALOMAR-\d{4}-\d{2}-\d{2}-\d+", prior_readme))
parallel_registry_id = "PALOMAR-2026-12-07-000025"
if parallel_registry_id not in parallel_section.split("\n## 7. References", 1)[0]:
    errors.append("Theorem 17 registration note is missing")
related_ids = [item.get("id") for item in parallel_meta.get("related_formalizations", [])]
if len(related_ids) != len(set(related_ids)) or set(related_ids) != registered_ids or parallel_registry_id in related_ids:
    errors.append("Theorem 17 metadata must reference every prior registry ID exactly once")

# Theorem 18 is the active candidate; every predecessor snapshot is preserved.
local_gate = root / "palomar/natural-single-qubit-unitary-control"
if local_gate.exists():
    gate_cfg = json.loads((local_gate / "comparator.json").read_text(encoding="utf-8"))
    gate_meta = json.loads((local_gate / "formalization.yaml").read_text(encoding="utf-8"))
    gate_challenge = (local_gate / "Palomar18Challenge.lean").read_text(encoding="utf-8")
    gate_solution = (local_gate / "Palomar18Solution.lean").read_text(encoding="utf-8")
    gate_names = [
        "SpectralGeometry.AmmannBeenker.admitted_zero",
        "SpectralGeometry.AmmannBeenker.mate_involutive",
        "SpectralGeometry.AmmannBeenker.canonicalPlateauHeight_ge_five",
        "SpectralGeometry.AmmannBeenker.plateauPotential_normalized_norm_le",
        "SpectralGeometry.AmmannBeenker.centralLift_admitted",
        "SpectralGeometry.AmmannBeenker.exact_recurrent_natural_plateau_pairs",
        "SpectralGeometry.AmmannBeenker.registerL2_summable_sq",
        "SpectralGeometry.AmmannBeenker.registerL2_mem_of_sq",
        "SpectralGeometry.AmmannBeenker.registerSlice_add",
        "SpectralGeometry.AmmannBeenker.registerSlice_smul",
        "SpectralGeometry.AmmannBeenker.registerAssemble_mem",
        "SpectralGeometry.AmmannBeenker.registerProduct_summable",
        "SpectralGeometry.AmmannBeenker.registerRight_summable",
        "SpectralGeometry.AmmannBeenker.registerRightLinear_bound",
        "SpectralGeometry.AmmannBeenker.registerSwap_mem",
        "SpectralGeometry.AmmannBeenker.registerSwap_norm",
        "SpectralGeometry.AmmannBeenker.registerRe_mem",
        "SpectralGeometry.AmmannBeenker.registerIm_mem",
        "SpectralGeometry.AmmannBeenker.registerJoin_mem",
        "SpectralGeometry.AmmannBeenker.registerRe_add",
        "SpectralGeometry.AmmannBeenker.registerIm_add",
        "SpectralGeometry.AmmannBeenker.registerRe_smul",
        "SpectralGeometry.AmmannBeenker.registerIm_smul",
        "SpectralGeometry.AmmannBeenker.registerComplexLinear_bound",
        "SpectralGeometry.AmmannBeenker.registerNonemptyHamiltonian_bound",
        "SpectralGeometry.AmmannBeenker.registerNonemptyHamiltonian_selfAdjoint",
        "SpectralGeometry.AmmannBeenker.registerNonemptyProduct_inner",
        "SpectralGeometry.AmmannBeenker.naturalFiniteRegisterPlane_dimension",
        "SpectralGeometry.AmmannBeenker.registerCoordinates_leftInverse",
        "SpectralGeometry.AmmannBeenker.registerCoordinates_rightInverse",
        "SpectralGeometry.AmmannBeenker.registerNonemptyProduct_apply",
        "SpectralGeometry.AmmannBeenker.registerRelabel_mem",
        "SpectralGeometry.AmmannBeenker.registerRelabel_apply",
        "SpectralGeometry.AmmannBeenker.registerRelabel_norm",
        "SpectralGeometry.AmmannBeenker.registerRelabel_add",
        "SpectralGeometry.AmmannBeenker.registerRelabel_smul",
        "SpectralGeometry.AmmannBeenker.registerRelabelLinear_bound",
        "SpectralGeometry.AmmannBeenker.registerFiniteExchange_eigen",
        "SpectralGeometry.AmmannBeenker.naturalFiniteExchange_inner",
        "SpectralGeometry.AmmannBeenker.naturalFiniteExchangePlane_dimension",
        "SpectralGeometry.AmmannBeenker.naturalFreeMatrix_unitary",
        "SpectralGeometry.AmmannBeenker.naturalSelectedGateFactor_spectator",
        "SpectralGeometry.AmmannBeenker.naturalSelectedGateVector_mem",
        "SpectralGeometry.AmmannBeenker.naturalSelectedRegister_allStatistics_gate_bounded",
        "SpectralGeometry.AmmannBeenker.naturalSelectedExchangeProtocol_occupation",
        "SpectralGeometry.AmmannBeenker.naturalSelectedRegisterProtocol_occupation",
        "SpectralGeometry.AmmannBeenker.naturalSelectedFamily_single",
        "SpectralGeometry.AmmannBeenker.naturalSelectedSupport_bound",
        "SpectralGeometry.AmmannBeenker.naturalSelectedPulse_resource_bounds"
    ]
    if (gate_cfg.get("challenge_module"), gate_cfg.get("solution_module")) != ("Palomar18Challenge", "Palomar18Solution"):
        errors.append("B11.1 module names differ")
    if gate_cfg.get("theorem_names") != gate_names or [s.get("lean") for s in gate_meta.get("alignment", {}).get("statements", [])] != gate_names:
        errors.append("B11.1 statement selection or metadata alignment differs")
    if gate_cfg.get("definition_names") != [] or gate_cfg.get("permitted_axioms") != ["propext", "Quot.sound", "Classical.choice"] or gate_cfg.get("permitted_axioms") != gate_meta.get("status", {}).get("axioms"):
        errors.append("B11.1 definition selection or permitted axioms differ")
    if re.findall(r"^\s*(?:public\s+)?import\s+([^\n]+)", gate_challenge, re.MULTILINE) != ["Mathlib"]:
        errors.append("B11.1 Challenge must import exactly Mathlib")
    if re.findall(r"^\s*(?:public\s+)?import\s+([^\n]+)", gate_solution, re.MULTILINE) != ["SpectralGeometry.AmmannBeenkerFiniteRegisterGateResources"]:
        errors.append("B11.1 Solution import differs")
    if len(gate_challenge.splitlines()) > 1000 or len(gate_challenge.encode("utf-8")) > 100 * 1024:
        errors.append("B11.1 Challenge exceeds source limits")
    for qualified in gate_names:
        if not re.search(r"^theorem " + re.escape(qualified.split(".")[-1]) + r"\b", gate_challenge, re.MULTILINE):
            errors.append("B11.1 missing Challenge declaration: " + qualified)
    gate_summary = (local_gate / "README.md").read_text(encoding="utf-8").split("## Executive summary\n\n", 1)[1].split("\n\n## Selected statements", 1)[0]
    gate_readme = readme.split("### 1.18. Exact independent single-qubit unitary control in arbitrarily large quantum registers, including entangled states, without leakage on an infinite Ammann–Beenker graph\n\n", 1)[1].split("\n\n#### 1.18.1.", 1)[0]
    gate_proof = (root / "docs/natural-single-qubit-unitary-control.md").read_text(encoding="utf-8").split("## Executive summary\n\n", 1)[1].split("\n\n## Mathematical scope", 1)[0]
    if gate_summary != gate_meta["project"]["description"] or gate_readme != gate_summary or gate_proof != gate_summary:
        errors.append("B11.1 executive summary, proof record, package and metadata differ")
    gate_predecessor_readme, gate_section = readme.split("### 1.18. ", 1)
    gate_registry_id = "PALOMAR-2026-12-08-000027"
    if gate_registry_id not in gate_section.split("\n## 7. References", 1)[0]:
        errors.append("Theorem 18 registration note is missing")
    gate_prior_ids = set(re.findall(r"PALOMAR-\d{4}-\d{2}-\d{2}-\d+", gate_predecessor_readme))
    gate_related_ids = [item.get("id") for item in gate_meta.get("related_formalizations", [])]
    if len(gate_related_ids) != len(set(gate_related_ids)) or set(gate_related_ids) != gate_prior_ids or gate_registry_id in gate_related_ids:
        errors.append("B11.1 metadata must reference every prior registry ID exactly once")

# Theorem 19 (B13): metadata lives only in its package.
if (root / "formalization.yaml").exists():
    errors.append("Root formalization.yaml must not exist; use per-theorem metadata")
b13 = root / "palomar/natural-selective-entangling-control"
try:
    b13_cfg = json.loads((b13 / "comparator.json").read_text(encoding="utf-8"))
    b13_meta = json.loads((b13 / "formalization.yaml").read_text(encoding="utf-8"))
    b13_challenge = (b13 / "B13Challenge.lean").read_text(encoding="utf-8")
    b13_solution = (b13 / "B13Solution.lean").read_text(encoding="utf-8")
    b13_names = b13_cfg.get("theorem_names", [])
    if (b13_cfg.get("challenge_module"), b13_cfg.get("solution_module")) != ("B13Challenge", "B13Solution"):
        errors.append("B13 module names differ")
    if len(b13_names) != len(set(b13_names)) or b13_names != [s.get("lean") for s in b13_meta.get("alignment", {}).get("statements", [])]:
        errors.append("B13 declaration selection or metadata alignment differs")
    if b13_cfg.get("definition_names") != [] or b13_cfg.get("permitted_axioms") != ["propext", "Quot.sound", "Classical.choice"] or b13_meta.get("status", {}).get("axioms") != b13_cfg.get("permitted_axioms"):
        errors.append("B13 permitted axioms or definition selection differs")
    if re.findall(r"^\s*(?:public\s+)?import\s+([^\n]+)", b13_challenge, re.MULTILINE) != ["Mathlib"]:
        errors.append("B13 Challenge must import exactly Mathlib")
    if re.findall(r"^\s*(?:public\s+)?import\s+([^\n]+)", b13_solution, re.MULTILINE) != ["SpectralGeometry.AmmannBeenkerFiniteRegisterRadial"]:
        errors.append("B13 Solution import differs")
    for qualified in b13_names:
        if not re.search(r"^theorem " + re.escape(qualified.split(".")[-1]) + r"\b", b13_challenge, re.MULTILINE):
            errors.append("B13 missing Challenge declaration: " + qualified)
    b13_summary = (b13 / "README.md").read_text(encoding="utf-8").split("## Executive summary\n\n", 1)[1].split("\n\n## Selected statements", 1)[0]
    b13_readme = readme.split("### 1.19. Exact programmable all-to-all two-qubit entangling control in arbitrarily large finite quantum registers without leakage on an infinite Ammann–Beenker graph\n\n", 1)[1].split("\n\n#### 1.19.1.", 1)[0]
    b13_proof = (root / "docs/natural-selective-entangling-control.md").read_text(encoding="utf-8").split("## Executive summary\n\n", 1)[1].split("\n\n## Complete mathematical proof record", 1)[0]
    if b13_summary != b13_meta["project"]["description"] or b13_readme != b13_summary or b13_proof != b13_summary:
        errors.append("Theorem 19 executive summary, proof record, package and metadata differ")
    # The compact B13 Challenge has passed independent comparison; enforce its hard size limits.
    if len(b13_challenge.splitlines()) > 1000 or len(b13_challenge.encode("utf-8")) > 100 * 1024:
        errors.append("B13 Challenge exceeds Palomar's 1000-line/100-KiB limits")
    for item in b13_meta["alignment"]["statements"]:
        proof_file = root / (item["module"].replace(".", "/") + ".lean")
        if not re.search(r"^(?:theorem|lemma)\s+" + re.escape(item["lean"].split(".")[-1]) + r"\b", proof_file.read_text(encoding="utf-8"), re.MULTILINE):
            errors.append("B13 incorrect source module mapping: " + item["lean"])
except (OSError, ValueError, KeyError, IndexError) as error:
    errors.append(f"Cannot inspect B13 research package: {error}")

for error in errors:
    print("Comparator coverage error:", error, file=sys.stderr)
if errors:
    sys.exit(1)
print(f"Single Mathlib-only Challenge: {len(statement.splitlines())} lines, "
      f"{len(statement.encode('utf-8'))} bytes; "
      f"{len(config['theorem_names'])} selected theorem(s) and "
      f"{len(config['definition_names'])} selected definitions.")
