module

public import SpectralGeometry.AmmannBeenkerNaturalLeakageSaturation

public section

/-!
# Normalized ring basis for the actual natural-cell leakage projection

The first normalized mode is reused from the saturation theorem. The
second mode and the change of basis refer to the same full infinite
Hilbert space and the same projection used in the leakage theorem.
No additional Hamiltonian or spectral assumption is introduced.
-/

namespace SpectralGeometry.AmmannBeenker

noncomputable section

open scoped Classical

/-- Unit second-ring mode, with the normalization of the first-ring mode
used in the exact leakage saturation theorem. -/
@[expose] def naturalRemoteUnitB (v : Vertex) : TileHilbert Vertex :=
  (1 / Real.sqrt 8 : ℝ) • translatedCompactB v.val

theorem naturalRemoteUnitB_norm (v : Vertex)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n) :
    ‖naturalRemoteUnitB v‖ = 1 := by
  obtain ⟨_, hb, _⟩ := translatedCompact_inner_products v.val hrec
  rw [real_inner_self_eq_norm_sq] at hb
  have hs : ‖translatedCompactB v.val‖ = Real.sqrt 8 := by
    rw [← hb, Real.sqrt_sq (norm_nonneg _)]
  have hp : 0 < Real.sqrt (8 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  unfold naturalRemoteUnitB
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), hs]
  exact div_mul_cancel₀ 1 (ne_of_gt hp)

theorem naturalRemoteUnitAB_inner (v : Vertex)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n) :
    inner ℝ (naturalExchangeUnitA v) (naturalRemoteUnitB v) = 0 := by
  obtain ⟨_, _, hab⟩ := translatedCompact_inner_products v.val hrec
  simp [naturalExchangeUnitA, naturalRemoteUnitB, real_inner_smul_left,
    real_inner_smul_right, hab]

theorem naturalRemoteUnitAB_orthonormal (v : Vertex)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n) :
    ‖naturalExchangeUnitA v‖ = 1 ∧ ‖naturalRemoteUnitB v‖ = 1 ∧
      inner ℝ (naturalExchangeUnitA v) (naturalRemoteUnitB v) = 0 :=
  ⟨naturalExchangeUnitA_norm v hrec, naturalRemoteUnitB_norm v hrec,
    naturalRemoteUnitAB_inner v hrec⟩

/-- Exact change of basis for the existing dark/bright projection. -/
theorem naturalRemoteProjection_unitAB (v : Vertex) (x : TileHilbert Vertex) :
    naturalRemoteProjection v.val x =
      inner ℝ (naturalExchangeUnitA v) x • naturalExchangeUnitA v +
      inner ℝ (naturalRemoteUnitB v) x • naturalRemoteUnitB v := by
  have hs : (Real.sqrt (8 : ℝ)) ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt (8 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hc : (1 / Real.sqrt (8 : ℝ)) * (1 / Real.sqrt 8) = 1 / 8 := by
    field_simp [hn] <;> nlinarith [hs]
  have hcoef (r : ℝ) :
      ((1 / Real.sqrt (8 : ℝ)) * r) * (1 / Real.sqrt 8) = (1 / 8) * r := by
    calc
      _ = ((1 / Real.sqrt (8 : ℝ)) * (1 / Real.sqrt 8)) * r := by ring
      _ = _ := by rw [hc]
  calc
    naturalRemoteProjection v.val x =
        ((1 / 8 : ℝ) * inner ℝ (translatedCompactA v.val) x) •
          translatedCompactA v.val +
        ((1 / 8 : ℝ) * inner ℝ (translatedCompactB v.val) x) •
          translatedCompactB v.val := by
      rw [naturalRemoteProjection_apply, naturalRemotePart]
      simp only [naturalRemoteDark, naturalRemoteBright, inner_add_left,
        inner_sub_left, real_inner_smul_left]
      module
    _ = _ := by
      simp only [naturalExchangeUnitA, naturalRemoteUnitB, real_inner_smul_left,
        smul_smul, hcoef]

/-- The selected singleton in the finite-family theorem is this very projection. -/
theorem naturalSingletonProjection_unitAB (v : Vertex) (x : TileHilbert Vertex) :
    naturalFamilyProjection {v} x =
      inner ℝ (naturalExchangeUnitA v) x • naturalExchangeUnitA v +
      inner ℝ (naturalRemoteUnitB v) x • naturalRemoteUnitB v := by
  simpa only [naturalFamilyProjection_apply, Finset.sum_singleton] using
    naturalRemoteProjection_unitAB v x

/-- The two original alternating sign patterns, in the actual cyclic ordering. -/
theorem compactA_ring_sign (i : Fin 8) :
    compactA (firstRingVertex i) = if i.val % 2 = 0 then 1 else -1 := by
  fin_cases i <;>
    norm_num [compactA, lp.coeFn_add, lp.coeFn_sub, Pi.add_apply, Pi.sub_apply,
      latticeSingle_apply, firstRingVertex, centralVertex_val, centralLift,
      funext_iff, Fin.forall_fin_succ]

theorem compactB_ring_sign (i : Fin 8) :
    compactB (secondRingVertex i) = if i.val % 2 = 0 then 1 else -1 := by
  fin_cases i <;>
    norm_num [compactB, lp.coeFn_add, lp.coeFn_sub, Pi.add_apply, Pi.sub_apply,
      latticeSingle_apply, secondRingVertex, centralVertex_val, centralLift,
      funext_iff, Fin.forall_fin_succ]

theorem naturalRemoteUnitA_ring (v : Vertex)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (i : Fin 8) :
    naturalExchangeUnitA v (naturalRemoteFirstRing v.val i) =
      (1 / Real.sqrt 8) * (if i.val % 2 = 0 then 1 else -1) := by
  have he : (naturalRemoteFirstRing v.val i).val = (firstRingVertex i).val + v.val :=
    patchTranslateVertex_val v.val (firstRingVertex i)
      (central_recurrence_admitted v.val hrec _ (natural_firstRing_mem_patch i))
  simp only [naturalExchangeUnitA, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    translatedCompactA]
  rw [translateFiniteState_apply_supported centralPatch v.val compactA
    compactA_supported_centralPatch _ _ he, compactA_ring_sign]

theorem naturalRemoteUnitB_ring (v : Vertex)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (i : Fin 8) :
    naturalRemoteUnitB v (naturalRemoteSecondRing v.val i) =
      (1 / Real.sqrt 8) * (if i.val % 2 = 0 then 1 else -1) := by
  have he : (naturalRemoteSecondRing v.val i).val = (secondRingVertex i).val + v.val :=
    patchTranslateVertex_val v.val (secondRingVertex i)
      (central_recurrence_admitted v.val hrec _ (natural_secondRing_mem_patch i))
  simp only [naturalRemoteUnitB, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    translatedCompactB]
  rw [translateFiniteState_apply_supported centralPatch v.val compactB
    compactB_supported_centralPatch _ _ he, compactB_ring_sign]

theorem naturalRemoteUnitA_zero_off_ring (v : Vertex)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (w : Vertex) (hw : ∀ i : Fin 8, w ≠ naturalRemoteFirstRing v.val i) :
    naturalExchangeUnitA v w = 0 := by
  have hz : translatedCompactA v.val w = 0 := by
    by_contra hn
    change translateFiniteState centralPatch v.val compactA w ≠ 0 at hn
    obtain ⟨u, hu, he⟩ := translateFiniteState_nonzero centralPatch v.val compactA w hn
    have hu' : compactA u ≠ 0 := by
      intro hzero
      apply hn
      rw [translateFiniteState_apply_supported centralPatch v.val compactA
        compactA_supported_centralPatch u w he, hzero]
    obtain ⟨i, hi⟩ := compactA_support hu'
    apply hw i
    apply Subtype.ext
    rw [he, hi]
    exact (patchTranslateVertex_val v.val (firstRingVertex i)
      (central_recurrence_admitted v.val hrec _ (natural_firstRing_mem_patch i))).symm
  simp only [naturalExchangeUnitA, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hz, mul_zero]

theorem naturalRemoteUnitB_zero_off_ring (v : Vertex)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (w : Vertex) (hw : ∀ i : Fin 8, w ≠ naturalRemoteSecondRing v.val i) :
    naturalRemoteUnitB v w = 0 := by
  have hz : translatedCompactB v.val w = 0 := by
    by_contra hn
    change translateFiniteState centralPatch v.val compactB w ≠ 0 at hn
    obtain ⟨u, hu, he⟩ := translateFiniteState_nonzero centralPatch v.val compactB w hn
    have hu' : compactB u ≠ 0 := by
      intro hzero
      apply hn
      rw [translateFiniteState_apply_supported centralPatch v.val compactB
        compactB_supported_centralPatch u w he, hzero]
    obtain ⟨i, hi⟩ := compactB_support hu'
    apply hw i
    apply Subtype.ext
    rw [he, hi]
    exact (patchTranslateVertex_val v.val (secondRingVertex i)
      (central_recurrence_admitted v.val hrec _ (natural_secondRing_mem_patch i))).symm
  simp only [naturalRemoteUnitB, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hz, mul_zero]

/-- The actual full-space leakage map is determined by its two ring residuals.
This is the algebraic reduction preceding the operator-norm calculation. -/
theorem naturalRemoteLeakageCoupling_unitAB (v : Vertex)
    (P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex) (x : TileHilbert Vertex) :
    naturalLeakageCoupling (naturalRemoteProjection v.val) P x =
      inner ℝ (naturalExchangeUnitA v) x •
        naturalProjectionComplement (naturalRemoteProjection v.val) (P (naturalExchangeUnitA v)) +
      inner ℝ (naturalRemoteUnitB v) x •
        naturalProjectionComplement (naturalRemoteProjection v.val) (P (naturalRemoteUnitB v)) := by
  rw [naturalLeakageCoupling_apply, naturalRemoteProjection_unitAB]
  simp only [map_add, map_smul]

end
end SpectralGeometry.AmmannBeenker
