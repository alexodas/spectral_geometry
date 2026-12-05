module

public import SpectralGeometry.AmmannBeenkerRadialInteraction

public section

/-!
# Exact radial action on the four compact product modes

The two rings have opposite lift parity. The finite-range radial
interaction is therefore constant on each of their configuration
blocks, and the original free generator is diagonal on the same basis.
-/

namespace SpectralGeometry.AmmannBeenker

noncomputable section

open scoped Classical

@[expose] def radialRingSign (b : Bool) : ℝ := if b then 1 else -1

theorem radial_firstRing_parity (i : Fin 8) :
    radialParity (firstRingVertex i).val = -1 := by
  fin_cases i <;> norm_num [radialParity, radialLiftSum, firstRingVertex,
    centralVertex_val, centralLift]

theorem radial_secondRing_parity (i : Fin 8) :
    radialParity (secondRingVertex i).val = 1 := by
  fin_cases i <;> norm_num [radialParity, radialLiftSum, secondRingVertex,
    centralVertex_val, centralLift]

theorem radialRegisterRing_support_parity (v : Vertex)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (b : Bool) (x : Vertex) (hx : naturalRegisterRing v b x ≠ 0) :
    radialParity x.val = radialRingSign b * radialParity v.val := by
  cases b
  · have hs : ∃ i : Fin 8, x = naturalRemoteFirstRing v.val i := by
      by_contra hn
      have hz := naturalRemoteUnitA_zero_off_ring v hrec x
        (fun i hi => hn ⟨i,hi⟩)
      apply hx
      apply Complex.ext <;>
        simp [naturalRegisterRing, naturalRegisterRingReal, registerRealEmbed,
          registerJoin_apply, hz]
    obtain ⟨i,rfl⟩ := hs
    have he := patchTranslateVertex_val v.val (firstRingVertex i)
      (central_recurrence_admitted v.val hrec _ (natural_firstRing_mem_patch i))
    change (naturalRemoteFirstRing v.val i).val = _ at he
    rw [he, radialParity_add, radial_firstRing_parity]
    rfl
  · have hs : ∃ i : Fin 8, x = naturalRemoteSecondRing v.val i := by
      by_contra hn
      have hz := naturalRemoteUnitB_zero_off_ring v hrec x
        (fun i hi => hn ⟨i,hi⟩)
      apply hx
      apply Complex.ext <;>
        simp [naturalRegisterRing, naturalRegisterRingReal, registerRealEmbed,
          registerJoin_apply, hz]
    obtain ⟨i,rfl⟩ := hs
    have he := patchTranslateVertex_val v.val (secondRingVertex i)
      (central_recurrence_admitted v.val hrec _ (natural_secondRing_mem_patch i))
    change (naturalRemoteSecondRing v.val i).val = _ at he
    rw [he, radialParity_add, radial_secondRing_parity]
    rfl

theorem radial_cell_radius (v x : Vertex) (hx : naturalRegisterCell v x) :
    ‖position x - position v‖ ≤ 2 := by
  obtain ⟨q,hq,he⟩ := hx
  have hp : position x = physical q.val + position v := by
    change physical x.val = physical q.val + physical v.val
    rw [he, physical_add]
  rw [hp, add_sub_cancel_right]
  exact centralLifts_radius ((mem_centralPatch q).mp hq)

@[expose] def radialCellRange (v w : Vertex) : ℝ :=
  ‖position v - position w‖ + 4

theorem radialCellRange_covers (v w x y : Vertex)
    (hx : naturalRegisterCell v x) (hy : naturalRegisterCell w y) :
    ‖position x - position y‖ ^ 2 ≤ radialCellRange v w ^ 2 := by
  have hh : ‖position x - position y‖ ≤ radialCellRange v w := by
    have he : position x - position y =
        (position x - position v + (position v - position w)) +
          (position w - position y) := by abel
    rw [he]
    calc
      _ ≤ ‖position x - position v + (position v - position w)‖ +
          ‖position w - position y‖ := norm_add_le _ _
      _ ≤ ‖position x - position v‖ + ‖position v - position w‖ +
          ‖position w - position y‖ :=
        by linarith [norm_add_le (position x - position v) (position v - position w)]
      _ ≤ radialCellRange v w := by
        rw [norm_sub_rev (position w) (position y)]
        unfold radialCellRange
        linarith [radial_cell_radius v x hx, radial_cell_radius w y hy]
  exact (sq_le_sq₀ (norm_nonneg _) (by unfold radialCellRange; positivity)).mpr hh

@[expose] def radialLogicalWeight (J : ℝ) (v w : Vertex)
    (p : Bool × Bool) : ℝ :=
  J * radialParity v.val * radialParity w.val *
    radialRingSign p.1 * radialRingSign p.2

theorem radialPairInteraction_basis (J : ℝ) (v w : Vertex)
    (hv : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (hw : ∀ n ∈ centralRecurrenceLifts, Admitted (n + w.val) ↔ Admitted n)
    (p : Bool × Bool) :
    radialPairInteraction J (radialCellRange v w) (naturalPairBasis v w p) =
      (radialLogicalWeight J v w p : ℂ) • naturalPairBasis v w p := by
  apply lp.ext
  funext z
  rcases z with ⟨x,y⟩
  rw [radialPairInteraction_apply]
  change (radialPairWeight J (radialCellRange v w) (x,y) : ℂ) *
      naturalPairBasis v w p (x,y) =
    (radialLogicalWeight J v w p : ℂ) * naturalPairBasis v w p (x,y)
  by_cases hx : naturalRegisterRing v p.1 x = 0
  · simp [naturalPairBasis, registerProduct_apply, hx]
  by_cases hy : naturalRegisterRing w p.2 y = 0
  · simp [naturalPairBasis, registerProduct_apply, hy]
  have hcx : naturalRegisterCell v x := by
    by_contra h
    exact hx (naturalRegisterRing_zero_outside v x p.1 h)
  have hcy : naturalRegisterCell w y := by
    by_contra h
    exact hy (naturalRegisterRing_zero_outside w y p.2 h)
  have he : radialPairWeight J (radialCellRange v w) (x,y) =
      radialLogicalWeight J v w p := by
    rw [radialPairWeight_exact x y (radialCellRange_covers v w x y hcx hcy),
      radialRegisterRing_support_parity v hv p.1 x hx,
      radialRegisterRing_support_parity w hw p.2 y hy]
    unfold radialLogicalWeight
    ring
  rw [he]

@[expose] def radialRingEnergy (b : Bool) : ℝ :=
  if b then canonicalPlateauHeight + 1 / 4 else canonicalPlateauHeight + 3 / 16

theorem radialRegisterReal_ring_eigen (v : Vertex) (hr : 4 < ‖position v‖)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (b : Bool) :
    canonicalPlateauHamiltonian (naturalRegisterRingReal v b) =
      radialRingEnergy b • naturalRegisterRingReal v b := by
  obtain ⟨ha,hb⟩ := naturalPlateauPair_eigenvectors v hr hrec
  cases b
  · change canonicalPlateauHamiltonian ((1 / Real.sqrt 8 : ℝ) • translatedCompactA v.val) =
      (canonicalPlateauHeight + 3 / 16) •
        ((1 / Real.sqrt 8 : ℝ) • translatedCompactA v.val)
    rw [map_smul, ha]
    module
  · change canonicalPlateauHamiltonian ((1 / Real.sqrt 8 : ℝ) • translatedCompactB v.val) =
      (canonicalPlateauHeight + 1 / 4) •
        ((1 / Real.sqrt 8 : ℝ) • translatedCompactB v.val)
    rw [map_smul, hb]
    module

theorem radialRegisterRing_eigen (v : Vertex) (hr : 4 < ‖position v‖)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (b : Bool) :
    naturalComplexFamilyHamiltonian ∅ (fun _ => 0) (fun _ => 0)
      (naturalRegisterRing v b) =
        (radialRingEnergy b : ℂ) • naturalRegisterRing v b := by
  unfold naturalComplexFamilyHamiltonian naturalRegisterRing
  rw [registerComplexify_embed]
  have he : naturalFamilyHamiltonian ∅ (fun _ => 0) (fun _ => 0) =
      canonicalPlateauHamiltonian := by simp [naturalFamilyHamiltonian]
  rw [he, radialRegisterReal_ring_eigen v hr hrec b]
  apply lp.ext
  funext x
  change (⟨radialRingEnergy b * naturalRegisterRingReal v b x, 0⟩ : ℂ) =
    (radialRingEnergy b : ℂ) * (⟨naturalRegisterRingReal v b x, 0⟩ : ℂ)
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

@[expose] def radialLogicalEnergy (J : ℝ) (v w : Vertex)
    (p : Bool × Bool) : ℝ :=
  radialRingEnergy p.1 + radialRingEnergy p.2 + radialLogicalWeight J v w p

theorem naturalRadialPairHamiltonian_basis (J : ℝ) (v w : Vertex)
    (hrv : 4 < ‖position v‖) (hrw : 4 < ‖position w‖)
    (hv : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (hw : ∀ n ∈ centralRecurrenceLifts, Admitted (n + w.val) ↔ Admitted n)
    (p : Bool × Bool) :
    naturalRadialPairHamiltonian J (radialCellRange v w) (naturalPairBasis v w p) =
      (radialLogicalEnergy J v w p : ℂ) • naturalPairBasis v w p := by
  unfold naturalRadialPairHamiltonian
  rw [ContinuousLinearMap.add_apply, radialPairInteraction_basis J v w hv hw p]
  unfold naturalPairHamiltonian
  change registerPairHamiltonian (naturalComplexFamilyHamiltonian ∅ (fun _ => 0) (fun _ => 0))
      (registerProduct (naturalRegisterRing v p.1) (naturalRegisterRing w p.2)) +
      (radialLogicalWeight J v w p : ℂ) • naturalPairBasis v w p = _
  rw [registerPairHamiltonian_product, radialRegisterRing_eigen v hrv hv p.1,
    radialRegisterRing_eigen w hrw hw p.2, registerProduct_smul_left,
    registerProduct_smul_right]
  change (radialRingEnergy p.1 : ℂ) • naturalPairBasis v w p +
      (radialRingEnergy p.2 : ℂ) • naturalPairBasis v w p +
      (radialLogicalWeight J v w p : ℂ) • naturalPairBasis v w p = _
  simp only [radialLogicalEnergy, Complex.ofReal_add, add_smul]

theorem naturalRadialPairPlane_invariant (J : ℝ) (v w : Vertex)
    (hrv : 4 < ‖position v‖) (hrw : 4 < ‖position w‖)
    (hv : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (hw : ∀ n ∈ centralRecurrenceLifts, Admitted (n + w.val) ↔ Admitted n)
    (f : AmmannBeenkerTwoParticleHilbert) (hf : f ∈ naturalPairPlane v w) :
    naturalRadialPairHamiltonian J (radialCellRange v w) f ∈ naturalPairPlane v w := by
  have hle : naturalPairPlane v w ≤
      (naturalPairPlane v w).comap
        (naturalRadialPairHamiltonian J (radialCellRange v w)).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p,rfl⟩
    change naturalRadialPairHamiltonian J (radialCellRange v w)
      (naturalPairBasis v w p) ∈ naturalPairPlane v w
    rw [naturalRadialPairHamiltonian_basis J v w hrv hrw hv hw p]
    exact (naturalPairPlane v w).smul_mem _ (naturalPairBasis_mem v w p)
  exact hle hf

open scoped InnerProductSpace in
theorem naturalRadialPairPlane_orthogonal_invariant (J : ℝ) (v w : Vertex)
    (hrv : 4 < ‖position v‖) (hrw : 4 < ‖position w‖)
    (hv : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (hw : ∀ n ∈ centralRecurrenceLifts, Admitted (n + w.val) ↔ Admitted n)
    (f : AmmannBeenkerTwoParticleHilbert) (hf : f ∈ (naturalPairPlane v w)ᗮ) :
    naturalRadialPairHamiltonian J (radialCellRange v w) f ∈ (naturalPairPlane v w)ᗮ := by
  exact registerInvariant_orthogonal _
    (fun a b => (naturalRadialPairHamiltonian_selfAdjoint J (radialCellRange v w)).isSymmetric a b)
    _ (fun g hg => naturalRadialPairPlane_invariant J v w hrv hrw hv hw g hg) f hf

end
end SpectralGeometry.AmmannBeenker
