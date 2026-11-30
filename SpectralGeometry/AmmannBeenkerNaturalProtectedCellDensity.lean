module

public import SpectralGeometry.AmmannBeenkerNaturalProtectedCellPacking

public section

/-!
# Explicit finite-region capacity and positive lower density

Invert the verified square packing bound and count only defects inside
the physical disk. The estimates concern disjoint selectable cells, not
all occurrences of the patch. The adversarial defect threshold is sufficient,
not optimal, and assumes finite spatial support for the perturbation.
-/

namespace SpectralGeometry.AmmannBeenker

noncomputable section

open scoped Classical

@[expose] def naturalLocalDefectCount (F : Finset Vertex) (R : ℝ) : ℕ :=
  (F.filter (fun w => ‖position w‖ ≤ R)).card

/-- All properties needed for exact protection of a selected family in
a closed physical disk, including the full candidate neighborhoods. -/
@[expose] def naturalProtectedFamilyInDisk
    (F T : Finset Vertex) (D R : ℝ) : Prop :=
  (∀ v ∈ T, 4 < ‖position v‖ ∧
    (∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n) ∧
    (∀ n ∈ centralRecurrenceLifts, ‖physical (n + v.val)‖ ≤ R) ∧
    (∀ w ∈ F, w ∉ naturalRemoteCell v.val)) ∧
  (∀ v ∈ T, ∀ w ∈ T, v ≠ w →
    D < dist (position v) (position w) ∧
    ∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
      n + v.val ≠ m + w.val) ∧
  (∀ P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex,
    naturalLocalizedDefect F P → ∀ x, P (naturalFamilyProjection T x) = 0)

theorem naturalLocalDefectCount_mono (F : Finset Vertex) {r R : ℝ}
    (h : r ≤ R) : naturalLocalDefectCount F r ≤ naturalLocalDefectCount F R := by
  unfold naturalLocalDefectCount
  apply Finset.card_le_card
  intro w hw
  obtain ⟨hwF, hwR⟩ := Finset.mem_filter.mp hw
  exact Finset.mem_filter.mpr ⟨hwF, hwR.trans h⟩

theorem naturalLocalDefectCount_le_card (F : Finset Vertex) (R : ℝ) :
    naturalLocalDefectCount F R ≤ F.card := by
  unfold naturalLocalDefectCount
  exact Finset.card_le_card (Finset.filter_subset _ _)

set_option maxRecDepth 4096 in
theorem natural_protected_packing_in_larger_disk
    (F : Finset Vertex) (D : ℝ) (hD : 0 ≤ D) (k : ℕ) (R : ℝ)
    (hR : naturalProtectedPackingRadius D k ≤ R) :
    ∃ T : Finset Vertex, k * k ≤ T.card + naturalLocalDefectCount F R ∧
      naturalProtectedFamilyInDisk F T D R := by
  obtain ⟨T, hc, hp, hs, ha⟩ := natural_protected_packing_square F D hD k
  have hlocal : naturalLocalDefectCount F (naturalProtectedPackingRadius D k) ≤
      naturalLocalDefectCount F R := naturalLocalDefectCount_mono F hR
  change k * k - naturalLocalDefectCount F (naturalProtectedPackingRadius D k) ≤
    T.card at hc
  refine ⟨T, by omega, ?_⟩
  refine ⟨?_, hs, ha⟩
  intro v hv
  obtain ⟨hr, hrec, hb, havoid⟩ := hp v hv
  exact ⟨hr, hrec, fun n hn => (hb n hn).trans hR, havoid⟩

/-- A sufficient radius for N protected cells when at most m defect
vertices occur within that radius. No restriction on defects outside it. -/
theorem natural_protected_capacity_local
    (F : Finset Vertex) (D : ℝ) (hD : 0 ≤ D) (N m : ℕ)
    (hm : naturalLocalDefectCount F
      (naturalProtectedPackingRadius D ⌈Real.sqrt ((N + m : ℕ) : ℝ)⌉₊) ≤ m) :
    ∃ T : Finset Vertex, N ≤ T.card ∧
      naturalProtectedFamilyInDisk F T D
        (naturalProtectedPackingRadius D ⌈Real.sqrt ((N + m : ℕ) : ℝ)⌉₊) := by
  let q : ℝ := Real.sqrt ((N + m : ℕ) : ℝ)
  let k : ℕ := ⌈q⌉₊
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hsq : q ^ 2 = ((N + m : ℕ) : ℝ) :=
    Real.sq_sqrt (Nat.cast_nonneg _)
  have hk : q ≤ (k : ℝ) := Nat.le_ceil q
  have hsqle : q ^ 2 ≤ (k : ℝ) ^ 2 :=
    (sq_le_sq₀ hq (Nat.cast_nonneg _)).mpr hk
  have hnum : N + m ≤ k * k := by
    rw [hsq, pow_two] at hsqle
    exact_mod_cast hsqle
  obtain ⟨T, hc, hp⟩ := natural_protected_packing_in_larger_disk
    F D hD k (naturalProtectedPackingRadius D k) le_rfl
  change naturalLocalDefectCount F (naturalProtectedPackingRadius D k) ≤ m at hm
  exact ⟨T, by omega, hp⟩

theorem natural_protected_capacity_radius_upper
    (D : ℝ) (hD : 0 ≤ D) (N m : ℕ) :
    naturalProtectedPackingRadius D ⌈Real.sqrt ((N + m : ℕ) : ℝ)⌉₊ ≤
      145 + 2 * (145 + D) * (Real.sqrt ((N + m : ℕ) : ℝ) + 1) := by
  have hk := Nat.ceil_lt_add_one (Real.sqrt_nonneg ((N + m : ℕ) : ℝ))
  unfold naturalProtectedPackingRadius
  have hL : 0 ≤ 2 * (145 + D) := by linarith
  linarith [mul_le_mul_of_nonneg_left hk.le hL]

/-- Global budget corollary with an explicit square-root radius.
It is sufficient to use the total cardinality of the defect support. -/
theorem natural_protected_capacity_sqrt_radius
    (F : Finset Vertex) (D : ℝ) (hD : 0 ≤ D) (N : ℕ) :
    ∃ R : ℝ, R ≤ 145 + 2 * (145 + D) *
        (Real.sqrt ((N + F.card : ℕ) : ℝ) + 1) ∧
      ∃ T : Finset Vertex, N ≤ T.card ∧ naturalProtectedFamilyInDisk F T D R := by
  let R := naturalProtectedPackingRadius D ⌈Real.sqrt ((N + F.card : ℕ) : ℝ)⌉₊
  obtain ⟨T, hc, hp⟩ := natural_protected_capacity_local F D hD N F.card
    (naturalLocalDefectCount_le_card F R)
  exact ⟨R, natural_protected_capacity_radius_upper D hD N F.card, T, hc, hp⟩

/-- At every sufficiently large real radius R, the surviving count plus
the local defect count dominates a positive constant times R squared. -/
theorem natural_protected_quadratic_count
    (F : Finset Vertex) (D : ℝ) (hD : 0 ≤ D) (R : ℝ)
    (hR : 2 * (145 + 2 * (145 + D)) ≤ R) :
    ∃ T : Finset Vertex,
      R ^ 2 ≤ 4 * (2 * (145 + D)) ^ 2 *
        ((T.card : ℝ) + (naturalLocalDefectCount F R : ℝ)) ∧
      naturalProtectedFamilyInDisk F T D R := by
  let L : ℝ := 2 * (145 + D)
  have hL : 0 < L := by dsimp [L]; linarith
  change 2 * (145 + L) ≤ R at hR
  have hR0 : 0 ≤ R := by linarith
  have hq : 0 ≤ (R - 145) / L := div_nonneg (by linarith) hL.le
  let k : ℕ := ⌊(R - 145) / L⌋₊
  have hklo : (k : ℝ) ≤ (R - 145) / L := Nat.floor_le hq
  have hkhi : (R - 145) / L < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hk1 := (le_div_iff₀ hL).mp hklo
  have hk2 := (div_lt_iff₀ hL).mp hkhi
  have hradius : naturalProtectedPackingRadius D k ≤ R := by
    unfold naturalProtectedPackingRadius
    change 145 + L * (k : ℝ) ≤ R
    linarith
  obtain ⟨T, hc, hp⟩ := natural_protected_packing_in_larger_disk F D hD k R hradius
  have hRk : R ≤ 2 * L * (k : ℝ) := by
    linarith
  have hRk0 : 0 ≤ 2 * L * (k : ℝ) := by positivity
  have hsq := (sq_le_sq₀ hR0 hRk0).mpr hRk
  have hcount : (k : ℝ) ^ 2 ≤ (T.card : ℝ) +
      (naturalLocalDefectCount F R : ℝ) := by
    rw [pow_two]
    exact_mod_cast hc
  have hmul := mul_le_mul_of_nonneg_left hcount
    (show 0 ≤ 4 * L ^ 2 by positivity)
  refine ⟨T, ?_, hp⟩
  change R ^ 2 ≤ 4 * L ^ 2 *
    ((T.card : ℝ) + (naturalLocalDefectCount F R : ℝ))
  calc
    R ^ 2 ≤ (2 * L * (k : ℝ)) ^ 2 := hsq
    _ = 4 * L ^ 2 * (k : ℝ) ^ 2 := by ring
    _ ≤ _ := hmul

/-- A sufficient adversarial density threshold. If the local number
of defect vertices is at most half the guaranteed quadratic capacity,
the protected family retains a positive quadratic lower count. -/
theorem natural_protected_positive_lower_density
    (F : Finset Vertex) (D : ℝ) (hD : 0 ≤ D) (R : ℝ)
    (hR : 2 * (145 + 2 * (145 + D)) ≤ R)
    (hm : 8 * (2 * (145 + D)) ^ 2 * (naturalLocalDefectCount F R : ℝ) ≤ R ^ 2) :
    ∃ T : Finset Vertex,
      R ^ 2 ≤ 8 * (2 * (145 + D)) ^ 2 * (T.card : ℝ) ∧
      naturalProtectedFamilyInDisk F T D R := by
  obtain ⟨T, hc, hp⟩ := natural_protected_quadratic_count F D hD R hR
  rw [mul_add] at hc
  refine ⟨T, ?_, hp⟩
  linarith

end
end SpectralGeometry.AmmannBeenker
