module

public import SpectralGeometry.AmmannBeenkerNaturalLeakage

public section

/-!
# Bounded projections onto finite families of natural compact planes

This first projection checkpoint uses the existing normalized dark and bright
directions and the exact orthogonality of disjoint recurrent cells.
-/

namespace SpectralGeometry.AmmannBeenker

noncomputable section

open scoped Classical

/-- Bounded version of the single-cell selected-plane component. -/
@[expose] def naturalRemoteProjection (t : Lattice) :
    TileHilbert Vertex →L[ℝ] TileHilbert Vertex :=
  InnerProductSpace.rankOne ℝ (naturalRemoteDark t) (naturalRemoteDark t) +
    InnerProductSpace.rankOne ℝ (naturalRemoteBright t) (naturalRemoteBright t)

theorem naturalRemoteProjection_apply (t : Lattice) (x : TileHilbert Vertex) :
    naturalRemoteProjection t x = naturalRemotePart t x := by
  simp only [naturalRemoteProjection, ContinuousLinearMap.add_apply,
    InnerProductSpace.rankOne_apply, naturalRemotePart]

theorem naturalRemoteProjection_idempotent (t : Lattice)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + t) ↔ Admitted n)
    (x : TileHilbert Vertex) :
    naturalRemoteProjection t (naturalRemoteProjection t x) =
      naturalRemoteProjection t x := by
  simp only [naturalRemoteProjection_apply, naturalRemotePart_idempotent t hrec]

theorem naturalRemoteProjection_symmetric (t : Lattice) (x y : TileHilbert Vertex) :
    inner ℝ (naturalRemoteProjection t x) y =
      inner ℝ x (naturalRemoteProjection t y) := by
  simp only [naturalRemoteProjection_apply, naturalRemotePart, inner_add_left,
    inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm x (naturalRemoteDark t), real_inner_comm x (naturalRemoteBright t)]
  ring

theorem naturalRemoteProjection_cross_zero (v w : Vertex)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (hdis : ∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
      n + v.val ≠ m + w.val)
    (x : TileHilbert Vertex) :
    naturalRemoteProjection v.val (naturalRemoteProjection w.val x) = 0 := by
  have hD : inner ℝ (naturalRemoteDark v.val) (naturalRemotePart w.val x) = 0 := by
    simpa only [one_smul, zero_smul, add_zero, naturalRemotePart] using
      naturalTwoState_cross_inner v w hrec hdis 1 0
        (inner ℝ (naturalRemoteDark w.val) x) (inner ℝ (naturalRemoteBright w.val) x)
  have hB : inner ℝ (naturalRemoteBright v.val) (naturalRemotePart w.val x) = 0 := by
    simpa only [one_smul, zero_smul, zero_add, naturalRemotePart] using
      naturalTwoState_cross_inner v w hrec hdis 0 1
        (inner ℝ (naturalRemoteDark w.val) x) (inner ℝ (naturalRemoteBright w.val) x)
  simp only [naturalRemoteProjection_apply]
  change inner ℝ (naturalRemoteDark v.val) (naturalRemotePart w.val x) •
      naturalRemoteDark v.val +
    inner ℝ (naturalRemoteBright v.val) (naturalRemotePart w.val x) •
      naturalRemoteBright v.val = 0
  simp only [hD, hB, zero_smul, add_zero]

/-- Finite sum of bounded single-cell maps. No disjointness is needed
for the definition, but it is needed for idempotence. -/
@[expose] def naturalFamilyProjection (S : Finset Vertex) :
    TileHilbert Vertex →L[ℝ] TileHilbert Vertex :=
  ∑ v ∈ S, naturalRemoteProjection v.val

theorem naturalFamilyProjection_apply (S : Finset Vertex) (x : TileHilbert Vertex) :
    naturalFamilyProjection S x = ∑ v ∈ S, naturalRemoteProjection v.val x := by
  rw [naturalFamilyProjection, ContinuousLinearMap.sum_apply]

theorem naturalFamilyProjection_symmetric (S : Finset Vertex) (x y : TileHilbert Vertex) :
    inner ℝ (naturalFamilyProjection S x) y =
      inner ℝ x (naturalFamilyProjection S y) := by
  simp only [naturalFamilyProjection_apply, sum_inner, inner_sum,
    naturalRemoteProjection_symmetric]

theorem naturalFamilyProjection_cell (S : Finset Vertex)
    (hrec : ∀ v ∈ S, ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
        n + v.val ≠ m + w.val)
    (v : Vertex) (hv : v ∈ S) (x : TileHilbert Vertex) :
    naturalRemoteProjection v.val (naturalFamilyProjection S x) =
      naturalRemoteProjection v.val x := by
  rw [naturalFamilyProjection_apply, map_sum, Finset.sum_eq_single_of_mem v hv]
  · exact naturalRemoteProjection_idempotent v.val (hrec v hv) x
  · intro w hw hwv
    exact naturalRemoteProjection_cross_zero v w (hrec v hv)
      (hd v hv w hw (Ne.symm hwv)) x

theorem naturalFamilyProjection_idempotent (S : Finset Vertex)
    (hrec : ∀ v ∈ S, ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
        n + v.val ≠ m + w.val)
    (x : TileHilbert Vertex) :
    naturalFamilyProjection S (naturalFamilyProjection S x) =
      naturalFamilyProjection S x := by
  calc
    naturalFamilyProjection S (naturalFamilyProjection S x) =
        ∑ v ∈ S, naturalRemoteProjection v.val (naturalFamilyProjection S x) :=
      naturalFamilyProjection_apply S _
    _ = ∑ v ∈ S, naturalRemoteProjection v.val x := by
      apply Finset.sum_congr rfl
      intro v hv
      exact naturalFamilyProjection_cell S hrec hd v hv x
    _ = naturalFamilyProjection S x := (naturalFamilyProjection_apply S x).symm
 
end
end SpectralGeometry.AmmannBeenker
