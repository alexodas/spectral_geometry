module
public import Mathlib
public section
/-!
# Exact Simultaneous Leakage-Free State Preparation in Arbitrarily Many Localized Two-State Subspaces of an Infinite Ammann–Beenker Graph
Concrete bounded plateau, spatially selective controls and full-graph finite-family dynamics.
Only theorem statements have proof placeholders. Model and trajectory definitions are concrete.
-/
namespace SpectralGeometry
noncomputable section
@[expose] abbrev TileHilbert (Tile : Type*) : Type _ := lp (fun _ : Tile => ℝ) 2
-- Source module: SpectralGeometry.InfiniteOnsiteCompactResolvent
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
variable {Tile : Type*}
@[expose] noncomputable def infiniteOnsiteDiagonalContraction
    (c : Tile → ℝ) (hc : ∀ t : Tile, ‖c t‖ ≤ 1) :
    TileHilbert Tile →L[ℝ] TileHilbert Tile := by
  let F : TileHilbert Tile →ₗ[ℝ] TileHilbert Tile :=
    { toFun := fun f =>
        ⟨(fun t : Tile => c t * f t : PreLp (fun _ : Tile => ℝ)),
          f.property.mono' (fun t => by
            calc
              ‖c t * f t‖ = ‖c t‖ * ‖f t‖ := norm_mul _ _
              _ ≤ 1 * ‖f t‖ :=
                mul_le_mul_of_nonneg_right (hc t) (norm_nonneg _)
              _ = ‖f t‖ := one_mul _)⟩
      map_add' := by
        intro f g
        apply lp.ext
        funext t
        change c t * (f t + g t) = c t * f t + c t * g t
        ring
      map_smul' := by
        intro r f
        apply lp.ext
        funext t
        change c t * (r * f t) = r * (c t * f t)
        ring }
  exact F.mkContinuous 1 (fun f => by
    calc
      ‖F f‖ ≤ ‖f‖ := lp.norm_mono (by norm_num : (2 : ENNReal) ≠ 0) (fun t => by
        change ‖c t * f t‖ ≤ ‖f t‖
        calc
          ‖c t * f t‖ = ‖c t‖ * ‖f t‖ := norm_mul _ _
          _ ≤ 1 * ‖f t‖ :=
            mul_le_mul_of_nonneg_right (hc t) (norm_nonneg _)
          _ = ‖f t‖ := one_mul _)
      _ = 1 * ‖f‖ := (one_mul _).symm)
end
-- Source module: SpectralGeometry.InfiniteLocalMatching
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
variable {Tile : Type*} [DecidableEq Tile]
@[expose] noncomputable def infiniteTileReindex (σ : Tile ≃ Tile) :
    TileHilbert Tile →ₗᵢ[ℝ] TileHilbert Tile where
  toFun := fun ψ => by
    refine ⟨(fun t => ψ (σ t) : PreLp (fun _ : Tile => ℝ)), ?_⟩
    have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    have hsum : Summable (fun t : Tile => ‖ψ t‖ ^ (2 : ENNReal).toReal) :=
      (memℓp_gen_iff hp).mp ψ.property
    have hsum' :
        Summable (fun t : Tile => ‖ψ (σ t)‖ ^ (2 : ENNReal).toReal) :=
      (σ.summable_iff).mpr hsum
    exact (memℓp_gen_iff hp).mpr hsum'
  map_add' := by
    intro ψ φ
    apply lp.ext
    funext t
    rfl
  map_smul' := by
    intro c ψ
    apply lp.ext
    funext t
    rfl
  norm_map' := by
    intro ψ
    have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    let φ : TileHilbert Tile :=
      ⟨(fun t => ψ (σ t) : PreLp (fun _ : Tile => ℝ)),
        (memℓp_gen_iff hp).mpr
          ((σ.summable_iff).mpr ((memℓp_gen_iff hp).mp ψ.property))⟩
    change ‖φ‖ = ‖ψ‖
    have hsum :
        (∑' t, ‖φ t‖ ^ (2 : ENNReal).toReal) =
          (∑' t, ‖ψ t‖ ^ (2 : ENNReal).toReal) := by
      change (∑' t, ‖ψ (σ t)‖ ^ (2 : ENNReal).toReal) =
        (∑' t, ‖ψ t‖ ^ (2 : ENNReal).toReal)
      exact σ.tsum_eq (fun t : Tile => ‖ψ t‖ ^ (2 : ENNReal).toReal)
    calc
      ‖φ‖ =
          (∑' t, ‖φ t‖ ^ (2 : ENNReal).toReal) ^
            (1 / (2 : ENNReal).toReal) :=
        lp.norm_eq_tsum_rpow hp φ
      _ = (∑' t, ‖ψ t‖ ^ (2 : ENNReal).toReal) ^
            (1 / (2 : ENNReal).toReal) := by rw [hsum]
      _ = ‖ψ‖ := (lp.norm_eq_tsum_rpow hp ψ).symm
@[expose] noncomputable def infiniteMatchingLaplacian (σ : Tile ≃ Tile) :
    TileHilbert Tile →L[ℝ] TileHilbert Tile :=
  ContinuousLinearMap.id ℝ (TileHilbert Tile) -
    (infiniteTileReindex σ).toContinuousLinearMap
end
-- Source module: SpectralGeometry.InfiniteLocalBoundedDegree
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
variable {Tile : Type*} [DecidableEq Tile]
@[expose] noncomputable def infiniteLocalMatchingLaplacian (D : ℕ)
    (σ : Fin D → Tile ≃ Tile) (w : Fin D → ℝ) :
    TileHilbert Tile →L[ℝ] TileHilbert Tile :=
  ∑ i : Fin D, w i • infiniteMatchingLaplacian (σ i)
end
-- Source module: SpectralGeometry.InfiniteLowEnergyObservation
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
variable {Tile : Type*} [DecidableEq Tile]
@[expose] def finiteSectorProjection (F : Finset Tile) :
    TileHilbert Tile →L[ℝ] TileHilbert Tile :=
  infiniteOnsiteDiagonalContraction (fun t => if t ∈ F then 1 else 0)
    (fun t => by split_ifs <;> norm_num)
end
-- Source module: SpectralGeometry.InfiniteFiniteEdgeInteraction
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})

section

variable {Tile : Type*} [DecidableEq Tile]

@[expose] noncomputable def infiniteEdgeVector (a b : Tile) : TileHilbert Tile :=
  lp.single (2 : ENNReal) a (1 : ℝ) -
    lp.single (2 : ENNReal) b (1 : ℝ)

end
namespace AmmannBeenker
-- Source module: SpectralGeometry.AmmannBeenkerCutProject
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
abbrev Lattice := Fin 4 → ℤ
@[expose] def alpha : ℝ := Real.sqrt 2 / 2
@[expose] def physical (n : Lattice) : ℂ :=
  ⟨n 0 + alpha * (n 1 - n 3), n 2 + alpha * (n 1 + n 3)⟩
@[expose] def internal (n : Lattice) : ℂ :=
  ⟨n 0 - alpha * (n 1 - n 3), -(n 2 : ℝ) + alpha * (n 1 + n 3)⟩
@[expose] def Window (z : ℂ) : Prop :=
  |z.re| < 1 / 2 + alpha ∧ |z.im| < 1 / 2 + alpha ∧
    |z.re + z.im| < 1 + alpha ∧ |z.re - z.im| < 1 + alpha
@[expose] def Admitted (n : Lattice) : Prop := Window (internal n)
@[expose] def Vertex := {n : Lattice // Admitted n}
instance : DecidableEq Vertex := Classical.decEq _
@[expose] def position (v : Vertex) : ℂ := physical v.val
theorem admitted_zero : Admitted 0 := by
  sorry
@[expose] def origin : Vertex := ⟨0, admitted_zero⟩
@[expose] def basis (i : Fin 4) : Lattice := Pi.single i 1
theorem finite_norm_sublevel (R : ℝ) : {v : Vertex | ‖position v‖ ≤ R}.Finite := by
  sorry
end
-- Source module: SpectralGeometry.AmmannBeenkerGraph
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
abbrev Color := Fin 4 × Fin 2
@[expose] def latticeMate (c : Color) (n : Lattice) : Lattice :=
  n + if n c.1 % 2 = (c.2 : ℕ) then basis c.1 else -basis c.1
@[expose] def mate (c : Color) (v : Vertex) : Vertex :=
  by
    classical
    exact if h : Admitted (latticeMate c v.val) then ⟨latticeMate c v.val, h⟩ else v
theorem mate_involutive (c : Color) : Function.Involutive (mate c) := by
  sorry
@[expose] def matching (c : Color) : Vertex ≃ Vertex :=
  ⟨mate c, mate c, mate_involutive c, mate_involutive c⟩
@[expose] def neighbors (v : Vertex) : Finset Vertex :=
  (Finset.univ.image (fun c : Color => mate c v)).erase v
@[expose] def matching8 (i : Fin 8) : Vertex ≃ Vertex :=
  matching (finProdFinEquiv.symm i)
@[expose] def interaction : TileHilbert Vertex →L[ℝ] TileHilbert Vertex :=
  infiniteLocalMatchingLaplacian 8 matching8 (fun _ => 1 / 16)
@[expose] def Adjacent (v w : Vertex) : Prop :=
  ∃ i : Fin 4, w.val = v.val + basis i ∨ w.val = v.val - basis i
end
-- Source module: SpectralGeometry.AmmannBeenkerOperator
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
@[expose] def potential (v : Vertex) : ℝ := 1 + ‖position v‖ ^ 2
@[expose] def sector : Finset Vertex := (finite_norm_sublevel 2).toFinset
end
-- Source module: SpectralGeometry.AmmannBeenkerCompactModes
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
open scoped Classical
@[expose] def latticeSingle (n : Lattice) : TileHilbert Vertex :=
  if h : Admitted n then lp.single (α := Vertex) (E := fun _ => ℝ) (2 : ENNReal) (⟨n, h⟩ : Vertex) 1 else 0
@[expose] def compactA : TileHilbert Vertex :=
  latticeSingle ![1, 0, 0, 0]
    - latticeSingle ![0, 1, 0, 0]
    + latticeSingle ![0, 0, 1, 0]
    - latticeSingle ![0, 0, 0, 1]
    + latticeSingle ![-1, 0, 0, 0]
    - latticeSingle ![0, -1, 0, 0]
    + latticeSingle ![0, 0, -1, 0]
    - latticeSingle ![0, 0, 0, -1]
@[expose] def compactB : TileHilbert Vertex :=
  latticeSingle ![1, 1, 0, 0]
    - latticeSingle ![0, 1, 1, 0]
    + latticeSingle ![0, 0, 1, 1]
    - latticeSingle ![-1, 0, 0, 1]
    + latticeSingle ![-1, -1, 0, 0]
    - latticeSingle ![0, -1, -1, 0]
    + latticeSingle ![0, 0, -1, -1]
    - latticeSingle ![1, 0, 0, -1]
end
-- Source module: SpectralGeometry.AmmannBeenkerCompactCrossing
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
@[expose] def ringInteraction (t : ℝ) : TileHilbert Vertex →L[ℝ] TileHilbert Vertex :=
  interaction + t • finiteSectorProjection (neighbors origin)
@[expose] def crossingParameter : ℝ := 17 / 16 + 2 * alpha
@[expose] def crossingEnergy : ℝ := 13 / 4 + 2 * alpha
end
-- Source module: SpectralGeometry.AmmannBeenkerPlateauOperator
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
@[expose] def plateauPotential (C : ℝ) (v : Vertex) : ℝ := min (potential v) C
@[expose] def canonicalPlateauHeight : ℝ := 4 + 4 * alpha
theorem canonicalPlateauHeight_ge_five : 5 ≤ canonicalPlateauHeight := by
  sorry
theorem plateauPotential_normalized_norm_le (C : ℝ) (hC : 1 ≤ C)
    (v : Vertex) : ‖plateauPotential C v / C‖ ≤ 1 := by
  sorry
@[expose] def plateauOnsite (C : ℝ) (hC : 1 ≤ C) :
    TileHilbert Vertex →L[ℝ] TileHilbert Vertex :=
  C • infiniteOnsiteDiagonalContraction
    (fun v => plateauPotential C v / C)
    (plateauPotential_normalized_norm_le C hC)
@[expose] def plateauHamiltonian (C : ℝ) (hC : 1 ≤ C) :
    TileHilbert Vertex →L[ℝ] TileHilbert Vertex :=
  plateauOnsite C hC + ringInteraction crossingParameter
end
-- Source module: SpectralGeometry.AmmannBeenkerPlateauBulk
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
@[expose] def plateauBulk (C : ℝ) : TileHilbert Vertex →L[ℝ] TileHilbert Vertex :=
  C • ContinuousLinearMap.id ℝ (TileHilbert Vertex) + interaction
@[expose] def canonicalPlateauHamiltonian : TileHilbert Vertex →L[ℝ] TileHilbert Vertex :=
  plateauHamiltonian canonicalPlateauHeight
    (le_trans (by norm_num : (1 : ℝ) ≤ 5) canonicalPlateauHeight_ge_five)
@[expose] def canonicalPlateauDefect : TileHilbert Vertex →L[ℝ] TileHilbert Vertex :=
  canonicalPlateauHamiltonian - plateauBulk canonicalPlateauHeight
end
-- Source module: SpectralGeometry.AmmannBeenkerCompactStates
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
open scoped Classical
@[expose] def latticeVertex (n : Lattice) (hn : Admitted n) : Vertex := ⟨n, hn⟩
end
-- Source module: SpectralGeometry.AmmannBeenkerCentralPatch
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
@[expose] def centralLift (i : Fin 17) : Lattice :=
  ![![0, 0, 0, 0],
    ![1, 0, 0, 0],
    ![0, 1, 0, 0],
    ![0, 0, 1, 0],
    ![0, 0, 0, 1],
    ![-1, 0, 0, 0],
    ![0, -1, 0, 0],
    ![0, 0, -1, 0],
    ![0, 0, 0, -1],
    ![1, 1, 0, 0],
    ![0, 1, 1, 0],
    ![0, 0, 1, 1],
    ![-1, 0, 0, 1],
    ![-1, -1, 0, 0],
    ![0, -1, -1, 0],
    ![0, 0, -1, -1],
    ![1, 0, 0, -1]] i
theorem centralLift_admitted (i : Fin 17) : Admitted (centralLift i) := by
  sorry
@[expose] def centralLifts : Finset Lattice := Finset.univ.image centralLift
@[expose] def centralVertex (i : Fin 17) : Vertex :=
  latticeVertex (centralLift i) (centralLift_admitted i)
@[expose] def centralPatch : Finset Vertex := Finset.univ.image centralVertex
theorem centralPatch_card : centralPatch.card = 17 := by
  sorry
/-- Explicit index bounds for the two rings in the central enumeration. -/
theorem firstRingIndex_lt (i : Fin 8) : i.val + 1 < 17 :=
  Nat.lt_trans (Nat.add_lt_add_right i.isLt 1) (by decide)

theorem secondRingIndex_lt (i : Fin 8) : i.val + 9 < 17 :=
  Nat.add_lt_add_right i.isLt 9

@[expose] def firstRingVertex (i : Fin 8) : Vertex :=
  centralVertex ⟨i.val + 1, firstRingIndex_lt i⟩

@[expose] def secondRingVertex (i : Fin 8) : Vertex :=
  centralVertex ⟨i.val + 9, secondRingIndex_lt i⟩
end
-- Source module: SpectralGeometry.AmmannBeenkerPatchNeighborhood
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
@[expose] def patchNeighborhoodLifts (F : Finset Lattice) : Finset Lattice := by
  classical
  exact F ∪ F.biUnion (fun n =>
    (Finset.univ.image (fun i : Fin 4 => n + basis i)) ∪
    (Finset.univ.image (fun i : Fin 4 => n - basis i)))
@[expose] def centralRecurrenceLifts : Finset Lattice :=
  patchNeighborhoodLifts (patchNeighborhoodLifts centralLifts)
end
-- Source module: SpectralGeometry.AmmannBeenkerTranslatedModes
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
open scoped Classical
@[expose] def patchTranslateVertex (t : Lattice) (v : Vertex) : Vertex :=
  if h : Admitted (v.val + t) then ⟨v.val + t, h⟩ else v
@[expose] def translateFiniteState (F : Finset Vertex) (t : Lattice)
    (x : TileHilbert Vertex) : TileHilbert Vertex :=
  ∑ v ∈ F, x v • latticeSingle (v.val + t)
@[expose] def translatedCompactA (t : Lattice) : TileHilbert Vertex :=
  translateFiniteState centralPatch t compactA
@[expose] def translatedCompactB (t : Lattice) : TileHilbert Vertex :=
  translateFiniteState centralPatch t compactB
theorem translatedCompactA_eigenvector (t : Lattice)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + t) ↔ Admitted n) :
    interaction (translatedCompactA t) = (3 / 16 : ℝ) • translatedCompactA t := by
  sorry
theorem translatedCompactB_eigenvector (t : Lattice)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + t) ↔ Admitted n) :
    interaction (translatedCompactB t) = (1 / 4 : ℝ) • translatedCompactB t := by
  sorry
end

-- Source module: SpectralGeometry.AmmannBeenkerNaturalPlateauPairs
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
open scoped Classical
theorem canonicalPlateau_eq_bulk_of_exterior_support
    (x : TileHilbert Vertex) (hx : ∀ v ∈ sector, x v = 0) :
    canonicalPlateauHamiltonian x = plateauBulk canonicalPlateauHeight x := by
  sorry
theorem naturalPlateauPair_eigenvectors (v : Vertex)
    (hr : 4 < ‖position v‖)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n) :
    canonicalPlateauHamiltonian (translatedCompactA v.val) =
      (canonicalPlateauHeight + 3 / 16) • translatedCompactA v.val ∧
    canonicalPlateauHamiltonian (translatedCompactB v.val) =
      (canonicalPlateauHeight + 1 / 4) • translatedCompactB v.val := by
  sorry
theorem exact_recurrent_natural_plateau_pairs (R D : ℝ) (hD : 0 ≤ D) (N : ℕ) :
    ∃ S : Finset Vertex, S.card = N ∧
      (∀ v ∈ S, R < ‖position v‖ ∧ 4 < ‖position v‖ ∧
        (∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n) ∧
        canonicalPlateauHamiltonian (translatedCompactA v.val) =
          (canonicalPlateauHeight + 3 / 16) • translatedCompactA v.val ∧
        canonicalPlateauHamiltonian (translatedCompactB v.val) =
          (canonicalPlateauHeight + 1 / 4) • translatedCompactB v.val ∧
        inner ℝ (translatedCompactA v.val) (translatedCompactA v.val) = 8 ∧
        inner ℝ (translatedCompactB v.val) (translatedCompactB v.val) = 8 ∧
        inner ℝ (translatedCompactA v.val) (translatedCompactB v.val) = 0) ∧
      (∀ v ∈ S, ∀ w ∈ S, v ≠ w →
        D < dist (position v) (position w) ∧
        (∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
          n + v.val ≠ m + w.val) ∧
        inner ℝ (translatedCompactA v.val) (translatedCompactA w.val) = 0 ∧
        inner ℝ (translatedCompactA v.val) (translatedCompactB w.val) = 0 ∧
        inner ℝ (translatedCompactB v.val) (translatedCompactA w.val) = 0 ∧
        inner ℝ (translatedCompactB v.val) (translatedCompactB w.val) = 0) := by
  sorry
end

-- Source module: SpectralGeometry.AmmannBeenkerNaturalRemoteCompleteness
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
open scoped Classical
@[expose] def naturalRemoteCell (t : Lattice) : Finset Vertex :=
  centralPatch.image (patchTranslateVertex t)
theorem naturalRemoteCell_card (t : Lattice)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + t) ↔ Admitted n) :
    (naturalRemoteCell t).card = 17 := by
  sorry
end
-- Source module: SpectralGeometry.AmmannBeenkerCoordinatedEuler
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
@[expose] def coordinatedPhase (t : ℝ) : ℂ :=
  Complex.exp ((t : ℂ) * Complex.I)
end
-- Source module: SpectralGeometry.AmmannBeenkerCoordinatedPairDynamics
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
@[expose] def coordinatedEigenCoeff (E : ℝ) (z : ℂ) (τ : ℝ) : ℂ :=
  coordinatedPhase (-E * τ) * z
end
-- Source module: SpectralGeometry.AmmannBeenkerCoordinatedPulseComposition
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
@[expose] def coordinatedClock (s : ℝ) : ℝ := min (max s 0) 1
end
-- Source module: SpectralGeometry.AmmannBeenkerNaturalRemoteControls
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
open scoped Classical

@[expose] def naturalRemoteFirstRing (t : Lattice) (i : Fin 8) : Vertex :=
  patchTranslateVertex t (firstRingVertex i)

@[expose] def naturalRemoteSecondRing (t : Lattice) (i : Fin 8) : Vertex :=
  patchTranslateVertex t (secondRingVertex i)

@[expose] def naturalRemoteOnsiteControl (t : Lattice) :
    TileHilbert Vertex →L[ℝ] TileHilbert Vertex :=
  finiteSectorProjection (Finset.univ.image (naturalRemoteFirstRing t))

@[expose] def naturalRemoteEdge (t : Lattice) (i : Fin 8) :
    TileHilbert Vertex →L[ℝ] TileHilbert Vertex :=
  InnerProductSpace.rankOne ℝ
    (infiniteEdgeVector (naturalRemoteFirstRing t i) (naturalRemoteSecondRing t i))
    (infiniteEdgeVector (naturalRemoteFirstRing t i) (naturalRemoteSecondRing t i))

@[expose] def naturalRemoteMatchingControl (t : Lattice) :
    TileHilbert Vertex →L[ℝ] TileHilbert Vertex :=
  ∑ i : Fin 8, naturalRemoteEdge t i

theorem naturalRemoteRing_adjacent (t : Lattice)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + t) ↔ Admitted n)
    (i : Fin 8) : Adjacent (naturalRemoteFirstRing t i) (naturalRemoteSecondRing t i) := by
  sorry

theorem naturalRemoteRing_matching (t : Lattice)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + t) ↔ Admitted n)
    (i j : Fin 8) (hne : i ≠ j) :
    naturalRemoteFirstRing t i ≠ naturalRemoteFirstRing t j ∧
    naturalRemoteSecondRing t i ≠ naturalRemoteSecondRing t j ∧
    naturalRemoteFirstRing t i ≠ naturalRemoteSecondRing t j ∧
    naturalRemoteSecondRing t i ≠ naturalRemoteFirstRing t j := by
  sorry
end
-- Source module: SpectralGeometry.AmmannBeenkerNaturalControlSelectivity
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
open scoped Classical

@[expose] def naturalRemotePerturbation (t : Lattice) (δ η : ℝ) :
    TileHilbert Vertex →L[ℝ] TileHilbert Vertex :=
  δ • naturalRemoteOnsiteControl t + η • naturalRemoteMatchingControl t

@[expose] def naturalFamilyHamiltonian (S : Finset Vertex) (δ η : Vertex → ℝ) :
    TileHilbert Vertex →L[ℝ] TileHilbert Vertex :=
  canonicalPlateauHamiltonian + ∑ v ∈ S, naturalRemotePerturbation v.val (δ v) (η v)

theorem naturalFamilyHamiltonian_isSelfAdjoint (S : Finset Vertex)
    (δ η : Vertex → ℝ) : IsSelfAdjoint (naturalFamilyHamiltonian S δ η) := by
  sorry

theorem naturalFamilyHamiltonian_pair_action (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
        n + v.val ≠ m + w.val)
    (δ η : Vertex → ℝ) (v : Vertex) (hv : v ∈ S) (a b : ℝ) :
    naturalFamilyHamiltonian S δ η (a • translatedCompactA v.val + b • translatedCompactB v.val) =
      ((canonicalPlateauHeight + 3 / 16 + δ v + η v) * a - η v * b) • translatedCompactA v.val +
      ((canonicalPlateauHeight + 1 / 4 + η v) * b - η v * a) • translatedCompactB v.val := by
  sorry

theorem naturalFamilyHamiltonian_central_action (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (δ η : Vertex → ℝ) (a b : ℝ) :
    naturalFamilyHamiltonian S δ η (a • compactA + b • compactB) =
      crossingEnergy • (a • compactA + b • compactB) := by
  sorry

theorem naturalFamilyHamiltonian_remote_complement (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
        n + v.val ≠ m + w.val)
    (δ η : Vertex → ℝ) (v : Vertex) (hv : v ∈ S)
    (x : TileHilbert Vertex)
    (ha : inner ℝ (translatedCompactA v.val) x = 0)
    (hb : inner ℝ (translatedCompactB v.val) x = 0) :
    inner ℝ (translatedCompactA v.val) (naturalFamilyHamiltonian S δ η x) = 0 ∧
      inner ℝ (translatedCompactB v.val) (naturalFamilyHamiltonian S δ η x) = 0 := by
  sorry

theorem naturalFamilyHamiltonian_central_complement (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (δ η : Vertex → ℝ) (x : TileHilbert Vertex)
    (ha : inner ℝ compactA x = 0) (hb : inner ℝ compactB x = 0) :
    inner ℝ compactA (naturalFamilyHamiltonian S δ η x) = 0 ∧
      inner ℝ compactB (naturalFamilyHamiltonian S δ η x) = 0 := by
  sorry
end
-- Source module: SpectralGeometry.AmmannBeenkerNaturalControlNorms
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
open scoped Classical

theorem naturalRemoteMatching_opNorm (t : Lattice)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + t) ↔ Admitted n) :
    ‖naturalRemoteMatchingControl t‖ = 2 := by
  sorry

theorem naturalRemoteOnsite_opNorm (t : Lattice)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + t) ↔ Admitted n) :
    ‖naturalRemoteOnsiteControl t‖ = 1 := by
  sorry

theorem naturalRemotePerturbation_norm_le (t : Lattice)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + t) ↔ Admitted n) (δ η : ℝ) :
    ‖naturalRemotePerturbation t δ η‖ ≤ |δ| + 2 * |η| := by
  sorry
end
-- Source module: SpectralGeometry.AmmannBeenkerNaturalPairDynamics
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
open scoped Classical

@[expose] def naturalPairReal (x y : TileHilbert Vertex)
    (E F : ℝ) (a b : ℂ) (τ : ℝ) : TileHilbert Vertex :=
  (coordinatedEigenCoeff E a τ).re • x +
    (coordinatedEigenCoeff F b τ).re • y

@[expose] def naturalPairImag (x y : TileHilbert Vertex)
    (E F : ℝ) (a b : ℂ) (τ : ℝ) : TileHilbert Vertex :=
  (coordinatedEigenCoeff E a τ).im • x +
    (coordinatedEigenCoeff F b τ).im • y

@[expose] def naturalRemoteDark (t : Lattice) : TileHilbert Vertex :=
  (1 / 4 : ℝ) • (translatedCompactA t + translatedCompactB t)

@[expose] def naturalRemoteBright (t : Lattice) : TileHilbert Vertex :=
  (1 / 4 : ℝ) • (translatedCompactA t - translatedCompactB t)

@[expose] def naturalRemoteDriven (t : Lattice) (δ η : ℝ) :
    TileHilbert Vertex →L[ℝ] TileHilbert Vertex :=
  canonicalPlateauHamiltonian + δ • naturalRemoteOnsiteControl t +
    η • naturalRemoteMatchingControl t
end
-- Source module: SpectralGeometry.AmmannBeenkerNaturalPulseComposition
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
open scoped Classical

@[expose] def naturalPulseEnergy : ℝ := canonicalPlateauHeight + 1 / 4

@[expose] def naturalPulseX (d τ : ℝ) (w : ℂ × ℂ) : ℂ × ℂ :=
  let u := coordinatedEigenCoeff (naturalPulseEnergy + d) ((w.1 + w.2) / 4) τ
  let v := coordinatedEigenCoeff naturalPulseEnergy ((w.1 - w.2) / 4) τ
  (2 * (u + v), 2 * (u - v))

@[expose] def naturalPulseZ (η τ : ℝ) (w : ℂ × ℂ) : ℂ × ℂ :=
  (coordinatedEigenCoeff naturalPulseEnergy w.1 τ,
    coordinatedEigenCoeff (naturalPulseEnergy + 2 * η) w.2 τ)

@[expose] def naturalStateReal (t : Lattice) (w : ℂ × ℂ) : TileHilbert Vertex :=
  w.1.re • naturalRemoteDark t + w.2.re • naturalRemoteBright t

@[expose] def naturalStateImag (t : Lattice) (w : ℂ × ℂ) : TileHilbert Vertex :=
  w.1.im • naturalRemoteDark t + w.2.im • naturalRemoteBright t

@[expose] def naturalStateWeight (t : Lattice) (w : ℂ × ℂ) : ℝ :=
  ‖naturalStateReal t w‖ ^ 2 + ‖naturalStateImag t w‖ ^ 2

@[expose] def naturalProtocolPair (p t q : ℝ) (w : ℂ × ℂ)
    (τ : ℝ) : ℂ × ℂ :=
  naturalPulseZ q (coordinatedClock (τ-2))
    (naturalPulseX (-2*t) (coordinatedClock (τ-1))
      (naturalPulseZ p (coordinatedClock τ) w))

@[expose] def naturalSolvesAt (u : Lattice) (δ η : ℝ) (f : ℝ → ℂ × ℂ) (s : ℝ) : Prop :=
  HasDerivAt (fun τ => naturalStateReal u (f τ))
    (naturalRemoteDriven u δ η (naturalStateImag u (f s))) s ∧
  HasDerivAt (fun τ => naturalStateImag u (f τ))
    (-(naturalRemoteDriven u δ η (naturalStateReal u (f s)))) s
end
-- Source module: SpectralGeometry.AmmannBeenkerNaturalExactPreparation
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
open scoped Classical

@[expose] def naturalProtocolAngle (p t q : ℝ) : ℝ :=
  -(naturalPulseEnergy + q) + -(naturalPulseEnergy - t) + -(naturalPulseEnergy + p)

theorem naturalProtocol_exact_preparation (v : Vertex) (hr : 4 < ‖position v‖)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (a b : ℂ) (hn : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    ∃ p t q : ℝ, 0 ≤ t ∧ t ≤ Real.pi / 2 ∧
      let f := naturalProtocolPair p t q (1,0)
      let z := coordinatedPhase (naturalProtocolAngle p t q)
      ‖z‖ = 1 ∧
      f 0 = (1,0) ∧
      naturalStateReal v.val (f 0) = naturalRemoteDark v.val ∧
      naturalStateImag v.val (f 0) = 0 ∧
      f 3 = (z*a,z*b) ∧
      naturalStateReal v.val (f 3) =
        (z*a).re • naturalRemoteDark v.val + (z*b).re • naturalRemoteBright v.val ∧
      naturalStateImag v.val (f 3) =
        (z*a).im • naturalRemoteDark v.val + (z*b).im • naturalRemoteBright v.val ∧
      Continuous f ∧
      Continuous (fun τ => naturalStateReal v.val (f τ)) ∧
      Continuous (fun τ => naturalStateImag v.val (f τ)) ∧
      (∀ τ : ℝ, ‖naturalStateReal v.val (f τ)‖ ^ 2 +
        ‖naturalStateImag v.val (f τ)‖ ^ 2 = 1 ∧
        ∀ w : Vertex, w ∉ naturalRemoteCell v.val →
          naturalStateReal v.val (f τ) w = 0 ∧ naturalStateImag v.val (f τ) w = 0) ∧
      (∀ τ : ℝ, 0 < τ → τ < 1 → naturalSolvesAt v.val (1 / 16) p f τ) ∧
      (∀ τ : ℝ, 1 < τ → τ < 2 → naturalSolvesAt v.val (1 / 16 + -2*t) 0 f τ) ∧
      (∀ τ : ℝ, 2 < τ → τ < 3 → naturalSolvesAt v.val (1 / 16) q f τ) := by
  sorry
end
-- Source module: SpectralGeometry.AmmannBeenkerNaturalFamilyDynamics
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
open scoped Classical

@[expose] def naturalFullSolvesAt (H : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (r i : ℝ → TileHilbert Vertex) (τ : ℝ) : Prop :=
  HasDerivAt r (H (i τ)) τ ∧ HasDerivAt i (-(H (r τ))) τ

@[expose] def naturalSpectatorReal (v : Vertex) (a b : ℂ) : ℝ → TileHilbert Vertex :=
  naturalPairReal (translatedCompactA v.val) (translatedCompactB v.val)
    (canonicalPlateauHeight + 3 / 16) (canonicalPlateauHeight + 1 / 4) a b

@[expose] def naturalSpectatorImag (v : Vertex) (a b : ℂ) : ℝ → TileHilbert Vertex :=
  naturalPairImag (translatedCompactA v.val) (translatedCompactB v.val)
    (canonicalPlateauHeight + 3 / 16) (canonicalPlateauHeight + 1 / 4) a b

theorem naturalFamily_spectator_solvesAt (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
        n + v.val ≠ m + w.val)
    (δ η : Vertex → ℝ) (v : Vertex) (hv : v ∈ S)
    (hδ : δ v = 0) (hη : η v = 0) (a b : ℂ) (τ : ℝ) :
    naturalFullSolvesAt (naturalFamilyHamiltonian S δ η)
      (naturalSpectatorReal v a b) (naturalSpectatorImag v a b) τ := by
  sorry
end
-- Source module: SpectralGeometry.AmmannBeenkerNaturalFinitePreparation
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
open scoped Classical

@[expose] def naturalFiniteReal (S : Finset Vertex) (c : Vertex → ℝ)
    (f : Vertex → ℝ → ℂ × ℂ) (τ : ℝ) : TileHilbert Vertex :=
  ∑ v ∈ S, c v • naturalStateReal v.val (f v τ)

@[expose] def naturalFiniteImag (S : Finset Vertex) (c : Vertex → ℝ)
    (f : Vertex → ℝ → ℂ × ℂ) (τ : ℝ) : TileHilbert Vertex :=
  ∑ v ∈ S, c v • naturalStateImag v.val (f v τ)

theorem naturalFinite_weight (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
        n + v.val ≠ m + w.val)
    (c : Vertex → ℝ) (f : Vertex → ℝ → ℂ × ℂ) (τ : ℝ) :
    ‖naturalFiniteReal S c f τ‖ ^ 2 + ‖naturalFiniteImag S c f τ‖ ^ 2 =
      ∑ v ∈ S, (c v) ^ 2 * naturalStateWeight v.val (f v τ) := by
  sorry

theorem naturalFinite_exact_preparation (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
        n + v.val ≠ m + w.val)
    (c : Vertex → ℝ) (hc : (∑ v ∈ S, (c v) ^ 2) = 1)
    (a b : Vertex → ℂ) (hn : ∀ v ∈ S, ‖a v‖ ^ 2 + ‖b v‖ ^ 2 = 1) :
    ∃ p t q : Vertex → ℝ,
      let f := fun v => naturalProtocolPair (p v) (t v) (q v) (1,0)
      let z := fun v => coordinatedPhase (naturalProtocolAngle (p v) (t v) (q v))
      (∀ v ∈ S, 0 ≤ t v ∧ t v ≤ Real.pi / 2 ∧ ‖z v‖ = 1 ∧
        f v 0 = (1,0) ∧ f v 3 = (z v * a v,z v * b v)) ∧
      naturalFiniteReal S c f 0 = ∑ v ∈ S, c v • naturalRemoteDark v.val ∧
      naturalFiniteImag S c f 0 = 0 ∧
      Continuous (naturalFiniteReal S c f) ∧ Continuous (naturalFiniteImag S c f) ∧
      (∀ τ : ℝ, ‖naturalFiniteReal S c f τ‖ ^ 2 + ‖naturalFiniteImag S c f τ‖ ^ 2 = 1) ∧
      (∀ τ : ℝ, ∀ u : Vertex, (∀ v ∈ S, u ∉ naturalRemoteCell v.val) →
        naturalFiniteReal S c f τ u = 0 ∧ naturalFiniteImag S c f τ u = 0) ∧
      (∀ τ : ℝ, 0 < τ → τ < 1 →
        naturalFullSolvesAt (naturalFamilyHamiltonian S (fun _ => 1 / 16) p)
          (naturalFiniteReal S c f) (naturalFiniteImag S c f) τ) ∧
      (∀ τ : ℝ, 1 < τ → τ < 2 →
        naturalFullSolvesAt (naturalFamilyHamiltonian S (fun v => 1 / 16 + -2 * t v) (fun _ => 0))
          (naturalFiniteReal S c f) (naturalFiniteImag S c f) τ) ∧
      (∀ τ : ℝ, 2 < τ → τ < 3 →
        naturalFullSolvesAt (naturalFamilyHamiltonian S (fun _ => 1 / 16) q)
          (naturalFiniteReal S c f) (naturalFiniteImag S c f) τ) := by
  sorry
end
end AmmannBeenker
end
end SpectralGeometry
