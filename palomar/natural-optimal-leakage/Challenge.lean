module
public import Mathlib
public section
/-!
# Sharp Gap-Free Leakage Bounds and Exact Saturation on an Infinite Ammann-Beenker Graph
The concrete infinite graph, bounded Hamiltonian, projections and full-space evolution are defined explicitly.
The selected statements include the general leakage estimate and a saturating nonlocal exchange on the actual graph. Only theorem statements have proof placeholders.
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

-- Source module: SpectralGeometry.AmmannBeenkerNaturalFamilyDynamics
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
open scoped Classical
@[expose] def naturalFullSolvesAt (H : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (r i : ℝ → TileHilbert Vertex) (τ : ℝ) : Prop :=
  HasDerivAt r (H (i τ)) τ ∧ HasDerivAt i (-(H (r τ))) τ
end

-- Source module: SpectralGeometry.AmmannBeenkerNaturalFamilyProjection
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
open scoped Classical
@[expose] def naturalRemoteProjection (t : Lattice) :
    TileHilbert Vertex →L[ℝ] TileHilbert Vertex :=
  InnerProductSpace.rankOne ℝ (naturalRemoteDark t) (naturalRemoteDark t) +
    InnerProductSpace.rankOne ℝ (naturalRemoteBright t) (naturalRemoteBright t)

@[expose] def naturalFamilyProjection (S : Finset Vertex) :
    TileHilbert Vertex →L[ℝ] TileHilbert Vertex :=
  ∑ v ∈ S, naturalRemoteProjection v.val

@[expose] def naturalProjectionComplement
    (proj : TileHilbert Vertex →L[ℝ] TileHilbert Vertex) :
    TileHilbert Vertex →L[ℝ] TileHilbert Vertex :=
  ContinuousLinearMap.id ℝ (TileHilbert Vertex) - proj

theorem naturalFamilyProjection_symmetric (S : Finset Vertex) (x y : TileHilbert Vertex) :
    inner ℝ (naturalFamilyProjection S x) y =
      inner ℝ x (naturalFamilyProjection S y) := by
  sorry

theorem naturalFamilyProjection_idempotent (S : Finset Vertex)
    (hrec : ∀ v ∈ S, ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
        n + v.val ≠ m + w.val)
    (x : TileHilbert Vertex) :
    naturalFamilyProjection S (naturalFamilyProjection S x) =
      naturalFamilyProjection S x := by
  sorry

theorem naturalFamilyProjection_commute (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
        n + v.val ≠ m + w.val)
    (δ η : Vertex → ℝ) (x : TileHilbert Vertex) :
    naturalFamilyProjection S (naturalFamilyHamiltonian S δ η x) =
      naturalFamilyHamiltonian S δ η (naturalFamilyProjection S x) := by
  sorry
end

-- Source module: SpectralGeometry.AmmannBeenkerNaturalBoundedEvolution
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
open scoped Classical
@[expose] def naturalEvolutionGenerator (H : TileHilbert Vertex →L[ℝ] TileHilbert Vertex) :
    (TileHilbert Vertex × TileHilbert Vertex) →L[ℝ]
      (TileHilbert Vertex × TileHilbert Vertex) :=
  (H.comp (ContinuousLinearMap.snd ℝ (TileHilbert Vertex) (TileHilbert Vertex))).prod
    ((-H).comp (ContinuousLinearMap.fst ℝ (TileHilbert Vertex) (TileHilbert Vertex)))

@[expose] def naturalBoundedEvolution (H : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (x : TileHilbert Vertex × TileHilbert Vertex) (τ : ℝ) :
    TileHilbert Vertex × TileHilbert Vertex :=
  NormedSpace.exp (τ • naturalEvolutionGenerator H) x

theorem naturalBoundedEvolution_solvesAt (H : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (x : TileHilbert Vertex × TileHilbert Vertex) (τ : ℝ) :
    naturalFullSolvesAt H (fun s => (naturalBoundedEvolution H x s).1)
      (fun s => (naturalBoundedEvolution H x s).2) τ := by
  sorry

theorem naturalBoundedEvolution_weight (H : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (hs : ∀ x y, inner ℝ (H x) y = inner ℝ x (H y))
    (x : TileHilbert Vertex × TileHilbert Vertex) (τ : ℝ) (hτ : 0 ≤ τ) :
    ‖(naturalBoundedEvolution H x τ).1‖ ^ 2 + ‖(naturalBoundedEvolution H x τ).2‖ ^ 2 =
      ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 := by
  sorry
end

-- Source module: SpectralGeometry.AmmannBeenkerNaturalFamilyStability
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
open scoped Classical
@[expose] def naturalProjectionLeakageWeight
    (proj : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (z : TileHilbert Vertex × TileHilbert Vertex) : ℝ :=
  ‖naturalProjectionComplement proj z.1‖ ^ 2 +
    ‖naturalProjectionComplement proj z.2‖ ^ 2
end

-- Source module: SpectralGeometry.AmmannBeenkerNaturalPiecewiseEvolution
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
open Filter Set
open scoped Topology
@[expose] def naturalPiecewiseEndpoint
    (K : ℕ → TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (d : ℕ → ℝ) (x : TileHilbert Vertex × TileHilbert Vertex) :
    ℕ → TileHilbert Vertex × TileHilbert Vertex
  | 0 => x
  | n + 1 => naturalBoundedEvolution (K n + P)
      (naturalPiecewiseEndpoint K P d x n) (d n)

@[expose] def naturalPiecewiseSegment
    (K : ℕ → TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (d : ℕ → ℝ) (x : TileHilbert Vertex × TileHilbert Vertex)
    (n : ℕ) (s : ℝ) : TileHilbert Vertex × TileHilbert Vertex :=
  naturalBoundedEvolution (K n + P) (naturalPiecewiseEndpoint K P d x n) s

@[expose] def naturalPiecewiseTime (d : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => naturalPiecewiseTime d n + d n

@[expose] def naturalPiecewiseTrajectory
    (K : ℕ → TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (d : ℕ → ℝ) (x : TileHilbert Vertex × TileHilbert Vertex) :
    ℕ → ℝ → TileHilbert Vertex × TileHilbert Vertex
  | 0 => fun _ => x
  | n + 1 => fun t => naturalBoundedEvolution (K n + P)
      (naturalPiecewiseTrajectory K P d x n t)
      (max 0 (min (d n) (t - naturalPiecewiseTime d n)))

theorem naturalPiecewiseTrajectory_continuous
    (K : ℕ → TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (d : ℕ → ℝ) (x : TileHilbert Vertex × TileHilbert Vertex) (m : ℕ) :
    Continuous (naturalPiecewiseTrajectory K P d x m) := by
  sorry

theorem naturalPiecewiseTrajectory_solvesAt
    (K : ℕ → TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (d : ℕ → ℝ) (x : TileHilbert Vertex × TileHilbert Vertex)
    (hd : ∀ j, 0 ≤ d j) (m n : ℕ) (hn : n < m) (t : ℝ)
    (hlo : naturalPiecewiseTime d n < t)
    (hhi : t < naturalPiecewiseTime d (n + 1)) :
    naturalFullSolvesAt (K n + P)
      (fun s => (naturalPiecewiseTrajectory K P d x m s).1)
      (fun s => (naturalPiecewiseTrajectory K P d x m s).2) t := by
  sorry

theorem naturalPiecewiseTrajectory_weight
    (K : ℕ → TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (d : ℕ → ℝ) (x : TileHilbert Vertex × TileHilbert Vertex)
    (hd : ∀ j, 0 ≤ d j)
    (hK : ∀ n a b, inner ℝ (K n a) b = inner ℝ a (K n b))
    (hP : ∀ a b, inner ℝ (P a) b = inner ℝ a (P b))
    (m : ℕ) (t : ℝ) (ht : t ∈ Icc 0 (naturalPiecewiseTime d m)) :
    let z := naturalPiecewiseTrajectory K P d x m t
    ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 = ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 := by
  sorry
end

-- Source module: SpectralGeometry.AmmannBeenkerNaturalLeakageCoupling
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
open scoped Classical
@[expose] def naturalLeakageCoupling
    (proj P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex) :
    TileHilbert Vertex →L[ℝ] TileHilbert Vertex :=
  (naturalProjectionComplement proj).comp (P.comp proj)

@[expose] def naturalProjectionRetainedWeight
    (proj : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (z : TileHilbert Vertex × TileHilbert Vertex) : ℝ :=
  ‖proj z.1‖ ^ 2 + ‖proj z.2‖ ^ 2

theorem naturalLeakageCoupling_norm_le
    (proj P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (hs : ∀ x y, inner ℝ (proj x) y = inner ℝ x (proj y))
    (hproj : ∀ x, proj (proj x) = proj x) :
    ‖naturalLeakageCoupling proj P‖ ≤ ‖P‖ := by
  sorry

theorem naturalPiecewiseTrajectory_leakage_deriv_bound
    (proj : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (K : ℕ → TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (d : ℕ → ℝ) (x : TileHilbert Vertex × TileHilbert Vertex)
    (hs : ∀ a b, inner ℝ (proj a) b = inner ℝ a (proj b))
    (hproj : ∀ a, proj (proj a) = proj a)
    (hK : ∀ n a b, inner ℝ (K n a) b = inner ℝ a (K n b))
    (hP : ∀ a b, inner ℝ (P a) b = inner ℝ a (P b))
    (hc : ∀ n a, proj (K n a) = K n (proj a))
    (hn : ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 = 1)
    (hd : ∀ j, 0 ≤ d j) (m n : ℕ) (hnm : n < m) (t : ℝ)
    (hlo : naturalPiecewiseTime d n < t)
    (hhi : t < naturalPiecewiseTime d (n+1)) :
    let L := fun s => naturalProjectionLeakageWeight proj (naturalPiecewiseTrajectory K P d x m s)
    |deriv L t| ≤ 2 * ‖naturalLeakageCoupling proj P‖ *
      Real.sqrt (L t * (1 - L t)) := by
  sorry

theorem naturalPiecewiseTrajectory_zero_coupling
    (proj : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (K : ℕ → TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (d : ℕ → ℝ) (x : TileHilbert Vertex × TileHilbert Vertex)
    (hs : ∀ a b, inner ℝ (proj a) b = inner ℝ a (proj b))
    (hproj : ∀ a, proj (proj a) = proj a)
    (hK : ∀ n a b, inner ℝ (K n a) b = inner ℝ a (K n b))
    (hP : ∀ a b, inner ℝ (P a) b = inner ℝ a (P b))
    (hc : ∀ n a, proj (K n a) = K n (proj a))
    (hzero : ‖naturalLeakageCoupling proj P‖ = 0)
    (hr : proj x.1 = x.1) (hi : proj x.2 = x.2)
    (m : ℕ) (t : ℝ) :
    naturalProjectionLeakageWeight proj (naturalPiecewiseTrajectory K P d x m t) = 0 := by
  sorry
end

-- Source module: SpectralGeometry.AmmannBeenkerNaturalSharpLeakage
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
open Set Filter
open scoped Topology
theorem naturalPiecewiseTrajectory_angle_increment
    (proj : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (K : ℕ → TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (d : ℕ → ℝ) (x : TileHilbert Vertex × TileHilbert Vertex)
    (hs : ∀ a b, inner ℝ (proj a) b = inner ℝ a (proj b))
    (hproj : ∀ a, proj (proj a) = proj a)
    (hK : ∀ n a b, inner ℝ (K n a) b = inner ℝ a (K n b))
    (hP : ∀ a b, inner ℝ (P a) b = inner ℝ a (P b))
    (hc : ∀ n a, proj (K n a) = K n (proj a))
    (hn : ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 = 1)
    (hd : ∀ j, 0 ≤ d j) (m : ℕ) (t : ℝ)
    (ht : t ∈ Icc 0 (naturalPiecewiseTime d m)) :
    let L := fun s => naturalProjectionLeakageWeight proj
      (naturalPiecewiseTrajectory K P d x m s)
    Real.arcsin (Real.sqrt (L t)) - Real.arcsin (Real.sqrt (L 0)) ≤
      ‖naturalLeakageCoupling proj P‖ * t := by
  sorry

theorem naturalPiecewiseTrajectory_sharp_leakage_and_retention
    (proj : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (K : ℕ → TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (d : ℕ → ℝ) (x : TileHilbert Vertex × TileHilbert Vertex)
    (hs : ∀ a b, inner ℝ (proj a) b = inner ℝ a (proj b))
    (hproj : ∀ a, proj (proj a) = proj a)
    (hK : ∀ n a b, inner ℝ (K n a) b = inner ℝ a (K n b))
    (hP : ∀ a b, inner ℝ (P a) b = inner ℝ a (P b))
    (hc : ∀ n a, proj (K n a) = K n (proj a))
    (hr : proj x.1 = x.1) (hi : proj x.2 = x.2)
    (hn : ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 = 1)
    (hd : ∀ j, 0 ≤ d j) (m : ℕ) (t : ℝ)
    (ht : t ∈ Icc 0 (naturalPiecewiseTime d m)) :
    let z := naturalPiecewiseTrajectory K P d x m t
    let L := naturalProjectionLeakageWeight proj z
    let R := naturalProjectionRetainedWeight proj z
    let ε := ‖naturalLeakageCoupling proj P‖
    (ε * t ≤ Real.pi / 2 →
      L ≤ Real.sin (ε * t) ^ 2 ∧ Real.cos (ε * t) ^ 2 ≤ R) ∧
      L ≤ min 1 (ε ^ 2 * t ^ 2) ∧
      min 1 (ε ^ 2 * t ^ 2) ≤ ‖P‖ ^ 2 * t ^ 2 := by
  sorry
end

-- Source module: SpectralGeometry.AmmannBeenkerNaturalLeakageSaturation
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
open scoped Classical
@[expose] def naturalLeakageExchange (a b : TileHilbert Vertex) (ε : ℝ) :
    TileHilbert Vertex →L[ℝ] TileHilbert Vertex :=
  ε • (InnerProductSpace.rankOne ℝ b a + InnerProductSpace.rankOne ℝ a b)

@[expose] def naturalExchangeUnitA (v : Vertex) : TileHilbert Vertex :=
  (1 / Real.sqrt 8 : ℝ) • translatedCompactA v.val

@[expose] def naturalExchangeReal (a b : TileHilbert Vertex)
    (E ε t : ℝ) : TileHilbert Vertex :=
  (Real.cos (E * t) * Real.cos (ε * t)) • a +
    (-(Real.sin (E * t) * Real.sin (ε * t))) • b

@[expose] def naturalExchangeImag (a b : TileHilbert Vertex)
    (E ε t : ℝ) : TileHilbert Vertex :=
  (-(Real.sin (E * t) * Real.cos (ε * t))) • a +
    (-(Real.cos (E * t) * Real.sin (ε * t))) • b

theorem naturalLeakageExchange_range_iff (a b : TileHilbert Vertex)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : inner ℝ a b = 0)
    (ε : ℝ) (hε : 0 < ε) (y : TileHilbert Vertex) :
    (∃ x, naturalLeakageExchange a b ε x = y) ↔
      ∃ u v : ℝ, y = u • a + v • b := by
  sorry

theorem naturalExchange_singleton_projection (v : Vertex)
    (hr : 4 < ‖position v‖)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n) :
    let p := naturalFamilyProjection {v}
    (∀ x y, inner ℝ (p x) y = inner ℝ x (p y)) ∧
    (∀ x, p (p x) = p x) ∧
    (∀ x, p (canonicalPlateauHamiltonian x) = canonicalPlateauHamiltonian (p x)) := by
  sorry

theorem naturalExchange_recurrent_partner (v : Vertex)
    (hr : 4 < ‖position v‖)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (R D : ℝ) (hD : 0 ≤ D) (ε : ℝ) (hε : 0 ≤ ε) :
    ∃ w : Vertex, R < ‖position w‖ ∧ 4 < ‖position w‖ ∧
      D < dist (position v) (position w) ∧
      (∀ n ∈ centralRecurrenceLifts, Admitted (n + w.val) ↔ Admitted n) ∧
      (∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
        n + v.val ≠ m + w.val) ∧
      let a := naturalExchangeUnitA v
      let b := naturalExchangeUnitA w
      let p := naturalFamilyProjection {v}
      let P := naturalLeakageExchange a b ε
      ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ inner ℝ a b = 0 ∧
      canonicalPlateauHamiltonian a = (canonicalPlateauHeight + 3 / 16) • a ∧
      canonicalPlateauHamiltonian b = (canonicalPlateauHeight + 3 / 16) • b ∧
      p a = a ∧ p b = 0 ∧ ‖P‖ = ε ∧ ‖naturalLeakageCoupling p P‖ = ε := by
  sorry

theorem naturalExchangeTrajectory_eq_evolution
    (K : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (hK : ∀ x y, inner ℝ (K x) y = inner ℝ x (K y))
    (a b : TileHilbert Vertex) (E ε : ℝ)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : inner ℝ a b = 0)
    (hKa : K a = E • a) (hKb : K b = E • b)
    (t : ℝ) (ht : 0 ≤ t) :
    naturalBoundedEvolution (K + naturalLeakageExchange a b ε) (a, 0) t =
      (naturalExchangeReal a b E ε t, naturalExchangeImag a b E ε t) := by
  sorry

theorem naturalExchange_exact_saturation (v : Vertex)
    (hr : 4 < ‖position v‖)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (R D : ℝ) (hD : 0 ≤ D) (ε : ℝ) (hε : 0 < ε) :
    ∃ w : Vertex, R < ‖position w‖ ∧ 4 < ‖position w‖ ∧
      D < dist (position v) (position w) ∧
      (∀ n ∈ centralRecurrenceLifts, Admitted (n + w.val) ↔ Admitted n) ∧
      (∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
        n + v.val ≠ m + w.val) ∧
      let a := naturalExchangeUnitA v
      let b := naturalExchangeUnitA w
      let p := naturalFamilyProjection {v}
      let P := naturalLeakageExchange a b ε
      ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ inner ℝ a b = 0 ∧
      p a = a ∧ p b = 0 ∧
      (∀ x y, inner ℝ (P x) y = inner ℝ x (P y)) ∧
      ‖P‖ = ε ∧ ‖naturalLeakageCoupling p P‖ = ε ∧
      (∀ t : ℝ, 0 ≤ t →
        let z := naturalBoundedEvolution (canonicalPlateauHamiltonian + P) (a, 0) t
        naturalProjectionLeakageWeight p z = Real.sin (ε * t) ^ 2 ∧
          naturalProjectionRetainedWeight p z = Real.cos (ε * t) ^ 2) ∧
      (let z := naturalBoundedEvolution (canonicalPlateauHamiltonian + P) (a, 0)
          (Real.pi / (2 * ε))
       naturalProjectionLeakageWeight p z = 1 ∧ naturalProjectionRetainedWeight p z = 0) := by
  sorry
end
end AmmannBeenker
end
end SpectralGeometry
