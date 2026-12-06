module
public import Mathlib
public section
/-!
# Exact Phase-Controlled Entanglement through Radial Interactions on an Infinite Ammann–Beenker Graph
Concrete cut-and-project geometry, bounded radial interaction and full-space two-particle evolution.
The balanced product evolves with fixed modal probabilities and tunable logical concurrence in all three encodings.
Only theorem proofs are placeholders; all model and trajectory definitions are concrete.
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
end
-- Source module: SpectralGeometry.AmmannBeenkerOperator
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
@[expose] def potential (v : Vertex) : ℝ := 1 + ‖position v‖ ^ 2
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
@[expose] def canonicalPlateauHamiltonian : TileHilbert Vertex →L[ℝ] TileHilbert Vertex :=
  plateauHamiltonian canonicalPlateauHeight
    (le_trans (by norm_num : (1 : ℝ) ≤ 5) canonicalPlateauHeight_ge_five)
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
end
-- Source module: SpectralGeometry.AmmannBeenkerNaturalPlateauPairs
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
open scoped Classical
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
end
-- Source module: SpectralGeometry.AmmannBeenkerNaturalPulseComposition
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
open scoped Classical
@[expose] def naturalStateReal (t : Lattice) (w : ℂ × ℂ) : TileHilbert Vertex :=
  w.1.re • naturalRemoteDark t + w.2.re • naturalRemoteBright t
@[expose] def naturalStateImag (t : Lattice) (w : ℂ × ℂ) : TileHilbert Vertex :=
  w.1.im • naturalRemoteDark t + w.2.im • naturalRemoteBright t
end
-- Source module: SpectralGeometry.AmmannBeenkerTensorRegisterHilbert
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
open scoped BigOperators
@[expose] abbrev RegisterL2 (ι : Type*) := lp (fun _ : ι => ℂ) 2
theorem registerL2_summable_sq {ι : Type*} (f : RegisterL2 ι) :
    Summable fun x => ‖f x‖ ^ 2 := by
  sorry
theorem registerL2_mem_of_sq {ι : Type*} (f : ι → ℂ)
    (hf : Summable fun x => ‖f x‖ ^ 2) : Memℓp f 2 := by
  sorry
@[expose] def registerSlice {α β : Type*} (f : RegisterL2 (α × β))
    (x : α) : RegisterL2 β :=
  ⟨fun y => f (x,y),
    registerL2_mem_of_sq _ ((registerL2_summable_sq f).prod_factor x)⟩
theorem registerSlice_add {α β : Type*} (f g : RegisterL2 (α × β)) (x : α) :
    registerSlice (f + g) x = registerSlice f x + registerSlice g x := by
  sorry
theorem registerSlice_smul {α β : Type*} (c : ℂ)
    (f : RegisterL2 (α × β)) (x : α) :
    registerSlice (c • f) x = c • registerSlice f x := by
  sorry
theorem registerAssemble_mem {α β : Type*} (f : α → RegisterL2 β)
    (hf : Summable fun x => ‖f x‖ ^ 2) :
    Memℓp (fun p : α × β => f p.1 p.2) 2 := by
  sorry
@[expose] def registerAssemble {α β : Type*} (f : α → RegisterL2 β)
    (hf : Summable fun x => ‖f x‖ ^ 2) : RegisterL2 (α × β) :=
  ⟨fun p => f p.1 p.2, registerAssemble_mem f hf⟩
theorem registerAssemble_apply {α β : Type*} (f : α → RegisterL2 β)
    (hf : Summable fun x => ‖f x‖ ^ 2) (p : α × β) :
    registerAssemble f hf p = f p.1 p.2 := rfl
theorem registerProduct_summable {α β : Type*} (a : RegisterL2 α)
    (b : RegisterL2 β) : Summable fun x => ‖a x • b‖ ^ 2 := by
  sorry
@[expose] def registerProduct {α β : Type*} (a : RegisterL2 α)
    (b : RegisterL2 β) : RegisterL2 (α × β) :=
  registerAssemble (fun x => a x • b) (registerProduct_summable a b)
theorem registerRight_summable {α β : Type*} (h : RegisterL2 β →L[ℂ] RegisterL2 β)
    (f : RegisterL2 (α × β)) : Summable fun x => ‖h (registerSlice f x)‖ ^ 2 := by
  sorry
@[expose] def registerRightLinear {α β : Type*} (h : RegisterL2 β →L[ℂ] RegisterL2 β) :
    RegisterL2 (α × β) →ₗ[ℂ] RegisterL2 (α × β) where
  toFun f := registerAssemble (fun x => h (registerSlice f x)) (registerRight_summable h f)
  map_add' f g := by
    apply lp.ext
    funext p
    simp only [registerAssemble_apply, registerSlice_add, map_add, lp.coeFn_add, Pi.add_apply]
  map_smul' c f := by
    apply lp.ext
    funext p
    simp only [registerAssemble_apply, registerSlice_smul, map_smul, lp.coeFn_smul, Pi.smul_apply,
      RingHom.id_apply]
theorem registerRightLinear_bound {α β : Type*} (h : RegisterL2 β →L[ℂ] RegisterL2 β)
    (f : RegisterL2 (α × β)) : ‖registerRightLinear h f‖ ≤ ‖h‖ * ‖f‖ := by
  sorry
@[expose] def registerRight {α β : Type*} (h : RegisterL2 β →L[ℂ] RegisterL2 β) :
    RegisterL2 (α × β) →L[ℂ] RegisterL2 (α × β) :=
  (registerRightLinear h).mkContinuous ‖h‖ (registerRightLinear_bound h)
end
-- Source module: SpectralGeometry.AmmannBeenkerTensorRegisterHamiltonian
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
theorem registerSwap_mem {α β : Type*} (f : RegisterL2 (α × β)) :
    Memℓp (fun p : β × α => f (p.2,p.1)) 2 := by
  sorry
@[expose] def registerSwap {α β : Type*} (f : RegisterL2 (α × β)) :
    RegisterL2 (β × α) :=
  ⟨fun p => f (p.2,p.1), registerSwap_mem f⟩
theorem registerSwap_apply {α β : Type*} (f : RegisterL2 (α × β)) (p : β × α) :
    registerSwap f p = f (p.2,p.1) := rfl
theorem registerSwap_norm {α β : Type*} (f : RegisterL2 (α × β)) :
    ‖registerSwap f‖ = ‖f‖ := by
  sorry
@[expose] def registerSwapLinear {α β : Type*} :
    RegisterL2 (α × β) →ₗ[ℂ] RegisterL2 (β × α) where
  toFun := registerSwap
  map_add' f g := by
    apply lp.ext
    funext p
    simp only [registerSwap_apply, lp.coeFn_add, Pi.add_apply]
  map_smul' c f := by
    apply lp.ext
    funext p
    simp only [registerSwap_apply, lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply]
@[expose] def registerSwapCLM {α β : Type*} :
    RegisterL2 (α × β) →L[ℂ] RegisterL2 (β × α) :=
  registerSwapLinear.mkContinuous 1 (fun f => by
    change ‖registerSwap f‖ ≤ 1 * ‖f‖
    rw [registerSwap_norm, one_mul])
@[expose] def registerLeft {α β : Type*} (h : RegisterL2 α →L[ℂ] RegisterL2 α) :
    RegisterL2 (α × β) →L[ℂ] RegisterL2 (α × β) :=
  registerSwapCLM.comp ((registerRight h).comp registerSwapCLM)
end
@[expose] abbrev AmmannBeenkerTwoParticleHilbert := RegisterL2 (Vertex × Vertex)
@[expose] def registerPairHamiltonian {α : Type*} (h : RegisterL2 α →L[ℂ] RegisterL2 α) :
    RegisterL2 (α × α) →L[ℂ] RegisterL2 (α × α) :=
  registerLeft h + registerRight h
-- Source module: SpectralGeometry.AmmannBeenkerTensorRegisterComplexification
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
theorem registerRe_mem {α : Type*} (f : RegisterL2 α) :
    Memℓp (fun x => (f x).re) 2 := by
  sorry
@[expose] def registerRe {α : Type*} (f : RegisterL2 α) : TileHilbert α :=
  ⟨fun x => (f x).re, registerRe_mem f⟩
theorem registerIm_mem {α : Type*} (f : RegisterL2 α) :
    Memℓp (fun x => (f x).im) 2 := by
  sorry
@[expose] def registerIm {α : Type*} (f : RegisterL2 α) : TileHilbert α :=
  ⟨fun x => (f x).im, registerIm_mem f⟩
theorem registerJoin_mem {α : Type*} (r i : TileHilbert α) :
    Memℓp (fun x => (⟨r x, i x⟩ : ℂ)) 2 := by
  sorry
@[expose] def registerJoin {α : Type*} (r i : TileHilbert α) : RegisterL2 α :=
  ⟨fun x => ⟨r x, i x⟩, registerJoin_mem r i⟩
theorem registerJoin_apply {α : Type*} (r i : TileHilbert α) (x : α) :
    registerJoin r i x = ⟨r x, i x⟩ := rfl
theorem registerRe_add {α : Type*} (f g : RegisterL2 α) :
    registerRe (f + g) = registerRe f + registerRe g := by
  sorry
theorem registerIm_add {α : Type*} (f g : RegisterL2 α) :
    registerIm (f + g) = registerIm f + registerIm g := by
  sorry
theorem registerRe_smul {α : Type*} (c : ℂ) (f : RegisterL2 α) :
    registerRe (c • f) = c.re • registerRe f - c.im • registerIm f := by
  sorry
theorem registerIm_smul {α : Type*} (c : ℂ) (f : RegisterL2 α) :
    registerIm (c • f) = c.re • registerIm f + c.im • registerRe f := by
  sorry
@[expose] def registerComplexLinear {α : Type*} (h : TileHilbert α →L[ℝ] TileHilbert α) :
    RegisterL2 α →ₗ[ℂ] RegisterL2 α where
  toFun f := registerJoin (h (registerRe f)) (h (registerIm f))
  map_add' f g := by
    apply lp.ext
    funext x
    apply Complex.ext <;>
      simp only [registerJoin_apply, registerRe_add, registerIm_add, map_add,
        lp.coeFn_add, Pi.add_apply, Complex.add_re, Complex.add_im]
  map_smul' c f := by
    apply lp.ext
    funext x
    apply Complex.ext <;>
      simp only [registerJoin_apply, registerRe_smul, registerIm_smul, map_add, map_sub,
        map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.coeFn_add, Pi.add_apply,
        lp.coeFn_sub, Pi.sub_apply, Complex.mul_re, Complex.mul_im, RingHom.id_apply]
theorem registerComplexLinear_bound {α : Type*}
    (h : TileHilbert α →L[ℝ] TileHilbert α) (f : RegisterL2 α) :
    ‖registerComplexLinear h f‖ ≤ ‖h‖ * ‖f‖ := by
  sorry
@[expose] def registerComplexify {α : Type*}
    (h : TileHilbert α →L[ℝ] TileHilbert α) : RegisterL2 α →L[ℂ] RegisterL2 α :=
  (registerComplexLinear h).mkContinuous ‖h‖ (registerComplexLinear_bound h)
@[expose] def naturalComplexFamilyHamiltonian (S : Finset Vertex) (δ η : Vertex → ℝ) :
    RegisterL2 Vertex →L[ℂ] RegisterL2 Vertex :=
  registerComplexify (naturalFamilyHamiltonian S δ η)
@[expose] def naturalPairHamiltonian (S : Finset Vertex) (δ η : Vertex → ℝ) :
    AmmannBeenkerTwoParticleHilbert →L[ℂ] AmmannBeenkerTwoParticleHilbert :=
  registerPairHamiltonian (naturalComplexFamilyHamiltonian S δ η)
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
end
-- Source module: SpectralGeometry.AmmannBeenkerNaturalRingProjection
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
open scoped Classical
@[expose] def naturalRemoteUnitB (v : Vertex) : TileHilbert Vertex :=
  (1 / Real.sqrt 8 : ℝ) • translatedCompactB v.val
end
-- Source module: SpectralGeometry.AmmannBeenkerTensorRegisterPairPlane
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
open scoped Classical
@[expose] def registerRealEmbed {α : Type*} (r : TileHilbert α) : RegisterL2 α :=
  registerJoin r 0
@[expose] def naturalRegisterRingReal (v : Vertex) : Bool → TileHilbert Vertex
  | false => naturalExchangeUnitA v
  | true => naturalRemoteUnitB v
@[expose] def naturalRegisterRing (v : Vertex) (b : Bool) : RegisterL2 Vertex :=
  registerRealEmbed (naturalRegisterRingReal v b)
@[expose] def naturalPairBasis (v w : Vertex) (p : Bool × Bool) :
    AmmannBeenkerTwoParticleHilbert :=
  registerProduct (naturalRegisterRing v p.1) (naturalRegisterRing w p.2)
@[expose] def naturalPairPlane (v w : Vertex) :
    Submodule ℂ AmmannBeenkerTwoParticleHilbert :=
  Submodule.span ℂ (Set.range (naturalPairBasis v w))
theorem naturalPairBasis_orthonormal (v w : Vertex)
    (hv : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (hw : ∀ n ∈ centralRecurrenceLifts, Admitted (n + w.val) ↔ Admitted n) :
    Orthonormal ℂ (naturalPairBasis v w) := by
  sorry
theorem naturalPairPlane_dimension (v w : Vertex)
    (hv : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (hw : ∀ n ∈ centralRecurrenceLifts, Admitted (n + w.val) ↔ Admitted n) :
    Module.finrank ℂ (naturalPairPlane v w) = 4 := by
  sorry
end
-- Source module: SpectralGeometry.AmmannBeenkerTensorRegisterExchange
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
open scoped Classical
@[expose] def naturalRegisterCell (v x : Vertex) : Prop :=
  ∃ q ∈ centralPatch, x.val = q.val + v.val
@[expose] def registerExchangeScale : ℝ := 1 / Real.sqrt 2
@[expose] def registerExchangeLinear (fermionic : Bool) :
    AmmannBeenkerTwoParticleHilbert →ₗ[ℂ] AmmannBeenkerTwoParticleHilbert :=
  (registerExchangeScale : ℂ) •
    (if fermionic then LinearMap.id - registerSwapLinear
      else LinearMap.id + registerSwapLinear)
@[expose] def naturalExchangeBasis (fermionic : Bool) (v w : Vertex)
    (p : Bool × Bool) : AmmannBeenkerTwoParticleHilbert :=
  registerExchangeLinear fermionic (naturalPairBasis v w p)
@[expose] def naturalExchangePlane (fermionic : Bool) (v w : Vertex) :
    Submodule ℂ AmmannBeenkerTwoParticleHilbert :=
  Submodule.span ℂ (Set.range (naturalExchangeBasis fermionic v w))
theorem naturalExchangeBasis_orthonormal (fermionic : Bool) (v w : Vertex)
    (hv : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (hw : ∀ n ∈ centralRecurrenceLifts, Admitted (n + w.val) ↔ Admitted n)
    (hd : ∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
      n + v.val ≠ m + w.val) :
    Orthonormal ℂ (naturalExchangeBasis fermionic v w) := by
  sorry
theorem naturalExchangePlane_dimension (fermionic : Bool) (v w : Vertex)
    (hv : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (hw : ∀ n ∈ centralRecurrenceLifts, Admitted (n + w.val) ↔ Admitted n)
    (hd : ∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
      n + v.val ≠ m + w.val) :
    Module.finrank ℂ (naturalExchangePlane fermionic v w) = 4 := by
  sorry
end
-- Source module: SpectralGeometry.AmmannBeenkerTensorRegisterEvolution
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
open scoped Classical
@[expose] def registerGenerator {α : Type*}
    (h : RegisterL2 α →L[ℂ] RegisterL2 α) :
    RegisterL2 α →L[ℂ] RegisterL2 α :=
  (-Complex.I) • h
@[expose] def registerPropagator {α : Type*}
    (h : RegisterL2 α →L[ℂ] RegisterL2 α) (t : ℝ) :
    RegisterL2 α →L[ℂ] RegisterL2 α :=
  NormedSpace.exp (t • registerGenerator h)
end
-- Source module: SpectralGeometry.AmmannBeenkerTensorRegisterExactPreparation
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
@[expose] def naturalRegisterInitial (v w : Vertex) : AmmannBeenkerTwoParticleHilbert :=
  registerProduct (registerRealEmbed (naturalRemoteDark v.val))
    (registerRealEmbed (naturalRemoteDark w.val))
end
-- Source module: SpectralGeometry.AmmannBeenkerRadialParity
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
open scoped Classical BigOperators InnerProductSpace
@[expose] def radialLiftSum (n : Lattice) : ℤ :=
  n 0 + n 1 + n 2 + n 3
@[expose] def radialSquareSum (n : Lattice) : ℤ :=
  n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 + n 3 ^ 2
@[expose] def radialParity (n : Lattice) : ℝ :=
  if radialLiftSum n % 2 = 0 then 1 else -1
theorem radialParity_cases (n : Lattice) :
    radialParity n = 1 ∨ radialParity n = -1 := by
  sorry
@[expose] def radialSaturation (x : ℝ) : ℝ := max (-1) (min 1 x)
@[expose] def radialDecoder (t : ℝ) : ℝ :=
  radialSaturation (3 * Real.cos
    (Real.pi * (1 + 2 * alpha) ^ 2 * t / 2 +
      2 * Real.pi * (1 - 2 * alpha) ^ 2))
theorem radialDecoder_bounds (t : ℝ) :
    -1 ≤ radialDecoder t ∧ radialDecoder t ≤ 1 := by
  sorry
theorem radialDecoder_continuous : Continuous radialDecoder := by
  sorry
theorem radialDecoder_exact (v w : Vertex) :
    radialDecoder (‖position v - position w‖ ^ 2) =
      radialParity v.val * radialParity w.val := by
  sorry
end
-- Source module: SpectralGeometry.AmmannBeenkerRadialInteraction
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
open scoped Classical BigOperators InnerProductSpace
theorem registerDiagonal_mem {ι : Type*} (a : ι → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (ha : ∀ x, |a x| ≤ M) (f : RegisterL2 ι) :
    Memℓp (fun x => (a x : ℂ) * f x) 2 := by
  sorry
@[expose] def registerDiagonalLinear {ι : Type*} (a : ι → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (ha : ∀ x, |a x| ≤ M) :
    RegisterL2 ι →ₗ[ℂ] RegisterL2 ι where
  toFun f := ⟨fun x => (a x : ℂ) * f x, registerDiagonal_mem a M hM ha f⟩
  map_add' f g := by
    apply lp.ext
    funext x
    change (a x : ℂ) * (f x + g x) = (a x : ℂ) * f x + (a x : ℂ) * g x
    ring
  map_smul' c f := by
    apply lp.ext
    funext x
    change (a x : ℂ) * (c * f x) = c * ((a x : ℂ) * f x)
    ring
theorem registerDiagonalLinear_bound {ι : Type*} (a : ι → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (ha : ∀ x, |a x| ≤ M) (f : RegisterL2 ι) :
    ‖registerDiagonalLinear a M hM ha f‖ ≤ M * ‖f‖ := by
  sorry
@[expose] def registerDiagonal {ι : Type*} (a : ι → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (ha : ∀ x, |a x| ≤ M) : RegisterL2 ι →L[ℂ] RegisterL2 ι :=
  (registerDiagonalLinear a M hM ha).mkContinuous M
    (registerDiagonalLinear_bound a M hM ha)
@[expose] def radialCutoff (R t : ℝ) : ℝ := max 0 (min 1 (R ^ 2 + 1 - t))
@[expose] def radialInteractionProfile (J R t : ℝ) : ℝ :=
  J * radialCutoff R t * radialDecoder t
theorem radialInteractionProfile_continuous (J R : ℝ) :
    Continuous (radialInteractionProfile J R) := by
  sorry
theorem radialInteractionProfile_zero {J R t : ℝ} (ht : R ^ 2 + 1 ≤ t) :
    radialInteractionProfile J R t = 0 := by
  sorry
@[expose] def radialPairWeight (J R : ℝ) (p : Vertex × Vertex) : ℝ :=
  radialInteractionProfile J R (‖position p.1 - position p.2‖ ^ 2)
theorem radialPairWeight_bound (J R : ℝ) (p : Vertex × Vertex) :
    |radialPairWeight J R p| ≤ |J| := by
  sorry
@[expose] def radialPairInteraction (J R : ℝ) :
    AmmannBeenkerTwoParticleHilbert →L[ℂ] AmmannBeenkerTwoParticleHilbert :=
  registerDiagonal (radialPairWeight J R) |J| (abs_nonneg J) (radialPairWeight_bound J R)
theorem radialPairInteraction_apply (J R : ℝ) (f : AmmannBeenkerTwoParticleHilbert)
    (p : Vertex × Vertex) :
    radialPairInteraction J R f p = (radialPairWeight J R p : ℂ) * f p := by
  sorry
theorem radialPairInteraction_bound (J R : ℝ) : ‖radialPairInteraction J R‖ ≤ |J| := by
  sorry
@[expose] def naturalRadialPairHamiltonian (J R : ℝ) :
    AmmannBeenkerTwoParticleHilbert →L[ℂ] AmmannBeenkerTwoParticleHilbert :=
  naturalPairHamiltonian ∅ (fun _ => 0) (fun _ => 0) + radialPairInteraction J R
theorem naturalRadialPairHamiltonian_selfAdjoint (J R : ℝ) :
    IsSelfAdjoint (naturalRadialPairHamiltonian J R) := by
  sorry
theorem naturalRadialPairHamiltonian_swap (J R : ℝ)
    (f : AmmannBeenkerTwoParticleHilbert) :
    registerSwap (naturalRadialPairHamiltonian J R f) =
      naturalRadialPairHamiltonian J R (registerSwap f) := by
  sorry
end
-- Source module: SpectralGeometry.AmmannBeenkerRadialEncodedAction
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
open scoped Classical BigOperators InnerProductSpace
@[expose] def radialRingSign (b : Bool) : ℝ := if b then 1 else -1
theorem radialRegisterRing_support_parity (v : Vertex)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (b : Bool) (x : Vertex) (hx : naturalRegisterRing v b x ≠ 0) :
    radialParity x.val = radialRingSign b * radialParity v.val := by
  sorry
@[expose] def radialCellRange (v w : Vertex) : ℝ :=
  ‖position v - position w‖ + 4
theorem radialCellRange_covers (v w x y : Vertex)
    (hx : naturalRegisterCell v x) (hy : naturalRegisterCell w y) :
    ‖position x - position y‖ ^ 2 ≤ radialCellRange v w ^ 2 := by
  sorry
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
  sorry
@[expose] def radialRingEnergy (b : Bool) : ℝ :=
  if b then canonicalPlateauHeight + 1 / 4 else canonicalPlateauHeight + 3 / 16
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
  sorry
theorem naturalRadialPairPlane_orthogonal_invariant (J : ℝ) (v w : Vertex)
    (hrv : 4 < ‖position v‖) (hrw : 4 < ‖position w‖)
    (hv : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (hw : ∀ n ∈ centralRecurrenceLifts, Admitted (n + w.val) ↔ Admitted n)
    (f : AmmannBeenkerTwoParticleHilbert) (hf : f ∈ (naturalPairPlane v w)ᗮ) :
    naturalRadialPairHamiltonian J (radialCellRange v w) f ∈ (naturalPairPlane v w)ᗮ := by
  sorry
end
-- Source module: SpectralGeometry.AmmannBeenkerRadialPhaseEvolution
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
open scoped Classical BigOperators InnerProductSpace
@[expose] def radialEnergyPhase (E t : ℝ) : ℂ :=
  NormedSpace.exp ((t : ℂ) * (-Complex.I) * (E : ℂ))
@[expose] def radialBalancedInput (v w : Vertex) : AmmannBeenkerTwoParticleHilbert :=
  ∑ p : Bool × Bool, (1 / 2 : ℂ) • naturalPairBasis v w p
@[expose] def radialEncodedCoefficient (J : ℝ) (v w : Vertex)
    (t : ℝ) (p : Bool × Bool) : ℂ :=
  (1 / 2 : ℂ) * radialEnergyPhase (radialLogicalEnergy J v w p) t
@[expose] def radialOrderedPath (J : ℝ) (v w : Vertex) (t : ℝ) :
    AmmannBeenkerTwoParticleHilbert :=
  registerPropagator (naturalRadialPairHamiltonian J (radialCellRange v w))
    t (radialBalancedInput v w)
theorem radialOrderedPath_expansion (J : ℝ) (v w : Vertex)
    (hrv : 4 < ‖position v‖) (hrw : 4 < ‖position w‖)
    (hv : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (hw : ∀ n ∈ centralRecurrenceLifts, Admitted (n + w.val) ↔ Admitted n)
    (t : ℝ) :
    radialOrderedPath J v w t =
      ∑ p : Bool × Bool, radialEncodedCoefficient J v w t p • naturalPairBasis v w p := by
  sorry
theorem radialOrderedPath_probability (J : ℝ) (v w : Vertex)
    (hrv : 4 < ‖position v‖) (hrw : 4 < ‖position w‖)
    (hv : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (hw : ∀ n ∈ centralRecurrenceLifts, Admitted (n + w.val) ↔ Admitted n)
    (t : ℝ) (p : Bool × Bool) :
    ‖inner ℂ (naturalPairBasis v w p) (radialOrderedPath J v w t)‖ ^ 2 = 1 / 4 := by
  sorry
end
-- Source module: SpectralGeometry.AmmannBeenkerRadialConcurrence
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
open scoped Classical BigOperators InnerProductSpace
@[expose] def radialLogicalConcurrence (a : Bool × Bool → ℂ) : ℝ :=
  2 * ‖a (false,false) * a (true,true) - a (false,true) * a (true,false)‖
@[expose] def radialOrderedConcurrence (v w : Vertex)
    (f : AmmannBeenkerTwoParticleHilbert) : ℝ :=
  radialLogicalConcurrence (fun p => inner ℂ (naturalPairBasis v w p) f)
theorem radialOrderedPath_concurrence (J : ℝ) (v w : Vertex)
    (hrv : 4 < ‖position v‖) (hrw : 4 < ‖position w‖)
    (hv : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (hw : ∀ n ∈ centralRecurrenceLifts, Admitted (n + w.val) ↔ Admitted n)
    (t : ℝ) :
    radialOrderedConcurrence v w (radialOrderedPath J v w t) =
      |Real.sin (2 * J * t)| := by
  sorry
@[expose] def radialPulseDuration (J c : ℝ) : ℝ :=
  Real.arcsin c / (2 * J)
theorem radialPulseDuration_exact {J c : ℝ} (hJ : 0 < J)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    |Real.sin (2 * J * radialPulseDuration J c)| = c := by
  sorry
theorem radialBalancedInput_initial (v w : Vertex) :
    radialBalancedInput v w = naturalRegisterInitial v w := by
  sorry
end
-- Source module: SpectralGeometry.AmmannBeenkerRadialEntanglement
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
open scoped Classical BigOperators InnerProductSpace
theorem radialExchange_propagator (fermionic : Bool) (J R : ℝ)
    (f : AmmannBeenkerTwoParticleHilbert) (t : ℝ) :
    registerPropagator (naturalRadialPairHamiltonian J R) t
      (registerExchangeLinear fermionic f) =
    registerExchangeLinear fermionic
      (registerPropagator (naturalRadialPairHamiltonian J R) t f) := by
  sorry
@[expose] def radialExchangePath (fermionic : Bool) (J : ℝ) (v w : Vertex)
    (t : ℝ) : AmmannBeenkerTwoParticleHilbert :=
  registerPropagator (naturalRadialPairHamiltonian J (radialCellRange v w)) t
    (registerExchangeLinear fermionic (radialBalancedInput v w))
@[expose] def radialExchangeConcurrence (fermionic : Bool) (v w : Vertex)
    (f : AmmannBeenkerTwoParticleHilbert) : ℝ :=
  radialLogicalConcurrence (fun p => inner ℂ (naturalExchangeBasis fermionic v w p) f)
theorem radialExchangePath_concurrence (fermionic : Bool) (J : ℝ) (v w : Vertex)
    (hrv : 4 < ‖position v‖) (hrw : 4 < ‖position w‖)
    (hv : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (hw : ∀ n ∈ centralRecurrenceLifts, Admitted (n + w.val) ↔ Admitted n)
    (hd : ∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
      n + v.val ≠ m + w.val) (t : ℝ) :
    radialExchangeConcurrence fermionic v w (radialExchangePath fermionic J v w t) =
      |Real.sin (2 * J * t)| := by
  sorry
theorem naturalRadialPair_exact_entanglement (J : ℝ) (v w : Vertex)
    (hrv : 4 < ‖position v‖) (hrw : 4 < ‖position w‖)
    (hv : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (hw : ∀ n ∈ centralRecurrenceLifts, Admitted (n + w.val) ↔ Admitted n)
    (hd : ∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
      n + v.val ≠ m + w.val)
    (hJ : 0 < J) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    let T := radialPulseDuration J c
    0 ≤ T ∧ T ≤ Real.pi / (4 * J) ∧
    radialOrderedPath J v w 0 = naturalRegisterInitial v w ∧
    radialOrderedConcurrence v w (radialOrderedPath J v w T) = c ∧
    (0 < c → ¬ ∃ a b : RegisterL2 Vertex,
      radialOrderedPath J v w T = registerProduct a b) ∧
    (∀ t : ℝ,
      ‖radialOrderedPath J v w t‖ = 1 ∧
      radialOrderedPath J v w t ∈ naturalPairPlane v w ∧
      radialOrderedConcurrence v w (radialOrderedPath J v w t) = |Real.sin (2 * J * t)| ∧
      (∀ p : Bool × Bool, ‖inner ℂ (naturalPairBasis v w p)
        (radialOrderedPath J v w t)‖ ^ 2 = 1 / 4) ∧
      (∀ x y : Vertex, ¬ (naturalRegisterCell v x ∧ naturalRegisterCell w y) →
        radialOrderedPath J v w t (x,y) = 0)) ∧
    (∀ fermionic : Bool,
      radialExchangePath fermionic J v w 0 =
        registerExchangeLinear fermionic (naturalRegisterInitial v w) ∧
      radialExchangeConcurrence fermionic v w (radialExchangePath fermionic J v w T) = c ∧
      (∀ t : ℝ,
        ‖radialExchangePath fermionic J v w t‖ = 1 ∧
        radialExchangePath fermionic J v w t ∈ naturalExchangePlane fermionic v w ∧
        radialExchangeConcurrence fermionic v w (radialExchangePath fermionic J v w t) =
          |Real.sin (2 * J * t)| ∧
        registerSwap (radialExchangePath fermionic J v w t) =
          (if fermionic then -(radialExchangePath fermionic J v w t)
            else radialExchangePath fermionic J v w t) ∧
        (∀ p : Bool × Bool, ‖inner ℂ (naturalExchangeBasis fermionic v w p)
          (radialExchangePath fermionic J v w t)‖ ^ 2 = 1 / 4) ∧
        (∀ x y : Vertex, ¬ ((naturalRegisterCell v x ∧ naturalRegisterCell w y) ∨
          (naturalRegisterCell v y ∧ naturalRegisterCell w x)) →
          radialExchangePath fermionic J v w t (x,y) = 0))) := by
  sorry
end
end AmmannBeenker
end
end SpectralGeometry
