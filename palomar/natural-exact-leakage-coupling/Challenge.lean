module
public import Mathlib
public section
/-!
# Exact Leakage Coupling and Local Cancellation in an Infinite Ammann–Beenker Graph
Independent concrete statements for the full infinite admitted-vertex graph.
The two compact rings, symmetric weighted operators and forty incident
coefficients are defined explicitly; no finite truncation or gap is assumed.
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
@[expose] def centralBoundaryEdges : Finset (Vertex × Vertex) :=
  (Finset.univ.sigma (fun i : Fin 8 => neighbors (secondRingVertex i) \ sector)).image
    (fun p => (secondRingVertex p.1, p.2))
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
-- Source module: SpectralGeometry.AmmannBeenkerNaturalRemoteControls
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
open scoped Classical

@[expose] def naturalRemoteFirstRing (t : Lattice) (i : Fin 8) : Vertex :=
  patchTranslateVertex t (firstRingVertex i)

@[expose] def naturalRemoteSecondRing (t : Lattice) (i : Fin 8) : Vertex :=
  patchTranslateVertex t (secondRingVertex i)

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

end
-- Source module: SpectralGeometry.AmmannBeenkerNaturalLeakageCoupling
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
open scoped Classical
@[expose] def naturalLeakageCoupling
    (proj P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex) :
    TileHilbert Vertex →L[ℝ] TileHilbert Vertex :=
  (naturalProjectionComplement proj).comp (P.comp proj)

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

theorem naturalRemoteUnitAB_orthonormal (v : Vertex)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n) :
    ‖naturalExchangeUnitA v‖ = 1 ∧ ‖naturalRemoteUnitB v‖ = 1 ∧
      inner ℝ (naturalExchangeUnitA v) (naturalRemoteUnitB v) = 0 := by
  sorry

end

-- Source module: SpectralGeometry.AmmannBeenkerNaturalGramCoupling
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
open scoped Classical
@[expose] def naturalGramTop (U V W : ℝ) : ℝ :=
  (U + V + Real.sqrt ((U - V) ^ 2 + 4 * W ^ 2)) / 2

@[expose] def naturalRemoteResidualA (v : Vertex)
    (P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex) : TileHilbert Vertex :=
  naturalProjectionComplement (naturalRemoteProjection v.val) (P (naturalExchangeUnitA v))

@[expose] def naturalRemoteResidualB (v : Vertex)
    (P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex) : TileHilbert Vertex :=
  naturalProjectionComplement (naturalRemoteProjection v.val) (P (naturalRemoteUnitB v))

theorem naturalRemoteLeakageCoupling_gram (v : Vertex)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex) :
    ‖naturalLeakageCoupling (naturalRemoteProjection v.val) P‖ ^ 2 =
      naturalGramTop (‖naturalRemoteResidualA v P‖ ^ 2)
        (‖naturalRemoteResidualB v P‖ ^ 2)
        (inner ℝ (naturalRemoteResidualA v P) (naturalRemoteResidualB v P)) := by
  sorry

end

-- Source module: SpectralGeometry.AmmannBeenkerNaturalOnsiteCoupling
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
open scoped Classical
theorem naturalOnsite_normalized_bound (p : Vertex → ℝ)
    (M : ℝ) (hM : 0 < M) (hp : ∀ w, ‖p w‖ ≤ M) (w : Vertex) :
    ‖p w / M‖ ≤ 1 := by
  sorry

@[expose] def naturalOnsiteMultiplier (p : Vertex → ℝ)
    (M : ℝ) (hM : 0 < M) (hp : ∀ w, ‖p w‖ ≤ M) :
    TileHilbert Vertex →L[ℝ] TileHilbert Vertex :=
  M • infiniteOnsiteDiagonalContraction (fun w => p w / M)
    (naturalOnsite_normalized_bound p M hM hp)

@[expose] def naturalRingMean (p : Vertex → ℝ) (R : Fin 8 → Vertex) : ℝ :=
  (∑ i, p (R i)) / 8

@[expose] def naturalRingVariance (p : Vertex → ℝ) (R : Fin 8 → Vertex) : ℝ :=
  (∑ i, (p (R i) - naturalRingMean p R) ^ 2) / 8

theorem naturalRemoteBoundedOnsite_coupling (v : Vertex)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (p : Vertex → ℝ) (M : ℝ) (hM : 0 < M) (hp : ∀ w, ‖p w‖ ≤ M) :
    ‖naturalLeakageCoupling (naturalRemoteProjection v.val)
      (naturalOnsiteMultiplier p M hM hp)‖ =
      max (Real.sqrt (naturalRingVariance p (naturalRemoteFirstRing v.val)))
        (Real.sqrt (naturalRingVariance p (naturalRemoteSecondRing v.val))) := by
  sorry

theorem naturalRemoteBoundedOnsite_zero_iff (v : Vertex)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (p : Vertex → ℝ) (M : ℝ) (hM : 0 < M) (hp : ∀ w, ‖p w‖ ≤ M) :
    ‖naturalLeakageCoupling (naturalRemoteProjection v.val)
      (naturalOnsiteMultiplier p M hM hp)‖ = 0 ↔
      (∃ c : ℝ, ∀ i, p (naturalRemoteFirstRing v.val i) = c) ∧
      (∃ c : ℝ, ∀ i, p (naturalRemoteSecondRing v.val i) = c) := by
  sorry

end

-- Source module: SpectralGeometry.AmmannBeenkerNaturalRingNeighborhood
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
open scoped Classical
@[expose] def naturalOuterLift (i : Fin 8) : Lattice :=
  ![![1, 1, 1, 0],
    ![0, 1, 1, 1],
    ![-1, 0, 1, 1],
    ![-1, -1, 0, 1],
    ![-1, -1, -1, 0],
    ![0, -1, -1, -1],
    ![1, 0, -1, -1],
    ![1, 1, 0, -1]] i

theorem naturalOuterLift_admitted (i : Fin 8) : Admitted (naturalOuterLift i) := by
  sorry

@[expose] def naturalOuterVertex (i : Fin 8) : Vertex :=
  latticeVertex (naturalOuterLift i) (naturalOuterLift_admitted i)

@[expose] def naturalRingNeighborhood : Finset Vertex :=
  centralPatch ∪ Finset.univ.image naturalOuterVertex

@[expose] def naturalRemoteOuterVertex (t : Lattice) (i : Fin 8) : Vertex :=
  patchTranslateVertex t (naturalOuterVertex i)

@[expose] def naturalRemoteRingNeighborhood (t : Lattice) : Finset Vertex :=
  naturalRingNeighborhood.image (patchTranslateVertex t)

theorem naturalRemoteRingNeighborhood_card (t : Lattice)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + t) ↔ Admitted n) :
    (naturalRemoteRingNeighborhood t).card = 25 := by
  sorry

end

-- Source module: SpectralGeometry.AmmannBeenkerNaturalWeightedEdges
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
open scoped Classical
@[expose] def naturalEdgeColorWeight (q : Vertex → Vertex → ℝ)
    (c : Color) (v : Vertex) : ℝ :=
  if mate c v = v then 0 else q v (mate c v)

theorem naturalEdgeColorWeight_bound (q : Vertex → Vertex → ℝ)
    (M : ℝ) (hM : 0 < M)
    (hq : ∀ v w, Adjacent v w → ‖q v w‖ ≤ M)
    (c : Color) (v : Vertex) :
    ‖naturalEdgeColorWeight q c v‖ ≤ M := by
  sorry

@[expose] def naturalWeightedColorAdjacency (q : Vertex → Vertex → ℝ)
    (M : ℝ) (hM : 0 < M)
    (hq : ∀ v w, Adjacent v w → ‖q v w‖ ≤ M) (c : Color) :
    TileHilbert Vertex →L[ℝ] TileHilbert Vertex :=
  (naturalOnsiteMultiplier (naturalEdgeColorWeight q c) M hM
    (naturalEdgeColorWeight_bound q M hM hq c)).comp
      (infiniteTileReindex (matching c)).toContinuousLinearMap

@[expose] def naturalWeightedColorLaplacian (q : Vertex → Vertex → ℝ)
    (M : ℝ) (hM : 0 < M)
    (hq : ∀ v w, Adjacent v w → ‖q v w‖ ≤ M) (c : Color) :
    TileHilbert Vertex →L[ℝ] TileHilbert Vertex :=
  (naturalOnsiteMultiplier (naturalEdgeColorWeight q c) M hM
    (naturalEdgeColorWeight_bound q M hM hq c)).comp
      (infiniteMatchingLaplacian (matching c))

@[expose] def naturalWeightedAdjacency (q : Vertex → Vertex → ℝ)
    (M : ℝ) (hM : 0 < M)
    (hq : ∀ v w, Adjacent v w → ‖q v w‖ ≤ M) :
    TileHilbert Vertex →L[ℝ] TileHilbert Vertex :=
  ∑ c : Color, naturalWeightedColorAdjacency q M hM hq c

@[expose] def naturalWeightedLaplacian (q : Vertex → Vertex → ℝ)
    (M : ℝ) (hM : 0 < M)
    (hq : ∀ v w, Adjacent v w → ‖q v w‖ ≤ M) :
    TileHilbert Vertex →L[ℝ] TileHilbert Vertex :=
  ∑ c : Color, naturalWeightedColorLaplacian q M hM hq c

end

-- Source module: SpectralGeometry.AmmannBeenkerNaturalEdgeResiduals
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
open scoped Classical
@[expose] def naturalCentralFirstEdges : Finset (Vertex × Vertex) :=
  (Finset.univ.sigma (fun i : Fin 8 => neighbors (firstRingVertex i))).image
    (fun p => (firstRingVertex p.1, p.2))

@[expose] def naturalCentralIncidentEdges : Finset (Vertex × Vertex) :=
  naturalCentralFirstEdges ∪ centralBoundaryEdges

@[expose] def naturalRemoteIncidentEdges (t : Lattice) : Finset (Vertex × Vertex) :=
  naturalCentralIncidentEdges.image
    (fun e => (patchTranslateVertex t e.1, patchTranslateVertex t e.2))

theorem naturalRemoteIncidentEdges_card (t : Lattice)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + t) ↔ Admitted n) :
    (naturalRemoteIncidentEdges t).card = 40 := by
  sorry

@[expose] def naturalRingSign (i : Fin 8) : ℝ :=
  if i.val % 2 = 0 then 1 else -1

end

-- Source module: SpectralGeometry.AmmannBeenkerNaturalEdgeCancellationAlgebra
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
open scoped Classical
abbrev NaturalIncidentWeights := Fin 5 → Fin 8 → ℝ

@[expose] def naturalIndexMean (f : Fin 8 → ℝ) : ℝ :=
  (∑ i, f i) / 8

@[expose] def naturalIndexConstant (f : Fin 8 → ℝ) : Prop :=
  ∀ i, f i = f 0

@[expose] def naturalIndexAlternating (f : Fin 8 → ℝ) : Prop :=
  ∀ i, f i = if i.val % 2 = 0 then f 0 else f 1

@[expose] def naturalCenterSum (f : Fin 8 → ℝ) : ℝ :=
  ∑ i, naturalRingSign i * f i

theorem naturalCenterSum_add (f g : Fin 8 → ℝ) :
    naturalCenterSum (f + g) = naturalCenterSum f + naturalCenterSum g := by
  sorry

theorem naturalCenterSum_smul (c : ℝ) (f : Fin 8 → ℝ) :
    naturalCenterSum (c • f) = c * naturalCenterSum f := by
  sorry

@[expose] def naturalCrossD (e : NaturalIncidentWeights) (i : Fin 8) : ℝ :=
  e 1 i - e 2 i

@[expose] def naturalCrossE (e : NaturalIncidentWeights) (i : Fin 8) : ℝ :=
  e 1 i - e 2 (i + 7)

@[expose] def naturalAdjacencyCancellation (e : NaturalIncidentWeights) : Prop :=
  naturalCenterSum (e 0) = 0 ∧ naturalIndexConstant (e 1) ∧
    naturalIndexConstant (e 2) ∧ (∀ i, e 3 i = e 4 i)

@[expose] def naturalLaplacianDiagonalA (e : NaturalIncidentWeights) (i : Fin 8) : ℝ :=
  e 0 i + e 1 i + e 2 (i + 7)

@[expose] def naturalLaplacianDiagonalB (e : NaturalIncidentWeights) (i : Fin 8) : ℝ :=
  e 1 i + e 2 i + e 3 i + e 4 (i + 7)

@[expose] def naturalLaplacianCancellation (e : NaturalIncidentWeights) : Prop :=
  naturalIndexConstant (e 0) ∧ naturalIndexConstant (e 1) ∧
    naturalIndexConstant (e 2) ∧ naturalIndexAlternating (e 3) ∧
    (∀ i, e 3 i = e 4 i)

@[expose] def naturalAdjacencyCancellationSpace : Submodule ℝ NaturalIncidentWeights where
  carrier := {e | naturalAdjacencyCancellation e}
  zero_mem' := by
    simp [naturalAdjacencyCancellation, naturalCenterSum, naturalIndexConstant]
  add_mem' := by
    intro a b ha hb
    change naturalAdjacencyCancellation a at ha
    change naturalAdjacencyCancellation b at hb
    change naturalAdjacencyCancellation (a + b)
    obtain ⟨ha0, ha1, ha2, ha3⟩ := ha
    obtain ⟨hb0, hb1, hb2, hb3⟩ := hb
    refine ⟨?_, ?_, ?_, ?_⟩
    · change naturalCenterSum (a 0 + b 0) = 0
      rw [naturalCenterSum_add, ha0, hb0, add_zero]
    · intro i
      change a 1 i + b 1 i = a 1 0 + b 1 0
      rw [ha1 i, hb1 i]
    · intro i
      change a 2 i + b 2 i = a 2 0 + b 2 0
      rw [ha2 i, hb2 i]
    · intro i
      change a 3 i + b 3 i = a 4 i + b 4 i
      rw [ha3 i, hb3 i]
  smul_mem' := by
    intro c a ha
    change naturalAdjacencyCancellation a at ha
    change naturalAdjacencyCancellation (c • a)
    obtain ⟨ha0, ha1, ha2, ha3⟩ := ha
    refine ⟨?_, ?_, ?_, ?_⟩
    · change naturalCenterSum (c • a 0) = 0
      rw [naturalCenterSum_smul, ha0, mul_zero]
    · intro i
      change c * a 1 i = c * a 1 0
      rw [ha1 i]
    · intro i
      change c * a 2 i = c * a 2 0
      rw [ha2 i]
    · intro i
      change c * a 3 i = c * a 4 i
      rw [ha3 i]

@[expose] def naturalLaplacianCancellationSpace : Submodule ℝ NaturalIncidentWeights where
  carrier := {e | naturalLaplacianCancellation e}
  zero_mem' := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i; rfl
    · intro i; rfl
    · intro i; rfl
    · intro i
      change (0 : ℝ) = if i.val % 2 = 0 then 0 else 0
      split_ifs <;> rfl
    · intro i; rfl
  add_mem' := by
    intro a b ha hb
    change naturalLaplacianCancellation a at ha
    change naturalLaplacianCancellation b at hb
    change naturalLaplacianCancellation (a + b)
    obtain ⟨ha0, ha1, ha2, ha3, ha4⟩ := ha
    obtain ⟨hb0, hb1, hb2, hb3, hb4⟩ := hb
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i
      change a 0 i + b 0 i = a 0 0 + b 0 0
      rw [ha0 i, hb0 i]
    · intro i
      change a 1 i + b 1 i = a 1 0 + b 1 0
      rw [ha1 i, hb1 i]
    · intro i
      change a 2 i + b 2 i = a 2 0 + b 2 0
      rw [ha2 i, hb2 i]
    · intro i
      change a 3 i + b 3 i = if i.val % 2 = 0 then a 3 0 + b 3 0 else a 3 1 + b 3 1
      rw [ha3 i, hb3 i]
      split_ifs <;> rfl
    · intro i
      change a 3 i + b 3 i = a 4 i + b 4 i
      rw [ha4 i, hb4 i]
  smul_mem' := by
    intro c a ha
    change naturalLaplacianCancellation a at ha
    change naturalLaplacianCancellation (c • a)
    obtain ⟨ha0, ha1, ha2, ha3, ha4⟩ := ha
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i
      change c * a 0 i = c * a 0 0
      rw [ha0 i]
    · intro i
      change c * a 1 i = c * a 1 0
      rw [ha1 i]
    · intro i
      change c * a 2 i = c * a 2 0
      rw [ha2 i]
    · intro i
      change c * a 3 i = if i.val % 2 = 0 then c * a 3 0 else c * a 3 1
      rw [ha3 i]
      split_ifs <;> rfl
    · intro i
      change c * a 3 i = c * a 4 i
      rw [ha4 i]

theorem naturalIncidentWeights_finrank :
    Module.finrank ℝ NaturalIncidentWeights = 40 := by
  sorry

theorem naturalAdjacencyCancellation_finrank :
    Module.finrank ℝ naturalAdjacencyCancellationSpace = 17 := by
  sorry

theorem naturalLaplacianCancellation_finrank :
    Module.finrank ℝ naturalLaplacianCancellationSpace = 5 := by
  sorry

end

-- Source module: SpectralGeometry.AmmannBeenkerNaturalEdgeTable
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
open scoped Classical
local notation "A" => naturalRemoteFirstRing
local notation "B" => naturalRemoteSecondRing
local notation "X" => naturalRemoteOuterVertex
local notation "O" => (fun t : Lattice => patchTranslateVertex t origin)
@[expose] def naturalReadIncidentWeights (t : Lattice) (q : Vertex → Vertex → ℝ) :
    NaturalIncidentWeights :=
  ![fun i => q (O t) (A t i), fun i => q (A t i) (B t i),
    fun i => q (A t (i+1)) (B t i), fun i => q (X t i) (B t i),
    fun i => q (X t i) (B t (i+1))]

theorem naturalRemoteWeighted_cancellation_iff (v : Vertex)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (k : Vertex → ℝ) (q : Vertex → Vertex → ℝ)
    (hs : ∀ v w, Adjacent v w → q v w = q w v) (h : ℝ) (hh : h ≠ 0)
    (P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (hP : ∀ x w, P x w = k w * x w + h * ∑ z ∈ neighbors w, q w z * x z) :
    ‖naturalLeakageCoupling (naturalRemoteProjection v.val) P‖ = 0 ↔
      naturalIndexConstant (fun i => k (A v.val i)) ∧
      naturalIndexConstant (fun i => k (B v.val i)) ∧
      naturalAdjacencyCancellation (naturalReadIncidentWeights v.val q) := by
  sorry

theorem naturalRemotePureAdjacency_cancellation_iff (v : Vertex)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (q : Vertex → Vertex → ℝ) (hs : ∀ v w, Adjacent v w → q v w = q w v)
    (M : ℝ) (hM : 0 < M) (hq : ∀ v w, Adjacent v w → ‖q v w‖ ≤ M) :
    ‖naturalLeakageCoupling (naturalRemoteProjection v.val)
      (naturalWeightedAdjacency q M hM hq)‖ = 0 ↔
      naturalAdjacencyCancellation (naturalReadIncidentWeights v.val q) := by
  sorry

end

-- Source module: SpectralGeometry.AmmannBeenkerNaturalEdgeRealization
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
open scoped Classical
local notation "A" => naturalRemoteFirstRing
local notation "B" => naturalRemoteSecondRing
local notation "X" => naturalRemoteOuterVertex
local notation "O" => (fun t : Lattice => patchTranslateVertex t origin)
theorem naturalRemotePureLaplacian_cancellation_iff (v : Vertex)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (q : Vertex → Vertex → ℝ) (hs : ∀ v w, Adjacent v w → q v w = q w v)
    (M : ℝ) (hM : 0 < M) (hq : ∀ v w, Adjacent v w → ‖q v w‖ ≤ M) :
    ‖naturalLeakageCoupling (naturalRemoteProjection v.val)
      (naturalWeightedLaplacian q M hM hq)‖ = 0 ↔
      naturalLaplacianCancellation (naturalReadIncidentWeights v.val q) := by
  sorry

@[expose] def naturalIncidentPair (t : Lattice) (p : Fin 5 × Fin 8) : Vertex × Vertex :=
  ![(O t,A t p.2), (A t p.2,B t p.2), (A t (p.2+1),B t p.2),
    (X t p.2,B t p.2), (X t p.2,B t (p.2+1))] p.1

@[expose] def naturalRealizedEdgeWeights (t : Lattice) (e : NaturalIncidentWeights)
    (u w : Vertex) : ℝ :=
  ∑ p : Fin 5 × Fin 8, if (u,w) = naturalIncidentPair t p ∨
    (w,u) = naturalIncidentPair t p then e p.1 p.2 else 0

@[expose] def naturalRealizedEdgeBound (e : NaturalIncidentWeights) : ℝ :=
  1 + ∑ p : Fin 5 × Fin 8, ‖e p.1 p.2‖

theorem naturalRealizedEdgeBound_pos (e : NaturalIncidentWeights) :
    0 < naturalRealizedEdgeBound e := by
  sorry

theorem naturalRealizedEdgeWeights_edge_bound (t : Lattice) (e : NaturalIncidentWeights)
    (u w : Vertex) (_ : Adjacent u w) :
    ‖naturalRealizedEdgeWeights t e u w‖ ≤ naturalRealizedEdgeBound e := by
  sorry

theorem naturalReadIncidentWeights_surjective (t : Lattice)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + t) ↔ Admitted n)
    (e : NaturalIncidentWeights) :
    ∃ (q : Vertex → Vertex → ℝ) (M : ℝ), 0 < M ∧
      (∀ u w, Adjacent u w → q u w = q w u) ∧
      (∀ u w, Adjacent u w → ‖q u w‖ ≤ M) ∧
      (∀ u w, ¬ Adjacent u w → q u w = 0) ∧ naturalReadIncidentWeights t q = e := by
  sorry

theorem naturalRealizedAdjacency_zero_iff (v : Vertex)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (e : NaturalIncidentWeights) :
    ‖naturalLeakageCoupling (naturalRemoteProjection v.val)
      (naturalWeightedAdjacency (naturalRealizedEdgeWeights v.val e)
        (naturalRealizedEdgeBound e) (naturalRealizedEdgeBound_pos e)
        (naturalRealizedEdgeWeights_edge_bound v.val e))‖ = 0 ↔
      e ∈ naturalAdjacencyCancellationSpace := by
  sorry

theorem naturalRealizedLaplacian_zero_iff (v : Vertex)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (e : NaturalIncidentWeights) :
    ‖naturalLeakageCoupling (naturalRemoteProjection v.val)
      (naturalWeightedLaplacian (naturalRealizedEdgeWeights v.val e)
        (naturalRealizedEdgeBound e) (naturalRealizedEdgeBound_pos e)
        (naturalRealizedEdgeWeights_edge_bound v.val e))‖ = 0 ↔
      e ∈ naturalLaplacianCancellationSpace := by
  sorry

end

-- Source module: SpectralGeometry.AmmannBeenkerNaturalJointCoupling
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
open scoped Classical
local notation "A" => naturalRemoteFirstRing
local notation "B" => naturalRemoteSecondRing
local notation "X" => naturalRemoteOuterVertex
local notation "O" => (fun t : Lattice => patchTranslateVertex t origin)
@[expose] def naturalCentered (k : Fin 8 → ℝ) (i : Fin 8) : ℝ :=
  k i - naturalIndexMean k

@[expose] def naturalCenteredD (e : NaturalIncidentWeights) (i : Fin 8) : ℝ :=
  naturalCrossD e i - naturalIndexMean (naturalCrossD e)

@[expose] def naturalCenteredE (e : NaturalIncidentWeights) (i : Fin 8) : ℝ :=
  naturalCrossE e i - naturalIndexMean (naturalCrossD e)

@[expose] def naturalExteriorDifference (e : NaturalIncidentWeights) (i : Fin 8) : ℝ :=
  e 3 i - e 4 i

@[expose] def naturalIndexVariance (k : Fin 8 → ℝ) : ℝ :=
  (∑ i, naturalCentered k i ^ 2) / 8

@[expose] def naturalHoppingBudgetA (e : NaturalIncidentWeights) : ℝ :=
  ((∑ i, naturalCenteredD e i ^ 2) + naturalCenterSum (e 0) ^ 2) / 8

@[expose] def naturalHoppingBudgetB (e : NaturalIncidentWeights) : ℝ :=
  ((∑ i, naturalCenteredE e i ^ 2) + ∑ i, naturalExteriorDifference e i ^ 2) / 8

@[expose] def naturalJointGramU (kA : Fin 8 → ℝ) (e : NaturalIncidentWeights) : ℝ :=
  naturalIndexVariance kA + naturalHoppingBudgetA e

@[expose] def naturalJointGramV (kB : Fin 8 → ℝ) (e : NaturalIncidentWeights) : ℝ :=
  naturalIndexVariance kB + naturalHoppingBudgetB e

@[expose] def naturalJointGramW (h : ℝ) (kA kB : Fin 8 → ℝ)
    (e : NaturalIncidentWeights) : ℝ :=
  h * (∑ i, (naturalCentered kA i * naturalCenteredE e i +
    naturalCenteredD e i * naturalCentered kB i)) / 8

theorem naturalRemoteCombinedAdjacency_coupling_sq (v : Vertex)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (p : Vertex → ℝ) (q : Vertex → Vertex → ℝ)
    (hs : ∀ u w, Adjacent u w → q u w = q w u)
    (N M : ℝ) (hN : 0 < N) (hM : 0 < M)
    (hp : ∀ w, ‖p w‖ ≤ N) (hq : ∀ u w, Adjacent u w → ‖q u w‖ ≤ M) :
    let e := naturalReadIncidentWeights v.val q
    let kA := fun i => p (A v.val i)
    let kB := fun i => p (B v.val i)
    ‖naturalLeakageCoupling (naturalRemoteProjection v.val)
      (naturalOnsiteMultiplier p N hN hp + naturalWeightedAdjacency q M hM hq)‖ ^ 2 =
      naturalGramTop (naturalJointGramU kA e) (naturalJointGramV kB e)
        (naturalJointGramW 1 kA kB e) := by
  sorry

theorem naturalRemoteCombinedLaplacian_coupling_sq (v : Vertex)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (p : Vertex → ℝ) (q : Vertex → Vertex → ℝ)
    (hs : ∀ u w, Adjacent u w → q u w = q w u)
    (N M : ℝ) (hN : 0 < N) (hM : 0 < M)
    (hp : ∀ w, ‖p w‖ ≤ N) (hq : ∀ u w, Adjacent u w → ‖q u w‖ ≤ M) :
    let e := naturalReadIncidentWeights v.val q
    let kA := fun i => p (A v.val i) + naturalLaplacianDiagonalA e i
    let kB := fun i => p (B v.val i) + naturalLaplacianDiagonalB e i
    ‖naturalLeakageCoupling (naturalRemoteProjection v.val)
      (naturalOnsiteMultiplier p N hN hp + naturalWeightedLaplacian q M hM hq)‖ ^ 2 =
      naturalGramTop (naturalJointGramU kA e) (naturalJointGramV kB e)
        (naturalJointGramW (-1) kA kB e) := by
  sorry

theorem naturalRemoteJoint_bounds (v : Vertex)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (k : Vertex → ℝ) (q : Vertex → Vertex → ℝ)
    (hs : ∀ u w, Adjacent u w → q u w = q w u) (h : ℝ) (hh : h ^ 2 = 1)
    (P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (hP : ∀ x w, P x w = k w * x w + h * ∑ z ∈ neighbors w, q w z * x z) :
    let e := naturalReadIncidentWeights v.val q
    let U := naturalJointGramU (fun i => k (A v.val i)) e
    let V := naturalJointGramV (fun i => k (B v.val i)) e
    max U V ≤ ‖naturalLeakageCoupling (naturalRemoteProjection v.val) P‖ ^ 2 ∧
      ‖naturalLeakageCoupling (naturalRemoteProjection v.val) P‖ ^ 2 ≤ U+V := by
  sorry

theorem naturalRemoteJoint_triangle (v : Vertex)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (k : Vertex → ℝ) (N : ℝ) (hN : 0 < N) (hk : ∀ w, ‖k w‖ ≤ N)
    (q : Vertex → Vertex → ℝ) (hs : ∀ u w, Adjacent u w → q u w = q w u)
    (M : ℝ) (hM : 0 < M) (hq : ∀ u w, Adjacent u w → ‖q u w‖ ≤ M)
    (h : ℝ) (hh : h ^ 2 = 1)
    (P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (hP : ∀ x w, P x w = k w * x w + h * ∑ z ∈ neighbors w, q w z * x z) :
    let e := naturalReadIncidentWeights v.val q
    ‖naturalLeakageCoupling (naturalRemoteProjection v.val) P‖ ≤
      max (Real.sqrt (naturalIndexVariance (fun i => k (A v.val i))))
        (Real.sqrt (naturalIndexVariance (fun i => k (B v.val i)))) +
      max (Real.sqrt (naturalHoppingBudgetA e)) (Real.sqrt (naturalHoppingBudgetB e)) := by
  sorry

end

end AmmannBeenker
end
end SpectralGeometry
