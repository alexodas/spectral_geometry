module
public import Mathlib
public section
/-!
# Exact simultaneous preparation of arbitrarily many independent identical entangled pairs without leakage
A concrete finite-range radial law on a fixed infinite Ammann–Beenker graph.
The model definitions are explicit; only theorem proofs are placeholders.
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
@[expose] def naturalRemoteDark (t : Lattice) : TileHilbert Vertex :=
  (1 / 4 : ℝ) • (translatedCompactA t + translatedCompactB t)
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
@[expose] abbrev AmmannBeenkerTwoParticleHilbert := RegisterL2 (Vertex × Vertex)
@[expose] def registerPairHamiltonian {α : Type*} (h : RegisterL2 α →L[ℂ] RegisterL2 α) :
    RegisterL2 (α × α) →L[ℂ] RegisterL2 (α × α) :=
  registerLeft h + registerRight h
end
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
end
-- Source module: SpectralGeometry.AmmannBeenkerTensorRegisterExchange
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
open scoped Classical
@[expose] def naturalRegisterCell (v x : Vertex) : Prop :=
  ∃ q ∈ centralPatch, x.val = q.val + v.val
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
-- Source module: SpectralGeometry.AmmannBeenkerRadialParity
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
open scoped Classical BigOperators InnerProductSpace
@[expose] def radialLiftSum (n : Lattice) : ℤ :=
  n 0 + n 1 + n 2 + n 3
@[expose] def radialParity (n : Lattice) : ℝ :=
  if radialLiftSum n % 2 = 0 then 1 else -1
@[expose] def radialSaturation (x : ℝ) : ℝ := max (-1) (min 1 x)
@[expose] def radialDecoder (t : ℝ) : ℝ :=
  radialSaturation (3 * Real.cos
    (Real.pi * (1 + 2 * alpha) ^ 2 * t / 2 +
      2 * Real.pi * (1 - 2 * alpha) ^ 2))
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
@[expose] def naturalRadialPairHamiltonian (J R : ℝ) :
    AmmannBeenkerTwoParticleHilbert →L[ℂ] AmmannBeenkerTwoParticleHilbert :=
  naturalPairHamiltonian ∅ (fun _ => 0) (fun _ => 0) + radialPairInteraction J R
end
-- Source module: SpectralGeometry.AmmannBeenkerRadialEncodedAction
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
open scoped Classical BigOperators InnerProductSpace
@[expose] def radialRingSign (b : Bool) : ℝ := if b then 1 else -1
@[expose] def radialCellRange (v w : Vertex) : ℝ :=
  ‖position v - position w‖ + 4
@[expose] def radialLogicalWeight (J : ℝ) (v w : Vertex)
    (p : Bool × Bool) : ℝ :=
  J * radialParity v.val * radialParity w.val *
    radialRingSign p.1 * radialRingSign p.2
@[expose] def radialRingEnergy (b : Bool) : ℝ :=
  if b then canonicalPlateauHeight + 1 / 4 else canonicalPlateauHeight + 3 / 16
@[expose] def radialLogicalEnergy (J : ℝ) (v w : Vertex)
    (p : Bool × Bool) : ℝ :=
  radialRingEnergy p.1 + radialRingEnergy p.2 + radialLogicalWeight J v w p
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
@[expose] def radialPulseDuration (J c : ℝ) : ℝ :=
  Real.arcsin c / (2 * J)
end
-- Source module: SpectralGeometry.AmmannBeenkerFiniteRegisterInduction
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
open scoped Classical InnerProductSpace
universe u
@[expose] def RegisterNonemptyCoordinates (α : Type u) : ℕ → Type u
  | 0 => α
  | n + 1 => α × RegisterNonemptyCoordinates α n
@[expose] def registerNonemptyHamiltonian {α : Type u}
    (h : RegisterL2 α →L[ℂ] RegisterL2 α) :
    (n : ℕ) → RegisterL2 (RegisterNonemptyCoordinates α n) →L[ℂ]
      RegisterL2 (RegisterNonemptyCoordinates α n)
  | 0 => h
  | n + 1 => registerLeft h + registerRight (registerNonemptyHamiltonian h n)
@[expose] def registerNonemptyProduct {α : Type u} :
    (n : ℕ) → (Fin (n + 1) → RegisterL2 α) →
      RegisterL2 (RegisterNonemptyCoordinates α n)
  | 0, f => f 0
  | n + 1, f => registerProduct (f 0) (registerNonemptyProduct n (fun j => f j.succ))
end
-- Source module: SpectralGeometry.AmmannBeenkerFiniteRegisterBasis
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
open scoped Classical BigOperators
universe u
@[expose] def registerFiniteBasis {α : Type u} (n : ℕ)
    (e : Fin (n + 1) → Bool → RegisterL2 α) (b : Fin (n + 1) → Bool) :
    RegisterL2 (RegisterNonemptyCoordinates α n) :=
  registerNonemptyProduct n (fun j => e j (b j))
@[expose] def registerFinitePlane {α : Type u} (n : ℕ)
    (e : Fin (n + 1) → Bool → RegisterL2 α) :
    Submodule ℂ (RegisterL2 (RegisterNonemptyCoordinates α n)) :=
  Submodule.span ℂ (Set.range (registerFiniteBasis n e))
end
-- Source module: SpectralGeometry.AmmannBeenkerFiniteRegisterPreparation
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
open scoped Classical BigOperators InnerProductSpace
@[expose] abbrev NaturalFiniteRegisterHilbert (n : ℕ) :=
  RegisterL2 (RegisterNonemptyCoordinates Vertex n)
@[expose] def naturalFiniteRegisterInitial (n : ℕ) (v : Fin (n + 1) → Vertex) :
    NaturalFiniteRegisterHilbert n :=
  registerNonemptyProduct n (fun j => registerRealEmbed (naturalRemoteDark (v j).val))
end
-- Source module: SpectralGeometry.AmmannBeenkerFiniteRegisterOccupation
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
open scoped Classical BigOperators
universe u
@[expose] def registerCoordinates {α : Type u} :
    (n : ℕ) → RegisterNonemptyCoordinates α n → Fin (n + 1) → α
  | 0, x => fun _ => x
  | n + 1, x => Fin.cases x.1 (registerCoordinates n x.2)
@[expose] def registerCoordinatesOf {α : Type u} :
    (n : ℕ) → (Fin (n + 1) → α) → RegisterNonemptyCoordinates α n
  | 0, x => x 0
  | n + 1, x => (x 0, registerCoordinatesOf n (fun j => x j.succ))
theorem registerCoordinates_leftInverse {α : Type u} (n : ℕ)
    (x : RegisterNonemptyCoordinates α n) :
    registerCoordinatesOf n (registerCoordinates n x) = x := by
  sorry
theorem registerCoordinates_rightInverse {α : Type u} (n : ℕ)
    (x : Fin (n + 1) → α) :
    registerCoordinates n (registerCoordinatesOf n x) = x := by
  sorry
end
-- Source module: SpectralGeometry.AmmannBeenkerFiniteRegisterPermutations
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
open scoped Classical BigOperators
universe u
@[expose] def registerPermutationEquiv (α : Type u) (n : ℕ)
    (σ : Equiv.Perm (Fin (n + 1))) :
    Equiv.Perm (RegisterNonemptyCoordinates α n) where
  toFun x := registerCoordinatesOf n (fun j => registerCoordinates n x (σ j))
  invFun x := registerCoordinatesOf n (fun j => registerCoordinates n x (σ.symm j))
  left_inv x := by
    change registerCoordinatesOf n (fun j => registerCoordinates n
      (registerCoordinatesOf n (fun k => registerCoordinates n x (σ k))) (σ.symm j)) = x
    rw [registerCoordinates_rightInverse]
    simp only [Equiv.apply_symm_apply, registerCoordinates_leftInverse]
  right_inv x := by
    change registerCoordinatesOf n (fun j => registerCoordinates n
      (registerCoordinatesOf n (fun k => registerCoordinates n x (σ.symm k))) (σ j)) = x
    rw [registerCoordinates_rightInverse]
    simp only [Equiv.symm_apply_apply, registerCoordinates_leftInverse]
theorem registerRelabel_mem {α β : Type*} (e : α ≃ β) (f : RegisterL2 β) :
    Memℓp (fun x => f (e x)) 2 := by
  sorry
@[expose] def registerRelabel {α β : Type*} (e : α ≃ β) (f : RegisterL2 β) :
    RegisterL2 α :=
  ⟨fun x => f (e x),registerRelabel_mem e f⟩
theorem registerRelabel_add {α β : Type*} (e : α ≃ β) (f g : RegisterL2 β) :
    registerRelabel e (f + g) = registerRelabel e f + registerRelabel e g := by
  sorry
theorem registerRelabel_smul {α β : Type*} (e : α ≃ β) (c : ℂ) (f : RegisterL2 β) :
    registerRelabel e (c • f) = c • registerRelabel e f := by
  sorry
@[expose] def registerRelabelLinear {α β : Type*} (e : α ≃ β) :
    RegisterL2 β →ₗ[ℂ] RegisterL2 α where
  toFun := registerRelabel e
  map_add' := registerRelabel_add e
  map_smul' := registerRelabel_smul e
theorem registerRelabelLinear_bound {α β : Type*} (e : α ≃ β) (f : RegisterL2 β) :
    ‖registerRelabelLinear e f‖ ≤ 1 * ‖f‖ := by
  sorry
@[expose] def registerRelabelCLM {α β : Type*} (e : α ≃ β) :
    RegisterL2 β →L[ℂ] RegisterL2 α :=
  (registerRelabelLinear e).mkContinuous 1 (registerRelabelLinear_bound e)
@[expose] def registerPermutation {α : Type u} (n : ℕ)
    (σ : Equiv.Perm (Fin (n + 1))) :
    RegisterL2 (RegisterNonemptyCoordinates α n) →L[ℂ]
      RegisterL2 (RegisterNonemptyCoordinates α n) :=
  registerRelabelCLM (registerPermutationEquiv α n σ)
end
-- Source module: SpectralGeometry.AmmannBeenkerFiniteRegisterExchange
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
open scoped Classical BigOperators InnerProductSpace
@[expose] def registerFiniteCharacter (fermionic : Bool) (n : ℕ)
    (σ : Equiv.Perm (Fin (n + 1))) : ℂ :=
  if fermionic then ((Equiv.Perm.sign σ : ℤˣ) : ℤ) else 1
@[expose] def registerFiniteExchangeScale (n : ℕ) : ℝ :=
  1 / Real.sqrt (Fintype.card (Equiv.Perm (Fin (n + 1))) : ℝ)
@[expose] def registerFiniteExchange (fermionic : Bool) (n : ℕ) :
    NaturalFiniteRegisterHilbert n →L[ℂ] NaturalFiniteRegisterHilbert n :=
  (registerFiniteExchangeScale n : ℂ) •
    ∑ σ : Equiv.Perm (Fin (n + 1)),
      registerFiniteCharacter fermionic n σ • registerPermutation n σ
theorem registerFiniteExchange_eigen (fermionic : Bool) (n : ℕ)
    (τ : Equiv.Perm (Fin (n + 1))) (f : NaturalFiniteRegisterHilbert n) :
    registerPermutation n τ (registerFiniteExchange fermionic n f) =
      registerFiniteCharacter fermionic n τ • registerFiniteExchange fermionic n f := by
  sorry
@[expose] def naturalFiniteExchangeBasis (fermionic : Bool) (n : ℕ)
    (v : Fin (n + 1) → Vertex) (b : Fin (n + 1) → Bool) : NaturalFiniteRegisterHilbert n :=
  registerFiniteExchange fermionic n (registerFiniteBasis n (fun j => naturalRegisterRing (v j)) b)
@[expose] def naturalFiniteExchangePlane (fermionic : Bool) (n : ℕ)
    (v : Fin (n + 1) → Vertex) : Submodule ℂ (NaturalFiniteRegisterHilbert n) :=
  Submodule.span ℂ (Set.range (naturalFiniteExchangeBasis fermionic n v))
end
-- Source module: SpectralGeometry.AmmannBeenkerParallelPairGeometry
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
open scoped Classical BigOperators InnerProductSpace
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
theorem parallelFinitePattern_separated (F : Finset Lattice)
    (R D : ℝ) (hD : 0 ≤ D) (N : ℕ) :
    ∃ S : Finset Vertex, S.card = N ∧
      (∀ t ∈ S, ∀ n ∈ F,
        (Admitted (n + t.val) ↔ Admitted n) ∧ R < ‖physical (n + t.val)‖) ∧
      (∀ t ∈ S, ∀ u ∈ S, t ≠ u →
        ∀ n ∈ F, ∀ m ∈ F,
          D < ‖physical (n + t.val) - physical (m + u.val)‖) := by
  sorry
structure ParallelPairFamily (s : Bool → Vertex) (D : ℝ) (N : ℕ) where
  center : Fin N → Bool → Vertex
  translation : Fin N → Vertex
  shift : ∀ i k, (center i k).val = (s k).val + (translation i).val
  injective : Function.Injective (fun p : Fin N × Bool => center p.1 p.2)
  remote : ∀ i k, 4 < ‖position (center i k)‖
  recurrence : ∀ i k n, n ∈ centralRecurrenceLifts →
    (Admitted (n + (center i k).val) ↔ Admitted n)
  disjoint : ∀ i j k l, (i,k) ≠ (j,l) →
    ∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
      n + (center i k).val ≠ m + (center j l).val
  crossDistance : ∀ i j, i ≠ j → ∀ k l,
    ∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
      D < ‖physical (n + (center i k).val) -
        physical (m + (center j l).val)‖
theorem parallelPairFamily_crossWeight_zero {s : Bool → Vertex} {N : ℕ}
    (R : ℝ) (f : ParallelPairFamily s (Real.sqrt (R ^ 2 + 1)) N)
    (J : ℝ) (i j : Fin N) (hij : i ≠ j) (k l : Bool) (x y : Vertex)
    (hx : naturalRegisterCell (f.center i k) x)
    (hy : naturalRegisterCell (f.center j l) y) :
    radialPairWeight J R (x,y) = 0 := by
  sorry
theorem naturalParallelPairFamily_exists :
    ∃ s : Bool → Vertex, Function.Injective s ∧
      (∀ k, 4 < ‖position (s k)‖ ∧
        ∀ n ∈ centralRecurrenceLifts, Admitted (n + (s k).val) ↔ Admitted n) ∧
      (∀ k l, k ≠ l → ∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
        n + (s k).val ≠ m + (s l).val) ∧
      ∀ N : ℕ, Nonempty (ParallelPairFamily s
        (Real.sqrt (radialCellRange (s false) (s true) ^ 2 + 1)) N) := by
  sorry
@[expose] def parallelRadialTerm {ι : Type*} [DecidableEq ι]
    (J R : ℝ) (x : ι → Vertex) (i j : ι) : ℝ :=
  if i = j then 0 else radialPairWeight J R (x i,x j)
@[expose] def parallelRadialWeight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J R : ℝ) (x : ι → Vertex) : ℝ :=
  (∑ i, ∑ j, parallelRadialTerm J R x i j) / 2
theorem parallelRadialWeight_relabel {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (J R : ℝ) (x : κ → Vertex) :
    parallelRadialWeight J R (fun i => x (e i)) = parallelRadialWeight J R x := by
  sorry
@[expose] def parallelRegisterWeight (n : ℕ) (J R : ℝ)
    (x : RegisterNonemptyCoordinates Vertex n) : ℝ :=
  parallelRadialWeight J R (registerCoordinates n x)
theorem parallelRegisterWeight_bound (n : ℕ) (J R : ℝ)
    (x : RegisterNonemptyCoordinates Vertex n) :
    |parallelRegisterWeight n J R x| ≤ ((n : ℝ) + 1) ^ 2 * |J| / 2 := by
  sorry
@[expose] def parallelRegisterInteraction (n : ℕ) (J R : ℝ) :
    NaturalFiniteRegisterHilbert n →L[ℂ] NaturalFiniteRegisterHilbert n :=
  registerDiagonal (parallelRegisterWeight n J R)
    (((n : ℝ) + 1) ^ 2 * |J| / 2) (by positivity)
    (parallelRegisterWeight_bound n J R)
@[expose] def naturalParallelRadialHamiltonian (n : ℕ) (J R : ℝ) :
    NaturalFiniteRegisterHilbert n →L[ℂ] NaturalFiniteRegisterHilbert n :=
  registerNonemptyHamiltonian (naturalComplexFamilyHamiltonian ∅ (fun _ => 0) (fun _ => 0)) n +
    parallelRegisterInteraction n J R
theorem parallelPairFamily_weight_on_support {s : Bool → Vertex} {N : ℕ}
    (f : ParallelPairFamily s
      (Real.sqrt (radialCellRange (s false) (s true) ^ 2 + 1)) N)
    (J : ℝ) (b : Fin N → Bool → Bool) (x : Fin N × Bool → Vertex)
    (hx : ∀ i k, naturalRegisterRing (f.center i k) (b i k) (x (i,k)) ≠ 0) :
    parallelRadialWeight J (radialCellRange (s false) (s true)) x =
      ∑ i, radialLogicalWeight J (s false) (s true) (b i false,b i true) := by
  sorry
@[expose] def parallelPairCenters {s : Bool → Vertex} {D : ℝ} {N n : ℕ}
    (f : ParallelPairFamily s D N) (e : Fin (n + 1) ≃ Fin N × Bool)
    (j : Fin (n + 1)) : Vertex :=
  f.center (e j).1 (e j).2
@[expose] def parallelPairBits {N n : ℕ}
    (e : Fin (n + 1) ≃ Fin N × Bool) (b : Fin (n + 1) → Bool)
    (i : Fin N) : Bool × Bool :=
  (b (e.symm (i,false)), b (e.symm (i,true)))
@[expose] def parallelPairTotalEnergy {N n : ℕ}
    (s : Bool → Vertex) (e : Fin (n + 1) ≃ Fin N × Bool)
    (J : ℝ) (b : Fin (n + 1) → Bool) : ℝ :=
  ∑ i, radialLogicalEnergy J (s false) (s true) (parallelPairBits e b i)
theorem naturalParallelRadialHamiltonian_basis {s : Bool → Vertex} {N n : ℕ}
    (f : ParallelPairFamily s
      (Real.sqrt (radialCellRange (s false) (s true) ^ 2 + 1)) N)
    (e : Fin (n + 1) ≃ Fin N × Bool) (J : ℝ) (b : Fin (n + 1) → Bool) :
    naturalParallelRadialHamiltonian n J (radialCellRange (s false) (s true))
      (registerFiniteBasis n (fun j => naturalRegisterRing (parallelPairCenters f e j)) b) =
      (parallelPairTotalEnergy s e J b : ℂ) •
        registerFiniteBasis n (fun j => naturalRegisterRing (parallelPairCenters f e j)) b := by
  sorry
theorem naturalParallelRadialPropagator_factorizedPhase {s : Bool → Vertex} {N n : ℕ}
    (f : ParallelPairFamily s
      (Real.sqrt (radialCellRange (s false) (s true) ^ 2 + 1)) N)
    (e : Fin (n + 1) ≃ Fin N × Bool) (J t : ℝ) (b : Fin (n + 1) → Bool) :
    registerPropagator (naturalParallelRadialHamiltonian n J (radialCellRange (s false) (s true))) t
      (registerFiniteBasis n (fun j => naturalRegisterRing (parallelPairCenters f e j)) b) =
      (∏ i, radialEnergyPhase (radialLogicalEnergy J (s false) (s true)
        (parallelPairBits e b i)) t) •
        registerFiniteBasis n (fun j => naturalRegisterRing (parallelPairCenters f e j)) b := by
  sorry
@[expose] def naturalParallelRadialPath {s : Bool → Vertex} {N n : ℕ}
    (f : ParallelPairFamily s
      (Real.sqrt (radialCellRange (s false) (s true) ^ 2 + 1)) N)
    (e : Fin (n + 1) ≃ Fin N × Bool) (J t : ℝ) : NaturalFiniteRegisterHilbert n :=
  registerPropagator (naturalParallelRadialHamiltonian n J (radialCellRange (s false) (s true))) t
    (naturalFiniteRegisterInitial n (parallelPairCenters f e))
@[expose] def naturalParallelExchangePath {s : Bool → Vertex} {N n : ℕ}
    (f : ParallelPairFamily s
      (Real.sqrt (radialCellRange (s false) (s true) ^ 2 + 1)) N)
    (e : Fin (n + 1) ≃ Fin N × Bool) (fermionic : Bool) (J t : ℝ) :
    NaturalFiniteRegisterHilbert n :=
  registerPropagator (naturalParallelRadialHamiltonian n J (radialCellRange (s false) (s true))) t
    (registerFiniteExchange fermionic n (naturalFiniteRegisterInitial n (parallelPairCenters f e)))
structure ParallelPairPreparationCertificate {s : Bool → Vertex} {N n : ℕ}
    (f : ParallelPairFamily s
      (Real.sqrt (radialCellRange (s false) (s true) ^ 2 + 1)) N)
    (e : Fin (n + 1) ≃ Fin N × Bool) (J : ℝ) : Prop where
  wordBijection : Function.Bijective (parallelPairBits e)
  selfAdjoint : IsSelfAdjoint
    (naturalParallelRadialHamiltonian n J (radialCellRange (s false) (s true)))
  expansion : ∀ t : ℝ, naturalParallelRadialPath f e J t =
    ∑ b : Fin (n + 1) → Bool,
      (∏ i, radialEncodedCoefficient J (s false) (s true) t (parallelPairBits e b i)) •
        registerFiniteBasis n (fun j => naturalRegisterRing (parallelPairCenters f e j)) b
  reducing : ∀ g : NaturalFiniteRegisterHilbert n,
    (g ∈ registerFinitePlane n (fun j => naturalRegisterRing (parallelPairCenters f e j)) →
      naturalParallelRadialHamiltonian n J (radialCellRange (s false) (s true)) g ∈
        registerFinitePlane n (fun j => naturalRegisterRing (parallelPairCenters f e j))) ∧
    (g ∈ (registerFinitePlane n (fun j => naturalRegisterRing (parallelPairCenters f e j)))ᗮ →
      naturalParallelRadialHamiltonian n J (radialCellRange (s false) (s true)) g ∈
        (registerFinitePlane n (fun j => naturalRegisterRing (parallelPairCenters f e j)))ᗮ)
  ordered : ∀ t : ℝ,
    ‖naturalParallelRadialPath f e J t‖ = 1 ∧
    naturalParallelRadialPath f e J t ∈
      registerFinitePlane n (fun j => naturalRegisterRing (parallelPairCenters f e j)) ∧
    (∀ b : Fin (n + 1) → Bool,
      inner ℂ (registerFiniteBasis n (fun j => naturalRegisterRing (parallelPairCenters f e j)) b)
        (naturalParallelRadialPath f e J t) =
        ∏ i, radialEncodedCoefficient J (s false) (s true) t (parallelPairBits e b i)) ∧
    (∀ x : RegisterNonemptyCoordinates Vertex n, naturalParallelRadialPath f e J t x ≠ 0 →
      ∀ j, ∃! k, naturalRegisterCell (parallelPairCenters f e j) (registerCoordinates n x k))
  exchange : ∀ (fermionic : Bool) (t : ℝ),
    naturalParallelExchangePath f e fermionic J t =
      registerFiniteExchange fermionic n (naturalParallelRadialPath f e J t) ∧
    ‖naturalParallelExchangePath f e fermionic J t‖ = 1 ∧
    naturalParallelExchangePath f e fermionic J t ∈
      naturalFiniteExchangePlane fermionic n (parallelPairCenters f e) ∧
    (∀ b : Fin (n + 1) → Bool,
      inner ℂ (naturalFiniteExchangeBasis fermionic n (parallelPairCenters f e) b)
        (naturalParallelExchangePath f e fermionic J t) =
        ∏ i, radialEncodedCoefficient J (s false) (s true) t (parallelPairBits e b i)) ∧
    (∀ x : RegisterNonemptyCoordinates Vertex n, naturalParallelExchangePath f e fermionic J t x ≠ 0 →
      ∀ j, ∃! k, naturalRegisterCell (parallelPairCenters f e j) (registerCoordinates n x k))
  isolatedAmplitude : ∀ (t : ℝ) (i : Fin N) (p : Bool × Bool),
    inner ℂ (naturalPairBasis (f.center i false) (f.center i true) p)
      (radialOrderedPath J (f.center i false) (f.center i true) t) =
      radialEncodedCoefficient J (s false) (s true) t p
  target : ∀ c : ℝ, 0 ≤ c → c ≤ 1 →
    0 ≤ radialPulseDuration J c ∧
    radialPulseDuration J c ≤ Real.pi / (4 * J) ∧
    radialLogicalConcurrence
      (radialEncodedCoefficient J (s false) (s true) (radialPulseDuration J c)) = c ∧
    (∀ i : Fin N,
      radialOrderedConcurrence (f.center i false) (f.center i true)
        (radialOrderedPath J (f.center i false) (f.center i true) (radialPulseDuration J c)) = c)
theorem naturalParallelPairs_exact_preparation :
    ∃ s : Bool → Vertex, Function.Injective s ∧
      (∀ k, 4 < ‖position (s k)‖ ∧
        ∀ m ∈ centralRecurrenceLifts, Admitted (m + (s k).val) ↔ Admitted m) ∧
      (∀ k l, k ≠ l → ∀ a ∈ centralRecurrenceLifts, ∀ b ∈ centralRecurrenceLifts,
        a + (s k).val ≠ b + (s l).val) ∧
      ∀ N : ℕ, 0 < N →
        ∃ n : ℕ, n + 1 = 2 * N ∧
        ∃ f : ParallelPairFamily s
          (Real.sqrt (radialCellRange (s false) (s true) ^ 2 + 1)) N,
        ∃ e : Fin (n + 1) ≃ Fin N × Bool,
        ∀ J : ℝ, 0 < J → ParallelPairPreparationCertificate f e J := by
  sorry
end
end AmmannBeenker
end
end SpectralGeometry
