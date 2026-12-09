module
public import Mathlib
public section
set_option maxHeartbeats 2000000
/-!
# B13 independent research Challenge
Concrete graph, radial interaction, finite-duration local controls, chronological paths, and all-to-all gate statements. Theorem proofs are intentionally left as placeholders for Comparator. This is not a registry submission.
-/
namespace SpectralGeometry
noncomputable section
@[expose] abbrev TileHilbert (Tile : Type*) : Type _ := lp (fun _ : Tile => ℝ) 2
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
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
variable {Tile : Type*} [DecidableEq Tile]
@[expose] noncomputable def infiniteLocalMatchingLaplacian (D : ℕ)
    (σ : Fin D → Tile ≃ Tile) (w : Fin D → ℝ) :
    TileHilbert Tile →L[ℝ] TileHilbert Tile :=
  ∑ i : Fin D, w i • infiniteMatchingLaplacian (σ i)
end
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
variable {Tile : Type*} [DecidableEq Tile]
@[expose] def finiteSectorProjection (F : Finset Tile) :
    TileHilbert Tile →L[ℝ] TileHilbert Tile :=
  infiniteOnsiteDiagonalContraction (fun t => if t ∈ F then 1 else 0)
    (fun t => by split_ifs <;> norm_num)
end
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
variable {Tile : Type*} [DecidableEq Tile]
@[expose] noncomputable def infiniteEdgeVector (a b : Tile) : TileHilbert Tile :=
  lp.single (2 : ENNReal) a (1 : ℝ) -
    lp.single (2 : ENNReal) b (1 : ℝ)
end
namespace AmmannBeenker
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
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
@[expose] def potential (v : Vertex) : ℝ := 1 + ‖position v‖ ^ 2
end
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
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
@[expose] def ringInteraction (t : ℝ) : TileHilbert Vertex →L[ℝ] TileHilbert Vertex :=
  interaction + t • finiteSectorProjection (neighbors origin)
@[expose] def crossingParameter : ℝ := 17 / 16 + 2 * alpha
end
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
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
@[expose] def canonicalPlateauHamiltonian : TileHilbert Vertex →L[ℝ] TileHilbert Vertex :=
  plateauHamiltonian canonicalPlateauHeight
    (le_trans (by norm_num : (1 : ℝ) ≤ 5) canonicalPlateauHeight_ge_five)
end
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
open scoped Classical
@[expose] def latticeVertex (n : Lattice) (hn : Admitted n) : Vertex := ⟨n, hn⟩
end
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
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
@[expose] def coordinatedPhase (t : ℝ) : ℂ :=
  Complex.exp ((t : ℂ) * Complex.I)
end

run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
@[expose] def coordinatedEigenCoeff (E : ℝ) (z : ℂ) (τ : ℝ) : ℂ :=
  coordinatedPhase (-E * τ) * z
end

run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
end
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
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
open scoped Classical
@[expose] def naturalStateReal (t : Lattice) (w : ℂ × ℂ) : TileHilbert Vertex :=
  w.1.re • naturalRemoteDark t + w.2.re • naturalRemoteBright t
@[expose] def naturalStateImag (t : Lattice) (w : ℂ × ℂ) : TileHilbert Vertex :=
  w.1.im • naturalRemoteDark t + w.2.im • naturalRemoteBright t
end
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
end
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
open scoped Classical
@[expose] def naturalLeakageExchange (a b : TileHilbert Vertex) (ε : ℝ) :
    TileHilbert Vertex →L[ℝ] TileHilbert Vertex :=
  ε • (InnerProductSpace.rankOne ℝ b a + InnerProductSpace.rankOne ℝ a b)

@[expose] def naturalExchangeUnitA (v : Vertex) : TileHilbert Vertex :=
  (1 / Real.sqrt 8 : ℝ) • translatedCompactA v.val
end
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
open scoped Classical
@[expose] def naturalRemoteUnitB (v : Vertex) : TileHilbert Vertex :=
  (1 / Real.sqrt 8 : ℝ) • translatedCompactB v.val
end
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
end
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
open scoped Classical
@[expose] def naturalRegisterCell (v x : Vertex) : Prop :=
  ∃ q ∈ centralPatch, x.val = q.val + v.val
end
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
@[expose] def registerThreePulse {α : Type*}
    (h₁ h₂ h₃ : RegisterL2 α →L[ℂ] RegisterL2 α)
    (f : RegisterL2 α) (t : ℝ) : RegisterL2 α :=
  if t ≤ 1 then registerPropagator h₁ t f
  else if t ≤ 2 then registerPropagator h₂ (t - 1) (registerPropagator h₁ 1 f)
  else registerPropagator h₃ (t - 2)
    (registerPropagator h₂ 1 (registerPropagator h₁ 1 f))
end
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
open scoped Classical
@[expose] def naturalRegisterState (v : Vertex) (z : ℂ × ℂ) : RegisterL2 Vertex :=
  registerJoin (naturalStateReal v.val z) (naturalStateImag v.val z)
end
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
theorem registerNonemptyHamiltonian_bound {α : Type u}
    (h : RegisterL2 α →L[ℂ] RegisterL2 α) (n : ℕ) :
    ‖registerNonemptyHamiltonian h n‖ ≤ ((n : ℝ) + 1) * ‖h‖ := by
  sorry
theorem registerNonemptyHamiltonian_selfAdjoint {α : Type u}
    (h : RegisterL2 α →L[ℂ] RegisterL2 α) (hh : IsSelfAdjoint h) (n : ℕ) :
    IsSelfAdjoint (registerNonemptyHamiltonian h n) := by
  sorry
@[expose] def registerNonemptyProduct {α : Type u} :
    (n : ℕ) → (Fin (n + 1) → RegisterL2 α) →
      RegisterL2 (RegisterNonemptyCoordinates α n)
  | 0, f => f 0
  | n + 1, f => registerProduct (f 0) (registerNonemptyProduct n (fun j => f j.succ))
end
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
open scoped Classical BigOperators
universe u
theorem registerNonemptyProduct_inner {α : Type u} (n : ℕ)
    (f g : Fin (n + 1) → RegisterL2 α) :
    inner ℂ (registerNonemptyProduct n f) (registerNonemptyProduct n g) =
      ∏ j, inner ℂ (f j) (g j) := by
  sorry
@[expose] def registerFiniteBasis {α : Type u} (n : ℕ)
    (e : Fin (n + 1) → Bool → RegisterL2 α) (b : Fin (n + 1) → Bool) :
    RegisterL2 (RegisterNonemptyCoordinates α n) :=
  registerNonemptyProduct n (fun j => e j (b j))
@[expose] def registerFinitePlane {α : Type u} (n : ℕ)
    (e : Fin (n + 1) → Bool → RegisterL2 α) :
    Submodule ℂ (RegisterL2 (RegisterNonemptyCoordinates α n)) :=
  Submodule.span ℂ (Set.range (registerFiniteBasis n e))
theorem naturalFiniteRegisterPlane_dimension (n : ℕ)
    (v : Fin (n + 1) → Vertex)
    (hv : ∀ j, ∀ m ∈ centralRecurrenceLifts, Admitted (m + (v j).val) ↔ Admitted m) :
    Module.finrank ℂ (registerFinitePlane n (fun j => naturalRegisterRing (v j))) =
      2 ^ (n + 1) := by
  sorry
end
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
open scoped Classical BigOperators InnerProductSpace
@[expose] abbrev NaturalFiniteRegisterHilbert (n : ℕ) :=
  RegisterL2 (RegisterNonemptyCoordinates Vertex n)
@[expose] def naturalFiniteRegisterInitial (n : ℕ) (v : Fin (n + 1) → Vertex) :
    NaturalFiniteRegisterHilbert n :=
  registerNonemptyProduct n (fun j => registerRealEmbed (naturalRemoteDark (v j).val))
@[expose] def naturalFiniteRegisterProtocol (n : ℕ) (S : Finset Vertex)
    (p θ q : Vertex → ℝ) (f : NaturalFiniteRegisterHilbert n) (t : ℝ) :
    NaturalFiniteRegisterHilbert n :=
  registerThreePulse
    (registerNonemptyHamiltonian (naturalComplexFamilyHamiltonian S (fun _ => 1 / 16) p) n)
    (registerNonemptyHamiltonian
      (naturalComplexFamilyHamiltonian S (fun u => 1 / 16 + -2 * θ u) (fun _ => 0)) n)
    (registerNonemptyHamiltonian (naturalComplexFamilyHamiltonian S (fun _ => 1 / 16) q) n)
    f t
end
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
theorem registerNonemptyProduct_apply {α : Type u} (n : ℕ)
    (f : Fin (n + 1) → RegisterL2 α) (x : RegisterNonemptyCoordinates α n) :
    registerNonemptyProduct n f x = ∏ j, f j (registerCoordinates n x j) := by
  sorry
end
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
theorem registerRelabel_apply {α β : Type*} (e : α ≃ β)
    (f : RegisterL2 β) (x : α) : registerRelabel e f x = f (e x) := by
  sorry
theorem registerRelabel_norm {α β : Type*} (e : α ≃ β) (f : RegisterL2 β) :
    ‖registerRelabel e f‖ = ‖f‖ := by
  sorry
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
theorem naturalFiniteExchange_inner (fermionic : Bool) (n : ℕ) (S : Finset Vertex)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts,
        m + v.val ≠ k + w.val)
    (v : Fin (n + 1) → Vertex) (hv : ∀ j, v j ∈ S)
    (hinj : Function.Injective v) (f g : NaturalFiniteRegisterHilbert n)
    (hf : f ∈ registerFinitePlane n (fun j => naturalRegisterRing (v j)))
    (hg : g ∈ registerFinitePlane n (fun j => naturalRegisterRing (v j))) :
    inner ℂ (registerFiniteExchange fermionic n f) (registerFiniteExchange fermionic n g) =
      inner ℂ f g := by
  sorry
@[expose] def naturalFiniteExchangeBasis (fermionic : Bool) (n : ℕ)
    (v : Fin (n + 1) → Vertex) (b : Fin (n + 1) → Bool) : NaturalFiniteRegisterHilbert n :=
  registerFiniteExchange fermionic n (registerFiniteBasis n (fun j => naturalRegisterRing (v j)) b)
@[expose] def naturalFiniteExchangePlane (fermionic : Bool) (n : ℕ)
    (v : Fin (n + 1) → Vertex) : Submodule ℂ (NaturalFiniteRegisterHilbert n) :=
  Submodule.span ℂ (Set.range (naturalFiniteExchangeBasis fermionic n v))
theorem naturalFiniteExchangePlane_dimension (fermionic : Bool) (n : ℕ) (S : Finset Vertex)
    (hp : ∀ w ∈ S, ∀ m ∈ centralRecurrenceLifts, Admitted (m + w.val) ↔ Admitted m)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts,
        m + v.val ≠ k + w.val)
    (v : Fin (n + 1) → Vertex) (hv : ∀ j, v j ∈ S)
    (hinj : Function.Injective v) :
    Module.finrank ℂ (naturalFiniteExchangePlane fermionic n v) = 2 ^ (n + 1) := by
  sorry
end
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
open scoped Classical BigOperators InnerProductSpace
@[expose] def Adjacent (v w : Vertex) : Prop :=
  ∃ i : Fin 4, w.val = v.val + basis i ∨ w.val = v.val - basis i

@[expose] def naturalPulseEnergy : ℝ := canonicalPlateauHeight + 1 / 4

@[expose] def coordinatedApplyPair (M : Matrix (Fin 2) (Fin 2) ℂ)
    (a b : ℂ) : ℂ × ℂ :=
  (M 0 0 * a + M 0 1 * b, M 1 0 * a + M 1 1 * b)

@[expose] def naturalXAxisMatrix (δ τ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let p := coordinatedPhase (-(naturalPulseEnergy + δ) * τ)
  let q := coordinatedPhase (-naturalPulseEnergy * τ)
  !![(p + q) / 2, (p - q) / 2; (p - q) / 2, (p + q) / 2]

@[expose] def naturalZAxisMatrix (η τ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![coordinatedPhase (-naturalPulseEnergy * τ), 0;
     0, coordinatedPhase (-(naturalPulseEnergy + 2 * η) * τ)]

@[expose] def naturalFreeMatrix (s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  naturalXAxisMatrix (-1 / 16) s

theorem naturalFreeMatrix_unitary (s : ℝ) :
    (naturalFreeMatrix s).conjTranspose * naturalFreeMatrix s = 1 := by
  sorry
end
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
open scoped Classical BigOperators InnerProductSpace
@[expose] def naturalSelectedControl (target : Vertex) (a : ℝ) (v : Vertex) : ℝ :=
  if v = target then a else 0

@[expose] def naturalSelectedFirst (S : Finset Vertex) (target : Vertex) (p : ℝ) :=
  naturalComplexFamilyHamiltonian S (naturalSelectedControl target (1 / 16))
    (naturalSelectedControl target p)

@[expose] def naturalSelectedSecond (S : Finset Vertex) (target : Vertex) (θ : ℝ) :=
  naturalComplexFamilyHamiltonian S (naturalSelectedControl target (1 / 16 + -2 * θ))
    (fun _ => 0)

@[expose] def naturalSelectedThird (S : Finset Vertex) (target : Vertex) (q : ℝ) :=
  naturalComplexFamilyHamiltonian S (naturalSelectedControl target (1 / 16))
    (naturalSelectedControl target q)

@[expose] def naturalSelectedRegisterProtocol (n : ℕ) (S : Finset Vertex)
    (target : Vertex) (p θ q : ℝ) (f : NaturalFiniteRegisterHilbert n) (t : ℝ) :
    NaturalFiniteRegisterHilbert n :=
  registerThreePulse
    (registerNonemptyHamiltonian (naturalSelectedFirst S target p) n)
    (registerNonemptyHamiltonian (naturalSelectedSecond S target θ) n)
    (registerNonemptyHamiltonian (naturalSelectedThird S target q) n) f t

@[expose] def naturalRingCoefficients (b : Bool) : ℂ × ℂ :=
  let r : ℂ := ((Real.sqrt 8 / 4 : ℝ) : ℂ)
  (r, if b then -r else r)

@[expose] def naturalFreeRegisterPropagator (n : ℕ) (S : Finset Vertex) (t : ℝ) :
    NaturalFiniteRegisterHilbert n →L[ℂ] NaturalFiniteRegisterHilbert n :=
  registerPropagator
    (registerNonemptyHamiltonian
      (naturalComplexFamilyHamiltonian S (fun _ => 0) (fun _ => 0)) n) t

@[expose] def naturalSelectedGateFactor (target v : Vertex)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (w : ℂ × ℂ) : RegisterL2 Vertex :=
  naturalRegisterState v (coordinatedApplyPair
    (if v = target then U else 1) w.1 w.2)

@[expose] def naturalSelectedGateVector (n : ℕ) (v : Fin (n + 1) → Vertex)
    (target : Vertex) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (c : (Fin (n + 1) → Bool) → ℂ) : NaturalFiniteRegisterHilbert n :=
  ∑ b, c b • registerNonemptyProduct n (fun k =>
    naturalSelectedGateFactor target (v k) U (naturalRingCoefficients (b k)))

theorem naturalSelectedGateFactor_spectator (target v : Vertex)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (w : ℂ × ℂ) (hne : v ≠ target) :
    naturalSelectedGateFactor target v U w = naturalRegisterState v w := by
  sorry

theorem naturalSelectedGateVector_mem (n : ℕ) (v : Fin (n + 1) → Vertex)
    (target : Vertex) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (c : (Fin (n + 1) → Bool) → ℂ) :
    naturalSelectedGateVector n v target U c ∈
      registerFinitePlane n (fun j => naturalRegisterRing (v j)) := by
  sorry
end
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
open scoped Classical BigOperators InnerProductSpace
theorem naturalSelectedRegister_allStatistics_gate_bounded (n : ℕ) (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ m ∈ centralRecurrenceLifts, Admitted (m + v.val) ↔ Admitted m)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts,
        m + v.val ≠ k + w.val)
    (v : Fin (n + 1) → Vertex) (hv : ∀ j, v j ∈ S)
    (hinj : Function.Injective v) (j : Fin (n + 1))
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hu : U.conjTranspose * U = 1) :
    ∃ p θ q : ℝ, ∃ z : ℂ, |p| ≤ Real.pi ∧ |q| ≤ Real.pi ∧ 0 ≤ θ ∧ θ ≤ Real.pi / 2 ∧ ‖z‖ = 1 ∧
      (∀ c : (Fin (n + 1) → Bool) → ℂ,
        naturalSelectedRegisterProtocol n S (v j) p θ q
          (∑ b, c b • registerFiniteBasis n (fun k => naturalRegisterRing (v k)) b) 3 =
        z • naturalFreeRegisterPropagator n S 3
          (naturalSelectedGateVector n v (v j) U c)) ∧
      (∀ f : NaturalFiniteRegisterHilbert n,
        f ∈ registerFinitePlane n (fun k => naturalRegisterRing (v k)) →
        ∀ t : ℝ, naturalSelectedRegisterProtocol n S (v j) p θ q f t ∈
          registerFinitePlane n (fun k => naturalRegisterRing (v k)) ∧
          ‖naturalSelectedRegisterProtocol n S (v j) p θ q f t‖ = ‖f‖) ∧
      (∀ fermionic : Bool, ∀ c : (Fin (n + 1) → Bool) → ℂ,
        naturalSelectedRegisterProtocol n S (v j) p θ q
          (registerFiniteExchange fermionic n
            (∑ b, c b • registerFiniteBasis n (fun k => naturalRegisterRing (v k)) b)) 3 =
        z • naturalFreeRegisterPropagator n S 3
          (registerFiniteExchange fermionic n (naturalSelectedGateVector n v (v j) U c))) ∧
      (∀ fermionic : Bool, ∀ f : NaturalFiniteRegisterHilbert n,
        f ∈ naturalFiniteExchangePlane fermionic n v →
        ∀ t : ℝ, naturalSelectedRegisterProtocol n S (v j) p θ q f t ∈
          naturalFiniteExchangePlane fermionic n v ∧
          ‖naturalSelectedRegisterProtocol n S (v j) p θ q f t‖ = ‖f‖) := by
  sorry

theorem naturalSelectedExchangeProtocol_occupation (fermionic : Bool) (n : ℕ)
    (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ m ∈ centralRecurrenceLifts, Admitted (m + v.val) ↔ Admitted m)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts,
        m + v.val ≠ k + w.val)
    (v : Fin (n + 1) → Vertex) (hv : ∀ j, v j ∈ S)
    (hinj : Function.Injective v) (target : Vertex) (p θ q : ℝ)
    (f : NaturalFiniteRegisterHilbert n)
    (hf : f ∈ naturalFiniteExchangePlane fermionic n v) (t : ℝ)
    (x : RegisterNonemptyCoordinates Vertex n)
    (hx : naturalSelectedRegisterProtocol n S target p θ q f t x ≠ 0) :
    ∀ j, ∃! k, naturalRegisterCell (v j) (registerCoordinates n x k) := by
  sorry

theorem naturalSelectedRegisterProtocol_occupation (n : ℕ) (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ m ∈ centralRecurrenceLifts, Admitted (m + v.val) ↔ Admitted m)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts,
        m + v.val ≠ k + w.val)
    (v : Fin (n + 1) → Vertex) (hv : ∀ j, v j ∈ S)
    (hinj : Function.Injective v) (target : Vertex) (p θ q : ℝ)
    (f : NaturalFiniteRegisterHilbert n)
    (hf : f ∈ registerFinitePlane n (fun j => naturalRegisterRing (v j))) (t : ℝ)
    (x : RegisterNonemptyCoordinates Vertex n)
    (hx : naturalSelectedRegisterProtocol n S target p θ q f t x ≠ 0) :
    ∀ j, ∃! k, naturalRegisterCell (v j) (registerCoordinates n x k) := by
  sorry

theorem naturalSelectedFamily_single (S : Finset Vertex) (target : Vertex)
    (ht : target ∈ S) (δ η : ℝ) :
    naturalFamilyHamiltonian S (naturalSelectedControl target δ)
      (naturalSelectedControl target η) =
      canonicalPlateauHamiltonian + naturalRemotePerturbation target.val δ η := by
  sorry

theorem naturalSelectedSupport_bound (target : Vertex)
    (hrec : ∀ m ∈ centralRecurrenceLifts, Admitted (m + target.val) ↔ Admitted m) :
    (Finset.univ.image (naturalRemoteFirstRing target.val)).card ≤ 8 ∧
      (∀ i : Fin 8, Adjacent (naturalRemoteFirstRing target.val i)
        (naturalRemoteSecondRing target.val i)) := by
  sorry

theorem naturalSelectedPulse_resource_bounds (target : Vertex)
    (hrec : ∀ m ∈ centralRecurrenceLifts, Admitted (m + target.val) ↔ Admitted m)
    (p θ q : ℝ) (hp : |p| ≤ Real.pi) (hq : |q| ≤ Real.pi)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ Real.pi / 2) :
    |1 / 16 + -2 * θ| ≤ 1 / 16 + Real.pi ∧
      ‖naturalRemotePerturbation target.val (1 / 16) p‖ ≤ 1 / 16 + 2 * Real.pi ∧
      ‖naturalRemotePerturbation target.val (1 / 16 + -2 * θ) 0‖ ≤ 1 / 16 + 2 * Real.pi ∧
      ‖naturalRemotePerturbation target.val (1 / 16) q‖ ≤ 1 / 16 + 2 * Real.pi := by
  sorry
end
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
open scoped Classical BigOperators InnerProductSpace Topology
open Filter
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

end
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

end
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
open scoped Classical BigOperators InnerProductSpace
@[expose] def radialEnergyPhase (E t : ℝ) : ℂ :=
  NormedSpace.exp ((t : ℂ) * (-Complex.I) * (E : ℂ))

end
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
open scoped Classical BigOperators InnerProductSpace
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
end
run_elab Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})
section
open scoped Classical BigOperators InnerProductSpace Topology
open Filter
theorem naturalFiniteRegister_certified_exists (n : ℕ) (R D : ℝ) (hD : 0 ≤ D) :
    ∃ (S : Finset Vertex) (v : Fin (n + 1) → Vertex),
      S.card = n + 1 ∧ Function.Injective v ∧ (∀ j, v j ∈ S) ∧
      (∀ w ∈ S, R < ‖position w‖ ∧ 4 < ‖position w‖ ∧
        ∀ m ∈ centralRecurrenceLifts, Admitted (m + w.val) ↔ Admitted m) ∧
      (∀ w ∈ S, ∀ u ∈ S, w ≠ u →
        D < dist (position w) (position u) ∧
        ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts, m + w.val ≠ k + u.val) := by
  sorry

@[expose] def finiteRegisterRadialRange (n : ℕ) (v : Fin (n + 1) → Vertex) : ℝ :=
  (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).sup'
    Finset.univ_nonempty (fun p => radialCellRange (v p.1) (v p.2))

theorem finiteRegisterRadialRange_ge (n : ℕ) (v : Fin (n + 1) → Vertex)
    (i j : Fin (n + 1)) :
    radialCellRange (v i) (v j) ≤ finiteRegisterRadialRange n v := by
  sorry

@[expose] def finiteRegisterLogicalRadialWeight (n : ℕ) (J : ℝ)
    (v : Fin (n + 1) → Vertex) (b : Fin (n + 1) → Bool) : ℝ :=
  (∑ i, ∑ j, if i = j then 0 else
    radialLogicalWeight J (v i) (v j) (b i,b j)) / 2

theorem finiteRegisterRadialWeight_on_support (n : ℕ) (J R : ℝ)
    (v : Fin (n + 1) → Vertex)
    (hv : ∀ i, ∀ m ∈ centralRecurrenceLifts,
      Admitted (m + (v i).val) ↔ Admitted m)
    (hR : ∀ i j, radialCellRange (v i) (v j) ≤ R)
    (b : Fin (n + 1) → Bool) (x : Fin (n + 1) → Vertex)
    (hx : ∀ i, naturalRegisterRing (v i) (b i) (x i) ≠ 0) :
    parallelRadialWeight J R x = finiteRegisterLogicalRadialWeight n J v b := by
  sorry

theorem finiteRegisterRadialInteraction_basis (n : ℕ) (J R : ℝ)
    (v : Fin (n + 1) → Vertex)
    (hv : ∀ i, ∀ m ∈ centralRecurrenceLifts,
      Admitted (m + (v i).val) ↔ Admitted m)
    (hR : ∀ i j, radialCellRange (v i) (v j) ≤ R)
    (b : Fin (n + 1) → Bool) :
    parallelRegisterInteraction n J R
      (registerFiniteBasis n (fun j => naturalRegisterRing (v j)) b) =
      (finiteRegisterLogicalRadialWeight n J v b : ℂ) •
        registerFiniteBasis n (fun j => naturalRegisterRing (v j)) b := by
  sorry

@[expose] def finiteRegisterRadialEnergy (n : ℕ) (J : ℝ)
    (v : Fin (n + 1) → Vertex) (b : Fin (n + 1) → Bool) : ℝ :=
  (∑ j, radialRingEnergy (b j)) + finiteRegisterLogicalRadialWeight n J v b

theorem naturalFiniteRadialHamiltonian_basis (n : ℕ) (J : ℝ)
    (v : Fin (n + 1) → Vertex) (hr : ∀ i, 4 < ‖position (v i)‖)
    (hv : ∀ i, ∀ m ∈ centralRecurrenceLifts,
      Admitted (m + (v i).val) ↔ Admitted m)
    (b : Fin (n + 1) → Bool) :
    naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)
      (registerFiniteBasis n (fun j => naturalRegisterRing (v j)) b) =
      (finiteRegisterRadialEnergy n J v b : ℂ) •
        registerFiniteBasis n (fun j => naturalRegisterRing (v j)) b := by
  sorry

@[expose] def finiteRegisterEchoFlip (n : ℕ) (a : Fin (n + 1))
    (w : Fin (n + 1) → Bool) : Fin (n + 1) → Bool :=
  fun i => if i = a then !(w i) else w i

@[expose] def finiteRegisterEchoSign (n : ℕ) (a i : Fin (n + 1)) : ℝ :=
  if i = a then -1 else 1

@[expose] def finiteRegisterEchoCoefficient (n : ℕ)
    (a b i j : Fin (n + 1)) (τ Q : ℝ) : ℝ :=
  τ + (Q - τ) * (finiteRegisterEchoSign n a i * finiteRegisterEchoSign n a j) +
    τ * ((finiteRegisterEchoSign n b i * finiteRegisterEchoSign n b j) *
      (finiteRegisterEchoSign n a i * finiteRegisterEchoSign n a j)) +
    (Q - τ) * (finiteRegisterEchoSign n b i * finiteRegisterEchoSign n b j)

theorem finiteRegisterEcho_energy (n : ℕ) (J τ Q : ℝ)
    (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1)) (hab : a ≠ b)
    (w : Fin (n + 1) → Bool) :
    τ * finiteRegisterLogicalRadialWeight n J v w +
      (Q - τ) * finiteRegisterLogicalRadialWeight n J v
        (finiteRegisterEchoFlip n a w) +
      τ * finiteRegisterLogicalRadialWeight n J v
        (finiteRegisterEchoFlip n b (finiteRegisterEchoFlip n a w)) +
      (Q - τ) * finiteRegisterLogicalRadialWeight n J v
        (finiteRegisterEchoFlip n b w) =
    (∑ i, ∑ j, if i = j then 0 else
      (if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then 4 * τ - 2 * Q
        else if i ≠ a ∧ i ≠ b ∧ j ≠ a ∧ j ≠ b then 2 * Q else 0) *
          radialLogicalWeight J (v i) (v j) (w i, w j)) / 2 := by
  sorry

@[expose] def finiteRegisterEchoResidual (n : ℕ)
    (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (w : Fin (n + 1) → Bool) (i j : Fin (n + 1)) : ℝ :=
  if i = j then 0 else
    if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then
      -radialLogicalWeight 1 (v i) (v j) (w i,w j)
    else if i ≠ a ∧ i ≠ b ∧ j ≠ a ∧ j ≠ b then
      radialLogicalWeight 1 (v i) (v j) (w i,w j)
    else 0

@[expose] def finiteRegisterEchoAccumulatedEnergy (n : ℕ) (J τ Q : ℝ)
    (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (w : Fin (n + 1) → Bool) : ℝ :=
  τ * finiteRegisterLogicalRadialWeight n J v w +
    (Q - τ) * finiteRegisterLogicalRadialWeight n J v
      (finiteRegisterEchoFlip n a w) +
    τ * finiteRegisterLogicalRadialWeight n J v
      (finiteRegisterEchoFlip n b (finiteRegisterEchoFlip n a w)) +
    (Q - τ) * finiteRegisterLogicalRadialWeight n J v
      (finiteRegisterEchoFlip n b w)

@[expose] def finiteRegisterEchoScalar (n : ℕ)
    (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1)) : ℂ :=
  radialEnergyPhase (Real.pi *
    ((∑ i, ∑ j, finiteRegisterEchoResidual n v a b (fun _ => false) i j) / 2)) 1

theorem finiteRegisterEcho_selectivePhase (n : ℕ) (J τ : ℝ) (hJ : J ≠ 0)
    (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1)) (hab : a ≠ b)
    (w : Fin (n + 1) → Bool) :
    radialEnergyPhase
      (finiteRegisterEchoAccumulatedEnergy n J τ (Real.pi / (2 * J)) v a b w) 1 =
      finiteRegisterEchoScalar n v a b *
        radialEnergyPhase (4 * τ * radialLogicalWeight J (v a) (v b) (w a,w b)) 1 := by
  sorry

theorem finiteRegisterEcho_arbitraryAngle (n : ℕ) (J φ : ℝ) (hJ : 0 < J)
    (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1)) (hab : a ≠ b) :
    ∃ (τ : ℝ) (z : ℂ), 0 ≤ τ ∧ τ < Real.pi / (4 * J) ∧
      0 ≤ Real.pi / (2 * J) - τ ∧
      τ + (Real.pi / (2 * J) - τ) + τ + (Real.pi / (2 * J) - τ) =
        Real.pi / J ∧ ‖z‖ = 1 ∧
      ∀ w : Fin (n + 1) → Bool,
        radialEnergyPhase
          (finiteRegisterEchoAccumulatedEnergy n J τ (Real.pi / (2 * J)) v a b w) 1 =
          z * radialEnergyPhase (φ * radialRingSign (w a) * radialRingSign (w b)) 1 := by
  sorry

theorem naturalFiniteRadialHamiltonian_orthogonal_invariant (n : ℕ) (J : ℝ)
    (v : Fin (n + 1) → Vertex) (hr : ∀ i, 4 < ‖position (v i)‖)
    (hv : ∀ i, ∀ m ∈ centralRecurrenceLifts,
      Admitted (m + (v i).val) ↔ Admitted m)
    (g : NaturalFiniteRegisterHilbert n)
    (hg : g ∈ (registerFinitePlane n (fun j => naturalRegisterRing (v j)))ᗮ) :
    naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v) g ∈
      (registerFinitePlane n (fun j => naturalRegisterRing (v j)))ᗮ := by
  sorry

theorem naturalFiniteRadialPropagator_relative (n : ℕ) (J t : ℝ)
    (v : Fin (n + 1) → Vertex) (hr : ∀ i, 4 < ‖position (v i)‖)
    (hv : ∀ i, ∀ m ∈ centralRecurrenceLifts,
      Admitted (m + (v i).val) ↔ Admitted m)
    (c : (Fin (n + 1) → Bool) → ℂ) :
    registerPropagator (naturalParallelRadialHamiltonian n J
      (finiteRegisterRadialRange n v)) t
      (∑ w, c w • registerFiniteBasis n (fun j => naturalRegisterRing (v j)) w) =
    naturalFreeRegisterPropagator n ∅ t
      (∑ w, (c w * radialEnergyPhase (finiteRegisterLogicalRadialWeight n J v w) t) •
        registerFiniteBasis n (fun j => naturalRegisterRing (v j)) w) := by
  sorry

@[expose] def finiteRegisterEchoFlipMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, -1]

@[expose] def finiteRegisterEchoClockMatrix (s : ℝ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  naturalFreeMatrix s * U * (naturalFreeMatrix s).conjTranspose

theorem finiteRegisterEchoClockMatrix_unitary (s : ℝ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hu : U.conjTranspose * U = 1) :
    (finiteRegisterEchoClockMatrix s U).conjTranspose *
      finiteRegisterEchoClockMatrix s U = 1 := by
  sorry

theorem finiteRegisterEchoClockMatrix_intertwine (s : ℝ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) :
    finiteRegisterEchoClockMatrix s U * naturalFreeMatrix s =
      naturalFreeMatrix s * U := by
  sorry

theorem naturalFiniteEchoClockFlip_block (n : ℕ) (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ m ∈ centralRecurrenceLifts, Admitted (m + v.val) ↔ Admitted m)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts,
        m + v.val ≠ k + w.val)
    (v : Fin (n + 1) → Vertex) (hv : ∀ j, v j ∈ S)
    (hinj : Function.Injective v) (a : Fin (n + 1)) (s : ℝ) :
    ∃ p θ q : ℝ, ∃ z : ℂ, |p| ≤ Real.pi ∧ |q| ≤ Real.pi ∧
      0 ≤ θ ∧ θ ≤ Real.pi / 2 ∧ ‖z‖ = 1 ∧
      (∀ c : (Fin (n + 1) → Bool) → ℂ,
        naturalSelectedRegisterProtocol n S (v a) p θ q
          (naturalFreeRegisterPropagator n S s
            (∑ w, c w • registerFiniteBasis n (fun k => naturalRegisterRing (v k)) w)) 3 =
        z • naturalFreeRegisterPropagator n S (s + 3)
          (∑ w, c w • registerFiniteBasis n (fun k => naturalRegisterRing (v k))
            (finiteRegisterEchoFlip n a w))) ∧
      (∀ fermionic : Bool, ∀ c : (Fin (n + 1) → Bool) → ℂ,
        naturalSelectedRegisterProtocol n S (v a) p θ q
          (registerFiniteExchange fermionic n
            (naturalFreeRegisterPropagator n S s
              (∑ w, c w • registerFiniteBasis n (fun k => naturalRegisterRing (v k)) w))) 3 =
        z • registerFiniteExchange fermionic n
          (naturalFreeRegisterPropagator n S (s + 3)
            (∑ w, c w • registerFiniteBasis n (fun k => naturalRegisterRing (v k))
              (finiteRegisterEchoFlip n a w)))) ∧
      (∀ f : NaturalFiniteRegisterHilbert n,
        f ∈ registerFinitePlane n (fun k => naturalRegisterRing (v k)) →
        ∀ t : ℝ, naturalSelectedRegisterProtocol n S (v a) p θ q f t ∈
          registerFinitePlane n (fun k => naturalRegisterRing (v k)) ∧
          ‖naturalSelectedRegisterProtocol n S (v a) p θ q f t‖ = ‖f‖) ∧
      (∀ fermionic : Bool, ∀ f : NaturalFiniteRegisterHilbert n,
        f ∈ naturalFiniteExchangePlane fermionic n v →
        ∀ t : ℝ, naturalSelectedRegisterProtocol n S (v a) p θ q f t ∈
          naturalFiniteExchangePlane fermionic n v ∧
          ‖naturalSelectedRegisterProtocol n S (v a) p θ q f t‖ = ‖f‖) := by
  sorry

@[expose] def finiteRegisterEchoLocalEndpoint (n : ℕ) (S : Finset Vertex)
    (target : Vertex) (p θ q : ℝ) :
    NaturalFiniteRegisterHilbert n →L[ℂ] NaturalFiniteRegisterHilbert n :=
  (registerPropagator (registerNonemptyHamiltonian (naturalSelectedThird S target q) n) 1).comp
    ((registerPropagator (registerNonemptyHamiltonian (naturalSelectedSecond S target θ) n) 1).comp
      (registerPropagator (registerNonemptyHamiltonian (naturalSelectedFirst S target p) n) 1))

@[expose] def finiteRegisterEchoWord (n : ℕ) (S : Finset Vertex)
    (v : Fin (n + 1) → Vertex) (s : ℝ) (w : Fin (n + 1) → Bool) :
    NaturalFiniteRegisterHilbert n :=
  naturalFreeRegisterPropagator n S s
    (registerFiniteBasis n (fun k => naturalRegisterRing (v k)) w)

structure FiniteRegisterEchoLocalBlock (n : ℕ) (S : Finset Vertex)
    (v : Fin (n + 1) → Vertex) (a : Fin (n + 1)) (s : ℝ) where
  p : ℝ
  θ : ℝ
  q : ℝ
  z : ℂ
  pBound : |p| ≤ Real.pi
  qBound : |q| ≤ Real.pi
  thetaNonneg : 0 ≤ θ
  thetaBound : θ ≤ Real.pi / 2
  phaseNorm : ‖z‖ = 1
  endpoint : ∀ w : Fin (n + 1) → Bool,
    finiteRegisterEchoLocalEndpoint n S (v a) p θ q
      (finiteRegisterEchoWord n S v s w) =
    z • finiteRegisterEchoWord n S v (s + 3) (finiteRegisterEchoFlip n a w)
  orderedMemNorm : ∀ f : NaturalFiniteRegisterHilbert n,
    f ∈ registerFinitePlane n (fun k => naturalRegisterRing (v k)) →
    ∀ t : ℝ, naturalSelectedRegisterProtocol n S (v a) p θ q f t ∈
      registerFinitePlane n (fun k => naturalRegisterRing (v k)) ∧
      ‖naturalSelectedRegisterProtocol n S (v a) p θ q f t‖ = ‖f‖
  exchangeMemNorm : ∀ fermionic : Bool, ∀ f : NaturalFiniteRegisterHilbert n,
    f ∈ naturalFiniteExchangePlane fermionic n v →
    ∀ t : ℝ, naturalSelectedRegisterProtocol n S (v a) p θ q f t ∈
      naturalFiniteExchangePlane fermionic n v ∧
      ‖naturalSelectedRegisterProtocol n S (v a) p θ q f t‖ = ‖f‖

@[expose] def finiteRegisterEchoSequence (n : ℕ) (S : Finset Vertex)
    (J τ Q : ℝ) (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (A₁ : FiniteRegisterEchoLocalBlock n S v a τ)
    (A₂ : FiniteRegisterEchoLocalBlock n S v b (τ + 3 + (Q - τ)))
    (A₃ : FiniteRegisterEchoLocalBlock n S v a (τ + 3 + (Q - τ) + 3 + τ))
    (A₄ : FiniteRegisterEchoLocalBlock n S v b (τ + 3 + (Q - τ) + 3 + τ + 3 + (Q - τ))) :
    NaturalFiniteRegisterHilbert n →L[ℂ] NaturalFiniteRegisterHilbert n :=
  let R := registerPropagator (naturalParallelRadialHamiltonian n J
    (finiteRegisterRadialRange n v))
  let L₁ := finiteRegisterEchoLocalEndpoint n S (v a) A₁.p A₁.θ A₁.q
  let L₂ := finiteRegisterEchoLocalEndpoint n S (v b) A₂.p A₂.θ A₂.q
  let L₃ := finiteRegisterEchoLocalEndpoint n S (v a) A₃.p A₃.θ A₃.q
  let L₄ := finiteRegisterEchoLocalEndpoint n S (v b) A₄.p A₄.θ A₄.q
  L₄.comp ((R (Q - τ)).comp (L₃.comp ((R τ).comp
    (L₂.comp ((R (Q - τ)).comp (L₁.comp (R τ)))))))

@[expose] def finiteRegisterEchoZZVector (n : ℕ) (v : Fin (n + 1) → Vertex)
    (a b : Fin (n + 1)) (φ : ℝ) (c : (Fin (n + 1) → Bool) → ℂ) :
    NaturalFiniteRegisterHilbert n :=
  ∑ w, (c w * radialEnergyPhase (φ * radialRingSign (w a) * radialRingSign (w b)) 1) •
    registerFiniteBasis n (fun k => naturalRegisterRing (v k)) w

structure FiniteRegisterEchoProgram (n : ℕ) (S : Finset Vertex)
    (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1)) (Q : ℝ) where
  τ : ℝ
  tauNonneg : 0 ≤ τ
  complementNonneg : 0 ≤ Q - τ
  A₁ : FiniteRegisterEchoLocalBlock n S v a τ
  A₂ : FiniteRegisterEchoLocalBlock n S v b (τ + 3 + (Q - τ))
  A₃ : FiniteRegisterEchoLocalBlock n S v a (τ + 3 + (Q - τ) + 3 + τ)
  A₄ : FiniteRegisterEchoLocalBlock n S v b (τ + 3 + (Q - τ) + 3 + τ + 3 + (Q - τ))

@[expose] def finiteRegisterEchoProgramEndpoint (n : ℕ) (S : Finset Vertex)
    (J Q : ℝ) (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (P : FiniteRegisterEchoProgram n S v a b Q) :
    NaturalFiniteRegisterHilbert n →L[ℂ] NaturalFiniteRegisterHilbert n :=
  finiteRegisterEchoSequence n S J P.τ Q v a b P.A₁ P.A₂ P.A₃ P.A₄

theorem naturalFiniteEcho_programmableEndpoint (n : ℕ) (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ m ∈ centralRecurrenceLifts, Admitted (m + v.val) ↔ Admitted m)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts,
        m + v.val ≠ k + w.val)
    (v : Fin (n + 1) → Vertex) (hv : ∀ j, v j ∈ S)
    (hinj : Function.Injective v) (a b : Fin (n + 1)) (hab : a ≠ b)
    (J φ : ℝ) (hJ : 0 < J) :
    ∃ (P : FiniteRegisterEchoProgram n S v a b (Real.pi / (2 * J))) (z : ℂ),
      P.τ < Real.pi / (4 * J) ∧
      P.τ + (Real.pi / (2 * J) - P.τ) + P.τ + (Real.pi / (2 * J) - P.τ) =
        Real.pi / J ∧ ‖z‖ = 1 ∧
      (∀ c : (Fin (n + 1) → Bool) → ℂ,
        finiteRegisterEchoProgramEndpoint n S J (Real.pi / (2 * J)) v a b P
          (∑ w, c w • registerFiniteBasis n (fun k => naturalRegisterRing (v k)) w) =
        z • naturalFreeRegisterPropagator n S (12 + Real.pi / J)
          (finiteRegisterEchoZZVector n v a b φ c)) ∧
      (∀ fermionic : Bool, ∀ c : (Fin (n + 1) → Bool) → ℂ,
        finiteRegisterEchoProgramEndpoint n S J (Real.pi / (2 * J)) v a b P
          (registerFiniteExchange fermionic n
            (∑ w, c w • registerFiniteBasis n (fun k => naturalRegisterRing (v k)) w)) =
        z • naturalFreeRegisterPropagator n S (12 + Real.pi / J)
          (registerFiniteExchange fermionic n (finiteRegisterEchoZZVector n v a b φ c))) := by
  sorry

@[expose] def finiteRegisterEchoProgramPath (n : ℕ) (S : Finset Vertex)
    (J Q : ℝ) (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (P : FiniteRegisterEchoProgram n S v a b Q)
    (g : NaturalFiniteRegisterHilbert n) (t : ℝ) : NaturalFiniteRegisterHilbert n :=
  let R := registerPropagator (naturalParallelRadialHamiltonian n J
    (finiteRegisterRadialRange n v))
  let L₁ := naturalSelectedRegisterProtocol n S (v a) P.A₁.p P.A₁.θ P.A₁.q
  let L₂ := naturalSelectedRegisterProtocol n S (v b) P.A₂.p P.A₂.θ P.A₂.q
  let L₃ := naturalSelectedRegisterProtocol n S (v a) P.A₃.p P.A₃.θ P.A₃.q
  let L₄ := naturalSelectedRegisterProtocol n S (v b) P.A₄.p P.A₄.θ P.A₄.q
  let s₁ := P.τ
  let s₂ := s₁ + 3
  let s₃ := s₂ + (Q - P.τ)
  let s₄ := s₃ + 3
  let s₅ := s₄ + P.τ
  let s₆ := s₅ + 3
  let s₇ := s₆ + (Q - P.τ)
  let g₁ := R P.τ g
  let g₂ := L₁ g₁ 3
  let g₃ := R (Q - P.τ) g₂
  let g₄ := L₂ g₃ 3
  let g₅ := R P.τ g₄
  let g₆ := L₃ g₅ 3
  let g₇ := R (Q - P.τ) g₆
  if t ≤ s₁ then R t g
  else if t ≤ s₂ then L₁ g₁ (t - s₁)
  else if t ≤ s₃ then R (t - s₂) g₂
  else if t ≤ s₄ then L₂ g₃ (t - s₃)
  else if t ≤ s₅ then R (t - s₄) g₄
  else if t ≤ s₆ then L₃ g₅ (t - s₅)
  else if t ≤ s₇ then R (t - s₆) g₆
  else L₄ g₇ (t - s₇)

@[expose] def finiteRegisterEchoLocalHamiltonian (n : ℕ) (S : Finset Vertex)
    (target : Vertex) (p θ q u : ℝ) :
    NaturalFiniteRegisterHilbert n →L[ℂ] NaturalFiniteRegisterHilbert n :=
  if u ≤ 1 then registerNonemptyHamiltonian (naturalSelectedFirst S target p) n
  else if u ≤ 2 then registerNonemptyHamiltonian (naturalSelectedSecond S target θ) n
  else registerNonemptyHamiltonian (naturalSelectedThird S target q) n

@[expose] def finiteRegisterEchoProgramHamiltonian (n : ℕ) (S : Finset Vertex) (J Q : ℝ)
    (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (P : FiniteRegisterEchoProgram n S v a b Q) (t : ℝ) :
    NaturalFiniteRegisterHilbert n →L[ℂ] NaturalFiniteRegisterHilbert n :=
  if t ≤ P.τ then (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v))
  else if t ≤ P.τ + 3 then finiteRegisterEchoLocalHamiltonian n S (v a) P.A₁.p P.A₁.θ P.A₁.q (t - (P.τ))
  else if t ≤ P.τ + 3 + (Q - P.τ) then (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v))
  else if t ≤ P.τ + 3 + (Q - P.τ) + 3 then finiteRegisterEchoLocalHamiltonian n S (v b) P.A₂.p P.A₂.θ P.A₂.q (t - (P.τ + 3 + (Q - P.τ)))
  else if t ≤ P.τ + 3 + (Q - P.τ) + 3 + P.τ then (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v))
  else if t ≤ P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3 then finiteRegisterEchoLocalHamiltonian n S (v a) P.A₃.p P.A₃.θ P.A₃.q (t - (P.τ + 3 + (Q - P.τ) + 3 + P.τ))
  else if t ≤ P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3 + (Q - P.τ) then (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v))
  else finiteRegisterEchoLocalHamiltonian n S (v b) P.A₄.p P.A₄.θ P.A₄.q (t - (P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3 + (Q - P.τ)))

@[expose] def finiteRegisterEchoProgramSwitches (n : ℕ) (S : Finset Vertex) (J Q : ℝ)
    (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (P : FiniteRegisterEchoProgram n S v a b Q) : List ℝ :=
  [P.τ,
    P.τ + 3,
    P.τ + 3 + (Q - P.τ),
    P.τ + 3 + (Q - P.τ) + 3,
    P.τ + 3 + (Q - P.τ) + 3 + P.τ,
    P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3,
    P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3 + (Q - P.τ),
    P.τ + 1,
    P.τ + 2,
    P.τ + 3 + (Q - P.τ) + 1,
    P.τ + 3 + (Q - P.τ) + 2,
    P.τ + 3 + (Q - P.τ) + 3 + P.τ + 1,
    P.τ + 3 + (Q - P.τ) + 3 + P.τ + 2,
    P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3 + (Q - P.τ) + 1,
    P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3 + (Q - P.τ) + 2]

@[expose] def finiteRegisterEchoSpectatorWord (n : ℕ) (a b : Fin (n + 1)) :=
  {k : Fin (n + 1) // k ≠ a ∧ k ≠ b} → Bool

@[expose] def finiteRegisterEchoJoinWord (n : ℕ) (a b : Fin (n + 1))
    (p : Bool × Bool) (u : finiteRegisterEchoSpectatorWord n a b) :
    Fin (n + 1) → Bool :=
  fun k => if ha : k = a then p.1 else if hb : k = b then p.2
    else u ⟨k,ha,hb⟩

@[expose] def finiteRegisterEchoSpectatorDensity (n : ℕ) (a b : Fin (n + 1))
    (c : (Fin (n + 1) → Bool) → ℂ) :
    Matrix (finiteRegisterEchoSpectatorWord n a b)
      (finiteRegisterEchoSpectatorWord n a b) ℂ :=
  fun u v => ∑ p : Bool × Bool,
    c (finiteRegisterEchoJoinWord n a b p u) *
      star (c (finiteRegisterEchoJoinWord n a b p v))

@[expose] def finiteRegisterEchoZZCoefficients (n : ℕ) (a b : Fin (n + 1))
    (φ : ℝ) (z : ℂ) (c : (Fin (n + 1) → Bool) → ℂ) :
    (Fin (n + 1) → Bool) → ℂ :=
  fun w => z * (c w * radialEnergyPhase
    (φ * radialRingSign (w a) * radialRingSign (w b)) 1)

theorem finiteRegisterEchoZZ_spectatorDensity (n : ℕ) (a b : Fin (n + 1))
    (hab : a ≠ b) (φ : ℝ) (z : ℂ) (hz : ‖z‖ = 1)
    (c : (Fin (n + 1) → Bool) → ℂ) :
    finiteRegisterEchoSpectatorDensity n a b
      (finiteRegisterEchoZZCoefficients n a b φ z c) =
    finiteRegisterEchoSpectatorDensity n a b c := by
  sorry

theorem finiteRegisterEchoZZ_spectatorDensity_mixture {ι : Type*} [Fintype ι]
    (n : ℕ) (a b : Fin (n + 1)) (hab : a ≠ b) (φ : ℝ)
    (z : ℂ) (hz : ‖z‖ = 1) (r : ι → ℂ)
    (c : ι → (Fin (n + 1) → Bool) → ℂ) :
    (∑ j, r j • finiteRegisterEchoSpectatorDensity n a b
      (finiteRegisterEchoZZCoefficients n a b φ z (c j))) =
    ∑ j, r j • finiteRegisterEchoSpectatorDensity n a b (c j) := by
  sorry

theorem naturalFiniteEcho_programmableSpectatorEndpoint (n : ℕ) (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ m ∈ centralRecurrenceLifts, Admitted (m + v.val) ↔ Admitted m)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts,
        m + v.val ≠ k + w.val)
    (v : Fin (n + 1) → Vertex) (hv : ∀ j, v j ∈ S)
    (hinj : Function.Injective v) (a b : Fin (n + 1)) (hab : a ≠ b)
    (J φ : ℝ) (hJ : 0 < J) :
    ∃ (P : FiniteRegisterEchoProgram n S v a b (Real.pi / (2 * J))) (z : ℂ),
      P.τ < Real.pi / (4 * J) ∧
      P.τ + (Real.pi / (2 * J) - P.τ) + P.τ + (Real.pi / (2 * J) - P.τ) =
        Real.pi / J ∧ ‖z‖ = 1 ∧
      (∀ c : (Fin (n + 1) → Bool) → ℂ,
        finiteRegisterEchoProgramEndpoint n S J (Real.pi / (2 * J)) v a b P
          (∑ w, c w • registerFiniteBasis n (fun k => naturalRegisterRing (v k)) w) =
        naturalFreeRegisterPropagator n S (12 + Real.pi / J)
          (∑ w, finiteRegisterEchoZZCoefficients n a b φ z c w •
            registerFiniteBasis n (fun k => naturalRegisterRing (v k)) w)) ∧
      (∀ fermionic : Bool, ∀ c : (Fin (n + 1) → Bool) → ℂ,
        finiteRegisterEchoProgramEndpoint n S J (Real.pi / (2 * J)) v a b P
          (registerFiniteExchange fermionic n
            (∑ w, c w • registerFiniteBasis n (fun k => naturalRegisterRing (v k)) w)) =
        naturalFreeRegisterPropagator n S (12 + Real.pi / J)
          (registerFiniteExchange fermionic n
            (∑ w, finiteRegisterEchoZZCoefficients n a b φ z c w •
              registerFiniteBasis n (fun k => naturalRegisterRing (v k)) w))) ∧
      (∀ c : (Fin (n + 1) → Bool) → ℂ,
        finiteRegisterEchoSpectatorDensity n a b
          (finiteRegisterEchoZZCoefficients n a b φ z c) =
        finiteRegisterEchoSpectatorDensity n a b c) := by
  sorry

@[expose] def finiteRegisterEchoCZBitPhase (b : Bool) : ℂ :=
  if b then -Complex.I else 1

@[expose] def finiteRegisterEchoCZFlipMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 - Complex.I) / 2, -(1 + Complex.I) / 2;
     (1 + Complex.I) / 2, -(1 - Complex.I) / 2]

@[expose] def finiteRegisterEchoCZSign (a b : Bool) : ℂ :=
  if a && b then -1 else 1

theorem finiteRegisterEchoCZ_phase_identity (a b : Bool) :
    finiteRegisterEchoCZBitPhase a * finiteRegisterEchoCZBitPhase b *
      radialEnergyPhase (Real.pi / 4 * radialRingSign a * radialRingSign b) 1 =
    radialEnergyPhase (Real.pi / 4) 1 * finiteRegisterEchoCZSign a b := by
  sorry

structure FiniteRegisterEchoControlBlock (n : ℕ) (S : Finset Vertex)
    (v : Fin (n + 1) → Vertex) (a : Fin (n + 1)) where
  p : ℝ
  θ : ℝ
  q : ℝ
  z : ℂ
  pBound : |p| ≤ Real.pi
  qBound : |q| ≤ Real.pi
  thetaNonneg : 0 ≤ θ
  thetaBound : θ ≤ Real.pi / 2
  phaseNorm : ‖z‖ = 1
  orderedMemNorm : ∀ f : NaturalFiniteRegisterHilbert n,
    f ∈ registerFinitePlane n (fun k => naturalRegisterRing (v k)) →
    ∀ t : ℝ, naturalSelectedRegisterProtocol n S (v a) p θ q f t ∈
      registerFinitePlane n (fun k => naturalRegisterRing (v k)) ∧
      ‖naturalSelectedRegisterProtocol n S (v a) p θ q f t‖ = ‖f‖
  exchangeMemNorm : ∀ fermionic : Bool, ∀ f : NaturalFiniteRegisterHilbert n,
    f ∈ naturalFiniteExchangePlane fermionic n v →
    ∀ t : ℝ, naturalSelectedRegisterProtocol n S (v a) p θ q f t ∈
      naturalFiniteExchangePlane fermionic n v ∧
      ‖naturalSelectedRegisterProtocol n S (v a) p θ q f t‖ = ‖f‖

structure FiniteRegisterEchoCZBlock (n : ℕ) (S : Finset Vertex)
    (v : Fin (n + 1) → Vertex) (a : Fin (n + 1)) (s : ℝ) where
  control : FiniteRegisterEchoControlBlock n S v a
  endpoint : ∀ w : Fin (n + 1) → Bool,
    finiteRegisterEchoLocalEndpoint n S (v a) control.p control.θ control.q
      (finiteRegisterEchoWord n S v s w) =
    (control.z * finiteRegisterEchoCZBitPhase (!(w a))) •
      finiteRegisterEchoWord n S v (s + 3) (finiteRegisterEchoFlip n a w)

@[expose] def finiteRegisterEchoControlOfFlip (n : ℕ) (S : Finset Vertex)
    (v : Fin (n + 1) → Vertex) (a : Fin (n + 1)) (s : ℝ)
    (A : FiniteRegisterEchoLocalBlock n S v a s) :
    FiniteRegisterEchoControlBlock n S v a :=
  ⟨A.p,A.θ,A.q,A.z,A.pBound,A.qBound,A.thetaNonneg,A.thetaBound,A.phaseNorm,
    A.orderedMemNorm,A.exchangeMemNorm⟩

structure FiniteRegisterEchoControlProgram (n : ℕ) (S : Finset Vertex)
    (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1)) (Q : ℝ) where
  τ : ℝ
  tauNonneg : 0 ≤ τ
  complementNonneg : 0 ≤ Q - τ
  A₁ : FiniteRegisterEchoControlBlock n S v a
  A₂ : FiniteRegisterEchoControlBlock n S v b
  A₃ : FiniteRegisterEchoControlBlock n S v a
  A₄ : FiniteRegisterEchoControlBlock n S v b

@[expose] def finiteRegisterEchoControlSequence (n : ℕ) (S : Finset Vertex)
    (J τ Q : ℝ) (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (A₁ : FiniteRegisterEchoControlBlock n S v a)
    (A₂ : FiniteRegisterEchoControlBlock n S v b)
    (A₃ : FiniteRegisterEchoControlBlock n S v a)
    (A₄ : FiniteRegisterEchoControlBlock n S v b) :
    NaturalFiniteRegisterHilbert n →L[ℂ] NaturalFiniteRegisterHilbert n :=
  let R := registerPropagator (naturalParallelRadialHamiltonian n J
    (finiteRegisterRadialRange n v))
  let L₁ := finiteRegisterEchoLocalEndpoint n S (v a) A₁.p A₁.θ A₁.q
  let L₂ := finiteRegisterEchoLocalEndpoint n S (v b) A₂.p A₂.θ A₂.q
  let L₃ := finiteRegisterEchoLocalEndpoint n S (v a) A₃.p A₃.θ A₃.q
  let L₄ := finiteRegisterEchoLocalEndpoint n S (v b) A₄.p A₄.θ A₄.q
  L₄.comp ((R (Q - τ)).comp (L₃.comp ((R τ).comp
    (L₂.comp ((R (Q - τ)).comp (L₁.comp (R τ)))))))

@[expose] def finiteRegisterEchoControlProgramEndpoint (n : ℕ) (S : Finset Vertex)
    (J Q : ℝ) (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (P : FiniteRegisterEchoControlProgram n S v a b Q) :
    NaturalFiniteRegisterHilbert n →L[ℂ] NaturalFiniteRegisterHilbert n :=
  finiteRegisterEchoControlSequence n S J P.τ Q v a b P.A₁ P.A₂ P.A₃ P.A₄

@[expose] def finiteRegisterEchoControlProgramPath (n : ℕ) (S : Finset Vertex)
    (J Q : ℝ) (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (P : FiniteRegisterEchoControlProgram n S v a b Q)
    (g : NaturalFiniteRegisterHilbert n) (t : ℝ) : NaturalFiniteRegisterHilbert n :=
  let R := registerPropagator (naturalParallelRadialHamiltonian n J
    (finiteRegisterRadialRange n v))
  let L₁ := naturalSelectedRegisterProtocol n S (v a) P.A₁.p P.A₁.θ P.A₁.q
  let L₂ := naturalSelectedRegisterProtocol n S (v b) P.A₂.p P.A₂.θ P.A₂.q
  let L₃ := naturalSelectedRegisterProtocol n S (v a) P.A₃.p P.A₃.θ P.A₃.q
  let L₄ := naturalSelectedRegisterProtocol n S (v b) P.A₄.p P.A₄.θ P.A₄.q
  let s₁ := P.τ
  let s₂ := s₁ + 3
  let s₃ := s₂ + (Q - P.τ)
  let s₄ := s₃ + 3
  let s₅ := s₄ + P.τ
  let s₆ := s₅ + 3
  let s₇ := s₆ + (Q - P.τ)
  let g₁ := R P.τ g
  let g₂ := L₁ g₁ 3
  let g₃ := R (Q - P.τ) g₂
  let g₄ := L₂ g₃ 3
  let g₅ := R P.τ g₄
  let g₆ := L₃ g₅ 3
  let g₇ := R (Q - P.τ) g₆
  if t ≤ s₁ then R t g
  else if t ≤ s₂ then L₁ g₁ (t - s₁)
  else if t ≤ s₃ then R (t - s₂) g₂
  else if t ≤ s₄ then L₂ g₃ (t - s₃)
  else if t ≤ s₅ then R (t - s₄) g₄
  else if t ≤ s₆ then L₃ g₅ (t - s₅)
  else if t ≤ s₇ then R (t - s₆) g₆
  else L₄ g₇ (t - s₇)

@[expose] def finiteRegisterEchoControlProgramHamiltonian (n : ℕ) (S : Finset Vertex) (J Q : ℝ)
    (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (P : FiniteRegisterEchoControlProgram n S v a b Q) (t : ℝ) :
    NaturalFiniteRegisterHilbert n →L[ℂ] NaturalFiniteRegisterHilbert n :=
  if t ≤ P.τ then (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v))
  else if t ≤ P.τ + 3 then finiteRegisterEchoLocalHamiltonian n S (v a) P.A₁.p P.A₁.θ P.A₁.q (t - (P.τ))
  else if t ≤ P.τ + 3 + (Q - P.τ) then (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v))
  else if t ≤ P.τ + 3 + (Q - P.τ) + 3 then finiteRegisterEchoLocalHamiltonian n S (v b) P.A₂.p P.A₂.θ P.A₂.q (t - (P.τ + 3 + (Q - P.τ)))
  else if t ≤ P.τ + 3 + (Q - P.τ) + 3 + P.τ then (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v))
  else if t ≤ P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3 then finiteRegisterEchoLocalHamiltonian n S (v a) P.A₃.p P.A₃.θ P.A₃.q (t - (P.τ + 3 + (Q - P.τ) + 3 + P.τ))
  else if t ≤ P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3 + (Q - P.τ) then (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v))
  else finiteRegisterEchoLocalHamiltonian n S (v b) P.A₄.p P.A₄.θ P.A₄.q (t - (P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3 + (Q - P.τ)))

@[expose] def finiteRegisterEchoControlProgramSwitches (n : ℕ) (S : Finset Vertex) (J Q : ℝ)
    (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (P : FiniteRegisterEchoControlProgram n S v a b Q) : List ℝ :=
  [P.τ,
    P.τ + 3,
    P.τ + 3 + (Q - P.τ),
    P.τ + 3 + (Q - P.τ) + 3,
    P.τ + 3 + (Q - P.τ) + 3 + P.τ,
    P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3,
    P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3 + (Q - P.τ),
    P.τ + 1,
    P.τ + 2,
    P.τ + 3 + (Q - P.τ) + 1,
    P.τ + 3 + (Q - P.τ) + 2,
    P.τ + 3 + (Q - P.τ) + 3 + P.τ + 1,
    P.τ + 3 + (Q - P.τ) + 3 + P.τ + 2,
    P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3 + (Q - P.τ) + 1,
    P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3 + (Q - P.τ) + 2]

@[expose] def finiteRegisterEchoCZVector (n : ℕ) (v : Fin (n + 1) → Vertex)
    (a b : Fin (n + 1)) (c : (Fin (n + 1) → Bool) → ℂ) :
    NaturalFiniteRegisterHilbert n :=
  ∑ w, (c w * finiteRegisterEchoCZSign (w a) (w b)) •
    registerFiniteBasis n (fun k => naturalRegisterRing (v k)) w

theorem naturalFiniteEcho_CZEndpoint (n : ℕ) (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ m ∈ centralRecurrenceLifts, Admitted (m + v.val) ↔ Admitted m)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts,
        m + v.val ≠ k + w.val)
    (v : Fin (n + 1) → Vertex) (hv : ∀ j, v j ∈ S)
    (hinj : Function.Injective v) (a b : Fin (n + 1)) (hab : a ≠ b)
    (J : ℝ) (hJ : 0 < J) :
    ∃ (P : FiniteRegisterEchoControlProgram n S v a b (Real.pi / (2 * J))) (z : ℂ),
      P.τ < Real.pi / (4 * J) ∧
      P.τ + (Real.pi / (2 * J) - P.τ) + P.τ + (Real.pi / (2 * J) - P.τ) =
        Real.pi / J ∧ ‖z‖ = 1 ∧
      (∀ c : (Fin (n + 1) → Bool) → ℂ,
        finiteRegisterEchoControlProgramEndpoint n S J (Real.pi / (2 * J)) v a b P
          (∑ w, c w • registerFiniteBasis n (fun k => naturalRegisterRing (v k)) w) =
        z • naturalFreeRegisterPropagator n S (12 + Real.pi / J)
          (finiteRegisterEchoCZVector n v a b c)) ∧
      (∀ fermionic : Bool, ∀ c : (Fin (n + 1) → Bool) → ℂ,
        finiteRegisterEchoControlProgramEndpoint n S J (Real.pi / (2 * J)) v a b P
          (registerFiniteExchange fermionic n
            (∑ w, c w • registerFiniteBasis n (fun k => naturalRegisterRing (v k)) w)) =
        z • naturalFreeRegisterPropagator n S (12 + Real.pi / J)
          (registerFiniteExchange fermionic n (finiteRegisterEchoCZVector n v a b c))) := by
  sorry

@[expose] def finiteRegisterEchoHadamardAmplitude : ℂ :=
  ((Real.sqrt 8 / 4 : ℝ) : ℂ)

@[expose] def finiteRegisterEchoHadamardCoefficient (input output : Bool) : ℂ :=
  if input && output then -finiteRegisterEchoHadamardAmplitude
  else finiteRegisterEchoHadamardAmplitude

@[expose] def finiteRegisterEchoHadamardMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  !![finiteRegisterEchoHadamardAmplitude, finiteRegisterEchoHadamardAmplitude;
     finiteRegisterEchoHadamardAmplitude, -finiteRegisterEchoHadamardAmplitude]

@[expose] def finiteRegisterEchoCNOTFinalMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  finiteRegisterEchoHadamardMatrix * finiteRegisterEchoCZFlipMatrix

@[expose] def finiteRegisterEchoSetBit (n : ℕ) (a : Fin (n + 1))
    (w : Fin (n + 1) → Bool) (b : Bool) : Fin (n + 1) → Bool :=
  fun k => if k = a then b else w k

theorem finiteRegisterEchoCNOT_coefficient (control input output : Bool) :
    finiteRegisterEchoHadamardCoefficient input false *
      finiteRegisterEchoCZSign control false *
      finiteRegisterEchoHadamardCoefficient false output +
    finiteRegisterEchoHadamardCoefficient input true *
      finiteRegisterEchoCZSign control true *
      finiteRegisterEchoHadamardCoefficient true output =
    if output = (if control then !input else input) then 1 else 0 := by
  sorry

@[expose] def finiteRegisterEchoPairCombine (x y : ℂ) (u v : ℂ × ℂ) : ℂ × ℂ :=
  (x * u.1 + y * v.1, x * u.2 + y * v.2)

structure FiniteRegisterEchoSuperpositionBlock (n : ℕ) (S : Finset Vertex)
    (v : Fin (n + 1) → Vertex) (a : Fin (n + 1)) (s : ℝ)
    (d : Bool → Bool → ℂ) where
  control : FiniteRegisterEchoControlBlock n S v a
  endpoint : ∀ w : Fin (n + 1) → Bool,
    finiteRegisterEchoLocalEndpoint n S (v a) control.p control.θ control.q
      (finiteRegisterEchoWord n S v s w) =
    control.z •
      (d (w a) false • finiteRegisterEchoWord n S v (s + 3) (finiteRegisterEchoSetBit n a w false) +
       d (w a) true • finiteRegisterEchoWord n S v (s + 3) (finiteRegisterEchoSetBit n a w true))

theorem finiteRegisterEchoHadamardBlock_exists (n : ℕ) (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ m ∈ centralRecurrenceLifts, Admitted (m + v.val) ↔ Admitted m)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts,
        m + v.val ≠ k + w.val)
    (v : Fin (n + 1) → Vertex) (hv : ∀ j, v j ∈ S)
    (hinj : Function.Injective v) (a : Fin (n + 1)) (s : ℝ) :
    Nonempty (FiniteRegisterEchoSuperpositionBlock n S v a s
      finiteRegisterEchoHadamardCoefficient) := by
  sorry

@[expose] def finiteRegisterEchoCNOTFinalCoefficient (b c : Bool) : ℂ :=
  finiteRegisterEchoCZBitPhase (!b) * finiteRegisterEchoHadamardCoefficient (!b) c

theorem finiteRegisterEchoCNOTFinalBlock_exists (n : ℕ) (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ m ∈ centralRecurrenceLifts, Admitted (m + v.val) ↔ Admitted m)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts,
        m + v.val ≠ k + w.val)
    (v : Fin (n + 1) → Vertex) (hv : ∀ j, v j ∈ S)
    (hinj : Function.Injective v) (a : Fin (n + 1)) (s : ℝ) :
    Nonempty (FiniteRegisterEchoSuperpositionBlock n S v a s
      finiteRegisterEchoCNOTFinalCoefficient) := by
  sorry

structure FiniteRegisterEchoCNOTProgram (n : ℕ) (S : Finset Vertex)
    (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1)) (Q : ℝ) where
  A₀ : FiniteRegisterEchoControlBlock n S v b
  tail : FiniteRegisterEchoControlProgram n S v a b Q

@[expose] def finiteRegisterEchoCNOTProgramEndpoint (n : ℕ) (S : Finset Vertex)
    (J Q : ℝ) (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (P : FiniteRegisterEchoCNOTProgram n S v a b Q) :
    NaturalFiniteRegisterHilbert n →L[ℂ] NaturalFiniteRegisterHilbert n :=
  (finiteRegisterEchoControlProgramEndpoint n S J Q v a b P.tail).comp
    (finiteRegisterEchoLocalEndpoint n S (v b) P.A₀.p P.A₀.θ P.A₀.q)

@[expose] def finiteRegisterEchoCNOTWord (n : ℕ) (a b : Fin (n + 1))
    (w : Fin (n + 1) → Bool) : Fin (n + 1) → Bool :=
  finiteRegisterEchoSetBit n b w (if w a then !(w b) else w b)

@[expose] def finiteRegisterEchoCNOTVector (n : ℕ) (v : Fin (n + 1) → Vertex)
    (a b : Fin (n + 1)) (c : (Fin (n + 1) → Bool) → ℂ) :
    NaturalFiniteRegisterHilbert n :=
  ∑ w, c w • registerFiniteBasis n (fun k => naturalRegisterRing (v k))
    (finiteRegisterEchoCNOTWord n a b w)

theorem naturalFiniteEcho_CNOTEndpoint (n : ℕ) (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ m ∈ centralRecurrenceLifts, Admitted (m + v.val) ↔ Admitted m)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts,
        m + v.val ≠ k + w.val)
    (v : Fin (n + 1) → Vertex) (hv : ∀ j, v j ∈ S)
    (hinj : Function.Injective v) (a b : Fin (n + 1)) (hab : a ≠ b)
    (J : ℝ) (hJ : 0 < J) :
    ∃ (P : FiniteRegisterEchoCNOTProgram n S v a b (Real.pi / (2 * J))) (z : ℂ),
      P.tail.τ < Real.pi / (4 * J) ∧
      P.tail.τ + (Real.pi / (2 * J) - P.tail.τ) + P.tail.τ +
        (Real.pi / (2 * J) - P.tail.τ) = Real.pi / J ∧ ‖z‖ = 1 ∧
      (∀ c : (Fin (n + 1) → Bool) → ℂ,
        finiteRegisterEchoCNOTProgramEndpoint n S J (Real.pi / (2 * J)) v a b P
          (∑ w, c w • registerFiniteBasis n (fun k => naturalRegisterRing (v k)) w) =
        z • naturalFreeRegisterPropagator n S (15 + Real.pi / J)
          (finiteRegisterEchoCNOTVector n v a b c)) ∧
      (∀ fermionic : Bool, ∀ c : (Fin (n + 1) → Bool) → ℂ,
        finiteRegisterEchoCNOTProgramEndpoint n S J (Real.pi / (2 * J)) v a b P
          (registerFiniteExchange fermionic n
            (∑ w, c w • registerFiniteBasis n (fun k => naturalRegisterRing (v k)) w)) =
        z • naturalFreeRegisterPropagator n S (15 + Real.pi / J)
          (registerFiniteExchange fermionic n (finiteRegisterEchoCNOTVector n v a b c))) := by
  sorry

@[expose] def finiteRegisterEchoCNOTProgramPath (n : ℕ) (S : Finset Vertex)
    (J Q : ℝ) (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (P : FiniteRegisterEchoCNOTProgram n S v a b Q)
    (g : NaturalFiniteRegisterHilbert n) (t : ℝ) : NaturalFiniteRegisterHilbert n :=
  let L := naturalSelectedRegisterProtocol n S (v b) P.A₀.p P.A₀.θ P.A₀.q g
  if t ≤ 3 then L t
  else finiteRegisterEchoControlProgramPath n S J Q v a b P.tail (L 3) (t - 3)

@[expose] def finiteRegisterEchoCNOTProgramHamiltonian (n : ℕ) (S : Finset Vertex)
    (J Q : ℝ) (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (P : FiniteRegisterEchoCNOTProgram n S v a b Q) (t : ℝ) :
    NaturalFiniteRegisterHilbert n →L[ℂ] NaturalFiniteRegisterHilbert n :=
  if t ≤ 3 then finiteRegisterEchoLocalHamiltonian n S (v b) P.A₀.p P.A₀.θ P.A₀.q t
  else finiteRegisterEchoControlProgramHamiltonian n S J Q v a b P.tail (t - 3)

@[expose] def finiteRegisterEchoCNOTProgramSwitches (n : ℕ) (S : Finset Vertex)
    (J Q : ℝ) (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (P : FiniteRegisterEchoCNOTProgram n S v a b Q) : List ℝ :=
  [1,2,3] ++ (finiteRegisterEchoControlProgramSwitches n S J Q v a b P.tail).map
    (fun u => u + 3)

@[expose] def finiteRegisterEchoCZCoefficients (n : ℕ) (a b : Fin (n + 1))
    (z : ℂ) (c : (Fin (n + 1) → Bool) → ℂ) : (Fin (n + 1) → Bool) → ℂ :=
  fun w => z * (c w * finiteRegisterEchoCZSign (w a) (w b))

theorem finiteRegisterEchoCZ_spectatorDensity (n : ℕ) (a b : Fin (n + 1))
    (hab : a ≠ b) (z : ℂ) (hz : ‖z‖ = 1)
    (c : (Fin (n + 1) → Bool) → ℂ) :
    finiteRegisterEchoSpectatorDensity n a b
      (finiteRegisterEchoCZCoefficients n a b z c) =
    finiteRegisterEchoSpectatorDensity n a b c := by
  sorry

@[expose] def finiteRegisterEchoCNOTPair (p : Bool × Bool) : Bool × Bool :=
  (p.1, if p.1 then !p.2 else p.2)

@[expose] def finiteRegisterEchoCNOTCoefficients (n : ℕ) (a b : Fin (n + 1))
    (z : ℂ) (c : (Fin (n + 1) → Bool) → ℂ) : (Fin (n + 1) → Bool) → ℂ :=
  fun w => z * c (finiteRegisterEchoCNOTWord n a b w)

theorem finiteRegisterEchoCNOT_spectatorDensity (n : ℕ) (a b : Fin (n + 1))
    (hab : a ≠ b) (z : ℂ) (hz : ‖z‖ = 1)
    (c : (Fin (n + 1) → Bool) → ℂ) :
    finiteRegisterEchoSpectatorDensity n a b
      (finiteRegisterEchoCNOTCoefficients n a b z c) =
    finiteRegisterEchoSpectatorDensity n a b c := by
  sorry

theorem finiteRegisterEchoCZ_spectatorDensity_mixture {ι : Type*} [Fintype ι]
    (n : ℕ) (a b : Fin (n + 1)) (hab : a ≠ b) (z : ℂ) (hz : ‖z‖ = 1)
    (r : ι → ℂ) (c : ι → (Fin (n + 1) → Bool) → ℂ) :
    (∑ j, r j • finiteRegisterEchoSpectatorDensity n a b
      (finiteRegisterEchoCZCoefficients n a b z (c j))) =
    ∑ j, r j • finiteRegisterEchoSpectatorDensity n a b (c j) := by
  sorry

theorem finiteRegisterEchoCNOT_spectatorDensity_mixture {ι : Type*} [Fintype ι]
    (n : ℕ) (a b : Fin (n + 1)) (hab : a ≠ b) (z : ℂ) (hz : ‖z‖ = 1)
    (r : ι → ℂ) (c : ι → (Fin (n + 1) → Bool) → ℂ) :
    (∑ j, r j • finiteRegisterEchoSpectatorDensity n a b
      (finiteRegisterEchoCNOTCoefficients n a b z (c j))) =
    ∑ j, r j • finiteRegisterEchoSpectatorDensity n a b (c j) := by
  sorry

theorem naturalFiniteEcho_CZSpectatorEndpoint (n : ℕ) (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ m ∈ centralRecurrenceLifts, Admitted (m + v.val) ↔ Admitted m)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts,
        m + v.val ≠ k + w.val)
    (v : Fin (n + 1) → Vertex) (hv : ∀ j, v j ∈ S)
    (hinj : Function.Injective v) (a b : Fin (n + 1)) (hab : a ≠ b)
    (J : ℝ) (hJ : 0 < J) :
    ∃ (P : FiniteRegisterEchoControlProgram n S v a b (Real.pi / (2 * J))) (z : ℂ),
      P.τ < Real.pi / (4 * J) ∧
      P.τ + (Real.pi / (2 * J) - P.τ) + P.τ + (Real.pi / (2 * J) - P.τ) =
        Real.pi / J ∧ ‖z‖ = 1 ∧
      (∀ c : (Fin (n + 1) → Bool) → ℂ,
        finiteRegisterEchoControlProgramEndpoint n S J (Real.pi / (2 * J)) v a b P
          (∑ w, c w • registerFiniteBasis n (fun k => naturalRegisterRing (v k)) w) =
        naturalFreeRegisterPropagator n S (12 + Real.pi / J)
          (∑ w, finiteRegisterEchoCZCoefficients n a b z c w •
            registerFiniteBasis n (fun k => naturalRegisterRing (v k)) w)) ∧
      (∀ fermionic : Bool, ∀ c : (Fin (n + 1) → Bool) → ℂ,
        finiteRegisterEchoControlProgramEndpoint n S J (Real.pi / (2 * J)) v a b P
          (registerFiniteExchange fermionic n
            (∑ w, c w • registerFiniteBasis n (fun k => naturalRegisterRing (v k)) w)) =
        naturalFreeRegisterPropagator n S (12 + Real.pi / J)
          (registerFiniteExchange fermionic n
            (∑ w, finiteRegisterEchoCZCoefficients n a b z c w •
              registerFiniteBasis n (fun k => naturalRegisterRing (v k)) w))) ∧
      (∀ c : (Fin (n + 1) → Bool) → ℂ,
        finiteRegisterEchoSpectatorDensity n a b
          (finiteRegisterEchoCZCoefficients n a b z c) =
        finiteRegisterEchoSpectatorDensity n a b c) := by
  sorry

theorem naturalFiniteEcho_CNOTSpectatorEndpoint (n : ℕ) (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ m ∈ centralRecurrenceLifts, Admitted (m + v.val) ↔ Admitted m)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts,
        m + v.val ≠ k + w.val)
    (v : Fin (n + 1) → Vertex) (hv : ∀ j, v j ∈ S)
    (hinj : Function.Injective v) (a b : Fin (n + 1)) (hab : a ≠ b)
    (J : ℝ) (hJ : 0 < J) :
    ∃ (P : FiniteRegisterEchoCNOTProgram n S v a b (Real.pi / (2 * J))) (z : ℂ),
      P.tail.τ < Real.pi / (4 * J) ∧
      P.tail.τ + (Real.pi / (2 * J) - P.tail.τ) + P.tail.τ + (Real.pi / (2 * J) - P.tail.τ) =
        Real.pi / J ∧ ‖z‖ = 1 ∧
      (∀ c : (Fin (n + 1) → Bool) → ℂ,
        finiteRegisterEchoCNOTProgramEndpoint n S J (Real.pi / (2 * J)) v a b P
          (∑ w, c w • registerFiniteBasis n (fun k => naturalRegisterRing (v k)) w) =
        naturalFreeRegisterPropagator n S (15 + Real.pi / J)
          (∑ w, finiteRegisterEchoCNOTCoefficients n a b z c w •
            registerFiniteBasis n (fun k => naturalRegisterRing (v k)) w)) ∧
      (∀ fermionic : Bool, ∀ c : (Fin (n + 1) → Bool) → ℂ,
        finiteRegisterEchoCNOTProgramEndpoint n S J (Real.pi / (2 * J)) v a b P
          (registerFiniteExchange fermionic n
            (∑ w, c w • registerFiniteBasis n (fun k => naturalRegisterRing (v k)) w)) =
        naturalFreeRegisterPropagator n S (15 + Real.pi / J)
          (registerFiniteExchange fermionic n
            (∑ w, finiteRegisterEchoCNOTCoefficients n a b z c w •
              registerFiniteBasis n (fun k => naturalRegisterRing (v k)) w))) ∧
      (∀ c : (Fin (n + 1) → Bool) → ℂ,
        finiteRegisterEchoSpectatorDensity n a b
          (finiteRegisterEchoCNOTCoefficients n a b z c) =
        finiteRegisterEchoSpectatorDensity n a b c) := by
  sorry

structure FiniteRegisterEchoPathCertificate (n : ℕ)
    (v : Fin (n + 1) → Vertex) (T : ℝ)
    (F : NaturalFiniteRegisterHilbert n → ℝ → NaturalFiniteRegisterHilbert n)
    (H : ℝ → NaturalFiniteRegisterHilbert n →L[ℂ] NaturalFiniteRegisterHilbert n)
    (switches : List ℝ) (E : NaturalFiniteRegisterHilbert n →L[ℂ] NaturalFiniteRegisterHilbert n) : Prop where
  initial : ∀ g, F g 0 = g
  final : ∀ g, F g T = E g
  continuous : ∀ g, Continuous (F g)
  schrodinger : ∀ g t, t ∉ switches →
    HasDerivAt (F g) ((-Complex.I) • H t (F g t)) t
  exchange : ∀ fermionic g t,
    F (registerFiniteExchange fermionic n g) t =
      registerFiniteExchange fermionic n (F g t)
  orderedMemNorm : ∀ g ∈ registerFinitePlane n (fun k => naturalRegisterRing (v k)),
    ∀ t, F g t ∈ registerFinitePlane n (fun k => naturalRegisterRing (v k)) ∧
      ‖F g t‖ = ‖g‖
  exchangeMemNorm : ∀ fermionic, ∀ g ∈ naturalFiniteExchangePlane fermionic n v,
    ∀ t, F g t ∈ naturalFiniteExchangePlane fermionic n v ∧ ‖F g t‖ = ‖g‖
  orderedOccupation : ∀ g ∈ registerFinitePlane n (fun k => naturalRegisterRing (v k)),
    ∀ t (x : RegisterNonemptyCoordinates Vertex n), F g t x ≠ 0 →
      ∀ j, ∃! k, naturalRegisterCell (v j) (registerCoordinates n x k)
  exchangeOccupation : ∀ fermionic, ∀ g ∈ naturalFiniteExchangePlane fermionic n v,
    ∀ t (x : RegisterNonemptyCoordinates Vertex n), F g t x ≠ 0 →
      ∀ j, ∃! k, naturalRegisterCell (v j) (registerCoordinates n x k)

structure FiniteRegisterEchoGateCertificate (n : ℕ) (S : Finset Vertex)
    (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1)) (T : ℝ)
    (E : NaturalFiniteRegisterHilbert n →L[ℂ] NaturalFiniteRegisterHilbert n)
    (d : ((Fin (n + 1) → Bool) → ℂ) → (Fin (n + 1) → Bool) → ℂ) : Prop where
  orderedEndpoint : ∀ c,
    E (∑ w, c w • registerFiniteBasis n (fun k => naturalRegisterRing (v k)) w) =
      naturalFreeRegisterPropagator n S T
        (∑ w, d c w • registerFiniteBasis n (fun k => naturalRegisterRing (v k)) w)
  exchangeEndpoint : ∀ fermionic c,
    E (registerFiniteExchange fermionic n
      (∑ w, c w • registerFiniteBasis n (fun k => naturalRegisterRing (v k)) w)) =
      naturalFreeRegisterPropagator n S T (registerFiniteExchange fermionic n
        (∑ w, d c w • registerFiniteBasis n (fun k => naturalRegisterRing (v k)) w))
  spectatorDensity : ∀ c,
    finiteRegisterEchoSpectatorDensity n a b (d c) =
      finiteRegisterEchoSpectatorDensity n a b c

theorem finiteRegisterEchoProgramPath_certificate (n : ℕ) (S : Finset Vertex)
    (J Q : ℝ) (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (P : FiniteRegisterEchoProgram n S v a b Q)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts,
        m + v.val ≠ k + w.val)
    (hS : ∀ j, v j ∈ S) (hinj : Function.Injective v)
    (hr : ∀ i, 4 < ‖position (v i)‖)
    (hv : ∀ i, ∀ m ∈ centralRecurrenceLifts,
      Admitted (m + (v i).val) ↔ Admitted m) :
    FiniteRegisterEchoPathCertificate n v (12 + 2 * Q)
      (finiteRegisterEchoProgramPath n S J Q v a b P)
      (finiteRegisterEchoProgramHamiltonian n S J Q v a b P)
      (finiteRegisterEchoProgramSwitches n S J Q v a b P)
      (finiteRegisterEchoProgramEndpoint n S J Q v a b P) := by
  sorry

@[expose] def FiniteRegisterEchoZZCertified (n : ℕ) (S : Finset Vertex)
    (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1)) (J φ : ℝ) : Prop :=
  ∃ (P : FiniteRegisterEchoProgram n S v a b (Real.pi / (2 * J))) (z : ℂ),
    P.τ < Real.pi / (4 * J) ∧
    P.τ + ((Real.pi / (2 * J)) - P.τ) + P.τ +
      ((Real.pi / (2 * J)) - P.τ) = Real.pi / J ∧ ‖z‖ = 1 ∧
    FiniteRegisterEchoPathCertificate n v (12 + Real.pi / J)
      (finiteRegisterEchoProgramPath n S J (Real.pi / (2 * J)) v a b P)
      (finiteRegisterEchoProgramHamiltonian n S J (Real.pi / (2 * J)) v a b P)
      (finiteRegisterEchoProgramSwitches n S J (Real.pi / (2 * J)) v a b P)
      (finiteRegisterEchoProgramEndpoint n S J (Real.pi / (2 * J)) v a b P) ∧
    FiniteRegisterEchoGateCertificate n S v a b (12 + Real.pi / J)
      (finiteRegisterEchoProgramEndpoint n S J (Real.pi / (2 * J)) v a b P)
      (finiteRegisterEchoZZCoefficients n a b φ z)

theorem naturalFiniteEcho_ZZCertified (n : ℕ) (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ m ∈ centralRecurrenceLifts, Admitted (m + v.val) ↔ Admitted m)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts,
        m + v.val ≠ k + w.val)
    (v : Fin (n + 1) → Vertex) (hv : ∀ j, v j ∈ S)
    (hinj : Function.Injective v)
    (a b : Fin (n + 1)) (hab : a ≠ b) (J φ : ℝ) (hJ : 0 < J) :
    FiniteRegisterEchoZZCertified n S v a b J φ := by
  sorry

theorem finiteRegisterEchoControlProgramPath_certificate (n : ℕ) (S : Finset Vertex)
    (J Q : ℝ) (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (P : FiniteRegisterEchoControlProgram n S v a b Q)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts,
        m + v.val ≠ k + w.val)
    (hS : ∀ j, v j ∈ S) (hinj : Function.Injective v)
    (hr : ∀ i, 4 < ‖position (v i)‖)
    (hv : ∀ i, ∀ m ∈ centralRecurrenceLifts,
      Admitted (m + (v i).val) ↔ Admitted m) :
    FiniteRegisterEchoPathCertificate n v (12 + 2 * Q)
      (finiteRegisterEchoControlProgramPath n S J Q v a b P)
      (finiteRegisterEchoControlProgramHamiltonian n S J Q v a b P)
      (finiteRegisterEchoControlProgramSwitches n S J Q v a b P)
      (finiteRegisterEchoControlProgramEndpoint n S J Q v a b P) := by
  sorry

@[expose] def FiniteRegisterEchoCZCertified (n : ℕ) (S : Finset Vertex)
    (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1)) (J : ℝ) : Prop :=
  ∃ (P : FiniteRegisterEchoControlProgram n S v a b (Real.pi / (2 * J))) (z : ℂ),
    P.τ < Real.pi / (4 * J) ∧
    P.τ + ((Real.pi / (2 * J)) - P.τ) + P.τ +
      ((Real.pi / (2 * J)) - P.τ) = Real.pi / J ∧ ‖z‖ = 1 ∧
    FiniteRegisterEchoPathCertificate n v (12 + Real.pi / J)
      (finiteRegisterEchoControlProgramPath n S J (Real.pi / (2 * J)) v a b P)
      (finiteRegisterEchoControlProgramHamiltonian n S J (Real.pi / (2 * J)) v a b P)
      (finiteRegisterEchoControlProgramSwitches n S J (Real.pi / (2 * J)) v a b P)
      (finiteRegisterEchoControlProgramEndpoint n S J (Real.pi / (2 * J)) v a b P) ∧
    FiniteRegisterEchoGateCertificate n S v a b (12 + Real.pi / J)
      (finiteRegisterEchoControlProgramEndpoint n S J (Real.pi / (2 * J)) v a b P)
      (finiteRegisterEchoCZCoefficients n a b z)

theorem naturalFiniteEcho_CZCertified (n : ℕ) (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ m ∈ centralRecurrenceLifts, Admitted (m + v.val) ↔ Admitted m)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts,
        m + v.val ≠ k + w.val)
    (v : Fin (n + 1) → Vertex) (hv : ∀ j, v j ∈ S)
    (hinj : Function.Injective v)
    (a b : Fin (n + 1)) (hab : a ≠ b) (J : ℝ) (hJ : 0 < J) :
    FiniteRegisterEchoCZCertified n S v a b J := by
  sorry

theorem finiteRegisterEchoCNOTProgramPath_certificate (n : ℕ) (S : Finset Vertex)
    (J Q : ℝ) (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (P : FiniteRegisterEchoCNOTProgram n S v a b Q)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts,
        m + v.val ≠ k + w.val)
    (hS : ∀ j, v j ∈ S) (hinj : Function.Injective v)
    (hr : ∀ i, 4 < ‖position (v i)‖)
    (hv : ∀ i, ∀ m ∈ centralRecurrenceLifts,
      Admitted (m + (v i).val) ↔ Admitted m) :
    FiniteRegisterEchoPathCertificate n v (15 + 2 * Q)
      (finiteRegisterEchoCNOTProgramPath n S J Q v a b P)
      (finiteRegisterEchoCNOTProgramHamiltonian n S J Q v a b P)
      (finiteRegisterEchoCNOTProgramSwitches n S J Q v a b P)
      (finiteRegisterEchoCNOTProgramEndpoint n S J Q v a b P) := by
  sorry

@[expose] def FiniteRegisterEchoCNOTCertified (n : ℕ) (S : Finset Vertex)
    (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1)) (J : ℝ) : Prop :=
  ∃ (P : FiniteRegisterEchoCNOTProgram n S v a b (Real.pi / (2 * J))) (z : ℂ),
    P.tail.τ < Real.pi / (4 * J) ∧
    P.tail.τ + ((Real.pi / (2 * J)) - P.tail.τ) + P.tail.τ +
      ((Real.pi / (2 * J)) - P.tail.τ) = Real.pi / J ∧ ‖z‖ = 1 ∧
    FiniteRegisterEchoPathCertificate n v (15 + Real.pi / J)
      (finiteRegisterEchoCNOTProgramPath n S J (Real.pi / (2 * J)) v a b P)
      (finiteRegisterEchoCNOTProgramHamiltonian n S J (Real.pi / (2 * J)) v a b P)
      (finiteRegisterEchoCNOTProgramSwitches n S J (Real.pi / (2 * J)) v a b P)
      (finiteRegisterEchoCNOTProgramEndpoint n S J (Real.pi / (2 * J)) v a b P) ∧
    FiniteRegisterEchoGateCertificate n S v a b (15 + Real.pi / J)
      (finiteRegisterEchoCNOTProgramEndpoint n S J (Real.pi / (2 * J)) v a b P)
      (finiteRegisterEchoCNOTCoefficients n a b z)

theorem naturalFiniteEcho_CNOTCertified (n : ℕ) (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ m ∈ centralRecurrenceLifts, Admitted (m + v.val) ↔ Admitted m)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts,
        m + v.val ≠ k + w.val)
    (v : Fin (n + 1) → Vertex) (hv : ∀ j, v j ∈ S)
    (hinj : Function.Injective v)
    (a b : Fin (n + 1)) (hab : a ≠ b) (J : ℝ) (hJ : 0 < J) :
    FiniteRegisterEchoCNOTCertified n S v a b J := by
  sorry

@[expose] def FiniteRegisterEchoAllToAll (n : ℕ) (S : Finset Vertex)
    (v : Fin (n + 1) → Vertex) : Prop :=
  ∀ a b : Fin (n + 1), a ≠ b → ∀ J : ℝ, 0 < J →
    (∀ φ : ℝ, FiniteRegisterEchoZZCertified n S v a b J φ) ∧
    FiniteRegisterEchoCZCertified n S v a b J ∧
    FiniteRegisterEchoCNOTCertified n S v a b J ∧
    FiniteRegisterEchoCNOTCertified n S v b a J

theorem naturalFiniteEcho_allToAll (n : ℕ) (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ m ∈ centralRecurrenceLifts, Admitted (m + v.val) ↔ Admitted m)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts,
        m + v.val ≠ k + w.val)
    (v : Fin (n + 1) → Vertex) (hv : ∀ j, v j ∈ S)
    (hinj : Function.Injective v) :
    FiniteRegisterEchoAllToAll n S v := by
  sorry

theorem naturalFiniteEcho_arbitrarilyLarge_allToAll (n : ℕ) (R D : ℝ) (hD : 0 ≤ D) :
    ∃ (S : Finset Vertex) (v : Fin (n + 1) → Vertex),
      S.card = n + 1 ∧ Function.Injective v ∧ (∀ j, v j ∈ S) ∧
      (∀ w ∈ S, R < ‖position w‖ ∧ 4 < ‖position w‖ ∧
        ∀ m ∈ centralRecurrenceLifts, Admitted (m + w.val) ↔ Admitted m) ∧
      (∀ w ∈ S, ∀ u ∈ S, w ≠ u →
        D < dist (position w) (position u) ∧
        ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts, m + w.val ≠ k + u.val) ∧
      Module.finrank ℂ (registerFinitePlane n (fun j => naturalRegisterRing (v j))) = 2 ^ (n + 1) ∧
      (∀ fermionic : Bool,
        Module.finrank ℂ (naturalFiniteExchangePlane fermionic n v) = 2 ^ (n + 1)) ∧
      FiniteRegisterEchoAllToAll n S v := by
  sorry

theorem finiteRegisterRadialWeight_pairCount_bound (n : ℕ) (J R : ℝ)
    (x : Fin (n + 1) → Vertex) :
    |parallelRadialWeight J R x| ≤ ((n : ℝ) + 1) * (n : ℝ) * |J| / 2 := by
  sorry

theorem finiteRegisterRadialInteraction_pairCount_bound (n : ℕ) (J R : ℝ) :
    ‖parallelRegisterInteraction n J R‖ ≤ ((n : ℝ) + 1) * (n : ℝ) * |J| / 2 := by
  sorry
end
end AmmannBeenker
end
end SpectralGeometry
