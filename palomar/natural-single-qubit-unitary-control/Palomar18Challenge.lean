module
public import Mathlib
public section
/-!
# Exact independent single-qubit unitary control in arbitrarily large quantum registers, including entangled states, without leakage on an infinite Ammann–Beenker graph
Concrete full-space Hamiltonian, register and exchange encoding. Only theorem proofs are placeholders.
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
end AmmannBeenker
end
end SpectralGeometry
