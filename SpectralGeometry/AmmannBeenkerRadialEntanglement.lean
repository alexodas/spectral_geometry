module

public import SpectralGeometry.AmmannBeenkerRadialConcurrence

public section

/-!
# Exact radial entanglement in both identical-particle encodings

Exchange commutes with the interacting generator and hence with its
full-space exponential. The disjoint cell supports give an isometric
logical encoding, not an identification of particle labels with qubits.
The same pulse produces the same logical concurrence in all three
encodings.
-/

namespace SpectralGeometry.AmmannBeenker

noncomputable section

open scoped Classical BigOperators InnerProductSpace

theorem radialExchange_intertwines (fermionic : Bool) (J R : ℝ)
    (f : AmmannBeenkerTwoParticleHilbert) :
    naturalRadialPairHamiltonian J R (registerExchangeLinear fermionic f) =
      registerExchangeLinear fermionic (naturalRadialPairHamiltonian J R f) := by
  have hs := naturalRadialPairHamiltonian_swap J R f
  cases fermionic <;>
    simp only [registerExchangeLinear_apply, Bool.false_eq_true, ite_false, ite_true,
      map_smul, map_add, map_sub, hs]

theorem radialExchange_propagator (fermionic : Bool) (J R : ℝ)
    (f : AmmannBeenkerTwoParticleHilbert) (t : ℝ) :
    registerPropagator (naturalRadialPairHamiltonian J R) t
      (registerExchangeLinear fermionic f) =
    registerExchangeLinear fermionic
      (registerPropagator (naturalRadialPairHamiltonian J R) t f) := by
  let L := registerExchangeCLM fermionic
  let G := t • registerGenerator (naturalRadialPairHamiltonian J R)
  have hG (x : AmmannBeenkerTwoParticleHilbert) : G (L x) = L (G x) := by
    change (t : ℂ) • ((-Complex.I) • naturalRadialPairHamiltonian J R (L x)) =
      L ((t : ℂ) • ((-Complex.I) • naturalRadialPairHamiltonian J R x))
    rw [map_smul, map_smul]
    simp only [L, registerExchangeCLM_apply, radialExchange_intertwines]
  have hp (k : ℕ) : (G ^ k) (L f) = L ((G ^ k) f) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ']
      change G ((G ^ k) (L f)) = L (G ((G ^ k) f))
      rw [ih, hG]
  let A := ContinuousLinearMap.apply ℂ AmmannBeenkerTwoParticleHilbert f
  let B := ContinuousLinearMap.apply ℂ AmmannBeenkerTwoParticleHilbert (L f)
  have hs := NormedSpace.expSeries_summable' (𝕂 := ℂ) G
  rw [← registerExchangeCLM_apply fermionic f,
    ← registerExchangeCLM_apply fermionic
      (registerPropagator (naturalRadialPairHamiltonian J R) t f)]
  change NormedSpace.exp G (L f) = L (NormedSpace.exp G f)
  rw [NormedSpace.exp_eq_tsum ℂ]
  change B (∑' k : ℕ, ((Nat.factorial k : ℂ)⁻¹) • G ^ k) =
    L (A (∑' k : ℕ, ((Nat.factorial k : ℂ)⁻¹) • G ^ k))
  rw [B.map_tsum hs, A.map_tsum hs, L.map_tsum (A.summable hs)]
  apply tsum_congr
  intro k
  change ((Nat.factorial k : ℂ)⁻¹) • (G ^ k) (L f) =
    L (((Nat.factorial k : ℂ)⁻¹) • (G ^ k) f)
  rw [hp, map_smul]

@[expose] def radialExchangePath (fermionic : Bool) (J : ℝ) (v w : Vertex)
    (t : ℝ) : AmmannBeenkerTwoParticleHilbert :=
  registerPropagator (naturalRadialPairHamiltonian J (radialCellRange v w)) t
    (registerExchangeLinear fermionic (radialBalancedInput v w))

theorem radialExchangePath_eq (fermionic : Bool) (J : ℝ) (v w : Vertex) (t : ℝ) :
    radialExchangePath fermionic J v w t =
      registerExchangeLinear fermionic (radialOrderedPath J v w t) :=
  radialExchange_propagator fermionic J (radialCellRange v w) _ t

theorem naturalRadialExchangePlane_invariant (fermionic : Bool) (J : ℝ) (v w : Vertex)
    (hrv : 4 < ‖position v‖) (hrw : 4 < ‖position w‖)
    (hv : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (hw : ∀ n ∈ centralRecurrenceLifts, Admitted (n + w.val) ↔ Admitted n)
    (f : AmmannBeenkerTwoParticleHilbert) (hf : f ∈ naturalExchangePlane fermionic v w) :
    naturalRadialPairHamiltonian J (radialCellRange v w) f ∈
      naturalExchangePlane fermionic v w := by
  obtain ⟨g,hg,rfl⟩ := naturalExchangePlane_representation fermionic v w f hf
  rw [radialExchange_intertwines, ← naturalExchangePlane_map]
  exact ⟨_, naturalRadialPairPlane_invariant J v w hrv hrw hv hw g hg,rfl⟩

theorem radialExchangePath_amplitude (fermionic : Bool) (J : ℝ) (v w : Vertex)
    (hrv : 4 < ‖position v‖) (hrw : 4 < ‖position w‖)
    (hv : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (hw : ∀ n ∈ centralRecurrenceLifts, Admitted (n + w.val) ↔ Admitted n)
    (hd : ∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
      n + v.val ≠ m + w.val)
    (t : ℝ) (p : Bool × Bool) :
    inner ℂ (naturalExchangeBasis fermionic v w p) (radialExchangePath fermionic J v w t) =
      radialEncodedCoefficient J v w t p := by
  rw [radialExchangePath_eq]
  unfold naturalExchangeBasis
  rw [naturalExchange_inner fermionic v w hd _ _ (naturalPairBasis_mem v w p)
    (radialOrderedPath_mem J v w hrv hrw hv hw t)]
  exact radialOrderedPath_amplitude J v w hrv hrw hv hw t p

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
  unfold radialExchangeConcurrence
  have he : (fun p => inner ℂ (naturalExchangeBasis fermionic v w p)
      (radialExchangePath fermionic J v w t)) = radialEncodedCoefficient J v w t := by
    funext p
    exact radialExchangePath_amplitude fermionic J v w hrv hrw hv hw hd t p
  rw [he, radialEncodedCoefficient_concurrence]

theorem radialExchangePath_properties (fermionic : Bool) (J : ℝ) (v w : Vertex)
    (hrv : 4 < ‖position v‖) (hrw : 4 < ‖position w‖)
    (hv : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (hw : ∀ n ∈ centralRecurrenceLifts, Admitted (n + w.val) ↔ Admitted n)
    (hd : ∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
      n + v.val ≠ m + w.val) (t : ℝ) :
    ‖radialExchangePath fermionic J v w t‖ = 1 ∧
    radialExchangePath fermionic J v w t ∈ naturalExchangePlane fermionic v w ∧
    registerSwap (radialExchangePath fermionic J v w t) =
      (if fermionic then -(radialExchangePath fermionic J v w t)
        else radialExchangePath fermionic J v w t) ∧
    (∀ x y : Vertex, ¬ ((naturalRegisterCell v x ∧ naturalRegisterCell w y) ∨
      (naturalRegisterCell v y ∧ naturalRegisterCell w x)) →
      radialExchangePath fermionic J v w t (x,y) = 0) ∧
    (∀ p : Bool × Bool, ‖inner ℂ (naturalExchangeBasis fermionic v w p)
      (radialExchangePath fermionic J v w t)‖ ^ 2 = 1 / 4) := by
  have hm := radialOrderedPath_mem J v w hrv hrw hv hw t
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [radialExchangePath_eq, naturalExchange_norm fermionic v w hd _ hm,
      radialOrderedPath_norm J v w hv hw t]
  · rw [radialExchangePath_eq, ← naturalExchangePlane_map]
    exact ⟨_,hm,rfl⟩
  · rw [radialExchangePath_eq]
    exact registerExchangeLinear_eigen fermionic _
  · intro x y hxy
    rw [radialExchangePath_eq]
    exact naturalExchange_zero_outside fermionic v w _ hm x y hxy
  · intro p
    rw [radialExchangePath_amplitude fermionic J v w hrv hrw hv hw hd t p,
      radialEncodedCoefficient_norm]
    norm_num

/-- A product of any two one-particle waves has zero logical determinant. -/
theorem radialOrderedConcurrence_product (v w : Vertex) (a b : RegisterL2 Vertex) :
    radialOrderedConcurrence v w (registerProduct a b) = 0 := by
  unfold radialOrderedConcurrence radialLogicalConcurrence
  simp only [naturalPairBasis, registerProduct_inner]
  rw [show inner ℂ (naturalRegisterRing v false) a *
      inner ℂ (naturalRegisterRing w false) b *
      (inner ℂ (naturalRegisterRing v true) a * inner ℂ (naturalRegisterRing w true) b) -
      inner ℂ (naturalRegisterRing v false) a *
      inner ℂ (naturalRegisterRing w true) b *
      (inner ℂ (naturalRegisterRing v true) a * inner ℂ (naturalRegisterRing w false) b) =
      0 by ring, norm_zero, mul_zero]

/-- A positive prescribed concurrence excludes a product of the two
one-particle factors, even if those factors were allowed outside the rings. -/
theorem radialOrderedPath_not_product (J : ℝ) (v w : Vertex)
    (hrv : 4 < ‖position v‖) (hrw : 4 < ‖position w‖)
    (hv : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (hw : ∀ n ∈ centralRecurrenceLifts, Admitted (n + w.val) ↔ Admitted n)
    (hJ : 0 < J) (c : ℝ) (hc0 : 0 < c) (hc1 : c ≤ 1) :
    ¬ ∃ a b : RegisterL2 Vertex,
      radialOrderedPath J v w (radialPulseDuration J c) = registerProduct a b := by
  rintro ⟨a,b,he⟩
  have h := radialOrderedPath_reaches J v w hrv hrw hv hw hJ c hc0.le hc1
  rw [he, radialOrderedConcurrence_product] at h
  linarith

/-- The selected single-pulse objective for any two certified disjoint remote
cells, including the actual bosonic and fermionic Hilbert-space states. -/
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
  dsimp only
  refine ⟨radialPulseDuration_nonneg hJ hc0, radialPulseDuration_le hJ, ?_,
    radialOrderedPath_reaches J v w hrv hrw hv hw hJ c hc0 hc1, ?_, ?_, ?_⟩
  · unfold radialOrderedPath
    rw [registerPropagator_zero, radialBalancedInput_initial]
  · intro hc
    exact radialOrderedPath_not_product J v w hrv hrw hv hw hJ c hc hc1
  · intro t
    exact ⟨radialOrderedPath_norm J v w hv hw t,
      radialOrderedPath_mem J v w hrv hrw hv hw t,
      radialOrderedPath_concurrence J v w hrv hrw hv hw t,
      radialOrderedPath_probability J v w hrv hrw hv hw t,
      radialOrderedPath_support J v w hrv hrw hv hw t⟩
  · intro fermionic
    refine ⟨?_,?_,?_⟩
    · unfold radialExchangePath
      rw [registerPropagator_zero, radialBalancedInput_initial]
    · rw [radialExchangePath_concurrence fermionic J v w hrv hrw hv hw hd,
        radialPulseDuration_exact hJ hc0 hc1]
    · intro t
      obtain ⟨hn,hm,hs,ho,hp⟩ :=
        radialExchangePath_properties fermionic J v w hrv hrw hv hw hd t
      exact ⟨hn,hm,radialExchangePath_concurrence fermionic J v w hrv hrw hv hw hd t,
        hs,hp,ho⟩

end
end SpectralGeometry.AmmannBeenker
