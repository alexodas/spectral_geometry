module

public import SpectralGeometry.AmmannBeenkerRadialEncodedAction
public import SpectralGeometry.AmmannBeenkerTensorRegisterExactPreparation

public section

/-!
# Full-space phase evolution of the balanced compact pair

Each of the four encoded modes is an eigenvector of the actual
interacting Hamiltonian. The operator exponential therefore produces
a scalar phase on each mode, including the original free energies.
-/

namespace SpectralGeometry.AmmannBeenker

noncomputable section

open scoped Classical BigOperators InnerProductSpace

/-- Scalar phase associated with a real energy. -/
@[expose] def radialEnergyPhase (E t : ℝ) : ℂ :=
  NormedSpace.exp ((t : ℂ) * (-Complex.I) * (E : ℂ))

/-- The eigenvector exponential identity on the full Hilbert space. -/
theorem registerPropagator_eigen {α : Type*}
    (h : RegisterL2 α →L[ℂ] RegisterL2 α) (f : RegisterL2 α)
    (E : ℝ) (he : h f = (E : ℂ) • f) (t : ℝ) :
    registerPropagator h t f = radialEnergyPhase E t • f := by
  let G : RegisterL2 α →L[ℂ] RegisterL2 α := t • registerGenerator h
  let z : ℂ := (t : ℂ) * (-Complex.I) * (E : ℂ)
  have hg : G f = z • f := by
    change (t : ℂ) • ((-Complex.I) • h f) = _
    rw [he, smul_smul, smul_smul]
  have hp (n : ℕ) : (G ^ n) f = z ^ n • f := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ']
      change G ((G ^ n) f) = _
      rw [ih, map_smul, hg, smul_smul, pow_succ]
  let L := ContinuousLinearMap.apply ℂ (RegisterL2 α) f
  let K : ℂ →L[ℂ] RegisterL2 α := (ContinuousLinearMap.id ℂ ℂ).smulRight f
  change NormedSpace.exp G f = NormedSpace.exp z • f
  rw [NormedSpace.exp_eq_tsum ℂ, NormedSpace.exp_eq_tsum ℂ]
  change L (∑' n : ℕ, ((Nat.factorial n : ℂ)⁻¹) • G ^ n) =
    K (∑' n : ℕ, ((Nat.factorial n : ℂ)⁻¹) • z ^ n)
  rw [L.map_tsum (NormedSpace.expSeries_summable' (𝕂 := ℂ) G),
    K.map_tsum (NormedSpace.expSeries_summable' (𝕂 := ℂ) z)]
  apply tsum_congr
  intro n
  rw [map_smul, map_smul]
  change ((Nat.factorial n : ℂ)⁻¹) • (G ^ n) f =
    ((Nat.factorial n : ℂ)⁻¹) • (z ^ n • f)
  rw [hp]

theorem radialEnergyPhase_norm (E t : ℝ) : ‖radialEnergyPhase E t‖ = 1 := by
  have h : NormedSpace.exp ((t : ℂ) * (-Complex.I) * (E : ℂ)) =
      Complex.exp ((t : ℂ) * (-Complex.I) * (E : ℂ)) := by
    rw [Complex.exp_eq_exp_ℂ]
  unfold radialEnergyPhase
  rw [h, Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im]

/-- Balanced input, with all four logical amplitudes equal to one half. -/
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
  unfold radialOrderedPath radialBalancedInput
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [map_smul, registerPropagator_eigen _ _ _
    (naturalRadialPairHamiltonian_basis J v w hrv hrw hv hw p) t, smul_smul]
  rfl

theorem radialEncodedCoefficient_norm (J : ℝ) (v w : Vertex)
    (t : ℝ) (p : Bool × Bool) : ‖radialEncodedCoefficient J v w t p‖ = 1 / 2 := by
  unfold radialEncodedCoefficient
  rw [norm_mul, radialEnergyPhase_norm, mul_one]
  norm_num

theorem radialBalancedInput_mem (v w : Vertex) :
    radialBalancedInput v w ∈ naturalPairPlane v w := by
  unfold radialBalancedInput
  exact (naturalPairPlane v w).sum_mem
    (fun p _ => (naturalPairPlane v w).smul_mem _ (naturalPairBasis_mem v w p))

/-- Recover coefficients by the actual orthonormal logical mode measurements. -/
theorem radialPairBasis_amplitude (v w : Vertex)
    (hv : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (hw : ∀ n ∈ centralRecurrenceLifts, Admitted (n + w.val) ↔ Admitted n)
    (a : Bool × Bool → ℂ) (p : Bool × Bool) :
    inner ℂ (naturalPairBasis v w p)
      (∑ q : Bool × Bool, a q • naturalPairBasis v w q) = a p := by
  have ho := orthonormal_iff_ite.mp (naturalPairBasis_orthonormal v w hv hw)
  rw [inner_sum]
  simp only [inner_smul_right, ho]
  rw [Finset.sum_eq_single p]
  · simp
  · intro q hq hne
    simp [Ne.symm hne]
  · simp

theorem radialBalancedInput_norm (v w : Vertex)
    (hv : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (hw : ∀ n ∈ centralRecurrenceLifts, Admitted (n + w.val) ↔ Admitted n) :
    ‖radialBalancedInput v w‖ = 1 := by
  have hs : inner ℂ (radialBalancedInput v w) (radialBalancedInput v w) = 1 := by
    have h : inner ℂ (radialBalancedInput v w) (radialBalancedInput v w) =
        inner ℂ (∑ p : Bool × Bool, (1 / 2 : ℂ) • naturalPairBasis v w p)
          (radialBalancedInput v w) := rfl
    rw [h]
    rw [sum_inner]
    simp only [inner_smul_left, radialBalancedInput,
      radialPairBasis_amplitude v w hv hw]
    have hc : (starRingEnd ℂ) (2 : ℂ) = 2 := by
      rw [show (2 : ℂ) = 1 + 1 by norm_num]
      simp only [map_add, map_one]
    norm_num [Finset.sum_const, Fintype.card_prod] <;> rw [hc] <;> norm_num
  have hn := norm_sq_eq_re_inner (𝕜 := ℂ) (radialBalancedInput v w)
  have hn' : ‖radialBalancedInput v w‖ ^ 2 = (1 : ℝ) ^ 2 := by
    rw [hn, hs]
    norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hn'

theorem radialOrderedPath_norm (J : ℝ) (v w : Vertex)
    (hv : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (hw : ∀ n ∈ centralRecurrenceLifts, Admitted (n + w.val) ↔ Admitted n)
    (t : ℝ) : ‖radialOrderedPath J v w t‖ = 1 := by
  unfold radialOrderedPath
  rw [registerPropagator_norm _ (naturalRadialPairHamiltonian_selfAdjoint J _),
    radialBalancedInput_norm v w hv hw]

theorem radialOrderedPath_mem (J : ℝ) (v w : Vertex)
    (hrv : 4 < ‖position v‖) (hrw : 4 < ‖position w‖)
    (hv : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (hw : ∀ n ∈ centralRecurrenceLifts, Admitted (n + w.val) ↔ Admitted n)
    (t : ℝ) : radialOrderedPath J v w t ∈ naturalPairPlane v w :=
  registerPropagator_mem _ _ (naturalPairPlane_closed v w)
    (fun f hf => naturalRadialPairPlane_invariant J v w hrv hrw hv hw f hf)
    _ (radialBalancedInput_mem v w) t

theorem radialOrderedPath_amplitude (J : ℝ) (v w : Vertex)
    (hrv : 4 < ‖position v‖) (hrw : 4 < ‖position w‖)
    (hv : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (hw : ∀ n ∈ centralRecurrenceLifts, Admitted (n + w.val) ↔ Admitted n)
    (t : ℝ) (p : Bool × Bool) :
    inner ℂ (naturalPairBasis v w p) (radialOrderedPath J v w t) =
      radialEncodedCoefficient J v w t p := by
  rw [radialOrderedPath_expansion J v w hrv hrw hv hw t,
    radialPairBasis_amplitude v w hv hw]

theorem radialOrderedPath_probability (J : ℝ) (v w : Vertex)
    (hrv : 4 < ‖position v‖) (hrw : 4 < ‖position w‖)
    (hv : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (hw : ∀ n ∈ centralRecurrenceLifts, Admitted (n + w.val) ↔ Admitted n)
    (t : ℝ) (p : Bool × Bool) :
    ‖inner ℂ (naturalPairBasis v w p) (radialOrderedPath J v w t)‖ ^ 2 = 1 / 4 := by
  rw [radialOrderedPath_amplitude J v w hrv hrw hv hw t p,
    radialEncodedCoefficient_norm]
  norm_num

theorem radialOrderedPath_support (J : ℝ) (v w : Vertex)
    (hrv : 4 < ‖position v‖) (hrw : 4 < ‖position w‖)
    (hv : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (hw : ∀ n ∈ centralRecurrenceLifts, Admitted (n + w.val) ↔ Admitted n)
    (t : ℝ) (x y : Vertex)
    (hxy : ¬ (naturalRegisterCell v x ∧ naturalRegisterCell w y)) :
    radialOrderedPath J v w t (x,y) = 0 :=
  naturalPairPlane_zero_outside v w _ (radialOrderedPath_mem J v w hrv hrw hv hw t)
    x y hxy

end
end SpectralGeometry.AmmannBeenker
