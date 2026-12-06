module

public import SpectralGeometry.AmmannBeenkerRadialPhaseEvolution
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

public section

/-!
# Exact logical concurrence of the radial pulse

The determinant of the measured two-qubit coefficient matrix gives
the pure-state concurrence. Additive one-particle energies cancel
from its modulus, leaving the interaction phase alone.
-/

namespace SpectralGeometry.AmmannBeenker

noncomputable section

open scoped Classical BigOperators InnerProductSpace

theorem radialEnergyPhase_eq_exp (E t : ℝ) :
    radialEnergyPhase E t = Complex.exp ((t : ℂ) * (-Complex.I) * (E : ℂ)) := by
  unfold radialEnergyPhase
  rw [Complex.exp_eq_exp_ℂ]

theorem radialEnergyPhase_add (E F t : ℝ) :
    radialEnergyPhase (E + F) t = radialEnergyPhase E t * radialEnergyPhase F t := by
  simp only [radialEnergyPhase_eq_exp, Complex.ofReal_add]
  rw [mul_add, Complex.exp_add]

theorem radialEnergyPhase_difference_norm (E t : ℝ) :
    ‖radialEnergyPhase E t - radialEnergyPhase (-E) t‖ =
      2 * |Real.sin (t * E)| := by
  have he : radialEnergyPhase E t - radialEnergyPhase (-E) t =
      (-2 : ℂ) * Complex.I * (Real.sin (t * E) : ℂ) := by
    simp only [radialEnergyPhase_eq_exp]
    apply Complex.ext
    · simp [Complex.sub_re, Complex.exp_re, Complex.mul_re, Complex.mul_im,
        Real.cos_neg, neg_mul, mul_neg, ← Complex.ofReal_mul]
    · simp [Complex.sub_im, Complex.exp_im, Complex.mul_re, Complex.mul_im,
        Real.sin_neg, neg_mul, mul_neg, ← Complex.ofReal_mul, Complex.sin_ofReal_re]
      <;> ring
  rw [he, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
  norm_num

/-- Pure-state concurrence in the cell-labelled logical factors. -/
@[expose] def radialLogicalConcurrence (a : Bool × Bool → ℂ) : ℝ :=
  2 * ‖a (false,false) * a (true,true) - a (false,true) * a (true,false)‖

theorem radialEncodedCoefficient_concurrence (J : ℝ) (v w : Vertex) (t : ℝ) :
    radialLogicalConcurrence (radialEncodedCoefficient J v w t) =
      |Real.sin (2 * J * t)| := by
  let u := J * radialParity v.val * radialParity w.val
  let e := 2 * (radialRingEnergy false + radialRingEnergy true)
  have haa : radialLogicalEnergy J v w (false,false) +
      radialLogicalEnergy J v w (true,true) = e + 2 * u := by
    simp only [radialLogicalEnergy, radialLogicalWeight, radialRingSign,
      Prod.fst, Prod.snd, Bool.false_eq_true, ite_false, ite_true]
    dsimp [e,u]
    ring
  have hab : radialLogicalEnergy J v w (false,true) +
      radialLogicalEnergy J v w (true,false) = e + -(2 * u) := by
    simp only [radialLogicalEnergy, radialLogicalWeight, radialRingSign,
      Prod.fst, Prod.snd, Bool.false_eq_true, ite_false, ite_true]
    dsimp [e,u]
    ring
  have hdet : radialEncodedCoefficient J v w t (false,false) *
      radialEncodedCoefficient J v w t (true,true) -
      radialEncodedCoefficient J v w t (false,true) *
      radialEncodedCoefficient J v w t (true,false) =
        (1 / 4 : ℂ) * radialEnergyPhase e t *
          (radialEnergyPhase (2 * u) t - radialEnergyPhase (-(2 * u)) t) := by
    unfold radialEncodedCoefficient
    calc
      _ = (1 / 4 : ℂ) *
          (radialEnergyPhase (radialLogicalEnergy J v w (false,false) +
            radialLogicalEnergy J v w (true,true)) t -
           radialEnergyPhase (radialLogicalEnergy J v w (false,true) +
            radialLogicalEnergy J v w (true,false)) t) := by
        simp only [radialEnergyPhase_add]
        ring
      _ = _ := by
        rw [haa, hab, radialEnergyPhase_add, radialEnergyPhase_add]
        ring
  unfold radialLogicalConcurrence
  rw [hdet, norm_mul, norm_mul, radialEnergyPhase_norm,
    radialEnergyPhase_difference_norm]
  have hquarter : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
  rw [hquarter]
  have hs : |Real.sin (t * (2 * u))| = |Real.sin (2 * J * t)| := by
    rcases radialParity_cases v.val with hv | hv <;>
      rcases radialParity_cases w.val with hw | hw
    all_goals dsimp [u]; rw [hv,hw]
    all_goals first
      | rw [show t * (2 * (J * 1 * 1)) = 2 * J * t by ring]
      | rw [show t * (2 * (J * (-1) * (-1))) = 2 * J * t by ring]
      | rw [show t * (2 * (J * 1 * (-1))) = -(2 * J * t) by ring, Real.sin_neg, abs_neg]
      | rw [show t * (2 * (J * (-1) * 1)) = -(2 * J * t) by ring, Real.sin_neg, abs_neg]
  rw [hs]
  ring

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
  unfold radialOrderedConcurrence
  have he : (fun p => inner ℂ (naturalPairBasis v w p) (radialOrderedPath J v w t)) =
      radialEncodedCoefficient J v w t := by
    funext p
    exact radialOrderedPath_amplitude J v w hrv hrw hv hw t p
  rw [he, radialEncodedCoefficient_concurrence]

@[expose] def radialPulseDuration (J c : ℝ) : ℝ :=
  Real.arcsin c / (2 * J)

theorem radialPulseDuration_nonneg {J c : ℝ} (hJ : 0 < J) (hc : 0 ≤ c) :
    0 ≤ radialPulseDuration J c :=
  div_nonneg (Real.arcsin_nonneg.mpr hc) (by positivity)

theorem radialPulseDuration_le {J c : ℝ} (hJ : 0 < J) :
    radialPulseDuration J c ≤ Real.pi / (4 * J) := by
  unfold radialPulseDuration
  calc
    _ ≤ (Real.pi / 2) / (2 * J) :=
      div_le_div_of_nonneg_right (Real.arcsin_le_pi_div_two c) (by positivity)
    _ = _ := by ring

theorem radialPulseDuration_exact {J c : ℝ} (hJ : 0 < J)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    |Real.sin (2 * J * radialPulseDuration J c)| = c := by
  have he : 2 * J * radialPulseDuration J c = Real.arcsin c := by
    unfold radialPulseDuration
    field_simp [ne_of_gt hJ]
  rw [he, Real.sin_arcsin (by linarith) hc1, abs_of_nonneg hc0]

theorem radialOrderedPath_reaches (J : ℝ) (v w : Vertex)
    (hrv : 4 < ‖position v‖) (hrw : 4 < ‖position w‖)
    (hv : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (hw : ∀ n ∈ centralRecurrenceLifts, Admitted (n + w.val) ↔ Admitted n)
    (hJ : 0 < J) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    radialOrderedConcurrence v w (radialOrderedPath J v w (radialPulseDuration J c)) = c := by
  rw [radialOrderedPath_concurrence J v w hrv hrw hv hw,
    radialPulseDuration_exact hJ hc0 hc1]

/-- The balanced input is the already available product of dark modes. -/
theorem radialBalancedInput_initial (v w : Vertex) :
    radialBalancedInput v w = naturalRegisterInitial v w := by
  let c : ℝ := Real.sqrt 8 / 4
  have hc : (c : ℂ) * (c : ℂ) = 1 / 2 := by
    have h : c ^ 2 = 1 / 2 := by
      dsimp [c]
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)]
      norm_num
    rw [← Complex.ofReal_mul, ← pow_two, h]
    norm_num
  have hd (x : Vertex) : registerRealEmbed (naturalRemoteDark x.val) =
      (c : ℂ) • naturalRegisterRing x false + (c : ℂ) • naturalRegisterRing x true := by
    have h := naturalRegisterState_ring x 1 0
    rw [naturalRegisterState_embed] at h
    simpa [c] using h
  unfold naturalRegisterInitial
  rw [hd v, hd w, registerProduct_add_left, registerProduct_add_right,
    registerProduct_add_right]
  simp only [registerProduct_smul_left, registerProduct_smul_right, smul_smul, hc]
  unfold radialBalancedInput
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, naturalPairBasis]
  abel

end
end SpectralGeometry.AmmannBeenker
