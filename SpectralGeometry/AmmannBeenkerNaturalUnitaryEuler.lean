module

public import SpectralGeometry.AmmannBeenkerNaturalExactPreparation

public section

/-!
# Exact Euler synthesis of a special-unitary logical matrix

The first column alone is sufficient only after the determinant-one
condition fixes the second column. This module proves an operator
identity rather than reachability from one known vector.
-/

namespace SpectralGeometry.AmmannBeenker

noncomputable section

private theorem unitaryEuler_phase_star (x : ℝ) :
    star (coordinatedPhase x) = coordinatedPhase (-x) := by
  rw [coordinatedPhase_trig x, coordinatedPhase_trig (-x)]
  apply Complex.ext <;>
    simp [Complex.star_def, Complex.mul_re, Complex.mul_im,
      Real.cos_neg, Real.sin_neg]

/-- The second column of the actual Euler rotation is determined by the
first, with the special-unitary conjugation signs. -/
theorem coordinatedEuler_second_column (p t q : ℝ) :
    let M := coordinatedRotationZ q * coordinatedRotationX t * coordinatedRotationZ p
    M 0 1 = -star (M 1 0) ∧ M 1 1 = star (M 0 0) := by
  dsimp only
  rw [(coordinatedEuler_dark_column p t q).1,
    (coordinatedEuler_dark_column p t q).2]
  have hs : star (Real.sin t : ℂ) = (Real.sin t : ℂ) := by
    apply Complex.ext <;> simp [Complex.star_def]
  have hc : star (Real.cos t : ℂ) = (Real.cos t : ℂ) := by
    apply Complex.ext <;> simp [Complex.star_def]
  have hi : star Complex.I = -Complex.I := by
    apply Complex.ext <;> simp [Complex.star_def]
  constructor
  · have h : coordinatedPhase (-(p - q)) =
        coordinatedPhase q * coordinatedPhase (-p) := by
      rw [← coordinatedPhase_add]
      congr 1
      ring
    have hm : (coordinatedRotationZ q * coordinatedRotationX t *
        coordinatedRotationZ p) 0 1 =
        coordinatedPhase q * (Complex.I * (Real.sin t : ℂ)) *
          coordinatedPhase (-p) := by
      simp [coordinatedRotationZ, coordinatedRotationX, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hm]
    simp only [star_mul, unitaryEuler_phase_star, h, hs, hi]
    ring
  · have h : coordinatedPhase (-(p + q)) =
        coordinatedPhase (-q) * coordinatedPhase (-p) := by
      rw [← coordinatedPhase_add]
      congr 1
      ring
    have hm : (coordinatedRotationZ q * coordinatedRotationX t *
        coordinatedRotationZ p) 1 1 =
        coordinatedPhase (-q) * (Real.cos t : ℂ) *
          coordinatedPhase (-p) := by
      simp [coordinatedRotationZ, coordinatedRotationX, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hm]
    simp only [star_mul, unitaryEuler_phase_star, h, hc]
    ring

/-- A special-unitary two-by-two matrix has a normalized first column,
and its second column is fixed by the determinant-one condition. -/
theorem coordinatedSpecialUnitary_columns
    (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hu : U.conjTranspose * U = 1) (hd : U.det = 1) :
    ‖U 0 0‖ ^ 2 + ‖U 1 0‖ ^ 2 = 1 ∧
      U 0 1 = -star (U 1 0) ∧ U 1 1 = star (U 0 0) := by
  let a := U 0 0
  let b := U 1 0
  let c := U 0 1
  let d := U 1 1
  have hn : star a * a + star b * b = 1 := by
    simpa [a, b, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
      using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) hu
  have ho : star a * c + star b * d = 0 := by
    simpa [a, b, c, d, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
      using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) hu
  have hdet : a * d - c * b = 1 := by
    simpa [a, b, c, d, Matrix.det_fin_two] using hd
  change ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 ∧ c = -star b ∧ d = star a
  refine ⟨?_, ?_, ?_⟩
  · have hr := congrArg Complex.re hn
    simp [Complex.star_def, Complex.mul_re] at hr
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    nlinarith
  · calc
      c = c * (star a * a + star b * b) := by rw [hn, mul_one]
      _ = a * (star a * c + star b * d) - star b * (a * d - c * b) := by ring
      _ = -star b := by rw [ho, hdet]; ring
  · calc
      d = d * (star a * a + star b * b) := by rw [hn, mul_one]
      _ = star a * (a * d - c * b) + b * (star a * c + star b * d) := by ring
      _ = star a := by rw [ho, hdet]; ring

/-- Exact Z-X-Z synthesis on the whole two-dimensional space. -/
theorem coordinatedEuler_reaches_specialUnitary
    (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hu : U.conjTranspose * U = 1) (hd : U.det = 1) :
    ∃ p t q : ℝ, 0 ≤ t ∧ t ≤ Real.pi / 2 ∧
      coordinatedRotationZ q * coordinatedRotationX t * coordinatedRotationZ p = U := by
  obtain ⟨hn, hc, hD⟩ := coordinatedSpecialUnitary_columns U hu hd
  obtain ⟨p, t, q, ht0, ht1, ha, hb⟩ :=
    coordinatedEuler_reaches_from_dark (U 0 0) (U 1 0) hn
  obtain ⟨h01, h11⟩ := coordinatedEuler_second_column p t q
  refine ⟨p, t, q, ht0, ht1, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j
  · exact ha
  · exact h01.trans ((congrArg (fun z : ℂ => -star z) hb).trans hc.symm)
  · exact hb
  · exact h11.trans ((congrArg (fun z : ℂ => star z) ha).trans hD.symm)

/-- The physical unit-duration pulse matrices realize every special-unitary
matrix up to the explicitly retained scalar phase. -/
theorem naturalProtocolMatrix_reaches_specialUnitary
    (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hu : U.conjTranspose * U = 1) (hd : U.det = 1) :
    ∃ p t q : ℝ, 0 ≤ t ∧ t ≤ Real.pi / 2 ∧
      ‖coordinatedPhase (naturalProtocolAngle p t q)‖ = 1 ∧
      naturalZAxisMatrix q 1 * naturalXAxisMatrix (-2*t) 1 *
        naturalZAxisMatrix p 1 =
        coordinatedPhase (naturalProtocolAngle p t q) • U := by
  obtain ⟨p, t, q, h0, h1, hU⟩ := coordinatedEuler_reaches_specialUnitary U hu hd
  refine ⟨p, t, q, h0, h1, naturalProtocolPhase_norm p t q, ?_⟩
  rw [naturalProtocolMatrix_rotation, hU]

end
end SpectralGeometry.AmmannBeenker
