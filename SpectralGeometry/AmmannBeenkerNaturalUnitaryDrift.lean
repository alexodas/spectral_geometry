module

public import SpectralGeometry.AmmannBeenkerNaturalUnitaryEuler
public import SpectralGeometry.AmmannBeenkerNaturalFamilyDynamics

public section

/-!
# Free evolution and drift-corrected local gates

The spectator matrix is the actual zero-control natural detuning
trajectory, including its common energy phase. The target gate is
synthesized in the same interaction frame for every input pair.
-/

namespace SpectralGeometry.AmmannBeenker

noncomputable section

/-- Zero physical detuning and zero matching control. -/
@[expose] def naturalFreeMatrix (s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  naturalXAxisMatrix (-1 / 16) s

private theorem naturalFree_phase_star (x : ℝ) :
    star (coordinatedPhase x) = coordinatedPhase (-x) := by
  rw [coordinatedPhase_trig x, coordinatedPhase_trig (-x)]
  apply Complex.ext <;>
    simp [Complex.star_def, Complex.mul_re, Complex.mul_im,
      Real.cos_neg, Real.sin_neg]

private theorem naturalFree_phase_unit (x : ℝ) :
    star (coordinatedPhase x) * coordinatedPhase x = 1 := by
  rw [naturalFree_phase_star, ← coordinatedPhase_add, neg_add_cancel]
  simp [coordinatedPhase]

/-- Both eigenmode phases have modulus one, so free evolution is
unitary even when the natural energies are distinct. -/
theorem naturalFreeMatrix_unitary (s : ℝ) :
    (naturalFreeMatrix s).conjTranspose * naturalFreeMatrix s = 1 := by
  let p := coordinatedPhase (-(naturalPulseEnergy + (-1 / 16)) * s)
  let q := coordinatedPhase (-naturalPulseEnergy * s)
  have hp : star p * p = 1 := naturalFree_phase_unit _
  have hq : star q * q = 1 := naturalFree_phase_unit _
  let a := (p + q) / 2
  let b := (p - q) / 2
  have ha : star a = (star p + star q) / 2 := by
    simp [a, star_add]
  have hb : star b = (star p - star q) / 2 := by
    simp [b, star_sub]
  have hd : star a * a + star b * b = 1 := by
    rw [ha, hb]
    change (star p + star q) / 2 * ((p + q) / 2) +
      (star p - star q) / 2 * ((p - q) / 2) = 1
    calc
      _ = (star p * p + star q * q) / 2 := by ring
      _ = 1 := by rw [hp, hq]; norm_num
  have ho : star a * b + star b * a = 0 := by
    rw [ha, hb]
    change (star p + star q) / 2 * ((p - q) / 2) +
      (star p - star q) / 2 * ((p + q) / 2) = 0
    calc
      _ = (star p * p - star q * q) / 2 := by ring
      _ = 0 := by rw [hp, hq]; norm_num
  have hm : naturalFreeMatrix s = !![a, b; b, a] := rfl
  rw [hm]
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] using hd
  · simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] using ho
  · have hh : star b * a + star a * b = 0 := by rw [add_comm]; exact ho
    simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] using hh
  · have hh : star b * b + star a * a = 1 := by rw [add_comm]; exact hd
    simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] using hh

/-- The free coefficient trajectory solves the actual local equation
with both physical controls zero. -/
theorem naturalFreePair_solvesAt (v : Vertex) (hr : 4 < ‖position v‖)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (w : ℂ × ℂ) (s : ℝ) :
    naturalSolvesAt v.val 0 0
      (fun τ => coordinatedApplyPair (naturalFreeMatrix τ) w.1 w.2) s := by
  have h := naturalPulseX_solvesAt v hr hrec (-1 / 16) w s
  rw [show (1 / 16 : ℝ) + -1 / 16 = 0 by norm_num] at h
  have he : (fun τ => naturalPulseX (-1 / 16) τ w) =
      (fun τ => coordinatedApplyPair (naturalFreeMatrix τ) w.1 w.2) := by
    funext τ
    exact naturalPulseX_eq_matrix (-1 / 16) τ w
  rw [he] at h
  exact h

/-- The free trajectory solves the same family Hamiltonian as the
driven cells, provided this cell's controls vanish. -/
theorem naturalFamily_freePair_solvesAt (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
        n + v.val ≠ m + w.val)
    (δ η : Vertex → ℝ) (v : Vertex) (hv : v ∈ S)
    (hδ : δ v = 0) (hη : η v = 0) (w : ℂ × ℂ) (s : ℝ) :
    naturalFullSolvesAt (naturalFamilyHamiltonian S δ η)
      (fun τ => naturalStateReal v.val
        (coordinatedApplyPair (naturalFreeMatrix τ) w.1 w.2))
      (fun τ => naturalStateImag v.val
        (coordinatedApplyPair (naturalFreeMatrix τ) w.1 w.2)) s := by
  apply naturalFamilySolvesAt_of_local S hp hd δ η v hv
  rw [hδ, hη]
  exact naturalFreePair_solvesAt v (hp v hv).1 (hp v hv).2 w s

/-- In the free interaction frame the driven endpoint is precisely
the requested unitary, up to a single input-independent phase. -/
theorem naturalProtocolMatrix_reaches_relativeUnitary
    (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hu : U.conjTranspose * U = 1) :
    ∃ p t q : ℝ, ∃ z : ℂ, 0 ≤ t ∧ t ≤ Real.pi / 2 ∧ ‖z‖ = 1 ∧
      naturalZAxisMatrix q 1 * naturalXAxisMatrix (-2*t) 1 *
        naturalZAxisMatrix p 1 = z • (naturalFreeMatrix 3 * U) ∧
      (naturalFreeMatrix 3).conjTranspose *
        (naturalZAxisMatrix q 1 * naturalXAxisMatrix (-2*t) 1 *
          naturalZAxisMatrix p 1) = z • U := by
  have hW : (naturalFreeMatrix 3 * U).conjTranspose *
      (naturalFreeMatrix 3 * U) = 1 := by
    rw [Matrix.conjTranspose_mul, ← mul_assoc,
      mul_assoc U.conjTranspose, naturalFreeMatrix_unitary, mul_one, hu]
  obtain ⟨p, t, q, z, ht0, ht1, hz, hM⟩ :=
    naturalProtocolMatrix_reaches_unitary (naturalFreeMatrix 3 * U) hW
  refine ⟨p, t, q, z, ht0, ht1, hz, hM, ?_⟩
  rw [hM, Matrix.mul_smul, ← mul_assoc, naturalFreeMatrix_unitary, one_mul]

/-- The same pulse parameters work for every coefficient pair. The
phase is not allowed to depend on that pair. -/
theorem naturalProtocolPair_reaches_relativeUnitary
    (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hu : U.conjTranspose * U = 1) :
    ∃ p t q : ℝ, ∃ z : ℂ, 0 ≤ t ∧ t ≤ Real.pi / 2 ∧ ‖z‖ = 1 ∧
      ∀ w : ℂ × ℂ, naturalProtocolPair p t q w 3 =
        coordinatedApplyPair (z • (naturalFreeMatrix 3 * U)) w.1 w.2 := by
  obtain ⟨p, t, q, z, ht0, ht1, hz, hM, _⟩ :=
    naturalProtocolMatrix_reaches_relativeUnitary U hu
  refine ⟨p, t, q, z, ht0, ht1, hz, ?_⟩
  intro w
  rw [naturalProtocol_final]
  simp only [naturalPulseX_eq_matrix, naturalPulseZ_eq_matrix]
  rw [coordinatedApplyPair_mul, coordinatedApplyPair_mul, hM]

end
end SpectralGeometry.AmmannBeenker
