module

public import SpectralGeometry.AmmannBeenkerFiniteRegisterExchangeGate
public import SpectralGeometry.AmmannBeenkerNaturalControlNorms

public section

/-!
# Uniform local resources for exact selective gates

Bounded Euler choices are propagated through the actual endpoint
proof for all three particle statistics. The controls are supported
on one cell with two channels, with a fixed three-unit duration.
The one-particle perturbation norm is uniformly bounded; no uniform
bound on the full many-particle Hamiltonian is asserted.
-/

namespace SpectralGeometry.AmmannBeenker

noncomputable section

open scoped Classical BigOperators

theorem coordinatedEuler_reaches_from_dark_bounded (a b : ℂ)
    (hn : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    ∃ p t q : ℝ, |p| ≤ Real.pi ∧ |q| ≤ Real.pi ∧ 0 ≤ t ∧ t ≤ Real.pi / 2 ∧
      (coordinatedRotationZ q * coordinatedRotationX t * coordinatedRotationZ p) 0 0 = a ∧
      (coordinatedRotationZ q * coordinatedRotationX t * coordinatedRotationZ p) 1 0 = b := by
  let u := Complex.arg a
  let v := Complex.arg (-Complex.I * b)
  let t := Real.arccos ‖a‖
  have hle : ‖a‖ ≤ 1 := by
    nlinarith [norm_nonneg a, sq_nonneg ‖b‖]
  have hcos : Real.cos t = ‖a‖ := by
    exact Real.cos_arccos (by linarith [norm_nonneg a]) hle
  have hsin : Real.sin t = ‖b‖ := by
    dsimp [t]
    rw [Real.sin_arccos, show 1 - ‖a‖ ^ 2 = ‖b‖ ^ 2 by linarith,
      Real.sqrt_sq (norm_nonneg b)]
  have ha : (‖a‖ : ℂ) * coordinatedPhase u = a := by
    exact Complex.norm_mul_exp_arg_mul_I a
  have hbNorm : ‖-Complex.I * b‖ = ‖b‖ := by simp [norm_mul]
  have hb : (‖b‖ : ℂ) * coordinatedPhase v = -Complex.I * b := by
    simpa only [v, coordinatedPhase, hbNorm] using
      (Complex.norm_mul_exp_arg_mul_I (-Complex.I * b))
  have hu₁ : -Real.pi < u := Complex.neg_pi_lt_arg a
  have hu₂ : u ≤ Real.pi := Complex.arg_le_pi a
  have hv₁ : -Real.pi < v := Complex.neg_pi_lt_arg (-Complex.I * b)
  have hv₂ : v ≤ Real.pi := Complex.arg_le_pi (-Complex.I * b)
  have hp : |(u + v) / 2| ≤ Real.pi := abs_le.mpr ⟨by linarith, by linarith⟩
  have hq : |(u - v) / 2| ≤ Real.pi := abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨(u + v) / 2, t, (u - v) / 2, hp, hq, Real.arccos_nonneg _,
    Real.arccos_le_pi_div_two.mpr (norm_nonneg a), ?_, ?_⟩
  · rw [(coordinatedEuler_dark_column _ _ _).1, hcos,
      show (u + v) / 2 + (u - v) / 2 = u by ring, ha]
  · rw [(coordinatedEuler_dark_column _ _ _).2, hsin,
      show (u + v) / 2 - (u - v) / 2 = v by ring,
      mul_assoc, hb]
    calc
      Complex.I * (-Complex.I * b) = -(Complex.I * Complex.I) * b := by ring
      _ = b := by rw [Complex.I_mul_I]; ring

theorem coordinatedEuler_reaches_specialUnitary_bounded
    (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hu : U.conjTranspose * U = 1) (hd : U.det = 1) :
    ∃ p t q : ℝ, |p| ≤ Real.pi ∧ |q| ≤ Real.pi ∧ 0 ≤ t ∧ t ≤ Real.pi / 2 ∧
      coordinatedRotationZ q * coordinatedRotationX t * coordinatedRotationZ p = U := by
  obtain ⟨hn, hc, hD⟩ := coordinatedSpecialUnitary_columns U hu hd
  obtain ⟨p, t, q, hpBound, hqBound, ht0, ht1, ha, hb⟩ :=
    coordinatedEuler_reaches_from_dark_bounded (U 0 0) (U 1 0) hn
  obtain ⟨h01, h11⟩ := coordinatedEuler_second_column p t q
  refine ⟨p, t, q, hpBound, hqBound, ht0, ht1, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j
  · exact ha
  · exact h01.trans ((congrArg (fun z : ℂ => -star z) hb).trans hc.symm)
  · exact hb
  · exact h11.trans ((congrArg (fun z : ℂ => star z) ha).trans hD.symm)

theorem naturalProtocolMatrix_reaches_specialUnitary_bounded
    (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hu : U.conjTranspose * U = 1) (hd : U.det = 1) :
    ∃ p t q : ℝ, |p| ≤ Real.pi ∧ |q| ≤ Real.pi ∧ 0 ≤ t ∧ t ≤ Real.pi / 2 ∧
      ‖coordinatedPhase (naturalProtocolAngle p t q)‖ = 1 ∧
      naturalZAxisMatrix q 1 * naturalXAxisMatrix (-2*t) 1 *
        naturalZAxisMatrix p 1 =
        coordinatedPhase (naturalProtocolAngle p t q) • U := by
  obtain ⟨p, t, q, hpBound, hqBound, h0, h1, hU⟩ := coordinatedEuler_reaches_specialUnitary_bounded U hu hd
  refine ⟨p, t, q, hpBound, hqBound, h0, h1, naturalProtocolPhase_norm p t q, ?_⟩
  rw [naturalProtocolMatrix_rotation, hU]

theorem naturalProtocolMatrix_reaches_unitary_bounded
    (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hu : U.conjTranspose * U = 1) :
    ∃ p t q : ℝ, ∃ z : ℂ, |p| ≤ Real.pi ∧ |q| ≤ Real.pi ∧ 0 ≤ t ∧ t ≤ Real.pi / 2 ∧ ‖z‖ = 1 ∧
      naturalZAxisMatrix q 1 * naturalXAxisMatrix (-2*t) 1 *
        naturalZAxisMatrix p 1 = z • U := by
  obtain ⟨z, hz, hu', hd'⟩ := coordinatedUnitary_phase_normalization U hu
  obtain ⟨p, t, q, hpBound, hqBound, ht0, ht1, hp, hM⟩ :=
    naturalProtocolMatrix_reaches_specialUnitary_bounded (z • U) hu' hd'
  refine ⟨p, t, q, coordinatedPhase (naturalProtocolAngle p t q) * z,
    hpBound, hqBound, ht0, ht1, ?_, ?_⟩
  · rw [norm_mul, hp, hz, one_mul]
  · rw [hM, smul_smul]

theorem naturalProtocolMatrix_reaches_relativeUnitary_bounded
    (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hu : U.conjTranspose * U = 1) :
    ∃ p t q : ℝ, ∃ z : ℂ, |p| ≤ Real.pi ∧ |q| ≤ Real.pi ∧ 0 ≤ t ∧ t ≤ Real.pi / 2 ∧ ‖z‖ = 1 ∧
      naturalZAxisMatrix q 1 * naturalXAxisMatrix (-2*t) 1 *
        naturalZAxisMatrix p 1 = z • (naturalFreeMatrix 3 * U) ∧
      (naturalFreeMatrix 3).conjTranspose *
        (naturalZAxisMatrix q 1 * naturalXAxisMatrix (-2*t) 1 *
          naturalZAxisMatrix p 1) = z • U := by
  have hW : (naturalFreeMatrix 3 * U).conjTranspose *
      (naturalFreeMatrix 3 * U) = 1 := by
    rw [Matrix.conjTranspose_mul, ← mul_assoc,
      mul_assoc U.conjTranspose, naturalFreeMatrix_unitary, mul_one, hu]
  obtain ⟨p, t, q, z, hpBound, hqBound, ht0, ht1, hz, hM⟩ :=
    naturalProtocolMatrix_reaches_unitary_bounded (naturalFreeMatrix 3 * U) hW
  refine ⟨p, t, q, z, hpBound, hqBound, ht0, ht1, hz, hM, ?_⟩
  rw [hM, Matrix.mul_smul, ← mul_assoc, naturalFreeMatrix_unitary, one_mul]

theorem naturalProtocolPair_reaches_relativeUnitary_bounded
    (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hu : U.conjTranspose * U = 1) :
    ∃ p t q : ℝ, ∃ z : ℂ, |p| ≤ Real.pi ∧ |q| ≤ Real.pi ∧ 0 ≤ t ∧ t ≤ Real.pi / 2 ∧ ‖z‖ = 1 ∧
      ∀ w : ℂ × ℂ, naturalProtocolPair p t q w 3 =
        coordinatedApplyPair (z • (naturalFreeMatrix 3 * U)) w.1 w.2 := by
  obtain ⟨p, t, q, z, hpBound, hqBound, ht0, ht1, hz, hM, _⟩ :=
    naturalProtocolMatrix_reaches_relativeUnitary_bounded U hu
  refine ⟨p, t, q, z, hpBound, hqBound, ht0, ht1, hz, ?_⟩
  intro w
  rw [naturalProtocol_final]
  simp only [naturalPulseX_eq_matrix, naturalPulseZ_eq_matrix]
  rw [coordinatedApplyPair_mul, coordinatedApplyPair_mul, hM]

theorem naturalSelectedRegister_exact_gate_bounded (n : ℕ) (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ m ∈ centralRecurrenceLifts, Admitted (m + v.val) ↔ Admitted m)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts,
        m + v.val ≠ k + w.val)
    (v : Fin (n + 1) → Vertex) (hv : ∀ j, v j ∈ S)
    (hinj : Function.Injective v) (j : Fin (n + 1))
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hu : U.conjTranspose * U = 1) :
    ∃ p θ q : ℝ, ∃ z : ℂ, |p| ≤ Real.pi ∧ |q| ≤ Real.pi ∧ 0 ≤ θ ∧ θ ≤ Real.pi / 2 ∧ ‖z‖ = 1 ∧
      ∀ c : (Fin (n + 1) → Bool) → ℂ,
        naturalSelectedRegisterProtocol n S (v j) p θ q
          (∑ b, c b • registerFiniteBasis n (fun k => naturalRegisterRing (v k)) b) 3 =
        z • ∑ b, c b • registerNonemptyProduct n (fun k =>
          naturalSelectedIdealFactor (v j) (v k) U (naturalRingCoefficients (b k))) := by
  obtain ⟨p, θ, q, z, hpBound, hqBound, ht0, ht1, hz, he⟩ :=
    naturalProtocolPair_reaches_relativeUnitary_bounded U hu
  refine ⟨p, θ, q, z, hpBound, hqBound, ht0, ht1, hz, ?_⟩
  intro c
  rw [naturalSelectedRegisterProtocol_expansion n S v (v j) p θ q c 3
    (by norm_num) le_rfl, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro b _
  have hprod :
      registerNonemptyProduct n (fun k =>
        registerThreePulse (naturalSelectedFirst S (v j) p)
          (naturalSelectedSecond S (v j) θ) (naturalSelectedThird S (v j) q)
          (naturalRegisterRing (v k) (b k)) 3) =
      z • registerNonemptyProduct n (fun k =>
        naturalSelectedIdealFactor (v j) (v k) U (naturalRingCoefficients (b k))) := by
    have hf : (fun k => registerThreePulse (naturalSelectedFirst S (v j) p)
          (naturalSelectedSecond S (v j) θ) (naturalSelectedThird S (v j) q)
          (naturalRegisterRing (v k) (b k)) 3) =
        (fun k => (if v k = v j then z else 1) •
          naturalSelectedIdealFactor (v j) (v k) U (naturalRingCoefficients (b k))) := by
      funext k
      rw [← naturalRingCoefficients_state (v k) (b k)]
      exact naturalSelectedLocal_endpoint S hp hd (v j) (v k) (hv k) p θ q z U he _
    rw [hf, registerNonemptyProduct_phase, naturalSelectedPhase_product n v hinj j z]
  rw [hprod, smul_smul, smul_smul, mul_comm (c b) z]

theorem naturalSelectedRegister_operator_identity_bounded (n : ℕ) (S : Finset Vertex)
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
          ‖naturalSelectedRegisterProtocol n S (v j) p θ q f t‖ = ‖f‖) := by
  obtain ⟨p, θ, q, z, hpBound, hqBound, ht0, ht1, hz, he⟩ :=
    naturalSelectedRegister_exact_gate_bounded n S hp hd v hv hinj j U hu
  refine ⟨p, θ, q, z, hpBound, hqBound, ht0, ht1, hz, ?_, ?_⟩
  · intro c
    rw [he c, naturalSelectedGateVector_free n S hp hd v hv (v j) U c]
  · intro f hf t
    refine ⟨naturalSelectedRegisterProtocol_mem n S hp hd v hv (v j) p θ q f hf t, ?_⟩
    exact registerThreePulse_norm _ _ _
      (registerNonemptyHamiltonian_selfAdjoint _
        (naturalComplexFamilyHamiltonian_selfAdjoint _ _ _) n)
      (registerNonemptyHamiltonian_selfAdjoint _
        (naturalComplexFamilyHamiltonian_selfAdjoint _ _ _) n)
      (registerNonemptyHamiltonian_selfAdjoint _
        (naturalComplexFamilyHamiltonian_selfAdjoint _ _ _) n) f t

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
  obtain ⟨p, θ, q, z, hpBound, hqBound, ht0, ht1, hz, he, hm⟩ :=
    naturalSelectedRegister_operator_identity_bounded n S hp hd v hv hinj j U hu
  refine ⟨p, θ, q, z, hpBound, hqBound, ht0, ht1, hz, he, hm, ?_, ?_⟩
  · intro fermionic c
    rw [naturalSelectedRegisterProtocol_exchange, he c, map_smul,
      naturalFreeRegisterPropagator_exchange]
  · intro fermionic f hf t
    exact naturalSelectedExchangeProtocol_mem_norm fermionic n S hp hd v hv
      (v j) p θ q f hf t

/-- Only one local perturbation remains in the family Hamiltonian. -/
theorem naturalSelectedFamily_single (S : Finset Vertex) (target : Vertex)
    (ht : target ∈ S) (δ η : ℝ) :
    naturalFamilyHamiltonian S (naturalSelectedControl target δ)
      (naturalSelectedControl target η) =
      canonicalPlateauHamiltonian + naturalRemotePerturbation target.val δ η := by
  unfold naturalFamilyHamiltonian
  rw [Finset.sum_eq_single_of_mem target ht]
  · rw [naturalSelectedControl_self, naturalSelectedControl_self]
  · intro w hw hne
    rw [naturalSelectedControl_other target w δ hne,
      naturalSelectedControl_other target w η hne]
    apply ContinuousLinearMap.ext
    intro x
    change (0 : ℝ) • (naturalRemoteOnsiteControl w.val x) +
      (0 : ℝ) • (naturalRemoteMatchingControl w.val x) = (0 : TileHilbert Vertex)
    simp only [zero_smul, add_zero]

/-- At most eight onsite sites and eight actual matched graph edges.
The edge family is indexed by Fin 8, not by the size of the register. -/
theorem naturalSelectedSupport_bound (target : Vertex)
    (hrec : ∀ m ∈ centralRecurrenceLifts, Admitted (m + target.val) ↔ Admitted m) :
    (Finset.univ.image (naturalRemoteFirstRing target.val)).card ≤ 8 ∧
      (∀ i : Fin 8, Adjacent (naturalRemoteFirstRing target.val i)
        (naturalRemoteSecondRing target.val i)) := by
  constructor
  · calc
      _ ≤ (Finset.univ : Finset (Fin 8)).card := Finset.card_image_le
      _ = 8 := by simp
  · exact naturalRemoteRing_adjacent target.val hrec

/-- Uniform amplitude and one-particle perturbation bounds for all
three unit-duration pulses. The middle detuning includes compensation
of the natural splitting; these are signed ideal controls. -/
theorem naturalSelectedPulse_resource_bounds (target : Vertex)
    (hrec : ∀ m ∈ centralRecurrenceLifts, Admitted (m + target.val) ↔ Admitted m)
    (p θ q : ℝ) (hp : |p| ≤ Real.pi) (hq : |q| ≤ Real.pi)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ Real.pi / 2) :
    |1 / 16 + -2 * θ| ≤ 1 / 16 + Real.pi ∧
      ‖naturalRemotePerturbation target.val (1 / 16) p‖ ≤ 1 / 16 + 2 * Real.pi ∧
      ‖naturalRemotePerturbation target.val (1 / 16 + -2 * θ) 0‖ ≤ 1 / 16 + 2 * Real.pi ∧
      ‖naturalRemotePerturbation target.val (1 / 16) q‖ ≤ 1 / 16 + 2 * Real.pi := by
  have hδ : |1 / 16 + -2 * θ| ≤ 1 / 16 + Real.pi := by
    apply abs_le.mpr
    constructor <;> linarith [Real.pi_pos]
  refine ⟨hδ, ?_, ?_, ?_⟩
  · apply (naturalRemotePerturbation_norm_le target.val hrec _ _).trans
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 16)]
    linarith
  · apply (naturalRemotePerturbation_norm_le target.val hrec _ _).trans
    rw [abs_zero, mul_zero, add_zero]
    linarith [Real.pi_pos]
  · apply (naturalRemotePerturbation_norm_le target.val hrec _ _).trans
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 16)]
    linarith

end
end SpectralGeometry.AmmannBeenker
