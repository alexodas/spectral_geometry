module

public import SpectralGeometry.AmmannBeenkerFiniteRegisterUnitaryControl
public import SpectralGeometry.AmmannBeenkerFiniteRegisterOccupation

public section

/-!
# Exact selective gate on arbitrary ordered register inputs

The local target and zero-control spectator trajectories are identified
with the canonical full-space propagators. The endpoint is a coherent
sum of tensor products with the requested matrix at one cell and the
identity at every other cell, followed by the free matrix on each cell.
The single scalar phase is independent of the register input.
-/

namespace SpectralGeometry.AmmannBeenker

noncomputable section

open scoped Classical BigOperators

theorem naturalRegisterState_continuous_pair (v : Vertex)
    (f : ℝ → ℂ × ℂ) (hf : Continuous f) :
    Continuous (fun t => naturalRegisterState v (f t)) := by
  apply registerJoin_continuous
  · exact ((Complex.continuous_re.comp hf.fst).smul continuous_const).add
      ((Complex.continuous_re.comp hf.snd).smul continuous_const)
  · exact ((Complex.continuous_im.comp hf.fst).smul continuous_const).add
      ((Complex.continuous_im.comp hf.snd).smul continuous_const)

/-- Complexification of any local coefficient trajectory under the
common family Hamiltonian. -/
theorem naturalRegisterState_solvesAt_pair (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ m ∈ centralRecurrenceLifts, Admitted (m + v.val) ↔ Admitted m)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts,
        m + v.val ≠ k + w.val)
    (δ η : Vertex → ℝ) (v : Vertex) (hv : v ∈ S)
    (f : ℝ → ℂ × ℂ) (t : ℝ)
    (h : naturalSolvesAt v.val (δ v) (η v) f t) :
    HasDerivAt (fun s => naturalRegisterState v (f s))
      ((-Complex.I) • naturalComplexFamilyHamiltonian S δ η
        (naturalRegisterState v (f t))) t :=
  registerJoin_solvesAt (naturalFamilyHamiltonian S δ η) _ _ t
    (naturalFamilySolvesAt_of_local S hp hd δ η v hv f t h)

theorem naturalFreePair_initial (w : ℂ × ℂ) :
    coordinatedApplyPair (naturalFreeMatrix 0) w.1 w.2 = w := by
  change coordinatedApplyPair (naturalXAxisMatrix (-1 / 16) 0) w.1 w.2 = w
  exact (naturalPulseX_eq_matrix (-1 / 16) 0 w).symm.trans (naturalPulseX_initial _ _)

theorem naturalFreePair_continuous (w : ℂ × ℂ) :
    Continuous (fun s => coordinatedApplyPair (naturalFreeMatrix s) w.1 w.2) := by
  have he : (fun s => coordinatedApplyPair (naturalFreeMatrix s) w.1 w.2) =
      (fun s => naturalPulseX (-1 / 16) s w) := by
    funext s
    exact (naturalPulseX_eq_matrix (-1 / 16) s w).symm
  rw [he]
  exact naturalPulseX_continuous (-1 / 16) _ _ continuous_id continuous_const

/-- On the selected cell the actual one-particle switched propagator
coincides with the three-pulse coefficient trajectory for every input. -/
theorem naturalSelectedLocal_target (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ m ∈ centralRecurrenceLifts, Admitted (m + v.val) ↔ Admitted m)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts,
        m + v.val ≠ k + w.val)
    (v : Vertex) (hv : v ∈ S) (p θ q : ℝ) (w : ℂ × ℂ)
    (t : ℝ) (ht0 : 0 ≤ t) (ht3 : t ≤ 3) :
    registerThreePulse (naturalSelectedFirst S v p)
      (naturalSelectedSecond S v θ) (naturalSelectedThird S v q)
      (naturalRegisterState v w) t =
        naturalRegisterState v (naturalProtocolPair p θ q w t) := by
  let f := fun s => naturalRegisterState v (naturalProtocolPair p θ q w s)
  have hc : Continuous f :=
    naturalRegisterState_continuous_pair v _ (naturalProtocol_continuous p θ q w)
  have hi : f 0 = naturalRegisterState v w := by
    dsimp [f]
    rw [naturalProtocol_initial]
  have h := registerThreePulse_unique (naturalSelectedFirst S v p)
    (naturalSelectedSecond S v θ) (naturalSelectedThird S v q)
    (naturalComplexFamilyHamiltonian_selfAdjoint _ _ _)
    (naturalComplexFamilyHamiltonian_selfAdjoint _ _ _)
    (naturalComplexFamilyHamiltonian_selfAdjoint _ _ _) f hc ?_ ?_ ?_ t ht0 ht3
  · rw [hi] at h
    exact h.symm
  · intro s hs hs'
    apply naturalRegisterState_solvesAt_pair S hp hd _ _ v hv
    simpa only [naturalSelectedControl_self] using
      naturalProtocol_solves_first v (hp v hv).1 (hp v hv).2 p θ q w hs hs'
  · intro s hs hs'
    apply naturalRegisterState_solvesAt_pair S hp hd _ _ v hv
    simpa only [naturalSelectedControl_self] using
      naturalProtocol_solves_second v (hp v hv).1 (hp v hv).2 p θ q w hs hs'
  · intro s hs hs'
    apply naturalRegisterState_solvesAt_pair S hp hd _ _ v hv
    simpa only [naturalSelectedControl_self] using
      naturalProtocol_solves_third v (hp v hv).1 (hp v hv).2 p θ q w hs hs'

/-- The non-addressed cell follows the actual zero-control evolution
during all three intervals of the very same switched Hamiltonian. -/
theorem naturalSelectedLocal_spectator (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ m ∈ centralRecurrenceLifts, Admitted (m + v.val) ↔ Admitted m)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts,
        m + v.val ≠ k + w.val)
    (target v : Vertex) (hv : v ∈ S) (hne : v ≠ target)
    (p θ q : ℝ) (w : ℂ × ℂ) (t : ℝ) (ht0 : 0 ≤ t) (ht3 : t ≤ 3) :
    registerThreePulse (naturalSelectedFirst S target p)
      (naturalSelectedSecond S target θ) (naturalSelectedThird S target q)
      (naturalRegisterState v w) t =
      naturalRegisterState v (coordinatedApplyPair (naturalFreeMatrix t) w.1 w.2) := by
  let f := fun s => naturalRegisterState v (coordinatedApplyPair (naturalFreeMatrix s) w.1 w.2)
  have hc : Continuous f :=
    naturalRegisterState_continuous_pair v _ (naturalFreePair_continuous w)
  have hi : f 0 = naturalRegisterState v w := by
    dsimp [f]
    rw [naturalFreePair_initial]
  have h := registerThreePulse_unique (naturalSelectedFirst S target p)
    (naturalSelectedSecond S target θ) (naturalSelectedThird S target q)
    (naturalComplexFamilyHamiltonian_selfAdjoint _ _ _)
    (naturalComplexFamilyHamiltonian_selfAdjoint _ _ _)
    (naturalComplexFamilyHamiltonian_selfAdjoint _ _ _) f hc ?_ ?_ ?_ t ht0 ht3
  · rw [hi] at h
    exact h.symm
  · intro s _ _
    apply naturalRegisterState_solvesAt_pair S hp hd _ _ v hv
    simpa only [naturalSelectedControl_other target v _ hne] using
      naturalFreePair_solvesAt v (hp v hv).1 (hp v hv).2 w s
  · intro s _ _
    apply naturalRegisterState_solvesAt_pair S hp hd _ _ v hv
    simpa only [naturalSelectedControl_other target v _ hne] using
      naturalFreePair_solvesAt v (hp v hv).1 (hp v hv).2 w s
  · intro s _ _
    apply naturalRegisterState_solvesAt_pair S hp hd _ _ v hv
    simpa only [naturalSelectedControl_other target v _ hne] using
      naturalFreePair_solvesAt v (hp v hv).1 (hp v hv).2 w s

/-- Ring-basis coordinates in the dark/bright convention used by the
physical matrices. This gives a concrete expansion of every encoded
input in the coefficient convention of the gate. -/
@[expose] def naturalRingCoefficients (b : Bool) : ℂ × ℂ :=
  let r : ℂ := ((Real.sqrt 8 / 4 : ℝ) : ℂ)
  (r, if b then -r else r)

theorem naturalRingCoefficients_state (v : Vertex) (b : Bool) :
    naturalRegisterState v (naturalRingCoefficients b) = naturalRegisterRing v b := by
  let r : ℂ := ((Real.sqrt 8 / 4 : ℝ) : ℂ)
  have hr : r * (r + r) = 1 := by
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)
    have h : (Real.sqrt 8 / 4) * (Real.sqrt 8 / 4 + Real.sqrt 8 / 4) = 1 := by
      nlinarith
    have hc := congrArg (fun x : ℝ => (x : ℂ)) h
    simpa only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one, ← show r = ((Real.sqrt 8 / 4 : ℝ) : ℂ) from rfl] using hc
  have hz : r * (r - r) = 0 := by ring
  cases b
  · change naturalRegisterState v (r,r) = naturalRegisterRing v false
    rw [naturalRegisterState_ring]
    change (r * (r+r)) • naturalRegisterRing v false +
      (r * (r-r)) • naturalRegisterRing v true = _
    rw [hr, hz, one_smul, zero_smul, add_zero]
  · change naturalRegisterState v (r,-r) = naturalRegisterRing v true
    rw [naturalRegisterState_ring]
    change (r * (r + -r)) • naturalRegisterRing v false +
      (r * (r - -r)) • naturalRegisterRing v true = _
    rw [show r + -r = r-r by ring, show r - -r = r+r by ring,
      hr, hz, one_smul, zero_smul, zero_add]

/-- The ideal lab-frame factors: free evolution on every cell and
the requested matrix at precisely the target cell. -/
@[expose] def naturalSelectedIdealFactor (target v : Vertex)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (w : ℂ × ℂ) : RegisterL2 Vertex :=
  naturalRegisterState v (coordinatedApplyPair
    (naturalFreeMatrix 3 * (if v = target then U else 1)) w.1 w.2)

/-- The target phase is a single common scalar and is not included
in the spectator factors. -/
theorem naturalSelectedLocal_endpoint (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ m ∈ centralRecurrenceLifts, Admitted (m + v.val) ↔ Admitted m)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts,
        m + v.val ≠ k + w.val)
    (target v : Vertex) (hv : v ∈ S) (p θ q : ℝ) (z : ℂ)
    (U : Matrix (Fin 2) (Fin 2) ℂ)
    (he : ∀ w : ℂ × ℂ, naturalProtocolPair p θ q w 3 =
      coordinatedApplyPair (z • (naturalFreeMatrix 3 * U)) w.1 w.2)
    (w : ℂ × ℂ) :
    registerThreePulse (naturalSelectedFirst S target p)
      (naturalSelectedSecond S target θ) (naturalSelectedThird S target q)
      (naturalRegisterState v w) 3 =
      (if v = target then z else 1) • naturalSelectedIdealFactor target v U w := by
  by_cases h : v = target
  · subst v
    rw [naturalSelectedLocal_target S hp hd target hv p θ q w 3 (by norm_num) le_rfl,
      he w, coordinatedApplyPair_smul]
    simp only [naturalSelectedIdealFactor, if_pos rfl]
    exact naturalRegisterState_phase _ _ _ _
  · rw [naturalSelectedLocal_spectator S hp hd target v hv h p θ q w 3
      (by norm_num) le_rfl]
    simp only [naturalSelectedIdealFactor, if_neg h, mul_one, one_smul]

/-- In a register with distinct occupied cells the product of the
local phases is exactly the target phase, regardless of register size. -/
theorem naturalSelectedPhase_product (n : ℕ) (v : Fin (n + 1) → Vertex)
    (hinj : Function.Injective v) (j : Fin (n + 1)) (z : ℂ) :
    (∏ k, if v k = v j then z else 1) = z := by
  classical
  rw [Finset.prod_eq_single j]
  · simp
  · intro k _ hkj
    exact if_neg (fun h => hkj (hinj h))
  · simp

/-- Full ordered-register endpoint, with a single input-independent
phase. The arbitrary coefficients may describe an entangled state. -/
theorem naturalSelectedRegister_exact_gate (n : ℕ) (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ m ∈ centralRecurrenceLifts, Admitted (m + v.val) ↔ Admitted m)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts,
        m + v.val ≠ k + w.val)
    (v : Fin (n + 1) → Vertex) (hv : ∀ j, v j ∈ S)
    (hinj : Function.Injective v) (j : Fin (n + 1))
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hu : U.conjTranspose * U = 1) :
    ∃ p θ q : ℝ, ∃ z : ℂ, 0 ≤ θ ∧ θ ≤ Real.pi / 2 ∧ ‖z‖ = 1 ∧
      ∀ c : (Fin (n + 1) → Bool) → ℂ,
        naturalSelectedRegisterProtocol n S (v j) p θ q
          (∑ b, c b • registerFiniteBasis n (fun k => naturalRegisterRing (v k)) b) 3 =
        z • ∑ b, c b • registerNonemptyProduct n (fun k =>
          naturalSelectedIdealFactor (v j) (v k) U (naturalRingCoefficients (b k))) := by
  obtain ⟨p, θ, q, z, ht0, ht1, hz, he⟩ :=
    naturalProtocolPair_reaches_relativeUnitary U hu
  refine ⟨p, θ, q, z, ht0, ht1, hz, ?_⟩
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

end
end SpectralGeometry.AmmannBeenker
