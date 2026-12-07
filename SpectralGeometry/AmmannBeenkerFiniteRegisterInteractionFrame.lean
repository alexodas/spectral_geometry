module

public import SpectralGeometry.AmmannBeenkerFiniteRegisterGate

public section

/-!
# Physical free propagation and the ordered-register interaction frame

The free reference is the exponential of the actual noninteracting
zero-control Hamiltonian on the full many-particle Hilbert space.
The selective logical gate is represented in the entire encoded basis.
The operator identity is valid for all coherent coefficients.
-/

namespace SpectralGeometry.AmmannBeenker

noncomputable section

open scoped Classical BigOperators

universe u

/-- The noninteracting full-space exponential factorizes on products. -/
theorem registerNonemptyPropagator_product {α : Type u}
    (h : RegisterL2 α →L[ℂ] RegisterL2 α) (hh : IsSelfAdjoint h)
    (n : ℕ) (f : Fin (n + 1) → RegisterL2 α)
    (t : ℝ) (ht : 0 ≤ t) :
    registerPropagator (registerNonemptyHamiltonian h n) t
      (registerNonemptyProduct n f) =
      registerNonemptyProduct n (fun j => registerPropagator h t (f j)) := by
  let g : Fin (n + 1) → ℝ → RegisterL2 α :=
    fun j s => registerPropagator h s (f j)
  let F : ℝ → RegisterL2 (RegisterNonemptyCoordinates α n) :=
    fun s => registerNonemptyProduct n (fun j => g j s)
  let G : ℝ → RegisterL2 (RegisterNonemptyCoordinates α n) :=
    fun s => registerPropagator (registerNonemptyHamiltonian h n) s
      (registerNonemptyProduct n f)
  have hc : Continuous F :=
    registerNonemptyProduct_continuous n g (fun j => registerPropagator_continuous _ _)
  have hg : Continuous G := registerPropagator_continuous _ _
  have hi : F 0 = G 0 := by
    simp only [F, G, g, registerPropagator_zero]
  have he := registerSolution_unique_segment (registerNonemptyHamiltonian h n)
    (registerNonemptyHamiltonian_selfAdjoint h hh n) F G 0 t hc hg hi
    (fun s _ _ => registerNonemptyProduct_solvesAt h n g s
      (fun j => registerPropagator_deriv h (f j) s))
    (fun s _ _ => registerPropagator_deriv _ _ s) t ht le_rfl
  exact he.symm

/-- The actual one-particle zero-control propagator on a certified cell. -/
theorem naturalFreePropagator_local (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ m ∈ centralRecurrenceLifts, Admitted (m + v.val) ↔ Admitted m)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts,
        m + v.val ≠ k + w.val)
    (v : Vertex) (hv : v ∈ S) (w : ℂ × ℂ) (t : ℝ) (ht : 0 ≤ t) :
    registerPropagator (naturalComplexFamilyHamiltonian S (fun _ => 0) (fun _ => 0))
      t (naturalRegisterState v w) =
      naturalRegisterState v (coordinatedApplyPair (naturalFreeMatrix t) w.1 w.2) := by
  let h := naturalComplexFamilyHamiltonian S (fun _ => 0) (fun _ => 0)
  let F := fun s => naturalRegisterState v
    (coordinatedApplyPair (naturalFreeMatrix s) w.1 w.2)
  let G := fun s => registerPropagator h s (naturalRegisterState v w)
  have hc : Continuous F :=
    naturalRegisterState_continuous_pair v _ (naturalFreePair_continuous w)
  have hg : Continuous G := registerPropagator_continuous _ _
  have hi : F 0 = G 0 := by
    simp only [F, G, naturalFreePair_initial, registerPropagator_zero]
  have he := registerSolution_unique_segment h
    (naturalComplexFamilyHamiltonian_selfAdjoint _ _ _) F G 0 t hc hg hi
    (fun s _ _ => naturalRegisterState_solvesAt_pair S hp hd _ _ v hv _ s
      (naturalFreePair_solvesAt v (hp v hv).1 (hp v hv).2 w s))
    (fun s _ _ => registerPropagator_deriv h _ s) t ht le_rfl
  exact he.symm

/-- Physical zero-control reference on the full ordered register. -/
@[expose] def naturalFreeRegisterPropagator (n : ℕ) (S : Finset Vertex) (t : ℝ) :
    NaturalFiniteRegisterHilbert n →L[ℂ] NaturalFiniteRegisterHilbert n :=
  registerPropagator
    (registerNonemptyHamiltonian
      (naturalComplexFamilyHamiltonian S (fun _ => 0) (fun _ => 0)) n) t

/-- The gate alone, without any free evolution, in the encoded basis. -/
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
  unfold naturalSelectedGateFactor
  rw [if_neg hne]
  have he : coordinatedApplyPair (1 : Matrix (Fin 2) (Fin 2) ℂ) w.1 w.2 = w := by
    apply Prod.ext <;> simp [coordinatedApplyPair]
  rw [he]

theorem naturalSelectedGateVector_mem (n : ℕ) (v : Fin (n + 1) → Vertex)
    (target : Vertex) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (c : (Fin (n + 1) → Bool) → ℂ) :
    naturalSelectedGateVector n v target U c ∈
      registerFinitePlane n (fun j => naturalRegisterRing (v j)) := by
  unfold naturalSelectedGateVector
  apply Submodule.sum_mem
  intro b _
  apply Submodule.smul_mem
  apply registerFinitePlane_product_mem
  intro k
  unfold naturalSelectedGateFactor
  generalize coordinatedApplyPair (if v k = target then U else 1)
    (naturalRingCoefficients (b k)).1 (naturalRingCoefficients (b k)).2 = w
  rcases w with ⟨a,d⟩
  exact naturalRegisterState_mem_ring_span (v k) a d

/-- The lab-frame ideal vector equals the actual full-space free
propagator applied to the gate-only vector. -/
theorem naturalSelectedGateVector_free (n : ℕ) (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ m ∈ centralRecurrenceLifts, Admitted (m + v.val) ↔ Admitted m)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts,
        m + v.val ≠ k + w.val)
    (v : Fin (n + 1) → Vertex) (hv : ∀ j, v j ∈ S)
    (target : Vertex) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (c : (Fin (n + 1) → Bool) → ℂ) :
    naturalFreeRegisterPropagator n S 3 (naturalSelectedGateVector n v target U c) =
      ∑ b, c b • registerNonemptyProduct n (fun k =>
        naturalSelectedIdealFactor target (v k) U (naturalRingCoefficients (b k))) := by
  unfold naturalSelectedGateVector naturalFreeRegisterPropagator
  simp only [map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro b _
  rw [registerNonemptyPropagator_product _
    (naturalComplexFamilyHamiltonian_selfAdjoint _ _ _) n _ 3 (by norm_num)]
  congr 1
  apply congrArg (registerNonemptyProduct n)
  funext k
  unfold naturalSelectedGateFactor naturalSelectedIdealFactor
  rw [naturalFreePropagator_local S hp hd (v k) (hv k) _ 3 (by norm_num),
    coordinatedApplyPair_mul]

/-- The compact lab-frame identity on arbitrary coherent register
inputs. All pulse parameters and the phase precede the input quantifier.
No leakage and conservation of the norm hold throughout the protocol. -/
theorem naturalSelectedRegister_operator_identity (n : ℕ) (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ m ∈ centralRecurrenceLifts, Admitted (m + v.val) ↔ Admitted m)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts,
        m + v.val ≠ k + w.val)
    (v : Fin (n + 1) → Vertex) (hv : ∀ j, v j ∈ S)
    (hinj : Function.Injective v) (j : Fin (n + 1))
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hu : U.conjTranspose * U = 1) :
    ∃ p θ q : ℝ, ∃ z : ℂ, 0 ≤ θ ∧ θ ≤ Real.pi / 2 ∧ ‖z‖ = 1 ∧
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
  obtain ⟨p, θ, q, z, ht0, ht1, hz, he⟩ :=
    naturalSelectedRegister_exact_gate n S hp hd v hv hinj j U hu
  refine ⟨p, θ, q, z, ht0, ht1, hz, ?_, ?_⟩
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

end
end SpectralGeometry.AmmannBeenker
