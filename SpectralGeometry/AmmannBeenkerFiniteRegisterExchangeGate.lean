module

public import SpectralGeometry.AmmannBeenkerFiniteRegisterInteractionFrame
public import SpectralGeometry.AmmannBeenkerFiniteRegisterExchangePreparation

public section

/-!
# Selective gates in the ordered and identical-particle registers

The same physical Hamiltonian and pulse strengths act in the ordered,
symmetric and antisymmetric sectors. The normalized exchange maps
intertwine both the driven and the free propagators. The endpoint
identity is transported without assuming a product input.
-/

namespace SpectralGeometry.AmmannBeenker

noncomputable section

open scoped Classical BigOperators

/-- Selective switched evolution commutes with either exchange map
on the full many-particle space. -/
theorem naturalSelectedRegisterProtocol_exchange (fermionic : Bool) (n : ℕ)
    (S : Finset Vertex) (target : Vertex) (p θ q : ℝ)
    (f : NaturalFiniteRegisterHilbert n) (t : ℝ) :
    naturalSelectedRegisterProtocol n S target p θ q
      (registerFiniteExchange fermionic n f) t =
    registerFiniteExchange fermionic n
      (naturalSelectedRegisterProtocol n S target p θ q f t) := by
  unfold naturalSelectedRegisterProtocol registerThreePulse
  split_ifs <;> simp only [registerFiniteExchange_propagator]

/-- The actual global free reference also commutes with exchange. -/
theorem naturalFreeRegisterPropagator_exchange (fermionic : Bool) (n : ℕ)
    (S : Finset Vertex) (t : ℝ) (f : NaturalFiniteRegisterHilbert n) :
    naturalFreeRegisterPropagator n S t (registerFiniteExchange fermionic n f) =
      registerFiniteExchange fermionic n (naturalFreeRegisterPropagator n S t f) :=
  registerFiniteExchange_propagator fermionic n _ f t

/-- Every input in either exchange-encoded plane remains in that plane,
and the actual evolution conserves its norm. -/
theorem naturalSelectedExchangeProtocol_mem_norm (fermionic : Bool) (n : ℕ)
    (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ m ∈ centralRecurrenceLifts, Admitted (m + v.val) ↔ Admitted m)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts,
        m + v.val ≠ k + w.val)
    (v : Fin (n + 1) → Vertex) (hv : ∀ j, v j ∈ S)
    (target : Vertex) (p θ q : ℝ) (f : NaturalFiniteRegisterHilbert n)
    (hf : f ∈ naturalFiniteExchangePlane fermionic n v) (t : ℝ) :
    naturalSelectedRegisterProtocol n S target p θ q f t ∈
      naturalFiniteExchangePlane fermionic n v ∧
      ‖naturalSelectedRegisterProtocol n S target p θ q f t‖ = ‖f‖ := by
  constructor
  · rw [← naturalFiniteExchangePlane_map] at hf
    obtain ⟨g,hg,rfl⟩ := hf
    change naturalSelectedRegisterProtocol n S target p θ q
      (registerFiniteExchange fermionic n g) t ∈ naturalFiniteExchangePlane fermionic n v
    rw [naturalSelectedRegisterProtocol_exchange fermionic n S target p θ q g t]
    exact naturalFiniteExchange_mem fermionic n v _
      (naturalSelectedRegisterProtocol_mem n S hp hd v hv target p θ q g hg t)
  · exact registerThreePulse_norm _ _ _
      (registerNonemptyHamiltonian_selfAdjoint _
        (naturalComplexFamilyHamiltonian_selfAdjoint _ _ _) n)
      (registerNonemptyHamiltonian_selfAdjoint _
        (naturalComplexFamilyHamiltonian_selfAdjoint _ _ _) n)
      (registerNonemptyHamiltonian_selfAdjoint _
        (naturalComplexFamilyHamiltonian_selfAdjoint _ _ _) n) f t

/-- One set of pulse parameters, and one input-independent scalar,
implements the same exact selective gate for distinguishable particles,
bosons and fermions. The coefficients range over the whole encoded
basis, not only separable inputs. The free reference is the actual
zero-control many-particle propagator in each case. -/
theorem naturalSelectedRegister_allStatistics_gate (n : ℕ) (S : Finset Vertex)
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
  obtain ⟨p, θ, q, z, ht0, ht1, hz, he, hm⟩ :=
    naturalSelectedRegister_operator_identity n S hp hd v hv hinj j U hu
  refine ⟨p, θ, q, z, ht0, ht1, hz, he, hm, ?_, ?_⟩
  · intro fermionic c
    rw [naturalSelectedRegisterProtocol_exchange, he c, map_smul,
      naturalFreeRegisterPropagator_exchange]
  · intro fermionic f hf t
    exact naturalSelectedExchangeProtocol_mem_norm fermionic n S hp hd v hv
      (v j) p θ q f hf t

/-- The selective evolution retains exactly one particle in each
occupied cell on every nonzero configuration of either exchange sector. -/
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
    ∀ j, ∃! k, naturalRegisterCell (v j) (registerCoordinates n x k) :=
  naturalFiniteExchange_occupation fermionic n S hd v hv hinj _ 
    (naturalSelectedExchangeProtocol_mem_norm fermionic n S hp hd v hv target p θ q f hf t).1 x hx

/-- Ordered-register occupation is preserved under the same controls. -/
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
    ∀ j, ∃! k, naturalRegisterCell (v j) (registerCoordinates n x k) :=
  naturalFinitePlane_occupation n S hd v hv hinj _
    (naturalSelectedRegisterProtocol_mem n S hp hd v hv target p θ q f hf t) x hx

end
end SpectralGeometry.AmmannBeenker
