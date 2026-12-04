module

public import SpectralGeometry.AmmannBeenkerFiniteRegisterExchangePreparation
public import SpectralGeometry.AmmannBeenkerNaturalPlateauPairs
public import Mathlib.Data.Fintype.EquivFin

public section

/-!
# Arbitrarily large exact noninteracting registers on the actual graph

The existing geometric recurrence provides the certified cells before
any target coefficients are selected. Arbitrary logical coefficients
extend to controls indexed by physical vertices. The ordered and both
exchange-encoded preparations use one common pulse schedule.
-/

namespace SpectralGeometry.AmmannBeenker

noncomputable section

open scoped Classical BigOperators InnerProductSpace

theorem naturalFiniteRegister_certified_exists (n : ℕ) (R D : ℝ) (hD : 0 ≤ D) :
    ∃ (S : Finset Vertex) (v : Fin (n + 1) → Vertex),
      S.card = n + 1 ∧ Function.Injective v ∧ (∀ j, v j ∈ S) ∧
      (∀ w ∈ S, R < ‖position w‖ ∧ 4 < ‖position w‖ ∧
        ∀ m ∈ centralRecurrenceLifts, Admitted (m + w.val) ↔ Admitted m) ∧
      (∀ w ∈ S, ∀ u ∈ S, w ≠ u →
        D < dist (position w) (position u) ∧
        ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts, m + w.val ≠ k + u.val) := by
  obtain ⟨S,hc,hp,hd⟩ := exact_recurrent_natural_plateau_pairs R D hD (n + 1)
  let e : Fin (n + 1) ≃ S := (Finset.equivFinOfCardEq hc).symm
  let v : Fin (n + 1) → Vertex := fun j => (e j).val
  refine ⟨S,v,hc,?_,fun j => (e j).property,?_,?_⟩
  · intro i j hij
    exact e.injective (Subtype.ext hij)
  · intro w hw
    exact ⟨(hp w hw).1,(hp w hw).2.1,(hp w hw).2.2.1⟩
  · intro w hw u hu hne
    exact ⟨(hd w hw u hu hne).1,(hd w hw u hu hne).2.1⟩

/-- Extend independently prescribed normalized logical coefficients to
physical vertices, using the dark state outside the selected enumeration. -/
theorem naturalFiniteRegister_extend_coefficients (n : ℕ)
    (v : Fin (n + 1) → Vertex) (hinj : Function.Injective v)
    (a b : Fin (n + 1) → ℂ)
    (hab : ∀ j, ‖a j‖ ^ 2 + ‖b j‖ ^ 2 = 1) :
    ∃ A B : Vertex → ℂ,
      (∀ j, A (v j) = a j ∧ B (v j) = b j) ∧
      ∀ w, ‖A w‖ ^ 2 + ‖B w‖ ^ 2 = 1 := by
  classical
  have hex (w : Vertex) : ∃ c d : ℂ,
      (∀ j, v j = w → c = a j ∧ d = b j) ∧ ‖c‖ ^ 2 + ‖d‖ ^ 2 = 1 := by
    by_cases hw : ∃ j, v j = w
    · obtain ⟨i,hi⟩ := hw
      refine ⟨a i,b i,?_,hab i⟩
      intro j hj
      have he : i = j := hinj (hi.trans hj.symm)
      subst j
      exact ⟨rfl,rfl⟩
    · refine ⟨1,0,?_,by norm_num⟩
      intro j hj
      exact False.elim (hw ⟨j,hj⟩)
  choose A B h using hex
  exact ⟨A,B,fun j => (h (v j)).1 j rfl,fun w => (h w).2⟩

/-- Every positive finite register size is realized on the same infinite
graph, with arbitrary prescribed remoteness and separation. The
geometric family is independent of the normalized logical targets. -/
theorem naturalTensorRegister_finite_exact_preparation (n : ℕ) (R D : ℝ) (hD : 0 ≤ D) :
    ∃ (S : Finset Vertex) (v : Fin (n + 1) → Vertex),
      S.card = n + 1 ∧ Function.Injective v ∧ (∀ j, v j ∈ S) ∧
      (∀ w ∈ S, R < ‖position w‖ ∧ 4 < ‖position w‖ ∧
        ∀ m ∈ centralRecurrenceLifts, Admitted (m + w.val) ↔ Admitted m) ∧
      (∀ w ∈ S, ∀ u ∈ S, w ≠ u →
        D < dist (position w) (position u) ∧
        ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts, m + w.val ≠ k + u.val) ∧
      Module.finrank ℂ (registerFinitePlane n (fun j => naturalRegisterRing (v j))) = 2 ^ (n + 1) ∧
      (∀ fermionic : Bool,
        Module.finrank ℂ (naturalFiniteExchangePlane fermionic n v) = 2 ^ (n + 1)) ∧
      (∀ f ∈ registerFinitePlane n (fun j => naturalRegisterRing (v j)),
        ∀ x : RegisterNonemptyCoordinates Vertex n, f x ≠ 0 →
          ∀ j, ∃! k, naturalRegisterCell (v j) (registerCoordinates n x k)) ∧
      (∀ fermionic : Bool, ∀ f ∈ naturalFiniteExchangePlane fermionic n v,
        ∀ x : RegisterNonemptyCoordinates Vertex n, f x ≠ 0 →
          ∀ j, ∃! k, naturalRegisterCell (v j) (registerCoordinates n x k)) ∧
      (∀ a b : Fin (n + 1) → ℂ, (∀ j, ‖a j‖ ^ 2 + ‖b j‖ ^ 2 = 1) →
        ∃ p θ q : Vertex → ℝ, ∃ z : ℂ, ‖z‖ = 1 ∧
          (∀ j, 0 ≤ θ (v j) ∧ θ (v j) ≤ Real.pi / 2) ∧
          naturalFiniteRegisterProtocol n S p θ q (naturalFiniteRegisterInitial n v) 3 =
            z • registerNonemptyProduct n (fun j => naturalRegisterState (v j) (a j,b j)) ∧
          (∀ t, 0 ≤ t → t ≤ 3 →
            ‖naturalFiniteRegisterProtocol n S p θ q (naturalFiniteRegisterInitial n v) t‖ = 1 ∧
            naturalFiniteRegisterProtocol n S p θ q (naturalFiniteRegisterInitial n v) t ∈
              registerFinitePlane n (fun j => naturalRegisterRing (v j))) ∧
          (∀ fermionic : Bool,
            naturalFiniteRegisterProtocol n S p θ q
              (registerFiniteExchange fermionic n (naturalFiniteRegisterInitial n v)) 3 =
              z • registerFiniteExchange fermionic n
                (registerNonemptyProduct n (fun j => naturalRegisterState (v j) (a j,b j))) ∧
            ∀ t, 0 ≤ t → t ≤ 3 →
              ‖naturalFiniteRegisterProtocol n S p θ q
                (registerFiniteExchange fermionic n (naturalFiniteRegisterInitial n v)) t‖ = 1 ∧
              naturalFiniteRegisterProtocol n S p θ q
                (registerFiniteExchange fermionic n (naturalFiniteRegisterInitial n v)) t ∈
                  naturalFiniteExchangePlane fermionic n v)) := by
  obtain ⟨S,v,hc,hinj,hv,hp,hd⟩ := naturalFiniteRegister_certified_exists n R D hD
  have hp' : ∀ w ∈ S, 4 < ‖position w‖ ∧
      ∀ m ∈ centralRecurrenceLifts, Admitted (m + w.val) ↔ Admitted m :=
    fun w hw => (hp w hw).2
  have hd' : ∀ w ∈ S, ∀ u ∈ S, w ≠ u →
      ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts, m + w.val ≠ k + u.val :=
    fun w hw u hu hne => (hd w hw u hu hne).2
  refine ⟨S,v,hc,hinj,hv,hp,hd,
    naturalFiniteRegisterPlane_dimension n v (fun j => (hp' _ (hv j)).2),?_,?_,?_,?_⟩
  · intro fermionic
    exact naturalFiniteExchangePlane_dimension fermionic n S (fun w hw => (hp' w hw).2)
      hd' v hv hinj
  · exact naturalFinitePlane_occupation n S hd' v hv hinj
  · intro fermionic
    exact naturalFiniteExchange_occupation fermionic n S hd' v hv hinj
  · intro a b hab
    obtain ⟨A,B,hAB,hnorm⟩ := naturalFiniteRegister_extend_coefficients n v hinj a b hab
    obtain ⟨p,θ,q,z,hz,hθ,hend,ht,he⟩ :=
      naturalTensorRegister_exchange_exact_preparation n S hp' hd' v hv hinj A B
        (fun w _ => hnorm w)
    have htarget : naturalFiniteRegisterTarget n v A B =
        registerNonemptyProduct n (fun j => naturalRegisterState (v j) (a j,b j)) := by
      unfold naturalFiniteRegisterTarget
      congr 1
      funext j
      rw [(hAB j).1,(hAB j).2]
    rw [htarget] at hend he
    exact ⟨p,θ,q,z,hz,hθ,hend,ht,he⟩

end
end SpectralGeometry.AmmannBeenker
