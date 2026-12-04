module

public import SpectralGeometry.AmmannBeenkerTensorRegisterEvolution
public import Mathlib.Analysis.Normed.Module.FiniteDimension

public section

/-!
# Actual controlled two-particle register dynamics

The three Hamiltonians are the noninteracting lifts of the very same
common controls used in the one-particle simultaneous preparation.
The ordered and exchange-encoded planes are closed and reducing.
The switched evolution is continuous and solves Schrödinger's equation
on the three open pulse intervals.
-/

namespace SpectralGeometry.AmmannBeenker

noncomputable section

open scoped Classical InnerProductSpace Topology
open Filter

theorem naturalPairPlane_closed (v w : Vertex) :
    IsClosed (naturalPairPlane v w : Set AmmannBeenkerTwoParticleHilbert) := by
  unfold naturalPairPlane
  letI : FiniteDimensional ℂ (Submodule.span ℂ (Set.range (naturalPairBasis v w))) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  exact Submodule.closed_of_finiteDimensional _

theorem naturalExchangePlane_closed (fermionic : Bool) (v w : Vertex) :
    IsClosed (naturalExchangePlane fermionic v w : Set AmmannBeenkerTwoParticleHilbert) := by
  unfold naturalExchangePlane
  letI : FiniteDimensional ℂ (Submodule.span ℂ (Set.range (naturalExchangeBasis fermionic v w))) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  exact Submodule.closed_of_finiteDimensional _

theorem registerThreePulse_deriv_first {α : Type*}
    (h₁ h₂ h₃ : RegisterL2 α →L[ℂ] RegisterL2 α)
    (f : RegisterL2 α) (t : ℝ) (ht : t < 1) :
    HasDerivAt (registerThreePulse h₁ h₂ h₃ f)
      ((-Complex.I) • h₁ (registerThreePulse h₁ h₂ h₃ f t)) t := by
  have he : registerThreePulse h₁ h₂ h₃ f =ᶠ[𝓝 t]
      (fun s => registerPropagator h₁ s f) := by
    filter_upwards [gt_mem_nhds ht] with s hs
    simp only [registerThreePulse, if_pos (le_of_lt hs)]
  have hd := (registerPropagator_deriv h₁ f t).congr_of_eventuallyEq he
  rw [he.eq_of_nhds]
  exact hd

theorem registerThreePulse_deriv_second {α : Type*}
    (h₁ h₂ h₃ : RegisterL2 α →L[ℂ] RegisterL2 α)
    (f : RegisterL2 α) (t : ℝ) (h1 : 1 < t) (h2 : t < 2) :
    HasDerivAt (registerThreePulse h₁ h₂ h₃ f)
      ((-Complex.I) • h₂ (registerThreePulse h₁ h₂ h₃ f t)) t := by
  let g := registerPropagator h₁ 1 f
  have he : registerThreePulse h₁ h₂ h₃ f =ᶠ[𝓝 t]
      (fun s => registerPropagator h₂ (s - 1) g) := by
    filter_upwards [lt_mem_nhds h1, gt_mem_nhds h2] with s hs1 hs2
    simp only [registerThreePulse, if_neg (not_le_of_gt hs1), if_pos (le_of_lt hs2), g]
  have hd := (registerPropagator_deriv h₂ g (t - 1)).scomp t
    ((hasDerivAt_id t).sub_const 1)
  have hd' : HasDerivAt (fun s : ℝ => registerPropagator h₂ (s - 1) g)
      ((-Complex.I) • h₂ (registerPropagator h₂ (t - 1) g)) t := by
    simpa only [Function.comp_def, id_eq, one_smul] using hd
  rw [he.eq_of_nhds]
  exact hd'.congr_of_eventuallyEq he

theorem registerThreePulse_deriv_third {α : Type*}
    (h₁ h₂ h₃ : RegisterL2 α →L[ℂ] RegisterL2 α)
    (f : RegisterL2 α) (t : ℝ) (ht : 2 < t) :
    HasDerivAt (registerThreePulse h₁ h₂ h₃ f)
      ((-Complex.I) • h₃ (registerThreePulse h₁ h₂ h₃ f t)) t := by
  let g := registerPropagator h₂ 1 (registerPropagator h₁ 1 f)
  have he : registerThreePulse h₁ h₂ h₃ f =ᶠ[𝓝 t]
      (fun s => registerPropagator h₃ (s - 2) g) := by
    filter_upwards [lt_mem_nhds ht] with s hs
    have hs1 : 1 < s := by linarith
    simp only [registerThreePulse, if_neg (not_le_of_gt hs1), if_neg (not_le_of_gt hs), g]
  have hd := (registerPropagator_deriv h₃ g (t - 2)).scomp t
    ((hasDerivAt_id t).sub_const 2)
  have hd' : HasDerivAt (fun s : ℝ => registerPropagator h₃ (s - 2) g)
      ((-Complex.I) • h₃ (registerPropagator h₃ (t - 2) g)) t := by
    simpa only [Function.comp_def, id_eq, one_smul] using hd
  rw [he.eq_of_nhds]
  exact hd'.congr_of_eventuallyEq he

@[expose] def naturalPairPulseFirst (S : Finset Vertex) (p : Vertex → ℝ) :=
  naturalPairHamiltonian S (fun _ => 1 / 16) p

@[expose] def naturalPairPulseSecond (S : Finset Vertex) (θ : Vertex → ℝ) :=
  naturalPairHamiltonian S (fun v => 1 / 16 + -2 * θ v) (fun _ => 0)

@[expose] def naturalPairPulseThird (S : Finset Vertex) (q : Vertex → ℝ) :=
  naturalPairHamiltonian S (fun _ => 1 / 16) q

@[expose] def naturalPairProtocol (S : Finset Vertex) (p θ q : Vertex → ℝ)
    (f : AmmannBeenkerTwoParticleHilbert) (t : ℝ) : AmmannBeenkerTwoParticleHilbert :=
  registerThreePulse (naturalPairPulseFirst S p) (naturalPairPulseSecond S θ)
    (naturalPairPulseThird S q) f t

theorem naturalPairProtocol_dynamics (S : Finset Vertex) (p θ q : Vertex → ℝ)
    (f : AmmannBeenkerTwoParticleHilbert) :
    naturalPairProtocol S p θ q f 0 = f ∧
    Continuous (naturalPairProtocol S p θ q f) ∧
    (∀ t, ‖naturalPairProtocol S p θ q f t‖ = ‖f‖) ∧
    (∀ t, 0 < t → t < 1 → HasDerivAt (naturalPairProtocol S p θ q f)
      ((-Complex.I) • naturalPairPulseFirst S p (naturalPairProtocol S p θ q f t)) t) ∧
    (∀ t, 1 < t → t < 2 → HasDerivAt (naturalPairProtocol S p θ q f)
      ((-Complex.I) • naturalPairPulseSecond S θ (naturalPairProtocol S p θ q f t)) t) ∧
    (∀ t, 2 < t → t < 3 → HasDerivAt (naturalPairProtocol S p θ q f)
      ((-Complex.I) • naturalPairPulseThird S q (naturalPairProtocol S p θ q f t)) t) := by
  refine ⟨registerThreePulse_initial _ _ _ _, registerThreePulse_continuous _ _ _ _, ?_, ?_, ?_, ?_⟩
  · intro t
    exact registerThreePulse_norm _ _ _ (naturalPairHamiltonian_selfAdjoint _ _ _)
      (naturalPairHamiltonian_selfAdjoint _ _ _) (naturalPairHamiltonian_selfAdjoint _ _ _) f t
  · intro t _ ht
    exact registerThreePulse_deriv_first _ _ _ f t ht
  · intro t h1 h2
    exact registerThreePulse_deriv_second _ _ _ f t h1 h2
  · intro t ht _
    exact registerThreePulse_deriv_third _ _ _ f t ht

theorem naturalPairProtocol_mem (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
        n + v.val ≠ m + w.val)
    (p θ q : Vertex → ℝ) (v w : Vertex) (hv : v ∈ S) (hw : w ∈ S)
    (f : AmmannBeenkerTwoParticleHilbert) (hf : f ∈ naturalPairPlane v w) (t : ℝ) :
    naturalPairProtocol S p θ q f t ∈ naturalPairPlane v w := by
  exact registerThreePulse_mem _ _ _ _ (naturalPairPlane_closed v w)
    (naturalPairPlane_invariant S hp hd _ _ v w hv hw)
    (naturalPairPlane_invariant S hp hd _ _ v w hv hw)
    (naturalPairPlane_invariant S hp hd _ _ v w hv hw) f hf t

theorem naturalExchangeProtocol_mem (fermionic : Bool) (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
        n + v.val ≠ m + w.val)
    (p θ q : Vertex → ℝ) (v w : Vertex) (hv : v ∈ S) (hw : w ∈ S)
    (f : AmmannBeenkerTwoParticleHilbert) (hf : f ∈ naturalExchangePlane fermionic v w)
    (t : ℝ) :
    naturalPairProtocol S p θ q f t ∈ naturalExchangePlane fermionic v w := by
  exact registerThreePulse_mem _ _ _ _ (naturalExchangePlane_closed fermionic v w)
    (naturalExchangePlane_invariant fermionic S hp hd _ _ v w hv hw)
    (naturalExchangePlane_invariant fermionic S hp hd _ _ v w hv hw)
    (naturalExchangePlane_invariant fermionic S hp hd _ _ v w hv hw) f hf t

theorem naturalExchangeProtocol_support (fermionic : Bool) (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
        n + v.val ≠ m + w.val)
    (p θ q : Vertex → ℝ) (v w : Vertex) (hv : v ∈ S) (hw : w ∈ S)
    (f : AmmannBeenkerTwoParticleHilbert) (hf : f ∈ naturalExchangePlane fermionic v w)
    (t : ℝ) (x y : Vertex)
    (hxy : ¬ ((naturalRegisterCell v x ∧ naturalRegisterCell w y) ∨
      (naturalRegisterCell v y ∧ naturalRegisterCell w x))) :
    naturalPairProtocol S p θ q f t (x,y) = 0 := by
  obtain ⟨g,hg,he⟩ := naturalExchangePlane_representation fermionic v w _
    (naturalExchangeProtocol_mem fermionic S hp hd p θ q v w hv hw f hf t)
  rw [← he]
  exact naturalExchange_zero_outside fermionic v w g hg x y hxy

theorem naturalExchangeProtocol_symmetry (fermionic : Bool) (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
        n + v.val ≠ m + w.val)
    (p θ q : Vertex → ℝ) (v w : Vertex) (hv : v ∈ S) (hw : w ∈ S)
    (f : AmmannBeenkerTwoParticleHilbert) (hf : f ∈ naturalExchangePlane fermionic v w)
    (t : ℝ) :
    registerSwap (naturalPairProtocol S p θ q f t) =
      if fermionic then -(naturalPairProtocol S p θ q f t)
      else naturalPairProtocol S p θ q f t := by
  obtain ⟨g,hg,he⟩ := naturalExchangePlane_representation fermionic v w _
    (naturalExchangeProtocol_mem fermionic S hp hd p θ q v w hv hw f hf t)
  rw [← he]
  exact registerExchangeLinear_eigen fermionic g

/-- The actual ordered and exchange planes are reducing on every control interval. -/
theorem naturalPairPlane_orthogonal_invariant (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
        n + v.val ≠ m + w.val)
    (δ η : Vertex → ℝ) (v w : Vertex) (hv : v ∈ S) (hw : w ∈ S)
    (f : AmmannBeenkerTwoParticleHilbert) (hf : f ∈ (naturalPairPlane v w)ᗮ) :
    naturalPairHamiltonian S δ η f ∈ (naturalPairPlane v w)ᗮ := by
  exact registerInvariant_orthogonal _ (fun x y =>
    (naturalPairHamiltonian_selfAdjoint S δ η).isSymmetric x y) _
    (naturalPairPlane_invariant S hp hd δ η v w hv hw) f hf

theorem naturalExchangePlane_orthogonal_invariant (fermionic : Bool) (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
        n + v.val ≠ m + w.val)
    (δ η : Vertex → ℝ) (v w : Vertex) (hv : v ∈ S) (hw : w ∈ S)
    (f : AmmannBeenkerTwoParticleHilbert) (hf : f ∈ (naturalExchangePlane fermionic v w)ᗮ) :
    naturalPairHamiltonian S δ η f ∈ (naturalExchangePlane fermionic v w)ᗮ := by
  exact registerInvariant_orthogonal _ (fun x y =>
    (naturalPairHamiltonian_selfAdjoint S δ η).isSymmetric x y) _
    (naturalExchangePlane_invariant fermionic S hp hd δ η v w hv hw) f hf

end
end SpectralGeometry.AmmannBeenker
