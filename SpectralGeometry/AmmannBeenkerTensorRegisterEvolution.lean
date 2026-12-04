module

public import SpectralGeometry.AmmannBeenkerTensorRegisterExchange
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Topology.Piecewise

public section

/-!
# Full bounded complex evolution for the two-particle register

The propagator is the Banach-algebra exponential on the entire
square-summable space. Unitarity, the differential equation, and
invariance of closed encoded spaces are not assumptions.
-/

namespace SpectralGeometry.AmmannBeenker

noncomputable section

open scoped Classical

@[expose] def registerGenerator {α : Type*}
    (h : RegisterL2 α →L[ℂ] RegisterL2 α) :
    RegisterL2 α →L[ℂ] RegisterL2 α :=
  (-Complex.I) • h

@[expose] def registerPropagator {α : Type*}
    (h : RegisterL2 α →L[ℂ] RegisterL2 α) (t : ℝ) :
    RegisterL2 α →L[ℂ] RegisterL2 α :=
  NormedSpace.exp (t • registerGenerator h)

theorem registerPropagator_zero {α : Type*}
    (h : RegisterL2 α →L[ℂ] RegisterL2 α) (f : RegisterL2 α) :
    registerPropagator h 0 f = f := by
  unfold registerPropagator
  have hz : (0 : ℝ) • registerGenerator h = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    apply lp.ext
    funext i
    change ((0 : ℝ) : ℂ) * (registerGenerator h x i) = 0
    rw [Complex.ofReal_zero, zero_mul]
  rw [hz, NormedSpace.exp_zero]
  rfl

theorem registerPropagator_deriv {α : Type*}
    (h : RegisterL2 α →L[ℂ] RegisterL2 α) (f : RegisterL2 α) (t : ℝ) :
    HasDerivAt (fun s : ℝ => registerPropagator h s f)
      ((-Complex.I) • h (registerPropagator h t f)) t := by
  let G := registerGenerator h
  have he := hasDerivAt_exp_smul_const' (𝕂 := ℝ) G t
  let L := (ContinuousLinearMap.apply ℂ (RegisterL2 α) f).restrictScalars ℝ
  have hd := L.hasFDerivAt.comp_hasDerivAt t he
  change HasDerivAt (fun s : ℝ => NormedSpace.exp (s • G) f)
    ((G * NormedSpace.exp (t • G)) f) t at hd
  exact hd

theorem registerPropagator_continuous {α : Type*}
    (h : RegisterL2 α →L[ℂ] RegisterL2 α) (f : RegisterL2 α) :
    Continuous (fun t : ℝ => registerPropagator h t f) :=
  continuous_iff_continuousAt.mpr fun t => (registerPropagator_deriv h f t).continuousAt

theorem registerGenerator_skew {α : Type*}
    (h : RegisterL2 α →L[ℂ] RegisterL2 α) (hh : IsSelfAdjoint h) :
    star (registerGenerator h) = -registerGenerator h := by
  have hs : star h = h := hh
  unfold registerGenerator
  rw [star_smul, hs, star_neg, Complex.star_def, Complex.conj_I]
  simp only [neg_neg]
  simpa only [neg_neg] using
    (neg_smul (-Complex.I) h)

theorem registerPropagator_unitary {α : Type*}
    (h : RegisterL2 α →L[ℂ] RegisterL2 α) (hh : IsSelfAdjoint h) (t : ℝ) :
    registerPropagator h t ∈ unitary (RegisterL2 α →L[ℂ] RegisterL2 α) := by
  letI : NormedAlgebra ℚ (RegisterL2 α →L[ℂ] RegisterL2 α) := {
    norm_smul_le := fun q x => by
      rw [← smul_one_smul ℝ q x, Rat.smul_one_eq_cast, norm_smul, Rat.norm_cast_real] }
  unfold registerPropagator
  apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
  rw [skewAdjoint.mem_iff]
  change star ((t : ℂ) • registerGenerator h) = -((t : ℂ) • registerGenerator h)
  rw [star_smul, Complex.star_def, Complex.conj_ofReal, registerGenerator_skew h hh]
  exact smul_neg (t : ℂ) (registerGenerator h)

theorem registerPropagator_norm {α : Type*}
    (h : RegisterL2 α →L[ℂ] RegisterL2 α) (hh : IsSelfAdjoint h)
    (f : RegisterL2 α) (t : ℝ) :
    ‖registerPropagator h t f‖ = ‖f‖ :=
  ContinuousLinearMap.norm_map_of_mem_unitary (registerPropagator_unitary h hh t) f

/-- An exponential preserves every closed subspace invariant under the Hamiltonian. -/
theorem registerPropagator_mem {α : Type*}
    (h : RegisterL2 α →L[ℂ] RegisterL2 α)
    (K : Submodule ℂ (RegisterL2 α)) (hc : IsClosed (K : Set (RegisterL2 α)))
    (hk : ∀ f ∈ K, h f ∈ K) (f : RegisterL2 α) (hf : f ∈ K) (t : ℝ) :
    registerPropagator h t f ∈ K := by
  let G : RegisterL2 α →L[ℂ] RegisterL2 α := t • registerGenerator h
  have hG (x : RegisterL2 α) (hx : x ∈ K) : G x ∈ K := by
    change t • ((-Complex.I) • h x) ∈ K
    change (t : ℂ) • ((-Complex.I) • h x) ∈ K
    exact K.smul_mem (t : ℂ) (K.smul_mem (-Complex.I) (hk x hx))
  have hp (n : ℕ) : (G ^ n) f ∈ K := by
    induction n with
    | zero => simpa using hf
    | succ n ih =>
      rw [pow_succ']
      change G ((G ^ n) f) ∈ K
      exact hG _ ih
  let L := ContinuousLinearMap.apply ℂ (RegisterL2 α) f
  have hs := NormedSpace.expSeries_summable' (𝕂 := ℂ) G
  change NormedSpace.exp G f ∈ K
  rw [NormedSpace.exp_eq_tsum ℂ]
  change L (∑' n : ℕ, ((Nat.factorial n : ℂ)⁻¹) • G ^ n) ∈ K
  rw [L.map_tsum hs]
  apply tsum_mem hc
  intro n
  rw [map_smul]
  exact K.smul_mem _ (hp n)

/-- Glue three unit-duration intervals, with the first and last branches
extended beyond the protocol endpoints for convenience. -/
@[expose] def registerThreePulse {α : Type*}
    (h₁ h₂ h₃ : RegisterL2 α →L[ℂ] RegisterL2 α)
    (f : RegisterL2 α) (t : ℝ) : RegisterL2 α :=
  if t ≤ 1 then registerPropagator h₁ t f
  else if t ≤ 2 then registerPropagator h₂ (t - 1) (registerPropagator h₁ 1 f)
  else registerPropagator h₃ (t - 2)
    (registerPropagator h₂ 1 (registerPropagator h₁ 1 f))

theorem registerThreePulse_initial {α : Type*}
    (h₁ h₂ h₃ : RegisterL2 α →L[ℂ] RegisterL2 α) (f : RegisterL2 α) :
    registerThreePulse h₁ h₂ h₃ f 0 = f := by
  unfold registerThreePulse
  rw [if_pos (by norm_num : (0 : ℝ) ≤ 1), registerPropagator_zero]

theorem registerThreePulse_continuous {α : Type*}
    (h₁ h₂ h₃ : RegisterL2 α →L[ℂ] RegisterL2 α) (f : RegisterL2 α) :
    Continuous (registerThreePulse h₁ h₂ h₃ f) := by
  unfold registerThreePulse
  apply Continuous.if
  · intro t ht
    change t ∈ frontier (Set.Iic (1 : ℝ)) at ht
    rw [frontier_Iic, Set.mem_singleton_iff] at ht
    subst t
    rw [if_pos (by norm_num : (1 : ℝ) ≤ 2), sub_self, registerPropagator_zero]
  · exact registerPropagator_continuous h₁ f
  · apply Continuous.if
    · intro t ht
      change t ∈ frontier (Set.Iic (2 : ℝ)) at ht
      rw [frontier_Iic, Set.mem_singleton_iff] at ht
      subst t
      rw [show (2 : ℝ) - 1 = 1 by norm_num, sub_self, registerPropagator_zero]
    · exact (registerPropagator_continuous h₂ _).comp (continuous_id.sub continuous_const)
    · exact (registerPropagator_continuous h₃ _).comp (continuous_id.sub continuous_const)

theorem registerThreePulse_norm {α : Type*}
    (h₁ h₂ h₃ : RegisterL2 α →L[ℂ] RegisterL2 α)
    (h1 : IsSelfAdjoint h₁) (h2 : IsSelfAdjoint h₂) (h3 : IsSelfAdjoint h₃)
    (f : RegisterL2 α) (t : ℝ) :
    ‖registerThreePulse h₁ h₂ h₃ f t‖ = ‖f‖ := by
  unfold registerThreePulse
  split_ifs <;> simp only [registerPropagator_norm h₁ h1, registerPropagator_norm h₂ h2,
    registerPropagator_norm h₃ h3]

theorem registerThreePulse_mem {α : Type*}
    (h₁ h₂ h₃ : RegisterL2 α →L[ℂ] RegisterL2 α)
    (K : Submodule ℂ (RegisterL2 α)) (hc : IsClosed (K : Set (RegisterL2 α)))
    (h1 : ∀ f ∈ K, h₁ f ∈ K) (h2 : ∀ f ∈ K, h₂ f ∈ K)
    (h3 : ∀ f ∈ K, h₃ f ∈ K)
    (f : RegisterL2 α) (hf : f ∈ K) (t : ℝ) :
    registerThreePulse h₁ h₂ h₃ f t ∈ K := by
  unfold registerThreePulse
  split_ifs
  · exact registerPropagator_mem h₁ K hc h1 f hf t
  · exact registerPropagator_mem h₂ K hc h2 _ (registerPropagator_mem h₁ K hc h1 f hf 1) _
  · exact registerPropagator_mem h₃ K hc h3 _
      (registerPropagator_mem h₂ K hc h2 _ (registerPropagator_mem h₁ K hc h1 f hf 1) 1) _

/-- The actual controlled pair evolution on each open interval. -/
theorem naturalPairPropagator_norm (S : Finset Vertex) (δ η : Vertex → ℝ)
    (f : AmmannBeenkerTwoParticleHilbert) (t : ℝ) :
    ‖registerPropagator (naturalPairHamiltonian S δ η) t f‖ = ‖f‖ :=
  registerPropagator_norm _ (naturalPairHamiltonian_selfAdjoint S δ η) f t

end
end SpectralGeometry.AmmannBeenker
