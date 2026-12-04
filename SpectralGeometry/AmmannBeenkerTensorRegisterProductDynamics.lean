module

public import SpectralGeometry.AmmannBeenkerTensorRegisterProtocol
public import Mathlib.Analysis.Calculus.Deriv.Mul

public section

/-!
# Product trajectories for noninteracting registers

The product operation is a bounded real-bilinear map on complex
square-summable waves. Its Leibniz rule lifts solutions of the
one-particle equation to the full pair equation. The product phase
and the exact norm are retained, not replaced by a direct sum.
-/

namespace SpectralGeometry.AmmannBeenker

noncomputable section

open scoped Classical

theorem registerProduct_norm {α β : Type*} (a : RegisterL2 α) (b : RegisterL2 β) :
    ‖registerProduct a b‖ = ‖a‖ * ‖b‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [registerProduct_norm_sq, mul_pow]

@[expose] def registerProductRealLinear (α β : Type*) :
    RegisterL2 α →ₗ[ℝ] RegisterL2 β →ₗ[ℝ] RegisterL2 (α × β) :=
  LinearMap.mk₂ ℝ registerProduct
    (fun a c b => registerProduct_add_left a c b)
    (fun r a b => by
      change registerProduct ((r : ℂ) • a) b = (r : ℂ) • registerProduct a b
      exact registerProduct_smul_left _ _ _)
    (fun a b d => registerProduct_add_right a b d)
    (fun r a b => by
      change registerProduct a ((r : ℂ) • b) = (r : ℂ) • registerProduct a b
      exact registerProduct_smul_right _ _ _)

@[expose] def registerProductBilinear (α β : Type*) :
    RegisterL2 α →L[ℝ] RegisterL2 β →L[ℝ] RegisterL2 (α × β) :=
  (registerProductRealLinear α β).mkContinuous₂ 1 (fun a b => by
    change ‖registerProduct a b‖ ≤ 1 * ‖a‖ * ‖b‖
    rw [registerProduct_norm, one_mul])

theorem registerProductBilinear_apply {α β : Type*}
    (a : RegisterL2 α) (b : RegisterL2 β) :
    registerProductBilinear α β a b = registerProduct a b := rfl

theorem registerProduct_deriv {α β : Type*}
    (a : ℝ → RegisterL2 α) (b : ℝ → RegisterL2 β)
    (da : RegisterL2 α) (db : RegisterL2 β) (t : ℝ)
    (ha : HasDerivAt a da t) (hb : HasDerivAt b db t) :
    HasDerivAt (fun s => registerProduct (a s) (b s))
      (registerProduct (a t) db + registerProduct da (b t)) t := by
  have hd := (registerProductBilinear α β).hasDerivAt_of_bilinear
    (fun _ => ha) (fun _ => hb)
  simpa only [registerProductBilinear_apply] using hd

/-- Two full-space single-particle solutions yield the noninteracting
two-particle solution under the same one-particle Hamiltonian. -/
theorem registerProduct_solvesAt {α : Type*}
    (h : RegisterL2 α →L[ℂ] RegisterL2 α) (a b : ℝ → RegisterL2 α) (t : ℝ)
    (ha : HasDerivAt a ((-Complex.I) • h (a t)) t)
    (hb : HasDerivAt b ((-Complex.I) • h (b t)) t) :
    HasDerivAt (fun s => registerProduct (a s) (b s))
      ((-Complex.I) • registerPairHamiltonian h (registerProduct (a t) (b t))) t := by
  have hd := registerProduct_deriv a b _ _ t ha hb
  rw [registerProduct_smul_right, registerProduct_smul_left] at hd
  rw [registerPairHamiltonian_product, smul_add, add_comm]
  exact hd

theorem registerProduct_continuous {α β : Type*}
    (a : ℝ → RegisterL2 α) (b : ℝ → RegisterL2 β)
    (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun t => registerProduct (a t) (b t)) := by
  have hd := ((registerProductBilinear α β).continuous.comp ha).clm_apply hb
  simpa only [Function.comp_def, registerProductBilinear_apply] using hd

theorem registerProduct_phase {α β : Type*}
    (z u : ℂ) (a : RegisterL2 α) (b : RegisterL2 β) :
    registerProduct (z • a) (u • b) = (z * u) • registerProduct a b := by
  rw [registerProduct_smul_left, registerProduct_smul_right, smul_smul]

theorem registerProduct_unit {α β : Type*}
    (a : RegisterL2 α) (b : RegisterL2 β) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ‖registerProduct a b‖ = 1 := by
  rw [registerProduct_norm, ha, hb, mul_one]

/-- Every product of arbitrary ring-plane combinations lies in the
actual four-dimensional computational plane. -/
theorem naturalRingProduct_mem (v w : Vertex) (a b c d : ℂ) :
    registerProduct (a • naturalRegisterRing v false + b • naturalRegisterRing v true)
      (c • naturalRegisterRing w false + d • naturalRegisterRing w true) ∈
        naturalPairPlane v w := by
  rw [registerProduct_add_left, registerProduct_add_right, registerProduct_add_right]
  simp only [registerProduct_smul_left, registerProduct_smul_right, smul_smul]
  change ((c * a) • naturalPairBasis v w (false,false) +
      (d * a) • naturalPairBasis v w (false,true)) +
    ((c * b) • naturalPairBasis v w (true,false) +
      (d * b) • naturalPairBasis v w (true,true)) ∈ naturalPairPlane v w
  exact (naturalPairPlane v w).add_mem
    ((naturalPairPlane v w).add_mem
      ((naturalPairPlane v w).smul_mem _ (naturalPairBasis_mem v w _))
      ((naturalPairPlane v w).smul_mem _ (naturalPairBasis_mem v w _)))
    ((naturalPairPlane v w).add_mem
      ((naturalPairPlane v w).smul_mem _ (naturalPairBasis_mem v w _))
      ((naturalPairPlane v w).smul_mem _ (naturalPairBasis_mem v w _)))

/-- The measured joint ring amplitude factors into the two local
amplitudes for products, without any assertion about entangled states. -/
theorem naturalRingProduct_amplitude (v w : Vertex) (a b : RegisterL2 Vertex)
    (p : Bool × Bool) :
    inner ℂ (naturalPairBasis v w p) (registerProduct a b) =
      inner ℂ (naturalRegisterRing v p.1) a *
        inner ℂ (naturalRegisterRing w p.2) b := by
  unfold naturalPairBasis
  exact registerProduct_inner _ _ _ _

theorem naturalRingProduct_probability (v w : Vertex) (a b : RegisterL2 Vertex)
    (p : Bool × Bool) :
    ‖inner ℂ (naturalPairBasis v w p) (registerProduct a b)‖ ^ 2 =
      ‖inner ℂ (naturalRegisterRing v p.1) a‖ ^ 2 *
        ‖inner ℂ (naturalRegisterRing w p.2) b‖ ^ 2 := by
  rw [naturalRingProduct_amplitude, norm_mul, mul_pow]

theorem naturalExchangeProduct_probability (fermionic : Bool) (v w : Vertex)
    (hd : ∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
      n + v.val ≠ m + w.val)
    (a b : RegisterL2 Vertex) (hab : registerProduct a b ∈ naturalPairPlane v w)
    (p : Bool × Bool) :
    ‖inner ℂ (naturalExchangeBasis fermionic v w p)
      (registerExchangeLinear fermionic (registerProduct a b))‖ ^ 2 =
      ‖inner ℂ (naturalRegisterRing v p.1) a‖ ^ 2 *
        ‖inner ℂ (naturalRegisterRing w p.2) b‖ ^ 2 := by
  unfold naturalExchangeBasis
  rw [naturalExchange_inner fermionic v w hd _ _ (naturalPairBasis_mem v w p) hab,
    naturalRingProduct_probability]

end
end SpectralGeometry.AmmannBeenker
