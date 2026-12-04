module

public import SpectralGeometry.AmmannBeenkerNaturalFinitePreparation

public section

/-!
# Logical coefficient algebra for the proposed tensor register

This is the finite logical-coordinate layer only. It does not construct
the full-space tensor operator, prove the product map into graph ℓ²,
or verify the identical-particle embedding.
-/

namespace SpectralGeometry.AmmannBeenker

noncomputable section

open scoped BigOperators

/-- Product coefficient for a logical measurement string. -/
@[expose] def tensorRegisterCoefficient {N : ℕ}
    (a : Fin N → Bool → ℂ) (b : Fin N → Bool) : ℂ :=
  ∏ j, a j (b j)

/-- The number of computational basis labels. Independence of the
corresponding infinite-space vectors is a separate obligation. -/
theorem tensorRegister_label_count (N : ℕ) :
    Fintype.card (Fin N → Bool) = 2 ^ N := by
  simp

/-- Multiplying each local target by its own phase multiplies every
product coefficient by the same global phase. -/
theorem tensorRegisterCoefficient_phase {N : ℕ}
    (a : Fin N → Bool → ℂ) (z : Fin N → ℂ) (b : Fin N → Bool) :
    tensorRegisterCoefficient (fun j k => z j * a j k) b =
      (∏ j, z j) * tensorRegisterCoefficient a b := by
  unfold tensorRegisterCoefficient
  rw [Finset.prod_mul_distrib]

/-- A finite product of unit-modulus local phases is unit-modulus. -/
theorem tensorRegister_phase_norm {N : ℕ} (z : Fin N → ℂ)
    (hz : ∀ j, ‖z j‖ = 1) :
    ‖∏ j, z j‖ = 1 := by
  classical
  have aux (s : Finset (Fin N)) : ‖∏ j ∈ s, z j‖ = 1 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.prod_insert hj, norm_mul, hz j, ih, mul_one]
  exact aux Finset.univ

/-- The probability associated with a product coefficient factors into
the local squared moduli. Interpreting these as full-space Born
probabilities requires the isometric register encoding. -/
theorem tensorRegisterCoefficient_probability {N : ℕ}
    (a : Fin N → Bool → ℂ) (b : Fin N → Bool) :
    ‖tensorRegisterCoefficient a b‖ ^ 2 =
      ∏ j, ‖a j (b j)‖ ^ 2 := by
  classical
  unfold tensorRegisterCoefficient
  have aux (s : Finset (Fin N)) :
      ‖∏ j ∈ s, a j (b j)‖ ^ 2 =
        ∏ j ∈ s, ‖a j (b j)‖ ^ 2 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.prod_insert hj, norm_mul, mul_pow, ih]
  exact aux Finset.univ

/-- Normalization of the four logical product coefficients for two
individually normalized local states. -/
theorem tensorRegister_two_weight (a b : Bool → ℂ)
    (ha : (∑ k : Bool, ‖a k‖ ^ 2) = 1)
    (hb : (∑ k : Bool, ‖b k‖ ^ 2) = 1) :
    (∑ k : Bool, ∑ l : Bool, ‖a k * b l‖ ^ 2) = 1 := by
  calc
    _ = ∑ k : Bool, ∑ l : Bool, ‖a k‖ ^ 2 * ‖b l‖ ^ 2 := by
      simp only [norm_mul, mul_pow]
    _ = (∑ k : Bool, ‖a k‖ ^ 2) * (∑ l : Bool, ‖b l‖ ^ 2) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.mul_sum]
    _ = 1 := by rw [ha, hb, mul_one]

end
end SpectralGeometry.AmmannBeenker
