module

public import SpectralGeometry.AmmannBeenkerNaturalSharpLeakage

public section

/-!
# Exact saturation by equal-energy replicas

First construct the bounded symmetric exchange perturbation and
certify its exact strength on an orthonormal pair. Concrete recurrent
cells and their full-space dynamics are subsequent checkpoints.
-/

namespace SpectralGeometry.AmmannBeenker

noncomputable section

/-- Static exchange of two real Hilbert directions. -/
@[expose] def naturalLeakageExchange (a b : TileHilbert Vertex) (ε : ℝ) :
    TileHilbert Vertex →L[ℝ] TileHilbert Vertex :=
  ε • (InnerProductSpace.rankOne ℝ b a + InnerProductSpace.rankOne ℝ a b)

theorem naturalLeakageExchange_apply (a b : TileHilbert Vertex)
    (ε : ℝ) (x : TileHilbert Vertex) :
    naturalLeakageExchange a b ε x =
      ε • (inner ℝ a x • b + inner ℝ b x • a) := by
  simp only [naturalLeakageExchange, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.add_apply, InnerProductSpace.rankOne_apply]

theorem naturalLeakageExchange_symmetric (a b : TileHilbert Vertex)
    (ε : ℝ) (x y : TileHilbert Vertex) :
    inner ℝ (naturalLeakageExchange a b ε x) y =
      inner ℝ x (naturalLeakageExchange a b ε y) := by
  simp only [naturalLeakageExchange_apply, real_inner_smul_left,
    real_inner_smul_right, inner_add_left, inner_add_right]
  rw [real_inner_comm x a, real_inner_comm x b]
  ring

theorem naturalLeakageExchange_left (a b : TileHilbert Vertex)
    (ha : ‖a‖ = 1) (hab : inner ℝ a b = 0) (ε : ℝ) :
    naturalLeakageExchange a b ε a = ε • b := by
  have haa : inner ℝ a a = 1 := by rw [real_inner_self_eq_norm_sq, ha, one_pow]
  have hba : inner ℝ b a = 0 := by rw [real_inner_comm, hab]
  simp only [naturalLeakageExchange_apply, haa, hba, one_smul, zero_smul, add_zero]

theorem naturalLeakageExchange_right (a b : TileHilbert Vertex)
    (hb : ‖b‖ = 1) (hab : inner ℝ a b = 0) (ε : ℝ) :
    naturalLeakageExchange a b ε b = ε • a := by
  have hbb : inner ℝ b b = 1 := by rw [real_inner_self_eq_norm_sq, hb, one_pow]
  simp only [naturalLeakageExchange_apply, hbb, hab, one_smul, zero_smul, zero_add]

theorem naturalLeakageExchange_zero_of_orthogonal (a b x : TileHilbert Vertex)
    (ha : inner ℝ a x = 0) (hb : inner ℝ b x = 0) (ε : ℝ) :
    naturalLeakageExchange a b ε x = 0 := by
  simp only [naturalLeakageExchange_apply, ha, hb, zero_smul, add_zero, smul_zero]

/-- Squared physical norm of any real linear combination of two
orthogonal unit vectors. -/
theorem naturalExchange_pair_norm_sq (a b : TileHilbert Vertex)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : inner ℝ a b = 0)
    (u v : ℝ) : ‖u • a + v • b‖ ^ 2 = u ^ 2 + v ^ 2 := by
  have haa : inner ℝ a a = 1 := by rw [real_inner_self_eq_norm_sq, ha, one_pow]
  have hbb : inner ℝ b b = 1 := by rw [real_inner_self_eq_norm_sq, hb, one_pow]
  have hba : inner ℝ b a = 0 := by rw [real_inner_comm, hab]
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, haa, hbb, hab, hba]
  ring

/-- Bessel's two-direction inequality, via the existing norm budget
for a symmetric idempotent bounded map. -/
theorem naturalExchange_coefficients_le (a b : TileHilbert Vertex)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : inner ℝ a b = 0)
    (x : TileHilbert Vertex) :
    inner ℝ a x ^ 2 + inner ℝ b x ^ 2 ≤ ‖x‖ ^ 2 := by
  let p : TileHilbert Vertex →L[ℝ] TileHilbert Vertex :=
    InnerProductSpace.rankOne ℝ a a + InnerProductSpace.rankOne ℝ b b
  have hp (y : TileHilbert Vertex) :
      p y = inner ℝ a y • a + inner ℝ b y • b := by
    simp only [p, ContinuousLinearMap.add_apply, InnerProductSpace.rankOne_apply]
  have hs (y z : TileHilbert Vertex) : inner ℝ (p y) z = inner ℝ y (p z) := by
    simp only [hp, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm y a, real_inner_comm y b]
    ring
  have haa : inner ℝ a a = 1 := by rw [real_inner_self_eq_norm_sq, ha, one_pow]
  have hbb : inner ℝ b b = 1 := by rw [real_inner_self_eq_norm_sq, hb, one_pow]
  have hba : inner ℝ b a = 0 := by rw [real_inner_comm, hab]
  have hi (y : TileHilbert Vertex) : p (p y) = p y := by
    rw [hp (p y), hp y]
    simp only [inner_add_right, real_inner_smul_right, haa, hbb, hab, hba,
      mul_one, mul_zero, add_zero, zero_add]
  have hbudget := naturalProjectionComplement_budget p hs hi x
  rw [hp, naturalExchange_pair_norm_sq a b ha hb hab] at hbudget
  linarith [sq_nonneg ‖naturalProjectionComplement p x‖]

/-- The operator norm is exactly the positive exchange strength,
not the sum of the two rank-one norm bounds. -/
theorem naturalLeakageExchange_norm (a b : TileHilbert Vertex)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : inner ℝ a b = 0)
    (ε : ℝ) (hε : 0 ≤ ε) : ‖naturalLeakageExchange a b ε‖ = ε := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ hε
    intro x
    have hpair : ‖inner ℝ a x • b + inner ℝ b x • a‖ ≤ ‖x‖ := by
      have he : ‖inner ℝ a x • b + inner ℝ b x • a‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [add_comm, naturalExchange_pair_norm_sq a b ha hb hab]
        linarith [naturalExchange_coefficients_le a b ha hb hab x]
      by_contra! hbad
      have hp := mul_pos (sub_pos.mpr hbad)
        (add_pos_of_pos_of_nonneg (lt_of_le_of_lt (norm_nonneg x) hbad) (norm_nonneg x))
      nlinarith only [hp, he]
    rw [naturalLeakageExchange_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hε]
    exact mul_le_mul_of_nonneg_left hpair hε
  · have h := (naturalLeakageExchange a b ε).le_opNorm a
    rw [naturalLeakageExchange_left a b ha hab, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hε, hb, ha, mul_one, mul_one] at h
    exact h

/-- Exact range description; both independent directions are attained
for nonzero strength, rather than merely a range inclusion. -/
theorem naturalLeakageExchange_range_iff (a b : TileHilbert Vertex)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : inner ℝ a b = 0)
    (ε : ℝ) (hε : 0 < ε) (y : TileHilbert Vertex) :
    (∃ x, naturalLeakageExchange a b ε x = y) ↔
      ∃ u v : ℝ, y = u • a + v • b := by
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨ε * inner ℝ b x, ε * inner ℝ a x, ?_⟩
    rw [naturalLeakageExchange_apply]
    module
  · rintro ⟨u, v, rfl⟩
    refine ⟨(v / ε) • a + (u / ε) • b, ?_⟩
    rw [map_add, map_smul, map_smul, naturalLeakageExchange_left a b ha hab,
      naturalLeakageExchange_right a b hb hab]
    have hv : v / ε * ε = v := div_mul_cancel₀ v (ne_of_gt hε)
    have hu : u / ε * ε = u := div_mul_cancel₀ u (ne_of_gt hε)
    rw [smul_smul, smul_smul, hv, hu, add_comm]

/-- If the first direction belongs to the selected image and the
second to its orthogonal complement, the escape block itself has
exactly the same norm as the full exchange. -/
theorem naturalLeakageExchange_coupling_norm
    (proj : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (hs : ∀ x y, inner ℝ (proj x) y = inner ℝ x (proj y))
    (hi : ∀ x, proj (proj x) = proj x)
    (a b : TileHilbert Vertex)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : inner ℝ a b = 0)
    (hpa : proj a = a) (hpb : proj b = 0)
    (ε : ℝ) (hε : 0 ≤ ε) :
    ‖naturalLeakageCoupling proj (naturalLeakageExchange a b ε)‖ = ε := by
  apply le_antisymm
  · exact (naturalLeakageCoupling_norm_le proj _ hs hi).trans
      (le_of_eq (naturalLeakageExchange_norm a b ha hb hab ε hε))
  · have h := (naturalLeakageCoupling proj (naturalLeakageExchange a b ε)).le_opNorm a
    rw [naturalLeakageCoupling_apply, hpa, naturalLeakageExchange_left a b ha hab,
      map_smul, naturalProjectionComplement_apply, hpb, sub_zero,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg hε, hb, ha, mul_one, mul_one] at h
    exact h

end
end SpectralGeometry.AmmannBeenker
