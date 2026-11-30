module

public import SpectralGeometry.AmmannBeenkerNaturalRingProjection

public section

/-!
# Exact rank-two leakage coupling

The maximum of the two-variable quadratic form is proved by completing
a square and exhibiting an attaining nonzero coefficient pair. The
operator-norm argument is on the full infinite Hilbert space.
-/

namespace SpectralGeometry.AmmannBeenker

noncomputable section

/-- Larger root of the characteristic polynomial of a symmetric two-by-two matrix. -/
@[expose] def naturalGramTop (U V W : ℝ) : ℝ :=
  (U + V + Real.sqrt ((U - V) ^ 2 + 4 * W ^ 2)) / 2

theorem naturalGramTop_properties (U V W : ℝ) :
    U ≤ naturalGramTop U V W ∧ V ≤ naturalGramTop U V W ∧
      (naturalGramTop U V W - U) * (naturalGramTop U V W - V) = W ^ 2 := by
  let D := Real.sqrt ((U - V) ^ 2 + 4 * W ^ 2)
  have hd : D ^ 2 = (U - V) ^ 2 + 4 * W ^ 2 := Real.sq_sqrt (by positivity)
  have hd0 : 0 ≤ D := Real.sqrt_nonneg _
  have hbound (z : ℝ) (hz : z ^ 2 ≤ D ^ 2) : z ≤ D := by
    by_contra! hbad
    have hm := mul_pos (sub_pos.mpr hbad)
      (add_pos_of_pos_of_nonneg (lt_of_le_of_lt hd0 hbad) hd0)
    nlinarith only [hm, hz]
  have h1 : U - V ≤ D := hbound _ (by rw [hd]; nlinarith only [sq_nonneg W])
  have h2 : V - U ≤ D := hbound _ (by rw [hd]; nlinarith only [sq_nonneg W])
  change U ≤ (U + V + D) / 2 ∧ V ≤ (U + V + D) / 2 ∧
    ((U + V + D) / 2 - U) * ((U + V + D) / 2 - V) = W ^ 2
  exact ⟨by linarith, by linarith, by nlinarith only [hd]⟩

/-- The larger root is an upper bound for every Rayleigh quotient,
without requiring the matrix to be positive semidefinite. -/
theorem naturalGramTop_quadratic_le (U V W c d : ℝ) :
    U * c ^ 2 + 2 * W * c * d + V * d ^ 2 ≤
      naturalGramTop U V W * (c ^ 2 + d ^ 2) := by
  let L := naturalGramTop U V W
  let A := L - U
  let B := L - V
  obtain ⟨hu, hv, hdet⟩ := naturalGramTop_properties U V W
  have ha : 0 ≤ A := sub_nonneg.mpr hu
  have hb : 0 ≤ B := sub_nonneg.mpr hv
  have hab : A * B = W ^ 2 := hdet
  have hq : 0 ≤ A * c ^ 2 - 2 * W * c * d + B * d ^ 2 := by
    by_cases hzero : A = 0
    · have hw : W = 0 := by
        rw [hzero, zero_mul] at hab
        nlinarith only [hab]
      rw [hzero, hw]
      simpa only [zero_mul, mul_zero, sub_zero, zero_add] using mul_nonneg hb (sq_nonneg d)
    · have hap : 0 < A := lt_of_le_of_ne ha (Ne.symm hzero)
      have he : A * (A * c ^ 2 - 2 * W * c * d + B * d ^ 2) =
          (A * c - W * d) ^ 2 := by
        calc
          _ = (A * c - W * d) ^ 2 + (A * B - W ^ 2) * d ^ 2 := by ring
          _ = _ := by rw [hab, sub_self, zero_mul, add_zero]
      by_contra! hneg
      have hn := mul_neg_of_pos_of_neg hap hneg
      rw [he] at hn
      exact (not_lt_of_ge (sq_nonneg _)) hn
  change U * c ^ 2 + 2 * W * c * d + V * d ^ 2 ≤ L * (c ^ 2 + d ^ 2)
  dsimp only [A, B] at hq
  nlinarith only [hq]

/-- A nonzero real coefficient pair attains the upper bound. This includes
the repeated-root and zero-matrix cases without division by a coefficient. -/
theorem naturalGramTop_attained (U V W : ℝ) :
    ∃ c d : ℝ, 0 < c ^ 2 + d ^ 2 ∧
      U * c ^ 2 + 2 * W * c * d + V * d ^ 2 =
        naturalGramTop U V W * (c ^ 2 + d ^ 2) := by
  let L := naturalGramTop U V W
  obtain ⟨hu, hv, hdet⟩ := naturalGramTop_properties U V W
  change (L - U) * (L - V) = W ^ 2 at hdet
  by_cases hzero : L - U = 0
  · refine ⟨1, 0, by norm_num, ?_⟩
    change U * 1 ^ 2 + 2 * W * 1 * 0 + V * 0 ^ 2 = L * (1 ^ 2 + 0 ^ 2)
    nlinarith only [hzero]
  · have hp : 0 < L - U := lt_of_le_of_ne (sub_nonneg.mpr hu) (Ne.symm hzero)
    have hsq := mul_pos hp hp
    refine ⟨W, L - U, by nlinarith only [hsq, sq_nonneg W], ?_⟩
    change U * W ^ 2 + 2 * W * W * (L - U) + V * (L - U) ^ 2 =
      L * (W ^ 2 + (L - U) ^ 2)
    calc
      _ = L * (W ^ 2 + (L - U) ^ 2) +
          (L - U) * (W ^ 2 - (L - U) * (L - V)) := by ring
      _ = _ := by rw [hdet, sub_self, mul_zero, add_zero]

theorem naturalGram_pair_norm_sq (r s : TileHilbert Vertex) (c d : ℝ) :
    ‖c • r + d • s‖ ^ 2 =
      ‖r‖ ^ 2 * c ^ 2 + 2 * inner ℝ r s * c * d + ‖s‖ ^ 2 * d ^ 2 := by
  have hsr : inner ℝ s r = inner ℝ r s := real_inner_comm _ _
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, hsr]
  ring

private theorem gram_le_of_sq_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  have hs := Real.sqrt_le_sqrt h
  rwa [Real.sqrt_sq ha, Real.sqrt_sq hb] at hs

private theorem gram_sq_le_of_le (a b : ℝ) (ha : 0 ≤ a) (h : a ≤ b) :
    a ^ 2 ≤ b ^ 2 := by
  have hb := ha.trans h
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) (add_nonneg hb ha)]

/-- Exact operator norm for any bounded map specified by two orthonormal
input directions. The output directions need not be orthogonal or nonzero. -/
theorem naturalRankTwo_norm_sq
    (T : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (a b r s : TileHilbert Vertex)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : inner ℝ a b = 0)
    (hT : ∀ x, T x = inner ℝ a x • r + inner ℝ b x • s) :
    ‖T‖ ^ 2 = naturalGramTop (‖r‖ ^ 2) (‖s‖ ^ 2) (inner ℝ r s) := by
  let U := ‖r‖ ^ 2
  let V := ‖s‖ ^ 2
  let W := inner ℝ r s
  let L := naturalGramTop U V W
  have hL : 0 ≤ L := (sq_nonneg ‖r‖).trans (naturalGramTop_properties U V W).1
  have hform (x : TileHilbert Vertex) :
      ‖T x‖ ^ 2 = U * (inner ℝ a x) ^ 2 +
        2 * W * inner ℝ a x * inner ℝ b x + V * (inner ℝ b x) ^ 2 := by
    rw [hT x]
    exact naturalGram_pair_norm_sq r s _ _
  have hupper (x : TileHilbert Vertex) : ‖T x‖ ^ 2 ≤ L * ‖x‖ ^ 2 := by
    rw [hform]
    exact (naturalGramTop_quadratic_le U V W _ _).trans
      (mul_le_mul_of_nonneg_left (naturalExchange_coefficients_le a b ha hb hab x) hL)
  have hn : ‖T‖ ≤ Real.sqrt L := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro x
    apply gram_le_of_sq_le _ _ (norm_nonneg _) (by positivity)
    rw [mul_pow, Real.sq_sqrt hL]
    exact hupper x
  have hnu : ‖T‖ ^ 2 ≤ L := by
    have hs := gram_sq_le_of_le _ _ (norm_nonneg T) hn
    rwa [Real.sq_sqrt hL] at hs
  obtain ⟨c, d, hcd, he⟩ := naturalGramTop_attained U V W
  let x := c • a + d • b
  have haa : inner ℝ a a = 1 := by rw [real_inner_self_eq_norm_sq, ha, one_pow]
  have hbb : inner ℝ b b = 1 := by rw [real_inner_self_eq_norm_sq, hb, one_pow]
  have hba : inner ℝ b a = 0 := by rw [real_inner_comm, hab]
  have hax : inner ℝ a x = c := by
    simp only [x, inner_add_right, real_inner_smul_right, haa, hab, mul_one,
      mul_zero, add_zero]
  have hbx : inner ℝ b x = d := by
    simp only [x, inner_add_right, real_inner_smul_right, hba, hbb, mul_zero,
      mul_one, zero_add]
  have hx : ‖x‖ ^ 2 = c ^ 2 + d ^ 2 :=
    naturalExchange_pair_norm_sq a b ha hb hab c d
  have hTx : ‖T x‖ ^ 2 = L * (c ^ 2 + d ^ 2) := by
    rw [hform, hax, hbx]
    exact he
  have hnl := gram_sq_le_of_le _ _ (norm_nonneg (T x)) (T.le_opNorm x)
  rw [hTx, mul_pow, hx] at hnl
  have hlow : L ≤ ‖T‖ ^ 2 := by
    by_contra! hbad
    have hp := mul_pos (sub_pos.mpr hbad) hcd
    nlinarith only [hp, hnl]
  exact le_antisymm hnu hlow

/-- The two columns of the actual leakage map in its normalized ring basis. -/
@[expose] def naturalRemoteResidualA (v : Vertex)
    (P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex) : TileHilbert Vertex :=
  naturalProjectionComplement (naturalRemoteProjection v.val) (P (naturalExchangeUnitA v))

@[expose] def naturalRemoteResidualB (v : Vertex)
    (P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex) : TileHilbert Vertex :=
  naturalProjectionComplement (naturalRemoteProjection v.val) (P (naturalRemoteUnitB v))

/-- The exact squared norm of Q P Π on the infinite graph. No spectral
gap or symmetry of P is required for this algebraic identity. -/
theorem naturalRemoteLeakageCoupling_gram (v : Vertex)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex) :
    ‖naturalLeakageCoupling (naturalRemoteProjection v.val) P‖ ^ 2 =
      naturalGramTop (‖naturalRemoteResidualA v P‖ ^ 2)
        (‖naturalRemoteResidualB v P‖ ^ 2)
        (inner ℝ (naturalRemoteResidualA v P) (naturalRemoteResidualB v P)) := by
  obtain ⟨ha, hb, hab⟩ := naturalRemoteUnitAB_orthonormal v hrec
  exact naturalRankTwo_norm_sq _ _ _ _ _ ha hb hab
    (naturalRemoteLeakageCoupling_unitAB v P)

/-- Zero coupling is precisely simultaneous vanishing of the two residuals. -/
theorem naturalRemoteLeakageCoupling_zero_iff (v : Vertex)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex) :
    ‖naturalLeakageCoupling (naturalRemoteProjection v.val) P‖ = 0 ↔
      naturalRemoteResidualA v P = 0 ∧ naturalRemoteResidualB v P = 0 := by
  constructor
  · intro h
    have he := naturalRemoteLeakageCoupling_gram v hrec P
    rw [h, zero_pow (by decide : (2 : ℕ) ≠ 0)] at he
    obtain ⟨ha, hb, _⟩ := naturalGramTop_properties
      (‖naturalRemoteResidualA v P‖ ^ 2) (‖naturalRemoteResidualB v P‖ ^ 2)
      (inner ℝ (naturalRemoteResidualA v P) (naturalRemoteResidualB v P))
    rw [← he] at ha hb
    exact ⟨norm_eq_zero.mp (by nlinarith only [ha]), norm_eq_zero.mp (by nlinarith only [hb])⟩
  · rintro ⟨ha, hb⟩
    have hmap : naturalLeakageCoupling (naturalRemoteProjection v.val) P = 0 := by
      apply ContinuousLinearMap.ext
      intro x
      rw [naturalRemoteLeakageCoupling_unitAB, ContinuousLinearMap.zero_apply]
      change inner ℝ (naturalExchangeUnitA v) x • naturalRemoteResidualA v P +
        inner ℝ (naturalRemoteUnitB v) x • naturalRemoteResidualB v P = 0
      rw [ha, hb, smul_zero, smul_zero, add_zero]
    rw [hmap, norm_zero]

end
end SpectralGeometry.AmmannBeenker
