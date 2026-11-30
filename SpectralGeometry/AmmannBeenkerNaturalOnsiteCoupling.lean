module

public import SpectralGeometry.AmmannBeenkerNaturalGramCoupling

public section

/-!
# Exact onsite leakage on a recurrent two-ring cell

A bounded real multiplier acts on the full infinite Hilbert space.
Uniform squared amplitudes and disjoint supports turn its residuals
into population variances, and the certified Gram formula gives the
exact norm, not merely an upper bound.
-/

namespace SpectralGeometry.AmmannBeenker

noncomputable section

open scoped Classical

private theorem naturalOnsite_normalized_bound (p : Vertex → ℝ)
    (M : ℝ) (hM : 0 < M) (hp : ∀ w, ‖p w‖ ≤ M) (w : Vertex) :
    ‖p w / M‖ ≤ 1 := by
  rw [norm_div, Real.norm_of_nonneg hM.le]
  exact (div_le_iff₀ hM).mpr (by simpa using hp w)

/-- Full-space bounded multiplication, with any strictly positive bound
on the absolute values of its real coefficients. -/
@[expose] def naturalOnsiteMultiplier (p : Vertex → ℝ)
    (M : ℝ) (hM : 0 < M) (hp : ∀ w, ‖p w‖ ≤ M) :
    TileHilbert Vertex →L[ℝ] TileHilbert Vertex :=
  M • infiniteOnsiteDiagonalContraction (fun w => p w / M)
    (naturalOnsite_normalized_bound p M hM hp)

@[simp] theorem naturalOnsiteMultiplier_apply (p : Vertex → ℝ)
    (M : ℝ) (hM : 0 < M) (hp : ∀ w, ‖p w‖ ≤ M)
    (x : TileHilbert Vertex) (w : Vertex) :
    naturalOnsiteMultiplier p M hM hp x w = p w * x w := by
  change M * (infiniteOnsiteDiagonalContraction (fun w => p w / M)
    (naturalOnsite_normalized_bound p M hM hp) x w) = _
  rw [infiniteOnsiteDiagonalContraction_apply]
  field_simp [ne_of_gt hM]

theorem naturalOnsiteMultiplier_symmetric (p : Vertex → ℝ)
    (M : ℝ) (hM : 0 < M) (hp : ∀ w, ‖p w‖ ≤ M)
    (x y : TileHilbert Vertex) :
    inner ℝ (naturalOnsiteMultiplier p M hM hp x) y =
      inner ℝ x (naturalOnsiteMultiplier p M hM hp y) := by
  simp only [lp.inner_eq_tsum]
  apply tsum_congr
  intro w
  rw [naturalOnsiteMultiplier_apply, naturalOnsiteMultiplier_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

@[expose] def naturalRingMean (p : Vertex → ℝ) (R : Fin 8 → Vertex) : ℝ :=
  (∑ i, p (R i)) / 8

@[expose] def naturalRingVariance (p : Vertex → ℝ) (R : Fin 8 → Vertex) : ℝ :=
  (∑ i, (p (R i) - naturalRingMean p R) ^ 2) / 8

theorem naturalRingVariance_nonneg (p : Vertex → ℝ) (R : Fin 8 → Vertex) :
    0 ≤ naturalRingVariance p R := by
  unfold naturalRingVariance
  exact div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) (by norm_num)

private theorem naturalRing_sign_sq (i : Fin 8) :
    ((1 / Real.sqrt (8 : ℝ)) * (if i.val % 2 = 0 then 1 else -1)) ^ 2 = 1 / 8 := by
  split_ifs <;> rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)] <;>
    norm_num

theorem naturalRemoteUnitA_ring_sq (v : Vertex)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (i : Fin 8) :
    (naturalExchangeUnitA v (naturalRemoteFirstRing v.val i)) ^ 2 = 1 / 8 := by
  rw [naturalRemoteUnitA_ring v hrec]
  exact naturalRing_sign_sq i

theorem naturalRemoteUnitB_ring_sq (v : Vertex)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (i : Fin 8) :
    (naturalRemoteUnitB v (naturalRemoteSecondRing v.val i)) ^ 2 = 1 / 8 := by
  rw [naturalRemoteUnitB_ring v hrec]
  exact naturalRing_sign_sq i

/-- Finite sum on a ring, derived from the infinite-space inner product. -/
theorem naturalRing_inner_sum (R : Fin 8 → Vertex) (hR : Function.Injective R)
    (x y : TileHilbert Vertex) (hx : ∀ w, (∀ i, w ≠ R i) → x w = 0) :
    inner ℝ x y = ∑ i, x (R i) * y (R i) := by
  classical
  rw [inner_eq_sum_of_finite_support (Finset.univ.image R) x y]
  · rw [Finset.sum_image (fun a _ b _ he => hR he)]
  · intro w hw
    apply hx w
    intro i he
    exact hw (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, he.symm⟩)

theorem naturalRing_multiplier_mean (p : Vertex → ℝ)
    (P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (hP : ∀ x w, P x w = p w * x w)
    (R : Fin 8 → Vertex) (hR : Function.Injective R)
    (a : TileHilbert Vertex)
    (ha : ∀ w, (∀ i, w ≠ R i) → a w = 0)
    (ha2 : ∀ i, (a (R i)) ^ 2 = 1 / 8) :
    inner ℝ a (P a) = naturalRingMean p R := by
  rw [naturalRing_inner_sum R hR a (P a) ha, naturalRingMean]
  calc
    (∑ i, a (R i) * P a (R i)) = ∑ i, p (R i) / 8 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hP]
      calc
        _ = p (R i) * (a (R i)) ^ 2 := by ring
        _ = _ := by rw [ha2]; ring
    _ = _ := by rw [Finset.sum_div]

/-- Orthogonal disjoint support persists under multiplication. -/
theorem naturalRing_disjoint_inner
    (R S : Fin 8 → Vertex) (hR : Function.Injective R)
    (hRS : ∀ i j, R i ≠ S j)
    (a b : TileHilbert Vertex)
    (ha : ∀ w, (∀ i, w ≠ R i) → a w = 0)
    (hb : ∀ w, (∀ i, w ≠ S i) → b w = 0) :
    inner ℝ a b = 0 := by
  rw [naturalRing_inner_sum R hR a b ha]
  apply Finset.sum_eq_zero
  intro i _
  rw [hb (R i) (hRS i), mul_zero]

/-- The diagonal residual has squared norm equal to the ring variance,
and vanishes away from the original support. -/
theorem naturalRing_residual_variance (p : Vertex → ℝ)
    (R : Fin 8 → Vertex) (hR : Function.Injective R)
    (a r : TileHilbert Vertex)
    (ha : ∀ w, (∀ i, w ≠ R i) → a w = 0)
    (ha2 : ∀ i, (a (R i)) ^ 2 = 1 / 8)
    (hr : ∀ w, r w = (p w - naturalRingMean p R) * a w) :
    ‖r‖ ^ 2 = naturalRingVariance p R := by
  have hrs : ∀ w, (∀ i, w ≠ R i) → r w = 0 := by
    intro w hw
    rw [hr, ha w hw, mul_zero]
  rw [← real_inner_self_eq_norm_sq, naturalRing_inner_sum R hR r r hrs,
    naturalRingVariance]
  calc
    (∑ i, r (R i) * r (R i)) =
        ∑ i, (p (R i) - naturalRingMean p R) ^ 2 / 8 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hr]
      calc
        _ = (p (R i) - naturalRingMean p R) ^ 2 * (a (R i)) ^ 2 := by ring
        _ = _ := by rw [ha2]; ring
    _ = _ := by rw [Finset.sum_div]

theorem naturalRemoteFirstRing_injective (v : Vertex)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n) :
    Function.Injective (naturalRemoteFirstRing v.val) := by
  intro i j he
  by_contra hn
  exact (naturalRemoteRing_matching v.val hrec i j hn).1 he

theorem naturalRemoteSecondRing_injective (v : Vertex)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n) :
    Function.Injective (naturalRemoteSecondRing v.val) := by
  intro i j he
  by_contra hn
  exact (naturalRemoteRing_matching v.val hrec i j hn).2.1 he

/-- Actual residual coordinates for a multiplier; the other ring
projection coefficient vanishes exactly. -/
theorem naturalRemoteOnsite_residual_apply (v : Vertex)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (p : Vertex → ℝ) (P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (hP : ∀ x w, P x w = p w * x w) (w : Vertex) :
    naturalRemoteResidualA v P w =
      (p w - naturalRingMean p (naturalRemoteFirstRing v.val)) * naturalExchangeUnitA v w ∧
    naturalRemoteResidualB v P w =
      (p w - naturalRingMean p (naturalRemoteSecondRing v.val)) * naturalRemoteUnitB v w := by
  let R := naturalRemoteFirstRing v.val
  let S := naturalRemoteSecondRing v.val
  let a := naturalExchangeUnitA v
  let b := naturalRemoteUnitB v
  have hR := naturalRemoteFirstRing_injective v hrec
  have hS := naturalRemoteSecondRing_injective v hrec
  have ha := naturalRemoteUnitA_zero_off_ring v hrec
  have hb := naturalRemoteUnitB_zero_off_ring v hrec
  have hRS := naturalRemoteRing_disjoint v.val hrec
  have hPa : ∀ w, (∀ i, w ≠ R i) → P a w = 0 := by
    intro z hz
    rw [hP, ha z hz, mul_zero]
  have hPb : ∀ w, (∀ i, w ≠ S i) → P b w = 0 := by
    intro z hz
    rw [hP, hb z hz, mul_zero]
  have hAA : inner ℝ a (P a) = naturalRingMean p R :=
    naturalRing_multiplier_mean p P hP R hR a ha (naturalRemoteUnitA_ring_sq v hrec)
  have hBB : inner ℝ b (P b) = naturalRingMean p S :=
    naturalRing_multiplier_mean p P hP S hS b hb (naturalRemoteUnitB_ring_sq v hrec)
  have hAB : inner ℝ a (P b) = 0 :=
    naturalRing_disjoint_inner R S hR hRS a (P b) ha hPb
  have hBA : inner ℝ b (P a) = 0 :=
    naturalRing_disjoint_inner S R hS (fun i j => (hRS j i).symm) b (P a) hb hPa
  change naturalRemoteResidualA v P w = (p w - naturalRingMean p R) * a w ∧
    naturalRemoteResidualB v P w = (p w - naturalRingMean p S) * b w
  constructor
  · unfold naturalRemoteResidualA
    rw [naturalProjectionComplement_apply, naturalRemoteProjection_unitAB]
    change (P a - (inner ℝ a (P a) • a + inner ℝ b (P a) • b)) w = _
    simp only [hAA, hBA, zero_smul, add_zero, lp.coeFn_sub, Pi.sub_apply,
      lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hP]
    ring
  · unfold naturalRemoteResidualB
    rw [naturalProjectionComplement_apply, naturalRemoteProjection_unitAB]
    change (P b - (inner ℝ a (P b) • a + inner ℝ b (P b) • b)) w = _
    simp only [hAB, hBB, zero_smul, zero_add, lp.coeFn_sub, Pi.sub_apply,
      lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hP]
    ring

theorem naturalRemoteOnsite_residual_gram (v : Vertex)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (p : Vertex → ℝ) (P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (hP : ∀ x w, P x w = p w * x w) :
    ‖naturalRemoteResidualA v P‖ ^ 2 =
        naturalRingVariance p (naturalRemoteFirstRing v.val) ∧
    ‖naturalRemoteResidualB v P‖ ^ 2 =
        naturalRingVariance p (naturalRemoteSecondRing v.val) ∧
    inner ℝ (naturalRemoteResidualA v P) (naturalRemoteResidualB v P) = 0 := by
  have hRA w := (naturalRemoteOnsite_residual_apply v hrec p P hP w).1
  have hRB w := (naturalRemoteOnsite_residual_apply v hrec p P hP w).2
  have ha := naturalRemoteUnitA_zero_off_ring v hrec
  have hb := naturalRemoteUnitB_zero_off_ring v hrec
  have hR := naturalRemoteFirstRing_injective v hrec
  have hS := naturalRemoteSecondRing_injective v hrec
  refine ⟨naturalRing_residual_variance p _ hR _ _ ha
    (naturalRemoteUnitA_ring_sq v hrec) hRA,
    naturalRing_residual_variance p _ hS _ _ hb
    (naturalRemoteUnitB_ring_sq v hrec) hRB, ?_⟩
  apply naturalRing_disjoint_inner _ _ hR (naturalRemoteRing_disjoint v.val hrec)
  · intro w hw
    rw [hRA, ha w hw, mul_zero]
  · intro w hw
    rw [hRB, hb w hw, mul_zero]

theorem naturalGramTop_zero_cross (U V : ℝ) :
    naturalGramTop U V 0 = max U V := by
  obtain ⟨hu, hv, he⟩ := naturalGramTop_properties U V 0
  have hz : (naturalGramTop U V 0 - U) * (naturalGramTop U V 0 - V) = 0 := by
    simpa using he
  rcases mul_eq_zero.mp hz with h | h
  · have hU := sub_eq_zero.mp h
    rw [hU] at hv ⊢
    exact (max_eq_left hv).symm
  · have hV := sub_eq_zero.mp h
    rw [hV] at hu ⊢
    exact (max_eq_right hu).symm

/-- Exact onsite squared coupling. The coordinate-action hypothesis
allows reuse for any equivalent realization of bounded multiplication. -/
theorem naturalRemoteOnsite_coupling_sq (v : Vertex)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (p : Vertex → ℝ) (P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (hP : ∀ x w, P x w = p w * x w) :
    ‖naturalLeakageCoupling (naturalRemoteProjection v.val) P‖ ^ 2 =
      max (naturalRingVariance p (naturalRemoteFirstRing v.val))
        (naturalRingVariance p (naturalRemoteSecondRing v.val)) := by
  obtain ⟨ha, hb, hab⟩ := naturalRemoteOnsite_residual_gram v hrec p P hP
  rw [naturalRemoteLeakageCoupling_gram v hrec P, ha, hb, hab, naturalGramTop_zero_cross]

/-- The exact maximum of the two ring population standard deviations. -/
theorem naturalRemoteOnsite_coupling (v : Vertex)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (p : Vertex → ℝ) (P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (hP : ∀ x w, P x w = p w * x w) :
    ‖naturalLeakageCoupling (naturalRemoteProjection v.val) P‖ =
      max (Real.sqrt (naturalRingVariance p (naturalRemoteFirstRing v.val)))
        (Real.sqrt (naturalRingVariance p (naturalRemoteSecondRing v.val))) := by
  let U := naturalRingVariance p (naturalRemoteFirstRing v.val)
  let V := naturalRingVariance p (naturalRemoteSecondRing v.val)
  have he := naturalRemoteOnsite_coupling_sq v hrec p P hP
  change ‖naturalLeakageCoupling (naturalRemoteProjection v.val) P‖ ^ 2 = max U V at he
  change ‖naturalLeakageCoupling (naturalRemoteProjection v.val) P‖ =
    max (Real.sqrt U) (Real.sqrt V)
  have hs := congrArg Real.sqrt he
  rw [Real.sqrt_sq (norm_nonneg _)] at hs
  rcases le_total U V with h | h
  · rw [max_eq_right h] at hs
    rw [max_eq_right (Real.sqrt_le_sqrt h)]
    exact hs
  · rw [max_eq_left h] at hs
    rw [max_eq_left (Real.sqrt_le_sqrt h)]
    exact hs

private theorem naturalRingMean_constant (p : Vertex → ℝ) (R : Fin 8 → Vertex)
    (c : ℝ) (hc : ∀ i, p (R i) = c) : naturalRingMean p R = c := by
  unfold naturalRingMean
  have he : (∑ i, p (R i)) = ∑ _ : Fin 8, c := by
    apply Finset.sum_congr rfl
    intro i _
    exact hc i
  rw [he]
  simp [Finset.sum_const, nsmul_eq_mul]

/-- Zero leakage coupling is precisely independent constancy on the
two active rings. The function outside those rings is unrestricted. -/
theorem naturalRemoteOnsite_coupling_zero_iff (v : Vertex)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (p : Vertex → ℝ) (P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (hP : ∀ x w, P x w = p w * x w) :
    ‖naturalLeakageCoupling (naturalRemoteProjection v.val) P‖ = 0 ↔
      (∃ c : ℝ, ∀ i, p (naturalRemoteFirstRing v.val i) = c) ∧
      (∃ c : ℝ, ∀ i, p (naturalRemoteSecondRing v.val i) = c) := by
  rw [naturalRemoteLeakageCoupling_zero_iff v hrec P]
  constructor
  · rintro ⟨ha, hb⟩
    constructor
    · refine ⟨naturalRingMean p (naturalRemoteFirstRing v.val), ?_⟩
      intro i
      have h := (naturalRemoteOnsite_residual_apply v hrec p P hP
        (naturalRemoteFirstRing v.val i)).1
      rw [ha] at h
      change 0 = _ at h
      have hn : naturalExchangeUnitA v (naturalRemoteFirstRing v.val i) ≠ 0 := by
        intro hz
        have hs := naturalRemoteUnitA_ring_sq v hrec i
        rw [hz] at hs
        norm_num at hs
      exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_right hn)
    · refine ⟨naturalRingMean p (naturalRemoteSecondRing v.val), ?_⟩
      intro i
      have h := (naturalRemoteOnsite_residual_apply v hrec p P hP
        (naturalRemoteSecondRing v.val i)).2
      rw [hb] at h
      change 0 = _ at h
      have hn : naturalRemoteUnitB v (naturalRemoteSecondRing v.val i) ≠ 0 := by
        intro hz
        have hs := naturalRemoteUnitB_ring_sq v hrec i
        rw [hz] at hs
        norm_num at hs
      exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_right hn)
  · rintro ⟨⟨c, hc⟩, ⟨d, hd⟩⟩
    constructor
    · apply lp.ext
      funext w
      rw [(naturalRemoteOnsite_residual_apply v hrec p P hP w).1,
        naturalRingMean_constant p _ c hc]
      change _ = 0
      by_cases hw : ∃ i, w = naturalRemoteFirstRing v.val i
      · obtain ⟨i, rfl⟩ := hw
        rw [hc i, sub_self, zero_mul]
      · rw [naturalRemoteUnitA_zero_off_ring v hrec w (fun i hi => hw ⟨i, hi⟩), mul_zero]
    · apply lp.ext
      funext w
      rw [(naturalRemoteOnsite_residual_apply v hrec p P hP w).2,
        naturalRingMean_constant p _ d hd]
      change _ = 0
      by_cases hw : ∃ i, w = naturalRemoteSecondRing v.val i
      · obtain ⟨i, rfl⟩ := hw
        rw [hd i, sub_self, zero_mul]
      · rw [naturalRemoteUnitB_zero_off_ring v hrec w (fun i hi => hw ⟨i, hi⟩), mul_zero]

/-- Specialization to the concrete globally bounded multiplier. -/
theorem naturalRemoteBoundedOnsite_coupling (v : Vertex)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (p : Vertex → ℝ) (M : ℝ) (hM : 0 < M) (hp : ∀ w, ‖p w‖ ≤ M) :
    ‖naturalLeakageCoupling (naturalRemoteProjection v.val)
      (naturalOnsiteMultiplier p M hM hp)‖ =
      max (Real.sqrt (naturalRingVariance p (naturalRemoteFirstRing v.val)))
        (Real.sqrt (naturalRingVariance p (naturalRemoteSecondRing v.val))) :=
  naturalRemoteOnsite_coupling v hrec p _ (naturalOnsiteMultiplier_apply p M hM hp)

theorem naturalRemoteBoundedOnsite_zero_iff (v : Vertex)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (p : Vertex → ℝ) (M : ℝ) (hM : 0 < M) (hp : ∀ w, ‖p w‖ ≤ M) :
    ‖naturalLeakageCoupling (naturalRemoteProjection v.val)
      (naturalOnsiteMultiplier p M hM hp)‖ = 0 ↔
      (∃ c : ℝ, ∀ i, p (naturalRemoteFirstRing v.val i) = c) ∧
      (∃ c : ℝ, ∀ i, p (naturalRemoteSecondRing v.val i) = c) :=
  naturalRemoteOnsite_coupling_zero_iff v hrec p _ (naturalOnsiteMultiplier_apply p M hM hp)

end
end SpectralGeometry.AmmannBeenker
