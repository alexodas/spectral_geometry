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

open scoped Classical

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


/-- Unit first-ring mode of a recurrent cell. -/
@[expose] def naturalExchangeUnitA (v : Vertex) : TileHilbert Vertex :=
  (1 / Real.sqrt 8 : ℝ) • translatedCompactA v.val

theorem naturalExchangeUnitA_norm (v : Vertex)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n) :
    ‖naturalExchangeUnitA v‖ = 1 := by
  obtain ⟨ha, _, _⟩ := translatedCompact_inner_products v.val hrec
  rw [real_inner_self_eq_norm_sq] at ha
  have hs : ‖translatedCompactA v.val‖ = Real.sqrt 8 := by
    rw [← ha, Real.sqrt_sq (norm_nonneg _)]
  have hp : 0 < Real.sqrt (8 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  unfold naturalExchangeUnitA
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), hs]
  exact div_mul_cancel₀ 1 (ne_of_gt hp)

theorem naturalExchangeUnitA_eigenvector (v : Vertex)
    (hr : 4 < ‖position v‖)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n) :
    canonicalPlateauHamiltonian (naturalExchangeUnitA v) =
      (canonicalPlateauHeight + 3 / 16) • naturalExchangeUnitA v := by
  unfold naturalExchangeUnitA
  rw [map_smul, (naturalPlateauPair_eigenvectors v hr hrec).1,
    smul_smul, smul_smul, mul_comm]

theorem naturalExchangeUnitA_inner (v w : Vertex)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (hdis : ∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
      n + v.val ≠ m + w.val) :
    inner ℝ (naturalExchangeUnitA v) (naturalExchangeUnitA w) = 0 := by
  have h : inner ℝ (translatedCompactA v.val) (translatedCompactA w.val) = 0 :=
    central_translate_inner_of_disjoint v.val w.val hrec hdis compactA compactA
  simp only [naturalExchangeUnitA, real_inner_smul_left, real_inner_smul_right,
    h, mul_zero]

/-- The singleton family projection fixes the selected normalized mode. -/
theorem naturalExchangeUnitA_selected (v : Vertex)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n) :
    naturalFamilyProjection {v} (naturalExchangeUnitA v) = naturalExchangeUnitA v := by
  classical
  have hr : ∀ w ∈ ({v} : Finset Vertex), ∀ n ∈ centralRecurrenceLifts,
      Admitted (n + w.val) ↔ Admitted n := by
    intro w hw
    rw [Finset.mem_singleton.mp hw]
    exact hrec
  have hd : ∀ w ∈ ({v} : Finset Vertex), ∀ u ∈ ({v} : Finset Vertex), w ≠ u →
      ∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
        n + w.val ≠ m + u.val := by
    intro w hw u hu hne
    exact (hne ((Finset.mem_singleton.mp hw).trans (Finset.mem_singleton.mp hu).symm)).elim
  simpa only [naturalExchangeUnitA, zero_smul, add_zero] using
    naturalFamilyProjection_fixes_AB {v} hr hd v (Finset.mem_singleton_self v)
      (1 / Real.sqrt 8) 0

/-- An exterior recurrent partner is annihilated by the projection
onto the entire selected two-state plane, not just its first mode. -/
theorem naturalExchangeUnitA_exterior (v w : Vertex)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (hdis : ∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
      n + v.val ≠ m + w.val) :
    naturalFamilyProjection {v} (naturalExchangeUnitA w) = 0 := by
  classical
  have haa : inner ℝ (translatedCompactA v.val) (translatedCompactA w.val) = 0 :=
    central_translate_inner_of_disjoint v.val w.val hrec hdis compactA compactA
  have hba : inner ℝ (translatedCompactB v.val) (translatedCompactA w.val) = 0 :=
    central_translate_inner_of_disjoint v.val w.val hrec hdis compactB compactA
  have hd : inner ℝ (naturalRemoteDark v.val) (naturalExchangeUnitA w) = 0 := by
    simp only [naturalRemoteDark, naturalExchangeUnitA, real_inner_smul_left,
      real_inner_smul_right, inner_add_left, haa, hba, add_zero, mul_zero]
  have hf : inner ℝ (naturalRemoteBright v.val) (naturalExchangeUnitA w) = 0 := by
    simp only [naturalRemoteBright, naturalExchangeUnitA, real_inner_smul_left,
      real_inner_smul_right, inner_sub_left, haa, hba, sub_zero, mul_zero]
  simp only [naturalFamilyProjection_apply, Finset.sum_singleton,
    naturalRemoteProjection_apply, naturalRemotePart, hd, hf, zero_smul, add_zero]

/-- On every prescribed remote recurrent cell the selected-plane
projection is a symmetric idempotent commuting with the actual rest
Hamiltonian. -/
theorem naturalExchange_singleton_projection (v : Vertex)
    (hr : 4 < ‖position v‖)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n) :
    let p := naturalFamilyProjection {v}
    (∀ x y, inner ℝ (p x) y = inner ℝ x (p y)) ∧
    (∀ x, p (p x) = p x) ∧
    (∀ x, p (canonicalPlateauHamiltonian x) = canonicalPlateauHamiltonian (p x)) := by
  classical
  have hp : ∀ w ∈ ({v} : Finset Vertex), 4 < ‖position w‖ ∧
      ∀ n ∈ centralRecurrenceLifts, Admitted (n + w.val) ↔ Admitted n := by
    intro w hw
    rw [Finset.mem_singleton.mp hw]
    exact ⟨hr, hrec⟩
  have hd : ∀ w ∈ ({v} : Finset Vertex), ∀ u ∈ ({v} : Finset Vertex), w ≠ u →
      ∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
        n + w.val ≠ m + u.val := by
    intro w hw u hu hne
    exact (hne ((Finset.mem_singleton.mp hw).trans (Finset.mem_singleton.mp hu).symm)).elim
  exact ⟨naturalFamilyProjection_symmetric {v},
    naturalFamilyProjection_idempotent {v} (fun w hw => (hp w hw).2) hd,
    naturalFamilyProjection_commute_plateau {v} hp hd⟩

/-- Every remote recurrent cell admits an equal-energy exchange
partner arbitrarily far away, with both exact strength certificates.
This uses the concrete infinite-graph recurrence and eigenvector
equations, not an assumed effective finite-dimensional model. -/
theorem naturalExchange_recurrent_partner (v : Vertex)
    (hr : 4 < ‖position v‖)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (R D : ℝ) (hD : 0 ≤ D) (ε : ℝ) (hε : 0 ≤ ε) :
    ∃ w : Vertex, R < ‖position w‖ ∧ 4 < ‖position w‖ ∧
      D < dist (position v) (position w) ∧
      (∀ n ∈ centralRecurrenceLifts, Admitted (n + w.val) ↔ Admitted n) ∧
      (∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
        n + v.val ≠ m + w.val) ∧
      let a := naturalExchangeUnitA v
      let b := naturalExchangeUnitA w
      let p := naturalFamilyProjection {v}
      let P := naturalLeakageExchange a b ε
      ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ inner ℝ a b = 0 ∧
      canonicalPlateauHamiltonian a = (canonicalPlateauHeight + 3 / 16) • a ∧
      canonicalPlateauHamiltonian b = (canonicalPlateauHeight + 3 / 16) • b ∧
      p a = a ∧ p b = 0 ∧ ‖P‖ = ε ∧ ‖naturalLeakageCoupling p P‖ = ε := by
  obtain ⟨w, hwR, hw4, hdist, hwrec, hdis⟩ :=
    naturalRemoteCell_disjoint_partner v R D hD
  have ha := naturalExchangeUnitA_norm v hrec
  have hb := naturalExchangeUnitA_norm w hwrec
  have hab := naturalExchangeUnitA_inner v w hrec hdis
  have hpa := naturalExchangeUnitA_selected v hrec
  have hpb := naturalExchangeUnitA_exterior v w hrec hdis
  obtain ⟨hs, hi, _⟩ := naturalExchange_singleton_projection v hr hrec
  refine ⟨w, hwR, hw4, hdist, hwrec, hdis, ha, hb, hab,
    naturalExchangeUnitA_eigenvector v hr hrec,
    naturalExchangeUnitA_eigenvector w hw4 hwrec, hpa, hpb,
    naturalLeakageExchange_norm _ _ ha hb hab ε hε, ?_⟩
  exact naturalLeakageExchange_coupling_norm _ hs hi _ _ ha hb hab hpa hpb ε hε



/-- Real and imaginary components of exp(-i E t)
times cos(ε t) a - i sin(ε t) b. -/
@[expose] def naturalExchangeReal (a b : TileHilbert Vertex)
    (E ε t : ℝ) : TileHilbert Vertex :=
  (Real.cos (E * t) * Real.cos (ε * t)) • a +
    (-(Real.sin (E * t) * Real.sin (ε * t))) • b

@[expose] def naturalExchangeImag (a b : TileHilbert Vertex)
    (E ε t : ℝ) : TileHilbert Vertex :=
  (-(Real.sin (E * t) * Real.cos (ε * t))) • a +
    (-(Real.cos (E * t) * Real.sin (ε * t))) • b

theorem naturalExchangeTrajectory_initial (a b : TileHilbert Vertex) (E ε : ℝ) :
    (naturalExchangeReal a b E ε 0, naturalExchangeImag a b E ε 0) = (a, 0) := by
  simp [naturalExchangeReal, naturalExchangeImag]

/-- The explicit trajectory solves the actual full-space equations
for the perturbed bounded Hamiltonian, rather than just a compression. -/
theorem naturalExchangeTrajectory_solvesAt
    (K : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (a b : TileHilbert Vertex) (E ε : ℝ)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : inner ℝ a b = 0)
    (hKa : K a = E • a) (hKb : K b = E • b)
    (t : ℝ) :
    naturalFullSolvesAt (K + naturalLeakageExchange a b ε)
      (naturalExchangeReal a b E ε) (naturalExchangeImag a b E ε) t := by
  let H := K + naturalLeakageExchange a b ε
  have hA : H a = E • a + ε • b := by
    simp only [H, ContinuousLinearMap.add_apply, hKa,
      naturalLeakageExchange_left a b ha hab ε]
  have hB : H b = E • b + ε • a := by
    simp only [H, ContinuousLinearMap.add_apply, hKb,
      naturalLeakageExchange_right a b hb hab ε]
  have he : HasDerivAt (fun s : ℝ => E * s) E t := by
    simpa only [mul_one] using (hasDerivAt_id t).const_mul E
  have hε : HasDerivAt (fun s : ℝ => ε * s) ε t := by
    simpa only [mul_one] using (hasDerivAt_id t).const_mul ε
  have hR := ((he.cos.mul hε.cos).smul_const a).add
    (((he.sin.mul hε.sin).neg).smul_const b)
  have hI := (((he.sin.mul hε.cos).neg).smul_const a).add
    (((he.cos.mul hε.sin).neg).smul_const b)
  change HasDerivAt (naturalExchangeReal a b E ε)
      (((-Real.sin (E * t) * E) * Real.cos (ε * t) +
        Real.cos (E * t) * (-Real.sin (ε * t) * ε)) • a +
        (-((Real.cos (E * t) * E) * Real.sin (ε * t) +
          Real.sin (E * t) * (Real.cos (ε * t) * ε))) • b) t at hR
  change HasDerivAt (naturalExchangeImag a b E ε)
      ((-((Real.cos (E * t) * E) * Real.cos (ε * t) +
        Real.sin (E * t) * (-Real.sin (ε * t) * ε))) • a +
        (-((-Real.sin (E * t) * E) * Real.sin (ε * t) +
          Real.cos (E * t) * (Real.cos (ε * t) * ε))) • b) t at hI
  change HasDerivAt (naturalExchangeReal a b E ε)
    (H (naturalExchangeImag a b E ε t)) t ∧
    HasDerivAt (naturalExchangeImag a b E ε)
      (-(H (naturalExchangeReal a b E ε t))) t
  constructor
  · have h : H (naturalExchangeImag a b E ε t) =
      ((-Real.sin (E * t) * E) * Real.cos (ε * t) +
        Real.cos (E * t) * (-Real.sin (ε * t) * ε)) • a +
      (-((Real.cos (E * t) * E) * Real.sin (ε * t) +
        Real.sin (E * t) * (Real.cos (ε * t) * ε))) • b := by
      simp only [naturalExchangeImag, map_add, map_smul, hA, hB]
      module
    rw [h]
    exact hR
  · have h : -(H (naturalExchangeReal a b E ε t)) =
      (-((Real.cos (E * t) * E) * Real.cos (ε * t) +
        Real.sin (E * t) * (-Real.sin (ε * t) * ε))) • a +
      (-((-Real.sin (E * t) * E) * Real.sin (ε * t) +
        Real.cos (E * t) * (Real.cos (ε * t) * ε))) • b := by
      simp only [naturalExchangeReal, map_add, map_smul, hA, hB]
      module
    rw [h]
    exact hI

/-- Uniqueness identifies the explicit solution with the previously
constructed operator-exponential evolution for every nonnegative time. -/
theorem naturalExchangeTrajectory_eq_evolution
    (K : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (hK : ∀ x y, inner ℝ (K x) y = inner ℝ x (K y))
    (a b : TileHilbert Vertex) (E ε : ℝ)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : inner ℝ a b = 0)
    (hKa : K a = E • a) (hKb : K b = E • b)
    (t : ℝ) (ht : 0 ≤ t) :
    naturalBoundedEvolution (K + naturalLeakageExchange a b ε) (a, 0) t =
      (naturalExchangeReal a b E ε t, naturalExchangeImag a b E ε t) := by
  let H := K + naturalLeakageExchange a b ε
  let f := naturalBoundedEvolution H (a, 0)
  let g := fun s => (naturalExchangeReal a b E ε s, naturalExchangeImag a b E ε s)
  have hH (x y : TileHilbert Vertex) : inner ℝ (H x) y = inner ℝ x (H y) := by
    simp only [H, ContinuousLinearMap.add_apply, inner_add_left, inner_add_right,
      hK, naturalLeakageExchange_symmetric]
  have hg (s : ℝ) :
      naturalFullSolvesAt H (fun v => (g v).1) (fun v => (g v).2) s :=
    naturalExchangeTrajectory_solvesAt K a b E ε ha hb hab hKa hKb s
  have hfc : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro s
    exact (naturalBoundedEvolution_deriv H (a, 0) s).continuousAt
  have hgc : Continuous g := by
    apply continuous_iff_continuousAt.mpr
    intro s
    exact (hg s).1.continuousAt.prodMk (hg s).2.continuousAt
  have hinit : f 0 = g 0 := by
    change naturalBoundedEvolution H (a, 0) 0 =
      (naturalExchangeReal a b E ε 0, naturalExchangeImag a b E ε 0)
    rw [naturalBoundedEvolution_initial, naturalExchangeTrajectory_initial]
  exact naturalFullSolution_unique_Icc H hH f g 0 t hfc.continuousOn hgc.continuousOn
    (fun s _ => naturalBoundedEvolution_solvesAt H (a, 0) s)
    (fun s _ => hg s) hinit t ⟨ht, le_rfl⟩

/-- The selected and complementary weights of the explicit trajectory
are independent of the common rest energy. -/
theorem naturalExchangeTrajectory_weights
    (p : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (a b : TileHilbert Vertex) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hpa : p a = a) (hpb : p b = 0) (E ε t : ℝ) :
    let z := (naturalExchangeReal a b E ε t, naturalExchangeImag a b E ε t)
    naturalProjectionLeakageWeight p z = Real.sin (ε * t) ^ 2 ∧
      naturalProjectionRetainedWeight p z = Real.cos (ε * t) ^ 2 := by
  let q := naturalProjectionComplement p
  have hqa : q a = 0 := by
    rw [show q a = a - p a from naturalProjectionComplement_apply p a, hpa, sub_self]
  have hqb : q b = b := by
    rw [show q b = b - p b from naturalProjectionComplement_apply p b, hpb, sub_zero]
  change (‖q (naturalExchangeReal a b E ε t)‖ ^ 2 +
      ‖q (naturalExchangeImag a b E ε t)‖ ^ 2 = Real.sin (ε * t) ^ 2) ∧
    (‖p (naturalExchangeReal a b E ε t)‖ ^ 2 +
      ‖p (naturalExchangeImag a b E ε t)‖ ^ 2 = Real.cos (ε * t) ^ 2)
  constructor
  · simp only [naturalExchangeReal, naturalExchangeImag, map_add, map_smul,
      hqa, hqb, smul_zero, zero_add, norm_smul, Real.norm_eq_abs, hb, mul_one,
      sq_abs, neg_sq]
    calc
      _ = (Real.sin (E * t) ^ 2 + Real.cos (E * t) ^ 2) * Real.sin (ε * t) ^ 2 := by ring
      _ = _ := by rw [Real.sin_sq_add_cos_sq, one_mul]
  · simp only [naturalExchangeReal, naturalExchangeImag, map_add, map_smul,
      hpa, hpb, smul_zero, add_zero, norm_smul, Real.norm_eq_abs, ha, mul_one,
      sq_abs, neg_sq]
    calc
      _ = (Real.sin (E * t) ^ 2 + Real.cos (E * t) ^ 2) * Real.cos (ε * t) ^ 2 := by ring
      _ = _ := by rw [Real.sin_sq_add_cos_sq, one_mul]

/-- Exact leakage and retention of the actual full-space evolution. -/
theorem naturalExchangeEvolution_weights
    (p K : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (hK : ∀ x y, inner ℝ (K x) y = inner ℝ x (K y))
    (a b : TileHilbert Vertex) (E ε : ℝ)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : inner ℝ a b = 0)
    (hKa : K a = E • a) (hKb : K b = E • b)
    (hpa : p a = a) (hpb : p b = 0)
    (t : ℝ) (ht : 0 ≤ t) :
    let z := naturalBoundedEvolution (K + naturalLeakageExchange a b ε) (a, 0) t
    naturalProjectionLeakageWeight p z = Real.sin (ε * t) ^ 2 ∧
      naturalProjectionRetainedWeight p z = Real.cos (ε * t) ^ 2 := by
  dsimp only
  rw [naturalExchangeTrajectory_eq_evolution K hK a b E ε ha hb hab hKa hKb t ht]
  exact naturalExchangeTrajectory_weights p a b ha hb hpa hpb E ε t

/-- Exact graph realization for any prescribed remote recurrent cell
and arbitrarily large requested separation. The bounded static
perturbation directly couples distant compact modes and need not
be a nearest-neighbor defect. -/
theorem naturalExchange_exact_saturation (v : Vertex)
    (hr : 4 < ‖position v‖)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (R D : ℝ) (hD : 0 ≤ D) (ε : ℝ) (hε : 0 < ε) :
    ∃ w : Vertex, R < ‖position w‖ ∧ 4 < ‖position w‖ ∧
      D < dist (position v) (position w) ∧
      (∀ n ∈ centralRecurrenceLifts, Admitted (n + w.val) ↔ Admitted n) ∧
      (∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
        n + v.val ≠ m + w.val) ∧
      let a := naturalExchangeUnitA v
      let b := naturalExchangeUnitA w
      let p := naturalFamilyProjection {v}
      let P := naturalLeakageExchange a b ε
      ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ inner ℝ a b = 0 ∧
      p a = a ∧ p b = 0 ∧
      (∀ x y, inner ℝ (P x) y = inner ℝ x (P y)) ∧
      ‖P‖ = ε ∧ ‖naturalLeakageCoupling p P‖ = ε ∧
      (∀ t : ℝ, 0 ≤ t →
        let z := naturalBoundedEvolution (canonicalPlateauHamiltonian + P) (a, 0) t
        naturalProjectionLeakageWeight p z = Real.sin (ε * t) ^ 2 ∧
          naturalProjectionRetainedWeight p z = Real.cos (ε * t) ^ 2) ∧
      (let z := naturalBoundedEvolution (canonicalPlateauHamiltonian + P) (a, 0)
          (Real.pi / (2 * ε))
       naturalProjectionLeakageWeight p z = 1 ∧ naturalProjectionRetainedWeight p z = 0) := by
  obtain ⟨w, hwR, hw4, hdist, hwrec, hdis, ha, hb, hab, hKa, hKb, hpa, hpb, hn, hcouple⟩ :=
    naturalExchange_recurrent_partner v hr hrec R D hD ε hε.le
  let a := naturalExchangeUnitA v
  let b := naturalExchangeUnitA w
  let p := naturalFamilyProjection {v}
  let P := naturalLeakageExchange a b ε
  have hK (x y : TileHilbert Vertex) :
      inner ℝ (canonicalPlateauHamiltonian x) y =
        inner ℝ x (canonicalPlateauHamiltonian y) :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      canonicalPlateau_isolated_double_eigenvalue.1) x y
  have hweights (t : ℝ) (ht : 0 ≤ t) :
      let z := naturalBoundedEvolution (canonicalPlateauHamiltonian + P) (a, 0) t
      naturalProjectionLeakageWeight p z = Real.sin (ε * t) ^ 2 ∧
        naturalProjectionRetainedWeight p z = Real.cos (ε * t) ^ 2 :=
    naturalExchangeEvolution_weights p canonicalPlateauHamiltonian hK a b
      (canonicalPlateauHeight + 3 / 16) ε ha hb hab hKa hKb hpa hpb t ht
  refine ⟨w, hwR, hw4, hdist, hwrec, hdis, ha, hb, hab, hpa, hpb,
    naturalLeakageExchange_symmetric a b ε, hn, hcouple, hweights, ?_⟩
  have h := hweights (Real.pi / (2 * ε)) (by positivity)
  dsimp only at h
  have he : ε * (Real.pi / (2 * ε)) = Real.pi / 2 := by
    field_simp [ne_of_gt hε] <;> ring
  rw [he, Real.sin_pi_div_two, Real.cos_pi_div_two, one_pow, zero_pow (by decide)] at h
  exact h


end
end SpectralGeometry.AmmannBeenker
