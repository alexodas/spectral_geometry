module

public import SpectralGeometry.AmmannBeenkerNaturalLeakageCoupling
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

public section

/-!
# Sharp gap-free leakage: regularized scalar comparison

The scalar comparison is independent of the graph. Regularization
avoids differentiating the unregularized angle at leakage zero or one.
-/

namespace SpectralGeometry.AmmannBeenker

noncomputable section

open Set Filter
open scoped Topology

/-- Angular coordinate with both endpoint singularities regularized. -/
@[expose] def naturalRegularizedAngle (δ x : ℝ) : ℝ :=
  Real.arcsin (Real.sqrt ((x + δ) / (1 + 2 * δ)))

theorem naturalRegularizedAngle_continuous (δ : ℝ) :
    Continuous (naturalRegularizedAngle δ) := by
  unfold naturalRegularizedAngle
  exact Real.continuous_arcsin.comp
    (Real.continuous_sqrt.comp ((continuous_id.add continuous_const).div_const _))

/-- The regularized scalar derivative has a strictly positive
denominator even at x = 0 and x = 1. -/
theorem naturalRegularizedAngle_deriv (δ x : ℝ) (hδ : 0 < δ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    HasDerivAt (naturalRegularizedAngle δ)
      (1 / (2 * Real.sqrt ((x + δ) * (1 - x + δ)))) x := by
  let C : ℝ := 1 + 2 * δ
  let u : ℝ := (x + δ) / C
  have hC : 0 < C := by dsimp [C]; linarith
  have hu : 0 < u := div_pos (by linarith) hC
  have hu1 : u < 1 := by
    apply (div_lt_iff₀ hC).2
    dsimp [C]
    linarith
  have hsu : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  have hs1 : Real.sqrt u < 1 := by
    have h := Real.sq_sqrt hu.le
    by_contra! hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) (add_nonneg (Real.sqrt_nonneg u) zero_le_one)]
  have hsq := ((hasDerivAt_id x).add_const δ).div_const C
  have hs := hsq.sqrt (ne_of_gt hu)
  have ha := (Real.hasDerivAt_arcsin (ne_of_gt (by linarith : -1 < Real.sqrt u))
    (ne_of_lt hs1)).comp x hs
  change HasDerivAt (naturalRegularizedAngle δ)
    ((1 / Real.sqrt (1 - (Real.sqrt u) ^ 2)) *
      ((1 / C) / (2 * Real.sqrt u))) x at ha
  rw [Real.sq_sqrt hu.le] at ha
  have hprod : (x + δ) * (1 - x + δ) = C ^ 2 * (u * (1 - u)) := by
    dsimp [u, C]
    field_simp <;> ring
  have hden : Real.sqrt ((x + δ) * (1 - x + δ)) =
      C * (Real.sqrt u * Real.sqrt (1 - u)) := by
    rw [hprod, Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC.le,
      Real.sqrt_mul hu.le]
  have hs2 : 0 < Real.sqrt (1 - u) := Real.sqrt_pos.mpr (sub_pos.mpr hu1)
  rw [hden]
  have he : 1 / (2 * (C * (Real.sqrt u * Real.sqrt (1 - u)))) =
      (1 / Real.sqrt (1 - u)) * ((1 / C) / (2 * Real.sqrt u)) := by
    field_simp [ne_of_gt hC, ne_of_gt hsu, ne_of_gt hs2] <;> ring
  rw [he]
  exact ha

/-- A scalar leakage derivative satisfying the effective flux inequality
gives a regularized angle derivative bounded by the effective strength. -/
theorem naturalRegularizedAngle_speed
    (L : ℝ → ℝ) (ε δ t : ℝ) (hε : 0 ≤ ε) (hδ : 0 < δ)
    (h0 : 0 ≤ L t) (h1 : L t ≤ 1)
    (hD : DifferentiableAt ℝ L t)
    (hb : |deriv L t| ≤ 2 * ε * Real.sqrt (L t * (1 - L t))) :
    |deriv (fun s => naturalRegularizedAngle δ (L s)) t| ≤ ε := by
  have h := (naturalRegularizedAngle_deriv δ (L t) hδ h0 h1).comp t hD.hasDerivAt
  have hd : 0 < Real.sqrt ((L t + δ) * (1 - L t + δ)) :=
    Real.sqrt_pos.mpr (mul_pos (by linarith) (by linarith))
  have hc : Real.sqrt (L t * (1 - L t)) ≤
      Real.sqrt ((L t + δ) * (1 - L t + δ)) := by
    apply Real.sqrt_le_sqrt
    nlinarith [sq_nonneg δ]
  change |deriv (naturalRegularizedAngle δ ∘ L) t| ≤ ε
  rw [h.deriv, abs_mul, abs_of_nonneg (by positivity :
    0 ≤ 1 / (2 * Real.sqrt ((L t + δ) * (1 - L t + δ))))]
  have hden : 0 < 2 * Real.sqrt ((L t + δ) * (1 - L t + δ)) := by positivity
  calc
    _ ≤ (1 / (2 * Real.sqrt ((L t + δ) * (1 - L t + δ)))) *
        (2 * ε * Real.sqrt (L t * (1 - L t))) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ ≤ (1 / (2 * Real.sqrt ((L t + δ) * (1 - L t + δ)))) *
        (2 * ε * Real.sqrt ((L t + δ) * (1 - L t + δ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc (by positivity))
        (by positivity)
    _ = ε := by
      field_simp [ne_of_gt hd] <;> ring

/-- A scalar speed bound integrates on a closed interval even when
the function is differentiable only in the open interval. -/
theorem naturalScalarSpeed_interval (F : ℝ → ℝ) (C a b t : ℝ)
    (hf : ContinuousOn F (Icc a b))
    (hD : ∀ s ∈ Ioo a b, DifferentiableAt ℝ F s)
    (hb : ∀ s ∈ Ioo a b, deriv F s ≤ C)
    (ht : t ∈ Icc a b) :
    F t - F a ≤ C * (t - a) := by
  have hsub : Icc a t ⊆ Icc a b := fun s hs => ⟨hs.1, hs.2.trans ht.2⟩
  have hinside (s : ℝ) (hs : s ∈ interior (Icc a t)) : s ∈ Ioo a b := by
    rw [interior_Icc] at hs
    exact ⟨hs.1, hs.2.trans_le ht.2⟩
  have hd : DifferentiableOn ℝ F (interior (Icc a t)) :=
    fun s hs => (hD s (hinside s hs)).differentiableWithinAt
  exact (convex_Icc a t).image_sub_le_mul_sub_of_deriv_le
    (hf.mono hsub) hd (C := C) (fun s hs => hb s (hinside s hs))
    a ⟨le_rfl, ht.1⟩ t ⟨ht.1, le_rfl⟩ ht.1

/-- Accumulate a scalar speed bound through a finite time partition.
Continuity suffices at switches, including zero-duration intervals. -/
theorem naturalScalarSpeed_piecewise (F : ℝ → ℝ) (C : ℝ)
    (d : ℕ → ℝ) (hd : ∀ j, 0 ≤ d j) (m : ℕ)
    (hf : ContinuousOn F (Icc 0 (naturalPiecewiseTime d m)))
    (hD : ∀ n < m, ∀ s ∈ Ioo (naturalPiecewiseTime d n)
      (naturalPiecewiseTime d (n+1)), DifferentiableAt ℝ F s)
    (hb : ∀ n < m, ∀ s ∈ Ioo (naturalPiecewiseTime d n)
      (naturalPiecewiseTime d (n+1)), deriv F s ≤ C)
    (t : ℝ) (ht : t ∈ Icc 0 (naturalPiecewiseTime d m)) :
    F t - F 0 ≤ C * t := by
  have hlocal (n : ℕ) (hn : n < m) (s : ℝ)
      (hs : s ∈ Icc (naturalPiecewiseTime d n) (naturalPiecewiseTime d (n+1))) :
      F s - F (naturalPiecewiseTime d n) ≤ C * (s - naturalPiecewiseTime d n) := by
    have hsub : Icc (naturalPiecewiseTime d n) (naturalPiecewiseTime d (n+1)) ⊆
        Icc 0 (naturalPiecewiseTime d m) := fun v hv =>
      ⟨(naturalPiecewiseTime_nonneg d n (fun j _ => hd j)).trans hv.1,
        hv.2.trans (naturalPiecewiseTime_le_of_le d hd (by omega : n+1 ≤ m))⟩
    exact naturalScalarSpeed_interval F C _ _ s (hf.mono hsub) (hD n hn) (hb n hn) hs
  have hswitch (n : ℕ) (hn : n ≤ m) :
      F (naturalPiecewiseTime d n) - F 0 ≤ C * naturalPiecewiseTime d n := by
    induction n with
    | zero => change F 0 - F 0 ≤ C * 0; rw [sub_self, mul_zero]
    | succ n ih =>
      have hprev := ih (by omega : n ≤ m)
      have hnext := hlocal n (by omega) (naturalPiecewiseTime d (n+1))
        ⟨naturalPiecewiseTime_le_of_le d hd (Nat.le_succ n), le_rfl⟩
      linarith only [hprev, hnext]
  by_cases hm : m = 0
  · subst m
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    rw [ht0, sub_self, mul_zero]
  · obtain ⟨n, hn, hlo, hhi⟩ :=
      naturalPiecewiseTime_cover d m (by omega) t ht.1 ht.2
    have hprev := hswitch n (by omega)
    have hnext := hlocal n hn t ⟨hlo,hhi⟩
    linarith only [hprev, hnext]

/-- Regularized angular growth over a finite partition, with arbitrary
initial leakage in [0,1]. No differentiability at the switches. -/
theorem naturalRegularizedAngle_piecewise
    (L : ℝ → ℝ) (ε δ : ℝ) (hε : 0 ≤ ε) (hδ : 0 < δ)
    (d : ℕ → ℝ) (hd : ∀ j, 0 ≤ d j) (m : ℕ)
    (hL : ContinuousOn L (Icc 0 (naturalPiecewiseTime d m)))
    (hw : ∀ s ∈ Icc 0 (naturalPiecewiseTime d m), 0 ≤ L s ∧ L s ≤ 1)
    (hD : ∀ n < m, ∀ s ∈ Ioo (naturalPiecewiseTime d n)
      (naturalPiecewiseTime d (n+1)), DifferentiableAt ℝ L s)
    (hb : ∀ n < m, ∀ s ∈ Ioo (naturalPiecewiseTime d n)
      (naturalPiecewiseTime d (n+1)),
      |deriv L s| ≤ 2 * ε * Real.sqrt (L s * (1 - L s)))
    (t : ℝ) (ht : t ∈ Icc 0 (naturalPiecewiseTime d m)) :
    naturalRegularizedAngle δ (L t) - naturalRegularizedAngle δ (L 0) ≤ ε * t := by
  let F := fun s => naturalRegularizedAngle δ (L s)
  have hF : ContinuousOn F (Icc 0 (naturalPiecewiseTime d m)) :=
    (naturalRegularizedAngle_continuous δ).comp_continuousOn hL
  have hmem (n : ℕ) (hn : n < m) (s : ℝ)
      (hs : s ∈ Ioo (naturalPiecewiseTime d n) (naturalPiecewiseTime d (n+1))) :
      s ∈ Icc 0 (naturalPiecewiseTime d m) :=
    ⟨(naturalPiecewiseTime_nonneg d n (fun j _ => hd j)).trans hs.1.le,
      hs.2.le.trans (naturalPiecewiseTime_le_of_le d hd (by omega : n+1 ≤ m))⟩
  apply naturalScalarSpeed_piecewise F ε d hd m hF _ _ t ht
  · intro n hn s hs
    obtain ⟨h0,h1⟩ := hw s (hmem n hn s hs)
    exact ((naturalRegularizedAngle_deriv δ (L s) hδ h0 h1).comp s
      (hD n hn s hs).hasDerivAt).differentiableAt
  · intro n hn s hs
    obtain ⟨h0,h1⟩ := hw s (hmem n hn s hs)
    exact (le_abs_self _).trans (naturalRegularizedAngle_speed L ε δ s
      hε hδ h0 h1 (hD n hn s hs) (hb n hn s hs))

/-- The leakage functional is continuous along a continuous physical
real/imaginary trajectory, including its switching times. -/
theorem naturalProjectionLeakageWeight_continuous
    (proj : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (z : ℝ → TileHilbert Vertex × TileHilbert Vertex)
    (hz : Continuous z) :
    Continuous (fun s => naturalProjectionLeakageWeight proj (z s)) := by
  let q := naturalProjectionComplement proj
  have hR : Continuous (fun s => q (z s).1) := q.continuous.comp hz.fst
  have hI : Continuous (fun s => q (z s).2) := q.continuous.comp hz.snd
  exact (hR.norm.pow 2).add (hI.norm.pow 2)

/-- Integrated regularized bound on the actual globally indexed
finite protocol. The initial leakage is allowed to be nonzero. -/
theorem naturalPiecewiseTrajectory_regularizedAngle_bound
    (proj : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (K : ℕ → TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (d : ℕ → ℝ) (x : TileHilbert Vertex × TileHilbert Vertex)
    (hs : ∀ a b, inner ℝ (proj a) b = inner ℝ a (proj b))
    (hproj : ∀ a, proj (proj a) = proj a)
    (hK : ∀ n a b, inner ℝ (K n a) b = inner ℝ a (K n b))
    (hP : ∀ a b, inner ℝ (P a) b = inner ℝ a (P b))
    (hc : ∀ n a, proj (K n a) = K n (proj a))
    (hn : ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 = 1)
    (hd : ∀ j, 0 ≤ d j) (m : ℕ) (t : ℝ)
    (ht : t ∈ Icc 0 (naturalPiecewiseTime d m))
    (δ : ℝ) (hδ : 0 < δ) :
    let L := fun s => naturalProjectionLeakageWeight proj (naturalPiecewiseTrajectory K P d x m s)
    naturalRegularizedAngle δ (L t) - naturalRegularizedAngle δ (L 0) ≤
      ‖naturalLeakageCoupling proj P‖ * t := by
  let z := naturalPiecewiseTrajectory K P d x m
  let L := fun s => naturalProjectionLeakageWeight proj (z s)
  have hL : Continuous L :=
    naturalProjectionLeakageWeight_continuous proj z
      (naturalPiecewiseTrajectory_continuous K P d x m)
  apply naturalRegularizedAngle_piecewise L ‖naturalLeakageCoupling proj P‖ δ
    (norm_nonneg _) hδ d hd m hL.continuousOn _ _ _ t ht
  · intro s hs0
    exact naturalProjectionLeakageWeight_bounds proj hs hproj (z s)
      ((naturalPiecewiseTrajectory_weight K P d x hd hK hP m s hs0).trans hn)
  · intro n hn' s hs0
    have h := naturalPiecewiseTrajectory_solvesAt K P d x hd m n hn' s hs0.1 hs0.2
    exact (naturalLeakageCoupling_deriv proj (K n) P hs hproj (hK n) hP (hc n)
      (fun v => (z v).1) (fun v => (z v).2) s h).differentiableAt
  · intro n hn' s hs0
    exact naturalPiecewiseTrajectory_leakage_deriv_bound proj K P d x
      hs hproj hK hP hc hn hd m n hn' s hs0.1 hs0.2


/-- The regularizing parameter may tend to zero from the right:
the denominator is nonzero at zero, even at either leakage endpoint. -/
theorem naturalRegularizedAngle_tendsto_zero (x : ℝ) :
    Filter.Tendsto (fun δ : ℝ => naturalRegularizedAngle δ x)
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.arcsin (Real.sqrt x))) := by
  have hnum : ContinuousAt (fun δ : ℝ => x + δ) 0 :=
    continuous_const.continuousAt.add continuous_id.continuousAt
  have hden : ContinuousAt (fun δ : ℝ => 1 + 2 * δ) 0 :=
    (continuous_const.add (continuous_const.mul continuous_id)).continuousAt
  have hdiv : ContinuousAt (fun δ : ℝ => (x + δ) / (1 + 2 * δ)) 0 :=
    hnum.div hden (by norm_num)
  have h : ContinuousAt (fun δ : ℝ => naturalRegularizedAngle δ x) 0 := by
    unfold naturalRegularizedAngle
    exact Real.continuous_arcsin.continuousAt.comp'
      (Real.continuous_sqrt.continuousAt.comp' hdiv)
  have ht := h.tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ))
  simpa [naturalRegularizedAngle] using ht

/-- Closedness of the real order removes regularization without
differentiating at zero or unit leakage. The initial leakage may be nonzero. -/
theorem naturalRegularizedAngle_limit_bound (x y c : ℝ)
    (h : ∀ δ : ℝ, 0 < δ →
      naturalRegularizedAngle δ x - naturalRegularizedAngle δ y ≤ c) :
    Real.arcsin (Real.sqrt x) - Real.arcsin (Real.sqrt y) ≤ c := by
  have he : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioi (0 : ℝ) :=
    self_mem_nhdsWithin
  apply le_of_tendsto
    ((naturalRegularizedAngle_tendsto_zero x).sub
      (naturalRegularizedAngle_tendsto_zero y))
  filter_upwards [he] with δ hδ
  exact h δ hδ

/-- The actual piecewise evolution satisfies the unregularized
angular comparison, including the switching times. -/
theorem naturalPiecewiseTrajectory_angle_increment
    (proj : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (K : ℕ → TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (d : ℕ → ℝ) (x : TileHilbert Vertex × TileHilbert Vertex)
    (hs : ∀ a b, inner ℝ (proj a) b = inner ℝ a (proj b))
    (hproj : ∀ a, proj (proj a) = proj a)
    (hK : ∀ n a b, inner ℝ (K n a) b = inner ℝ a (K n b))
    (hP : ∀ a b, inner ℝ (P a) b = inner ℝ a (P b))
    (hc : ∀ n a, proj (K n a) = K n (proj a))
    (hn : ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 = 1)
    (hd : ∀ j, 0 ≤ d j) (m : ℕ) (t : ℝ)
    (ht : t ∈ Icc 0 (naturalPiecewiseTime d m)) :
    let L := fun s => naturalProjectionLeakageWeight proj
      (naturalPiecewiseTrajectory K P d x m s)
    Real.arcsin (Real.sqrt (L t)) - Real.arcsin (Real.sqrt (L 0)) ≤
      ‖naturalLeakageCoupling proj P‖ * t := by
  dsimp only
  apply naturalRegularizedAngle_limit_bound
  intro δ hδ
  exact naturalPiecewiseTrajectory_regularizedAngle_bound
    proj K P d x hs hproj hK hP hc hn hd m t ht δ hδ

/-- For initial data in the selected image the initial leakage angle
vanishes, yielding the gap-free integrated angular bound. -/
theorem naturalPiecewiseTrajectory_angle_bound
    (proj : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (K : ℕ → TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (d : ℕ → ℝ) (x : TileHilbert Vertex × TileHilbert Vertex)
    (hs : ∀ a b, inner ℝ (proj a) b = inner ℝ a (proj b))
    (hproj : ∀ a, proj (proj a) = proj a)
    (hK : ∀ n a b, inner ℝ (K n a) b = inner ℝ a (K n b))
    (hP : ∀ a b, inner ℝ (P a) b = inner ℝ a (P b))
    (hc : ∀ n a, proj (K n a) = K n (proj a))
    (hr : proj x.1 = x.1) (hi : proj x.2 = x.2)
    (hn : ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 = 1)
    (hd : ∀ j, 0 ≤ d j) (m : ℕ) (t : ℝ)
    (ht : t ∈ Icc 0 (naturalPiecewiseTime d m)) :
    Real.arcsin (Real.sqrt (naturalProjectionLeakageWeight proj
      (naturalPiecewiseTrajectory K P d x m t))) ≤
      ‖naturalLeakageCoupling proj P‖ * t := by
  have h := naturalPiecewiseTrajectory_angle_increment proj K P d x
    hs hproj hK hP hc hn hd m t ht
  dsimp only at h
  rw [naturalPiecewiseTrajectory_initial K P d x hd m] at h
  have hzero : naturalProjectionLeakageWeight proj x = 0 := by
    unfold naturalProjectionLeakageWeight
    rw [naturalProjectionComplement_apply, naturalProjectionComplement_apply,
      hr, hi, sub_self, sub_self, norm_zero]
    norm_num
  simpa [hzero] using h



/-- Convert an angular bound to a squared sine bound on its monotone
interval. No derivative of the angle is needed. -/
theorem naturalLeakage_le_sin_sq (l a : ℝ)
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1)
    (ha : Real.arcsin (Real.sqrt l) ≤ a) (hπ : a ≤ Real.pi / 2) :
    l ≤ Real.sin a ^ 2 := by
  have hs0 := Real.sqrt_nonneg l
  have hs1 : Real.sqrt l ≤ 1 := by
    simpa using (Real.sqrt_le_sqrt hl1)
  have hsin := Real.sin_le_sin_of_le_of_le_pi_div_two
    (Real.neg_pi_div_two_le_arcsin (Real.sqrt l)) hπ ha
  rw [Real.sin_arcsin (by linarith : -1 ≤ Real.sqrt l) hs1] at hsin
  have hsn : 0 ≤ Real.sin a := hs0.trans hsin
  calc
    l = Real.sqrt l ^ 2 := (Real.sq_sqrt hl0).symm
    _ ≤ Real.sin a ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hsin) (add_nonneg hs0 hsn)]

/-- For nonnegative elapsed angle, the same comparison gives the
all-time minimum of the trivial and effective quadratic envelopes. -/
theorem naturalLeakage_le_min_one_sq (l a : ℝ)
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (ha0 : 0 ≤ a)
    (ha : Real.arcsin (Real.sqrt l) ≤ a) :
    l ≤ min 1 (a ^ 2) := by
  apply le_min hl1
  by_cases hπ : a ≤ Real.pi / 2
  · have hs := naturalLeakage_le_sin_sq l a hl0 hl1 ha hπ
    have hsn : 0 ≤ Real.sin a :=
      Real.sin_nonneg_of_nonneg_of_le_pi ha0 (by linarith [Real.pi_pos])
    have hsa := Real.sin_le ha0
    have hsq : Real.sin a ^ 2 ≤ a ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hsa) (add_nonneg ha0 hsn)]
    exact hs.trans hsq
  · have ha1 : 1 ≤ a := by linarith [Real.pi_gt_three]
    nlinarith [mul_nonneg (sub_nonneg.mpr ha1) (add_nonneg ha0 zero_le_one)]

/-- Sharp finite-protocol leakage and retention, expressed using only
the escape-block norm. The sine-squared bound is restricted to the
first monotone quarter-period; the quadratic/trivial envelope is global. -/
theorem naturalPiecewiseTrajectory_sharp_leakage_and_retention
    (proj : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (K : ℕ → TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (d : ℕ → ℝ) (x : TileHilbert Vertex × TileHilbert Vertex)
    (hs : ∀ a b, inner ℝ (proj a) b = inner ℝ a (proj b))
    (hproj : ∀ a, proj (proj a) = proj a)
    (hK : ∀ n a b, inner ℝ (K n a) b = inner ℝ a (K n b))
    (hP : ∀ a b, inner ℝ (P a) b = inner ℝ a (P b))
    (hc : ∀ n a, proj (K n a) = K n (proj a))
    (hr : proj x.1 = x.1) (hi : proj x.2 = x.2)
    (hn : ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 = 1)
    (hd : ∀ j, 0 ≤ d j) (m : ℕ) (t : ℝ)
    (ht : t ∈ Icc 0 (naturalPiecewiseTime d m)) :
    let z := naturalPiecewiseTrajectory K P d x m t
    let L := naturalProjectionLeakageWeight proj z
    let R := naturalProjectionRetainedWeight proj z
    let ε := ‖naturalLeakageCoupling proj P‖
    (ε * t ≤ Real.pi / 2 →
      L ≤ Real.sin (ε * t) ^ 2 ∧ Real.cos (ε * t) ^ 2 ≤ R) ∧
      L ≤ min 1 (ε ^ 2 * t ^ 2) ∧
      min 1 (ε ^ 2 * t ^ 2) ≤ ‖P‖ ^ 2 * t ^ 2 := by
  let z := naturalPiecewiseTrajectory K P d x m t
  let L := naturalProjectionLeakageWeight proj z
  let R := naturalProjectionRetainedWeight proj z
  let ε := ‖naturalLeakageCoupling proj P‖
  have hz : ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 = 1 :=
    (naturalPiecewiseTrajectory_weight K P d x hd hK hP m t ht).trans hn
  have hb : L + R = 1 := (naturalProjectionWeight_budget proj hs hproj z).trans hz
  obtain ⟨hl0, hl1⟩ := naturalProjectionLeakageWeight_bounds proj hs hproj z hz
  have ha : Real.arcsin (Real.sqrt L) ≤ ε * t :=
    naturalPiecewiseTrajectory_angle_bound proj K P d x hs hproj hK hP hc
      hr hi hn hd m t ht
  have hε0 : 0 ≤ ε := norm_nonneg _
  have hεP : ε ≤ ‖P‖ := naturalLeakageCoupling_norm_le proj P hs hproj
  have ha0 : 0 ≤ ε * t := mul_nonneg hε0 ht.1
  change (ε * t ≤ Real.pi / 2 →
    L ≤ Real.sin (ε * t) ^ 2 ∧ Real.cos (ε * t) ^ 2 ≤ R) ∧
    L ≤ min 1 (ε ^ 2 * t ^ 2) ∧
    min 1 (ε ^ 2 * t ^ 2) ≤ ‖P‖ ^ 2 * t ^ 2
  refine ⟨?_, ?_, ?_⟩
  · intro hπ
    have hsin : L ≤ Real.sin (ε * t) ^ 2 :=
      naturalLeakage_le_sin_sq L (ε * t) hl0 hl1 ha hπ
    exact ⟨hsin, by linarith [Real.sin_sq_add_cos_sq (ε * t)]⟩
  · simpa only [mul_pow] using naturalLeakage_le_min_one_sq L (ε * t) hl0 hl1 ha0 ha
  · apply (min_le_right _ _).trans
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg t)
    nlinarith [mul_nonneg (sub_nonneg.mpr hεP)
      (add_nonneg hε0 (norm_nonneg P))]


end
end SpectralGeometry.AmmannBeenker
