module

public import SpectralGeometry.AmmannBeenkerNaturalFamilyStability

public section

/-!
# Finite sequences of bounded Hamiltonian segments

The endpoint at each switch is the full-space bounded evolution
of the preceding endpoint. Segment functions use a local elapsed
time, and each segment shares its right endpoint with the next
segment's initial data. The construction does not differentiate
through switching times.
-/

namespace SpectralGeometry.AmmannBeenker

noncomputable section

/-- Recursive switch states, starting at index zero. Only the first n
Hamiltonians and durations are used at endpoint n. -/
@[expose] def naturalPiecewiseEndpoint
    (K : ℕ → TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (d : ℕ → ℝ) (x : TileHilbert Vertex × TileHilbert Vertex) :
    ℕ → TileHilbert Vertex × TileHilbert Vertex
  | 0 => x
  | n + 1 => naturalBoundedEvolution (K n + P)
      (naturalPiecewiseEndpoint K P d x n) (d n)

/-- Actual full-space segment, evaluated at its local elapsed time. -/
@[expose] def naturalPiecewiseSegment
    (K : ℕ → TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (d : ℕ → ℝ) (x : TileHilbert Vertex × TileHilbert Vertex)
    (n : ℕ) (s : ℝ) : TileHilbert Vertex × TileHilbert Vertex :=
  naturalBoundedEvolution (K n + P) (naturalPiecewiseEndpoint K P d x n) s

theorem naturalPiecewiseEndpoint_zero
    (K : ℕ → TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (d : ℕ → ℝ) (x : TileHilbert Vertex × TileHilbert Vertex) :
    naturalPiecewiseEndpoint K P d x 0 = x := rfl

theorem naturalPiecewiseSegment_initial
    (K : ℕ → TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (d : ℕ → ℝ) (x : TileHilbert Vertex × TileHilbert Vertex) (n : ℕ) :
    naturalPiecewiseSegment K P d x n 0 = naturalPiecewiseEndpoint K P d x n :=
  naturalBoundedEvolution_initial _ _

theorem naturalPiecewiseSegment_final
    (K : ℕ → TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (d : ℕ → ℝ) (x : TileHilbert Vertex × TileHilbert Vertex) (n : ℕ) :
    naturalPiecewiseSegment K P d x n (d n) =
      naturalPiecewiseEndpoint K P d x (n + 1) := rfl

theorem naturalPiecewiseSegment_match
    (K : ℕ → TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (d : ℕ → ℝ) (x : TileHilbert Vertex × TileHilbert Vertex) (n : ℕ) :
    naturalPiecewiseSegment K P d x n (d n) =
      naturalPiecewiseSegment K P d x (n + 1) 0 := by
  rw [naturalPiecewiseSegment_final, naturalPiecewiseSegment_initial]

theorem naturalPiecewiseSegment_solvesAt
    (K : ℕ → TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (d : ℕ → ℝ) (x : TileHilbert Vertex × TileHilbert Vertex) (n : ℕ) (s : ℝ) :
    naturalFullSolvesAt (K n + P)
      (fun t => (naturalPiecewiseSegment K P d x n t).1)
      (fun t => (naturalPiecewiseSegment K P d x n t).2) s :=
  naturalBoundedEvolution_solvesAt _ _ s

theorem naturalPiecewiseSegment_continuous
    (K : ℕ → TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (d : ℕ → ℝ) (x : TileHilbert Vertex × TileHilbert Vertex) (n : ℕ) :
    Continuous (naturalPiecewiseSegment K P d x n) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  exact (naturalBoundedEvolution_deriv (K n + P)
    (naturalPiecewiseEndpoint K P d x n) t).continuousAt

theorem naturalPiecewiseEndpoint_weight
    (K : ℕ → TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (d : ℕ → ℝ) (x : TileHilbert Vertex × TileHilbert Vertex)
    (hK : ∀ n a b, inner ℝ (K n a) b = inner ℝ a (K n b))
    (hP : ∀ a b, inner ℝ (P a) b = inner ℝ a (P b))
    (n : ℕ) (hd : ∀ j < n, 0 ≤ d j) :
    ‖(naturalPiecewiseEndpoint K P d x n).1‖ ^ 2 +
      ‖(naturalPiecewiseEndpoint K P d x n).2‖ ^ 2 =
      ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hs : ∀ a b, inner ℝ ((K n + P) a) b =
        inner ℝ a ((K n + P) b) := by
      intro a b
      simp only [ContinuousLinearMap.add_apply, inner_add_left, inner_add_right,
        hK n a b, hP a b]
    have h := naturalBoundedEvolution_weight (K n + P) hs
      (naturalPiecewiseEndpoint K P d x n) (d n) (hd n (Nat.lt_succ_self n))
    have hp := ih (fun j hj => hd j (Nat.lt_trans hj (Nat.lt_succ_self n)))
    exact h.trans hp

theorem naturalPiecewiseSegment_weight
    (K : ℕ → TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (d : ℕ → ℝ) (x : TileHilbert Vertex × TileHilbert Vertex)
    (hK : ∀ n a b, inner ℝ (K n a) b = inner ℝ a (K n b))
    (hP : ∀ a b, inner ℝ (P a) b = inner ℝ a (P b))
    (n : ℕ) (hd : ∀ j < n, 0 ≤ d j) (s : ℝ) (hs : 0 ≤ s) :
    ‖(naturalPiecewiseSegment K P d x n s).1‖ ^ 2 +
      ‖(naturalPiecewiseSegment K P d x n s).2‖ ^ 2 =
      ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 := by
  have hsym : ∀ a b, inner ℝ ((K n + P) a) b =
      inner ℝ a ((K n + P) b) := by
    intro a b
    simp only [ContinuousLinearMap.add_apply, inner_add_left, inner_add_right,
      hK n a b, hP a b]
  exact (naturalBoundedEvolution_weight (K n + P) hsym
    (naturalPiecewiseEndpoint K P d x n) s hs).trans
    (naturalPiecewiseEndpoint_weight K P d x hK hP n hd)

/-- The regularized square-root comparison with arbitrary initial
error. Apply it separately to smooth bounded-evolution segments,
not to a trajectory differentiated across switching times. -/
theorem naturalQuadratic_comparison_increment (E : ℝ → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (hE : ∀ s, 0 ≤ E s)
    (hD : Differentiable ℝ E)
    (hbound : ∀ s, 0 ≤ s → deriv E s ≤ 2 * C * Real.sqrt (E s))
    (t : ℝ) (ht : 0 ≤ t) :
    Real.sqrt (E t) ≤ Real.sqrt (E 0) + C * t := by
  have hreg (e : ℝ) (he : 0 < e) :
      Real.sqrt (E t + e ^ 2) ≤ Real.sqrt (E 0 + e ^ 2) + C * t := by
    let f : ℝ → ℝ := fun s => Real.sqrt (E s + e ^ 2)
    have hpos (s : ℝ) : 0 < E s + e ^ 2 := by
      have h := hE s
      positivity
    have hd (s : ℝ) :
        HasDerivAt f (deriv E s / (2 * Real.sqrt (E s + e ^ 2))) s :=
      ((hD s).hasDerivAt.add_const (e ^ 2)).sqrt (ne_of_gt (hpos s))
    have hf : Differentiable ℝ f := fun s => (hd s).differentiableAt
    have hle (s : ℝ) (hs : 0 ≤ s) : deriv f s ≤ C := by
      rw [(hd s).deriv]
      apply (div_le_iff₀ (mul_pos (by norm_num) (Real.sqrt_pos.mpr (hpos s)))).2
      have hsq : Real.sqrt (E s) ≤ Real.sqrt (E s + e ^ 2) :=
        Real.sqrt_le_sqrt (by linarith [sq_nonneg e])
      have hm := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 2 * C by positivity)
      linarith [hbound s hs]
    have hcmp := (convex_Icc (0 : ℝ) t).image_sub_le_mul_sub_of_deriv_le
      hf.continuous.continuousOn hf.differentiableOn (C := C)
      (fun s hs => hle s (show s ∈ Set.Icc (0 : ℝ) t from interior_subset hs).1)
      0 ⟨le_rfl,ht⟩ t ⟨ht,le_rfl⟩ ht
    change Real.sqrt (E t + e ^ 2) - Real.sqrt (E 0 + e ^ 2) ≤
      C * (t - 0) at hcmp
    linarith
  by_contra! hbad
  let e := (Real.sqrt (E t) - (Real.sqrt (E 0) + C * t)) / 2
  have he : 0 < e := by dsimp [e]; linarith
  have h0 : Real.sqrt (E 0 + e ^ 2) ≤ Real.sqrt (E 0) + e := by
    apply (Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) he.le)).2
    nlinarith [Real.sq_sqrt (hE 0), mul_nonneg (Real.sqrt_nonneg (E 0)) he.le]
  have h1 := hreg e he
  have h2 : Real.sqrt (E t) ≤ Real.sqrt (E t + e ^ 2) :=
    Real.sqrt_le_sqrt (by linarith [sq_nonneg e])
  dsimp [e] at h0 h1 h2
  linarith

/-- Physical distance of two real/imaginary pairs. This is not the
product Banach norm used to define the exponential. -/
@[expose] def naturalPairDistance
    (x y : TileHilbert Vertex × TileHilbert Vertex) : ℝ :=
  Real.sqrt (‖y.1 - x.1‖ ^ 2 + ‖y.2 - x.2‖ ^ 2)

theorem naturalPairDistance_self (x : TileHilbert Vertex × TileHilbert Vertex) :
    naturalPairDistance x x = 0 := by
  unfold naturalPairDistance
  rw [sub_self, sub_self, norm_zero]
  norm_num

/-- A single smooth segment adds at most ||P|| times its duration
to the existing physical distance. Initial data need not coincide. -/
theorem naturalBoundedEvolution_distance_increment
    (K P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (hK : ∀ a b, inner ℝ (K a) b = inner ℝ a (K b))
    (hP : ∀ a b, inner ℝ (P a) b = inner ℝ a (P b))
    (x y : TileHilbert Vertex × TileHilbert Vertex)
    (hn : ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 = 1)
    (t : ℝ) (ht : 0 ≤ t) :
    naturalPairDistance (naturalBoundedEvolution K x t)
      (naturalBoundedEvolution (K + P) y t) ≤ naturalPairDistance x y + ‖P‖ * t := by
  let r := fun s => (naturalBoundedEvolution K x s).1
  let i := fun s => (naturalBoundedEvolution K x s).2
  let u := fun s => (naturalBoundedEvolution (K + P) y s).1
  let j := fun s => (naturalBoundedEvolution (K + P) y s).2
  have h (s : ℝ) : naturalFullSolvesAt K r i s :=
    naturalBoundedEvolution_solvesAt K x s
  have k (s : ℝ) : naturalFullSolvesAt (K + P) u j s :=
    naturalBoundedEvolution_solvesAt (K + P) y s
  have hD : Differentiable ℝ (naturalTrajectoryError r i u j) := fun s =>
    (naturalTrajectoryError_deriv K P hK hP r i u j s (h s) (k s)).differentiableAt
  have hb (s : ℝ) (hs : 0 ≤ s) :
      deriv (naturalTrajectoryError r i u j) s ≤
        2 * ‖P‖ * Real.sqrt (naturalTrajectoryError r i u j s) :=
    naturalTrajectoryError_deriv_le K P hK hP r i u j s (h s) (k s)
      ((naturalBoundedEvolution_weight K hK x s hs).trans hn)
  have hcmp := naturalQuadratic_comparison_increment
    (naturalTrajectoryError r i u j) ‖P‖ (norm_nonneg _)
    (naturalTrajectoryError_nonneg r i u j) hD hb t ht
  change naturalPairDistance (naturalBoundedEvolution K x t)
    (naturalBoundedEvolution (K + P) y t) ≤
      naturalPairDistance (naturalBoundedEvolution K x 0)
        (naturalBoundedEvolution (K + P) y 0) + ‖P‖ * t at hcmp
  rw [naturalBoundedEvolution_initial, naturalBoundedEvolution_initial] at hcmp
  exact hcmp

/-- Elapsed time at switch n. -/
@[expose] def naturalPiecewiseTime (d : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => naturalPiecewiseTime d n + d n

theorem naturalPiecewiseTime_nonneg (d : ℕ → ℝ)
    (n : ℕ) (hd : ∀ j < n, 0 ≤ d j) : 0 ≤ naturalPiecewiseTime d n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    exact add_nonneg (ih (fun j hj => hd j (Nat.lt_trans hj (Nat.lt_succ_self n))))
      (hd n (Nat.lt_succ_self n))

/-- Ideal recursive endpoints without an additional zero operator. -/
@[expose] def naturalIdealEndpoint
    (K : ℕ → TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (d : ℕ → ℝ) (x : TileHilbert Vertex × TileHilbert Vertex) :
    ℕ → TileHilbert Vertex × TileHilbert Vertex
  | 0 => x
  | n + 1 => naturalBoundedEvolution (K n)
      (naturalIdealEndpoint K d x n) (d n)

@[expose] def naturalIdealSegment
    (K : ℕ → TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (d : ℕ → ℝ) (x : TileHilbert Vertex × TileHilbert Vertex)
    (n : ℕ) (s : ℝ) : TileHilbert Vertex × TileHilbert Vertex :=
  naturalBoundedEvolution (K n) (naturalIdealEndpoint K d x n) s

theorem naturalIdealEndpoint_weight
    (K : ℕ → TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (d : ℕ → ℝ) (x : TileHilbert Vertex × TileHilbert Vertex)
    (hK : ∀ n a b, inner ℝ (K n a) b = inner ℝ a (K n b))
    (n : ℕ) (hd : ∀ j < n, 0 ≤ d j) :
    ‖(naturalIdealEndpoint K d x n).1‖ ^ 2 +
      ‖(naturalIdealEndpoint K d x n).2‖ ^ 2 =
      ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (naturalBoundedEvolution_weight (K n) (hK n)
      (naturalIdealEndpoint K d x n) (d n) (hd n (Nat.lt_succ_self n))).trans
      (ih (fun j hj => hd j (Nat.lt_trans hj (Nat.lt_succ_self n))))

/-- Error accumulates over all preceding intervals, rather than
being reset at a switch. -/
theorem naturalPiecewiseEndpoint_distance_le
    (K : ℕ → TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (d : ℕ → ℝ) (x : TileHilbert Vertex × TileHilbert Vertex)
    (hK : ∀ n a b, inner ℝ (K n a) b = inner ℝ a (K n b))
    (hP : ∀ a b, inner ℝ (P a) b = inner ℝ a (P b))
    (hn : ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 = 1)
    (n : ℕ) (hd : ∀ j < n, 0 ≤ d j) :
    naturalPairDistance (naturalIdealEndpoint K d x n)
      (naturalPiecewiseEndpoint K P d x n) ≤ ‖P‖ * naturalPiecewiseTime d n := by
  induction n with
  | zero =>
    change naturalPairDistance x x ≤ ‖P‖ * 0
    rw [naturalPairDistance_self, mul_zero]
  | succ n ih =>
    have hprev : ∀ j < n, 0 ≤ d j :=
      fun j hj => hd j (Nat.lt_trans hj (Nat.lt_succ_self n))
    have hw := (naturalIdealEndpoint_weight K d x hK n hprev).trans hn
    have h := naturalBoundedEvolution_distance_increment (K n) P (hK n) hP
      (naturalIdealEndpoint K d x n) (naturalPiecewiseEndpoint K P d x n)
      hw (d n) (hd n (Nat.lt_succ_self n))
    change naturalPairDistance
      (naturalBoundedEvolution (K n) (naturalIdealEndpoint K d x n) (d n))
      (naturalBoundedEvolution (K n + P) (naturalPiecewiseEndpoint K P d x n) (d n))
      ≤ ‖P‖ * (naturalPiecewiseTime d n + d n)
    rw [mul_add]
    exact h.trans (add_le_add_right (ih hprev) _)

theorem naturalPiecewiseSegment_distance_le
    (K : ℕ → TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (d : ℕ → ℝ) (x : TileHilbert Vertex × TileHilbert Vertex)
    (hK : ∀ n a b, inner ℝ (K n a) b = inner ℝ a (K n b))
    (hP : ∀ a b, inner ℝ (P a) b = inner ℝ a (P b))
    (hn : ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 = 1)
    (n : ℕ) (hd : ∀ j < n, 0 ≤ d j) (s : ℝ) (hs : 0 ≤ s) :
    naturalPairDistance (naturalIdealSegment K d x n s)
      (naturalPiecewiseSegment K P d x n s) ≤
        ‖P‖ * (naturalPiecewiseTime d n + s) := by
  have hw := (naturalIdealEndpoint_weight K d x hK n hd).trans hn
  have h := naturalBoundedEvolution_distance_increment (K n) P (hK n) hP
    (naturalIdealEndpoint K d x n) (naturalPiecewiseEndpoint K P d x n) hw s hs
  rw [mul_add]
  exact h.trans (add_le_add_right
    (naturalPiecewiseEndpoint_distance_le K P d x hK hP hn n hd) _)

/-- The ideal switch states remain in the selected subspace. -/
theorem naturalIdealEndpoint_projection_fixed
    (proj : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (K : ℕ → TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (d : ℕ → ℝ) (x : TileHilbert Vertex × TileHilbert Vertex)
    (hK : ∀ n a b, inner ℝ (K n a) b = inner ℝ a (K n b))
    (hc : ∀ n a, proj (K n a) = K n (proj a))
    (hr : proj x.1 = x.1) (hi : proj x.2 = x.2)
    (n : ℕ) (hd : ∀ j < n, 0 ≤ d j) :
    proj (naturalIdealEndpoint K d x n).1 = (naturalIdealEndpoint K d x n).1 ∧
      proj (naturalIdealEndpoint K d x n).2 = (naturalIdealEndpoint K d x n).2 := by
  induction n with
  | zero => exact ⟨hr, hi⟩
  | succ n ih =>
    obtain ⟨hR, hI⟩ := ih (fun j hj => hd j (Nat.lt_trans hj (Nat.lt_succ_self n)))
    exact naturalBoundedEvolution_projection_fixed proj (K n) (hK n) (hc n)
      (naturalIdealEndpoint K d x n) hR hI (d n) (hd n (Nat.lt_succ_self n))

theorem naturalIdealSegment_projection_fixed
    (proj : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (K : ℕ → TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (d : ℕ → ℝ) (x : TileHilbert Vertex × TileHilbert Vertex)
    (hK : ∀ n a b, inner ℝ (K n a) b = inner ℝ a (K n b))
    (hc : ∀ n a, proj (K n a) = K n (proj a))
    (hr : proj x.1 = x.1) (hi : proj x.2 = x.2)
    (n : ℕ) (hd : ∀ j < n, 0 ≤ d j) (s : ℝ) (hs : 0 ≤ s) :
    proj (naturalIdealSegment K d x n s).1 = (naturalIdealSegment K d x n s).1 ∧
      proj (naturalIdealSegment K d x n s).2 = (naturalIdealSegment K d x n s).2 := by
  obtain ⟨hR, hI⟩ := naturalIdealEndpoint_projection_fixed proj K d x hK hc hr hi n hd
  exact naturalBoundedEvolution_projection_fixed proj (K n) (hK n) (hc n)
    (naturalIdealEndpoint K d x n) hR hI s hs

/-- Physical leakage cannot exceed squared distance to any state in
the selected subspace. -/
theorem naturalProjectionLeakageWeight_le_distance_sq
    (proj : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (hs : ∀ a b, inner ℝ (proj a) b = inner ℝ a (proj b))
    (hproj : ∀ a, proj (proj a) = proj a)
    (x y : TileHilbert Vertex × TileHilbert Vertex)
    (hr : proj x.1 = x.1) (hi : proj x.2 = x.2) :
    naturalProjectionLeakageWeight proj y ≤ naturalPairDistance x y ^ 2 := by
  have hR := naturalProjectionComplement_nearest_sq proj hs hproj y.1 x.1 hr
  have hI := naturalProjectionComplement_nearest_sq proj hs hproj y.2 x.2 hi
  unfold naturalProjectionLeakageWeight naturalPairDistance
  rw [Real.sq_sqrt (by positivity : 0 ≤ ‖y.1 - x.1‖ ^ 2 + ‖y.2 - x.2‖ ^ 2)]
  linarith [sq_nonneg ‖proj y.1 - x.1‖, sq_nonneg ‖proj y.2 - x.2‖]

/-- The cumulative leakage bound holds at every point of every
segment (including the endpoints) in physical elapsed time. -/
theorem naturalPiecewiseSegment_leakage_and_retention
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
    (n : ℕ) (hd : ∀ j < n, 0 ≤ d j) (s : ℝ) (hs0 : 0 ≤ s) :
    let z := naturalPiecewiseSegment K P d x n s
    let t := naturalPiecewiseTime d n + s
    naturalProjectionLeakageWeight proj z ≤ ‖P‖ ^ 2 * t ^ 2 ∧
      1 - ‖P‖ ^ 2 * t ^ 2 ≤ ‖proj z.1‖ ^ 2 + ‖proj z.2‖ ^ 2 := by
  let y := naturalIdealSegment K d x n s
  let z := naturalPiecewiseSegment K P d x n s
  let t := naturalPiecewiseTime d n + s
  have ht : 0 ≤ t := add_nonneg (naturalPiecewiseTime_nonneg d n hd) hs0
  obtain ⟨hR, hI⟩ := naturalIdealSegment_projection_fixed proj K d x hK hc hr hi n hd s hs0
  have hdist : naturalPairDistance y z ≤ ‖P‖ * t :=
    naturalPiecewiseSegment_distance_le K P d x hK hP hn n hd s hs0
  have hdn : 0 ≤ naturalPairDistance y z := Real.sqrt_nonneg _
  have hsq : naturalPairDistance y z ^ 2 ≤ ‖P‖ ^ 2 * t ^ 2 := by
    have hmul := mul_le_mul hdist hdist hdn (mul_nonneg (norm_nonneg P) ht)
    calc
      _ ≤ (‖P‖ * t) ^ 2 := by simpa only [pow_two] using hmul
      _ = _ := by ring
  have hl : naturalProjectionLeakageWeight proj z ≤ ‖P‖ ^ 2 * t ^ 2 :=
    (naturalProjectionLeakageWeight_le_distance_sq proj hs hproj y z hR hI).trans hsq
  have hw : ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 = 1 :=
    (naturalPiecewiseSegment_weight K P d x hK hP n hd s hs0).trans hn
  have hbR := naturalProjectionComplement_budget proj hs hproj z.1
  have hbI := naturalProjectionComplement_budget proj hs hproj z.2
  change naturalProjectionLeakageWeight proj z ≤ ‖P‖ ^ 2 * t ^ 2 ∧
    1 - ‖P‖ ^ 2 * t ^ 2 ≤ ‖proj z.1‖ ^ 2 + ‖proj z.2‖ ^ 2
  refine ⟨hl, ?_⟩
  unfold naturalProjectionLeakageWeight at hl
  linarith

end
end SpectralGeometry.AmmannBeenker
