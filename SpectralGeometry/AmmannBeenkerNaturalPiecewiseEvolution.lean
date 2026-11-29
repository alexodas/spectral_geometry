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

open Filter Set
open scoped Topology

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
    exact h.trans (by linarith only [ih hprev])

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
  exact h.trans (by
    linarith only [naturalPiecewiseEndpoint_distance_le K P d x hK hP hn n hd])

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

/-- Joint continuous evaluation of the bounded exponential along a
continuous clock and continuous initial-state function. -/
theorem naturalBoundedEvolution_continuous_along
    (H : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (x : ℝ → TileHilbert Vertex × TileHilbert Vertex)
    (c : ℝ → ℝ) (hx : Continuous x) (hc : Continuous c) :
    Continuous (fun t => naturalBoundedEvolution H (x t) (c t)) := by
  have he : Continuous (fun s : ℝ => NormedSpace.exp (s • naturalEvolutionGenerator H)) := by
    apply continuous_iff_continuousAt.mpr
    intro s
    exact (hasDerivAt_exp_smul_const' (naturalEvolutionGenerator H) s).continuousAt
  exact (he.comp hc).clm_apply hx

/-- Globally indexed finite protocol with a clamped clock for each
segment. Before zero and after the final switch it is constant.
The recursion composes actual bounded full-space evolutions. -/
@[expose] def naturalPiecewiseTrajectory
    (K : ℕ → TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (d : ℕ → ℝ) (x : TileHilbert Vertex × TileHilbert Vertex) :
    ℕ → ℝ → TileHilbert Vertex × TileHilbert Vertex
  | 0 => fun _ => x
  | n + 1 => fun t => naturalBoundedEvolution (K n + P)
      (naturalPiecewiseTrajectory K P d x n t)
      (max 0 (min (d n) (t - naturalPiecewiseTime d n)))

theorem naturalPiecewiseTrajectory_continuous
    (K : ℕ → TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (d : ℕ → ℝ) (x : TileHilbert Vertex × TileHilbert Vertex) (m : ℕ) :
    Continuous (naturalPiecewiseTrajectory K P d x m) := by
  induction m with
  | zero => exact continuous_const
  | succ n ih =>
    exact naturalBoundedEvolution_continuous_along (K n + P) _
      (fun t => max 0 (min (d n) (t - naturalPiecewiseTime d n))) ih
      (continuous_const.max (continuous_const.min (continuous_id.sub continuous_const)))

theorem naturalPiecewiseTime_le_of_le (d : ℕ → ℝ)
    (hd : ∀ j, 0 ≤ d j) {n m : ℕ} (h : n ≤ m) :
    naturalPiecewiseTime d n ≤ naturalPiecewiseTime d m := by
  induction m generalizing n with
  | zero =>
    have hn : n = 0 := by omega
    subst n
    exact le_rfl
  | succ m ih =>
    by_cases he : n = m + 1
    · rw [he]
    · have hn : n ≤ m := by omega
      have hprev := ih hn
      change naturalPiecewiseTime d n ≤ naturalPiecewiseTime d m + d m
      linarith [hd m]

theorem naturalPiecewiseTrajectory_prefix
    (K : ℕ → TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (d : ℕ → ℝ) (x : TileHilbert Vertex × TileHilbert Vertex)
    (n : ℕ) (t : ℝ) (ht : t ≤ naturalPiecewiseTime d n) :
    naturalPiecewiseTrajectory K P d x (n + 1) t =
      naturalPiecewiseTrajectory K P d x n t := by
  change naturalBoundedEvolution (K n + P)
    (naturalPiecewiseTrajectory K P d x n t)
    (max 0 (min (d n) (t - naturalPiecewiseTime d n))) = _
  have hz : min (d n) (t - naturalPiecewiseTime d n) ≤ 0 :=
    le_trans (min_le_right _ _) (sub_nonpos.mpr ht)
  rw [max_eq_left hz, naturalBoundedEvolution_initial]

theorem naturalPiecewiseTrajectory_after
    (K : ℕ → TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (d : ℕ → ℝ) (x : TileHilbert Vertex × TileHilbert Vertex)
    (hd : ∀ j, 0 ≤ d j) (n : ℕ) (t : ℝ)
    (ht : naturalPiecewiseTime d n ≤ t) :
    naturalPiecewiseTrajectory K P d x n t =
      naturalPiecewiseEndpoint K P d x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change naturalPiecewiseTime d n + d n ≤ t at ht
    have hprev : naturalPiecewiseTime d n ≤ t := by linarith [hd n]
    have hclock : d n ≤ t - naturalPiecewiseTime d n := by linarith
    change naturalBoundedEvolution (K n + P)
      (naturalPiecewiseTrajectory K P d x n t)
      (max 0 (min (d n) (t - naturalPiecewiseTime d n))) =
      naturalBoundedEvolution (K n + P) (naturalPiecewiseEndpoint K P d x n) (d n)
    rw [ih hprev, min_eq_left hclock, max_eq_right (hd n)]

/-- A finite global trajectory agrees with every constituent segment
on its closed physical time interval. -/
theorem naturalPiecewiseTrajectory_on_segment
    (K : ℕ → TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (d : ℕ → ℝ) (x : TileHilbert Vertex × TileHilbert Vertex)
    (hd : ∀ j, 0 ≤ d j) (m n : ℕ) (hn : n < m) (t : ℝ)
    (hlo : naturalPiecewiseTime d n ≤ t)
    (hhi : t ≤ naturalPiecewiseTime d (n + 1)) :
    naturalPiecewiseTrajectory K P d x m t =
      naturalPiecewiseSegment K P d x n (t - naturalPiecewiseTime d n) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases he : n = m
    · subst n
      change t ≤ naturalPiecewiseTime d m + d m at hhi
      have hclock : t - naturalPiecewiseTime d m ≤ d m := by linarith
      change naturalBoundedEvolution (K m + P)
        (naturalPiecewiseTrajectory K P d x m t)
        (max 0 (min (d m) (t - naturalPiecewiseTime d m))) =
        naturalPiecewiseSegment K P d x m (t - naturalPiecewiseTime d m)
      rw [naturalPiecewiseTrajectory_after K P d x hd m t hlo,
        min_eq_right hclock, max_eq_right (sub_nonneg.mpr hlo)]
      rfl
    · have hnm : n < m := by omega
      have htm : t ≤ naturalPiecewiseTime d m :=
        hhi.trans (naturalPiecewiseTime_le_of_le d hd (by omega : n + 1 ≤ m))
      rw [naturalPiecewiseTrajectory_prefix K P d x m t htm]
      exact ih hnm

/-- Every physical time of a nonempty finite schedule belongs to
at least one closed segment, also for zero-duration segments. -/
theorem naturalPiecewiseTime_cover (d : ℕ → ℝ)
    (m : ℕ) (hm : 0 < m) (t : ℝ)
    (hlo : 0 ≤ t) (hhi : t ≤ naturalPiecewiseTime d m) :
    ∃ n < m, naturalPiecewiseTime d n ≤ t ∧ t ≤ naturalPiecewiseTime d (n + 1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : naturalPiecewiseTime d m ≤ t
    · exact ⟨m, Nat.lt_succ_self m, h, hhi⟩
    · have hm' : 0 < m := by
        by_contra! hn
        have he : m = 0 := by omega
        subst m
        exact h hlo
      obtain ⟨n, hn, h1, h2⟩ := ih hm' (le_of_lt (lt_of_not_ge h))
      exact ⟨n, Nat.lt_trans hn (Nat.lt_succ_self m), h1, h2⟩

theorem naturalPiecewiseTrajectory_initial
    (K : ℕ → TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (d : ℕ → ℝ) (x : TileHilbert Vertex × TileHilbert Vertex)
    (hd : ∀ j, 0 ≤ d j) (m : ℕ) :
    naturalPiecewiseTrajectory K P d x m 0 = x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [naturalPiecewiseTrajectory_prefix K P d x m 0
      (naturalPiecewiseTime_nonneg d m (fun j _ => hd j)), ih]

/-- The global trajectory satisfies the Schrödinger equations on
open segments. No derivative at switching times is required. -/
theorem naturalPiecewiseTrajectory_solvesAt
    (K : ℕ → TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (d : ℕ → ℝ) (x : TileHilbert Vertex × TileHilbert Vertex)
    (hd : ∀ j, 0 ≤ d j) (m n : ℕ) (hn : n < m) (t : ℝ)
    (hlo : naturalPiecewiseTime d n < t)
    (hhi : t < naturalPiecewiseTime d (n + 1)) :
    naturalFullSolvesAt (K n + P)
      (fun s => (naturalPiecewiseTrajectory K P d x m s).1)
      (fun s => (naturalPiecewiseTrajectory K P d x m s).2) t := by
  let c := naturalPiecewiseTime d n
  let f := naturalPiecewiseSegment K P d x n
  let g := naturalPiecewiseTrajectory K P d x m
  have he : (fun s => f (s - c)) =ᶠ[nhds t] g := by
    filter_upwards [Ioo_mem_nhds hlo hhi] with s hs
    exact (naturalPiecewiseTrajectory_on_segment K P d x hd m n hn s hs.1.le hs.2.le).symm
  have hv : f (t - c) = g t := he.eq_of_nhds
  have hR : (fun s => (f (s - c)).1) =ᶠ[nhds t] (fun s => (g s).1) :=
    he.mono fun s hs => congrArg Prod.fst hs
  have hI : (fun s => (f (s - c)).2) =ᶠ[nhds t] (fun s => (g s).2) :=
    he.mono fun s hs => congrArg Prod.snd hs
  have h := naturalPiecewiseSegment_solvesAt K P d x n (t - c)
  change naturalFullSolvesAt (K n + P) (fun s => (f s).1) (fun s => (f s).2) (t - c) at h
  have hclock : HasDerivAt (fun s : ℝ => s - c) 1 t := (hasDerivAt_id t).sub_const c
  unfold naturalFullSolvesAt at h ⊢
  change HasDerivAt (fun s => (g s).1) ((K n + P) (g t).2) t ∧
    HasDerivAt (fun s => (g s).2) (-((K n + P) (g t).1)) t
  rw [← hv]
  constructor
  · have hh := h.1.scomp t hclock
    rw [one_smul] at hh
    exact hh.congr_of_eventuallyEq hR.symm
  · have hh := h.2.scomp t hclock
    rw [one_smul] at hh
    exact hh.congr_of_eventuallyEq hI.symm

/-- The difference of two full-space solutions satisfies the same
linear homogeneous equation. -/
theorem naturalFullSolvesAt_sub
    (H : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (r i u j : ℝ → TileHilbert Vertex) (t : ℝ)
    (h : naturalFullSolvesAt H r i t) (k : naturalFullSolvesAt H u j t) :
    naturalFullSolvesAt H (fun s => r s - u s) (fun s => i s - j s) t := by
  unfold naturalFullSolvesAt at h k ⊢
  constructor
  · have hh := h.1.sub k.1
    rw [← map_sub] at hh
    exact hh
  · have hh := h.2.sub k.2
    have he : -(H (r t)) - -(H (u t)) = -(H (r t - u t)) := by
      rw [map_sub]
      abel
    rw [he] at hh
    exact hh

/-- Uniqueness on a closed time interval from its left endpoint,
requiring only continuity on the interval and equations in its interior. -/
theorem naturalFullSolution_unique_Icc
    (H : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (hH : ∀ a b, inner ℝ (H a) b = inner ℝ a (H b))
    (f g : ℝ → TileHilbert Vertex × TileHilbert Vertex)
    (a b : ℝ)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (h : ∀ s ∈ Ioo a b, naturalFullSolvesAt H (fun t => (f t).1) (fun t => (f t).2) s)
    (k : ∀ s ∈ Ioo a b, naturalFullSolvesAt H (fun t => (g t).1) (fun t => (g t).2) s)
    (hinit : f a = g a) (t : ℝ) (ht : t ∈ Icc a b) :
    f t = g t := by
  let r := fun s => (f s).1 - (g s).1
  let i := fun s => (f s).2 - (g s).2
  let E := naturalTrajectoryWeight r i
  have hc : ContinuousOn E (Icc a t) := by
    have hsub : Icc a t ⊆ Icc a b := fun s hs => ⟨hs.1, hs.2.trans ht.2⟩
    have hR : ContinuousOn r (Icc a t) := (hf.fst.sub hg.fst).mono hsub
    have hI : ContinuousOn i (Icc a t) := (hf.snd.sub hg.snd).mono hsub
    exact (hR.norm.pow 2).add (hI.norm.pow 2)
  have hd (s : ℝ) (hs : s ∈ interior (Icc a t)) : HasDerivAt E 0 s := by
    rw [interior_Icc] at hs
    have hs' : s ∈ Ioo a b := ⟨hs.1, hs.2.trans_le ht.2⟩
    exact naturalTrajectoryWeight_deriv_zero H hH r i s
      (naturalFullSolvesAt_sub H _ _ _ _ s (h s hs') (k s hs'))
  have hD : DifferentiableOn ℝ E (interior (Icc a t)) :=
    fun s hs => (hd s hs).differentiableAt.differentiableWithinAt
  have hcmp := (convex_Icc a t).image_sub_le_mul_sub_of_deriv_le
    hc hD (C := 0) (fun s hs => (hd s hs).deriv.le)
    a ⟨le_rfl, ht.1⟩ t ⟨ht.1, le_rfl⟩ ht.1
  have hzero : E a = 0 := by
    change ‖(f a).1 - (g a).1‖ ^ 2 + ‖(f a).2 - (g a).2‖ ^ 2 = 0
    rw [hinit, sub_self, sub_self, norm_zero]
    norm_num
  have hle : E t ≤ 0 := by linarith
  change ‖(f t).1 - (g t).1‖ ^ 2 + ‖(f t).2 - (g t).2‖ ^ 2 ≤ 0 at hle
  have hR : ‖(f t).1 - (g t).1‖ = 0 := by
    nlinarith [sq_nonneg ‖(f t).2 - (g t).2‖]
  have hI : ‖(f t).2 - (g t).2‖ = 0 := by
    nlinarith [sq_nonneg ‖(f t).1 - (g t).1‖]
  exact Prod.ext (sub_eq_zero.mp (norm_eq_zero.mp hR))
    (sub_eq_zero.mp (norm_eq_zero.mp hI))

/-- Uniqueness propagates across the finite partition, including
zero-duration intervals; nothing is required outside physical time. -/
theorem naturalPiecewiseTrajectory_unique
    (K : ℕ → TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (d : ℕ → ℝ) (x : TileHilbert Vertex × TileHilbert Vertex)
    (hd : ∀ j, 0 ≤ d j)
    (hK : ∀ n a b, inner ℝ (K n a) b = inner ℝ a (K n b))
    (hP : ∀ a b, inner ℝ (P a) b = inner ℝ a (P b))
    (m : ℕ) (f : ℝ → TileHilbert Vertex × TileHilbert Vertex)
    (hf : ContinuousOn f (Icc 0 (naturalPiecewiseTime d m)))
    (hinit : f 0 = x)
    (h : ∀ n < m, ∀ s ∈ Ioo (naturalPiecewiseTime d n) (naturalPiecewiseTime d (n+1)),
      naturalFullSolvesAt (K n + P) (fun t => (f t).1) (fun t => (f t).2) s)
    (t : ℝ) (ht : t ∈ Icc 0 (naturalPiecewiseTime d m)) :
    f t = naturalPiecewiseTrajectory K P d x m t := by
  let g := naturalPiecewiseTrajectory K P d x m
  have hstart : f 0 = g 0 :=
    hinit.trans (naturalPiecewiseTrajectory_initial K P d x hd m).symm
  have hlocal (n : ℕ) (hn : n < m)
      (he : f (naturalPiecewiseTime d n) = g (naturalPiecewiseTime d n))
      (s : ℝ) (hs : s ∈ Icc (naturalPiecewiseTime d n) (naturalPiecewiseTime d (n+1))) :
      f s = g s := by
    have hsub : Icc (naturalPiecewiseTime d n) (naturalPiecewiseTime d (n+1)) ⊆
        Icc 0 (naturalPiecewiseTime d m) := fun v hv =>
      ⟨(naturalPiecewiseTime_nonneg d n (fun j _ => hd j)).trans hv.1,
        hv.2.trans (naturalPiecewiseTime_le_of_le d hd (by omega : n+1 ≤ m))⟩
    have hsym (a b : TileHilbert Vertex) :
        inner ℝ ((K n + P) a) b = inner ℝ a ((K n + P) b) := by
      rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply,
        inner_add_left, inner_add_right, hK n, hP]
    exact naturalFullSolution_unique_Icc (K n + P) hsym f g
      (naturalPiecewiseTime d n) (naturalPiecewiseTime d (n+1))
      (hf.mono hsub) (naturalPiecewiseTrajectory_continuous K P d x m).continuousOn
      (h n hn) (fun v hv => naturalPiecewiseTrajectory_solvesAt K P d x hd m n hn v hv.1 hv.2)
      he s hs
  have hswitch (n : ℕ) (hn : n ≤ m) :
      f (naturalPiecewiseTime d n) = g (naturalPiecewiseTime d n) := by
    induction n with
    | zero => exact hstart
    | succ n ih =>
      exact hlocal n (by omega) (ih (by omega)) _ ⟨
        naturalPiecewiseTime_le_of_le d hd (Nat.le_succ n), le_rfl⟩
  by_cases hm : m = 0
  · subst m
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    rw [ht0]
    exact hstart
  · obtain ⟨n, hn, hlo, hhi⟩ :=
      naturalPiecewiseTime_cover d m (by omega) t ht.1 ht.2
    exact hlocal n hn (hswitch n (by omega)) t ⟨hlo, hhi⟩

/-- Physical norm conservation on the entire finite protocol. -/
theorem naturalPiecewiseTrajectory_weight
    (K : ℕ → TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (d : ℕ → ℝ) (x : TileHilbert Vertex × TileHilbert Vertex)
    (hd : ∀ j, 0 ≤ d j)
    (hK : ∀ n a b, inner ℝ (K n a) b = inner ℝ a (K n b))
    (hP : ∀ a b, inner ℝ (P a) b = inner ℝ a (P b))
    (m : ℕ) (t : ℝ) (ht : t ∈ Icc 0 (naturalPiecewiseTime d m)) :
    let z := naturalPiecewiseTrajectory K P d x m t
    ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 = ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 := by
  by_cases hm : m = 0
  · subst m
    rfl
  · obtain ⟨n, hn, hlo, hhi⟩ :=
      naturalPiecewiseTime_cover d m (by omega) t ht.1 ht.2
    change ‖(naturalPiecewiseTrajectory K P d x m t).1‖ ^ 2 +
      ‖(naturalPiecewiseTrajectory K P d x m t).2‖ ^ 2 = _
    rw [naturalPiecewiseTrajectory_on_segment K P d x hd m n hn t hlo hhi]
    exact naturalPiecewiseSegment_weight K P d x hK hP n (fun j _ => hd j)
      (t - naturalPiecewiseTime d n) (sub_nonneg.mpr hlo)

/-- Global cumulative quadratic bound, including every switch and
the final endpoint, with no reset and no gap hypothesis. -/
theorem naturalPiecewiseTrajectory_leakage_and_retention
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
    naturalProjectionLeakageWeight proj z ≤ ‖P‖ ^ 2 * t ^ 2 ∧
      1 - ‖P‖ ^ 2 * t ^ 2 ≤ ‖proj z.1‖ ^ 2 + ‖proj z.2‖ ^ 2 := by
  by_cases hm : m = 0
  · subst m
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    subst t
    have h := naturalPiecewiseSegment_leakage_and_retention proj K P d x hs hproj
      hK hP hc hr hi hn 0 (fun j _ => hd j) 0 le_rfl
    change naturalProjectionLeakageWeight proj (naturalPiecewiseSegment K P d x 0 0)
      ≤ ‖P‖ ^ 2 * (naturalPiecewiseTime d 0 + 0) ^ 2 ∧
      1 - ‖P‖ ^ 2 * (naturalPiecewiseTime d 0 + 0) ^ 2 ≤
        ‖proj (naturalPiecewiseSegment K P d x 0 0).1‖ ^ 2 +
        ‖proj (naturalPiecewiseSegment K P d x 0 0).2‖ ^ 2 at h
    rw [naturalPiecewiseSegment_initial, naturalPiecewiseEndpoint_zero] at h
    change naturalProjectionLeakageWeight proj x ≤ ‖P‖ ^ 2 * (0 : ℝ) ^ 2 ∧
      1 - ‖P‖ ^ 2 * (0 : ℝ) ^ 2 ≤ ‖proj x.1‖ ^ 2 + ‖proj x.2‖ ^ 2
    simpa only [naturalPiecewiseTime, add_zero] using h
  · obtain ⟨n, hn', hlo, hhi⟩ :=
      naturalPiecewiseTime_cover d m (by omega) t ht.1 ht.2
    let s := t - naturalPiecewiseTime d n
    have he : naturalPiecewiseTime d n + s = t := by dsimp [s]; ring
    have h := naturalPiecewiseSegment_leakage_and_retention proj K P d x hs hproj
      hK hP hc hr hi hn n (fun j _ => hd j) s (sub_nonneg.mpr hlo)
    change naturalProjectionLeakageWeight proj (naturalPiecewiseSegment K P d x n s)
      ≤ ‖P‖ ^ 2 * (naturalPiecewiseTime d n + s) ^ 2 ∧
      1 - ‖P‖ ^ 2 * (naturalPiecewiseTime d n + s) ^ 2 ≤
        ‖proj (naturalPiecewiseSegment K P d x n s).1‖ ^ 2 +
        ‖proj (naturalPiecewiseSegment K P d x n s).2‖ ^ 2 at h
    rw [he] at h
    change naturalProjectionLeakageWeight proj (naturalPiecewiseTrajectory K P d x m t)
      ≤ ‖P‖ ^ 2 * t ^ 2 ∧ 1 - ‖P‖ ^ 2 * t ^ 2 ≤
      ‖proj (naturalPiecewiseTrajectory K P d x m t).1‖ ^ 2 +
      ‖proj (naturalPiecewiseTrajectory K P d x m t).2‖ ^ 2
    rw [naturalPiecewiseTrajectory_on_segment K P d x hd m n hn' t hlo hhi]
    exact h

end
end SpectralGeometry.AmmannBeenker
