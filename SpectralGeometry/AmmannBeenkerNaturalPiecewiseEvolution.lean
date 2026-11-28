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

end
end SpectralGeometry.AmmannBeenker
