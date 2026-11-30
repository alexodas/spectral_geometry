module

public import SpectralGeometry.AmmannBeenkerQuantitativeRecurrence

public section

/-!
# Explicit uniform recurrence radius of the complete central pattern

The complete two-step candidate neighborhood lies in the integer
l1-ball of radius four. Rational bounds on the irrational coefficient
certify a common internal stability margin of 3/50 on that entire ball.
Four inflation steps then give a uniform physical search radius 68.
-/

namespace SpectralGeometry.AmmannBeenker

noncomputable section

open scoped Classical

private def liftSize (n : Lattice) : ℤ :=
  |n 0| + |n 1| + |n 2| + |n 3|

private theorem liftSize_add_basis (n : Lattice) (i : Fin 4) :
    liftSize (n + basis i) ≤ liftSize n + 1 := by
  have h0 : |n 0 + 1| ≤ |n 0| + 1 := by
    simpa using (abs_add_le (n 0) (1 : ℤ))
  have h1 : |n 1 + 1| ≤ |n 1| + 1 := by
    simpa using (abs_add_le (n 1) (1 : ℤ))
  have h2 : |n 2 + 1| ≤ |n 2| + 1 := by
    simpa using (abs_add_le (n 2) (1 : ℤ))
  have h3 : |n 3 + 1| ≤ |n 3| + 1 := by
    simpa using (abs_add_le (n 3) (1 : ℤ))
  fin_cases i <;> simp [liftSize, basis, Pi.add_apply] <;>
    linarith

private theorem liftSize_sub_basis (n : Lattice) (i : Fin 4) :
    liftSize (n - basis i) ≤ liftSize n + 1 := by
  have h0 : |n 0 - 1| ≤ |n 0| + 1 := by
    simpa using (abs_sub (n 0) (1 : ℤ))
  have h1 : |n 1 - 1| ≤ |n 1| + 1 := by
    simpa using (abs_sub (n 1) (1 : ℤ))
  have h2 : |n 2 - 1| ≤ |n 2| + 1 := by
    simpa using (abs_sub (n 2) (1 : ℤ))
  have h3 : |n 3 - 1| ≤ |n 3| + 1 := by
    simpa using (abs_sub (n 3) (1 : ℤ))
  fin_cases i <;> simp [liftSize, basis, Pi.sub_apply] <;>
    linarith

private theorem neighborhood_size_bound (F : Finset Lattice) (M : ℤ)
    (hF : ∀ n ∈ F, liftSize n ≤ M) (n : Lattice)
    (hn : n ∈ patchNeighborhoodLifts F) : liftSize n ≤ M + 1 := by
  classical
  unfold patchNeighborhoodLifts at hn
  rcases Finset.mem_union.mp hn with hn | hn
  · linarith [hF n hn]
  · obtain ⟨m, hm, hn⟩ := Finset.mem_biUnion.mp hn
    rcases Finset.mem_union.mp hn with hn | hn
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hn
      linarith [hF m hm, liftSize_add_basis m i]
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hn
      linarith [hF m hm, liftSize_sub_basis m i]

private theorem central_size_bound (n : Lattice) (hn : n ∈ centralLifts) :
    liftSize n ≤ 2 := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hn
  fin_cases i <;> norm_num [liftSize, centralLift]

set_option maxRecDepth 4096 in
private theorem recurrence_size_bound (n : Lattice)
    (hn : n ∈ centralRecurrenceLifts) : liftSize n ≤ 4 := by
  have h := neighborhood_size_bound (patchNeighborhoodLifts centralLifts) 3
    (fun m hm => neighborhood_size_bound centralLifts 2 central_size_bound m hm)
    n hn
  exact h

private theorem alpha_rational_bounds :
    (7071 / 10000 : ℝ) < alpha ∧ alpha < 7072 / 10000 := by
  constructor <;> nlinarith [alpha_sq, alpha_bounds.1, alpha_bounds.2]

set_option maxHeartbeats 8000000 in
/-- Check the small integer coefficient range rather than enumerate
the concrete neighborhood itself. -/
private theorem axis_margin (a b : ℤ) (h : |a| + |b| ≤ 4) :
    (3 / 50 : ℝ) < abs (abs ((a : ℝ) + alpha * b) - (1 / 2 + alpha)) := by
  have ha : |a| ≤ 4 := by linarith [abs_nonneg b]
  have hb : |b| ≤ 4 := by linarith [abs_nonneg a]
  obtain ⟨ha₀, ha₁⟩ := abs_le.mp ha
  obtain ⟨hb₀, hb₁⟩ := abs_le.mp hb
  have hl := alpha_rational_bounds.1
  have hu := alpha_rational_bounds.2
  interval_cases a <;> interval_cases b
  all_goals norm_num at h
  all_goals norm_num
  all_goals
    first
    | linarith
    | apply lt_of_lt_of_le _ (le_abs_self _)
      linarith
    | apply lt_of_lt_of_le _ (neg_le_abs _)
      linarith
    | apply lt_of_lt_of_le _ (le_abs_self _)
      rw [abs_of_nonneg (by linarith)]
      linarith
    | apply lt_of_lt_of_le _ (le_abs_self _)
      rw [abs_of_nonpos (by linarith)]
      linarith
    | apply lt_of_lt_of_le _ (neg_le_abs _)
      rw [abs_of_nonneg (by linarith)]
      linarith
    | apply lt_of_lt_of_le _ (neg_le_abs _)
      rw [abs_of_nonpos (by linarith)]
      linarith

set_option maxHeartbeats 8000000 in
private theorem diagonal_margin (a b : ℤ) (h : |a| + |b| ≤ 4) :
    (3 / 25 : ℝ) < abs (abs ((a : ℝ) + alpha * (2 * (b : ℝ))) - (1 + alpha)) := by
  have ha : |a| ≤ 4 := by linarith [abs_nonneg b]
  have hb : |b| ≤ 4 := by linarith [abs_nonneg a]
  obtain ⟨ha₀, ha₁⟩ := abs_le.mp ha
  obtain ⟨hb₀, hb₁⟩ := abs_le.mp hb
  have hl := alpha_rational_bounds.1
  have hu := alpha_rational_bounds.2
  interval_cases a <;> interval_cases b
  all_goals norm_num at h
  all_goals norm_num
  all_goals
    first
    | linarith
    | apply lt_of_lt_of_le _ (le_abs_self _)
      linarith
    | apply lt_of_lt_of_le _ (neg_le_abs _)
      linarith
    | apply lt_of_lt_of_le _ (le_abs_self _)
      rw [abs_of_nonneg (by linarith)]
      linarith
    | apply lt_of_lt_of_le _ (le_abs_self _)
      rw [abs_of_nonpos (by linarith)]
      linarith
    | apply lt_of_lt_of_le _ (neg_le_abs _)
      rw [abs_of_nonneg (by linarith)]
      linarith
    | apply lt_of_lt_of_le _ (neg_le_abs _)
      rw [abs_of_nonpos (by linarith)]
      linarith

private theorem stable_abs_lt {x y c : ℝ}
    (hy : |y| < abs (abs x - c)) : |x + y| < c ↔ |x| < c := by
  have h₁ : |x + y| ≤ |x| + |y| := abs_add_le _ _
  have h₂ : |x| ≤ |x + y| + |y| := by
    simpa using abs_add_le (x + y) (-y)
  by_cases hx : |x| < c
  · rw [abs_of_neg (sub_neg.mpr hx)] at hy
    exact iff_of_true (by linarith) hx
  · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt hx))] at hy
    exact iff_of_false (by linarith) hx

set_option maxRecDepth 4096 in
/-- Explicit stability margin for every lift of the complete two-step
central candidate neighborhood, preserving both admitted and excluded sites. -/
theorem centralRecurrenceLifts_internal_margin
    (t : Lattice) (ht : ‖internal t‖ < 3 / 50)
    (n : Lattice) (hn : n ∈ centralRecurrenceLifts) :
    Admitted (n + t) ↔ Admitted n := by
  have h := recurrence_size_bound n hn
  unfold liftSize at h
  have h₁ : |n 0| + |n 3 - n 1| ≤ 4 := by
    linarith [abs_sub (n 3) (n 1), abs_nonneg (n 2)]
  have h₂ : |-n 2| + |n 1 + n 3| ≤ 4 := by
    rw [abs_neg]
    linarith [abs_add_le (n 1) (n 3), abs_nonneg (n 0)]
  have h₃ : |n 0 - n 2| + |n 3| ≤ 4 := by
    linarith [abs_sub (n 0) (n 2), abs_nonneg (n 1)]
  have h₄ : |n 0 + n 2| + |-n 1| ≤ 4 := by
    rw [abs_neg]
    linarith [abs_add_le (n 0) (n 2), abs_nonneg (n 3)]
  have hre : (internal n).re = (n 0 : ℝ) + alpha * (↑(n 3 - n 1) : ℝ) := by
    simp [internal] <;> ring
  have him : (internal n).im = (↑(-n 2) : ℝ) + alpha * (↑(n 1 + n 3) : ℝ) := by
    simp [internal]
  have hsum : (internal n).re + (internal n).im =
      (↑(n 0 - n 2) : ℝ) + alpha * (2 * (n 3 : ℝ)) := by
    simp [internal]
    ring
  have hdiff : (internal n).re - (internal n).im =
      (↑(n 0 + n 2) : ℝ) + alpha * (2 * (↑(-n 1) : ℝ)) := by
    simp [internal]
    ring
  have e₁ := axis_margin (n 0) (n 3 - n 1) h₁
  have e₂ := axis_margin (-n 2) (n 1 + n 3) h₂
  have e₃ := diagonal_margin (n 0 - n 2) (n 3) h₃
  have e₄ := diagonal_margin (n 0 + n 2) (-n 1) h₄
  rw [← hre] at e₁
  rw [← him] at e₂
  rw [← hsum] at e₃
  rw [← hdiff] at e₄
  have ha := Complex.abs_re_le_norm (internal t)
  have hb := Complex.abs_im_le_norm (internal t)
  have hc := abs_add_le (internal t).re (internal t).im
  have hd := abs_sub (internal t).re (internal t).im
  have q₁ := stable_abs_lt (show |(internal t).re| <
      abs (abs (internal n).re - (1 / 2 + alpha)) by linarith)
  have q₂ := stable_abs_lt (show |(internal t).im| <
      abs (abs (internal n).im - (1 / 2 + alpha)) by linarith)
  have q₃ := stable_abs_lt (show |(internal t).re + (internal t).im| <
      abs (abs ((internal n).re + (internal n).im) - (1 + alpha)) by linarith)
  have q₄ := stable_abs_lt (show |(internal t).re - (internal t).im| <
      abs (abs ((internal n).re - (internal n).im) - (1 + alpha)) by linarith)
  simp only [Admitted, internal_add, Window, Complex.add_re, Complex.add_im]
  rw [show (internal n).re + (internal t).re + ((internal n).im + (internal t).im) =
      (internal n).re + (internal n).im + ((internal t).re + (internal t).im) by ring,
    show (internal n).re + (internal t).re - ((internal n).im + (internal t).im) =
      (internal n).re - (internal n).im + ((internal t).re - (internal t).im) by ring,
    q₁, q₂, q₃, q₄]

private theorem inflation_four_bounds :
    2 * |(1 - 2 * alpha) ^ 4| < (3 / 50 : ℝ) ∧
      2 * (1 + 2 * alpha) ^ 4 ≤ 68 := by
  have hsq := alpha_sq
  have hl := alpha_rational_bounds.1
  have hu := alpha_rational_bounds.2
  have hm : (1 - 2 * alpha) ^ 4 = 17 - 24 * alpha := by
    nlinarith [congrArg (fun x : ℝ => x ^ 2) hsq,
      congrArg (fun x : ℝ => x * alpha) hsq]
  have hp : (1 + 2 * alpha) ^ 4 = 17 + 24 * alpha := by
    nlinarith [congrArg (fun x : ℝ => x ^ 2) hsq,
      congrArg (fun x : ℝ => x * alpha) hsq]
  constructor
  · rw [abs_of_nonneg (by positivity), hm]
    linarith
  · rw [hp]
    linarith

set_option maxRecDepth 4096 in
/-- Every physical point has a certified recurring center within 68
edge-length units. No lower bound on the distance from the origin
is asserted here; that is a separate selection condition. -/
theorem centralRecurrenceLifts_uniform_radius_68 (z : ℂ) :
    ∃ v : Vertex, ‖position v - z‖ ≤ 68 ∧
      ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n := by
  have h0 : (0 : Lattice) ∈ centralLifts :=
    Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by
      funext i
      fin_cases i <;> rfl⟩
  obtain ⟨v, hv, hrec⟩ := finite_pattern_uniform_recurrence_of_margin
    centralRecurrenceLifts (centralLifts_mem_recurrence h0) (3 / 50)
    centralRecurrenceLifts_internal_margin 4 inflation_four_bounds.1 z
  exact ⟨v, hv.trans inflation_four_bounds.2, hrec⟩

end
end SpectralGeometry.AmmannBeenker
