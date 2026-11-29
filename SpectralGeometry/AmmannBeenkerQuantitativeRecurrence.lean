module

public import SpectralGeometry.AmmannBeenkerPatchNeighborhood

public section

/-!
# Uniform recurrence by simultaneous physical and internal approximation

Round the four real inverse-projection coordinates of a prescribed
physical point and zero internal point. The rounding errors have
joint squared norm at most two. Applying the silver-unit inflation
then trades physical approximation error for internal accuracy.
-/

namespace SpectralGeometry.AmmannBeenker

noncomputable section

open scoped Classical

private theorem quantitative_abs_lt_iff {x y c : ℝ}
    (hne : |x| ≠ c) (hy : |y| < abs (abs x - c)) :
    |x + y| < c ↔ |x| < c := by
  have h₁ : |x + y| ≤ |x| + |y| := abs_add_le _ _
  have h₂ : |x| ≤ |x + y| + |y| := by
    simpa using abs_add_le (x + y) (-y)
  by_cases hx : |x| < c
  · rw [abs_of_neg (sub_neg.mpr hx)] at hy
    exact iff_of_true (by linarith) hx
  · have hc : c < |x| := lt_of_le_of_ne (le_of_not_gt hx) hne.symm
    rw [abs_of_pos (sub_pos.mpr hc)] at hy
    exact iff_of_false (by linarith) hx

/-- Every individual lattice lift has a positive two-dimensional
internal stability margin, including when it is excluded. -/
theorem admitted_translate_of_small_internal (n : Lattice) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : Lattice, ‖internal t‖ < r →
      (Admitted (n + t) ↔ Admitted n) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := internal_window_boundary_avoided n
  let a := abs (abs (internal n).re - (1 / 2 + alpha))
  let b := abs (abs (internal n).im - (1 / 2 + alpha))
  let c := abs (abs ((internal n).re + (internal n).im) - (1 + alpha))
  let d := abs (abs ((internal n).re - (internal n).im) - (1 + alpha))
  have ha : 0 < a := abs_pos.mpr (sub_ne_zero.mpr h₁)
  have hb : 0 < b := abs_pos.mpr (sub_ne_zero.mpr h₂)
  have hc : 0 < c := abs_pos.mpr (sub_ne_zero.mpr h₃)
  have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr h₄)
  let r := min a (min b (min c d)) / 2
  have hmin : 0 < min a (min b (min c d)) :=
    lt_min ha (lt_min hb (lt_min hc hd))
  refine ⟨r, by dsimp [r]; linarith, ?_⟩
  intro t ht
  have hta : |(internal t).re| ≤ ‖internal t‖ := Complex.abs_re_le_norm _
  have htb : |(internal t).im| ≤ ‖internal t‖ := Complex.abs_im_le_norm _
  have htc : |(internal t).re + (internal t).im| ≤ 2 * ‖internal t‖ := by
    linarith [abs_add_le (internal t).re (internal t).im]
  have htd : |(internal t).re - (internal t).im| ≤ 2 * ‖internal t‖ := by
    linarith [abs_sub (internal t).re (internal t).im]
  have hma : min a (min b (min c d)) ≤ a := min_le_left _ _
  have hmb : min a (min b (min c d)) ≤ b :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hmc : min a (min b (min c d)) ≤ c :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hmd : min a (min b (min c d)) ≤ d :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  dsimp [r] at ht
  have e₁ := quantitative_abs_lt_iff h₁ (show |(internal t).re| < a by linarith)
  have e₂ := quantitative_abs_lt_iff h₂ (show |(internal t).im| < b by linarith)
  have e₃ := quantitative_abs_lt_iff h₃
    (show |(internal t).re + (internal t).im| < c by linarith)
  have e₄ := quantitative_abs_lt_iff h₄
    (show |(internal t).re - (internal t).im| < d by linarith)
  simp only [Admitted, internal_add, Window, Complex.add_re, Complex.add_im]
  rw [show (internal n).re + (internal t).re + ((internal n).im + (internal t).im) =
      (internal n).re + (internal n).im + ((internal t).re + (internal t).im) by ring,
    show (internal n).re + (internal t).re - ((internal n).im + (internal t).im) =
      (internal n).re - (internal n).im + ((internal t).re - (internal t).im) by ring,
    e₁, e₂, e₃, e₄]

/-- A common positive internal radius preserves a whole finite pattern. -/
theorem finite_pattern_internal_stability (F : Finset Lattice) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : Lattice, ‖internal t‖ < r →
      ∀ n ∈ F, Admitted (n + t) ↔ Admitted n := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1, by norm_num, by simp⟩
  | @insert n F hn ih =>
    obtain ⟨r, hr, hF⟩ := ih
    obtain ⟨s, hs, hsingle⟩ := admitted_translate_of_small_internal n
    refine ⟨min r s, lt_min hr hs, ?_⟩
    intro t ht u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact hsingle t (ht.trans_le (min_le_right _ _))
    · exact hF t (ht.trans_le (min_le_left _ _)) u hu

private theorem round_coordinate_error (x : ℝ) :
    |(↑(⌊x + 1 / 2⌋ : ℤ) : ℝ) - x| ≤ 1 / 2 := by
  have h₁ := Int.floor_le (x + 1 / 2)
  have h₂ := Int.lt_floor_add_one (x + 1 / 2)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Approximate an arbitrary physical point and zero internal point
simultaneously using a single lattice lift. The bound two is a
conservative bound for each of the two Euclidean errors. -/
theorem physical_internal_lattice_approximation (z : ℂ) :
    ∃ n : Lattice, ‖physical n - z‖ ≤ 2 ∧ ‖internal n‖ ≤ 2 := by
  let x := z.re
  let y := z.im
  let a : ℝ := x / 2
  let b : ℝ := alpha * (x + y) / 2
  let c : ℝ := y / 2
  let d : ℝ := alpha * (y - x) / 2
  let n : Lattice := ![⌊a + 1 / 2⌋, ⌊b + 1 / 2⌋, ⌊c + 1 / 2⌋, ⌊d + 1 / 2⌋]
  let A : ℝ := (n 0 : ℝ) - a
  let B : ℝ := (n 1 : ℝ) - b
  let C : ℝ := (n 2 : ℝ) - c
  let D : ℝ := (n 3 : ℝ) - d
  have hA : |A| ≤ 1 / 2 := round_coordinate_error a
  have hB : |B| ≤ 1 / 2 := round_coordinate_error b
  have hC : |C| ≤ 1 / 2 := round_coordinate_error c
  have hD : |D| ≤ 1 / 2 := round_coordinate_error d
  have hp : physical n - z = ⟨A + alpha * (B - D), C + alpha * (B + D)⟩ := by
    apply Complex.ext <;> simp only [physical, Complex.sub_re, Complex.sub_im] <;>
      dsimp only [A, B, C, D, a, b, c, d, x, y] <;>
      ring_nf <;> rw [alpha_sq] <;> ring
  have hi : internal n = ⟨A - alpha * (B - D), -C + alpha * (B + D)⟩ := by
    apply Complex.ext <;> simp only [internal] <;>
      dsimp only [A, B, C, D, a, b, c, d, x, y] <;>
      ring_nf <;> rw [alpha_sq] <;> ring
  have hj : ‖physical n - z‖ ^ 2 + ‖internal n‖ ^ 2 =
      2 * (A ^ 2 + B ^ 2 + C ^ 2 + D ^ 2) := by
    rw [hp, hi]
    simp only [Complex.sq_norm, Complex.normSq_apply]
    ring_nf
    rw [alpha_sq]
    ring
  have ha : A ^ 2 ≤ 1 / 4 := by
    have h := abs_le.mp hA
    nlinarith [mul_nonneg (show 0 ≤ A + 1 / 2 by linarith)
      (show 0 ≤ 1 / 2 - A by linarith)]
  have hb : B ^ 2 ≤ 1 / 4 := by
    have h := abs_le.mp hB
    nlinarith [mul_nonneg (show 0 ≤ B + 1 / 2 by linarith)
      (show 0 ≤ 1 / 2 - B by linarith)]
  have hc : C ^ 2 ≤ 1 / 4 := by
    have h := abs_le.mp hC
    nlinarith [mul_nonneg (show 0 ≤ C + 1 / 2 by linarith)
      (show 0 ≤ 1 / 2 - C by linarith)]
  have hd : D ^ 2 ≤ 1 / 4 := by
    have h := abs_le.mp hD
    nlinarith [mul_nonneg (show 0 ≤ D + 1 / 2 by linarith)
      (show 0 ≤ 1 / 2 - D by linarith)]
  refine ⟨n, ?_, ?_⟩
  · nlinarith [sq_nonneg ‖internal n‖, norm_nonneg (physical n - z)]
  · nlinarith [sq_nonneg ‖physical n - z‖, norm_nonneg (internal n)]

@[expose] def quantitativeInflate : ℕ → Lattice → Lattice
  | 0, n => n
  | k + 1, n => inflate (quantitativeInflate k n)

theorem physical_quantitativeInflate (k : ℕ) (n : Lattice) :
    physical (quantitativeInflate k n) = ((1 + 2 * alpha) ^ k : ℝ) * physical n := by
  induction k with
  | zero => simp [quantitativeInflate]
  | succ k ih =>
    rw [quantitativeInflate, physical_inflate, ih, pow_succ, Complex.ofReal_mul]
    ring

theorem internal_quantitativeInflate (k : ℕ) (n : Lattice) :
    internal (quantitativeInflate k n) = ((1 - 2 * alpha) ^ k : ℝ) * internal n := by
  induction k with
  | zero => simp [quantitativeInflate]
  | succ k ih =>
    rw [quantitativeInflate, internal_inflate, ih, pow_succ, Complex.ofReal_mul]
    ring

/-- Explicit approximation tradeoff at every inflation level. -/
theorem quantitative_lattice_approximation (k : ℕ) (z : ℂ) :
    ∃ n : Lattice, ‖physical n - z‖ ≤ 2 * (1 + 2 * alpha) ^ k ∧
      ‖internal n‖ ≤ 2 * |(1 - 2 * alpha) ^ k| := by
  let s : ℝ := (1 + 2 * alpha) ^ k
  have hs : 0 < s := pow_pos (by linarith [alpha_bounds.1]) _
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  obtain ⟨n, hp, hi⟩ := physical_internal_lattice_approximation (z / (s : ℂ))
  refine ⟨quantitativeInflate k n, ?_, ?_⟩
  · rw [physical_quantitativeInflate]
    change ‖(s : ℂ) * physical n - z‖ ≤ 2 * s
    have he : (s : ℂ) * physical n - z =
        (s : ℂ) * (physical n - z / (s : ℂ)) := by
      field_simp [hsC] <;> ring
    rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    linarith [mul_le_mul_of_nonneg_left hp hs.le]
  · rw [internal_quantitativeInflate, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    linarith [mul_le_mul_of_nonneg_left hi (abs_nonneg ((1 - 2 * alpha) ^ k))]

/-- A uniform finite search radius for any finite pattern containing the
origin lift. Its explicit scale is determined by the supplied stability
margin and the chosen inflation level. -/
theorem finite_pattern_uniform_recurrence_of_margin
    (F : Finset Lattice) (h0 : 0 ∈ F) (r : ℝ)
    (hstable : ∀ t : Lattice, ‖internal t‖ < r →
      ∀ n ∈ F, Admitted (n + t) ↔ Admitted n)
    (k : ℕ) (hk : 2 * |(1 - 2 * alpha) ^ k| < r) (z : ℂ) :
    ∃ v : Vertex, ‖position v - z‖ ≤ 2 * (1 + 2 * alpha) ^ k ∧
      ∀ n ∈ F, Admitted (n + v.val) ↔ Admitted n := by
  obtain ⟨t, hp, hi⟩ := quantitative_lattice_approximation k z
  have hrec := hstable t (hi.trans_lt hk)
  have ht : Admitted t := by
    have h := (hrec 0 h0).mpr admitted_zero
    simpa only [zero_add] using h
  exact ⟨⟨t, ht⟩, hp, hrec⟩

end
end SpectralGeometry.AmmannBeenker
