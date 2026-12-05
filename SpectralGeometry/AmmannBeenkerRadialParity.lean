module

public import SpectralGeometry.AmmannBeenkerRadialGap

public section

/-!
# An exact radial parity decoder

The joint physical/internal norm identity and the internal window bound
allow an oscillatory radial response with two saturation plateaus to
recover the lattice parity of a pair of admitted vertices.
-/

namespace SpectralGeometry.AmmannBeenker

noncomputable section

@[expose] def radialLiftSum (n : Lattice) : ℤ :=
  n 0 + n 1 + n 2 + n 3

@[expose] def radialSquareSum (n : Lattice) : ℤ :=
  n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 + n 3 ^ 2

@[expose] def radialParity (n : Lattice) : ℝ :=
  if radialLiftSum n % 2 = 0 then 1 else -1

theorem radialParity_cases (n : Lattice) :
    radialParity n = 1 ∨ radialParity n = -1 := by
  unfold radialParity
  split_ifs <;> simp

theorem radialLiftSum_add (m n : Lattice) :
    radialLiftSum (m + n) = radialLiftSum m + radialLiftSum n := by
  simp [radialLiftSum]
  ring

theorem radialLiftSum_sub (m n : Lattice) :
    radialLiftSum (m - n) = radialLiftSum m - radialLiftSum n := by
  simp [radialLiftSum]
  ring

theorem radialParity_add (m n : Lattice) :
    radialParity (m + n) = radialParity m * radialParity n := by
  unfold radialParity
  rw [radialLiftSum_add]
  split_ifs <;> first | norm_num | omega

theorem radialParity_sub (m n : Lattice) :
    radialParity (m - n) = radialParity m * radialParity n := by
  unfold radialParity
  rw [radialLiftSum_sub]
  split_ifs <;> first | norm_num | omega

theorem radialLiftSum_inflate (n : Lattice) :
    radialLiftSum (inflate n) = radialLiftSum n + 2 * (n 1 + n 2) := by
  simp [radialLiftSum, inflate]
  ring

theorem radialParity_inflate (n : Lattice) :
    radialParity (inflate n) = radialParity n := by
  unfold radialParity
  rw [radialLiftSum_inflate]
  split_ifs <;> first | rfl | omega

private theorem radial_integer_square_mod_two (z : ℤ) :
    z ^ 2 % 2 = z % 2 := by
  rw [pow_two, Int.mul_emod]
  have h : z % 2 = 0 ∨ z % 2 = 1 := by omega
  rcases h with h | h <;> simp [h]

theorem radialSquareSum_mod_two (n : Lattice) :
    radialSquareSum n % 2 = radialLiftSum n % 2 := by
  have h0 := radial_integer_square_mod_two (n 0)
  have h1 := radial_integer_square_mod_two (n 1)
  have h2 := radial_integer_square_mod_two (n 2)
  have h3 := radial_integer_square_mod_two (n 3)
  unfold radialSquareSum radialLiftSum
  omega

theorem radialInflatedSquareSum_mod_two (n : Lattice) :
    radialSquareSum (inflate n) % 2 = radialLiftSum n % 2 := by
  rw [radialSquareSum_mod_two, radialLiftSum_inflate]
  omega

theorem radial_internal_difference_sq_lt_eight (v w : Vertex) :
    ‖internal (v.val - w.val)‖ ^ 2 < 8 := by
  have hv := internal_norm_sq_lt_two v.property
  have hw := internal_norm_sq_lt_two w.property
  have h := norm_sub_le (internal v.val) (internal w.val)
  have hs : ‖internal v.val - internal w.val‖ ^ 2 ≤
      (‖internal v.val‖ + ‖internal w.val‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr h
  rw [internal_sub]
  nlinarith [sq_nonneg (‖internal v.val‖ - ‖internal w.val‖)]

theorem radial_inflated_norm_identity (n : Lattice) :
    (1 + 2 * alpha) ^ 2 * ‖physical n‖ ^ 2 +
      (1 - 2 * alpha) ^ 2 * ‖internal n‖ ^ 2 =
        2 * (radialSquareSum (inflate n) : ℝ) := by
  have h := joint_norm_identity (inflate n)
  simp only [physical_inflate, internal_inflate, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs] at h
  simpa [radialSquareSum, Int.cast_add, Int.cast_pow] using h

@[expose] def radialSaturation (x : ℝ) : ℝ := max (-1) (min 1 x)

@[expose] def radialDecoder (t : ℝ) : ℝ :=
  radialSaturation (3 * Real.cos
    (Real.pi * (1 + 2 * alpha) ^ 2 * t / 2 +
      2 * Real.pi * (1 - 2 * alpha) ^ 2))

theorem radialSaturation_bounds (x : ℝ) :
    -1 ≤ radialSaturation x ∧ radialSaturation x ≤ 1 := by
  unfold radialSaturation
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem radialSaturation_of_one_le {x : ℝ} (h : 1 ≤ x) :
    radialSaturation x = 1 := by
  unfold radialSaturation
  rw [min_eq_left h, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]

theorem radialSaturation_of_le_neg_one {x : ℝ} (h : x ≤ -1) :
    radialSaturation x = -1 := by
  unfold radialSaturation
  rw [min_eq_right (h.trans (by norm_num)), max_eq_left h]

theorem radialDecoder_bounds (t : ℝ) :
    -1 ≤ radialDecoder t ∧ radialDecoder t ≤ 1 :=
  radialSaturation_bounds _

theorem radialDecoder_continuous : Continuous radialDecoder := by
  unfold radialDecoder radialSaturation
  fun_prop

theorem radial_phase_residual_bound {t : ℝ} (ht : 0 ≤ t) (ht8 : t < 8) :
    |Real.pi * (1 - 2 * alpha) ^ 2 * (4 - t) / 2| ≤ 3 * Real.pi / 8 := by
  have ha : (45 / 64 : ℝ) < alpha := by
    by_contra! h
    have hs := (sq_le_sq₀ (show 0 ≤ alpha by linarith [alpha_bounds.1])
      (by norm_num : (0 : ℝ) ≤ 45 / 64)).mpr h
    nlinarith [alpha_sq]
  have hm : (1 - 2 * alpha) ^ 2 ≤ 3 / 16 := by
    nlinarith [alpha_sq]
  have hp : 0 ≤ Real.pi * (1 - 2 * alpha) ^ 2 / 2 := by positivity
  have hb : |4 - t| ≤ 4 := abs_le.mpr ⟨by linarith, by linarith⟩
  have he : Real.pi * (1 - 2 * alpha) ^ 2 * (4 - t) / 2 =
      (Real.pi * (1 - 2 * alpha) ^ 2 / 2) * (4 - t) := by ring
  rw [he, abs_mul, abs_of_nonneg hp]
  calc
    Real.pi * (1 - 2 * alpha) ^ 2 / 2 * |4 - t| ≤
        Real.pi * (1 - 2 * alpha) ^ 2 / 2 * 4 :=
      mul_le_mul_of_nonneg_left hb hp
    _ ≤ 3 * Real.pi / 8 := by
      have hh := mul_le_mul_of_nonneg_left hm Real.pi_pos.le
      linarith

private theorem radial_cos_three_pi_eighth : (1 / 3 : ℝ) ≤ Real.cos (3 * Real.pi / 8) := by
  have hc : 0 ≤ Real.cos (3 * Real.pi / 8) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hd : Real.cos (2 * (3 * Real.pi / 8)) = -alpha := by
    rw [show 2 * (3 * Real.pi / 8) = Real.pi - Real.pi / 4 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_four]
    rfl
  rw [Real.cos_two_mul] at hd
  have ha : alpha < 7 / 9 := by
    by_contra! h
    have hs := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 7 / 9)
      (show 0 ≤ alpha by linarith [alpha_bounds.1])).mpr h
    nlinarith [alpha_sq]
  by_contra! h
  have hs := (sq_le_sq₀ hc (by norm_num : (0 : ℝ) ≤ 1 / 3)).mpr h.le
  nlinarith

theorem radial_cos_residual_lower {x : ℝ} (hx : |x| ≤ 3 * Real.pi / 8) :
    (1 / 3 : ℝ) ≤ Real.cos x := by
  have he : Real.cos |x| = Real.cos x := by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, Real.cos_neg]
  rw [← he]
  exact radial_cos_three_pi_eighth.trans
    (Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg x)
      (by linarith [Real.pi_pos]) hx)

theorem radialDecoder_exact (v w : Vertex) :
    radialDecoder (‖position v - position w‖ ^ 2) =
      radialParity v.val * radialParity w.val := by
  let n : Lattice := v.val - w.val
  let m : ℤ := radialSquareSum (inflate n)
  let x : ℝ := Real.pi * (1 - 2 * alpha) ^ 2 * (4 - ‖internal n‖ ^ 2) / 2
  have hp : physical n = position v - position w := by
    simp [n, position]
  have hj : (1 + 2 * alpha) ^ 2 * ‖physical n‖ ^ 2 +
      (1 - 2 * alpha) ^ 2 * ‖internal n‖ ^ 2 = 2 * (m : ℝ) :=
    radial_inflated_norm_identity n
  have hx : |x| ≤ 3 * Real.pi / 8 :=
    radial_phase_residual_bound (sq_nonneg _) (radial_internal_difference_sq_lt_eight v w)
  have hc := radial_cos_residual_lower hx
  have hphase : Real.pi * (1 + 2 * alpha) ^ 2 * ‖physical n‖ ^ 2 / 2 +
      2 * Real.pi * (1 - 2 * alpha) ^ 2 = x + (m : ℝ) * Real.pi := by
    dsimp [x]
    have hh := congrArg (fun y : ℝ => Real.pi * y / 2) hj
    dsimp at hh
    linear_combination hh
  have hm : m % 2 = radialLiftSum n % 2 := radialInflatedSquareSum_mod_two n
  have he : radialParity n = radialParity v.val * radialParity w.val :=
    radialParity_sub v.val w.val
  rw [← he, ← hp]
  unfold radialDecoder
  rw [hphase]
  by_cases h : radialLiftSum n % 2 = 0
  · have hm0 : m = 2 * (m / 2) := by omega
    have harg : x + (m : ℝ) * Real.pi = x + (↑(m / 2) : ℝ) * (2 * Real.pi) := by
      have hh := congrArg (fun z : ℤ => (z : ℝ)) hm0
      push_cast at hh
      linear_combination Real.pi * hh
    rw [harg, Real.cos_add_int_mul_two_pi, radialSaturation_of_one_le (by linarith [hc])]
    simp [radialParity, h]
  · have hm1 : m = 2 * (m / 2) + 1 := by omega
    have harg : x + (m : ℝ) * Real.pi =
        (x + Real.pi) + (↑(m / 2) : ℝ) * (2 * Real.pi) := by
      have hh := congrArg (fun z : ℤ => (z : ℝ)) hm1
      push_cast at hh
      linear_combination Real.pi * hh
    rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_add_pi,
      radialSaturation_of_le_neg_one (by linarith [hc])]
    simp [radialParity, h]

end
end SpectralGeometry.AmmannBeenker
