module

public import SpectralGeometry.AmmannBeenkerNaturalLeakageCoupling
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

public section

/-!
# Sharp gap-free leakage: regularized scalar comparison

The scalar comparison is independent of the graph. Regularization
avoids differentiating the unregularized angle at leakage zero or one.
-/

namespace SpectralGeometry.AmmannBeenker

noncomputable section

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

end
end SpectralGeometry.AmmannBeenker
