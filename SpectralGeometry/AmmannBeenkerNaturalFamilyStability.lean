module

public import SpectralGeometry.AmmannBeenkerNaturalFamilyProjection
public import SpectralGeometry.AmmannBeenkerNaturalBoundedEvolution

public section

/-!
# Gap-independent constant-Hamiltonian stability for a finite family

A commuting bounded projection transports the full real/imaginary
Schroedinger equations. Conservation of the complementary squared
weight then gives exact ideal confinement. The existing quadratic
trajectory error estimate and the nearest-subspace identity give
the leakage and retention bounds for the constructed evolution.
-/

namespace SpectralGeometry.AmmannBeenker

noncomputable section

/-- Any commuting bounded map transports the actual full-space ODE. -/
theorem naturalFullSolvesAt_map_commuting
    (K T : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (hc : ∀ x, T (K x) = K (T x))
    (r i : ℝ → TileHilbert Vertex) (t : ℝ)
    (h : naturalFullSolvesAt K r i t) :
    naturalFullSolvesAt K (fun s => T (r s)) (fun s => T (i s)) t := by
  unfold naturalFullSolvesAt at h ⊢
  constructor
  · have hd := T.hasFDerivAt.comp_hasDerivAt t h.1
    rw [hc (i t)] at hd
    exact hd
  · have hd := T.hasFDerivAt.comp_hasDerivAt t h.2
    rw [map_neg, hc (r t)] at hd
    exact hd

/-- An ideal solution starting in the selected subspace stays there.
This uses conservation of the complementary weight, not an assumed
propagator commutation identity. -/
theorem naturalTrajectory_projection_fixed
    (proj K : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (hs : ∀ x y, inner ℝ (K x) y = inner ℝ x (K y))
    (hc : ∀ x, proj (K x) = K (proj x))
    (r i : ℝ → TileHilbert Vertex)
    (h : ∀ s, naturalFullSolvesAt K r i s)
    (hr : proj (r 0) = r 0) (hi : proj (i 0) = i 0)
    (t : ℝ) (ht : 0 ≤ t) :
    proj (r t) = r t ∧ proj (i t) = i t := by
  let q := naturalProjectionComplement proj
  have hq : ∀ s, naturalFullSolvesAt K (fun u => q (r u)) (fun u => q (i u)) s :=
    fun s => naturalFullSolvesAt_map_commuting K q
      (naturalProjectionComplement_commute proj K hc) r i s (h s)
  have hR : q (r 0) = 0 := by
    change naturalProjectionComplement proj (r 0) = 0
    rw [naturalProjectionComplement_apply, hr, sub_self]
  have hI : q (i 0) = 0 := by
    change naturalProjectionComplement proj (i 0) = 0
    rw [naturalProjectionComplement_apply, hi, sub_self]
  have hw := naturalTrajectoryWeight_constant K hs
    (fun s => q (r s)) (fun s => q (i s)) hq t ht
  change ‖q (r t)‖ ^ 2 + ‖q (i t)‖ ^ 2 =
    ‖q (r 0)‖ ^ 2 + ‖q (i 0)‖ ^ 2 at hw
  rw [hR, hI, norm_zero] at hw
  have hnR : ‖q (r t)‖ = 0 := by
    nlinarith [sq_nonneg ‖q (i t)‖]
  have hnI : ‖q (i t)‖ = 0 := by
    nlinarith [sq_nonneg ‖q (r t)‖]
  have hzR : r t - proj (r t) = 0 := by
    exact norm_eq_zero.mp hnR
  have hzI : i t - proj (i t) = 0 := by
    exact norm_eq_zero.mp hnI
  exact ⟨(sub_eq_zero.mp hzR).symm, (sub_eq_zero.mp hzI).symm⟩

theorem naturalBoundedEvolution_projection_fixed
    (proj K : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (hs : ∀ x y, inner ℝ (K x) y = inner ℝ x (K y))
    (hc : ∀ x, proj (K x) = K (proj x))
    (x : TileHilbert Vertex × TileHilbert Vertex)
    (hr : proj x.1 = x.1) (hi : proj x.2 = x.2)
    (t : ℝ) (ht : 0 ≤ t) :
    proj (naturalBoundedEvolution K x t).1 = (naturalBoundedEvolution K x t).1 ∧
      proj (naturalBoundedEvolution K x t).2 = (naturalBoundedEvolution K x t).2 := by
  apply naturalTrajectory_projection_fixed proj K hs hc
    (fun s => (naturalBoundedEvolution K x s).1)
    (fun s => (naturalBoundedEvolution K x s).2)
    (naturalBoundedEvolution_solvesAt K x) _ _ t ht
  · rw [naturalBoundedEvolution_initial]
    exact hr
  · rw [naturalBoundedEvolution_initial]
    exact hi

@[expose] def naturalProjectionLeakageWeight
    (proj : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (z : TileHilbert Vertex × TileHilbert Vertex) : ℝ :=
  ‖naturalProjectionComplement proj z.1‖ ^ 2 +
    ‖naturalProjectionComplement proj z.2‖ ^ 2

/-- The actual constructed evolution under K+P satisfies the quadratic
leakage and retention estimates for any normalized initial state in
the image of an orthogonal projection commuting with K. -/
theorem naturalBoundedProjection_leakage_and_retention
    (proj K P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (hs : ∀ x y, inner ℝ (proj x) y = inner ℝ x (proj y))
    (hproj : ∀ x, proj (proj x) = proj x)
    (hK : ∀ x y, inner ℝ (K x) y = inner ℝ x (K y))
    (hP : ∀ x y, inner ℝ (P x) y = inner ℝ x (P y))
    (hc : ∀ x, proj (K x) = K (proj x))
    (x : TileHilbert Vertex × TileHilbert Vertex)
    (hr : proj x.1 = x.1) (hi : proj x.2 = x.2)
    (hn : ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 = 1)
    (t : ℝ) (ht : 0 ≤ t) :
    let z := naturalBoundedEvolution (K + P) x t
    naturalProjectionLeakageWeight proj z ≤ ‖P‖ ^ 2 * t ^ 2 ∧
      1 - ‖P‖ ^ 2 * t ^ 2 ≤ ‖proj z.1‖ ^ 2 + ‖proj z.2‖ ^ 2 := by
  let r := fun s => (naturalBoundedEvolution K x s).1
  let i := fun s => (naturalBoundedEvolution K x s).2
  let u := fun s => (naturalBoundedEvolution (K + P) x s).1
  let j := fun s => (naturalBoundedEvolution (K + P) x s).2
  have h0 : naturalTrajectoryWeight r i 0 = 1 := by
    simpa only [naturalTrajectoryWeight, r, i, naturalBoundedEvolution_initial] using hn
  have hR : u 0 = r 0 := by
    simp only [u, r, naturalBoundedEvolution_initial]
  have hI : j 0 = i 0 := by
    simp only [j, i, naturalBoundedEvolution_initial]
  have he := naturalTrajectory_error_quadratic_le K P hK hP r i u j
    (naturalBoundedEvolution_solvesAt K x)
    (naturalBoundedEvolution_solvesAt (K + P) x) h0 hR hI t ht
  obtain ⟨hfR, hfI⟩ := naturalBoundedEvolution_projection_fixed proj K hK hc x hr hi t ht
  have hnearR := naturalProjectionComplement_nearest_sq proj hs hproj
    (u t) (r t) hfR
  have hnearI := naturalProjectionComplement_nearest_sq proj hs hproj
    (j t) (i t) hfI
  have hleak : ‖naturalProjectionComplement proj (u t)‖ ^ 2 +
      ‖naturalProjectionComplement proj (j t)‖ ^ 2 ≤ ‖P‖ ^ 2 * t ^ 2 := by
    linarith [sq_nonneg ‖proj (u t) - r t‖, sq_nonneg ‖proj (j t) - i t‖]
  have hsym : ∀ a b, inner ℝ ((K + P) a) b = inner ℝ a ((K + P) b) := by
    intro a b
    simp only [ContinuousLinearMap.add_apply, inner_add_left, inner_add_right, hK a b, hP a b]
  have hw : ‖u t‖ ^ 2 + ‖j t‖ ^ 2 = 1 :=
    (naturalBoundedEvolution_weight (K + P) hsym x t ht).trans hn
  have hbR := naturalProjectionComplement_budget proj hs hproj (u t)
  have hbI := naturalProjectionComplement_budget proj hs hproj (j t)
  change (‖naturalProjectionComplement proj (u t)‖ ^ 2 +
      ‖naturalProjectionComplement proj (j t)‖ ^ 2 ≤ ‖P‖ ^ 2 * t ^ 2) ∧
      1 - ‖P‖ ^ 2 * t ^ 2 ≤ ‖proj (u t)‖ ^ 2 + ‖proj (j t)‖ ^ 2
  exact ⟨hleak, by linarith⟩

/-- Arbitrary normalized states of the selected finite direct sum,
not just weighted dark-state preparations. -/
theorem naturalBoundedFamily_leakage_and_retention (S : Finset Vertex)
    (hrec : ∀ v ∈ S, ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
        n + v.val ≠ m + w.val)
    (K P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (hK : ∀ x y, inner ℝ (K x) y = inner ℝ x (K y))
    (hP : ∀ x y, inner ℝ (P x) y = inner ℝ x (P y))
    (hc : ∀ x, naturalFamilyProjection S (K x) = K (naturalFamilyProjection S x))
    (x : TileHilbert Vertex × TileHilbert Vertex)
    (hr : naturalFamilyProjection S x.1 = x.1)
    (hi : naturalFamilyProjection S x.2 = x.2)
    (hn : ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 = 1)
    (t : ℝ) (ht : 0 ≤ t) :
    let z := naturalBoundedEvolution (K + P) x t
    naturalProjectionLeakageWeight (naturalFamilyProjection S) z ≤ ‖P‖ ^ 2 * t ^ 2 ∧
      1 - ‖P‖ ^ 2 * t ^ 2 ≤
        ‖naturalFamilyProjection S z.1‖ ^ 2 + ‖naturalFamilyProjection S z.2‖ ^ 2 :=
  naturalBoundedProjection_leakage_and_retention (naturalFamilyProjection S) K P
    (naturalFamilyProjection_symmetric S) (naturalFamilyProjection_idempotent S hrec hd)
    hK hP hc x hr hi hn t ht

end
end SpectralGeometry.AmmannBeenker
