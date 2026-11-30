module

public import SpectralGeometry.AmmannBeenkerNaturalRingNeighborhood

public section

/-!
# Bounded signed edge perturbations on the actual infinite graph

Each matching color has a site-dependent multiplier, with zero weight
at a missing partner. The construction permits arbitrary uniformly
bounded signed weights, without summability over edges. Symmetry is
deduced from equality of the weights at the two ends of each edge.
The hopping and weighted difference operators are kept distinct.
-/

namespace SpectralGeometry.AmmannBeenker

noncomputable section

open scoped Classical

theorem naturalOnsiteMultiplier_norm_le (p : Vertex → ℝ)
    (M : ℝ) (hM : 0 < M) (hp : ∀ w, ‖p w‖ ≤ M) :
    ‖naturalOnsiteMultiplier p M hM hp‖ ≤ M := by
  apply ContinuousLinearMap.opNorm_le_bound _ hM.le
  intro x
  calc
    ‖naturalOnsiteMultiplier p M hM hp x‖ ≤ ‖M • x‖ := by
      apply lp.norm_mono (by norm_num : (2 : ENNReal) ≠ 0)
      intro w
      rw [naturalOnsiteMultiplier_apply]
      change ‖p w * x w‖ ≤ ‖M * x w‖
      rw [norm_mul, norm_mul, Real.norm_of_nonneg hM.le]
      exact mul_le_mul_of_nonneg_right (hp w) (norm_nonneg _)
    _ = M * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg hM.le]

/-- A signed weight on an actual edge, and zero on a missing partner. -/
@[expose] def naturalEdgeColorWeight (q : Vertex → Vertex → ℝ)
    (c : Color) (v : Vertex) : ℝ :=
  if mate c v = v then 0 else q v (mate c v)

theorem naturalEdgeColorWeight_bound (q : Vertex → Vertex → ℝ)
    (M : ℝ) (hM : 0 < M)
    (hq : ∀ v w, Adjacent v w → ‖q v w‖ ≤ M)
    (c : Color) (v : Vertex) :
    ‖naturalEdgeColorWeight q c v‖ ≤ M := by
  unfold naturalEdgeColorWeight
  split_ifs with h
  · simpa using hM.le
  · exact hq _ _ (mate_adjacent h)

theorem naturalEdgeColorWeight_mate (q : Vertex → Vertex → ℝ)
    (hq : ∀ v w, Adjacent v w → q v w = q w v)
    (c : Color) (v : Vertex) :
    naturalEdgeColorWeight q c (mate c v) = naturalEdgeColorWeight q c v := by
  by_cases he : mate c v = v
  · rw [he]
  · have hn : v ≠ mate c v := Ne.symm he
    simp only [naturalEdgeColorWeight, mate_involutive c v, if_neg he, if_neg hn]
    exact (hq _ _ (mate_adjacent he)).symm

/-- Summing a color-dependent edge coefficient over the eight matchings
is exactly a sum over the actual, distinct neighbors. -/
theorem naturalWeightedColor_sum_neighbors
    (q : Vertex → Vertex → ℝ) (f : Vertex → ℝ) (v : Vertex) :
    (∑ c : Color, naturalEdgeColorWeight q c v * f (mate c v)) =
      ∑ w ∈ neighbors v, q v w * f w := by
  classical
  let T : Finset Color := Finset.univ.filter (fun c => mate c v ≠ v)
  have hi : T.image (fun c => mate c v) = neighbors v := by
    ext w
    simp only [T, neighbors, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_erase]
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact ⟨hc, c, rfl⟩
    · rintro ⟨hw, c, rfl⟩
      exact ⟨c, hw, rfl⟩
  have hs : (∑ c : Color, naturalEdgeColorWeight q c v * f (mate c v)) =
      ∑ c ∈ T, q v (mate c v) * f (mate c v) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro c _
    by_cases h : mate c v = v <;> simp [naturalEdgeColorWeight, h]
  rw [hs, ← hi, Finset.sum_image]
  intro c hc d _ h
  exact mate_color_unique (Finset.mem_filter.mp hc).2 h

@[expose] def naturalWeightedColorAdjacency (q : Vertex → Vertex → ℝ)
    (M : ℝ) (hM : 0 < M)
    (hq : ∀ v w, Adjacent v w → ‖q v w‖ ≤ M) (c : Color) :
    TileHilbert Vertex →L[ℝ] TileHilbert Vertex :=
  (naturalOnsiteMultiplier (naturalEdgeColorWeight q c) M hM
    (naturalEdgeColorWeight_bound q M hM hq c)).comp
      (infiniteTileReindex (matching c)).toContinuousLinearMap

@[expose] def naturalWeightedColorLaplacian (q : Vertex → Vertex → ℝ)
    (M : ℝ) (hM : 0 < M)
    (hq : ∀ v w, Adjacent v w → ‖q v w‖ ≤ M) (c : Color) :
    TileHilbert Vertex →L[ℝ] TileHilbert Vertex :=
  (naturalOnsiteMultiplier (naturalEdgeColorWeight q c) M hM
    (naturalEdgeColorWeight_bound q M hM hq c)).comp
      (infiniteMatchingLaplacian (matching c))

theorem naturalWeightedColorAdjacency_apply (q : Vertex → Vertex → ℝ)
    (M : ℝ) (hM : 0 < M)
    (hq : ∀ v w, Adjacent v w → ‖q v w‖ ≤ M) (c : Color)
    (x : TileHilbert Vertex) (v : Vertex) :
    naturalWeightedColorAdjacency q M hM hq c x v =
      naturalEdgeColorWeight q c v * x (mate c v) := by
  simp only [naturalWeightedColorAdjacency, ContinuousLinearMap.comp_apply,
    naturalOnsiteMultiplier_apply]
  rfl

theorem naturalWeightedColorLaplacian_apply (q : Vertex → Vertex → ℝ)
    (M : ℝ) (hM : 0 < M)
    (hq : ∀ v w, Adjacent v w → ‖q v w‖ ≤ M) (c : Color)
    (x : TileHilbert Vertex) (v : Vertex) :
    naturalWeightedColorLaplacian q M hM hq c x v =
      naturalEdgeColorWeight q c v * (x v - x (mate c v)) := by
  simp only [naturalWeightedColorLaplacian, ContinuousLinearMap.comp_apply,
    naturalOnsiteMultiplier_apply, infiniteMatchingLaplacian_apply]
  rfl

/-- Bounded signed adjacency hopping on the whole Hilbert space. -/
@[expose] def naturalWeightedAdjacency (q : Vertex → Vertex → ℝ)
    (M : ℝ) (hM : 0 < M)
    (hq : ∀ v w, Adjacent v w → ‖q v w‖ ≤ M) :
    TileHilbert Vertex →L[ℝ] TileHilbert Vertex :=
  ∑ c : Color, naturalWeightedColorAdjacency q M hM hq c

/-- Bounded signed weighted Laplacian on the whole Hilbert space. -/
@[expose] def naturalWeightedLaplacian (q : Vertex → Vertex → ℝ)
    (M : ℝ) (hM : 0 < M)
    (hq : ∀ v w, Adjacent v w → ‖q v w‖ ≤ M) :
    TileHilbert Vertex →L[ℝ] TileHilbert Vertex :=
  ∑ c : Color, naturalWeightedColorLaplacian q M hM hq c

theorem naturalWeightedAdjacency_apply (q : Vertex → Vertex → ℝ)
    (M : ℝ) (hM : 0 < M)
    (hq : ∀ v w, Adjacent v w → ‖q v w‖ ≤ M)
    (x : TileHilbert Vertex) (v : Vertex) :
    naturalWeightedAdjacency q M hM hq x v =
      ∑ w ∈ neighbors v, q v w * x w := by
  simp only [naturalWeightedAdjacency, ContinuousLinearMap.sum_apply,
    lp.coeFn_sum, Finset.sum_apply, naturalWeightedColorAdjacency_apply]
  exact naturalWeightedColor_sum_neighbors q (fun w => x w) v

theorem naturalWeightedLaplacian_apply (q : Vertex → Vertex → ℝ)
    (M : ℝ) (hM : 0 < M)
    (hq : ∀ v w, Adjacent v w → ‖q v w‖ ≤ M)
    (x : TileHilbert Vertex) (v : Vertex) :
    naturalWeightedLaplacian q M hM hq x v =
      ∑ w ∈ neighbors v, q v w * (x v - x w) := by
  simp only [naturalWeightedLaplacian, ContinuousLinearMap.sum_apply,
    lp.coeFn_sum, Finset.sum_apply, naturalWeightedColorLaplacian_apply]
  exact naturalWeightedColor_sum_neighbors q (fun w => x v - x w) v

theorem naturalWeightedColorAdjacency_norm_le (q : Vertex → Vertex → ℝ)
    (M : ℝ) (hM : 0 < M)
    (hq : ∀ v w, Adjacent v w → ‖q v w‖ ≤ M) (c : Color) :
    ‖naturalWeightedColorAdjacency q M hM hq c‖ ≤ M := by
  let D := naturalOnsiteMultiplier (naturalEdgeColorWeight q c) M hM
    (naturalEdgeColorWeight_bound q M hM hq c)
  have hD : ‖D‖ ≤ M := naturalOnsiteMultiplier_norm_le _ _ _ _
  apply ContinuousLinearMap.opNorm_le_bound _ hM.le
  intro x
  change ‖D (infiniteTileReindex (matching c) x)‖ ≤ M * ‖x‖
  calc
    _ ≤ ‖D‖ * ‖infiniteTileReindex (matching c) x‖ := D.le_opNorm _
    _ ≤ M * ‖infiniteTileReindex (matching c) x‖ :=
      mul_le_mul_of_nonneg_right hD (norm_nonneg _)
    _ = _ := by rw [infiniteTileReindex_norm]

theorem naturalWeightedColorLaplacian_norm_le (q : Vertex → Vertex → ℝ)
    (M : ℝ) (hM : 0 < M)
    (hq : ∀ v w, Adjacent v w → ‖q v w‖ ≤ M) (c : Color) :
    ‖naturalWeightedColorLaplacian q M hM hq c‖ ≤ 2 * M := by
  let D := naturalOnsiteMultiplier (naturalEdgeColorWeight q c) M hM
    (naturalEdgeColorWeight_bound q M hM hq c)
  let L := infiniteMatchingLaplacian (matching c)
  have hD : ‖D‖ ≤ M := naturalOnsiteMultiplier_norm_le _ _ _ _
  have hL : ‖L‖ ≤ 2 := infiniteMatchingLaplacian_norm_le_two _
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  change ‖D (L x)‖ ≤ 2 * M * ‖x‖
  calc
    _ ≤ ‖D‖ * ‖L x‖ := D.le_opNorm _
    _ ≤ M * ‖L x‖ := mul_le_mul_of_nonneg_right hD (norm_nonneg _)
    _ ≤ M * (‖L‖ * ‖x‖) := mul_le_mul_of_nonneg_left (L.le_opNorm x) hM.le
    _ ≤ M * (2 * ‖x‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL (norm_nonneg _)) hM.le
    _ = _ := by ring

theorem naturalWeightedAdjacency_norm_le (q : Vertex → Vertex → ℝ)
    (M : ℝ) (hM : 0 < M)
    (hq : ∀ v w, Adjacent v w → ‖q v w‖ ≤ M) :
    ‖naturalWeightedAdjacency q M hM hq‖ ≤ 8 * M := by
  unfold naturalWeightedAdjacency
  calc
    _ ≤ ∑ c : Color, ‖naturalWeightedColorAdjacency q M hM hq c‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Color, M :=
      Finset.sum_le_sum (fun c _ => naturalWeightedColorAdjacency_norm_le q M hM hq c)
    _ = _ := by simp [Color, Finset.sum_const, nsmul_eq_mul]

theorem naturalWeightedLaplacian_norm_le (q : Vertex → Vertex → ℝ)
    (M : ℝ) (hM : 0 < M)
    (hq : ∀ v w, Adjacent v w → ‖q v w‖ ≤ M) :
    ‖naturalWeightedLaplacian q M hM hq‖ ≤ 16 * M := by
  unfold naturalWeightedLaplacian
  calc
    _ ≤ ∑ c : Color, ‖naturalWeightedColorLaplacian q M hM hq c‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Color, (2 * M) :=
      Finset.sum_le_sum (fun c _ => naturalWeightedColorLaplacian_norm_le q M hM hq c)
    _ = _ := by simp [Color, Finset.sum_const, nsmul_eq_mul]; ring

theorem naturalWeightedColorAdjacency_symmetric (q : Vertex → Vertex → ℝ)
    (M : ℝ) (hM : 0 < M)
    (hq : ∀ v w, Adjacent v w → ‖q v w‖ ≤ M)
    (hs : ∀ v w, Adjacent v w → q v w = q w v)
    (c : Color) (x y : TileHilbert Vertex) :
    inner ℝ (naturalWeightedColorAdjacency q M hM hq c x) y =
      inner ℝ x (naturalWeightedColorAdjacency q M hM hq c y) := by
  simp only [lp.inner_eq_tsum, naturalWeightedColorAdjacency_apply]
  calc
    (∑' v : Vertex, inner ℝ (naturalEdgeColorWeight q c v * x (mate c v)) (y v)) =
        ∑' v : Vertex, inner ℝ
          (naturalEdgeColorWeight q c (mate c v) * x (mate c (mate c v))) (y (mate c v)) := by
      exact ((matching c).tsum_eq (fun v =>
        inner ℝ (naturalEdgeColorWeight q c v * x (mate c v)) (y v))).symm
    _ = _ := by
      apply tsum_congr
      intro v
      rw [naturalEdgeColorWeight_mate q hs c v, mate_involutive c v]
      simp only [RCLike.inner_apply, conj_trivial]
      ring

theorem naturalWeightedColorLaplacian_eq_sub (q : Vertex → Vertex → ℝ)
    (M : ℝ) (hM : 0 < M)
    (hq : ∀ v w, Adjacent v w → ‖q v w‖ ≤ M) (c : Color)
    (x : TileHilbert Vertex) :
    naturalWeightedColorLaplacian q M hM hq c x =
      naturalOnsiteMultiplier (naturalEdgeColorWeight q c) M hM
        (naturalEdgeColorWeight_bound q M hM hq c) x -
      naturalWeightedColorAdjacency q M hM hq c x := by
  apply lp.ext
  funext v
  simp only [lp.coeFn_sub, Pi.sub_apply, naturalWeightedColorLaplacian_apply,
    naturalOnsiteMultiplier_apply, naturalWeightedColorAdjacency_apply]
  ring

theorem naturalWeightedColorLaplacian_symmetric (q : Vertex → Vertex → ℝ)
    (M : ℝ) (hM : 0 < M)
    (hq : ∀ v w, Adjacent v w → ‖q v w‖ ≤ M)
    (hs : ∀ v w, Adjacent v w → q v w = q w v)
    (c : Color) (x y : TileHilbert Vertex) :
    inner ℝ (naturalWeightedColorLaplacian q M hM hq c x) y =
      inner ℝ x (naturalWeightedColorLaplacian q M hM hq c y) := by
  rw [naturalWeightedColorLaplacian_eq_sub, naturalWeightedColorLaplacian_eq_sub,
    inner_sub_left, inner_sub_right, naturalOnsiteMultiplier_symmetric,
    naturalWeightedColorAdjacency_symmetric q M hM hq hs]

theorem naturalWeightedAdjacency_symmetric (q : Vertex → Vertex → ℝ)
    (M : ℝ) (hM : 0 < M)
    (hq : ∀ v w, Adjacent v w → ‖q v w‖ ≤ M)
    (hs : ∀ v w, Adjacent v w → q v w = q w v)
    (x y : TileHilbert Vertex) :
    inner ℝ (naturalWeightedAdjacency q M hM hq x) y =
      inner ℝ x (naturalWeightedAdjacency q M hM hq y) := by
  simp only [naturalWeightedAdjacency, ContinuousLinearMap.sum_apply, sum_inner, inner_sum]
  apply Finset.sum_congr rfl
  intro c _
  exact naturalWeightedColorAdjacency_symmetric q M hM hq hs c x y

theorem naturalWeightedLaplacian_symmetric (q : Vertex → Vertex → ℝ)
    (M : ℝ) (hM : 0 < M)
    (hq : ∀ v w, Adjacent v w → ‖q v w‖ ≤ M)
    (hs : ∀ v w, Adjacent v w → q v w = q w v)
    (x y : TileHilbert Vertex) :
    inner ℝ (naturalWeightedLaplacian q M hM hq x) y =
      inner ℝ x (naturalWeightedLaplacian q M hM hq y) := by
  simp only [naturalWeightedLaplacian, ContinuousLinearMap.sum_apply, sum_inner, inner_sum]
  apply Finset.sum_congr rfl
  intro c _
  exact naturalWeightedColorLaplacian_symmetric q M hM hq hs c x y

/-- Either model depends on the incident weights of the support alone,
even for a nondecaying perturbation on the infinite graph. -/
theorem naturalWeightedAdjacency_agree_on_supported
    (q q' : Vertex → Vertex → ℝ) (M M' : ℝ) (hM : 0 < M) (hM' : 0 < M')
    (hq : ∀ v w, Adjacent v w → ‖q v w‖ ≤ M)
    (hq' : ∀ v w, Adjacent v w → ‖q' v w‖ ≤ M')
    (x : TileHilbert Vertex)
    (he : ∀ v w, Adjacent v w → x w ≠ 0 → q v w = q' v w) :
    naturalWeightedAdjacency q M hM hq x = naturalWeightedAdjacency q' M' hM' hq' x := by
  apply lp.ext
  funext v
  rw [naturalWeightedAdjacency_apply, naturalWeightedAdjacency_apply]
  apply Finset.sum_congr rfl
  intro w hw
  by_cases hz : x w = 0
  · rw [hz, mul_zero, mul_zero]
  · rw [he v w ((mem_neighbors_iff _ _).mp hw) hz]

theorem naturalWeightedLaplacian_agree_on_supported
    (q q' : Vertex → Vertex → ℝ) (M M' : ℝ) (hM : 0 < M) (hM' : 0 < M')
    (hq : ∀ v w, Adjacent v w → ‖q v w‖ ≤ M)
    (hq' : ∀ v w, Adjacent v w → ‖q' v w‖ ≤ M')
    (x : TileHilbert Vertex)
    (he : ∀ v w, Adjacent v w → (x v ≠ 0 ∨ x w ≠ 0) → q v w = q' v w) :
    naturalWeightedLaplacian q M hM hq x = naturalWeightedLaplacian q' M' hM' hq' x := by
  apply lp.ext
  funext v
  rw [naturalWeightedLaplacian_apply, naturalWeightedLaplacian_apply]
  apply Finset.sum_congr rfl
  intro w hw
  by_cases hv : x v = 0
  · by_cases hwz : x w = 0
    · rw [hv, hwz, sub_self, mul_zero, mul_zero]
    · rw [he v w ((mem_neighbors_iff _ _).mp hw) (Or.inr hwz)]
  · rw [he v w ((mem_neighbors_iff _ _).mp hw) (Or.inl hv)]

end
end SpectralGeometry.AmmannBeenker
