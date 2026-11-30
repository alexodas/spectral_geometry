module

public import SpectralGeometry.AmmannBeenkerExplicitRecurrenceRadius
public import SpectralGeometry.AmmannBeenkerNaturalProtectedCellCount

public section

/-!
# Quantitative packing of exactly protected recurrent cells

Sample a square grid of physical target points and use the certified
uniform radius 68. The grid spacing exceeds twice the recurrence
radius plus the diameter of the complete candidate neighborhood.
Counting only defects in the containing disk then gives a lower bound
on the number of protected cells in that disk.
-/

namespace SpectralGeometry.AmmannBeenker

noncomputable section

open scoped Classical

private theorem neighborhood_physical_bound (F : Finset Lattice) (r : ℝ)
    (hF : ∀ n ∈ F, ‖physical n‖ ≤ r) (n : Lattice)
    (hn : n ∈ patchNeighborhoodLifts F) : ‖physical n‖ ≤ r + 1 := by
  classical
  unfold patchNeighborhoodLifts at hn
  rcases Finset.mem_union.mp hn with hn | hn
  · linarith [hF n hn]
  · obtain ⟨m, hm, hn⟩ := Finset.mem_biUnion.mp hn
    rcases Finset.mem_union.mp hn with hn | hn
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hn
      rw [physical_add]
      linarith [norm_add_le (physical m) (physical (basis i)),
        hF m hm, physical_basis_norm i]
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hn
      rw [physical_sub]
      linarith [norm_sub_le (physical m) (physical (basis i)),
        hF m hm, physical_basis_norm i]

set_option maxRecDepth 4096 in
theorem centralRecurrenceLifts_physical_bound (n : Lattice)
    (hn : n ∈ centralRecurrenceLifts) : ‖physical n‖ ≤ 4 := by
  have hinner (m : Lattice) (hm : m ∈ patchNeighborhoodLifts centralLifts) :
      ‖physical m‖ ≤ 3 := by
    have h := neighborhood_physical_bound centralLifts 2
      (fun u hu => centralLifts_radius hu) m hm
    linarith
  have h := neighborhood_physical_bound (patchNeighborhoodLifts centralLifts) 3
    hinner n hn
  linarith

/-- A deliberately conservative radius that contains the whole
candidate neighborhood of each cell selected by the square grid. -/
@[expose] def naturalProtectedPackingRadius (D : ℝ) (k : ℕ) : ℝ :=
  145 + 2 * (145 + D) * k

private def packingGrid (D : ℝ) {k : ℕ} (i : Fin k × Fin k) : ℂ :=
  ⟨73 + (145 + D) * (i.1.val : ℝ), (145 + D) * (i.2.val : ℝ)⟩

private theorem index_gap {k : ℕ} (a b : Fin k) (hab : a ≠ b)
    (L : ℝ) (hL : 0 ≤ L) :
    L ≤ |L * (a.val : ℝ) - L * (b.val : ℝ)| := by
  have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
  have hgap : (1 : ℝ) ≤ |(a.val : ℝ) - (b.val : ℝ)| := by
    rcases lt_or_gt_of_ne hne with h | h
    · have h' : (a.val : ℝ) + 1 ≤ (b.val : ℝ) := by
        exact_mod_cast (show a.val + 1 ≤ b.val by omega)
      rw [abs_of_nonpos (by linarith : (a.val : ℝ) - (b.val : ℝ) ≤ 0)]
      linarith
    · have h' : (b.val : ℝ) + 1 ≤ (a.val : ℝ) := by
        exact_mod_cast (show b.val + 1 ≤ a.val by omega)
      rw [abs_of_nonneg (by linarith : 0 ≤ (a.val : ℝ) - (b.val : ℝ))]
      linarith
  rw [← mul_sub, abs_mul, abs_of_nonneg hL]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hgap hL

private theorem packingGrid_separated (D : ℝ) (hD : 0 ≤ D)
    {k : ℕ} (i j : Fin k × Fin k) (hne : i ≠ j) :
    145 + D ≤ dist (packingGrid D i) (packingGrid D j) := by
  by_cases h : i.1 = j.1
  · have h' : i.2 ≠ j.2 := fun e => hne (Prod.ext h e)
    have hb := index_gap i.2 j.2 h' (145 + D) (by linarith)
    rw [dist_eq_norm]
    apply hb.trans
    simpa only [packingGrid, Complex.sub_im] using
      Complex.abs_im_le_norm (packingGrid D i - packingGrid D j)
  · have hb := index_gap i.1 j.1 h (145 + D) (by linarith)
    have he : (packingGrid D i - packingGrid D j).re =
        (145 + D) * (i.1.val : ℝ) - (145 + D) * (j.1.val : ℝ) := by
      simp only [packingGrid, Complex.sub_re]
      ring
    rw [dist_eq_norm]
    have hnorm := Complex.abs_re_le_norm (packingGrid D i - packingGrid D j)
    rw [he] at hnorm
    exact hb.trans hnorm

private theorem packingGrid_norm_lower (D : ℝ) (hD : 0 ≤ D)
    {k : ℕ} (i : Fin k × Fin k) : 73 ≤ ‖packingGrid D i‖ := by
  have hx : 0 ≤ (145 + D) * (i.1.val : ℝ) :=
    mul_nonneg (by linarith) (Nat.cast_nonneg _)
  have hr : (packingGrid D i).re = 73 + (145 + D) * (i.1.val : ℝ) := rfl
  have h := Complex.abs_re_le_norm (packingGrid D i)
  rw [hr, abs_of_nonneg (by linarith)] at h
  linarith

private theorem packingGrid_norm_upper (D : ℝ) (hD : 0 ≤ D)
    {k : ℕ} (i : Fin k × Fin k) :
    ‖packingGrid D i‖ ≤ 73 + 2 * (145 + D) * (k : ℝ) := by
  let x : ℝ := 73 + (145 + D) * (i.1.val : ℝ)
  let y : ℝ := (145 + D) * (i.2.val : ℝ)
  have hL : 0 ≤ 145 + D := by linarith
  have hx : 0 ≤ x := by
    dsimp [x]
    linarith [mul_nonneg hL (Nat.cast_nonneg i.1.val)]
  have hy : 0 ≤ y := mul_nonneg hL (Nat.cast_nonneg _)
  have h1 : (i.1.val : ℝ) ≤ k := by exact_mod_cast i.1.isLt.le
  have h2 : (i.2.val : ℝ) ≤ k := by exact_mod_cast i.2.isLt.le
  have hx' : x ≤ 73 + (145 + D) * (k : ℝ) := by
    dsimp [x]
    linarith [mul_le_mul_of_nonneg_left h1 hL]
  have hy' : y ≤ (145 + D) * (k : ℝ) := mul_le_mul_of_nonneg_left h2 hL
  have hs : ‖packingGrid D i‖ ^ 2 = x ^ 2 + y ^ 2 := by
    simp only [packingGrid, Complex.sq_norm, Complex.normSq_apply]
    dsimp [x, y]
    ring
  have hn : ‖packingGrid D i‖ ≤ x + y := by
    apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg hx hy)).mp
    rw [hs]
    nlinarith [mul_nonneg hx hy]
  linarith

set_option maxRecDepth 4096 in
/-- Select exactly k squared remote recurring cells. Their complete
candidate neighborhoods lie in the stated closed disk and are
pairwise disjoint, with center separation greater than D. -/
theorem natural_recurrent_packing_square (D : ℝ) (hD : 0 ≤ D) (k : ℕ) :
    ∃ S : Finset Vertex, S.card = k * k ∧
      (∀ v ∈ S, 4 < ‖position v‖ ∧
        (∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n) ∧
        (∀ n ∈ centralRecurrenceLifts,
          ‖physical (n + v.val)‖ ≤ naturalProtectedPackingRadius D k)) ∧
      (∀ v ∈ S, ∀ w ∈ S, v ≠ w →
        D < dist (position v) (position w) ∧
        ∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
          n + v.val ≠ m + w.val) := by
  classical
  let pick : Fin k × Fin k → Vertex := fun i =>
    Classical.choose (centralRecurrenceLifts_uniform_radius_68 (packingGrid D i))
  have hnear (i : Fin k × Fin k) :
      dist (position (pick i)) (packingGrid D i) ≤ 68 := by
    rw [dist_eq_norm]
    exact (Classical.choose_spec
      (centralRecurrenceLifts_uniform_radius_68 (packingGrid D i))).1
  have hrec (i : Fin k × Fin k) (n : Lattice) (hn : n ∈ centralRecurrenceLifts) :
      Admitted (n + (pick i).val) ↔ Admitted n :=
    (Classical.choose_spec
      (centralRecurrenceLifts_uniform_radius_68 (packingGrid D i))).2 n hn
  have hsep (i j : Fin k × Fin k) (hne : i ≠ j) :
      D + 8 < dist (position (pick i)) (position (pick j)) := by
    have h := packingGrid_separated D hD i j hne
    have h₁ := dist_triangle (packingGrid D i) (position (pick i)) (packingGrid D j)
    have h₂ := dist_triangle (position (pick i)) (position (pick j)) (packingGrid D j)
    have hi := hnear i
    have hj := hnear j
    rw [dist_comm (packingGrid D i) (position (pick i))] at h₁
    linarith
  have hinj : Function.Injective pick := by
    intro i j he
    by_contra hne
    have h := hsep i j hne
    rw [he, dist_self] at h
    linarith
  let S : Finset Vertex := Finset.univ.image pick
  have hcard : S.card = k * k := by
    dsimp [S]
    rw [Finset.card_image_of_injective _ hinj]
    simp
  refine ⟨S, hcard, ?_, ?_⟩
  · intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    have hlo := packingGrid_norm_lower D hD i
    have hup := packingGrid_norm_upper D hD i
    have h₁ := dist_triangle (packingGrid D i) (position (pick i)) (0 : ℂ)
    have h₂ := dist_triangle (position (pick i)) (packingGrid D i) (0 : ℂ)
    rw [dist_comm (packingGrid D i) (position (pick i))] at h₁
    simp only [dist_zero_right] at h₁ h₂
    have hn := hnear i
    refine ⟨by linarith, hrec i, ?_⟩
    intro n hmem
    rw [physical_add]
    change ‖physical n + position (pick i)‖ ≤ naturalProtectedPackingRadius D k
    unfold naturalProtectedPackingRadius
    linarith [norm_add_le (physical n) (position (pick i)),
      centralRecurrenceLifts_physical_bound n hmem]
  · intro v hv w hw hne
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw
    have hij : i ≠ j := fun he => hne (congrArg pick he)
    have h := hsep i j hij
    refine ⟨by linarith, ?_⟩
    intro n hn m hm
    exact separated_translated_lifts (pick i) (pick j) n m 4
      (centralRecurrenceLifts_physical_bound n hn)
      (centralRecurrenceLifts_physical_bound m hm) (by linarith)

set_option maxRecDepth 4096 in
/-- Quantitative availability after arbitrary finite spatial defects.
Only defect vertices in the containing disk enter the lower bound.
The surviving family is annihilated by every perturbation supported
on the original full defect set, regardless of its coefficients. -/
theorem natural_protected_packing_square
    (F : Finset Vertex) (D : ℝ) (hD : 0 ≤ D) (k : ℕ) :
    ∃ T : Finset Vertex,
      k * k - (F.filter (fun w =>
        ‖position w‖ ≤ naturalProtectedPackingRadius D k)).card ≤ T.card ∧
      (∀ v ∈ T, 4 < ‖position v‖ ∧
        (∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n) ∧
        (∀ n ∈ centralRecurrenceLifts,
          ‖physical (n + v.val)‖ ≤ naturalProtectedPackingRadius D k) ∧
        (∀ w ∈ F, w ∉ naturalRemoteCell v.val)) ∧
      (∀ v ∈ T, ∀ w ∈ T, v ≠ w →
        D < dist (position v) (position w) ∧
        ∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
          n + v.val ≠ m + w.val) ∧
      (∀ P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex,
        naturalLocalizedDefect F P → ∀ x, P (naturalFamilyProjection T x) = 0) := by
  classical
  obtain ⟨S, hs, hp, hdis⟩ := natural_recurrent_packing_square D hD k
  let G := F.filter (fun w => ‖position w‖ ≤ naturalProtectedPackingRadius D k)
  obtain ⟨T, hsub, hc, ht, _, _⟩ :=
    naturalDefectFreeFamily_quantitative_protection G S
      (fun v hv => ⟨(hp v hv).1, (hp v hv).2.1⟩)
      (fun v hv w hw hne => (hdis v hv w hw hne).2)
  have havoid (v : Vertex) (hv : v ∈ T) (w : Vertex) (hw : w ∈ F) :
      w ∉ naturalRemoteCell v.val := by
    intro hmem
    obtain ⟨u, hu, he⟩ := (naturalRemoteCell_mem_iff v.val (ht v hv).2.1 w).mp hmem
    have hn : u.val ∈ centralRecurrenceLifts :=
      centralLifts_mem_recurrence ((mem_centralPatch u).mp hu)
    have hbound : ‖position w‖ ≤ naturalProtectedPackingRadius D k := by
      change ‖physical w.val‖ ≤ naturalProtectedPackingRadius D k
      rw [he]
      exact (hp v (hsub hv)).2.2 u.val hn
    exact (ht v hv).2.2 w (Finset.mem_filter.mpr ⟨hw, hbound⟩) hmem
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · rw [hs] at hc
    exact hc
  · intro v hv
    exact ⟨(ht v hv).1, (ht v hv).2.1, (hp v (hsub hv)).2.2, havoid v hv⟩
  · intro v hv w hw hne
    exact hdis v (hsub hv) w (hsub hw) hne
  · intro P hP x
    exact naturalLocalizedDefect_family_annihilation F T P hP
      (fun v hv => (ht v hv).2.1) havoid x

end
end SpectralGeometry.AmmannBeenker
