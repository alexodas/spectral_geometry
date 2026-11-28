module

public import SpectralGeometry.AmmannBeenkerNaturalLeakage

public section

/-!
# Bounded projections onto finite families of natural compact planes

This first projection checkpoint uses the existing normalized dark and bright
directions and the exact orthogonality of disjoint recurrent cells.
-/

namespace SpectralGeometry.AmmannBeenker

noncomputable section

open scoped Classical

/-- Bounded version of the single-cell selected-plane component. -/
@[expose] def naturalRemoteProjection (t : Lattice) :
    TileHilbert Vertex →L[ℝ] TileHilbert Vertex :=
  InnerProductSpace.rankOne ℝ (naturalRemoteDark t) (naturalRemoteDark t) +
    InnerProductSpace.rankOne ℝ (naturalRemoteBright t) (naturalRemoteBright t)

theorem naturalRemoteProjection_apply (t : Lattice) (x : TileHilbert Vertex) :
    naturalRemoteProjection t x = naturalRemotePart t x := by
  simp only [naturalRemoteProjection, ContinuousLinearMap.add_apply,
    InnerProductSpace.rankOne_apply, naturalRemotePart]

theorem naturalRemoteProjection_idempotent (t : Lattice)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + t) ↔ Admitted n)
    (x : TileHilbert Vertex) :
    naturalRemoteProjection t (naturalRemoteProjection t x) =
      naturalRemoteProjection t x := by
  simp only [naturalRemoteProjection_apply, naturalRemotePart_idempotent t hrec]

theorem naturalRemoteProjection_symmetric (t : Lattice) (x y : TileHilbert Vertex) :
    inner ℝ (naturalRemoteProjection t x) y =
      inner ℝ x (naturalRemoteProjection t y) := by
  simp only [naturalRemoteProjection_apply, naturalRemotePart, inner_add_left,
    inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm x (naturalRemoteDark t), real_inner_comm x (naturalRemoteBright t)]
  ring

theorem naturalRemoteProjection_cross_zero (v w : Vertex)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (hdis : ∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
      n + v.val ≠ m + w.val)
    (x : TileHilbert Vertex) :
    naturalRemoteProjection v.val (naturalRemoteProjection w.val x) = 0 := by
  have hD : inner ℝ (naturalRemoteDark v.val) (naturalRemotePart w.val x) = 0 := by
    simpa only [one_smul, zero_smul, add_zero, naturalRemotePart] using
      naturalTwoState_cross_inner v w hrec hdis 1 0
        (inner ℝ (naturalRemoteDark w.val) x) (inner ℝ (naturalRemoteBright w.val) x)
  have hB : inner ℝ (naturalRemoteBright v.val) (naturalRemotePart w.val x) = 0 := by
    simpa only [one_smul, zero_smul, zero_add, naturalRemotePart] using
      naturalTwoState_cross_inner v w hrec hdis 0 1
        (inner ℝ (naturalRemoteDark w.val) x) (inner ℝ (naturalRemoteBright w.val) x)
  simp only [naturalRemoteProjection_apply]
  change inner ℝ (naturalRemoteDark v.val) (naturalRemotePart w.val x) •
      naturalRemoteDark v.val +
    inner ℝ (naturalRemoteBright v.val) (naturalRemotePart w.val x) •
      naturalRemoteBright v.val = 0
  simp only [hD, hB, zero_smul, add_zero]

/-- Finite sum of bounded single-cell maps. No disjointness is needed
for the definition, but it is needed for idempotence. -/
@[expose] def naturalFamilyProjection (S : Finset Vertex) :
    TileHilbert Vertex →L[ℝ] TileHilbert Vertex :=
  ∑ v ∈ S, naturalRemoteProjection v.val

theorem naturalFamilyProjection_apply (S : Finset Vertex) (x : TileHilbert Vertex) :
    naturalFamilyProjection S x = ∑ v ∈ S, naturalRemoteProjection v.val x := by
  rw [naturalFamilyProjection, ContinuousLinearMap.sum_apply]

theorem naturalFamilyProjection_symmetric (S : Finset Vertex) (x y : TileHilbert Vertex) :
    inner ℝ (naturalFamilyProjection S x) y =
      inner ℝ x (naturalFamilyProjection S y) := by
  simp only [naturalFamilyProjection_apply, sum_inner, inner_sum,
    naturalRemoteProjection_symmetric]

theorem naturalFamilyProjection_cell (S : Finset Vertex)
    (hrec : ∀ v ∈ S, ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
        n + v.val ≠ m + w.val)
    (v : Vertex) (hv : v ∈ S) (x : TileHilbert Vertex) :
    naturalRemoteProjection v.val (naturalFamilyProjection S x) =
      naturalRemoteProjection v.val x := by
  rw [naturalFamilyProjection_apply, map_sum, Finset.sum_eq_single_of_mem v hv]
  · exact naturalRemoteProjection_idempotent v.val (hrec v hv) x
  · intro w hw hwv
    exact naturalRemoteProjection_cross_zero v w (hrec v hv)
      (hd v hv w hw (Ne.symm hwv)) x

theorem naturalFamilyProjection_idempotent (S : Finset Vertex)
    (hrec : ∀ v ∈ S, ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
        n + v.val ≠ m + w.val)
    (x : TileHilbert Vertex) :
    naturalFamilyProjection S (naturalFamilyProjection S x) =
      naturalFamilyProjection S x := by
  calc
    naturalFamilyProjection S (naturalFamilyProjection S x) =
        ∑ v ∈ S, naturalRemoteProjection v.val (naturalFamilyProjection S x) :=
      naturalFamilyProjection_apply S _
    _ = ∑ v ∈ S, naturalRemoteProjection v.val x := by
      apply Finset.sum_congr rfl
      intro v hv
      exact naturalFamilyProjection_cell S hrec hd v hv x
    _ = naturalFamilyProjection S x := (naturalFamilyProjection_apply S x).symm

/-! The following complement identities require only symmetry and
idempotence, so they are also available for the later leakage comparison. -/

@[expose] def naturalProjectionComplement
    (proj : TileHilbert Vertex →L[ℝ] TileHilbert Vertex) :
    TileHilbert Vertex →L[ℝ] TileHilbert Vertex :=
  ContinuousLinearMap.id ℝ (TileHilbert Vertex) - proj

theorem naturalProjectionComplement_apply
    (proj : TileHilbert Vertex →L[ℝ] TileHilbert Vertex) (x : TileHilbert Vertex) :
    naturalProjectionComplement proj x = x - proj x := by
  rfl

theorem naturalProjectionComplement_left_zero
    (proj : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (hproj : ∀ x, proj (proj x) = proj x) (x : TileHilbert Vertex) :
    proj (naturalProjectionComplement proj x) = 0 := by
  rw [naturalProjectionComplement_apply, map_sub, hproj, sub_self]

theorem naturalProjectionComplement_right_zero
    (proj : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (hproj : ∀ x, proj (proj x) = proj x) (x : TileHilbert Vertex) :
    naturalProjectionComplement proj (proj x) = 0 := by
  rw [naturalProjectionComplement_apply, hproj, sub_self]

theorem naturalProjectionComplement_idempotent
    (proj : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (hproj : ∀ x, proj (proj x) = proj x) (x : TileHilbert Vertex) :
    naturalProjectionComplement proj (naturalProjectionComplement proj x) =
      naturalProjectionComplement proj x := by
  rw [naturalProjectionComplement_apply proj (naturalProjectionComplement proj x),
    naturalProjectionComplement_left_zero proj hproj, sub_zero]

theorem naturalProjectionComplement_symmetric
    (proj : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (hs : ∀ x y, inner ℝ (proj x) y = inner ℝ x (proj y))
    (x y : TileHilbert Vertex) :
    inner ℝ (naturalProjectionComplement proj x) y =
      inner ℝ x (naturalProjectionComplement proj y) := by
  simp only [naturalProjectionComplement_apply, inner_sub_left, inner_sub_right, hs]

theorem naturalProjectionComplement_sum
    (proj : TileHilbert Vertex →L[ℝ] TileHilbert Vertex) (x : TileHilbert Vertex) :
    proj x + naturalProjectionComplement proj x = x := by
  rw [naturalProjectionComplement_apply]
  abel

theorem naturalProjectionComplement_orthogonal
    (proj : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (hs : ∀ x y, inner ℝ (proj x) y = inner ℝ x (proj y))
    (hproj : ∀ x, proj (proj x) = proj x) (x y : TileHilbert Vertex) :
    inner ℝ (proj x) (naturalProjectionComplement proj y) = 0 := by
  rw [hs, naturalProjectionComplement_left_zero proj hproj, inner_zero_right]

theorem naturalProjectionComplement_budget
    (proj : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (hs : ∀ x y, inner ℝ (proj x) y = inner ℝ x (proj y))
    (hproj : ∀ x, proj (proj x) = proj x) (x : TileHilbert Vertex) :
    ‖x‖ ^ 2 = ‖proj x‖ ^ 2 + ‖naturalProjectionComplement proj x‖ ^ 2 := by
  have ho := naturalProjectionComplement_orthogonal proj hs hproj x x
  have ho' : inner ℝ (naturalProjectionComplement proj x) (proj x) = 0 := by
    rw [real_inner_comm, ho]
  calc
    ‖x‖ ^ 2 = ‖proj x + naturalProjectionComplement proj x‖ ^ 2 := by
      rw [naturalProjectionComplement_sum]
    _ = _ := by
      simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, ho, ho']
      ring

/-- Both projections are contractions, also when one is the zero map. -/
theorem naturalProjectionComplement_norms_le
    (proj : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (hs : ∀ x y, inner ℝ (proj x) y = inner ℝ x (proj y))
    (hproj : ∀ x, proj (proj x) = proj x) :
    ‖proj‖ ≤ 1 ∧ ‖naturalProjectionComplement proj‖ ≤ 1 := by
  have hnorm (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
      (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
    by_contra! hbad
    have hp := mul_pos (sub_pos.mpr hbad)
      (add_pos_of_pos_of_nonneg (lt_of_le_of_lt hb hbad) hb)
    nlinarith only [hp, h]
  constructor
  · apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro x
    rw [one_mul]
    apply hnorm _ _ (norm_nonneg _) (norm_nonneg _)
    linarith [naturalProjectionComplement_budget proj hs hproj x,
      sq_nonneg ‖naturalProjectionComplement proj x‖]
  · apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro x
    rw [one_mul]
    apply hnorm _ _ (norm_nonneg _) (norm_nonneg _)
    linarith [naturalProjectionComplement_budget proj hs hproj x, sq_nonneg ‖proj x‖]

theorem naturalProjectionComplement_nearest_sq
    (proj : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (hs : ∀ x y, inner ℝ (proj x) y = inner ℝ x (proj y))
    (hproj : ∀ x, proj (proj x) = proj x) (x y : TileHilbert Vertex) (hy : proj y = y) :
    ‖x - y‖ ^ 2 = ‖proj x - y‖ ^ 2 + ‖naturalProjectionComplement proj x‖ ^ 2 := by
  have h := naturalProjectionComplement_budget proj hs hproj (x - y)
  have hq : naturalProjectionComplement proj y = 0 := by
    rw [naturalProjectionComplement_apply, hy, sub_self]
  simpa only [map_sub, hy, hq, sub_zero] using h

@[expose] def naturalFamilyComplement (S : Finset Vertex) :
    TileHilbert Vertex →L[ℝ] TileHilbert Vertex :=
  naturalProjectionComplement (naturalFamilyProjection S)

theorem naturalFamilyProjection_fixes_cell (S : Finset Vertex)
    (hrec : ∀ v ∈ S, ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
        n + v.val ≠ m + w.val)
    (v : Vertex) (hv : v ∈ S) (a b : ℝ) :
    naturalFamilyProjection S (a • naturalRemoteDark v.val + b • naturalRemoteBright v.val) =
      a • naturalRemoteDark v.val + b • naturalRemoteBright v.val := by
  let y := a • naturalRemoteDark v.val + b • naturalRemoteBright v.val
  change naturalFamilyProjection S y = y
  have hy : naturalRemoteProjection v.val y = y := by
    rw [naturalRemoteProjection_apply]
    exact naturalRemotePart_fixes v.val (hrec v hv) a b
  rw [naturalFamilyProjection_apply, Finset.sum_eq_single_of_mem v hv]
  · exact hy
  · intro w hw hwv
    calc
      naturalRemoteProjection w.val y =
          naturalRemoteProjection w.val (naturalRemoteProjection v.val y) := by rw [hy]
      _ = 0 := naturalRemoteProjection_cross_zero w v (hrec w hw) (hd w hw v hv hwv) y

/-- Exact description of the selected direct sum by its finite
dark/bright coefficients. In particular this is not the entire
space of vectors supported on the selected cells. -/
theorem naturalFamilyProjection_fixed_iff (S : Finset Vertex)
    (hrec : ∀ v ∈ S, ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
        n + v.val ≠ m + w.val)
    (x : TileHilbert Vertex) :
    naturalFamilyProjection S x = x ↔
      ∃ a b : Vertex → ℝ, x = ∑ v ∈ S,
        (a v • naturalRemoteDark v.val + b v • naturalRemoteBright v.val) := by
  constructor
  · intro hx
    refine ⟨fun v => inner ℝ (naturalRemoteDark v.val) x,
      fun v => inner ℝ (naturalRemoteBright v.val) x, ?_⟩
    calc
      x = naturalFamilyProjection S x := hx.symm
      _ = _ := by
        simp only [naturalFamilyProjection_apply, naturalRemoteProjection_apply, naturalRemotePart]
  · rintro ⟨a, b, hx⟩
    rw [hx, map_sum]
    apply Finset.sum_congr rfl
    intro v hv
    exact naturalFamilyProjection_fixes_cell S hrec hd v hv (a v) (b v)

theorem naturalFamilyProjection_range_iff (S : Finset Vertex)
    (hrec : ∀ v ∈ S, ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
        n + v.val ≠ m + w.val)
    (x : TileHilbert Vertex) :
    (∃ y, naturalFamilyProjection S y = x) ↔
      ∃ a b : Vertex → ℝ, x = ∑ v ∈ S,
        (a v • naturalRemoteDark v.val + b v • naturalRemoteBright v.val) := by
  rw [← naturalFamilyProjection_fixed_iff S hrec hd x]
  constructor
  · rintro ⟨y, rfl⟩
    exact naturalFamilyProjection_idempotent S hrec hd y
  · intro hx
    exact ⟨x, hx⟩

/-- A symmetric operator preserving the image of a symmetric projection
also preserves its orthogonal complement and commutes on the full space. -/
theorem naturalProjection_commute_of_invariant
    (proj K : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (hs : ∀ x y, inner ℝ (proj x) y = inner ℝ x (proj y))
    (hproj : ∀ x, proj (proj x) = proj x)
    (hK : ∀ x y, inner ℝ (K x) y = inner ℝ x (K y))
    (hinv : ∀ y, proj y = y → proj (K y) = K y)
    (x : TileHilbert Vertex) : proj (K x) = K (proj x) := by
  let q := naturalProjectionComplement proj
  let z := proj (K (q x))
  have hz : proj z = z := hproj _
  have hKz : proj (K z) = K z := hinv z hz
  have ho : inner ℝ (K z) (q x) = 0 := by
    rw [← hKz]
    exact naturalProjectionComplement_orthogonal proj hs hproj (K z) x
  have hi : inner ℝ z z = 0 := by
    calc
      inner ℝ z z = inner ℝ (K (q x)) (proj z) := hs _ _
      _ = inner ℝ (K (q x)) z := by rw [hz]
      _ = inner ℝ (q x) (K z) := hK _ _
      _ = 0 := by rw [real_inner_comm, ho]
  have hzero : z = 0 := by
    have hn : ‖z‖ ^ 2 = 0 := by rw [← real_inner_self_eq_norm_sq, hi]
    by_contra hne
    have hp := norm_pos_iff.mpr hne
    have hmul := mul_pos hp hp
    nlinarith only [hn, hmul]
  calc
    proj (K x) = proj (K (proj x + q x)) := by
      rw [show proj x + q x = x from naturalProjectionComplement_sum proj x]
    _ = proj (K (proj x)) + z := by simp only [map_add, z]
    _ = K (proj x) := by rw [hinv _ (hproj x), hzero, add_zero]

/-- A/B and dark/bright coordinates describe the same selected cell. -/
theorem naturalFamilyProjection_fixes_AB (S : Finset Vertex)
    (hrec : ∀ v ∈ S, ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
        n + v.val ≠ m + w.val)
    (v : Vertex) (hv : v ∈ S) (a b : ℝ) :
    naturalFamilyProjection S (a • translatedCompactA v.val + b • translatedCompactB v.val) =
      a • translatedCompactA v.val + b • translatedCompactB v.val := by
  have he : a • translatedCompactA v.val + b • translatedCompactB v.val =
      (2 * (a + b)) • naturalRemoteDark v.val +
        (2 * (a - b)) • naturalRemoteBright v.val := by
    unfold naturalRemoteDark naturalRemoteBright
    module
  rw [he]
  exact naturalFamilyProjection_fixes_cell S hrec hd v hv _ _

theorem naturalFamilyHamiltonian_preserves_projection (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
        n + v.val ≠ m + w.val)
    (δ η : Vertex → ℝ) (x : TileHilbert Vertex)
    (hx : naturalFamilyProjection S x = x) :
    naturalFamilyProjection S (naturalFamilyHamiltonian S δ η x) =
      naturalFamilyHamiltonian S δ η x := by
  have hrec : ∀ v ∈ S, ∀ n ∈ centralRecurrenceLifts,
      Admitted (n + v.val) ↔ Admitted n := fun v hv => (hp v hv).2
  obtain ⟨a, b, he⟩ := (naturalFamilyProjection_fixed_iff S hrec hd x).mp hx
  rw [he]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro v hv
  have hcoords :
      a v • naturalRemoteDark v.val + b v • naturalRemoteBright v.val =
        ((a v + b v) / 4) • translatedCompactA v.val +
          ((a v - b v) / 4) • translatedCompactB v.val := by
    unfold naturalRemoteDark naturalRemoteBright
    module
  rw [hcoords, naturalFamilyHamiltonian_pair_action S hp hd δ η v hv]
  exact naturalFamilyProjection_fixes_AB S hrec hd v hv _ _

/-- Full-space commutation for every ideal family control setting. -/
theorem naturalFamilyProjection_commute (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
        n + v.val ≠ m + w.val)
    (δ η : Vertex → ℝ) (x : TileHilbert Vertex) :
    naturalFamilyProjection S (naturalFamilyHamiltonian S δ η x) =
      naturalFamilyHamiltonian S δ η (naturalFamilyProjection S x) :=
  naturalProjection_commute_of_invariant _ _
    (naturalFamilyProjection_symmetric S)
    (naturalFamilyProjection_idempotent S (fun v hv => (hp v hv).2) hd)
    (naturalFamilyHamiltonian_symmetric S δ η)
    (naturalFamilyHamiltonian_preserves_projection S hp hd δ η) x

theorem naturalFamilyProjection_commute_plateau (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
        n + v.val ≠ m + w.val)
    (x : TileHilbert Vertex) :
    naturalFamilyProjection S (canonicalPlateauHamiltonian x) =
      canonicalPlateauHamiltonian (naturalFamilyProjection S x) := by
  have hrec : ∀ v ∈ S, ∀ n ∈ centralRecurrenceLifts,
      Admitted (n + v.val) ↔ Admitted n := fun v hv => (hp v hv).2
  have hs (u w : TileHilbert Vertex) :
      inner ℝ (canonicalPlateauHamiltonian u) w =
        inner ℝ u (canonicalPlateauHamiltonian w) := by
    exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      canonicalPlateau_isolated_double_eigenvalue.1) u w
  refine naturalProjection_commute_of_invariant _ _
    (naturalFamilyProjection_symmetric S)
    (naturalFamilyProjection_idempotent S hrec hd) hs ?_ x
  intro y hy
  obtain ⟨a, b, he⟩ := (naturalFamilyProjection_fixed_iff S hrec hd y).mp hy
  rw [he]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro v hv
  have hcoords :
      a v • naturalRemoteDark v.val + b v • naturalRemoteBright v.val =
        ((a v + b v) / 4) • translatedCompactA v.val +
          ((a v - b v) / 4) • translatedCompactB v.val := by
    unfold naturalRemoteDark naturalRemoteBright
    module
  obtain ⟨hA, hB⟩ := naturalPlateauPair_eigenvectors v (hp v hv).1 (hrec v hv)
  have haction :
      canonicalPlateauHamiltonian
        (((a v + b v) / 4) • translatedCompactA v.val +
          ((a v - b v) / 4) • translatedCompactB v.val) =
        (((a v + b v) / 4) * (canonicalPlateauHeight + 3 / 16)) •
          translatedCompactA v.val +
        (((a v - b v) / 4) * (canonicalPlateauHeight + 1 / 4)) •
          translatedCompactB v.val := by
    simp only [map_add, map_smul, hA, hB, smul_smul]
  rw [hcoords, haction]
  exact naturalFamilyProjection_fixes_AB S hrec hd v hv _ _


theorem naturalProjectionComplement_commute
    (proj K : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (hc : ∀ x, proj (K x) = K (proj x)) (x : TileHilbert Vertex) :
    naturalProjectionComplement proj (K x) =
      K (naturalProjectionComplement proj x) := by
  simp only [naturalProjectionComplement_apply, map_sub, hc]

end
end SpectralGeometry.AmmannBeenker
