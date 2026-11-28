module

public import SpectralGeometry.AmmannBeenkerNaturalPiecewiseEvolution

public section

/-!
# Effective leakage coupling

Only the off-diagonal block Q P Π changes the weight of the
selected subspace. All operators here are bounded real linear
maps on the full Hilbert space of the infinite graph.
-/

namespace SpectralGeometry.AmmannBeenker

noncomputable section

/-- Escape block of the perturbation relative to a selected projection. -/
@[expose] def naturalLeakageCoupling
    (proj P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex) :
    TileHilbert Vertex →L[ℝ] TileHilbert Vertex :=
  (naturalProjectionComplement proj).comp (P.comp proj)

theorem naturalLeakageCoupling_apply
    (proj P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (x : TileHilbert Vertex) :
    naturalLeakageCoupling proj P x =
      naturalProjectionComplement proj (P (proj x)) := by
  rfl

theorem naturalLeakageCoupling_norm_le
    (proj P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (hs : ∀ x y, inner ℝ (proj x) y = inner ℝ x (proj y))
    (hproj : ∀ x, proj (proj x) = proj x) :
    ‖naturalLeakageCoupling proj P‖ ≤ ‖P‖ := by
  let q := naturalProjectionComplement proj
  obtain ⟨hp, hq⟩ := naturalProjectionComplement_norms_le proj hs hproj
  have hp' (x : TileHilbert Vertex) : ‖proj x‖ ≤ ‖x‖ := by
    calc
      _ ≤ ‖proj‖ * ‖x‖ := proj.le_opNorm x
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hp (norm_nonneg _)
      _ = _ := one_mul _
  have hq' (x : TileHilbert Vertex) : ‖q x‖ ≤ ‖x‖ := by
    calc
      _ ≤ ‖q‖ * ‖x‖ := q.le_opNorm x
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hq (norm_nonneg _)
      _ = _ := one_mul _
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg P)
  intro x
  change ‖q (P (proj x))‖ ≤ ‖P‖ * ‖x‖
  exact (hq' _).trans ((P.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (hp' x) (norm_nonneg P)))

/-- Decompose the complementary equation into ideal, external and
escape contributions. The escape block already includes Π. -/
theorem naturalLeakageCoupling_split
    (proj K P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (hproj : ∀ x, proj (proj x) = proj x)
    (hc : ∀ x, proj (K x) = K (proj x)) (x : TileHilbert Vertex) :
    naturalProjectionComplement proj ((K + P) x) =
      K (naturalProjectionComplement proj x) +
      naturalProjectionComplement proj (P (naturalProjectionComplement proj x)) +
      naturalLeakageCoupling proj P (proj x) := by
  let q := naturalProjectionComplement proj
  have he : q (P x) = q (P (proj x)) + q (P (q x)) := by
    calc
      q (P x) = q (P (proj x + q x)) := by
        rw [naturalProjectionComplement_sum]
      _ = _ := by rw [map_add, map_add]
  have hb : naturalLeakageCoupling proj P (proj x) = q (P (proj x)) := by
    rw [naturalLeakageCoupling_apply, hproj]
  rw [ContinuousLinearMap.add_apply, map_add,
    naturalProjectionComplement_commute proj K hc, he, hb]
  abel

/-- Exact leakage flux. Symmetry cancels both the ideal contribution
and the part of the perturbation internal to the complementary space. -/
theorem naturalLeakageCoupling_deriv
    (proj K P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (hs : ∀ x y, inner ℝ (proj x) y = inner ℝ x (proj y))
    (hproj : ∀ x, proj (proj x) = proj x)
    (hK : ∀ x y, inner ℝ (K x) y = inner ℝ x (K y))
    (hP : ∀ x y, inner ℝ (P x) y = inner ℝ x (P y))
    (hc : ∀ x, proj (K x) = K (proj x))
    (r i : ℝ → TileHilbert Vertex) (t : ℝ)
    (h : naturalFullSolvesAt (K + P) r i t) :
    HasDerivAt (fun s => naturalProjectionLeakageWeight proj (r s, i s))
      (2 * (inner ℝ (naturalProjectionComplement proj (r t))
        (naturalLeakageCoupling proj P (proj (i t))) -
        inner ℝ (naturalProjectionComplement proj (i t))
        (naturalLeakageCoupling proj P (proj (r t))))) t := by
  let q := naturalProjectionComplement proj
  let B := naturalLeakageCoupling proj P
  unfold naturalFullSolvesAt at h
  have hr := q.hasFDerivAt.comp_hasDerivAt t h.1
  have hi := q.hasFDerivAt.comp_hasDerivAt t h.2
  rw [map_neg] at hi
  have hd := hr.norm_sq.add hi.norm_sq
  change HasDerivAt (fun s => ‖q (r s)‖ ^ 2 + ‖q (i s)‖ ^ 2)
    (2 * inner ℝ (q (r t)) (q ((K + P) (i t))) +
      2 * inner ℝ (q (i t)) (-(q ((K + P) (r t))))) t at hd
  have hk : inner ℝ (q (r t)) (K (q (i t))) =
      inner ℝ (q (i t)) (K (q (r t))) := by
    rw [← hK, real_inner_comm]
  have hp : inner ℝ (q (r t)) (q (P (q (i t)))) =
      inner ℝ (q (i t)) (q (P (q (r t)))) := by
    calc
      _ = inner ℝ (q (q (r t))) (P (q (i t))) :=
        (naturalProjectionComplement_symmetric proj hs _ _).symm
      _ = inner ℝ (q (r t)) (P (q (i t))) := by
        rw [naturalProjectionComplement_idempotent proj hproj]
      _ = inner ℝ (q (i t)) (P (q (r t))) := by
        rw [← hP, real_inner_comm]
      _ = inner ℝ (q (q (i t))) (P (q (r t))) := by
        rw [naturalProjectionComplement_idempotent proj hproj]
      _ = _ := naturalProjectionComplement_symmetric proj hs _ _
  have hsplit (x : TileHilbert Vertex) :
      q ((K + P) x) = K (q x) + q (P (q x)) + B (proj x) :=
    naturalLeakageCoupling_split proj K P hproj hc x
  rw [hsplit (i t), hsplit (r t), inner_neg_right] at hd
  simp only [inner_add_right] at hd
  have he :
      2 * (inner ℝ (q (r t)) (K (q (i t))) +
        inner ℝ (q (r t)) (q (P (q (i t)))) +
        inner ℝ (q (r t)) (B (proj (i t)))) +
      2 * -(inner ℝ (q (i t)) (K (q (r t))) +
        inner ℝ (q (i t)) (q (P (q (r t)))) +
        inner ℝ (q (i t)) (B (proj (r t)))) =
      2 * (inner ℝ (q (r t)) (B (proj (i t))) -
        inner ℝ (q (i t)) (B (proj (r t)))) := by
    rw [hk, hp]
    ring
  rw [he] at hd
  exact hd

/-- Retained physical weight, in the same real/imaginary representation
as the complementary leakage weight. -/
@[expose] def naturalProjectionRetainedWeight
    (proj : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (z : TileHilbert Vertex × TileHilbert Vertex) : ℝ :=
  ‖proj z.1‖ ^ 2 + ‖proj z.2‖ ^ 2

theorem naturalProjectionWeight_budget
    (proj : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (hs : ∀ x y, inner ℝ (proj x) y = inner ℝ x (proj y))
    (hproj : ∀ x, proj (proj x) = proj x)
    (z : TileHilbert Vertex × TileHilbert Vertex) :
    naturalProjectionLeakageWeight proj z + naturalProjectionRetainedWeight proj z =
      ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := by
  unfold naturalProjectionLeakageWeight naturalProjectionRetainedWeight
  linarith [naturalProjectionComplement_budget proj hs hproj z.1,
    naturalProjectionComplement_budget proj hs hproj z.2]

theorem naturalProjectionLeakageWeight_bounds
    (proj : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (hs : ∀ x y, inner ℝ (proj x) y = inner ℝ x (proj y))
    (hproj : ∀ x, proj (proj x) = proj x)
    (z : TileHilbert Vertex × TileHilbert Vertex)
    (hn : ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 = 1) :
    0 ≤ naturalProjectionLeakageWeight proj z ∧ naturalProjectionLeakageWeight proj z ≤ 1 := by
  have hb := (naturalProjectionWeight_budget proj hs hproj z).trans hn
  have hR : 0 ≤ naturalProjectionRetainedWeight proj z := by
    unfold naturalProjectionRetainedWeight
    positivity
  constructor
  · unfold naturalProjectionLeakageWeight
    positivity
  · linarith

/-- The two-component Cauchy--Schwarz bound without a normalization
hypothesis, including vanishing components. -/
theorem naturalLeakageCross_le (a b c d : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    a * d + b * c ≤ Real.sqrt ((a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2)) := by
  have hsq : (a * d + b * c) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
    nlinarith [sq_nonneg (a * c - b * d)]
  have h := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (add_nonneg (mul_nonneg ha hd) (mul_nonneg hb hc))] at h

/-- Absolute leakage flux bound in terms of retained and complementary
weight; normalization is not needed for this version. -/
theorem naturalLeakageCoupling_flux_bound
    (proj P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (r i : TileHilbert Vertex) :
    |2 * (inner ℝ (naturalProjectionComplement proj r)
        (naturalLeakageCoupling proj P (proj i)) -
        inner ℝ (naturalProjectionComplement proj i)
        (naturalLeakageCoupling proj P (proj r)))| ≤
      2 * ‖naturalLeakageCoupling proj P‖ *
        Real.sqrt (naturalProjectionLeakageWeight proj (r,i) *
          naturalProjectionRetainedWeight proj (r,i)) := by
  let q := naturalProjectionComplement proj
  let B := naturalLeakageCoupling proj P
  have hinner (x y : TileHilbert Vertex) :
      |inner ℝ x (B y)| ≤ ‖B‖ * (‖x‖ * ‖y‖) := by
    calc
      _ ≤ ‖x‖ * ‖B y‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖B‖ * ‖y‖) :=
        mul_le_mul_of_nonneg_left (B.le_opNorm y) (norm_nonneg _)
      _ = _ := by ring
  have hcross := naturalLeakageCross_le ‖q r‖ ‖q i‖ ‖proj r‖ ‖proj i‖
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
  change |2 * (inner ℝ (q r) (B (proj i)) - inner ℝ (q i) (B (proj r)))| ≤
    2 * ‖B‖ * Real.sqrt ((‖q r‖ ^ 2 + ‖q i‖ ^ 2) *
      (‖proj r‖ ^ 2 + ‖proj i‖ ^ 2))
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ ≤ 2 * (|inner ℝ (q r) (B (proj i))| + |inner ℝ (q i) (B (proj r))|) :=
      mul_le_mul_of_nonneg_left (abs_sub _ _) (by norm_num)
    _ ≤ 2 * (‖B‖ * (‖q r‖ * ‖proj i‖) + ‖B‖ * (‖q i‖ * ‖proj r‖)) :=
      mul_le_mul_of_nonneg_left (add_le_add (hinner _ _) (hinner _ _)) (by norm_num)
    _ = 2 * ‖B‖ * (‖q r‖ * ‖proj i‖ + ‖q i‖ * ‖proj r‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hcross (by positivity)

/-- Effective differential inequality at any smooth time of a normalized
full-space solution. No spectral gap or finite-rank assumption is used. -/
theorem naturalLeakageCoupling_deriv_bound
    (proj K P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (hs : ∀ x y, inner ℝ (proj x) y = inner ℝ x (proj y))
    (hproj : ∀ x, proj (proj x) = proj x)
    (hK : ∀ x y, inner ℝ (K x) y = inner ℝ x (K y))
    (hP : ∀ x y, inner ℝ (P x) y = inner ℝ x (P y))
    (hc : ∀ x, proj (K x) = K (proj x))
    (r i : ℝ → TileHilbert Vertex) (t : ℝ)
    (h : naturalFullSolvesAt (K + P) r i t)
    (hn : ‖r t‖ ^ 2 + ‖i t‖ ^ 2 = 1) :
    let L := fun s => naturalProjectionLeakageWeight proj (r s, i s)
    |deriv L t| ≤ 2 * ‖naturalLeakageCoupling proj P‖ *
      Real.sqrt (L t * (1 - L t)) := by
  have hb := (naturalProjectionWeight_budget proj hs hproj (r t,i t)).trans hn
  have he : naturalProjectionRetainedWeight proj (r t,i t) =
      1 - naturalProjectionLeakageWeight proj (r t,i t) := by linarith
  have hbound := naturalLeakageCoupling_flux_bound proj P (r t) (i t)
  rw [he] at hbound
  change |deriv (fun s => naturalProjectionLeakageWeight proj (r s,i s)) t| ≤ _
  rw [(naturalLeakageCoupling_deriv proj K P hs hproj hK hP hc r i t h).deriv]
  exact hbound

/-- The effective derivative inequality on every open segment of the
constructed finite protocol in its global time coordinate. -/
theorem naturalPiecewiseTrajectory_leakage_deriv_bound
    (proj : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (K : ℕ → TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (d : ℕ → ℝ) (x : TileHilbert Vertex × TileHilbert Vertex)
    (hs : ∀ a b, inner ℝ (proj a) b = inner ℝ a (proj b))
    (hproj : ∀ a, proj (proj a) = proj a)
    (hK : ∀ n a b, inner ℝ (K n a) b = inner ℝ a (K n b))
    (hP : ∀ a b, inner ℝ (P a) b = inner ℝ a (P b))
    (hc : ∀ n a, proj (K n a) = K n (proj a))
    (hn : ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 = 1)
    (hd : ∀ j, 0 ≤ d j) (m n : ℕ) (hnm : n < m) (t : ℝ)
    (hlo : naturalPiecewiseTime d n < t)
    (hhi : t < naturalPiecewiseTime d (n+1)) :
    let L := fun s => naturalProjectionLeakageWeight proj (naturalPiecewiseTrajectory K P d x m s)
    |deriv L t| ≤ 2 * ‖naturalLeakageCoupling proj P‖ *
      Real.sqrt (L t * (1 - L t)) := by
  let z := naturalPiecewiseTrajectory K P d x m
  have ht : t ∈ Set.Icc 0 (naturalPiecewiseTime d m) :=
    ⟨(naturalPiecewiseTime_nonneg d n (fun j _ => hd j)).trans hlo.le,
      hhi.le.trans (naturalPiecewiseTime_le_of_le d hd (by omega : n+1 ≤ m))⟩
  have hw : ‖(z t).1‖ ^ 2 + ‖(z t).2‖ ^ 2 = 1 :=
    (naturalPiecewiseTrajectory_weight K P d x hd hK hP m t ht).trans hn
  have h := naturalPiecewiseTrajectory_solvesAt K P d x hd m n hnm t hlo hhi
  have hb := naturalLeakageCoupling_deriv_bound proj (K n) P hs hproj (hK n) hP (hc n)
    (fun s => (z s).1) (fun s => (z s).2) t h hw
  exact hb

/-- Vanishing escape block implies invariance of the
selected image. For symmetric perturbations this gives full commutation. -/
theorem naturalLeakageCoupling_zero_commute
    (proj P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (hs : ∀ x y, inner ℝ (proj x) y = inner ℝ x (proj y))
    (hproj : ∀ x, proj (proj x) = proj x)
    (hP : ∀ x y, inner ℝ (P x) y = inner ℝ x (P y))
    (hzero : ‖naturalLeakageCoupling proj P‖ = 0)
    (x : TileHilbert Vertex) : proj (P x) = P (proj x) := by
  have hB : naturalLeakageCoupling proj P = 0 := norm_eq_zero.mp hzero
  apply naturalProjection_commute_of_invariant proj P hs hproj hP _ x
  intro y hy
  have hz : naturalLeakageCoupling proj P y = 0 := by
    rw [hB, ContinuousLinearMap.zero_apply]
  rw [naturalLeakageCoupling_apply, hy, naturalProjectionComplement_apply] at hz
  exact (sub_eq_zero.mp hz).symm

/-- Exact confinement with zero escape block, irrespective of
perturbations of the internal dynamics or of the initial weight.
The clamped finite trajectory is fixed by the projection at all times. -/
theorem naturalPiecewiseTrajectory_zero_coupling_fixed
    (proj : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (K : ℕ → TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (d : ℕ → ℝ) (x : TileHilbert Vertex × TileHilbert Vertex)
    (hs : ∀ a b, inner ℝ (proj a) b = inner ℝ a (proj b))
    (hproj : ∀ a, proj (proj a) = proj a)
    (hK : ∀ n a b, inner ℝ (K n a) b = inner ℝ a (K n b))
    (hP : ∀ a b, inner ℝ (P a) b = inner ℝ a (P b))
    (hc : ∀ n a, proj (K n a) = K n (proj a))
    (hzero : ‖naturalLeakageCoupling proj P‖ = 0)
    (hr : proj x.1 = x.1) (hi : proj x.2 = x.2)
    (m : ℕ) (t : ℝ) :
    let z := naturalPiecewiseTrajectory K P d x m t
    proj z.1 = z.1 ∧ proj z.2 = z.2 := by
  induction m with
  | zero => exact ⟨hr, hi⟩
  | succ n ih =>
    let y := naturalPiecewiseTrajectory K P d x n t
    let s := max 0 (min (d n) (t - naturalPiecewiseTime d n))
    have hsym (a b : TileHilbert Vertex) :
        inner ℝ ((K n + P) a) b = inner ℝ a ((K n + P) b) := by
      simp only [ContinuousLinearMap.add_apply, inner_add_left, inner_add_right, hK n a b, hP a b]
    have hcomm (a : TileHilbert Vertex) :
        proj ((K n + P) a) = (K n + P) (proj a) := by
      simp only [ContinuousLinearMap.add_apply, map_add, hc n a,
        naturalLeakageCoupling_zero_commute proj P hs hproj hP hzero a]
    exact naturalBoundedEvolution_projection_fixed proj (K n + P) hsym hcomm
      y ih.1 ih.2 s (le_max_left _ _)

/-- Zero effective coupling means zero leakage, not necessarily
unchanged phases, target fidelity or individual cell populations. -/
theorem naturalPiecewiseTrajectory_zero_coupling
    (proj : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (K : ℕ → TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (d : ℕ → ℝ) (x : TileHilbert Vertex × TileHilbert Vertex)
    (hs : ∀ a b, inner ℝ (proj a) b = inner ℝ a (proj b))
    (hproj : ∀ a, proj (proj a) = proj a)
    (hK : ∀ n a b, inner ℝ (K n a) b = inner ℝ a (K n b))
    (hP : ∀ a b, inner ℝ (P a) b = inner ℝ a (P b))
    (hc : ∀ n a, proj (K n a) = K n (proj a))
    (hzero : ‖naturalLeakageCoupling proj P‖ = 0)
    (hr : proj x.1 = x.1) (hi : proj x.2 = x.2)
    (m : ℕ) (t : ℝ) :
    naturalProjectionLeakageWeight proj (naturalPiecewiseTrajectory K P d x m t) = 0 := by
  obtain ⟨hR, hI⟩ := naturalPiecewiseTrajectory_zero_coupling_fixed
    proj K P d x hs hproj hK hP hc hzero hr hi m t
  unfold naturalProjectionLeakageWeight
  rw [naturalProjectionComplement_apply, naturalProjectionComplement_apply, hR, hI,
    sub_self, sub_self, norm_zero]
  norm_num

/-- Effective derivative bound for the certified finite family of
disjoint recurrent natural compact planes. -/
theorem naturalPiecewiseFamily_leakage_deriv_bound
    (S : Finset Vertex)
    (hrec : ∀ v ∈ S, ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (hdis : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
        n + v.val ≠ m + w.val)
    (K : ℕ → TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (d : ℕ → ℝ) (x : TileHilbert Vertex × TileHilbert Vertex)
    (hK : ∀ n a b, inner ℝ (K n a) b = inner ℝ a (K n b))
    (hP : ∀ a b, inner ℝ (P a) b = inner ℝ a (P b))
    (hc : ∀ n a, naturalFamilyProjection S (K n a) = K n (naturalFamilyProjection S a))
    (hn : ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 = 1)
    (hd : ∀ j, 0 ≤ d j) (m n : ℕ) (hnm : n < m) (t : ℝ)
    (hlo : naturalPiecewiseTime d n < t)
    (hhi : t < naturalPiecewiseTime d (n+1)) :
    let L := fun s => naturalProjectionLeakageWeight (naturalFamilyProjection S)
      (naturalPiecewiseTrajectory K P d x m s)
    |deriv L t| ≤ 2 * ‖naturalLeakageCoupling (naturalFamilyProjection S) P‖ *
      Real.sqrt (L t * (1 - L t)) :=
  naturalPiecewiseTrajectory_leakage_deriv_bound (naturalFamilyProjection S) K P d x
    (naturalFamilyProjection_symmetric S) (naturalFamilyProjection_idempotent S hrec hdis)
    hK hP hc hn hd m n hnm t hlo hhi

theorem naturalPiecewiseFamily_zero_coupling
    (S : Finset Vertex)
    (hrec : ∀ v ∈ S, ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (hdis : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
        n + v.val ≠ m + w.val)
    (K : ℕ → TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (d : ℕ → ℝ) (x : TileHilbert Vertex × TileHilbert Vertex)
    (hK : ∀ n a b, inner ℝ (K n a) b = inner ℝ a (K n b))
    (hP : ∀ a b, inner ℝ (P a) b = inner ℝ a (P b))
    (hc : ∀ n a, naturalFamilyProjection S (K n a) = K n (naturalFamilyProjection S a))
    (hzero : ‖naturalLeakageCoupling (naturalFamilyProjection S) P‖ = 0)
    (hr : naturalFamilyProjection S x.1 = x.1)
    (hi : naturalFamilyProjection S x.2 = x.2)
    (m : ℕ) (t : ℝ) :
    naturalProjectionLeakageWeight (naturalFamilyProjection S)
      (naturalPiecewiseTrajectory K P d x m t) = 0 :=
  naturalPiecewiseTrajectory_zero_coupling (naturalFamilyProjection S) K P d x
    (naturalFamilyProjection_symmetric S) (naturalFamilyProjection_idempotent S hrec hdis)
    hK hP hc hzero hr hi m t

end
end SpectralGeometry.AmmannBeenker
