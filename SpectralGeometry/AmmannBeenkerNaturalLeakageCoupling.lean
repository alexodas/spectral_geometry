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

end
end SpectralGeometry.AmmannBeenker
