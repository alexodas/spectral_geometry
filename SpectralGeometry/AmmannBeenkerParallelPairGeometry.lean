module

public import SpectralGeometry.AmmannBeenkerRadialEncodedAction
public import SpectralGeometry.AmmannBeenkerPatchRecurrence

public section

/-!
# Research draft: finite-range separation of recurrent pair motifs

The entire two-cell candidate pattern, not just its admitted sites, is
translated by a single lattice displacement. These proof scripts are
research drafts pending Lean checking; the canonical root imports this
module so that the full-project build checks it.
-/

namespace SpectralGeometry.AmmannBeenker

noncomputable section

open scoped Classical BigOperators

/-- Strengthen the existing recurrence family: all translated candidate
lifts (even excluded ones) are remote and have any prescribed cross-copy
physical separation. -/
theorem parallelFinitePattern_separated (F : Finset Lattice)
    (R D : ℝ) (hD : 0 ≤ D) (N : ℕ) :
    ∃ S : Finset Vertex, S.card = N ∧
      (∀ t ∈ S, ∀ n ∈ F,
        (Admitted (n + t.val) ↔ Admitted n) ∧ R < ‖physical (n + t.val)‖) ∧
      (∀ t ∈ S, ∀ u ∈ S, t ≠ u →
        ∀ n ∈ F, ∀ m ∈ F,
          D < ‖physical (n + t.val) - physical (m + u.val)‖) := by
  classical
  let r : ℝ := ∑ n ∈ F, ‖physical n‖
  have hr : 0 ≤ r := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hb (n : Lattice) (hn : n ∈ F) : ‖physical n‖ ≤ r :=
    Finset.single_le_sum (fun a _ => norm_nonneg (physical a)) hn
  obtain ⟨S, hc, hp, hs⟩ :=
    finite_pattern_recurrence_family F (R + r) (D + 2 * r) (by linarith) N
  refine ⟨S, hc, ?_, ?_⟩
  · intro t ht n hn
    refine ⟨(hp t ht).2 n hn, ?_⟩
    have hfar := (hp t ht).1
    have he : position t = physical (n + t.val) - physical n := by
      change physical t.val = physical (n + t.val) - physical n
      rw [physical_add]
      abel
    have htri := norm_sub_le (physical (n + t.val)) (physical n)
    rw [← he] at htri
    linarith [hb n hn]
  · intro t ht u hu htu n hn m hm
    have hfar := hs t ht u hu htu
    rw [dist_eq_norm] at hfar
    have he : position t - position u =
        (physical (n + t.val) - physical (m + u.val)) +
          (physical m - physical n) := by
      change physical t.val - physical u.val = _
      simp only [physical_add]
      abel
    have htri := norm_add_le
      (physical (n + t.val) - physical (m + u.val))
      (physical m - physical n)
    rw [← he] at htri
    linarith [norm_sub_le (physical m) (physical n), hb n hn, hb m hm]

/-- Include both center lifts explicitly as well as both complete
candidate neighborhoods. -/
@[expose] def parallelPairPattern (a b : Vertex) : Finset Lattice :=
  insert a.val (insert b.val
    ((centralRecurrenceLifts.image (fun n => n + a.val)) ∪
      (centralRecurrenceLifts.image (fun n => n + b.val))))

set_option maxRecDepth 4096 in
theorem parallelPairPattern_left (a b : Vertex) (n : Lattice)
    (hn : n ∈ centralRecurrenceLifts) :
    n + a.val ∈ parallelPairPattern a b := by
  have hm : n + a.val ∈ centralRecurrenceLifts.image (fun k => k + a.val) :=
    Finset.mem_image_of_mem (fun k : Lattice => k + a.val) hn
  exact Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_union_left _ hm))

set_option maxRecDepth 4096 in
theorem parallelPairPattern_right (a b : Vertex) (n : Lattice)
    (hn : n ∈ centralRecurrenceLifts) :
    n + b.val ∈ parallelPairPattern a b := by
  have hm : n + b.val ∈ centralRecurrenceLifts.image (fun k => k + b.val) :=
    Finset.mem_image_of_mem (fun k : Lattice => k + b.val) hn
  exact Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_union_right _ hm))

/-- Composition of recurrence certificates through translation of a
whole absolute candidate motif. -/
set_option maxRecDepth 4096 in
theorem parallelPair_translate_left (a b t : Vertex)
    (ha : ∀ n ∈ centralRecurrenceLifts, Admitted (n + a.val) ↔ Admitted n)
    (ht : ∀ n ∈ parallelPairPattern a b, Admitted (n + t.val) ↔ Admitted n) :
    ∃ a' : Vertex, a'.val = a.val + t.val ∧
      ∀ n ∈ centralRecurrenceLifts, Admitted (n + a'.val) ↔ Admitted n := by
  have hm : a.val ∈ parallelPairPattern a b := by
    unfold parallelPairPattern
    exact Finset.mem_insert_self _ _
  have hadm : Admitted (a.val + t.val) := (ht a.val hm).mpr a.property
  let a' : Vertex := ⟨a.val + t.val, hadm⟩
  refine ⟨a', rfl, ?_⟩
  intro n hn
  change Admitted (n + (a.val + t.val)) ↔ Admitted n
  rw [← add_assoc]
  exact (ht _ (parallelPairPattern_left a b n hn)).trans (ha n hn)

set_option maxRecDepth 4096 in
theorem parallelPair_translate_right (a b t : Vertex)
    (hb : ∀ n ∈ centralRecurrenceLifts, Admitted (n + b.val) ↔ Admitted n)
    (ht : ∀ n ∈ parallelPairPattern a b, Admitted (n + t.val) ↔ Admitted n) :
    ∃ b' : Vertex, b'.val = b.val + t.val ∧
      ∀ n ∈ centralRecurrenceLifts, Admitted (n + b'.val) ↔ Admitted n := by
  have hm : b.val ∈ parallelPairPattern a b := by
    unfold parallelPairPattern
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hadm : Admitted (b.val + t.val) := (ht b.val hm).mpr b.property
  let b' : Vertex := ⟨b.val + t.val, hadm⟩
  refine ⟨b', rfl, ?_⟩
  intro n hn
  change Admitted (n + (b.val + t.val)) ↔ Admitted n
  rw [← add_assoc]
  exact (ht _ (parallelPairPattern_right a b n hn)).trans (hb n hn)

/-- A common translation preserves every displacement, not just its norm. -/
theorem parallelPair_displacement_translate (a b t : Lattice) :
    (a + t) - (b + t) = a - b := by abel

theorem parallelPair_physical_distance_translate (a b t : Lattice) :
    ‖physical (a + t) - physical (b + t)‖ = ‖physical a - physical b‖ := by
  simp only [physical_add]
  congr 1
  abel

/-- The parity product is unchanged even if the translation flips both
individual center parities. -/
theorem parallelPair_parity_translate (a b t : Lattice) :
    radialParity (a + t) * radialParity (b + t) =
      radialParity a * radialParity b := by
  rw [← radialParity_sub, ← radialParity_sub, parallelPair_displacement_translate]

/-- Cross-copy cutoff in the actual distance-only law. -/
theorem parallelPair_weight_zero (J R : ℝ) (x y : Vertex)
    (h : R ^ 2 + 1 ≤ ‖position x - position y‖ ^ 2) :
    radialPairWeight J R (x,y) = 0 := by
  unfold radialPairWeight
  exact radialInteractionProfile_zero h

end
end SpectralGeometry.AmmannBeenker
