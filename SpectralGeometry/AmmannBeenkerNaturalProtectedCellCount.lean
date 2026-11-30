module

public import SpectralGeometry.AmmannBeenkerNaturalLocalDefectProtection

public section

/-!
# Counting protected cells in a prescribed finite family

Disjoint cell supports imply that a finite set of defect vertices can
meet at most as many cells as it has vertices. The resulting surviving
family inherits the exact finite-support protection theorem. This is
a counting certificate, not yet a quantitative recurrence estimate.
-/

namespace SpectralGeometry.AmmannBeenker

noncomputable section

open scoped Classical

/-- A finite family of disjoint finite sets loses at most one member
per vertex of the defect set. The count is a natural-number difference,
hence is truncated at zero. -/
theorem disjoint_family_defect_free_card_lower
    {I V : Type*} (S : Finset I) (F : Finset V) (cell : I → Finset V)
    (hdis : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ w ∈ cell i, w ∉ cell j) :
    S.card - F.card ≤ (S.filter (fun i => ∀ w ∈ F, w ∉ cell i)).card := by
  classical
  let p : I → Prop := fun i => ∀ w ∈ F, w ∉ cell i
  let B := S.filter (fun i => ¬ p i)
  have hhit (i : ↥B) : ∃ w ∈ F, w ∈ cell i.val := by
    have hi : i.val ∈ S.filter (fun j => ¬ p j) := i.property
    have hn := (Finset.mem_filter.mp hi).2
    by_contra h
    apply hn
    intro w hw hc
    exact h ⟨w, hw, hc⟩
  let pick : ↥B → ↥F := fun i =>
    ⟨Classical.choose (hhit i), (Classical.choose_spec (hhit i)).1⟩
  have hpick (i : ↥B) : (pick i).val ∈ cell i.val :=
    (Classical.choose_spec (hhit i)).2
  have hinj : Function.Injective pick := by
    intro i j he
    apply Subtype.ext
    by_contra hne
    have hi : i.val ∈ S.filter (fun k => ¬ p k) := i.property
    have hj : j.val ∈ S.filter (fun k => ¬ p k) := j.property
    have hsame : (pick i).val = (pick j).val :=
      congrArg (fun v : ↥F => v.val) he
    have hjmem : (pick i).val ∈ cell j.val := by
      rw [hsame]
      exact hpick j
    exact hdis i.val (Finset.mem_filter.mp hi).1
      j.val (Finset.mem_filter.mp hj).1 hne (pick i).val (hpick i) hjmem
  have hB : B.card ≤ F.card :=
    Finset.card_le_card_of_injective (f := pick) hinj
  have hpart : (S.filter p).card + B.card = S.card :=
    Finset.card_filter_add_card_filter_not (s := S) p
  change S.card - F.card ≤ (S.filter p).card
  omega

set_option maxRecDepth 4096 in
/-- Complete candidate-neighborhood separation implies that the actual
seventeen-vertex cells cannot share a vertex. -/
theorem naturalRemoteCell_disjoint_of_lift_separation
    (v w : Vertex)
    (hv : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (hw : ∀ n ∈ centralRecurrenceLifts, Admitted (n + w.val) ↔ Admitted n)
    (hdis : ∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
      n + v.val ≠ m + w.val)
    (u : Vertex) (hu : u ∈ naturalRemoteCell v.val) :
    u ∉ naturalRemoteCell w.val := by
  intro hu'
  obtain ⟨a, ha, he⟩ := (naturalRemoteCell_mem_iff v.val hv u).mp hu
  obtain ⟨b, hb, he'⟩ := (naturalRemoteCell_mem_iff w.val hw u).mp hu'
  exact hdis a.val (centralLifts_mem_recurrence ((mem_centralPatch a).mp ha))
    b.val (centralLifts_mem_recurrence ((mem_centralPatch b).mp hb))
    (he.symm.trans he')

/-- The centers whose entire actual cell avoids the defect support. -/
@[expose] def naturalDefectFreeFamily (F S : Finset Vertex) : Finset Vertex :=
  S.filter (fun v => ∀ w ∈ F, w ∉ naturalRemoteCell v.val)

theorem mem_naturalDefectFreeFamily (F S : Finset Vertex) (v : Vertex) :
    v ∈ naturalDefectFreeFamily F S ↔
      v ∈ S ∧ ∀ w ∈ F, w ∉ naturalRemoteCell v.val := by
  unfold naturalDefectFreeFamily
  exact Finset.mem_filter

theorem naturalDefectFreeFamily_card_lower
    (F S : Finset Vertex)
    (hrec : ∀ v ∈ S, ∀ n ∈ centralRecurrenceLifts,
      Admitted (n + v.val) ↔ Admitted n)
    (hdis : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
        n + v.val ≠ m + w.val) :
    S.card - F.card ≤ (naturalDefectFreeFamily F S).card := by
  unfold naturalDefectFreeFamily
  apply disjoint_family_defect_free_card_lower S F
  intro v hv w hw hne u hu
  exact naturalRemoteCell_disjoint_of_lift_separation v w
    (hrec v hv) (hrec w hw) (hdis v hv w hw hne) u hu

/-- Filtering does not change recurrence or geometric separation of the
surviving centers. The same family is protected for every perturbation
with the given finite spatial support. -/
theorem naturalDefectFreeFamily_quantitative_protection
    (F S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (hdis : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
        n + v.val ≠ m + w.val) :
    ∃ T : Finset Vertex, T ⊆ S ∧ S.card - F.card ≤ T.card ∧
      (∀ v ∈ T, 4 < ‖position v‖ ∧
        (∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n) ∧
        (∀ w ∈ F, w ∉ naturalRemoteCell v.val)) ∧
      (∀ v ∈ T, ∀ w ∈ T, v ≠ w →
        ∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
          n + v.val ≠ m + w.val) ∧
      (∀ P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex,
        naturalLocalizedDefect F P → ∀ x, P (naturalFamilyProjection T x) = 0) := by
  let T := naturalDefectFreeFamily F S
  have hsub : T ⊆ S := by
    intro v hv
    exact ((mem_naturalDefectFreeFamily F S v).mp hv).1
  have havoid (v : Vertex) (hv : v ∈ T) : ∀ w ∈ F, w ∉ naturalRemoteCell v.val :=
    ((mem_naturalDefectFreeFamily F S v).mp hv).2
  have hrec (v : Vertex) (hv : v ∈ S) :
      ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n :=
    (hp v hv).2
  refine ⟨T, hsub, naturalDefectFreeFamily_card_lower F S hrec hdis, ?_, ?_, ?_⟩
  · intro v hv
    exact ⟨(hp v (hsub hv)).1, hrec v (hsub hv), havoid v hv⟩
  · intro v hv w hw hne
    exact hdis v (hsub hv) w (hsub hw) hne
  · intro P hP x
    exact naturalLocalizedDefect_family_annihilation F T P hP
      (fun v hv => hrec v (hsub hv)) havoid x

end
end SpectralGeometry.AmmannBeenker
