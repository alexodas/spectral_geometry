module

public import SpectralGeometry.AmmannBeenkerNaturalOnsiteCoupling

public section

/-!
# Complete neighborhoods of the two active compact rings

Identify the eight exterior vertices using their actual lifts. The
existing exact degree and recurrence theorems then give the complete
neighbor lists in the infinite graph, including all boundary edges.
-/

namespace SpectralGeometry.AmmannBeenker

noncomputable section

open scoped Classical

/-- Exterior vertex X_i at the intersection of the neighbors of B_i
and B_(i+1), in the same cyclic order as the compact rings. -/
@[expose] def naturalOuterLift (i : Fin 8) : Lattice :=
  ![![1, 1, 1, 0],
    ![0, 1, 1, 1],
    ![-1, 0, 1, 1],
    ![-1, -1, 0, 1],
    ![-1, -1, -1, 0],
    ![0, -1, -1, -1],
    ![1, 0, -1, -1],
    ![1, 1, 0, -1]] i

theorem naturalOuterLift_admitted (i : Fin 8) : Admitted (naturalOuterLift i) := by
  have hl := alpha_bounds.1
  have hu := alpha_bounds.2
  fin_cases i <;> norm_num [naturalOuterLift, Admitted, Window, internal, abs_lt]
  all_goals repeat' constructor
  all_goals linarith

@[expose] def naturalOuterVertex (i : Fin 8) : Vertex :=
  latticeVertex (naturalOuterLift i) (naturalOuterLift_admitted i)

@[simp] theorem naturalOuterVertex_val (i : Fin 8) :
    (naturalOuterVertex i).val = naturalOuterLift i := rfl

theorem naturalOuterLift_injective : Function.Injective naturalOuterLift := by
  intro i j h
  fin_cases i <;> fin_cases j
  all_goals first | rfl | norm_num [naturalOuterLift, funext_iff, Fin.forall_fin_succ] at h

theorem naturalOuterVertex_injective : Function.Injective naturalOuterVertex := by
  intro i j h
  apply naturalOuterLift_injective
  simpa only [naturalOuterVertex_val] using congrArg (fun w : Vertex => w.val) h

theorem naturalOuterVertex_norm_sq (i : Fin 8) :
    ‖position (naturalOuterVertex i)‖ ^ 2 = 3 + 4 * alpha := by
  fin_cases i <;> norm_num [position, naturalOuterVertex_val, naturalOuterLift,
    physical, Complex.sq_norm, Complex.normSq_apply]
  all_goals nlinarith [alpha_sq]

theorem naturalOuterVertex_not_sector (i : Fin 8) :
    naturalOuterVertex i ∉ sector := by
  intro h
  have hr := (mem_sector _).mp h
  have hs : ‖position (naturalOuterVertex i)‖ ^ 2 ≤ 4 := by
    nlinarith [norm_nonneg (position (naturalOuterVertex i))]
  rw [naturalOuterVertex_norm_sq] at hs
  linarith [alpha_bounds.1]

theorem naturalOuterVertex_adjacent (i : Fin 8) :
    Adjacent (secondRingVertex i) (naturalOuterVertex i) := by
  fin_cases i <;> norm_num [Adjacent, secondRingVertex, centralVertex_val,
    centralLift, naturalOuterVertex_val, naturalOuterLift, basis,
    Fin.exists_fin_succ, funext_iff, Fin.forall_fin_succ,
    Pi.single, Matrix.vecHead, Matrix.vecTail, Function.update_apply]

theorem naturalOuterVertex_adjacent_next (i : Fin 8) :
    Adjacent (secondRingVertex (i + 1)) (naturalOuterVertex i) := by
  fin_cases i <;> norm_num [Adjacent, secondRingVertex, centralVertex_val,
    centralLift, naturalOuterVertex_val, naturalOuterLift, basis,
    Fin.exists_fin_succ, funext_iff, Fin.forall_fin_succ,
    Pi.single, Matrix.vecHead, Matrix.vecTail, Function.update_apply]

theorem naturalRing_prev_next (i : Fin 8) : (i + 7) + 1 = i := by
  fin_cases i <;> decide

theorem naturalRing_next_prev (i : Fin 8) : (i + 1) + 7 = i := by
  fin_cases i <;> decide

theorem naturalRing_prev_ne (i : Fin 8) : i + 7 ≠ i := by
  fin_cases i <;> decide

theorem naturalOuterVertex_adjacent_prev (i : Fin 8) :
    Adjacent (secondRingVertex i) (naturalOuterVertex (i + 7)) := by
  simpa only [naturalRing_prev_next] using naturalOuterVertex_adjacent_next (i + 7)

/-- The two explicitly exhibited exterior vertices exhaust the exterior
neighbors, by the already certified count of two. -/
theorem naturalSecondRing_outside_neighbors (i : Fin 8) :
    neighbors (secondRingVertex i) \ sector =
      {naturalOuterVertex i, naturalOuterVertex (i + 7)} := by
  classical
  have hn : naturalOuterVertex i ≠ naturalOuterVertex (i + 7) := by
    intro he
    exact naturalRing_prev_ne i (naturalOuterVertex_injective he).symm
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact Finset.mem_sdiff.mpr ⟨(mem_neighbors_iff _ _).mpr
        (naturalOuterVertex_adjacent i), naturalOuterVertex_not_sector i⟩
    · exact Finset.mem_sdiff.mpr ⟨(mem_neighbors_iff _ _).mpr
        (naturalOuterVertex_adjacent_prev i), naturalOuterVertex_not_sector (i + 7)⟩
  · rw [secondRing_outside_neighbor_count]
    simp [hn]

theorem naturalFirstRing_neighbors (i : Fin 8) :
    neighbors (firstRingVertex i) =
      {origin, secondRingVertex i, secondRingVertex (i + 7)} := by
  classical
  ext w
  rw [mem_neighbors_iff, adjacent_firstRing_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (he | ⟨j, he, hj | hj⟩)
    · exact Or.inl he
    · exact Or.inr (Or.inl (he.trans (congrArg secondRingVertex hj)))
    · have hprev : j = i + 7 := by
        calc
          j = (j + 1) + 7 := (naturalRing_next_prev j).symm
          _ = i + 7 := by rw [hj]
      exact Or.inr (Or.inr (he.trans (congrArg secondRingVertex hprev)))
  · rintro (he | he | he)
    · exact Or.inl he
    · exact Or.inr ⟨i, he, Or.inl rfl⟩
    · exact Or.inr ⟨i + 7, he, Or.inr (naturalRing_prev_next i)⟩

theorem naturalSecondRing_neighbors (i : Fin 8) :
    neighbors (secondRingVertex i) =
      {firstRingVertex i, firstRingVertex (i + 1),
        naturalOuterVertex i, naturalOuterVertex (i + 7)} := by
  classical
  ext w
  have hi := congrArg (fun F : Finset Vertex => w ∈ F) (secondRing_inside_neighbors i)
  have ho := congrArg (fun F : Finset Vertex => w ∈ F) (naturalSecondRing_outside_neighbors i)
  simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hi ho
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hw
    by_cases hs : w ∈ sector
    · rcases hi.mp ⟨hw, hs⟩ with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rcases ho.mp ⟨hw, hs⟩ with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
  · rintro (h | h | h | h)
    · exact (hi.mpr (Or.inl h)).1
    · exact (hi.mpr (Or.inr h)).1
    · exact (ho.mpr (Or.inl h)).1
    · exact (ho.mpr (Or.inr h)).1

/-- The actual 25-vertex neighborhood needed to compute both residuals.
This is not a truncation of the Hamiltonian or a subgraph approximation. -/
@[expose] def naturalRingNeighborhood : Finset Vertex :=
  centralPatch ∪ Finset.univ.image naturalOuterVertex

theorem naturalRingNeighborhood_card : naturalRingNeighborhood.card = 25 := by
  classical
  have hd : Disjoint centralPatch (Finset.univ.image naturalOuterVertex) := by
    apply Finset.disjoint_left.mpr
    intro w hw hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    rw [← sector_eq_centralPatch] at hw
    exact naturalOuterVertex_not_sector i hw
  rw [naturalRingNeighborhood, Finset.card_union_of_disjoint hd,
    centralPatch_card, Finset.card_image_of_injective _ naturalOuterVertex_injective]
  simp

theorem naturalOuterVertex_mem_neighborhood (i : Fin 8) :
    (naturalOuterVertex i).val ∈ patchNeighborhoodLifts centralLifts := by
  exact neighbor_lift_mem_patchNeighborhood
    ((mem_centralPatch _).mp (natural_secondRing_mem_patch i))
    ((mem_neighbors_iff _ _).mpr (naturalOuterVertex_adjacent i))

theorem naturalRingNeighborhood_lift_mem (w : Vertex)
    (hw : w ∈ naturalRingNeighborhood) :
    w.val ∈ patchNeighborhoodLifts centralLifts := by
  rcases Finset.mem_union.mp hw with h | h
  · exact mem_patchNeighborhoodLifts_self ((mem_centralPatch w).mp h)
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
    exact naturalOuterVertex_mem_neighborhood i

set_option maxRecDepth 4096 in
theorem naturalRingNeighborhood_translate_val (t : Lattice)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + t) ↔ Admitted n)
    (w : Vertex) (hw : w ∈ naturalRingNeighborhood) :
    (patchTranslateVertex t w).val = w.val + t := by
  have hn : w.val ∈ patchNeighborhoodLifts centralLifts :=
    naturalRingNeighborhood_lift_mem w hw
  have hr : w.val ∈ centralRecurrenceLifts := by
    change w.val ∈ patchNeighborhoodLifts (patchNeighborhoodLifts centralLifts)
    exact mem_patchNeighborhoodLifts_self
      (F := patchNeighborhoodLifts centralLifts) (n := w.val) hn
  exact patchTranslateVertex_val t w ((hrec w.val hr).mpr w.property)

theorem naturalRingNeighborhood_translate_injective (t : Lattice)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + t) ↔ Admitted n) :
    Set.InjOn (patchTranslateVertex t) (naturalRingNeighborhood : Set Vertex) := by
  intro u hu w hw h
  have he := congrArg (fun z : Vertex => z.val) h
  rw [naturalRingNeighborhood_translate_val t hrec u hu,
    naturalRingNeighborhood_translate_val t hrec w hw] at he
  exact Subtype.ext (add_right_cancel he)

@[expose] def naturalRemoteOuterVertex (t : Lattice) (i : Fin 8) : Vertex :=
  patchTranslateVertex t (naturalOuterVertex i)

@[expose] def naturalRemoteRingNeighborhood (t : Lattice) : Finset Vertex :=
  naturalRingNeighborhood.image (patchTranslateVertex t)

theorem naturalRemoteRingNeighborhood_card (t : Lattice)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + t) ↔ Admitted n) :
    (naturalRemoteRingNeighborhood t).card = 25 := by
  rw [naturalRemoteRingNeighborhood, Finset.card_image_of_injOn
    (naturalRingNeighborhood_translate_injective t hrec), naturalRingNeighborhood_card]

theorem naturalRemoteOuterVertex_val (t : Lattice)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + t) ↔ Admitted n)
    (i : Fin 8) :
    (naturalRemoteOuterVertex t i).val = naturalOuterLift i + t := by
  exact naturalRingNeighborhood_translate_val t hrec (naturalOuterVertex i)
    (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))

/-- The center and every neighbor of the first ring are translated from
the actual central graph. No global translation symmetry is assumed. -/
theorem naturalRemoteFirstRing_neighbors (t : Lattice)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + t) ↔ Admitted n)
    (i : Fin 8) :
    neighbors (naturalRemoteFirstRing t i) =
      {patchTranslateVertex t origin, naturalRemoteSecondRing t i,
        naturalRemoteSecondRing t (i + 7)} := by
  have hm := natural_firstRing_mem_patch i
  have hv := patchTranslateVertex_val t (firstRingVertex i)
    (central_recurrence_admitted t hrec _ hm)
  change neighbors (patchTranslateVertex t (firstRingVertex i)) = _
  rw [translated_neighbors_image (patchNeighborhoodLifts centralLifts) t hrec
    (firstRingVertex i) (patchTranslateVertex t (firstRingVertex i))
    (mem_patchNeighborhoodLifts_self ((mem_centralPatch _).mp hm)) hv,
    naturalFirstRing_neighbors]
  simp only [Finset.image_insert, Finset.image_singleton, naturalRemoteSecondRing]

/-- Every second-ring neighbor, including the two shared exterior
vertices, is identified on the full recurrent graph. -/
theorem naturalRemoteSecondRing_neighbors (t : Lattice)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + t) ↔ Admitted n)
    (i : Fin 8) :
    neighbors (naturalRemoteSecondRing t i) =
      {naturalRemoteFirstRing t i, naturalRemoteFirstRing t (i + 1),
        naturalRemoteOuterVertex t i, naturalRemoteOuterVertex t (i + 7)} := by
  have hm := natural_secondRing_mem_patch i
  have hv := patchTranslateVertex_val t (secondRingVertex i)
    (central_recurrence_admitted t hrec _ hm)
  change neighbors (patchTranslateVertex t (secondRingVertex i)) = _
  rw [translated_neighbors_image (patchNeighborhoodLifts centralLifts) t hrec
    (secondRingVertex i) (patchTranslateVertex t (secondRingVertex i))
    (mem_patchNeighborhoodLifts_self ((mem_centralPatch _).mp hm)) hv,
    naturalSecondRing_neighbors]
  simp only [Finset.image_insert, Finset.image_singleton,
    naturalRemoteFirstRing, naturalRemoteOuterVertex]

end
end SpectralGeometry.AmmannBeenker
