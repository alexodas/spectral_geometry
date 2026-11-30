module

public import SpectralGeometry.AmmannBeenkerNaturalEdgeTable

public section

/-!
# Realization and pure weighted-Laplacian cancellation

The five-family coordinate array is not an abstract restriction on
admissible operators: each array has a globally bounded symmetric
extension supported on the forty indicated actual edges.
-/

namespace SpectralGeometry.AmmannBeenker

noncomputable section

open scoped Classical

local notation "A" => naturalRemoteFirstRing
local notation "B" => naturalRemoteSecondRing
local notation "X" => naturalRemoteOuterVertex
local notation "O" => (fun t : Lattice => patchTranslateVertex t origin)

theorem naturalWeightedDegree_ringA (t : Lattice)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + t) ↔ Admitted n)
    (q : Vertex → Vertex → ℝ) (hs : ∀ v w, Adjacent v w → q v w = q w v)
    (i : Fin 8) :
    naturalWeightedDegree q (A t i) =
      naturalLaplacianDiagonalA (naturalReadIncidentWeights t q) i := by
  have hn : B t i ≠ B t (i+7) := fun he =>
    naturalRing_ne_prev i (naturalRemoteB_injective t hrec he)
  obtain ⟨h1,_,_,h4,_,_⟩ := naturalReadIncidentWeights_orientations t hrec q hs i
  rw [naturalWeightedDegree, naturalRemoteFirstRing_neighbors t hrec]
  rw [Finset.sum_insert (by simp [naturalRemoteOrigin_ne_B t hrec]),
    Finset.sum_insert (by simpa using hn), Finset.sum_singleton, h4, h1]
  change naturalReadIncidentWeights t q 0 i +
    (naturalReadIncidentWeights t q 1 i + naturalReadIncidentWeights t q 2 (i+7)) =
    naturalLaplacianDiagonalA (naturalReadIncidentWeights t q) i
  unfold naturalLaplacianDiagonalA
  ring

theorem naturalWeightedDegree_ringB (t : Lattice)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + t) ↔ Admitted n)
    (q : Vertex → Vertex → ℝ) (hs : ∀ v w, Adjacent v w → q v w = q w v)
    (i : Fin 8) :
    naturalWeightedDegree q (B t i) =
      naturalLaplacianDiagonalB (naturalReadIncidentWeights t q) i := by
  have hn : A t i ≠ A t (i+1) := fun he =>
    naturalRing_ne_next i (naturalRemoteA_injective t hrec he)
  have hx : X t i ≠ X t (i+7) := fun he =>
    naturalRing_ne_prev i (naturalRemoteX_injective t hrec he)
  obtain ⟨_,h2,h3,_,h5,h6⟩ := naturalReadIncidentWeights_orientations t hrec q hs i
  rw [naturalWeightedDegree, naturalRemoteSecondRing_neighbors t hrec]
  rw [Finset.sum_insert (by simp [hn, naturalRemoteA_ne_X t hrec]),
    Finset.sum_insert (by simp [naturalRemoteA_ne_X t hrec]),
    Finset.sum_insert (by simpa using hx), Finset.sum_singleton, h2,h3,h5,h6]
  unfold naturalLaplacianDiagonalB
  ring

/-- The extra diagonal constraints for the actual weighted Laplacian. -/
theorem naturalRemotePureLaplacian_cancellation_iff (v : Vertex)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (q : Vertex → Vertex → ℝ) (hs : ∀ v w, Adjacent v w → q v w = q w v)
    (M : ℝ) (hM : 0 < M) (hq : ∀ v w, Adjacent v w → ‖q v w‖ ≤ M) :
    ‖naturalLeakageCoupling (naturalRemoteProjection v.val)
      (naturalWeightedLaplacian q M hM hq)‖ = 0 ↔
      naturalLaplacianCancellation (naturalReadIncidentWeights v.val q) := by
  rw [naturalRemoteWeighted_table_zero_iff v hrec (naturalWeightedDegree q) q hs (-1) _
    (naturalWeightedLaplacian_diagonal_hopping q M hM hq)]
  have ha : (fun i => naturalWeightedDegree q (A v.val i)) =
      naturalLaplacianDiagonalA (naturalReadIncidentWeights v.val q) :=
    funext (naturalWeightedDegree_ringA v.val hrec q hs)
  have hb : (fun i => naturalWeightedDegree q (B v.val i)) =
      naturalLaplacianDiagonalB (naturalReadIncidentWeights v.val q) :=
    funext (naturalWeightedDegree_ringB v.val hrec q hs)
  rw [ha,hb]
  exact naturalPureLaplacianTableZero_iff _

/-- The five indexed families of actual edges, in the orientations
used to read the coefficients. -/
@[expose] def naturalIncidentPair (t : Lattice) (p : Fin 5 × Fin 8) : Vertex × Vertex :=
  ![(O t,A t p.2), (A t p.2,B t p.2), (A t (p.2+1),B t p.2),
    (X t p.2,B t p.2), (X t p.2,B t (p.2+1))] p.1

theorem naturalIncidentPair_adjacent (t : Lattice)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + t) ↔ Admitted n)
    (p : Fin 5 × Fin 8) :
    Adjacent (naturalIncidentPair t p).1 (naturalIncidentPair t p).2 := by
  rcases p with ⟨k,i⟩
  fin_cases k
  · exact (mem_neighbors_iff _ _).mp (naturalRingNeighbor_memberships t hrec i i).1
  · exact (mem_neighbors_iff _ _).mp ((naturalRingNeighbor_memberships t hrec i i).2.2.2.1.mpr (Or.inl rfl))
  · exact adjacent_symm ((mem_neighbors_iff _ _).mp
      ((naturalRingNeighbor_memberships t hrec i (i+1)).2.2.2.2.1.mpr (Or.inr rfl)))
  · exact (mem_neighbors_iff _ _).mp ((naturalRingNeighbor_memberships t hrec i i).2.2.2.2.2.2.2.mpr (Or.inl rfl))
  · exact (mem_neighbors_iff _ _).mp ((naturalRingNeighbor_memberships t hrec i (i+1)).2.2.2.2.2.2.2.mpr (Or.inr rfl))

set_option maxHeartbeats 2000000 in
theorem naturalIncidentPair_injective (t : Lattice)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + t) ↔ Admitted n) :
    Function.Injective (naturalIncidentPair t) := by
  have ha := naturalRemoteA_injective t hrec
  have hb := naturalRemoteB_injective t hrec
  have hx := naturalRemoteX_injective t hrec
  have hOA := naturalRemoteOrigin_ne_A t hrec
  have hOB := naturalRemoteOrigin_ne_B t hrec
  have hOX := naturalRemoteOrigin_ne_X t hrec
  have hAB := naturalRemoteRing_disjoint t hrec
  have hAX := naturalRemoteA_ne_X t hrec
  have hBX := naturalRemoteB_ne_X t hrec
  rintro ⟨k,i⟩ ⟨l,j⟩ he
  fin_cases k <;> fin_cases l
  · exact Prod.ext rfl (ha (congrArg Prod.snd he))
  · exact False.elim (hOA j (congrArg Prod.fst he))
  · exact False.elim (hOA (j+1) (congrArg Prod.fst he))
  · exact False.elim (hOX j (congrArg Prod.fst he))
  · exact False.elim (hOX j (congrArg Prod.fst he))
  · exact False.elim (hOA i ((congrArg Prod.fst he)).symm)
  · exact Prod.ext rfl (hb (congrArg Prod.snd he))
  · have hij : i = j := hb (congrArg Prod.snd he)
    subst j
    exact False.elim (naturalRing_ne_next i (ha (congrArg Prod.fst he)))
  · exact False.elim (hAX i j (congrArg Prod.fst he))
  · exact False.elim (hAX i j (congrArg Prod.fst he))
  · exact False.elim (hOA (i+1) ((congrArg Prod.fst he)).symm)
  · have hij : i = j := hb (congrArg Prod.snd he)
    subst j
    exact False.elim (naturalRing_ne_next i (ha (congrArg Prod.fst he)).symm)
  · exact Prod.ext rfl (hb (congrArg Prod.snd he))
  · exact False.elim (hAX (i+1) j (congrArg Prod.fst he))
  · exact False.elim (hAX (i+1) j (congrArg Prod.fst he))
  · exact False.elim (hOX i ((congrArg Prod.fst he)).symm)
  · exact False.elim (hAX j i ((congrArg Prod.fst he)).symm)
  · exact False.elim (hAX (j+1) i ((congrArg Prod.fst he)).symm)
  · exact Prod.ext rfl (hx (congrArg Prod.fst he))
  · have hij : i = j := hx (congrArg Prod.fst he)
    subst j
    exact False.elim (naturalRing_ne_next i (hb (congrArg Prod.snd he)))
  · exact False.elim (hOX i ((congrArg Prod.fst he)).symm)
  · exact False.elim (hAX j i ((congrArg Prod.fst he)).symm)
  · exact False.elim (hAX (j+1) i ((congrArg Prod.fst he)).symm)
  · have hij : i = j := hx (congrArg Prod.fst he)
    subst j
    exact False.elim (naturalRing_ne_next i (hb (congrArg Prod.snd he)).symm)
  · exact Prod.ext rfl (hx (congrArg Prod.fst he))

set_option maxHeartbeats 2000000 in
theorem naturalIncidentPair_no_reverse (t : Lattice)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + t) ↔ Admitted n)
    (p r : Fin 5 × Fin 8) :
    naturalIncidentPair t p ≠ (naturalIncidentPair t r).swap := by
  have hOA := naturalRemoteOrigin_ne_A t hrec
  have hOB := naturalRemoteOrigin_ne_B t hrec
  have hOX := naturalRemoteOrigin_ne_X t hrec
  have hAB := naturalRemoteRing_disjoint t hrec
  have hAX := naturalRemoteA_ne_X t hrec
  have hBX := naturalRemoteB_ne_X t hrec
  rcases p with ⟨k,i⟩
  rcases r with ⟨l,j⟩
  intro he
  fin_cases k <;> fin_cases l
  · exact hOA j (congrArg Prod.fst he)
  · exact hOB j (congrArg Prod.fst he)
  · exact hOB j (congrArg Prod.fst he)
  · exact hOB j (congrArg Prod.fst he)
  · exact hOB (j+1) (congrArg Prod.fst he)
  · exact hOB i ((congrArg Prod.snd he)).symm
  · exact hAB i j (congrArg Prod.fst he)
  · exact hAB i j (congrArg Prod.fst he)
  · exact hAB i j (congrArg Prod.fst he)
  · exact hAB i (j+1) (congrArg Prod.fst he)
  · exact hOB i ((congrArg Prod.snd he)).symm
  · exact hAB (i+1) j (congrArg Prod.fst he)
  · exact hAB (i+1) j (congrArg Prod.fst he)
  · exact hAB (i+1) j (congrArg Prod.fst he)
  · exact hAB (i+1) (j+1) (congrArg Prod.fst he)
  · exact hAX j i ((congrArg Prod.fst he)).symm
  · exact hBX j i ((congrArg Prod.fst he)).symm
  · exact hBX j i ((congrArg Prod.fst he)).symm
  · exact hBX j i ((congrArg Prod.fst he)).symm
  · exact hBX (j+1) i ((congrArg Prod.fst he)).symm
  · exact hAX j i ((congrArg Prod.fst he)).symm
  · exact hBX j i ((congrArg Prod.fst he)).symm
  · exact hBX j i ((congrArg Prod.fst he)).symm
  · exact hBX j i ((congrArg Prod.fst he)).symm
  · exact hBX (j+1) i ((congrArg Prod.fst he)).symm

theorem naturalIncidentPair_card (t : Lattice)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + t) ↔ Admitted n) :
    (Finset.univ.image (naturalIncidentPair t)).card = 40 := by
  rw [Finset.card_image_of_injective _ (naturalIncidentPair_injective t hrec)]
  simp

/-- Global symmetric extension of an arbitrary forty-coordinate array.
Only the listed unordered edges have possibly nonzero coefficients. -/
@[expose] def naturalRealizedEdgeWeights (t : Lattice) (e : NaturalIncidentWeights)
    (u w : Vertex) : ℝ :=
  ∑ p : Fin 5 × Fin 8, if (u,w) = naturalIncidentPair t p ∨
    (w,u) = naturalIncidentPair t p then e p.1 p.2 else 0

theorem naturalRealizedEdgeWeights_symmetric (t : Lattice) (e : NaturalIncidentWeights)
    (u w : Vertex) :
    naturalRealizedEdgeWeights t e u w = naturalRealizedEdgeWeights t e w u := by
  unfold naturalRealizedEdgeWeights
  apply Finset.sum_congr rfl
  intro p _
  by_cases hu : (u,w) = naturalIncidentPair t p <;>
    by_cases hw : (w,u) = naturalIncidentPair t p <;> simp [hu,hw]

theorem naturalRealizedEdgeWeights_off (t : Lattice) (e : NaturalIncidentWeights)
    (u w : Vertex)
    (hn : ∀ p : Fin 5 × Fin 8, (u,w) ≠ naturalIncidentPair t p ∧
      (w,u) ≠ naturalIncidentPair t p) :
    naturalRealizedEdgeWeights t e u w = 0 := by
  unfold naturalRealizedEdgeWeights
  apply Finset.sum_eq_zero
  intro p _
  simp [(hn p).1,(hn p).2]

theorem naturalRealizedEdgeWeights_nonadjacent (t : Lattice)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + t) ↔ Admitted n)
    (e : NaturalIncidentWeights) (u w : Vertex) (hn : ¬ Adjacent u w) :
    naturalRealizedEdgeWeights t e u w = 0 := by
  apply naturalRealizedEdgeWeights_off
  intro p
  have ha := naturalIncidentPair_adjacent t hrec p
  constructor
  · intro he
    rw [← he] at ha
    exact hn ha
  · intro he
    rw [← he] at ha
    exact hn (adjacent_symm ha)

theorem naturalRealizedEdgeWeights_at (t : Lattice)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + t) ↔ Admitted n)
    (e : NaturalIncidentWeights) (p : Fin 5 × Fin 8) :
    naturalRealizedEdgeWeights t e (naturalIncidentPair t p).1 (naturalIncidentPair t p).2 =
      e p.1 p.2 := by
  unfold naturalRealizedEdgeWeights
  rw [Finset.sum_eq_single_of_mem p (Finset.mem_univ p)]
  · simp
  · intro r _ hr
    apply if_neg
    rintro (he | he)
    · apply hr
      apply naturalIncidentPair_injective t hrec
      exact he.symm
    · exact naturalIncidentPair_no_reverse t hrec r p he.symm

/-- Reading the realized edge weights recovers every arbitrary array. -/
theorem naturalRealizedEdgeWeights_read (t : Lattice)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + t) ↔ Admitted n)
    (e : NaturalIncidentWeights) :
    naturalReadIncidentWeights t (naturalRealizedEdgeWeights t e) = e := by
  funext k i
  fin_cases k
  · exact naturalRealizedEdgeWeights_at t hrec e (0,i)
  · exact naturalRealizedEdgeWeights_at t hrec e (1,i)
  · exact naturalRealizedEdgeWeights_at t hrec e (2,i)
  · exact naturalRealizedEdgeWeights_at t hrec e (3,i)
  · exact naturalRealizedEdgeWeights_at t hrec e (4,i)

/-- A positive global bound even when every local coefficient is zero. -/
@[expose] def naturalRealizedEdgeBound (e : NaturalIncidentWeights) : ℝ :=
  1 + ∑ p : Fin 5 × Fin 8, ‖e p.1 p.2‖

theorem naturalRealizedEdgeBound_pos (e : NaturalIncidentWeights) :
    0 < naturalRealizedEdgeBound e := by
  unfold naturalRealizedEdgeBound
  have hn : 0 ≤ ∑ p : Fin 5 × Fin 8, ‖e p.1 p.2‖ :=
    Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  linarith

theorem naturalRealizedEdgeWeights_bound (t : Lattice) (e : NaturalIncidentWeights)
    (u w : Vertex) :
    ‖naturalRealizedEdgeWeights t e u w‖ ≤ naturalRealizedEdgeBound e := by
  unfold naturalRealizedEdgeWeights naturalRealizedEdgeBound
  calc
    _ ≤ ∑ p : Fin 5 × Fin 8, ‖if (u,w) = naturalIncidentPair t p ∨
        (w,u) = naturalIncidentPair t p then e p.1 p.2 else 0‖ := norm_sum_le _ _
    _ ≤ ∑ p : Fin 5 × Fin 8, ‖e p.1 p.2‖ := by
      apply Finset.sum_le_sum
      intro p _
      split_ifs
      · exact le_rfl
      · rw [norm_zero]
        exact norm_nonneg _
    _ ≤ _ := by linarith

theorem naturalRealizedEdgeWeights_edge_bound (t : Lattice) (e : NaturalIncidentWeights)
    (u w : Vertex) (_ : Adjacent u w) :
    ‖naturalRealizedEdgeWeights t e u w‖ ≤ naturalRealizedEdgeBound e :=
  naturalRealizedEdgeWeights_bound t e u w

/-- Every local array is realized by a bounded symmetric edge function
on the entire graph, with zero weights on nonedges. -/
theorem naturalReadIncidentWeights_surjective (t : Lattice)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + t) ↔ Admitted n)
    (e : NaturalIncidentWeights) :
    ∃ (q : Vertex → Vertex → ℝ) (M : ℝ), 0 < M ∧
      (∀ u w, Adjacent u w → q u w = q w u) ∧
      (∀ u w, Adjacent u w → ‖q u w‖ ≤ M) ∧
      (∀ u w, ¬ Adjacent u w → q u w = 0) ∧ naturalReadIncidentWeights t q = e := by
  exact ⟨naturalRealizedEdgeWeights t e, naturalRealizedEdgeBound e,
    naturalRealizedEdgeBound_pos e,
    fun u w _ => naturalRealizedEdgeWeights_symmetric t e u w,
    naturalRealizedEdgeWeights_edge_bound t e,
    naturalRealizedEdgeWeights_nonadjacent t hrec e,
    naturalRealizedEdgeWeights_read t hrec e⟩

/-- The local adjacency cancellation space is exactly realized by
actual bounded symmetric full-space perturbations. -/
theorem naturalRealizedAdjacency_zero_iff (v : Vertex)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (e : NaturalIncidentWeights) :
    ‖naturalLeakageCoupling (naturalRemoteProjection v.val)
      (naturalWeightedAdjacency (naturalRealizedEdgeWeights v.val e)
        (naturalRealizedEdgeBound e) (naturalRealizedEdgeBound_pos e)
        (naturalRealizedEdgeWeights_edge_bound v.val e))‖ = 0 ↔
      e ∈ naturalAdjacencyCancellationSpace := by
  rw [naturalRemotePureAdjacency_cancellation_iff v hrec _
    (fun u w _ => naturalRealizedEdgeWeights_symmetric v.val e u w)]
  rw [naturalRealizedEdgeWeights_read v.val hrec e]
  rfl

/-- The local Laplacian cancellation space is exactly realized by
actual bounded symmetric full-space perturbations. -/
theorem naturalRealizedLaplacian_zero_iff (v : Vertex)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (e : NaturalIncidentWeights) :
    ‖naturalLeakageCoupling (naturalRemoteProjection v.val)
      (naturalWeightedLaplacian (naturalRealizedEdgeWeights v.val e)
        (naturalRealizedEdgeBound e) (naturalRealizedEdgeBound_pos e)
        (naturalRealizedEdgeWeights_edge_bound v.val e))‖ = 0 ↔
      e ∈ naturalLaplacianCancellationSpace := by
  rw [naturalRemotePureLaplacian_cancellation_iff v hrec _
    (fun u w _ => naturalRealizedEdgeWeights_symmetric v.val e u w)]
  rw [naturalRealizedEdgeWeights_read v.val hrec e]
  rfl

/-- Dimension of the actual local coefficient space of zero-coupling
adjacency perturbations, via its exact realization and readback. -/
theorem naturalRealizedAdjacency_finrank :
    Module.finrank ℝ naturalAdjacencyCancellationSpace = 17 :=
  naturalAdjacencyCancellation_finrank

theorem naturalRealizedLaplacian_finrank :
    Module.finrank ℝ naturalLaplacianCancellationSpace = 5 :=
  naturalLaplacianCancellation_finrank

end
end SpectralGeometry.AmmannBeenker
