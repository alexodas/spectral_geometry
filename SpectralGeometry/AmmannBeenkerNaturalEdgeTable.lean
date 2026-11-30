module

public import SpectralGeometry.AmmannBeenkerNaturalEdgeCancellationAlgebra

public section

/-!
# The scalar response table on the actual recurrent cell

The central and exterior contributions are obtained by summing over
the two actual ring supports. Extra neighbors of exterior vertices
need not be enumerated: they have zero input amplitude.
-/

namespace SpectralGeometry.AmmannBeenker

noncomputable section

open scoped Classical

local notation "A" => naturalRemoteFirstRing
local notation "B" => naturalRemoteSecondRing
local notation "X" => naturalRemoteOuterVertex
local notation "O" => (fun t : Lattice => patchTranslateVertex t origin)

theorem naturalOrigin_mem_sector : origin ∈ sector := by
  rw [← centralVertex_zero]
  exact centralVertex_mem_sector 0

theorem naturalOrigin_mem_neighborhood : origin ∈ naturalRingNeighborhood :=
  Finset.mem_union_left _ (by rw [← sector_eq_centralPatch]; exact naturalOrigin_mem_sector)

theorem naturalFirst_mem_neighborhood (i : Fin 8) :
    firstRingVertex i ∈ naturalRingNeighborhood :=
  Finset.mem_union_left _ (natural_firstRing_mem_patch i)

theorem naturalSecond_mem_neighborhood (i : Fin 8) :
    secondRingVertex i ∈ naturalRingNeighborhood :=
  Finset.mem_union_left _ (natural_secondRing_mem_patch i)

theorem naturalOuter_mem_neighborhood (i : Fin 8) :
    naturalOuterVertex i ∈ naturalRingNeighborhood :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)

theorem naturalRemoteOrigin_mem (t : Lattice) : O t ∈ naturalRemoteRingNeighborhood t :=
  Finset.mem_image.mpr ⟨origin, naturalOrigin_mem_neighborhood, rfl⟩

theorem naturalRemoteOuter_mem (t : Lattice) (i : Fin 8) :
    X t i ∈ naturalRemoteRingNeighborhood t :=
  Finset.mem_image.mpr ⟨naturalOuterVertex i, naturalOuter_mem_neighborhood i, rfl⟩

theorem naturalRemoteOrigin_ne_A (t : Lattice)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + t) ↔ Admitted n)
    (i : Fin 8) : O t ≠ A t i := by
  intro he
  have he' := naturalRingNeighborhood_translate_injective t hrec
    naturalOrigin_mem_neighborhood (naturalFirst_mem_neighborhood i) he
  rw [← centralVertex_zero, firstRingVertex] at he'
  have hn := congrArg Fin.val (centralVertex_injective he')
  change 0 = i.val + 1 at hn
  omega

theorem naturalRemoteOrigin_ne_B (t : Lattice)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + t) ↔ Admitted n)
    (i : Fin 8) : O t ≠ B t i := by
  intro he
  have he' := naturalRingNeighborhood_translate_injective t hrec
    naturalOrigin_mem_neighborhood (naturalSecond_mem_neighborhood i) he
  rw [← centralVertex_zero, secondRingVertex] at he'
  have hn := congrArg Fin.val (centralVertex_injective he')
  change 0 = i.val + 9 at hn
  omega

theorem naturalRemoteOrigin_ne_X (t : Lattice)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + t) ↔ Admitted n)
    (i : Fin 8) : O t ≠ X t i := by
  intro he
  have he' := naturalRingNeighborhood_translate_injective t hrec
    naturalOrigin_mem_neighborhood (naturalOuter_mem_neighborhood i) he
  exact naturalOuterVertex_not_sector i (he' ▸ naturalOrigin_mem_sector)

theorem naturalRemoteA_ne_X (t : Lattice)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + t) ↔ Admitted n)
    (i j : Fin 8) : A t i ≠ X t j := by
  intro he
  have he' := naturalRingNeighborhood_translate_injective t hrec
    (naturalFirst_mem_neighborhood i) (naturalOuter_mem_neighborhood j) he
  exact naturalOuterVertex_not_sector j (he' ▸ firstRing_mem_sector i)

theorem naturalRemoteB_ne_X (t : Lattice)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + t) ↔ Admitted n)
    (i j : Fin 8) : B t i ≠ X t j := by
  intro he
  have he' := naturalRingNeighborhood_translate_injective t hrec
    (naturalSecond_mem_neighborhood i) (naturalOuter_mem_neighborhood j) he
  exact naturalOuterVertex_not_sector j (he' ▸ secondRing_mem_sector i)

theorem naturalRemoteX_injective (t : Lattice)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + t) ↔ Admitted n) :
    Function.Injective (X t) := by
  intro i j he
  exact naturalOuterVertex_injective (naturalRingNeighborhood_translate_injective t hrec
    (naturalOuter_mem_neighborhood i) (naturalOuter_mem_neighborhood j) he)

theorem naturalRemoteA_injective (t : Lattice)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + t) ↔ Admitted n) :
    Function.Injective (A t) := by
  intro i j he
  exact firstRing_injective (naturalRingNeighborhood_translate_injective t hrec
    (naturalFirst_mem_neighborhood i) (naturalFirst_mem_neighborhood j) he)

theorem naturalRemoteB_injective (t : Lattice)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + t) ↔ Admitted n) :
    Function.Injective (B t) := by
  intro i j he
  exact secondRing_injective (naturalRingNeighborhood_translate_injective t hrec
    (naturalSecond_mem_neighborhood i) (naturalSecond_mem_neighborhood j) he)

theorem naturalRemoteNeighborhood_cases (t : Lattice) (w : Vertex)
    (hw : w ∈ naturalRemoteRingNeighborhood t) :
    w = O t ∨ (∃ i : Fin 8, w = A t i) ∨ (∃ i : Fin 8, w = B t i) ∨
      (∃ i : Fin 8, w = X t i) := by
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hw
  rcases Finset.mem_union.mp hz with hz | hz
  · rw [← sector_eq_centralPatch] at hz
    rcases mem_sector_cases hz with rfl | ⟨i,rfl⟩ | ⟨i,rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨i,rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i,rfl⟩))
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    exact Or.inr (Or.inr (Or.inr ⟨i,rfl⟩))

theorem naturalNeighbor_mem_symm (v w : Vertex) :
    v ∈ neighbors w ↔ w ∈ neighbors v := by
  rw [mem_neighbors_iff, mem_neighbors_iff]
  exact ⟨adjacent_symm, adjacent_symm⟩

/-- All relevant neighbor memberships, with both ring indices arbitrary. -/
theorem naturalRingNeighbor_memberships (t : Lattice)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + t) ↔ Admitted n)
    (i j : Fin 8) :
    (A t j ∈ neighbors (O t)) ∧
    (B t j ∉ neighbors (O t)) ∧
    (A t j ∉ neighbors (A t i)) ∧
    (B t j ∈ neighbors (A t i) ↔ j = i ∨ j = i + 7) ∧
    (A t j ∈ neighbors (B t i) ↔ j = i ∨ j = i + 1) ∧
    (B t j ∉ neighbors (B t i)) ∧
    (A t j ∉ neighbors (X t i)) ∧
    (B t j ∈ neighbors (X t i) ↔ j = i ∨ j = i + 1) := by
  have ha := naturalRemoteA_injective t hrec
  have hb := naturalRemoteB_injective t hrec
  have hx := naturalRemoteX_injective t hrec
  have hAB := naturalRemoteRing_disjoint t hrec
  have hOA := naturalRemoteOrigin_ne_A t hrec
  have hOB := naturalRemoteOrigin_ne_B t hrec
  have hOX := naturalRemoteOrigin_ne_X t hrec
  have hAX := naturalRemoteA_ne_X t hrec
  have hBX := naturalRemoteB_ne_X t hrec
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [naturalNeighbor_mem_symm, naturalRemoteFirstRing_neighbors t hrec]
    simp
  · rw [naturalNeighbor_mem_symm, naturalRemoteSecondRing_neighbors t hrec]
    simp [hOA, hOX]
  · rw [naturalRemoteFirstRing_neighbors t hrec]
    simp [Ne.symm (hOA j), hAB]
  · rw [naturalRemoteFirstRing_neighbors t hrec]
    simp [Ne.symm (hOB j), hb.eq_iff]
  · rw [naturalRemoteSecondRing_neighbors t hrec]
    simp [ha.eq_iff, hAX]
  · rw [naturalRemoteSecondRing_neighbors t hrec]
    simp [fun k => Ne.symm (hAB k j), hBX]
  · rw [naturalNeighbor_mem_symm, naturalRemoteFirstRing_neighbors t hrec]
    simp [Ne.symm (hOX i), fun k => Ne.symm (hBX k i)]
  · rw [naturalNeighbor_mem_symm, naturalRemoteSecondRing_neighbors t hrec]
    simp only [Finset.mem_insert, Finset.mem_singleton,
      Ne.symm (hAX j i), Ne.symm (hAX (j+1) i), false_or, hx.eq_iff]
    constructor
    · rintro (he | he)
      · exact Or.inl he.symm
      · exact Or.inr (by rw [he, naturalRing_prev_next] )
    · rintro (rfl | he)
      · exact Or.inl rfl
      · exact Or.inr (by rw [he, naturalRing_next_prev])

/-- Change from the actual neighbor sum to a finite sum over the active
ring indices. No hypothesis about the other neighbors is needed. -/
theorem naturalRingHopping_sum (q : Vertex → Vertex → ℝ)
    (R : Fin 8 → Vertex) (w : Vertex) :
    (∑ z ∈ neighbors w, q w z * naturalRingAmplitude R z) =
      ∑ i : Fin 8, if R i ∈ neighbors w then q w (R i) * naturalRingSign i else 0 := by
  classical
  unfold naturalRingAmplitude
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : R i ∈ neighbors w
  · rw [if_pos hi, Finset.sum_eq_single_of_mem (R i) hi]
    · simp
    · intro z _ hz
      simp [hz]
  · rw [if_neg hi]
    apply Finset.sum_eq_zero
    intro z hz
    have hn : z ≠ R i := fun he => hi (he ▸ hz)
    simp [hn]

theorem naturalTwoIndex_sum (f : Fin 8 → ℝ) (i j : Fin 8) (hne : i ≠ j) :
    (∑ k : Fin 8, if k = i ∨ k = j then f k else 0) = f i + f j := by
  classical
  have he : (∑ k ∈ ({i,j} : Finset (Fin 8)), (if k = i ∨ k = j then f k else 0)) =
      ∑ k : Fin 8, if k = i ∨ k = j then f k else 0 := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ hk
    exact if_neg (show ¬ (k = i ∨ k = j) from fun h => hk (by simpa using h))
  rw [← he, Finset.sum_insert (by simpa using hne), Finset.sum_singleton]
  simp

theorem naturalRing_ne_prev (i : Fin 8) : i ≠ i + 7 := (naturalRing_prev_ne i).symm

theorem naturalRing_ne_next (i : Fin 8) : i ≠ i + 1 := by
  fin_cases i <;> decide

/-- The five actual signed edge families (u,v,w,x,y). -/
@[expose] def naturalReadIncidentWeights (t : Lattice) (q : Vertex → Vertex → ℝ) :
    NaturalIncidentWeights :=
  ![fun i => q (O t) (A t i), fun i => q (A t i) (B t i),
    fun i => q (A t (i+1)) (B t i), fun i => q (X t i) (B t i),
    fun i => q (X t i) (B t (i+1))]

/-- Symmetry on actual edges suffices for using either orientation. -/
theorem naturalReadIncidentWeights_orientations (t : Lattice)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + t) ↔ Admitted n)
    (q : Vertex → Vertex → ℝ) (hs : ∀ v w, Adjacent v w → q v w = q w v)
    (i : Fin 8) :
    q (A t i) (B t (i+7)) = naturalReadIncidentWeights t q 2 (i+7) ∧
    q (B t i) (A t i) = naturalReadIncidentWeights t q 1 i ∧
    q (B t i) (A t (i+1)) = naturalReadIncidentWeights t q 2 i ∧
    q (A t i) (O t) = naturalReadIncidentWeights t q 0 i ∧
    q (B t i) (X t i) = naturalReadIncidentWeights t q 3 i ∧
    q (B t i) (X t (i+7)) = naturalReadIncidentWeights t q 4 (i+7) := by
  have ha := naturalRemoteFirstRing_neighbors t hrec i
  have hb := naturalRemoteSecondRing_neighbors t hrec i
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · change q (A t i) (B t (i+7)) = q (A t ((i+7)+1)) (B t (i+7))
    rw [naturalRing_prev_next]
  · change q (B t i) (A t i) = q (A t i) (B t i)
    apply hs
    apply (mem_neighbors_iff _ _).mp
    rw [hb]
    simp
  · change q (B t i) (A t (i+1)) = q (A t (i+1)) (B t i)
    apply hs
    apply (mem_neighbors_iff _ _).mp
    rw [hb]
    simp
  · change q (A t i) (O t) = q (O t) (A t i)
    apply hs
    apply (mem_neighbors_iff _ _).mp
    rw [ha]
    simp
  · change q (B t i) (X t i) = q (X t i) (B t i)
    apply hs
    apply (mem_neighbors_iff _ _).mp
    rw [hb]
    simp
  · change q (B t i) (X t (i+7)) = q (X t (i+7)) (B t ((i+7)+1))
    rw [naturalRing_prev_next]
    apply hs
    apply (mem_neighbors_iff _ _).mp
    rw [hb]
    simp

theorem naturalRingHopping_table (t : Lattice)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + t) ↔ Admitted n)
    (q : Vertex → Vertex → ℝ) (hs : ∀ v w, Adjacent v w → q v w = q w v)
    (i : Fin 8) :
    let e := naturalReadIncidentWeights t q
    (∑ z ∈ neighbors (O t), q (O t) z * naturalRingAmplitude (A t) z) = naturalCenterSum (e 0) ∧
    (∑ z ∈ neighbors (O t), q (O t) z * naturalRingAmplitude (B t) z) = 0 ∧
    (∑ z ∈ neighbors (A t i), q (A t i) z * naturalRingAmplitude (A t) z) = 0 ∧
    (∑ z ∈ neighbors (A t i), q (A t i) z * naturalRingAmplitude (B t) z) =
      naturalRingSign i * naturalCrossE e i ∧
    (∑ z ∈ neighbors (B t i), q (B t i) z * naturalRingAmplitude (A t) z) =
      naturalRingSign i * naturalCrossD e i ∧
    (∑ z ∈ neighbors (B t i), q (B t i) z * naturalRingAmplitude (B t) z) = 0 ∧
    (∑ z ∈ neighbors (X t i), q (X t i) z * naturalRingAmplitude (A t) z) = 0 ∧
    (∑ z ∈ neighbors (X t i), q (X t i) z * naturalRingAmplitude (B t) z) =
      naturalRingSign i * (e 3 i - e 4 i) := by
  dsimp only
  have hm j := naturalRingNeighbor_memberships t hrec i j
  have ho := naturalReadIncidentWeights_orientations t hrec q hs i
  simp only [naturalRingHopping_sum]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold naturalCenterSum
    apply Finset.sum_congr rfl
    intro j _
    rw [if_pos (hm j).1]
    change q (O t) (A t j) * naturalRingSign j = naturalRingSign j * q (O t) (A t j)
    ring
  · simp only [if_neg (hm _).2.1, Finset.sum_const_zero]
  · simp only [if_neg (hm _).2.2.1, Finset.sum_const_zero]
  · simp only [(hm _).2.2.2.1]
    rw [naturalTwoIndex_sum _ i (i+7) (naturalRing_ne_prev i), naturalRingSign_prev,
      ho.1]
    change q (A t i) (B t i) * naturalRingSign i +
      naturalReadIncidentWeights t q 2 (i+7) * -naturalRingSign i =
      naturalRingSign i * naturalCrossE (naturalReadIncidentWeights t q) i
    unfold naturalCrossE
    change _ = naturalRingSign i *
      (q (A t i) (B t i) - naturalReadIncidentWeights t q 2 (i+7))
    ring
  · simp only [(hm _).2.2.2.2.1]
    rw [naturalTwoIndex_sum _ i (i+1) (naturalRing_ne_next i), naturalRingSign_next,
      ho.2.1, ho.2.2.1]
    unfold naturalCrossD
    ring
  · simp only [if_neg (hm _).2.2.2.2.2.1, Finset.sum_const_zero]
  · simp only [if_neg (hm _).2.2.2.2.2.2.1, Finset.sum_const_zero]
  · simp only [(hm _).2.2.2.2.2.2.2]
    rw [naturalTwoIndex_sum _ i (i+1) (naturalRing_ne_next i), naturalRingSign_next]
    change _ = naturalRingSign i * (q (X t i) (B t i) - q (X t i) (B t (i+1)))
    ring

/-- The full scalar response before projection, at each of the 25 sites. -/
theorem naturalRingResponse_table (t : Lattice)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + t) ↔ Admitted n)
    (k : Vertex → ℝ) (q : Vertex → Vertex → ℝ)
    (hs : ∀ v w, Adjacent v w → q v w = q w v) (h : ℝ) (i : Fin 8) :
    let e := naturalReadIncidentWeights t q
    let f := naturalRingResponse k q h (A t)
    let g := naturalRingResponse k q h (B t)
    f (O t) = h * naturalCenterSum (e 0) ∧ g (O t) = 0 ∧
    f (A t i) = naturalRingSign i * k (A t i) ∧
    g (A t i) = h * naturalRingSign i * naturalCrossE e i ∧
    f (B t i) = h * naturalRingSign i * naturalCrossD e i ∧
    g (B t i) = naturalRingSign i * k (B t i) ∧
    f (X t i) = 0 ∧ g (X t i) = h * naturalRingSign i * (e 3 i - e 4 i) := by
  dsimp only
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := naturalRingHopping_table t hrec q hs i
  have ha := naturalRingAmplitude_at (A t) (naturalRemoteA_injective t hrec) i
  have hb := naturalRingAmplitude_at (B t) (naturalRemoteB_injective t hrec) i
  have hOA := naturalRingAmplitude_off (A t) (O t) (naturalRemoteOrigin_ne_A t hrec)
  have hOB := naturalRingAmplitude_off (B t) (O t) (naturalRemoteOrigin_ne_B t hrec)
  have hAB := naturalRingAmplitude_off (B t) (A t i) (naturalRemoteRing_disjoint t hrec i)
  have hBA := naturalRingAmplitude_off (A t) (B t i) (fun j => (naturalRemoteRing_disjoint t hrec j i).symm)
  have hXA := naturalRingAmplitude_off (A t) (X t i) (fun j => (naturalRemoteA_ne_X t hrec j i).symm)
  have hXB := naturalRingAmplitude_off (B t) (X t i) (fun j => (naturalRemoteB_ne_X t hrec j i).symm)
  unfold naturalRingResponse
  simp only [h1,h2,h3,h4,h5,h6,h7,h8,ha,hb,hOA,hOB,hAB,hBA,hXA,hXB,mul_zero,zero_add,add_zero]
  refine ⟨True.intro,True.intro,?_,?_,?_,?_,True.intro,?_⟩ <;> ring

/-- The signed projection means on the two active rings. -/
theorem naturalRingResponse_means (t : Lattice)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + t) ↔ Admitted n)
    (k : Vertex → ℝ) (q : Vertex → Vertex → ℝ)
    (hs : ∀ v w, Adjacent v w → q v w = q w v) (h : ℝ) :
    let e := naturalReadIncidentWeights t q
    let f := naturalRingResponse k q h (A t)
    let g := naturalRingResponse k q h (B t)
    naturalRingResponseMean (A t) f = naturalIndexMean (fun i => k (A t i)) ∧
    naturalRingResponseMean (B t) f = h * naturalIndexMean (naturalCrossD e) ∧
    naturalRingResponseMean (A t) g = h * naturalIndexMean (naturalCrossD e) ∧
    naturalRingResponseMean (B t) g = naturalIndexMean (fun i => k (B t i)) := by
  dsimp only
  have ht i := naturalRingResponse_table t hrec k q hs h i
  have hprod (i : Fin 8) (c : ℝ) : naturalRingSign i * (naturalRingSign i * c) = c := by
    calc
      _ = naturalRingSign i ^ 2 * c := by ring
      _ = _ := by rw [naturalRingSign_sq_eq_one,one_mul]
  have hprod' (i : Fin 8) (c : ℝ) :
      naturalRingSign i * (h * naturalRingSign i * c) = h * c := by
    calc
      _ = h * (naturalRingSign i ^ 2) * c := by ring
      _ = _ := by rw [naturalRingSign_sq_eq_one,mul_one]
  refine ⟨?_,?_,?_,?_⟩
  · unfold naturalRingResponseMean naturalIndexMean
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [(ht i).2.2.1,hprod]
  · unfold naturalRingResponseMean naturalIndexMean
    rw [show (∑ i, naturalRingSign i *
      naturalRingResponse k q h (A t) (B t i)) =
      h * ∑ i, naturalCrossD (naturalReadIncidentWeights t q) i from by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [(ht i).2.2.2.2.1,hprod']]
    ring
  · rw [naturalCrossMean_eq]
    unfold naturalRingResponseMean naturalIndexMean
    rw [show (∑ i, naturalRingSign i *
      naturalRingResponse k q h (B t) (A t i)) =
      h * ∑ i, naturalCrossE (naturalReadIncidentWeights t q) i from by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [(ht i).2.2.2.1,hprod']]
    ring
  · unfold naturalRingResponseMean naturalIndexMean
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [(ht i).2.2.2.2.2.1,hprod]

/-- Exact projected response table, with both diagonal and off-diagonal
deviations and the exterior cancellation. -/
theorem naturalRingResidual_table (t : Lattice)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + t) ↔ Admitted n)
    (k : Vertex → ℝ) (q : Vertex → Vertex → ℝ)
    (hs : ∀ v w, Adjacent v w → q v w = q w v) (h : ℝ) (i : Fin 8) :
    let e := naturalReadIncidentWeights t q
    let kA := fun j => k (A t j)
    let kB := fun j => k (B t j)
    let f := naturalRingResponseResidual (A t) (B t) (naturalRingResponse k q h (A t))
    let g := naturalRingResponseResidual (A t) (B t) (naturalRingResponse k q h (B t))
    f (O t) = h * naturalCenterSum (e 0) ∧ g (O t) = 0 ∧
    f (A t i) = naturalRingSign i * (kA i - naturalIndexMean kA) ∧
    g (A t i) = h * naturalRingSign i * (naturalCrossE e i - naturalIndexMean (naturalCrossD e)) ∧
    f (B t i) = h * naturalRingSign i * (naturalCrossD e i - naturalIndexMean (naturalCrossD e)) ∧
    g (B t i) = naturalRingSign i * (kB i - naturalIndexMean kB) ∧
    f (X t i) = 0 ∧ g (X t i) = h * naturalRingSign i * (e 3 i - e 4 i) := by
  dsimp only
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := naturalRingResponse_table t hrec k q hs h i
  obtain ⟨m1,m2,m3,m4⟩ := naturalRingResponse_means t hrec k q hs h
  have ha := naturalRingAmplitude_at (A t) (naturalRemoteA_injective t hrec) i
  have hb := naturalRingAmplitude_at (B t) (naturalRemoteB_injective t hrec) i
  have hOA := naturalRingAmplitude_off (A t) (O t) (naturalRemoteOrigin_ne_A t hrec)
  have hOB := naturalRingAmplitude_off (B t) (O t) (naturalRemoteOrigin_ne_B t hrec)
  have hAB := naturalRingAmplitude_off (B t) (A t i) (naturalRemoteRing_disjoint t hrec i)
  have hBA := naturalRingAmplitude_off (A t) (B t i) (fun j => (naturalRemoteRing_disjoint t hrec j i).symm)
  have hXA := naturalRingAmplitude_off (A t) (X t i) (fun j => (naturalRemoteA_ne_X t hrec j i).symm)
  have hXB := naturalRingAmplitude_off (B t) (X t i) (fun j => (naturalRemoteB_ne_X t hrec j i).symm)
  unfold naturalRingResponseResidual
  simp only [h1,h2,h3,h4,h5,h6,h7,h8,m1,m2,m3,m4,ha,hb,hOA,hOB,hAB,hBA,hXA,hXB,mul_zero,sub_zero]
  refine ⟨True.intro,True.intro,?_,?_,?_,?_,True.intro,True.intro⟩ <;> ring

/-- The actual full-space zero test is exactly the algebraic table. -/
theorem naturalRemoteWeighted_table_zero_iff (v : Vertex)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (k : Vertex → ℝ) (q : Vertex → Vertex → ℝ)
    (hs : ∀ v w, Adjacent v w → q v w = q w v) (h : ℝ)
    (P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (hP : ∀ x w, P x w = k w * x w + h * ∑ z ∈ neighbors w, q w z * x z) :
    ‖naturalLeakageCoupling (naturalRemoteProjection v.val) P‖ = 0 ↔
      naturalEdgeTableZero h (fun i => k (A v.val i)) (fun i => k (B v.val i))
        (naturalReadIncidentWeights v.val q) := by
  rw [naturalRemoteWeighted_coupling_zero_iff v hrec k q h P hP]
  have ht i := naturalRingResidual_table v.val hrec k q hs h i
  constructor
  · intro hz
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · exact ((ht 0).1).symm.trans (hz _ (naturalRemoteOrigin_mem v.val)).1
    · intro i
      exact ((ht i).2.2.1).symm.trans (hz _ (naturalRemoteFirstRing_mem_neighborhood v.val i)).1
    · intro i
      exact ((ht i).2.2.2.2.2.1).symm.trans (hz _ (naturalRemoteSecondRing_mem_neighborhood v.val i)).2
    · intro i
      exact ((ht i).2.2.2.2.1).symm.trans (hz _ (naturalRemoteSecondRing_mem_neighborhood v.val i)).1
    · intro i
      exact ((ht i).2.2.2.1).symm.trans (hz _ (naturalRemoteFirstRing_mem_neighborhood v.val i)).2
    · intro i
      exact ((ht i).2.2.2.2.2.2.2).symm.trans (hz _ (naturalRemoteOuter_mem v.val i)).2
  · rintro ⟨hz,ha,hb,hd,he,hf⟩ w hw
    rcases naturalRemoteNeighborhood_cases v.val w hw with rfl | ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩
    · exact ⟨(ht 0).1.trans hz,(ht 0).2.1⟩
    · exact ⟨(ht i).2.2.1.trans (ha i),(ht i).2.2.2.1.trans (he i)⟩
    · exact ⟨(ht i).2.2.2.2.1.trans (hd i),(ht i).2.2.2.2.2.1.trans (hb i)⟩
    · exact ⟨(ht i).2.2.2.2.2.2.1,(ht i).2.2.2.2.2.2.2.trans (hf i)⟩

theorem naturalRemoteWeighted_cancellation_iff (v : Vertex)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (k : Vertex → ℝ) (q : Vertex → Vertex → ℝ)
    (hs : ∀ v w, Adjacent v w → q v w = q w v) (h : ℝ) (hh : h ≠ 0)
    (P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (hP : ∀ x w, P x w = k w * x w + h * ∑ z ∈ neighbors w, q w z * x z) :
    ‖naturalLeakageCoupling (naturalRemoteProjection v.val) P‖ = 0 ↔
      naturalIndexConstant (fun i => k (A v.val i)) ∧
      naturalIndexConstant (fun i => k (B v.val i)) ∧
      naturalAdjacencyCancellation (naturalReadIncidentWeights v.val q) := by
  rw [naturalRemoteWeighted_table_zero_iff v hrec k q hs h P hP, naturalEdgeTableZero_iff h hh]

theorem naturalRemotePureAdjacency_cancellation_iff (v : Vertex)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (q : Vertex → Vertex → ℝ) (hs : ∀ v w, Adjacent v w → q v w = q w v)
    (M : ℝ) (hM : 0 < M) (hq : ∀ v w, Adjacent v w → ‖q v w‖ ≤ M) :
    ‖naturalLeakageCoupling (naturalRemoteProjection v.val)
      (naturalWeightedAdjacency q M hM hq)‖ = 0 ↔
      naturalAdjacencyCancellation (naturalReadIncidentWeights v.val q) := by
  rw [naturalRemoteWeighted_table_zero_iff v hrec (fun _ => 0) q hs 1 _
    (naturalWeightedAdjacency_diagonal_hopping q M hM hq)]
  exact naturalPureAdjacencyTableZero_iff _

end
end SpectralGeometry.AmmannBeenker
