module

public import SpectralGeometry.AmmannBeenkerNaturalWeightedEdges

public section

/-!
# Exact finite evaluation of full-space edge leakage

The oriented incident edge list counts each undirected edge once.
An explicit scalar response on the actual 25-vertex neighborhood
computes both columns of the complementary coupling. The construction
allows a diagonal term and either sign of the hopping term.
-/

namespace SpectralGeometry.AmmannBeenker

noncomputable section

open scoped Classical

@[expose] def naturalCentralFirstEdges : Finset (Vertex × Vertex) :=
  (Finset.univ.sigma (fun i : Fin 8 => neighbors (firstRingVertex i))).image
    (fun p => (firstRingVertex p.1, p.2))

theorem naturalCentralFirstEdges_card : naturalCentralFirstEdges.card = 24 := by
  have hi : Function.Injective
      (fun p : (Σ _ : Fin 8, Vertex) => (firstRingVertex p.1, p.2)) := by
    rintro ⟨i, u⟩ ⟨j, w⟩ h
    have hij := firstRing_injective (congrArg Prod.fst h)
    have huw := congrArg Prod.snd h
    cases hij
    cases huw
    rfl
  rw [naturalCentralFirstEdges, Finset.card_image_of_injective _ hi, Finset.card_sigma]
  simp [firstRing_degree]

theorem naturalCentralFirstEdges_mem (u w : Vertex) :
    (u,w) ∈ naturalCentralFirstEdges ↔
      (∃ i : Fin 8, u = firstRingVertex i) ∧ Adjacent u w := by
  constructor
  · intro hm
    obtain ⟨⟨i,z⟩, hi, he⟩ := Finset.mem_image.mp hm
    have hu : firstRingVertex i = u := congrArg Prod.fst he
    have hw : z = w := congrArg Prod.snd he
    subst u
    subst w
    exact ⟨⟨i,rfl⟩, (mem_neighbors_iff _ _).mp (Finset.mem_sigma.mp hi).2⟩
  · rintro ⟨⟨i,rfl⟩,ha⟩
    exact Finset.mem_image.mpr ⟨⟨i,w⟩,
      Finset.mem_sigma.mpr ⟨Finset.mem_univ _, (mem_neighbors_iff _ _).mpr ha⟩, rfl⟩

/-- All 24 first-ring incident edges plus the 16 second-ring boundary
edges; the common A--B edges are not counted a second time. -/
@[expose] def naturalCentralIncidentEdges : Finset (Vertex × Vertex) :=
  naturalCentralFirstEdges ∪ centralBoundaryEdges

theorem naturalCentralIncidentEdges_card : naturalCentralIncidentEdges.card = 40 := by
  have hd : Disjoint naturalCentralFirstEdges centralBoundaryEdges := by
    apply Finset.disjoint_left.mpr
    rintro ⟨u,w⟩ hu hw
    obtain ⟨⟨i,rfl⟩,ha⟩ := (naturalCentralFirstEdges_mem u w).mp hu
    exact (mem_centralBoundaryEdges _ _).mp hw |>.2.1
      (firstRing_neighbors_mem_sector i ha)
  rw [naturalCentralIncidentEdges, Finset.card_union_of_disjoint hd,
    naturalCentralFirstEdges_card, centralBoundaryEdges_card]

theorem naturalCentralIncidentEdges_endpoints (u w : Vertex)
    (he : (u,w) ∈ naturalCentralIncidentEdges) :
    u ∈ naturalRingNeighborhood ∧ w ∈ naturalRingNeighborhood := by
  rcases Finset.mem_union.mp he with h | h
  · obtain ⟨⟨i,rfl⟩,ha⟩ := (naturalCentralFirstEdges_mem u w).mp h
    exact ⟨Finset.mem_union_left _ (natural_firstRing_mem_patch i),
      Finset.mem_union_left _ (by rw [← sector_eq_centralPatch]; exact
        firstRing_neighbors_mem_sector i ha)⟩
  · obtain ⟨hu,hw,ha⟩ := (mem_centralBoundaryEdges u w).mp h
    obtain ⟨i,rfl⟩ := central_boundary_secondRing hu hw ha
    have hz : w ∈ neighbors (secondRingVertex i) \ sector :=
      Finset.mem_sdiff.mpr ⟨(mem_neighbors_iff _ _).mpr ha,hw⟩
    rw [naturalSecondRing_outside_neighbors] at hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    refine ⟨Finset.mem_union_left _ (natural_secondRing_mem_patch i), ?_⟩
    rcases hz with rfl | rfl
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i+7,Finset.mem_univ _,rfl⟩)

theorem naturalCentralIncidentEdges_covers (u w : Vertex)
    (hu : (∃ i : Fin 8, u = firstRingVertex i) ∨ (∃ i : Fin 8, u = secondRingVertex i))
    (ha : Adjacent u w) :
    (u,w) ∈ naturalCentralIncidentEdges ∨ (w,u) ∈ naturalCentralIncidentEdges := by
  rcases hu with h | ⟨i,rfl⟩
  · exact Or.inl (Finset.mem_union_left _ ((naturalCentralFirstEdges_mem _ _).mpr ⟨h,ha⟩))
  · by_cases hw : w ∈ sector
    · have h : w ∈ neighbors (secondRingVertex i) ∩ sector :=
        Finset.mem_inter.mpr ⟨(mem_neighbors_iff _ _).mpr ha,hw⟩
      rw [secondRing_inside_neighbors] at h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      have hA : ∃ j : Fin 8, w = firstRingVertex j := by
        rcases h with h | h
        · exact ⟨i,h⟩
        · exact ⟨i+1,h⟩
      exact Or.inr (Finset.mem_union_left _ ((naturalCentralFirstEdges_mem _ _).mpr
        ⟨hA,adjacent_symm ha⟩))
    · exact Or.inl (Finset.mem_union_right _ ((mem_centralBoundaryEdges _ _).mpr
        ⟨secondRing_mem_sector i,hw,ha⟩))

theorem naturalCentralIncidentEdges_no_reverse (u w : Vertex)
    (he : (u,w) ∈ naturalCentralIncidentEdges) :
    (w,u) ∉ naturalCentralIncidentEdges := by
  intro hr
  rcases Finset.mem_union.mp he with he | he <;>
    rcases Finset.mem_union.mp hr with hr | hr
  · obtain ⟨⟨i,rfl⟩,ha⟩ := (naturalCentralFirstEdges_mem _ _).mp he
    obtain ⟨⟨j,rfl⟩,_⟩ := (naturalCentralFirstEdges_mem _ _).mp hr
    exact firstRing_not_adjacent i j ha
  · obtain ⟨⟨i,rfl⟩,_⟩ := (naturalCentralFirstEdges_mem _ _).mp he
    exact ((mem_centralBoundaryEdges _ _).mp hr).2.1 (firstRing_mem_sector i)
  · obtain ⟨⟨i,rfl⟩,_⟩ := (naturalCentralFirstEdges_mem _ _).mp hr
    exact ((mem_centralBoundaryEdges _ _).mp he).2.1 (firstRing_mem_sector i)
  · exact ((mem_centralBoundaryEdges _ _).mp he).2.1
      ((mem_centralBoundaryEdges _ _).mp hr).1

@[expose] def naturalRemoteIncidentEdges (t : Lattice) : Finset (Vertex × Vertex) :=
  naturalCentralIncidentEdges.image
    (fun e => (patchTranslateVertex t e.1, patchTranslateVertex t e.2))

theorem naturalRemoteIncidentEdges_card (t : Lattice)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + t) ↔ Admitted n) :
    (naturalRemoteIncidentEdges t).card = 40 := by
  have hi : Set.InjOn
      (fun e : Vertex × Vertex => (patchTranslateVertex t e.1, patchTranslateVertex t e.2))
      (naturalCentralIncidentEdges : Set (Vertex × Vertex)) := by
    rintro ⟨u,w⟩ he ⟨u',w'⟩ he' h
    have h1 := naturalCentralIncidentEdges_endpoints u w he
    have h2 := naturalCentralIncidentEdges_endpoints u' w' he'
    exact Prod.ext
      (naturalRingNeighborhood_translate_injective t hrec h1.1 h2.1 (congrArg Prod.fst h))
      (naturalRingNeighborhood_translate_injective t hrec h1.2 h2.2 (congrArg Prod.snd h))
  rw [naturalRemoteIncidentEdges, Finset.card_image_of_injOn hi,
    naturalCentralIncidentEdges_card]

theorem naturalRemoteIncidentEdges_no_reverse (t : Lattice)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + t) ↔ Admitted n)
    (u w : Vertex) (he : (u,w) ∈ naturalRemoteIncidentEdges t) :
    (w,u) ∉ naturalRemoteIncidentEdges t := by
  intro hr
  obtain ⟨⟨a,b⟩,hab,h1⟩ := Finset.mem_image.mp he
  obtain ⟨⟨c,d⟩,hcd,h2⟩ := Finset.mem_image.mp hr
  have hAB := naturalCentralIncidentEdges_endpoints a b hab
  have hCD := naturalCentralIncidentEdges_endpoints c d hcd
  have hbc : b = c := naturalRingNeighborhood_translate_injective t hrec hAB.2 hCD.1
    ((congrArg Prod.snd h1).trans (congrArg Prod.fst h2).symm)
  have had : a = d := naturalRingNeighborhood_translate_injective t hrec hAB.1 hCD.2
    ((congrArg Prod.fst h1).trans (congrArg Prod.snd h2).symm)
  subst c
  subst d
  exact naturalCentralIncidentEdges_no_reverse a b hab hcd

set_option maxRecDepth 4096 in
/-- Complete incident edge coverage under the certified local translation. -/
theorem naturalRemoteIncidentEdges_covers (t : Lattice)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + t) ↔ Admitted n)
    (u w : Vertex)
    (hu : (∃ i : Fin 8, u = naturalRemoteFirstRing t i) ∨
      (∃ i : Fin 8, u = naturalRemoteSecondRing t i))
    (ha : Adjacent u w) :
    (u,w) ∈ naturalRemoteIncidentEdges t ∨ (w,u) ∈ naturalRemoteIncidentEdges t := by
  have hx : ∃ z : Vertex, z ∈ centralPatch ∧ u = patchTranslateVertex t z ∧
      ((∃ i : Fin 8, z = firstRingVertex i) ∨ (∃ i : Fin 8, z = secondRingVertex i)) := by
    rcases hu with ⟨i,hi⟩ | ⟨i,hi⟩
    · exact ⟨firstRingVertex i,natural_firstRing_mem_patch i,hi,Or.inl ⟨i,rfl⟩⟩
    · exact ⟨secondRingVertex i,natural_secondRing_mem_patch i,hi,Or.inr ⟨i,rfl⟩⟩
  obtain ⟨z,hz,huz,hzr⟩ := hx
  have hv := patchTranslateVertex_val t z (central_recurrence_admitted t hrec z hz)
  have hn := (mem_neighbors_iff u w).mpr ha
  obtain ⟨y,hy,hyw⟩ := (central_recurrence_neighbors_exact t hrec z u
    (mem_patchNeighborhoodLifts_self ((mem_centralPatch z).mp hz))
    (huz.symm ▸ hv) w).mp hn
  have hyl : y.val ∈ patchNeighborhoodLifts centralLifts :=
    neighbor_lift_mem_patchNeighborhood ((mem_centralPatch z).mp hz) hy
  have hyrec : y.val ∈ centralRecurrenceLifts := by
    change y.val ∈ patchNeighborhoodLifts (patchNeighborhoodLifts centralLifts)
    exact mem_patchNeighborhoodLifts_self (F := patchNeighborhoodLifts centralLifts) hyl
  have hwy : w = patchTranslateVertex t y := by
    apply Subtype.ext
    rw [patchTranslateVertex_val t y ((hrec y.val hyrec).mpr y.property)]
    exact hyw
  rcases naturalCentralIncidentEdges_covers z y hzr ((mem_neighbors_iff _ _).mp hy) with he | he
  · exact Or.inl (Finset.mem_image.mpr ⟨(z,y),he,Prod.ext huz.symm hwy.symm⟩)
  · exact Or.inr (Finset.mem_image.mpr ⟨(y,z),he,Prod.ext hwy.symm huz.symm⟩)

/-- The unnormalized alternating signs on a ring. -/
@[expose] def naturalRingSign (i : Fin 8) : ℝ :=
  if i.val % 2 = 0 then 1 else -1

@[expose] def naturalRingAmplitude (R : Fin 8 → Vertex) (w : Vertex) : ℝ :=
  ∑ i, if w = R i then naturalRingSign i else 0

theorem naturalRingAmplitude_at (R : Fin 8 → Vertex) (hR : Function.Injective R)
    (i : Fin 8) : naturalRingAmplitude R (R i) = naturalRingSign i := by
  unfold naturalRingAmplitude
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp
  · intro j _ hj
    have hn : R i ≠ R j := fun h => hj (hR h).symm
    simp [hn]

theorem naturalRingAmplitude_off (R : Fin 8 → Vertex) (w : Vertex)
    (hw : ∀ i, w ≠ R i) : naturalRingAmplitude R w = 0 := by
  unfold naturalRingAmplitude
  apply Finset.sum_eq_zero
  intro i _
  simp [hw i]

theorem naturalRingScale_sq : (1 / Real.sqrt (8 : ℝ)) ^ 2 = 1 / 8 := by
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)]
  norm_num

theorem naturalRingScale_ne : (1 / Real.sqrt (8 : ℝ)) ≠ 0 := by
  exact div_ne_zero one_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))

theorem naturalRemoteUnitA_amplitude (v : Vertex)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (w : Vertex) :
    naturalExchangeUnitA v w = (1 / Real.sqrt 8) *
      naturalRingAmplitude (naturalRemoteFirstRing v.val) w := by
  by_cases hw : ∃ i, w = naturalRemoteFirstRing v.val i
  · obtain ⟨i,rfl⟩ := hw
    rw [naturalRingAmplitude_at _ (naturalRemoteFirstRing_injective v hrec),
      naturalRemoteUnitA_ring v hrec]
    rfl
  · have hn : ∀ i, w ≠ naturalRemoteFirstRing v.val i := fun i hi => hw ⟨i,hi⟩
    rw [naturalRemoteUnitA_zero_off_ring v hrec w hn, naturalRingAmplitude_off _ w hn, mul_zero]

theorem naturalRemoteUnitB_amplitude (v : Vertex)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (w : Vertex) :
    naturalRemoteUnitB v w = (1 / Real.sqrt 8) *
      naturalRingAmplitude (naturalRemoteSecondRing v.val) w := by
  by_cases hw : ∃ i, w = naturalRemoteSecondRing v.val i
  · obtain ⟨i,rfl⟩ := hw
    rw [naturalRingAmplitude_at _ (naturalRemoteSecondRing_injective v hrec),
      naturalRemoteUnitB_ring v hrec]
    rfl
  · have hn : ∀ i, w ≠ naturalRemoteSecondRing v.val i := fun i hi => hw ⟨i,hi⟩
    rw [naturalRemoteUnitB_zero_off_ring v hrec w hn, naturalRingAmplitude_off _ w hn, mul_zero]

/-- k is the actual diagonal addition, including the weighted degree
in the Laplacian convention. h is the signed hopping factor. -/
@[expose] def naturalRingResponse (k : Vertex → ℝ) (q : Vertex → Vertex → ℝ)
    (h : ℝ) (R : Fin 8 → Vertex) (w : Vertex) : ℝ :=
  k w * naturalRingAmplitude R w +
    h * ∑ z ∈ neighbors w, q w z * naturalRingAmplitude R z

@[expose] def naturalRingResponseMean (R : Fin 8 → Vertex) (f : Vertex → ℝ) : ℝ :=
  (∑ i, naturalRingSign i * f (R i)) / 8

@[expose] def naturalRingResponseResidual (A B : Fin 8 → Vertex)
    (f : Vertex → ℝ) (w : Vertex) : ℝ :=
  f w - naturalRingResponseMean A f * naturalRingAmplitude A w -
    naturalRingResponseMean B f * naturalRingAmplitude B w

/-- Response to a normalized mode, using only the actual neighbor sum. -/
theorem naturalRingResponse_apply (k : Vertex → ℝ) (q : Vertex → Vertex → ℝ)
    (h : ℝ) (P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (hP : ∀ x w, P x w = k w * x w + h * ∑ z ∈ neighbors w, q w z * x z)
    (R : Fin 8 → Vertex) (a : TileHilbert Vertex)
    (ha : ∀ w, a w = (1 / Real.sqrt 8) * naturalRingAmplitude R w)
    (w : Vertex) :
    P a w = (1 / Real.sqrt 8) * naturalRingResponse k q h R w := by
  rw [hP]
  simp only [ha, naturalRingResponse]
  have hs : (∑ z ∈ neighbors w, q w z *
      ((1 / Real.sqrt 8) * naturalRingAmplitude R z)) =
      (1 / Real.sqrt 8) * ∑ z ∈ neighbors w, q w z * naturalRingAmplitude R z := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    ring
  rw [hs]
  ring

theorem naturalRingResponse_inner (R : Fin 8 → Vertex) (hR : Function.Injective R)
    (a y : TileHilbert Vertex) (f : Vertex → ℝ)
    (ha : ∀ w, a w = (1 / Real.sqrt 8) * naturalRingAmplitude R w)
    (hy : ∀ w, y w = (1 / Real.sqrt 8) * f w) :
    inner ℝ a y = naturalRingResponseMean R f := by
  have hz : ∀ w, (∀ i, w ≠ R i) → a w = 0 := by
    intro w hw
    rw [ha, naturalRingAmplitude_off R w hw, mul_zero]
  rw [naturalRing_inner_sum R hR a y hz, naturalRingResponseMean]
  calc
    (∑ i, a (R i) * y (R i)) = ∑ i, (naturalRingSign i * f (R i)) / 8 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [ha, hy, naturalRingAmplitude_at R hR]
      calc
        _ = (1 / Real.sqrt 8) ^ 2 * (naturalRingSign i * f (R i)) := by ring
        _ = _ := by rw [naturalRingScale_sq]; ring
    _ = _ := by rw [Finset.sum_div]

/-- This coordinate identity is valid at every vertex of the infinite graph. -/
theorem naturalRemoteWeighted_residual_apply (v : Vertex)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (k : Vertex → ℝ) (q : Vertex → Vertex → ℝ) (h : ℝ)
    (P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (hP : ∀ x w, P x w = k w * x w + h * ∑ z ∈ neighbors w, q w z * x z)
    (w : Vertex) :
    naturalRemoteResidualA v P w =
      (1 / Real.sqrt 8) * naturalRingResponseResidual
        (naturalRemoteFirstRing v.val) (naturalRemoteSecondRing v.val)
        (naturalRingResponse k q h (naturalRemoteFirstRing v.val)) w ∧
    naturalRemoteResidualB v P w =
      (1 / Real.sqrt 8) * naturalRingResponseResidual
        (naturalRemoteFirstRing v.val) (naturalRemoteSecondRing v.val)
        (naturalRingResponse k q h (naturalRemoteSecondRing v.val)) w := by
  let A := naturalRemoteFirstRing v.val
  let B := naturalRemoteSecondRing v.val
  let a := naturalExchangeUnitA v
  let b := naturalRemoteUnitB v
  have ha : ∀ z, a z = (1 / Real.sqrt 8) * naturalRingAmplitude A z :=
    naturalRemoteUnitA_amplitude v hrec
  have hb : ∀ z, b z = (1 / Real.sqrt 8) * naturalRingAmplitude B z :=
    naturalRemoteUnitB_amplitude v hrec
  have hPa := naturalRingResponse_apply k q h P hP A a ha
  have hPb := naturalRingResponse_apply k q h P hP B b hb
  have hAA := naturalRingResponse_inner A (naturalRemoteFirstRing_injective v hrec)
    a (P a) _ ha hPa
  have hAB := naturalRingResponse_inner A (naturalRemoteFirstRing_injective v hrec)
    a (P b) _ ha hPb
  have hBA := naturalRingResponse_inner B (naturalRemoteSecondRing_injective v hrec)
    b (P a) _ hb hPa
  have hBB := naturalRingResponse_inner B (naturalRemoteSecondRing_injective v hrec)
    b (P b) _ hb hPb
  change naturalRemoteResidualA v P w = (1 / Real.sqrt 8) *
    naturalRingResponseResidual A B (naturalRingResponse k q h A) w ∧
    naturalRemoteResidualB v P w = (1 / Real.sqrt 8) *
    naturalRingResponseResidual A B (naturalRingResponse k q h B) w
  constructor
  · unfold naturalRemoteResidualA
    rw [naturalProjectionComplement_apply, naturalRemoteProjection_unitAB]
    change (P a - (inner ℝ a (P a) • a + inner ℝ b (P a) • b)) w = _
    simp only [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_add, Pi.add_apply,
      lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hAA, hBA, hPa, ha, hb,
      naturalRingResponseResidual]
    ring
  · unfold naturalRemoteResidualB
    rw [naturalProjectionComplement_apply, naturalRemoteProjection_unitAB]
    change (P b - (inner ℝ a (P b) • a + inner ℝ b (P b) • b)) w = _
    simp only [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_add, Pi.add_apply,
      lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hAB, hBB, hPb, ha, hb,
      naturalRingResponseResidual]
    ring

theorem naturalRemoteFirstRing_mem_neighborhood (t : Lattice) (i : Fin 8) :
    naturalRemoteFirstRing t i ∈ naturalRemoteRingNeighborhood t :=
  Finset.mem_image.mpr ⟨firstRingVertex i,
    Finset.mem_union_left _ (natural_firstRing_mem_patch i), rfl⟩

theorem naturalRemoteSecondRing_mem_neighborhood (t : Lattice) (i : Fin 8) :
    naturalRemoteSecondRing t i ∈ naturalRemoteRingNeighborhood t :=
  Finset.mem_image.mpr ⟨secondRingVertex i,
    Finset.mem_union_left _ (natural_secondRing_mem_patch i), rfl⟩

theorem naturalRemoteIncidentEdges_endpoints (t : Lattice) (u w : Vertex)
    (he : (u,w) ∈ naturalRemoteIncidentEdges t) :
    u ∈ naturalRemoteRingNeighborhood t ∧ w ∈ naturalRemoteRingNeighborhood t := by
  obtain ⟨⟨a,b⟩,hab,h⟩ := Finset.mem_image.mp he
  have hm := naturalCentralIncidentEdges_endpoints a b hab
  exact ⟨Finset.mem_image.mpr ⟨a,hm.1,congrArg Prod.fst h⟩,
    Finset.mem_image.mpr ⟨b,hm.2,congrArg Prod.snd h⟩⟩

/-- For a vertex outside the certified neighborhood neither it nor its
neighbors can carry either ring amplitude. -/
theorem naturalRemoteWeighted_response_off (v : Vertex)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (k : Vertex → ℝ) (q : Vertex → Vertex → ℝ) (h : ℝ)
    (w : Vertex) (hw : w ∉ naturalRemoteRingNeighborhood v.val) :
    naturalRingResponse k q h (naturalRemoteFirstRing v.val) w = 0 ∧
    naturalRingResponse k q h (naturalRemoteSecondRing v.val) w = 0 := by
  have hA : ∀ i, w ≠ naturalRemoteFirstRing v.val i :=
    fun i hi => hw (hi.symm ▸ naturalRemoteFirstRing_mem_neighborhood v.val i)
  have hB : ∀ i, w ≠ naturalRemoteSecondRing v.val i :=
    fun i hi => hw (hi.symm ▸ naturalRemoteSecondRing_mem_neighborhood v.val i)
  have hn (z : Vertex) (hz : z ∈ neighbors w)
      (hs : (∃ i : Fin 8, z = naturalRemoteFirstRing v.val i) ∨
        (∃ i : Fin 8, z = naturalRemoteSecondRing v.val i)) : False := by
    rcases naturalRemoteIncidentEdges_covers v.val hrec z w hs
      (adjacent_symm ((mem_neighbors_iff _ _).mp hz)) with he | he
    · exact hw (naturalRemoteIncidentEdges_endpoints _ _ _ he).2
    · exact hw (naturalRemoteIncidentEdges_endpoints _ _ _ he).1
  constructor
  · unfold naturalRingResponse
    rw [naturalRingAmplitude_off _ w hA, mul_zero, zero_add]
    have hs : (∑ z ∈ neighbors w, q w z *
        naturalRingAmplitude (naturalRemoteFirstRing v.val) z) = 0 := by
      apply Finset.sum_eq_zero
      intro z hz
      rw [naturalRingAmplitude_off _ z (fun i hi => hn z hz (Or.inl ⟨i,hi⟩)), mul_zero]
    rw [hs,mul_zero]
  · unfold naturalRingResponse
    rw [naturalRingAmplitude_off _ w hB, mul_zero, zero_add]
    have hs : (∑ z ∈ neighbors w, q w z *
        naturalRingAmplitude (naturalRemoteSecondRing v.val) z) = 0 := by
      apply Finset.sum_eq_zero
      intro z hz
      rw [naturalRingAmplitude_off _ z (fun i hi => hn z hz (Or.inr ⟨i,hi⟩)), mul_zero]
    rw [hs,mul_zero]

theorem naturalRemoteWeighted_formula_off (v : Vertex)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (k : Vertex → ℝ) (q : Vertex → Vertex → ℝ) (h : ℝ)
    (w : Vertex) (hw : w ∉ naturalRemoteRingNeighborhood v.val) :
    naturalRingResponseResidual (naturalRemoteFirstRing v.val) (naturalRemoteSecondRing v.val)
      (naturalRingResponse k q h (naturalRemoteFirstRing v.val)) w = 0 ∧
    naturalRingResponseResidual (naturalRemoteFirstRing v.val) (naturalRemoteSecondRing v.val)
      (naturalRingResponse k q h (naturalRemoteSecondRing v.val)) w = 0 := by
  obtain ⟨ha,hb⟩ := naturalRemoteWeighted_response_off v hrec k q h w hw
  have hA : naturalRingAmplitude (naturalRemoteFirstRing v.val) w = 0 :=
    naturalRingAmplitude_off _ w (fun i hi => hw
      (hi.symm ▸ naturalRemoteFirstRing_mem_neighborhood v.val i))
  have hB : naturalRingAmplitude (naturalRemoteSecondRing v.val) w = 0 :=
    naturalRingAmplitude_off _ w (fun i hi => hw
      (hi.symm ▸ naturalRemoteSecondRing_mem_neighborhood v.val i))
  simp only [naturalRingResponseResidual,ha,hb,hA,hB,mul_zero,sub_zero,and_self]

/-- An exact finite test for zero coupling, not a sufficient-only bound. -/
theorem naturalRemoteWeighted_coupling_zero_iff (v : Vertex)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (k : Vertex → ℝ) (q : Vertex → Vertex → ℝ) (h : ℝ)
    (P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (hP : ∀ x w, P x w = k w * x w + h * ∑ z ∈ neighbors w, q w z * x z) :
    ‖naturalLeakageCoupling (naturalRemoteProjection v.val) P‖ = 0 ↔
      ∀ w ∈ naturalRemoteRingNeighborhood v.val,
        naturalRingResponseResidual (naturalRemoteFirstRing v.val) (naturalRemoteSecondRing v.val)
          (naturalRingResponse k q h (naturalRemoteFirstRing v.val)) w = 0 ∧
        naturalRingResponseResidual (naturalRemoteFirstRing v.val) (naturalRemoteSecondRing v.val)
          (naturalRingResponse k q h (naturalRemoteSecondRing v.val)) w = 0 := by
  rw [naturalRemoteLeakageCoupling_zero_iff v hrec P]
  constructor
  · rintro ⟨ha,hb⟩ w _
    obtain ⟨h1,h2⟩ := naturalRemoteWeighted_residual_apply v hrec k q h P hP w
    rw [ha] at h1
    rw [hb] at h2
    change 0 = _ at h1 h2
    exact ⟨(mul_eq_zero.mp h1.symm).resolve_left naturalRingScale_ne,
      (mul_eq_zero.mp h2.symm).resolve_left naturalRingScale_ne⟩
  · intro hf
    have hall w := if hw : w ∈ naturalRemoteRingNeighborhood v.val then hf w hw
      else naturalRemoteWeighted_formula_off v hrec k q h w hw
    constructor
    · apply lp.ext
      funext w
      rw [(naturalRemoteWeighted_residual_apply v hrec k q h P hP w).1,
        (hall w).1,mul_zero]
      rfl
    · apply lp.ext
      funext w
      rw [(naturalRemoteWeighted_residual_apply v hrec k q h P hP w).2,
        (hall w).2,mul_zero]
      rfl

/-- Evaluate any finite-support inner product from its scaled scalar
coordinates on the actual neighborhood. -/
theorem naturalWeighted_finite_inner (F : Finset Vertex) (r s : TileHilbert Vertex)
    (f g : Vertex → ℝ)
    (hr : ∀ w, r w = (1 / Real.sqrt 8) * f w)
    (hs : ∀ w, s w = (1 / Real.sqrt 8) * g w)
    (hf : ∀ w, w ∉ F → f w = 0) :
    inner ℝ r s = (∑ w ∈ F, f w * g w) / 8 := by
  have hz : ∀ w, w ∉ F → r w = 0 := by
    intro w hw
    rw [hr,hf w hw,mul_zero]
  rw [inner_eq_sum_of_finite_support F r s hz]
  calc
    (∑ w ∈ F, r w * s w) = ∑ w ∈ F, (f w * g w) / 8 := by
      apply Finset.sum_congr rfl
      intro w _
      rw [hr,hs]
      calc
        _ = (1 / Real.sqrt 8) ^ 2 * (f w * g w) := by ring
        _ = _ := by rw [naturalRingScale_sq]; ring
    _ = _ := by rw [Finset.sum_div]

/-- The exact Gram entries as finite sums of explicit real scalar
responses. No finite-dimensional approximation of the operator is used. -/
theorem naturalRemoteWeighted_coupling_sq (v : Vertex)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (k : Vertex → ℝ) (q : Vertex → Vertex → ℝ) (h : ℝ)
    (P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (hP : ∀ x w, P x w = k w * x w + h * ∑ z ∈ neighbors w, q w z * x z) :
    let F := naturalRemoteRingNeighborhood v.val
    let A := naturalRemoteFirstRing v.val
    let B := naturalRemoteSecondRing v.val
    let f := naturalRingResponseResidual A B (naturalRingResponse k q h A)
    let g := naturalRingResponseResidual A B (naturalRingResponse k q h B)
    ‖naturalLeakageCoupling (naturalRemoteProjection v.val) P‖ ^ 2 =
      naturalGramTop ((∑ w ∈ F, f w * f w) / 8)
        ((∑ w ∈ F, g w * g w) / 8) ((∑ w ∈ F, f w * g w) / 8) := by
  dsimp only
  let F := naturalRemoteRingNeighborhood v.val
  let A := naturalRemoteFirstRing v.val
  let B := naturalRemoteSecondRing v.val
  let f := naturalRingResponseResidual A B (naturalRingResponse k q h A)
  let g := naturalRingResponseResidual A B (naturalRingResponse k q h B)
  let r := naturalRemoteResidualA v P
  let s := naturalRemoteResidualB v P
  have hr w := (naturalRemoteWeighted_residual_apply v hrec k q h P hP w).1
  have hs w := (naturalRemoteWeighted_residual_apply v hrec k q h P hP w).2
  have hf w hw := (naturalRemoteWeighted_formula_off v hrec k q h w hw).1
  have hg w hw := (naturalRemoteWeighted_formula_off v hrec k q h w hw).2
  have hrr := naturalWeighted_finite_inner F r r f f hr hr hf
  have hss := naturalWeighted_finite_inner F s s g g hs hs hg
  have hrs := naturalWeighted_finite_inner F r s f g hr hs hf
  rw [real_inner_self_eq_norm_sq] at hrr hss
  rw [naturalRemoteLeakageCoupling_gram v hrec P]
  change naturalGramTop (‖r‖ ^ 2) (‖s‖ ^ 2) (inner ℝ r s) = _
  rw [hrr,hss,hrs]

/-- Signed effective diagonal for the Laplacian convention. -/
@[expose] def naturalWeightedDegree (q : Vertex → Vertex → ℝ) (w : Vertex) : ℝ :=
  ∑ z ∈ neighbors w, q w z

theorem naturalWeightedLaplacian_diagonal_hopping (q : Vertex → Vertex → ℝ)
    (M : ℝ) (hM : 0 < M) (hq : ∀ v w, Adjacent v w → ‖q v w‖ ≤ M)
    (x : TileHilbert Vertex) (w : Vertex) :
    naturalWeightedLaplacian q M hM hq x w =
      naturalWeightedDegree q w * x w + (-1 : ℝ) * ∑ z ∈ neighbors w, q w z * x z := by
  rw [naturalWeightedLaplacian_apply, naturalWeightedDegree, Finset.sum_mul]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

theorem naturalWeightedAdjacency_diagonal_hopping (q : Vertex → Vertex → ℝ)
    (M : ℝ) (hM : 0 < M) (hq : ∀ v w, Adjacent v w → ‖q v w‖ ≤ M)
    (x : TileHilbert Vertex) (w : Vertex) :
    naturalWeightedAdjacency q M hM hq x w =
      (fun _ : Vertex => (0 : ℝ)) w * x w + 1 * ∑ z ∈ neighbors w, q w z * x z := by
  rw [naturalWeightedAdjacency_apply]
  simp

/-- Onsite plus hopping realizes the diagonal-hopping coordinate law. -/
theorem naturalCombinedAdjacency_apply (p : Vertex → ℝ) (q : Vertex → Vertex → ℝ)
    (N M : ℝ) (hN : 0 < N) (hM : 0 < M)
    (hp : ∀ w, ‖p w‖ ≤ N) (hq : ∀ v w, Adjacent v w → ‖q v w‖ ≤ M)
    (x : TileHilbert Vertex) (w : Vertex) :
    (naturalOnsiteMultiplier p N hN hp + naturalWeightedAdjacency q M hM hq) x w =
      p w * x w + 1 * ∑ z ∈ neighbors w, q w z * x z := by
  simp only [ContinuousLinearMap.add_apply, lp.coeFn_add, Pi.add_apply,
    naturalOnsiteMultiplier_apply, naturalWeightedAdjacency_apply, one_mul]

theorem naturalCombinedLaplacian_apply (p : Vertex → ℝ) (q : Vertex → Vertex → ℝ)
    (N M : ℝ) (hN : 0 < N) (hM : 0 < M)
    (hp : ∀ w, ‖p w‖ ≤ N) (hq : ∀ v w, Adjacent v w → ‖q v w‖ ≤ M)
    (x : TileHilbert Vertex) (w : Vertex) :
    (naturalOnsiteMultiplier p N hN hp + naturalWeightedLaplacian q M hM hq) x w =
      (p w + naturalWeightedDegree q w) * x w +
        (-1 : ℝ) * ∑ z ∈ neighbors w, q w z * x z := by
  simp only [ContinuousLinearMap.add_apply, lp.coeFn_add, Pi.add_apply,
    naturalOnsiteMultiplier_apply, naturalWeightedLaplacian_diagonal_hopping]
  ring

end
end SpectralGeometry.AmmannBeenker
