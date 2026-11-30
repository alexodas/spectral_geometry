module

public import SpectralGeometry.AmmannBeenkerNaturalProtectedCellDensity

public section

/-!
# Quantitative protection against defects on graph edges

An edge of the actual Ammann--Beenker graph cannot meet two cells whose
complete candidate neighborhoods are disjoint. Count defective edges,
rather than their two endpoints, and retain exact finite-support protection.
-/

namespace SpectralGeometry.AmmannBeenker

noncomputable section

open Set
open scoped Classical

/-- Endpoints of a finite list of defective graph edges. Edge pairs
may be oriented; counting both orientations only weakens the bound. -/
@[expose] def naturalEdgeDefectVertices (E : Finset (Vertex × Vertex)) : Finset Vertex :=
  E.biUnion (fun e => {e.1, e.2})

theorem mem_naturalEdgeDefectVertices (E : Finset (Vertex × Vertex)) (u : Vertex) :
    u ∈ naturalEdgeDefectVertices E ↔ ∃ e ∈ E, u = e.1 ∨ u = e.2 := by
  classical
  simp [naturalEdgeDefectVertices, Finset.mem_biUnion]

/-- Count edges with at least one endpoint inside the closed disk,
including edges crossing its boundary. -/
@[expose] def naturalLocalEdgeDefectCount (E : Finset (Vertex × Vertex)) (R : ℝ) : ℕ :=
  (E.filter (fun e => ‖position e.1‖ ≤ R ∨ ‖position e.2‖ ≤ R)).card

set_option maxRecDepth 4096 in
/-- Disjoint complete candidate neighborhoods forbid even a single
graph edge between the actual cell vertex sets. -/
theorem naturalRemoteCell_no_cross_edge
    (v w : Vertex)
    (hv : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (hw : ∀ n ∈ centralRecurrenceLifts, Admitted (n + w.val) ↔ Admitted n)
    (hdis : ∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
      n + v.val ≠ m + w.val)
    (p q : Vertex) (hp : p ∈ naturalRemoteCell v.val)
    (hq : q ∈ naturalRemoteCell w.val) : ¬ Adjacent p q := by
  obtain ⟨a, ha, he⟩ := (naturalRemoteCell_mem_iff v.val hv p).mp hp
  obtain ⟨b, hb, he'⟩ := (naturalRemoteCell_mem_iff w.val hw q).mp hq
  have ha' := (mem_centralPatch a).mp ha
  have hb' := centralLifts_mem_recurrence ((mem_centralPatch b).mp hb)
  rintro ⟨i, h | h⟩
  · have hm : a.val + basis i ∈ centralRecurrenceLifts :=
      mem_patchNeighborhoodLifts_self (F := patchNeighborhoodLifts centralLifts)
        (mem_patchNeighborhoodLifts_add ha' i)
    apply hdis (a.val + basis i) hm b.val hb'
    rw [← he', h, he]
    abel
  · have hm : a.val - basis i ∈ centralRecurrenceLifts :=
      mem_patchNeighborhoodLifts_self (F := patchNeighborhoodLifts centralLifts)
        (mem_patchNeighborhoodLifts_sub ha' i)
    apply hdis (a.val - basis i) hm b.val hb'
    rw [← he', h, he]
    abel

set_option maxRecDepth 4096 in
private theorem edge_meets_at_most_one_cell
    (v w : Vertex)
    (hv : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (hw : ∀ n ∈ centralRecurrenceLifts, Admitted (n + w.val) ↔ Admitted n)
    (hdis : ∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
      n + v.val ≠ m + w.val)
    (e : Vertex × Vertex) (he : Adjacent e.1 e.2)
    (h₁ : e.1 ∈ naturalRemoteCell v.val ∨ e.2 ∈ naturalRemoteCell v.val) :
    ¬ (e.1 ∈ naturalRemoteCell w.val ∨ e.2 ∈ naturalRemoteCell w.val) := by
  intro h₂
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · exact naturalRemoteCell_disjoint_of_lift_separation v w hv hw hdis _ h₁ h₂
  · exact naturalRemoteCell_no_cross_edge v w hv hw hdis _ _ h₁ h₂ he
  · exact naturalRemoteCell_no_cross_edge v w hv hw hdis _ _ h₁ h₂
      (adjacent_symm he)
  · exact naturalRemoteCell_disjoint_of_lift_separation v w hv hw hdis _ h₁ h₂

/-- Keep the filter and its cardinality proof within the same generic
lemma; only the existential family certificate crosses module boundaries. -/
private theorem exists_disjoint_family_defect_free
    {I V : Type*} (S : Finset I) (F : Finset V) (cell : I → Finset V)
    (hdis : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ w ∈ cell i, w ∉ cell j) :
    ∃ T : Finset I, T ⊆ S ∧ S.card - F.card ≤ T.card ∧
      (∀ i ∈ T, ∀ w ∈ F, w ∉ cell i) := by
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
  refine ⟨S.filter p, Finset.filter_subset _ _, ?_, ?_⟩
  · omega
  · intro i hi
    exact (Finset.mem_filter.mp hi).2

set_option maxRecDepth 4096 in
/-- Each defective edge can remove at most one selected cell. Only
edges incident to the containing disk are counted. The resulting
family avoids every endpoint of the full finite edge set. -/
theorem natural_protected_edge_packing_square
    (E : Finset (Vertex × Vertex)) (hE : ∀ e ∈ E, Adjacent e.1 e.2)
    (D : ℝ) (hD : 0 ≤ D) (k : ℕ) :
    ∃ T : Finset Vertex,
      k * k ≤ T.card + naturalLocalEdgeDefectCount E (naturalProtectedPackingRadius D k) ∧
      naturalProtectedFamilyInDisk (naturalEdgeDefectVertices E) T D
        (naturalProtectedPackingRadius D k) := by
  classical
  obtain ⟨S, hs, hp, hdis⟩ := natural_recurrent_packing_square D hD k
  let R := naturalProtectedPackingRadius D k
  let G := E.filter (fun e => ‖position e.1‖ ≤ R ∨ ‖position e.2‖ ≤ R)
  let hits : Vertex → Finset (Vertex × Vertex) := fun v =>
    E.filter (fun e => e.1 ∈ naturalRemoteCell v.val ∨ e.2 ∈ naturalRemoteCell v.val)
  have hsep : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → ∀ e ∈ hits v, e ∉ hits w := by
    intro v hv w hw hne e he he'
    have h₁ := Finset.mem_filter.mp he
    have h₂ := Finset.mem_filter.mp he'
    exact edge_meets_at_most_one_cell v w (hp v hv).2.1 (hp w hw).2.1
      (hdis v hv w hw hne).2 e (hE e h₁.1) h₁.2 h₂.2
  obtain ⟨T, hsub, hc, hfree⟩ := exists_disjoint_family_defect_free S G hits hsep
  have havoid (v : Vertex) (hv : v ∈ T)
      (u : Vertex) (hu : u ∈ naturalEdgeDefectVertices E) :
      u ∉ naturalRemoteCell v.val := by
    intro hmem
    obtain ⟨e, he, heq⟩ := (mem_naturalEdgeDefectVertices E u).mp hu
    obtain ⟨a, ha, hval⟩ :=
      (naturalRemoteCell_mem_iff v.val (hp v (hsub hv)).2.1 u).mp hmem
    have hb : ‖position u‖ ≤ R := by
      change ‖physical u.val‖ ≤ R
      rw [hval]
      exact (hp v (hsub hv)).2.2 a.val
        (centralLifts_mem_recurrence ((mem_centralPatch a).mp ha))
    have hG : e ∈ G := by
      apply Finset.mem_filter.mpr
      refine ⟨he, ?_⟩
      rcases heq with h | h
      · exact Or.inl (h ▸ hb)
      · exact Or.inr (h ▸ hb)
    have hhit : e ∈ hits v := by
      apply Finset.mem_filter.mpr
      refine ⟨he, ?_⟩
      rcases heq with h | h
      · exact Or.inl (h ▸ hmem)
      · exact Or.inr (h ▸ hmem)
    exact hfree v hv e hG hhit
  have hcount : k * k ≤ T.card + G.card := by omega
  refine ⟨T, hcount, ?_, ?_, ?_⟩
  · intro v hv
    exact ⟨(hp v (hsub hv)).1, (hp v (hsub hv)).2.1,
      (hp v (hsub hv)).2.2, havoid v hv⟩
  · intro v hv w hw hne
    exact hdis v (hsub hv) w (hsub hw) hne
  · intro P hP x
    exact naturalLocalizedDefect_family_annihilation (naturalEdgeDefectVertices E) T P hP
      (fun v hv => (hp v (hsub hv)).2.1) havoid x

set_option maxRecDepth 4096 in
/-- Mixed onsite and edge defects: charge at most one selected cell
per onsite defect or actual defective graph edge incident to the disk.
The full support is the union of the onsite set and the edge endpoints. -/
theorem natural_protected_mixed_packing_square
    (F : Finset Vertex) (E : Finset (Vertex × Vertex))
    (hE : ∀ e ∈ E, Adjacent e.1 e.2)
    (D : ℝ) (hD : 0 ≤ D) (k : ℕ) :
    ∃ T : Finset Vertex,
      k * k ≤ T.card + naturalLocalDefectCount F (naturalProtectedPackingRadius D k) +
        naturalLocalEdgeDefectCount E (naturalProtectedPackingRadius D k) ∧
      naturalProtectedFamilyInDisk (F ∪ naturalEdgeDefectVertices E) T D
        (naturalProtectedPackingRadius D k) := by
  classical
  let R := naturalProtectedPackingRadius D k
  obtain ⟨S, hc, hp⟩ := natural_protected_edge_packing_square E hE D hD k
  let G := F.filter (fun w => ‖position w‖ ≤ R)
  obtain ⟨T, hsub, hcount, hT, _, _⟩ :=
    naturalDefectFreeFamily_quantitative_protection G S
      (fun v hv => ⟨(hp.1 v hv).1, (hp.1 v hv).2.1⟩)
      (fun v hv w hw hne => (hp.2.1 v hv w hw hne).2)
  have havoid (v : Vertex) (hv : v ∈ T) (u : Vertex)
      (hu : u ∈ F ∪ naturalEdgeDefectVertices E) :
      u ∉ naturalRemoteCell v.val := by
    rcases Finset.mem_union.mp hu with hu | hu
    · intro hmem
      obtain ⟨a, ha, he⟩ :=
        (naturalRemoteCell_mem_iff v.val (hT v hv).2.1 u).mp hmem
      have hb : ‖position u‖ ≤ R := by
        change ‖physical u.val‖ ≤ R
        rw [he]
        exact (hp.1 v (hsub hv)).2.2.1 a.val
          (centralLifts_mem_recurrence ((mem_centralPatch a).mp ha))
      exact (hT v hv).2.2 u (Finset.mem_filter.mpr ⟨hu, hb⟩) hmem
    · exact (hp.1 v (hsub hv)).2.2.2 u hu
  change S.card - naturalLocalDefectCount F (naturalProtectedPackingRadius D k) ≤
    T.card at hcount
  have hsum : S.card ≤ T.card + naturalLocalDefectCount F (naturalProtectedPackingRadius D k) := by
    omega
  have htotal : k * k ≤ T.card + naturalLocalDefectCount F (naturalProtectedPackingRadius D k) +
      naturalLocalEdgeDefectCount E (naturalProtectedPackingRadius D k) :=
    hc.trans (Nat.add_le_add_right hsum _)
  refine ⟨T, htotal, ?_, ?_, ?_⟩
  · intro v hv
    exact ⟨(hT v hv).1, (hT v hv).2.1,
      (hp.1 v (hsub hv)).2.2.1, havoid v hv⟩
  · intro v hv w hw hne
    exact hp.2.1 v (hsub hv) w (hsub hw) hne
  · intro P hP x
    exact naturalLocalizedDefect_family_annihilation
      (F ∪ naturalEdgeDefectVertices E) T P hP
      (fun v hv => (hT v hv).2.1) havoid x

theorem naturalLocalEdgeDefectCount_mono (E : Finset (Vertex × Vertex))
    {r R : ℝ} (h : r ≤ R) :
    naturalLocalEdgeDefectCount E r ≤ naturalLocalEdgeDefectCount E R := by
  unfold naturalLocalEdgeDefectCount
  apply Finset.card_le_card
  intro e he
  obtain ⟨heE, heR⟩ := Finset.mem_filter.mp he
  exact Finset.mem_filter.mpr ⟨heE, heR.elim
    (fun h' => Or.inl (h'.trans h)) (fun h' => Or.inr (h'.trans h))⟩

set_option maxRecDepth 4096 in
/-- The mixed count in any closed disk containing the square packing. -/
theorem natural_protected_mixed_packing_in_larger_disk
    (F : Finset Vertex) (E : Finset (Vertex × Vertex))
    (hE : ∀ e ∈ E, Adjacent e.1 e.2)
    (D : ℝ) (hD : 0 ≤ D) (k : ℕ) (R : ℝ)
    (hR : naturalProtectedPackingRadius D k ≤ R) :
    ∃ T : Finset Vertex,
      k * k ≤ T.card + naturalLocalDefectCount F R + naturalLocalEdgeDefectCount E R ∧
      naturalProtectedFamilyInDisk (F ∪ naturalEdgeDefectVertices E) T D R := by
  obtain ⟨T, hc, hp⟩ := natural_protected_mixed_packing_square F E hE D hD k
  have hm := naturalLocalDefectCount_mono F hR
  have he := naturalLocalEdgeDefectCount_mono E hR
  refine ⟨T, by omega, ?_, hp.2.1, hp.2.2⟩
  intro v hv
  obtain ⟨hr, hrec, hb, ha⟩ := hp.1 v hv
  exact ⟨hr, hrec, fun n hn => (hb n hn).trans hR, ha⟩

/-- Explicit integer lower capacity bound at every radius, for mixed defects. -/
theorem natural_protected_mixed_disk_floor_count
    (F : Finset Vertex) (E : Finset (Vertex × Vertex))
    (hE : ∀ e ∈ E, Adjacent e.1 e.2)
    (D : ℝ) (hD : 0 ≤ D) (R : ℝ) (hR : 145 ≤ R) :
    let k := ⌊(R - 145) / (2 * (145 + D))⌋₊
    ∃ T : Finset Vertex,
      k * k ≤ T.card + naturalLocalDefectCount F R + naturalLocalEdgeDefectCount E R ∧
      naturalProtectedFamilyInDisk (F ∪ naturalEdgeDefectVertices E) T D R := by
  let L : ℝ := 2 * (145 + D)
  let k : ℕ := ⌊(R - 145) / L⌋₊
  have hL : 0 < L := by dsimp [L]; linarith
  have hq : 0 ≤ (R - 145) / L := div_nonneg (by linarith) hL.le
  have hk : (k : ℝ) ≤ (R - 145) / L := Nat.floor_le hq
  have hk' := (le_div_iff₀ hL).mp hk
  have hradius : naturalProtectedPackingRadius D k ≤ R := by
    unfold naturalProtectedPackingRadius
    change 145 + L * (k : ℝ) ≤ R
    linarith
  exact natural_protected_mixed_packing_in_larger_disk F E hE D hD k R hradius

/-- The quantitative certificate directly implies equality of all
allowed controlled trajectories and zero leakage on the selected plane. -/
theorem naturalProtectedFamilyInDisk_piecewise
    (F T : Finset Vertex) (D R : ℝ)
    (hfamily : naturalProtectedFamilyInDisk F T D R)
    (P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (hlocal : naturalLocalizedDefect F P)
    (hP : ∀ a b, inner ℝ (P a) b = inner ℝ a (P b))
    (δ η : ℕ → Vertex → ℝ)
    (d : ℕ → ℝ) (x : TileHilbert Vertex × TileHilbert Vertex)
    (hr : naturalFamilyProjection T x.1 = x.1)
    (hi : naturalFamilyProjection T x.2 = x.2)
    (hd : ∀ j, 0 ≤ d j) (m : ℕ) (t : ℝ)
    (ht : t ∈ Icc 0 (naturalPiecewiseTime d m)) :
    let K := fun n => naturalFamilyHamiltonian T (δ n) (η n)
    naturalPiecewiseTrajectory K P d x m t = naturalPiecewiseTrajectory K 0 d x m t ∧
      naturalProjectionLeakageWeight (naturalFamilyProjection T)
        (naturalPiecewiseTrajectory K P d x m t) = 0 := by
  exact naturalPiecewiseFamily_local_defect_protection F T
    (fun v hv => ⟨(hfamily.1 v hv).1, (hfamily.1 v hv).2.1⟩)
    (fun v hv w hw hne => (hfamily.2.1 v hv w hw hne).2)
    (fun v hv => (hfamily.1 v hv).2.2.2)
    P hlocal hP δ η d x hr hi hd m t ht

end
end SpectralGeometry.AmmannBeenker
