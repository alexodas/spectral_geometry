module

public import SpectralGeometry.AmmannBeenkerNaturalLeakageCoupling

public section

/-!
# Exact protection against finite spatial defects

A bounded perturbation supported on a finite coordinate set annihilates
every recurrent compact plane disjoint from that set. Arbitrarily many
such planes can be selected using the established exact recurrence.
This is a spatial support condition, not merely a finite-rank condition.
-/

namespace SpectralGeometry.AmmannBeenker

noncomputable section

open Set
open scoped Classical

/-- A perturbation has its input and output coordinates in the finite set F.
Symmetry is imposed separately for the Hamiltonian evolution. -/
@[expose] def naturalLocalizedDefect (F : Finset Vertex)
    (P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex) : Prop :=
  ∀ x, P x = finiteSectorProjection F (P (finiteSectorProjection F x))

theorem naturalLocalizedDefect_zero_of_vanish
    (F : Finset Vertex) (P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (hP : naturalLocalizedDefect F P)
    (x : TileHilbert Vertex) (hx : ∀ w ∈ F, x w = 0) :
    P x = 0 := by
  have hz : finiteSectorProjection F x = 0 := by
    apply lp.ext
    funext w
    change finiteSectorProjection F x w = 0
    rw [finiteSectorProjection_apply]
    split_ifs with hw
    · exact hx w hw
    · rfl
  calc
    P x = finiteSectorProjection F (P (finiteSectorProjection F x)) := hP x
    _ = 0 := by rw [hz, map_zero, map_zero]

/-- A cell of radius two cannot meet a finite defect set if its center
lies beyond the maximum defect radius plus two. -/
theorem naturalRemoteCell_avoids_defect_of_far
    (F : Finset Vertex) (v : Vertex) (R : ℝ)
    (hF : ∀ w ∈ F, ‖position w‖ ≤ R)
    (hr : R + 2 < ‖position v‖)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (w : Vertex) (hw : w ∈ F) : w ∉ naturalRemoteCell v.val := by
  intro hm
  obtain ⟨u, hu, he⟩ := (naturalRemoteCell_mem_iff v.val hrec w).mp hm
  have hp : position w = position u + position v := by
    change physical w.val = physical u.val + physical v.val
    rw [he, physical_add]
  have hs : position v = position w - position u := by rw [hp]; ring
  have hb := norm_sub_le (position w) (position u)
  rw [← hs] at hb
  have hu' : u ∈ sector := by rwa [sector_eq_centralPatch]
  have hu'' := (mem_sector u).mp hu'
  linarith [hF w hw]

theorem naturalLocalizedDefect_zero_of_cell_avoids
    (F : Finset Vertex) (P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (hP : naturalLocalizedDefect F P) (t : Lattice)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + t) ↔ Admitted n)
    (havoid : ∀ w ∈ F, w ∉ naturalRemoteCell t)
    (x : TileHilbert Vertex) :
    P (translateFiniteState centralPatch t x) = 0 := by
  apply naturalLocalizedDefect_zero_of_vanish F P hP
  intro w hw
  apply translateFiniteState_apply_zero
  intro u hu he
  exact havoid w hw ((naturalRemoteCell_mem_iff t hrec w).mpr ⟨u, hu, he⟩)

/-- An entire selected finite-family plane, not just each basis state,
is annihilated by the spatially supported perturbation. -/
theorem naturalLocalizedDefect_family_annihilation
    (F S : Finset Vertex) (P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (hP : naturalLocalizedDefect F P)
    (hrec : ∀ v ∈ S, ∀ n ∈ centralRecurrenceLifts,
      Admitted (n + v.val) ↔ Admitted n)
    (havoid : ∀ v ∈ S, ∀ w ∈ F, w ∉ naturalRemoteCell v.val)
    (x : TileHilbert Vertex) :
    P (naturalFamilyProjection S x) = 0 := by
  rw [naturalFamilyProjection_apply, map_sum]
  apply Finset.sum_eq_zero
  intro v hv
  have ha : P (translatedCompactA v.val) = 0 :=
    naturalLocalizedDefect_zero_of_cell_avoids F P hP v.val
      (hrec v hv) (havoid v hv) compactA
  have hb : P (translatedCompactB v.val) = 0 :=
    naturalLocalizedDefect_zero_of_cell_avoids F P hP v.val
      (hrec v hv) (havoid v hv) compactB
  have hD : P (naturalRemoteDark v.val) = 0 := by
    simp [naturalRemoteDark, map_add, map_smul, ha, hb]
  have hB : P (naturalRemoteBright v.val) = 0 := by
    simp [naturalRemoteBright, map_sub, map_smul, ha, hb]
  simp [naturalRemoteProjection_apply, naturalRemotePart, map_add, map_smul, hD, hB]

/-- The choice of cells can depend on the defect support but is independent
of its coefficients or norm. The centers may lie beyond any prescribed
radius, with any prescribed mutual separation. -/
theorem exact_recurrent_natural_defect_free_families
    (F : Finset Vertex) (R D : ℝ) (hD : 0 ≤ D) (N : ℕ) :
    ∃ S : Finset Vertex, S.card = N ∧
      (∀ v ∈ S, R < ‖position v‖ ∧ 4 < ‖position v‖ ∧
        (∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n) ∧
        (∀ w ∈ F, w ∉ naturalRemoteCell v.val)) ∧
      (∀ v ∈ S, ∀ w ∈ S, v ≠ w →
        D < dist (position v) (position w) ∧
        ∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
          n + v.val ≠ m + w.val) ∧
      (∀ P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex,
        naturalLocalizedDefect F P → ∀ x, P (naturalFamilyProjection S x) = 0) := by
  let r : ℝ := ∑ w ∈ F, ‖position w‖
  have hF (w : Vertex) (hw : w ∈ F) : ‖position w‖ ≤ r := by
    exact Finset.single_le_sum (fun u _ => norm_nonneg (position u)) hw
  obtain ⟨S, hc, hp, hs⟩ :=
    exact_recurrent_natural_plateau_pairs (max R (r + 2)) D hD N
  have hrec (v : Vertex) (hv : v ∈ S) :
      ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n :=
    (hp v hv).2.2.1
  have havoid (v : Vertex) (hv : v ∈ S) (w : Vertex) (hw : w ∈ F) :
      w ∉ naturalRemoteCell v.val :=
    naturalRemoteCell_avoids_defect_of_far F v r hF
      (lt_of_le_of_lt (le_max_right R (r + 2)) (hp v hv).1) (hrec v hv) w hw
  refine ⟨S, hc, ?_, ?_, ?_⟩
  · intro v hv
    exact ⟨lt_of_le_of_lt (le_max_left R (r + 2)) (hp v hv).1,
      (hp v hv).2.1, hrec v hv, havoid v hv⟩
  · intro v hv w hw hne
    exact ⟨(hs v hv w hw hne).1, (hs v hv w hw hne).2.1⟩
  · intro P hP x
    exact naturalLocalizedDefect_family_annihilation F S P hP hrec havoid x

theorem naturalLeakageCoupling_eq_zero_of_annihilation
    (proj P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (hP : ∀ x, P (proj x) = 0) :
    naturalLeakageCoupling proj P = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  rw [naturalLeakageCoupling_apply, hP, map_zero, ContinuousLinearMap.zero_apply]

/-- Stronger than zero leakage: a perturbation annihilating the selected
plane leaves the actual switched trajectory unchanged, including phases. -/
theorem naturalPiecewiseTrajectory_eq_ideal_of_annihilation
    (proj : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (K : ℕ → TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (d : ℕ → ℝ) (x : TileHilbert Vertex × TileHilbert Vertex)
    (hs : ∀ a b, inner ℝ (proj a) b = inner ℝ a (proj b))
    (hproj : ∀ a, proj (proj a) = proj a)
    (hK : ∀ n a b, inner ℝ (K n a) b = inner ℝ a (K n b))
    (hP : ∀ a b, inner ℝ (P a) b = inner ℝ a (P b))
    (hc : ∀ n a, proj (K n a) = K n (proj a))
    (hann : ∀ a, P (proj a) = 0)
    (hr : proj x.1 = x.1) (hi : proj x.2 = x.2)
    (hd : ∀ j, 0 ≤ d j) (m : ℕ) (t : ℝ)
    (ht : t ∈ Icc 0 (naturalPiecewiseTime d m)) :
    naturalPiecewiseTrajectory K P d x m t =
      naturalPiecewiseTrajectory K 0 d x m t := by
  let f := naturalPiecewiseTrajectory K 0 d x m
  have hsym0 (a b : TileHilbert Vertex) :
      inner ℝ ((0 : TileHilbert Vertex →L[ℝ] TileHilbert Vertex) a) b =
        inner ℝ a ((0 : TileHilbert Vertex →L[ℝ] TileHilbert Vertex) b) := by simp
  have hzero : ‖naturalLeakageCoupling proj 0‖ = 0 := by
    rw [naturalLeakageCoupling_eq_zero_of_annihilation proj 0 (by intro a; simp),
      norm_zero]
  have hfix (s : ℝ) : proj (f s).1 = (f s).1 ∧ proj (f s).2 = (f s).2 :=
    naturalPiecewiseTrajectory_zero_coupling_fixed proj K 0 d x hs hproj
      hK hsym0 hc hzero hr hi m s
  symm
  refine naturalPiecewiseTrajectory_unique K P d x hd hK hP m f
    (naturalPiecewiseTrajectory_continuous K 0 d x m).continuousOn
    (naturalPiecewiseTrajectory_initial K 0 d x hd m) ?_ t ht
  intro n hn s hst
  have h := naturalPiecewiseTrajectory_solvesAt K 0 d x hd m n hn s hst.1 hst.2
  change naturalFullSolvesAt (K n + 0) (fun z => (f z).1) (fun z => (f z).2) s at h
  have hR : P (f s).1 = 0 := by
    calc
      P (f s).1 = P (proj (f s).1) := congrArg (fun a => P a) (hfix s).1.symm
      _ = 0 := hann _
  have hI : P (f s).2 = 0 := by
    calc
      P (f s).2 = P (proj (f s).2) := congrArg (fun a => P a) (hfix s).2.symm
      _ = 0 := hann _
  unfold naturalFullSolvesAt at h ⊢
  simpa only [ContinuousLinearMap.add_apply, ContinuousLinearMap.zero_apply,
    hR, hI, add_zero] using h

/-- Concrete finite-family dynamical immunity on the unchanged plateau. -/
theorem naturalPiecewiseFamily_local_defect_protection
    (F S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (hdis : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
        n + v.val ≠ m + w.val)
    (havoid : ∀ v ∈ S, ∀ w ∈ F, w ∉ naturalRemoteCell v.val)
    (P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (hlocal : naturalLocalizedDefect F P)
    (hP : ∀ a b, inner ℝ (P a) b = inner ℝ a (P b))
    (δ η : ℕ → Vertex → ℝ)
    (d : ℕ → ℝ) (x : TileHilbert Vertex × TileHilbert Vertex)
    (hr : naturalFamilyProjection S x.1 = x.1)
    (hi : naturalFamilyProjection S x.2 = x.2)
    (hd : ∀ j, 0 ≤ d j) (m : ℕ) (t : ℝ)
    (ht : t ∈ Icc 0 (naturalPiecewiseTime d m)) :
    let K := fun n => naturalFamilyHamiltonian S (δ n) (η n)
    naturalPiecewiseTrajectory K P d x m t = naturalPiecewiseTrajectory K 0 d x m t ∧
      naturalProjectionLeakageWeight (naturalFamilyProjection S)
        (naturalPiecewiseTrajectory K P d x m t) = 0 := by
  let K := fun n => naturalFamilyHamiltonian S (δ n) (η n)
  let proj := naturalFamilyProjection S
  have hrec (v : Vertex) (hv : v ∈ S) :
      ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n := (hp v hv).2
  have hs : ∀ a b, inner ℝ (proj a) b = inner ℝ a (proj b) :=
    naturalFamilyProjection_symmetric S
  have hproj : ∀ a, proj (proj a) = proj a :=
    naturalFamilyProjection_idempotent S hrec hdis
  have hK : ∀ n a b, inner ℝ (K n a) b = inner ℝ a (K n b) :=
    fun n => naturalFamilyHamiltonian_symmetric S (δ n) (η n)
  have hc : ∀ n a, proj (K n a) = K n (proj a) :=
    fun n => naturalFamilyProjection_commute S hp hdis (δ n) (η n)
  have hann : ∀ a, P (proj a) = 0 :=
    naturalLocalizedDefect_family_annihilation F S P hlocal hrec havoid
  have hzero : ‖naturalLeakageCoupling proj P‖ = 0 := by
    rw [naturalLeakageCoupling_eq_zero_of_annihilation proj P hann, norm_zero]
  exact ⟨naturalPiecewiseTrajectory_eq_ideal_of_annihilation proj K P d x
      hs hproj hK hP hc hann hr hi hd m t ht,
    naturalPiecewiseTrajectory_zero_coupling proj K P d x
      hs hproj hK hP hc hzero hr hi m t⟩

end
end SpectralGeometry.AmmannBeenker
