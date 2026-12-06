module

public import SpectralGeometry.AmmannBeenkerRadialEncodedAction
public import SpectralGeometry.AmmannBeenkerPatchRecurrence
public import SpectralGeometry.AmmannBeenkerFiniteRegisterExistence

public section

/-!
# Finite-range separation of recurrent pair motifs

The entire two-cell candidate pattern, not just its admitted sites, is
translated by a single lattice displacement. The canonical root imports
this module so that all statements are included in the full-project build.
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

set_option maxRecDepth 4096 in
/-- Composition of recurrence certificates through translation of a
whole absolute candidate motif. -/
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

set_option maxRecDepth 4096 in
theorem parallelPairPattern_center (s : Bool → Vertex) (k : Bool) :
    (s k).val ∈ parallelPairPattern (s false) (s true) := by
  cases k
  · unfold parallelPairPattern
    exact Finset.mem_insert_self _ _
  · unfold parallelPairPattern
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)

set_option maxRecDepth 4096 in
theorem parallelPairPattern_candidate (s : Bool → Vertex) (k : Bool)
    (n : Lattice) (hn : n ∈ centralRecurrenceLifts) :
    n + (s k).val ∈ parallelPairPattern (s false) (s true) := by
  cases k
  · exact parallelPairPattern_left (s false) (s true) n hn
  · exact parallelPairPattern_right (s false) (s true) n hn

/-- A fixed two-cell seed and its indexed, fully certified copies. The
cross-copy condition applies even to excluded candidate lifts. -/
structure ParallelPairFamily (s : Bool → Vertex) (D : ℝ) (N : ℕ) where
  center : Fin N → Bool → Vertex
  translation : Fin N → Vertex
  shift : ∀ i k, (center i k).val = (s k).val + (translation i).val
  injective : Function.Injective (fun p : Fin N × Bool => center p.1 p.2)
  remote : ∀ i k, 4 < ‖position (center i k)‖
  recurrence : ∀ i k n, n ∈ centralRecurrenceLifts →
    (Admitted (n + (center i k).val) ↔ Admitted n)
  disjoint : ∀ i j k l, (i,k) ≠ (j,l) →
    ∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
      n + (center i k).val ≠ m + (center j l).val
  crossDistance : ∀ i j, i ≠ j → ∀ k l,
    ∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
      D < ‖physical (n + (center i k).val) -
        physical (m + (center j l).val)‖

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem parallelPairFamily_exists (s : Bool → Vertex)
    (hs : Function.Injective s)
    (hrec : ∀ k n, n ∈ centralRecurrenceLifts →
      (Admitted (n + (s k).val) ↔ Admitted n))
    (hdis : ∀ k l, k ≠ l → ∀ n ∈ centralRecurrenceLifts,
      ∀ m ∈ centralRecurrenceLifts, n + (s k).val ≠ m + (s l).val)
    (D : ℝ) (hD : 0 ≤ D) (N : ℕ) :
    Nonempty (ParallelPairFamily s D N) := by
  classical
  obtain ⟨S,hc,hp,hd⟩ :=
    parallelFinitePattern_separated (parallelPairPattern (s false) (s true)) 4 D hD N
  let e : Fin N ≃ S := (Finset.equivFinOfCardEq hc).symm
  let t : Fin N → Vertex := fun i => (e i).val
  have ht (i : Fin N) : t i ∈ S := (e i).property
  have hti : Function.Injective t := by
    intro i j hij
    exact e.injective (Subtype.ext hij)
  have hex (i : Fin N) (k : Bool) : ∃ v : Vertex,
      v.val = (s k).val + (t i).val ∧
      ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n := by
    have h (n : Lattice) (hn : n ∈ parallelPairPattern (s false) (s true)) :
        Admitted (n + (t i).val) ↔ Admitted n :=
      (hp (t i) (ht i) n hn).1
    cases k
    · exact parallelPair_translate_left (s false) (s true) (t i) (hrec false) h
    · exact parallelPair_translate_right (s false) (s true) (t i) (hrec true) h
  choose v hv hr using hex
  have hcross (i j : Fin N) (hij : i ≠ j) (k l : Bool)
      (n : Lattice) (hn : n ∈ centralRecurrenceLifts)
      (m : Lattice) (hm : m ∈ centralRecurrenceLifts) :
      D < ‖physical (n + (v i k).val) - physical (m + (v j l).val)‖ := by
    rw [hv i k, hv j l]
    simp only [← add_assoc]
    exact hd (t i) (ht i) (t j) (ht j) (fun h => hij (hti h))
      (n + (s k).val) (parallelPairPattern_candidate s k n hn)
      (m + (s l).val) (parallelPairPattern_candidate s l m hm)
  refine ⟨⟨v,t,hv,?_,?_,hr,?_,hcross⟩⟩
  · rintro ⟨i,k⟩ ⟨j,l⟩ he
    change v i k = v j l at he
    by_cases hij : i = j
    · subst j
      have h := congrArg (fun w : Vertex => w.val) he
      rw [hv i k, hv i l] at h
      have hkl : k = l := hs (Subtype.ext (add_right_cancel h))
      subst l
      rfl
    · have h := hd (t i) (ht i) (t j) (ht j) (fun h => hij (hti h))
        (s k).val (parallelPairPattern_center s k)
        (s l).val (parallelPairPattern_center s l)
      have hh : (s k).val + (t i).val = (s l).val + (t j).val :=
        (hv i k).symm.trans ((congrArg (fun w : Vertex => w.val) he).trans (hv j l))
      rw [hh, sub_self, norm_zero] at h
      exact False.elim ((not_lt_of_ge hD) h)
  · intro i k
    change 4 < ‖physical (v i k).val‖
    rw [hv i k]
    exact (hp (t i) (ht i) (s k).val (parallelPairPattern_center s k)).2
  · intro i j k l hij n hn m hm he
    by_cases h : i = j
    · subst j
      have hkl : k ≠ l := fun hkl => hij (congrArg (fun q : Bool => (i,q)) hkl)
      apply hdis k l hkl n hn m hm
      have hh : (n + (s k).val) + (t i).val = (m + (s l).val) + (t i).val := by
        simpa only [hv, ← add_assoc] using he
      exact add_right_cancel hh
    · have hh := hcross i j h k l n hn m hm
      rw [he, sub_self, norm_zero] at hh
      exact (not_lt_of_ge hD) hh

theorem parallelPairFamily_range {s : Bool → Vertex} {D : ℝ} {N : ℕ}
    (f : ParallelPairFamily s D N) (i : Fin N) :
    radialCellRange (f.center i false) (f.center i true) =
      radialCellRange (s false) (s true) := by
  unfold radialCellRange
  change ‖physical (f.center i false).val - physical (f.center i true).val‖ + 4 =
    ‖physical (s false).val - physical (s true).val‖ + 4
  rw [f.shift i false, f.shift i true, parallelPair_physical_distance_translate]

theorem parallelPairFamily_parity {s : Bool → Vertex} {D : ℝ} {N : ℕ}
    (f : ParallelPairFamily s D N) (i : Fin N) :
    radialParity (f.center i false).val * radialParity (f.center i true).val =
      radialParity (s false).val * radialParity (s true).val := by
  rw [f.shift i false, f.shift i true, parallelPair_parity_translate]

theorem parallelPairFamily_energy {s : Bool → Vertex} {D : ℝ} {N : ℕ}
    (f : ParallelPairFamily s D N) (J : ℝ) (i : Fin N) (p : Bool × Bool) :
    radialLogicalEnergy J (f.center i false) (f.center i true) p =
      radialLogicalEnergy J (s false) (s true) p := by
  unfold radialLogicalEnergy radialLogicalWeight
  rw [mul_assoc J, parallelPairFamily_parity f i, ← mul_assoc J]

set_option maxRecDepth 4096 in
theorem parallelPairFamily_crossWeight_zero {s : Bool → Vertex} {N : ℕ}
    (R : ℝ) (f : ParallelPairFamily s (Real.sqrt (R ^ 2 + 1)) N)
    (J : ℝ) (i j : Fin N) (hij : i ≠ j) (k l : Bool) (x y : Vertex)
    (hx : naturalRegisterCell (f.center i k) x)
    (hy : naturalRegisterCell (f.center j l) y) :
    radialPairWeight J R (x,y) = 0 := by
  obtain ⟨n,hn,he⟩ := hx
  obtain ⟨m,hm,hf⟩ := hy
  have h := f.crossDistance i j hij k l n.val (centralPatch_val_mem_recurrence n hn)
    m.val (centralPatch_val_mem_recurrence m hm)
  apply parallelPair_weight_zero
  have hsq : (Real.sqrt (R ^ 2 + 1)) ^ 2 ≤ ‖position x - position y‖ ^ 2 := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).mpr
    change Real.sqrt (R ^ 2 + 1) ≤ ‖physical x.val - physical y.val‖
    rw [he,hf]
    exact le_of_lt h
  rw [Real.sq_sqrt (by positivity : 0 ≤ R ^ 2 + 1)] at hsq
  exact hsq

set_option maxRecDepth 4096 in
/-- The seed and its range are chosen before the number of copies. Every
finite number of pairs uses the same radial profile and the same logical
pair energies; no increase of the cutoff is required. -/
theorem naturalParallelPairFamily_exists :
    ∃ s : Bool → Vertex, Function.Injective s ∧
      (∀ k, 4 < ‖position (s k)‖ ∧
        ∀ n ∈ centralRecurrenceLifts, Admitted (n + (s k).val) ↔ Admitted n) ∧
      (∀ k l, k ≠ l → ∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
        n + (s k).val ≠ m + (s l).val) ∧
      ∀ N : ℕ, Nonempty (ParallelPairFamily s
        (Real.sqrt (radialCellRange (s false) (s true) ^ 2 + 1)) N) := by
  obtain ⟨S,v,_,hi,hv,hp,hd⟩ := naturalFiniteRegister_certified_exists 1 4 0 (by norm_num)
  let s : Bool → Vertex := fun k => v (if k then 1 else 0)
  have hs : Function.Injective s := by
    intro k l he
    have hh : (if k then (1 : Fin (1 + 1)) else 0) =
        (if l then (1 : Fin (1 + 1)) else 0) := hi he
    cases k <;> cases l <;> simp_all
  have hmem (k : Bool) : s k ∈ S := hv _
  have hcert (k : Bool) : 4 < ‖position (s k)‖ ∧
      ∀ n ∈ centralRecurrenceLifts, Admitted (n + (s k).val) ↔ Admitted n :=
    (hp (s k) (hmem k)).2
  have hdis (k l : Bool) (hkl : k ≠ l) :
      ∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
        n + (s k).val ≠ m + (s l).val :=
    (hd (s k) (hmem k) (s l) (hmem l) (fun h => hkl (hs h))).2
  exact ⟨s,hs,hcert,hdis,fun N => parallelPairFamily_exists s hs
    (fun k => (hcert k).2) hdis _ (Real.sqrt_nonneg _) N⟩

end
end SpectralGeometry.AmmannBeenker
