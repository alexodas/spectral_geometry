module

public import SpectralGeometry.AmmannBeenkerRadialConcurrence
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

/-! ## Full-space radial interaction for arbitrary finite registers

The same radial law acts between every distinct pair of coordinates.
The half of the ordered double sum counts each unordered pair once,
without introducing a preferred particle ordering.
-/

@[expose] def parallelRadialTerm {ι : Type*} [DecidableEq ι]
    (J R : ℝ) (x : ι → Vertex) (i j : ι) : ℝ :=
  if i = j then 0 else radialPairWeight J R (x i,x j)

theorem parallelRadialTerm_bound {ι : Type*} [DecidableEq ι]
    (J R : ℝ) (x : ι → Vertex) (i j : ι) :
    |parallelRadialTerm J R x i j| ≤ |J| := by
  unfold parallelRadialTerm
  split_ifs
  · simpa only [abs_zero] using abs_nonneg J
  · exact radialPairWeight_bound J R _

@[expose] def parallelRadialWeight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J R : ℝ) (x : ι → Vertex) : ℝ :=
  (∑ i, ∑ j, parallelRadialTerm J R x i j) / 2

theorem parallelRadialWeight_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J R : ℝ) (x : ι → Vertex) :
    |parallelRadialWeight J R x| ≤ (Fintype.card ι : ℝ) ^ 2 * |J| / 2 := by
  have hb (i j : ι) := abs_le.mp (parallelRadialTerm_bound J R x i j)
  have hlo : (∑ i : ι, ∑ _j : ι, -|J|) ≤
      ∑ i : ι, ∑ j : ι, parallelRadialTerm J R x i j :=
    Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => (hb i j).1))
  have hhi : (∑ i : ι, ∑ j : ι, parallelRadialTerm J R x i j) ≤
      ∑ _i : ι, ∑ _j : ι, |J| :=
    Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => (hb i j).2))
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hlo hhi
  unfold parallelRadialWeight
  apply abs_le.mpr
  constructor <;> nlinarith [hlo,hhi]

/-- Relabeling every coordinate preserves the actual full-space
interaction, not merely its action on the selected cells. -/
theorem parallelRadialWeight_relabel {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (J R : ℝ) (x : κ → Vertex) :
    parallelRadialWeight J R (fun i => x (e i)) = parallelRadialWeight J R x := by
  unfold parallelRadialWeight
  congr 1
  apply Fintype.sum_equiv e
  intro i
  apply Fintype.sum_equiv e
  intro j
  unfold parallelRadialTerm
  by_cases h : i = j
  · simp [h]
  · have he : e i ≠ e j := fun hh => h (e.injective hh)
    simp [h,he]

@[expose] def parallelRegisterWeight (n : ℕ) (J R : ℝ)
    (x : RegisterNonemptyCoordinates Vertex n) : ℝ :=
  parallelRadialWeight J R (registerCoordinates n x)

theorem parallelRegisterWeight_bound (n : ℕ) (J R : ℝ)
    (x : RegisterNonemptyCoordinates Vertex n) :
    |parallelRegisterWeight n J R x| ≤ ((n : ℝ) + 1) ^ 2 * |J| / 2 := by
  unfold parallelRegisterWeight
  simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] using
    (parallelRadialWeight_bound J R (registerCoordinates n x))

@[expose] def parallelRegisterInteraction (n : ℕ) (J R : ℝ) :
    NaturalFiniteRegisterHilbert n →L[ℂ] NaturalFiniteRegisterHilbert n :=
  registerDiagonal (parallelRegisterWeight n J R)
    (((n : ℝ) + 1) ^ 2 * |J| / 2) (by positivity)
    (parallelRegisterWeight_bound n J R)

theorem parallelRegisterInteraction_apply (n : ℕ) (J R : ℝ)
    (f : NaturalFiniteRegisterHilbert n) (x : RegisterNonemptyCoordinates Vertex n) :
    parallelRegisterInteraction n J R f x = (parallelRegisterWeight n J R x : ℂ) * f x :=
  rfl

theorem parallelRegisterInteraction_bound (n : ℕ) (J R : ℝ) :
    ‖parallelRegisterInteraction n J R‖ ≤ ((n : ℝ) + 1) ^ 2 * |J| / 2 :=
  registerDiagonal_bound _ _ _ _

theorem parallelRegisterInteraction_selfAdjoint (n : ℕ) (J R : ℝ) :
    IsSelfAdjoint (parallelRegisterInteraction n J R) :=
  registerDiagonal_selfAdjoint _ _ _ _

theorem parallelRegisterWeight_permutation (n : ℕ) (J R : ℝ)
    (σ : Equiv.Perm (Fin (n + 1))) (x : RegisterNonemptyCoordinates Vertex n) :
    parallelRegisterWeight n J R (registerPermutationEquiv Vertex n σ x) =
      parallelRegisterWeight n J R x := by
  unfold parallelRegisterWeight
  have h : registerCoordinates n (registerPermutationEquiv Vertex n σ x) =
      (fun j => registerCoordinates n x (σ j)) := by
    funext j
    exact registerPermutationEquiv_coordinate n σ x j
  rw [h]
  exact parallelRadialWeight_relabel σ J R (registerCoordinates n x)

theorem parallelRegisterInteraction_permutation (n : ℕ) (J R : ℝ)
    (σ : Equiv.Perm (Fin (n + 1))) (f : NaturalFiniteRegisterHilbert n) :
    registerPermutation n σ (parallelRegisterInteraction n J R f) =
      parallelRegisterInteraction n J R (registerPermutation n σ f) := by
  apply lp.ext
  funext x
  simp only [registerPermutation_apply, parallelRegisterInteraction_apply,
    parallelRegisterWeight_permutation]

@[expose] def naturalParallelRadialHamiltonian (n : ℕ) (J R : ℝ) :
    NaturalFiniteRegisterHilbert n →L[ℂ] NaturalFiniteRegisterHilbert n :=
  registerNonemptyHamiltonian (naturalComplexFamilyHamiltonian ∅ (fun _ => 0) (fun _ => 0)) n +
    parallelRegisterInteraction n J R

theorem naturalParallelRadialHamiltonian_selfAdjoint (n : ℕ) (J R : ℝ) :
    IsSelfAdjoint (naturalParallelRadialHamiltonian n J R) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro f g
  change inner ℂ
      (registerNonemptyHamiltonian (naturalComplexFamilyHamiltonian ∅ (fun _ => 0) (fun _ => 0)) n f +
        parallelRegisterInteraction n J R f) g =
    inner ℂ f
      (registerNonemptyHamiltonian (naturalComplexFamilyHamiltonian ∅ (fun _ => 0) (fun _ => 0)) n g +
        parallelRegisterInteraction n J R g)
  rw [inner_add_left, inner_add_right]
  exact congrArg₂ (· + ·)
    ((registerNonemptyHamiltonian_selfAdjoint _
      (naturalComplexFamilyHamiltonian_selfAdjoint ∅ (fun _ => 0) (fun _ => 0)) n).isSymmetric f g)
    ((parallelRegisterInteraction_selfAdjoint n J R).isSymmetric f g)

theorem naturalParallelRadialHamiltonian_bound (n : ℕ) (J R : ℝ) :
    ‖naturalParallelRadialHamiltonian n J R‖ ≤
      ((n : ℝ) + 1) * ‖naturalComplexFamilyHamiltonian ∅ (fun _ => 0) (fun _ => 0)‖ +
      ((n : ℝ) + 1) ^ 2 * |J| / 2 := by
  unfold naturalParallelRadialHamiltonian
  exact (norm_add_le _ _).trans (add_le_add
    (registerNonemptyHamiltonian_bound _ n) (parallelRegisterInteraction_bound n J R))

theorem naturalParallelRadialHamiltonian_permutation (n : ℕ) (J R : ℝ)
    (σ : Equiv.Perm (Fin (n + 1))) (f : NaturalFiniteRegisterHilbert n) :
    registerPermutation n σ (naturalParallelRadialHamiltonian n J R f) =
      naturalParallelRadialHamiltonian n J R (registerPermutation n σ f) := by
  simp only [naturalParallelRadialHamiltonian, ContinuousLinearMap.add_apply,
    map_add, registerPermutation_Hamiltonian, parallelRegisterInteraction_permutation]

theorem naturalParallelRadialHamiltonian_exchange (fermionic : Bool) (n : ℕ)
    (J R : ℝ) (f : NaturalFiniteRegisterHilbert n) :
    naturalParallelRadialHamiltonian n J R (registerFiniteExchange fermionic n f) =
      registerFiniteExchange fermionic n (naturalParallelRadialHamiltonian n J R f) := by
  rw [registerFiniteExchange_apply, registerFiniteExchange_apply]
  simp only [map_smul, map_sum, naturalParallelRadialHamiltonian_permutation]

set_option maxRecDepth 4096 in
/-- Each intended pair has exactly the reference logical interaction
on every nonzero configuration of its four product modes. -/
theorem parallelPairFamily_intraWeight {s : Bool → Vertex} {D : ℝ} {N : ℕ}
    (f : ParallelPairFamily s D N) (J : ℝ) (i : Fin N) (p : Bool × Bool)
    (x y : Vertex) (hx : naturalRegisterRing (f.center i false) p.1 x ≠ 0)
    (hy : naturalRegisterRing (f.center i true) p.2 y ≠ 0) :
    radialPairWeight J (radialCellRange (s false) (s true)) (x,y) =
      radialLogicalWeight J (s false) (s true) p := by
  have hcx : naturalRegisterCell (f.center i false) x := by
    by_contra h
    exact hx (naturalRegisterRing_zero_outside _ _ _ h)
  have hcy : naturalRegisterCell (f.center i true) y := by
    by_contra h
    exact hy (naturalRegisterRing_zero_outside _ _ _ h)
  rw [← parallelPairFamily_range f i]
  rw [radialPairWeight_exact x y (radialCellRange_covers _ _ _ _ hcx hcy),
    radialRegisterRing_support_parity _ (f.recurrence i false) _ _ hx,
    radialRegisterRing_support_parity _ (f.recurrence i true) _ _ hy]
  unfold radialLogicalWeight
  calc
    _ = J * (radialParity (f.center i false).val * radialParity (f.center i true).val) *
      radialRingSign p.1 * radialRingSign p.2 := by ring
    _ = _ := by rw [parallelPairFamily_parity f i]; ring

/-! ## Exact spectral action on the paired computational basis -/

theorem parallelSum_bool {A : Type*} [AddCommMonoid A] (g : Bool → A) :
    (∑ k : Bool, g k) = g false + g true := by
  have h : (Finset.univ : Finset Bool) = {false,true} := by decide
  rw [h]
  simp

set_option maxRecDepth 4096 in
theorem parallelPairFamily_supportCell {s : Bool → Vertex} {D : ℝ} {N : ℕ}
    (f : ParallelPairFamily s D N) (i : Fin N) (k b : Bool) (x : Vertex)
    (hx : naturalRegisterRing (f.center i k) b x ≠ 0) :
    naturalRegisterCell (f.center i k) x := by
  by_contra h
  exact hx (naturalRegisterRing_zero_outside _ _ _ h)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem parallelPairFamily_weight_on_support {s : Bool → Vertex} {N : ℕ}
    (f : ParallelPairFamily s
      (Real.sqrt (radialCellRange (s false) (s true) ^ 2 + 1)) N)
    (J : ℝ) (b : Fin N → Bool → Bool) (x : Fin N × Bool → Vertex)
    (hx : ∀ i k, naturalRegisterRing (f.center i k) (b i k) (x (i,k)) ≠ 0) :
    parallelRadialWeight J (radialCellRange (s false) (s true)) x =
      ∑ i, radialLogicalWeight J (s false) (s true) (b i false,b i true) := by
  classical
  let R := radialCellRange (s false) (s true)
  let w : Fin N → ℝ :=
    fun i => radialLogicalWeight J (s false) (s true) (b i false,b i true)
  have hintra (i : Fin N) : radialPairWeight J R (x (i,false),x (i,true)) = w i :=
    parallelPairFamily_intraWeight f J i (b i false,b i true) _ _ (hx i false) (hx i true)
  have hrow (i : Fin N) (k : Bool) :
      (∑ q : Fin N × Bool, parallelRadialTerm J R x (i,k) q) = w i := by
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i]
    · rw [parallelSum_bool]
      cases k
      · have h0 : parallelRadialTerm J R x (i,false) (i,false) = 0 := by
          unfold parallelRadialTerm
          rw [if_pos rfl]
        have h1 : parallelRadialTerm J R x (i,false) (i,true) = w i := by
          unfold parallelRadialTerm
          rw [if_neg (by simp), hintra i]
        rw [h0,h1,zero_add]
      · have h0 : parallelRadialTerm J R x (i,true) (i,false) = w i := by
          unfold parallelRadialTerm
          rw [if_neg (by simp), radialPairWeight_swap, hintra i]
        have h1 : parallelRadialTerm J R x (i,true) (i,true) = 0 := by
          unfold parallelRadialTerm
          rw [if_pos rfl]
        rw [h0,h1,add_zero]
    · intro j _ hji
      apply Finset.sum_eq_zero
      intro l _
      have hij : i ≠ j := Ne.symm hji
      unfold parallelRadialTerm
      rw [if_neg (fun h => hij (congrArg Prod.fst h))]
      exact parallelPairFamily_crossWeight_zero R f J i j hij k l _ _
        (parallelPairFamily_supportCell f i k _ _ (hx i k))
        (parallelPairFamily_supportCell f j l _ _ (hx j l))
    · intro h
      exact False.elim (h (Finset.mem_univ i))
  change (∑ p : Fin N × Bool, ∑ q : Fin N × Bool, parallelRadialTerm J R x p q) / 2 =
    ∑ i, w i
  have hsum : (∑ p : Fin N × Bool, ∑ q : Fin N × Bool,
      parallelRadialTerm J R x p q) = ∑ p : Fin N × Bool, w p.1 := by
    apply Finset.sum_congr rfl
    intro p _
    exact hrow p.1 p.2
  rw [hsum,Fintype.sum_prod_type]
  simp only [parallelSum_bool,Finset.sum_add_distrib]
  ring

/-- A product of one-particle eigenvectors has the sum of their
energies under the recursively lifted noninteracting Hamiltonian. -/
theorem parallelRegister_free_eigen {α : Type*}
    (h : RegisterL2 α →L[ℂ] RegisterL2 α) (n : ℕ)
    (g : Fin (n + 1) → RegisterL2 α) (E : Fin (n + 1) → ℝ)
    (he : ∀ j, h (g j) = (E j : ℂ) • g j) :
    registerNonemptyHamiltonian h n (registerNonemptyProduct n g) =
      ((∑ j, E j : ℝ) : ℂ) • registerNonemptyProduct n g := by
  induction n with
  | zero =>
    change h (g 0) = ((∑ j : Fin 1, E j : ℝ) : ℂ) • g 0
    simpa using he 0
  | succ n ih =>
    change (registerLeft (β := RegisterNonemptyCoordinates α n) h +
      registerRight (α := α) (registerNonemptyHamiltonian h n))
      (registerProduct (g 0) (registerNonemptyProduct n (fun j => g j.succ))) =
        ((∑ j, E j : ℝ) : ℂ) •
          registerProduct (g 0) (registerNonemptyProduct n (fun j => g j.succ))
    rw [registerMixedHamiltonian_product, he 0,
      ih (fun j => g j.succ) (fun j => E j.succ) (fun j => he j.succ),
      registerProduct_smul_left, registerProduct_smul_right,
      ← add_smul, ← Complex.ofReal_add]
    exact congrArg (fun q : ℝ => (q : ℂ) •
      registerProduct (g 0) (registerNonemptyProduct n (fun j => g j.succ)))
      (Fin.sum_univ_succ E).symm

@[expose] def parallelPairCenters {s : Bool → Vertex} {D : ℝ} {N n : ℕ}
    (f : ParallelPairFamily s D N) (e : Fin (n + 1) ≃ Fin N × Bool)
    (j : Fin (n + 1)) : Vertex :=
  f.center (e j).1 (e j).2

@[expose] def parallelPairBits {N n : ℕ}
    (e : Fin (n + 1) ≃ Fin N × Bool) (b : Fin (n + 1) → Bool)
    (i : Fin N) : Bool × Bool :=
  (b (e.symm (i,false)), b (e.symm (i,true)))

@[expose] def parallelPairTotalEnergy {N n : ℕ}
    (s : Bool → Vertex) (e : Fin (n + 1) ≃ Fin N × Bool)
    (J : ℝ) (b : Fin (n + 1) → Bool) : ℝ :=
  ∑ i, radialLogicalEnergy J (s false) (s true) (parallelPairBits e b i)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem parallelRegisterInteraction_basis {s : Bool → Vertex} {N n : ℕ}
    (f : ParallelPairFamily s
      (Real.sqrt (radialCellRange (s false) (s true) ^ 2 + 1)) N)
    (e : Fin (n + 1) ≃ Fin N × Bool) (J : ℝ) (b : Fin (n + 1) → Bool) :
    parallelRegisterInteraction n J (radialCellRange (s false) (s true))
      (registerFiniteBasis n (fun j => naturalRegisterRing (parallelPairCenters f e j)) b) =
      ((∑ i, radialLogicalWeight J (s false) (s true) (parallelPairBits e b i) : ℝ) : ℂ) •
        registerFiniteBasis n (fun j => naturalRegisterRing (parallelPairCenters f e j)) b := by
  classical
  let B := registerFiniteBasis n (fun j => naturalRegisterRing (parallelPairCenters f e j)) b
  apply lp.ext
  funext x
  rw [parallelRegisterInteraction_apply]
  change (parallelRegisterWeight n J (radialCellRange (s false) (s true)) x : ℂ) * B x =
    ((∑ i, radialLogicalWeight J (s false) (s true) (parallelPairBits e b i) : ℝ) : ℂ) * B x
  by_cases hz : B x = 0
  · rw [hz,mul_zero,mul_zero]
  · have hn (j : Fin (n + 1)) :
        naturalRegisterRing (parallelPairCenters f e j) (b j) (registerCoordinates n x j) ≠ 0 := by
      intro hj
      apply hz
      unfold B registerFiniteBasis
      rw [registerNonemptyProduct_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ j) hj
    have hh (i : Fin N) (k : Bool) : naturalRegisterRing (f.center i k)
        (b (e.symm (i,k))) (registerCoordinates n x (e.symm (i,k))) ≠ 0 := by
      have h := hn (e.symm (i,k))
      simpa only [parallelPairCenters, Equiv.apply_symm_apply] using h
    have hw := parallelPairFamily_weight_on_support f J
      (fun i k => b (e.symm (i,k))) (fun p => registerCoordinates n x (e.symm p)) hh
    unfold parallelRegisterWeight
    rw [← parallelRadialWeight_relabel e.symm J (radialCellRange (s false) (s true))
      (registerCoordinates n x), hw]
    rfl

theorem parallelPair_energy_sum {N n : ℕ} (s : Bool → Vertex)
    (e : Fin (n + 1) ≃ Fin N × Bool) (J : ℝ) (b : Fin (n + 1) → Bool) :
    (∑ j, radialRingEnergy (b j)) +
      (∑ i, radialLogicalWeight J (s false) (s true) (parallelPairBits e b i)) =
      parallelPairTotalEnergy s e J b := by
  have h : (∑ j, radialRingEnergy (b j)) =
      ∑ p : Fin N × Bool, radialRingEnergy (b (e.symm p)) := by
    apply Fintype.sum_equiv e
    intro j
    rw [Equiv.symm_apply_apply]
  rw [h,Fintype.sum_prod_type]
  simp only [parallelSum_bool]
  unfold parallelPairTotalEnergy radialLogicalEnergy
  rw [← Finset.sum_add_distrib]
  rfl

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem naturalParallelRadialHamiltonian_basis {s : Bool → Vertex} {N n : ℕ}
    (f : ParallelPairFamily s
      (Real.sqrt (radialCellRange (s false) (s true) ^ 2 + 1)) N)
    (e : Fin (n + 1) ≃ Fin N × Bool) (J : ℝ) (b : Fin (n + 1) → Bool) :
    naturalParallelRadialHamiltonian n J (radialCellRange (s false) (s true))
      (registerFiniteBasis n (fun j => naturalRegisterRing (parallelPairCenters f e j)) b) =
      (parallelPairTotalEnergy s e J b : ℂ) •
        registerFiniteBasis n (fun j => naturalRegisterRing (parallelPairCenters f e j)) b := by
  let h := naturalComplexFamilyHamiltonian ∅ (fun _ => 0) (fun _ => 0)
  let B := registerFiniteBasis n (fun j => naturalRegisterRing (parallelPairCenters f e j)) b
  have he (j : Fin (n + 1)) :
      h (naturalRegisterRing (parallelPairCenters f e j) (b j)) =
        (radialRingEnergy (b j) : ℂ) • naturalRegisterRing (parallelPairCenters f e j) (b j) :=
    radialRegisterRing_eigen _ (f.remote (e j).1 (e j).2)
      (f.recurrence (e j).1 (e j).2) (b j)
  have hfree : registerNonemptyHamiltonian h n B =
      ((∑ j, radialRingEnergy (b j) : ℝ) : ℂ) • B :=
    parallelRegister_free_eigen h n _ _ he
  change registerNonemptyHamiltonian h n B +
    parallelRegisterInteraction n J (radialCellRange (s false) (s true)) B = _
  rw [hfree, parallelRegisterInteraction_basis f e J b, ← add_smul,
    ← Complex.ofReal_add, parallelPair_energy_sum s e J b]

theorem naturalParallelRadialHamiltonian_invariant {s : Bool → Vertex} {N n : ℕ}
    (f : ParallelPairFamily s
      (Real.sqrt (radialCellRange (s false) (s true) ^ 2 + 1)) N)
    (e : Fin (n + 1) ≃ Fin N × Bool) (J : ℝ) (g : NaturalFiniteRegisterHilbert n)
    (hg : g ∈ registerFinitePlane n (fun j => naturalRegisterRing (parallelPairCenters f e j))) :
    naturalParallelRadialHamiltonian n J (radialCellRange (s false) (s true)) g ∈
      registerFinitePlane n (fun j => naturalRegisterRing (parallelPairCenters f e j)) := by
  let K := registerFinitePlane n (fun j => naturalRegisterRing (parallelPairCenters f e j))
  let H := naturalParallelRadialHamiltonian n J (radialCellRange (s false) (s true))
  have hk : K ≤ K.comap H.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨b,rfl⟩
    change H (registerFiniteBasis n (fun j => naturalRegisterRing (parallelPairCenters f e j)) b) ∈ K
    rw [show H = naturalParallelRadialHamiltonian n J (radialCellRange (s false) (s true)) from rfl,
      naturalParallelRadialHamiltonian_basis f e J b]
    exact K.smul_mem _ (registerFiniteBasis_mem n _ _)
  exact hk hg

theorem naturalParallelRadialPropagator_basis {s : Bool → Vertex} {N n : ℕ}
    (f : ParallelPairFamily s
      (Real.sqrt (radialCellRange (s false) (s true) ^ 2 + 1)) N)
    (e : Fin (n + 1) ≃ Fin N × Bool) (J t : ℝ) (b : Fin (n + 1) → Bool) :
    registerPropagator (naturalParallelRadialHamiltonian n J (radialCellRange (s false) (s true))) t
      (registerFiniteBasis n (fun j => naturalRegisterRing (parallelPairCenters f e j)) b) =
      radialEnergyPhase (parallelPairTotalEnergy s e J b) t •
        registerFiniteBasis n (fun j => naturalRegisterRing (parallelPairCenters f e j)) b :=
  registerPropagator_eigen _ _ _ (naturalParallelRadialHamiltonian_basis f e J b) t

theorem parallelEnergyPhase_sum {ι : Type*} [Fintype ι] (E : ι → ℝ) (t : ℝ) :
    radialEnergyPhase (∑ i, E i) t = ∏ i, radialEnergyPhase (E i) t := by
  classical
  have h (S : Finset ι) :
      radialEnergyPhase (∑ i ∈ S, E i) t = ∏ i ∈ S, radialEnergyPhase (E i) t := by
    induction S using Finset.induction_on with
    | empty => simp [radialEnergyPhase]
    | insert i S hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi, radialEnergyPhase_add, ih]
  exact h Finset.univ

theorem naturalParallelRadialPropagator_factorizedPhase {s : Bool → Vertex} {N n : ℕ}
    (f : ParallelPairFamily s
      (Real.sqrt (radialCellRange (s false) (s true) ^ 2 + 1)) N)
    (e : Fin (n + 1) ≃ Fin N × Bool) (J t : ℝ) (b : Fin (n + 1) → Bool) :
    registerPropagator (naturalParallelRadialHamiltonian n J (radialCellRange (s false) (s true))) t
      (registerFiniteBasis n (fun j => naturalRegisterRing (parallelPairCenters f e j)) b) =
      (∏ i, radialEnergyPhase (radialLogicalEnergy J (s false) (s true)
        (parallelPairBits e b i)) t) •
        registerFiniteBasis n (fun j => naturalRegisterRing (parallelPairCenters f e j)) b := by
  rw [naturalParallelRadialPropagator_basis f e J t b]
  unfold parallelPairTotalEnergy
  rw [parallelEnergyPhase_sum]

end
end SpectralGeometry.AmmannBeenker
