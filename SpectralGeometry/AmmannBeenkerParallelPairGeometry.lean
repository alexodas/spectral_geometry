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

/-! ## Exact balanced-input evolution and occupation -/

open scoped InnerProductSpace in
theorem parallelOrthonormal_amplitude {α ι : Type*} [Fintype ι]
    (B : ι → RegisterL2 α) (hB : Orthonormal ℂ B)
    (a : ι → ℂ) (p : ι) :
    inner ℂ (B p) (∑ q, a q • B q) = a p := by
  classical
  have ho := orthonormal_iff_ite.mp hB
  rw [inner_sum]
  simp only [inner_smul_right, ho]
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hne
    simp [Ne.symm hne]
  · simp

open scoped InnerProductSpace in
theorem parallelOrthonormal_expansion {α ι : Type*} [Fintype ι]
    (B : ι → RegisterL2 α) (hB : Orthonormal ℂ B)
    (g : RegisterL2 α) (hg : g ∈ Submodule.span ℂ (Set.range B)) :
    g = ∑ q, inner ℂ (B q) g • B q := by
  classical
  have ho := orthonormal_iff_ite.mp hB
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨p,rfl⟩ := hg
    symm
    rw [Finset.sum_eq_single p]
    · rw [ho, if_pos rfl, one_smul]
    · intro q _ hne
      rw [ho, if_neg hne, zero_smul]
    · simp
  | zero => simp
  | add g h hg hh ig ih =>
    simp only [inner_add_right, add_smul, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) ig ih
  | smul z g hg ig =>
    simp only [inner_smul_right, ← smul_smul]
    rw [← Finset.smul_sum]
    exact congrArg (fun w => z • w) ig

@[expose] def parallelDarkCoefficient : ℂ := ((Real.sqrt 8 / 4 : ℝ) : ℂ)

theorem parallelDarkCoefficient_sq :
    parallelDarkCoefficient * parallelDarkCoefficient = (1 / 2 : ℂ) := by
  have h : (Real.sqrt 8 / 4 : ℝ) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)]
    norm_num
  unfold parallelDarkCoefficient
  rw [← Complex.ofReal_mul, ← pow_two, h]
  norm_num

theorem parallelDark_ring (v : Vertex) :
    registerRealEmbed (naturalRemoteDark v.val) =
      parallelDarkCoefficient • naturalRegisterRing v false +
      parallelDarkCoefficient • naturalRegisterRing v true := by
  have h := naturalRegisterState_ring v 1 0
  rw [naturalRegisterState_embed] at h
  simpa [parallelDarkCoefficient] using h

theorem parallelDark_mem (v : Vertex) :
    registerRealEmbed (naturalRemoteDark v.val) ∈
      Submodule.span ℂ (Set.range (naturalRegisterRing v)) := by
  rw [parallelDark_ring]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨false,rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨true,rfl⟩))

open scoped InnerProductSpace in
theorem parallelDark_amplitude (v : Vertex)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (b : Bool) :
    inner ℂ (naturalRegisterRing v b) (registerRealEmbed (naturalRemoteDark v.val)) =
      parallelDarkCoefficient := by
  have ho := orthonormal_iff_ite.mp (naturalRegisterRing_orthonormal v hrec)
  rw [parallelDark_ring, inner_add_right, inner_smul_right, inner_smul_right]
  simp only [ho]
  cases b <;> simp

theorem parallelProd_bool {A : Type*} [CommMonoid A] (g : Bool → A) :
    (∏ k : Bool, g k) = g false * g true := by
  have h : (Finset.univ : Finset Bool) = {false,true} := by decide
  rw [h]
  simp

open scoped InnerProductSpace in
theorem parallelInitial_amplitude {s : Bool → Vertex} {D : ℝ} {N n : ℕ}
    (f : ParallelPairFamily s D N) (e : Fin (n + 1) ≃ Fin N × Bool)
    (b : Fin (n + 1) → Bool) :
    inner ℂ (registerFiniteBasis n (fun j => naturalRegisterRing (parallelPairCenters f e j)) b)
      (naturalFiniteRegisterInitial n (parallelPairCenters f e)) =
      ∏ _i : Fin N, (1 / 2 : ℂ) := by
  unfold registerFiniteBasis naturalFiniteRegisterInitial
  rw [registerNonemptyProduct_inner]
  have h : (∏ j : Fin (n + 1), inner ℂ
      (naturalRegisterRing (parallelPairCenters f e j) (b j))
      (registerRealEmbed (naturalRemoteDark (parallelPairCenters f e j).val))) =
      ∏ _j : Fin (n + 1), parallelDarkCoefficient := by
    apply Finset.prod_congr rfl
    intro j _
    exact parallelDark_amplitude _ (f.recurrence (e j).1 (e j).2) _
  rw [h]
  calc
    _ = ∏ _p : Fin N × Bool, parallelDarkCoefficient := by
      apply Fintype.prod_equiv e
      intro j
      rfl
    _ = _ := by
      rw [Fintype.prod_prod_type]
      simp only [parallelProd_bool, parallelDarkCoefficient_sq]

@[expose] def naturalParallelRadialPath {s : Bool → Vertex} {N n : ℕ}
    (f : ParallelPairFamily s
      (Real.sqrt (radialCellRange (s false) (s true) ^ 2 + 1)) N)
    (e : Fin (n + 1) ≃ Fin N × Bool) (J t : ℝ) : NaturalFiniteRegisterHilbert n :=
  registerPropagator (naturalParallelRadialHamiltonian n J (radialCellRange (s false) (s true))) t
    (naturalFiniteRegisterInitial n (parallelPairCenters f e))

theorem parallelInitial_mem {s : Bool → Vertex} {D : ℝ} {N n : ℕ}
    (f : ParallelPairFamily s D N) (e : Fin (n + 1) ≃ Fin N × Bool) :
    naturalFiniteRegisterInitial n (parallelPairCenters f e) ∈
      registerFinitePlane n (fun j => naturalRegisterRing (parallelPairCenters f e j)) := by
  apply registerFinitePlane_product_mem
  intro j
  exact parallelDark_mem _

set_option maxHeartbeats 1000000 in
open scoped InnerProductSpace in
/-- The actual full-space evolution from the product of dark modes
has the tensor-product coefficient array of N identical pair states. -/
theorem naturalParallelRadialPath_expansion {s : Bool → Vertex} {N n : ℕ}
    (f : ParallelPairFamily s
      (Real.sqrt (radialCellRange (s false) (s true) ^ 2 + 1)) N)
    (e : Fin (n + 1) ≃ Fin N × Bool) (J t : ℝ) :
    naturalParallelRadialPath f e J t =
      ∑ b : Fin (n + 1) → Bool,
        (∏ i, radialEncodedCoefficient J (s false) (s true) t (parallelPairBits e b i)) •
          registerFiniteBasis n (fun j => naturalRegisterRing (parallelPairCenters f e j)) b := by
  classical
  let B := registerFiniteBasis n (fun j => naturalRegisterRing (parallelPairCenters f e j))
  let g := naturalFiniteRegisterInitial n (parallelPairCenters f e)
  have ho : Orthonormal ℂ B := naturalFiniteRegisterBasis_orthonormal n _
    (fun j => f.recurrence (e j).1 (e j).2)
  have hg : g = ∑ b, (∏ _i : Fin N, (1 / 2 : ℂ)) • B b := by
    calc
      g = ∑ b, inner ℂ (B b) g • B b :=
        parallelOrthonormal_expansion B ho g (parallelInitial_mem f e)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro b _
        rw [show inner ℂ (B b) g = ∏ _i : Fin N, (1 / 2 : ℂ) from
          parallelInitial_amplitude f e b]
  change registerPropagator
    (naturalParallelRadialHamiltonian n J (radialCellRange (s false) (s true))) t g = _
  rw [hg,map_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [map_smul]
  change (∏ _i : Fin N, (1 / 2 : ℂ)) •
    registerPropagator (naturalParallelRadialHamiltonian n J (radialCellRange (s false) (s true))) t
      (registerFiniteBasis n (fun j => naturalRegisterRing (parallelPairCenters f e j)) b) = _
  rw [naturalParallelRadialPropagator_factorizedPhase f e J t b, smul_smul]
  simp only [radialEncodedCoefficient, Finset.prod_mul_distrib]

open scoped InnerProductSpace in
theorem naturalParallelRadialPath_amplitude {s : Bool → Vertex} {N n : ℕ}
    (f : ParallelPairFamily s
      (Real.sqrt (radialCellRange (s false) (s true) ^ 2 + 1)) N)
    (e : Fin (n + 1) ≃ Fin N × Bool) (J t : ℝ) (b : Fin (n + 1) → Bool) :
    inner ℂ (registerFiniteBasis n (fun j => naturalRegisterRing (parallelPairCenters f e j)) b)
      (naturalParallelRadialPath f e J t) =
      ∏ i, radialEncodedCoefficient J (s false) (s true) t (parallelPairBits e b i) := by
  rw [naturalParallelRadialPath_expansion f e J t]
  exact parallelOrthonormal_amplitude _
    (naturalFiniteRegisterBasis_orthonormal n _ (fun j => f.recurrence (e j).1 (e j).2)) _ b

theorem naturalParallelRadialPath_mem {s : Bool → Vertex} {N n : ℕ}
    (f : ParallelPairFamily s
      (Real.sqrt (radialCellRange (s false) (s true) ^ 2 + 1)) N)
    (e : Fin (n + 1) ≃ Fin N × Bool) (J t : ℝ) :
    naturalParallelRadialPath f e J t ∈
      registerFinitePlane n (fun j => naturalRegisterRing (parallelPairCenters f e j)) := by
  unfold naturalParallelRadialPath
  exact registerPropagator_mem _ _ (registerFinitePlane_closed n _)
    (naturalParallelRadialHamiltonian_invariant f e J) _ (parallelInitial_mem f e) t

theorem parallelDark_norm (v : Vertex)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n) :
    ‖registerRealEmbed (naturalRemoteDark v.val)‖ = 1 := by
  have h := naturalRegisterState_norm_sq v hrec (1,0)
  rw [naturalRegisterState_embed] at h
  simp only [one_smul, zero_smul, add_zero, norm_one, norm_zero] at h
  have hh : ‖registerRealEmbed (naturalRemoteDark v.val)‖ ^ 2 = (1 : ℝ) ^ 2 := by
    norm_num at h ⊢
    exact h
  exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hh

theorem naturalParallelRadialPath_norm {s : Bool → Vertex} {N n : ℕ}
    (f : ParallelPairFamily s
      (Real.sqrt (radialCellRange (s false) (s true) ^ 2 + 1)) N)
    (e : Fin (n + 1) ≃ Fin N × Bool) (J t : ℝ) :
    ‖naturalParallelRadialPath f e J t‖ = 1 := by
  unfold naturalParallelRadialPath
  rw [registerPropagator_norm _ (naturalParallelRadialHamiltonian_selfAdjoint n J _)]
  exact registerNonemptyProduct_unit n _
    (fun j => parallelDark_norm _ (f.recurrence (e j).1 (e j).2))

theorem parallelPairCenters_injective {s : Bool → Vertex} {D : ℝ} {N n : ℕ}
    (f : ParallelPairFamily s D N) (e : Fin (n + 1) ≃ Fin N × Bool) :
    Function.Injective (parallelPairCenters f e) := by
  intro i j h
  exact e.injective (f.injective h)

@[expose] def parallelPairCenterSet {s : Bool → Vertex} {D : ℝ} {N n : ℕ}
    (f : ParallelPairFamily s D N) (e : Fin (n + 1) ≃ Fin N × Bool) : Finset Vertex :=
  Finset.univ.image (parallelPairCenters f e)

theorem parallelPairCenterSet_mem {s : Bool → Vertex} {D : ℝ} {N n : ℕ}
    (f : ParallelPairFamily s D N) (e : Fin (n + 1) ≃ Fin N × Bool)
    (j : Fin (n + 1)) : parallelPairCenters f e j ∈ parallelPairCenterSet f e :=
  Finset.mem_image_of_mem _ (Finset.mem_univ j)

set_option maxRecDepth 4096 in
theorem parallelPairCenterSet_disjoint {s : Bool → Vertex} {D : ℝ} {N n : ℕ}
    (f : ParallelPairFamily s D N) (e : Fin (n + 1) ≃ Fin N × Bool) :
    ∀ v ∈ parallelPairCenterSet f e, ∀ w ∈ parallelPairCenterSet f e, v ≠ w →
      ∀ a ∈ centralRecurrenceLifts, ∀ b ∈ centralRecurrenceLifts, a + v.val ≠ b + w.val := by
  intro v hv w hw hne
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hw
  exact f.disjoint (e i).1 (e j).1 (e i).2 (e j).2
    (fun h => hne (congrArg (fun p : Fin N × Bool => f.center p.1 p.2) h))

theorem naturalParallelRadialPath_occupation {s : Bool → Vertex} {N n : ℕ}
    (f : ParallelPairFamily s
      (Real.sqrt (radialCellRange (s false) (s true) ^ 2 + 1)) N)
    (e : Fin (n + 1) ≃ Fin N × Bool) (J t : ℝ)
    (x : RegisterNonemptyCoordinates Vertex n) (hx : naturalParallelRadialPath f e J t x ≠ 0) :
    ∀ j, ∃! k, naturalRegisterCell (parallelPairCenters f e j) (registerCoordinates n x k) :=
  naturalFinitePlane_occupation n (parallelPairCenterSet f e)
    (parallelPairCenterSet_disjoint f e) _ (parallelPairCenterSet_mem f e)
    (parallelPairCenters_injective f e) _ (naturalParallelRadialPath_mem f e J t) x hx

theorem naturalParallelRadialPropagator_exchange (fermionic : Bool) (n : ℕ)
    (J R : ℝ) (g : NaturalFiniteRegisterHilbert n) (t : ℝ) :
    registerPropagator (naturalParallelRadialHamiltonian n J R) t
      (registerFiniteExchange fermionic n g) =
    registerFiniteExchange fermionic n
      (registerPropagator (naturalParallelRadialHamiltonian n J R) t g) := by
  let A := registerFiniteExchange fermionic n
  let H := naturalParallelRadialHamiltonian n J R
  let G := t • registerGenerator H
  have hG (x : NaturalFiniteRegisterHilbert n) : G (A x) = A (G x) := by
    change (t : ℂ) • ((-Complex.I) • H (A x)) = A ((t : ℂ) • ((-Complex.I) • H x))
    rw [map_smul,map_smul,naturalParallelRadialHamiltonian_exchange]
  have hp (k : ℕ) : (G ^ k) (A g) = A ((G ^ k) g) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ']
      change G ((G ^ k) (A g)) = A (G ((G ^ k) g))
      rw [ih,hG]
  let L := ContinuousLinearMap.apply ℂ (NaturalFiniteRegisterHilbert n) g
  let M := ContinuousLinearMap.apply ℂ (NaturalFiniteRegisterHilbert n) (A g)
  have hs := NormedSpace.expSeries_summable' (𝕂 := ℂ) G
  change NormedSpace.exp G (A g) = A (NormedSpace.exp G g)
  rw [NormedSpace.exp_eq_tsum ℂ]
  change M (∑' k : ℕ, ((Nat.factorial k : ℂ)⁻¹) • G ^ k) =
    A (L (∑' k : ℕ, ((Nat.factorial k : ℂ)⁻¹) • G ^ k))
  rw [M.map_tsum hs,L.map_tsum hs,A.map_tsum (L.summable hs)]
  apply tsum_congr
  intro k
  change ((Nat.factorial k : ℂ)⁻¹) • (G ^ k) (A g) =
    A (((Nat.factorial k : ℂ)⁻¹) • (G ^ k) g)
  rw [hp,map_smul]

@[expose] def naturalParallelExchangePath {s : Bool → Vertex} {N n : ℕ}
    (f : ParallelPairFamily s
      (Real.sqrt (radialCellRange (s false) (s true) ^ 2 + 1)) N)
    (e : Fin (n + 1) ≃ Fin N × Bool) (fermionic : Bool) (J t : ℝ) :
    NaturalFiniteRegisterHilbert n :=
  registerPropagator (naturalParallelRadialHamiltonian n J (radialCellRange (s false) (s true))) t
    (registerFiniteExchange fermionic n (naturalFiniteRegisterInitial n (parallelPairCenters f e)))

theorem naturalParallelExchangePath_eq {s : Bool → Vertex} {N n : ℕ}
    (f : ParallelPairFamily s
      (Real.sqrt (radialCellRange (s false) (s true) ^ 2 + 1)) N)
    (e : Fin (n + 1) ≃ Fin N × Bool) (fermionic : Bool) (J t : ℝ) :
    naturalParallelExchangePath f e fermionic J t =
      registerFiniteExchange fermionic n (naturalParallelRadialPath f e J t) :=
  naturalParallelRadialPropagator_exchange fermionic n J _ _ t

open scoped InnerProductSpace in
theorem naturalParallelExchangePath_amplitude {s : Bool → Vertex} {N n : ℕ}
    (f : ParallelPairFamily s
      (Real.sqrt (radialCellRange (s false) (s true) ^ 2 + 1)) N)
    (e : Fin (n + 1) ≃ Fin N × Bool) (fermionic : Bool) (J t : ℝ)
    (b : Fin (n + 1) → Bool) :
    inner ℂ (naturalFiniteExchangeBasis fermionic n (parallelPairCenters f e) b)
      (naturalParallelExchangePath f e fermionic J t) =
      ∏ i, radialEncodedCoefficient J (s false) (s true) t (parallelPairBits e b i) := by
  rw [naturalParallelExchangePath_eq]
  unfold naturalFiniteExchangeBasis
  rw [naturalFiniteExchange_inner fermionic n (parallelPairCenterSet f e)
    (parallelPairCenterSet_disjoint f e) _ (parallelPairCenterSet_mem f e)
    (parallelPairCenters_injective f e) _ _ (registerFiniteBasis_mem n _ _)
    (naturalParallelRadialPath_mem f e J t)]
  exact naturalParallelRadialPath_amplitude f e J t b

theorem naturalParallelExchangePath_mem {s : Bool → Vertex} {N n : ℕ}
    (f : ParallelPairFamily s
      (Real.sqrt (radialCellRange (s false) (s true) ^ 2 + 1)) N)
    (e : Fin (n + 1) ≃ Fin N × Bool) (fermionic : Bool) (J t : ℝ) :
    naturalParallelExchangePath f e fermionic J t ∈
      naturalFiniteExchangePlane fermionic n (parallelPairCenters f e) := by
  rw [naturalParallelExchangePath_eq]
  exact naturalFiniteExchange_mem _ _ _ _ (naturalParallelRadialPath_mem f e J t)

theorem naturalParallelExchangePath_norm {s : Bool → Vertex} {N n : ℕ}
    (f : ParallelPairFamily s
      (Real.sqrt (radialCellRange (s false) (s true) ^ 2 + 1)) N)
    (e : Fin (n + 1) ≃ Fin N × Bool) (fermionic : Bool) (J t : ℝ) :
    ‖naturalParallelExchangePath f e fermionic J t‖ = 1 := by
  rw [naturalParallelExchangePath_eq, naturalFiniteExchange_norm fermionic n
    (parallelPairCenterSet f e) (parallelPairCenterSet_disjoint f e) _
    (parallelPairCenterSet_mem f e) (parallelPairCenters_injective f e) _
    (naturalParallelRadialPath_mem f e J t), naturalParallelRadialPath_norm]

theorem naturalParallelExchangePath_occupation {s : Bool → Vertex} {N n : ℕ}
    (f : ParallelPairFamily s
      (Real.sqrt (radialCellRange (s false) (s true) ^ 2 + 1)) N)
    (e : Fin (n + 1) ≃ Fin N × Bool) (fermionic : Bool) (J t : ℝ)
    (x : RegisterNonemptyCoordinates Vertex n)
    (hx : naturalParallelExchangePath f e fermionic J t x ≠ 0) :
    ∀ j, ∃! k, naturalRegisterCell (parallelPairCenters f e j) (registerCoordinates n x k) :=
  naturalFiniteExchange_occupation fermionic n (parallelPairCenterSet f e)
    (parallelPairCenterSet_disjoint f e) _ (parallelPairCenterSet_mem f e)
    (parallelPairCenters_injective f e) _ (naturalParallelExchangePath_mem f e fermionic J t) x hx

/-- All positive pair counts have a coordinate enumeration of exactly
twice as many particles in the existing finite-register Hilbert space. -/
theorem parallelPairEnumeration (N : ℕ) :
    Nonempty (Fin (2 * N + 1 + 1) ≃ Fin (N + 1) × Bool) := by
  apply Nonempty.intro
  apply Fintype.equivOfCardEq
  simp [Fintype.card_prod]
  omega

theorem parallelPairCommonConcurrence (s : Bool → Vertex) (J c : ℝ)
    (hJ : 0 < J) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    0 ≤ radialPulseDuration J c ∧
      radialPulseDuration J c ≤ Real.pi / (4 * J) ∧
      radialLogicalConcurrence
        (radialEncodedCoefficient J (s false) (s true) (radialPulseDuration J c)) = c := by
  exact ⟨radialPulseDuration_nonneg hJ hc0, radialPulseDuration_le hJ,
    (radialEncodedCoefficient_concurrence J (s false) (s true) _).trans
      (radialPulseDuration_exact hJ hc0 hc1)⟩

/-! ## Assembled B11 statement

A single fixed seed determines the range for every positive finite
pair count. The cells can be selected before the strength and target
concurrence. The certificate concerns the actual full-space
propagator from the compact dark product, in all three statistics.
-/

theorem parallelPairBits_surjective {N n : ℕ}
    (e : Fin (n + 1) ≃ Fin N × Bool) :
    Function.Surjective (parallelPairBits e) := by
  intro p
  refine ⟨fun j => if (e j).2 then (p (e j).1).2 else (p (e j).1).1,?_⟩
  funext i
  simp [parallelPairBits]

theorem parallelPairBits_injective {N n : ℕ}
    (e : Fin (n + 1) ≃ Fin N × Bool) :
    Function.Injective (parallelPairBits e) := by
  intro b d h
  funext j
  have hj : e.symm (e j) = j := e.symm_apply_apply j
  have hi := congrFun h (e j).1
  cases hk : (e j).2
  · have he : ((e j).1,false) = e j := Prod.ext rfl hk.symm
    have hh := congrArg Prod.fst hi
    change b (e.symm ((e j).1,false)) = d (e.symm ((e j).1,false)) at hh
    rwa [he,hj] at hh
  · have he : ((e j).1,true) = e j := Prod.ext rfl hk.symm
    have hh := congrArg Prod.snd hi
    change b (e.symm ((e j).1,true)) = d (e.symm ((e j).1,true)) at hh
    rwa [he,hj] at hh

open scoped InnerProductSpace in
theorem naturalParallelRadialHamiltonian_orthogonal_invariant {s : Bool → Vertex} {N n : ℕ}
    (f : ParallelPairFamily s
      (Real.sqrt (radialCellRange (s false) (s true) ^ 2 + 1)) N)
    (e : Fin (n + 1) ≃ Fin N × Bool) (J : ℝ)
    (g : NaturalFiniteRegisterHilbert n)
    (hg : g ∈ (registerFinitePlane n (fun j => naturalRegisterRing (parallelPairCenters f e j)))ᗮ) :
    naturalParallelRadialHamiltonian n J (radialCellRange (s false) (s true)) g ∈
      (registerFinitePlane n (fun j => naturalRegisterRing (parallelPairCenters f e j)))ᗮ :=
  registerInvariant_orthogonal _
    (fun x y => (naturalParallelRadialHamiltonian_selfAdjoint n J _).isSymmetric x y) _
    (naturalParallelRadialHamiltonian_invariant f e J) g hg

open scoped InnerProductSpace in
theorem parallelPairFamily_orderedAmplitude {s : Bool → Vertex} {D : ℝ} {N : ℕ}
    (f : ParallelPairFamily s D N) (J t : ℝ) (i : Fin N) (p : Bool × Bool) :
    inner ℂ (naturalPairBasis (f.center i false) (f.center i true) p)
      (radialOrderedPath J (f.center i false) (f.center i true) t) =
        radialEncodedCoefficient J (s false) (s true) t p := by
  rw [radialOrderedPath_amplitude J _ _ (f.remote i false) (f.remote i true)
    (f.recurrence i false) (f.recurrence i true)]
  unfold radialEncodedCoefficient
  rw [parallelPairFamily_energy f i J p]

open scoped InnerProductSpace in
/-- The properties of the actual simultaneous radial pulse, for a
certified family of translated pairs. All assertions about the paths
hold for every real time, hence on every admissible pulse interval. -/
structure ParallelPairPreparationCertificate {s : Bool → Vertex} {N n : ℕ}
    (f : ParallelPairFamily s
      (Real.sqrt (radialCellRange (s false) (s true) ^ 2 + 1)) N)
    (e : Fin (n + 1) ≃ Fin N × Bool) (J : ℝ) : Prop where
  wordBijection : Function.Bijective (parallelPairBits e)
  selfAdjoint : IsSelfAdjoint
    (naturalParallelRadialHamiltonian n J (radialCellRange (s false) (s true)))
  expansion : ∀ t : ℝ, naturalParallelRadialPath f e J t =
    ∑ b : Fin (n + 1) → Bool,
      (∏ i, radialEncodedCoefficient J (s false) (s true) t (parallelPairBits e b i)) •
        registerFiniteBasis n (fun j => naturalRegisterRing (parallelPairCenters f e j)) b
  reducing : ∀ g : NaturalFiniteRegisterHilbert n,
    (g ∈ registerFinitePlane n (fun j => naturalRegisterRing (parallelPairCenters f e j)) →
      naturalParallelRadialHamiltonian n J (radialCellRange (s false) (s true)) g ∈
        registerFinitePlane n (fun j => naturalRegisterRing (parallelPairCenters f e j))) ∧
    (g ∈ (registerFinitePlane n (fun j => naturalRegisterRing (parallelPairCenters f e j)))ᗮ →
      naturalParallelRadialHamiltonian n J (radialCellRange (s false) (s true)) g ∈
        (registerFinitePlane n (fun j => naturalRegisterRing (parallelPairCenters f e j)))ᗮ)
  ordered : ∀ t : ℝ,
    ‖naturalParallelRadialPath f e J t‖ = 1 ∧
    naturalParallelRadialPath f e J t ∈
      registerFinitePlane n (fun j => naturalRegisterRing (parallelPairCenters f e j)) ∧
    (∀ b : Fin (n + 1) → Bool,
      inner ℂ (registerFiniteBasis n (fun j => naturalRegisterRing (parallelPairCenters f e j)) b)
        (naturalParallelRadialPath f e J t) =
        ∏ i, radialEncodedCoefficient J (s false) (s true) t (parallelPairBits e b i)) ∧
    (∀ x : RegisterNonemptyCoordinates Vertex n, naturalParallelRadialPath f e J t x ≠ 0 →
      ∀ j, ∃! k, naturalRegisterCell (parallelPairCenters f e j) (registerCoordinates n x k))
  exchange : ∀ (fermionic : Bool) (t : ℝ),
    naturalParallelExchangePath f e fermionic J t =
      registerFiniteExchange fermionic n (naturalParallelRadialPath f e J t) ∧
    ‖naturalParallelExchangePath f e fermionic J t‖ = 1 ∧
    naturalParallelExchangePath f e fermionic J t ∈
      naturalFiniteExchangePlane fermionic n (parallelPairCenters f e) ∧
    (∀ b : Fin (n + 1) → Bool,
      inner ℂ (naturalFiniteExchangeBasis fermionic n (parallelPairCenters f e) b)
        (naturalParallelExchangePath f e fermionic J t) =
        ∏ i, radialEncodedCoefficient J (s false) (s true) t (parallelPairBits e b i)) ∧
    (∀ x : RegisterNonemptyCoordinates Vertex n, naturalParallelExchangePath f e fermionic J t x ≠ 0 →
      ∀ j, ∃! k, naturalRegisterCell (parallelPairCenters f e j) (registerCoordinates n x k))
  isolatedAmplitude : ∀ (t : ℝ) (i : Fin N) (p : Bool × Bool),
    inner ℂ (naturalPairBasis (f.center i false) (f.center i true) p)
      (radialOrderedPath J (f.center i false) (f.center i true) t) =
      radialEncodedCoefficient J (s false) (s true) t p
  target : ∀ c : ℝ, 0 ≤ c → c ≤ 1 →
    0 ≤ radialPulseDuration J c ∧
    radialPulseDuration J c ≤ Real.pi / (4 * J) ∧
    radialLogicalConcurrence
      (radialEncodedCoefficient J (s false) (s true) (radialPulseDuration J c)) = c ∧
    (∀ i : Fin N,
      radialOrderedConcurrence (f.center i false) (f.center i true)
        (radialOrderedPath J (f.center i false) (f.center i true) (radialPulseDuration J c)) = c)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem naturalParallelPairPreparation_certificate {s : Bool → Vertex} {N n : ℕ}
    (f : ParallelPairFamily s
      (Real.sqrt (radialCellRange (s false) (s true) ^ 2 + 1)) N)
    (e : Fin (n + 1) ≃ Fin N × Bool) (J : ℝ) (hJ : 0 < J) :
    ParallelPairPreparationCertificate f e J := by
  refine ⟨⟨parallelPairBits_injective e,parallelPairBits_surjective e⟩,
    naturalParallelRadialHamiltonian_selfAdjoint n J _,
    naturalParallelRadialPath_expansion f e J,?_,?_,?_,
    parallelPairFamily_orderedAmplitude f J,?_⟩
  · intro g
    exact ⟨naturalParallelRadialHamiltonian_invariant f e J g,
      naturalParallelRadialHamiltonian_orthogonal_invariant f e J g⟩
  · intro t
    exact ⟨naturalParallelRadialPath_norm f e J t,
      naturalParallelRadialPath_mem f e J t,
      naturalParallelRadialPath_amplitude f e J t,
      naturalParallelRadialPath_occupation f e J t⟩
  · intro fermionic t
    exact ⟨naturalParallelExchangePath_eq f e fermionic J t,
      naturalParallelExchangePath_norm f e fermionic J t,
      naturalParallelExchangePath_mem f e fermionic J t,
      naturalParallelExchangePath_amplitude f e fermionic J t,
      naturalParallelExchangePath_occupation f e fermionic J t⟩
  · intro c hc0 hc1
    obtain ⟨ht0,ht1,hc⟩ := parallelPairCommonConcurrence s J c hJ hc0 hc1
    refine ⟨ht0,ht1,hc,?_⟩
    intro i
    exact radialOrderedPath_reaches J _ _ (f.remote i false) (f.remote i true)
      (f.recurrence i false) (f.recurrence i true) hJ c hc0 hc1

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
/-- Exact simultaneous preparation of arbitrarily many independent
identical entangled pairs without leakage. A single certified seed
on the canonical infinite Ammann–Beenker graph fixes the radial
profile range before the positive finite pair count is specified.
The same cells work for every positive strength and every target
concurrence in the unit interval; no collective gap is assumed. -/
theorem naturalParallelPairs_exact_preparation :
    ∃ s : Bool → Vertex, Function.Injective s ∧
      (∀ k, 4 < ‖position (s k)‖ ∧
        ∀ m ∈ centralRecurrenceLifts, Admitted (m + (s k).val) ↔ Admitted m) ∧
      (∀ k l, k ≠ l → ∀ a ∈ centralRecurrenceLifts, ∀ b ∈ centralRecurrenceLifts,
        a + (s k).val ≠ b + (s l).val) ∧
      ∀ N : ℕ, 0 < N →
        ∃ n : ℕ, n + 1 = 2 * N ∧
        ∃ f : ParallelPairFamily s
          (Real.sqrt (radialCellRange (s false) (s true) ^ 2 + 1)) N,
        ∃ e : Fin (n + 1) ≃ Fin N × Bool,
        ∀ J : ℝ, 0 < J → ParallelPairPreparationCertificate f e J := by
  obtain ⟨s,hs,hrec,hdis,hfamily⟩ := naturalParallelPairFamily_exists
  refine ⟨s,hs,hrec,hdis,?_⟩
  intro N hN
  cases N with
  | zero => omega
  | succ N =>
    obtain ⟨f⟩ := hfamily (N + 1)
    obtain ⟨e⟩ := parallelPairEnumeration N
    exact ⟨2 * N + 1,by omega,f,e,fun J hJ => naturalParallelPairPreparation_certificate f e J hJ⟩

end
end SpectralGeometry.AmmannBeenker
