module

public import SpectralGeometry.AmmannBeenkerNaturalEdgeResiduals

public section

/-!
# Algebra of the five incident edge families

The five rows of the coefficient array are u,v,w,x,y in cyclic order.
This module classifies the zeros of the explicit local residual table
and constructs linear coordinates for its pure hopping and pure
Laplacian cancellation spaces. The identification of the table with
the actual graph response is a separate geometric calculation.
-/

namespace SpectralGeometry.AmmannBeenker

noncomputable section

open scoped Classical

abbrev NaturalIncidentWeights := Fin 5 → Fin 8 → ℝ

@[expose] def naturalIndexMean (f : Fin 8 → ℝ) : ℝ :=
  (∑ i, f i) / 8

@[expose] def naturalIndexConstant (f : Fin 8 → ℝ) : Prop :=
  ∀ i, f i = f 0

@[expose] def naturalIndexAlternating (f : Fin 8 → ℝ) : Prop :=
  ∀ i, f i = if i.val % 2 = 0 then f 0 else f 1

@[expose] def naturalCenterSum (f : Fin 8 → ℝ) : ℝ :=
  ∑ i, naturalRingSign i * f i

theorem naturalRingSign_ne_zero (i : Fin 8) : naturalRingSign i ≠ 0 := by
  unfold naturalRingSign
  split_ifs <;> norm_num

theorem naturalRingSign_sq_eq_one (i : Fin 8) : naturalRingSign i ^ 2 = 1 := by
  unfold naturalRingSign
  split_ifs <;> norm_num

theorem naturalRingSign_next (i : Fin 8) :
    naturalRingSign (i + 1) = -naturalRingSign i := by
  fin_cases i <;> norm_num [naturalRingSign]

theorem naturalRingSign_prev (i : Fin 8) :
    naturalRingSign (i + 7) = -naturalRingSign i := by
  fin_cases i <;> norm_num [naturalRingSign]

theorem naturalCenterSum_explicit (f : Fin 8 → ℝ) :
    naturalCenterSum f = f 0 - f 1 + f 2 - f 3 + f 4 - f 5 + f 6 - f 7 := by
  norm_num [naturalCenterSum, Fin.sum_univ_succ, naturalRingSign] <;> ring

theorem naturalCenterSum_add (f g : Fin 8 → ℝ) :
    naturalCenterSum (f + g) = naturalCenterSum f + naturalCenterSum g := by
  simp only [naturalCenterSum, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem naturalCenterSum_smul (c : ℝ) (f : Fin 8 → ℝ) :
    naturalCenterSum (c • f) = c * naturalCenterSum f := by
  rw [naturalCenterSum, naturalCenterSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem naturalIndexConstant_mean (f : Fin 8 → ℝ) (hf : naturalIndexConstant f) :
    naturalIndexMean f = f 0 := by
  unfold naturalIndexMean
  have he : (∑ i, f i) = ∑ _ : Fin 8, f 0 := by
    apply Finset.sum_congr rfl
    intro i _
    exact hf i
  rw [he]
  simp [Finset.sum_const, nsmul_eq_mul]

theorem naturalIndexCentered_zero_iff (f : Fin 8 → ℝ) :
    (∀ i, f i - naturalIndexMean f = 0) ↔ naturalIndexConstant f := by
  constructor
  · intro h i
    exact (sub_eq_zero.mp (h i)).trans (sub_eq_zero.mp (h 0)).symm
  · intro h i
    rw [naturalIndexConstant_mean f h, h i, sub_self]

theorem naturalCenterSum_constant (f : Fin 8 → ℝ) (hf : naturalIndexConstant f) :
    naturalCenterSum f = 0 := by
  rw [naturalCenterSum_explicit]
  rw [hf 1, hf 2, hf 3, hf 4, hf 5, hf 6, hf 7]
  ring

@[expose] def naturalCrossD (e : NaturalIncidentWeights) (i : Fin 8) : ℝ :=
  e 1 i - e 2 i

@[expose] def naturalCrossE (e : NaturalIncidentWeights) (i : Fin 8) : ℝ :=
  e 1 i - e 2 (i + 7)

theorem naturalCrossMean_eq (e : NaturalIncidentWeights) :
    naturalIndexMean (naturalCrossD e) = naturalIndexMean (naturalCrossE e) := by
  norm_num [naturalIndexMean, naturalCrossD, naturalCrossE, Fin.sum_univ_succ] <;> ring

theorem naturalIndexConstant_of_prev (f : Fin 8 → ℝ)
    (hf : ∀ i : Fin 8, f i = f (i + 7)) : naturalIndexConstant f := by
  have h1 : f 1 = f 0 := hf 1
  have h2 : f 2 = f 1 := hf 2
  have h3 : f 3 = f 2 := hf 3
  have h4 : f 4 = f 3 := hf 4
  have h5 : f 5 = f 4 := hf 5
  have h6 : f 6 = f 5 := hf 6
  have h7 : f 7 = f 6 := hf 7
  intro i
  fin_cases i
  · rfl
  · exact h1
  · exact h2.trans h1
  · exact h3.trans (h2.trans h1)
  · exact h4.trans (h3.trans (h2.trans h1))
  · exact h5.trans (h4.trans (h3.trans (h2.trans h1)))
  · exact h6.trans (h5.trans (h4.trans (h3.trans (h2.trans h1))))
  · exact h7.trans (h6.trans (h5.trans (h4.trans (h3.trans (h2.trans h1)))))

theorem naturalCrossConstant_iff (e : NaturalIncidentWeights) :
    ((∀ i, naturalCrossD e i - naturalIndexMean (naturalCrossD e) = 0) ∧
      (∀ i, naturalCrossE e i - naturalIndexMean (naturalCrossD e) = 0)) ↔
      naturalIndexConstant (e 1) ∧ naturalIndexConstant (e 2) := by
  constructor
  · rintro ⟨hd, he⟩
    have hw : naturalIndexConstant (e 2) := by
      apply naturalIndexConstant_of_prev
      intro i
      have hdi := hd i
      have hei := he i
      change e 1 i - e 2 i - naturalIndexMean (naturalCrossD e) = 0 at hdi
      change e 1 i - e 2 (i + 7) - naturalIndexMean (naturalCrossD e) = 0 at hei
      linarith only [hdi, hei]
    refine ⟨?_, hw⟩
    intro i
    have hdi := hd i
    have hd0 := hd 0
    unfold naturalCrossD at hdi hd0
    rw [hw i] at hdi
    linarith
  · rintro ⟨hv, hw⟩
    have hd : naturalIndexConstant (naturalCrossD e) := by
      intro i
      unfold naturalCrossD
      rw [hv i, hw i]
    have hE : ∀ i, naturalCrossE e i = naturalCrossD e 0 := by
      intro i
      unfold naturalCrossE naturalCrossD
      rw [hv i, hw (i + 7)]
    rw [naturalIndexConstant_mean _ hd]
    exact ⟨fun i => sub_eq_zero.mpr (hd i), fun i => sub_eq_zero.mpr (hE i)⟩

/-- Zero of the six potentially nonzero groups in the scalar residual
table; the other two groups (B at the center, A on the exterior) are zero. -/
@[expose] def naturalEdgeTableZero (h : ℝ) (kA kB : Fin 8 → ℝ)
    (e : NaturalIncidentWeights) : Prop :=
  h * naturalCenterSum (e 0) = 0 ∧
  (∀ i, naturalRingSign i * (kA i - naturalIndexMean kA) = 0) ∧
  (∀ i, naturalRingSign i * (kB i - naturalIndexMean kB) = 0) ∧
  (∀ i, h * naturalRingSign i * (naturalCrossD e i - naturalIndexMean (naturalCrossD e)) = 0) ∧
  (∀ i, h * naturalRingSign i * (naturalCrossE e i - naturalIndexMean (naturalCrossD e)) = 0) ∧
  (∀ i, h * naturalRingSign i * (e 3 i - e 4 i) = 0)

@[expose] def naturalAdjacencyCancellation (e : NaturalIncidentWeights) : Prop :=
  naturalCenterSum (e 0) = 0 ∧ naturalIndexConstant (e 1) ∧
    naturalIndexConstant (e 2) ∧ (∀ i, e 3 i = e 4 i)

/-- The independent constraints, valid for either nonzero hopping sign
and with the actual diagonal additions treated separately. -/
theorem naturalEdgeTableZero_iff (h : ℝ) (hh : h ≠ 0)
    (kA kB : Fin 8 → ℝ) (e : NaturalIncidentWeights) :
    naturalEdgeTableZero h kA kB e ↔
      naturalIndexConstant kA ∧ naturalIndexConstant kB ∧ naturalAdjacencyCancellation e := by
  constructor
  · rintro ⟨hz, hA, hB, hD, hE, hF⟩
    have ha : naturalIndexConstant kA := (naturalIndexCentered_zero_iff kA).mp
      (fun i => (mul_eq_zero.mp (hA i)).resolve_left (naturalRingSign_ne_zero i))
    have hb : naturalIndexConstant kB := (naturalIndexCentered_zero_iff kB).mp
      (fun i => (mul_eq_zero.mp (hB i)).resolve_left (naturalRingSign_ne_zero i))
    have hcross := (naturalCrossConstant_iff e).mp
      ⟨fun i => (mul_eq_zero.mp (hD i)).resolve_left (mul_ne_zero hh (naturalRingSign_ne_zero i)),
       fun i => (mul_eq_zero.mp (hE i)).resolve_left (mul_ne_zero hh (naturalRingSign_ne_zero i))⟩
    exact ⟨ha, hb, (mul_eq_zero.mp hz).resolve_left hh, hcross.1, hcross.2,
      fun i => sub_eq_zero.mp ((mul_eq_zero.mp (hF i)).resolve_left
        (mul_ne_zero hh (naturalRingSign_ne_zero i)))⟩
  · rintro ⟨ha, hb, hz, hv, hw, hf⟩
    obtain ⟨hd, he⟩ := (naturalCrossConstant_iff e).mpr ⟨hv, hw⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hz, mul_zero]
    · intro i
      rw [(naturalIndexCentered_zero_iff kA).mpr ha i, mul_zero]
    · intro i
      rw [(naturalIndexCentered_zero_iff kB).mpr hb i, mul_zero]
    · intro i
      rw [hd i, mul_zero]
    · intro i
      rw [he i, mul_zero]
    · intro i
      rw [hf i, sub_self, mul_zero]

@[expose] def naturalLaplacianDiagonalA (e : NaturalIncidentWeights) (i : Fin 8) : ℝ :=
  e 0 i + e 1 i + e 2 (i + 7)

@[expose] def naturalLaplacianDiagonalB (e : NaturalIncidentWeights) (i : Fin 8) : ℝ :=
  e 1 i + e 2 i + e 3 i + e 4 (i + 7)

theorem naturalIndexPairSum_constant_iff (f : Fin 8 → ℝ) :
    naturalIndexConstant (fun i => f i + f (i + 7)) ↔ naturalIndexAlternating f := by
  constructor
  · intro h
    have h1 : f 1 + f 0 = f 0 + f 7 := h 1
    have h2 : f 2 + f 1 = f 0 + f 7 := h 2
    have h3 : f 3 + f 2 = f 0 + f 7 := h 3
    have h4 : f 4 + f 3 = f 0 + f 7 := h 4
    have h5 : f 5 + f 4 = f 0 + f 7 := h 5
    have h6 : f 6 + f 5 = f 0 + f 7 := h 6
    have h7 : f 7 + f 6 = f 0 + f 7 := h 7
    intro i
    fin_cases i <;> norm_num <;> linarith
  · intro h i
    have h7 := h 7
    norm_num at h7
    have hi := h i
    have hp := h (i + 7)
    change f i + f (i + 7) = f 0 + f 7
    rw [hi, hp, h7]
    fin_cases i <;> norm_num <;> ring

@[expose] def naturalLaplacianCancellation (e : NaturalIncidentWeights) : Prop :=
  naturalIndexConstant (e 0) ∧ naturalIndexConstant (e 1) ∧
    naturalIndexConstant (e 2) ∧ naturalIndexAlternating (e 3) ∧
    (∀ i, e 3 i = e 4 i)

/-- Pure adjacency has no effective diagonal additions. -/
theorem naturalPureAdjacencyTableZero_iff (e : NaturalIncidentWeights) :
    naturalEdgeTableZero 1 (fun _ => 0) (fun _ => 0) e ↔ naturalAdjacencyCancellation e := by
  rw [naturalEdgeTableZero_iff 1 one_ne_zero]
  simp [naturalIndexConstant]

/-- Pure Laplacian: all center weights are equal, and the exterior
pair weights alternate between two independent constants. -/
theorem naturalPureLaplacianTableZero_iff (e : NaturalIncidentWeights) :
    naturalEdgeTableZero (-1) (naturalLaplacianDiagonalA e)
      (naturalLaplacianDiagonalB e) e ↔ naturalLaplacianCancellation e := by
  rw [naturalEdgeTableZero_iff (-1) (by norm_num)]
  constructor
  · rintro ⟨ha, hb, _, hv, hw, hf⟩
    have hu : naturalIndexConstant (e 0) := by
      intro i
      have hi := ha i
      unfold naturalLaplacianDiagonalA at hi
      rw [hv i, hw (i + 7), hw (0 + 7)] at hi
      linarith
    have hx : naturalIndexConstant (fun i => e 3 i + e 3 (i + 7)) := by
      intro i
      have hi := hb i
      unfold naturalLaplacianDiagonalB at hi
      rw [hv i, hw i, ← hf (i + 7), ← hf (0 + 7)] at hi
      linarith
    exact ⟨hu, hv, hw, (naturalIndexPairSum_constant_iff _).mp hx, hf⟩
  · rintro ⟨hu, hv, hw, hx, hf⟩
    have hp := (naturalIndexPairSum_constant_iff _).mpr hx
    refine ⟨?_, ?_, naturalCenterSum_constant _ hu, hv, hw, hf⟩
    · intro i
      unfold naturalLaplacianDiagonalA
      rw [hu i, hv i, hw (i + 7), hw (0 + 7)]
    · intro i
      unfold naturalLaplacianDiagonalB
      rw [hv i, hw i, ← hf (i + 7), ← hf (0 + 7)]
      have hi := hp i
      linarith

/-- The subspace cut out by the independent pure hopping constraints. -/
@[expose] def naturalAdjacencyCancellationSpace : Submodule ℝ NaturalIncidentWeights where
  carrier := {e | naturalAdjacencyCancellation e}
  zero_mem' := by
    simp [naturalAdjacencyCancellation, naturalCenterSum, naturalIndexConstant]
  add_mem' := by
    intro a b ha hb
    change naturalAdjacencyCancellation a at ha
    change naturalAdjacencyCancellation b at hb
    change naturalAdjacencyCancellation (a + b)
    obtain ⟨ha0, ha1, ha2, ha3⟩ := ha
    obtain ⟨hb0, hb1, hb2, hb3⟩ := hb
    refine ⟨?_, ?_, ?_, ?_⟩
    · change naturalCenterSum (a 0 + b 0) = 0
      rw [naturalCenterSum_add, ha0, hb0, add_zero]
    · intro i
      change a 1 i + b 1 i = a 1 0 + b 1 0
      rw [ha1 i, hb1 i]
    · intro i
      change a 2 i + b 2 i = a 2 0 + b 2 0
      rw [ha2 i, hb2 i]
    · intro i
      change a 3 i + b 3 i = a 4 i + b 4 i
      rw [ha3 i, hb3 i]
  smul_mem' := by
    intro c a ha
    change naturalAdjacencyCancellation a at ha
    change naturalAdjacencyCancellation (c • a)
    obtain ⟨ha0, ha1, ha2, ha3⟩ := ha
    refine ⟨?_, ?_, ?_, ?_⟩
    · change naturalCenterSum (c • a 0) = 0
      rw [naturalCenterSum_smul, ha0, mul_zero]
    · intro i
      change c * a 1 i = c * a 1 0
      rw [ha1 i]
    · intro i
      change c * a 2 i = c * a 2 0
      rw [ha2 i]
    · intro i
      change c * a 3 i = c * a 4 i
      rw [ha3 i]

/-- The subspace cut out by the independent pure Laplacian constraints. -/
@[expose] def naturalLaplacianCancellationSpace : Submodule ℝ NaturalIncidentWeights where
  carrier := {e | naturalLaplacianCancellation e}
  zero_mem' := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i; rfl
    · intro i; rfl
    · intro i; rfl
    · intro i
      change (0 : ℝ) = if i.val % 2 = 0 then 0 else 0
      split_ifs <;> rfl
    · intro i; rfl
  add_mem' := by
    intro a b ha hb
    change naturalLaplacianCancellation a at ha
    change naturalLaplacianCancellation b at hb
    change naturalLaplacianCancellation (a + b)
    obtain ⟨ha0, ha1, ha2, ha3, ha4⟩ := ha
    obtain ⟨hb0, hb1, hb2, hb3, hb4⟩ := hb
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i
      change a 0 i + b 0 i = a 0 0 + b 0 0
      rw [ha0 i, hb0 i]
    · intro i
      change a 1 i + b 1 i = a 1 0 + b 1 0
      rw [ha1 i, hb1 i]
    · intro i
      change a 2 i + b 2 i = a 2 0 + b 2 0
      rw [ha2 i, hb2 i]
    · intro i
      change a 3 i + b 3 i = if i.val % 2 = 0 then a 3 0 + b 3 0 else a 3 1 + b 3 1
      rw [ha3 i, hb3 i]
      split_ifs <;> rfl
    · intro i
      change a 3 i + b 3 i = a 4 i + b 4 i
      rw [ha4 i, hb4 i]
  smul_mem' := by
    intro c a ha
    change naturalLaplacianCancellation a at ha
    change naturalLaplacianCancellation (c • a)
    obtain ⟨ha0, ha1, ha2, ha3, ha4⟩ := ha
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i
      change c * a 0 i = c * a 0 0
      rw [ha0 i]
    · intro i
      change c * a 1 i = c * a 1 0
      rw [ha1 i]
    · intro i
      change c * a 2 i = c * a 2 0
      rw [ha2 i]
    · intro i
      change c * a 3 i = if i.val % 2 = 0 then c * a 3 0 else c * a 3 1
      rw [ha3 i]
      split_ifs <;> rfl
    · intro i
      change c * a 3 i = c * a 4 i
      rw [ha4 i]

/-- Seven center coordinates, two internal constants, eight exterior
pair coordinates. The eighth center weight is forced by the alternating sum. -/
@[expose] def naturalAdjacencyParam (p : Fin 17 → ℝ) : NaturalIncidentWeights :=
  ![![p 0, p 1, p 2, p 3, p 4, p 5, p 6, p 0 - p 1 + p 2 - p 3 + p 4 - p 5 + p 6],
    fun _ => p 7, fun _ => p 8,
    ![p 9, p 10, p 11, p 12, p 13, p 14, p 15, p 16],
    ![p 9, p 10, p 11, p 12, p 13, p 14, p 15, p 16]]

@[expose] def naturalAdjacencyRead (e : NaturalIncidentWeights) : Fin 17 → ℝ :=
  ![e 0 0, e 0 1, e 0 2, e 0 3, e 0 4, e 0 5, e 0 6, e 1 0, e 2 0,
    e 3 0, e 3 1, e 3 2, e 3 3, e 3 4, e 3 5, e 3 6, e 3 7]

theorem naturalAdjacencyParam_mem (p : Fin 17 → ℝ) :
    naturalAdjacencyParam p ∈ naturalAdjacencyCancellationSpace := by
  change naturalAdjacencyCancellation (naturalAdjacencyParam p)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [naturalCenterSum_explicit]
    norm_num [naturalAdjacencyParam] <;> ring
  · intro i
    rfl
  · intro i
    rfl
  · intro i
    rfl

/-- Five free coordinates: a center constant, two internal constants
and the two parity classes of the exterior pair weights. -/
@[expose] def naturalLaplacianParam (p : Fin 5 → ℝ) : NaturalIncidentWeights :=
  ![fun _ => p 0, fun _ => p 1, fun _ => p 2,
    fun i => if i.val % 2 = 0 then p 3 else p 4,
    fun i => if i.val % 2 = 0 then p 3 else p 4]

@[expose] def naturalLaplacianRead (e : NaturalIncidentWeights) : Fin 5 → ℝ :=
  ![e 0 0, e 1 0, e 2 0, e 3 0, e 3 1]

theorem naturalLaplacianParam_mem (p : Fin 5 → ℝ) :
    naturalLaplacianParam p ∈ naturalLaplacianCancellationSpace := by
  change naturalLaplacianCancellation (naturalLaplacianParam p)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i; rfl
  · intro i; rfl
  · intro i; rfl
  · intro i
    fin_cases i <;> rfl
  · intro i; rfl

set_option maxHeartbeats 3000000 in
/-- The parameterization is a linear equivalence, not merely a list
of independent examples or a numerical rank calculation. -/
@[expose] def naturalAdjacencyCancellationEquiv :
    (Fin 17 → ℝ) ≃ₗ[ℝ] naturalAdjacencyCancellationSpace where
  toFun p := ⟨naturalAdjacencyParam p, naturalAdjacencyParam_mem p⟩
  invFun e := naturalAdjacencyRead e.val
  left_inv := by
    intro p
    funext i
    fin_cases i <;> rfl
  right_inv := by
    intro e
    apply Subtype.ext
    change naturalAdjacencyParam (naturalAdjacencyRead e.val) = e.val
    have he : naturalAdjacencyCancellation e.val := e.property
    obtain ⟨hz, hv, hw, hf⟩ := he
    rw [naturalCenterSum_explicit] at hz
    have hlast : e.val 0 7 = e.val 0 0 - e.val 0 1 + e.val 0 2 - e.val 0 3 +
        e.val 0 4 - e.val 0 5 + e.val 0 6 := by linarith
    funext k i
    fin_cases k <;> fin_cases i <;>
      norm_num [naturalAdjacencyParam, naturalAdjacencyRead, ← hf, hlast]
    all_goals first | exact (hv _).symm | exact (hw _).symm
  map_add' := by
    intro p q
    apply Subtype.ext
    change naturalAdjacencyParam (p + q) = naturalAdjacencyParam p + naturalAdjacencyParam q
    funext k i
    fin_cases k <;> fin_cases i <;>
      norm_num [naturalAdjacencyParam, Pi.add_apply] <;> ring
  map_smul' := by
    intro c p
    apply Subtype.ext
    change naturalAdjacencyParam (c • p) = c • naturalAdjacencyParam p
    funext k i
    fin_cases k <;> fin_cases i <;>
      norm_num [naturalAdjacencyParam, Pi.smul_apply, smul_eq_mul] <;> ring

set_option maxHeartbeats 3000000 in
@[expose] def naturalLaplacianCancellationEquiv :
    (Fin 5 → ℝ) ≃ₗ[ℝ] naturalLaplacianCancellationSpace where
  toFun p := ⟨naturalLaplacianParam p, naturalLaplacianParam_mem p⟩
  invFun e := naturalLaplacianRead e.val
  left_inv := by
    intro p
    funext i
    fin_cases i <;> rfl
  right_inv := by
    intro e
    apply Subtype.ext
    change naturalLaplacianParam (naturalLaplacianRead e.val) = e.val
    have he : naturalLaplacianCancellation e.val := e.property
    obtain ⟨hu, hv, hw, hx, hf⟩ := he
    have hx2 := hx (2 : Fin 8)
    have hx3 := hx (3 : Fin 8)
    have hx4 := hx (4 : Fin 8)
    have hx5 := hx (5 : Fin 8)
    have hx6 := hx (6 : Fin 8)
    have hx7 := hx (7 : Fin 8)
    norm_num at hx2 hx3 hx4 hx5 hx6 hx7
    funext k i
    fin_cases k <;> fin_cases i <;>
      norm_num [naturalLaplacianParam, naturalLaplacianRead, ← hf]
    all_goals first
      | exact (hu _).symm
      | exact (hv _).symm
      | exact (hw _).symm
      | exact hx2.symm
      | exact hx3.symm
      | exact hx4.symm
      | exact hx5.symm
      | exact hx6.symm
      | exact hx7.symm
  map_add' := by
    intro p q
    apply Subtype.ext
    change naturalLaplacianParam (p + q) = naturalLaplacianParam p + naturalLaplacianParam q
    funext k i
    fin_cases k <;> fin_cases i <;>
      norm_num [naturalLaplacianParam, Pi.add_apply]
  map_smul' := by
    intro c p
    apply Subtype.ext
    change naturalLaplacianParam (c • p) = c • naturalLaplacianParam p
    funext k i
    fin_cases k <;> fin_cases i <;>
      norm_num [naturalLaplacianParam, Pi.smul_apply, smul_eq_mul]

theorem naturalIncidentWeights_finrank :
    Module.finrank ℝ NaturalIncidentWeights = 40 := by
  change Module.finrank ℝ (Fin 5 → Fin 8 → ℝ) = 40
  rw [Module.finrank_pi_fintype]
  simp

theorem naturalAdjacencyCancellation_finrank :
    Module.finrank ℝ naturalAdjacencyCancellationSpace = 17 := by
  rw [← naturalAdjacencyCancellationEquiv.finrank_eq]
  simp

theorem naturalLaplacianCancellation_finrank :
    Module.finrank ℝ naturalLaplacianCancellationSpace = 5 := by
  rw [← naturalLaplacianCancellationEquiv.finrank_eq]
  simp

end
end SpectralGeometry.AmmannBeenker
