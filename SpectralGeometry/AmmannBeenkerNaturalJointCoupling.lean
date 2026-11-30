module

public import SpectralGeometry.AmmannBeenkerNaturalEdgeRealization

public section

/-!
# Explicit joint onsite and edge leakage coupling

The three Gram entries are evaluated on the actual disjoint 25-site
neighborhood. Both signed hopping conventions are allowed. The
result gives the exact norm of the full-space coupling, its diagonal
and hopping budgets, and the sharp Gram trace and diagonal bounds.
-/

namespace SpectralGeometry.AmmannBeenker

noncomputable section

open scoped Classical

local notation "A" => naturalRemoteFirstRing
local notation "B" => naturalRemoteSecondRing
local notation "X" => naturalRemoteOuterVertex
local notation "O" => (fun t : Lattice => patchTranslateVertex t origin)

theorem naturalRemoteNeighborhood_sum (t : Lattice)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + t) ↔ Admitted n)
    (f : Vertex → ℝ) :
    (∑ w ∈ naturalRemoteRingNeighborhood t, f w) =
      f (O t) + (∑ i, f (A t i)) + (∑ i, f (B t i)) + (∑ i, f (X t i)) := by
  classical
  let FA := Finset.univ.image (A t)
  let FB := Finset.univ.image (B t)
  let FX := Finset.univ.image (X t)
  let FO : Finset Vertex := {O t}
  have hOA : Disjoint FO FA := by
    apply Finset.disjoint_left.mpr
    intro w hw ha
    have ho : w = O t := Finset.mem_singleton.mp hw
    obtain ⟨i,_,he⟩ := Finset.mem_image.mp ha
    exact naturalRemoteOrigin_ne_A t hrec i (ho.symm.trans he.symm)
  have hOB : Disjoint FO FB := by
    apply Finset.disjoint_left.mpr
    intro w hw hb
    have ho : w = O t := Finset.mem_singleton.mp hw
    obtain ⟨i,_,he⟩ := Finset.mem_image.mp hb
    exact naturalRemoteOrigin_ne_B t hrec i (ho.symm.trans he.symm)
  have hOX : Disjoint FO FX := by
    apply Finset.disjoint_left.mpr
    intro w hw hx
    have ho : w = O t := Finset.mem_singleton.mp hw
    obtain ⟨i,_,he⟩ := Finset.mem_image.mp hx
    exact naturalRemoteOrigin_ne_X t hrec i (ho.symm.trans he.symm)
  have hAB : Disjoint FA FB := by
    apply Finset.disjoint_left.mpr
    intro w ha hb
    obtain ⟨i,_,he⟩ := Finset.mem_image.mp ha
    obtain ⟨j,_,he'⟩ := Finset.mem_image.mp hb
    exact naturalRemoteRing_disjoint t hrec i j (he.trans he'.symm)
  have hAX : Disjoint FA FX := by
    apply Finset.disjoint_left.mpr
    intro w ha hx
    obtain ⟨i,_,he⟩ := Finset.mem_image.mp ha
    obtain ⟨j,_,he'⟩ := Finset.mem_image.mp hx
    exact naturalRemoteA_ne_X t hrec i j (he.trans he'.symm)
  have hBX : Disjoint FB FX := by
    apply Finset.disjoint_left.mpr
    intro w hb hx
    obtain ⟨i,_,he⟩ := Finset.mem_image.mp hb
    obtain ⟨j,_,he'⟩ := Finset.mem_image.mp hx
    exact naturalRemoteB_ne_X t hrec i j (he.trans he'.symm)
  have h1 : Disjoint (FO ∪ FA) FB := Finset.disjoint_union_left.mpr ⟨hOB,hAB⟩
  have h2 : Disjoint ((FO ∪ FA) ∪ FB) FX :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hOX,hAX⟩,hBX⟩
  have hF : naturalRemoteRingNeighborhood t = ((FO ∪ FA) ∪ FB) ∪ FX := by
    ext w
    constructor
    · intro hw
      rcases naturalRemoteNeighborhood_cases t w hw with rfl | ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_singleton_self _)))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)))
      · exact Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    · intro hw
      rcases Finset.mem_union.mp hw with hw | hw
      · rcases Finset.mem_union.mp hw with hw | hw
        · rcases Finset.mem_union.mp hw with hw | hw
          · have he : w = O t := Finset.mem_singleton.mp hw
            rw [he]
            exact naturalRemoteOrigin_mem t
          · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
            exact naturalRemoteFirstRing_mem_neighborhood t i
        · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
          exact naturalRemoteSecondRing_mem_neighborhood t i
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
        exact naturalRemoteOuter_mem t i
  rw [hF, Finset.sum_union h2, Finset.sum_union h1, Finset.sum_union hOA]
  dsimp only [FO,FA,FB,FX]
  rw [Finset.sum_singleton,
    Finset.sum_image (fun a _ b _ he => naturalRemoteA_injective t hrec he),
    Finset.sum_image (fun a _ b _ he => naturalRemoteB_injective t hrec he),
    Finset.sum_image (fun a _ b _ he => naturalRemoteX_injective t hrec he)]

@[expose] def naturalCentered (k : Fin 8 → ℝ) (i : Fin 8) : ℝ :=
  k i - naturalIndexMean k

@[expose] def naturalCenteredD (e : NaturalIncidentWeights) (i : Fin 8) : ℝ :=
  naturalCrossD e i - naturalIndexMean (naturalCrossD e)

@[expose] def naturalCenteredE (e : NaturalIncidentWeights) (i : Fin 8) : ℝ :=
  naturalCrossE e i - naturalIndexMean (naturalCrossD e)

@[expose] def naturalExteriorDifference (e : NaturalIncidentWeights) (i : Fin 8) : ℝ :=
  e 3 i - e 4 i

@[expose] def naturalIndexVariance (k : Fin 8 → ℝ) : ℝ :=
  (∑ i, naturalCentered k i ^ 2) / 8

@[expose] def naturalHoppingBudgetA (e : NaturalIncidentWeights) : ℝ :=
  ((∑ i, naturalCenteredD e i ^ 2) + naturalCenterSum (e 0) ^ 2) / 8

@[expose] def naturalHoppingBudgetB (e : NaturalIncidentWeights) : ℝ :=
  ((∑ i, naturalCenteredE e i ^ 2) + ∑ i, naturalExteriorDifference e i ^ 2) / 8

@[expose] def naturalJointGramU (kA : Fin 8 → ℝ) (e : NaturalIncidentWeights) : ℝ :=
  naturalIndexVariance kA + naturalHoppingBudgetA e

@[expose] def naturalJointGramV (kB : Fin 8 → ℝ) (e : NaturalIncidentWeights) : ℝ :=
  naturalIndexVariance kB + naturalHoppingBudgetB e

@[expose] def naturalJointGramW (h : ℝ) (kA kB : Fin 8 → ℝ)
    (e : NaturalIncidentWeights) : ℝ :=
  h * (∑ i, (naturalCentered kA i * naturalCenteredE e i +
    naturalCenteredD e i * naturalCentered kB i)) / 8

theorem naturalIndexVariance_nonneg (k : Fin 8 → ℝ) :
    0 ≤ naturalIndexVariance k := by
  unfold naturalIndexVariance
  positivity

theorem naturalHoppingBudgetA_nonneg (e : NaturalIncidentWeights) :
    0 ≤ naturalHoppingBudgetA e := by
  unfold naturalHoppingBudgetA
  positivity

theorem naturalHoppingBudgetB_nonneg (e : NaturalIncidentWeights) :
    0 ≤ naturalHoppingBudgetB e := by
  unfold naturalHoppingBudgetB
  positivity

theorem naturalJoint_sign_mul (i : Fin 8) (a b : ℝ) :
    (naturalRingSign i * a) * (naturalRingSign i * b) = a * b := by
  calc
    _ = naturalRingSign i ^ 2 * (a*b) := by ring
    _ = _ := by rw [naturalRingSign_sq_eq_one,one_mul]

theorem naturalJoint_hop_mul (h : ℝ) (hh : h ^ 2 = 1)
    (i : Fin 8) (a b : ℝ) :
    (h * naturalRingSign i * a) * (h * naturalRingSign i * b) = a*b := by
  calc
    _ = h ^ 2 * (naturalRingSign i ^ 2) * (a*b) := by ring
    _ = _ := by rw [hh,naturalRingSign_sq_eq_one,one_mul,one_mul]

theorem naturalJoint_mixed_mul (h : ℝ) (i : Fin 8) (a b : ℝ) :
    (naturalRingSign i * a) * (h * naturalRingSign i * b) = h * (a*b) := by
  calc
    _ = h * (naturalRingSign i ^ 2) * (a*b) := by ring
    _ = _ := by rw [naturalRingSign_sq_eq_one,mul_one]

/-- The actual Gram entries in the five-family coordinate array.
The squared hopping factor is one in either physical convention. -/
theorem naturalRemoteJoint_gram_entries (v : Vertex)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (k : Vertex → ℝ) (q : Vertex → Vertex → ℝ)
    (hs : ∀ u w, Adjacent u w → q u w = q w u) (h : ℝ) (hh : h ^ 2 = 1)
    (P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (hP : ∀ x w, P x w = k w * x w + h * ∑ z ∈ neighbors w, q w z * x z) :
    let e := naturalReadIncidentWeights v.val q
    let kA := fun i => k (A v.val i)
    let kB := fun i => k (B v.val i)
    ‖naturalRemoteResidualA v P‖ ^ 2 = naturalJointGramU kA e ∧
    ‖naturalRemoteResidualB v P‖ ^ 2 = naturalJointGramV kB e ∧
    inner ℝ (naturalRemoteResidualA v P) (naturalRemoteResidualB v P) =
      naturalJointGramW h kA kB e := by
  dsimp only
  let t := v.val
  let F := naturalRemoteRingNeighborhood t
  let e := naturalReadIncidentWeights t q
  let kA := fun i => k (A t i)
  let kB := fun i => k (B t i)
  let f := naturalRingResponseResidual (A t) (B t) (naturalRingResponse k q h (A t))
  let g := naturalRingResponseResidual (A t) (B t) (naturalRingResponse k q h (B t))
  let r := naturalRemoteResidualA v P
  let s := naturalRemoteResidualB v P
  have hr w := (naturalRemoteWeighted_residual_apply v hrec k q h P hP w).1
  have hs' w := (naturalRemoteWeighted_residual_apply v hrec k q h P hP w).2
  have hf w hw := (naturalRemoteWeighted_formula_off v hrec k q h w hw).1
  have hg w hw := (naturalRemoteWeighted_formula_off v hrec k q h w hw).2
  have hrr := naturalWeighted_finite_inner F r r f f hr hr hf
  have hss := naturalWeighted_finite_inner F s s g g hs' hs' hg
  have hrs := naturalWeighted_finite_inner F r s f g hr hs' hf
  rw [real_inner_self_eq_norm_sq] at hrr hss
  have ht (i : Fin 8) :
      f (O t) = h * naturalCenterSum (e 0) ∧ g (O t) = 0 ∧
      f (A t i) = naturalRingSign i * naturalCentered kA i ∧
      g (A t i) = h * naturalRingSign i * naturalCenteredE e i ∧
      f (B t i) = h * naturalRingSign i * naturalCenteredD e i ∧
      g (B t i) = naturalRingSign i * naturalCentered kB i ∧
      f (X t i) = 0 ∧ g (X t i) = h * naturalRingSign i * naturalExteriorDifference e i :=
    naturalRingResidual_table t hrec k q hs h i
  have hfa i := (ht i).2.2.1
  have hga i := (ht i).2.2.2.1
  have hfb i := (ht i).2.2.2.2.1
  have hgb i := (ht i).2.2.2.2.2.1
  have hfx i := (ht i).2.2.2.2.2.2.1
  have hgx i := (ht i).2.2.2.2.2.2.2
  have hcross (i : Fin 8) :
      (h * naturalRingSign i * naturalCenteredD e i) *
        (naturalRingSign i * naturalCentered kB i) =
      h * (naturalCenteredD e i * naturalCentered kB i) := by
    calc
      _ = h * (naturalRingSign i ^ 2) *
          (naturalCenteredD e i * naturalCentered kB i) := by ring
      _ = _ := by rw [naturalRingSign_sq_eq_one,mul_one]
  change ‖r‖ ^ 2 = naturalJointGramU kA e ∧
    ‖s‖ ^ 2 = naturalJointGramV kB e ∧
    inner ℝ r s = naturalJointGramW h kA kB e
  constructor
  · rw [hrr,naturalRemoteNeighborhood_sum t hrec (fun w => f w * f w)]
    simp only [(ht 0).1,hfa,hfb,hfx,mul_zero,Finset.sum_const_zero,add_zero,
      naturalJoint_sign_mul,naturalJoint_hop_mul h hh]
    unfold naturalJointGramU naturalIndexVariance naturalHoppingBudgetA
    simp only [pow_two]
    have hc : h * naturalCenterSum (e 0) * (h * naturalCenterSum (e 0)) =
        naturalCenterSum (e 0) * naturalCenterSum (e 0) := by
      calc
        _ = h ^ 2 * (naturalCenterSum (e 0) * naturalCenterSum (e 0)) := by ring
        _ = _ := by rw [hh,one_mul]
    rw [hc]
    ring
  · constructor
    · rw [hss,naturalRemoteNeighborhood_sum t hrec (fun w => g w * g w)]
      simp only [(ht 0).2.1,hga,hgb,hgx,zero_mul,zero_add,naturalJoint_sign_mul,
        naturalJoint_hop_mul h hh]
      unfold naturalJointGramV naturalIndexVariance naturalHoppingBudgetB
      simp only [pow_two]
      ring
    · rw [hrs,naturalRemoteNeighborhood_sum t hrec (fun w => f w * g w)]
      simp only [(ht 0).2.1,hfa,hga,hfb,hgb,hfx,hgx,mul_zero,zero_mul,
        zero_add,Finset.sum_const_zero,add_zero,naturalJoint_mixed_mul,hcross]
      unfold naturalJointGramW
      rw [Finset.sum_add_distrib,Finset.mul_add,Finset.mul_sum,Finset.mul_sum]
      ring

/-- Exact coupling for a signed nearest-neighbor and diagonal addition. -/
theorem naturalRemoteJoint_coupling_sq (v : Vertex)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (k : Vertex → ℝ) (q : Vertex → Vertex → ℝ)
    (hs : ∀ u w, Adjacent u w → q u w = q w u) (h : ℝ) (hh : h ^ 2 = 1)
    (P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (hP : ∀ x w, P x w = k w * x w + h * ∑ z ∈ neighbors w, q w z * x z) :
    let e := naturalReadIncidentWeights v.val q
    let kA := fun i => k (A v.val i)
    let kB := fun i => k (B v.val i)
    ‖naturalLeakageCoupling (naturalRemoteProjection v.val) P‖ ^ 2 =
      naturalGramTop (naturalJointGramU kA e) (naturalJointGramV kB e)
        (naturalJointGramW h kA kB e) := by
  obtain ⟨ha,hb,hc⟩ := naturalRemoteJoint_gram_entries v hrec k q hs h hh P hP
  dsimp only
  rw [naturalRemoteLeakageCoupling_gram v hrec P,ha,hb,hc]

theorem naturalRemoteCombinedAdjacency_coupling_sq (v : Vertex)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (p : Vertex → ℝ) (q : Vertex → Vertex → ℝ)
    (hs : ∀ u w, Adjacent u w → q u w = q w u)
    (N M : ℝ) (hN : 0 < N) (hM : 0 < M)
    (hp : ∀ w, ‖p w‖ ≤ N) (hq : ∀ u w, Adjacent u w → ‖q u w‖ ≤ M) :
    let e := naturalReadIncidentWeights v.val q
    let kA := fun i => p (A v.val i)
    let kB := fun i => p (B v.val i)
    ‖naturalLeakageCoupling (naturalRemoteProjection v.val)
      (naturalOnsiteMultiplier p N hN hp + naturalWeightedAdjacency q M hM hq)‖ ^ 2 =
      naturalGramTop (naturalJointGramU kA e) (naturalJointGramV kB e)
        (naturalJointGramW 1 kA kB e) :=
  naturalRemoteJoint_coupling_sq v hrec p q hs 1 (by norm_num) _
    (naturalCombinedAdjacency_apply p q N M hN hM hp hq)

theorem naturalRemoteCombinedLaplacian_coupling_sq (v : Vertex)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (p : Vertex → ℝ) (q : Vertex → Vertex → ℝ)
    (hs : ∀ u w, Adjacent u w → q u w = q w u)
    (N M : ℝ) (hN : 0 < N) (hM : 0 < M)
    (hp : ∀ w, ‖p w‖ ≤ N) (hq : ∀ u w, Adjacent u w → ‖q u w‖ ≤ M) :
    let e := naturalReadIncidentWeights v.val q
    let kA := fun i => p (A v.val i) + naturalLaplacianDiagonalA e i
    let kB := fun i => p (B v.val i) + naturalLaplacianDiagonalB e i
    ‖naturalLeakageCoupling (naturalRemoteProjection v.val)
      (naturalOnsiteMultiplier p N hN hp + naturalWeightedLaplacian q M hM hq)‖ ^ 2 =
      naturalGramTop (naturalJointGramU kA e) (naturalJointGramV kB e)
        (naturalJointGramW (-1) kA kB e) := by
  have he := naturalRemoteJoint_coupling_sq v hrec
    (fun w => p w + naturalWeightedDegree q w) q hs (-1) (by norm_num) _
    (naturalCombinedLaplacian_apply p q N M hN hM hp hq)
  dsimp only at he ⊢
  simp only [naturalWeightedDegree_ringA v.val hrec q hs,
    naturalWeightedDegree_ringB v.val hrec q hs] at he
  exact he

theorem naturalGramTop_trace_le (U V W : ℝ)
    (hu : 0 ≤ U) (hv : 0 ≤ V) (hw : W ^ 2 ≤ U*V) :
    naturalGramTop U V W ≤ U+V := by
  have hd : (U-V)^2 + 4*W^2 ≤ (U+V)^2 := by nlinarith
  have hs := Real.sqrt_le_sqrt hd
  rw [Real.sqrt_sq (add_nonneg hu hv)] at hs
  unfold naturalGramTop
  linarith

theorem naturalGramTop_eq_max_iff (U V W : ℝ) :
    naturalGramTop U V W = max U V ↔ W = 0 := by
  obtain ⟨_,_,hd⟩ := naturalGramTop_properties U V W
  constructor
  · intro he
    rw [he] at hd
    rcases le_total U V with h | h
    · rw [max_eq_right h,sub_self,mul_zero] at hd
      nlinarith
    · rw [max_eq_left h,sub_self,zero_mul] at hd
      nlinarith
  · rintro rfl
    exact naturalGramTop_zero_cross U V

theorem naturalGramTop_eq_trace_iff (U V W : ℝ) (hu : 0 ≤ U) (hv : 0 ≤ V) :
    naturalGramTop U V W = U+V ↔ W^2 = U*V := by
  obtain ⟨_,_,hd⟩ := naturalGramTop_properties U V W
  constructor
  · intro he
    rw [he] at hd
    nlinarith
  · intro he
    have hsq : (U-V)^2 + 4*W^2 = (U+V)^2 := by nlinarith
    unfold naturalGramTop
    rw [hsq,Real.sqrt_sq (add_nonneg hu hv)]
    ring

/-- Cauchy--Schwarz certifies the positive Gram determinant in the
full Hilbert space, with no division by the residual norms. -/
theorem naturalResidualGram_det_nonneg (r s : TileHilbert Vertex) :
    (inner ℝ r s)^2 ≤ ‖r‖^2 * ‖s‖^2 := by
  have ha := abs_real_inner_le_norm r s
  have hn := mul_nonneg (norm_nonneg r) (norm_nonneg s)
  have hm := mul_nonneg (sub_nonneg.mpr ha) (add_nonneg hn (abs_nonneg (inner ℝ r s)))
  rw [← sq_abs (inner ℝ r s)]
  nlinarith only [hm]

/-- Sharp diagonal and trace bounds for the exact coupling. -/
theorem naturalRemoteJoint_bounds (v : Vertex)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (k : Vertex → ℝ) (q : Vertex → Vertex → ℝ)
    (hs : ∀ u w, Adjacent u w → q u w = q w u) (h : ℝ) (hh : h ^ 2 = 1)
    (P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (hP : ∀ x w, P x w = k w * x w + h * ∑ z ∈ neighbors w, q w z * x z) :
    let e := naturalReadIncidentWeights v.val q
    let U := naturalJointGramU (fun i => k (A v.val i)) e
    let V := naturalJointGramV (fun i => k (B v.val i)) e
    max U V ≤ ‖naturalLeakageCoupling (naturalRemoteProjection v.val) P‖ ^ 2 ∧
      ‖naturalLeakageCoupling (naturalRemoteProjection v.val) P‖ ^ 2 ≤ U+V := by
  obtain ⟨ha,hb,hc⟩ := naturalRemoteJoint_gram_entries v hrec k q hs h hh P hP
  dsimp only
  rw [← ha,← hb,naturalRemoteLeakageCoupling_gram v hrec P]
  obtain ⟨hu,hv,_⟩ := naturalGramTop_properties
    (‖naturalRemoteResidualA v P‖ ^ 2) (‖naturalRemoteResidualB v P‖ ^ 2)
    (inner ℝ (naturalRemoteResidualA v P) (naturalRemoteResidualB v P))
  exact ⟨max_le hu hv,naturalGramTop_trace_le _ _ _ (sq_nonneg _) (sq_nonneg _)
    (naturalResidualGram_det_nonneg _ _)⟩

theorem naturalLeakageCoupling_additive
    (proj P R : TileHilbert Vertex →L[ℝ] TileHilbert Vertex) :
    naturalLeakageCoupling proj (P+R) =
      naturalLeakageCoupling proj P + naturalLeakageCoupling proj R := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [naturalLeakageCoupling_apply,ContinuousLinearMap.add_apply,map_add]

theorem naturalIndexVariance_zero : naturalIndexVariance (fun _ => 0) = 0 := by
  simp [naturalIndexVariance,naturalCentered,naturalIndexMean]

theorem naturalJointGramW_zero_diag (h : ℝ) (e : NaturalIncidentWeights) :
    naturalJointGramW h (fun _ => 0) (fun _ => 0) e = 0 := by
  simp [naturalJointGramW,naturalCentered,naturalIndexMean]

/-- Exact pure hopping budget, including the case of zero edge weights. -/
theorem naturalRemotePureAdjacency_coupling_sq (v : Vertex)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (q : Vertex → Vertex → ℝ) (hs : ∀ u w, Adjacent u w → q u w = q w u)
    (M : ℝ) (hM : 0 < M) (hq : ∀ u w, Adjacent u w → ‖q u w‖ ≤ M) :
    let e := naturalReadIncidentWeights v.val q
    ‖naturalLeakageCoupling (naturalRemoteProjection v.val)
      (naturalWeightedAdjacency q M hM hq)‖ ^ 2 =
      max (naturalHoppingBudgetA e) (naturalHoppingBudgetB e) := by
  have he := naturalRemoteJoint_coupling_sq v hrec (fun _ => 0) q hs 1 (by norm_num) _
    (naturalWeightedAdjacency_diagonal_hopping q M hM hq)
  dsimp only at he ⊢
  simpa only [naturalJointGramU,naturalJointGramV,naturalIndexVariance_zero,zero_add,
    naturalJointGramW_zero_diag,naturalGramTop_zero_cross] using he

theorem naturalJoint_sqrt_max (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (max a b) = max (Real.sqrt a) (Real.sqrt b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h,max_eq_right (Real.sqrt_le_sqrt h)]
  · rw [max_eq_left h,max_eq_left (Real.sqrt_le_sqrt h)]

theorem naturalRemotePureAdjacency_coupling (v : Vertex)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (q : Vertex → Vertex → ℝ) (hs : ∀ u w, Adjacent u w → q u w = q w u)
    (M : ℝ) (hM : 0 < M) (hq : ∀ u w, Adjacent u w → ‖q u w‖ ≤ M) :
    let e := naturalReadIncidentWeights v.val q
    ‖naturalLeakageCoupling (naturalRemoteProjection v.val)
      (naturalWeightedAdjacency q M hM hq)‖ =
      max (Real.sqrt (naturalHoppingBudgetA e)) (Real.sqrt (naturalHoppingBudgetB e)) := by
  have he := congrArg Real.sqrt (naturalRemotePureAdjacency_coupling_sq v hrec q hs M hM hq)
  rw [Real.sqrt_sq (norm_nonneg _),naturalJoint_sqrt_max _ _
    (naturalHoppingBudgetA_nonneg _) (naturalHoppingBudgetB_nonneg _)] at he
  exact he

/-- Diagonal variance plus the independent hopping budget.
This bound is useful without claiming optimality for every budget. -/
theorem naturalRemoteJoint_triangle (v : Vertex)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (k : Vertex → ℝ) (N : ℝ) (hN : 0 < N) (hk : ∀ w, ‖k w‖ ≤ N)
    (q : Vertex → Vertex → ℝ) (hs : ∀ u w, Adjacent u w → q u w = q w u)
    (M : ℝ) (hM : 0 < M) (hq : ∀ u w, Adjacent u w → ‖q u w‖ ≤ M)
    (h : ℝ) (hh : h ^ 2 = 1)
    (P : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (hP : ∀ x w, P x w = k w * x w + h * ∑ z ∈ neighbors w, q w z * x z) :
    let e := naturalReadIncidentWeights v.val q
    ‖naturalLeakageCoupling (naturalRemoteProjection v.val) P‖ ≤
      max (Real.sqrt (naturalIndexVariance (fun i => k (A v.val i))))
        (Real.sqrt (naturalIndexVariance (fun i => k (B v.val i)))) +
      max (Real.sqrt (naturalHoppingBudgetA e)) (Real.sqrt (naturalHoppingBudgetB e)) := by
  let D := naturalOnsiteMultiplier k N hN hk
  let H := naturalWeightedAdjacency q M hM hq
  have he : P = D + h • H := by
    apply ContinuousLinearMap.ext
    intro x
    apply lp.ext
    funext w
    rw [hP]
    change _ = (D x + h • H x) w
    simp only [lp.coeFn_add,Pi.add_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,D,H,
      naturalOnsiteMultiplier_apply,naturalWeightedAdjacency_apply]
  have hc : naturalLeakageCoupling (naturalRemoteProjection v.val) (h • H) =
      h • naturalLeakageCoupling (naturalRemoteProjection v.val) H := by
    apply ContinuousLinearMap.ext
    intro x
    change naturalProjectionComplement (naturalRemoteProjection v.val)
      (h • H (naturalRemoteProjection v.val x)) = _
    rw [map_smul]
    rfl
  have hn : ‖h‖ = 1 := by
    rw [Real.norm_eq_abs]
    have he := congrArg Real.sqrt hh
    rw [Real.sqrt_sq_eq_abs,Real.sqrt_one] at he
    exact he
  have hd := naturalRemoteOnsite_coupling v hrec k D
    (naturalOnsiteMultiplier_apply k N hN hk)
  have hh' := naturalRemotePureAdjacency_coupling v hrec q hs M hM hq
  dsimp only
  rw [he,naturalLeakageCoupling_additive,hc]
  calc
    _ ≤ ‖naturalLeakageCoupling (naturalRemoteProjection v.val) D‖ +
      ‖h • naturalLeakageCoupling (naturalRemoteProjection v.val) H‖ := norm_add_le _ _
    _ = _ := by
      rw [norm_smul,hn,one_mul,hd]
      change _ + ‖naturalLeakageCoupling (naturalRemoteProjection v.val)
        (naturalWeightedAdjacency q M hM hq)‖ = _
      rw [hh']
      rfl

end
end SpectralGeometry.AmmannBeenker
