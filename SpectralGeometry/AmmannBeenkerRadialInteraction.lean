module

public import SpectralGeometry.AmmannBeenkerRadialParity
public import SpectralGeometry.AmmannBeenkerTensorRegisterExchange

public section

/-!
# Bounded radial two-particle interaction

The radial response acts by multiplication on the entire pair Hilbert
space. Its finite-range cutoff preserves the exact parity values on
pairs within the selected range. Symmetry and exchange commutation
hold on the full infinite coordinate space.
-/

namespace SpectralGeometry.AmmannBeenker

noncomputable section

theorem registerDiagonal_mem {ι : Type*} (a : ι → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (ha : ∀ x, |a x| ≤ M) (f : RegisterL2 ι) :
    Memℓp (fun x => (a x : ℂ) * f x) 2 := by
  apply registerL2_mem_of_sq
  apply Summable.of_nonneg_of_le (fun _ => by positivity) (fun x => ?_)
    ((registerL2_summable_sq f).mul_left (M ^ 2))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
  gcongr
  exact ha x

@[expose] def registerDiagonalLinear {ι : Type*} (a : ι → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (ha : ∀ x, |a x| ≤ M) :
    RegisterL2 ι →ₗ[ℂ] RegisterL2 ι where
  toFun f := ⟨fun x => (a x : ℂ) * f x, registerDiagonal_mem a M hM ha f⟩
  map_add' f g := by
    apply lp.ext
    funext x
    change (a x : ℂ) * (f x + g x) = (a x : ℂ) * f x + (a x : ℂ) * g x
    ring
  map_smul' c f := by
    apply lp.ext
    funext x
    change (a x : ℂ) * (c * f x) = c * ((a x : ℂ) * f x)
    ring

theorem registerDiagonalLinear_apply {ι : Type*} (a : ι → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (ha : ∀ x, |a x| ≤ M) (f : RegisterL2 ι) (x : ι) :
    registerDiagonalLinear a M hM ha f x = (a x : ℂ) * f x := rfl

theorem registerDiagonalLinear_bound {ι : Type*} (a : ι → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (ha : ∀ x, |a x| ≤ M) (f : RegisterL2 ι) :
    ‖registerDiagonalLinear a M hM ha f‖ ≤ M * ‖f‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))).mp
  rw [registerL2_norm_sq, mul_pow, registerL2_norm_sq f]
  simp only [registerDiagonalLinear_apply, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow]
  rw [← (registerL2_summable_sq f).tsum_mul_left]
  apply Summable.tsum_le_tsum
  · intro x
    gcongr
    exact ha x
  · have hs := registerL2_summable_sq (registerDiagonalLinear a M hM ha f)
    change Summable (fun x : ι => ‖(a x : ℂ) * f x‖ ^ 2) at hs
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow] using hs
  · exact (registerL2_summable_sq f).mul_left _

@[expose] def registerDiagonal {ι : Type*} (a : ι → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (ha : ∀ x, |a x| ≤ M) : RegisterL2 ι →L[ℂ] RegisterL2 ι :=
  (registerDiagonalLinear a M hM ha).mkContinuous M
    (registerDiagonalLinear_bound a M hM ha)

theorem registerDiagonal_apply {ι : Type*} (a : ι → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (ha : ∀ x, |a x| ≤ M) (f : RegisterL2 ι) (x : ι) :
    registerDiagonal a M hM ha f x = (a x : ℂ) * f x := rfl

theorem registerDiagonal_bound {ι : Type*} (a : ι → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (ha : ∀ x, |a x| ≤ M) :
    ‖registerDiagonal a M hM ha‖ ≤ M :=
  ContinuousLinearMap.opNorm_le_bound _ hM (registerDiagonalLinear_bound a M hM ha)

theorem registerDiagonal_selfAdjoint {ι : Type*} (a : ι → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (ha : ∀ x, |a x| ≤ M) :
    IsSelfAdjoint (registerDiagonal a M hM ha) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro f g
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro x
  change inner ℂ ((a x : ℂ) * f x) (g x) =
    inner ℂ (f x) ((a x : ℂ) * g x)
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

@[expose] def radialCutoff (R t : ℝ) : ℝ := max 0 (min 1 (R ^ 2 + 1 - t))

theorem radialCutoff_bounds (R t : ℝ) :
    0 ≤ radialCutoff R t ∧ radialCutoff R t ≤ 1 := by
  unfold radialCutoff
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem radialCutoff_one {R t : ℝ} (ht : t ≤ R ^ 2) :
    radialCutoff R t = 1 := by
  unfold radialCutoff
  rw [min_eq_left (by linarith : 1 ≤ R ^ 2 + 1 - t), max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]

theorem radialCutoff_zero {R t : ℝ} (ht : R ^ 2 + 1 ≤ t) :
    radialCutoff R t = 0 := by
  unfold radialCutoff
  have h : R ^ 2 + 1 - t ≤ 0 := by linarith
  rw [min_eq_right (h.trans (by norm_num)), max_eq_left h]

@[expose] def radialInteractionProfile (J R t : ℝ) : ℝ :=
  J * radialCutoff R t * radialDecoder t

theorem radialInteractionProfile_continuous (J R : ℝ) :
    Continuous (radialInteractionProfile J R) := by
  unfold radialInteractionProfile radialCutoff
  exact (continuous_const.mul
    (continuous_const.max (continuous_const.min (continuous_const.sub continuous_id)))).mul
      radialDecoder_continuous

theorem radialInteractionProfile_bound (J R t : ℝ) :
    |radialInteractionProfile J R t| ≤ |J| := by
  have hc := radialCutoff_bounds R t
  have hd := abs_le.mpr (radialDecoder_bounds t)
  unfold radialInteractionProfile
  rw [abs_mul, abs_mul, abs_of_nonneg hc.1]
  calc
    |J| * radialCutoff R t * |radialDecoder t| ≤ |J| * 1 * 1 := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hc.2 (abs_nonneg J)) hd
        (abs_nonneg _) (mul_nonneg (abs_nonneg J) zero_le_one)
    _ = |J| := by ring

theorem radialInteractionProfile_zero {J R t : ℝ} (ht : R ^ 2 + 1 ≤ t) :
    radialInteractionProfile J R t = 0 := by
  simp [radialInteractionProfile, radialCutoff_zero ht]

@[expose] def radialPairWeight (J R : ℝ) (p : Vertex × Vertex) : ℝ :=
  radialInteractionProfile J R (‖position p.1 - position p.2‖ ^ 2)

theorem radialPairWeight_bound (J R : ℝ) (p : Vertex × Vertex) :
    |radialPairWeight J R p| ≤ |J| :=
  radialInteractionProfile_bound _ _ _

theorem radialPairWeight_swap (J R : ℝ) (v w : Vertex) :
    radialPairWeight J R (v,w) = radialPairWeight J R (w,v) := by
  unfold radialPairWeight
  rw [norm_sub_rev]

theorem radialPairWeight_exact {J R : ℝ} (v w : Vertex)
    (h : ‖position v - position w‖ ^ 2 ≤ R ^ 2) :
    radialPairWeight J R (v,w) = J * radialParity v.val * radialParity w.val := by
  unfold radialPairWeight radialInteractionProfile
  rw [radialCutoff_one h, radialDecoder_exact]
  ring

@[expose] def radialPairInteraction (J R : ℝ) :
    AmmannBeenkerTwoParticleHilbert →L[ℂ] AmmannBeenkerTwoParticleHilbert :=
  registerDiagonal (radialPairWeight J R) |J| (abs_nonneg J) (radialPairWeight_bound J R)

theorem radialPairInteraction_apply (J R : ℝ) (f : AmmannBeenkerTwoParticleHilbert)
    (p : Vertex × Vertex) :
    radialPairInteraction J R f p = (radialPairWeight J R p : ℂ) * f p := rfl

theorem radialPairInteraction_bound (J R : ℝ) : ‖radialPairInteraction J R‖ ≤ |J| :=
  registerDiagonal_bound _ _ _ _

theorem radialPairInteraction_selfAdjoint (J R : ℝ) :
    IsSelfAdjoint (radialPairInteraction J R) :=
  registerDiagonal_selfAdjoint _ _ _ _

theorem radialPairInteraction_swap (J R : ℝ) (f : AmmannBeenkerTwoParticleHilbert) :
    registerSwap (radialPairInteraction J R f) =
      radialPairInteraction J R (registerSwap f) := by
  apply lp.ext
  funext p
  rcases p with ⟨v,w⟩
  simp only [registerSwap_apply, radialPairInteraction_apply]
  rw [radialPairWeight_swap J R w v]

@[expose] def naturalRadialPairHamiltonian (J R : ℝ) :
    AmmannBeenkerTwoParticleHilbert →L[ℂ] AmmannBeenkerTwoParticleHilbert :=
  naturalPairHamiltonian ∅ (fun _ => 0) (fun _ => 0) + radialPairInteraction J R

theorem naturalRadialPairHamiltonian_selfAdjoint (J R : ℝ) :
    IsSelfAdjoint (naturalRadialPairHamiltonian J R) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro f g
  change inner ℂ
      (naturalPairHamiltonian ∅ (fun _ => 0) (fun _ => 0) f +
        radialPairInteraction J R f) g =
    inner ℂ f
      (naturalPairHamiltonian ∅ (fun _ => 0) (fun _ => 0) g +
        radialPairInteraction J R g)
  rw [inner_add_left, inner_add_right]
  exact congrArg₂ (· + ·)
    ((naturalPairHamiltonian_selfAdjoint ∅ (fun _ => 0) (fun _ => 0)).isSymmetric f g)
    ((radialPairInteraction_selfAdjoint J R).isSymmetric f g)

theorem naturalRadialPairHamiltonian_swap (J R : ℝ)
    (f : AmmannBeenkerTwoParticleHilbert) :
    registerSwap (naturalRadialPairHamiltonian J R f) =
      naturalRadialPairHamiltonian J R (registerSwap f) := by
  change registerSwapCLM (naturalPairHamiltonian ∅ (fun _ => 0) (fun _ => 0) f +
    radialPairInteraction J R f) = _
  rw [map_add]
  simp only [registerSwapCLM_apply, naturalRadialPairHamiltonian,
    ContinuousLinearMap.add_apply, naturalPairHamiltonian,
    registerPairHamiltonian_swap, radialPairInteraction_swap]

end
end SpectralGeometry.AmmannBeenker
