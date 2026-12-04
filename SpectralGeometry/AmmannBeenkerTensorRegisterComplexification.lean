module

public import SpectralGeometry.AmmannBeenkerTensorRegisterHamiltonian

public section

/-!
# Complexification of the actual real plateau Hamiltonians

The real and imaginary parts are the same real square-summable spaces
used in the existing dynamics. Complexification acts separately by
the original real operator on each component, and preserves symmetry.
-/

namespace SpectralGeometry.AmmannBeenker

noncomputable section

theorem registerReal_summable_sq {α : Type*} (f : TileHilbert α) :
    Summable fun x => ‖f x‖ ^ 2 := by
  have h := (lp.memℓp f).summable (by norm_num : 0 < (2 : ENNReal).toReal)
  simpa [Real.rpow_natCast] using h

theorem registerReal_norm_sq {α : Type*} (f : TileHilbert α) :
    ‖f‖ ^ 2 = ∑' x, ‖f x‖ ^ 2 := by
  simpa [Real.rpow_natCast] using
    (lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) f)

theorem registerReal_mem_of_sq {α : Type*} (f : α → ℝ)
    (hf : Summable fun x => ‖f x‖ ^ 2) : Memℓp f 2 := by
  apply memℓp_gen
  simpa [Real.rpow_natCast] using hf

theorem registerRe_mem {α : Type*} (f : RegisterL2 α) :
    Memℓp (fun x => (f x).re) 2 := by
  apply registerReal_mem_of_sq
  apply Summable.of_nonneg_of_le (fun _ => by positivity) (fun x => ?_)
    (registerL2_summable_sq f)
  rw [Real.norm_eq_abs]
  gcongr
  exact Complex.abs_re_le_norm _

@[expose] def registerRe {α : Type*} (f : RegisterL2 α) : TileHilbert α :=
  ⟨fun x => (f x).re, registerRe_mem f⟩

theorem registerIm_mem {α : Type*} (f : RegisterL2 α) :
    Memℓp (fun x => (f x).im) 2 := by
  apply registerReal_mem_of_sq
  apply Summable.of_nonneg_of_le (fun _ => by positivity) (fun x => ?_)
    (registerL2_summable_sq f)
  rw [Real.norm_eq_abs]
  gcongr
  exact Complex.abs_im_le_norm _

@[expose] def registerIm {α : Type*} (f : RegisterL2 α) : TileHilbert α :=
  ⟨fun x => (f x).im, registerIm_mem f⟩

theorem registerRe_apply {α : Type*} (f : RegisterL2 α) (x : α) :
    registerRe f x = (f x).re := rfl

theorem registerIm_apply {α : Type*} (f : RegisterL2 α) (x : α) :
    registerIm f x = (f x).im := rfl

theorem registerComplex_norm_point (z : ℂ) :
    ‖z‖ ^ 2 = ‖z.re‖ ^ 2 + ‖z.im‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Real.norm_eq_abs, sq_abs]
  ring

theorem registerJoin_mem {α : Type*} (r i : TileHilbert α) :
    Memℓp (fun x => (⟨r x, i x⟩ : ℂ)) 2 := by
  apply registerL2_mem_of_sq
  simp only [registerComplex_norm_point]
  exact (registerReal_summable_sq r).add (registerReal_summable_sq i)

@[expose] def registerJoin {α : Type*} (r i : TileHilbert α) : RegisterL2 α :=
  ⟨fun x => ⟨r x, i x⟩, registerJoin_mem r i⟩

theorem registerJoin_apply {α : Type*} (r i : TileHilbert α) (x : α) :
    registerJoin r i x = ⟨r x, i x⟩ := rfl

theorem registerRe_join {α : Type*} (r i : TileHilbert α) :
    registerRe (registerJoin r i) = r := by
  apply lp.ext
  funext x
  rfl

theorem registerIm_join {α : Type*} (r i : TileHilbert α) :
    registerIm (registerJoin r i) = i := by
  apply lp.ext
  funext x
  rfl

theorem registerJoin_re_im {α : Type*} (f : RegisterL2 α) :
    registerJoin (registerRe f) (registerIm f) = f := by
  apply lp.ext
  funext x
  exact Complex.ext rfl rfl

theorem registerJoin_norm_sq {α : Type*} (r i : TileHilbert α) :
    ‖registerJoin r i‖ ^ 2 = ‖r‖ ^ 2 + ‖i‖ ^ 2 := by
  rw [registerL2_norm_sq, registerReal_norm_sq r, registerReal_norm_sq i]
  simp only [registerJoin_apply, registerComplex_norm_point]
  exact (registerReal_summable_sq r).tsum_add (registerReal_summable_sq i)

theorem registerReIm_norm_sq {α : Type*} (f : RegisterL2 α) :
    ‖registerRe f‖ ^ 2 + ‖registerIm f‖ ^ 2 = ‖f‖ ^ 2 := by
  rw [← registerJoin_norm_sq, registerJoin_re_im]

theorem registerRe_add {α : Type*} (f g : RegisterL2 α) :
    registerRe (f + g) = registerRe f + registerRe g := by
  apply lp.ext
  funext x
  simp only [registerRe_apply, lp.coeFn_add, Pi.add_apply, Complex.add_re]

theorem registerIm_add {α : Type*} (f g : RegisterL2 α) :
    registerIm (f + g) = registerIm f + registerIm g := by
  apply lp.ext
  funext x
  simp only [registerIm_apply, lp.coeFn_add, Pi.add_apply, Complex.add_im]

theorem registerRe_smul {α : Type*} (c : ℂ) (f : RegisterL2 α) :
    registerRe (c • f) = c.re • registerRe f - c.im • registerIm f := by
  apply lp.ext
  funext x
  simp only [registerRe_apply, registerIm_apply, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, lp.coeFn_sub, Pi.sub_apply, Complex.mul_re]

theorem registerIm_smul {α : Type*} (c : ℂ) (f : RegisterL2 α) :
    registerIm (c • f) = c.re • registerIm f + c.im • registerRe f := by
  apply lp.ext
  funext x
  simp only [registerRe_apply, registerIm_apply, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, lp.coeFn_add, Pi.add_apply, Complex.mul_im]

/-- Complex linear extension of an arbitrary bounded real operator. -/
@[expose] def registerComplexLinear {α : Type*} (h : TileHilbert α →L[ℝ] TileHilbert α) :
    RegisterL2 α →ₗ[ℂ] RegisterL2 α where
  toFun f := registerJoin (h (registerRe f)) (h (registerIm f))
  map_add' f g := by
    apply lp.ext
    funext x
    apply Complex.ext <;>
      simp only [registerJoin_apply, registerRe_add, registerIm_add, map_add,
        lp.coeFn_add, Pi.add_apply, Complex.add_re, Complex.add_im]
  map_smul' c f := by
    apply lp.ext
    funext x
    apply Complex.ext <;>
      simp only [registerJoin_apply, registerRe_smul, registerIm_smul, map_add, map_sub,
        map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.coeFn_add, Pi.add_apply,
        lp.coeFn_sub, Pi.sub_apply, Complex.mul_re, Complex.mul_im, RingHom.id_apply]

theorem registerComplexLinear_bound {α : Type*}
    (h : TileHilbert α →L[ℝ] TileHilbert α) (f : RegisterL2 α) :
    ‖registerComplexLinear h f‖ ≤ ‖h‖ * ‖f‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  change ‖registerJoin (h (registerRe f)) (h (registerIm f))‖ ^ 2 ≤ _
  rw [registerJoin_norm_sq]
  have hr : ‖h (registerRe f)‖ ^ 2 ≤ (‖h‖ * ‖registerRe f‖) ^ 2 := by
    gcongr
    exact h.le_opNorm _
  have hi : ‖h (registerIm f)‖ ^ 2 ≤ (‖h‖ * ‖registerIm f‖) ^ 2 := by
    gcongr
    exact h.le_opNorm _
  calc
    _ ≤ (‖h‖ * ‖registerRe f‖) ^ 2 + (‖h‖ * ‖registerIm f‖) ^ 2 := add_le_add hr hi
    _ = ‖h‖ ^ 2 * (‖registerRe f‖ ^ 2 + ‖registerIm f‖ ^ 2) := by ring
    _ = _ := by rw [registerReIm_norm_sq, mul_pow]

@[expose] def registerComplexify {α : Type*}
    (h : TileHilbert α →L[ℝ] TileHilbert α) : RegisterL2 α →L[ℂ] RegisterL2 α :=
  (registerComplexLinear h).mkContinuous ‖h‖ (registerComplexLinear_bound h)

theorem registerComplexify_apply {α : Type*}
    (h : TileHilbert α →L[ℝ] TileHilbert α) (f : RegisterL2 α) :
    registerComplexify h f = registerJoin (h (registerRe f)) (h (registerIm f)) := rfl

theorem registerComplexify_join {α : Type*}
    (h : TileHilbert α →L[ℝ] TileHilbert α) (r i : TileHilbert α) :
    registerComplexify h (registerJoin r i) = registerJoin (h r) (h i) := by
  rw [registerComplexify_apply, registerRe_join, registerIm_join]

theorem registerComplexify_bound {α : Type*} (h : TileHilbert α →L[ℝ] TileHilbert α) :
    ‖registerComplexify h‖ ≤ ‖h‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (registerComplexLinear_bound h)

/-- The Hermitian product in the existing real/imaginary representation. -/
theorem registerJoin_inner_re {α : Type*} (r i s j : TileHilbert α) :
    (inner ℂ (registerJoin r i) (registerJoin s j)).re =
      inner ℝ r s + inner ℝ i j := by
  rw [lp.inner_eq_tsum, Complex.re_tsum (lp.summable_inner (𝕜 := ℂ) (registerJoin r i) (registerJoin s j))]
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  calc
    _ = ∑' x, (inner ℝ (r x) (s x) + inner ℝ (i x) (j x)) := by
      apply tsum_congr
      intro x
      rw [Real.inner_apply, Real.inner_apply]
      simp only [registerJoin_apply, RCLike.inner_apply, Complex.mul_re,
        Complex.conj_re, Complex.conj_im] <;> ring
    _ = _ := (lp.summable_inner (𝕜 := ℝ) r s).tsum_add
      (lp.summable_inner (𝕜 := ℝ) i j)

theorem registerJoin_inner_im {α : Type*} (r i s j : TileHilbert α) :
    (inner ℂ (registerJoin r i) (registerJoin s j)).im =
      inner ℝ r j - inner ℝ i s := by
  rw [lp.inner_eq_tsum, Complex.im_tsum (lp.summable_inner (𝕜 := ℂ) (registerJoin r i) (registerJoin s j))]
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  calc
    _ = ∑' x, (inner ℝ (r x) (j x) - inner ℝ (i x) (s x)) := by
      apply tsum_congr
      intro x
      rw [Real.inner_apply, Real.inner_apply]
      simp only [registerJoin_apply, RCLike.inner_apply, Complex.mul_im,
        Complex.conj_re, Complex.conj_im] <;> ring
    _ = _ := (lp.summable_inner (𝕜 := ℝ) r j).tsum_sub
      (lp.summable_inner (𝕜 := ℝ) i s)

theorem registerComplexify_symmetric {α : Type*}
    (h : TileHilbert α →L[ℝ] TileHilbert α)
    (hs : ∀ r s, inner ℝ (h r) s = inner ℝ r (h s)) (f g : RegisterL2 α) :
    inner ℂ (registerComplexify h f) g = inner ℂ f (registerComplexify h g) := by
  rw [← registerJoin_re_im f, ← registerJoin_re_im g]
  rw [registerComplexify_join, registerComplexify_join]
  apply Complex.ext
  · simp only [registerJoin_inner_re, hs]
  · simp only [registerJoin_inner_im, hs]

theorem registerComplexify_selfAdjoint {α : Type*}
    (h : TileHilbert α →L[ℝ] TileHilbert α)
    (hs : ∀ r s, inner ℝ (h r) s = inner ℝ r (h s)) :
    IsSelfAdjoint (registerComplexify h) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro f g
  exact registerComplexify_symmetric h hs f g

/-- The actual common controlled one-particle Hamiltonian, not an arbitrary replacement. -/
@[expose] def naturalComplexFamilyHamiltonian (S : Finset Vertex) (δ η : Vertex → ℝ) :
    RegisterL2 Vertex →L[ℂ] RegisterL2 Vertex :=
  registerComplexify (naturalFamilyHamiltonian S δ η)

theorem naturalComplexFamilyHamiltonian_selfAdjoint (S : Finset Vertex) (δ η : Vertex → ℝ) :
    IsSelfAdjoint (naturalComplexFamilyHamiltonian S δ η) :=
  registerComplexify_selfAdjoint _ (naturalFamilyHamiltonian_symmetric S δ η)

/-- The actual noninteracting pair Hamiltonian for the existing plateau controls. -/
@[expose] def naturalPairHamiltonian (S : Finset Vertex) (δ η : Vertex → ℝ) :
    AmmannBeenkerTwoParticleHilbert →L[ℂ] AmmannBeenkerTwoParticleHilbert :=
  registerPairHamiltonian (naturalComplexFamilyHamiltonian S δ η)

theorem naturalPairHamiltonian_selfAdjoint (S : Finset Vertex) (δ η : Vertex → ℝ) :
    IsSelfAdjoint (naturalPairHamiltonian S δ η) :=
  registerPairHamiltonian_selfAdjoint _ (naturalComplexFamilyHamiltonian_selfAdjoint S δ η)

theorem naturalPairHamiltonian_bound (S : Finset Vertex) (δ η : Vertex → ℝ) :
    ‖naturalPairHamiltonian S δ η‖ ≤ 2 * ‖naturalFamilyHamiltonian S δ η‖ := by
  calc
    _ ≤ 2 * ‖naturalComplexFamilyHamiltonian S δ η‖ := registerPairHamiltonian_bound _
    _ ≤ _ := by
      gcongr
      exact registerComplexify_bound _

end
end SpectralGeometry.AmmannBeenker
