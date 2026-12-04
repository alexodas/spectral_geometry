module

public import SpectralGeometry.AmmannBeenkerTensorRegisterAlgebra
public import Mathlib.Topology.Algebra.InfiniteSum.Real

public section

/-!
# Square-summable two-particle states and coordinate operators

The coordinate space is the full complex ℓ² of ordered pairs, not the
four-dimensional logical plane. The construction is generic in the
vertex type, and specializes to the actual infinite Ammann–Beenker graph.
-/

namespace SpectralGeometry.AmmannBeenker

noncomputable section

open scoped BigOperators

/-- Complex amplitudes on an arbitrary index set. -/
@[expose] abbrev RegisterL2 (ι : Type*) := lp (fun _ : ι => ℂ) 2

theorem registerL2_summable_sq {ι : Type*} (f : RegisterL2 ι) :
    Summable fun x => ‖f x‖ ^ 2 := by
  have h := (lp.memℓp f).summable (by norm_num : 0 < (2 : ENNReal).toReal)
  simpa [Real.rpow_natCast] using h

theorem registerL2_norm_sq {ι : Type*} (f : RegisterL2 ι) :
    ‖f‖ ^ 2 = ∑' x, ‖f x‖ ^ 2 := by
  simpa [Real.rpow_natCast] using
    (lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) f)

theorem registerL2_mem_of_sq {ι : Type*} (f : ι → ℂ)
    (hf : Summable fun x => ‖f x‖ ^ 2) : Memℓp f 2 := by
  apply memℓp_gen
  simpa [Real.rpow_natCast] using hf

/-- Slice a two-particle vector at a fixed first coordinate. -/
@[expose] def registerSlice {α β : Type*} (f : RegisterL2 (α × β))
    (x : α) : RegisterL2 β :=
  ⟨fun y => f (x,y),
    registerL2_mem_of_sq _ ((registerL2_summable_sq f).prod_factor x)⟩

theorem registerSlice_apply {α β : Type*} (f : RegisterL2 (α × β))
    (x : α) (y : β) : registerSlice f x y = f (x,y) := rfl

theorem registerSlice_add {α β : Type*} (f g : RegisterL2 (α × β)) (x : α) :
    registerSlice (f + g) x = registerSlice f x + registerSlice g x := by
  apply lp.ext
  funext y
  simp only [registerSlice_apply, lp.coeFn_add, Pi.add_apply]

theorem registerSlice_smul {α β : Type*} (c : ℂ)
    (f : RegisterL2 (α × β)) (x : α) :
    registerSlice (c • f) x = c • registerSlice f x := by
  apply lp.ext
  funext y
  simp only [registerSlice_apply, lp.coeFn_smul, Pi.smul_apply]

theorem registerSlice_summable {α β : Type*} (f : RegisterL2 (α × β)) :
    Summable fun x => ‖registerSlice f x‖ ^ 2 := by
  have h := (registerL2_summable_sq f).prod
  simpa only [registerL2_norm_sq, registerSlice_apply] using h

/-- Exact Fubini identity for the norm of the full two-coordinate space. -/
theorem registerSlice_norm_sq {α β : Type*} (f : RegisterL2 (α × β)) :
    ‖f‖ ^ 2 = ∑' x, ‖registerSlice f x‖ ^ 2 := by
  calc
    ‖f‖ ^ 2 = ∑' p, ‖f p‖ ^ 2 := registerL2_norm_sq f
    _ = ∑' x, ∑' y, ‖f (x,y)‖ ^ 2 :=
      (registerL2_summable_sq f).tsum_prod
    _ = _ := by simp only [registerL2_norm_sq, registerSlice_apply]

/-- Assemble a square-summable family of slices into one full state. -/
theorem registerAssemble_mem {α β : Type*} (f : α → RegisterL2 β)
    (hf : Summable fun x => ‖f x‖ ^ 2) :
    Memℓp (fun p : α × β => f p.1 p.2) 2 := by
  apply registerL2_mem_of_sq
  apply (summable_prod_of_nonneg (fun _ => by positivity)).2
  exact ⟨fun x => registerL2_summable_sq (f x),
    by simpa only [← registerL2_norm_sq] using hf⟩

@[expose] def registerAssemble {α β : Type*} (f : α → RegisterL2 β)
    (hf : Summable fun x => ‖f x‖ ^ 2) : RegisterL2 (α × β) :=
  ⟨fun p => f p.1 p.2, registerAssemble_mem f hf⟩

theorem registerAssemble_apply {α β : Type*} (f : α → RegisterL2 β)
    (hf : Summable fun x => ‖f x‖ ^ 2) (p : α × β) :
    registerAssemble f hf p = f p.1 p.2 := rfl

theorem registerSlice_assemble {α β : Type*} (f : α → RegisterL2 β)
    (hf : Summable fun x => ‖f x‖ ^ 2) (x : α) :
    registerSlice (registerAssemble f hf) x = f x := by
  apply lp.ext
  funext y
  rfl

theorem registerAssemble_norm_sq {α β : Type*} (f : α → RegisterL2 β)
    (hf : Summable fun x => ‖f x‖ ^ 2) :
    ‖registerAssemble f hf‖ ^ 2 = ∑' x, ‖f x‖ ^ 2 := by
  rw [registerSlice_norm_sq]
  simp only [registerSlice_assemble]

/-- The actual ordered product wave on the infinite Cartesian product. -/
theorem registerProduct_summable {α β : Type*} (a : RegisterL2 α)
    (b : RegisterL2 β) : Summable fun x => ‖a x • b‖ ^ 2 := by
  simp only [norm_smul, mul_pow]
  exact (registerL2_summable_sq a).mul_right _

@[expose] def registerProduct {α β : Type*} (a : RegisterL2 α)
    (b : RegisterL2 β) : RegisterL2 (α × β) :=
  registerAssemble (fun x => a x • b) (registerProduct_summable a b)

theorem registerProduct_apply {α β : Type*} (a : RegisterL2 α)
    (b : RegisterL2 β) (x : α) (y : β) :
    registerProduct a b (x,y) = a x * b y := by
  change (a x • b) y = _
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]

theorem registerProduct_norm_sq {α β : Type*} (a : RegisterL2 α)
    (b : RegisterL2 β) : ‖registerProduct a b‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
  unfold registerProduct
  rw [registerAssemble_norm_sq]
  simp only [norm_smul, mul_pow]
  rw [(registerL2_summable_sq a).tsum_mul_right, ← registerL2_norm_sq]

/-- A bounded one-particle operator acts independently on every slice. -/
theorem registerRight_summable {α β : Type*} (h : RegisterL2 β →L[ℂ] RegisterL2 β)
    (f : RegisterL2 (α × β)) : Summable fun x => ‖h (registerSlice f x)‖ ^ 2 := by
  apply Summable.of_nonneg_of_le (fun _ => by positivity)
    (fun x => ?_) ((registerSlice_summable f).mul_left (‖h‖ ^ 2))
  calc
    ‖h (registerSlice f x)‖ ^ 2 ≤ (‖h‖ * ‖registerSlice f x‖) ^ 2 := by
      gcongr
      exact h.le_opNorm _
    _ = _ := by ring

/-- Linear action on the second coordinate of every full-space state. -/
@[expose] def registerRightLinear {α β : Type*} (h : RegisterL2 β →L[ℂ] RegisterL2 β) :
    RegisterL2 (α × β) →ₗ[ℂ] RegisterL2 (α × β) where
  toFun f := registerAssemble (fun x => h (registerSlice f x)) (registerRight_summable h f)
  map_add' f g := by
    apply lp.ext
    funext p
    simp only [registerAssemble_apply, registerSlice_add, map_add, lp.coeFn_add, Pi.add_apply]
  map_smul' c f := by
    apply lp.ext
    funext p
    simp only [registerAssemble_apply, registerSlice_smul, map_smul, lp.coeFn_smul, Pi.smul_apply,
      RingHom.id_apply]

theorem registerRightLinear_apply {α β : Type*} (h : RegisterL2 β →L[ℂ] RegisterL2 β)
    (f : RegisterL2 (α × β)) (x : α) (y : β) :
    registerRightLinear h f (x,y) = h (registerSlice f x) y := rfl

theorem registerRightLinear_bound {α β : Type*} (h : RegisterL2 β →L[ℂ] RegisterL2 β)
    (f : RegisterL2 (α × β)) : ‖registerRightLinear h f‖ ≤ ‖h‖ * ‖f‖ := by
  have hh : ∑' x, ‖h (registerSlice f x)‖ ^ 2 ≤ (‖h‖ * ‖f‖) ^ 2 := by
    calc
      _ ≤ ∑' x, ‖h‖ ^ 2 * ‖registerSlice f x‖ ^ 2 := by
        apply Summable.tsum_le_tsum _ (registerRight_summable h f)
          ((registerSlice_summable f).mul_left _)
        intro x
        rw [← mul_pow]
        gcongr
        exact h.le_opNorm _
      _ = _ := by rw [(registerSlice_summable f).tsum_mul_left, ← registerSlice_norm_sq, mul_pow]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  change ‖registerAssemble (fun x => h (registerSlice f x)) (registerRight_summable h f)‖ ^ 2 ≤ _
  rw [registerAssemble_norm_sq]
  exact hh

/-- Bounded extension of the second-coordinate action to the entire Hilbert space. -/
@[expose] def registerRight {α β : Type*} (h : RegisterL2 β →L[ℂ] RegisterL2 β) :
    RegisterL2 (α × β) →L[ℂ] RegisterL2 (α × β) :=
  (registerRightLinear h).mkContinuous ‖h‖ (registerRightLinear_bound h)

theorem registerRight_apply {α β : Type*} (h : RegisterL2 β →L[ℂ] RegisterL2 β)
    (f : RegisterL2 (α × β)) (x : α) (y : β) :
    registerRight h f (x,y) = h (registerSlice f x) y := rfl

theorem registerRight_product {α β : Type*} (h : RegisterL2 β →L[ℂ] RegisterL2 β)
    (a : RegisterL2 α) (b : RegisterL2 β) :
    registerRight h (registerProduct a b) = registerProduct a (h b) := by
  apply lp.ext
  funext p
  rcases p with ⟨x,y⟩
  have hs : registerSlice (registerProduct a b) x = a x • b := by
    unfold registerProduct
    exact registerSlice_assemble _ _ _
  rw [registerRight_apply, hs, map_smul, registerProduct_apply]
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]

/-- Specialization to the actual two-excitation coordinate space of the graph. -/
@[expose] abbrev AmmannBeenkerTwoParticleHilbert := RegisterL2 (Vertex × Vertex)

end
end SpectralGeometry.AmmannBeenker
