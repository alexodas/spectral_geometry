module

public import SpectralGeometry.AmmannBeenkerTensorRegisterHilbert
public import Mathlib.Analysis.InnerProductSpace.Adjoint

public section

/-!
# The full noninteracting two-particle Hamiltonian

Both coordinate actions are bounded on the entire complex pair space.
The sum is self-adjoint when the supplied one-particle operator is
self-adjoint. No finite-dimensional restriction is used for this result.
The actual plateau complexification is a separate subsequent obligation.
-/

namespace SpectralGeometry.AmmannBeenker

noncomputable section

/-- Coordinate interchange on the full square-summable pair space. -/
theorem registerSwap_mem {α β : Type*} (f : RegisterL2 (α × β)) :
    Memℓp (fun p : β × α => f (p.2,p.1)) 2 := by
  apply registerL2_mem_of_sq
  have h := (registerL2_summable_sq f).prod_symm
  exact h

@[expose] def registerSwap {α β : Type*} (f : RegisterL2 (α × β)) :
    RegisterL2 (β × α) :=
  ⟨fun p => f (p.2,p.1), registerSwap_mem f⟩

theorem registerSwap_apply {α β : Type*} (f : RegisterL2 (α × β)) (p : β × α) :
    registerSwap f p = f (p.2,p.1) := rfl

theorem registerSwap_swap {α β : Type*} (f : RegisterL2 (α × β)) :
    registerSwap (registerSwap f) = f := by
  apply lp.ext
  funext p
  rfl

theorem registerSwap_norm_sq {α β : Type*} (f : RegisterL2 (α × β)) :
    ‖registerSwap f‖ ^ 2 = ‖f‖ ^ 2 := by
  rw [registerL2_norm_sq, registerL2_norm_sq]
  simp only [registerSwap_apply]
  exact (Equiv.prodComm β α).tsum_eq (fun p : α × β => ‖f p‖ ^ 2)

theorem registerSwap_norm {α β : Type*} (f : RegisterL2 (α × β)) :
    ‖registerSwap f‖ = ‖f‖ := by
  nlinarith [registerSwap_norm_sq f, norm_nonneg (registerSwap f), norm_nonneg f]

theorem registerSwap_inner {α β : Type*} (f g : RegisterL2 (α × β)) :
    inner ℂ (registerSwap f) (registerSwap g) = inner ℂ f g := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  simp only [registerSwap_apply]
  exact (Equiv.prodComm β α).tsum_eq (fun p : α × β => inner ℂ (f p) (g p))

@[expose] def registerSwapLinear {α β : Type*} :
    RegisterL2 (α × β) →ₗ[ℂ] RegisterL2 (β × α) where
  toFun := registerSwap
  map_add' f g := by
    apply lp.ext
    funext p
    simp only [registerSwap_apply, lp.coeFn_add, Pi.add_apply]
  map_smul' c f := by
    apply lp.ext
    funext p
    simp only [registerSwap_apply, lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply]

@[expose] def registerSwapCLM {α β : Type*} :
    RegisterL2 (α × β) →L[ℂ] RegisterL2 (β × α) :=
  registerSwapLinear.mkContinuous 1 (fun f => by
    change ‖registerSwap f‖ ≤ 1 * ‖f‖
    rw [registerSwap_norm, one_mul])

theorem registerSwapCLM_apply {α β : Type*} (f : RegisterL2 (α × β)) :
    registerSwapCLM f = registerSwap f := rfl

theorem registerSwap_product {α β : Type*} (a : RegisterL2 α) (b : RegisterL2 β) :
    registerSwap (registerProduct a b) = registerProduct b a := by
  apply lp.ext
  funext p
  rcases p with ⟨x,y⟩
  rw [registerSwap_apply, registerProduct_apply, registerProduct_apply, mul_comm]

/-- Fubini identity for the full-space Hermitian inner product. -/
theorem registerSlice_inner {α β : Type*} (f g : RegisterL2 (α × β)) :
    inner ℂ f g = ∑' x, inner ℂ (registerSlice f x) (registerSlice g x) := by
  calc
    _ = ∑' p, inner ℂ (f p) (g p) := lp.inner_eq_tsum f g
    _ = ∑' x, ∑' y, inner ℂ (f (x,y)) (g (x,y)) :=
      (lp.summable_inner (𝕜 := ℂ) f g).tsum_prod
    _ = _ := by simp only [lp.inner_eq_tsum, registerSlice_apply]

theorem registerRight_slice {α β : Type*} (h : RegisterL2 β →L[ℂ] RegisterL2 β)
    (f : RegisterL2 (α × β)) (x : α) :
    registerSlice (registerRight h f) x = h (registerSlice f x) := by
  apply lp.ext
  funext y
  rw [registerSlice_apply, registerRight_apply]

theorem registerRight_symmetric {α β : Type*} (h : RegisterL2 β →L[ℂ] RegisterL2 β)
    (hs : ∀ a b, inner ℂ (h a) b = inner ℂ a (h b))
    (f g : RegisterL2 (α × β)) :
    inner ℂ (registerRight h f) g = inner ℂ f (registerRight h g) := by
  rw [registerSlice_inner (registerRight h f) g, registerSlice_inner f (registerRight h g)]
  simp only [registerRight_slice, hs]

/-- Left-coordinate action by conjugating the right action with coordinate exchange. -/
@[expose] def registerLeft {α β : Type*} (h : RegisterL2 α →L[ℂ] RegisterL2 α) :
    RegisterL2 (α × β) →L[ℂ] RegisterL2 (α × β) :=
  registerSwapCLM.comp ((registerRight h).comp registerSwapCLM)

theorem registerLeft_apply {α β : Type*} (h : RegisterL2 α →L[ℂ] RegisterL2 α)
    (f : RegisterL2 (α × β)) :
    registerLeft h f = registerSwap (registerRight h (registerSwap f)) := rfl

theorem registerRight_bound {α β : Type*} (h : RegisterL2 β →L[ℂ] RegisterL2 β)
    (f : RegisterL2 (α × β)) :
    ‖registerRight h f‖ ≤ ‖h‖ * ‖f‖ :=
  registerRightLinear_bound h f

theorem registerLeft_bound {α β : Type*} (h : RegisterL2 α →L[ℂ] RegisterL2 α)
    (f : RegisterL2 (α × β)) :
    ‖registerLeft h f‖ ≤ ‖h‖ * ‖f‖ := by
  rw [registerLeft_apply, registerSwap_norm]
  calc
    _ ≤ ‖h‖ * ‖registerSwap f‖ := registerRight_bound h (registerSwap f)
    _ = _ := by rw [registerSwap_norm]

theorem registerLeft_product {α β : Type*} (h : RegisterL2 α →L[ℂ] RegisterL2 α)
    (a : RegisterL2 α) (b : RegisterL2 β) :
    registerLeft h (registerProduct a b) = registerProduct (h a) b := by
  rw [registerLeft_apply, registerSwap_product, registerRight_product, registerSwap_product]

theorem registerLeft_symmetric {α β : Type*} (h : RegisterL2 α →L[ℂ] RegisterL2 α)
    (hs : ∀ a b, inner ℂ (h a) b = inner ℂ a (h b))
    (f g : RegisterL2 (α × β)) :
    inner ℂ (registerLeft h f) g = inner ℂ f (registerLeft h g) := by
  calc
    _ = inner ℂ (registerSwap (registerLeft h f)) (registerSwap g) :=
      (registerSwap_inner _ _).symm
    _ = inner ℂ (registerRight h (registerSwap f)) (registerSwap g) := by
      rw [registerLeft_apply, registerSwap_swap]
    _ = inner ℂ (registerSwap f) (registerRight h (registerSwap g)) :=
      registerRight_symmetric h hs _ _
    _ = inner ℂ (registerSwap f) (registerSwap (registerLeft h g)) := by
      rw [registerLeft_apply, registerSwap_swap]
    _ = _ := registerSwap_inner _ _

/-- Noninteracting Hamiltonian on the full two-excitation space. -/
@[expose] def registerPairHamiltonian {α : Type*} (h : RegisterL2 α →L[ℂ] RegisterL2 α) :
    RegisterL2 (α × α) →L[ℂ] RegisterL2 (α × α) :=
  registerLeft h + registerRight h

theorem registerPairHamiltonian_product {α : Type*}
    (h : RegisterL2 α →L[ℂ] RegisterL2 α) (a b : RegisterL2 α) :
    registerPairHamiltonian h (registerProduct a b) =
      registerProduct (h a) b + registerProduct a (h b) := by
  unfold registerPairHamiltonian
  rw [ContinuousLinearMap.add_apply, registerLeft_product, registerRight_product]

theorem registerPairHamiltonian_bound {α : Type*}
    (h : RegisterL2 α →L[ℂ] RegisterL2 α) :
    ‖registerPairHamiltonian h‖ ≤ 2 * ‖h‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  change ‖registerLeft h f + registerRight h f‖ ≤ (2 * ‖h‖) * ‖f‖
  calc
    _ ≤ ‖registerLeft h f‖ + ‖registerRight h f‖ := norm_add_le _ _
    _ ≤ ‖h‖ * ‖f‖ + ‖h‖ * ‖f‖ :=
      add_le_add (registerLeft_bound h f) (registerRight_bound h f)
    _ = _ := by ring

theorem registerPairHamiltonian_symmetric {α : Type*}
    (h : RegisterL2 α →L[ℂ] RegisterL2 α)
    (hs : ∀ a b, inner ℂ (h a) b = inner ℂ a (h b))
    (f g : RegisterL2 (α × α)) :
    inner ℂ (registerPairHamiltonian h f) g = inner ℂ f (registerPairHamiltonian h g) := by
  change inner ℂ (registerLeft h f + registerRight h f) g =
    inner ℂ f (registerLeft h g + registerRight h g)
  rw [inner_add_left, inner_add_right, registerLeft_symmetric h hs, registerRight_symmetric h hs]

theorem registerPairHamiltonian_selfAdjoint {α : Type*}
    (h : RegisterL2 α →L[ℂ] RegisterL2 α) (hs : IsSelfAdjoint h) :
    IsSelfAdjoint (registerPairHamiltonian h) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro f g
  exact registerPairHamiltonian_symmetric h (fun a b => hs.isSymmetric a b) f g

/-- Exchange commutes with the full sum, as required for identical particles. -/
theorem registerPairHamiltonian_swap {α : Type*}
    (h : RegisterL2 α →L[ℂ] RegisterL2 α) (f : RegisterL2 (α × α)) :
    registerSwap (registerPairHamiltonian h f) =
      registerPairHamiltonian h (registerSwap f) := by
  change registerSwapCLM (registerLeft h f + registerRight h f) =
    registerLeft h (registerSwap f) + registerRight h (registerSwap f)
  rw [map_add]
  simp only [registerSwapCLM_apply, registerLeft_apply, registerSwap_swap, add_comm]

end
end SpectralGeometry.AmmannBeenker
