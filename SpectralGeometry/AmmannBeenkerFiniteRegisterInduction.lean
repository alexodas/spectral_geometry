module

public import SpectralGeometry.AmmannBeenkerTensorRegisterExactPreparation

public section

/-!
# Inductive full-space noninteracting registers

The index n represents n + 1 particles. Iterated Cartesian products
allow reuse of the heterogeneous bounded slice operators and the
bilinear product derivative established in the pair development.
-/

namespace SpectralGeometry.AmmannBeenker

noncomputable section

open scoped Classical InnerProductSpace

universe u

@[expose] def RegisterNonemptyCoordinates (α : Type u) : ℕ → Type u
  | 0 => α
  | n + 1 => α × RegisterNonemptyCoordinates α n

@[expose] def registerNonemptyHamiltonian {α : Type u}
    (h : RegisterL2 α →L[ℂ] RegisterL2 α) :
    (n : ℕ) → RegisterL2 (RegisterNonemptyCoordinates α n) →L[ℂ]
      RegisterL2 (RegisterNonemptyCoordinates α n)
  | 0 => h
  | n + 1 => registerLeft h + registerRight (registerNonemptyHamiltonian h n)

theorem registerNonemptyHamiltonian_two {α : Type u}
    (h : RegisterL2 α →L[ℂ] RegisterL2 α) :
    registerNonemptyHamiltonian h 1 = registerPairHamiltonian h := rfl

theorem registerNonemptyHamiltonian_bound {α : Type u}
    (h : RegisterL2 α →L[ℂ] RegisterL2 α) (n : ℕ) :
    ‖registerNonemptyHamiltonian h n‖ ≤ ((n : ℝ) + 1) * ‖h‖ := by
  induction n with
  | zero => simp [registerNonemptyHamiltonian] <;> exact le_rfl
  | succ n ih =>
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro f
    change ‖registerLeft h f + registerRight (registerNonemptyHamiltonian h n) f‖ ≤
      (((n + 1 : ℕ) : ℝ) + 1) * ‖h‖ * ‖f‖
    calc
      _ ≤ ‖registerLeft h f‖ + ‖registerRight (registerNonemptyHamiltonian h n) f‖ :=
        norm_add_le _ _
      _ ≤ ‖h‖ * ‖f‖ + ‖registerNonemptyHamiltonian h n‖ * ‖f‖ :=
        add_le_add (registerLeft_bound h f) (registerRight_bound _ f)
      _ ≤ ‖h‖ * ‖f‖ + (((n : ℝ) + 1) * ‖h‖) * ‖f‖ :=
        add_le_add (le_refl _) (mul_le_mul_of_nonneg_right ih (norm_nonneg f))
      _ = _ := by push_cast; ring

theorem registerMixedHamiltonian_selfAdjoint {α β : Type*}
    (h : RegisterL2 α →L[ℂ] RegisterL2 α)
    (k : RegisterL2 β →L[ℂ] RegisterL2 β)
    (hh : IsSelfAdjoint h) (hk : IsSelfAdjoint k) :
    IsSelfAdjoint (registerLeft (β := β) h + registerRight (α := α) k) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro f g
  change inner ℂ (registerLeft h f + registerRight k f) g =
    inner ℂ f (registerLeft h g + registerRight k g)
  rw [inner_add_left, inner_add_right,
    registerLeft_symmetric h (fun a b => hh.isSymmetric a b),
    registerRight_symmetric k (fun a b => hk.isSymmetric a b)]

theorem registerNonemptyHamiltonian_selfAdjoint {α : Type u}
    (h : RegisterL2 α →L[ℂ] RegisterL2 α) (hh : IsSelfAdjoint h) (n : ℕ) :
    IsSelfAdjoint (registerNonemptyHamiltonian h n) := by
  induction n with
  | zero => exact hh
  | succ n ih =>
    exact registerMixedHamiltonian_selfAdjoint h (registerNonemptyHamiltonian h n) hh ih

@[expose] def registerNonemptyProduct {α : Type u} :
    (n : ℕ) → (Fin (n + 1) → RegisterL2 α) →
      RegisterL2 (RegisterNonemptyCoordinates α n)
  | 0, f => f 0
  | n + 1, f => registerProduct (f 0) (registerNonemptyProduct n (fun j => f j.succ))

theorem registerMixedProduct_solvesAt {α β : Type*}
    (h : RegisterL2 α →L[ℂ] RegisterL2 α)
    (k : RegisterL2 β →L[ℂ] RegisterL2 β)
    (a : ℝ → RegisterL2 α) (b : ℝ → RegisterL2 β) (t : ℝ)
    (ha : HasDerivAt a ((-Complex.I) • h (a t)) t)
    (hb : HasDerivAt b ((-Complex.I) • k (b t)) t) :
    HasDerivAt (fun s => registerProduct (a s) (b s))
      ((-Complex.I) • (registerLeft (β := β) h + registerRight (α := α) k :
        RegisterL2 (α × β) →L[ℂ] RegisterL2 (α × β)) (registerProduct (a t) (b t))) t := by
  have hd := registerProduct_deriv a b _ _ t ha hb
  rw [registerProduct_smul_right, registerProduct_smul_left] at hd
  rw [ContinuousLinearMap.add_apply, registerLeft_product, registerRight_product, smul_add, add_comm]
  exact hd

theorem registerNonemptyProduct_unit {α : Type u} (n : ℕ)
    (f : Fin (n + 1) → RegisterL2 α) (hf : ∀ j, ‖f j‖ = 1) :
    ‖registerNonemptyProduct n f‖ = 1 := by
  induction n with
  | zero => exact hf 0
  | succ n ih =>
    exact registerProduct_unit _ _ (hf 0) (ih (fun j => f j.succ) (fun j => hf j.succ))

theorem registerNonemptyProduct_continuous {α : Type u} (n : ℕ)
    (f : Fin (n + 1) → ℝ → RegisterL2 α) (hf : ∀ j, Continuous (f j)) :
    Continuous (fun t => registerNonemptyProduct n (fun j => f j t)) := by
  induction n with
  | zero => exact hf 0
  | succ n ih =>
    exact registerProduct_continuous _ _ (hf 0) (ih (fun j => f j.succ) (fun j => hf j.succ))

theorem registerNonemptyProduct_solvesAt {α : Type u}
    (h : RegisterL2 α →L[ℂ] RegisterL2 α) (n : ℕ)
    (f : Fin (n + 1) → ℝ → RegisterL2 α) (t : ℝ)
    (hf : ∀ j, HasDerivAt (f j) ((-Complex.I) • h (f j t)) t) :
    HasDerivAt (fun s => registerNonemptyProduct n (fun j => f j s))
      ((-Complex.I) • registerNonemptyHamiltonian h n
        (registerNonemptyProduct n (fun j => f j t))) t := by
  induction n with
  | zero => exact hf 0
  | succ n ih =>
    exact registerMixedProduct_solvesAt h (registerNonemptyHamiltonian h n)
      (f 0) (fun s => registerNonemptyProduct n (fun j => f j.succ s)) t
      (hf 0) (ih (fun j => f j.succ) (fun j => hf j.succ))

end
end SpectralGeometry.AmmannBeenker
