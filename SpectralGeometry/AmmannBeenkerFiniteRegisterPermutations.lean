module

public import SpectralGeometry.AmmannBeenkerFiniteRegisterOccupation
public import Mathlib.GroupTheory.Perm.Sign

public section

/-!
# Coordinate permutations on full finite-particle Hilbert spaces

Coordinate relabeling preserves the exact Hermitian inner product.
Different permutations of a certified ordered computational plane
have disjoint configuration supports and are mutually orthogonal.
-/

namespace SpectralGeometry.AmmannBeenker

noncomputable section

open scoped Classical BigOperators

universe u

@[expose] def registerPermutationEquiv (α : Type u) (n : ℕ)
    (σ : Equiv.Perm (Fin (n + 1))) :
    Equiv.Perm (RegisterNonemptyCoordinates α n) where
  toFun x := registerCoordinatesOf n (fun j => registerCoordinates n x (σ j))
  invFun x := registerCoordinatesOf n (fun j => registerCoordinates n x (σ.symm j))
  left_inv x := by
    change registerCoordinatesOf n (fun j => registerCoordinates n
      (registerCoordinatesOf n (fun k => registerCoordinates n x (σ k))) (σ.symm j)) = x
    rw [registerCoordinates_rightInverse]
    simp only [Equiv.apply_symm_apply, registerCoordinates_leftInverse]
  right_inv x := by
    change registerCoordinatesOf n (fun j => registerCoordinates n
      (registerCoordinatesOf n (fun k => registerCoordinates n x (σ.symm k))) (σ j)) = x
    rw [registerCoordinates_rightInverse]
    simp only [Equiv.symm_apply_apply, registerCoordinates_leftInverse]

theorem registerPermutationEquiv_coordinate {α : Type u} (n : ℕ)
    (σ : Equiv.Perm (Fin (n + 1))) (x : RegisterNonemptyCoordinates α n)
    (j : Fin (n + 1)) :
    registerCoordinates n (registerPermutationEquiv α n σ x) j =
      registerCoordinates n x (σ j) := by
  change registerCoordinates n
    (registerCoordinatesOf n (fun k => registerCoordinates n x (σ k))) j = _
  rw [registerCoordinates_rightInverse]

theorem registerRelabel_mem {α β : Type*} (e : α ≃ β) (f : RegisterL2 β) :
    Memℓp (fun x => f (e x)) 2 := by
  apply registerL2_mem_of_sq
  exact e.summable_iff.mpr (registerL2_summable_sq f)

@[expose] def registerRelabel {α β : Type*} (e : α ≃ β) (f : RegisterL2 β) :
    RegisterL2 α :=
  ⟨fun x => f (e x),registerRelabel_mem e f⟩

theorem registerRelabel_apply {α β : Type*} (e : α ≃ β)
    (f : RegisterL2 β) (x : α) : registerRelabel e f x = f (e x) := rfl

theorem registerRelabel_inner {α β : Type*} (e : α ≃ β) (f g : RegisterL2 β) :
    inner ℂ (registerRelabel e f) (registerRelabel e g) = inner ℂ f g := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  simp only [registerRelabel_apply]
  exact e.tsum_eq (fun x : β => inner ℂ (f x) (g x))

theorem registerRelabel_norm {α β : Type*} (e : α ≃ β) (f : RegisterL2 β) :
    ‖registerRelabel e f‖ = ‖f‖ := by
  have he : ‖registerRelabel e f‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [registerL2_norm_sq, registerL2_norm_sq]
    simp only [registerRelabel_apply]
    exact e.tsum_eq (fun x : β => ‖f x‖ ^ 2)
  nlinarith [norm_nonneg (registerRelabel e f), norm_nonneg f]

theorem registerRelabel_add {α β : Type*} (e : α ≃ β) (f g : RegisterL2 β) :
    registerRelabel e (f + g) = registerRelabel e f + registerRelabel e g := by
  apply lp.ext
  funext x
  simp only [registerRelabel_apply, lp.coeFn_add, Pi.add_apply]

theorem registerRelabel_smul {α β : Type*} (e : α ≃ β) (c : ℂ) (f : RegisterL2 β) :
    registerRelabel e (c • f) = c • registerRelabel e f := by
  apply lp.ext
  funext x
  simp only [registerRelabel_apply, lp.coeFn_smul, Pi.smul_apply]

@[expose] def registerRelabelLinear {α β : Type*} (e : α ≃ β) :
    RegisterL2 β →ₗ[ℂ] RegisterL2 α where
  toFun := registerRelabel e
  map_add' := registerRelabel_add e
  map_smul' := registerRelabel_smul e

theorem registerRelabelLinear_bound {α β : Type*} (e : α ≃ β) (f : RegisterL2 β) :
    ‖registerRelabelLinear e f‖ ≤ 1 * ‖f‖ := by
  change ‖registerRelabel e f‖ ≤ 1 * ‖f‖
  rw [registerRelabel_norm, one_mul]

@[expose] def registerRelabelCLM {α β : Type*} (e : α ≃ β) :
    RegisterL2 β →L[ℂ] RegisterL2 α :=
  (registerRelabelLinear e).mkContinuous 1 (registerRelabelLinear_bound e)

@[expose] def registerPermutation {α : Type u} (n : ℕ)
    (σ : Equiv.Perm (Fin (n + 1))) :
    RegisterL2 (RegisterNonemptyCoordinates α n) →L[ℂ]
      RegisterL2 (RegisterNonemptyCoordinates α n) :=
  registerRelabelCLM (registerPermutationEquiv α n σ)

theorem registerPermutation_apply {α : Type u} (n : ℕ)
    (σ : Equiv.Perm (Fin (n + 1))) (f : RegisterL2 (RegisterNonemptyCoordinates α n))
    (x : RegisterNonemptyCoordinates α n) :
    registerPermutation n σ f x = f (registerPermutationEquiv α n σ x) := rfl

theorem registerPermutation_inner {α : Type u} (n : ℕ)
    (σ : Equiv.Perm (Fin (n + 1))) (f g : RegisterL2 (RegisterNonemptyCoordinates α n)) :
    inner ℂ (registerPermutation n σ f) (registerPermutation n σ g) = inner ℂ f g :=
  registerRelabel_inner _ _ _

theorem registerPermutation_one {α : Type u} (n : ℕ)
    (f : RegisterL2 (RegisterNonemptyCoordinates α n)) :
    registerPermutation n 1 f = f := by
  apply lp.ext
  funext x
  rw [registerPermutation_apply]
  change f (registerCoordinatesOf n (fun j => registerCoordinates n x j)) = f x
  rw [registerCoordinates_leftInverse]

theorem registerPermutation_mul {α : Type u} (n : ℕ)
    (σ τ : Equiv.Perm (Fin (n + 1))) (f : RegisterL2 (RegisterNonemptyCoordinates α n)) :
    registerPermutation n σ (registerPermutation n τ f) =
      registerPermutation n (σ * τ) f := by
  apply lp.ext
  funext x
  simp only [registerPermutation_apply]
  apply congrArg (fun y => f y)
  apply (registerCoordinatesEquiv α n).injective
  funext j
  change registerCoordinates n
    (registerPermutationEquiv α n τ (registerPermutationEquiv α n σ x)) j =
    registerCoordinates n (registerPermutationEquiv α n (σ * τ) x) j
  simp only [registerPermutationEquiv_coordinate, Equiv.Perm.mul_apply]

theorem registerPermutation_product {α : Type u} (n : ℕ)
    (σ : Equiv.Perm (Fin (n + 1))) (f : Fin (n + 1) → RegisterL2 α) :
    registerPermutation n σ (registerNonemptyProduct n f) =
      registerNonemptyProduct n (fun j => f (σ.symm j)) := by
  apply lp.ext
  funext x
  rw [registerPermutation_apply, registerNonemptyProduct_apply, registerNonemptyProduct_apply]
  simp only [registerPermutationEquiv_coordinate]
  apply Fintype.prod_equiv σ
  intro j
  simp only [Equiv.symm_apply_apply]

/-- Two differently permuted ordered planes are orthogonal, including
arbitrary superpositions, by the disjoint complete cell neighborhoods. -/
theorem naturalFinitePermutation_cross_inner (n : ℕ) (S : Finset Vertex)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts,
        m + v.val ≠ k + w.val)
    (v : Fin (n + 1) → Vertex) (hv : ∀ j, v j ∈ S)
    (hinj : Function.Injective v) (σ τ : Equiv.Perm (Fin (n + 1))) (hne : σ ≠ τ)
    (f g : NaturalFiniteRegisterHilbert n)
    (hf : f ∈ registerFinitePlane n (fun j => naturalRegisterRing (v j)))
    (hg : g ∈ registerFinitePlane n (fun j => naturalRegisterRing (v j))) :
    inner ℂ (registerPermutation n σ f) (registerPermutation n τ g) = 0 := by
  have hex : ∃ j, σ j ≠ τ j := by
    by_contra hn
    apply hne
    apply Equiv.ext
    intro j
    by_contra hj
    exact hn ⟨j,hj⟩
  obtain ⟨i,hi⟩ := hex
  let k := τ.symm (σ i)
  have hk : τ k = σ i := τ.apply_symm_apply _
  have hik : i ≠ k := by
    intro he
    apply hi
    exact hk.symm.trans (congrArg τ he).symm
  rw [lp.inner_eq_tsum]
  calc
    _ = ∑' _x : RegisterNonemptyCoordinates Vertex n, (0 : ℂ) := by
      apply tsum_congr
      intro x
      simp only [registerPermutation_apply]
      by_cases hs : ∀ j, naturalRegisterCell (v j)
          (registerCoordinates n (registerPermutationEquiv Vertex n σ x) j)
      · have ht : ¬ ∀ j, naturalRegisterCell (v j)
            (registerCoordinates n (registerPermutationEquiv Vertex n τ x) j) := by
          intro ht
          have h1 := hs i
          have h2 := ht k
          rw [registerPermutationEquiv_coordinate] at h1 h2
          rw [hk] at h2
          exact naturalRegisterCell_disjoint (v i) (v k) _
            (hd (v i) (hv i) (v k) (hv k) (fun h => hik (hinj h))) ⟨h1,h2⟩
        rw [naturalFinitePlane_zero_outside n v g hg _ ht, inner_zero_right]
      · rw [naturalFinitePlane_zero_outside n v f hf _ hs, inner_zero_left]
    _ = 0 := tsum_zero

end
end SpectralGeometry.AmmannBeenker
