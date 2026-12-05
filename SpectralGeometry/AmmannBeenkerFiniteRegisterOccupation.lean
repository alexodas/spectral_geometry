module

public import SpectralGeometry.AmmannBeenkerFiniteRegisterPreparation

public section

/-!
# Coordinate realization and exact occupation of finite registers

The nested Cartesian coordinate type is canonically equivalent to
Fin (n+1) → α. A wave in the entire ordered computational span
vanishes on configurations outside the product of the selected cells.
-/

namespace SpectralGeometry.AmmannBeenker

noncomputable section

open scoped Classical BigOperators

universe u

@[expose] def registerCoordinates {α : Type u} :
    (n : ℕ) → RegisterNonemptyCoordinates α n → Fin (n + 1) → α
  | 0, x => fun _ => x
  | n + 1, x => Fin.cases x.1 (registerCoordinates n x.2)

@[expose] def registerCoordinatesOf {α : Type u} :
    (n : ℕ) → (Fin (n + 1) → α) → RegisterNonemptyCoordinates α n
  | 0, x => x 0
  | n + 1, x => (x 0, registerCoordinatesOf n (fun j => x j.succ))

theorem registerCoordinates_leftInverse {α : Type u} (n : ℕ)
    (x : RegisterNonemptyCoordinates α n) :
    registerCoordinatesOf n (registerCoordinates n x) = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (Fin.cases x.1 (registerCoordinates n x.2) 0,
      registerCoordinatesOf n (fun j => Fin.cases x.1 (registerCoordinates n x.2) j.succ)) = x
    simp only [Fin.cases_zero, Fin.cases_succ, ih]
    rfl

theorem registerCoordinates_rightInverse {α : Type u} (n : ℕ)
    (x : Fin (n + 1) → α) :
    registerCoordinates n (registerCoordinatesOf n x) = x := by
  induction n with
  | zero =>
    funext j
    have hj : j = 0 := by
      apply Fin.ext
      have hjlt := j.isLt
      change j.val = 0
      omega
    subst j
    rfl
  | succ n ih =>
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · rfl
    · change registerCoordinates n (registerCoordinatesOf n (fun l => x l.succ)) k = x k.succ
      rw [ih]

@[expose] def registerCoordinatesEquiv (α : Type u) (n : ℕ) :
    RegisterNonemptyCoordinates α n ≃ (Fin (n + 1) → α) where
  toFun := registerCoordinates n
  invFun := registerCoordinatesOf n
  left_inv := registerCoordinates_leftInverse n
  right_inv := registerCoordinates_rightInverse n

theorem registerNonemptyProduct_apply {α : Type u} (n : ℕ)
    (f : Fin (n + 1) → RegisterL2 α) (x : RegisterNonemptyCoordinates α n) :
    registerNonemptyProduct n f x = ∏ j, f j (registerCoordinates n x j) := by
  induction n with
  | zero =>
    change f 0 x = ∏ j : Fin 1, f j x
    simp
  | succ n ih =>
    change registerProduct (f 0) (registerNonemptyProduct n (fun j => f j.succ))
      (x.1,x.2) = _
    rw [registerProduct_apply, ih]
    symm
    rw [Fin.prod_univ_succ (fun j : Fin (n + 1 + 1) => f j (registerCoordinates (n + 1) x j))]
    rfl

theorem naturalFiniteBasis_zero_outside (n : ℕ) (v : Fin (n + 1) → Vertex)
    (b : Fin (n + 1) → Bool) (x : RegisterNonemptyCoordinates Vertex n)
    (hx : ¬ ∀ j, naturalRegisterCell (v j) (registerCoordinates n x j)) :
    registerFiniteBasis n (fun j => naturalRegisterRing (v j)) b x = 0 := by
  classical
  have he : ∃ j, ¬ naturalRegisterCell (v j) (registerCoordinates n x j) := by
    by_contra hn
    exact hx (fun j => by by_contra hj; exact hn ⟨j,hj⟩)
  obtain ⟨j,hj⟩ := he
  unfold registerFiniteBasis
  rw [registerNonemptyProduct_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ j)
    (naturalRegisterRing_zero_outside (v j) (registerCoordinates n x j) (b j) hj)

theorem naturalFinitePlane_zero_outside (n : ℕ) (v : Fin (n + 1) → Vertex)
    (f : NaturalFiniteRegisterHilbert n)
    (hf : f ∈ registerFinitePlane n (fun j => naturalRegisterRing (v j)))
    (x : RegisterNonemptyCoordinates Vertex n)
    (hx : ¬ ∀ j, naturalRegisterCell (v j) (registerCoordinates n x j)) :
    f x = 0 := by
  change f ∈ Submodule.span ℂ (Set.range (registerFiniteBasis n
    (fun j => naturalRegisterRing (v j)))) at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨b,rfl⟩ := hf
    exact naturalFiniteBasis_zero_outside n v b x hx
  | zero => simp
  | add a b ha hb ia ib => simp [lp.coeFn_add, Pi.add_apply, ia, ib]
  | smul c a ha ia => simp [lp.coeFn_smul, Pi.smul_apply, ia]

/-- Every nonzero configuration of every encoded state has exactly one
coordinate in each selected physical cell, provided the cells are
distinct and their complete recurrence neighborhoods are disjoint. -/
theorem naturalFinitePlane_occupation (n : ℕ) (S : Finset Vertex)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts,
        m + v.val ≠ k + w.val)
    (v : Fin (n + 1) → Vertex) (hv : ∀ j, v j ∈ S)
    (hinj : Function.Injective v)
    (f : NaturalFiniteRegisterHilbert n)
    (hf : f ∈ registerFinitePlane n (fun j => naturalRegisterRing (v j)))
    (x : RegisterNonemptyCoordinates Vertex n) (hx : f x ≠ 0) :
    ∀ j, ∃! k, naturalRegisterCell (v j) (registerCoordinates n x k) := by
  have hall : ∀ j, naturalRegisterCell (v j) (registerCoordinates n x j) := by
    by_contra hn
    exact hx (naturalFinitePlane_zero_outside n v f hf x hn)
  intro j
  refine ⟨j,hall j,?_⟩
  intro k hk
  by_contra hne
  have hvne : v j ≠ v k := fun he => hne (hinj he).symm
  exact naturalRegisterCell_disjoint (v j) (v k) (registerCoordinates n x k)
    (hd (v j) (hv j) (v k) (hv k) hvne) ⟨hk,hall k⟩

theorem naturalFiniteRegister_probability (n : ℕ) (v : Fin (n + 1) → Vertex)
    (b : Fin (n + 1) → Bool) (f : Fin (n + 1) → RegisterL2 Vertex) :
    ‖inner ℂ (registerFiniteBasis n (fun j => naturalRegisterRing (v j)) b)
      (registerNonemptyProduct n f)‖ ^ 2 =
      ∏ j, ‖inner ℂ (naturalRegisterRing (v j) (b j)) (f j)‖ ^ 2 := by
  unfold registerFiniteBasis
  rw [registerNonemptyProduct_inner]
  rw [norm_prod, Finset.prod_pow]

end
end SpectralGeometry.AmmannBeenker
