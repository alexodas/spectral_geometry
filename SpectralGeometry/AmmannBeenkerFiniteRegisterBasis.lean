module

public import SpectralGeometry.AmmannBeenkerFiniteRegisterInduction
public import Mathlib.Algebra.BigOperators.Fin

public section

/-!
# Finite register tensor basis

The physical product waves have exact factorized inner products.
Local orthonormal pairs therefore yield an orthonormal basis of
the encoded span with one vector for each bit string.
-/

namespace SpectralGeometry.AmmannBeenker

noncomputable section

open scoped Classical BigOperators

universe u

theorem registerNonemptyProduct_inner {α : Type u} (n : ℕ)
    (f g : Fin (n + 1) → RegisterL2 α) :
    inner ℂ (registerNonemptyProduct n f) (registerNonemptyProduct n g) =
      ∏ j, inner ℂ (f j) (g j) := by
  induction n with
  | zero =>
    change inner ℂ (f 0) (g 0) = ∏ j : Fin 1, inner ℂ (f j) (g j)
    simp
  | succ n ih =>
    change inner ℂ (registerProduct (f 0) (registerNonemptyProduct n (fun j => f j.succ)))
      (registerProduct (g 0) (registerNonemptyProduct n (fun j => g j.succ))) = _
    rw [registerProduct_inner, ih]
    exact (Fin.prod_univ_succ (fun j : Fin (n + 1 + 1) => inner ℂ (f j) (g j))).symm

theorem registerNonemptyProduct_phase {α : Type u} (n : ℕ)
    (z : Fin (n + 1) → ℂ) (f : Fin (n + 1) → RegisterL2 α) :
    registerNonemptyProduct n (fun j => z j • f j) =
      (∏ j, z j) • registerNonemptyProduct n f := by
  induction n with
  | zero =>
    change z 0 • f 0 = (∏ j : Fin 1, z j) • f 0
    simp
  | succ n ih =>
    change registerProduct (z 0 • f 0)
      (registerNonemptyProduct n (fun j => z j.succ • f j.succ)) =
      (∏ j, z j) • registerProduct (f 0) (registerNonemptyProduct n (fun j => f j.succ))
    rw [ih, registerProduct_phase]
    exact congrArg (fun w : ℂ => w • registerProduct (f 0)
      (registerNonemptyProduct n (fun j => f j.succ))) (Fin.prod_univ_succ z).symm

@[expose] def registerFiniteBasis {α : Type u} (n : ℕ)
    (e : Fin (n + 1) → Bool → RegisterL2 α) (b : Fin (n + 1) → Bool) :
    RegisterL2 (RegisterNonemptyCoordinates α n) :=
  registerNonemptyProduct n (fun j => e j (b j))

theorem registerFiniteBasis_orthonormal {α : Type u} (n : ℕ)
    (e : Fin (n + 1) → Bool → RegisterL2 α)
    (he : ∀ j, Orthonormal ℂ (e j)) :
    Orthonormal ℂ (registerFiniteBasis n e) := by
  rw [orthonormal_iff_ite]
  intro b c
  unfold registerFiniteBasis
  rw [registerNonemptyProduct_inner]
  have hi : ∀ j k l, inner ℂ (e j k) (e j l) = if k = l then 1 else 0 :=
    fun j => orthonormal_iff_ite.mp (he j)
  by_cases h : b = c
  · subst c
    rw [if_pos rfl]
    calc
      _ = ∏ j : Fin (n + 1), (1 : ℂ) := by
        apply Finset.prod_congr rfl
        intro j _
        exact (hi j (b j) (b j)).trans (if_pos rfl)
      _ = 1 := Finset.prod_const_one
  · have hex : ∃ j, b j ≠ c j := by
      by_contra hn
      push_neg at hn
      exact h (funext hn)
    obtain ⟨j,hj⟩ := hex
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hi, if_neg hj])

@[expose] def registerFinitePlane {α : Type u} (n : ℕ)
    (e : Fin (n + 1) → Bool → RegisterL2 α) :
    Submodule ℂ (RegisterL2 (RegisterNonemptyCoordinates α n)) :=
  Submodule.span ℂ (Set.range (registerFiniteBasis n e))

theorem registerFinitePlane_dimension {α : Type u} (n : ℕ)
    (e : Fin (n + 1) → Bool → RegisterL2 α)
    (he : ∀ j, Orthonormal ℂ (e j)) :
    Module.finrank ℂ (registerFinitePlane n e) = 2 ^ (n + 1) := by
  unfold registerFinitePlane
  rw [finrank_span_eq_card (registerFiniteBasis_orthonormal n e he).linearIndependent]
  simp

theorem naturalFiniteRegisterBasis_orthonormal (n : ℕ)
    (v : Fin (n + 1) → Vertex)
    (hv : ∀ j, ∀ m ∈ centralRecurrenceLifts, Admitted (m + (v j).val) ↔ Admitted m) :
    Orthonormal ℂ (registerFiniteBasis n (fun j => naturalRegisterRing (v j))) :=
  registerFiniteBasis_orthonormal n _ (fun j => naturalRegisterRing_orthonormal (v j) (hv j))

theorem naturalFiniteRegisterPlane_dimension (n : ℕ)
    (v : Fin (n + 1) → Vertex)
    (hv : ∀ j, ∀ m ∈ centralRecurrenceLifts, Admitted (m + (v j).val) ↔ Admitted m) :
    Module.finrank ℂ (registerFinitePlane n (fun j => naturalRegisterRing (v j))) =
      2 ^ (n + 1) :=
  registerFinitePlane_dimension n _ (fun j => naturalRegisterRing_orthonormal (v j) (hv j))

end
end SpectralGeometry.AmmannBeenker
