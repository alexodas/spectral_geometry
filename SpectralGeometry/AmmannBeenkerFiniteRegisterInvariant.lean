module

public import SpectralGeometry.AmmannBeenkerFiniteRegisterBasis

public section

/-!
# Reducing finite-register planes

The full-space recursively lifted Hamiltonian preserves the span of
all computational basis vectors, not only individual product states.
-/

namespace SpectralGeometry.AmmannBeenker

noncomputable section

open scoped Classical InnerProductSpace

universe u

-- The recursive coordinate type is a definitional alias at each successor.
-- Make that reduction available to the membership and rewriting tactics.
attribute [local reducible] RegisterNonemptyCoordinates

theorem registerProduct_zero_left {α β : Type*} (g : RegisterL2 β) :
    registerProduct (0 : RegisterL2 α) g = 0 := by
  apply lp.ext
  funext p
  rcases p with ⟨x,y⟩
  simp [registerProduct_apply]

theorem registerProduct_zero_right {α β : Type*} (f : RegisterL2 α) :
    registerProduct f (0 : RegisterL2 β) = 0 := by
  apply lp.ext
  funext p
  rcases p with ⟨x,y⟩
  simp [registerProduct_apply]

/-- Bilinearity extends a product-basis membership condition to the
entire pair of spans. -/
theorem registerProduct_mem_of_spans {α β ι κ : Type*}
    (a : ι → RegisterL2 α) (b : κ → RegisterL2 β)
    (K : Submodule ℂ (RegisterL2 (α × β)))
    (h : ∀ i j, registerProduct (a i) (b j) ∈ K)
    (f : RegisterL2 α) (g : RegisterL2 β)
    (hf : f ∈ Submodule.span ℂ (Set.range a))
    (hg : g ∈ Submodule.span ℂ (Set.range b)) :
    registerProduct f g ∈ K := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨i,rfl⟩ := hf
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨j,rfl⟩ := hg
      exact h i j
    | zero => rw [registerProduct_zero_right]; exact K.zero_mem
    | add x y hx hy ix iy =>
      rw [registerProduct_add_right]
      exact K.add_mem ix iy
    | smul c x hx ix =>
      rw [registerProduct_smul_right]
      exact K.smul_mem c ix
  | zero => rw [registerProduct_zero_left]; exact K.zero_mem
  | add x y hx hy ix iy =>
    rw [registerProduct_add_left]
    exact K.add_mem ix iy
  | smul c x hx ix =>
    rw [registerProduct_smul_left]
    exact K.smul_mem c ix

theorem registerFiniteBasis_mem {α : Type u} (n : ℕ)
    (e : Fin (n + 1) → Bool → RegisterL2 α) (b : Fin (n + 1) → Bool) :
    registerFiniteBasis n e b ∈ registerFinitePlane n e :=
  Submodule.subset_span ⟨b,rfl⟩

theorem registerFinitePlane_zero {α : Type u} (e : Fin 1 → Bool → RegisterL2 α) :
    registerFinitePlane 0 e = Submodule.span ℂ (Set.range (e 0)) := by
  have hr : Set.range (registerFiniteBasis 0 e) = Set.range (e 0) := by
    ext x
    constructor
    · rintro ⟨b,hb⟩
      exact ⟨b 0,hb⟩
    · rintro ⟨b,hb⟩
      exact ⟨fun _ => b,hb⟩
  unfold registerFinitePlane
  rw [hr] <;> rfl

theorem registerFinitePlane_succ_product_mem {α : Type u} (n : ℕ)
    (e : Fin (n + 1 + 1) → Bool → RegisterL2 α)
    (f : RegisterL2 α) (g : RegisterL2 (RegisterNonemptyCoordinates α n))
    (hf : f ∈ Submodule.span ℂ (Set.range (e 0)))
    (hg : g ∈ registerFinitePlane n (fun j => e j.succ)) :
    registerProduct f g ∈ registerFinitePlane (n + 1) e := by
  apply registerProduct_mem_of_spans (e 0) (registerFiniteBasis n (fun j => e j.succ))
    (registerFinitePlane (n + 1) e) _ f g hf hg
  intro i b
  have hm := registerFiniteBasis_mem (n + 1) e (Fin.cases i b)
  change registerProduct (e 0 (Fin.cases i b 0))
    (registerNonemptyProduct n (fun j => e j.succ (Fin.cases i b j.succ))) ∈
      registerFinitePlane (n + 1) e at hm
  simpa only [Fin.cases_zero, Fin.cases_succ, registerFiniteBasis] using hm

theorem registerFinitePlane_product_mem {α : Type u} (n : ℕ)
    (e : Fin (n + 1) → Bool → RegisterL2 α)
    (f : Fin (n + 1) → RegisterL2 α)
    (hf : ∀ j, f j ∈ Submodule.span ℂ (Set.range (e j))) :
    registerNonemptyProduct n f ∈ registerFinitePlane n e := by
  induction n with
  | zero =>
    rw [registerFinitePlane_zero]
    exact hf 0
  | succ n ih =>
    exact registerFinitePlane_succ_product_mem n e (f 0)
      (registerNonemptyProduct n (fun j => f j.succ)) (hf 0)
      (ih (fun j => e j.succ) (fun j => f j.succ) (fun j => hf j.succ))

theorem registerMixedHamiltonian_product {α β : Type*}
    (h : RegisterL2 α →L[ℂ] RegisterL2 α)
    (k : RegisterL2 β →L[ℂ] RegisterL2 β)
    (a : RegisterL2 α) (b : RegisterL2 β) :
    (registerLeft (β := β) h + registerRight (α := α) k :
      RegisterL2 (α × β) →L[ℂ] RegisterL2 (α × β)) (registerProduct a b) =
      registerProduct (h a) b + registerProduct a (k b) := by
  rw [ContinuousLinearMap.add_apply, registerLeft_product, registerRight_product]

theorem registerFinitePlane_invariant {α : Type u}
    (h : RegisterL2 α →L[ℂ] RegisterL2 α) (n : ℕ)
    (e : Fin (n + 1) → Bool → RegisterL2 α)
    (he : ∀ j b, h (e j b) ∈ Submodule.span ℂ (Set.range (e j)))
    (f : RegisterL2 (RegisterNonemptyCoordinates α n))
    (hf : f ∈ registerFinitePlane n e) :
    registerNonemptyHamiltonian h n f ∈ registerFinitePlane n e := by
  induction n with
  | zero =>
    rw [registerFinitePlane_zero] at hf ⊢
    change h f ∈ Submodule.span ℂ (Set.range (e 0))
    have hle : Submodule.span ℂ (Set.range (e 0)) ≤
        (Submodule.span ℂ (Set.range (e 0))).comap h.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨b,rfl⟩
      exact he 0 b
    exact hle hf
  | succ n ih =>
    have hle : registerFinitePlane (n + 1) e ≤
        (registerFinitePlane (n + 1) e).comap
          (registerNonemptyHamiltonian h (n + 1)).toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨b,rfl⟩
      let g := registerFiniteBasis n (fun j => e j.succ) (fun j => b j.succ)
      have hg : g ∈ registerFinitePlane n (fun j => e j.succ) :=
        registerFiniteBasis_mem n _ _
      have hkg := ih (fun j => e j.succ) (fun j k => he j.succ k) g hg
      have hh := he 0 (b 0)
      have hm : e 0 (b 0) ∈ Submodule.span ℂ (Set.range (e 0)) :=
        Submodule.subset_span ⟨b 0,rfl⟩
      have h1 := registerFinitePlane_succ_product_mem n e (h (e 0 (b 0))) g hh hg
      have h2 := registerFinitePlane_succ_product_mem n e (e 0 (b 0))
        (registerNonemptyHamiltonian h n g) hm hkg
      have heq := registerMixedHamiltonian_product h (registerNonemptyHamiltonian h n) (e 0 (b 0)) g
      have ht := (registerFinitePlane (n + 1) e).add_mem h1 h2
      change (registerLeft (β := RegisterNonemptyCoordinates α n) h +
        registerRight (α := α) (registerNonemptyHamiltonian h n))
        (registerProduct (e 0 (b 0)) g) ∈ registerFinitePlane (n + 1) e
      rw [heq]
      exact ht
    exact hle hf

theorem registerFinitePlane_closed {α : Type u} (n : ℕ)
    (e : Fin (n + 1) → Bool → RegisterL2 α) :
    IsClosed (registerFinitePlane n e : Set (RegisterL2 (RegisterNonemptyCoordinates α n))) := by
  unfold registerFinitePlane
  letI : FiniteDimensional ℂ (Submodule.span ℂ (Set.range (registerFiniteBasis n e))) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  exact Submodule.closed_of_finiteDimensional _

theorem registerFinitePlane_orthogonal_invariant {α : Type u}
    (h : RegisterL2 α →L[ℂ] RegisterL2 α) (hh : IsSelfAdjoint h) (n : ℕ)
    (e : Fin (n + 1) → Bool → RegisterL2 α)
    (he : ∀ j b, h (e j b) ∈ Submodule.span ℂ (Set.range (e j)))
    (f : RegisterL2 (RegisterNonemptyCoordinates α n))
    (hf : f ∈ (registerFinitePlane n e)ᗮ) :
    registerNonemptyHamiltonian h n f ∈ (registerFinitePlane n e)ᗮ := by
  exact registerInvariant_orthogonal _ (fun x y =>
    (registerNonemptyHamiltonian_selfAdjoint h hh n).isSymmetric x y) _
    (registerFinitePlane_invariant h n e he) f hf

theorem naturalFiniteRegisterPlane_invariant (n : ℕ)
    (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ m ∈ centralRecurrenceLifts, Admitted (m + v.val) ↔ Admitted m)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts,
        m + v.val ≠ k + w.val)
    (v : Fin (n + 1) → Vertex) (hv : ∀ j, v j ∈ S)
    (δ η : Vertex → ℝ)
    (f : RegisterL2 (RegisterNonemptyCoordinates Vertex n))
    (hf : f ∈ registerFinitePlane n (fun j => naturalRegisterRing (v j))) :
    registerNonemptyHamiltonian (naturalComplexFamilyHamiltonian S δ η) n f ∈
      registerFinitePlane n (fun j => naturalRegisterRing (v j)) := by
  apply registerFinitePlane_invariant _ n _ _ f hf
  intro j b
  obtain ⟨a,c,ha⟩ := naturalRegisterRing_action S hp hd δ η (v j) (hv j) b
  rw [ha]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ a (Submodule.subset_span ⟨false,rfl⟩))
    (Submodule.smul_mem _ c (Submodule.subset_span ⟨true,rfl⟩))

end
end SpectralGeometry.AmmannBeenker
