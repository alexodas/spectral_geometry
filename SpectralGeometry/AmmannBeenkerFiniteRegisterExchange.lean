module

public import SpectralGeometry.AmmannBeenkerFiniteRegisterPermutations
public import Mathlib.Algebra.Ring.Int.Units

public section

/-!
# Normalized finite-particle exchange encodings

The trivial and sign characters give bosonic and fermionic maps on
the full coordinate space. Their restrictions to the ordered plane
preserve inner products because distinct permutation images are orthogonal.
-/

namespace SpectralGeometry.AmmannBeenker

noncomputable section

open scoped Classical BigOperators InnerProductSpace

@[expose] def registerFiniteCharacter (fermionic : Bool) (n : ℕ)
    (σ : Equiv.Perm (Fin (n + 1))) : ℂ :=
  if fermionic then ((Equiv.Perm.sign σ : ℤˣ) : ℤ) else 1

theorem registerFiniteCharacter_cases (fermionic : Bool) (n : ℕ)
    (σ : Equiv.Perm (Fin (n + 1))) :
    registerFiniteCharacter fermionic n σ = 1 ∨
      registerFiniteCharacter fermionic n σ = -1 := by
  cases fermionic
  · left
    rfl
  · rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · left
      simp [registerFiniteCharacter,h]
    · right
      simp [registerFiniteCharacter,h]

theorem registerFiniteCharacter_mul (fermionic : Bool) (n : ℕ)
    (σ τ : Equiv.Perm (Fin (n + 1))) :
    registerFiniteCharacter fermionic n (σ * τ) =
      registerFiniteCharacter fermionic n σ * registerFiniteCharacter fermionic n τ := by
  cases fermionic
  · simp [registerFiniteCharacter]
  · simp [registerFiniteCharacter, Equiv.Perm.sign_mul]

theorem registerFiniteCharacter_conj_mul (fermionic : Bool) (n : ℕ)
    (σ : Equiv.Perm (Fin (n + 1))) :
    star (registerFiniteCharacter fermionic n σ) *
      registerFiniteCharacter fermionic n σ = 1 := by
  rcases registerFiniteCharacter_cases fermionic n σ with h | h <;> simp [h]

@[expose] def registerFiniteExchangeScale (n : ℕ) : ℝ :=
  1 / Real.sqrt (Fintype.card (Equiv.Perm (Fin (n + 1))) : ℝ)

theorem registerFiniteExchangeScale_sq (n : ℕ) :
    registerFiniteExchangeScale n ^ 2 *
      (Fintype.card (Equiv.Perm (Fin (n + 1))) : ℝ) = 1 := by
  have hc : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin (n + 1))) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  unfold registerFiniteExchangeScale
  rw [div_pow, Real.sq_sqrt (le_of_lt hc), one_pow, div_mul_cancel₀ _ (ne_of_gt hc)]

@[expose] def registerFiniteExchange (fermionic : Bool) (n : ℕ) :
    NaturalFiniteRegisterHilbert n →L[ℂ] NaturalFiniteRegisterHilbert n :=
  (registerFiniteExchangeScale n : ℂ) •
    ∑ σ : Equiv.Perm (Fin (n + 1)),
      registerFiniteCharacter fermionic n σ • registerPermutation n σ

theorem registerFiniteExchange_apply (fermionic : Bool) (n : ℕ)
    (f : NaturalFiniteRegisterHilbert n) :
    registerFiniteExchange fermionic n f =
      (registerFiniteExchangeScale n : ℂ) •
        ∑ σ : Equiv.Perm (Fin (n + 1)),
          registerFiniteCharacter fermionic n σ • registerPermutation n σ f := by
  simp [registerFiniteExchange, ContinuousLinearMap.sum_apply]

theorem registerFiniteExchange_eigen (fermionic : Bool) (n : ℕ)
    (τ : Equiv.Perm (Fin (n + 1))) (f : NaturalFiniteRegisterHilbert n) :
    registerPermutation n τ (registerFiniteExchange fermionic n f) =
      registerFiniteCharacter fermionic n τ • registerFiniteExchange fermionic n f := by
  rw [registerFiniteExchange_apply]
  simp only [map_smul, map_sum, registerPermutation_mul]
  rw [smul_comm (registerFiniteCharacter fermionic n τ) (registerFiniteExchangeScale n : ℂ)]
  congr 1
  rw [Finset.smul_sum]
  apply Fintype.sum_equiv (Equiv.mulLeft τ)
  intro σ
  change registerFiniteCharacter fermionic n σ • registerPermutation n (τ * σ) f =
    registerFiniteCharacter fermionic n τ •
      (registerFiniteCharacter fermionic n (τ * σ) • registerPermutation n (τ * σ) f)
  rw [registerFiniteCharacter_mul, smul_smul]
  rcases registerFiniteCharacter_cases fermionic n τ with h | h <;> rw [h] <;> simp

theorem naturalFiniteExchange_inner (fermionic : Bool) (n : ℕ) (S : Finset Vertex)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts,
        m + v.val ≠ k + w.val)
    (v : Fin (n + 1) → Vertex) (hv : ∀ j, v j ∈ S)
    (hinj : Function.Injective v) (f g : NaturalFiniteRegisterHilbert n)
    (hf : f ∈ registerFinitePlane n (fun j => naturalRegisterRing (v j)))
    (hg : g ∈ registerFinitePlane n (fun j => naturalRegisterRing (v j))) :
    inner ℂ (registerFiniteExchange fermionic n f) (registerFiniteExchange fermionic n g) =
      inner ℂ f g := by
  let c := registerFiniteCharacter fermionic n
  let F := fun σ => c σ • registerPermutation n σ f
  let G := fun σ => c σ • registerPermutation n σ g
  have hdiag (σ : Equiv.Perm (Fin (n + 1))) : inner ℂ (F σ) (G σ) = inner ℂ f g := by
    dsimp [F,G]
    rw [inner_smul_left, inner_smul_right, registerPermutation_inner]
    rw [← mul_assoc]
    change (star (registerFiniteCharacter fermionic n σ) *
      registerFiniteCharacter fermionic n σ) * inner ℂ f g = inner ℂ f g
    rw [registerFiniteCharacter_conj_mul, one_mul]
  have hoff (σ τ : Equiv.Perm (Fin (n + 1))) (hne : σ ≠ τ) :
      inner ℂ (F σ) (G τ) = 0 := by
    dsimp [F,G]
    rw [inner_smul_left, inner_smul_right,
      naturalFinitePermutation_cross_inner n S hd v hv hinj σ τ hne f g hf hg]
    simp
  have hsum : inner ℂ (∑ σ, F σ) (∑ σ, G σ) =
      (Fintype.card (Equiv.Perm (Fin (n + 1))) : ℂ) * inner ℂ f g := by
    rw [sum_inner]
    calc
      _ = ∑ σ : Equiv.Perm (Fin (n + 1)), inner ℂ f g := by
        apply Finset.sum_congr rfl
        intro σ _
        rw [inner_sum, Finset.sum_eq_single σ]
        · exact hdiag σ
        · intro τ _ hne
          exact hoff σ τ (Ne.symm hne)
        · simp
      _ = _ := by simp
  rw [registerFiniteExchange_apply, registerFiniteExchange_apply]
  change inner ℂ ((registerFiniteExchangeScale n : ℂ) • ∑ σ, F σ)
    ((registerFiniteExchangeScale n : ℂ) • ∑ σ, G σ) = _
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, hsum]
  have hs : (registerFiniteExchangeScale n : ℂ) ^ 2 *
      (Fintype.card (Equiv.Perm (Fin (n + 1))) : ℂ) = 1 := by
    exact_mod_cast registerFiniteExchangeScale_sq n
  calc
    _ = ((registerFiniteExchangeScale n : ℂ) ^ 2 *
      (Fintype.card (Equiv.Perm (Fin (n + 1))) : ℂ)) * inner ℂ f g := by ring
    _ = _ := by rw [hs,one_mul]

@[expose] def naturalFiniteExchangeBasis (fermionic : Bool) (n : ℕ)
    (v : Fin (n + 1) → Vertex) (b : Fin (n + 1) → Bool) : NaturalFiniteRegisterHilbert n :=
  registerFiniteExchange fermionic n (registerFiniteBasis n (fun j => naturalRegisterRing (v j)) b)

@[expose] def naturalFiniteExchangePlane (fermionic : Bool) (n : ℕ)
    (v : Fin (n + 1) → Vertex) : Submodule ℂ (NaturalFiniteRegisterHilbert n) :=
  Submodule.span ℂ (Set.range (naturalFiniteExchangeBasis fermionic n v))

theorem naturalFiniteExchangeBasis_orthonormal (fermionic : Bool) (n : ℕ) (S : Finset Vertex)
    (hp : ∀ w ∈ S, ∀ m ∈ centralRecurrenceLifts, Admitted (m + w.val) ↔ Admitted m)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts,
        m + v.val ≠ k + w.val)
    (v : Fin (n + 1) → Vertex) (hv : ∀ j, v j ∈ S)
    (hinj : Function.Injective v) :
    Orthonormal ℂ (naturalFiniteExchangeBasis fermionic n v) := by
  rw [orthonormal_iff_ite]
  intro b d
  unfold naturalFiniteExchangeBasis
  rw [naturalFiniteExchange_inner fermionic n S hd v hv hinj _ _
    (registerFiniteBasis_mem n _ b) (registerFiniteBasis_mem n _ d)]
  exact orthonormal_iff_ite.mp (naturalFiniteRegisterBasis_orthonormal n v
    (fun j => hp (v j) (hv j))) b d

theorem naturalFiniteExchangePlane_dimension (fermionic : Bool) (n : ℕ) (S : Finset Vertex)
    (hp : ∀ w ∈ S, ∀ m ∈ centralRecurrenceLifts, Admitted (m + w.val) ↔ Admitted m)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts,
        m + v.val ≠ k + w.val)
    (v : Fin (n + 1) → Vertex) (hv : ∀ j, v j ∈ S)
    (hinj : Function.Injective v) :
    Module.finrank ℂ (naturalFiniteExchangePlane fermionic n v) = 2 ^ (n + 1) := by
  unfold naturalFiniteExchangePlane
  rw [finrank_span_eq_card
    (naturalFiniteExchangeBasis_orthonormal fermionic n S hp hd v hv hinj).linearIndependent]
  simp

end
end SpectralGeometry.AmmannBeenker
