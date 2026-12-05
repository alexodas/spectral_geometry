module

public import SpectralGeometry.AmmannBeenkerFiniteRegisterExchange

public section

/-!
# Full-space compatibility of particle permutations with the Hamiltonian

The product derivative identifies the generator on permuted product
waves. Coordinate delta products span a dense subspace, and the
canonical lp single-vector expansion extends the identity to every
full-space wave. The normalized exchange sums then intertwine the
actual Hamiltonian without any spectral gap assumption.
-/

namespace SpectralGeometry.AmmannBeenker

noncomputable section

open scoped Classical BigOperators InnerProductSpace

universe u

theorem registerPermutation_Hamiltonian_product {α : Type u}
    (h : RegisterL2 α →L[ℂ] RegisterL2 α) (n : ℕ)
    (σ : Equiv.Perm (Fin (n + 1))) (f : Fin (n + 1) → RegisterL2 α) :
    registerPermutation n σ (registerNonemptyHamiltonian h n (registerNonemptyProduct n f)) =
      registerNonemptyHamiltonian h n (registerPermutation n σ (registerNonemptyProduct n f)) := by
  let F : ℝ → RegisterL2 (RegisterNonemptyCoordinates α n) :=
    fun t => registerNonemptyProduct n (fun j => registerPropagator h t (f j))
  let G : ℝ → RegisterL2 (RegisterNonemptyCoordinates α n) :=
    fun t => registerNonemptyProduct n (fun j => registerPropagator h t (f (σ.symm j)))
  have hF : HasDerivAt F ((-Complex.I) • registerNonemptyHamiltonian h n (F 0)) 0 :=
    registerNonemptyProduct_solvesAt h n _ 0 (fun j => registerPropagator_deriv h (f j) 0)
  have hG : HasDerivAt G ((-Complex.I) • registerNonemptyHamiltonian h n (G 0)) 0 :=
    registerNonemptyProduct_solvesAt h n _ 0
      (fun j => registerPropagator_deriv h (f (σ.symm j)) 0)
  have he : (fun t => registerPermutation n σ (F t)) = G := by
    funext t
    exact registerPermutation_product n σ _
  let L := (registerPermutation (α := α) n σ).restrictScalars ℝ
  have hd := L.hasFDerivAt.comp_hasDerivAt 0 hF
  change HasDerivAt (fun t => registerPermutation n σ (F t))
    (registerPermutation n σ ((-Complex.I) • registerNonemptyHamiltonian h n (F 0))) 0 at hd
  rw [he, map_smul] at hd
  have hzero : F 0 = registerNonemptyProduct n f := by
    dsimp only [F]
    simp only [registerPropagator_zero]
  have hrel : G 0 = registerPermutation n σ (F 0) :=
    (congrFun he 0).symm
  have hv := hd.unique hG
  rw [hrel, hzero] at hv
  have hh := congrArg (fun x : RegisterL2 (RegisterNonemptyCoordinates α n) =>
    Complex.I • x) hv
  simpa [smul_smul, Complex.I_mul_I] using hh

theorem registerNonemptyProduct_delta {α : Type u} (n : ℕ)
    (x : RegisterNonemptyCoordinates α n) :
    registerNonemptyProduct n (fun j =>
      (lp.single 2 (registerCoordinates n x j) (1 : ℂ) : RegisterL2 α)) =
      (lp.single 2 x (1 : ℂ) : RegisterL2 (RegisterNonemptyCoordinates α n)) := by
  classical
  apply lp.ext
  funext y
  rw [registerNonemptyProduct_apply]
  by_cases he : y = x
  · subst y
    simp only [lp.single_apply_self, Finset.prod_const_one]
  · have hj : ∃ j, registerCoordinates n y j ≠ registerCoordinates n x j := by
      by_contra hn
      apply he
      apply (registerCoordinatesEquiv α n).injective
      funext j
      change registerCoordinates n y j = registerCoordinates n x j
      by_contra hne
      exact hn ⟨j,hne⟩
    obtain ⟨j,hj⟩ := hj
    have hz : (lp.single 2 x (1 : ℂ) : RegisterL2 (RegisterNonemptyCoordinates α n)) y = 0 :=
      lp.single_apply_ne (E := fun _ : RegisterNonemptyCoordinates α n => ℂ) 2 x 1 he
    have hjz : (lp.single 2 (registerCoordinates n x j) (1 : ℂ) : RegisterL2 α)
        (registerCoordinates n y j) = 0 :=
      lp.single_apply_ne (E := fun _ : α => ℂ) 2 _ 1 hj
    exact (Finset.prod_eq_zero (Finset.mem_univ j) hjz).trans hz.symm

theorem registerPermutation_Hamiltonian {α : Type u}
    (h : RegisterL2 α →L[ℂ] RegisterL2 α) (n : ℕ)
    (σ : Equiv.Perm (Fin (n + 1))) (f : RegisterL2 (RegisterNonemptyCoordinates α n)) :
    registerPermutation n σ (registerNonemptyHamiltonian h n f) =
      registerNonemptyHamiltonian h n (registerPermutation n σ f) := by
  classical
  let A := (registerPermutation (α := α) n σ).comp (registerNonemptyHamiltonian h n)
  let B := (registerNonemptyHamiltonian h n).comp (registerPermutation (α := α) n σ)
  have hone (x : RegisterNonemptyCoordinates α n) :
      A (lp.single 2 x (1 : ℂ)) = B (lp.single 2 x (1 : ℂ)) := by
    rw [← registerNonemptyProduct_delta n x]
    exact registerPermutation_Hamiltonian_product h n σ _
  have hall (x : RegisterNonemptyCoordinates α n) :
      A (lp.single 2 x (f x)) = B (lp.single 2 x (f x)) := by
    have he : lp.single 2 x (f x) =
        (f x) • (lp.single 2 x (1 : ℂ) : RegisterL2 (RegisterNonemptyCoordinates α n)) := by
      rw [← lp.single_smul]
      simp
    rw [he, map_smul, map_smul, hone]
  have hs := lp.hasSum_single (p := (2 : ENNReal)) (by norm_num) f
  change A f = B f
  calc
    A f = A (∑' x, lp.single 2 x (f x)) := congrArg A hs.tsum_eq.symm
    _ = ∑' x, A (lp.single 2 x (f x)) := A.map_tsum hs.summable
    _ = ∑' x, B (lp.single 2 x (f x)) := tsum_congr hall
    _ = B (∑' x, lp.single 2 x (f x)) := (B.map_tsum hs.summable).symm
    _ = B f := congrArg B hs.tsum_eq

theorem registerFiniteExchange_intertwines (fermionic : Bool) (n : ℕ)
    (h : RegisterL2 Vertex →L[ℂ] RegisterL2 Vertex) (f : NaturalFiniteRegisterHilbert n) :
    registerNonemptyHamiltonian h n (registerFiniteExchange fermionic n f) =
      registerFiniteExchange fermionic n (registerNonemptyHamiltonian h n f) := by
  rw [registerFiniteExchange_apply, registerFiniteExchange_apply]
  simp only [map_smul, map_sum, registerPermutation_Hamiltonian]

theorem naturalFiniteExchangePlane_map (fermionic : Bool) (n : ℕ)
    (v : Fin (n + 1) → Vertex) :
    (registerFinitePlane n (fun j => naturalRegisterRing (v j))).map
      (registerFiniteExchange fermionic n).toLinearMap = naturalFiniteExchangePlane fermionic n v := by
  unfold registerFinitePlane naturalFiniteExchangePlane
  rw [Submodule.map_span]
  congr 1
  ext f
  constructor
  · rintro ⟨_,⟨b,rfl⟩,rfl⟩
    exact ⟨b,rfl⟩
  · rintro ⟨b,rfl⟩
    exact ⟨registerFiniteBasis n (fun j => naturalRegisterRing (v j)) b,⟨b,rfl⟩,rfl⟩

theorem naturalFiniteExchangePlane_invariant (fermionic : Bool) (n : ℕ)
    (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ m ∈ centralRecurrenceLifts, Admitted (m + v.val) ↔ Admitted m)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts,
        m + v.val ≠ k + w.val)
    (v : Fin (n + 1) → Vertex) (hv : ∀ j, v j ∈ S)
    (δ η : Vertex → ℝ) (f : NaturalFiniteRegisterHilbert n)
    (hf : f ∈ naturalFiniteExchangePlane fermionic n v) :
    registerNonemptyHamiltonian (naturalComplexFamilyHamiltonian S δ η) n f ∈
      naturalFiniteExchangePlane fermionic n v := by
  rw [← naturalFiniteExchangePlane_map] at hf ⊢
  obtain ⟨g,hg,rfl⟩ := hf
  refine ⟨registerNonemptyHamiltonian (naturalComplexFamilyHamiltonian S δ η) n g,
    naturalFiniteRegisterPlane_invariant n S hp hd v hv δ η g hg,?_⟩
  exact (registerFiniteExchange_intertwines fermionic n _ g).symm

theorem naturalFiniteExchangePlane_closed (fermionic : Bool) (n : ℕ)
    (v : Fin (n + 1) → Vertex) :
    IsClosed (naturalFiniteExchangePlane fermionic n v : Set (NaturalFiniteRegisterHilbert n)) := by
  unfold naturalFiniteExchangePlane
  letI : FiniteDimensional ℂ (Submodule.span ℂ (Set.range (naturalFiniteExchangeBasis fermionic n v))) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  exact Submodule.closed_of_finiteDimensional _

theorem naturalFiniteExchangePlane_orthogonal_invariant (fermionic : Bool) (n : ℕ)
    (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ m ∈ centralRecurrenceLifts, Admitted (m + v.val) ↔ Admitted m)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts,
        m + v.val ≠ k + w.val)
    (v : Fin (n + 1) → Vertex) (hv : ∀ j, v j ∈ S)
    (δ η : Vertex → ℝ) (f : NaturalFiniteRegisterHilbert n)
    (hf : f ∈ (naturalFiniteExchangePlane fermionic n v)ᗮ) :
    registerNonemptyHamiltonian (naturalComplexFamilyHamiltonian S δ η) n f ∈
      (naturalFiniteExchangePlane fermionic n v)ᗮ := by
  exact registerInvariant_orthogonal _ (fun x y =>
    (registerNonemptyHamiltonian_selfAdjoint _ (naturalComplexFamilyHamiltonian_selfAdjoint S δ η) n).isSymmetric x y)
    _ (naturalFiniteExchangePlane_invariant fermionic n S hp hd v hv δ η) f hf

end
end SpectralGeometry.AmmannBeenker
