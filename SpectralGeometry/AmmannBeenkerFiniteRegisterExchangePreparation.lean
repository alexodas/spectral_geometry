module

public import SpectralGeometry.AmmannBeenkerFiniteRegisterIntertwining

public section

/-!
# Exact exchange-encoded finite-register evolution and occupation

The full bounded exponential intertwines the exchange maps, by its
convergent power series. The same three controls prepare both exchange
encodings, with exactly one excitation per physical cell.
-/

namespace SpectralGeometry.AmmannBeenker

noncomputable section

open scoped Classical BigOperators InnerProductSpace

theorem registerFiniteExchange_propagator (fermionic : Bool) (n : ℕ)
    (h : RegisterL2 Vertex →L[ℂ] RegisterL2 Vertex)
    (f : NaturalFiniteRegisterHilbert n) (t : ℝ) :
    registerPropagator (registerNonemptyHamiltonian h n) t
      (registerFiniteExchange fermionic n f) =
    registerFiniteExchange fermionic n (registerPropagator (registerNonemptyHamiltonian h n) t f) := by
  let J := registerFiniteExchange fermionic n
  let G := t • registerGenerator (registerNonemptyHamiltonian h n)
  have hG (x : NaturalFiniteRegisterHilbert n) : G (J x) = J (G x) := by
    change (t : ℂ) • ((-Complex.I) • registerNonemptyHamiltonian h n (J x)) =
      J ((t : ℂ) • ((-Complex.I) • registerNonemptyHamiltonian h n x))
    rw [map_smul, map_smul, registerFiniteExchange_intertwines]
  have hp (k : ℕ) : (G ^ k) (J f) = J ((G ^ k) f) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ']
      change G ((G ^ k) (J f)) = J (G ((G ^ k) f))
      rw [ih, hG]
  let L := ContinuousLinearMap.apply ℂ (NaturalFiniteRegisterHilbert n) f
  let M := ContinuousLinearMap.apply ℂ (NaturalFiniteRegisterHilbert n) (J f)
  have hs := NormedSpace.expSeries_summable' (𝕂 := ℂ) G
  change NormedSpace.exp G (J f) = J (NormedSpace.exp G f)
  rw [NormedSpace.exp_eq_tsum ℂ]
  change M (∑' k : ℕ, ((Nat.factorial k : ℂ)⁻¹) • G ^ k) =
    J (L (∑' k : ℕ, ((Nat.factorial k : ℂ)⁻¹) • G ^ k))
  rw [M.map_tsum hs, L.map_tsum hs, J.map_tsum (L.summable hs)]
  apply tsum_congr
  intro k
  change ((Nat.factorial k : ℂ)⁻¹) • (G ^ k) (J f) =
    J (((Nat.factorial k : ℂ)⁻¹) • (G ^ k) f)
  rw [hp, map_smul]

theorem naturalFiniteRegisterProtocol_exchange (fermionic : Bool) (n : ℕ)
    (S : Finset Vertex) (p θ q : Vertex → ℝ)
    (f : NaturalFiniteRegisterHilbert n) (t : ℝ) :
    naturalFiniteRegisterProtocol n S p θ q (registerFiniteExchange fermionic n f) t =
    registerFiniteExchange fermionic n (naturalFiniteRegisterProtocol n S p θ q f t) := by
  unfold naturalFiniteRegisterProtocol registerThreePulse
  split_ifs <;> simp only [registerFiniteExchange_propagator]

theorem naturalFiniteExchange_norm (fermionic : Bool) (n : ℕ) (S : Finset Vertex)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts, m + v.val ≠ k + w.val)
    (v : Fin (n + 1) → Vertex) (hv : ∀ j, v j ∈ S) (hinj : Function.Injective v)
    (f : NaturalFiniteRegisterHilbert n)
    (hf : f ∈ registerFinitePlane n (fun j => naturalRegisterRing (v j))) :
    ‖registerFiniteExchange fermionic n f‖ = ‖f‖ := by
  have he := naturalFiniteExchange_inner fermionic n S hd v hv hinj f f hf hf
  have hn : ‖registerFiniteExchange fermionic n f‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), he]
  nlinarith [norm_nonneg (registerFiniteExchange fermionic n f), norm_nonneg f]

theorem naturalFiniteExchange_mem (fermionic : Bool) (n : ℕ)
    (v : Fin (n + 1) → Vertex) (f : NaturalFiniteRegisterHilbert n)
    (hf : f ∈ registerFinitePlane n (fun j => naturalRegisterRing (v j))) :
    registerFiniteExchange fermionic n f ∈ naturalFiniteExchangePlane fermionic n v := by
  rw [← naturalFiniteExchangePlane_map]
  exact ⟨f,hf,rfl⟩

theorem naturalFiniteExchange_occupation (fermionic : Bool) (n : ℕ) (S : Finset Vertex)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts, m + v.val ≠ k + w.val)
    (v : Fin (n + 1) → Vertex) (hv : ∀ j, v j ∈ S) (hinj : Function.Injective v)
    (f : NaturalFiniteRegisterHilbert n) (hf : f ∈ naturalFiniteExchangePlane fermionic n v)
    (x : RegisterNonemptyCoordinates Vertex n) (hx : f x ≠ 0) :
    ∀ j, ∃! k, naturalRegisterCell (v j) (registerCoordinates n x k) := by
  rw [← naturalFiniteExchangePlane_map] at hf
  obtain ⟨g,hg,rfl⟩ := hf
  have hex : ∃ σ : Equiv.Perm (Fin (n + 1)),
      g (registerPermutationEquiv Vertex n σ x) ≠ 0 := by
    by_contra hn
    apply hx
    let E : NaturalFiniteRegisterHilbert n →ₗ[ℂ] ℂ :=
      lp.evalₗ (fun _ : RegisterNonemptyCoordinates Vertex n => ℂ) 2 x
    have hz (σ : Equiv.Perm (Fin (n + 1))) :
        g (registerPermutationEquiv Vertex n σ x) = 0 := by
      by_contra hne
      exact hn ⟨σ,hne⟩
    change E (registerFiniteExchange fermionic n g) = 0
    rw [registerFiniteExchange_apply, map_smul, map_sum]
    have hsum : (∑ σ : Equiv.Perm (Fin (n + 1)),
        E (registerFiniteCharacter fermionic n σ • registerPermutation n σ g)) = 0 := by
      apply Finset.sum_eq_zero
      intro σ _
      rw [map_smul]
      have he : E (registerPermutation n σ g) = 0 :=
        (registerPermutation_apply n σ g x).trans (hz σ)
      rw [he, smul_zero]
    rw [hsum, smul_zero]
  obtain ⟨σ,hσ⟩ := hex
  have hall (j : Fin (n + 1)) := naturalFinitePlane_occupation n S hd v hv hinj g hg
    (registerPermutationEquiv Vertex n σ x) hσ j
  intro j
  obtain ⟨k,hk,huniq⟩ := hall j
  rw [registerPermutationEquiv_coordinate] at hk
  refine ⟨σ k,hk,?_⟩
  intro l hl
  have hl' : naturalRegisterCell (v j)
      (registerCoordinates n (registerPermutationEquiv Vertex n σ x) (σ.symm l)) := by
    rw [registerPermutationEquiv_coordinate, Equiv.apply_symm_apply]
    exact hl
  have he := huniq (σ.symm l) hl'
  simpa only [Equiv.apply_symm_apply] using congrArg σ he

theorem naturalFiniteExchange_probability (fermionic : Bool) (n : ℕ) (S : Finset Vertex)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts, m + v.val ≠ k + w.val)
    (v : Fin (n + 1) → Vertex) (hv : ∀ j, v j ∈ S) (hinj : Function.Injective v)
    (b : Fin (n + 1) → Bool) (f : Fin (n + 1) → RegisterL2 Vertex)
    (hf : ∀ j, f j ∈ Submodule.span ℂ (Set.range (naturalRegisterRing (v j)))) :
    ‖inner ℂ (naturalFiniteExchangeBasis fermionic n v b)
      (registerFiniteExchange fermionic n (registerNonemptyProduct n f))‖ ^ 2 =
      ∏ j, ‖inner ℂ (naturalRegisterRing (v j) (b j)) (f j)‖ ^ 2 := by
  unfold naturalFiniteExchangeBasis
  rw [naturalFiniteExchange_inner fermionic n S hd v hv hinj _ _
    (registerFiniteBasis_mem n _ b) (registerFinitePlane_product_mem n _ f hf)]
  exact naturalFiniteRegister_probability n v b f

/-- The same controls and global phase work simultaneously in the ordered
register and in both identical-particle encodings. -/
theorem naturalTensorRegister_exchange_exact_preparation (n : ℕ) (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ m ∈ centralRecurrenceLifts, Admitted (m + v.val) ↔ Admitted m)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts, m + v.val ≠ k + w.val)
    (v : Fin (n + 1) → Vertex) (hv : ∀ j, v j ∈ S) (hinj : Function.Injective v)
    (a b : Vertex → ℂ) (hab : ∀ w ∈ S, ‖a w‖ ^ 2 + ‖b w‖ ^ 2 = 1) :
    ∃ p θ q : Vertex → ℝ, ∃ z : ℂ, ‖z‖ = 1 ∧
      (∀ j, 0 ≤ θ (v j) ∧ θ (v j) ≤ Real.pi / 2) ∧
      naturalFiniteRegisterProtocol n S p θ q (naturalFiniteRegisterInitial n v) 3 =
        z • naturalFiniteRegisterTarget n v a b ∧
      (∀ t, 0 ≤ t → t ≤ 3 →
        ‖naturalFiniteRegisterProtocol n S p θ q (naturalFiniteRegisterInitial n v) t‖ = 1 ∧
        naturalFiniteRegisterProtocol n S p θ q (naturalFiniteRegisterInitial n v) t ∈
          registerFinitePlane n (fun j => naturalRegisterRing (v j))) ∧
      (∀ fermionic : Bool,
        naturalFiniteRegisterProtocol n S p θ q
          (registerFiniteExchange fermionic n (naturalFiniteRegisterInitial n v)) 3 =
          z • registerFiniteExchange fermionic n (naturalFiniteRegisterTarget n v a b) ∧
        ∀ t, 0 ≤ t → t ≤ 3 →
          ‖naturalFiniteRegisterProtocol n S p θ q
            (registerFiniteExchange fermionic n (naturalFiniteRegisterInitial n v)) t‖ = 1 ∧
          naturalFiniteRegisterProtocol n S p θ q
            (registerFiniteExchange fermionic n (naturalFiniteRegisterInitial n v)) t ∈
              naturalFiniteExchangePlane fermionic n v) := by
  obtain ⟨p,θ,q,z,hz,hθ,hend,ht⟩ :=
    naturalTensorRegister_ordered_exact_preparation n S hp hd v hv hinj a b hab
  refine ⟨p,θ,q,z,hz,hθ,hend,?_,?_⟩
  · intro t h0 h3
    exact (ht t h0 h3).2
  · intro fermionic
    constructor
    · rw [naturalFiniteRegisterProtocol_exchange, hend, map_smul]
    · intro t h0 h3
      rw [naturalFiniteRegisterProtocol_exchange]
      obtain ⟨_,hn,hm⟩ := ht t h0 h3
      exact ⟨(naturalFiniteExchange_norm fermionic n S hd v hv hinj _ hm).trans hn,
        naturalFiniteExchange_mem fermionic n v _ hm⟩

end
end SpectralGeometry.AmmannBeenker
