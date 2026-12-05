module

public import SpectralGeometry.AmmannBeenkerFiniteRegisterInvariant

public section

/-!
# Exact ordered finite-register preparation

All factors solve the same actual one-particle equation on each pulse.
The recursively lifted full-space evolution agrees with their product.
This module treats ordered particles; exchange encoding is separate.
-/

namespace SpectralGeometry.AmmannBeenker

noncomputable section

open scoped Classical BigOperators InnerProductSpace

@[expose] abbrev NaturalFiniteRegisterHilbert (n : ℕ) :=
  RegisterL2 (RegisterNonemptyCoordinates Vertex n)

@[expose] def naturalFiniteRegisterInitial (n : ℕ) (v : Fin (n + 1) → Vertex) :
    NaturalFiniteRegisterHilbert n :=
  registerNonemptyProduct n (fun j => registerRealEmbed (naturalRemoteDark (v j).val))

@[expose] def naturalFiniteRegisterTarget (n : ℕ) (v : Fin (n + 1) → Vertex)
    (a b : Vertex → ℂ) : NaturalFiniteRegisterHilbert n :=
  registerNonemptyProduct n (fun j => naturalRegisterState (v j) (a (v j),b (v j)))

@[expose] def naturalFiniteRegisterPath (n : ℕ) (v : Fin (n + 1) → Vertex)
    (p θ q : Vertex → ℝ) (t : ℝ) : NaturalFiniteRegisterHilbert n :=
  registerNonemptyProduct n (fun j => naturalRegisterLocalPath (v j) p θ q t)

@[expose] def naturalFiniteRegisterProtocol (n : ℕ) (S : Finset Vertex)
    (p θ q : Vertex → ℝ) (f : NaturalFiniteRegisterHilbert n) (t : ℝ) :
    NaturalFiniteRegisterHilbert n :=
  registerThreePulse
    (registerNonemptyHamiltonian (naturalComplexFamilyHamiltonian S (fun _ => 1 / 16) p) n)
    (registerNonemptyHamiltonian
      (naturalComplexFamilyHamiltonian S (fun u => 1 / 16 + -2 * θ u) (fun _ => 0)) n)
    (registerNonemptyHamiltonian (naturalComplexFamilyHamiltonian S (fun _ => 1 / 16) q) n)
    f t

theorem naturalFiniteRegisterPath_initial (n : ℕ) (v : Fin (n + 1) → Vertex)
    (p θ q : Vertex → ℝ) :
    naturalFiniteRegisterPath n v p θ q 0 = naturalFiniteRegisterInitial n v := by
  unfold naturalFiniteRegisterPath naturalFiniteRegisterInitial
  congr 1
  funext j
  exact naturalRegisterLocalPath_initial (v j) p θ q

theorem naturalRegisterState_mem_ring_span (v : Vertex) (a b : ℂ) :
    naturalRegisterState v (a,b) ∈ Submodule.span ℂ (Set.range (naturalRegisterRing v)) := by
  rw [naturalRegisterState_ring]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨false,rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨true,rfl⟩))

theorem naturalFiniteRegisterPath_mem (n : ℕ) (v : Fin (n + 1) → Vertex)
    (p θ q : Vertex → ℝ) (t : ℝ) :
    naturalFiniteRegisterPath n v p θ q t ∈
      registerFinitePlane n (fun j => naturalRegisterRing (v j)) := by
  apply registerFinitePlane_product_mem
  intro j
  unfold naturalRegisterLocalPath
  rcases naturalProtocolPair (p (v j)) (θ (v j)) (q (v j)) (1,0) t with ⟨a,b⟩
  exact naturalRegisterState_mem_ring_span (v j) a b

theorem naturalFiniteRegisterPath_norm (n : ℕ) (v : Fin (n + 1) → Vertex)
    (hv : ∀ j, ∀ m ∈ centralRecurrenceLifts, Admitted (m + (v j).val) ↔ Admitted m)
    (p θ q : Vertex → ℝ) (t : ℝ) :
    ‖naturalFiniteRegisterPath n v p θ q t‖ = 1 :=
  registerNonemptyProduct_unit n _ (fun j => naturalRegisterLocalPath_norm (v j) (hv j) p θ q t)

theorem naturalFiniteRegisterPath_canonical (n : ℕ) (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ m ∈ centralRecurrenceLifts, Admitted (m + v.val) ↔ Admitted m)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts,
        m + v.val ≠ k + w.val)
    (v : Fin (n + 1) → Vertex) (hv : ∀ j, v j ∈ S)
    (p θ q : Vertex → ℝ) (t : ℝ) (h0 : 0 ≤ t) (h3 : t ≤ 3) :
    naturalFiniteRegisterPath n v p θ q t =
      naturalFiniteRegisterProtocol n S p θ q (naturalFiniteRegisterInitial n v) t := by
  let h₁ := naturalComplexFamilyHamiltonian S (fun _ => 1 / 16) p
  let h₂ := naturalComplexFamilyHamiltonian S (fun u => 1 / 16 + -2 * θ u) (fun _ => 0)
  let h₃ := naturalComplexFamilyHamiltonian S (fun _ => 1 / 16) q
  have hc : Continuous (naturalFiniteRegisterPath n v p θ q) :=
    registerNonemptyProduct_continuous n _ (fun j => naturalRegisterLocalPath_continuous (v j) p θ q)
  have he := registerThreePulse_unique
    (registerNonemptyHamiltonian h₁ n) (registerNonemptyHamiltonian h₂ n)
    (registerNonemptyHamiltonian h₃ n)
    (registerNonemptyHamiltonian_selfAdjoint h₁ (naturalComplexFamilyHamiltonian_selfAdjoint _ _ _) n)
    (registerNonemptyHamiltonian_selfAdjoint h₂ (naturalComplexFamilyHamiltonian_selfAdjoint _ _ _) n)
    (registerNonemptyHamiltonian_selfAdjoint h₃ (naturalComplexFamilyHamiltonian_selfAdjoint _ _ _) n)
    (naturalFiniteRegisterPath n v p θ q) hc
    (fun s hs0 hs1 => registerNonemptyProduct_solvesAt h₁ n _ s (fun j =>
      naturalRegisterLocalPath_solvesAt S hp hd _ _ p θ q (v j) (hv j) s
        (naturalProtocol_solves_first (v j) (hp _ (hv j)).1 (hp _ (hv j)).2 _ _ _ _ hs0 hs1)))
    (fun s hs1 hs2 => registerNonemptyProduct_solvesAt h₂ n _ s (fun j =>
      naturalRegisterLocalPath_solvesAt S hp hd _ _ p θ q (v j) (hv j) s
        (naturalProtocol_solves_second (v j) (hp _ (hv j)).1 (hp _ (hv j)).2 _ _ _ _ hs1 hs2)))
    (fun s hs2 hs3 => registerNonemptyProduct_solvesAt h₃ n _ s (fun j =>
      naturalRegisterLocalPath_solvesAt S hp hd _ _ p θ q (v j) (hv j) s
        (naturalProtocol_solves_third (v j) (hp _ (hv j)).1 (hp _ (hv j)).2 _ _ _ _ hs2 hs3)))
    t h0 h3
  rw [naturalFiniteRegisterPath_initial] at he
  exact he

theorem registerFinitePhase_norm {ι : Type*} [Fintype ι] (z : ι → ℂ)
    (hz : ∀ j, ‖z j‖ = 1) : ‖∏ j, z j‖ = 1 := by
  classical
  have h (s : Finset ι) : ‖∏ j ∈ s, z j‖ = 1 := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih => rw [Finset.prod_insert hj, norm_mul, hz j, ih, one_mul]
  exact h Finset.univ

/-- All target coefficients are indexed by physical cells. Injective
enumerations therefore represent independent targets at every qubit. -/
theorem naturalTensorRegister_ordered_exact_preparation (n : ℕ) (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ m ∈ centralRecurrenceLifts, Admitted (m + v.val) ↔ Admitted m)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts,
        m + v.val ≠ k + w.val)
    (v : Fin (n + 1) → Vertex) (hv : ∀ j, v j ∈ S)
    (hinj : Function.Injective v) (a b : Vertex → ℂ)
    (hab : ∀ w ∈ S, ‖a w‖ ^ 2 + ‖b w‖ ^ 2 = 1) :
    ∃ p θ q : Vertex → ℝ, ∃ z : ℂ, ‖z‖ = 1 ∧
      (∀ j, 0 ≤ θ (v j) ∧ θ (v j) ≤ Real.pi / 2) ∧
      naturalFiniteRegisterProtocol n S p θ q (naturalFiniteRegisterInitial n v) 3 =
        z • naturalFiniteRegisterTarget n v a b ∧
      (∀ t, 0 ≤ t → t ≤ 3 →
        naturalFiniteRegisterProtocol n S p θ q (naturalFiniteRegisterInitial n v) t =
          naturalFiniteRegisterPath n v p θ q t ∧
        ‖naturalFiniteRegisterProtocol n S p θ q (naturalFiniteRegisterInitial n v) t‖ = 1 ∧
        naturalFiniteRegisterProtocol n S p θ q (naturalFiniteRegisterInitial n v) t ∈
          registerFinitePlane n (fun j => naturalRegisterRing (v j))) := by
  have hex : ∀ w : Vertex, ∃ p θ q : ℝ, w ∈ S →
      0 ≤ θ ∧ θ ≤ Real.pi / 2 ∧
        naturalProtocolPair p θ q (1,0) 3 =
          (coordinatedPhase (naturalProtocolAngle p θ q) * a w,
           coordinatedPhase (naturalProtocolAngle p θ q) * b w) := by
    intro w
    by_cases hw : w ∈ S
    · obtain ⟨p,θ,q,h0,h1,he⟩ := naturalProtocol_reaches_from_dark (a w) (b w) (hab w hw)
      exact ⟨p,θ,q,fun _ => ⟨h0,h1,he⟩⟩
    · exact ⟨0,0,0,fun h => False.elim (hw h)⟩
  choose p θ q h using hex
  let z : Fin (n + 1) → ℂ := fun j =>
    coordinatedPhase (naturalProtocolAngle (p (v j)) (θ (v j)) (q (v j)))
  have hz : ∀ j, ‖z j‖ = 1 := fun j => naturalProtocolPhase_norm _ _ _
  have hphase : ∀ j, naturalRegisterLocalPath (v j) p θ q 3 =
      z j • naturalRegisterState (v j) (a (v j),b (v j)) := by
    intro j
    apply naturalRegisterLocalPath_phase
    exact (h (v j) (hv j)).2.2
  have hend : naturalFiniteRegisterPath n v p θ q 3 =
      (∏ j, z j) • naturalFiniteRegisterTarget n v a b := by
    unfold naturalFiniteRegisterPath naturalFiniteRegisterTarget
    rw [show (fun j => naturalRegisterLocalPath (v j) p θ q 3) =
      (fun j => z j • naturalRegisterState (v j) (a (v j),b (v j))) from funext hphase]
    exact registerNonemptyProduct_phase n z _
  refine ⟨p,θ,q,∏ j, z j,registerFinitePhase_norm z hz,?_,?_,?_⟩
  · intro j
    exact ⟨(h (v j) (hv j)).1,(h (v j) (hv j)).2.1⟩
  · rw [← naturalFiniteRegisterPath_canonical n S hp hd v hv p θ q 3 (by norm_num) le_rfl]
    exact hend
  · intro t h0 h3
    rw [← naturalFiniteRegisterPath_canonical n S hp hd v hv p θ q t h0 h3]
    exact ⟨rfl,naturalFiniteRegisterPath_norm n v (fun j => (hp _ (hv j)).2) p θ q t,
      naturalFiniteRegisterPath_mem n v p θ q t⟩

end
end SpectralGeometry.AmmannBeenker
