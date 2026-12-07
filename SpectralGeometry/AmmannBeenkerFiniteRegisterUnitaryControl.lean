module

public import SpectralGeometry.AmmannBeenkerNaturalUnitaryDrift
public import SpectralGeometry.AmmannBeenkerFiniteRegisterPreparation

public section

/-!
# All-input ordered register propagation with selective controls

The three physical pulse Hamiltonians are lifted to the entire ordered
many-particle Hilbert space. Factorization on products is proved by
uniqueness, and linear extension covers the entire encoded span,
including non-product states. Only the addressed cell is driven.
-/

namespace SpectralGeometry.AmmannBeenker

noncomputable section

open scoped Classical BigOperators

universe u

/-- Product factorization of the canonical switched evolution for
arbitrary local initial vectors, not only the dark-state product. -/
theorem registerNonemptyThreePulse_product {α : Type u}
    (h₁ h₂ h₃ : RegisterL2 α →L[ℂ] RegisterL2 α)
    (h1 : IsSelfAdjoint h₁) (h2 : IsSelfAdjoint h₂) (h3 : IsSelfAdjoint h₃)
    (n : ℕ) (f : Fin (n + 1) → RegisterL2 α) (t : ℝ)
    (ht0 : 0 ≤ t) (ht3 : t ≤ 3) :
    registerThreePulse (registerNonemptyHamiltonian h₁ n)
      (registerNonemptyHamiltonian h₂ n) (registerNonemptyHamiltonian h₃ n)
      (registerNonemptyProduct n f) t =
      registerNonemptyProduct n (fun j => registerThreePulse h₁ h₂ h₃ (f j) t) := by
  let g : Fin (n + 1) → ℝ → RegisterL2 α :=
    fun j => registerThreePulse h₁ h₂ h₃ (f j)
  let F : ℝ → RegisterL2 (RegisterNonemptyCoordinates α n) :=
    fun s => registerNonemptyProduct n (fun j => g j s)
  have hc : Continuous F :=
    registerNonemptyProduct_continuous n g (fun j => registerThreePulse_continuous _ _ _ _)
  have hi : F 0 = registerNonemptyProduct n f := by
    change registerNonemptyProduct n (fun j => registerThreePulse h₁ h₂ h₃ (f j) 0) = _
    simp only [registerThreePulse_initial]
  have he := registerThreePulse_unique
    (registerNonemptyHamiltonian h₁ n) (registerNonemptyHamiltonian h₂ n)
    (registerNonemptyHamiltonian h₃ n)
    (registerNonemptyHamiltonian_selfAdjoint h₁ h1 n)
    (registerNonemptyHamiltonian_selfAdjoint h₂ h2 n)
    (registerNonemptyHamiltonian_selfAdjoint h₃ h3 n) F hc
    (fun s _ hs => registerNonemptyProduct_solvesAt h₁ n g s
      (fun j => registerThreePulse_deriv_first _ _ _ _ s hs))
    (fun s hs hs' => registerNonemptyProduct_solvesAt h₂ n g s
      (fun j => registerThreePulse_deriv_second _ _ _ _ s hs hs'))
    (fun s hs _ => registerNonemptyProduct_solvesAt h₃ n g s
      (fun j => registerThreePulse_deriv_third _ _ _ _ s hs)) t ht0 ht3
  rw [hi] at he
  exact he.symm

/-- The canonical three-pulse evolution is complex-linear for every
fixed time, so arbitrary coherent sums evolve with the same controls. -/
theorem registerThreePulse_sum_smul {α ι : Type*} [Fintype ι]
    (h₁ h₂ h₃ : RegisterL2 α →L[ℂ] RegisterL2 α)
    (c : ι → ℂ) (f : ι → RegisterL2 α) (t : ℝ) :
    registerThreePulse h₁ h₂ h₃ (∑ j, c j • f j) t =
      ∑ j, c j • registerThreePulse h₁ h₂ h₃ (f j) t := by
  unfold registerThreePulse
  split_ifs <;> simp only [map_sum, map_smul]

/-- Every vector in the encoded span is a coherent finite sum of
the entire bit-string family. No separability assumption is needed. -/
theorem registerFinitePlane_exists_expansion {α : Type u} (n : ℕ)
    (e : Fin (n + 1) → Bool → RegisterL2 α)
    (f : RegisterL2 (RegisterNonemptyCoordinates α n))
    (hf : f ∈ registerFinitePlane n e) :
    ∃ c : (Fin (n + 1) → Bool) → ℂ,
      f = ∑ b, c b • registerFiniteBasis n e b := by
  unfold registerFinitePlane at hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b,rfl⟩ := hx
    refine ⟨fun a => if a = b then 1 else 0, ?_⟩
    simp
  | zero =>
    exact ⟨fun _ => 0, by simp⟩
  | add x y hx hy ix iy =>
    obtain ⟨a,ha⟩ := ix
    obtain ⟨b,hb⟩ := iy
    refine ⟨fun j => a j + b j, ?_⟩
    rw [ha, hb]
    simp only [add_smul, Finset.sum_add_distrib]
  | smul z x hx ix =>
    obtain ⟨a,ha⟩ := ix
    refine ⟨fun j => z * a j, ?_⟩
    rw [ha, Finset.smul_sum]
    simp only [smul_smul]

/-- All-input factorization in basis coordinates, with arbitrary
complex coefficients (including entangled input vectors). -/
theorem registerNonemptyThreePulse_expansion {α : Type u}
    (h₁ h₂ h₃ : RegisterL2 α →L[ℂ] RegisterL2 α)
    (h1 : IsSelfAdjoint h₁) (h2 : IsSelfAdjoint h₂) (h3 : IsSelfAdjoint h₃)
    (n : ℕ) (e : Fin (n + 1) → Bool → RegisterL2 α)
    (c : (Fin (n + 1) → Bool) → ℂ) (t : ℝ)
    (ht0 : 0 ≤ t) (ht3 : t ≤ 3) :
    registerThreePulse (registerNonemptyHamiltonian h₁ n)
      (registerNonemptyHamiltonian h₂ n) (registerNonemptyHamiltonian h₃ n)
      (∑ b, c b • registerFiniteBasis n e b) t =
      ∑ b, c b • registerNonemptyProduct n (fun j =>
        registerThreePulse h₁ h₂ h₃ (e j (b j)) t) := by
  rw [registerThreePulse_sum_smul]
  apply Finset.sum_congr rfl
  intro b _
  rw [registerFiniteBasis, registerNonemptyThreePulse_product h₁ h₂ h₃ h1 h2 h3 n _ t ht0 ht3]

/-- The control amplitude is zero at every other cell. -/
@[expose] def naturalSelectedControl (target : Vertex) (a : ℝ) (v : Vertex) : ℝ :=
  if v = target then a else 0

theorem naturalSelectedControl_self (target : Vertex) (a : ℝ) :
    naturalSelectedControl target a target = a := by
  simp [naturalSelectedControl]

theorem naturalSelectedControl_other (target v : Vertex) (a : ℝ) (h : v ≠ target) :
    naturalSelectedControl target a v = 0 := by
  simp [naturalSelectedControl, h]

@[expose] def naturalSelectedFirst (S : Finset Vertex) (target : Vertex) (p : ℝ) :=
  naturalComplexFamilyHamiltonian S (naturalSelectedControl target (1 / 16))
    (naturalSelectedControl target p)

@[expose] def naturalSelectedSecond (S : Finset Vertex) (target : Vertex) (θ : ℝ) :=
  naturalComplexFamilyHamiltonian S (naturalSelectedControl target (1 / 16 + -2 * θ))
    (fun _ => 0)

@[expose] def naturalSelectedThird (S : Finset Vertex) (target : Vertex) (q : ℝ) :=
  naturalComplexFamilyHamiltonian S (naturalSelectedControl target (1 / 16))
    (naturalSelectedControl target q)

/-- Actual ordered-register evolution with only the target cell driven. -/
@[expose] def naturalSelectedRegisterProtocol (n : ℕ) (S : Finset Vertex)
    (target : Vertex) (p θ q : ℝ) (f : NaturalFiniteRegisterHilbert n) (t : ℝ) :
    NaturalFiniteRegisterHilbert n :=
  registerThreePulse
    (registerNonemptyHamiltonian (naturalSelectedFirst S target p) n)
    (registerNonemptyHamiltonian (naturalSelectedSecond S target θ) n)
    (registerNonemptyHamiltonian (naturalSelectedThird S target q) n) f t

/-- No encoded-state leakage for any vector of the ordered register,
at all times of the selective evolution (in particular at switches). -/
theorem naturalSelectedRegisterProtocol_mem (n : ℕ) (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ m ∈ centralRecurrenceLifts, Admitted (m + v.val) ↔ Admitted m)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts,
        m + v.val ≠ k + w.val)
    (v : Fin (n + 1) → Vertex) (hv : ∀ j, v j ∈ S)
    (target : Vertex) (p θ q : ℝ) (f : NaturalFiniteRegisterHilbert n)
    (hf : f ∈ registerFinitePlane n (fun j => naturalRegisterRing (v j)))
    (t : ℝ) :
    naturalSelectedRegisterProtocol n S target p θ q f t ∈
      registerFinitePlane n (fun j => naturalRegisterRing (v j)) := by
  exact registerThreePulse_mem _ _ _ _ (registerFinitePlane_closed n _)
    (naturalFiniteRegisterPlane_invariant n S hp hd v hv _ _)
    (naturalFiniteRegisterPlane_invariant n S hp hd v hv _ _)
    (naturalFiniteRegisterPlane_invariant n S hp hd v hv _ _) f hf t

/-- Every encoded input, including a non-product input, has the same
linear factorwise evolution under the single common Hamiltonian. -/
theorem naturalSelectedRegisterProtocol_expansion (n : ℕ) (S : Finset Vertex)
    (v : Fin (n + 1) → Vertex) (target : Vertex) (p θ q : ℝ)
    (c : (Fin (n + 1) → Bool) → ℂ) (t : ℝ)
    (ht0 : 0 ≤ t) (ht3 : t ≤ 3) :
    naturalSelectedRegisterProtocol n S target p θ q
      (∑ b, c b • registerFiniteBasis n (fun j => naturalRegisterRing (v j)) b) t =
      ∑ b, c b • registerNonemptyProduct n (fun j =>
        registerThreePulse (naturalSelectedFirst S target p)
          (naturalSelectedSecond S target θ) (naturalSelectedThird S target q)
          (naturalRegisterRing (v j) (b j)) t) := by
  exact registerNonemptyThreePulse_expansion _ _ _
    (naturalComplexFamilyHamiltonian_selfAdjoint _ _ _)
    (naturalComplexFamilyHamiltonian_selfAdjoint _ _ _)
    (naturalComplexFamilyHamiltonian_selfAdjoint _ _ _) n _ c t ht0 ht3

end
end SpectralGeometry.AmmannBeenker
