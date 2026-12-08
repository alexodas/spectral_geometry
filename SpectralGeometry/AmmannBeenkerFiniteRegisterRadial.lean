module

public import SpectralGeometry.AmmannBeenkerParallelPairGeometry

public section

/-!
# Global radial interaction on arbitrary finite occupied registers

Reuse the full-space radial Hamiltonian of theorem 17, without its
geometric separation into independent pairs. The fixed range covers
every occupied cell pair. The exact parity certificate of theorem 16
then diagonalizes the physical Hamiltonian in the complete ring basis.
-/

namespace SpectralGeometry.AmmannBeenker

noncomputable section

open scoped Classical BigOperators

/-- Maximum of the sufficient pair ranges, including the radius-four
allowance for the two occupied supports. -/
@[expose] def finiteRegisterRadialRange (n : ℕ) (v : Fin (n + 1) → Vertex) : ℝ :=
  (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).sup'
    Finset.univ_nonempty (fun p => radialCellRange (v p.1) (v p.2))

theorem finiteRegisterRadialRange_ge (n : ℕ) (v : Fin (n + 1) → Vertex)
    (i j : Fin (n + 1)) :
    radialCellRange (v i) (v j) ≤ finiteRegisterRadialRange n v := by
  unfold finiteRegisterRadialRange
  exact Finset.le_sup' (s := (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))))
    (fun p : Fin (n + 1) × Fin (n + 1) => radialCellRange (v p.1) (v p.2))
    (Finset.mem_univ (i,j))

/-- The diagonal interaction energy of a logical word. Half the ordered
off-diagonal sum counts each unordered particle pair exactly once. -/
@[expose] def finiteRegisterLogicalRadialWeight (n : ℕ) (J : ℝ)
    (v : Fin (n + 1) → Vertex) (b : Fin (n + 1) → Bool) : ℝ :=
  (∑ i, ∑ j, if i = j then 0 else
    radialLogicalWeight J (v i) (v j) (b i,b j)) / 2

/-- On every nonzero configuration of a ring word the actual radial
weight is exactly the logical interaction energy. -/
theorem finiteRegisterRadialWeight_on_support (n : ℕ) (J R : ℝ)
    (v : Fin (n + 1) → Vertex)
    (hv : ∀ i, ∀ m ∈ centralRecurrenceLifts,
      Admitted (m + (v i).val) ↔ Admitted m)
    (hR : ∀ i j, radialCellRange (v i) (v j) ≤ R)
    (b : Fin (n + 1) → Bool) (x : Fin (n + 1) → Vertex)
    (hx : ∀ i, naturalRegisterRing (v i) (b i) (x i) ≠ 0) :
    parallelRadialWeight J R x = finiteRegisterLogicalRadialWeight n J v b := by
  classical
  have hc (i : Fin (n + 1)) : naturalRegisterCell (v i) (x i) := by
    by_contra h
    exact hx i (naturalRegisterRing_zero_outside _ _ _ h)
  unfold parallelRadialWeight finiteRegisterLogicalRadialWeight
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  unfold parallelRadialTerm
  by_cases hij : i = j
  · simp [hij]
  · simp only [if_neg hij]
    have hn : 0 ≤ radialCellRange (v i) (v j) := by
      unfold radialCellRange
      positivity
    have hcov : ‖position (x i) - position (x j)‖ ^ 2 ≤ R ^ 2 :=
      (radialCellRange_covers _ _ _ _ (hc i) (hc j)).trans
        ((sq_le_sq₀ hn (hn.trans (hR i j))).mpr (hR i j))
    rw [radialPairWeight_exact _ _ hcov,
      radialRegisterRing_support_parity _ (hv i) _ _ (hx i),
      radialRegisterRing_support_parity _ (hv j) _ _ (hx j)]
    unfold radialLogicalWeight
    ring

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem finiteRegisterRadialInteraction_basis (n : ℕ) (J R : ℝ)
    (v : Fin (n + 1) → Vertex)
    (hv : ∀ i, ∀ m ∈ centralRecurrenceLifts,
      Admitted (m + (v i).val) ↔ Admitted m)
    (hR : ∀ i j, radialCellRange (v i) (v j) ≤ R)
    (b : Fin (n + 1) → Bool) :
    parallelRegisterInteraction n J R
      (registerFiniteBasis n (fun j => naturalRegisterRing (v j)) b) =
      (finiteRegisterLogicalRadialWeight n J v b : ℂ) •
        registerFiniteBasis n (fun j => naturalRegisterRing (v j)) b := by
  classical
  let B := registerFiniteBasis n (fun j => naturalRegisterRing (v j)) b
  apply lp.ext
  funext x
  rw [parallelRegisterInteraction_apply]
  change (parallelRegisterWeight n J R x : ℂ) * B x =
    (finiteRegisterLogicalRadialWeight n J v b : ℂ) * B x
  by_cases hz : B x = 0
  · rw [hz,mul_zero,mul_zero]
  · have hn (j : Fin (n + 1)) :
        naturalRegisterRing (v j) (b j) (registerCoordinates n x j) ≠ 0 := by
      intro hj
      apply hz
      unfold B registerFiniteBasis
      rw [registerNonemptyProduct_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ j) hj
    unfold parallelRegisterWeight
    rw [finiteRegisterRadialWeight_on_support n J R v hv hR b _ hn]

@[expose] def finiteRegisterRadialEnergy (n : ℕ) (J : ℝ)
    (v : Fin (n + 1) → Vertex) (b : Fin (n + 1) → Bool) : ℝ :=
  (∑ j, radialRingEnergy (b j)) + finiteRegisterLogicalRadialWeight n J v b

/-- Every ring word is an eigenvector of the actual infinite-space
Hamiltonian with a single fixed range for the whole register. -/
theorem naturalFiniteRadialHamiltonian_basis (n : ℕ) (J : ℝ)
    (v : Fin (n + 1) → Vertex) (hr : ∀ i, 4 < ‖position (v i)‖)
    (hv : ∀ i, ∀ m ∈ centralRecurrenceLifts,
      Admitted (m + (v i).val) ↔ Admitted m)
    (b : Fin (n + 1) → Bool) :
    naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)
      (registerFiniteBasis n (fun j => naturalRegisterRing (v j)) b) =
      (finiteRegisterRadialEnergy n J v b : ℂ) •
        registerFiniteBasis n (fun j => naturalRegisterRing (v j)) b := by
  let h := naturalComplexFamilyHamiltonian ∅ (fun _ => 0) (fun _ => 0)
  let B := registerFiniteBasis n (fun j => naturalRegisterRing (v j)) b
  have he (j : Fin (n + 1)) :
      h (naturalRegisterRing (v j) (b j)) =
        (radialRingEnergy (b j) : ℂ) • naturalRegisterRing (v j) (b j) :=
    radialRegisterRing_eigen _ (hr j) (hv j) (b j)
  have hfree : registerNonemptyHamiltonian h n B =
      ((∑ j, radialRingEnergy (b j) : ℝ) : ℂ) • B :=
    parallelRegister_free_eigen h n _ _ he
  change registerNonemptyHamiltonian h n B +
    parallelRegisterInteraction n J (finiteRegisterRadialRange n v) B = _
  rw [hfree, finiteRegisterRadialInteraction_basis n J _ v hv
    (finiteRegisterRadialRange_ge n v) b, ← add_smul, ← Complex.ofReal_add]
  <;> rfl

theorem naturalFiniteRadialHamiltonian_invariant (n : ℕ) (J : ℝ)
    (v : Fin (n + 1) → Vertex) (hr : ∀ i, 4 < ‖position (v i)‖)
    (hv : ∀ i, ∀ m ∈ centralRecurrenceLifts,
      Admitted (m + (v i).val) ↔ Admitted m)
    (g : NaturalFiniteRegisterHilbert n)
    (hg : g ∈ registerFinitePlane n (fun j => naturalRegisterRing (v j))) :
    naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v) g ∈
      registerFinitePlane n (fun j => naturalRegisterRing (v j)) := by
  let K := registerFinitePlane n (fun j => naturalRegisterRing (v j))
  let H := naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)
  have hk : K ≤ K.comap H.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨b,rfl⟩
    change H (registerFiniteBasis n (fun j => naturalRegisterRing (v j)) b) ∈ K
    rw [show H = naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)
      from rfl, naturalFiniteRadialHamiltonian_basis n J v hr hv b]
    exact K.smul_mem _ (registerFiniteBasis_mem n _ _)
  exact hk hg

theorem naturalFiniteRadialPropagator_basis (n : ℕ) (J t : ℝ)
    (v : Fin (n + 1) → Vertex) (hr : ∀ i, 4 < ‖position (v i)‖)
    (hv : ∀ i, ∀ m ∈ centralRecurrenceLifts,
      Admitted (m + (v i).val) ↔ Admitted m)
    (b : Fin (n + 1) → Bool) :
    registerPropagator (naturalParallelRadialHamiltonian n J
      (finiteRegisterRadialRange n v)) t
      (registerFiniteBasis n (fun j => naturalRegisterRing (v j)) b) =
      radialEnergyPhase (finiteRegisterRadialEnergy n J v b) t •
        registerFiniteBasis n (fun j => naturalRegisterRing (v j)) b :=
  registerPropagator_eigen _ _ _ (naturalFiniteRadialHamiltonian_basis n J v hr hv b) t

/-- The diagonal phase law holds for every coherent input, not just
a prepared product state. -/
theorem naturalFiniteRadialPropagator_superposition (n : ℕ) (J t : ℝ)
    (v : Fin (n + 1) → Vertex) (hr : ∀ i, 4 < ‖position (v i)‖)
    (hv : ∀ i, ∀ m ∈ centralRecurrenceLifts,
      Admitted (m + (v i).val) ↔ Admitted m)
    (c : (Fin (n + 1) → Bool) → ℂ) :
    registerPropagator (naturalParallelRadialHamiltonian n J
      (finiteRegisterRadialRange n v)) t
      (∑ b, c b • registerFiniteBasis n (fun j => naturalRegisterRing (v j)) b) =
      ∑ b, c b • (radialEnergyPhase (finiteRegisterRadialEnergy n J v b) t •
        registerFiniteBasis n (fun j => naturalRegisterRing (v j)) b) := by
  simp only [map_sum, map_smul, naturalFiniteRadialPropagator_basis n J t v hr hv]

/-! ## Four-interval selective echo

The following identities are on the exact ring-word interaction
energies, before putting the finite-duration local gates and the
free clock together. They distinguish selected and spectator pairs.
-/

@[expose] def finiteRegisterEchoFlip (n : ℕ) (a : Fin (n + 1))
    (w : Fin (n + 1) → Bool) : Fin (n + 1) → Bool :=
  fun i => if i = a then !(w i) else w i

@[expose] def finiteRegisterEchoSign (n : ℕ) (a i : Fin (n + 1)) : ℝ :=
  if i = a then -1 else 1

theorem finiteRegisterEchoFlip_sign (n : ℕ) (a i : Fin (n + 1))
    (w : Fin (n + 1) → Bool) :
    radialRingSign (finiteRegisterEchoFlip n a w i) =
      finiteRegisterEchoSign n a i * radialRingSign (w i) := by
  by_cases h : i = a
  · subst i
    cases hw : w a <;> norm_num [finiteRegisterEchoFlip, finiteRegisterEchoSign,
      radialRingSign, hw]
  · simp [finiteRegisterEchoFlip, finiteRegisterEchoSign, h]

theorem finiteRegisterEchoFlip_pair (n : ℕ) (J : ℝ)
    (v : Fin (n + 1) → Vertex) (a i j : Fin (n + 1))
    (w : Fin (n + 1) → Bool) :
    radialLogicalWeight J (v i) (v j)
      (finiteRegisterEchoFlip n a w i, finiteRegisterEchoFlip n a w j) =
      (finiteRegisterEchoSign n a i * finiteRegisterEchoSign n a j) *
        radialLogicalWeight J (v i) (v j) (w i, w j) := by
  unfold radialLogicalWeight
  simp only [finiteRegisterEchoFlip_sign]
  ring

@[expose] def finiteRegisterEchoCoefficient (n : ℕ)
    (a b i j : Fin (n + 1)) (τ Q : ℝ) : ℝ :=
  τ + (Q - τ) * (finiteRegisterEchoSign n a i * finiteRegisterEchoSign n a j) +
    τ * ((finiteRegisterEchoSign n b i * finiteRegisterEchoSign n b j) *
      (finiteRegisterEchoSign n a i * finiteRegisterEchoSign n a j)) +
    (Q - τ) * (finiteRegisterEchoSign n b i * finiteRegisterEchoSign n b j)

/-- The four signed conjugate terms retain only the selected unordered pair. -/
theorem finiteRegisterEcho_signedCoefficient (n : ℕ)
    (a b i j : Fin (n + 1)) (hab : a ≠ b) (hij : i ≠ j) :
    finiteRegisterEchoCoefficient n a b i j 1 0 =
      if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then 4 else 0 := by
  by_cases hia : i = a <;> by_cases hja : j = a <;>
    by_cases hib : i = b <;> by_cases hjb : j = b <;>
    simp_all [finiteRegisterEchoCoefficient, finiteRegisterEchoSign] <;> norm_num

/-- With complementary durations, mixed selected-spectator terms
cancel exactly, and spectator-spectator terms receive duration 2Q. -/
theorem finiteRegisterEcho_durationCoefficient (n : ℕ)
    (a b i j : Fin (n + 1)) (hab : a ≠ b) (hij : i ≠ j) (τ Q : ℝ) :
    finiteRegisterEchoCoefficient n a b i j τ Q =
      if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then 4 * τ - 2 * Q
      else if i ≠ a ∧ i ≠ b ∧ j ≠ a ∧ j ≠ b then 2 * Q else 0 := by
  by_cases hia : i = a <;> by_cases hja : j = a <;>
    by_cases hib : i = b <;> by_cases hjb : j = b <;>
    simp_all [finiteRegisterEchoCoefficient, finiteRegisterEchoSign] <;> ring

/-- Exact accumulated interaction energy of a word under the four
toggling configurations. The physical clock and the exponentiation
of the remaining terms are separate proof obligations. -/
theorem finiteRegisterEcho_energy (n : ℕ) (J τ Q : ℝ)
    (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1)) (hab : a ≠ b)
    (w : Fin (n + 1) → Bool) :
    τ * finiteRegisterLogicalRadialWeight n J v w +
      (Q - τ) * finiteRegisterLogicalRadialWeight n J v
        (finiteRegisterEchoFlip n a w) +
      τ * finiteRegisterLogicalRadialWeight n J v
        (finiteRegisterEchoFlip n b (finiteRegisterEchoFlip n a w)) +
      (Q - τ) * finiteRegisterLogicalRadialWeight n J v
        (finiteRegisterEchoFlip n b w) =
    (∑ i, ∑ j, if i = j then 0 else
      (if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then 4 * τ - 2 * Q
        else if i ≠ a ∧ i ≠ b ∧ j ≠ a ∧ j ≠ b then 2 * Q else 0) *
          radialLogicalWeight J (v i) (v j) (w i, w j)) / 2 := by
  classical
  unfold finiteRegisterLogicalRadialWeight
  calc
    _ = (∑ i, ∑ j,
      (τ * (if i = j then 0 else radialLogicalWeight J (v i) (v j) (w i, w j)) +
        (Q - τ) * (if i = j then 0 else radialLogicalWeight J (v i) (v j)
          (finiteRegisterEchoFlip n a w i, finiteRegisterEchoFlip n a w j)) +
        τ * (if i = j then 0 else radialLogicalWeight J (v i) (v j)
          (finiteRegisterEchoFlip n b (finiteRegisterEchoFlip n a w) i,
            finiteRegisterEchoFlip n b (finiteRegisterEchoFlip n a w) j)) +
        (Q - τ) * (if i = j then 0 else radialLogicalWeight J (v i) (v j)
          (finiteRegisterEchoFlip n b w i, finiteRegisterEchoFlip n b w j)))) / 2 := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      by_cases hij : i = j
      · simp [hij]
      · simp only [if_neg hij, finiteRegisterEchoFlip_pair]
        rw [← finiteRegisterEcho_durationCoefficient n a b i j hab hij τ Q]
        unfold finiteRegisterEchoCoefficient
        ring


end
end SpectralGeometry.AmmannBeenker
