module

public import SpectralGeometry.AmmannBeenkerParallelPairGeometry
public import SpectralGeometry.AmmannBeenkerFiniteRegisterGateResources
public import SpectralGeometry.AmmannBeenkerFiniteRegisterExistence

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


/-! ## Word-independent complementary phase -/

/-- A symmetric off-diagonal kernel is counted once by the strict
upper triangle. This avoids assigning a half phase to an ordered pair. -/
theorem finiteRegisterEcho_halfSum (n : ℕ)
    (f : Fin (n + 1) → Fin (n + 1) → ℝ)
    (hs : ∀ i j, f i j = f j i) (hd : ∀ i, f i i = 0) :
    (∑ i, ∑ j, f i j) / 2 =
      ∑ i, ∑ j, if i < j then f i j else 0 := by
  classical
  have he (i j : Fin (n + 1)) :
      f i j = (if i < j then f i j else 0) +
        (if j < i then f i j else 0) := by
    rcases lt_trichotomy i j with h | h | h
    · simp [h, not_lt_of_ge h.le]
    · subst j
      simp [hd]
    · simp [h, not_lt_of_ge h.le]
  have hsplit : (∑ i, ∑ j, f i j) =
      (∑ i, ∑ j, if i < j then f i j else 0) +
        (∑ i, ∑ j, if j < i then f i j else 0) := by
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact he i j
  have hswap : (∑ i, ∑ j, if j < i then f i j else 0) =
      (∑ i, ∑ j, if i < j then f i j else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hs j i]
  rw [hsplit, hswap]
  ring

theorem finiteRegisterEcho_phase_add (x y : ℝ) :
    radialEnergyPhase (x + y) 1 =
      radialEnergyPhase x 1 * radialEnergyPhase y 1 := by
  simp only [radialEnergyPhase, ← Complex.exp_eq_exp_ℂ, Complex.ofReal_add]
  rw [← Complex.exp_add]
  congr 1
  ring

theorem finiteRegisterEcho_phase_sum {α : Type*} (s : Finset α) (f : α → ℝ) :
    radialEnergyPhase (∑ i ∈ s, f i) 1 =
      ∏ i ∈ s, radialEnergyPhase (f i) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [radialEnergyPhase]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, finiteRegisterEcho_phase_add, ih, Finset.prod_insert hi]

theorem finiteRegisterEcho_phase_pi :
    radialEnergyPhase Real.pi 1 = -1 := by
  simp only [radialEnergyPhase, ← Complex.exp_eq_exp_ℂ, Complex.ofReal_one]
  rw [show (1 : ℂ) * (-Complex.I) * (Real.pi : ℂ) =
    -((Real.pi : ℂ) * Complex.I) by ring, Complex.exp_neg_pi_mul_I]

theorem finiteRegisterEcho_phase_neg_pi :
    radialEnergyPhase (-Real.pi) 1 = -1 := by
  simp only [radialEnergyPhase, ← Complex.exp_eq_exp_ℂ, Complex.ofReal_one,
    Complex.ofReal_neg]
  rw [show (1 : ℂ) * (-Complex.I) * (-(Real.pi : ℂ)) =
    (Real.pi : ℂ) * Complex.I by ring, Complex.exp_pi_mul_I]

theorem finiteRegisterEcho_unitWeight_cases (v w : Vertex) (b c : Bool) :
    radialLogicalWeight 1 v w (b,c) = 1 ∨
      radialLogicalWeight 1 v w (b,c) = -1 := by
  rcases radialParity_cases v.val with hv | hv <;>
    rcases radialParity_cases w.val with hw | hw <;>
    cases b <;> cases c <;> norm_num [radialLogicalWeight, radialRingSign, hv, hw]

/-- At Q = π/(2J), each unordered complementary contribution is π
times this kernel. The selected pair contributes a negative sign,
spectator pairs a positive sign, and mixed pairs zero. -/
@[expose] def finiteRegisterEchoResidual (n : ℕ)
    (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (w : Fin (n + 1) → Bool) (i j : Fin (n + 1)) : ℝ :=
  if i = j then 0 else
    if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then
      -radialLogicalWeight 1 (v i) (v j) (w i,w j)
    else if i ≠ a ∧ i ≠ b ∧ j ≠ a ∧ j ≠ b then
      radialLogicalWeight 1 (v i) (v j) (w i,w j)
    else 0

theorem finiteRegisterEchoResidual_symm (n : ℕ)
    (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (w : Fin (n + 1) → Bool) (i j : Fin (n + 1)) :
    finiteRegisterEchoResidual n v a b w i j =
      finiteRegisterEchoResidual n v a b w j i := by
  by_cases hij : i = j
  · subst j
    rfl
  · by_cases hia : i = a <;> by_cases hja : j = a <;>
      by_cases hib : i = b <;> by_cases hjb : j = b <;>
      simp_all [finiteRegisterEchoResidual, Ne.symm hij, radialLogicalWeight] <;> ring

theorem finiteRegisterEchoResidual_pairPhase (n : ℕ)
    (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (w : Fin (n + 1) → Bool) (i j : Fin (n + 1)) :
    radialEnergyPhase (Real.pi * finiteRegisterEchoResidual n v a b w i j) 1 =
      if i = j then 1 else
        if ((i = a ∧ j = b) ∨ (i = b ∧ j = a)) ∨
          (i ≠ a ∧ i ≠ b ∧ j ≠ a ∧ j ≠ b) then -1 else 1 := by
  by_cases hij : i = j
  · simp [finiteRegisterEchoResidual, hij, radialEnergyPhase]
  · by_cases hp : (i = a ∧ j = b) ∨ (i = b ∧ j = a)
    · rcases finiteRegisterEcho_unitWeight_cases (v i) (v j) (w i) (w j) with h | h <;>
        simp [finiteRegisterEchoResidual, hij, hp, h, finiteRegisterEcho_phase_pi,
          finiteRegisterEcho_phase_neg_pi]
    · by_cases hs : i ≠ a ∧ i ≠ b ∧ j ≠ a ∧ j ≠ b
      · rcases finiteRegisterEcho_unitWeight_cases (v i) (v j) (w i) (w j) with h | h <;>
          simp [finiteRegisterEchoResidual, hij, hp, hs, h, finiteRegisterEcho_phase_pi,
            finiteRegisterEcho_phase_neg_pi]
      · simp [finiteRegisterEchoResidual, hij, hp, hs, radialEnergyPhase]

/-- The residual phase is independent of every bit of the input word,
including all spectator bits. It is a product of scalar signs over
unordered pairs, rather than a pairwise cancellation of half phases. -/
theorem finiteRegisterEchoResidual_globalPhase (n : ℕ)
    (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (w : Fin (n + 1) → Bool) :
    radialEnergyPhase (Real.pi *
      ((∑ i, ∑ j, finiteRegisterEchoResidual n v a b w i j) / 2)) 1 =
      ∏ i, ∏ j, if i < j then
        if ((i = a ∧ j = b) ∨ (i = b ∧ j = a)) ∨
          (i ≠ a ∧ i ≠ b ∧ j ≠ a ∧ j ≠ b) then -1 else 1
        else 1 := by
  classical
  rw [finiteRegisterEcho_halfSum n (finiteRegisterEchoResidual n v a b w)
    (finiteRegisterEchoResidual_symm n v a b w)
    (fun i => by simp [finiteRegisterEchoResidual])]
  simp only [Finset.mul_sum, finiteRegisterEcho_phase_sum]
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j _
  by_cases hij : i < j
  · simp [hij, ne_of_lt hij, finiteRegisterEchoResidual_pairPhase]
  · simp [hij, radialEnergyPhase]


/-! ## Exact selective phase of the four radial intervals -/

@[expose] def finiteRegisterEchoAccumulatedEnergy (n : ℕ) (J τ Q : ℝ)
    (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (w : Fin (n + 1) → Bool) : ℝ :=
  τ * finiteRegisterLogicalRadialWeight n J v w +
    (Q - τ) * finiteRegisterLogicalRadialWeight n J v
      (finiteRegisterEchoFlip n a w) +
    τ * finiteRegisterLogicalRadialWeight n J v
      (finiteRegisterEchoFlip n b (finiteRegisterEchoFlip n a w)) +
    (Q - τ) * finiteRegisterLogicalRadialWeight n J v
      (finiteRegisterEchoFlip n b w)

theorem finiteRegisterEcho_selectedSum (n : ℕ) (a b : Fin (n + 1))
    (hab : a ≠ b) (x : ℝ) :
    (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
      if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then x else 0) = 2 * x := by
  classical
  have he (i j : Fin (n + 1)) :
      (if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then x else 0) =
      (if i = a then (if j = b then x else 0) else 0) +
      (if i = b then (if j = a then x else 0) else 0) := by
    by_cases hia : i = a <;> by_cases hib : i = b <;>
      by_cases hja : j = a <;> by_cases hjb : j = b <;>
      simp_all
  simp_rw [he, Finset.sum_add_distrib]
  have hsingle (c d : Fin (n + 1)) :
      (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        if i = c then (if j = d then x else 0) else 0) = x := by
    calc
      _ = ∑ j : Fin (n + 1), ∑ i : Fin (n + 1),
          if i = c then (if j = d then x else 0) else 0 := Finset.sum_comm
      _ = x := by simp
  rw [hsingle a b, hsingle b a]
  ring

theorem finiteRegisterEcho_energy_short (n : ℕ) (J τ : ℝ) (hJ : J ≠ 0)
    (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1)) (hab : a ≠ b)
    (w : Fin (n + 1) → Bool) :
    finiteRegisterEchoAccumulatedEnergy n J τ (Real.pi / (2 * J)) v a b w =
      4 * τ * radialLogicalWeight J (v a) (v b) (w a,w b) +
        Real.pi * ((∑ i, ∑ j, finiteRegisterEchoResidual n v a b w i j) / 2) := by
  classical
  unfold finiteRegisterEchoAccumulatedEnergy
  rw [finiteRegisterEcho_energy n J τ (Real.pi / (2 * J)) v a b hab w]
  have hp : 2 * (Real.pi / (2 * J)) * J = Real.pi := by
    field_simp
  let x := 4 * τ * radialLogicalWeight J (v a) (v b) (w a,w b)
  have he (i j : Fin (n + 1)) :
      (if i = j then 0 else
        (if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then
          4 * τ - 2 * (Real.pi / (2 * J))
        else if i ≠ a ∧ i ≠ b ∧ j ≠ a ∧ j ≠ b then
          2 * (Real.pi / (2 * J)) else 0) *
          radialLogicalWeight J (v i) (v j) (w i,w j)) =
      (if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then x else 0) +
        Real.pi * finiteRegisterEchoResidual n v a b w i j := by
    by_cases hij : i = j
    · subst j
      have hn : ¬ ((i = a ∧ i = b) ∨ (i = b ∧ i = a)) := by
        rintro (⟨ha,hb⟩ | ⟨hb,ha⟩)
        · exact hab (ha.symm.trans hb)
        · exact hab (ha.symm.trans hb)
      simp [finiteRegisterEchoResidual, hn]
    · by_cases hsel : (i = a ∧ j = b) ∨ (i = b ∧ j = a)
      · rcases hsel with ⟨hi,hj⟩ | ⟨hi,hj⟩
        · subst i
          subst j
          simp [finiteRegisterEchoResidual, hab, x, radialLogicalWeight]
          linear_combination
            (-radialParity (v a).val * radialParity (v b).val *
              radialRingSign (w a) * radialRingSign (w b)) * hp
        · subst i
          subst j
          simp [finiteRegisterEchoResidual, hab, Ne.symm hab, x, radialLogicalWeight]
          linear_combination
            (-radialParity (v a).val * radialParity (v b).val *
              radialRingSign (w a) * radialRingSign (w b)) * hp
      · by_cases hs : i ≠ a ∧ i ≠ b ∧ j ≠ a ∧ j ≠ b
        · simp [hij, hsel, hs, finiteRegisterEchoResidual, radialLogicalWeight]
          linear_combination
            (radialParity (v i).val * radialParity (v j).val *
              radialRingSign (w i) * radialRingSign (w j)) * hp
        · simp [hij, hsel, hs, finiteRegisterEchoResidual]
  simp_rw [he, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [finiteRegisterEcho_selectedSum n a b hab x]
  dsimp [x]
  ring

/-- A fixed unit-modulus residual phase, defined using one reference
word. The verified pair product shows it is independent of that word. -/
@[expose] def finiteRegisterEchoScalar (n : ℕ)
    (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1)) : ℂ :=
  radialEnergyPhase (Real.pi *
    ((∑ i, ∑ j, finiteRegisterEchoResidual n v a b (fun _ => false) i j) / 2)) 1

theorem finiteRegisterEchoScalar_norm (n : ℕ)
    (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1)) :
    ‖finiteRegisterEchoScalar n v a b‖ = 1 :=
  radialEnergyPhase_norm _ _

theorem finiteRegisterEchoScalar_eq (n : ℕ)
    (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (w : Fin (n + 1) → Bool) :
    radialEnergyPhase (Real.pi *
      ((∑ i, ∑ j, finiteRegisterEchoResidual n v a b w i j) / 2)) 1 =
      finiteRegisterEchoScalar n v a b := by
  unfold finiteRegisterEchoScalar
  rw [finiteRegisterEchoResidual_globalPhase, finiteRegisterEchoResidual_globalPhase]

/-- At the shorter complementary duration, the four radial
interaction phases implement exactly the selected ZZ phase up to a
single unit-modulus scalar. This is a word-level interaction-picture
identity, not yet the full switched physical control theorem. -/
theorem finiteRegisterEcho_selectivePhase (n : ℕ) (J τ : ℝ) (hJ : J ≠ 0)
    (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1)) (hab : a ≠ b)
    (w : Fin (n + 1) → Bool) :
    radialEnergyPhase
      (finiteRegisterEchoAccumulatedEnergy n J τ (Real.pi / (2 * J)) v a b w) 1 =
      finiteRegisterEchoScalar n v a b *
        radialEnergyPhase (4 * τ * radialLogicalWeight J (v a) (v b) (w a,w b)) 1 := by
  rw [finiteRegisterEcho_energy_short n J τ hJ v a b hab w,
    finiteRegisterEcho_phase_add, finiteRegisterEchoScalar_eq]
  exact mul_comm _ _


/-! ## Arbitrary-angle programming with nonnegative durations -/

/-- Reduce any signed angle modulo π, using only a nonnegative
radial duration strictly below π/(4J). -/
theorem finiteRegisterEcho_angleReduction (J θ : ℝ) (hJ : 0 < J) :
    ∃ (τ : ℝ) (k : ℤ), 0 ≤ τ ∧ τ < Real.pi / (4 * J) ∧
      4 * J * τ = θ - (k : ℝ) * Real.pi := by
  let k : ℤ := Int.floor (θ / Real.pi)
  let τ : ℝ := (θ - (k : ℝ) * Real.pi) / (4 * J)
  have hlo : (k : ℝ) ≤ θ / Real.pi := Int.floor_le _
  have hhi : θ / Real.pi < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hl := (le_div_iff₀ Real.pi_pos).mp hlo
  have hh := (div_lt_iff₀ Real.pi_pos).mp hhi
  have hd : 0 < 4 * J := by positivity
  refine ⟨τ,k,?_,?_,?_⟩
  · exact div_nonneg (sub_nonneg.mpr hl) hd.le
  · change (θ - (k : ℝ) * Real.pi) / (4 * J) < Real.pi / (4 * J)
    apply (div_lt_div_iff_of_pos_right hd).2
    linarith
  · dsimp [τ]
    field_simp

theorem finiteRegisterEcho_integerPeriod (k : ℤ) :
    radialEnergyPhase (2 * (k : ℝ) * Real.pi) 1 = 1 := by
  simp only [radialEnergyPhase, ← Complex.exp_eq_exp_ℂ,
    Complex.ofReal_one]
  push_cast
  rw [show (1 : ℂ) * (-Complex.I) * (2 * (k : ℂ) * (Real.pi : ℂ)) =
    ((-k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I (-k)

theorem finiteRegisterEcho_integerHalfPeriod (k : ℤ) :
    radialEnergyPhase ((k : ℝ) * Real.pi) 1 =
      radialEnergyPhase (-(k : ℝ) * Real.pi) 1 := by
  calc
    _ = radialEnergyPhase (-(k : ℝ) * Real.pi +
          2 * (k : ℝ) * Real.pi) 1 := by congr 1; ring
    _ = _ := by
      rw [finiteRegisterEcho_phase_add, finiteRegisterEcho_integerPeriod, mul_one]

/-- Every sign of an integer multiple of π produces the same scalar. -/
theorem finiteRegisterEcho_integerSignedPhase (k : ℤ) (s : ℝ)
    (hs : s = 1 ∨ s = -1) :
    radialEnergyPhase (-(k : ℝ) * Real.pi * s) 1 =
      radialEnergyPhase (-(k : ℝ) * Real.pi) 1 := by
  rcases hs with h | h
  · rw [h, mul_one]
  · rw [h, show -(k : ℝ) * Real.pi * (-1) = (k : ℝ) * Real.pi by ring]
    exact finiteRegisterEcho_integerHalfPeriod k

theorem finiteRegisterEcho_ringProduct_cases (b c : Bool) :
    radialRingSign b * radialRingSign c = 1 ∨
      radialRingSign b * radialRingSign c = -1 := by
  cases b <;> cases c <;> norm_num [radialRingSign]

theorem finiteRegisterEcho_centerProduct_cases (v w : Vertex) :
    radialParity v.val * radialParity w.val = 1 ∨
      radialParity v.val * radialParity w.val = -1 := by
  rcases radialParity_cases v.val with hv | hv <;>
    rcases radialParity_cases w.val with hw | hw <;> norm_num [hv,hw]

/-- The selected angle is programmable for every real φ. The same
duration and scalar apply to all words, with no negative intervals.
The four radial intervals sum to π/J. The finite local gate clock
and exchange encodings are handled separately. -/
theorem finiteRegisterEcho_arbitraryAngle (n : ℕ) (J φ : ℝ) (hJ : 0 < J)
    (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1)) (hab : a ≠ b) :
    ∃ (τ : ℝ) (z : ℂ), 0 ≤ τ ∧ τ < Real.pi / (4 * J) ∧
      0 ≤ Real.pi / (2 * J) - τ ∧
      τ + (Real.pi / (2 * J) - τ) + τ + (Real.pi / (2 * J) - τ) =
        Real.pi / J ∧ ‖z‖ = 1 ∧
      ∀ w : Fin (n + 1) → Bool,
        radialEnergyPhase
          (finiteRegisterEchoAccumulatedEnergy n J τ (Real.pi / (2 * J)) v a b w) 1 =
          z * radialEnergyPhase (φ * radialRingSign (w a) * radialRingSign (w b)) 1 := by
  let p := radialParity (v a).val * radialParity (v b).val
  have hp : p = 1 ∨ p = -1 := finiteRegisterEcho_centerProduct_cases (v a) (v b)
  obtain ⟨τ,k,hτ,hlt,ha⟩ := finiteRegisterEcho_angleReduction J (p * φ) hJ
  let z := finiteRegisterEchoScalar n v a b *
    radialEnergyPhase (-(k : ℝ) * Real.pi) 1
  have hbound : Real.pi / (4 * J) ≤ Real.pi / (2 * J) := by
    have h : Real.pi / (2 * J) = 2 * (Real.pi / (4 * J)) := by
      field_simp
      <;> ring
    rw [h]
    have hn : 0 ≤ Real.pi / (4 * J) := by positivity
    linarith
  refine ⟨τ,z,hτ,hlt,sub_nonneg.mpr (hlt.le.trans hbound),?_,?_,?_⟩
  · field_simp
    <;> ring
  · dsimp [z]
    rw [norm_mul, finiteRegisterEchoScalar_norm, radialEnergyPhase_norm, mul_one]
  · intro w
    let s := radialRingSign (w a) * radialRingSign (w b)
    have hs : s = 1 ∨ s = -1 := finiteRegisterEcho_ringProduct_cases (w a) (w b)
    have hps : p * s = 1 ∨ p * s = -1 := by
      rcases hp with h | h <;> rcases hs with h' | h' <;> norm_num [h,h']
    have he : 4 * τ * radialLogicalWeight J (v a) (v b) (w a,w b) =
        φ * s + (-(k : ℝ) * Real.pi * (p * s)) := by
      calc
        _ = (4 * J * τ) * (p * s) := by
          dsimp [p,s]
          unfold radialLogicalWeight
          ring
        _ = _ := by
          rw [ha]
          rcases hp with h | h <;> rw [h] <;> ring
    rw [finiteRegisterEcho_selectivePhase n J τ hJ.ne' v a b hab w, he,
      finiteRegisterEcho_phase_add, finiteRegisterEcho_integerSignedPhase k (p * s) hps]
    dsimp [z,s]
    rw [show φ * (radialRingSign (w a) * radialRingSign (w b)) =
      φ * radialRingSign (w a) * radialRingSign (w b) by ring]
    ring


/-! ## Physical radial intervals in every statistics sector -/

theorem naturalFiniteRadialHamiltonian_orthogonal_invariant (n : ℕ) (J : ℝ)
    (v : Fin (n + 1) → Vertex) (hr : ∀ i, 4 < ‖position (v i)‖)
    (hv : ∀ i, ∀ m ∈ centralRecurrenceLifts,
      Admitted (m + (v i).val) ↔ Admitted m)
    (g : NaturalFiniteRegisterHilbert n)
    (hg : g ∈ (registerFinitePlane n (fun j => naturalRegisterRing (v j)))ᗮ) :
    naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v) g ∈
      (registerFinitePlane n (fun j => naturalRegisterRing (v j)))ᗮ :=
  registerInvariant_orthogonal _
    (fun x y => (naturalParallelRadialHamiltonian_selfAdjoint n J _).isSymmetric x y) _
    (naturalFiniteRadialHamiltonian_invariant n J v hr hv) g hg

theorem naturalFiniteRadialPropagator_mem_norm (n : ℕ) (J t : ℝ)
    (v : Fin (n + 1) → Vertex) (hr : ∀ i, 4 < ‖position (v i)‖)
    (hv : ∀ i, ∀ m ∈ centralRecurrenceLifts,
      Admitted (m + (v i).val) ↔ Admitted m)
    (g : NaturalFiniteRegisterHilbert n)
    (hg : g ∈ registerFinitePlane n (fun j => naturalRegisterRing (v j))) :
    registerPropagator (naturalParallelRadialHamiltonian n J
      (finiteRegisterRadialRange n v)) t g ∈
      registerFinitePlane n (fun j => naturalRegisterRing (v j)) ∧
    ‖registerPropagator (naturalParallelRadialHamiltonian n J
      (finiteRegisterRadialRange n v)) t g‖ = ‖g‖ := by
  constructor
  · exact registerPropagator_mem _ _ (registerFinitePlane_closed n _)
      (naturalFiniteRadialHamiltonian_invariant n J v hr hv) _ hg t
  · rw [registerPropagator_norm _ (naturalParallelRadialHamiltonian_selfAdjoint n J _)]

theorem naturalFiniteRadialExchange_mem_norm (fermionic : Bool) (n : ℕ) (J t : ℝ)
    (v : Fin (n + 1) → Vertex) (hr : ∀ i, 4 < ‖position (v i)‖)
    (hv : ∀ i, ∀ m ∈ centralRecurrenceLifts,
      Admitted (m + (v i).val) ↔ Admitted m)
    (g : NaturalFiniteRegisterHilbert n)
    (hg : g ∈ naturalFiniteExchangePlane fermionic n v) :
    registerPropagator (naturalParallelRadialHamiltonian n J
      (finiteRegisterRadialRange n v)) t g ∈ naturalFiniteExchangePlane fermionic n v ∧
    ‖registerPropagator (naturalParallelRadialHamiltonian n J
      (finiteRegisterRadialRange n v)) t g‖ = ‖g‖ := by
  constructor
  · rw [← naturalFiniteExchangePlane_map] at hg
    obtain ⟨f,hf,rfl⟩ := hg
    change registerPropagator (naturalParallelRadialHamiltonian n J
      (finiteRegisterRadialRange n v)) t (registerFiniteExchange fermionic n f) ∈
        naturalFiniteExchangePlane fermionic n v
    rw [naturalParallelRadialPropagator_exchange fermionic n J
      (finiteRegisterRadialRange n v) f t]
    exact naturalFiniteExchange_mem fermionic n v _
      (naturalFiniteRadialPropagator_mem_norm n J t v hr hv f hf).1
  · rw [registerPropagator_norm _ (naturalParallelRadialHamiltonian_selfAdjoint n J _)]

theorem naturalFiniteRadialPropagator_occupation (n : ℕ) (J t : ℝ)
    (S : Finset Vertex)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts,
        m + v.val ≠ k + w.val)
    (v : Fin (n + 1) → Vertex) (hS : ∀ j, v j ∈ S)
    (hinj : Function.Injective v) (hr : ∀ i, 4 < ‖position (v i)‖)
    (hv : ∀ i, ∀ m ∈ centralRecurrenceLifts,
      Admitted (m + (v i).val) ↔ Admitted m)
    (g : NaturalFiniteRegisterHilbert n)
    (hg : g ∈ registerFinitePlane n (fun j => naturalRegisterRing (v j)))
    (x : RegisterNonemptyCoordinates Vertex n)
    (hx : registerPropagator (naturalParallelRadialHamiltonian n J
      (finiteRegisterRadialRange n v)) t g x ≠ 0) :
    ∀ j, ∃! k, naturalRegisterCell (v j) (registerCoordinates n x k) :=
  naturalFinitePlane_occupation n S hd v hS hinj _
    (naturalFiniteRadialPropagator_mem_norm n J t v hr hv g hg).1 x hx

theorem naturalFiniteRadialExchange_occupation (fermionic : Bool) (n : ℕ) (J t : ℝ)
    (S : Finset Vertex)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts,
        m + v.val ≠ k + w.val)
    (v : Fin (n + 1) → Vertex) (hS : ∀ j, v j ∈ S)
    (hinj : Function.Injective v) (hr : ∀ i, 4 < ‖position (v i)‖)
    (hv : ∀ i, ∀ m ∈ centralRecurrenceLifts,
      Admitted (m + (v i).val) ↔ Admitted m)
    (g : NaturalFiniteRegisterHilbert n)
    (hg : g ∈ naturalFiniteExchangePlane fermionic n v)
    (x : RegisterNonemptyCoordinates Vertex n)
    (hx : registerPropagator (naturalParallelRadialHamiltonian n J
      (finiteRegisterRadialRange n v)) t g x ≠ 0) :
    ∀ j, ∃! k, naturalRegisterCell (v j) (registerCoordinates n x k) :=
  naturalFiniteExchange_occupation fermionic n S hd v hS hinj _
    (naturalFiniteRadialExchange_mem_norm fermionic n J t v hr hv g hg).1 x hx

/-! ## Physical free reference and radial interaction phase -/

theorem finiteRegisterEcho_phase_time (E t : ℝ) :
    radialEnergyPhase E t = radialEnergyPhase (t * E) 1 := by
  unfold radialEnergyPhase
  congr 1
  push_cast
  ring

theorem finiteRegisterEcho_phase_add_time (E s t : ℝ) :
    radialEnergyPhase E (s + t) = radialEnergyPhase E s * radialEnergyPhase E t := by
  rw [finiteRegisterEcho_phase_time E (s + t), finiteRegisterEcho_phase_time E s,
    finiteRegisterEcho_phase_time E t, add_mul, finiteRegisterEcho_phase_add]

theorem naturalFiniteFreePropagator_basis (n : ℕ) (t : ℝ)
    (v : Fin (n + 1) → Vertex) (hr : ∀ i, 4 < ‖position (v i)‖)
    (hv : ∀ i, ∀ m ∈ centralRecurrenceLifts,
      Admitted (m + (v i).val) ↔ Admitted m)
    (w : Fin (n + 1) → Bool) :
    naturalFreeRegisterPropagator n ∅ t
      (registerFiniteBasis n (fun j => naturalRegisterRing (v j)) w) =
      radialEnergyPhase (∑ j, radialRingEnergy (w j)) t •
        registerFiniteBasis n (fun j => naturalRegisterRing (v j)) w := by
  unfold naturalFreeRegisterPropagator
  apply registerPropagator_eigen
  exact parallelRegister_free_eigen _ n _ _ (fun j =>
    radialRegisterRing_eigen _ (hr j) (hv j) (w j))

/-- The actual radial interval equals free evolution times the
diagonal interaction on every coherent encoded input. -/
theorem naturalFiniteRadialPropagator_relative (n : ℕ) (J t : ℝ)
    (v : Fin (n + 1) → Vertex) (hr : ∀ i, 4 < ‖position (v i)‖)
    (hv : ∀ i, ∀ m ∈ centralRecurrenceLifts,
      Admitted (m + (v i).val) ↔ Admitted m)
    (c : (Fin (n + 1) → Bool) → ℂ) :
    registerPropagator (naturalParallelRadialHamiltonian n J
      (finiteRegisterRadialRange n v)) t
      (∑ w, c w • registerFiniteBasis n (fun j => naturalRegisterRing (v j)) w) =
    naturalFreeRegisterPropagator n ∅ t
      (∑ w, (c w * radialEnergyPhase (finiteRegisterLogicalRadialWeight n J v w) t) •
        registerFiniteBasis n (fun j => naturalRegisterRing (v j)) w) := by
  rw [naturalFiniteRadialPropagator_superposition n J t v hr hv]
  simp only [map_sum, map_smul, naturalFiniteFreePropagator_basis n t v hr hv]
  apply Finset.sum_congr rfl
  intro w _
  simp only [smul_smul, finiteRegisterRadialEnergy]
  rw [finiteRegisterEcho_phase_time ( (∑ j, radialRingEnergy (w j)) +
      finiteRegisterLogicalRadialWeight n J v w) t,
    mul_add, finiteRegisterEcho_phase_add,
    ← finiteRegisterEcho_phase_time, ← finiteRegisterEcho_phase_time]
  congr 1
  ring


/-! ## Common clock for finite-duration local inversions -/

/-- The zero-control reference is independent of the set of occupied
centers, even on the full physical Hilbert space. -/
theorem naturalFiniteFreePropagator_centerSet (n : ℕ) (S : Finset Vertex) (t : ℝ) :
    naturalFreeRegisterPropagator n S t = naturalFreeRegisterPropagator n ∅ t := by
  have he : naturalFamilyHamiltonian S (fun _ => 0) (fun _ => 0) =
      naturalFamilyHamiltonian ∅ (fun _ => 0) (fun _ => 0) := by
    have hz (v : Vertex) : naturalRemotePerturbation v.val 0 0 = 0 := by
      apply ContinuousLinearMap.ext
      intro x
      change (0 : ℝ) • (naturalRemoteOnsiteControl v.val x) +
        (0 : ℝ) • (naturalRemoteMatchingControl v.val x) = (0 : TileHilbert Vertex)
      simp only [zero_smul, add_zero]
    simp only [naturalFamilyHamiltonian, hz, Finset.sum_const_zero, add_zero]
  unfold naturalFreeRegisterPropagator naturalComplexFamilyHamiltonian
  rw [he]

theorem finiteRegisterEcho_phase_coordinated (E t : ℝ) :
    radialEnergyPhase E t = coordinatedPhase (-E * t) := by
  simp only [radialEnergyPhase, coordinatedPhase, ← Complex.exp_eq_exp_ℂ]
  congr 1
  push_cast
  ring

/-- The free matrix in theorem 18 and the radial energy phases in
the ring basis have exactly the same common energy convention. -/
theorem finiteRegisterEcho_freeMatrix_ring (t : ℝ) (b : Bool) :
    coordinatedApplyPair (naturalFreeMatrix t)
      (naturalRingCoefficients b).1 (naturalRingCoefficients b).2 =
    (radialEnergyPhase (radialRingEnergy b) t * (naturalRingCoefficients b).1,
      radialEnergyPhase (radialRingEnergy b) t * (naturalRingCoefficients b).2) := by
  have h : naturalPulseEnergy + (-1 / 16) = radialRingEnergy false := by
    simp [naturalPulseEnergy, radialRingEnergy] <;> ring
  have h' : naturalPulseEnergy = radialRingEnergy true := by
    simp [naturalPulseEnergy, radialRingEnergy]
  unfold naturalFreeMatrix naturalXAxisMatrix
  dsimp only
  rw [h,h']
  cases b <;> apply Prod.ext <;>
    simp [coordinatedApplyPair, naturalRingCoefficients,
      finiteRegisterEcho_phase_coordinated] <;> ring

/-- A ring-basis X is diagonal in the dark/bright coefficient basis. -/
@[expose] def finiteRegisterEchoFlipMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, -1]

theorem finiteRegisterEchoFlipMatrix_unitary :
    finiteRegisterEchoFlipMatrix.conjTranspose * finiteRegisterEchoFlipMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [finiteRegisterEchoFlipMatrix, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply]

theorem finiteRegisterEchoFlipMatrix_ring (b : Bool) :
    coordinatedApplyPair finiteRegisterEchoFlipMatrix
      (naturalRingCoefficients b).1 (naturalRingCoefficients b).2 =
      naturalRingCoefficients (!b) := by
  cases b <;> apply Prod.ext <;>
    simp [finiteRegisterEchoFlipMatrix, coordinatedApplyPair, naturalRingCoefficients]

/-- At elapsed clock time s, request F(s) U F(s)† from the existing
three-pulse local gate. The radial intervals themselves are diagonal
and require no conjugation. -/
@[expose] def finiteRegisterEchoClockMatrix (s : ℝ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  naturalFreeMatrix s * U * (naturalFreeMatrix s).conjTranspose

theorem finiteRegisterEchoClockMatrix_unitary (s : ℝ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hu : U.conjTranspose * U = 1) :
    (finiteRegisterEchoClockMatrix s U).conjTranspose *
      finiteRegisterEchoClockMatrix s U = 1 := by
  have hf := naturalFreeMatrix_unitary s
  have hf' : naturalFreeMatrix s * (naturalFreeMatrix s).conjTranspose = 1 := by
    have ht : (naturalFreeMatrix s).transpose = naturalFreeMatrix s := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    have hct : ((naturalFreeMatrix s).conjTranspose).transpose =
        (naturalFreeMatrix s).conjTranspose := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M.transpose) hf
    simpa only [Matrix.transpose_mul, ht, hct, Matrix.transpose_one] using h
  unfold finiteRegisterEchoClockMatrix
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc
    _ = naturalFreeMatrix s * (U.conjTranspose *
        (((naturalFreeMatrix s).conjTranspose * naturalFreeMatrix s) * U)) *
          (naturalFreeMatrix s).conjTranspose := by noncomm_ring
    _ = 1 := by rw [hf, one_mul, hu, mul_one, hf']

theorem finiteRegisterEchoClockMatrix_intertwine (s : ℝ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) :
    finiteRegisterEchoClockMatrix s U * naturalFreeMatrix s =
      naturalFreeMatrix s * U := by
  unfold finiteRegisterEchoClockMatrix
  rw [mul_assoc, naturalFreeMatrix_unitary, mul_one]

/-- The requested local inversion maps the already freely evolved
ring coefficients to those of the flipped word at the same clock. -/
theorem finiteRegisterEchoClockFlip_ring (s : ℝ) (b : Bool) :
    coordinatedApplyPair (finiteRegisterEchoClockMatrix s finiteRegisterEchoFlipMatrix)
      (coordinatedApplyPair (naturalFreeMatrix s)
        (naturalRingCoefficients b).1 (naturalRingCoefficients b).2).1
      (coordinatedApplyPair (naturalFreeMatrix s)
        (naturalRingCoefficients b).1 (naturalRingCoefficients b).2).2 =
    coordinatedApplyPair (naturalFreeMatrix s)
      (naturalRingCoefficients (!b)).1 (naturalRingCoefficients (!b)).2 := by
  rw [coordinatedApplyPair_mul, finiteRegisterEchoClockMatrix_intertwine,
    ← coordinatedApplyPair_mul, finiteRegisterEchoFlipMatrix_ring]

/-- Full-space free evolution on the ring words uses the same phase
for any certified family and for any elapsed time, not just at 3. -/
theorem naturalFiniteFreePropagator_basis_family (n : ℕ) (S : Finset Vertex) (t : ℝ)
    (v : Fin (n + 1) → Vertex) (hr : ∀ i, 4 < ‖position (v i)‖)
    (hv : ∀ i, ∀ m ∈ centralRecurrenceLifts,
      Admitted (m + (v i).val) ↔ Admitted m)
    (w : Fin (n + 1) → Bool) :
    naturalFreeRegisterPropagator n S t
      (registerFiniteBasis n (fun j => naturalRegisterRing (v j)) w) =
      radialEnergyPhase (∑ j, radialRingEnergy (w j)) t •
        registerFiniteBasis n (fun j => naturalRegisterRing (v j)) w := by
  rw [naturalFiniteFreePropagator_centerSet, naturalFiniteFreePropagator_basis n t v hr hv]


/-! ## Physical clock-corrected local blocks -/

theorem finiteRegisterEchoFlip_involutive (n : ℕ) (a : Fin (n + 1)) :
    Function.Involutive (finiteRegisterEchoFlip n a) := by
  intro w
  funext k
  by_cases h : k = a <;> simp [finiteRegisterEchoFlip, h]

theorem finiteRegisterEchoFlip_commute (n : ℕ) (a b : Fin (n + 1))
    (w : Fin (n + 1) → Bool) :
    finiteRegisterEchoFlip n a (finiteRegisterEchoFlip n b w) =
      finiteRegisterEchoFlip n b (finiteRegisterEchoFlip n a w) := by
  funext k
  unfold finiteRegisterEchoFlip
  split_ifs <;> simp

/-- At the target cell the old free phase times the requested gate
factor is the new free phase times the flipped ring mode. -/
theorem finiteRegisterEchoClockFlip_factor (v : Vertex) (s : ℝ) (b : Bool) :
    radialEnergyPhase (radialRingEnergy b) s •
      naturalSelectedGateFactor v v
        (finiteRegisterEchoClockMatrix s finiteRegisterEchoFlipMatrix)
        (naturalRingCoefficients b) =
    radialEnergyPhase (radialRingEnergy (!b)) s • naturalRegisterRing v (!b) := by
  have h := finiteRegisterEchoClockFlip_ring s b
  rw [finiteRegisterEcho_freeMatrix_ring s b,
    finiteRegisterEcho_freeMatrix_ring s (!b)] at h
  simp only [coordinatedApplyPair_scale_input] at h
  have he := congrArg (naturalRegisterState v) h
  rw [naturalRegisterState_phase, naturalRegisterState_phase,
    naturalRingCoefficients_state v (!b)] at he
  simpa [naturalSelectedGateFactor] using he

/-- The gate-only vector on clock-evolved coefficients is the
clock-evolved flipped register, including all spectator phases. -/
theorem finiteRegisterEchoClockFlip_vector (n : ℕ)
    (v : Fin (n + 1) → Vertex) (hinj : Function.Injective v)
    (a : Fin (n + 1)) (s : ℝ) (c : (Fin (n + 1) → Bool) → ℂ) :
    naturalSelectedGateVector n v (v a)
      (finiteRegisterEchoClockMatrix s finiteRegisterEchoFlipMatrix)
      (fun w => c w * radialEnergyPhase (∑ k, radialRingEnergy (w k)) s) =
    ∑ w, (c w * radialEnergyPhase
      (∑ k, radialRingEnergy (finiteRegisterEchoFlip n a w k)) s) •
      registerFiniteBasis n (fun k => naturalRegisterRing (v k))
        (finiteRegisterEchoFlip n a w) := by
  classical
  unfold naturalSelectedGateVector
  apply Finset.sum_congr rfl
  intro w _
  rw [← smul_smul, ← smul_smul, parallelEnergyPhase_sum, parallelEnergyPhase_sum,
    ← registerNonemptyProduct_phase]
  unfold registerFiniteBasis
  rw [← registerNonemptyProduct_phase]
  apply congrArg (fun g : NaturalFiniteRegisterHilbert n => c w • g)
  apply congrArg (registerNonemptyProduct n)
  funext k
  by_cases h : k = a
  · subst k
    simp only [finiteRegisterEchoFlip, if_pos rfl]
    exact finiteRegisterEchoClockFlip_factor (v a) s (w a)
  · have hne : v k ≠ v a := fun e => h (hinj e)
    rw [naturalSelectedGateFactor_spectator _ _ _ _ hne,
      naturalRingCoefficients_state]
    simp [finiteRegisterEchoFlip, h]

/-- One actual bounded local block of length three effects the
interaction-picture bit inversion at any elapsed clock time.
Parameters and the scalar are independent of every coherent input.
The same physical pulse also acts on the two exchange encodings. -/
theorem naturalFiniteEchoClockFlip_block (n : ℕ) (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ m ∈ centralRecurrenceLifts, Admitted (m + v.val) ↔ Admitted m)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts,
        m + v.val ≠ k + w.val)
    (v : Fin (n + 1) → Vertex) (hv : ∀ j, v j ∈ S)
    (hinj : Function.Injective v) (a : Fin (n + 1)) (s : ℝ) :
    ∃ p θ q : ℝ, ∃ z : ℂ, |p| ≤ Real.pi ∧ |q| ≤ Real.pi ∧
      0 ≤ θ ∧ θ ≤ Real.pi / 2 ∧ ‖z‖ = 1 ∧
      (∀ c : (Fin (n + 1) → Bool) → ℂ,
        naturalSelectedRegisterProtocol n S (v a) p θ q
          (naturalFreeRegisterPropagator n S s
            (∑ w, c w • registerFiniteBasis n (fun k => naturalRegisterRing (v k)) w)) 3 =
        z • naturalFreeRegisterPropagator n S (s + 3)
          (∑ w, c w • registerFiniteBasis n (fun k => naturalRegisterRing (v k))
            (finiteRegisterEchoFlip n a w))) ∧
      (∀ fermionic : Bool, ∀ c : (Fin (n + 1) → Bool) → ℂ,
        naturalSelectedRegisterProtocol n S (v a) p θ q
          (registerFiniteExchange fermionic n
            (naturalFreeRegisterPropagator n S s
              (∑ w, c w • registerFiniteBasis n (fun k => naturalRegisterRing (v k)) w))) 3 =
        z • registerFiniteExchange fermionic n
          (naturalFreeRegisterPropagator n S (s + 3)
            (∑ w, c w • registerFiniteBasis n (fun k => naturalRegisterRing (v k))
              (finiteRegisterEchoFlip n a w)))) ∧
      (∀ f : NaturalFiniteRegisterHilbert n,
        f ∈ registerFinitePlane n (fun k => naturalRegisterRing (v k)) →
        ∀ t : ℝ, naturalSelectedRegisterProtocol n S (v a) p θ q f t ∈
          registerFinitePlane n (fun k => naturalRegisterRing (v k)) ∧
          ‖naturalSelectedRegisterProtocol n S (v a) p θ q f t‖ = ‖f‖) ∧
      (∀ fermionic : Bool, ∀ f : NaturalFiniteRegisterHilbert n,
        f ∈ naturalFiniteExchangePlane fermionic n v →
        ∀ t : ℝ, naturalSelectedRegisterProtocol n S (v a) p θ q f t ∈
          naturalFiniteExchangePlane fermionic n v ∧
          ‖naturalSelectedRegisterProtocol n S (v a) p θ q f t‖ = ‖f‖) := by
  classical
  let U := finiteRegisterEchoClockMatrix s finiteRegisterEchoFlipMatrix
  have hu : U.conjTranspose * U = 1 :=
    finiteRegisterEchoClockMatrix_unitary s _ finiteRegisterEchoFlipMatrix_unitary
  obtain ⟨p, θ, q, z, hpB, hqB, hθ0, hθ1, hz, he, hm, _, hxm⟩ :=
    naturalSelectedRegister_allStatistics_gate_bounded n S hp hd v hv hinj a U hu
  have hr (k : Fin (n + 1)) : 4 < ‖position (v k)‖ := (hp (v k) (hv k)).1
  have hrec (k : Fin (n + 1)) : ∀ m ∈ centralRecurrenceLifts,
      Admitted (m + (v k).val) ↔ Admitted m := (hp (v k) (hv k)).2
  have ho (c : (Fin (n + 1) → Bool) → ℂ) :
      naturalSelectedRegisterProtocol n S (v a) p θ q
        (naturalFreeRegisterPropagator n S s
          (∑ w, c w • registerFiniteBasis n (fun k => naturalRegisterRing (v k)) w)) 3 =
      z • naturalFreeRegisterPropagator n S (s + 3)
        (∑ w, c w • registerFiniteBasis n (fun k => naturalRegisterRing (v k))
          (finiteRegisterEchoFlip n a w)) := by
    have hinput : naturalFreeRegisterPropagator n S s
        (∑ w, c w • registerFiniteBasis n (fun k => naturalRegisterRing (v k)) w) =
        ∑ w, (c w * radialEnergyPhase (∑ k, radialRingEnergy (w k)) s) •
          registerFiniteBasis n (fun k => naturalRegisterRing (v k)) w := by
      simp only [map_sum, map_smul,
        naturalFiniteFreePropagator_basis_family n S s v hr hrec, smul_smul]
    rw [hinput, he]
    dsimp only [U]
    rw [finiteRegisterEchoClockFlip_vector n v hinj a s c]
    congr 1
    simp only [map_sum, map_smul,
      naturalFiniteFreePropagator_basis_family n S 3 v hr hrec,
      naturalFiniteFreePropagator_basis_family n S (s + 3) v hr hrec,
      smul_smul, finiteRegisterEcho_phase_add_time]
    apply Finset.sum_congr rfl
    intro w _
    congr 1
    ring
  refine ⟨p,θ,q,z,hpB,hqB,hθ0,hθ1,hz,ho,?_,hm,hxm⟩
  intro fermionic c
  rw [naturalSelectedRegisterProtocol_exchange, ho c, map_smul]


/-! ## Composition of the eight physical blocks -/

/-- The endpoint of one existing three-pulse local protocol, as an
actual full-space continuous linear operator. -/
@[expose] def finiteRegisterEchoLocalEndpoint (n : ℕ) (S : Finset Vertex)
    (target : Vertex) (p θ q : ℝ) :
    NaturalFiniteRegisterHilbert n →L[ℂ] NaturalFiniteRegisterHilbert n :=
  (registerPropagator (registerNonemptyHamiltonian (naturalSelectedThird S target q) n) 1).comp
    ((registerPropagator (registerNonemptyHamiltonian (naturalSelectedSecond S target θ) n) 1).comp
      (registerPropagator (registerNonemptyHamiltonian (naturalSelectedFirst S target p) n) 1))

theorem finiteRegisterEchoLocalEndpoint_apply (n : ℕ) (S : Finset Vertex)
    (target : Vertex) (p θ q : ℝ) (g : NaturalFiniteRegisterHilbert n) :
    finiteRegisterEchoLocalEndpoint n S target p θ q g =
      naturalSelectedRegisterProtocol n S target p θ q g 3 := by
  unfold naturalSelectedRegisterProtocol registerThreePulse
  rw [if_neg (by norm_num : ¬ (3 : ℝ) ≤ 1),
    if_neg (by norm_num : ¬ (3 : ℝ) ≤ 2), show (3 : ℝ) - 2 = 1 by norm_num]
  rfl

@[expose] def finiteRegisterEchoWord (n : ℕ) (S : Finset Vertex)
    (v : Fin (n + 1) → Vertex) (s : ℝ) (w : Fin (n + 1) → Bool) :
    NaturalFiniteRegisterHilbert n :=
  naturalFreeRegisterPropagator n S s
    (registerFiniteBasis n (fun k => naturalRegisterRing (v k)) w)

theorem finiteRegisterEchoWord_zero (n : ℕ) (S : Finset Vertex)
    (v : Fin (n + 1) → Vertex) (w : Fin (n + 1) → Bool) :
    finiteRegisterEchoWord n S v 0 w =
      registerFiniteBasis n (fun k => naturalRegisterRing (v k)) w := by
  unfold finiteRegisterEchoWord naturalFreeRegisterPropagator
  exact registerPropagator_zero _ _

/-- A radial interval advances the common clock and multiplies the
interaction-picture word by precisely its interaction phase. -/
theorem naturalFiniteEcho_radial_step (n : ℕ) (S : Finset Vertex) (J : ℝ)
    (v : Fin (n + 1) → Vertex) (hr : ∀ i, 4 < ‖position (v i)‖)
    (hv : ∀ i, ∀ m ∈ centralRecurrenceLifts,
      Admitted (m + (v i).val) ↔ Admitted m)
    (s t : ℝ) (w : Fin (n + 1) → Bool) :
    registerPropagator (naturalParallelRadialHamiltonian n J
      (finiteRegisterRadialRange n v)) t (finiteRegisterEchoWord n S v s w) =
    radialEnergyPhase (finiteRegisterLogicalRadialWeight n J v w) t •
      finiteRegisterEchoWord n S v (s + t) w := by
  unfold finiteRegisterEchoWord
  rw [naturalFiniteFreePropagator_basis_family n S s v hr hv,
    map_smul, naturalFiniteRadialPropagator_basis n J t v hr hv,
    naturalFiniteFreePropagator_basis_family n S (s + t) v hr hv]
  simp only [finiteRegisterRadialEnergy, radialEnergyPhase_add,
    finiteRegisterEcho_phase_add_time, smul_smul]
  congr 1
  ring

/-- A bounded local block and its clock-corrected endpoint, with the
same parameters for all inputs and all three statistics. -/
structure FiniteRegisterEchoLocalBlock (n : ℕ) (S : Finset Vertex)
    (v : Fin (n + 1) → Vertex) (a : Fin (n + 1)) (s : ℝ) where
  p : ℝ
  θ : ℝ
  q : ℝ
  z : ℂ
  pBound : |p| ≤ Real.pi
  qBound : |q| ≤ Real.pi
  thetaNonneg : 0 ≤ θ
  thetaBound : θ ≤ Real.pi / 2
  phaseNorm : ‖z‖ = 1
  endpoint : ∀ w : Fin (n + 1) → Bool,
    finiteRegisterEchoLocalEndpoint n S (v a) p θ q
      (finiteRegisterEchoWord n S v s w) =
    z • finiteRegisterEchoWord n S v (s + 3) (finiteRegisterEchoFlip n a w)
  orderedMemNorm : ∀ f : NaturalFiniteRegisterHilbert n,
    f ∈ registerFinitePlane n (fun k => naturalRegisterRing (v k)) →
    ∀ t : ℝ, naturalSelectedRegisterProtocol n S (v a) p θ q f t ∈
      registerFinitePlane n (fun k => naturalRegisterRing (v k)) ∧
      ‖naturalSelectedRegisterProtocol n S (v a) p θ q f t‖ = ‖f‖
  exchangeMemNorm : ∀ fermionic : Bool, ∀ f : NaturalFiniteRegisterHilbert n,
    f ∈ naturalFiniteExchangePlane fermionic n v →
    ∀ t : ℝ, naturalSelectedRegisterProtocol n S (v a) p θ q f t ∈
      naturalFiniteExchangePlane fermionic n v ∧
      ‖naturalSelectedRegisterProtocol n S (v a) p θ q f t‖ = ‖f‖

theorem finiteRegisterEchoLocalBlock_exists (n : ℕ) (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ m ∈ centralRecurrenceLifts, Admitted (m + v.val) ↔ Admitted m)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts,
        m + v.val ≠ k + w.val)
    (v : Fin (n + 1) → Vertex) (hv : ∀ j, v j ∈ S)
    (hinj : Function.Injective v) (a : Fin (n + 1)) (s : ℝ) :
    Nonempty (FiniteRegisterEchoLocalBlock n S v a s) := by
  classical
  obtain ⟨p,θ,q,z,hpB,hqB,hθ0,hθ1,hz,he,_,hm,hxm⟩ :=
    naturalFiniteEchoClockFlip_block n S hp hd v hv hinj a s
  refine ⟨⟨p,θ,q,z,hpB,hqB,hθ0,hθ1,hz,?_,hm,hxm⟩⟩
  intro w
  have hsum (g : (Fin (n + 1) → Bool) → NaturalFiniteRegisterHilbert n) :
      (∑ u, (if u = w then (1 : ℂ) else 0) • g u) = g w := by
    rw [Finset.sum_eq_single w]
    · simp
    · intro u _ hu
      simp [hu]
    · simp
  rw [finiteRegisterEchoLocalEndpoint_apply]
  unfold finiteRegisterEchoWord
  have h := he (fun u => if u = w then 1 else 0)
  rw [hsum, hsum] at h
  exact h

/-- Chronological sequence: radial τ, local a, radial Q-τ,
local b, radial τ, local a, radial Q-τ, local b. All maps act on the
full physical Hilbert space, and each local block lasts three units. -/
@[expose] def finiteRegisterEchoSequence (n : ℕ) (S : Finset Vertex)
    (J τ Q : ℝ) (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (A₁ : FiniteRegisterEchoLocalBlock n S v a τ)
    (A₂ : FiniteRegisterEchoLocalBlock n S v b (τ + 3 + (Q - τ)))
    (A₃ : FiniteRegisterEchoLocalBlock n S v a (τ + 3 + (Q - τ) + 3 + τ))
    (A₄ : FiniteRegisterEchoLocalBlock n S v b (τ + 3 + (Q - τ) + 3 + τ + 3 + (Q - τ))) :
    NaturalFiniteRegisterHilbert n →L[ℂ] NaturalFiniteRegisterHilbert n :=
  let R := registerPropagator (naturalParallelRadialHamiltonian n J
    (finiteRegisterRadialRange n v))
  let L₁ := finiteRegisterEchoLocalEndpoint n S (v a) A₁.p A₁.θ A₁.q
  let L₂ := finiteRegisterEchoLocalEndpoint n S (v b) A₂.p A₂.θ A₂.q
  let L₃ := finiteRegisterEchoLocalEndpoint n S (v a) A₃.p A₃.θ A₃.q
  let L₄ := finiteRegisterEchoLocalEndpoint n S (v b) A₄.p A₄.θ A₄.q
  L₄.comp ((R (Q - τ)).comp (L₃.comp ((R τ).comp
    (L₂.comp ((R (Q - τ)).comp (L₁.comp (R τ)))))))

theorem finiteRegisterEchoAccumulatedEnergy_phase (n : ℕ) (J τ Q : ℝ)
    (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (w : Fin (n + 1) → Bool) :
    radialEnergyPhase (finiteRegisterEchoAccumulatedEnergy n J τ Q v a b w) 1 =
      radialEnergyPhase (finiteRegisterLogicalRadialWeight n J v w) τ *
      radialEnergyPhase (finiteRegisterLogicalRadialWeight n J v
        (finiteRegisterEchoFlip n a w)) (Q - τ) *
      radialEnergyPhase (finiteRegisterLogicalRadialWeight n J v
        (finiteRegisterEchoFlip n b (finiteRegisterEchoFlip n a w))) τ *
      radialEnergyPhase (finiteRegisterLogicalRadialWeight n J v
        (finiteRegisterEchoFlip n b w)) (Q - τ) := by
  unfold finiteRegisterEchoAccumulatedEnergy
  simp only [finiteRegisterEcho_phase_add, ← finiteRegisterEcho_phase_time]

set_option maxHeartbeats 1000000 in
/-- Exact physical endpoint on every word, before choosing the angle.
The four local scalar phases and the accumulated interaction phase
are tracked independently of the common free evolution. -/
theorem finiteRegisterEchoSequence_basis (n : ℕ) (S : Finset Vertex)
    (J τ Q : ℝ) (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (hr : ∀ i, 4 < ‖position (v i)‖)
    (hv : ∀ i, ∀ m ∈ centralRecurrenceLifts,
      Admitted (m + (v i).val) ↔ Admitted m)
    (A₁ : FiniteRegisterEchoLocalBlock n S v a τ)
    (A₂ : FiniteRegisterEchoLocalBlock n S v b (τ + 3 + (Q - τ)))
    (A₃ : FiniteRegisterEchoLocalBlock n S v a (τ + 3 + (Q - τ) + 3 + τ))
    (A₄ : FiniteRegisterEchoLocalBlock n S v b (τ + 3 + (Q - τ) + 3 + τ + 3 + (Q - τ)))
    (w : Fin (n + 1) → Bool) :
    finiteRegisterEchoSequence n S J τ Q v a b A₁ A₂ A₃ A₄
      (registerFiniteBasis n (fun k => naturalRegisterRing (v k)) w) =
    (A₁.z * A₂.z * A₃.z * A₄.z *
      radialEnergyPhase (finiteRegisterEchoAccumulatedEnergy n J τ Q v a b w) 1) •
      finiteRegisterEchoWord n S v (12 + 2 * Q) w := by
  have hw : finiteRegisterEchoFlip n a
      (finiteRegisterEchoFlip n b (finiteRegisterEchoFlip n a w)) =
      finiteRegisterEchoFlip n b w := by
    rw [finiteRegisterEchoFlip_commute n a b,
      finiteRegisterEchoFlip_involutive n a w]
  have hw' : finiteRegisterEchoFlip n b (finiteRegisterEchoFlip n b w) = w :=
    finiteRegisterEchoFlip_involutive n b w
  have ht : τ + 3 + (Q - τ) + 3 + τ + 3 + (Q - τ) + 3 = 12 + 2 * Q := by ring
  simp only [finiteRegisterEchoSequence, ContinuousLinearMap.comp_apply]
  rw [← finiteRegisterEchoWord_zero n S v w]
  simp only [naturalFiniteEcho_radial_step n S J v hr hv, zero_add, map_smul,
    A₁.endpoint, A₂.endpoint, A₃.endpoint, A₄.endpoint, hw, hw', ht, smul_smul]
  rw [finiteRegisterEchoAccumulatedEnergy_phase]
  congr 1
  ring

/-- The basis identity extends by actual full-space linearity to every
coherent superposition, without a separability hypothesis. -/
theorem finiteRegisterEchoSequence_superposition (n : ℕ) (S : Finset Vertex)
    (J τ Q : ℝ) (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (hr : ∀ i, 4 < ‖position (v i)‖)
    (hv : ∀ i, ∀ m ∈ centralRecurrenceLifts,
      Admitted (m + (v i).val) ↔ Admitted m)
    (A₁ : FiniteRegisterEchoLocalBlock n S v a τ)
    (A₂ : FiniteRegisterEchoLocalBlock n S v b (τ + 3 + (Q - τ)))
    (A₃ : FiniteRegisterEchoLocalBlock n S v a (τ + 3 + (Q - τ) + 3 + τ))
    (A₄ : FiniteRegisterEchoLocalBlock n S v b (τ + 3 + (Q - τ) + 3 + τ + 3 + (Q - τ)))
    (c : (Fin (n + 1) → Bool) → ℂ) :
    finiteRegisterEchoSequence n S J τ Q v a b A₁ A₂ A₃ A₄
      (∑ w, c w • registerFiniteBasis n (fun k => naturalRegisterRing (v k)) w) =
    ∑ w, c w • ((A₁.z * A₂.z * A₃.z * A₄.z *
      radialEnergyPhase (finiteRegisterEchoAccumulatedEnergy n J τ Q v a b w) 1) •
      finiteRegisterEchoWord n S v (12 + 2 * Q) w) := by
  simp only [map_sum, map_smul,
    finiteRegisterEchoSequence_basis n S J τ Q v a b hr hv A₁ A₂ A₃ A₄]


/-! ## Programmable physical endpoint in all statistics sectors -/

theorem finiteRegisterEchoSequence_exchange (fermionic : Bool) (n : ℕ)
    (S : Finset Vertex) (J τ Q : ℝ) (v : Fin (n + 1) → Vertex)
    (a b : Fin (n + 1))
    (A₁ : FiniteRegisterEchoLocalBlock n S v a τ)
    (A₂ : FiniteRegisterEchoLocalBlock n S v b (τ + 3 + (Q - τ)))
    (A₃ : FiniteRegisterEchoLocalBlock n S v a (τ + 3 + (Q - τ) + 3 + τ))
    (A₄ : FiniteRegisterEchoLocalBlock n S v b (τ + 3 + (Q - τ) + 3 + τ + 3 + (Q - τ)))
    (g : NaturalFiniteRegisterHilbert n) :
    finiteRegisterEchoSequence n S J τ Q v a b A₁ A₂ A₃ A₄
      (registerFiniteExchange fermionic n g) =
    registerFiniteExchange fermionic n
      (finiteRegisterEchoSequence n S J τ Q v a b A₁ A₂ A₃ A₄ g) := by
  simp only [finiteRegisterEchoSequence, ContinuousLinearMap.comp_apply,
    finiteRegisterEchoLocalEndpoint_apply, naturalParallelRadialPropagator_exchange,
    naturalSelectedRegisterProtocol_exchange]

/-- The selected ZZ gate on arbitrary coherent coefficients. In the
ring convention the sign on false is -1, but the two-cell product
agrees with the usual Pauli ZZ convention. -/
@[expose] def finiteRegisterEchoZZVector (n : ℕ) (v : Fin (n + 1) → Vertex)
    (a b : Fin (n + 1)) (φ : ℝ) (c : (Fin (n + 1) → Bool) → ℂ) :
    NaturalFiniteRegisterHilbert n :=
  ∑ w, (c w * radialEnergyPhase (φ * radialRingSign (w a) * radialRingSign (w b)) 1) •
    registerFiniteBasis n (fun k => naturalRegisterRing (v k)) w

/-- Four physical radial intervals and four bounded three-unit local
blocks, with a single common clock and nonnegative radial durations. -/
structure FiniteRegisterEchoProgram (n : ℕ) (S : Finset Vertex)
    (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1)) (Q : ℝ) where
  τ : ℝ
  tauNonneg : 0 ≤ τ
  complementNonneg : 0 ≤ Q - τ
  A₁ : FiniteRegisterEchoLocalBlock n S v a τ
  A₂ : FiniteRegisterEchoLocalBlock n S v b (τ + 3 + (Q - τ))
  A₃ : FiniteRegisterEchoLocalBlock n S v a (τ + 3 + (Q - τ) + 3 + τ)
  A₄ : FiniteRegisterEchoLocalBlock n S v b (τ + 3 + (Q - τ) + 3 + τ + 3 + (Q - τ))

@[expose] def finiteRegisterEchoProgramEndpoint (n : ℕ) (S : Finset Vertex)
    (J Q : ℝ) (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (P : FiniteRegisterEchoProgram n S v a b Q) :
    NaturalFiniteRegisterHilbert n →L[ℂ] NaturalFiniteRegisterHilbert n :=
  finiteRegisterEchoSequence n S J P.τ Q v a b P.A₁ P.A₂ P.A₃ P.A₄

theorem finiteRegisterEchoProgramEndpoint_exchange (fermionic : Bool) (n : ℕ)
    (S : Finset Vertex) (J Q : ℝ) (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (P : FiniteRegisterEchoProgram n S v a b Q) (g : NaturalFiniteRegisterHilbert n) :
    finiteRegisterEchoProgramEndpoint n S J Q v a b P (registerFiniteExchange fermionic n g) =
    registerFiniteExchange fermionic n (finiteRegisterEchoProgramEndpoint n S J Q v a b P g) :=
  finiteRegisterEchoSequence_exchange fermionic n S J P.τ Q v a b P.A₁ P.A₂ P.A₃ P.A₄ g

set_option maxHeartbeats 1000000 in
/-- Exact programmable all-to-all ZZ endpoint for every certified
finite register and every real angle, using the same physical
sequence and input-independent scalar in all three statistics.
The full switched trajectory is certified separately. -/
theorem naturalFiniteEcho_programmableEndpoint (n : ℕ) (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ m ∈ centralRecurrenceLifts, Admitted (m + v.val) ↔ Admitted m)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts,
        m + v.val ≠ k + w.val)
    (v : Fin (n + 1) → Vertex) (hv : ∀ j, v j ∈ S)
    (hinj : Function.Injective v) (a b : Fin (n + 1)) (hab : a ≠ b)
    (J φ : ℝ) (hJ : 0 < J) :
    ∃ (P : FiniteRegisterEchoProgram n S v a b (Real.pi / (2 * J))) (z : ℂ),
      P.τ < Real.pi / (4 * J) ∧
      P.τ + (Real.pi / (2 * J) - P.τ) + P.τ + (Real.pi / (2 * J) - P.τ) =
        Real.pi / J ∧ ‖z‖ = 1 ∧
      (∀ c : (Fin (n + 1) → Bool) → ℂ,
        finiteRegisterEchoProgramEndpoint n S J (Real.pi / (2 * J)) v a b P
          (∑ w, c w • registerFiniteBasis n (fun k => naturalRegisterRing (v k)) w) =
        z • naturalFreeRegisterPropagator n S (12 + Real.pi / J)
          (finiteRegisterEchoZZVector n v a b φ c)) ∧
      (∀ fermionic : Bool, ∀ c : (Fin (n + 1) → Bool) → ℂ,
        finiteRegisterEchoProgramEndpoint n S J (Real.pi / (2 * J)) v a b P
          (registerFiniteExchange fermionic n
            (∑ w, c w • registerFiniteBasis n (fun k => naturalRegisterRing (v k)) w)) =
        z • naturalFreeRegisterPropagator n S (12 + Real.pi / J)
          (registerFiniteExchange fermionic n (finiteRegisterEchoZZVector n v a b φ c))) := by
  classical
  let Q : ℝ := Real.pi / (2 * J)
  obtain ⟨τ, zR, hτ, hlt, hcomp, htime, hzR, hphase⟩ :=
    finiteRegisterEcho_arbitraryAngle n J φ hJ v a b hab
  obtain ⟨A₁⟩ := finiteRegisterEchoLocalBlock_exists n S hp hd v hv hinj a τ
  obtain ⟨A₂⟩ := finiteRegisterEchoLocalBlock_exists n S hp hd v hv hinj b (τ + 3 + (Q - τ))
  obtain ⟨A₃⟩ := finiteRegisterEchoLocalBlock_exists n S hp hd v hv hinj a
    (τ + 3 + (Q - τ) + 3 + τ)
  obtain ⟨A₄⟩ := finiteRegisterEchoLocalBlock_exists n S hp hd v hv hinj b
    (τ + 3 + (Q - τ) + 3 + τ + 3 + (Q - τ))
  let P : FiniteRegisterEchoProgram n S v a b Q := ⟨τ,hτ,hcomp,A₁,A₂,A₃,A₄⟩
  let z := A₁.z * A₂.z * A₃.z * A₄.z * zR
  have hz : ‖z‖ = 1 := by
    simp [z, norm_mul, A₁.phaseNorm, A₂.phaseNorm, A₃.phaseNorm, A₄.phaseNorm, hzR]
  have hr (k : Fin (n + 1)) : 4 < ‖position (v k)‖ := (hp (v k) (hv k)).1
  have hrec (k : Fin (n + 1)) : ∀ m ∈ centralRecurrenceLifts,
      Admitted (m + (v k).val) ↔ Admitted m := (hp (v k) (hv k)).2
  have ht : 12 + 2 * Q = 12 + Real.pi / J := by
    dsimp [Q]
    field_simp
    <;> ring
  have ho (c : (Fin (n + 1) → Bool) → ℂ) :
      finiteRegisterEchoProgramEndpoint n S J Q v a b P
        (∑ w, c w • registerFiniteBasis n (fun k => naturalRegisterRing (v k)) w) =
      z • naturalFreeRegisterPropagator n S (12 + Real.pi / J)
        (finiteRegisterEchoZZVector n v a b φ c) := by
    change finiteRegisterEchoSequence n S J τ Q v a b A₁ A₂ A₃ A₄ _ = _
    rw [finiteRegisterEchoSequence_superposition n S J τ Q v a b hr hrec A₁ A₂ A₃ A₄ c]
    simp only [finiteRegisterEchoWord, ht, finiteRegisterEchoZZVector, map_sum, map_smul,
      Finset.smul_sum, smul_smul]
    apply Finset.sum_congr rfl
    intro w _
    have h := hphase w
    change radialEnergyPhase (finiteRegisterEchoAccumulatedEnergy n J τ Q v a b w) 1 =
      zR * radialEnergyPhase (φ * radialRingSign (w a) * radialRingSign (w b)) 1 at h
    rw [h]
    dsimp [z]
    congr 1
    ring
  refine ⟨P,z,hlt,htime,hz,ho,?_⟩
  intro fermionic c
  rw [finiteRegisterEchoProgramEndpoint_exchange, ho c, map_smul,
    naturalFreeRegisterPropagator_exchange]


/-! ## Complete switched trajectory and no leakage -/

/-- The eight chronological blocks evaluated at a common elapsed
time. Each block runs only up to its own duration; the next begins
with its actual endpoint. This definition also handles τ = 0. -/
@[expose] def finiteRegisterEchoProgramPath (n : ℕ) (S : Finset Vertex)
    (J Q : ℝ) (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (P : FiniteRegisterEchoProgram n S v a b Q)
    (g : NaturalFiniteRegisterHilbert n) (t : ℝ) : NaturalFiniteRegisterHilbert n :=
  let R := registerPropagator (naturalParallelRadialHamiltonian n J
    (finiteRegisterRadialRange n v))
  let L₁ := naturalSelectedRegisterProtocol n S (v a) P.A₁.p P.A₁.θ P.A₁.q
  let L₂ := naturalSelectedRegisterProtocol n S (v b) P.A₂.p P.A₂.θ P.A₂.q
  let L₃ := naturalSelectedRegisterProtocol n S (v a) P.A₃.p P.A₃.θ P.A₃.q
  let L₄ := naturalSelectedRegisterProtocol n S (v b) P.A₄.p P.A₄.θ P.A₄.q
  let s₁ := P.τ
  let s₂ := s₁ + 3
  let s₃ := s₂ + (Q - P.τ)
  let s₄ := s₃ + 3
  let s₅ := s₄ + P.τ
  let s₆ := s₅ + 3
  let s₇ := s₆ + (Q - P.τ)
  let g₁ := R P.τ g
  let g₂ := L₁ g₁ 3
  let g₃ := R (Q - P.τ) g₂
  let g₄ := L₂ g₃ 3
  let g₅ := R P.τ g₄
  let g₆ := L₃ g₅ 3
  let g₇ := R (Q - P.τ) g₆
  if t ≤ s₁ then R t g
  else if t ≤ s₂ then L₁ g₁ (t - s₁)
  else if t ≤ s₃ then R (t - s₂) g₂
  else if t ≤ s₄ then L₂ g₃ (t - s₃)
  else if t ≤ s₅ then R (t - s₄) g₄
  else if t ≤ s₆ then L₃ g₅ (t - s₅)
  else if t ≤ s₇ then R (t - s₆) g₆
  else L₄ g₇ (t - s₇)

theorem finiteRegisterEchoProgramPath_initial (n : ℕ) (S : Finset Vertex)
    (J Q : ℝ) (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (P : FiniteRegisterEchoProgram n S v a b Q) (g : NaturalFiniteRegisterHilbert n) :
    finiteRegisterEchoProgramPath n S J Q v a b P g 0 = g := by
  simp only [finiteRegisterEchoProgramPath, if_pos P.tauNonneg, registerPropagator_zero]

theorem finiteRegisterEchoProgramPath_final (n : ℕ) (S : Finset Vertex)
    (J Q : ℝ) (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (P : FiniteRegisterEchoProgram n S v a b Q) (g : NaturalFiniteRegisterHilbert n) :
    finiteRegisterEchoProgramPath n S J Q v a b P g (12 + 2 * Q) =
      finiteRegisterEchoProgramEndpoint n S J Q v a b P g := by
  have hτ := P.tauNonneg
  have hcomp := P.complementNonneg
  have h₁ : ¬ 12 + 2 * Q ≤ P.τ := by linarith
  have h₂ : ¬ 12 + 2 * Q ≤ P.τ + 3 := by linarith
  have h₃ : ¬ 12 + 2 * Q ≤ P.τ + 3 + (Q - P.τ) := by linarith
  have h₄ : ¬ 12 + 2 * Q ≤ P.τ + 3 + (Q - P.τ) + 3 := by linarith
  have h₅ : ¬ 12 + 2 * Q ≤ P.τ + 3 + (Q - P.τ) + 3 + P.τ := by linarith
  have h₆ : ¬ 12 + 2 * Q ≤ P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3 := by linarith
  have h₇ : ¬ 12 + 2 * Q ≤ P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3 + (Q - P.τ) := by linarith
  have ht : 12 + 2 * Q - (P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3 + (Q - P.τ)) = 3 := by ring
  simp only [finiteRegisterEchoProgramPath, h₁, h₂, h₃, h₄, h₅, h₆, h₇, ht,
    if_false, finiteRegisterEchoProgramEndpoint, finiteRegisterEchoSequence,
    ContinuousLinearMap.comp_apply, finiteRegisterEchoLocalEndpoint_apply]

/-- Every part of the actual chronological path commutes with the
normalized exchange maps, not just the final operator. -/
theorem finiteRegisterEchoProgramPath_exchange (fermionic : Bool) (n : ℕ)
    (S : Finset Vertex) (J Q : ℝ) (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (P : FiniteRegisterEchoProgram n S v a b Q)
    (g : NaturalFiniteRegisterHilbert n) (t : ℝ) :
    finiteRegisterEchoProgramPath n S J Q v a b P
      (registerFiniteExchange fermionic n g) t =
    registerFiniteExchange fermionic n
      (finiteRegisterEchoProgramPath n S J Q v a b P g t) := by
  unfold finiteRegisterEchoProgramPath
  dsimp only
  split_ifs <;> simp only [naturalParallelRadialPropagator_exchange,
    naturalSelectedRegisterProtocol_exchange]

/-- A shared invariant-plane argument for all eight stages.
Only the two verified types of block are used. -/
private theorem finiteRegisterEchoProgramPath_mem_norm_aux (n : ℕ) (S : Finset Vertex)
    (J Q : ℝ) (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (P : FiniteRegisterEchoProgram n S v a b Q)
    (K : Submodule ℂ (NaturalFiniteRegisterHilbert n))
    (hR : ∀ (u : ℝ) (f : NaturalFiniteRegisterHilbert n), f ∈ K →
      registerPropagator (naturalParallelRadialHamiltonian n J
        (finiteRegisterRadialRange n v)) u f ∈ K ∧
      ‖registerPropagator (naturalParallelRadialHamiltonian n J
        (finiteRegisterRadialRange n v)) u f‖ = ‖f‖)
    (h₁ : ∀ f : NaturalFiniteRegisterHilbert n, f ∈ K → ∀ u : ℝ,
      naturalSelectedRegisterProtocol n S (v a) P.A₁.p P.A₁.θ P.A₁.q f u ∈ K ∧
      ‖naturalSelectedRegisterProtocol n S (v a) P.A₁.p P.A₁.θ P.A₁.q f u‖ = ‖f‖)
    (h₂ : ∀ f : NaturalFiniteRegisterHilbert n, f ∈ K → ∀ u : ℝ,
      naturalSelectedRegisterProtocol n S (v b) P.A₂.p P.A₂.θ P.A₂.q f u ∈ K ∧
      ‖naturalSelectedRegisterProtocol n S (v b) P.A₂.p P.A₂.θ P.A₂.q f u‖ = ‖f‖)
    (h₃ : ∀ f : NaturalFiniteRegisterHilbert n, f ∈ K → ∀ u : ℝ,
      naturalSelectedRegisterProtocol n S (v a) P.A₃.p P.A₃.θ P.A₃.q f u ∈ K ∧
      ‖naturalSelectedRegisterProtocol n S (v a) P.A₃.p P.A₃.θ P.A₃.q f u‖ = ‖f‖)
    (h₄ : ∀ f : NaturalFiniteRegisterHilbert n, f ∈ K → ∀ u : ℝ,
      naturalSelectedRegisterProtocol n S (v b) P.A₄.p P.A₄.θ P.A₄.q f u ∈ K ∧
      ‖naturalSelectedRegisterProtocol n S (v b) P.A₄.p P.A₄.θ P.A₄.q f u‖ = ‖f‖)
    (g : NaturalFiniteRegisterHilbert n) (hg : g ∈ K) (t : ℝ) :
    finiteRegisterEchoProgramPath n S J Q v a b P g t ∈ K ∧
      ‖finiteRegisterEchoProgramPath n S J Q v a b P g t‖ = ‖g‖ := by
  have m₁ := hR P.τ g hg
  have m₂ := h₁ _ m₁.1 3
  have m₃ := hR (Q - P.τ) _ m₂.1
  have m₄ := h₂ _ m₃.1 3
  have m₅ := hR P.τ _ m₄.1
  have m₆ := h₃ _ m₅.1 3
  have m₇ := hR (Q - P.τ) _ m₆.1
  unfold finiteRegisterEchoProgramPath
  dsimp only
  split_ifs
  · exact hR _ _ hg
  · exact ⟨(h₁ _ m₁.1 _).1, (h₁ _ m₁.1 _).2.trans m₁.2⟩
  · exact ⟨(hR _ _ m₂.1).1, (hR _ _ m₂.1).2.trans (m₂.2.trans m₁.2)⟩
  · exact ⟨(h₂ _ m₃.1 _).1, (h₂ _ m₃.1 _).2.trans (m₃.2.trans (m₂.2.trans m₁.2))⟩
  · exact ⟨(hR _ _ m₄.1).1, (hR _ _ m₄.1).2.trans
      (m₄.2.trans (m₃.2.trans (m₂.2.trans m₁.2)))⟩
  · exact ⟨(h₃ _ m₅.1 _).1, (h₃ _ m₅.1 _).2.trans
      (m₅.2.trans (m₄.2.trans (m₃.2.trans (m₂.2.trans m₁.2))))⟩
  · exact ⟨(hR _ _ m₆.1).1, (hR _ _ m₆.1).2.trans
      (m₆.2.trans (m₅.2.trans (m₄.2.trans (m₃.2.trans (m₂.2.trans m₁.2)))))⟩
  · exact ⟨(h₄ _ m₇.1 _).1, (h₄ _ m₇.1 _).2.trans
      (m₇.2.trans (m₆.2.trans (m₅.2.trans (m₄.2.trans (m₃.2.trans
        (m₂.2.trans m₁.2))))))⟩

theorem finiteRegisterEchoProgramPath_mem_norm (n : ℕ) (S : Finset Vertex)
    (J Q : ℝ) (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (P : FiniteRegisterEchoProgram n S v a b Q)
    (hr : ∀ i, 4 < ‖position (v i)‖)
    (hv : ∀ i, ∀ m ∈ centralRecurrenceLifts,
      Admitted (m + (v i).val) ↔ Admitted m)
    (g : NaturalFiniteRegisterHilbert n)
    (hg : g ∈ registerFinitePlane n (fun k => naturalRegisterRing (v k))) (t : ℝ) :
    finiteRegisterEchoProgramPath n S J Q v a b P g t ∈
      registerFinitePlane n (fun k => naturalRegisterRing (v k)) ∧
    ‖finiteRegisterEchoProgramPath n S J Q v a b P g t‖ = ‖g‖ :=
  finiteRegisterEchoProgramPath_mem_norm_aux n S J Q v a b P _
    (fun u f hf => naturalFiniteRadialPropagator_mem_norm n J u v hr hv f hf)
    P.A₁.orderedMemNorm P.A₂.orderedMemNorm P.A₃.orderedMemNorm P.A₄.orderedMemNorm g hg t

theorem finiteRegisterEchoProgramPath_exchange_mem_norm (fermionic : Bool) (n : ℕ)
    (S : Finset Vertex) (J Q : ℝ) (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (P : FiniteRegisterEchoProgram n S v a b Q)
    (hr : ∀ i, 4 < ‖position (v i)‖)
    (hv : ∀ i, ∀ m ∈ centralRecurrenceLifts,
      Admitted (m + (v i).val) ↔ Admitted m)
    (g : NaturalFiniteRegisterHilbert n)
    (hg : g ∈ naturalFiniteExchangePlane fermionic n v) (t : ℝ) :
    finiteRegisterEchoProgramPath n S J Q v a b P g t ∈
      naturalFiniteExchangePlane fermionic n v ∧
    ‖finiteRegisterEchoProgramPath n S J Q v a b P g t‖ = ‖g‖ :=
  finiteRegisterEchoProgramPath_mem_norm_aux n S J Q v a b P _
    (fun u f hf => naturalFiniteRadialExchange_mem_norm fermionic n J u v hr hv f hf)
    (P.A₁.exchangeMemNorm fermionic) (P.A₂.exchangeMemNorm fermionic)
    (P.A₃.exchangeMemNorm fermionic) (P.A₄.exchangeMemNorm fermionic) g hg t

theorem finiteRegisterEchoProgramPath_occupation (n : ℕ) (S : Finset Vertex)
    (J Q : ℝ) (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (P : FiniteRegisterEchoProgram n S v a b Q)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts,
        m + v.val ≠ k + w.val)
    (hS : ∀ j, v j ∈ S) (hinj : Function.Injective v)
    (hr : ∀ i, 4 < ‖position (v i)‖)
    (hv : ∀ i, ∀ m ∈ centralRecurrenceLifts,
      Admitted (m + (v i).val) ↔ Admitted m)
    (g : NaturalFiniteRegisterHilbert n)
    (hg : g ∈ registerFinitePlane n (fun k => naturalRegisterRing (v k)))
    (t : ℝ) (x : RegisterNonemptyCoordinates Vertex n)
    (hx : finiteRegisterEchoProgramPath n S J Q v a b P g t x ≠ 0) :
    ∀ j, ∃! k, naturalRegisterCell (v j) (registerCoordinates n x k) :=
  naturalFinitePlane_occupation n S hd v hS hinj _
    (finiteRegisterEchoProgramPath_mem_norm n S J Q v a b P hr hv g hg t).1 x hx

theorem finiteRegisterEchoProgramPath_exchange_occupation (fermionic : Bool) (n : ℕ)
    (S : Finset Vertex) (J Q : ℝ) (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (P : FiniteRegisterEchoProgram n S v a b Q)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts,
        m + v.val ≠ k + w.val)
    (hS : ∀ j, v j ∈ S) (hinj : Function.Injective v)
    (hr : ∀ i, 4 < ‖position (v i)‖)
    (hv : ∀ i, ∀ m ∈ centralRecurrenceLifts,
      Admitted (m + (v i).val) ↔ Admitted m)
    (g : NaturalFiniteRegisterHilbert n)
    (hg : g ∈ naturalFiniteExchangePlane fermionic n v)
    (t : ℝ) (x : RegisterNonemptyCoordinates Vertex n)
    (hx : finiteRegisterEchoProgramPath n S J Q v a b P g t x ≠ 0) :
    ∀ j, ∃! k, naturalRegisterCell (v j) (registerCoordinates n x k) :=
  naturalFiniteExchange_occupation fermionic n S hd v hS hinj _
    (finiteRegisterEchoProgramPath_exchange_mem_norm fermionic n S J Q v a b P hr hv g hg t).1 x hx


/-! ## Continuous switching and physical equations of motion -/

theorem finiteRegisterEchoLocal_initial (n : ℕ) (S : Finset Vertex)
    (target : Vertex) (p θ q : ℝ) (f : NaturalFiniteRegisterHilbert n) :
    naturalSelectedRegisterProtocol n S target p θ q f 0 = f :=
  registerThreePulse_initial _ _ _ _

theorem finiteRegisterEchoLocal_continuous (n : ℕ) (S : Finset Vertex)
    (target : Vertex) (p θ q : ℝ) (f : NaturalFiniteRegisterHilbert n) :
    Continuous (naturalSelectedRegisterProtocol n S target p θ q f) :=
  registerThreePulse_continuous _ _ _ _

set_option maxHeartbeats 1000000 in
/-- Continuity at every switch, also when a radial interval has
zero duration. The individual local block is already continuous
at its own two internal pulse switches. -/
theorem finiteRegisterEchoProgramPath_continuous (n : ℕ) (S : Finset Vertex) (J Q : ℝ)
    (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (P : FiniteRegisterEchoProgram n S v a b Q)
    (g : NaturalFiniteRegisterHilbert n) :
    Continuous (finiteRegisterEchoProgramPath n S J Q v a b P g) := by
  have hτ := P.tauNonneg
  have hc := P.complementNonneg
  unfold finiteRegisterEchoProgramPath
  dsimp only
  apply Continuous.if
  · intro t ht
    change t ∈ frontier (Set.Iic (P.τ)) at ht
    rw [frontier_Iic, Set.mem_singleton_iff] at ht
    subst t
    simp only [if_pos (show P.τ ≤ P.τ + 3 by linarith), sub_self, registerPropagator_zero,
      finiteRegisterEchoLocal_initial]
  · exact registerPropagator_continuous (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) _
  · apply Continuous.if
    · intro t ht
      change t ∈ frontier (Set.Iic (P.τ + 3)) at ht
      rw [frontier_Iic, Set.mem_singleton_iff] at ht
      subst t
      simp only [if_pos (show P.τ + 3 ≤ P.τ + 3 + (Q - P.τ) by linarith), sub_self, registerPropagator_zero,
        finiteRegisterEchoLocal_initial, show (P.τ + 3) - (P.τ) = 3 by ring]
    · exact (finiteRegisterEchoLocal_continuous n S (v a) _ _ _ _).comp (continuous_id.sub continuous_const)
    · apply Continuous.if
      · intro t ht
        change t ∈ frontier (Set.Iic (P.τ + 3 + (Q - P.τ))) at ht
        rw [frontier_Iic, Set.mem_singleton_iff] at ht
        subst t
        simp only [if_pos (show P.τ + 3 + (Q - P.τ) ≤ P.τ + 3 + (Q - P.τ) + 3 by linarith), sub_self, registerPropagator_zero,
          finiteRegisterEchoLocal_initial, show (P.τ + 3 + (Q - P.τ)) - (P.τ + 3) = (Q - P.τ) by ring]
      · exact (registerPropagator_continuous (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) _).comp (continuous_id.sub continuous_const)
      · apply Continuous.if
        · intro t ht
          change t ∈ frontier (Set.Iic (P.τ + 3 + (Q - P.τ) + 3)) at ht
          rw [frontier_Iic, Set.mem_singleton_iff] at ht
          subst t
          simp only [if_pos (show P.τ + 3 + (Q - P.τ) + 3 ≤ P.τ + 3 + (Q - P.τ) + 3 + P.τ by linarith), sub_self, registerPropagator_zero,
            finiteRegisterEchoLocal_initial, show (P.τ + 3 + (Q - P.τ) + 3) - (P.τ + 3 + (Q - P.τ)) = 3 by ring]
        · exact (finiteRegisterEchoLocal_continuous n S (v b) _ _ _ _).comp (continuous_id.sub continuous_const)
        · apply Continuous.if
          · intro t ht
            change t ∈ frontier (Set.Iic (P.τ + 3 + (Q - P.τ) + 3 + P.τ)) at ht
            rw [frontier_Iic, Set.mem_singleton_iff] at ht
            subst t
            simp only [if_pos (show P.τ + 3 + (Q - P.τ) + 3 + P.τ ≤ P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3 by linarith), sub_self, registerPropagator_zero,
              finiteRegisterEchoLocal_initial, show (P.τ + 3 + (Q - P.τ) + 3 + P.τ) - (P.τ + 3 + (Q - P.τ) + 3) = P.τ by ring]
          · exact (registerPropagator_continuous (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) _).comp (continuous_id.sub continuous_const)
          · apply Continuous.if
            · intro t ht
              change t ∈ frontier (Set.Iic (P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3)) at ht
              rw [frontier_Iic, Set.mem_singleton_iff] at ht
              subst t
              simp only [if_pos (show P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3 ≤ P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3 + (Q - P.τ) by linarith), sub_self, registerPropagator_zero,
                finiteRegisterEchoLocal_initial, show (P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3) - (P.τ + 3 + (Q - P.τ) + 3 + P.τ) = 3 by ring]
            · exact (finiteRegisterEchoLocal_continuous n S (v a) _ _ _ _).comp (continuous_id.sub continuous_const)
            · apply Continuous.if
              · intro t ht
                change t ∈ frontier (Set.Iic (P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3 + (Q - P.τ))) at ht
                rw [frontier_Iic, Set.mem_singleton_iff] at ht
                subst t
                simp only [sub_self, registerPropagator_zero,
                  finiteRegisterEchoLocal_initial, show (P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3 + (Q - P.τ)) - (P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3) = (Q - P.τ) by ring]
              · exact (registerPropagator_continuous (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) _).comp (continuous_id.sub continuous_const)
              · exact (finiteRegisterEchoLocal_continuous n S (v b) _ _ _ _).comp
                  (continuous_id.sub continuous_const)

/-- Actual local Hamiltonian with the radial interaction switched off. -/
@[expose] def finiteRegisterEchoLocalHamiltonian (n : ℕ) (S : Finset Vertex)
    (target : Vertex) (p θ q u : ℝ) :
    NaturalFiniteRegisterHilbert n →L[ℂ] NaturalFiniteRegisterHilbert n :=
  if u ≤ 1 then registerNonemptyHamiltonian (naturalSelectedFirst S target p) n
  else if u ≤ 2 then registerNonemptyHamiltonian (naturalSelectedSecond S target θ) n
  else registerNonemptyHamiltonian (naturalSelectedThird S target q) n

theorem finiteRegisterEchoLocal_deriv (n : ℕ) (S : Finset Vertex)
    (target : Vertex) (p θ q u : ℝ) (f : NaturalFiniteRegisterHilbert n)
    (h₁ : u ≠ 1) (h₂ : u ≠ 2) :
    HasDerivAt (naturalSelectedRegisterProtocol n S target p θ q f)
      ((-Complex.I) • finiteRegisterEchoLocalHamiltonian n S target p θ q u
        (naturalSelectedRegisterProtocol n S target p θ q f u)) u := by
  unfold finiteRegisterEchoLocalHamiltonian naturalSelectedRegisterProtocol
  split_ifs with h h'
  · exact registerThreePulse_deriv_first _ _ _ f u (lt_of_le_of_ne h h₁)
  · exact registerThreePulse_deriv_second _ _ _ f u (lt_of_not_ge h) (lt_of_le_of_ne h' h₂)
  · exact registerThreePulse_deriv_third _ _ _ f u (lt_of_not_ge h')

/-- The actual switched Hamiltonian: the same global radial operator
on every radial segment and the existing three local Hamiltonians on
each local block, never simultaneously. -/
@[expose] def finiteRegisterEchoProgramHamiltonian (n : ℕ) (S : Finset Vertex) (J Q : ℝ)
    (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (P : FiniteRegisterEchoProgram n S v a b Q) (t : ℝ) :
    NaturalFiniteRegisterHilbert n →L[ℂ] NaturalFiniteRegisterHilbert n :=
  if t ≤ P.τ then (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v))
  else if t ≤ P.τ + 3 then finiteRegisterEchoLocalHamiltonian n S (v a) P.A₁.p P.A₁.θ P.A₁.q (t - (P.τ))
  else if t ≤ P.τ + 3 + (Q - P.τ) then (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v))
  else if t ≤ P.τ + 3 + (Q - P.τ) + 3 then finiteRegisterEchoLocalHamiltonian n S (v b) P.A₂.p P.A₂.θ P.A₂.q (t - (P.τ + 3 + (Q - P.τ)))
  else if t ≤ P.τ + 3 + (Q - P.τ) + 3 + P.τ then (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v))
  else if t ≤ P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3 then finiteRegisterEchoLocalHamiltonian n S (v a) P.A₃.p P.A₃.θ P.A₃.q (t - (P.τ + 3 + (Q - P.τ) + 3 + P.τ))
  else if t ≤ P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3 + (Q - P.τ) then (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v))
  else finiteRegisterEchoLocalHamiltonian n S (v b) P.A₄.p P.A₄.θ P.A₄.q (t - (P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3 + (Q - P.τ)))

/-- All potential switch times, including the two internal switches
of each local block. Repeated entries for zero durations are harmless. -/
@[expose] def finiteRegisterEchoProgramSwitches (n : ℕ) (S : Finset Vertex) (J Q : ℝ)
    (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (P : FiniteRegisterEchoProgram n S v a b Q) : List ℝ :=
  [P.τ,
    P.τ + 3,
    P.τ + 3 + (Q - P.τ),
    P.τ + 3 + (Q - P.τ) + 3,
    P.τ + 3 + (Q - P.τ) + 3 + P.τ,
    P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3,
    P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3 + (Q - P.τ),
    P.τ + 1,
    P.τ + 2,
    P.τ + 3 + (Q - P.τ) + 1,
    P.τ + 3 + (Q - P.τ) + 2,
    P.τ + 3 + (Q - P.τ) + 3 + P.τ + 1,
    P.τ + 3 + (Q - P.τ) + 3 + P.τ + 2,
    P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3 + (Q - P.τ) + 1,
    P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3 + (Q - P.τ) + 2]

private theorem finiteRegisterEchoShift_deriv
    (n : ℕ) (F : ℝ → NaturalFiniteRegisterHilbert n)
    (H : NaturalFiniteRegisterHilbert n →L[ℂ] NaturalFiniteRegisterHilbert n)
    (s t : ℝ)
    (h : HasDerivAt F ((-Complex.I) • H (F (t - s))) (t - s)) :
    HasDerivAt (fun u : ℝ => F (u - s)) ((-Complex.I) • H (F (t - s))) t := by
  have hd := h.scomp t ((hasDerivAt_id t).sub_const s)
  simpa only [Function.comp_def, id_eq, one_smul] using hd

open scoped Topology
open Filter

private theorem finiteRegisterEchoDeriv_transfer
    (n : ℕ) (F G : ℝ → NaturalFiniteRegisterHilbert n)
    (H : NaturalFiniteRegisterHilbert n →L[ℂ] NaturalFiniteRegisterHilbert n)
    (t : ℝ) (he : F =ᶠ[𝓝 t] G)
    (hd : HasDerivAt G ((-Complex.I) • H (G t)) t) :
    HasDerivAt F ((-Complex.I) • H (F t)) t := by
  rw [he.eq_of_nhds]
  exact hd.congr_of_eventuallyEq he

set_option maxHeartbeats 3000000 in
/-- The complete path solves the actual many-particle Schrödinger
equation at every time other than a switch. This assertion is on the
full physical Hilbert space, before any restriction to an encoding. -/
theorem finiteRegisterEchoProgramPath_deriv (n : ℕ) (S : Finset Vertex) (J Q : ℝ)
    (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (P : FiniteRegisterEchoProgram n S v a b Q)
    (g : NaturalFiniteRegisterHilbert n) (t : ℝ)
    (hne : t ∉ finiteRegisterEchoProgramSwitches n S J Q v a b P) :
    HasDerivAt (finiteRegisterEchoProgramPath n S J Q v a b P g)
      ((-Complex.I) • finiteRegisterEchoProgramHamiltonian n S J Q v a b P t
        (finiteRegisterEchoProgramPath n S J Q v a b P g t)) t := by
  have hτ := P.tauNonneg
  have hc := P.complementNonneg
  have ne1 : t ≠ P.τ := fun h => hne (by simp [finiteRegisterEchoProgramSwitches, h])
  have ne2 : t ≠ P.τ + 3 := fun h => hne (by simp [finiteRegisterEchoProgramSwitches, h])
  have ne3 : t ≠ P.τ + 3 + (Q - P.τ) := fun h => hne (by simp [finiteRegisterEchoProgramSwitches, h])
  have ne4 : t ≠ P.τ + 3 + (Q - P.τ) + 3 := fun h => hne (by simp [finiteRegisterEchoProgramSwitches, h])
  have ne5 : t ≠ P.τ + 3 + (Q - P.τ) + 3 + P.τ := fun h => hne (by simp [finiteRegisterEchoProgramSwitches, h])
  have ne6 : t ≠ P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3 := fun h => hne (by simp [finiteRegisterEchoProgramSwitches, h])
  have ne7 : t ≠ P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3 + (Q - P.τ) := fun h => hne (by simp [finiteRegisterEchoProgramSwitches, h])
  by_cases h1 : t < P.τ
  · have he : (finiteRegisterEchoProgramPath n S J Q v a b P g) =ᶠ[𝓝 t]
        (fun u : ℝ => registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) u g) := by
      filter_upwards [gt_mem_nhds h1] with u huR
      simp only [finiteRegisterEchoProgramPath, if_pos huR.le]
    rw [show finiteRegisterEchoProgramHamiltonian n S J Q v a b P t =
        (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) by
      simp only [finiteRegisterEchoProgramHamiltonian, if_pos h1.le]]
    apply finiteRegisterEchoDeriv_transfer n _ _ _ t he
    exact registerPropagator_deriv _ _ _
  · have gt1 : P.τ < t := lt_of_le_of_ne (le_of_not_gt h1) (Ne.symm ne1)
    by_cases h2 : t < P.τ + 3
    · have he : (finiteRegisterEchoProgramPath n S J Q v a b P g) =ᶠ[𝓝 t]
          (fun u : ℝ => naturalSelectedRegisterProtocol n S (v a) P.A₁.p P.A₁.θ P.A₁.q (registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) P.τ g) (u - (P.τ))) := by
        filter_upwards [lt_mem_nhds gt1, gt_mem_nhds h2] with u huL huR
        have e1 : ¬ u ≤ P.τ := by linarith
        simp only [finiteRegisterEchoProgramPath, if_neg e1, if_pos huR.le]
      have et1 : ¬ t ≤ P.τ := by linarith
      rw [show finiteRegisterEchoProgramHamiltonian n S J Q v a b P t =
          finiteRegisterEchoLocalHamiltonian n S (v a) P.A₁.p P.A₁.θ P.A₁.q (t - (P.τ)) by
        simp only [finiteRegisterEchoProgramHamiltonian, if_neg et1, if_pos h2.le]]
      apply finiteRegisterEchoDeriv_transfer n _ _ _ t he
      apply finiteRegisterEchoShift_deriv n
        (fun u : ℝ => naturalSelectedRegisterProtocol n S (v a) P.A₁.p P.A₁.θ P.A₁.q (registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) P.τ g) u) _ (P.τ) t
      apply finiteRegisterEchoLocal_deriv
      · intro h
        have ht : t = P.τ + 1 := by linarith
        exact hne (by simp [finiteRegisterEchoProgramSwitches, ht])
      · intro h
        have ht : t = P.τ + 2 := by linarith
        exact hne (by simp [finiteRegisterEchoProgramSwitches, ht])
    · have gt2 : P.τ + 3 < t := lt_of_le_of_ne (le_of_not_gt h2) (Ne.symm ne2)
      by_cases h3 : t < P.τ + 3 + (Q - P.τ)
      · have he : (finiteRegisterEchoProgramPath n S J Q v a b P g) =ᶠ[𝓝 t]
            (fun u : ℝ => registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) (u - (P.τ + 3)) (naturalSelectedRegisterProtocol n S (v a) P.A₁.p P.A₁.θ P.A₁.q (registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) P.τ g) 3)) := by
          filter_upwards [lt_mem_nhds gt2, gt_mem_nhds h3] with u huL huR
          have e1 : ¬ u ≤ P.τ := by linarith
          have e2 : ¬ u ≤ P.τ + 3 := by linarith
          simp only [finiteRegisterEchoProgramPath, if_neg e1, if_neg e2, if_pos huR.le]
        have et1 : ¬ t ≤ P.τ := by linarith
        have et2 : ¬ t ≤ P.τ + 3 := by linarith
        rw [show finiteRegisterEchoProgramHamiltonian n S J Q v a b P t =
            (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) by
          simp only [finiteRegisterEchoProgramHamiltonian, if_neg et1, if_neg et2, if_pos h3.le]]
        apply finiteRegisterEchoDeriv_transfer n _ _ _ t he
        apply finiteRegisterEchoShift_deriv n
          (fun u : ℝ => registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) u (naturalSelectedRegisterProtocol n S (v a) P.A₁.p P.A₁.θ P.A₁.q (registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) P.τ g) 3)) _ (P.τ + 3) t
        exact registerPropagator_deriv _ _ _
      · have gt3 : P.τ + 3 + (Q - P.τ) < t := lt_of_le_of_ne (le_of_not_gt h3) (Ne.symm ne3)
        by_cases h4 : t < P.τ + 3 + (Q - P.τ) + 3
        · have he : (finiteRegisterEchoProgramPath n S J Q v a b P g) =ᶠ[𝓝 t]
              (fun u : ℝ => naturalSelectedRegisterProtocol n S (v b) P.A₂.p P.A₂.θ P.A₂.q (registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) (Q - P.τ) (naturalSelectedRegisterProtocol n S (v a) P.A₁.p P.A₁.θ P.A₁.q (registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) P.τ g) 3)) (u - (P.τ + 3 + (Q - P.τ)))) := by
            filter_upwards [lt_mem_nhds gt3, gt_mem_nhds h4] with u huL huR
            have e1 : ¬ u ≤ P.τ := by linarith
            have e2 : ¬ u ≤ P.τ + 3 := by linarith
            have e3 : ¬ u ≤ P.τ + 3 + (Q - P.τ) := by linarith
            simp only [finiteRegisterEchoProgramPath, if_neg e1, if_neg e2, if_neg e3, if_pos huR.le]
          have et1 : ¬ t ≤ P.τ := by linarith
          have et2 : ¬ t ≤ P.τ + 3 := by linarith
          have et3 : ¬ t ≤ P.τ + 3 + (Q - P.τ) := by linarith
          rw [show finiteRegisterEchoProgramHamiltonian n S J Q v a b P t =
              finiteRegisterEchoLocalHamiltonian n S (v b) P.A₂.p P.A₂.θ P.A₂.q (t - (P.τ + 3 + (Q - P.τ))) by
            simp only [finiteRegisterEchoProgramHamiltonian, if_neg et1, if_neg et2, if_neg et3, if_pos h4.le]]
          apply finiteRegisterEchoDeriv_transfer n _ _ _ t he
          apply finiteRegisterEchoShift_deriv n
            (fun u : ℝ => naturalSelectedRegisterProtocol n S (v b) P.A₂.p P.A₂.θ P.A₂.q (registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) (Q - P.τ) (naturalSelectedRegisterProtocol n S (v a) P.A₁.p P.A₁.θ P.A₁.q (registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) P.τ g) 3)) u) _ (P.τ + 3 + (Q - P.τ)) t
          apply finiteRegisterEchoLocal_deriv
          · intro h
            have ht : t = P.τ + 3 + (Q - P.τ) + 1 := by linarith
            exact hne (by simp [finiteRegisterEchoProgramSwitches, ht])
          · intro h
            have ht : t = P.τ + 3 + (Q - P.τ) + 2 := by linarith
            exact hne (by simp [finiteRegisterEchoProgramSwitches, ht])
        · have gt4 : P.τ + 3 + (Q - P.τ) + 3 < t := lt_of_le_of_ne (le_of_not_gt h4) (Ne.symm ne4)
          by_cases h5 : t < P.τ + 3 + (Q - P.τ) + 3 + P.τ
          · have he : (finiteRegisterEchoProgramPath n S J Q v a b P g) =ᶠ[𝓝 t]
                (fun u : ℝ => registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) (u - (P.τ + 3 + (Q - P.τ) + 3)) (naturalSelectedRegisterProtocol n S (v b) P.A₂.p P.A₂.θ P.A₂.q (registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) (Q - P.τ) (naturalSelectedRegisterProtocol n S (v a) P.A₁.p P.A₁.θ P.A₁.q (registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) P.τ g) 3)) 3)) := by
              filter_upwards [lt_mem_nhds gt4, gt_mem_nhds h5] with u huL huR
              have e1 : ¬ u ≤ P.τ := by linarith
              have e2 : ¬ u ≤ P.τ + 3 := by linarith
              have e3 : ¬ u ≤ P.τ + 3 + (Q - P.τ) := by linarith
              have e4 : ¬ u ≤ P.τ + 3 + (Q - P.τ) + 3 := by linarith
              simp only [finiteRegisterEchoProgramPath, if_neg e1, if_neg e2, if_neg e3, if_neg e4, if_pos huR.le]
            have et1 : ¬ t ≤ P.τ := by linarith
            have et2 : ¬ t ≤ P.τ + 3 := by linarith
            have et3 : ¬ t ≤ P.τ + 3 + (Q - P.τ) := by linarith
            have et4 : ¬ t ≤ P.τ + 3 + (Q - P.τ) + 3 := by linarith
            rw [show finiteRegisterEchoProgramHamiltonian n S J Q v a b P t =
                (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) by
              simp only [finiteRegisterEchoProgramHamiltonian, if_neg et1, if_neg et2, if_neg et3, if_neg et4, if_pos h5.le]]
            apply finiteRegisterEchoDeriv_transfer n _ _ _ t he
            apply finiteRegisterEchoShift_deriv n
              (fun u : ℝ => registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) u (naturalSelectedRegisterProtocol n S (v b) P.A₂.p P.A₂.θ P.A₂.q (registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) (Q - P.τ) (naturalSelectedRegisterProtocol n S (v a) P.A₁.p P.A₁.θ P.A₁.q (registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) P.τ g) 3)) 3)) _ (P.τ + 3 + (Q - P.τ) + 3) t
            exact registerPropagator_deriv _ _ _
          · have gt5 : P.τ + 3 + (Q - P.τ) + 3 + P.τ < t := lt_of_le_of_ne (le_of_not_gt h5) (Ne.symm ne5)
            by_cases h6 : t < P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3
            · have he : (finiteRegisterEchoProgramPath n S J Q v a b P g) =ᶠ[𝓝 t]
                  (fun u : ℝ => naturalSelectedRegisterProtocol n S (v a) P.A₃.p P.A₃.θ P.A₃.q (registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) P.τ (naturalSelectedRegisterProtocol n S (v b) P.A₂.p P.A₂.θ P.A₂.q (registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) (Q - P.τ) (naturalSelectedRegisterProtocol n S (v a) P.A₁.p P.A₁.θ P.A₁.q (registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) P.τ g) 3)) 3)) (u - (P.τ + 3 + (Q - P.τ) + 3 + P.τ))) := by
                filter_upwards [lt_mem_nhds gt5, gt_mem_nhds h6] with u huL huR
                have e1 : ¬ u ≤ P.τ := by linarith
                have e2 : ¬ u ≤ P.τ + 3 := by linarith
                have e3 : ¬ u ≤ P.τ + 3 + (Q - P.τ) := by linarith
                have e4 : ¬ u ≤ P.τ + 3 + (Q - P.τ) + 3 := by linarith
                have e5 : ¬ u ≤ P.τ + 3 + (Q - P.τ) + 3 + P.τ := by linarith
                simp only [finiteRegisterEchoProgramPath, if_neg e1, if_neg e2, if_neg e3, if_neg e4, if_neg e5, if_pos huR.le]
              have et1 : ¬ t ≤ P.τ := by linarith
              have et2 : ¬ t ≤ P.τ + 3 := by linarith
              have et3 : ¬ t ≤ P.τ + 3 + (Q - P.τ) := by linarith
              have et4 : ¬ t ≤ P.τ + 3 + (Q - P.τ) + 3 := by linarith
              have et5 : ¬ t ≤ P.τ + 3 + (Q - P.τ) + 3 + P.τ := by linarith
              rw [show finiteRegisterEchoProgramHamiltonian n S J Q v a b P t =
                  finiteRegisterEchoLocalHamiltonian n S (v a) P.A₃.p P.A₃.θ P.A₃.q (t - (P.τ + 3 + (Q - P.τ) + 3 + P.τ)) by
                simp only [finiteRegisterEchoProgramHamiltonian, if_neg et1, if_neg et2, if_neg et3, if_neg et4, if_neg et5, if_pos h6.le]]
              apply finiteRegisterEchoDeriv_transfer n _ _ _ t he
              apply finiteRegisterEchoShift_deriv n
                (fun u : ℝ => naturalSelectedRegisterProtocol n S (v a) P.A₃.p P.A₃.θ P.A₃.q (registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) P.τ (naturalSelectedRegisterProtocol n S (v b) P.A₂.p P.A₂.θ P.A₂.q (registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) (Q - P.τ) (naturalSelectedRegisterProtocol n S (v a) P.A₁.p P.A₁.θ P.A₁.q (registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) P.τ g) 3)) 3)) u) _ (P.τ + 3 + (Q - P.τ) + 3 + P.τ) t
              apply finiteRegisterEchoLocal_deriv
              · intro h
                have ht : t = P.τ + 3 + (Q - P.τ) + 3 + P.τ + 1 := by linarith
                exact hne (by simp [finiteRegisterEchoProgramSwitches, ht])
              · intro h
                have ht : t = P.τ + 3 + (Q - P.τ) + 3 + P.τ + 2 := by linarith
                exact hne (by simp [finiteRegisterEchoProgramSwitches, ht])
            · have gt6 : P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3 < t := lt_of_le_of_ne (le_of_not_gt h6) (Ne.symm ne6)
              by_cases h7 : t < P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3 + (Q - P.τ)
              · have he : (finiteRegisterEchoProgramPath n S J Q v a b P g) =ᶠ[𝓝 t]
                    (fun u : ℝ => registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) (u - (P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3)) (naturalSelectedRegisterProtocol n S (v a) P.A₃.p P.A₃.θ P.A₃.q (registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) P.τ (naturalSelectedRegisterProtocol n S (v b) P.A₂.p P.A₂.θ P.A₂.q (registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) (Q - P.τ) (naturalSelectedRegisterProtocol n S (v a) P.A₁.p P.A₁.θ P.A₁.q (registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) P.τ g) 3)) 3)) 3)) := by
                  filter_upwards [lt_mem_nhds gt6, gt_mem_nhds h7] with u huL huR
                  have e1 : ¬ u ≤ P.τ := by linarith
                  have e2 : ¬ u ≤ P.τ + 3 := by linarith
                  have e3 : ¬ u ≤ P.τ + 3 + (Q - P.τ) := by linarith
                  have e4 : ¬ u ≤ P.τ + 3 + (Q - P.τ) + 3 := by linarith
                  have e5 : ¬ u ≤ P.τ + 3 + (Q - P.τ) + 3 + P.τ := by linarith
                  have e6 : ¬ u ≤ P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3 := by linarith
                  simp only [finiteRegisterEchoProgramPath, if_neg e1, if_neg e2, if_neg e3, if_neg e4, if_neg e5, if_neg e6, if_pos huR.le]
                have et1 : ¬ t ≤ P.τ := by linarith
                have et2 : ¬ t ≤ P.τ + 3 := by linarith
                have et3 : ¬ t ≤ P.τ + 3 + (Q - P.τ) := by linarith
                have et4 : ¬ t ≤ P.τ + 3 + (Q - P.τ) + 3 := by linarith
                have et5 : ¬ t ≤ P.τ + 3 + (Q - P.τ) + 3 + P.τ := by linarith
                have et6 : ¬ t ≤ P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3 := by linarith
                rw [show finiteRegisterEchoProgramHamiltonian n S J Q v a b P t =
                    (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) by
                  simp only [finiteRegisterEchoProgramHamiltonian, if_neg et1, if_neg et2, if_neg et3, if_neg et4, if_neg et5, if_neg et6, if_pos h7.le]]
                apply finiteRegisterEchoDeriv_transfer n _ _ _ t he
                apply finiteRegisterEchoShift_deriv n
                  (fun u : ℝ => registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) u (naturalSelectedRegisterProtocol n S (v a) P.A₃.p P.A₃.θ P.A₃.q (registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) P.τ (naturalSelectedRegisterProtocol n S (v b) P.A₂.p P.A₂.θ P.A₂.q (registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) (Q - P.τ) (naturalSelectedRegisterProtocol n S (v a) P.A₁.p P.A₁.θ P.A₁.q (registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) P.τ g) 3)) 3)) 3)) _ (P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3) t
                exact registerPropagator_deriv _ _ _
              · have gt7 : P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3 + (Q - P.τ) < t := lt_of_le_of_ne (le_of_not_gt h7) (Ne.symm ne7)
                have he : (finiteRegisterEchoProgramPath n S J Q v a b P g) =ᶠ[𝓝 t]
                    (fun u : ℝ => naturalSelectedRegisterProtocol n S (v b) P.A₄.p P.A₄.θ P.A₄.q (registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) (Q - P.τ) (naturalSelectedRegisterProtocol n S (v a) P.A₃.p P.A₃.θ P.A₃.q (registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) P.τ (naturalSelectedRegisterProtocol n S (v b) P.A₂.p P.A₂.θ P.A₂.q (registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) (Q - P.τ) (naturalSelectedRegisterProtocol n S (v a) P.A₁.p P.A₁.θ P.A₁.q (registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) P.τ g) 3)) 3)) 3)) (u - (P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3 + (Q - P.τ)))) := by
                  filter_upwards [lt_mem_nhds gt7] with u huL 
                  have e1 : ¬ u ≤ P.τ := by linarith
                  have e2 : ¬ u ≤ P.τ + 3 := by linarith
                  have e3 : ¬ u ≤ P.τ + 3 + (Q - P.τ) := by linarith
                  have e4 : ¬ u ≤ P.τ + 3 + (Q - P.τ) + 3 := by linarith
                  have e5 : ¬ u ≤ P.τ + 3 + (Q - P.τ) + 3 + P.τ := by linarith
                  have e6 : ¬ u ≤ P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3 := by linarith
                  have e7 : ¬ u ≤ P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3 + (Q - P.τ) := by linarith
                  simp only [finiteRegisterEchoProgramPath, if_neg e1, if_neg e2, if_neg e3, if_neg e4, if_neg e5, if_neg e6, if_neg e7]
                have et1 : ¬ t ≤ P.τ := by linarith
                have et2 : ¬ t ≤ P.τ + 3 := by linarith
                have et3 : ¬ t ≤ P.τ + 3 + (Q - P.τ) := by linarith
                have et4 : ¬ t ≤ P.τ + 3 + (Q - P.τ) + 3 := by linarith
                have et5 : ¬ t ≤ P.τ + 3 + (Q - P.τ) + 3 + P.τ := by linarith
                have et6 : ¬ t ≤ P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3 := by linarith
                have et7 : ¬ t ≤ P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3 + (Q - P.τ) := by linarith
                rw [show finiteRegisterEchoProgramHamiltonian n S J Q v a b P t =
                    finiteRegisterEchoLocalHamiltonian n S (v b) P.A₄.p P.A₄.θ P.A₄.q (t - (P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3 + (Q - P.τ))) by
                  simp only [finiteRegisterEchoProgramHamiltonian, if_neg et1, if_neg et2, if_neg et3, if_neg et4, if_neg et5, if_neg et6, if_neg et7]]
                apply finiteRegisterEchoDeriv_transfer n _ _ _ t he
                apply finiteRegisterEchoShift_deriv n
                  (fun u : ℝ => naturalSelectedRegisterProtocol n S (v b) P.A₄.p P.A₄.θ P.A₄.q (registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) (Q - P.τ) (naturalSelectedRegisterProtocol n S (v a) P.A₃.p P.A₃.θ P.A₃.q (registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) P.τ (naturalSelectedRegisterProtocol n S (v b) P.A₂.p P.A₂.θ P.A₂.q (registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) (Q - P.τ) (naturalSelectedRegisterProtocol n S (v a) P.A₁.p P.A₁.θ P.A₁.q (registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) P.τ g) 3)) 3)) 3)) u) _ (P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3 + (Q - P.τ)) t
                apply finiteRegisterEchoLocal_deriv
                · intro h
                  have ht : t = P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3 + (Q - P.τ) + 1 := by linarith
                  exact hne (by simp [finiteRegisterEchoProgramSwitches, ht])
                · intro h
                  have ht : t = P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3 + (Q - P.τ) + 2 := by linarith
                  exact hne (by simp [finiteRegisterEchoProgramSwitches, ht])

/-! ## Reduced spectator density in the common interaction frame -/

/-- The spectator register consists of every logical cell except a and b. -/
@[expose] def finiteRegisterEchoSpectatorWord (n : ℕ) (a b : Fin (n + 1)) :=
  {k : Fin (n + 1) // k ≠ a ∧ k ≠ b} → Bool

/-- Reassemble a full logical word from the selected pair and a
spectator word. This is the computational-basis tensor splitting. -/
@[expose] def finiteRegisterEchoJoinWord (n : ℕ) (a b : Fin (n + 1))
    (p : Bool × Bool) (u : finiteRegisterEchoSpectatorWord n a b) :
    Fin (n + 1) → Bool :=
  fun k => if ha : k = a then p.1 else if hb : k = b then p.2
    else u ⟨k,ha,hb⟩

theorem finiteRegisterEchoJoinWord_left (n : ℕ) (a b : Fin (n + 1))
    (p : Bool × Bool) (u : finiteRegisterEchoSpectatorWord n a b) :
    finiteRegisterEchoJoinWord n a b p u a = p.1 := by
  simp [finiteRegisterEchoJoinWord]

theorem finiteRegisterEchoJoinWord_right (n : ℕ) (a b : Fin (n + 1))
    (hab : a ≠ b) (p : Bool × Bool) (u : finiteRegisterEchoSpectatorWord n a b) :
    finiteRegisterEchoJoinWord n a b p u b = p.2 := by
  simp [finiteRegisterEchoJoinWord, Ne.symm hab]

theorem finiteRegisterEchoJoinWord_spectator (n : ℕ) (a b : Fin (n + 1))
    (p : Bool × Bool) (u : finiteRegisterEchoSpectatorWord n a b)
    (k : {k : Fin (n + 1) // k ≠ a ∧ k ≠ b}) :
    finiteRegisterEchoJoinWord n a b p u k.val = u k := by
  simp [finiteRegisterEchoJoinWord, k.property.1, k.property.2]

/-- Every full word is recovered from its two selected bits and its
spectator restriction. -/
theorem finiteRegisterEchoJoinWord_reconstruct (n : ℕ) (a b : Fin (n + 1))
    (w : Fin (n + 1) → Bool) :
    finiteRegisterEchoJoinWord n a b (w a,w b) (fun k => w k.val) = w := by
  funext k
  by_cases ha : k = a
  · subst k
    simp [finiteRegisterEchoJoinWord]
  · by_cases hb : k = b
    · subst k
      simp [finiteRegisterEchoJoinWord, ha]
    · simp [finiteRegisterEchoJoinWord, ha, hb]

/-- The entire reduced density matrix of the spectator subsystem,
obtained by tracing over the two selected computational bits.
The input need not be normalized or separable. -/
@[expose] def finiteRegisterEchoSpectatorDensity (n : ℕ) (a b : Fin (n + 1))
    (c : (Fin (n + 1) → Bool) → ℂ) :
    Matrix (finiteRegisterEchoSpectatorWord n a b)
      (finiteRegisterEchoSpectatorWord n a b) ℂ :=
  fun u v => ∑ p : Bool × Bool,
    c (finiteRegisterEchoJoinWord n a b p u) *
      star (c (finiteRegisterEchoJoinWord n a b p v))

/-- The interaction-frame output coefficients, including the single
physical scalar phase. -/
@[expose] def finiteRegisterEchoZZCoefficients (n : ℕ) (a b : Fin (n + 1))
    (φ : ℝ) (z : ℂ) (c : (Fin (n + 1) → Bool) → ℂ) :
    (Fin (n + 1) → Bool) → ℂ :=
  fun w => z * (c w * radialEnergyPhase
    (φ * radialRingSign (w a) * radialRingSign (w b)) 1)

theorem finiteRegisterEcho_unitPhase_mul_star (z : ℂ) (hz : ‖z‖ = 1) :
    z * star z = 1 := by
  rw [Complex.star_def, Complex.mul_conj', hz]
  norm_num

/-- Equality of every entry of the entire spectator reduced density,
including all coherences and correlations between spectator cells.
This holds for arbitrary coherent inputs, even when entangled across
the selected-pair/spectator cut. -/
theorem finiteRegisterEchoZZ_spectatorDensity (n : ℕ) (a b : Fin (n + 1))
    (hab : a ≠ b) (φ : ℝ) (z : ℂ) (hz : ‖z‖ = 1)
    (c : (Fin (n + 1) → Bool) → ℂ) :
    finiteRegisterEchoSpectatorDensity n a b
      (finiteRegisterEchoZZCoefficients n a b φ z c) =
    finiteRegisterEchoSpectatorDensity n a b c := by
  apply Matrix.ext
  intro u v
  unfold finiteRegisterEchoSpectatorDensity
  apply Finset.sum_congr rfl
  intro p _
  simp only [finiteRegisterEchoZZCoefficients, finiteRegisterEchoJoinWord_left,
    finiteRegisterEchoJoinWord_right n a b hab]
  let q := radialEnergyPhase (φ * radialRingSign p.1 * radialRingSign p.2) 1
  let x := c (finiteRegisterEchoJoinWord n a b p u)
  let y := c (finiteRegisterEchoJoinWord n a b p v)
  change z * (x * q) * (star (z * (y * q))) = x * star y
  rw [star_mul, star_mul]
  have hq : q * star q = 1 :=
    finiteRegisterEcho_unitPhase_mul_star q (radialEnergyPhase_norm _ _)
  calc
    _ = (z * star z) * (q * star q) * (x * star y) := by ring
    _ = x * star y := by simp only [finiteRegisterEcho_unitPhase_mul_star z hz, hq, one_mul]

/-- The output density statement applies also to finite mixtures of
arbitrary pure inputs, with the same physical scalar and gate. -/
theorem finiteRegisterEchoZZ_spectatorDensity_mixture {ι : Type*} [Fintype ι]
    (n : ℕ) (a b : Fin (n + 1)) (hab : a ≠ b) (φ : ℝ)
    (z : ℂ) (hz : ‖z‖ = 1) (r : ι → ℂ)
    (c : ι → (Fin (n + 1) → Bool) → ℂ) :
    (∑ j, r j • finiteRegisterEchoSpectatorDensity n a b
      (finiteRegisterEchoZZCoefficients n a b φ z (c j))) =
    ∑ j, r j • finiteRegisterEchoSpectatorDensity n a b (c j) := by
  simp only [finiteRegisterEchoZZ_spectatorDensity n a b hab φ z hz]

/-- The coefficient description includes exactly the phase of the
verified physical endpoint, with no input-dependent rephasing. -/
theorem finiteRegisterEchoZZCoefficients_vector (n : ℕ)
    (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1)) (φ : ℝ) (z : ℂ)
    (c : (Fin (n + 1) → Bool) → ℂ) :
    (∑ w, finiteRegisterEchoZZCoefficients n a b φ z c w •
      registerFiniteBasis n (fun k => naturalRegisterRing (v k)) w) =
    z • finiteRegisterEchoZZVector n v a b φ c := by
  simp only [finiteRegisterEchoZZCoefficients, finiteRegisterEchoZZVector,
    Finset.smul_sum, smul_smul]

/-- The same actual programmable endpoint has a spectator-preserving
interaction-frame coefficient representation in every statistics
sector. The lab-frame free evolution is retained explicitly. -/
theorem naturalFiniteEcho_programmableSpectatorEndpoint (n : ℕ) (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ m ∈ centralRecurrenceLifts, Admitted (m + v.val) ↔ Admitted m)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts,
        m + v.val ≠ k + w.val)
    (v : Fin (n + 1) → Vertex) (hv : ∀ j, v j ∈ S)
    (hinj : Function.Injective v) (a b : Fin (n + 1)) (hab : a ≠ b)
    (J φ : ℝ) (hJ : 0 < J) :
    ∃ (P : FiniteRegisterEchoProgram n S v a b (Real.pi / (2 * J))) (z : ℂ),
      P.τ < Real.pi / (4 * J) ∧
      P.τ + (Real.pi / (2 * J) - P.τ) + P.τ + (Real.pi / (2 * J) - P.τ) =
        Real.pi / J ∧ ‖z‖ = 1 ∧
      (∀ c : (Fin (n + 1) → Bool) → ℂ,
        finiteRegisterEchoProgramEndpoint n S J (Real.pi / (2 * J)) v a b P
          (∑ w, c w • registerFiniteBasis n (fun k => naturalRegisterRing (v k)) w) =
        naturalFreeRegisterPropagator n S (12 + Real.pi / J)
          (∑ w, finiteRegisterEchoZZCoefficients n a b φ z c w •
            registerFiniteBasis n (fun k => naturalRegisterRing (v k)) w)) ∧
      (∀ fermionic : Bool, ∀ c : (Fin (n + 1) → Bool) → ℂ,
        finiteRegisterEchoProgramEndpoint n S J (Real.pi / (2 * J)) v a b P
          (registerFiniteExchange fermionic n
            (∑ w, c w • registerFiniteBasis n (fun k => naturalRegisterRing (v k)) w)) =
        naturalFreeRegisterPropagator n S (12 + Real.pi / J)
          (registerFiniteExchange fermionic n
            (∑ w, finiteRegisterEchoZZCoefficients n a b φ z c w •
              registerFiniteBasis n (fun k => naturalRegisterRing (v k)) w))) ∧
      (∀ c : (Fin (n + 1) → Bool) → ℂ,
        finiteRegisterEchoSpectatorDensity n a b
          (finiteRegisterEchoZZCoefficients n a b φ z c) =
        finiteRegisterEchoSpectatorDensity n a b c) := by
  obtain ⟨P,z,hτ,ht,hz,ho,he⟩ :=
    naturalFiniteEcho_programmableEndpoint n S hp hd v hv hinj a b hab J φ hJ
  refine ⟨P,z,hτ,ht,hz,?_,?_,finiteRegisterEchoZZ_spectatorDensity n a b hab φ z hz⟩
  · intro c
    rw [finiteRegisterEchoZZCoefficients_vector, map_smul]
    exact ho c
  · intro fermionic c
    rw [finiteRegisterEchoZZCoefficients_vector, map_smul, map_smul]
    exact he fermionic c


/-! ## Fusing the CZ phase corrections into the local inversions -/

/-- S† in the ring basis: false has phase one, true has phase -i. -/
@[expose] def finiteRegisterEchoCZBitPhase (b : Bool) : ℂ :=
  if b then -Complex.I else 1

theorem finiteRegisterEchoCZBitPhase_norm (b : Bool) :
    ‖finiteRegisterEchoCZBitPhase b‖ = 1 := by
  cases b <;> simp [finiteRegisterEchoCZBitPhase]

/-- S† X in the existing dark/bright coefficient basis. This is one
unitary request, not two consecutive local control blocks. -/
@[expose] def finiteRegisterEchoCZFlipMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 - Complex.I) / 2, -(1 + Complex.I) / 2;
     (1 + Complex.I) / 2, -(1 - Complex.I) / 2]

theorem finiteRegisterEchoCZFlipMatrix_unitary :
    finiteRegisterEchoCZFlipMatrix.conjTranspose * finiteRegisterEchoCZFlipMatrix = 1 := by
  have htwo : (starRingEnd ℂ) (2 : ℂ) = 2 := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num]
    simp only [map_add, map_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [finiteRegisterEchoCZFlipMatrix, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Complex.star_def] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring
  all_goals rw [htwo] <;> norm_num

theorem finiteRegisterEchoCZFlipMatrix_ring (b : Bool) :
    coordinatedApplyPair finiteRegisterEchoCZFlipMatrix
      (naturalRingCoefficients b).1 (naturalRingCoefficients b).2 =
    (finiteRegisterEchoCZBitPhase (!b) * (naturalRingCoefficients (!b)).1,
      finiteRegisterEchoCZBitPhase (!b) * (naturalRingCoefficients (!b)).2) := by
  cases b <;> apply Prod.ext <;>
    simp [finiteRegisterEchoCZFlipMatrix, coordinatedApplyPair, naturalRingCoefficients,
      finiteRegisterEchoCZBitPhase] <;> ring

theorem finiteRegisterEchoClockCZFlip_ring (s : ℝ) (b : Bool) :
    coordinatedApplyPair (finiteRegisterEchoClockMatrix s finiteRegisterEchoCZFlipMatrix)
      (coordinatedApplyPair (naturalFreeMatrix s)
        (naturalRingCoefficients b).1 (naturalRingCoefficients b).2).1
      (coordinatedApplyPair (naturalFreeMatrix s)
        (naturalRingCoefficients b).1 (naturalRingCoefficients b).2).2 =
    (finiteRegisterEchoCZBitPhase (!b) *
      (coordinatedApplyPair (naturalFreeMatrix s)
        (naturalRingCoefficients (!b)).1 (naturalRingCoefficients (!b)).2).1,
     finiteRegisterEchoCZBitPhase (!b) *
      (coordinatedApplyPair (naturalFreeMatrix s)
        (naturalRingCoefficients (!b)).1 (naturalRingCoefficients (!b)).2).2) := by
  rw [coordinatedApplyPair_mul, finiteRegisterEchoClockMatrix_intertwine,
    ← coordinatedApplyPair_mul, finiteRegisterEchoCZFlipMatrix_ring,
    coordinatedApplyPair_scale_input]

theorem finiteRegisterEchoClockCZFlip_factor (v : Vertex) (s : ℝ) (b : Bool) :
    radialEnergyPhase (radialRingEnergy b) s •
      naturalSelectedGateFactor v v
        (finiteRegisterEchoClockMatrix s finiteRegisterEchoCZFlipMatrix)
        (naturalRingCoefficients b) =
    finiteRegisterEchoCZBitPhase (!b) •
      (radialEnergyPhase (radialRingEnergy (!b)) s • naturalRegisterRing v (!b)) := by
  have h := finiteRegisterEchoClockCZFlip_ring s b
  rw [finiteRegisterEcho_freeMatrix_ring s b,
    finiteRegisterEcho_freeMatrix_ring s (!b)] at h
  simp only [coordinatedApplyPair_scale_input] at h
  have he := congrArg (naturalRegisterState v) h
  rw [naturalRegisterState_phase, naturalRegisterState_phase, naturalRegisterState_phase,
    naturalRingCoefficients_state v (!b)] at he
  simpa [naturalSelectedGateFactor] using he

/-- An arbitrary coherent input receives the phase on the flipped
selected bit while all spectator free phases are retained. -/
theorem finiteRegisterEchoClockCZFlip_vector (n : ℕ)
    (v : Fin (n + 1) → Vertex) (hinj : Function.Injective v)
    (a : Fin (n + 1)) (s : ℝ) (c : (Fin (n + 1) → Bool) → ℂ) :
    naturalSelectedGateVector n v (v a)
      (finiteRegisterEchoClockMatrix s finiteRegisterEchoCZFlipMatrix)
      (fun w => c w * radialEnergyPhase (∑ k, radialRingEnergy (w k)) s) =
    ∑ w, (c w * radialEnergyPhase
      (∑ k, radialRingEnergy (finiteRegisterEchoFlip n a w k)) s) •
      (finiteRegisterEchoCZBitPhase (!(w a)) •
        registerFiniteBasis n (fun k => naturalRegisterRing (v k))
          (finiteRegisterEchoFlip n a w)) := by
  classical
  unfold naturalSelectedGateVector
  apply Finset.sum_congr rfl
  intro w _
  rw [← smul_smul, ← smul_smul, parallelEnergyPhase_sum, parallelEnergyPhase_sum,
    ← registerNonemptyProduct_phase]
  unfold registerFiniteBasis
  let d := finiteRegisterEchoCZBitPhase (!(w a))
  let f : Fin (n + 1) → RegisterL2 Vertex := fun k =>
    radialEnergyPhase (radialRingEnergy (finiteRegisterEchoFlip n a w k)) s •
      naturalRegisterRing (v k) (finiteRegisterEchoFlip n a w k)
  have he : (fun k => radialEnergyPhase (radialRingEnergy (w k)) s •
      naturalSelectedGateFactor (v a) (v k)
        (finiteRegisterEchoClockMatrix s finiteRegisterEchoCZFlipMatrix)
        (naturalRingCoefficients (w k))) =
      fun k => (if v k = v a then d else 1) • f k := by
    funext k
    by_cases h : k = a
    · subst k
      simp only [d, f, finiteRegisterEchoFlip, if_pos rfl]
      simpa using finiteRegisterEchoClockCZFlip_factor (v a) s (w a)
    · have hne : v k ≠ v a := fun e => h (hinj e)
      rw [naturalSelectedGateFactor_spectator _ _ _ _ hne,
        naturalRingCoefficients_state]
      simp [f, finiteRegisterEchoFlip, h, hne]
  rw [he, registerNonemptyProduct_phase, naturalSelectedPhase_product n v hinj a d]
  dsimp only [f,d]
  rw [registerNonemptyProduct_phase]
  simp only [smul_smul]
  congr 1
  ring

/-- One bounded physical local block of length three implements S†X
in the common interaction frame, including its nonconstant bit phase.
Its trajectory preserves the encoded plane and norm in all statistics. -/
theorem naturalFiniteEchoClockCZFlip_block (n : ℕ) (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ m ∈ centralRecurrenceLifts, Admitted (m + v.val) ↔ Admitted m)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts,
        m + v.val ≠ k + w.val)
    (v : Fin (n + 1) → Vertex) (hv : ∀ j, v j ∈ S)
    (hinj : Function.Injective v) (a : Fin (n + 1)) (s : ℝ) :
    ∃ p θ q : ℝ, ∃ z : ℂ, |p| ≤ Real.pi ∧ |q| ≤ Real.pi ∧
      0 ≤ θ ∧ θ ≤ Real.pi / 2 ∧ ‖z‖ = 1 ∧
      (∀ c : (Fin (n + 1) → Bool) → ℂ,
        naturalSelectedRegisterProtocol n S (v a) p θ q
          (naturalFreeRegisterPropagator n S s
            (∑ w, c w • registerFiniteBasis n (fun k => naturalRegisterRing (v k)) w)) 3 =
        z • naturalFreeRegisterPropagator n S (s + 3)
          (∑ w, c w • (finiteRegisterEchoCZBitPhase (!(w a)) •
            registerFiniteBasis n (fun k => naturalRegisterRing (v k))
              (finiteRegisterEchoFlip n a w)))) ∧
      (∀ f : NaturalFiniteRegisterHilbert n,
        f ∈ registerFinitePlane n (fun k => naturalRegisterRing (v k)) →
        ∀ t : ℝ, naturalSelectedRegisterProtocol n S (v a) p θ q f t ∈
          registerFinitePlane n (fun k => naturalRegisterRing (v k)) ∧
          ‖naturalSelectedRegisterProtocol n S (v a) p θ q f t‖ = ‖f‖) ∧
      (∀ fermionic : Bool, ∀ f : NaturalFiniteRegisterHilbert n,
        f ∈ naturalFiniteExchangePlane fermionic n v →
        ∀ t : ℝ, naturalSelectedRegisterProtocol n S (v a) p θ q f t ∈
          naturalFiniteExchangePlane fermionic n v ∧
          ‖naturalSelectedRegisterProtocol n S (v a) p θ q f t‖ = ‖f‖) := by
  classical
  let U := finiteRegisterEchoClockMatrix s finiteRegisterEchoCZFlipMatrix
  have hu : U.conjTranspose * U = 1 :=
    finiteRegisterEchoClockMatrix_unitary s _ finiteRegisterEchoCZFlipMatrix_unitary
  obtain ⟨p, θ, q, z, hpB, hqB, hθ0, hθ1, hz, he, hm, _, hxm⟩ :=
    naturalSelectedRegister_allStatistics_gate_bounded n S hp hd v hv hinj a U hu
  have hr (k : Fin (n + 1)) : 4 < ‖position (v k)‖ := (hp (v k) (hv k)).1
  have hrec (k : Fin (n + 1)) : ∀ m ∈ centralRecurrenceLifts,
      Admitted (m + (v k).val) ↔ Admitted m := (hp (v k) (hv k)).2
  refine ⟨p,θ,q,z,hpB,hqB,hθ0,hθ1,hz,?_,hm,hxm⟩
  intro c
  have hinput : naturalFreeRegisterPropagator n S s
      (∑ w, c w • registerFiniteBasis n (fun k => naturalRegisterRing (v k)) w) =
      ∑ w, (c w * radialEnergyPhase (∑ k, radialRingEnergy (w k)) s) •
        registerFiniteBasis n (fun k => naturalRegisterRing (v k)) w := by
    simp only [map_sum, map_smul,
      naturalFiniteFreePropagator_basis_family n S s v hr hrec, smul_smul]
  rw [hinput, he]
  dsimp only [U]
  rw [finiteRegisterEchoClockCZFlip_vector n v hinj a s c]
  congr 1
  simp only [map_sum, map_smul,
    naturalFiniteFreePropagator_basis_family n S 3 v hr hrec,
    naturalFiniteFreePropagator_basis_family n S (s + 3) v hr hrec,
    smul_smul, finiteRegisterEcho_phase_add_time]
  apply Finset.sum_congr rfl
  intro w _
  congr 1
  ring

theorem finiteRegisterEcho_phase_half_pi :
    radialEnergyPhase (Real.pi / 2) 1 = -Complex.I := by
  simp only [radialEnergyPhase, ← Complex.exp_eq_exp_ℂ, Complex.ofReal_one,
    Complex.ofReal_div, Complex.ofReal_ofNat]
  rw [show (1 : ℂ) * (-Complex.I) * ((Real.pi : ℂ) / 2) =
    -((Real.pi : ℂ) / 2) * Complex.I by ring]
  simpa only [neg_div] using Complex.exp_neg_pi_div_two_mul_I

/-- The diagonal sign of CZ on the logical pair. -/
@[expose] def finiteRegisterEchoCZSign (a b : Bool) : ℂ :=
  if a && b then -1 else 1

/-- The two fused S† corrections and the programmed π/4 ZZ
interaction give CZ up to one state-independent phase. -/
theorem finiteRegisterEchoCZ_phase_identity (a b : Bool) :
    finiteRegisterEchoCZBitPhase a * finiteRegisterEchoCZBitPhase b *
      radialEnergyPhase (Real.pi / 4 * radialRingSign a * radialRingSign b) 1 =
    radialEnergyPhase (Real.pi / 4) 1 * finiteRegisterEchoCZSign a b := by
  have h : radialEnergyPhase (-Real.pi / 4) 1 * (-Complex.I) =
      radialEnergyPhase (Real.pi / 4) 1 := by
    rw [← finiteRegisterEcho_phase_half_pi, ← finiteRegisterEcho_phase_add]
    congr 1
    ring
  cases a <;> cases b
  · simp [finiteRegisterEchoCZBitPhase, finiteRegisterEchoCZSign, radialRingSign]
  · simpa [finiteRegisterEchoCZBitPhase, finiteRegisterEchoCZSign, radialRingSign,
      mul_comm, neg_div] using h
  · simpa [finiteRegisterEchoCZBitPhase, finiteRegisterEchoCZSign, radialRingSign,
      mul_comm, neg_div] using h
  · simp [finiteRegisterEchoCZBitPhase, finiteRegisterEchoCZSign, radialRingSign,
      Complex.I_mul_I]


/-! ## Reusable physical control programs and the four-block CZ gate -/

structure FiniteRegisterEchoControlBlock (n : ℕ) (S : Finset Vertex)
    (v : Fin (n + 1) → Vertex) (a : Fin (n + 1)) where
  p : ℝ
  θ : ℝ
  q : ℝ
  z : ℂ
  pBound : |p| ≤ Real.pi
  qBound : |q| ≤ Real.pi
  thetaNonneg : 0 ≤ θ
  thetaBound : θ ≤ Real.pi / 2
  phaseNorm : ‖z‖ = 1
  orderedMemNorm : ∀ f : NaturalFiniteRegisterHilbert n,
    f ∈ registerFinitePlane n (fun k => naturalRegisterRing (v k)) →
    ∀ t : ℝ, naturalSelectedRegisterProtocol n S (v a) p θ q f t ∈
      registerFinitePlane n (fun k => naturalRegisterRing (v k)) ∧
      ‖naturalSelectedRegisterProtocol n S (v a) p θ q f t‖ = ‖f‖
  exchangeMemNorm : ∀ fermionic : Bool, ∀ f : NaturalFiniteRegisterHilbert n,
    f ∈ naturalFiniteExchangePlane fermionic n v →
    ∀ t : ℝ, naturalSelectedRegisterProtocol n S (v a) p θ q f t ∈
      naturalFiniteExchangePlane fermionic n v ∧
      ‖naturalSelectedRegisterProtocol n S (v a) p θ q f t‖ = ‖f‖


/-- A fused local inversion has the same physical control and
a possibly bit-dependent output phase. -/
structure FiniteRegisterEchoCZBlock (n : ℕ) (S : Finset Vertex)
    (v : Fin (n + 1) → Vertex) (a : Fin (n + 1)) (s : ℝ) where
  control : FiniteRegisterEchoControlBlock n S v a
  endpoint : ∀ w : Fin (n + 1) → Bool,
    finiteRegisterEchoLocalEndpoint n S (v a) control.p control.θ control.q
      (finiteRegisterEchoWord n S v s w) =
    (control.z * finiteRegisterEchoCZBitPhase (!(w a))) •
      finiteRegisterEchoWord n S v (s + 3) (finiteRegisterEchoFlip n a w)

@[expose] def finiteRegisterEchoControlOfFlip (n : ℕ) (S : Finset Vertex)
    (v : Fin (n + 1) → Vertex) (a : Fin (n + 1)) (s : ℝ)
    (A : FiniteRegisterEchoLocalBlock n S v a s) :
    FiniteRegisterEchoControlBlock n S v a :=
  ⟨A.p,A.θ,A.q,A.z,A.pBound,A.qBound,A.thetaNonneg,A.thetaBound,A.phaseNorm,
    A.orderedMemNorm,A.exchangeMemNorm⟩

theorem finiteRegisterEchoCZBlock_exists (n : ℕ) (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ m ∈ centralRecurrenceLifts, Admitted (m + v.val) ↔ Admitted m)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts,
        m + v.val ≠ k + w.val)
    (v : Fin (n + 1) → Vertex) (hv : ∀ j, v j ∈ S)
    (hinj : Function.Injective v) (a : Fin (n + 1)) (s : ℝ) :
    Nonempty (FiniteRegisterEchoCZBlock n S v a s) := by
  classical
  obtain ⟨p,θ,q,z,hpB,hqB,hθ0,hθ1,hz,he,hm,hxm⟩ :=
    naturalFiniteEchoClockCZFlip_block n S hp hd v hv hinj a s
  refine ⟨⟨⟨p,θ,q,z,hpB,hqB,hθ0,hθ1,hz,hm,hxm⟩,?_⟩⟩
  intro w
  have hsum (g : (Fin (n + 1) → Bool) → NaturalFiniteRegisterHilbert n) :
      (∑ u, (if u = w then (1 : ℂ) else 0) • g u) = g w := by
    rw [Finset.sum_eq_single w]
    · simp
    · intro u _ hu
      simp [hu]
    · simp
  rw [finiteRegisterEchoLocalEndpoint_apply]
  unfold finiteRegisterEchoWord
  have h := he (fun u => if u = w then 1 else 0)
  rw [hsum, hsum, map_smul, smul_smul] at h
  exact h

structure FiniteRegisterEchoControlProgram (n : ℕ) (S : Finset Vertex)
    (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1)) (Q : ℝ) where
  τ : ℝ
  tauNonneg : 0 ≤ τ
  complementNonneg : 0 ≤ Q - τ
  A₁ : FiniteRegisterEchoControlBlock n S v a
  A₂ : FiniteRegisterEchoControlBlock n S v b
  A₃ : FiniteRegisterEchoControlBlock n S v a
  A₄ : FiniteRegisterEchoControlBlock n S v b

@[expose] def finiteRegisterEchoControlSequence (n : ℕ) (S : Finset Vertex)
    (J τ Q : ℝ) (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (A₁ : FiniteRegisterEchoControlBlock n S v a)
    (A₂ : FiniteRegisterEchoControlBlock n S v b)
    (A₃ : FiniteRegisterEchoControlBlock n S v a)
    (A₄ : FiniteRegisterEchoControlBlock n S v b) :
    NaturalFiniteRegisterHilbert n →L[ℂ] NaturalFiniteRegisterHilbert n :=
  let R := registerPropagator (naturalParallelRadialHamiltonian n J
    (finiteRegisterRadialRange n v))
  let L₁ := finiteRegisterEchoLocalEndpoint n S (v a) A₁.p A₁.θ A₁.q
  let L₂ := finiteRegisterEchoLocalEndpoint n S (v b) A₂.p A₂.θ A₂.q
  let L₃ := finiteRegisterEchoLocalEndpoint n S (v a) A₃.p A₃.θ A₃.q
  let L₄ := finiteRegisterEchoLocalEndpoint n S (v b) A₄.p A₄.θ A₄.q
  L₄.comp ((R (Q - τ)).comp (L₃.comp ((R τ).comp
    (L₂.comp ((R (Q - τ)).comp (L₁.comp (R τ)))))))

theorem finiteRegisterEchoControlSequence_exchange (fermionic : Bool) (n : ℕ)
    (S : Finset Vertex) (J τ Q : ℝ) (v : Fin (n + 1) → Vertex)
    (a b : Fin (n + 1))
    (A₁ : FiniteRegisterEchoControlBlock n S v a)
    (A₂ : FiniteRegisterEchoControlBlock n S v b)
    (A₃ : FiniteRegisterEchoControlBlock n S v a)
    (A₄ : FiniteRegisterEchoControlBlock n S v b)
    (g : NaturalFiniteRegisterHilbert n) :
    finiteRegisterEchoControlSequence n S J τ Q v a b A₁ A₂ A₃ A₄
      (registerFiniteExchange fermionic n g) =
    registerFiniteExchange fermionic n
      (finiteRegisterEchoControlSequence n S J τ Q v a b A₁ A₂ A₃ A₄ g) := by
  simp only [finiteRegisterEchoControlSequence, ContinuousLinearMap.comp_apply,
    finiteRegisterEchoLocalEndpoint_apply, naturalParallelRadialPropagator_exchange,
    naturalSelectedRegisterProtocol_exchange]

@[expose] def finiteRegisterEchoControlProgramEndpoint (n : ℕ) (S : Finset Vertex)
    (J Q : ℝ) (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (P : FiniteRegisterEchoControlProgram n S v a b Q) :
    NaturalFiniteRegisterHilbert n →L[ℂ] NaturalFiniteRegisterHilbert n :=
  finiteRegisterEchoControlSequence n S J P.τ Q v a b P.A₁ P.A₂ P.A₃ P.A₄

theorem finiteRegisterEchoControlProgramEndpoint_exchange (fermionic : Bool) (n : ℕ)
    (S : Finset Vertex) (J Q : ℝ) (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (P : FiniteRegisterEchoControlProgram n S v a b Q) (g : NaturalFiniteRegisterHilbert n) :
    finiteRegisterEchoControlProgramEndpoint n S J Q v a b P (registerFiniteExchange fermionic n g) =
    registerFiniteExchange fermionic n (finiteRegisterEchoControlProgramEndpoint n S J Q v a b P g) :=
  finiteRegisterEchoControlSequence_exchange fermionic n S J P.τ Q v a b P.A₁ P.A₂ P.A₃ P.A₄ g

@[expose] def finiteRegisterEchoControlProgramPath (n : ℕ) (S : Finset Vertex)
    (J Q : ℝ) (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (P : FiniteRegisterEchoControlProgram n S v a b Q)
    (g : NaturalFiniteRegisterHilbert n) (t : ℝ) : NaturalFiniteRegisterHilbert n :=
  let R := registerPropagator (naturalParallelRadialHamiltonian n J
    (finiteRegisterRadialRange n v))
  let L₁ := naturalSelectedRegisterProtocol n S (v a) P.A₁.p P.A₁.θ P.A₁.q
  let L₂ := naturalSelectedRegisterProtocol n S (v b) P.A₂.p P.A₂.θ P.A₂.q
  let L₃ := naturalSelectedRegisterProtocol n S (v a) P.A₃.p P.A₃.θ P.A₃.q
  let L₄ := naturalSelectedRegisterProtocol n S (v b) P.A₄.p P.A₄.θ P.A₄.q
  let s₁ := P.τ
  let s₂ := s₁ + 3
  let s₃ := s₂ + (Q - P.τ)
  let s₄ := s₃ + 3
  let s₅ := s₄ + P.τ
  let s₆ := s₅ + 3
  let s₇ := s₆ + (Q - P.τ)
  let g₁ := R P.τ g
  let g₂ := L₁ g₁ 3
  let g₃ := R (Q - P.τ) g₂
  let g₄ := L₂ g₃ 3
  let g₅ := R P.τ g₄
  let g₆ := L₃ g₅ 3
  let g₇ := R (Q - P.τ) g₆
  if t ≤ s₁ then R t g
  else if t ≤ s₂ then L₁ g₁ (t - s₁)
  else if t ≤ s₃ then R (t - s₂) g₂
  else if t ≤ s₄ then L₂ g₃ (t - s₃)
  else if t ≤ s₅ then R (t - s₄) g₄
  else if t ≤ s₆ then L₃ g₅ (t - s₅)
  else if t ≤ s₇ then R (t - s₆) g₆
  else L₄ g₇ (t - s₇)

theorem finiteRegisterEchoControlProgramPath_initial (n : ℕ) (S : Finset Vertex)
    (J Q : ℝ) (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (P : FiniteRegisterEchoControlProgram n S v a b Q) (g : NaturalFiniteRegisterHilbert n) :
    finiteRegisterEchoControlProgramPath n S J Q v a b P g 0 = g := by
  simp only [finiteRegisterEchoControlProgramPath, if_pos P.tauNonneg, registerPropagator_zero]

theorem finiteRegisterEchoControlProgramPath_final (n : ℕ) (S : Finset Vertex)
    (J Q : ℝ) (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (P : FiniteRegisterEchoControlProgram n S v a b Q) (g : NaturalFiniteRegisterHilbert n) :
    finiteRegisterEchoControlProgramPath n S J Q v a b P g (12 + 2 * Q) =
      finiteRegisterEchoControlProgramEndpoint n S J Q v a b P g := by
  have hτ := P.tauNonneg
  have hcomp := P.complementNonneg
  have h₁ : ¬ 12 + 2 * Q ≤ P.τ := by linarith
  have h₂ : ¬ 12 + 2 * Q ≤ P.τ + 3 := by linarith
  have h₃ : ¬ 12 + 2 * Q ≤ P.τ + 3 + (Q - P.τ) := by linarith
  have h₄ : ¬ 12 + 2 * Q ≤ P.τ + 3 + (Q - P.τ) + 3 := by linarith
  have h₅ : ¬ 12 + 2 * Q ≤ P.τ + 3 + (Q - P.τ) + 3 + P.τ := by linarith
  have h₆ : ¬ 12 + 2 * Q ≤ P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3 := by linarith
  have h₇ : ¬ 12 + 2 * Q ≤ P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3 + (Q - P.τ) := by linarith
  have ht : 12 + 2 * Q - (P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3 + (Q - P.τ)) = 3 := by ring
  simp only [finiteRegisterEchoControlProgramPath, h₁, h₂, h₃, h₄, h₅, h₆, h₇, ht,
    if_false, finiteRegisterEchoControlProgramEndpoint, finiteRegisterEchoControlSequence,
    ContinuousLinearMap.comp_apply, finiteRegisterEchoLocalEndpoint_apply]

/-- Every part of the actual chronological path commutes with the
normalized exchange maps, not just the final operator. -/
theorem finiteRegisterEchoControlProgramPath_exchange (fermionic : Bool) (n : ℕ)
    (S : Finset Vertex) (J Q : ℝ) (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (P : FiniteRegisterEchoControlProgram n S v a b Q)
    (g : NaturalFiniteRegisterHilbert n) (t : ℝ) :
    finiteRegisterEchoControlProgramPath n S J Q v a b P
      (registerFiniteExchange fermionic n g) t =
    registerFiniteExchange fermionic n
      (finiteRegisterEchoControlProgramPath n S J Q v a b P g t) := by
  unfold finiteRegisterEchoControlProgramPath
  dsimp only
  split_ifs <;> simp only [naturalParallelRadialPropagator_exchange,
    naturalSelectedRegisterProtocol_exchange]

/-- A shared invariant-plane argument for all eight stages.
Only the two verified types of block are used. -/
private theorem finiteRegisterEchoControlProgramPath_mem_norm_aux (n : ℕ) (S : Finset Vertex)
    (J Q : ℝ) (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (P : FiniteRegisterEchoControlProgram n S v a b Q)
    (K : Submodule ℂ (NaturalFiniteRegisterHilbert n))
    (hR : ∀ (u : ℝ) (f : NaturalFiniteRegisterHilbert n), f ∈ K →
      registerPropagator (naturalParallelRadialHamiltonian n J
        (finiteRegisterRadialRange n v)) u f ∈ K ∧
      ‖registerPropagator (naturalParallelRadialHamiltonian n J
        (finiteRegisterRadialRange n v)) u f‖ = ‖f‖)
    (h₁ : ∀ f : NaturalFiniteRegisterHilbert n, f ∈ K → ∀ u : ℝ,
      naturalSelectedRegisterProtocol n S (v a) P.A₁.p P.A₁.θ P.A₁.q f u ∈ K ∧
      ‖naturalSelectedRegisterProtocol n S (v a) P.A₁.p P.A₁.θ P.A₁.q f u‖ = ‖f‖)
    (h₂ : ∀ f : NaturalFiniteRegisterHilbert n, f ∈ K → ∀ u : ℝ,
      naturalSelectedRegisterProtocol n S (v b) P.A₂.p P.A₂.θ P.A₂.q f u ∈ K ∧
      ‖naturalSelectedRegisterProtocol n S (v b) P.A₂.p P.A₂.θ P.A₂.q f u‖ = ‖f‖)
    (h₃ : ∀ f : NaturalFiniteRegisterHilbert n, f ∈ K → ∀ u : ℝ,
      naturalSelectedRegisterProtocol n S (v a) P.A₃.p P.A₃.θ P.A₃.q f u ∈ K ∧
      ‖naturalSelectedRegisterProtocol n S (v a) P.A₃.p P.A₃.θ P.A₃.q f u‖ = ‖f‖)
    (h₄ : ∀ f : NaturalFiniteRegisterHilbert n, f ∈ K → ∀ u : ℝ,
      naturalSelectedRegisterProtocol n S (v b) P.A₄.p P.A₄.θ P.A₄.q f u ∈ K ∧
      ‖naturalSelectedRegisterProtocol n S (v b) P.A₄.p P.A₄.θ P.A₄.q f u‖ = ‖f‖)
    (g : NaturalFiniteRegisterHilbert n) (hg : g ∈ K) (t : ℝ) :
    finiteRegisterEchoControlProgramPath n S J Q v a b P g t ∈ K ∧
      ‖finiteRegisterEchoControlProgramPath n S J Q v a b P g t‖ = ‖g‖ := by
  have m₁ := hR P.τ g hg
  have m₂ := h₁ _ m₁.1 3
  have m₃ := hR (Q - P.τ) _ m₂.1
  have m₄ := h₂ _ m₃.1 3
  have m₅ := hR P.τ _ m₄.1
  have m₆ := h₃ _ m₅.1 3
  have m₇ := hR (Q - P.τ) _ m₆.1
  unfold finiteRegisterEchoControlProgramPath
  dsimp only
  split_ifs
  · exact hR _ _ hg
  · exact ⟨(h₁ _ m₁.1 _).1, (h₁ _ m₁.1 _).2.trans m₁.2⟩
  · exact ⟨(hR _ _ m₂.1).1, (hR _ _ m₂.1).2.trans (m₂.2.trans m₁.2)⟩
  · exact ⟨(h₂ _ m₃.1 _).1, (h₂ _ m₃.1 _).2.trans (m₃.2.trans (m₂.2.trans m₁.2))⟩
  · exact ⟨(hR _ _ m₄.1).1, (hR _ _ m₄.1).2.trans
      (m₄.2.trans (m₃.2.trans (m₂.2.trans m₁.2)))⟩
  · exact ⟨(h₃ _ m₅.1 _).1, (h₃ _ m₅.1 _).2.trans
      (m₅.2.trans (m₄.2.trans (m₃.2.trans (m₂.2.trans m₁.2))))⟩
  · exact ⟨(hR _ _ m₆.1).1, (hR _ _ m₆.1).2.trans
      (m₆.2.trans (m₅.2.trans (m₄.2.trans (m₃.2.trans (m₂.2.trans m₁.2)))))⟩
  · exact ⟨(h₄ _ m₇.1 _).1, (h₄ _ m₇.1 _).2.trans
      (m₇.2.trans (m₆.2.trans (m₅.2.trans (m₄.2.trans (m₃.2.trans
        (m₂.2.trans m₁.2))))))⟩

theorem finiteRegisterEchoControlProgramPath_mem_norm (n : ℕ) (S : Finset Vertex)
    (J Q : ℝ) (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (P : FiniteRegisterEchoControlProgram n S v a b Q)
    (hr : ∀ i, 4 < ‖position (v i)‖)
    (hv : ∀ i, ∀ m ∈ centralRecurrenceLifts,
      Admitted (m + (v i).val) ↔ Admitted m)
    (g : NaturalFiniteRegisterHilbert n)
    (hg : g ∈ registerFinitePlane n (fun k => naturalRegisterRing (v k))) (t : ℝ) :
    finiteRegisterEchoControlProgramPath n S J Q v a b P g t ∈
      registerFinitePlane n (fun k => naturalRegisterRing (v k)) ∧
    ‖finiteRegisterEchoControlProgramPath n S J Q v a b P g t‖ = ‖g‖ :=
  finiteRegisterEchoControlProgramPath_mem_norm_aux n S J Q v a b P _
    (fun u f hf => naturalFiniteRadialPropagator_mem_norm n J u v hr hv f hf)
    P.A₁.orderedMemNorm P.A₂.orderedMemNorm P.A₃.orderedMemNorm P.A₄.orderedMemNorm g hg t

theorem finiteRegisterEchoControlProgramPath_exchange_mem_norm (fermionic : Bool) (n : ℕ)
    (S : Finset Vertex) (J Q : ℝ) (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (P : FiniteRegisterEchoControlProgram n S v a b Q)
    (hr : ∀ i, 4 < ‖position (v i)‖)
    (hv : ∀ i, ∀ m ∈ centralRecurrenceLifts,
      Admitted (m + (v i).val) ↔ Admitted m)
    (g : NaturalFiniteRegisterHilbert n)
    (hg : g ∈ naturalFiniteExchangePlane fermionic n v) (t : ℝ) :
    finiteRegisterEchoControlProgramPath n S J Q v a b P g t ∈
      naturalFiniteExchangePlane fermionic n v ∧
    ‖finiteRegisterEchoControlProgramPath n S J Q v a b P g t‖ = ‖g‖ :=
  finiteRegisterEchoControlProgramPath_mem_norm_aux n S J Q v a b P _
    (fun u f hf => naturalFiniteRadialExchange_mem_norm fermionic n J u v hr hv f hf)
    (P.A₁.exchangeMemNorm fermionic) (P.A₂.exchangeMemNorm fermionic)
    (P.A₃.exchangeMemNorm fermionic) (P.A₄.exchangeMemNorm fermionic) g hg t

theorem finiteRegisterEchoControlProgramPath_occupation (n : ℕ) (S : Finset Vertex)
    (J Q : ℝ) (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (P : FiniteRegisterEchoControlProgram n S v a b Q)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts,
        m + v.val ≠ k + w.val)
    (hS : ∀ j, v j ∈ S) (hinj : Function.Injective v)
    (hr : ∀ i, 4 < ‖position (v i)‖)
    (hv : ∀ i, ∀ m ∈ centralRecurrenceLifts,
      Admitted (m + (v i).val) ↔ Admitted m)
    (g : NaturalFiniteRegisterHilbert n)
    (hg : g ∈ registerFinitePlane n (fun k => naturalRegisterRing (v k)))
    (t : ℝ) (x : RegisterNonemptyCoordinates Vertex n)
    (hx : finiteRegisterEchoControlProgramPath n S J Q v a b P g t x ≠ 0) :
    ∀ j, ∃! k, naturalRegisterCell (v j) (registerCoordinates n x k) :=
  naturalFinitePlane_occupation n S hd v hS hinj _
    (finiteRegisterEchoControlProgramPath_mem_norm n S J Q v a b P hr hv g hg t).1 x hx

theorem finiteRegisterEchoControlProgramPath_exchange_occupation (fermionic : Bool) (n : ℕ)
    (S : Finset Vertex) (J Q : ℝ) (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (P : FiniteRegisterEchoControlProgram n S v a b Q)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts,
        m + v.val ≠ k + w.val)
    (hS : ∀ j, v j ∈ S) (hinj : Function.Injective v)
    (hr : ∀ i, 4 < ‖position (v i)‖)
    (hv : ∀ i, ∀ m ∈ centralRecurrenceLifts,
      Admitted (m + (v i).val) ↔ Admitted m)
    (g : NaturalFiniteRegisterHilbert n)
    (hg : g ∈ naturalFiniteExchangePlane fermionic n v)
    (t : ℝ) (x : RegisterNonemptyCoordinates Vertex n)
    (hx : finiteRegisterEchoControlProgramPath n S J Q v a b P g t x ≠ 0) :
    ∀ j, ∃! k, naturalRegisterCell (v j) (registerCoordinates n x k) :=
  naturalFiniteExchange_occupation fermionic n S hd v hS hinj _
    (finiteRegisterEchoControlProgramPath_exchange_mem_norm fermionic n S J Q v a b P hr hv g hg t).1 x hx


set_option maxHeartbeats 1000000 in
/-- Continuity at every switch, also when a radial interval has
zero duration. The individual local block is already continuous
at its own two internal pulse switches. -/
theorem finiteRegisterEchoControlProgramPath_continuous (n : ℕ) (S : Finset Vertex) (J Q : ℝ)
    (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (P : FiniteRegisterEchoControlProgram n S v a b Q)
    (g : NaturalFiniteRegisterHilbert n) :
    Continuous (finiteRegisterEchoControlProgramPath n S J Q v a b P g) := by
  have hτ := P.tauNonneg
  have hc := P.complementNonneg
  unfold finiteRegisterEchoControlProgramPath
  dsimp only
  apply Continuous.if
  · intro t ht
    change t ∈ frontier (Set.Iic (P.τ)) at ht
    rw [frontier_Iic, Set.mem_singleton_iff] at ht
    subst t
    simp only [if_pos (show P.τ ≤ P.τ + 3 by linarith), sub_self, registerPropagator_zero,
      finiteRegisterEchoLocal_initial]
  · exact registerPropagator_continuous (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) _
  · apply Continuous.if
    · intro t ht
      change t ∈ frontier (Set.Iic (P.τ + 3)) at ht
      rw [frontier_Iic, Set.mem_singleton_iff] at ht
      subst t
      simp only [if_pos (show P.τ + 3 ≤ P.τ + 3 + (Q - P.τ) by linarith), sub_self, registerPropagator_zero,
        finiteRegisterEchoLocal_initial, show (P.τ + 3) - (P.τ) = 3 by ring]
    · exact (finiteRegisterEchoLocal_continuous n S (v a) _ _ _ _).comp (continuous_id.sub continuous_const)
    · apply Continuous.if
      · intro t ht
        change t ∈ frontier (Set.Iic (P.τ + 3 + (Q - P.τ))) at ht
        rw [frontier_Iic, Set.mem_singleton_iff] at ht
        subst t
        simp only [if_pos (show P.τ + 3 + (Q - P.τ) ≤ P.τ + 3 + (Q - P.τ) + 3 by linarith), sub_self, registerPropagator_zero,
          finiteRegisterEchoLocal_initial, show (P.τ + 3 + (Q - P.τ)) - (P.τ + 3) = (Q - P.τ) by ring]
      · exact (registerPropagator_continuous (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) _).comp (continuous_id.sub continuous_const)
      · apply Continuous.if
        · intro t ht
          change t ∈ frontier (Set.Iic (P.τ + 3 + (Q - P.τ) + 3)) at ht
          rw [frontier_Iic, Set.mem_singleton_iff] at ht
          subst t
          simp only [if_pos (show P.τ + 3 + (Q - P.τ) + 3 ≤ P.τ + 3 + (Q - P.τ) + 3 + P.τ by linarith), sub_self, registerPropagator_zero,
            finiteRegisterEchoLocal_initial, show (P.τ + 3 + (Q - P.τ) + 3) - (P.τ + 3 + (Q - P.τ)) = 3 by ring]
        · exact (finiteRegisterEchoLocal_continuous n S (v b) _ _ _ _).comp (continuous_id.sub continuous_const)
        · apply Continuous.if
          · intro t ht
            change t ∈ frontier (Set.Iic (P.τ + 3 + (Q - P.τ) + 3 + P.τ)) at ht
            rw [frontier_Iic, Set.mem_singleton_iff] at ht
            subst t
            simp only [if_pos (show P.τ + 3 + (Q - P.τ) + 3 + P.τ ≤ P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3 by linarith), sub_self, registerPropagator_zero,
              finiteRegisterEchoLocal_initial, show (P.τ + 3 + (Q - P.τ) + 3 + P.τ) - (P.τ + 3 + (Q - P.τ) + 3) = P.τ by ring]
          · exact (registerPropagator_continuous (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) _).comp (continuous_id.sub continuous_const)
          · apply Continuous.if
            · intro t ht
              change t ∈ frontier (Set.Iic (P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3)) at ht
              rw [frontier_Iic, Set.mem_singleton_iff] at ht
              subst t
              simp only [if_pos (show P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3 ≤ P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3 + (Q - P.τ) by linarith), sub_self, registerPropagator_zero,
                finiteRegisterEchoLocal_initial, show (P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3) - (P.τ + 3 + (Q - P.τ) + 3 + P.τ) = 3 by ring]
            · exact (finiteRegisterEchoLocal_continuous n S (v a) _ _ _ _).comp (continuous_id.sub continuous_const)
            · apply Continuous.if
              · intro t ht
                change t ∈ frontier (Set.Iic (P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3 + (Q - P.τ))) at ht
                rw [frontier_Iic, Set.mem_singleton_iff] at ht
                subst t
                simp only [sub_self, registerPropagator_zero,
                  finiteRegisterEchoLocal_initial, show (P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3 + (Q - P.τ)) - (P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3) = (Q - P.τ) by ring]
              · exact (registerPropagator_continuous (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) _).comp (continuous_id.sub continuous_const)
              · exact (finiteRegisterEchoLocal_continuous n S (v b) _ _ _ _).comp
                  (continuous_id.sub continuous_const)

/-- The actual switched Hamiltonian: the same global radial operator
on every radial segment and the existing three local Hamiltonians on
each local block, never simultaneously. -/
@[expose] def finiteRegisterEchoControlProgramHamiltonian (n : ℕ) (S : Finset Vertex) (J Q : ℝ)
    (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (P : FiniteRegisterEchoControlProgram n S v a b Q) (t : ℝ) :
    NaturalFiniteRegisterHilbert n →L[ℂ] NaturalFiniteRegisterHilbert n :=
  if t ≤ P.τ then (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v))
  else if t ≤ P.τ + 3 then finiteRegisterEchoLocalHamiltonian n S (v a) P.A₁.p P.A₁.θ P.A₁.q (t - (P.τ))
  else if t ≤ P.τ + 3 + (Q - P.τ) then (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v))
  else if t ≤ P.τ + 3 + (Q - P.τ) + 3 then finiteRegisterEchoLocalHamiltonian n S (v b) P.A₂.p P.A₂.θ P.A₂.q (t - (P.τ + 3 + (Q - P.τ)))
  else if t ≤ P.τ + 3 + (Q - P.τ) + 3 + P.τ then (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v))
  else if t ≤ P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3 then finiteRegisterEchoLocalHamiltonian n S (v a) P.A₃.p P.A₃.θ P.A₃.q (t - (P.τ + 3 + (Q - P.τ) + 3 + P.τ))
  else if t ≤ P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3 + (Q - P.τ) then (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v))
  else finiteRegisterEchoLocalHamiltonian n S (v b) P.A₄.p P.A₄.θ P.A₄.q (t - (P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3 + (Q - P.τ)))

/-- All potential switch times, including the two internal switches
of each local block. Repeated entries for zero durations are harmless. -/
@[expose] def finiteRegisterEchoControlProgramSwitches (n : ℕ) (S : Finset Vertex) (J Q : ℝ)
    (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (P : FiniteRegisterEchoControlProgram n S v a b Q) : List ℝ :=
  [P.τ,
    P.τ + 3,
    P.τ + 3 + (Q - P.τ),
    P.τ + 3 + (Q - P.τ) + 3,
    P.τ + 3 + (Q - P.τ) + 3 + P.τ,
    P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3,
    P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3 + (Q - P.τ),
    P.τ + 1,
    P.τ + 2,
    P.τ + 3 + (Q - P.τ) + 1,
    P.τ + 3 + (Q - P.τ) + 2,
    P.τ + 3 + (Q - P.τ) + 3 + P.τ + 1,
    P.τ + 3 + (Q - P.τ) + 3 + P.τ + 2,
    P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3 + (Q - P.τ) + 1,
    P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3 + (Q - P.τ) + 2]

set_option maxHeartbeats 3000000 in
/-- The complete path solves the actual many-particle Schrödinger
equation at every time other than a switch. This assertion is on the
full physical Hilbert space, before any restriction to an encoding. -/
theorem finiteRegisterEchoControlProgramPath_deriv (n : ℕ) (S : Finset Vertex) (J Q : ℝ)
    (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (P : FiniteRegisterEchoControlProgram n S v a b Q)
    (g : NaturalFiniteRegisterHilbert n) (t : ℝ)
    (hne : t ∉ finiteRegisterEchoControlProgramSwitches n S J Q v a b P) :
    HasDerivAt (finiteRegisterEchoControlProgramPath n S J Q v a b P g)
      ((-Complex.I) • finiteRegisterEchoControlProgramHamiltonian n S J Q v a b P t
        (finiteRegisterEchoControlProgramPath n S J Q v a b P g t)) t := by
  have hτ := P.tauNonneg
  have hc := P.complementNonneg
  have ne1 : t ≠ P.τ := fun h => hne (by simp [finiteRegisterEchoControlProgramSwitches, h])
  have ne2 : t ≠ P.τ + 3 := fun h => hne (by simp [finiteRegisterEchoControlProgramSwitches, h])
  have ne3 : t ≠ P.τ + 3 + (Q - P.τ) := fun h => hne (by simp [finiteRegisterEchoControlProgramSwitches, h])
  have ne4 : t ≠ P.τ + 3 + (Q - P.τ) + 3 := fun h => hne (by simp [finiteRegisterEchoControlProgramSwitches, h])
  have ne5 : t ≠ P.τ + 3 + (Q - P.τ) + 3 + P.τ := fun h => hne (by simp [finiteRegisterEchoControlProgramSwitches, h])
  have ne6 : t ≠ P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3 := fun h => hne (by simp [finiteRegisterEchoControlProgramSwitches, h])
  have ne7 : t ≠ P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3 + (Q - P.τ) := fun h => hne (by simp [finiteRegisterEchoControlProgramSwitches, h])
  by_cases h1 : t < P.τ
  · have he : (finiteRegisterEchoControlProgramPath n S J Q v a b P g) =ᶠ[𝓝 t]
        (fun u : ℝ => registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) u g) := by
      filter_upwards [gt_mem_nhds h1] with u huR
      simp only [finiteRegisterEchoControlProgramPath, if_pos huR.le]
    rw [show finiteRegisterEchoControlProgramHamiltonian n S J Q v a b P t =
        (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) by
      simp only [finiteRegisterEchoControlProgramHamiltonian, if_pos h1.le]]
    apply finiteRegisterEchoDeriv_transfer n _ _ _ t he
    exact registerPropagator_deriv _ _ _
  · have gt1 : P.τ < t := lt_of_le_of_ne (le_of_not_gt h1) (Ne.symm ne1)
    by_cases h2 : t < P.τ + 3
    · have he : (finiteRegisterEchoControlProgramPath n S J Q v a b P g) =ᶠ[𝓝 t]
          (fun u : ℝ => naturalSelectedRegisterProtocol n S (v a) P.A₁.p P.A₁.θ P.A₁.q (registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) P.τ g) (u - (P.τ))) := by
        filter_upwards [lt_mem_nhds gt1, gt_mem_nhds h2] with u huL huR
        have e1 : ¬ u ≤ P.τ := by linarith
        simp only [finiteRegisterEchoControlProgramPath, if_neg e1, if_pos huR.le]
      have et1 : ¬ t ≤ P.τ := by linarith
      rw [show finiteRegisterEchoControlProgramHamiltonian n S J Q v a b P t =
          finiteRegisterEchoLocalHamiltonian n S (v a) P.A₁.p P.A₁.θ P.A₁.q (t - (P.τ)) by
        simp only [finiteRegisterEchoControlProgramHamiltonian, if_neg et1, if_pos h2.le]]
      apply finiteRegisterEchoDeriv_transfer n _ _ _ t he
      apply finiteRegisterEchoShift_deriv n
        (fun u : ℝ => naturalSelectedRegisterProtocol n S (v a) P.A₁.p P.A₁.θ P.A₁.q (registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) P.τ g) u) _ (P.τ) t
      apply finiteRegisterEchoLocal_deriv
      · intro h
        have ht : t = P.τ + 1 := by linarith
        exact hne (by simp [finiteRegisterEchoControlProgramSwitches, ht])
      · intro h
        have ht : t = P.τ + 2 := by linarith
        exact hne (by simp [finiteRegisterEchoControlProgramSwitches, ht])
    · have gt2 : P.τ + 3 < t := lt_of_le_of_ne (le_of_not_gt h2) (Ne.symm ne2)
      by_cases h3 : t < P.τ + 3 + (Q - P.τ)
      · have he : (finiteRegisterEchoControlProgramPath n S J Q v a b P g) =ᶠ[𝓝 t]
            (fun u : ℝ => registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) (u - (P.τ + 3)) (naturalSelectedRegisterProtocol n S (v a) P.A₁.p P.A₁.θ P.A₁.q (registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) P.τ g) 3)) := by
          filter_upwards [lt_mem_nhds gt2, gt_mem_nhds h3] with u huL huR
          have e1 : ¬ u ≤ P.τ := by linarith
          have e2 : ¬ u ≤ P.τ + 3 := by linarith
          simp only [finiteRegisterEchoControlProgramPath, if_neg e1, if_neg e2, if_pos huR.le]
        have et1 : ¬ t ≤ P.τ := by linarith
        have et2 : ¬ t ≤ P.τ + 3 := by linarith
        rw [show finiteRegisterEchoControlProgramHamiltonian n S J Q v a b P t =
            (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) by
          simp only [finiteRegisterEchoControlProgramHamiltonian, if_neg et1, if_neg et2, if_pos h3.le]]
        apply finiteRegisterEchoDeriv_transfer n _ _ _ t he
        apply finiteRegisterEchoShift_deriv n
          (fun u : ℝ => registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) u (naturalSelectedRegisterProtocol n S (v a) P.A₁.p P.A₁.θ P.A₁.q (registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) P.τ g) 3)) _ (P.τ + 3) t
        exact registerPropagator_deriv _ _ _
      · have gt3 : P.τ + 3 + (Q - P.τ) < t := lt_of_le_of_ne (le_of_not_gt h3) (Ne.symm ne3)
        by_cases h4 : t < P.τ + 3 + (Q - P.τ) + 3
        · have he : (finiteRegisterEchoControlProgramPath n S J Q v a b P g) =ᶠ[𝓝 t]
              (fun u : ℝ => naturalSelectedRegisterProtocol n S (v b) P.A₂.p P.A₂.θ P.A₂.q (registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) (Q - P.τ) (naturalSelectedRegisterProtocol n S (v a) P.A₁.p P.A₁.θ P.A₁.q (registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) P.τ g) 3)) (u - (P.τ + 3 + (Q - P.τ)))) := by
            filter_upwards [lt_mem_nhds gt3, gt_mem_nhds h4] with u huL huR
            have e1 : ¬ u ≤ P.τ := by linarith
            have e2 : ¬ u ≤ P.τ + 3 := by linarith
            have e3 : ¬ u ≤ P.τ + 3 + (Q - P.τ) := by linarith
            simp only [finiteRegisterEchoControlProgramPath, if_neg e1, if_neg e2, if_neg e3, if_pos huR.le]
          have et1 : ¬ t ≤ P.τ := by linarith
          have et2 : ¬ t ≤ P.τ + 3 := by linarith
          have et3 : ¬ t ≤ P.τ + 3 + (Q - P.τ) := by linarith
          rw [show finiteRegisterEchoControlProgramHamiltonian n S J Q v a b P t =
              finiteRegisterEchoLocalHamiltonian n S (v b) P.A₂.p P.A₂.θ P.A₂.q (t - (P.τ + 3 + (Q - P.τ))) by
            simp only [finiteRegisterEchoControlProgramHamiltonian, if_neg et1, if_neg et2, if_neg et3, if_pos h4.le]]
          apply finiteRegisterEchoDeriv_transfer n _ _ _ t he
          apply finiteRegisterEchoShift_deriv n
            (fun u : ℝ => naturalSelectedRegisterProtocol n S (v b) P.A₂.p P.A₂.θ P.A₂.q (registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) (Q - P.τ) (naturalSelectedRegisterProtocol n S (v a) P.A₁.p P.A₁.θ P.A₁.q (registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) P.τ g) 3)) u) _ (P.τ + 3 + (Q - P.τ)) t
          apply finiteRegisterEchoLocal_deriv
          · intro h
            have ht : t = P.τ + 3 + (Q - P.τ) + 1 := by linarith
            exact hne (by simp [finiteRegisterEchoControlProgramSwitches, ht])
          · intro h
            have ht : t = P.τ + 3 + (Q - P.τ) + 2 := by linarith
            exact hne (by simp [finiteRegisterEchoControlProgramSwitches, ht])
        · have gt4 : P.τ + 3 + (Q - P.τ) + 3 < t := lt_of_le_of_ne (le_of_not_gt h4) (Ne.symm ne4)
          by_cases h5 : t < P.τ + 3 + (Q - P.τ) + 3 + P.τ
          · have he : (finiteRegisterEchoControlProgramPath n S J Q v a b P g) =ᶠ[𝓝 t]
                (fun u : ℝ => registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) (u - (P.τ + 3 + (Q - P.τ) + 3)) (naturalSelectedRegisterProtocol n S (v b) P.A₂.p P.A₂.θ P.A₂.q (registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) (Q - P.τ) (naturalSelectedRegisterProtocol n S (v a) P.A₁.p P.A₁.θ P.A₁.q (registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) P.τ g) 3)) 3)) := by
              filter_upwards [lt_mem_nhds gt4, gt_mem_nhds h5] with u huL huR
              have e1 : ¬ u ≤ P.τ := by linarith
              have e2 : ¬ u ≤ P.τ + 3 := by linarith
              have e3 : ¬ u ≤ P.τ + 3 + (Q - P.τ) := by linarith
              have e4 : ¬ u ≤ P.τ + 3 + (Q - P.τ) + 3 := by linarith
              simp only [finiteRegisterEchoControlProgramPath, if_neg e1, if_neg e2, if_neg e3, if_neg e4, if_pos huR.le]
            have et1 : ¬ t ≤ P.τ := by linarith
            have et2 : ¬ t ≤ P.τ + 3 := by linarith
            have et3 : ¬ t ≤ P.τ + 3 + (Q - P.τ) := by linarith
            have et4 : ¬ t ≤ P.τ + 3 + (Q - P.τ) + 3 := by linarith
            rw [show finiteRegisterEchoControlProgramHamiltonian n S J Q v a b P t =
                (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) by
              simp only [finiteRegisterEchoControlProgramHamiltonian, if_neg et1, if_neg et2, if_neg et3, if_neg et4, if_pos h5.le]]
            apply finiteRegisterEchoDeriv_transfer n _ _ _ t he
            apply finiteRegisterEchoShift_deriv n
              (fun u : ℝ => registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) u (naturalSelectedRegisterProtocol n S (v b) P.A₂.p P.A₂.θ P.A₂.q (registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) (Q - P.τ) (naturalSelectedRegisterProtocol n S (v a) P.A₁.p P.A₁.θ P.A₁.q (registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) P.τ g) 3)) 3)) _ (P.τ + 3 + (Q - P.τ) + 3) t
            exact registerPropagator_deriv _ _ _
          · have gt5 : P.τ + 3 + (Q - P.τ) + 3 + P.τ < t := lt_of_le_of_ne (le_of_not_gt h5) (Ne.symm ne5)
            by_cases h6 : t < P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3
            · have he : (finiteRegisterEchoControlProgramPath n S J Q v a b P g) =ᶠ[𝓝 t]
                  (fun u : ℝ => naturalSelectedRegisterProtocol n S (v a) P.A₃.p P.A₃.θ P.A₃.q (registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) P.τ (naturalSelectedRegisterProtocol n S (v b) P.A₂.p P.A₂.θ P.A₂.q (registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) (Q - P.τ) (naturalSelectedRegisterProtocol n S (v a) P.A₁.p P.A₁.θ P.A₁.q (registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) P.τ g) 3)) 3)) (u - (P.τ + 3 + (Q - P.τ) + 3 + P.τ))) := by
                filter_upwards [lt_mem_nhds gt5, gt_mem_nhds h6] with u huL huR
                have e1 : ¬ u ≤ P.τ := by linarith
                have e2 : ¬ u ≤ P.τ + 3 := by linarith
                have e3 : ¬ u ≤ P.τ + 3 + (Q - P.τ) := by linarith
                have e4 : ¬ u ≤ P.τ + 3 + (Q - P.τ) + 3 := by linarith
                have e5 : ¬ u ≤ P.τ + 3 + (Q - P.τ) + 3 + P.τ := by linarith
                simp only [finiteRegisterEchoControlProgramPath, if_neg e1, if_neg e2, if_neg e3, if_neg e4, if_neg e5, if_pos huR.le]
              have et1 : ¬ t ≤ P.τ := by linarith
              have et2 : ¬ t ≤ P.τ + 3 := by linarith
              have et3 : ¬ t ≤ P.τ + 3 + (Q - P.τ) := by linarith
              have et4 : ¬ t ≤ P.τ + 3 + (Q - P.τ) + 3 := by linarith
              have et5 : ¬ t ≤ P.τ + 3 + (Q - P.τ) + 3 + P.τ := by linarith
              rw [show finiteRegisterEchoControlProgramHamiltonian n S J Q v a b P t =
                  finiteRegisterEchoLocalHamiltonian n S (v a) P.A₃.p P.A₃.θ P.A₃.q (t - (P.τ + 3 + (Q - P.τ) + 3 + P.τ)) by
                simp only [finiteRegisterEchoControlProgramHamiltonian, if_neg et1, if_neg et2, if_neg et3, if_neg et4, if_neg et5, if_pos h6.le]]
              apply finiteRegisterEchoDeriv_transfer n _ _ _ t he
              apply finiteRegisterEchoShift_deriv n
                (fun u : ℝ => naturalSelectedRegisterProtocol n S (v a) P.A₃.p P.A₃.θ P.A₃.q (registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) P.τ (naturalSelectedRegisterProtocol n S (v b) P.A₂.p P.A₂.θ P.A₂.q (registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) (Q - P.τ) (naturalSelectedRegisterProtocol n S (v a) P.A₁.p P.A₁.θ P.A₁.q (registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) P.τ g) 3)) 3)) u) _ (P.τ + 3 + (Q - P.τ) + 3 + P.τ) t
              apply finiteRegisterEchoLocal_deriv
              · intro h
                have ht : t = P.τ + 3 + (Q - P.τ) + 3 + P.τ + 1 := by linarith
                exact hne (by simp [finiteRegisterEchoControlProgramSwitches, ht])
              · intro h
                have ht : t = P.τ + 3 + (Q - P.τ) + 3 + P.τ + 2 := by linarith
                exact hne (by simp [finiteRegisterEchoControlProgramSwitches, ht])
            · have gt6 : P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3 < t := lt_of_le_of_ne (le_of_not_gt h6) (Ne.symm ne6)
              by_cases h7 : t < P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3 + (Q - P.τ)
              · have he : (finiteRegisterEchoControlProgramPath n S J Q v a b P g) =ᶠ[𝓝 t]
                    (fun u : ℝ => registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) (u - (P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3)) (naturalSelectedRegisterProtocol n S (v a) P.A₃.p P.A₃.θ P.A₃.q (registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) P.τ (naturalSelectedRegisterProtocol n S (v b) P.A₂.p P.A₂.θ P.A₂.q (registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) (Q - P.τ) (naturalSelectedRegisterProtocol n S (v a) P.A₁.p P.A₁.θ P.A₁.q (registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) P.τ g) 3)) 3)) 3)) := by
                  filter_upwards [lt_mem_nhds gt6, gt_mem_nhds h7] with u huL huR
                  have e1 : ¬ u ≤ P.τ := by linarith
                  have e2 : ¬ u ≤ P.τ + 3 := by linarith
                  have e3 : ¬ u ≤ P.τ + 3 + (Q - P.τ) := by linarith
                  have e4 : ¬ u ≤ P.τ + 3 + (Q - P.τ) + 3 := by linarith
                  have e5 : ¬ u ≤ P.τ + 3 + (Q - P.τ) + 3 + P.τ := by linarith
                  have e6 : ¬ u ≤ P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3 := by linarith
                  simp only [finiteRegisterEchoControlProgramPath, if_neg e1, if_neg e2, if_neg e3, if_neg e4, if_neg e5, if_neg e6, if_pos huR.le]
                have et1 : ¬ t ≤ P.τ := by linarith
                have et2 : ¬ t ≤ P.τ + 3 := by linarith
                have et3 : ¬ t ≤ P.τ + 3 + (Q - P.τ) := by linarith
                have et4 : ¬ t ≤ P.τ + 3 + (Q - P.τ) + 3 := by linarith
                have et5 : ¬ t ≤ P.τ + 3 + (Q - P.τ) + 3 + P.τ := by linarith
                have et6 : ¬ t ≤ P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3 := by linarith
                rw [show finiteRegisterEchoControlProgramHamiltonian n S J Q v a b P t =
                    (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) by
                  simp only [finiteRegisterEchoControlProgramHamiltonian, if_neg et1, if_neg et2, if_neg et3, if_neg et4, if_neg et5, if_neg et6, if_pos h7.le]]
                apply finiteRegisterEchoDeriv_transfer n _ _ _ t he
                apply finiteRegisterEchoShift_deriv n
                  (fun u : ℝ => registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) u (naturalSelectedRegisterProtocol n S (v a) P.A₃.p P.A₃.θ P.A₃.q (registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) P.τ (naturalSelectedRegisterProtocol n S (v b) P.A₂.p P.A₂.θ P.A₂.q (registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) (Q - P.τ) (naturalSelectedRegisterProtocol n S (v a) P.A₁.p P.A₁.θ P.A₁.q (registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) P.τ g) 3)) 3)) 3)) _ (P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3) t
                exact registerPropagator_deriv _ _ _
              · have gt7 : P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3 + (Q - P.τ) < t := lt_of_le_of_ne (le_of_not_gt h7) (Ne.symm ne7)
                have he : (finiteRegisterEchoControlProgramPath n S J Q v a b P g) =ᶠ[𝓝 t]
                    (fun u : ℝ => naturalSelectedRegisterProtocol n S (v b) P.A₄.p P.A₄.θ P.A₄.q (registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) (Q - P.τ) (naturalSelectedRegisterProtocol n S (v a) P.A₃.p P.A₃.θ P.A₃.q (registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) P.τ (naturalSelectedRegisterProtocol n S (v b) P.A₂.p P.A₂.θ P.A₂.q (registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) (Q - P.τ) (naturalSelectedRegisterProtocol n S (v a) P.A₁.p P.A₁.θ P.A₁.q (registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) P.τ g) 3)) 3)) 3)) (u - (P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3 + (Q - P.τ)))) := by
                  filter_upwards [lt_mem_nhds gt7] with u huL 
                  have e1 : ¬ u ≤ P.τ := by linarith
                  have e2 : ¬ u ≤ P.τ + 3 := by linarith
                  have e3 : ¬ u ≤ P.τ + 3 + (Q - P.τ) := by linarith
                  have e4 : ¬ u ≤ P.τ + 3 + (Q - P.τ) + 3 := by linarith
                  have e5 : ¬ u ≤ P.τ + 3 + (Q - P.τ) + 3 + P.τ := by linarith
                  have e6 : ¬ u ≤ P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3 := by linarith
                  have e7 : ¬ u ≤ P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3 + (Q - P.τ) := by linarith
                  simp only [finiteRegisterEchoControlProgramPath, if_neg e1, if_neg e2, if_neg e3, if_neg e4, if_neg e5, if_neg e6, if_neg e7]
                have et1 : ¬ t ≤ P.τ := by linarith
                have et2 : ¬ t ≤ P.τ + 3 := by linarith
                have et3 : ¬ t ≤ P.τ + 3 + (Q - P.τ) := by linarith
                have et4 : ¬ t ≤ P.τ + 3 + (Q - P.τ) + 3 := by linarith
                have et5 : ¬ t ≤ P.τ + 3 + (Q - P.τ) + 3 + P.τ := by linarith
                have et6 : ¬ t ≤ P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3 := by linarith
                have et7 : ¬ t ≤ P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3 + (Q - P.τ) := by linarith
                rw [show finiteRegisterEchoControlProgramHamiltonian n S J Q v a b P t =
                    finiteRegisterEchoLocalHamiltonian n S (v b) P.A₄.p P.A₄.θ P.A₄.q (t - (P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3 + (Q - P.τ))) by
                  simp only [finiteRegisterEchoControlProgramHamiltonian, if_neg et1, if_neg et2, if_neg et3, if_neg et4, if_neg et5, if_neg et6, if_neg et7]]
                apply finiteRegisterEchoDeriv_transfer n _ _ _ t he
                apply finiteRegisterEchoShift_deriv n
                  (fun u : ℝ => naturalSelectedRegisterProtocol n S (v b) P.A₄.p P.A₄.θ P.A₄.q (registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) (Q - P.τ) (naturalSelectedRegisterProtocol n S (v a) P.A₃.p P.A₃.θ P.A₃.q (registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) P.τ (naturalSelectedRegisterProtocol n S (v b) P.A₂.p P.A₂.θ P.A₂.q (registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) (Q - P.τ) (naturalSelectedRegisterProtocol n S (v a) P.A₁.p P.A₁.θ P.A₁.q (registerPropagator (naturalParallelRadialHamiltonian n J (finiteRegisterRadialRange n v)) P.τ g) 3)) 3)) 3)) u) _ (P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3 + (Q - P.τ)) t
                apply finiteRegisterEchoLocal_deriv
                · intro h
                  have ht : t = P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3 + (Q - P.τ) + 1 := by linarith
                  exact hne (by simp [finiteRegisterEchoControlProgramSwitches, ht])
                · intro h
                  have ht : t = P.τ + 3 + (Q - P.τ) + 3 + P.τ + 3 + (Q - P.τ) + 2 := by linarith
                  exact hne (by simp [finiteRegisterEchoControlProgramSwitches, ht])

set_option maxHeartbeats 1000000 in
theorem finiteRegisterEchoCZSequence_basis (n : ℕ) (S : Finset Vertex)
    (J τ Q : ℝ) (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (hab : a ≠ b)
    (hr : ∀ i, 4 < ‖position (v i)‖)
    (hv : ∀ i, ∀ m ∈ centralRecurrenceLifts,
      Admitted (m + (v i).val) ↔ Admitted m)
    (A₁ : FiniteRegisterEchoLocalBlock n S v a τ)
    (A₂ : FiniteRegisterEchoLocalBlock n S v b (τ + 3 + (Q - τ)))
    (A₃ : FiniteRegisterEchoCZBlock n S v a (τ + 3 + (Q - τ) + 3 + τ))
    (A₄ : FiniteRegisterEchoCZBlock n S v b (τ + 3 + (Q - τ) + 3 + τ + 3 + (Q - τ)))
    (w : Fin (n + 1) → Bool) :
    finiteRegisterEchoControlSequence n S J τ Q v a b
      (finiteRegisterEchoControlOfFlip n S v a τ A₁)
      (finiteRegisterEchoControlOfFlip n S v b (τ + 3 + (Q - τ)) A₂)
      A₃.control A₄.control
      (registerFiniteBasis n (fun k => naturalRegisterRing (v k)) w) =
    (A₁.z * A₂.z * A₃.control.z * A₄.control.z *
      finiteRegisterEchoCZBitPhase (w a) * finiteRegisterEchoCZBitPhase (w b) *
      radialEnergyPhase (finiteRegisterEchoAccumulatedEnergy n J τ Q v a b w) 1) •
      finiteRegisterEchoWord n S v (12 + 2 * Q) w := by
  have hw : finiteRegisterEchoFlip n a
      (finiteRegisterEchoFlip n b (finiteRegisterEchoFlip n a w)) =
      finiteRegisterEchoFlip n b w := by
    rw [finiteRegisterEchoFlip_commute n a b,
      finiteRegisterEchoFlip_involutive n a w]
  have hw' : finiteRegisterEchoFlip n b (finiteRegisterEchoFlip n b w) = w :=
    finiteRegisterEchoFlip_involutive n b w
  have ht : τ + 3 + (Q - τ) + 3 + τ + 3 + (Q - τ) + 3 = 12 + 2 * Q := by ring
  simp only [finiteRegisterEchoControlSequence, finiteRegisterEchoControlOfFlip,
    ContinuousLinearMap.comp_apply]
  rw [← finiteRegisterEchoWord_zero n S v w]
  simp only [naturalFiniteEcho_radial_step n S J v hr hv, zero_add, map_smul,
    A₁.endpoint, A₂.endpoint, A₃.endpoint, A₄.endpoint, hw, hw', ht, smul_smul]
  rw [finiteRegisterEchoAccumulatedEnergy_phase]
  simp only [finiteRegisterEchoFlip, if_neg hab, if_neg (Ne.symm hab), if_pos rfl,
    if_true, Bool.not_not]
  congr 1
  ring


@[expose] def finiteRegisterEchoCZVector (n : ℕ) (v : Fin (n + 1) → Vertex)
    (a b : Fin (n + 1)) (c : (Fin (n + 1) → Bool) → ℂ) :
    NaturalFiniteRegisterHilbert n :=
  ∑ w, (c w * finiteRegisterEchoCZSign (w a) (w b)) •
    registerFiniteBasis n (fun k => naturalRegisterRing (v k)) w

set_option maxHeartbeats 1000000 in
/-- Four actual radial intervals and four actual three-unit local
blocks realize CZ on any certified selected pair, with the same
parameters for all coherent inputs and all statistics. -/
theorem naturalFiniteEcho_CZEndpoint (n : ℕ) (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ m ∈ centralRecurrenceLifts, Admitted (m + v.val) ↔ Admitted m)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts,
        m + v.val ≠ k + w.val)
    (v : Fin (n + 1) → Vertex) (hv : ∀ j, v j ∈ S)
    (hinj : Function.Injective v) (a b : Fin (n + 1)) (hab : a ≠ b)
    (J : ℝ) (hJ : 0 < J) :
    ∃ (P : FiniteRegisterEchoControlProgram n S v a b (Real.pi / (2 * J))) (z : ℂ),
      P.τ < Real.pi / (4 * J) ∧
      P.τ + (Real.pi / (2 * J) - P.τ) + P.τ + (Real.pi / (2 * J) - P.τ) =
        Real.pi / J ∧ ‖z‖ = 1 ∧
      (∀ c : (Fin (n + 1) → Bool) → ℂ,
        finiteRegisterEchoControlProgramEndpoint n S J (Real.pi / (2 * J)) v a b P
          (∑ w, c w • registerFiniteBasis n (fun k => naturalRegisterRing (v k)) w) =
        z • naturalFreeRegisterPropagator n S (12 + Real.pi / J)
          (finiteRegisterEchoCZVector n v a b c)) ∧
      (∀ fermionic : Bool, ∀ c : (Fin (n + 1) → Bool) → ℂ,
        finiteRegisterEchoControlProgramEndpoint n S J (Real.pi / (2 * J)) v a b P
          (registerFiniteExchange fermionic n
            (∑ w, c w • registerFiniteBasis n (fun k => naturalRegisterRing (v k)) w)) =
        z • naturalFreeRegisterPropagator n S (12 + Real.pi / J)
          (registerFiniteExchange fermionic n (finiteRegisterEchoCZVector n v a b c))) := by
  classical
  let Q : ℝ := Real.pi / (2 * J)
  obtain ⟨τ,zR,hτ,hlt,hcomp,htime,hzR,hphase⟩ :=
    finiteRegisterEcho_arbitraryAngle n J (Real.pi / 4) hJ v a b hab
  obtain ⟨A₁⟩ := finiteRegisterEchoLocalBlock_exists n S hp hd v hv hinj a τ
  obtain ⟨A₂⟩ := finiteRegisterEchoLocalBlock_exists n S hp hd v hv hinj b (τ + 3 + (Q - τ))
  obtain ⟨A₃⟩ := finiteRegisterEchoCZBlock_exists n S hp hd v hv hinj a
    (τ + 3 + (Q - τ) + 3 + τ)
  obtain ⟨A₄⟩ := finiteRegisterEchoCZBlock_exists n S hp hd v hv hinj b
    (τ + 3 + (Q - τ) + 3 + τ + 3 + (Q - τ))
  let P : FiniteRegisterEchoControlProgram n S v a b Q :=
    ⟨τ,hτ,hcomp,finiteRegisterEchoControlOfFlip n S v a τ A₁,
      finiteRegisterEchoControlOfFlip n S v b (τ + 3 + (Q - τ)) A₂,
      A₃.control,A₄.control⟩
  let z := A₁.z * A₂.z * A₃.control.z * A₄.control.z * zR *
    radialEnergyPhase (Real.pi / 4) 1
  have hz : ‖z‖ = 1 := by
    simp [z, norm_mul, A₁.phaseNorm, A₂.phaseNorm, A₃.control.phaseNorm,
      A₄.control.phaseNorm, hzR, radialEnergyPhase_norm]
  have hr (k : Fin (n + 1)) : 4 < ‖position (v k)‖ := (hp (v k) (hv k)).1
  have hrec (k : Fin (n + 1)) : ∀ m ∈ centralRecurrenceLifts,
      Admitted (m + (v k).val) ↔ Admitted m := (hp (v k) (hv k)).2
  have ht : 12 + 2 * Q = 12 + Real.pi / J := by
    dsimp [Q]
    field_simp
    <;> ring
  have ho (c : (Fin (n + 1) → Bool) → ℂ) :
      finiteRegisterEchoControlProgramEndpoint n S J Q v a b P
        (∑ w, c w • registerFiniteBasis n (fun k => naturalRegisterRing (v k)) w) =
      z • naturalFreeRegisterPropagator n S (12 + Real.pi / J)
        (finiteRegisterEchoCZVector n v a b c) := by
    simp only [finiteRegisterEchoControlProgramEndpoint, P, map_sum, map_smul,
      finiteRegisterEchoCZSequence_basis n S J τ Q v a b hab hr hrec A₁ A₂ A₃ A₄,
      finiteRegisterEchoWord, ht, finiteRegisterEchoCZVector, Finset.smul_sum, smul_smul]
    apply Finset.sum_congr rfl
    intro w _
    have h := hphase w
    change radialEnergyPhase (finiteRegisterEchoAccumulatedEnergy n J τ Q v a b w) 1 =
      zR * radialEnergyPhase (Real.pi / 4 * radialRingSign (w a) * radialRingSign (w b)) 1 at h
    rw [h]
    dsimp [z]
    congr 1
    calc
      _ = c w * (A₁.z * A₂.z * A₃.control.z * A₄.control.z * zR) *
        (finiteRegisterEchoCZBitPhase (w a) * finiteRegisterEchoCZBitPhase (w b) *
          radialEnergyPhase (Real.pi / 4 * radialRingSign (w a) * radialRingSign (w b)) 1) := by ring
      _ = _ := by rw [finiteRegisterEchoCZ_phase_identity]; ring
  refine ⟨P,z,hlt,htime,hz,ho,?_⟩
  intro fermionic c
  rw [finiteRegisterEchoControlProgramEndpoint_exchange, ho c, map_smul,
    naturalFreeRegisterPropagator_exchange]


/-! ## Hadamard and fused terminal control for directed CNOT -/

/-- The Hadamard amplitude, expressed using the same real ring
normalization already used by the local gate construction. -/
@[expose] def finiteRegisterEchoHadamardAmplitude : ℂ :=
  ((Real.sqrt 8 / 4 : ℝ) : ℂ)

theorem finiteRegisterEchoHadamardAmplitude_sq :
    finiteRegisterEchoHadamardAmplitude * finiteRegisterEchoHadamardAmplitude = (1 : ℂ) / 2 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)
  have h : (Real.sqrt 8 / 4) * (Real.sqrt 8 / 4) = (1 : ℝ) / 2 := by
    nlinarith
  have hc := congrArg (fun x : ℝ => (x : ℂ)) h
  simpa only [finiteRegisterEchoHadamardAmplitude, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using hc

theorem finiteRegisterEchoHadamardAmplitude_star :
    star finiteRegisterEchoHadamardAmplitude = finiteRegisterEchoHadamardAmplitude := by
  simp [finiteRegisterEchoHadamardAmplitude, Complex.star_def]

@[expose] def finiteRegisterEchoHadamardCoefficient (input output : Bool) : ℂ :=
  if input && output then -finiteRegisterEchoHadamardAmplitude
  else finiteRegisterEchoHadamardAmplitude

/-- Hadamard has the same matrix in the ring and dark/bright
coordinate conventions. -/
@[expose] def finiteRegisterEchoHadamardMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  !![finiteRegisterEchoHadamardAmplitude, finiteRegisterEchoHadamardAmplitude;
     finiteRegisterEchoHadamardAmplitude, -finiteRegisterEchoHadamardAmplitude]

theorem finiteRegisterEchoHadamardMatrix_unitary :
    finiteRegisterEchoHadamardMatrix.conjTranspose * finiteRegisterEchoHadamardMatrix = 1 := by
  have hc : (starRingEnd ℂ) finiteRegisterEchoHadamardAmplitude =
      finiteRegisterEchoHadamardAmplitude :=
    finiteRegisterEchoHadamardAmplitude_star
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [finiteRegisterEchoHadamardMatrix, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, finiteRegisterEchoHadamardAmplitude_star,
      finiteRegisterEchoHadamardAmplitude_sq] <;> ring
  all_goals rw [hc, finiteRegisterEchoHadamardAmplitude_sq] <;> norm_num

/-- The two ring components of the Hadamard output. -/
theorem finiteRegisterEchoHadamardMatrix_ring (b : Bool) :
    coordinatedApplyPair finiteRegisterEchoHadamardMatrix
      (naturalRingCoefficients b).1 (naturalRingCoefficients b).2 =
    (finiteRegisterEchoHadamardCoefficient b false * (naturalRingCoefficients false).1 +
      finiteRegisterEchoHadamardCoefficient b true * (naturalRingCoefficients true).1,
     finiteRegisterEchoHadamardCoefficient b false * (naturalRingCoefficients false).2 +
      finiteRegisterEchoHadamardCoefficient b true * (naturalRingCoefficients true).2) := by
  cases b <;> apply Prod.ext <;>
    simp [finiteRegisterEchoHadamardMatrix, coordinatedApplyPair, naturalRingCoefficients,
      finiteRegisterEchoHadamardCoefficient, finiteRegisterEchoHadamardAmplitude] <;> ring

/-- The terminal Hadamard is fused into the last three-unit CZ block:
the requested unitary is H S† X, not a further physical block. -/
@[expose] def finiteRegisterEchoCNOTFinalMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  finiteRegisterEchoHadamardMatrix * finiteRegisterEchoCZFlipMatrix

theorem finiteRegisterEchoCNOTFinalMatrix_unitary :
    finiteRegisterEchoCNOTFinalMatrix.conjTranspose * finiteRegisterEchoCNOTFinalMatrix = 1 := by
  unfold finiteRegisterEchoCNOTFinalMatrix
  rw [Matrix.conjTranspose_mul, mul_assoc, ← mul_assoc
    finiteRegisterEchoHadamardMatrix.conjTranspose finiteRegisterEchoHadamardMatrix,
    finiteRegisterEchoHadamardMatrix_unitary, one_mul, finiteRegisterEchoCZFlipMatrix_unitary]

theorem finiteRegisterEchoCNOTFinalMatrix_ring (b : Bool) :
    coordinatedApplyPair finiteRegisterEchoCNOTFinalMatrix
      (naturalRingCoefficients b).1 (naturalRingCoefficients b).2 =
    (finiteRegisterEchoCZBitPhase (!b) *
      (finiteRegisterEchoHadamardCoefficient (!b) false * (naturalRingCoefficients false).1 +
       finiteRegisterEchoHadamardCoefficient (!b) true * (naturalRingCoefficients true).1),
     finiteRegisterEchoCZBitPhase (!b) *
      (finiteRegisterEchoHadamardCoefficient (!b) false * (naturalRingCoefficients false).2 +
       finiteRegisterEchoHadamardCoefficient (!b) true * (naturalRingCoefficients true).2)) := by
  unfold finiteRegisterEchoCNOTFinalMatrix
  rw [← coordinatedApplyPair_mul, finiteRegisterEchoCZFlipMatrix_ring,
    coordinatedApplyPair_scale_input, finiteRegisterEchoHadamardMatrix_ring]

/-- Word with one selected bit replaced; all other coordinates are
unchanged. This also covers a target in the first or last cell. -/
@[expose] def finiteRegisterEchoSetBit (n : ℕ) (a : Fin (n + 1))
    (w : Fin (n + 1) → Bool) (b : Bool) : Fin (n + 1) → Bool :=
  fun k => if k = a then b else w k

theorem finiteRegisterEchoSetBit_self (n : ℕ) (a : Fin (n + 1))
    (w : Fin (n + 1) → Bool) :
    finiteRegisterEchoSetBit n a w (w a) = w := by
  funext k
  by_cases h : k = a
  · subst k
    simp [finiteRegisterEchoSetBit]
  · simp [finiteRegisterEchoSetBit,h]

theorem finiteRegisterEchoSetBit_flip (n : ℕ) (a : Fin (n + 1))
    (w : Fin (n + 1) → Bool) :
    finiteRegisterEchoSetBit n a w (!(w a)) = finiteRegisterEchoFlip n a w := by
  funext k
  by_cases h : k = a
  · subst k
    simp [finiteRegisterEchoSetBit, finiteRegisterEchoFlip]
  · simp [finiteRegisterEchoSetBit, finiteRegisterEchoFlip,h]

/-- H CZ H on the target: the two intermediate target components
interfere to give exactly the directed controlled bit flip. -/
theorem finiteRegisterEchoCNOT_coefficient (control input output : Bool) :
    finiteRegisterEchoHadamardCoefficient input false *
      finiteRegisterEchoCZSign control false *
      finiteRegisterEchoHadamardCoefficient false output +
    finiteRegisterEchoHadamardCoefficient input true *
      finiteRegisterEchoCZSign control true *
      finiteRegisterEchoHadamardCoefficient true output =
    if output = (if control then !input else input) then 1 else 0 := by
  cases control <;> cases input <;> cases output <;>
    simp [finiteRegisterEchoHadamardCoefficient, finiteRegisterEchoCZSign,
      finiteRegisterEchoHadamardAmplitude_sq] <;> ring

/-- Multilinearity at exactly one tensor factor. This is proved on
the actual infinite-space wavefunctions, not a replacement finite
Hilbert space. -/
theorem finiteRegisterEchoProduct_split {α : Type*} (n : ℕ) (a : Fin (n + 1))
    (f : Fin (n + 1) → RegisterL2 α) (g₀ g₁ : RegisterL2 α) (x₀ x₁ : ℂ) :
    registerNonemptyProduct n
      (fun k => if k = a then x₀ • g₀ + x₁ • g₁ else f k) =
    x₀ • registerNonemptyProduct n (fun k => if k = a then g₀ else f k) +
    x₁ • registerNonemptyProduct n (fun k => if k = a then g₁ else f k) := by
  classical
  apply lp.ext
  funext x
  change (registerNonemptyProduct n
      (fun k => if k = a then x₀ • g₀ + x₁ • g₁ else f k)) x =
    x₀ * (registerNonemptyProduct n (fun k => if k = a then g₀ else f k)) x +
    x₁ * (registerNonemptyProduct n (fun k => if k = a then g₁ else f k)) x
  simp only [registerNonemptyProduct_apply]
  let e (k : Fin (n + 1)) := registerCoordinates n x k
  let T (g : RegisterL2 α) : ℂ :=
    ∏ k, (if k = a then g else f k) (e k)
  have hT (g : RegisterL2 α) :
      T g = g (e a) * ∏ k ∈ Finset.univ.erase a, f k (e k) := by
    unfold T
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
    simp only [if_pos rfl]
    congr 1
    apply Finset.prod_congr rfl
    intro k hk
    simp [Finset.ne_of_mem_erase hk]
  change T (x₀ • g₀ + x₁ • g₁) = x₀ * T g₀ + x₁ * T g₁
  rw [hT,hT,hT]
  change (x₀ * g₀ (e a) + x₁ * g₁ (e a)) * _ = _
  ring


/-! ## Physical common-clock local superposition blocks -/

/-- Linear combination of two coefficient pairs. -/
@[expose] def finiteRegisterEchoPairCombine (x y : ℂ) (u v : ℂ × ℂ) : ℂ × ℂ :=
  (x * u.1 + y * v.1, x * u.2 + y * v.2)

theorem finiteRegisterEchoPairCombine_apply (M : Matrix (Fin 2) (Fin 2) ℂ)
    (x y : ℂ) (u v : ℂ × ℂ) :
    coordinatedApplyPair M (finiteRegisterEchoPairCombine x y u v).1
      (finiteRegisterEchoPairCombine x y u v).2 =
    finiteRegisterEchoPairCombine x y (coordinatedApplyPair M u.1 u.2)
      (coordinatedApplyPair M v.1 v.2) := by
  apply Prod.ext <;> simp [finiteRegisterEchoPairCombine, coordinatedApplyPair] <;> ring

theorem finiteRegisterEchoPairCombine_state (v : Vertex) (x y : ℂ)
    (u w : ℂ × ℂ) :
    naturalRegisterState v (finiteRegisterEchoPairCombine x y u w) =
      x • naturalRegisterState v u + y • naturalRegisterState v w := by
  rcases u with ⟨u₁,u₂⟩
  rcases w with ⟨w₁,w₂⟩
  simp only [finiteRegisterEchoPairCombine, naturalRegisterState_embed,
    add_smul, smul_add, smul_smul]
  abel

/-- A matrix whose two logical output coefficients are explicitly
known can be synchronized to the common free clock. -/
theorem finiteRegisterEchoClockSuperposition_factor (v : Vertex) (s : ℝ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (d : Bool → Bool → ℂ)
    (hU : ∀ b : Bool, coordinatedApplyPair U
        (naturalRingCoefficients b).1 (naturalRingCoefficients b).2 =
      finiteRegisterEchoPairCombine (d b false) (d b true)
        (naturalRingCoefficients false) (naturalRingCoefficients true))
    (b : Bool) :
    radialEnergyPhase (radialRingEnergy b) s •
      naturalSelectedGateFactor v v (finiteRegisterEchoClockMatrix s U)
        (naturalRingCoefficients b) =
    d b false • (radialEnergyPhase (radialRingEnergy false) s • naturalRegisterRing v false) +
      d b true • (radialEnergyPhase (radialRingEnergy true) s • naturalRegisterRing v true) := by
  have h : coordinatedApplyPair (finiteRegisterEchoClockMatrix s U)
      (coordinatedApplyPair (naturalFreeMatrix s)
        (naturalRingCoefficients b).1 (naturalRingCoefficients b).2).1
      (coordinatedApplyPair (naturalFreeMatrix s)
        (naturalRingCoefficients b).1 (naturalRingCoefficients b).2).2 =
      finiteRegisterEchoPairCombine (d b false) (d b true)
        (coordinatedApplyPair (naturalFreeMatrix s)
          (naturalRingCoefficients false).1 (naturalRingCoefficients false).2)
        (coordinatedApplyPair (naturalFreeMatrix s)
          (naturalRingCoefficients true).1 (naturalRingCoefficients true).2) := by
    rw [coordinatedApplyPair_mul, finiteRegisterEchoClockMatrix_intertwine,
      ← coordinatedApplyPair_mul, hU b, finiteRegisterEchoPairCombine_apply]
  rw [finiteRegisterEcho_freeMatrix_ring s b,
    finiteRegisterEcho_freeMatrix_ring s false, finiteRegisterEcho_freeMatrix_ring s true] at h
  simp only [coordinatedApplyPair_scale_input] at h
  have he := congrArg (naturalRegisterState v) h
  rw [finiteRegisterEchoPairCombine_state, naturalRegisterState_phase,
    naturalRegisterState_phase, naturalRegisterState_phase,
    naturalRingCoefficients_state v false, naturalRingCoefficients_state v true] at he
  simpa [naturalSelectedGateFactor] using he

theorem finiteRegisterEchoWord_product (n : ℕ) (S : Finset Vertex)
    (v : Fin (n + 1) → Vertex)
    (hr : ∀ i, 4 < ‖position (v i)‖)
    (hv : ∀ i, ∀ m ∈ centralRecurrenceLifts,
      Admitted (m + (v i).val) ↔ Admitted m)
    (s : ℝ) (w : Fin (n + 1) → Bool) :
    finiteRegisterEchoWord n S v s w =
      registerNonemptyProduct n (fun k =>
        radialEnergyPhase (radialRingEnergy (w k)) s • naturalRegisterRing (v k) (w k)) := by
  unfold finiteRegisterEchoWord
  rw [naturalFiniteFreePropagator_basis_family n S s v hr hv,
    parallelEnergyPhase_sum, registerNonemptyProduct_phase]
  rfl

theorem finiteRegisterEchoFreeWord_step (n : ℕ) (S : Finset Vertex)
    (v : Fin (n + 1) → Vertex)
    (hr : ∀ i, 4 < ‖position (v i)‖)
    (hv : ∀ i, ∀ m ∈ centralRecurrenceLifts,
      Admitted (m + (v i).val) ↔ Admitted m)
    (s t : ℝ) (w : Fin (n + 1) → Bool) :
    naturalFreeRegisterPropagator n S t (finiteRegisterEchoWord n S v s w) =
      finiteRegisterEchoWord n S v (s + t) w := by
  unfold finiteRegisterEchoWord
  rw [naturalFiniteFreePropagator_basis_family n S s v hr hv, map_smul,
    naturalFiniteFreePropagator_basis_family n S t v hr hv,
    naturalFiniteFreePropagator_basis_family n S (s + t) v hr hv,
    finiteRegisterEcho_phase_add_time, smul_smul]

/-- At the clock time s, the logical superposition expands into
exactly two physical words with the correct free phases. -/
theorem finiteRegisterEchoClockSuperposition_word (n : ℕ) (S : Finset Vertex)
    (v : Fin (n + 1) → Vertex) (hinj : Function.Injective v)
    (hr : ∀ i, 4 < ‖position (v i)‖)
    (hv : ∀ i, ∀ m ∈ centralRecurrenceLifts,
      Admitted (m + (v i).val) ↔ Admitted m)
    (a : Fin (n + 1)) (s : ℝ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (d : Bool → Bool → ℂ)
    (hU : ∀ b : Bool, coordinatedApplyPair U
        (naturalRingCoefficients b).1 (naturalRingCoefficients b).2 =
      finiteRegisterEchoPairCombine (d b false) (d b true)
        (naturalRingCoefficients false) (naturalRingCoefficients true))
    (w : Fin (n + 1) → Bool) :
    radialEnergyPhase (∑ k, radialRingEnergy (w k)) s •
      registerNonemptyProduct n (fun k =>
        naturalSelectedGateFactor (v a) (v k) (finiteRegisterEchoClockMatrix s U)
          (naturalRingCoefficients (w k))) =
    d (w a) false • finiteRegisterEchoWord n S v s (finiteRegisterEchoSetBit n a w false) +
      d (w a) true • finiteRegisterEchoWord n S v s (finiteRegisterEchoSetBit n a w true) := by
  rw [parallelEnergyPhase_sum, ← registerNonemptyProduct_phase]
  let f : Fin (n + 1) → RegisterL2 Vertex := fun k =>
    radialEnergyPhase (radialRingEnergy (w k)) s • naturalRegisterRing (v k) (w k)
  let g (b : Bool) : RegisterL2 Vertex :=
    radialEnergyPhase (radialRingEnergy b) s • naturalRegisterRing (v a) b
  have he : (fun k => radialEnergyPhase (radialRingEnergy (w k)) s •
      naturalSelectedGateFactor (v a) (v k) (finiteRegisterEchoClockMatrix s U)
        (naturalRingCoefficients (w k))) =
      fun k => if k = a then d (w a) false • g false + d (w a) true • g true else f k := by
    funext k
    by_cases h : k = a
    · subst k
      simp only [if_pos rfl]
      exact finiteRegisterEchoClockSuperposition_factor (v a) s U d hU (w a)
    · have hne : v k ≠ v a := fun e => h (hinj e)
      rw [naturalSelectedGateFactor_spectator _ _ _ _ hne, naturalRingCoefficients_state]
      simp [f,h]
  rw [he, finiteRegisterEchoProduct_split]
  have hg (b : Bool) : registerNonemptyProduct n (fun k => if k = a then g b else f k) =
      finiteRegisterEchoWord n S v s (finiteRegisterEchoSetBit n a w b) := by
    rw [finiteRegisterEchoWord_product n S v hr hv]
    apply congrArg (registerNonemptyProduct n)
    funext k
    by_cases h : k = a
    · subst k
      simp [g,finiteRegisterEchoSetBit]
    · simp [f,finiteRegisterEchoSetBit,h]
  rw [hg,hg]

/-- The physical local control with a general two-component logical
action, at any common clock time. The same control works for every
word, and by linearity every coherent register input. -/
structure FiniteRegisterEchoSuperpositionBlock (n : ℕ) (S : Finset Vertex)
    (v : Fin (n + 1) → Vertex) (a : Fin (n + 1)) (s : ℝ)
    (d : Bool → Bool → ℂ) where
  control : FiniteRegisterEchoControlBlock n S v a
  endpoint : ∀ w : Fin (n + 1) → Bool,
    finiteRegisterEchoLocalEndpoint n S (v a) control.p control.θ control.q
      (finiteRegisterEchoWord n S v s w) =
    control.z •
      (d (w a) false • finiteRegisterEchoWord n S v (s + 3) (finiteRegisterEchoSetBit n a w false) +
       d (w a) true • finiteRegisterEchoWord n S v (s + 3) (finiteRegisterEchoSetBit n a w true))

theorem finiteRegisterEchoSuperpositionBlock_exists (n : ℕ) (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ m ∈ centralRecurrenceLifts, Admitted (m + v.val) ↔ Admitted m)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts,
        m + v.val ≠ k + w.val)
    (v : Fin (n + 1) → Vertex) (hv : ∀ j, v j ∈ S)
    (hinj : Function.Injective v) (a : Fin (n + 1)) (s : ℝ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hu : U.conjTranspose * U = 1)
    (d : Bool → Bool → ℂ)
    (hU : ∀ b : Bool, coordinatedApplyPair U
        (naturalRingCoefficients b).1 (naturalRingCoefficients b).2 =
      finiteRegisterEchoPairCombine (d b false) (d b true)
        (naturalRingCoefficients false) (naturalRingCoefficients true)) :
    Nonempty (FiniteRegisterEchoSuperpositionBlock n S v a s d) := by
  classical
  let V := finiteRegisterEchoClockMatrix s U
  have hV : V.conjTranspose * V = 1 := finiteRegisterEchoClockMatrix_unitary s U hu
  obtain ⟨p,θ,q,z,hpB,hqB,hθ0,hθ1,hz,he,hm,_,hxm⟩ :=
    naturalSelectedRegister_allStatistics_gate_bounded n S hp hd v hv hinj a V hV
  have hr (k : Fin (n + 1)) : 4 < ‖position (v k)‖ := (hp (v k) (hv k)).1
  have hrec (k : Fin (n + 1)) : ∀ m ∈ centralRecurrenceLifts,
      Admitted (m + (v k).val) ↔ Admitted m := (hp (v k) (hv k)).2
  refine ⟨⟨⟨p,θ,q,z,hpB,hqB,hθ0,hθ1,hz,hm,hxm⟩,?_⟩⟩
  intro w
  let x := radialEnergyPhase (∑ k, radialRingEnergy (w k)) s
  have hsum (g : (Fin (n + 1) → Bool) → NaturalFiniteRegisterHilbert n) :
      (∑ u, (if u = w then x else 0) • g u) = x • g w := by
    rw [Finset.sum_eq_single w]
    · simp
    · intro u _ hu
      simp [hu]
    · simp
  have h := he (fun u => if u = w then x else 0)
  rw [hsum] at h
  unfold naturalSelectedGateVector at h
  rw [hsum] at h
  rw [finiteRegisterEchoLocalEndpoint_apply]
  have hi : finiteRegisterEchoWord n S v s w =
      x • registerFiniteBasis n (fun k => naturalRegisterRing (v k)) w := by
    unfold finiteRegisterEchoWord
    rw [naturalFiniteFreePropagator_basis_family n S s v hr hrec]
  rw [hi,h]
  dsimp only [V,x]
  rw [finiteRegisterEchoClockSuperposition_word n S v hinj hr hrec a s U d hU,
    map_add, map_smul, map_smul, finiteRegisterEchoFreeWord_step n S v hr hrec,
    finiteRegisterEchoFreeWord_step n S v hr hrec]

/-- Initial Hadamard, realized as exactly one bounded three-unit
local block at any elapsed clock time. -/
theorem finiteRegisterEchoHadamardBlock_exists (n : ℕ) (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ m ∈ centralRecurrenceLifts, Admitted (m + v.val) ↔ Admitted m)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts,
        m + v.val ≠ k + w.val)
    (v : Fin (n + 1) → Vertex) (hv : ∀ j, v j ∈ S)
    (hinj : Function.Injective v) (a : Fin (n + 1)) (s : ℝ) :
    Nonempty (FiniteRegisterEchoSuperpositionBlock n S v a s
      finiteRegisterEchoHadamardCoefficient) :=
  finiteRegisterEchoSuperpositionBlock_exists n S hp hd v hv hinj a s
    finiteRegisterEchoHadamardMatrix finiteRegisterEchoHadamardMatrix_unitary
    finiteRegisterEchoHadamardCoefficient finiteRegisterEchoHadamardMatrix_ring

@[expose] def finiteRegisterEchoCNOTFinalCoefficient (b c : Bool) : ℂ :=
  finiteRegisterEchoCZBitPhase (!b) * finiteRegisterEchoHadamardCoefficient (!b) c

/-- Fused H S† X terminal block with no extra pulse interval. -/
theorem finiteRegisterEchoCNOTFinalBlock_exists (n : ℕ) (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ m ∈ centralRecurrenceLifts, Admitted (m + v.val) ↔ Admitted m)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts,
        m + v.val ≠ k + w.val)
    (v : Fin (n + 1) → Vertex) (hv : ∀ j, v j ∈ S)
    (hinj : Function.Injective v) (a : Fin (n + 1)) (s : ℝ) :
    Nonempty (FiniteRegisterEchoSuperpositionBlock n S v a s
      finiteRegisterEchoCNOTFinalCoefficient) := by
  apply finiteRegisterEchoSuperpositionBlock_exists n S hp hd v hv hinj a s
    finiteRegisterEchoCNOTFinalMatrix finiteRegisterEchoCNOTFinalMatrix_unitary
  intro b
  rw [finiteRegisterEchoCNOTFinalMatrix_ring]
  apply Prod.ext <;> simp [finiteRegisterEchoPairCombine, finiteRegisterEchoCNOTFinalCoefficient] <;> ring


/-! ## Five-local-block directed CNOT on the physical register -/

theorem finiteRegisterEchoSetBit_same (n : ℕ) (b : Fin (n + 1))
    (w : Fin (n + 1) → Bool) (x : Bool) :
    finiteRegisterEchoSetBit n b w x b = x := by
  simp [finiteRegisterEchoSetBit]

theorem finiteRegisterEchoSetBit_other (n : ℕ) (b k : Fin (n + 1))
    (h : k ≠ b) (w : Fin (n + 1) → Bool) (x : Bool) :
    finiteRegisterEchoSetBit n b w x k = w k := by
  simp [finiteRegisterEchoSetBit,h]

theorem finiteRegisterEchoSetBit_overwrite (n : ℕ) (b : Fin (n + 1))
    (w : Fin (n + 1) → Bool) (x y : Bool) :
    finiteRegisterEchoSetBit n b (finiteRegisterEchoSetBit n b w x) y =
      finiteRegisterEchoSetBit n b w y := by
  funext k
  by_cases h : k = b <;> simp [finiteRegisterEchoSetBit,h]

theorem finiteRegisterEchoSetBit_afterFlip (n : ℕ) (b : Fin (n + 1))
    (w : Fin (n + 1) → Bool) (x : Bool) :
    finiteRegisterEchoSetBit n b (finiteRegisterEchoFlip n b w) x =
      finiteRegisterEchoSetBit n b w x := by
  funext k
  by_cases h : k = b <;> simp [finiteRegisterEchoSetBit,finiteRegisterEchoFlip,h]

set_option maxHeartbeats 1500000 in
/-- The suffix after the initial Hadamard has the original four radial
intervals. Its last local block already includes the final Hadamard.
The clock offset s is retained in every local certificate. -/
theorem finiteRegisterEchoCNOTTail_basis (n : ℕ) (S : Finset Vertex)
    (J τ Q s : ℝ) (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (hab : a ≠ b)
    (hr : ∀ i, 4 < ‖position (v i)‖)
    (hv : ∀ i, ∀ m ∈ centralRecurrenceLifts,
      Admitted (m + (v i).val) ↔ Admitted m)
    (A₁ : FiniteRegisterEchoLocalBlock n S v a (s + τ))
    (A₂ : FiniteRegisterEchoLocalBlock n S v b (s + τ + 3 + (Q - τ)))
    (A₃ : FiniteRegisterEchoCZBlock n S v a (s + τ + 3 + (Q - τ) + 3 + τ))
    (A₄ : FiniteRegisterEchoSuperpositionBlock n S v b
      (s + τ + 3 + (Q - τ) + 3 + τ + 3 + (Q - τ))
      finiteRegisterEchoCNOTFinalCoefficient)
    (w : Fin (n + 1) → Bool) :
    finiteRegisterEchoControlSequence n S J τ Q v a b
      (finiteRegisterEchoControlOfFlip n S v a (s + τ) A₁)
      (finiteRegisterEchoControlOfFlip n S v b (s + τ + 3 + (Q - τ)) A₂)
      A₃.control A₄.control (finiteRegisterEchoWord n S v s w) =
    (A₁.z * A₂.z * A₃.control.z * A₄.control.z *
      finiteRegisterEchoCZBitPhase (w a) * finiteRegisterEchoCZBitPhase (w b) *
      radialEnergyPhase (finiteRegisterEchoAccumulatedEnergy n J τ Q v a b w) 1) •
      (finiteRegisterEchoHadamardCoefficient (w b) false •
          finiteRegisterEchoWord n S v (s + (12 + 2 * Q)) (finiteRegisterEchoSetBit n b w false) +
       finiteRegisterEchoHadamardCoefficient (w b) true •
          finiteRegisterEchoWord n S v (s + (12 + 2 * Q)) (finiteRegisterEchoSetBit n b w true)) := by
  have hw : finiteRegisterEchoFlip n a
      (finiteRegisterEchoFlip n b (finiteRegisterEchoFlip n a w)) =
      finiteRegisterEchoFlip n b w := by
    rw [finiteRegisterEchoFlip_commute n a b, finiteRegisterEchoFlip_involutive n a w]
  have ha : Bool.not (finiteRegisterEchoFlip n b (finiteRegisterEchoFlip n a w) a) = w a := by
    simp [finiteRegisterEchoFlip,hab]
  have hb : Bool.not (finiteRegisterEchoFlip n b w b) = w b := by
    simp [finiteRegisterEchoFlip]
  have ht : s + τ + 3 + (Q - τ) + 3 + τ + 3 + (Q - τ) + 3 =
      s + (12 + 2 * Q) := by ring
  simp only [finiteRegisterEchoControlSequence, finiteRegisterEchoControlOfFlip,
    ContinuousLinearMap.comp_apply, naturalFiniteEcho_radial_step n S J v hr hv,
    map_smul, A₁.endpoint, A₂.endpoint, A₃.endpoint, A₄.endpoint, hw, ht,
    finiteRegisterEchoCNOTFinalCoefficient, ha,hb,finiteRegisterEchoSetBit_afterFlip,
    smul_add, smul_smul,finiteRegisterEchoAccumulatedEnergy_phase]
  congr 1 <;> congr 1 <;> ring

/-- Two target Hadamards with the CZ sign between them interfere
exactly on arbitrary output vectors. -/
theorem finiteRegisterEchoCNOT_interference {E : Type*} [AddCommGroup E] [Module ℂ E]
    (control input : Bool) (z : ℂ) (x y : E) :
    finiteRegisterEchoHadamardCoefficient input false •
        ((z * finiteRegisterEchoCZSign control false) •
          (finiteRegisterEchoHadamardCoefficient false false • x +
           finiteRegisterEchoHadamardCoefficient false true • y)) +
    finiteRegisterEchoHadamardCoefficient input true •
        ((z * finiteRegisterEchoCZSign control true) •
          (finiteRegisterEchoHadamardCoefficient true false • x +
           finiteRegisterEchoHadamardCoefficient true true • y)) =
    z • (if (if control then !input else input) then y else x) := by
  let h := finiteRegisterEchoHadamardCoefficient
  let d := finiteRegisterEchoCZSign control
  change h input false • ((z * d false) • (h false false • x + h false true • y)) +
      h input true • ((z * d true) • (h true false • x + h true true • y)) = _
  calc
    _ = z • ((h input false * d false * h false false +
          h input true * d true * h true false) • x +
        (h input false * d false * h false true +
          h input true * d true * h true true) • y) := by
      simp only [smul_add, smul_smul, add_mul, mul_add, add_smul]
      simp only [mul_assoc, mul_left_comm, mul_comm]
      abel
    _ = _ := by
      dsimp only [h,d]
      rw [finiteRegisterEchoCNOT_coefficient,finiteRegisterEchoCNOT_coefficient]
      cases (if control then !input else input) <;> simp

/-- One additional initial local block, followed by the same
four-radial/four-local physical suffix. -/
structure FiniteRegisterEchoCNOTProgram (n : ℕ) (S : Finset Vertex)
    (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1)) (Q : ℝ) where
  A₀ : FiniteRegisterEchoControlBlock n S v b
  tail : FiniteRegisterEchoControlProgram n S v a b Q

@[expose] def finiteRegisterEchoCNOTProgramEndpoint (n : ℕ) (S : Finset Vertex)
    (J Q : ℝ) (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (P : FiniteRegisterEchoCNOTProgram n S v a b Q) :
    NaturalFiniteRegisterHilbert n →L[ℂ] NaturalFiniteRegisterHilbert n :=
  (finiteRegisterEchoControlProgramEndpoint n S J Q v a b P.tail).comp
    (finiteRegisterEchoLocalEndpoint n S (v b) P.A₀.p P.A₀.θ P.A₀.q)

theorem finiteRegisterEchoCNOTProgramEndpoint_exchange (fermionic : Bool) (n : ℕ)
    (S : Finset Vertex) (J Q : ℝ) (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (P : FiniteRegisterEchoCNOTProgram n S v a b Q) (g : NaturalFiniteRegisterHilbert n) :
    finiteRegisterEchoCNOTProgramEndpoint n S J Q v a b P (registerFiniteExchange fermionic n g) =
      registerFiniteExchange fermionic n (finiteRegisterEchoCNOTProgramEndpoint n S J Q v a b P g) := by
  simp only [finiteRegisterEchoCNOTProgramEndpoint, ContinuousLinearMap.comp_apply,
    finiteRegisterEchoLocalEndpoint_apply, naturalSelectedRegisterProtocol_exchange,
    finiteRegisterEchoControlProgramEndpoint_exchange]

/-- The directed controlled flip on full register words. -/
@[expose] def finiteRegisterEchoCNOTWord (n : ℕ) (a b : Fin (n + 1))
    (w : Fin (n + 1) → Bool) : Fin (n + 1) → Bool :=
  finiteRegisterEchoSetBit n b w (if w a then !(w b) else w b)

@[expose] def finiteRegisterEchoCNOTVector (n : ℕ) (v : Fin (n + 1) → Vertex)
    (a b : Fin (n + 1)) (c : (Fin (n + 1) → Bool) → ℂ) :
    NaturalFiniteRegisterHilbert n :=
  ∑ w, c w • registerFiniteBasis n (fun k => naturalRegisterRing (v k))
    (finiteRegisterEchoCNOTWord n a b w)

set_option maxHeartbeats 2000000 in
/-- Actual directed CNOT with four radial intervals and five bounded
local blocks, in total time 15 + π/J. The same program and global
phase apply to every coherent input and every exchange sector.
Since the pair is arbitrary and ordered, this includes both directions. -/
theorem naturalFiniteEcho_CNOTEndpoint (n : ℕ) (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ m ∈ centralRecurrenceLifts, Admitted (m + v.val) ↔ Admitted m)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts,
        m + v.val ≠ k + w.val)
    (v : Fin (n + 1) → Vertex) (hv : ∀ j, v j ∈ S)
    (hinj : Function.Injective v) (a b : Fin (n + 1)) (hab : a ≠ b)
    (J : ℝ) (hJ : 0 < J) :
    ∃ (P : FiniteRegisterEchoCNOTProgram n S v a b (Real.pi / (2 * J))) (z : ℂ),
      P.tail.τ < Real.pi / (4 * J) ∧
      P.tail.τ + (Real.pi / (2 * J) - P.tail.τ) + P.tail.τ +
        (Real.pi / (2 * J) - P.tail.τ) = Real.pi / J ∧ ‖z‖ = 1 ∧
      (∀ c : (Fin (n + 1) → Bool) → ℂ,
        finiteRegisterEchoCNOTProgramEndpoint n S J (Real.pi / (2 * J)) v a b P
          (∑ w, c w • registerFiniteBasis n (fun k => naturalRegisterRing (v k)) w) =
        z • naturalFreeRegisterPropagator n S (15 + Real.pi / J)
          (finiteRegisterEchoCNOTVector n v a b c)) ∧
      (∀ fermionic : Bool, ∀ c : (Fin (n + 1) → Bool) → ℂ,
        finiteRegisterEchoCNOTProgramEndpoint n S J (Real.pi / (2 * J)) v a b P
          (registerFiniteExchange fermionic n
            (∑ w, c w • registerFiniteBasis n (fun k => naturalRegisterRing (v k)) w)) =
        z • naturalFreeRegisterPropagator n S (15 + Real.pi / J)
          (registerFiniteExchange fermionic n (finiteRegisterEchoCNOTVector n v a b c))) := by
  classical
  let Q : ℝ := Real.pi / (2 * J)
  obtain ⟨τ,zR,hτ,hlt,hcomp,htime,hzR,hphase⟩ :=
    finiteRegisterEcho_arbitraryAngle n J (Real.pi / 4) hJ v a b hab
  obtain ⟨A₀⟩ := finiteRegisterEchoHadamardBlock_exists n S hp hd v hv hinj b 0
  obtain ⟨A₁⟩ := finiteRegisterEchoLocalBlock_exists n S hp hd v hv hinj a (3 + τ)
  obtain ⟨A₂⟩ := finiteRegisterEchoLocalBlock_exists n S hp hd v hv hinj b (3 + τ + 3 + (Q - τ))
  obtain ⟨A₃⟩ := finiteRegisterEchoCZBlock_exists n S hp hd v hv hinj a
    (3 + τ + 3 + (Q - τ) + 3 + τ)
  obtain ⟨A₄⟩ := finiteRegisterEchoCNOTFinalBlock_exists n S hp hd v hv hinj b
    (3 + τ + 3 + (Q - τ) + 3 + τ + 3 + (Q - τ))
  let T : FiniteRegisterEchoControlProgram n S v a b Q :=
    ⟨τ,hτ,hcomp,finiteRegisterEchoControlOfFlip n S v a (3 + τ) A₁,
      finiteRegisterEchoControlOfFlip n S v b (3 + τ + 3 + (Q - τ)) A₂,
      A₃.control,A₄.control⟩
  let P : FiniteRegisterEchoCNOTProgram n S v a b Q := ⟨A₀.control,T⟩
  let zT := A₁.z * A₂.z * A₃.control.z * A₄.control.z * zR *
    radialEnergyPhase (Real.pi / 4) 1
  let z := A₀.control.z * zT
  have hz : ‖z‖ = 1 := by
    simp [z,zT,norm_mul,A₀.control.phaseNorm,A₁.phaseNorm,A₂.phaseNorm,
      A₃.control.phaseNorm,A₄.control.phaseNorm,hzR,radialEnergyPhase_norm]
  have hr (k : Fin (n + 1)) : 4 < ‖position (v k)‖ := (hp (v k) (hv k)).1
  have hrec (k : Fin (n + 1)) : ∀ m ∈ centralRecurrenceLifts,
      Admitted (m + (v k).val) ↔ Admitted m := (hp (v k) (hv k)).2
  have ht : 3 + (12 + 2 * Q) = 15 + Real.pi / J := by
    dsimp [Q]
    field_simp
    <;> ring
  have hTail (w : Fin (n + 1) → Bool) :
      finiteRegisterEchoControlProgramEndpoint n S J Q v a b T
        (finiteRegisterEchoWord n S v 3 w) =
      (zT * finiteRegisterEchoCZSign (w a) (w b)) •
        (finiteRegisterEchoHadamardCoefficient (w b) false •
          finiteRegisterEchoWord n S v (15 + Real.pi / J) (finiteRegisterEchoSetBit n b w false) +
         finiteRegisterEchoHadamardCoefficient (w b) true •
          finiteRegisterEchoWord n S v (15 + Real.pi / J) (finiteRegisterEchoSetBit n b w true)) := by
    simp only [finiteRegisterEchoControlProgramEndpoint,T,
      finiteRegisterEchoCNOTTail_basis n S J τ Q 3 v a b hab hr hrec A₁ A₂ A₃ A₄,ht]
    have h := hphase w
    change radialEnergyPhase (finiteRegisterEchoAccumulatedEnergy n J τ Q v a b w) 1 =
      zR * radialEnergyPhase (Real.pi / 4 * radialRingSign (w a) * radialRingSign (w b)) 1 at h
    rw [h]
    congr 1
    dsimp [zT]
    calc
      _ = (A₁.z * A₂.z * A₃.control.z * A₄.control.z * zR) *
        (finiteRegisterEchoCZBitPhase (w a) * finiteRegisterEchoCZBitPhase (w b) *
          radialEnergyPhase (Real.pi / 4 * radialRingSign (w a) * radialRingSign (w b)) 1) := by ring
      _ = _ := by rw [finiteRegisterEchoCZ_phase_identity]; ring
  have hBasis (w : Fin (n + 1) → Bool) :
      finiteRegisterEchoCNOTProgramEndpoint n S J Q v a b P
        (registerFiniteBasis n (fun k => naturalRegisterRing (v k)) w) =
      z • finiteRegisterEchoWord n S v (15 + Real.pi / J) (finiteRegisterEchoCNOTWord n a b w) := by
    rw [← finiteRegisterEchoWord_zero n S v w]
    simp only [finiteRegisterEchoCNOTProgramEndpoint,P,ContinuousLinearMap.comp_apply,
      A₀.endpoint,zero_add,map_smul,map_add,hTail,
      finiteRegisterEchoSetBit_same,finiteRegisterEchoSetBit_other n b a hab,
      finiteRegisterEchoSetBit_overwrite]
    rw [finiteRegisterEchoCNOT_interference,smul_smul]
    dsimp only [z,finiteRegisterEchoCNOTWord]
    congr 1
    cases (if w a then !(w b) else w b) <;> rfl
  have ho (c : (Fin (n + 1) → Bool) → ℂ) :
      finiteRegisterEchoCNOTProgramEndpoint n S J Q v a b P
        (∑ w, c w • registerFiniteBasis n (fun k => naturalRegisterRing (v k)) w) =
      z • naturalFreeRegisterPropagator n S (15 + Real.pi / J)
        (finiteRegisterEchoCNOTVector n v a b c) := by
    simp only [map_sum,map_smul,hBasis,finiteRegisterEchoCNOTVector,
      finiteRegisterEchoWord,Finset.smul_sum,smul_smul]
    apply Finset.sum_congr rfl
    intro w _
    congr 1
    ring
  refine ⟨P,z,hlt,htime,hz,ho,?_⟩
  intro fermionic c
  rw [finiteRegisterEchoCNOTProgramEndpoint_exchange,ho c,map_smul,
    naturalFreeRegisterPropagator_exchange]


/-! ## Complete chronological CNOT trajectory -/

/-- The initial three-unit local Hadamard is followed by the
certified eight-block physical suffix. Its time origin is shifted
by three, without changing any of the physical pulse parameters. -/
@[expose] def finiteRegisterEchoCNOTProgramPath (n : ℕ) (S : Finset Vertex)
    (J Q : ℝ) (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (P : FiniteRegisterEchoCNOTProgram n S v a b Q)
    (g : NaturalFiniteRegisterHilbert n) (t : ℝ) : NaturalFiniteRegisterHilbert n :=
  let L := naturalSelectedRegisterProtocol n S (v b) P.A₀.p P.A₀.θ P.A₀.q g
  if t ≤ 3 then L t
  else finiteRegisterEchoControlProgramPath n S J Q v a b P.tail (L 3) (t - 3)

theorem finiteRegisterEchoCNOTProgramPath_initial (n : ℕ) (S : Finset Vertex)
    (J Q : ℝ) (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (P : FiniteRegisterEchoCNOTProgram n S v a b Q) (g : NaturalFiniteRegisterHilbert n) :
    finiteRegisterEchoCNOTProgramPath n S J Q v a b P g 0 = g := by
  simp only [finiteRegisterEchoCNOTProgramPath, if_pos (by norm_num : (0 : ℝ) ≤ 3),
    finiteRegisterEchoLocal_initial]

theorem finiteRegisterEchoCNOTProgramPath_final (n : ℕ) (S : Finset Vertex)
    (J Q : ℝ) (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (P : FiniteRegisterEchoCNOTProgram n S v a b Q) (g : NaturalFiniteRegisterHilbert n) :
    finiteRegisterEchoCNOTProgramPath n S J Q v a b P g (15 + 2 * Q) =
      finiteRegisterEchoCNOTProgramEndpoint n S J Q v a b P g := by
  have hτ := P.tail.tauNonneg
  have hc := P.tail.complementNonneg
  have ht : ¬ 15 + 2 * Q ≤ (3 : ℝ) := by linarith
  simp only [finiteRegisterEchoCNOTProgramPath, if_neg ht,
    show 15 + 2 * Q - 3 = 12 + 2 * Q by ring,
    finiteRegisterEchoControlProgramPath_final, finiteRegisterEchoCNOTProgramEndpoint,
    ContinuousLinearMap.comp_apply, finiteRegisterEchoLocalEndpoint_apply]

theorem finiteRegisterEchoCNOTProgramPath_exchange (fermionic : Bool) (n : ℕ)
    (S : Finset Vertex) (J Q : ℝ) (v : Fin (n + 1) → Vertex)
    (a b : Fin (n + 1)) (P : FiniteRegisterEchoCNOTProgram n S v a b Q)
    (g : NaturalFiniteRegisterHilbert n) (t : ℝ) :
    finiteRegisterEchoCNOTProgramPath n S J Q v a b P
      (registerFiniteExchange fermionic n g) t =
    registerFiniteExchange fermionic n
      (finiteRegisterEchoCNOTProgramPath n S J Q v a b P g t) := by
  unfold finiteRegisterEchoCNOTProgramPath
  dsimp only
  split_ifs <;> simp only [naturalSelectedRegisterProtocol_exchange,
    finiteRegisterEchoControlProgramPath_exchange]

theorem finiteRegisterEchoCNOTProgramPath_mem_norm (n : ℕ) (S : Finset Vertex)
    (J Q : ℝ) (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (P : FiniteRegisterEchoCNOTProgram n S v a b Q)
    (hr : ∀ i, 4 < ‖position (v i)‖)
    (hv : ∀ i, ∀ m ∈ centralRecurrenceLifts,
      Admitted (m + (v i).val) ↔ Admitted m)
    (g : NaturalFiniteRegisterHilbert n)
    (hg : g ∈ registerFinitePlane n (fun k => naturalRegisterRing (v k))) (t : ℝ) :
    finiteRegisterEchoCNOTProgramPath n S J Q v a b P g t ∈
      registerFinitePlane n (fun k => naturalRegisterRing (v k)) ∧
    ‖finiteRegisterEchoCNOTProgramPath n S J Q v a b P g t‖ = ‖g‖ := by
  unfold finiteRegisterEchoCNOTProgramPath
  dsimp only
  split_ifs
  · exact P.A₀.orderedMemNorm g hg t
  · obtain ⟨hm,hn⟩ := P.A₀.orderedMemNorm g hg 3
    obtain ⟨hm',hn'⟩ :=
      finiteRegisterEchoControlProgramPath_mem_norm n S J Q v a b P.tail hr hv _ hm (t - 3)
    exact ⟨hm',hn'.trans hn⟩

theorem finiteRegisterEchoCNOTProgramPath_exchange_mem_norm (fermionic : Bool) (n : ℕ)
    (S : Finset Vertex) (J Q : ℝ) (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (P : FiniteRegisterEchoCNOTProgram n S v a b Q)
    (hr : ∀ i, 4 < ‖position (v i)‖)
    (hv : ∀ i, ∀ m ∈ centralRecurrenceLifts,
      Admitted (m + (v i).val) ↔ Admitted m)
    (g : NaturalFiniteRegisterHilbert n)
    (hg : g ∈ naturalFiniteExchangePlane fermionic n v) (t : ℝ) :
    finiteRegisterEchoCNOTProgramPath n S J Q v a b P g t ∈
      naturalFiniteExchangePlane fermionic n v ∧
    ‖finiteRegisterEchoCNOTProgramPath n S J Q v a b P g t‖ = ‖g‖ := by
  unfold finiteRegisterEchoCNOTProgramPath
  dsimp only
  split_ifs
  · exact P.A₀.exchangeMemNorm fermionic g hg t
  · obtain ⟨hm,hn⟩ := P.A₀.exchangeMemNorm fermionic g hg 3
    obtain ⟨hm',hn'⟩ :=
      finiteRegisterEchoControlProgramPath_exchange_mem_norm fermionic n S J Q v a b
        P.tail hr hv _ hm (t - 3)
    exact ⟨hm',hn'.trans hn⟩

theorem finiteRegisterEchoCNOTProgramPath_occupation (n : ℕ) (S : Finset Vertex)
    (J Q : ℝ) (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (P : FiniteRegisterEchoCNOTProgram n S v a b Q)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts,
        m + v.val ≠ k + w.val)
    (hS : ∀ j, v j ∈ S) (hinj : Function.Injective v)
    (hr : ∀ i, 4 < ‖position (v i)‖)
    (hv : ∀ i, ∀ m ∈ centralRecurrenceLifts,
      Admitted (m + (v i).val) ↔ Admitted m)
    (g : NaturalFiniteRegisterHilbert n)
    (hg : g ∈ registerFinitePlane n (fun k => naturalRegisterRing (v k)))
    (t : ℝ) (x : RegisterNonemptyCoordinates Vertex n)
    (hx : finiteRegisterEchoCNOTProgramPath n S J Q v a b P g t x ≠ 0) :
    ∀ j, ∃! k, naturalRegisterCell (v j) (registerCoordinates n x k) :=
  naturalFinitePlane_occupation n S hd v hS hinj _
    (finiteRegisterEchoCNOTProgramPath_mem_norm n S J Q v a b P hr hv g hg t).1 x hx

theorem finiteRegisterEchoCNOTProgramPath_exchange_occupation (fermionic : Bool) (n : ℕ)
    (S : Finset Vertex) (J Q : ℝ) (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (P : FiniteRegisterEchoCNOTProgram n S v a b Q)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts,
        m + v.val ≠ k + w.val)
    (hS : ∀ j, v j ∈ S) (hinj : Function.Injective v)
    (hr : ∀ i, 4 < ‖position (v i)‖)
    (hv : ∀ i, ∀ m ∈ centralRecurrenceLifts,
      Admitted (m + (v i).val) ↔ Admitted m)
    (g : NaturalFiniteRegisterHilbert n)
    (hg : g ∈ naturalFiniteExchangePlane fermionic n v)
    (t : ℝ) (x : RegisterNonemptyCoordinates Vertex n)
    (hx : finiteRegisterEchoCNOTProgramPath n S J Q v a b P g t x ≠ 0) :
    ∀ j, ∃! k, naturalRegisterCell (v j) (registerCoordinates n x k) :=
  naturalFiniteExchange_occupation fermionic n S hd v hS hinj _
    (finiteRegisterEchoCNOTProgramPath_exchange_mem_norm fermionic n S J Q v a b P hr hv g hg t).1 x hx

/-- Continuity of the entire nine-block physical sequence, including
the new junction at time three and all internal pulse switches. -/
theorem finiteRegisterEchoCNOTProgramPath_continuous (n : ℕ) (S : Finset Vertex)
    (J Q : ℝ) (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (P : FiniteRegisterEchoCNOTProgram n S v a b Q)
    (g : NaturalFiniteRegisterHilbert n) :
    Continuous (finiteRegisterEchoCNOTProgramPath n S J Q v a b P g) := by
  unfold finiteRegisterEchoCNOTProgramPath
  dsimp only
  apply Continuous.if
  · intro t ht
    change t ∈ frontier (Set.Iic (3 : ℝ)) at ht
    rw [frontier_Iic, Set.mem_singleton_iff] at ht
    subst t
    rw [sub_self, finiteRegisterEchoControlProgramPath_initial]
  · exact finiteRegisterEchoLocal_continuous n S (v b) _ _ _ _
  · exact (finiteRegisterEchoControlProgramPath_continuous n S J Q v a b P.tail _).comp
      (continuous_id.sub continuous_const)

/-- Actual piecewise Hamiltonian, with the initial local pulse and
the physically unchanged suffix evaluated at its shifted time. -/
@[expose] def finiteRegisterEchoCNOTProgramHamiltonian (n : ℕ) (S : Finset Vertex)
    (J Q : ℝ) (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (P : FiniteRegisterEchoCNOTProgram n S v a b Q) (t : ℝ) :
    NaturalFiniteRegisterHilbert n →L[ℂ] NaturalFiniteRegisterHilbert n :=
  if t ≤ 3 then finiteRegisterEchoLocalHamiltonian n S (v b) P.A₀.p P.A₀.θ P.A₀.q t
  else finiteRegisterEchoControlProgramHamiltonian n S J Q v a b P.tail (t - 3)

/-- All 18 potential switch times (some may coincide). -/
@[expose] def finiteRegisterEchoCNOTProgramSwitches (n : ℕ) (S : Finset Vertex)
    (J Q : ℝ) (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (P : FiniteRegisterEchoCNOTProgram n S v a b Q) : List ℝ :=
  [1,2,3] ++ (finiteRegisterEchoControlProgramSwitches n S J Q v a b P.tail).map
    (fun u => u + 3)

/-- The complete nine-block chronological path solves the physical
Schrödinger equation at every nonswitch time. -/
theorem finiteRegisterEchoCNOTProgramPath_deriv (n : ℕ) (S : Finset Vertex)
    (J Q : ℝ) (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (P : FiniteRegisterEchoCNOTProgram n S v a b Q)
    (g : NaturalFiniteRegisterHilbert n) (t : ℝ)
    (hne : t ∉ finiteRegisterEchoCNOTProgramSwitches n S J Q v a b P) :
    HasDerivAt (finiteRegisterEchoCNOTProgramPath n S J Q v a b P g)
      ((-Complex.I) • finiteRegisterEchoCNOTProgramHamiltonian n S J Q v a b P t
        (finiteRegisterEchoCNOTProgramPath n S J Q v a b P g t)) t := by
  have ne1 : t ≠ 1 := fun h => hne (by simp [finiteRegisterEchoCNOTProgramSwitches,h])
  have ne2 : t ≠ 2 := fun h => hne (by simp [finiteRegisterEchoCNOTProgramSwitches,h])
  have ne3 : t ≠ 3 := fun h => hne (by simp [finiteRegisterEchoCNOTProgramSwitches,h])
  by_cases ht : t < 3
  · have he : finiteRegisterEchoCNOTProgramPath n S J Q v a b P g =ᶠ[𝓝 t]
        naturalSelectedRegisterProtocol n S (v b) P.A₀.p P.A₀.θ P.A₀.q g := by
      filter_upwards [gt_mem_nhds ht] with u hu
      simp only [finiteRegisterEchoCNOTProgramPath, if_pos hu.le]
    rw [show finiteRegisterEchoCNOTProgramHamiltonian n S J Q v a b P t =
        finiteRegisterEchoLocalHamiltonian n S (v b) P.A₀.p P.A₀.θ P.A₀.q t by
      simp only [finiteRegisterEchoCNOTProgramHamiltonian, if_pos ht.le]]
    apply finiteRegisterEchoDeriv_transfer n _ _ _ t he
    exact finiteRegisterEchoLocal_deriv n S (v b) _ _ _ t g ne1 ne2
  · have ht' : 3 < t := lt_of_le_of_ne (le_of_not_gt ht) (Ne.symm ne3)
    have htail : t - 3 ∉ finiteRegisterEchoControlProgramSwitches n S J Q v a b P.tail := by
      intro hm
      apply hne
      unfold finiteRegisterEchoCNOTProgramSwitches
      apply List.mem_append.mpr
      right
      apply List.mem_map.mpr
      exact ⟨t - 3, hm, by ring⟩
    have he : finiteRegisterEchoCNOTProgramPath n S J Q v a b P g =ᶠ[𝓝 t]
        (fun u : ℝ => finiteRegisterEchoControlProgramPath n S J Q v a b P.tail
          (naturalSelectedRegisterProtocol n S (v b) P.A₀.p P.A₀.θ P.A₀.q g 3) (u - 3)) := by
      filter_upwards [lt_mem_nhds ht'] with u hu
      simp only [finiteRegisterEchoCNOTProgramPath, if_neg (not_le_of_gt hu)]
    rw [show finiteRegisterEchoCNOTProgramHamiltonian n S J Q v a b P t =
        finiteRegisterEchoControlProgramHamiltonian n S J Q v a b P.tail (t - 3) by
      simp only [finiteRegisterEchoCNOTProgramHamiltonian, if_neg (not_le_of_gt ht')]]
    apply finiteRegisterEchoDeriv_transfer n _ _ _ t he
    apply finiteRegisterEchoShift_deriv n
      (finiteRegisterEchoControlProgramPath n S J Q v a b P.tail
        (naturalSelectedRegisterProtocol n S (v b) P.A₀.p P.A₀.θ P.A₀.q g 3)) _ 3 t
    exact finiteRegisterEchoControlProgramPath_deriv n S J Q v a b P.tail _ (t - 3) htail


/-! ## Spectator density for the physical CZ and directed CNOT -/

@[expose] def finiteRegisterEchoCZCoefficients (n : ℕ) (a b : Fin (n + 1))
    (z : ℂ) (c : (Fin (n + 1) → Bool) → ℂ) : (Fin (n + 1) → Bool) → ℂ :=
  fun w => z * (c w * finiteRegisterEchoCZSign (w a) (w b))

theorem finiteRegisterEchoCZSign_norm (a b : Bool) :
    ‖finiteRegisterEchoCZSign a b‖ = 1 := by
  cases a <;> cases b <;> simp [finiteRegisterEchoCZSign]

theorem finiteRegisterEchoCZ_spectatorDensity (n : ℕ) (a b : Fin (n + 1))
    (hab : a ≠ b) (z : ℂ) (hz : ‖z‖ = 1)
    (c : (Fin (n + 1) → Bool) → ℂ) :
    finiteRegisterEchoSpectatorDensity n a b
      (finiteRegisterEchoCZCoefficients n a b z c) =
    finiteRegisterEchoSpectatorDensity n a b c := by
  apply Matrix.ext
  intro u v
  unfold finiteRegisterEchoSpectatorDensity
  apply Finset.sum_congr rfl
  intro p _
  simp only [finiteRegisterEchoCZCoefficients, finiteRegisterEchoJoinWord_left,
    finiteRegisterEchoJoinWord_right n a b hab]
  let q := finiteRegisterEchoCZSign p.1 p.2
  let x := c (finiteRegisterEchoJoinWord n a b p u)
  let y := c (finiteRegisterEchoJoinWord n a b p v)
  change z * (x * q) * star (z * (y * q)) = x * star y
  rw [star_mul,star_mul]
  have hq : q * star q = 1 :=
    finiteRegisterEcho_unitPhase_mul_star q (finiteRegisterEchoCZSign_norm _ _)
  calc
    _ = (z * star z) * (q * star q) * (x * star y) := by ring
    _ = x * star y := by simp only [finiteRegisterEcho_unitPhase_mul_star z hz,hq,one_mul]

/-- The selected-pair CNOT permutation is its own inverse. -/
@[expose] def finiteRegisterEchoCNOTPair (p : Bool × Bool) : Bool × Bool :=
  (p.1, if p.1 then !p.2 else p.2)

theorem finiteRegisterEchoCNOTPair_involutive :
    Function.Involutive finiteRegisterEchoCNOTPair := by
  rintro ⟨x,y⟩
  cases x <;> cases y <;> rfl

@[expose] def finiteRegisterEchoCNOTPairEquiv : (Bool × Bool) ≃ (Bool × Bool) :=
  ⟨finiteRegisterEchoCNOTPair,finiteRegisterEchoCNOTPair,
    finiteRegisterEchoCNOTPair_involutive,finiteRegisterEchoCNOTPair_involutive⟩

theorem finiteRegisterEchoCNOTWord_involutive (n : ℕ) (a b : Fin (n + 1))
    (hab : a ≠ b) : Function.Involutive (finiteRegisterEchoCNOTWord n a b) := by
  intro w
  have ha : finiteRegisterEchoCNOTWord n a b w a = w a := by
    simp [finiteRegisterEchoCNOTWord,finiteRegisterEchoSetBit,hab]
  have hb : finiteRegisterEchoCNOTWord n a b w b = (if w a then !(w b) else w b) := by
    simp [finiteRegisterEchoCNOTWord,finiteRegisterEchoSetBit]
  unfold finiteRegisterEchoCNOTWord at *
  rw [ha,hb,finiteRegisterEchoSetBit_overwrite]
  have h : (if w a then !(if w a then !(w b) else w b) else
      (if w a then !(w b) else w b)) = w b := by
    cases w a <;> simp
  rw [h,finiteRegisterEchoSetBit_self]

@[expose] def finiteRegisterEchoCNOTWordEquiv (n : ℕ) (a b : Fin (n + 1))
    (hab : a ≠ b) : (Fin (n + 1) → Bool) ≃ (Fin (n + 1) → Bool) :=
  ⟨finiteRegisterEchoCNOTWord n a b,finiteRegisterEchoCNOTWord n a b,
    finiteRegisterEchoCNOTWord_involutive n a b hab,
    finiteRegisterEchoCNOTWord_involutive n a b hab⟩

theorem finiteRegisterEchoCNOTWord_join (n : ℕ) (a b : Fin (n + 1)) (hab : a ≠ b)
    (p : Bool × Bool) (u : finiteRegisterEchoSpectatorWord n a b) :
    finiteRegisterEchoCNOTWord n a b (finiteRegisterEchoJoinWord n a b p u) =
      finiteRegisterEchoJoinWord n a b (finiteRegisterEchoCNOTPair p) u := by
  funext k
  by_cases hk : k = a
  · subst k
    simp [finiteRegisterEchoCNOTWord,finiteRegisterEchoSetBit,hab,
      finiteRegisterEchoCNOTPair,finiteRegisterEchoJoinWord]
  · by_cases hk' : k = b
    · subst k
      simp [finiteRegisterEchoCNOTWord,finiteRegisterEchoSetBit,
        finiteRegisterEchoCNOTPair,finiteRegisterEchoJoinWord,Ne.symm hab]
    · simp [finiteRegisterEchoCNOTWord,finiteRegisterEchoSetBit,
        finiteRegisterEchoCNOTPair,finiteRegisterEchoJoinWord,hk,hk']

/-- Since CNOT is involutive, the output coefficient at w is the
input coefficient at CNOT(w), multiplied by the single global phase. -/
@[expose] def finiteRegisterEchoCNOTCoefficients (n : ℕ) (a b : Fin (n + 1))
    (z : ℂ) (c : (Fin (n + 1) → Bool) → ℂ) : (Fin (n + 1) → Bool) → ℂ :=
  fun w => z * c (finiteRegisterEchoCNOTWord n a b w)

theorem finiteRegisterEchoCNOT_spectatorDensity (n : ℕ) (a b : Fin (n + 1))
    (hab : a ≠ b) (z : ℂ) (hz : ‖z‖ = 1)
    (c : (Fin (n + 1) → Bool) → ℂ) :
    finiteRegisterEchoSpectatorDensity n a b
      (finiteRegisterEchoCNOTCoefficients n a b z c) =
    finiteRegisterEchoSpectatorDensity n a b c := by
  apply Matrix.ext
  intro u v
  unfold finiteRegisterEchoSpectatorDensity
  apply Finset.sum_equiv finiteRegisterEchoCNOTPairEquiv
  · intro p
    simp
  · intro p _
    change (z * c (finiteRegisterEchoCNOTWord n a b
        (finiteRegisterEchoJoinWord n a b p u))) *
      star (z * c (finiteRegisterEchoCNOTWord n a b
        (finiteRegisterEchoJoinWord n a b p v))) =
      c (finiteRegisterEchoJoinWord n a b (finiteRegisterEchoCNOTPair p) u) *
        star (c (finiteRegisterEchoJoinWord n a b (finiteRegisterEchoCNOTPair p) v))
    rw [finiteRegisterEchoCNOTWord_join n a b hab,
      finiteRegisterEchoCNOTWord_join n a b hab,star_mul]
    let x := c (finiteRegisterEchoJoinWord n a b (finiteRegisterEchoCNOTPair p) u)
    let y := c (finiteRegisterEchoJoinWord n a b (finiteRegisterEchoCNOTPair p) v)
    calc
      _ = (z * star z) * (x * star y) := by ring
      _ = _ := by rw [finiteRegisterEcho_unitPhase_mul_star z hz,one_mul]

theorem finiteRegisterEchoCZ_spectatorDensity_mixture {ι : Type*} [Fintype ι]
    (n : ℕ) (a b : Fin (n + 1)) (hab : a ≠ b) (z : ℂ) (hz : ‖z‖ = 1)
    (r : ι → ℂ) (c : ι → (Fin (n + 1) → Bool) → ℂ) :
    (∑ j, r j • finiteRegisterEchoSpectatorDensity n a b
      (finiteRegisterEchoCZCoefficients n a b z (c j))) =
    ∑ j, r j • finiteRegisterEchoSpectatorDensity n a b (c j) := by
  simp only [finiteRegisterEchoCZ_spectatorDensity n a b hab z hz]

theorem finiteRegisterEchoCNOT_spectatorDensity_mixture {ι : Type*} [Fintype ι]
    (n : ℕ) (a b : Fin (n + 1)) (hab : a ≠ b) (z : ℂ) (hz : ‖z‖ = 1)
    (r : ι → ℂ) (c : ι → (Fin (n + 1) → Bool) → ℂ) :
    (∑ j, r j • finiteRegisterEchoSpectatorDensity n a b
      (finiteRegisterEchoCNOTCoefficients n a b z (c j))) =
    ∑ j, r j • finiteRegisterEchoSpectatorDensity n a b (c j) := by
  simp only [finiteRegisterEchoCNOT_spectatorDensity n a b hab z hz]

theorem finiteRegisterEchoCZCoefficients_vector (n : ℕ) (v : Fin (n + 1) → Vertex)
    (a b : Fin (n + 1)) (z : ℂ) (c : (Fin (n + 1) → Bool) → ℂ) :
    (∑ w, finiteRegisterEchoCZCoefficients n a b z c w •
      registerFiniteBasis n (fun k => naturalRegisterRing (v k)) w) =
    z • finiteRegisterEchoCZVector n v a b c := by
  simp only [finiteRegisterEchoCZCoefficients,finiteRegisterEchoCZVector,
    Finset.smul_sum,smul_smul]

theorem finiteRegisterEchoCNOTCoefficients_vector (n : ℕ) (v : Fin (n + 1) → Vertex)
    (a b : Fin (n + 1)) (hab : a ≠ b) (z : ℂ)
    (c : (Fin (n + 1) → Bool) → ℂ) :
    (∑ w, finiteRegisterEchoCNOTCoefficients n a b z c w •
      registerFiniteBasis n (fun k => naturalRegisterRing (v k)) w) =
    z • finiteRegisterEchoCNOTVector n v a b c := by
  simp only [finiteRegisterEchoCNOTCoefficients,finiteRegisterEchoCNOTVector,
    Finset.smul_sum,smul_smul]
  apply Finset.sum_equiv (finiteRegisterEchoCNOTWordEquiv n a b hab)
  · intro w
    simp
  · intro w _
    change (z * c (finiteRegisterEchoCNOTWord n a b w)) •
      registerFiniteBasis n (fun k => naturalRegisterRing (v k)) w =
      (z * c (finiteRegisterEchoCNOTWord n a b w)) •
      registerFiniteBasis n (fun k => naturalRegisterRing (v k))
        (finiteRegisterEchoCNOTWord n a b (finiteRegisterEchoCNOTWord n a b w))
    rw [finiteRegisterEchoCNOTWord_involutive n a b hab w]


/-- The actual CZ endpoint preserves the full reduced spectator density
in the common interaction frame, in every statistics encoding. -/
theorem naturalFiniteEcho_CZSpectatorEndpoint (n : ℕ) (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ m ∈ centralRecurrenceLifts, Admitted (m + v.val) ↔ Admitted m)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts,
        m + v.val ≠ k + w.val)
    (v : Fin (n + 1) → Vertex) (hv : ∀ j, v j ∈ S)
    (hinj : Function.Injective v) (a b : Fin (n + 1)) (hab : a ≠ b)
    (J : ℝ) (hJ : 0 < J) :
    ∃ (P : FiniteRegisterEchoControlProgram n S v a b (Real.pi / (2 * J))) (z : ℂ),
      P.τ < Real.pi / (4 * J) ∧
      P.τ + (Real.pi / (2 * J) - P.τ) + P.τ + (Real.pi / (2 * J) - P.τ) =
        Real.pi / J ∧ ‖z‖ = 1 ∧
      (∀ c : (Fin (n + 1) → Bool) → ℂ,
        finiteRegisterEchoControlProgramEndpoint n S J (Real.pi / (2 * J)) v a b P
          (∑ w, c w • registerFiniteBasis n (fun k => naturalRegisterRing (v k)) w) =
        naturalFreeRegisterPropagator n S (12 + Real.pi / J)
          (∑ w, finiteRegisterEchoCZCoefficients n a b z c w •
            registerFiniteBasis n (fun k => naturalRegisterRing (v k)) w)) ∧
      (∀ fermionic : Bool, ∀ c : (Fin (n + 1) → Bool) → ℂ,
        finiteRegisterEchoControlProgramEndpoint n S J (Real.pi / (2 * J)) v a b P
          (registerFiniteExchange fermionic n
            (∑ w, c w • registerFiniteBasis n (fun k => naturalRegisterRing (v k)) w)) =
        naturalFreeRegisterPropagator n S (12 + Real.pi / J)
          (registerFiniteExchange fermionic n
            (∑ w, finiteRegisterEchoCZCoefficients n a b z c w •
              registerFiniteBasis n (fun k => naturalRegisterRing (v k)) w))) ∧
      (∀ c : (Fin (n + 1) → Bool) → ℂ,
        finiteRegisterEchoSpectatorDensity n a b
          (finiteRegisterEchoCZCoefficients n a b z c) =
        finiteRegisterEchoSpectatorDensity n a b c) := by
  obtain ⟨P,z,hτ,ht,hz,ho,he⟩ :=
    naturalFiniteEcho_CZEndpoint n S hp hd v hv hinj a b hab J hJ
  refine ⟨P,z,hτ,ht,hz,?_,?_,finiteRegisterEchoCZ_spectatorDensity n a b hab z hz⟩
  · intro c
    rw [finiteRegisterEchoCZCoefficients_vector, map_smul]
    exact ho c
  · intro fermionic c
    rw [finiteRegisterEchoCZCoefficients_vector, map_smul, map_smul]
    exact he fermionic c


/-- The actual CNOT endpoint preserves the full reduced spectator density
in the common interaction frame, in every statistics encoding. -/
theorem naturalFiniteEcho_CNOTSpectatorEndpoint (n : ℕ) (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ m ∈ centralRecurrenceLifts, Admitted (m + v.val) ↔ Admitted m)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts,
        m + v.val ≠ k + w.val)
    (v : Fin (n + 1) → Vertex) (hv : ∀ j, v j ∈ S)
    (hinj : Function.Injective v) (a b : Fin (n + 1)) (hab : a ≠ b)
    (J : ℝ) (hJ : 0 < J) :
    ∃ (P : FiniteRegisterEchoCNOTProgram n S v a b (Real.pi / (2 * J))) (z : ℂ),
      P.tail.τ < Real.pi / (4 * J) ∧
      P.tail.τ + (Real.pi / (2 * J) - P.tail.τ) + P.tail.τ + (Real.pi / (2 * J) - P.tail.τ) =
        Real.pi / J ∧ ‖z‖ = 1 ∧
      (∀ c : (Fin (n + 1) → Bool) → ℂ,
        finiteRegisterEchoCNOTProgramEndpoint n S J (Real.pi / (2 * J)) v a b P
          (∑ w, c w • registerFiniteBasis n (fun k => naturalRegisterRing (v k)) w) =
        naturalFreeRegisterPropagator n S (15 + Real.pi / J)
          (∑ w, finiteRegisterEchoCNOTCoefficients n a b z c w •
            registerFiniteBasis n (fun k => naturalRegisterRing (v k)) w)) ∧
      (∀ fermionic : Bool, ∀ c : (Fin (n + 1) → Bool) → ℂ,
        finiteRegisterEchoCNOTProgramEndpoint n S J (Real.pi / (2 * J)) v a b P
          (registerFiniteExchange fermionic n
            (∑ w, c w • registerFiniteBasis n (fun k => naturalRegisterRing (v k)) w)) =
        naturalFreeRegisterPropagator n S (15 + Real.pi / J)
          (registerFiniteExchange fermionic n
            (∑ w, finiteRegisterEchoCNOTCoefficients n a b z c w •
              registerFiniteBasis n (fun k => naturalRegisterRing (v k)) w))) ∧
      (∀ c : (Fin (n + 1) → Bool) → ℂ,
        finiteRegisterEchoSpectatorDensity n a b
          (finiteRegisterEchoCNOTCoefficients n a b z c) =
        finiteRegisterEchoSpectatorDensity n a b c) := by
  obtain ⟨P,z,hτ,ht,hz,ho,he⟩ :=
    naturalFiniteEcho_CNOTEndpoint n S hp hd v hv hinj a b hab J hJ
  refine ⟨P,z,hτ,ht,hz,?_,?_,finiteRegisterEchoCNOT_spectatorDensity n a b hab z hz⟩
  · intro c
    rw [finiteRegisterEchoCNOTCoefficients_vector n v a b hab, map_smul]
    exact ho c
  · intro fermionic c
    rw [finiteRegisterEchoCNOTCoefficients_vector n v a b hab, map_smul, map_smul]
    exact he fermionic c


/-! ## Unified B13 certificate: physical paths, logical endpoints and geometry -/

/-- The chronological path is certified on the full physical Hilbert
space; the encoded invariance, norm and occupation claims apply to
every input in the appropriate sector, not just a prepared word. -/
structure FiniteRegisterEchoPathCertificate (n : ℕ)
    (v : Fin (n + 1) → Vertex) (T : ℝ)
    (F : NaturalFiniteRegisterHilbert n → ℝ → NaturalFiniteRegisterHilbert n)
    (H : ℝ → NaturalFiniteRegisterHilbert n →L[ℂ] NaturalFiniteRegisterHilbert n)
    (switches : List ℝ) (E : NaturalFiniteRegisterHilbert n →L[ℂ] NaturalFiniteRegisterHilbert n) : Prop where
  initial : ∀ g, F g 0 = g
  final : ∀ g, F g T = E g
  continuous : ∀ g, Continuous (F g)
  schrodinger : ∀ g t, t ∉ switches →
    HasDerivAt (F g) ((-Complex.I) • H t (F g t)) t
  exchange : ∀ fermionic g t,
    F (registerFiniteExchange fermionic n g) t =
      registerFiniteExchange fermionic n (F g t)
  orderedMemNorm : ∀ g ∈ registerFinitePlane n (fun k => naturalRegisterRing (v k)),
    ∀ t, F g t ∈ registerFinitePlane n (fun k => naturalRegisterRing (v k)) ∧
      ‖F g t‖ = ‖g‖
  exchangeMemNorm : ∀ fermionic, ∀ g ∈ naturalFiniteExchangePlane fermionic n v,
    ∀ t, F g t ∈ naturalFiniteExchangePlane fermionic n v ∧ ‖F g t‖ = ‖g‖
  orderedOccupation : ∀ g ∈ registerFinitePlane n (fun k => naturalRegisterRing (v k)),
    ∀ t (x : RegisterNonemptyCoordinates Vertex n), F g t x ≠ 0 →
      ∀ j, ∃! k, naturalRegisterCell (v j) (registerCoordinates n x k)
  exchangeOccupation : ∀ fermionic, ∀ g ∈ naturalFiniteExchangePlane fermionic n v,
    ∀ t (x : RegisterNonemptyCoordinates Vertex n), F g t x ≠ 0 →
      ∀ j, ∃! k, naturalRegisterCell (v j) (registerCoordinates n x k)

/-- In the common free interaction frame the endpoint acts on all
coherent coefficients by the requested gate and a single global
phase. The full spectator partial trace is preserved. -/
structure FiniteRegisterEchoGateCertificate (n : ℕ) (S : Finset Vertex)
    (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1)) (T : ℝ)
    (E : NaturalFiniteRegisterHilbert n →L[ℂ] NaturalFiniteRegisterHilbert n)
    (d : ((Fin (n + 1) → Bool) → ℂ) → (Fin (n + 1) → Bool) → ℂ) : Prop where
  orderedEndpoint : ∀ c,
    E (∑ w, c w • registerFiniteBasis n (fun k => naturalRegisterRing (v k)) w) =
      naturalFreeRegisterPropagator n S T
        (∑ w, d c w • registerFiniteBasis n (fun k => naturalRegisterRing (v k)) w)
  exchangeEndpoint : ∀ fermionic c,
    E (registerFiniteExchange fermionic n
      (∑ w, c w • registerFiniteBasis n (fun k => naturalRegisterRing (v k)) w)) =
      naturalFreeRegisterPropagator n S T (registerFiniteExchange fermionic n
        (∑ w, d c w • registerFiniteBasis n (fun k => naturalRegisterRing (v k)) w))
  spectatorDensity : ∀ c,
    finiteRegisterEchoSpectatorDensity n a b (d c) =
      finiteRegisterEchoSpectatorDensity n a b c

theorem finiteRegisterEchoProgramPath_certificate (n : ℕ) (S : Finset Vertex)
    (J Q : ℝ) (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (P : FiniteRegisterEchoProgram n S v a b Q)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts,
        m + v.val ≠ k + w.val)
    (hS : ∀ j, v j ∈ S) (hinj : Function.Injective v)
    (hr : ∀ i, 4 < ‖position (v i)‖)
    (hv : ∀ i, ∀ m ∈ centralRecurrenceLifts,
      Admitted (m + (v i).val) ↔ Admitted m) :
    FiniteRegisterEchoPathCertificate n v (12 + 2 * Q)
      (finiteRegisterEchoProgramPath n S J Q v a b P)
      (finiteRegisterEchoProgramHamiltonian n S J Q v a b P)
      (finiteRegisterEchoProgramSwitches n S J Q v a b P)
      (finiteRegisterEchoProgramEndpoint n S J Q v a b P) := by
  exact ⟨finiteRegisterEchoProgramPath_initial n S J Q v a b P,
    finiteRegisterEchoProgramPath_final n S J Q v a b P,
    finiteRegisterEchoProgramPath_continuous n S J Q v a b P,
    finiteRegisterEchoProgramPath_deriv n S J Q v a b P,
    fun fermionic => finiteRegisterEchoProgramPath_exchange fermionic n S J Q v a b P,
    finiteRegisterEchoProgramPath_mem_norm n S J Q v a b P hr hv,
    fun fermionic => finiteRegisterEchoProgramPath_exchange_mem_norm fermionic n S J Q v a b P hr hv,
    finiteRegisterEchoProgramPath_occupation n S J Q v a b P hd hS hinj hr hv,
    fun fermionic => finiteRegisterEchoProgramPath_exchange_occupation fermionic n S J Q v a b P hd hS hinj hr hv⟩

/-- The gate certificate uses the concrete eight-block program,
with its bounded local controls and four nonnegative radial durations. -/
@[expose] def FiniteRegisterEchoZZCertified (n : ℕ) (S : Finset Vertex)
    (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1)) (J φ : ℝ) : Prop :=
  ∃ (P : FiniteRegisterEchoProgram n S v a b (Real.pi / (2 * J))) (z : ℂ),
    P.τ < Real.pi / (4 * J) ∧
    P.τ + ((Real.pi / (2 * J)) - P.τ) + P.τ +
      ((Real.pi / (2 * J)) - P.τ) = Real.pi / J ∧ ‖z‖ = 1 ∧
    FiniteRegisterEchoPathCertificate n v (12 + Real.pi / J)
      (finiteRegisterEchoProgramPath n S J (Real.pi / (2 * J)) v a b P)
      (finiteRegisterEchoProgramHamiltonian n S J (Real.pi / (2 * J)) v a b P)
      (finiteRegisterEchoProgramSwitches n S J (Real.pi / (2 * J)) v a b P)
      (finiteRegisterEchoProgramEndpoint n S J (Real.pi / (2 * J)) v a b P) ∧
    FiniteRegisterEchoGateCertificate n S v a b (12 + Real.pi / J)
      (finiteRegisterEchoProgramEndpoint n S J (Real.pi / (2 * J)) v a b P)
      (finiteRegisterEchoZZCoefficients n a b φ z)

theorem naturalFiniteEcho_ZZCertified (n : ℕ) (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ m ∈ centralRecurrenceLifts, Admitted (m + v.val) ↔ Admitted m)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts,
        m + v.val ≠ k + w.val)
    (v : Fin (n + 1) → Vertex) (hv : ∀ j, v j ∈ S)
    (hinj : Function.Injective v)
    (a b : Fin (n + 1)) (hab : a ≠ b) (J φ : ℝ) (hJ : 0 < J) :
    FiniteRegisterEchoZZCertified n S v a b J φ := by
  obtain ⟨P,z,hτ,ht,hz,ho,he,hs⟩ :=
    naturalFiniteEcho_programmableSpectatorEndpoint n S hp hd v hv hinj a b hab J φ hJ
  have hr (k : Fin (n + 1)) : 4 < ‖position (v k)‖ := (hp (v k) (hv k)).1
  have hrec (k : Fin (n + 1)) : ∀ m ∈ centralRecurrenceLifts,
      Admitted (m + (v k).val) ↔ Admitted m := (hp (v k) (hv k)).2
  have htime : 12 + 2 * (Real.pi / (2 * J)) = 12 + Real.pi / J := by
    field_simp
    <;> ring
  have hpath := finiteRegisterEchoProgramPath_certificate n S J (Real.pi / (2 * J)) v a b P hd hv hinj hr hrec
  rw [htime] at hpath
  exact ⟨P,z,hτ,ht,hz,hpath,⟨ho,he,hs⟩⟩

theorem finiteRegisterEchoControlProgramPath_certificate (n : ℕ) (S : Finset Vertex)
    (J Q : ℝ) (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (P : FiniteRegisterEchoControlProgram n S v a b Q)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts,
        m + v.val ≠ k + w.val)
    (hS : ∀ j, v j ∈ S) (hinj : Function.Injective v)
    (hr : ∀ i, 4 < ‖position (v i)‖)
    (hv : ∀ i, ∀ m ∈ centralRecurrenceLifts,
      Admitted (m + (v i).val) ↔ Admitted m) :
    FiniteRegisterEchoPathCertificate n v (12 + 2 * Q)
      (finiteRegisterEchoControlProgramPath n S J Q v a b P)
      (finiteRegisterEchoControlProgramHamiltonian n S J Q v a b P)
      (finiteRegisterEchoControlProgramSwitches n S J Q v a b P)
      (finiteRegisterEchoControlProgramEndpoint n S J Q v a b P) := by
  exact ⟨finiteRegisterEchoControlProgramPath_initial n S J Q v a b P,
    finiteRegisterEchoControlProgramPath_final n S J Q v a b P,
    finiteRegisterEchoControlProgramPath_continuous n S J Q v a b P,
    finiteRegisterEchoControlProgramPath_deriv n S J Q v a b P,
    fun fermionic => finiteRegisterEchoControlProgramPath_exchange fermionic n S J Q v a b P,
    finiteRegisterEchoControlProgramPath_mem_norm n S J Q v a b P hr hv,
    fun fermionic => finiteRegisterEchoControlProgramPath_exchange_mem_norm fermionic n S J Q v a b P hr hv,
    finiteRegisterEchoControlProgramPath_occupation n S J Q v a b P hd hS hinj hr hv,
    fun fermionic => finiteRegisterEchoControlProgramPath_exchange_occupation fermionic n S J Q v a b P hd hS hinj hr hv⟩

/-- The gate certificate uses the concrete eight-block program,
with its bounded local controls and four nonnegative radial durations. -/
@[expose] def FiniteRegisterEchoCZCertified (n : ℕ) (S : Finset Vertex)
    (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1)) (J : ℝ) : Prop :=
  ∃ (P : FiniteRegisterEchoControlProgram n S v a b (Real.pi / (2 * J))) (z : ℂ),
    P.τ < Real.pi / (4 * J) ∧
    P.τ + ((Real.pi / (2 * J)) - P.τ) + P.τ +
      ((Real.pi / (2 * J)) - P.τ) = Real.pi / J ∧ ‖z‖ = 1 ∧
    FiniteRegisterEchoPathCertificate n v (12 + Real.pi / J)
      (finiteRegisterEchoControlProgramPath n S J (Real.pi / (2 * J)) v a b P)
      (finiteRegisterEchoControlProgramHamiltonian n S J (Real.pi / (2 * J)) v a b P)
      (finiteRegisterEchoControlProgramSwitches n S J (Real.pi / (2 * J)) v a b P)
      (finiteRegisterEchoControlProgramEndpoint n S J (Real.pi / (2 * J)) v a b P) ∧
    FiniteRegisterEchoGateCertificate n S v a b (12 + Real.pi / J)
      (finiteRegisterEchoControlProgramEndpoint n S J (Real.pi / (2 * J)) v a b P)
      (finiteRegisterEchoCZCoefficients n a b z)

theorem naturalFiniteEcho_CZCertified (n : ℕ) (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ m ∈ centralRecurrenceLifts, Admitted (m + v.val) ↔ Admitted m)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts,
        m + v.val ≠ k + w.val)
    (v : Fin (n + 1) → Vertex) (hv : ∀ j, v j ∈ S)
    (hinj : Function.Injective v)
    (a b : Fin (n + 1)) (hab : a ≠ b) (J : ℝ) (hJ : 0 < J) :
    FiniteRegisterEchoCZCertified n S v a b J := by
  obtain ⟨P,z,hτ,ht,hz,ho,he,hs⟩ :=
    naturalFiniteEcho_CZSpectatorEndpoint n S hp hd v hv hinj a b hab J hJ
  have hr (k : Fin (n + 1)) : 4 < ‖position (v k)‖ := (hp (v k) (hv k)).1
  have hrec (k : Fin (n + 1)) : ∀ m ∈ centralRecurrenceLifts,
      Admitted (m + (v k).val) ↔ Admitted m := (hp (v k) (hv k)).2
  have htime : 12 + 2 * (Real.pi / (2 * J)) = 12 + Real.pi / J := by
    field_simp
    <;> ring
  have hpath := finiteRegisterEchoControlProgramPath_certificate n S J (Real.pi / (2 * J)) v a b P hd hv hinj hr hrec
  rw [htime] at hpath
  exact ⟨P,z,hτ,ht,hz,hpath,⟨ho,he,hs⟩⟩

theorem finiteRegisterEchoCNOTProgramPath_certificate (n : ℕ) (S : Finset Vertex)
    (J Q : ℝ) (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1))
    (P : FiniteRegisterEchoCNOTProgram n S v a b Q)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts,
        m + v.val ≠ k + w.val)
    (hS : ∀ j, v j ∈ S) (hinj : Function.Injective v)
    (hr : ∀ i, 4 < ‖position (v i)‖)
    (hv : ∀ i, ∀ m ∈ centralRecurrenceLifts,
      Admitted (m + (v i).val) ↔ Admitted m) :
    FiniteRegisterEchoPathCertificate n v (15 + 2 * Q)
      (finiteRegisterEchoCNOTProgramPath n S J Q v a b P)
      (finiteRegisterEchoCNOTProgramHamiltonian n S J Q v a b P)
      (finiteRegisterEchoCNOTProgramSwitches n S J Q v a b P)
      (finiteRegisterEchoCNOTProgramEndpoint n S J Q v a b P) := by
  exact ⟨finiteRegisterEchoCNOTProgramPath_initial n S J Q v a b P,
    finiteRegisterEchoCNOTProgramPath_final n S J Q v a b P,
    finiteRegisterEchoCNOTProgramPath_continuous n S J Q v a b P,
    finiteRegisterEchoCNOTProgramPath_deriv n S J Q v a b P,
    fun fermionic => finiteRegisterEchoCNOTProgramPath_exchange fermionic n S J Q v a b P,
    finiteRegisterEchoCNOTProgramPath_mem_norm n S J Q v a b P hr hv,
    fun fermionic => finiteRegisterEchoCNOTProgramPath_exchange_mem_norm fermionic n S J Q v a b P hr hv,
    finiteRegisterEchoCNOTProgramPath_occupation n S J Q v a b P hd hS hinj hr hv,
    fun fermionic => finiteRegisterEchoCNOTProgramPath_exchange_occupation fermionic n S J Q v a b P hd hS hinj hr hv⟩

/-- The gate certificate uses the concrete nine-block program,
with its bounded local controls and four nonnegative radial durations. -/
@[expose] def FiniteRegisterEchoCNOTCertified (n : ℕ) (S : Finset Vertex)
    (v : Fin (n + 1) → Vertex) (a b : Fin (n + 1)) (J : ℝ) : Prop :=
  ∃ (P : FiniteRegisterEchoCNOTProgram n S v a b (Real.pi / (2 * J))) (z : ℂ),
    P.tail.τ < Real.pi / (4 * J) ∧
    P.tail.τ + ((Real.pi / (2 * J)) - P.tail.τ) + P.tail.τ +
      ((Real.pi / (2 * J)) - P.tail.τ) = Real.pi / J ∧ ‖z‖ = 1 ∧
    FiniteRegisterEchoPathCertificate n v (15 + Real.pi / J)
      (finiteRegisterEchoCNOTProgramPath n S J (Real.pi / (2 * J)) v a b P)
      (finiteRegisterEchoCNOTProgramHamiltonian n S J (Real.pi / (2 * J)) v a b P)
      (finiteRegisterEchoCNOTProgramSwitches n S J (Real.pi / (2 * J)) v a b P)
      (finiteRegisterEchoCNOTProgramEndpoint n S J (Real.pi / (2 * J)) v a b P) ∧
    FiniteRegisterEchoGateCertificate n S v a b (15 + Real.pi / J)
      (finiteRegisterEchoCNOTProgramEndpoint n S J (Real.pi / (2 * J)) v a b P)
      (finiteRegisterEchoCNOTCoefficients n a b z)

theorem naturalFiniteEcho_CNOTCertified (n : ℕ) (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ m ∈ centralRecurrenceLifts, Admitted (m + v.val) ↔ Admitted m)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts,
        m + v.val ≠ k + w.val)
    (v : Fin (n + 1) → Vertex) (hv : ∀ j, v j ∈ S)
    (hinj : Function.Injective v)
    (a b : Fin (n + 1)) (hab : a ≠ b) (J : ℝ) (hJ : 0 < J) :
    FiniteRegisterEchoCNOTCertified n S v a b J := by
  obtain ⟨P,z,hτ,ht,hz,ho,he,hs⟩ :=
    naturalFiniteEcho_CNOTSpectatorEndpoint n S hp hd v hv hinj a b hab J hJ
  have hr (k : Fin (n + 1)) : 4 < ‖position (v k)‖ := (hp (v k) (hv k)).1
  have hrec (k : Fin (n + 1)) : ∀ m ∈ centralRecurrenceLifts,
      Admitted (m + (v k).val) ↔ Admitted m := (hp (v k) (hv k)).2
  have htime : 15 + 2 * (Real.pi / (2 * J)) = 15 + Real.pi / J := by
    field_simp
    <;> ring
  have hpath := finiteRegisterEchoCNOTProgramPath_certificate n S J (Real.pi / (2 * J)) v a b P hd hv hinj hr hrec
  rw [htime] at hpath
  exact ⟨P,z,hτ,ht,hz,hpath,⟨ho,he,hs⟩⟩

/-- All four gates on the same certified register and the same radial
strength. The range is the fixed function of the occupied geometry,
not of the gate, selected pair, angle, input or statistics. -/
@[expose] def FiniteRegisterEchoAllToAll (n : ℕ) (S : Finset Vertex)
    (v : Fin (n + 1) → Vertex) : Prop :=
  ∀ a b : Fin (n + 1), a ≠ b → ∀ J : ℝ, 0 < J →
    (∀ φ : ℝ, FiniteRegisterEchoZZCertified n S v a b J φ) ∧
    FiniteRegisterEchoCZCertified n S v a b J ∧
    FiniteRegisterEchoCNOTCertified n S v a b J ∧
    FiniteRegisterEchoCNOTCertified n S v b a J

/-- B13 on every certified finite occupied family. The gate selection
is after the geometric family, and all input quantifiers are after
the concrete schedule and global scalar. -/
theorem naturalFiniteEcho_allToAll (n : ℕ) (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ m ∈ centralRecurrenceLifts, Admitted (m + v.val) ↔ Admitted m)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts,
        m + v.val ≠ k + w.val)
    (v : Fin (n + 1) → Vertex) (hv : ∀ j, v j ∈ S)
    (hinj : Function.Injective v) :
    FiniteRegisterEchoAllToAll n S v := by
  intro a b hab J hJ
  exact ⟨fun φ => naturalFiniteEcho_ZZCertified n S hp hd v hv hinj a b hab J φ hJ,
    naturalFiniteEcho_CZCertified n S hp hd v hv hinj a b hab J hJ,
    naturalFiniteEcho_CNOTCertified n S hp hd v hv hinj a b hab J hJ,
    naturalFiniteEcho_CNOTCertified n S hp hd v hv hinj b a (Ne.symm hab) J hJ⟩

/-- Arbitrarily large registers on the actual infinite Ammann–Beenker
graph, with arbitrary remoteness and separation. Taking n ≥ 1 gives
all sizes at least two; the n = 0 pair assertion is vacuous. -/
theorem naturalFiniteEcho_arbitrarilyLarge_allToAll (n : ℕ) (R D : ℝ) (hD : 0 ≤ D) :
    ∃ (S : Finset Vertex) (v : Fin (n + 1) → Vertex),
      S.card = n + 1 ∧ Function.Injective v ∧ (∀ j, v j ∈ S) ∧
      (∀ w ∈ S, R < ‖position w‖ ∧ 4 < ‖position w‖ ∧
        ∀ m ∈ centralRecurrenceLifts, Admitted (m + w.val) ↔ Admitted m) ∧
      (∀ w ∈ S, ∀ u ∈ S, w ≠ u →
        D < dist (position w) (position u) ∧
        ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts, m + w.val ≠ k + u.val) ∧
      Module.finrank ℂ (registerFinitePlane n (fun j => naturalRegisterRing (v j))) = 2 ^ (n + 1) ∧
      (∀ fermionic : Bool,
        Module.finrank ℂ (naturalFiniteExchangePlane fermionic n v) = 2 ^ (n + 1)) ∧
      FiniteRegisterEchoAllToAll n S v := by
  obtain ⟨S,v,hc,hinj,hv,hp,hd⟩ := naturalFiniteRegister_certified_exists n R D hD
  have hp' : ∀ w ∈ S, 4 < ‖position w‖ ∧
      ∀ m ∈ centralRecurrenceLifts, Admitted (m + w.val) ↔ Admitted m :=
    fun w hw => (hp w hw).2
  have hd' : ∀ w ∈ S, ∀ u ∈ S, w ≠ u →
      ∀ m ∈ centralRecurrenceLifts, ∀ k ∈ centralRecurrenceLifts, m + w.val ≠ k + u.val :=
    fun w hw u hu hne => (hd w hw u hu hne).2
  exact ⟨S,v,hc,hinj,hv,hp,hd,
    naturalFiniteRegisterPlane_dimension n v (fun j => (hp' _ (hv j)).2),
    fun fermionic => naturalFiniteExchangePlane_dimension fermionic n S
      (fun w hw => (hp' w hw).2) hd' v hv hinj,
    naturalFiniteEcho_allToAll n S hp' hd' v hv hinj⟩


/-! ## Full-space radial resource bound -/

/-- The diagonal terms vanish exactly. Each of the remaining n
terms in a row has absolute value at most |J|. -/
theorem finiteRegisterRadialRow_abs_bound (n : ℕ) (J R : ℝ)
    (x : Fin (n + 1) → Vertex) (i : Fin (n + 1)) :
    (∑ j, |parallelRadialTerm J R x i j|) ≤ (n : ℝ) * |J| := by
  classical
  have hz : |parallelRadialTerm J R x i i| = 0 := by
    simp [parallelRadialTerm]
  have he := Finset.sum_erase_add (s := Finset.univ)
    (f := fun j : Fin (n + 1) => |parallelRadialTerm J R x i j|)
    (Finset.mem_univ i)
  rw [hz,add_zero] at he
  rw [← he]
  calc
    _ ≤ ∑ j ∈ (Finset.univ : Finset (Fin (n + 1))).erase i, |J| :=
      Finset.sum_le_sum (fun j _ => parallelRadialTerm_bound J R x i j)
    _ = (n : ℝ) * |J| := by
      simp [Finset.card_erase_of_mem (Finset.mem_univ i), nsmul_eq_mul]

/-- Every physical configuration, including those outside the
encoding, has interaction weight bounded by |J| N(N-1)/2.
Here N = n+1; no geometry or sign hypothesis is needed. -/
theorem finiteRegisterRadialWeight_pairCount_bound (n : ℕ) (J R : ℝ)
    (x : Fin (n + 1) → Vertex) :
    |parallelRadialWeight J R x| ≤ ((n : ℝ) + 1) * (n : ℝ) * |J| / 2 := by
  classical
  have h : |∑ i, ∑ j, parallelRadialTerm J R x i j| ≤
      ((n : ℝ) + 1) * (n : ℝ) * |J| := by
    calc
      _ ≤ ∑ i, |∑ j, parallelRadialTerm J R x i j| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin (n + 1), (n : ℝ) * |J| := by
        apply Finset.sum_le_sum
        intro i _
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          (finiteRegisterRadialRow_abs_bound n J R x i)
      _ = _ := by
        simp [nsmul_eq_mul]
        <;> ring
  unfold parallelRadialWeight
  rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  linarith

/-- The sharper pair-count estimate holds for the actual bounded
operator on the entire many-particle Hilbert space, not only its
logical restriction. Changing the auxiliary diagonal bound does
not change the operator. -/
theorem finiteRegisterRadialInteraction_pairCount_bound (n : ℕ) (J R : ℝ) :
    ‖parallelRegisterInteraction n J R‖ ≤ ((n : ℝ) + 1) * (n : ℝ) * |J| / 2 := by
  let M : ℝ := ((n : ℝ) + 1) * (n : ℝ) * |J| / 2
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have ha (x : RegisterNonemptyCoordinates Vertex n) : |parallelRegisterWeight n J R x| ≤ M :=
    finiteRegisterRadialWeight_pairCount_bound n J R (registerCoordinates n x)
  have he : parallelRegisterInteraction n J R =
      registerDiagonal (parallelRegisterWeight n J R) M hM ha := by
    apply ContinuousLinearMap.ext
    intro f
    apply lp.ext
    funext x
    rw [parallelRegisterInteraction_apply,registerDiagonal_apply]
  rw [he]
  exact registerDiagonal_bound _ _ _ _


end
end SpectralGeometry.AmmannBeenker
