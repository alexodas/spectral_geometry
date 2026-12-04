module

public import SpectralGeometry.AmmannBeenkerTensorRegisterComplexification
public import SpectralGeometry.AmmannBeenkerNaturalRingProjection
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Analysis.InnerProductSpace.Orthonormal

public section

/-!
# Four-dimensional computational plane of two natural cells

The basis uses the previously verified normalized ring modes, embedded
into the full complex square-summable pair space. The action is that of
the actual controlled pair Hamiltonian, not an independently postulated
four-by-four matrix. Identical-particle encoding and dynamics are separate.
-/

namespace SpectralGeometry.AmmannBeenker

noncomputable section

open scoped Classical

theorem registerProduct_slice {α β : Type*} (a : RegisterL2 α)
    (b : RegisterL2 β) (x : α) :
    registerSlice (registerProduct a b) x = a x • b := by
  unfold registerProduct
  exact registerSlice_assemble _ _ _

theorem registerProduct_inner {α β : Type*} (a c : RegisterL2 α)
    (b d : RegisterL2 β) :
    inner ℂ (registerProduct a b) (registerProduct c d) =
      inner ℂ a c * inner ℂ b d := by
  rw [registerSlice_inner]
  simp only [registerProduct_slice]
  calc
    _ = ∑' x, inner ℂ (a x) (c x) * inner ℂ b d := by
      apply tsum_congr
      intro x
      rw [inner_smul_left, inner_smul_right, RCLike.inner_apply]
      ring
    _ = _ := by
      rw [(lp.summable_inner (𝕜 := ℂ) a c).tsum_mul_right, lp.inner_eq_tsum a c]

theorem registerProduct_add_left {α β : Type*} (a c : RegisterL2 α)
    (b : RegisterL2 β) :
    registerProduct (a + c) b = registerProduct a b + registerProduct c b := by
  apply lp.ext
  funext p
  rcases p with ⟨x,y⟩
  simp only [registerProduct_apply, lp.coeFn_add, Pi.add_apply, add_mul]

theorem registerProduct_add_right {α β : Type*} (a : RegisterL2 α)
    (b d : RegisterL2 β) :
    registerProduct a (b + d) = registerProduct a b + registerProduct a d := by
  apply lp.ext
  funext p
  rcases p with ⟨x,y⟩
  simp only [registerProduct_apply, lp.coeFn_add, Pi.add_apply, mul_add]

theorem registerProduct_smul_left {α β : Type*} (z : ℂ) (a : RegisterL2 α)
    (b : RegisterL2 β) :
    registerProduct (z • a) b = z • registerProduct a b := by
  apply lp.ext
  funext p
  rcases p with ⟨x,y⟩
  simp only [registerProduct_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]

theorem registerProduct_smul_right {α β : Type*} (z : ℂ) (a : RegisterL2 α)
    (b : RegisterL2 β) :
    registerProduct a (z • b) = z • registerProduct a b := by
  apply lp.ext
  funext p
  rcases p with ⟨x,y⟩
  simp only [registerProduct_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- The embedding of real amplitudes with zero imaginary part. -/
@[expose] def registerRealEmbed {α : Type*} (r : TileHilbert α) : RegisterL2 α :=
  registerJoin r 0

theorem registerRealEmbed_inner {α : Type*} (r s : TileHilbert α) :
    inner ℂ (registerRealEmbed r) (registerRealEmbed s) = (inner ℝ r s : ℂ) := by
  unfold registerRealEmbed
  apply Complex.ext
  · rw [registerJoin_inner_re]
    simp
  · rw [registerJoin_inner_im]
    simp

theorem registerRealEmbed_combination {α : Type*} (a b : ℝ)
    (r s : TileHilbert α) :
    registerRealEmbed (a • r + b • s) =
      (a : ℂ) • registerRealEmbed r + (b : ℂ) • registerRealEmbed s := by
  change registerJoin (a • r + b • s) 0 =
    (a : ℂ) • registerJoin r 0 + (b : ℂ) • registerJoin s 0
  rw [← registerJoin_re_im ((a : ℂ) • registerJoin r 0 + (b : ℂ) • registerJoin s 0)]
  simp only [registerRe_add, registerIm_add, registerRe_smul, registerIm_smul,
    Complex.ofReal_re, Complex.ofReal_im, registerRe_join, registerIm_join,
    zero_smul, smul_zero, sub_zero, add_zero, zero_add]

theorem registerComplexify_embed {α : Type*}
    (h : TileHilbert α →L[ℝ] TileHilbert α) (r : TileHilbert α) :
    registerComplexify h (registerRealEmbed r) = registerRealEmbed (h r) := by
  unfold registerRealEmbed
  rw [registerComplexify_join, map_zero]

@[expose] def naturalRegisterRingReal (v : Vertex) : Bool → TileHilbert Vertex
  | false => naturalExchangeUnitA v
  | true => naturalRemoteUnitB v

@[expose] def naturalRegisterRing (v : Vertex) (b : Bool) : RegisterL2 Vertex :=
  registerRealEmbed (naturalRegisterRingReal v b)

theorem naturalRegisterRing_orthonormal (v : Vertex)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n) :
    Orthonormal ℂ (naturalRegisterRing v) := by
  rw [orthonormal_iff_ite]
  obtain ⟨ha,hb,hab⟩ := naturalRemoteUnitAB_orthonormal v hrec
  have hba : inner ℝ (naturalRemoteUnitB v) (naturalExchangeUnitA v) = 0 := by
    rw [real_inner_comm, hab]
  have haa : inner ℝ (naturalExchangeUnitA v) (naturalExchangeUnitA v) = 1 := by
    rw [real_inner_self_eq_norm_sq, ha]
    norm_num
  have hbb : inner ℝ (naturalRemoteUnitB v) (naturalRemoteUnitB v) = 1 := by
    rw [real_inner_self_eq_norm_sq, hb]
    norm_num
  intro i j
  cases i <;> cases j
  · change inner ℂ (registerRealEmbed (naturalExchangeUnitA v))
      (registerRealEmbed (naturalExchangeUnitA v)) = 1
    rw [registerRealEmbed_inner, haa]
    norm_num
  · change inner ℂ (registerRealEmbed (naturalExchangeUnitA v))
      (registerRealEmbed (naturalRemoteUnitB v)) = 0
    rw [registerRealEmbed_inner, hab]
    norm_num
  · change inner ℂ (registerRealEmbed (naturalRemoteUnitB v))
      (registerRealEmbed (naturalExchangeUnitA v)) = 0
    rw [registerRealEmbed_inner, hba]
    norm_num
  · change inner ℂ (registerRealEmbed (naturalRemoteUnitB v))
      (registerRealEmbed (naturalRemoteUnitB v)) = 1
    rw [registerRealEmbed_inner, hbb]
    norm_num

/-- Every local ring mode stays in the same two-dimensional plane under the
common controlled real Hamiltonian. This uses exactly its existing pair action. -/
theorem naturalRegisterRingReal_action (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
        n + v.val ≠ m + w.val)
    (δ η : Vertex → ℝ) (v : Vertex) (hv : v ∈ S) (k : Bool) :
    ∃ a b : ℝ, naturalFamilyHamiltonian S δ η (naturalRegisterRingReal v k) =
      a • naturalRegisterRingReal v false + b • naturalRegisterRingReal v true := by
  let c : ℝ := 1 / Real.sqrt 8
  let A := canonicalPlateauHeight + 3 / 16 + δ v + η v
  let B := canonicalPlateauHeight + 1 / 4 + η v
  have hA := naturalFamilyHamiltonian_pair_action S hp hd δ η v hv (1 : ℝ) 0
  have hB := naturalFamilyHamiltonian_pair_action S hp hd δ η v hv (0 : ℝ) 1
  have ha : naturalFamilyHamiltonian S δ η (translatedCompactA v.val) =
      A • translatedCompactA v.val + (-η v) • translatedCompactB v.val := by
    simpa [A] using hA
  have hb : naturalFamilyHamiltonian S δ η (translatedCompactB v.val) =
      (-η v) • translatedCompactA v.val + B • translatedCompactB v.val := by
    simpa [B] using hB
  cases k
  · refine ⟨A, -η v, ?_⟩
    change naturalFamilyHamiltonian S δ η (c • translatedCompactA v.val) =
      A • (c • translatedCompactA v.val) + (-η v) • (c • translatedCompactB v.val)
    rw [map_smul, ha]
    module
  · refine ⟨-η v, B, ?_⟩
    change naturalFamilyHamiltonian S δ η (c • translatedCompactB v.val) =
      (-η v) • (c • translatedCompactA v.val) + B • (c • translatedCompactB v.val)
    rw [map_smul, hb]
    module

theorem naturalRegisterRing_action (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
        n + v.val ≠ m + w.val)
    (δ η : Vertex → ℝ) (v : Vertex) (hv : v ∈ S) (k : Bool) :
    ∃ a b : ℂ, naturalComplexFamilyHamiltonian S δ η (naturalRegisterRing v k) =
      a • naturalRegisterRing v false + b • naturalRegisterRing v true := by
  obtain ⟨a,b,h⟩ := naturalRegisterRingReal_action S hp hd δ η v hv k
  refine ⟨(a : ℂ), (b : ℂ), ?_⟩
  unfold naturalComplexFamilyHamiltonian naturalRegisterRing
  rw [registerComplexify_embed, h, registerRealEmbed_combination]

/-- Four actual full-space product waves. -/
@[expose] def naturalPairBasis (v w : Vertex) (p : Bool × Bool) :
    AmmannBeenkerTwoParticleHilbert :=
  registerProduct (naturalRegisterRing v p.1) (naturalRegisterRing w p.2)

@[expose] def naturalPairPlane (v w : Vertex) :
    Submodule ℂ AmmannBeenkerTwoParticleHilbert :=
  Submodule.span ℂ (Set.range (naturalPairBasis v w))

theorem naturalPairBasis_orthonormal (v w : Vertex)
    (hv : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (hw : ∀ n ∈ centralRecurrenceLifts, Admitted (n + w.val) ↔ Admitted n) :
    Orthonormal ℂ (naturalPairBasis v w) := by
  have h1 := orthonormal_iff_ite.mp (naturalRegisterRing_orthonormal v hv)
  have h2 := orthonormal_iff_ite.mp (naturalRegisterRing_orthonormal w hw)
  rw [orthonormal_iff_ite]
  rintro ⟨i,j⟩ ⟨k,l⟩
  simp only [naturalPairBasis, registerProduct_inner, h1, h2, Prod.mk.injEq]
  by_cases hik : i = k <;> by_cases hjl : j = l <;> simp [hik,hjl]

theorem naturalPairPlane_dimension (v w : Vertex)
    (hv : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (hw : ∀ n ∈ centralRecurrenceLifts, Admitted (n + w.val) ↔ Admitted n) :
    Module.finrank ℂ (naturalPairPlane v w) = 4 := by
  unfold naturalPairPlane
  rw [finrank_span_eq_card (naturalPairBasis_orthonormal v w hv hw).linearIndependent]
  decide

theorem naturalPairBasis_mem (v w : Vertex) (p : Bool × Bool) :
    naturalPairBasis v w p ∈ naturalPairPlane v w :=
  Submodule.subset_span ⟨p,rfl⟩

/-- The actual pair Hamiltonian preserves the entire four-dimensional span,
including superpositions that are not product vectors. -/
theorem naturalPairPlane_invariant (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
        n + v.val ≠ m + w.val)
    (δ η : Vertex → ℝ) (v w : Vertex) (hv : v ∈ S) (hw : w ∈ S)
    (f : AmmannBeenkerTwoParticleHilbert) (hf : f ∈ naturalPairPlane v w) :
    naturalPairHamiltonian S δ η f ∈ naturalPairPlane v w := by
  have hle : naturalPairPlane v w ≤
      (naturalPairPlane v w).comap (naturalPairHamiltonian S δ η).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,j⟩,rfl⟩
    change naturalPairHamiltonian S δ η (naturalPairBasis v w (i,j)) ∈ naturalPairPlane v w
    obtain ⟨a,b,ha⟩ := naturalRegisterRing_action S hp hd δ η v hv i
    obtain ⟨c,d,hc⟩ := naturalRegisterRing_action S hp hd δ η w hw j
    unfold naturalPairHamiltonian naturalPairBasis
    rw [registerPairHamiltonian_product, ha, hc, registerProduct_add_left,
      registerProduct_add_right, registerProduct_smul_left, registerProduct_smul_left,
      registerProduct_smul_right, registerProduct_smul_right]
    change (a • naturalPairBasis v w (false,j) + b • naturalPairBasis v w (true,j)) +
      (c • naturalPairBasis v w (i,false) + d • naturalPairBasis v w (i,true)) ∈ naturalPairPlane v w
    exact (naturalPairPlane v w).add_mem
      ((naturalPairPlane v w).add_mem
        ((naturalPairPlane v w).smul_mem a (naturalPairBasis_mem v w (false,j)))
        ((naturalPairPlane v w).smul_mem b (naturalPairBasis_mem v w (true,j))))
      ((naturalPairPlane v w).add_mem
        ((naturalPairPlane v w).smul_mem c (naturalPairBasis_mem v w (i,false)))
        ((naturalPairPlane v w).smul_mem d (naturalPairBasis_mem v w (i,true))))
  exact hle hf

end
end SpectralGeometry.AmmannBeenker
