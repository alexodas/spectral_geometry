module

public import SpectralGeometry.AmmannBeenkerTensorRegisterPairPlane
public import Mathlib.Analysis.InnerProductSpace.Orthogonal

public section

/-!
# Identical-particle encoding of two disjoint natural cells

The exchange map is defined on the full pair Hilbert space, but is
isometric on the ordered computational plane because that plane and
its exchanged copy have disjoint configuration supports. Both exchange
signs have the same four-dimensional logical space.
-/

namespace SpectralGeometry.AmmannBeenker

noncomputable section

open scoped Classical

/-- Translated central patch containing the support of both local ring modes. -/
@[expose] def naturalRegisterCell (v x : Vertex) : Prop :=
  ∃ q ∈ centralPatch, x.val = q.val + v.val

set_option maxRecDepth 4096 in
theorem naturalRegisterCell_disjoint (v w x : Vertex)
    (hd : ∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
      n + v.val ≠ m + w.val) :
    ¬ (naturalRegisterCell v x ∧ naturalRegisterCell w x) := by
  rintro ⟨⟨q,hq,eq⟩,⟨r,hr,er⟩⟩
  have hq' : q.val ∈ centralRecurrenceLifts :=
    centralPatch_val_mem_recurrence q hq
  have hr' : r.val ∈ centralRecurrenceLifts :=
    centralPatch_val_mem_recurrence r hr
  have he : q.val + v.val = r.val + w.val := eq.symm.trans er
  exact hd q.val hq' r.val hr' he

theorem naturalRegisterRing_zero_outside (v x : Vertex) (b : Bool)
    (hx : ¬ naturalRegisterCell v x) : naturalRegisterRing v b x = 0 := by
  have hn : ∀ q ∈ centralPatch, x.val ≠ q.val + v.val :=
    fun q hq he => hx ⟨q,hq,he⟩
  have ha : translatedCompactA v.val x = 0 :=
    translateFiniteState_apply_zero centralPatch v.val compactA x hn
  have hb : translatedCompactB v.val x = 0 :=
    translateFiniteState_apply_zero centralPatch v.val compactB x hn
  cases b <;>
    apply Complex.ext <;>
    simp [naturalRegisterRing, registerRealEmbed, registerJoin_apply,
      naturalRegisterRingReal, naturalExchangeUnitA, naturalRemoteUnitB,
      lp.coeFn_smul, Pi.smul_apply, ha, hb]

/-- Every ordered encoded wave is supported on the ordered product of the two cells. -/
theorem naturalPairPlane_zero_outside (v w : Vertex)
    (f : AmmannBeenkerTwoParticleHilbert) (hf : f ∈ naturalPairPlane v w)
    (x y : Vertex) (hxy : ¬ (naturalRegisterCell v x ∧ naturalRegisterCell w y)) :
    f (x,y) = 0 := by
  change f ∈ Submodule.span ℂ (Set.range (naturalPairBasis v w)) at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨⟨i,j⟩,rfl⟩ := hf
    rw [naturalPairBasis, registerProduct_apply]
    by_cases hx : naturalRegisterCell v x
    · have hy : ¬ naturalRegisterCell w y := fun hy => hxy ⟨hx,hy⟩
      rw [naturalRegisterRing_zero_outside w y j hy, mul_zero]
    · rw [naturalRegisterRing_zero_outside v x i hx, zero_mul]
  | zero => simp
  | add a b ha hb ia ib =>
    simp [lp.coeFn_add, Pi.add_apply, ia, ib]
  | smul c a ha ia =>
    simp [lp.coeFn_smul, Pi.smul_apply, ia]

theorem naturalPairPlane_cross_swap (v w : Vertex)
    (hd : ∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
      n + v.val ≠ m + w.val)
    (f g : AmmannBeenkerTwoParticleHilbert)
    (hf : f ∈ naturalPairPlane v w) (hg : g ∈ naturalPairPlane v w) :
    inner ℂ f (registerSwap g) = 0 := by
  rw [lp.inner_eq_tsum]
  calc
    _ = (∑' _p : Vertex × Vertex, (0 : ℂ)) := by
      apply tsum_congr
      rintro ⟨x,y⟩
      by_cases hxy : naturalRegisterCell v x ∧ naturalRegisterCell w y
      · have hyx : ¬ (naturalRegisterCell v y ∧ naturalRegisterCell w x) := by
          intro h
          exact naturalRegisterCell_disjoint v w x hd ⟨hxy.1,h.2⟩
        rw [registerSwap_apply, naturalPairPlane_zero_outside v w g hg y x hyx,
          inner_zero_right]
      · rw [naturalPairPlane_zero_outside v w f hf x y hxy, inner_zero_left]
    _ = 0 := tsum_zero

@[expose] def registerExchangeScale : ℝ := 1 / Real.sqrt 2

theorem registerExchangeScale_sq : registerExchangeScale ^ 2 = 1 / 2 := by
  have h : Real.sqrt (2 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  unfold registerExchangeScale
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- The two signs are bosonic (false) and fermionic (true). The scale is
fixed independently of the input. -/
@[expose] def registerExchangeLinear (fermionic : Bool) :
    AmmannBeenkerTwoParticleHilbert →ₗ[ℂ] AmmannBeenkerTwoParticleHilbert :=
  (registerExchangeScale : ℂ) •
    (if fermionic then LinearMap.id - registerSwapLinear
      else LinearMap.id + registerSwapLinear)

theorem registerExchangeLinear_apply (fermionic : Bool)
    (f : AmmannBeenkerTwoParticleHilbert) :
    registerExchangeLinear fermionic f =
      (registerExchangeScale : ℂ) •
        (if fermionic then f - registerSwap f else f + registerSwap f) := by
  cases fermionic <;> rfl

theorem registerExchangeLinear_eigen (fermionic : Bool)
    (f : AmmannBeenkerTwoParticleHilbert) :
    registerSwap (registerExchangeLinear fermionic f) =
      if fermionic then -(registerExchangeLinear fermionic f)
      else registerExchangeLinear fermionic f := by
  cases fermionic
  · simp only [registerExchangeLinear_apply, Bool.false_eq_true, ite_false]
    change registerSwapCLM ((registerExchangeScale : ℂ) • (f + registerSwap f)) = _
    rw [map_smul, map_add, registerSwapCLM_apply, registerSwapCLM_apply, registerSwap_swap, add_comm]
  · simp only [registerExchangeLinear_apply, ite_true]
    change registerSwapCLM ((registerExchangeScale : ℂ) • (f - registerSwap f)) = _
    rw [map_smul, map_sub, registerSwapCLM_apply, registerSwapCLM_apply, registerSwap_swap,
      ← smul_neg, neg_sub]

/-- Isometric on the ordered computational plane, not on arbitrary pair waves. -/
theorem naturalExchange_inner (fermionic : Bool) (v w : Vertex)
    (hd : ∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
      n + v.val ≠ m + w.val)
    (f g : AmmannBeenkerTwoParticleHilbert)
    (hf : f ∈ naturalPairPlane v w) (hg : g ∈ naturalPairPlane v w) :
    inner ℂ (registerExchangeLinear fermionic f) (registerExchangeLinear fermionic g) =
      inner ℂ f g := by
  have hfg := naturalPairPlane_cross_swap v w hd f g hf hg
  have hgf : inner ℂ (registerSwap f) g = 0 := by
    calc
      _ = inner ℂ (registerSwap (registerSwap f)) (registerSwap g) :=
        (registerSwap_inner _ _).symm
      _ = 0 := by rw [registerSwap_swap, hfg]
  have hc : (registerExchangeScale : ℂ) * (registerExchangeScale : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← pow_two, registerExchangeScale_sq]
    norm_num
  cases fermionic
  · simp only [registerExchangeLinear_apply, Bool.false_eq_true, ite_false,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      inner_add_left, inner_add_right, hfg, hgf, registerSwap_inner, add_zero, zero_add]
    calc
      _ = ((registerExchangeScale : ℂ) * (registerExchangeScale : ℂ)) *
          (2 * inner ℂ f g) := by ring
      _ = _ := by rw [hc]; ring
  · simp only [registerExchangeLinear_apply, ite_true,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      inner_sub_left, inner_sub_right, hfg, hgf, registerSwap_inner]
    calc
      _ = ((registerExchangeScale : ℂ) * (registerExchangeScale : ℂ)) *
          (2 * inner ℂ f g) := by ring
      _ = _ := by rw [hc]; ring

theorem naturalExchange_norm (fermionic : Bool) (v w : Vertex)
    (hd : ∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
      n + v.val ≠ m + w.val)
    (f : AmmannBeenkerTwoParticleHilbert) (hf : f ∈ naturalPairPlane v w) :
    ‖registerExchangeLinear fermionic f‖ = ‖f‖ := by
  have h := naturalExchange_inner fermionic v w hd f f hf hf
  have hn : ‖registerExchangeLinear fermionic f‖ ^ 2 = ‖f‖ ^ 2 := by
    calc
      _ = RCLike.re (inner ℂ (registerExchangeLinear fermionic f)
          (registerExchangeLinear fermionic f)) :=
        norm_sq_eq_re_inner (𝕜 := ℂ) _
      _ = RCLike.re (inner ℂ f f) := congrArg (fun z : ℂ => RCLike.re z) h
      _ = _ := (norm_sq_eq_re_inner (𝕜 := ℂ) f).symm
  nlinarith [norm_nonneg (registerExchangeLinear fermionic f), norm_nonneg f]

/-- No encoded amplitude has both coordinates in one cell or outside the
two selected cells: the only allowed configurations are the two orders. -/
theorem naturalExchange_zero_outside (fermionic : Bool) (v w : Vertex)
    (f : AmmannBeenkerTwoParticleHilbert) (hf : f ∈ naturalPairPlane v w)
    (x y : Vertex)
    (hxy : ¬ ((naturalRegisterCell v x ∧ naturalRegisterCell w y) ∨
      (naturalRegisterCell v y ∧ naturalRegisterCell w x))) :
    registerExchangeLinear fermionic f (x,y) = 0 := by
  have h1 := naturalPairPlane_zero_outside v w f hf x y (fun h => hxy (Or.inl h))
  have h2 := naturalPairPlane_zero_outside v w f hf y x (fun h => hxy (Or.inr h))
  cases fermionic
  · rw [registerExchangeLinear_apply]
    change ((registerExchangeScale : ℂ) • (f + registerSwap f)) (x,y) = 0
    simp only [lp.coeFn_smul, Pi.smul_apply, lp.coeFn_add, Pi.add_apply,
      registerSwap_apply, h1, h2, add_zero, smul_zero]
  · rw [registerExchangeLinear_apply]
    change ((registerExchangeScale : ℂ) • (f - registerSwap f)) (x,y) = 0
    simp only [lp.coeFn_smul, Pi.smul_apply, lp.coeFn_sub, Pi.sub_apply,
      registerSwap_apply, h1, h2, sub_zero, smul_zero]

@[expose] def naturalExchangeBasis (fermionic : Bool) (v w : Vertex)
    (p : Bool × Bool) : AmmannBeenkerTwoParticleHilbert :=
  registerExchangeLinear fermionic (naturalPairBasis v w p)

@[expose] def naturalExchangePlane (fermionic : Bool) (v w : Vertex) :
    Submodule ℂ AmmannBeenkerTwoParticleHilbert :=
  Submodule.span ℂ (Set.range (naturalExchangeBasis fermionic v w))

theorem naturalExchangeBasis_orthonormal (fermionic : Bool) (v w : Vertex)
    (hv : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (hw : ∀ n ∈ centralRecurrenceLifts, Admitted (n + w.val) ↔ Admitted n)
    (hd : ∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
      n + v.val ≠ m + w.val) :
    Orthonormal ℂ (naturalExchangeBasis fermionic v w) := by
  rw [orthonormal_iff_ite]
  intro p q
  unfold naturalExchangeBasis
  rw [naturalExchange_inner fermionic v w hd _ _ (naturalPairBasis_mem v w p)
    (naturalPairBasis_mem v w q)]
  exact orthonormal_iff_ite.mp (naturalPairBasis_orthonormal v w hv hw) p q

theorem naturalExchangePlane_dimension (fermionic : Bool) (v w : Vertex)
    (hv : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (hw : ∀ n ∈ centralRecurrenceLifts, Admitted (n + w.val) ↔ Admitted n)
    (hd : ∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
      n + v.val ≠ m + w.val) :
    Module.finrank ℂ (naturalExchangePlane fermionic v w) = 4 := by
  unfold naturalExchangePlane
  rw [finrank_span_eq_card (naturalExchangeBasis_orthonormal fermionic v w hv hw hd).linearIndependent]
  decide

theorem naturalExchangePlane_map (fermionic : Bool) (v w : Vertex) :
    (naturalPairPlane v w).map (registerExchangeLinear fermionic) =
      naturalExchangePlane fermionic v w := by
  unfold naturalPairPlane naturalExchangePlane
  rw [Submodule.map_span]
  congr 1
  ext f
  constructor
  · rintro ⟨_,⟨p,rfl⟩,rfl⟩
    exact ⟨p,rfl⟩
  · rintro ⟨p,rfl⟩
    exact ⟨naturalPairBasis v w p,⟨p,rfl⟩,rfl⟩

theorem naturalExchangePlane_representation (fermionic : Bool) (v w : Vertex)
    (f : AmmannBeenkerTwoParticleHilbert) (hf : f ∈ naturalExchangePlane fermionic v w) :
    ∃ g ∈ naturalPairPlane v w, registerExchangeLinear fermionic g = f := by
  rw [← naturalExchangePlane_map] at hf
  exact hf

theorem registerExchange_intertwines (fermionic : Bool)
    (S : Finset Vertex) (δ η : Vertex → ℝ) (f : AmmannBeenkerTwoParticleHilbert) :
    naturalPairHamiltonian S δ η (registerExchangeLinear fermionic f) =
      registerExchangeLinear fermionic (naturalPairHamiltonian S δ η f) := by
  have hs : registerSwap (naturalPairHamiltonian S δ η f) =
      naturalPairHamiltonian S δ η (registerSwap f) :=
    registerPairHamiltonian_swap _ f
  cases fermionic <;>
    simp only [registerExchangeLinear_apply, Bool.false_eq_true, ite_false, ite_true,
      map_smul, map_add, map_sub, hs]

theorem naturalExchangePlane_invariant (fermionic : Bool) (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
        n + v.val ≠ m + w.val)
    (δ η : Vertex → ℝ) (v w : Vertex) (hv : v ∈ S) (hw : w ∈ S)
    (f : AmmannBeenkerTwoParticleHilbert) (hf : f ∈ naturalExchangePlane fermionic v w) :
    naturalPairHamiltonian S δ η f ∈ naturalExchangePlane fermionic v w := by
  obtain ⟨g,hg,rfl⟩ := naturalExchangePlane_representation fermionic v w f hf
  rw [registerExchange_intertwines, ← naturalExchangePlane_map]
  exact ⟨naturalPairHamiltonian S δ η g,
    naturalPairPlane_invariant S hp hd δ η v w hv hw g hg,rfl⟩

open scoped InnerProductSpace in
/-- Every invariant plane of a bounded symmetric operator has an invariant
orthogonal complement. -/
theorem registerInvariant_orthogonal {α : Type*}
    (h : RegisterL2 α →L[ℂ] RegisterL2 α)
    (hs : ∀ f g, inner ℂ (h f) g = inner ℂ f (h g))
    (K : Submodule ℂ (RegisterL2 α))
    (hk : ∀ f ∈ K, h f ∈ K) (f : RegisterL2 α) (hf : f ∈ Kᗮ) :
    h f ∈ Kᗮ := by
  rw [Submodule.mem_orthogonal] at hf ⊢
  intro g hg
  rw [← hs]
  exact hf (h g) (hk g hg)

end
end SpectralGeometry.AmmannBeenker
