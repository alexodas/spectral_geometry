module

public import SpectralGeometry.AmmannBeenkerTensorRegisterProductDynamics
public import SpectralGeometry.AmmannBeenkerNaturalFinitePreparation
public import Mathlib.Analysis.Calculus.Deriv.Prod

public section

/-!
# Complex trajectories of the actual natural cells

The real and imaginary trajectories already checked for the natural
common Hamiltonian are joined by a bounded real-linear map. Their
complex derivatives, normalization and ring-mode representation
are exact. This is the bridge from the one-particle preparation to
the noninteracting register, not a new local control model.
-/

namespace SpectralGeometry.AmmannBeenker

noncomputable section

open scoped Classical

@[expose] def registerJoinRealLinear (α : Type*) :
    (TileHilbert α × TileHilbert α) →ₗ[ℝ] RegisterL2 α where
  toFun p := registerJoin p.1 p.2
  map_add' p q := by
    apply lp.ext
    funext x
    apply Complex.ext
    · change p.1 x + q.1 x = p.1 x + q.1 x
      rfl
    · change p.2 x + q.2 x = p.2 x + q.2 x
      rfl
  map_smul' c p := by
    apply lp.ext
    funext x
    change (⟨c * p.1 x, c * p.2 x⟩ : ℂ) = (c : ℂ) * ⟨p.1 x, p.2 x⟩
    apply Complex.ext <;>
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, zero_add, add_zero]

theorem registerJoinRealLinear_bound {α : Type*} (p : TileHilbert α × TileHilbert α) :
    ‖registerJoinRealLinear α p‖ ≤ 2 * ‖p‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  change ‖registerJoin p.1 p.2‖ ^ 2 ≤ _
  rw [registerJoin_norm_sq]
  have h1 : ‖p.1‖ ^ 2 ≤ ‖p‖ ^ 2 := by gcongr; exact norm_fst_le p
  have h2 : ‖p.2‖ ^ 2 ≤ ‖p‖ ^ 2 := by gcongr; exact norm_snd_le p
  nlinarith [sq_nonneg ‖p‖]

@[expose] def registerJoinRealCLM (α : Type*) :
    (TileHilbert α × TileHilbert α) →L[ℝ] RegisterL2 α :=
  (registerJoinRealLinear α).mkContinuous 2 registerJoinRealLinear_bound

theorem registerJoinRealCLM_apply {α : Type*} (r i : TileHilbert α) :
    registerJoinRealCLM α (r,i) = registerJoin r i := rfl

theorem registerJoin_continuous {α : Type*} (r i : ℝ → TileHilbert α)
    (hr : Continuous r) (hi : Continuous i) :
    Continuous (fun t => registerJoin (r t) (i t)) := by
  have h := (registerJoinRealCLM α).continuous.comp (hr.prodMk hi)
  simpa only [Function.comp_def, registerJoinRealCLM_apply] using h

theorem registerJoin_deriv {α : Type*} (r i : ℝ → TileHilbert α)
    (dr di : TileHilbert α) (t : ℝ)
    (hr : HasDerivAt r dr t) (hi : HasDerivAt i di t) :
    HasDerivAt (fun s => registerJoin (r s) (i s)) (registerJoin dr di) t := by
  have h := (registerJoinRealCLM α).hasFDerivAt.comp_hasDerivAt t (hr.prodMk hi)
  exact h

theorem registerJoin_negI {α : Type*} (r i : TileHilbert α) :
    (-Complex.I) • registerJoin r i = registerJoin i (-r) := by
  apply lp.ext
  funext x
  change (-Complex.I) * (⟨r x,i x⟩ : ℂ) = ⟨i x,-r x⟩
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

theorem registerJoin_solvesAt (H : TileHilbert Vertex →L[ℝ] TileHilbert Vertex)
    (r i : ℝ → TileHilbert Vertex) (t : ℝ)
    (h : naturalFullSolvesAt H r i t) :
    HasDerivAt (fun s => registerJoin (r s) (i s))
      ((-Complex.I) • registerComplexify H (registerJoin (r t) (i t))) t := by
  rw [registerComplexify_join, registerJoin_negI]
  exact registerJoin_deriv r i _ _ t h.1 h.2

@[expose] def naturalRegisterState (v : Vertex) (z : ℂ × ℂ) : RegisterL2 Vertex :=
  registerJoin (naturalStateReal v.val z) (naturalStateImag v.val z)

theorem naturalRegisterState_embed (v : Vertex) (a b : ℂ) :
    naturalRegisterState v (a,b) =
      a • registerRealEmbed (naturalRemoteDark v.val) +
      b • registerRealEmbed (naturalRemoteBright v.val) := by
  apply lp.ext
  funext x
  change (⟨a.re * naturalRemoteDark v.val x + b.re * naturalRemoteBright v.val x,
      a.im * naturalRemoteDark v.val x + b.im * naturalRemoteBright v.val x⟩ : ℂ) =
    a * ⟨naturalRemoteDark v.val x,0⟩ + b * ⟨naturalRemoteBright v.val x,0⟩
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

theorem naturalRegisterState_phase (v : Vertex) (a b z : ℂ) :
    naturalRegisterState v (z*a,z*b) = z • naturalRegisterState v (a,b) := by
  rw [naturalRegisterState_embed, naturalRegisterState_embed, smul_add, smul_smul, smul_smul]

theorem naturalRegisterState_norm_sq (v : Vertex)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (z : ℂ × ℂ) : ‖naturalRegisterState v z‖ ^ 2 = ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := by
  unfold naturalRegisterState
  rw [registerJoin_norm_sq]
  exact naturalStateWeight_eq v.val hrec z

/-- Exact change of basis to the two normalized physical ring modes. -/
theorem naturalRegisterState_ring (v : Vertex) (a b : ℂ) :
    naturalRegisterState v (a,b) =
      (((Real.sqrt 8 / 4 : ℝ) : ℂ) * (a+b)) • naturalRegisterRing v false +
      (((Real.sqrt 8 / 4 : ℝ) : ℂ) * (a-b)) • naturalRegisterRing v true := by
  let c : ℝ := Real.sqrt 8 / 4
  have hcoef : c * (1 / Real.sqrt 8) = 1 / 4 := by
    dsimp [c]
    have hn : Real.sqrt (8 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    field_simp [hn]
  have hD : registerRealEmbed (naturalRemoteDark v.val) =
      (c : ℂ) • naturalRegisterRing v false + (c : ℂ) • naturalRegisterRing v true := by
    change registerRealEmbed (naturalRemoteDark v.val) =
      (c : ℂ) • registerRealEmbed (naturalExchangeUnitA v) +
      (c : ℂ) • registerRealEmbed (naturalRemoteUnitB v)
    rw [← registerRealEmbed_combination]
    congr 1
    unfold naturalRemoteDark naturalExchangeUnitA naturalRemoteUnitB
    rw [smul_add, smul_smul, smul_smul, hcoef]
  have hB : registerRealEmbed (naturalRemoteBright v.val) =
      (c : ℂ) • naturalRegisterRing v false + ((-c : ℝ) : ℂ) • naturalRegisterRing v true := by
    change registerRealEmbed (naturalRemoteBright v.val) =
      (c : ℂ) • registerRealEmbed (naturalExchangeUnitA v) +
      ((-c : ℝ) : ℂ) • registerRealEmbed (naturalRemoteUnitB v)
    rw [← registerRealEmbed_combination]
    congr 1
    unfold naturalRemoteBright naturalExchangeUnitA naturalRemoteUnitB
    rw [smul_sub, smul_smul, smul_smul, neg_mul, hcoef, neg_smul, sub_eq_add_neg]
  rw [naturalRegisterState_embed, hD, hB, Complex.ofReal_neg]
  change a • ((c : ℂ) • naturalRegisterRing v false + (c : ℂ) • naturalRegisterRing v true) +
    b • ((c : ℂ) • naturalRegisterRing v false + (-(c : ℂ)) • naturalRegisterRing v true) =
      ((c : ℂ) * (a+b)) • naturalRegisterRing v false +
      ((c : ℂ) * (a-b)) • naturalRegisterRing v true
  module

@[expose] def naturalRegisterLocalPath (v : Vertex) (p θ q : Vertex → ℝ) (t : ℝ) :
    RegisterL2 Vertex :=
  naturalRegisterState v (naturalProtocolPair (p v) (θ v) (q v) (1,0) t)

theorem naturalRegisterLocalPath_initial (v : Vertex) (p θ q : Vertex → ℝ) :
    naturalRegisterLocalPath v p θ q 0 = registerRealEmbed (naturalRemoteDark v.val) := by
  unfold naturalRegisterLocalPath naturalRegisterState registerRealEmbed
  rw [naturalProtocol_initial, (naturalState_dark_initial v.val).1,
    (naturalState_dark_initial v.val).2]

theorem naturalRegisterLocalPath_continuous (v : Vertex) (p θ q : Vertex → ℝ) :
    Continuous (naturalRegisterLocalPath v p θ q) := by
  obtain ⟨hr,hi⟩ := naturalProtocol_state_continuous v.val (p v) (θ v) (q v) (1,0)
  exact registerJoin_continuous _ _ hr hi

theorem naturalRegisterLocalPath_norm (v : Vertex)
    (hrec : ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (p θ q : Vertex → ℝ) (t : ℝ) : ‖naturalRegisterLocalPath v p θ q t‖ = 1 := by
  have hn : ‖naturalRegisterLocalPath v p θ q t‖ ^ 2 = 1 := by
    unfold naturalRegisterLocalPath naturalRegisterState
    rw [registerJoin_norm_sq]
    exact naturalProtocol_dark_weight v.val hrec (p v) (θ v) (q v) t
  nlinarith [norm_nonneg (naturalRegisterLocalPath v p θ q t)]

theorem naturalRegisterLocalPath_phase (v : Vertex) (p θ q : Vertex → ℝ)
    (a b z : ℂ) (he : naturalProtocolPair (p v) (θ v) (q v) (1,0) 3 = (z*a,z*b)) :
    naturalRegisterLocalPath v p θ q 3 = z • naturalRegisterState v (a,b) := by
  unfold naturalRegisterLocalPath
  rw [he, naturalRegisterState_phase]

theorem naturalRegisterLocalPath_solvesAt (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
        n + v.val ≠ m + w.val)
    (δ η p θ q : Vertex → ℝ) (v : Vertex) (hv : v ∈ S) (t : ℝ)
    (h : naturalSolvesAt v.val (δ v) (η v)
      (naturalProtocolPair (p v) (θ v) (q v) (1,0)) t) :
    HasDerivAt (naturalRegisterLocalPath v p θ q)
      ((-Complex.I) • naturalComplexFamilyHamiltonian S δ η
        (naturalRegisterLocalPath v p θ q t)) t := by
  exact registerJoin_solvesAt (naturalFamilyHamiltonian S δ η) _ _ t
    (naturalFamilySolvesAt_of_local S hp hd δ η v hv _ t h)

@[expose] def naturalRegisterProductPath (v w : Vertex) (p θ q : Vertex → ℝ) (t : ℝ) :
    AmmannBeenkerTwoParticleHilbert :=
  registerProduct (naturalRegisterLocalPath v p θ q t) (naturalRegisterLocalPath w p θ q t)

theorem naturalRegisterProductPath_mem (v w : Vertex) (p θ q : Vertex → ℝ) (t : ℝ) :
    naturalRegisterProductPath v w p θ q t ∈ naturalPairPlane v w := by
  unfold naturalRegisterProductPath naturalRegisterLocalPath
  generalize naturalProtocolPair (p v) (θ v) (q v) (1,0) t = z
  generalize naturalProtocolPair (p w) (θ w) (q w) (1,0) t = u
  rcases z with ⟨a,b⟩
  rcases u with ⟨c,d⟩
  rw [naturalRegisterState_ring, naturalRegisterState_ring]
  exact naturalRingProduct_mem v w _ _ _ _

theorem naturalRegisterProductPath_dynamics (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
        n + v.val ≠ m + w.val)
    (p θ q : Vertex → ℝ) (v w : Vertex) (hv : v ∈ S) (hw : w ∈ S) :
    Continuous (naturalRegisterProductPath v w p θ q) ∧
    (∀ t, ‖naturalRegisterProductPath v w p θ q t‖ = 1) ∧
    (∀ t, 0 < t → t < 1 → HasDerivAt (naturalRegisterProductPath v w p θ q)
      ((-Complex.I) • naturalPairPulseFirst S p (naturalRegisterProductPath v w p θ q t)) t) ∧
    (∀ t, 1 < t → t < 2 → HasDerivAt (naturalRegisterProductPath v w p θ q)
      ((-Complex.I) • naturalPairPulseSecond S θ (naturalRegisterProductPath v w p θ q t)) t) ∧
    (∀ t, 2 < t → t < 3 → HasDerivAt (naturalRegisterProductPath v w p θ q)
      ((-Complex.I) • naturalPairPulseThird S q (naturalRegisterProductPath v w p θ q t)) t) := by
  refine ⟨registerProduct_continuous _ _ (naturalRegisterLocalPath_continuous v p θ q)
    (naturalRegisterLocalPath_continuous w p θ q), ?_, ?_, ?_, ?_⟩
  · intro t
    exact registerProduct_unit _ _
      (naturalRegisterLocalPath_norm v (hp v hv).2 p θ q t)
      (naturalRegisterLocalPath_norm w (hp w hw).2 p θ q t)
  · intro t h0 h1
    exact registerProduct_solvesAt (naturalComplexFamilyHamiltonian S (fun _ => 1 / 16) p) _ _ t
      (naturalRegisterLocalPath_solvesAt S hp hd _ _ p θ q v hv t
        (naturalProtocol_solves_first v (hp v hv).1 (hp v hv).2 _ _ _ _ h0 h1))
      (naturalRegisterLocalPath_solvesAt S hp hd _ _ p θ q w hw t
        (naturalProtocol_solves_first w (hp w hw).1 (hp w hw).2 _ _ _ _ h0 h1))
  · intro t h1 h2
    exact registerProduct_solvesAt
      (naturalComplexFamilyHamiltonian S (fun u => 1 / 16 + -2 * θ u) (fun _ => 0)) _ _ t
      (naturalRegisterLocalPath_solvesAt S hp hd _ _ p θ q v hv t
        (naturalProtocol_solves_second v (hp v hv).1 (hp v hv).2 _ _ _ _ h1 h2))
      (naturalRegisterLocalPath_solvesAt S hp hd _ _ p θ q w hw t
        (naturalProtocol_solves_second w (hp w hw).1 (hp w hw).2 _ _ _ _ h1 h2))
  · intro t h2 h3
    exact registerProduct_solvesAt (naturalComplexFamilyHamiltonian S (fun _ => 1 / 16) q) _ _ t
      (naturalRegisterLocalPath_solvesAt S hp hd _ _ p θ q v hv t
        (naturalProtocol_solves_third v (hp v hv).1 (hp v hv).2 _ _ _ _ h2 h3))
      (naturalRegisterLocalPath_solvesAt S hp hd _ _ p θ q w hw t
        (naturalProtocol_solves_third w (hp w hw).1 (hp w hw).2 _ _ _ _ h2 h3))

end
end SpectralGeometry.AmmannBeenker
