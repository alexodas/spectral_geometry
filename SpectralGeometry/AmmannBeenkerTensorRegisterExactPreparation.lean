module

public import SpectralGeometry.AmmannBeenkerTensorRegisterLocalTrajectories
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

public section

/-!
# Exact two-cell product preparation under the canonical propagator

Uniqueness on each closed pulse interval follows from conservation
of the squared norm of the difference of two solutions. No
differentiability at switching times is imposed. The same three
controls prepare ordered and normalized exchange-encoded products.
-/

namespace SpectralGeometry.AmmannBeenker

noncomputable section

open scoped Classical InnerProductSpace

theorem registerSolution_norm_sq_deriv_zero {α : Type*}
    (h : RegisterL2 α →L[ℂ] RegisterL2 α) (hh : IsSelfAdjoint h)
    (f : ℝ → RegisterL2 α) (t : ℝ)
    (hf : HasDerivAt f ((-Complex.I) • h (f t)) t) :
    HasDerivAt (fun s => ‖f s‖ ^ 2) 0 t := by
  have hi := hf.inner ℂ hf
  have hz : inner ℂ (f t) ((-Complex.I) • h (f t)) +
      inner ℂ ((-Complex.I) • h (f t)) (f t) = 0 := by
    have hs : inner ℂ (h (f t)) (f t) = inner ℂ (f t) (h (f t)) :=
      hh.isSymmetric (f t) (f t)
    rw [inner_smul_right, inner_smul_left, hs]
    simp [Complex.star_def, Complex.conj_I]
  rw [hz] at hi
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hi
  have he : (fun s => Complex.reCLM (inner ℂ (f s) (f s))) =
      (fun s => ‖f s‖ ^ 2) := by
    funext s
    rw [Complex.reCLM_apply]
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) (f s)).symm
  change HasDerivAt (fun s => Complex.reCLM (inner ℂ (f s) (f s)))
    (Complex.reCLM 0) t at hr
  rw [he, map_zero] at hr
  exact hr

/-- Uniqueness up to and including both endpoints of a pulse. -/
theorem registerSolution_unique_segment {α : Type*}
    (h : RegisterL2 α →L[ℂ] RegisterL2 α) (hh : IsSelfAdjoint h)
    (f g : ℝ → RegisterL2 α) (a b : ℝ)
    (hf : Continuous f) (hg : Continuous g) (hi : f a = g a)
    (hfd : ∀ s, a < s → s < b → HasDerivAt f ((-Complex.I) • h (f s)) s)
    (hgd : ∀ s, a < s → s < b → HasDerivAt g ((-Complex.I) • h (g s)) s)
    (t : ℝ) (hat : a ≤ t) (htb : t ≤ b) : f t = g t := by
  by_cases he : t = a
  · simpa [he] using hi
  have hlt : a < t := lt_of_le_of_ne hat (Ne.symm he)
  let F : ℝ → ℝ := fun s => ‖f s - g s‖ ^ 2
  have hc : Continuous F := (hf.sub hg).norm.pow 2
  have hd : ∀ s ∈ Set.Ioo a t, HasDerivAt F 0 s := by
    intro s hs
    apply registerSolution_norm_sq_deriv_zero h hh (fun u => f u - g u)
    have hdiff := (hfd s hs.1 (lt_of_lt_of_le hs.2 htb)).sub
      (hgd s hs.1 (lt_of_lt_of_le hs.2 htb))
    rw [map_sub, smul_sub]
    exact hdiff
  obtain ⟨s,hs,hm⟩ := exists_hasDerivAt_eq_slope F (fun _ => 0) hlt hc.continuousOn hd
  have hzero : F t - F a = 0 := by
    have hh' : (F t - F a) / (t-a) = 0 := hm.symm
    exact (div_eq_zero_iff.mp hh').resolve_right (sub_ne_zero.mpr he)
  have hfa : F a = 0 := by simp [F, hi]
  have hft : ‖f t - g t‖ ^ 2 = 0 := by
    change F t = 0
    linarith
  have hn : ‖f t - g t‖ = 0 := by nlinarith [norm_nonneg (f t - g t)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

theorem registerThreePulse_unique {α : Type*}
    (h₁ h₂ h₃ : RegisterL2 α →L[ℂ] RegisterL2 α)
    (h1 : IsSelfAdjoint h₁) (h2 : IsSelfAdjoint h₂) (h3 : IsSelfAdjoint h₃)
    (f : ℝ → RegisterL2 α) (hf : Continuous f)
    (d1 : ∀ t, 0 < t → t < 1 → HasDerivAt f ((-Complex.I) • h₁ (f t)) t)
    (d2 : ∀ t, 1 < t → t < 2 → HasDerivAt f ((-Complex.I) • h₂ (f t)) t)
    (d3 : ∀ t, 2 < t → t < 3 → HasDerivAt f ((-Complex.I) • h₃ (f t)) t)
    (t : ℝ) (ht0 : 0 ≤ t) (ht3 : t ≤ 3) :
    f t = registerThreePulse h₁ h₂ h₃ (f 0) t := by
  let g := registerThreePulse h₁ h₂ h₃ (f 0)
  have hg : Continuous g := registerThreePulse_continuous _ _ _ _
  have hi : f 0 = g 0 := (registerThreePulse_initial _ _ _ _).symm
  have e1 (s : ℝ) (h0 : 0 ≤ s) (hs : s ≤ 1) : f s = g s :=
    registerSolution_unique_segment h₁ h1 f g 0 1 hf hg hi d1
      (fun u _ hu => registerThreePulse_deriv_first _ _ _ _ u hu) s h0 hs
  have e2 (s : ℝ) (h0 : 1 ≤ s) (hs : s ≤ 2) : f s = g s :=
    registerSolution_unique_segment h₂ h2 f g 1 2 hf hg (e1 1 (by norm_num) le_rfl) d2
      (fun u hu hu' => registerThreePulse_deriv_second _ _ _ _ u hu hu') s h0 hs
  by_cases ht1 : t ≤ 1
  · exact e1 t ht0 ht1
  by_cases ht2 : t ≤ 2
  · exact e2 t (le_of_not_ge ht1) ht2
  exact registerSolution_unique_segment h₃ h3 f g 2 3 hf hg
    (e2 2 (by norm_num) le_rfl) d3
    (fun u hu _ => registerThreePulse_deriv_third _ _ _ _ u hu) t (le_of_not_ge ht2) ht3

@[expose] def naturalRegisterInitial (v w : Vertex) : AmmannBeenkerTwoParticleHilbert :=
  registerProduct (registerRealEmbed (naturalRemoteDark v.val))
    (registerRealEmbed (naturalRemoteDark w.val))

@[expose] def naturalRegisterTarget (v w : Vertex) (a b c d : ℂ) :
    AmmannBeenkerTwoParticleHilbert :=
  registerProduct (naturalRegisterState v (a,b)) (naturalRegisterState w (c,d))

theorem naturalRegisterProductPath_initial (v w : Vertex) (p θ q : Vertex → ℝ) :
    naturalRegisterProductPath v w p θ q 0 = naturalRegisterInitial v w := by
  unfold naturalRegisterProductPath naturalRegisterInitial
  rw [naturalRegisterLocalPath_initial, naturalRegisterLocalPath_initial]

theorem naturalRegisterProductPath_canonical (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
        n + v.val ≠ m + w.val)
    (p θ q : Vertex → ℝ) (v w : Vertex) (hv : v ∈ S) (hw : w ∈ S)
    (t : ℝ) (h0 : 0 ≤ t) (h3 : t ≤ 3) :
    naturalRegisterProductPath v w p θ q t =
      naturalPairProtocol S p θ q (naturalRegisterInitial v w) t := by
  obtain ⟨hc,_,d1,d2,d3⟩ := naturalRegisterProductPath_dynamics S hp hd p θ q v w hv hw
  have he := registerThreePulse_unique (naturalPairPulseFirst S p)
    (naturalPairPulseSecond S θ) (naturalPairPulseThird S q)
    (naturalPairHamiltonian_selfAdjoint _ _ _) (naturalPairHamiltonian_selfAdjoint _ _ _)
    (naturalPairHamiltonian_selfAdjoint _ _ _) _ hc d1 d2 d3 t h0 h3
  rw [naturalRegisterProductPath_initial] at he
  exact he

@[expose] def registerExchangeCLM (fermionic : Bool) :
    AmmannBeenkerTwoParticleHilbert →L[ℂ] AmmannBeenkerTwoParticleHilbert :=
  (registerExchangeScale : ℂ) •
    (if fermionic then ContinuousLinearMap.id ℂ _ - registerSwapCLM
      else ContinuousLinearMap.id ℂ _ + registerSwapCLM)

theorem registerExchangeCLM_apply (fermionic : Bool) (f : AmmannBeenkerTwoParticleHilbert) :
    registerExchangeCLM fermionic f = registerExchangeLinear fermionic f := by
  cases fermionic <;> rfl

theorem registerExchangePath_deriv (fermionic : Bool) (S : Finset Vertex)
    (δ η : Vertex → ℝ) (f : ℝ → AmmannBeenkerTwoParticleHilbert) (t : ℝ)
    (hf : HasDerivAt f ((-Complex.I) • naturalPairHamiltonian S δ η (f t)) t) :
    HasDerivAt (fun s => registerExchangeLinear fermionic (f s))
      ((-Complex.I) • naturalPairHamiltonian S δ η (registerExchangeLinear fermionic (f t))) t := by
  let L := (registerExchangeCLM fermionic).restrictScalars ℝ
  have h := L.hasFDerivAt.comp_hasDerivAt t hf
  change HasDerivAt (fun s => registerExchangeCLM fermionic (f s))
    (registerExchangeCLM fermionic ((-Complex.I) • naturalPairHamiltonian S δ η (f t))) t at h
  simp only [registerExchangeCLM_apply, map_smul] at h
  rw [registerExchange_intertwines]
  exact h

theorem naturalRegisterExchangePath_canonical (fermionic : Bool) (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
        n + v.val ≠ m + w.val)
    (p θ q : Vertex → ℝ) (v w : Vertex) (hv : v ∈ S) (hw : w ∈ S)
    (t : ℝ) (h0 : 0 ≤ t) (h3 : t ≤ 3) :
    registerExchangeLinear fermionic (naturalRegisterProductPath v w p θ q t) =
      naturalPairProtocol S p θ q (registerExchangeLinear fermionic (naturalRegisterInitial v w)) t := by
  obtain ⟨hc,_,d1,d2,d3⟩ := naturalRegisterProductPath_dynamics S hp hd p θ q v w hv hw
  let f := fun s => registerExchangeLinear fermionic (naturalRegisterProductPath v w p θ q s)
  have hcont : Continuous f := by
    have h := (registerExchangeCLM fermionic).continuous.comp hc
    simpa only [f, Function.comp_def, registerExchangeCLM_apply] using h
  have he := registerThreePulse_unique (naturalPairPulseFirst S p)
    (naturalPairPulseSecond S θ) (naturalPairPulseThird S q)
    (naturalPairHamiltonian_selfAdjoint _ _ _) (naturalPairHamiltonian_selfAdjoint _ _ _)
    (naturalPairHamiltonian_selfAdjoint _ _ _) f hcont
    (fun s h0 h1 => registerExchangePath_deriv fermionic S (fun _ => 1 / 16) p _ s (d1 s h0 h1))
    (fun s h1 h2 => registerExchangePath_deriv fermionic S
      (fun u => 1 / 16 + -2 * θ u) (fun _ => 0) _ s (d2 s h1 h2))
    (fun s h2 h3 => registerExchangePath_deriv fermionic S (fun _ => 1 / 16) q _ s (d3 s h2 h3))
    t h0 h3
  dsimp only [f] at he
  rw [naturalRegisterProductPath_initial] at he
  exact he

/-- Exact preparation of two independently prescribed normalized local
dark/bright targets with one common global phase. The very same
controls work in both indistinguishable-particle exchange sectors. -/
theorem naturalTensorRegister_two_exact_preparation (S : Finset Vertex)
    (hp : ∀ v ∈ S, 4 < ‖position v‖ ∧
      ∀ n ∈ centralRecurrenceLifts, Admitted (n + v.val) ↔ Admitted n)
    (hd : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      ∀ n ∈ centralRecurrenceLifts, ∀ m ∈ centralRecurrenceLifts,
        n + v.val ≠ m + w.val)
    (v w : Vertex) (hv : v ∈ S) (hw : w ∈ S) (hne : v ≠ w)
    (a b c d : ℂ) (hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1)
    (hcd : ‖c‖ ^ 2 + ‖d‖ ^ 2 = 1) :
    ∃ p θ q : Vertex → ℝ, ∃ z : ℂ, ‖z‖ = 1 ∧
      (0 ≤ θ v ∧ θ v ≤ Real.pi / 2 ∧ 0 ≤ θ w ∧ θ w ≤ Real.pi / 2) ∧
      naturalPairProtocol S p θ q (naturalRegisterInitial v w) 3 =
        z • naturalRegisterTarget v w a b c d ∧
      (∀ t, 0 ≤ t → t ≤ 3 →
        naturalPairProtocol S p θ q (naturalRegisterInitial v w) t =
          naturalRegisterProductPath v w p θ q t ∧
        ‖naturalPairProtocol S p θ q (naturalRegisterInitial v w) t‖ = 1 ∧
        naturalPairProtocol S p θ q (naturalRegisterInitial v w) t ∈ naturalPairPlane v w) ∧
      (∀ fermionic : Bool,
        let F := naturalPairProtocol S p θ q
          (registerExchangeLinear fermionic (naturalRegisterInitial v w))
        Continuous F ∧
        F 3 = z • registerExchangeLinear fermionic (naturalRegisterTarget v w a b c d) ∧
        (∀ t, 0 ≤ t → t ≤ 3 →
          F t = registerExchangeLinear fermionic (naturalRegisterProductPath v w p θ q t) ∧
          ‖F t‖ = 1 ∧ F t ∈ naturalExchangePlane fermionic v w ∧
          registerSwap (F t) = (if fermionic then -(F t) else F t) ∧
          (∀ x y : Vertex, ¬ ((naturalRegisterCell v x ∧ naturalRegisterCell w y) ∨
            (naturalRegisterCell v y ∧ naturalRegisterCell w x)) → F t (x,y) = 0) ∧
          (∀ k : Bool × Bool,
            ‖inner ℂ (naturalExchangeBasis fermionic v w k) (F t)‖ ^ 2 =
              ‖inner ℂ (naturalRegisterRing v k.1) (naturalRegisterLocalPath v p θ q t)‖ ^ 2 *
              ‖inner ℂ (naturalRegisterRing w k.2) (naturalRegisterLocalPath w p θ q t)‖ ^ 2))) := by
  obtain ⟨pv,tv,qv,hv0,hv1,ev⟩ := naturalProtocol_reaches_from_dark a b hab
  obtain ⟨pw,tw,qw,hw0,hw1,ew⟩ := naturalProtocol_reaches_from_dark c d hcd
  let p : Vertex → ℝ := fun u => if u = v then pv else pw
  let θ : Vertex → ℝ := fun u => if u = v then tv else tw
  let q : Vertex → ℝ := fun u => if u = v then qv else qw
  let zv := coordinatedPhase (naturalProtocolAngle pv tv qv)
  let zw := coordinatedPhase (naturalProtocolAngle pw tw qw)
  have hphasev : naturalRegisterLocalPath v p θ q 3 = zv • naturalRegisterState v (a,b) := by
    apply naturalRegisterLocalPath_phase
    simpa [p,θ,q,zv] using ev
  have hphasew : naturalRegisterLocalPath w p θ q 3 = zw • naturalRegisterState w (c,d) := by
    apply naturalRegisterLocalPath_phase
    simpa [p,θ,q,zw,Ne.symm hne] using ew
  have hend : naturalRegisterProductPath v w p θ q 3 =
      (zv*zw) • naturalRegisterTarget v w a b c d := by
    unfold naturalRegisterProductPath naturalRegisterTarget
    rw [hphasev,hphasew,registerProduct_phase]
  have hnorm (t : ℝ) : ‖naturalRegisterProductPath v w p θ q t‖ = 1 :=
    (naturalRegisterProductPath_dynamics S hp hd p θ q v w hv hw).2.1 t
  refine ⟨p,θ,q,zv*zw,?_,?_,?_,?_,?_⟩
  · rw [norm_mul, naturalProtocolPhase_norm, naturalProtocolPhase_norm, mul_one]
  · simpa [θ,Ne.symm hne] using And.intro hv0 (And.intro hv1 (And.intro hw0 hw1))
  · rw [← naturalRegisterProductPath_canonical S hp hd p θ q v w hv hw 3 (by norm_num) le_rfl]
    exact hend
  · intro t h0 h3
    rw [← naturalRegisterProductPath_canonical S hp hd p θ q v w hv hw t h0 h3]
    exact ⟨rfl,hnorm t,naturalRegisterProductPath_mem v w p θ q t⟩
  · intro fermionic
    dsimp only
    refine ⟨(naturalPairProtocol_dynamics S p θ q _).2.1,?_,?_⟩
    · rw [← naturalRegisterExchangePath_canonical fermionic S hp hd p θ q v w hv hw 3
        (by norm_num) le_rfl, hend, map_smul]
    · intro t h0 h3
      rw [← naturalRegisterExchangePath_canonical fermionic S hp hd p θ q v w hv hw t h0 h3]
      have hm := naturalRegisterProductPath_mem v w p θ q t
      refine ⟨rfl,?_,?_,registerExchangeLinear_eigen _ _,?_,?_⟩
      · rw [naturalExchange_norm fermionic v w (hd v hv w hw hne) _ hm, hnorm]
      · rw [← naturalExchangePlane_map]
        exact ⟨_,hm,rfl⟩
      · intro x y hxy
        exact naturalExchange_zero_outside fermionic v w _ hm x y hxy
      · intro k
        exact naturalExchangeProduct_probability fermionic v w (hd v hv w hw hne) _ _ hm k

end
end SpectralGeometry.AmmannBeenker
