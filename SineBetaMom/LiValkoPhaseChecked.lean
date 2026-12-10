/- Documentation comments modified for this distribution. -/
module

public import SineBetaMom.LiValkoPhaseReduction
import SineBetaMom.ReversedCanonicalLogFrameDataResidual

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology

namespace SineBetaMom

/-- The canonical phase on the actual reversed Brownian source satisfies the
compact-interval probability residual required by the count comparison. -/
theorem reversedCanonicalCountResidualReference_checked {μ : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun t (p : OneSidedRealPath) => p t) μ) :
    ReversedCanonicalCountResidualReference μ := by
  intro β δ hβ hδ X hX h₀ hLeft
  let P := phaseModelWithDriverPath (reversedCanonicalCountSourceLaw μ δ)
    reversedCanonicalCountSourceDriver (fun _ _ _ => 0) reversedCanonicalCountSourceTerminal
  have hProb : IsProbabilityMeasure P.law :=
    isProbabilityMeasure_reversedCanonicalCountSourceLaw hB hδ
  have hNoise : IsBrownianNoise P := isBrownianNoise_reversedCanonicalCountSource hB hδ _
  have hPast : MeasurePreserving reversedCanonicalCountSourcePast P.law (μ.prod μ) :=
    measurePreserving_reversedCanonicalCountSourcePast hB hδ
  have hDriver : ∀ᵐ ω ∂P.law, ∀ t ≤ 0, P.noise t ω =
      reversedCanonicalSignedSwap (negativeBrownianDriver (reversedCanonicalCountSourcePast ω) t) :=
    Eventually.of_forall fun ω _ ht => reversedCanonicalCountSourceDriver_eq_source ω ht
  exact tendstoInMeasure_reversedCanonicalUpwardLogPhase_residual hB β δ hβ hδ X hX h₀ hLeft
    P hProb hNoise reversedCanonicalCountSourcePast hPast hDriver

/-- The joint spectrum-to-phase count law for the Brownian Dirac operators. -/
theorem brownianPhaseCountReference_checked {μ : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun t (p : OneSidedRealPath) => p t) μ) :
    BrownianPhaseCountReference μ μ :=
  brownianPhaseCountReference_of_canonicalResidual hB
    (reversedCanonicalCountResidualReference_checked hB)

/-- The simultaneous phase process exists at every nonnegative real tilt. -/
theorem phaseExistence_checked : phaseExistence := by
  obtain ⟨μ, _, hB⟩ := exists_oneSidedBrownianPathLaw
  intro β δ hβ hδ
  obtain ⟨P, hP, _⟩ := brownianPhaseCountReference_checked hB β δ hβ hδ
  exact ⟨P, hP⟩

/-- The positive-tilt operator coupling and phase counts of the pre-product
limit in Proposition 2.7. -/
theorem liValkoOperatorAndPhaseReference_checked : LiValkoOperatorAndPhaseReference := by
  obtain ⟨μ, _, hB⟩ := exists_oneSidedBrownianPathLaw
  have hPhase := brownianPhaseCountReference_checked hB
  exact liValkoOperatorAndPhaseReference_of_BrownianDiracCouplings hB hB
    (fun _ _ hβ hδ => exists_jacobiBrownianArrayCoupling_checked hβ hδ.le hB hB)
    (fun β δ hβ hδ => hPhase β δ hβ hδ.le)

/-- The compact-uniform centred polynomial limit and its exact phase zeros. -/
theorem liValkoSecularReference_checked : LiValkoSecularReference :=
  liValkoSecularReference_of_pointwiseDeterminant
    (liValkoPointwiseDeterminantReference_of_sharp
      (liValkoPointwiseSecularReference_of_operatorAndPhase liValkoOperatorAndPhaseReference_checked)
      prove_theorem2_11)

/-- The normalized stochastic zeta exists as the locally uniform symmetric
product of the real phase points. -/
theorem zetaExistence_checked : zetaExistence :=
  zetaExistence_of_liValkoSecularReference liValkoSecularReference_checked
    realZeroCartwrightFactorization_checked prove_theorem2_11

/-- The secular limit of Proposition 2.7 satisfies the full Corollary 2.12
estimate. The limit law is selected before the exponents and the spatial tuple. -/
theorem corollary2_12_checked {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) :
    ∃ (P : PhaseModel) (ξ : P.Sample → ℂ → ℂ),
      IsPhaseModel P β δ ∧ Nonempty (JacobiSecularCoupling β δ P ξ) ∧
      ∀ (ℓ : ℕ) (r : Fin ℓ → ℝ), (∀ j, 0 ≤ r j) → (∑ j, r j) ≤ 2 * δ →
        ∃ D : ℝ, 0 < D ∧ ∀ x : Fin ℓ → ℝ,
          (∫⁻ ω, ENNReal.ofReal (∏ j, ‖ξ ω (x j : ℂ)‖ ^ r j) ∂P.law) ≤
            ENNReal.ofReal (D * multipointBound (fun u v => |u - v|) β δ r x) := by
  obtain ⟨P, ξ, hP, ⟨C⟩, _, _⟩ := liValkoSecularReference_checked β δ hβ hδ
  exact ⟨P, ξ, hP, ⟨C⟩, fun _ r hr hsum =>
    secular_multipointMoment_le C prove_theorem2_11 hβ hδ r hr hsum⟩

/-- The zero-tilt operator coupling and identification with the Sine phase
counts needed for the local factorial limit. -/
theorem sineReciprocalOperatorAndPhaseReference_checked : SineReciprocalOperatorAndPhaseReference := by
  obtain ⟨μ, _, hB⟩ := exists_oneSidedBrownianPathLaw
  apply sineReciprocalOperatorAndPhaseReference_of_BrownianDiracCouplings hB hB _
    (brownianPhaseCountReference_checked hB)
  intro β hβ
  obtain ⟨C, _⟩ := exists_jacobiBrownianArrayCoupling_checked hβ (show 0 ≤ (0 : ℝ) by rfl) hB hB
  exact ⟨C⟩

/-- The Sine local limit for ordered factorial tests in any phase model. -/
theorem sineBetaFactorialLocalLimitExistence_checked : sineBetaFactorialLocalLimitExistence := by
  apply sineBetaFactorialLocalLimitExistence_of_reference _ prove_phaseCountLawUnique
  intro β hβ
  obtain ⟨S, O, hS, hLaw⟩ := sineReciprocalOperatorAndPhaseReference_checked β hβ
  exact ⟨S, hS, sineSpectralCoupling_of_reciprocalOperator hS O hLaw⟩

/-- Both supercritical moment limits and the correlation theorem of the paper. -/
theorem mainTheorems_checked : theorem1_7_integer ∧ theorem1_7_real ∧ theorem1_8 := by
  obtain ⟨μ, _, hB⟩ := exists_oneSidedBrownianPathLaw
  exact mainTheorems_of_BrownianPhaseCountReference hB hB (brownianPhaseCountReference_checked hB)

theorem theorem1_7_integer_checked : theorem1_7_integer := mainTheorems_checked.1

theorem theorem1_7_real_checked : theorem1_7_real := mainTheorems_checked.2.1

theorem theorem1_8_checked : theorem1_8 := mainTheorems_checked.2.2

/-- Corollary 1.9 with the correlation constant. The quotient is
taken on tuples with distinct coordinates, where the Vandermonde is nonzero. -/
theorem corollary1_9_checked {β : ℝ} (hβ : 0 < β) {m : ℕ} (hm : 0 < m)
    {P : PhaseModel} {ζ : P.Sample → ℂ → ℂ}
    (hP : IsPhaseModel P β ((m : ℝ) * β / 2)) (hζ : IsZeta P ζ) (a : ℝ) :
    Tendsto (fun x : Angles m =>
      correlationFormula hm P ζ β (correlationConstantDysonProposal β m) x /
        pairProduct (fun i j => |x i - x j| ^ β))
      (𝓝[{x : Angles m | Function.Injective x}] (fun _ => a))
      (𝓝 (correlationConstantDysonProposal β m)) := by
  obtain ⟨S, hS⟩ := phaseExistence_checked β 0 hβ le_rfl
  have hFactor := (theorem1_8_checked β m hm hβ S P ζ hS hP hζ).2.2.2.1
  have hDiag : correlationFactor hm P ζ β (fun _ => a) = 1 := by
    have hProb := hP.1
    unfold correlationFactor
    calc
      _ = ∫ _ : P.Sample, (1 : ℝ) ∂P.law := by
        apply integral_congr_ae
        filter_upwards [ae_zeta_normalized_and_zeroSet_eq hP hζ] with ω hω
        simp [correlationWeight, hω.1]
      _ = 1 := by simp
  have hCont := (hFactor.const_mul (correlationConstantDysonProposal β m)).continuousAt
    (x := (fun _ : Fin m => a))
  have hlim := hCont.tendsto.mono_left
    (nhdsWithin_le_nhds (s := {x : Angles m | Function.Injective x}))
  rw [hDiag, mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hV : pairProduct (fun i j => |x i - x j| ^ β) ≠ 0 :=
    (pairProduct_pos fun i j hij => Real.rpow_pos_of_pos
      (abs_pos.mpr (sub_ne_zero.mpr (fun h => hij.ne (hx h)))) _).ne'
  symm
  apply (div_eq_iff hV).2
  rw [correlationFormula, mul_right_comm]

end SineBetaMom

end
