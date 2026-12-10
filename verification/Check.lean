import Solution

open PaperComparator
open Filter MeasureTheory Set SineBetaMom
open scoped BigOperators ENNReal Topology

namespace SineBetaMom.ReleaseChecks

theorem theorem1_7_integer (β s : ℝ) (k : ℕ) (hβ : 0 < β) (hs : 0 < s)
    (hcrit : β < 2 * (k : ℝ) * s ^ (2 : ℕ))
    (P : PhaseModel) (ζ : P.Sample → ℂ → ℂ)
    (hP : IsPhaseModel P β ((k : ℝ) * s)) (hζ : IsZeta P ζ) :
  (∫⁻ ω, (∫⁻ x : ℝ, ENNReal.ofReal (‖ζ ω (x : ℂ)‖ ^ (2 * s))) ^ ((k : ℝ) - 1) ∂P.law) < ⊤ ∧
  Tendsto (fun N : ℕ => moment β k s N /
    (N : ℝ) ^ (2 * k ^ (2 : ℕ) * s ^ (2 : ℕ) / β - k + 1)) atTop
    (𝓝 (momentCoefficient β k s *
      (∫⁻ ω, (∫⁻ x : ℝ, ENNReal.ofReal (‖ζ ω (x : ℂ)‖ ^ (2 * s))) ^ ((k : ℝ) - 1) ∂P.law).toReal))  := by
  exact @PaperComparator.theorem1_7_integer β s k hβ hs hcrit P ζ hP hζ

theorem theorem1_7_real (β s k : ℝ) (hβ : 0 < β) (hs : 0 < s) (hk : 1 ≤ k)
    (hfirst : β < 2 * s ^ (2 : ℕ) * (2 * k - (⌈k⌉ : ℝ)))
    (hsecond : 1 < k → β < 4 * (⌈k - 1⌉ : ℝ) *
      (k - (⌈k - 1⌉ : ℝ)) * s ^ (2 : ℕ))
    (P : PhaseModel) (ζ : P.Sample → ℂ → ℂ)
    (hP : IsPhaseModel P β (k * s)) (hζ : IsZeta P ζ) :
  (∫⁻ ω, (∫⁻ x : ℝ, ENNReal.ofReal (‖ζ ω (x : ℂ)‖ ^ (2 * s))) ^ (k - 1) ∂P.law) < ⊤ ∧
  Tendsto (fun N : ℕ => moment β k s N /
    (N : ℝ) ^ (2 * k ^ (2 : ℕ) * s ^ (2 : ℕ) / β - k + 1)) atTop
    (𝓝 (momentCoefficient β k s *
      (∫⁻ ω, (∫⁻ x : ℝ, ENNReal.ofReal (‖ζ ω (x : ℂ)‖ ^ (2 * s))) ^ (k - 1) ∂P.law).toReal))  := by
  exact @PaperComparator.theorem1_7_real β s k hβ hs hk hfirst hsecond P ζ hP hζ

theorem theorem1_8 (β : ℝ) (m : ℕ) (hm : 0 < m) (hβ : 0 < β)
    (S P : PhaseModel) (ζ : P.Sample → ℂ → ℂ)
    (hS : IsPhaseModel S β 0) (hP : IsPhaseModel P β ((m : ℝ) * β / 2))
    (hζ : IsZeta P ζ) :
  (Measurable (density hm P ζ β) ∧
    (∀ x, 0 ≤ density hm P ζ β x) ∧
    (∀ (σ : Equiv.Perm (Fin m)) (x : Fin m → ℝ),
      density hm P ζ β (x ∘ σ) = density hm P ζ β x) ∧
    ∀ A : Fin m → Set ℝ, (∀ j, MeasurableSet (A j)) →
      Pairwise (fun i j => Disjoint (A i) (A j)) →
      (∫⁻ ω, (∏ j, (phasePoints S ω ∩ A j).encard.toENNReal) ∂S.law) =
        ∫⁻ x in Set.pi Set.univ A, ENNReal.ofReal (density hm P ζ β x)) ∧
  (∃ C : ℝ, 0 < C ∧ ∀ x, density hm P ζ β x ≤ C) ∧
  (∀ x, Integrable (zetaWeight hm P ζ β x) P.law) ∧
  Continuous (fun x => ∫ ω, zetaWeight hm P ζ β x ω ∂P.law) ∧
  ∀ x, 0 < ∫ ω, zetaWeight hm P ζ β x ω ∂P.law  := by
  exact @PaperComparator.theorem1_8 β m hm hβ S P ζ hS hP hζ

theorem theorem2_11
    (β δ : ℝ) (hβ : 0 < β) (hδ : 0 < δ) (ℓ : ℕ) (r : Fin ℓ → ℝ)
    (hr : ∀ j, 0 ≤ r j) (hs : (∑ j, r j) ≤ 2 * δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 0 < N → ∀ x : Fin ℓ → ℝ,
      (∫⁻ θ, ENNReal.ofReal (∏ j, ‖scaledQ θ (x j : ℂ)‖ ^ (r j)) ∂jacobiLaw β δ N) ≤
        ENNReal.ofReal (C * (
          (∏ j, (1 + (scaledChord N (x j) 0) ^ ((2 * δ - ∑ i, r i) * r j / β))⁻¹) *
          (∏ i, ∏ j, if i < j then (1 + (scaledChord N (x i) (x j)) ^ (r i * r j / β))⁻¹
            else 1)))  := by
  exact @PaperComparator.theorem2_11 β δ hβ hδ ℓ r hr hs

theorem phase_exists (β δ : ℝ) (hβ : 0 < β) (hδ : 0 ≤ δ) :
    ∃ P : PhaseModel, IsPhaseModel P β δ  := by
  exact @PaperComparator.phase_exists β δ hβ hδ

theorem phase_count_law_unique (β δ : ℝ) (hβ : 0 < β) (hδ : 0 ≤ δ)
    (P Q : PhaseModel) (hP : IsPhaseModel P β δ) (hQ : IsPhaseModel Q β δ)
    (m : ℕ) (A : Fin m → Set ℝ) (hA : ∀ j, MeasurableSet (A j)) :
    Measure.map (fun ω j => pointCount P (A j) ω) P.law =
      Measure.map (fun ω j => pointCount Q (A j) ω) Q.law  := by
  exact @PaperComparator.phase_count_law_unique β δ hβ hδ P Q hP hQ m A hA

theorem zeta_exists (β δ : ℝ) (hβ : 0 < β) (hδ : 0 < δ) :
    ∃ (P : PhaseModel) (ζ : P.Sample → ℂ → ℂ), IsPhaseModel P β δ ∧
      Measurable (Function.uncurry ζ) ∧
      ∀ᵐ ω ∂P.law, (0 : ℝ) ∉ phasePoints P ω ∧ Differentiable ℂ (ζ ω) ∧
        TendstoLocallyUniformly (fun R : ℝ => truncatedZeta P ω R) (ζ ω) atTop ∧
        ζ ω 0 = 1 ∧ ζ ω ⁻¹' {0} = Complex.ofReal '' phasePoints P ω  := by
  exact @PaperComparator.zeta_exists β δ hβ hδ

theorem corollary1_9 {β : ℝ} (hβ : 0 < β) {m : ℕ} (hm : 0 < m)
    {P : PhaseModel} {ζ : P.Sample → ℂ → ℂ}
    (hP : IsPhaseModel P β ((m : ℝ) * β / 2)) (hζ : IsZeta P ζ) (a : ℝ) :
    Tendsto (fun x : Fin m → ℝ =>
      density hm P ζ β x / (∏ i, ∏ j, if i < j then |x i - x j| ^ β else 1))
      (𝓝[{x : Fin m → ℝ | Function.Injective x}] (fun _ => a))
      (𝓝 (correlationCoefficient β m))  := by
  exact @PaperComparator.corollary1_9 β hβ m hm P ζ hP hζ a

theorem corollary2_12 (β δ : ℝ) (hβ : 0 < β) (hδ : 0 < δ) :
    ∃ (P : PhaseModel) (ξ : P.Sample → ℂ → ℂ)
      (angles : (N : ℕ) → P.Sample → Angles N),
      IsPhaseModel P β δ ∧
      (∀ N, 0 < N → MeasurePreserving (angles N) P.law (jacobiLaw β δ N)) ∧
      Measurable (Function.uncurry ξ) ∧
      (∀ᵐ ω ∂P.law, Differentiable ℂ (ξ ω)) ∧
      (∀ᵐ ω ∂P.law, TendstoLocallyUniformly
        (fun N : ℕ => centredQ (angles N ω)) (ξ ω) atTop) ∧
      (∀ᵐ ω ∂P.law, ξ ω ⁻¹' {0} = Complex.ofReal '' phasePoints P ω) ∧
      ∀ (ℓ : ℕ) (r : Fin ℓ → ℝ), (∀ j, 0 ≤ r j) → (∑ j, r j) ≤ 2 * δ →
        ∃ C : ℝ, 0 < C ∧ ∀ x : Fin ℓ → ℝ,
          (∫⁻ ω, ENNReal.ofReal (∏ j, ‖ξ ω (x j : ℂ)‖ ^ r j) ∂P.law) ≤
            ENNReal.ofReal (C *
              ((∏ j, (1 + |x j| ^ ((2 * δ - ∑ i, r i) * r j / β))⁻¹) *
              (∏ i, ∏ j, if i < j then (1 + |x i - x j| ^ (r i * r j / β))⁻¹ else 1)))  := by
  exact @PaperComparator.corollary2_12 β δ hβ hδ

end SineBetaMom.ReleaseChecks

#print axioms PaperComparator.theorem1_7_integer
#print axioms PaperComparator.theorem1_7_real
#print axioms PaperComparator.theorem1_8
#print axioms PaperComparator.theorem2_11
#print axioms PaperComparator.phase_exists
#print axioms PaperComparator.phase_count_law_unique
#print axioms PaperComparator.zeta_exists
#print axioms PaperComparator.corollary1_9
#print axioms PaperComparator.corollary2_12
