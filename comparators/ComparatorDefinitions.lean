import SineBetaMom.Constants
import SineBetaMom.Processes

open Filter MeasureTheory Set SineBetaMom
open scoped BigOperators ENNReal Topology

namespace PaperComparator

noncomputable def momentCoefficient (β k s : ℝ) : ℝ :=
  (2 * Real.pi) ^ (1 - k) *
  Real.exp (specialY β (1 + 2 * (k * s) - β / 2) -
    2 * specialY β (1 + k * s - β / 2) + specialY β (1 - β / 2))

noncomputable def correlationCoefficient (β : ℝ) (m : ℕ) : ℝ :=
  Real.Gamma (1 + β / 2) ^ m *
    ((2 : ℝ) ^ ((m : ℝ) * (β / 2 - 1)) /
      (Real.pi ^ m * β ^ (β * (m : ℝ) / 2)) *
      Real.exp (specialY β (1 + β * ((m : ℝ) - 1 / 2)) -
        2 * specialY β (1 + β / 2 * ((m : ℝ) - 1)) + specialY β (1 - β / 2)))

noncomputable def zetaWeight {m : ℕ} (hm : 0 < m) (P : PhaseModel)
    (ζ : P.Sample → ℂ → ℂ) (β : ℝ) (x : Fin m → ℝ) (ω : P.Sample) : ℝ :=
  ∏ j ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m), ‖ζ ω ((x j - x ⟨0, hm⟩ : ℝ) : ℂ)‖ ^ β

noncomputable def density {m : ℕ} (hm : 0 < m) (P : PhaseModel)
    (ζ : P.Sample → ℂ → ℂ) (β : ℝ) (x : Fin m → ℝ) : ℝ :=
  correlationCoefficient β m *
    (∏ i, ∏ j, if i < j then |x i - x j| ^ β else 1) *
    (∫ ω, zetaWeight hm P ζ β x ω ∂P.law)

end PaperComparator
