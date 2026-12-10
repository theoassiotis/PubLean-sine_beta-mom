/- Documentation comments modified for this distribution. -/
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.ContinuousCoefficient

/-! # A collision-boundary limitation of the literal Lemma 3.2 statement

The ENNReal representative deliberately fixes values at collisions.
Its integral is independent of those values, but arbitrary pointwise claims
on the collision set require separate checking.
-/

@[expose] public section

open scoped ENNReal

namespace CBetaE.Continuous

theorem collapsed_branchingDensity_half :
    branchingDensity (1 / 2) (by norm_num) (fun _ : Fin 1 => (0 : ℝ))
      (fun _ : Fin 2 => (0 : ℝ)) = 0 := by
  norm_num [branchingDensity, Fin.prod_univ_succ, ENNReal.zero_rpow_def]

/-- Fully collapsed rows satisfy the weak interlacing premises, but comparison
across delta'=1/2 and delta=1 fails for the boundary representative. -/
theorem collapsed_branchingDensity_comparison_fails :
    Interlaces (fun _ : Fin 1 => (0 : ℝ)) (fun _ : Fin 2 => (0 : ℝ)) ∧
    ¬ (ENNReal.ofReal (Real.Gamma 1) ^ 1 *
        branchingDensity 1 (by norm_num) (fun _ : Fin 1 => (0 : ℝ)) (fun _ : Fin 2 => (0 : ℝ)) ≤
      ENNReal.ofReal (Real.Gamma (1 / 2)) ^ 1 *
        branchingDensity (1 / 2) (by norm_num) (fun _ : Fin 1 => (0 : ℝ)) (fun _ : Fin 2 => (0 : ℝ))) := by
  constructor
  · intro i; exact ⟨le_refl _, le_refl _⟩
  · rw [collapsed_branchingDensity_half, branchingDensity_one]
    norm_num [Real.Gamma_one]

end CBetaE.Continuous

end
