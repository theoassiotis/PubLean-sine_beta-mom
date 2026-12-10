/- Documentation comments modified for this distribution. -/
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.Frozen.LeadingCoefficient

/-! definition from equation (15), arXiv:2011.10323v3. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace CBetaE.Continuous

def admissible (k q : ℕ) : Set ℝ :=
  {beta | ∃ hb : 0 < beta, leadingCoefficient k q beta hb < ⊤}

end CBetaE.Continuous

end
