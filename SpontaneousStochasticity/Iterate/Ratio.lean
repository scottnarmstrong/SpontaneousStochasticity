module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring

/-! # The diffusivity ratio at the activation scale -/

public section

namespace SpontaneousStochasticity.Iterate

/-- The inviscid profile is geometric on the triadic scales. -/
theorem rate_inviscid_profile (D gamma : ℝ) (a m : ℤ) :
    D * (3 : ℝ) ^ (gamma * (m : ℝ)) =
      (3 : ℝ) ^ (gamma * ((m - a : ℤ) : ℝ)) * (D * (3 : ℝ) ^ (gamma * (a : ℝ))) := by
  rw [← mul_left_comm, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
  congr 2
  push_cast
  ring

end SpontaneousStochasticity.Iterate
