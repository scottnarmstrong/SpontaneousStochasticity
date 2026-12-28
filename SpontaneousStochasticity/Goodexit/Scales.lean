module

public import Algsuperdiff.Section5.Support.AuxiliaryScale
public import Algsuperdiff.Section5.Support.LengthTimeScale

/-!
# Scales for fast cube exits

The exit profile and the diffusive time in Section 3 of the paper are the
existing ABK scales. The equations below express them in the paper's notation.
-/

public section

namespace SpontaneousStochasticity.Goodexit

open Algsuperdiff.Section5.Support

/-- At side length (3^n), the diffusive time is the squared side length
divided by the effective diffusivity profile. -/
theorem exit_diffusive_time_eq (nu cstar gamma : ℝ) (n : ℤ) :
    lengthTimeScale nu cstar gamma ((3 : ℝ) ^ n) =
      ((3 : ℝ) ^ n) ^ (2 : ℕ) /
        Real.sqrt (nu ^ (2 : ℕ) + cstar / gamma * (3 : ℝ) ^ (2 * gamma * (n : ℝ))) := by
  rw [lengthTimeScale, effectiveDiffusivity_three_zpow, div_eq_mul_inv cstar gamma]

end SpontaneousStochasticity.Goodexit
