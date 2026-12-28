module

public import SpontaneousStochasticity.Gauss.Asymptotics
public import SpontaneousStochasticity.Gauss.Parameters

/-! # The amplitude of the normalized Brownian marginal -/

public section

namespace SpontaneousStochasticity.Gauss

open scoped NNReal

theorem gaussian_spreadingLength_pos {gamma cstar : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (hcstar : 0 < cstar)
    {t : ℝ≥0} (ht : 0 < t) : 0 < inviscidSpreadingLength hg hcstar t :=
  Real.rpow_pos_of_pos (mul_pos (Real.sqrt_pos.2 (div_pos hcstar hg.1))
    (by exact_mod_cast ht)) _

private theorem gaussian_spreadingLength_rpow {gamma cstar : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (hcstar : 0 < cstar) (t : ℝ≥0) :
    (inviscidSpreadingLength hg hcstar t) ^ (2 - gamma) =
      Real.sqrt (cstar / gamma) * (t : ℝ) := by
  let a := Real.sqrt (cstar / gamma) * (t : ℝ)
  have he : 0 < 2 - gamma := by linarith only [hg.2]
  change (a ^ (1 / (2 - gamma))) ^ (2 - gamma) = a
  rw [← Real.rpow_mul (by positivity : 0 ≤ a), div_mul_cancel₀ _ he.ne', Real.rpow_one]

end SpontaneousStochasticity.Gauss
