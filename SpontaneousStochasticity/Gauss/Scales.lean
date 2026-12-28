module

public import SpontaneousStochasticity.Interfaces.Gauss
import Mathlib.Data.Int.Log

/-! # Triadic observation scale -/

public section

namespace SpontaneousStochasticity.Gauss

open scoped NNReal

/-- At each positive observation time the inviscid spreading length lies in a
unique half-open triadic interval. -/
theorem gaussianTimeScaleExistsUnique : Interfaces.Gauss.gaussianTimeScaleExistsUniqueStmt := by
  intro gamma cstar hg hcstar t ht
  let R := inviscidSpreadingLength hg hcstar t
  have hbase : 0 < Real.sqrt (cstar / gamma) * (t : ℝ) :=
    mul_pos (Real.sqrt_pos.2 (div_pos hcstar hg.1)) (by exact_mod_cast ht)
  have hR : 0 < R := Real.rpow_pos_of_pos hbase _
  have hthree : 1 < (3 : ℕ) := by decide
  refine ⟨Int.log 3 R, ⟨Int.zpow_log_le_self hthree hR,
    Int.lt_zpow_succ_log_self hthree R⟩, ?_⟩
  intro m hm
  have hl := (Int.zpow_le_iff_le_log hthree hR).1 hm.1
  have hu := (Int.lt_zpow_iff_log_lt hthree hR).1 hm.2
  omega

end SpontaneousStochasticity.Gauss
