module

public import SpontaneousStochasticity.BlockExpansion.LocalAnalysis.Caccioppoli
import SpontaneousStochasticity.BlockExpansion.LocalAnalysis.Smoothing
import SpontaneousStochasticity.BlockExpansion.LocalAnalysis.Product
import SpontaneousStochasticity.Perturb.HolderCalculus

/-! # Cutoff energy and smooth skew perturbation estimates after Lemma 4.11 -/

public section

namespace SpontaneousStochasticity.BlockExpansion

open MeasureTheory Homogenization Pairing LocalAnalysis
open scoped ENNReal

/-- The three estimates following Lemma 4.11. The constant depends only on
the dimension and the chosen kernel, uniformly over both cube scales. -/
theorem smoothSkew : smoothSkewStmt := by
  intro d hd ζ hζ
  have hd' : 1 ≤ d := by omega
  obtain ⟨C, hC, hs⟩ := smoothing hd' hζ
  refine ⟨max ((d : ℝ) ^ 4) C, hC.trans_le (le_max_right ..), ?_⟩
  intro m k z β hb hb' H hH _ U N
  constructor
  · intro w hw b hmem
    refine (load_product hd' m k z hb hb' hH w hw b hmem).trans ?_
    exact mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))) le_rfl) le_rfl
  · intro w hw x hsub V g D
    have ht : pairingHolderSeminormOn V (1 - β) w.toFun < ∞ :=
      lt_of_le_of_lt (Perturb.perturb_holder_mono (hsub.trans subset_closure)) hw
    obtain ⟨hg, hf⟩ := hs m x hb hb' hH w hsub ht
    exact ⟨hg.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right ..)) le_rfl),
      hf.trans (mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))) le_rfl) le_rfl)⟩

end SpontaneousStochasticity.BlockExpansion
