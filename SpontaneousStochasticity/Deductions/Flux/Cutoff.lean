module

public import SpontaneousStochasticity.Deductions.Flux.Viscosity
public import SpontaneousStochasticity.BlockExpansion.FluxTest.Main
import SpontaneousStochasticity.Grad.CutoffConductivity
import SpontaneousStochasticity.Grad.AnnealedAdjoint

/-! # Mean defect and response for the cutoff and its transpose -/

public section

namespace SpontaneousStochasticity.Deductions.Flux

open BlockExpansion Grad Homogenization MeasureTheory Filter
open scoped Topology ENNReal

/-- Lemma 4.2: mean response identity. -/
theorem meanDefectResponse : meanDefectResponseStmt := by
  intro d γ c P hP κ ρ hκ ν hν n e he
  exact shell_meanDefect_eq_expectedResponse hP hκ ν hν n e he

/-- Lemma 4.2: convergence of the mean defect at the cutoff for both signs. -/
theorem cutoffDefectLimit : cutoffDefectLimitStmt := by
  intro d γ c P hP m ν
  let hκ := Blocks.retainedShellSum_cutoff_isStationarySkewField hP m
  have hn := retainedCutoff_meanDefect_nat_tendsto_zero hP m ν
  have htoNat : Tendsto Int.toNat atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [eventually_ge_atTop (n : ℤ)] with z hz
    omega
  have hl : Tendsto (shellMeanDefect (shellSkewCoeffLaw P ν.1 hκ)) atTop (𝓝 0) := by
    refine (hn.comp htoNat).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℤ)] with z hz
    rw [Function.comp_apply, Int.toNat_of_nonneg hz]
  have hs := retainedCutoff_shellEffectiveConductivity_eq hP m ν
  refine ⟨⟨hs, hl⟩, ?_⟩
  rw [shellSkewCoeffLaw_neg_eq ν.1 hκ]
  exact ⟨hs, hl⟩

end SpontaneousStochasticity.Deductions.Flux
