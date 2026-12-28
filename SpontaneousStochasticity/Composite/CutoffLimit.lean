module

public import SpontaneousStochasticity.Grad.CutoffConductivity
import SpontaneousStochasticity.Grad.MeanDefect
import SpontaneousStochasticity.Grad.AdjointField
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-! # The effective scalar and the vanishing mean defect of a cutoff -/

public section

namespace SpontaneousStochasticity.Composite

open Filter MeasureTheory SpontaneousStochasticity.Grad
open scoped Topology

/-- At every cutoff, the coefficient and its adjoint have the effective
diffusivity and both mean defects tend to zero. -/
theorem cutoff_effectiveConductivity_and_defect_limit {d : ℕ} {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (m : ℤ) (ν : {v : ℝ // 0 < v}) :
    let hκ := Blocks.retainedShellSum_cutoff_isStationarySkewField hP m
    let μ := shellSkewCoeffLaw P ν.1 hκ
    let μt := shellSkewCoeffLaw P ν.1 (stationarySkewField_neg hκ)
    (shellEffectiveConductivity μ = (effectiveDiffusivity P hP m ν : ℝ) ∧
      Tendsto (shellMeanDefect μ) atTop (𝓝 0)) ∧
    (shellEffectiveConductivity μt = (effectiveDiffusivity P hP m ν : ℝ) ∧
      Tendsto (shellMeanDefect μt) atTop (𝓝 0)) := by
  intro hκ μ μt
  have he := retainedCutoff_shellEffectiveConductivity_eq hP m ν
  change shellEffectiveConductivity μ = _ at he
  have hlim : Tendsto (shellMeanDefect μ) atTop (𝓝 0) := by
    have hnat : Tendsto (fun n : ℕ => shellMeanDefect μ (n : ℤ)) atTop (𝓝 0) :=
      retainedCutoff_meanDefect_nat_tendsto_zero hP m ν
    rw [tendsto_def] at hnat ⊢
    intro S hS
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hnat S hS)
    exact eventually_atTop.mpr ⟨(N : ℤ), fun n hn => by
      have hcast : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg
        ((Int.natCast_nonneg N).trans hn)
      have h := hN n.toNat (by exact_mod_cast hcast.symm ▸ hn)
      simpa only [Set.mem_preimage, hcast] using h⟩
  have heAdj := (shell_meanDefect_adjoint ν.1 hκ m).1
  have hEq : shellMeanDefect μt = shellMeanDefect μ := funext fun n =>
    (shell_meanDefect_adjoint ν.1 hκ n).2
  exact ⟨⟨he, hlim⟩, ⟨heAdj.trans he, hEq ▸ hlim⟩⟩

end SpontaneousStochasticity.Composite
