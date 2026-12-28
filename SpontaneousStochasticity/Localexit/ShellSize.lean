module

public import SpontaneousStochasticity.Statements.Defs.ShellSequence
public import Algsuperdiff.Section3.Provider.Stream.ShellDerivativeControl
public import Algsuperdiff.Section5.Support.SiteFamilyFive
import Algsuperdiff.Section3.Provider.BadEvents.SupMeasurability

/-! # The sum of the first and second derivative norms on a unit cube -/

public section

namespace SpontaneousStochasticity.Localexit

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section3.Provider.Stream Algsuperdiff.Section4.Support
open Algsuperdiff.Section5.Support Homogenization MeasureTheory
open scoped ENNReal

variable {d : ℕ}

/-- The quantity (h_ell(U)) of §9.2, applied to a single shell on (U=y+square_0). -/
@[expose] noncomputable def localexitShellSize (y : Vec d) (j : ShellField d) : ℝ :=
  localCubeDerivNorm 0 (ShellField.translate y j) +
    localCubeSecondDerivNorm 0 (ShellField.translate y j)

theorem localexitShellSize_nonneg (y : Vec d) (j : ShellField d) :
    0 ≤ localexitShellSize y j :=
  add_nonneg (localCubeDerivNorm_nonneg _ _) (localCubeSecondDerivNorm_nonneg _ _)

theorem measurable_localexitShellSize (y : Vec d) : Measurable (localexitShellSize y) :=
  ((measurable_localCubeDerivNorm 0).comp (ShellField.measurable_translate y)).add
    ((measurable_localCubeSecondDerivNorm 0).comp (ShellField.measurable_translate y))

/-- The derivative sum is measurable for the shell information of the closed cube. -/
theorem measurable_localexitShellSize_lihLocalSigma (y : Vec d) :
    Measurable[ShellField.lihLocalSigma (closedCubeAt y 0)] (localexitShellSize y) := by
  have h : Metric.closedBall y ((1 / 2 : ℝ) * (3 : ℝ) ^ (0 : ℤ)) ⊆ closedCubeAt y 0 :=
    (closedCubeAt_eq_closedBall y 0).ge
  exact (Provider.BadEvents.measurable_localCubeDerivNorm_translate_lihLocalSigma 0 y h).add
    (Provider.BadEvents.measurable_localCubeSecondDerivNorm_translate_lihLocalSigma 0 y h)

/-- The nonnegative series in the large-shell condition. -/
@[expose] noncomputable def localexitShellSum (y : Vec d) (j : ShellSequence d) : ℝ≥0∞ :=
  ∑' l : ℕ, ENNReal.ofReal (localexitShellSize y (j (l : ℤ)))

theorem measurable_localexitShellSum (y : Vec d) : Measurable (localexitShellSum y) :=
  Measurable.tsum fun l => ENNReal.measurable_ofReal.comp
    ((measurable_localexitShellSize y).comp (measurable_pi_apply (l : ℤ)))

/-- At scale zero the unweighted derivative sum bounds the ABK large-scale gauge. -/
theorem mem_largeScaleEvent_of_localexitShellSum_le (M : ABKModel d) (y : Vec d)
    (omega : Cutoff.CutoffSample d) (theta : ℝ)
    (h : localexitShellSum y omega.1 ≤ ENNReal.ofReal theta) :
    omega ∈ largeScaleEvent M 0 y theta := by
  rw [mem_largeScaleEvent_iff_tsum]
  refine (ENNReal.tsum_le_tsum fun l => ENNReal.ofReal_le_ofReal ?_).trans h
  simp only [largeScaleShellTerm, Int.cast_zero, mul_zero, one_mul, zero_add,
    shellW1InfGradNorm, neg_zero, zpow_zero, localexitShellSize]
  rw [show Real.rpow 3 0 = 1 from Real.rpow_zero _, one_mul]
  exact max_le (le_add_of_nonneg_left (localCubeDerivNorm_nonneg _ _))
    (le_add_of_nonneg_right (localCubeSecondDerivNorm_nonneg _ _))

end SpontaneousStochasticity.Localexit
