module

public import SpontaneousStochasticity.Chain.Budget
public import SpontaneousStochasticity.Localexit.ComparisonEvent
import SpontaneousStochasticity.Shell.Actions
import Algsuperdiff.Section3.Cutoff.LawTransport
import Algsuperdiff.Section3.Provider.Stream.ShellBounds
import Algsuperdiff.Section3.Provider.BadEvents.SupMeasurability
import Algsuperdiff.Section5.Support.ZeroTraceSupNorm

/-! # The unweighted derivative norms on a larger comparison cube -/

public section

namespace SpontaneousStochasticity.Chain

open Homogenization MeasureTheory
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section3.Provider.Stream
open Algsuperdiff.Section5.Support
open SpontaneousStochasticity.Localexit SpontaneousStochasticity.CoarseObservables
open scoped ENNReal

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- The sum of the two derivative norms of a shell on the cube of side (3^l). -/
@[expose] noncomputable def chainShellSize (l : ℤ) (y : Vec d) (j : ShellField d) : ℝ :=
  localCubeDerivNorm l (ShellField.translate y j) +
    localCubeSecondDerivNorm l (ShellField.translate y j)

theorem chainShellSize_zero (y : Vec d) (j : ShellField d) :
    chainShellSize 0 y j = localexitShellSize y j := rfl

theorem measurable_chainShellSize (l : ℤ) (y : Vec d) : Measurable (chainShellSize l y) :=
  ((measurable_localCubeDerivNorm l).comp
    (ShellField.measurable_translate y)).add
  ((measurable_localCubeSecondDerivNorm l).comp
    (ShellField.measurable_translate y))

theorem measurable_chainShellSize_local (l : ℤ) (y : Vec d) :
    Measurable[ShellField.lihLocalSigma (closedCubeAt y l)] (chainShellSize l y) :=
  (Provider.BadEvents.measurable_localCubeDerivNorm_translate_lihLocalSigma l y
    (closedCubeAt_eq_closedBall y l).ge).add
  (Provider.BadEvents.measurable_localCubeSecondDerivNorm_translate_lihLocalSigma l y
    (closedCubeAt_eq_closedBall y l).ge)

private theorem chainShellSize_scaling_le (hd : 1 ≤ d) {l : ℤ} (hl : 0 ≤ l) (gamma : ℝ) (j : ShellField d) :
    chainShellSize l 0 (ShellField.triadicScale gamma l j) ≤
      (3 : ℝ) ^ ((gamma - 1) * (l : ℝ)) * ShellField.j2Observable d j := by
  rw [chainShellSize, ShellField.translate_zero, localCubeDerivNorm_triadicScale,
    localCubeSecondDerivNorm_triadicScale, sub_self, localCubeDerivNorm_zero,
    localCubeSecondDerivNorm_zero]
  have hcast : 0 ≤ (l : ℝ) := by exact_mod_cast hl
  have hfactor : (3 : ℝ) ^ ((gamma - 2) * (l : ℝ)) ≤
      (3 : ℝ) ^ ((gamma - 1) * (l : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right (by linarith) hcast)
  calc
    _ ≤ (3 : ℝ) ^ ((gamma - 1) * (l : ℝ)) *
        (ShellField.unitCubeDerivNorm j + ShellField.unitCubeSecondDerivNorm j) := by
      rw [mul_add]
      exact add_le_add_right
        (mul_le_mul_of_nonneg_right hfactor (ShellField.unitCubeSecondDerivNorm_nonneg j)) _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (unitCubeDerivNorm_add_unitCubeSecondDerivNorm_le_j2Observable hd j) (by positivity)

/-- The (J2) tail holds for the translated derivative sum in the units of
its own shell. The probability bound retains the (J2) normalization. -/
theorem chainShellSize_tail (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (l : ℤ) (hl : 0 ≤ l) (y : Vec d) (t : ℝ) (ht : 1 ≤ t) :
    P.toMeasure.real
        {j | (3 : ℝ) ^ ((gamma - 1) * (l : ℝ)) * t < chainShellSize l y (j l)} ≤
      Real.exp (-(t ^ 2)) := by
  let M := cutoffABKModel P hP nu
  have hd : 1 ≤ d := (by decide : 1 ≤ 2).trans M.shellPrefix.dimension
  let E := {u : ShellField d | (3 : ℝ) ^ ((gamma - 1) * (l : ℝ)) * t < chainShellSize l 0 u}
  have hE : MeasurableSet E := measurableSet_lt measurable_const (measurable_chainShellSize l 0)
  have heq : P.toMeasure {j | (3 : ℝ) ^ ((gamma - 1) * (l : ℝ)) * t < chainShellSize l y (j l)} =
      (ShellField.shellMarginalLaw P l).toMeasure E := by
    let B := (fun j : ShellSequence d => j l) ⁻¹' E
    have hB : MeasurableSet B := hE.preimage (ShellField.measurable_shellCoordinate l)
    rw [show (ShellField.shellMarginalLaw P l).toMeasure E =
      Measure.map (fun j : ShellSequence d => j l) P.toMeasure E from rfl,
      Measure.map_apply (ShellField.measurable_shellCoordinate l) hE]
    have hme := Shell.measurePreserving_translate hP y
    have hb := congrArg (fun μ : Measure (ShellSequence d) => μ B) hme.map_eq
    rw [Measure.map_apply hme.measurable hB] at hb
    convert hb using 2
    ext j
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, B, E, chainShellSize,
      ShellField.translateSequence_apply, ShellField.translate_zero]
  have hmap := congrArg ProbabilityMeasure.toMeasure (Shell.marginal_scaling hP l)
  change (ShellField.shellMarginalLaw P l).toMeasure =
    Measure.map (ShellField.triadicScale gamma l) (ShellField.zeroShellLaw P).toMeasure at hmap
  have hsub : (ShellField.triadicScale gamma l) ⁻¹' E ⊆ {j | t < ShellField.j2Observable d j} := by
    intro j hj
    have hval := chainShellSize_scaling_le hd hl gamma j
    exact (mul_lt_mul_iff_right₀ (by positivity : 0 < (3 : ℝ) ^ ((gamma - 1) * (l : ℝ)))).mp
      ((show _ < _ from hj).trans_le hval)
  rw [Measure.real, heq, hmap, Measure.map_apply (ShellField.measurable_triadicScale gamma l) hE]
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)).trans ?_
  have h := zeroShell_j2Observable_gaussian_tail M t ht
  have h' := ENNReal.toReal_mono (ENNReal.ofReal_ne_top) h
  rwa [ENNReal.toReal_ofReal (Real.exp_pos _).le] at h'

/-- The probability bound for the large-shell derivative test on any cover cube. -/
theorem chainShellSize_large_tail (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) {l : ℕ} (hl : 1 ≤ l) (y : Vec d) (a eps : ℝ)
    (hg : 0 < gamma ∧ gamma ≤ 1 / 32) (ht : 1 ≤ a * eps * (Real.sqrt gamma)⁻¹) :
    P.toMeasure.real {j | a * eps * (Real.sqrt gamma)⁻¹ * (3 : ℝ) ^ (-(l : ℝ) / 8) <
      chainShellSize (l : ℤ) y (j (l : ℤ))} ≤ chainLargeShellFailure gamma a eps l := by
  let θ := a * eps * (Real.sqrt gamma)⁻¹
  let b := (3 : ℝ) ^ ((7 / 8 - gamma) * (l : ℝ))
  have hb : 1 ≤ b := Real.one_le_rpow (by norm_num) (by
    apply mul_nonneg _ (Nat.cast_nonneg _)
    linarith only [hg.2])
  have ht' : 1 ≤ θ * b := one_le_mul_of_one_le_of_one_le ht hb
  have h := chainShellSize_tail hP nu (l : ℤ) (by omega) y (θ * b) ht'
  push_cast at h
  have harg : (3 : ℝ) ^ ((gamma - 1) * (l : ℝ)) * (θ * b) =
      θ * (3 : ℝ) ^ (-(l : ℝ) / 8) := by
    rw [mul_left_comm, show b = (3 : ℝ) ^ ((7 / 8 - gamma) * (l : ℝ)) from rfl,
      ← Real.rpow_add (by norm_num)]
    congr 2
    ring
  have hsq : (θ * b) ^ 2 =
      a ^ 2 * eps ^ 2 * gamma⁻¹ * (3 : ℝ) ^ ((7 / 4 - 2 * gamma) * (l : ℝ)) := by
    have hθ : θ ^ 2 = a ^ 2 * eps ^ 2 * gamma⁻¹ := by
      dsimp only [θ]
      rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt hg.1.le]
    have hb' : b ^ 2 = (3 : ℝ) ^ ((7 / 4 - 2 * gamma) * (l : ℝ)) := by
      rw [show b = (3 : ℝ) ^ ((7 / 8 - gamma) * (l : ℝ)) from rfl,
        ← Real.rpow_mul_natCast (by norm_num)]
      congr 1
      push_cast
      ring
    rw [mul_pow, hθ, hb']
  rw [harg, hsq] at h
  exact h

end SpontaneousStochasticity.Chain
