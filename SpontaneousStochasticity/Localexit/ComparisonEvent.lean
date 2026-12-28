module

public import SpontaneousStochasticity.Localexit.LowShellEvent
public import SpontaneousStochasticity.Localexit.ShellSize
public import SpontaneousStochasticity.CoarseObservables.Model
import Algsuperdiff.Frozen.Section5.InjectionInLInftyV2

/-! # The common local comparison event for all finite upper cutoffs -/

public section

namespace SpontaneousStochasticity.Localexit

open Algsuperdiff.Section3 Algsuperdiff.Section5.Support
open Homogenization MeasureTheory SpontaneousStochasticity.CoarseObservables
open scoped ENNReal

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- The event in the comparison display, with a nonnegative derivative series
over the shell levels (0,1,2,\ldots). -/
@[expose] noncomputable def localexitComparisonEvent (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (Creg a₀ : ℝ) (y : Vec d) (eps : ℝ) :
    Set (ShellSequence d) :=
  localexitLowShellEvent (cutoffABKModel P hP nu) Creg y eps ∩
    {j | localexitShellSum y j ≤ ENNReal.ofReal (a₀ * eps * (Real.sqrt gamma)⁻¹)}

theorem measurableSet_localexitComparisonEvent (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (Creg a₀ : ℝ) (y : Vec d) (eps : ℝ) :
    MeasurableSet (localexitComparisonEvent hP nu Creg a₀ y eps) :=
  ((Shell.restrictionSigma_le_ambient _ _) _
    (measurableSet_localexitLowShellEvent _ _ _ _)).inter
    (measurableSet_le (measurable_localexitShellSum y) measurable_const)

/-- The derivative budget supplies the large-scale event in Proposition 5.1. -/
theorem mem_localexitInjectionEvents (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (Creg a₀ : ℝ) (y : Vec d) (eps : ℝ)
    (omega : Cutoff.CutoffSample d)
    (h : omega.1 ∈ localexitComparisonEvent hP nu Creg a₀ y eps) :
    let M := cutoffABKModel P hP nu
    omega ∈ goodCubeEvent M Creg 0 y eps ∩
      largeScaleEvent M 0 y (a₀ * eps * (Real.sqrt gamma)⁻¹) :=
  ⟨(mem_localexitLowShellEvent_iff _ _ _ _ omega).mp h.1,
    mem_largeScaleEvent_of_localexitShellSum_le _ _ omega _ h.2⟩

/-- Finite-cutoff injection on the paper's event, with all scale factors equal to one. -/
theorem localexit_finiteCutoffComparison (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar)
    (Creg : ℝ) (hCreg : 0 < Creg) :
    ∃ gamma₀ C : ℝ, 0 < gamma₀ ∧ 0 < C ∧
      ∀ {gamma : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
        (hP : ShellLaw d gamma cstar P), gamma ≤ gamma₀ →
        ∀ (nu : {v : ℝ // 0 < v}) (eps : ℝ), eps ∈ Set.Ioc (0 : ℝ) (1 / 4) →
        ∀ (y : Vec d) (g : Vec d → Vec d) (omega : Cutoff.CutoffSample d),
          omega.1 ∈ localexitComparisonEvent hP nu Creg C⁻¹ y eps →
          ∀ m : ℤ, 0 ≤ m → ∀ u v : H1Function (cubeSetAt y 0),
            IsDirichletSolutionAt ((Cutoff.coefficientCutoff nu.1 m omega).toCoeffField) y 0 u g →
            IsDirichletSolutionAt
              (fun _ => (effectiveDiffusivity P hP 0 nu : ℝ) • (1 : Mat d)) y 0 v g →
            ENNReal.ofReal (effectiveDiffusivity P hP 0 nu : ℝ) *
                eLpNorm (fun x => u.toFun x - v.toFun x) ⊤ (volume.restrict (cubeSetAt y 0)) ≤
              ENNReal.ofReal (C * eps) * holderSeminormOn (cubeSetAt y 0) (1 / 2) g := by
  obtain ⟨gamma₀, C, hgamma₀, hC, hinj⟩ :=
    Algsuperdiff.Frozen.Section5.injection_in_L_infty_v2 d cstar hcstar Creg hCreg
  refine ⟨gamma₀, C, hgamma₀, hC, ?_⟩
  intro gamma P hP hg nu eps hep y g omega hevent m hm u v hu hv
  let M := cutoffABKModel P hP nu
  have he := mem_localexitInjectionEvents hP nu Creg C⁻¹ y eps omega hevent
  have h := (hinj M (cutoffABKModel_cstar P hP nu) hg eps hep 0 y g omega he m hm u v hu hv).1
  have hscale : Real.rpow 3 0 = 1 := Real.rpow_zero _
  simpa only [Int.cast_zero, neg_zero, zero_div, hscale, mul_one, effectiveDiffusivity_eq_sigmaBar]
    using h

end SpontaneousStochasticity.Localexit
