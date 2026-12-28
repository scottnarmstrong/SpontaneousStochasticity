module

public import SpontaneousStochasticity.CoarseObservables.LocalCutoff
public import Algsuperdiff.Section5.Support.LocalizedLocality
import Algsuperdiff.Section5.Support.LocalizedFinite
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.UniformSpace.UniformEmbedding
import SpontaneousStochasticity.CoarseObservables.CutoffAgreement
import SpontaneousStochasticity.CoarseObservables.LocalCutoffProperties
import Algsuperdiff.Section5.Support.ZeroTraceSupNorm
import Algsuperdiff.Section5.Support.SiteFamilyFive

/-! # The raw low-shell comparison event on every shell sample -/

public section

namespace SpontaneousStochasticity.Localexit

open Algsuperdiff.Section3 Algsuperdiff.Section5.Support
open Homogenization MeasureTheory SpontaneousStochasticity.CoarseObservables
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ}

private theorem closure_localexitCube (y : Vec d) :
    closure (cubeSetAt y 0) = closedCubeAt y 0 :=
  (closure_cubeSetAt y 0).trans (closedCubeAt_eq_closedBall y 0).symm

private instance localexitCubeClosureCompact (y : Vec d) :
    CompactSpace (closure (cubeSetAt y 0)) := by
  rw [closure_cubeSetAt]
  exact isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)

private def closeLocalexitCube (y : Vec d) (x : closedCubeAt y 0) :
    closure (cubeSetAt y 0) :=
  ⟨x.1, (closure_localexitCube y).symm ▸ x.2⟩

private noncomputable def localexitCutoffCoeff (M : ABKModel d) (y : Vec d) (j : ShellSequence d) :
    ellipticCube M.nu y 0 := by
  let e : C(closedCubeAt y 0, closure (cubeSetAt y 0)) :=
    ⟨closeLocalexitCube y, continuous_subtype_val.subtype_mk _⟩
  refine ⟨ContinuousMap.const _ (M.nu • (1 : Mat d)) +
    (localCutoff (cubeSetAt y 0) 0 j).comp e, ?_⟩
  intro x
  have hs := localCutoff_skew (cubeSetAt y 0) 0 j (e x)
  have he (i k : Fin d) : localCutoff (cubeSetAt y 0) 0 j (e x) k i =
      -localCutoff (cubeSetAt y 0) 0 j (e x) i k := congrFun (congrFun hs i) k
  ext i k
  simp only [symmPart, ContinuousMap.add_apply, ContinuousMap.comp_apply,
    ContinuousMap.const_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [he]
  by_cases hik : i = k
  · subst k
    simp only [Matrix.one_apply]
    ring
  · simp only [Matrix.one_apply, ite_eq_right hik, ite_eq_right (Ne.symm hik)]
    ring

private theorem measurable_localexitCutoffCoeff (M : ABKModel d) (y : Vec d) :
    Measurable[Shell.lowerSigma 0 (cubeSetAt y 0)] (localexitCutoffCoeff M y) := by
  let e : C(closedCubeAt y 0, closure (cubeSetAt y 0)) :=
    ⟨closeLocalexitCube y, continuous_subtype_val.subtype_mk _⟩
  have h := measurable_localCutoff (show (cubeSetAt y 0).Nonempty from ⟨y, mem_cubeSetAt_self y 0⟩) 0
  have hc : Continuous (fun f : C(closure (cubeSetAt y 0), Mat d) =>
      ContinuousMap.const (closedCubeAt y 0) (M.nu • (1 : Mat d)) + f.comp e) :=
    continuous_const.add (ContinuousMap.continuous_precomp e)
  exact (hc.measurable.comp h).subtype_mk

/-- The two ABK tests (5.10) evaluated on the cutoff formed from the local restrictions. -/
noncomputable def localexitLowShellEvent (M : ABKModel d) (Creg : ℝ) (y : Vec d) (eps : ℝ) :
    Set (ShellSequence d) :=
  {j | fieldLocalizedError M 0 y (localexitCutoffCoeff M y j) ≤ ENNReal.ofReal eps} ∩
  {j | fieldLocalizedRegularity M 0 y (localexitCutoffCoeff M y j) ≤ ENNReal.ofReal (2 * Creg)}

/-- The low-shell event is measurable in the raw evaluation σ-algebra of the open cube. -/
theorem measurableSet_localexitLowShellEvent (M : ABKModel d) (Creg : ℝ) (y : Vec d)
    (eps : ℝ) :
    MeasurableSet[Shell.lowerSigma 0 (cubeSetAt y 0)] (localexitLowShellEvent M Creg y eps) := by
  have hA := measurable_localexitCutoffCoeff M y
  exact (measurableSet_le ((lowerSemicontinuous_fieldLocalizedError M 0 y).measurable.comp hA)
    measurable_const).inter
    (measurableSet_le ((lowerSemicontinuous_fieldLocalizedRegularity M 0 y).measurable.comp hA)
      measurable_const)

private theorem localexitCutoffCoeff_eq (M : ABKModel d) (y : Vec d) (omega : Cutoff.CutoffSample d) :
    localexitCutoffCoeff M y omega.1 =
      ⟨coefficientCutoffRestrict M.nu 0 (closedCubeAt y 0) omega,
        coefficientCutoffRestrict_mem_ellipticCube M 0 y 0 omega⟩ := by
  apply Subtype.ext
  ext x : 1
  unfold localexitCutoffCoeff coefficientCutoffRestrict
  change M.nu • (1 : Mat d) + localCutoff (cubeSetAt y 0) 0 omega.1 (closeLocalexitCube y x) =
    (Cutoff.coefficientCutoff M.nu 0 omega).toCoeffField x.1
  rw [localCutoff_eq_abk_cutoff]
  exact (Cutoff.coefficientCutoff_apply M.nu 0 omega x.1).symm

/-- On the cutoff sample carrier the raw event agrees exactly with ABK's good cube event. -/
theorem mem_localexitLowShellEvent_iff (M : ABKModel d) (Creg : ℝ) (y : Vec d) (eps : ℝ)
    (omega : Cutoff.CutoffSample d) :
    omega.1 ∈ localexitLowShellEvent M Creg y eps ↔ omega ∈ goodCubeEvent M Creg 0 y eps := by
  simp only [localexitLowShellEvent, goodCubeEvent, Set.mem_inter_iff, Set.mem_ofPred_eq,
    localizedError_eq_fieldLocalizedError, localizedRegularity_eq_fieldLocalizedRegularity,
    localexitCutoffCoeff_eq]

/-- On the ABK sample carrier, the same event is measurable in the integral-local
σ-algebra of the closed cube. -/
theorem measurableSet_localexitLowShellEvent_cutoff_local (M : ABKModel d) (Creg : ℝ)
    (y : Vec d) (eps : ℝ) :
    MeasurableSet[Cutoff.cutoffSampleLocalSigma M 0 (closedCubeAt y 0)]
      ((Subtype.val : Cutoff.CutoffSample d → ShellSequence d) ⁻¹'
        localexitLowShellEvent M Creg y eps) := by
  rw [show (Subtype.val : Cutoff.CutoffSample d → ShellSequence d) ⁻¹'
      localexitLowShellEvent M Creg y eps = goodCubeEvent M Creg 0 y eps from
    Set.ext (mem_localexitLowShellEvent_iff M Creg y eps)]
  exact measurableSet_goodCubeEvent_local M Creg 0 y eps

end SpontaneousStochasticity.Localexit
