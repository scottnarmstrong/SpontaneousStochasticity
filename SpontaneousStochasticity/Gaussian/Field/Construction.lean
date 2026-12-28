module

public import SpontaneousStochasticity.Gaussian.Field.Partial
public import SpontaneousStochasticity.Gaussian.Field.ShellField
public import SpontaneousStochasticity.Gaussian.Field.Tests
import SpontaneousStochasticity.Shell.SampleSpace
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-! # The measurable (C^2) realization of the antisymmetric shell

The sample on the common good set is the mixed-derivative convolution of the sheet
limit. It agrees there with the limit of antisymmetrized Hilbert basis partial sums.
The field is zero for all other samples and for profiles outside the class.
-/

public section

namespace SpontaneousStochasticity.Gaussian

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MeasureTheory
open scoped InnerProductSpace Matrix.Norms.Elementwise Topology

variable {d : ℕ} {psi : Vec d → ℝ}

/-- The smooth antisymmetrized finite basis expansion in the spatial profile. -/
@[expose] noncomputable def gaussianShellPartial (hpsi : IsShellProfile d psi) (a : ℝ)
    (s : Finset (gaussianBasisIndex d)) (ω : GaussianNoiseIndex d → ℝ)
    (x : Vec d) (i k : Fin d) : ℝ :=
  ∑ r ∈ s, (a / Real.sqrt 2 * (ω (i, k, r) - ω (k, i, r))) *
    ⟪profileTranslateLp hpsi x, gaussianSpatialBasis d r⟫_ℝ

/-- Smoothing the finite sheet partial sum gives the finite basis expansion of the shell. -/
theorem gaussianShellPartial_eq_sheetSmooth (hpsi : IsShellProfile d psi) (a : ℝ)
    (s : Finset (gaussianBasisIndex d)) (ω : GaussianNoiseIndex d → ℝ) (i k : Fin d) :
    (fun x => gaussianShellPartial hpsi a s ω x i k) =
      gaussianSheetSmooth (profileMixedDerivative psi) (gaussianSkewSheetPartial a i k s ω) := by
  have hc := hasCompactSupport_profileMixedDerivative (hasCompactSupport_shellProfile hpsi)
  have hp := (contDiff_profileMixedDerivative hpsi.smooth).continuous
  funext x
  rw [gaussianSheetSmooth_skewPartial hc hp]
  apply Finset.sum_congr rfl
  intro r _
  rw [inner_profile_eq_integral_sheet hpsi]
  simp only [gaussianSheetSmooth, gaussianSheetCoeff, smul_eq_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with w
  exact mul_comm _ _

private noncomputable def gaussianShellSmoothValue (a : ℝ) (psi : Vec d → ℝ)
    (ω : GaussianNoiseIndex d → ℝ) (x : Vec d) : Mat d :=
  Matrix.of fun i k =>
    gaussianSheetSmooth (profileMixedDerivative psi) (gaussianSkewSheetPath a i k ω) x

private theorem contDiff_gaussianShellSmoothValue (hpsi : IsShellProfile d psi)
    {ω : GaussianNoiseIndex d → ℝ} (hω : ω ∈ gaussianSheetGood d) (a : ℝ) :
    ContDiff ℝ 2 (gaussianShellSmoothValue a psi ω) := by
  change ContDiff ℝ 2 (fun (x : Vec d) (i k : Fin d) =>
    gaussianSheetSmooth (profileMixedDerivative psi) (gaussianSkewSheetPath a i k ω) x)
  refine contDiff_pi.2 fun i => contDiff_pi.2 fun k => ?_
  exact contDiff_gaussianSheetSmooth
    (hasCompactSupport_profileMixedDerivative (hasCompactSupport_shellProfile hpsi))
    ((contDiff_profileMixedDerivative hpsi.smooth).of_le (by norm_num))
    (locallyIntegrable_gaussianSkewSheetPath hω a i k)

private theorem gaussianShellSmoothValue_skew (a : ℝ) (psi : Vec d → ℝ)
    (ω : GaussianNoiseIndex d → ℝ) (x : Vec d) (i k : Fin d) :
    gaussianShellSmoothValue a psi ω x i k = -gaussianShellSmoothValue a psi ω x k i :=
  gaussianSheetSmooth_skewPath_skew (profileMixedDerivative psi) a i k ω x

private noncomputable def gaussianShellZero (d : ℕ) : ShellField d :=
  shellFieldOfContDiff (fun _ => 0) contDiff_const (fun _ _ _ => by simp)

/-- The zero-shell field of the Gaussian example, realized on the shared noise carrier. -/
noncomputable def gaussianZeroShellField (d : ℕ) (a : ℝ) (psi : Vec d → ℝ)
    (ω : GaussianNoiseIndex d → ℝ) : ShellField d := by
  classical
  exact if h : IsShellProfile d psi ∧ ω ∈ gaussianSheetGood d then
    shellFieldOfContDiff (gaussianShellSmoothValue a psi ω)
      (contDiff_gaussianShellSmoothValue h.1 h.2 a) (gaussianShellSmoothValue_skew a psi ω)
    else gaussianShellZero d

/-- On the good set, the field is the mixed-profile convolution of the antisymmetric sheet. -/
theorem gaussianZeroShellField_apply_of_good (hpsi : IsShellProfile d psi) (a : ℝ)
    {ω : GaussianNoiseIndex d → ℝ} (hω : ω ∈ gaussianSheetGood d) (x : Vec d) (i k : Fin d) :
    gaussianZeroShellField d a psi ω x i k =
      gaussianSheetSmooth (profileMixedDerivative psi) (gaussianSkewSheetPath a i k ω) x := by
  unfold gaussianZeroShellField
  rw [dite_eq_left ⟨hpsi, hω⟩, shellFieldOfContDiff_apply]
  rfl

theorem gaussianZeroShellField_apply_eq_zero (a : ℝ) (ω : GaussianNoiseIndex d → ℝ)
    (h : ¬(IsShellProfile d psi ∧ ω ∈ gaussianSheetGood d)) (x : Vec d) :
    gaussianZeroShellField d a psi ω x = 0 := by
  unfold gaussianZeroShellField
  rw [dite_eq_right h, gaussianShellZero]
  exact shellFieldOfContDiff_apply _ _ x

/-- Every sample on the good set is a locally uniform limit of the finite shell sums. -/
theorem tendstoLocallyUniformly_gaussianShellPartial (hpsi : IsShellProfile d psi) (a : ℝ)
    {ω : GaussianNoiseIndex d → ℝ} (hω : ω ∈ gaussianSheetGood d) (i k : Fin d) :
    TendstoLocallyUniformly
      (fun n x => gaussianShellPartial hpsi a (gaussianSheetSubsequencePrefix d n) ω x i k)
      (fun x => gaussianZeroShellField d a psi ω x i k) atTop := by
  have ht := tendstoLocallyUniformly_gaussianSkewSheet
    (hasCompactSupport_profileMixedDerivative (hasCompactSupport_shellProfile hpsi))
    (contDiff_profileMixedDerivative hpsi.smooth).continuous hω a i k
  refine (ht.congr fun n x => ?_).congr_right fun x => ?_
  · exact (congrFun (gaussianShellPartial_eq_sheetSmooth hpsi a _ ω i k) x).symm
  · exact (gaussianZeroShellField_apply_of_good hpsi a hω x i k).symm

theorem measurable_gaussianShellPartial (hpsi : IsShellProfile d psi) (a : ℝ)
    (s : Finset (gaussianBasisIndex d)) (x : Vec d) (i k : Fin d) :
    Measurable (fun ω => gaussianShellPartial hpsi a s ω x i k) := by
  unfold gaussianShellPartial
  apply Finset.measurable_fun_sum
  intro r _
  exact (measurable_const.mul ((measurable_pi_apply (i, k, r)).sub
    (measurable_pi_apply (k, i, r)))).mul_const _

/-- The constructed field is measurable for the shell carrier's compact-open Borel structure. -/
theorem measurable_gaussianZeroShellField (d : ℕ) (a : ℝ) (psi : Vec d → ℝ) :
    Measurable (gaussianZeroShellField d a psi) := by
  classical
  apply Shell.measurable_shellField_iff_eval.2
  intro x
  change Measurable (fun (ω : GaussianNoiseIndex d → ℝ) (i k : Fin d) =>
    gaussianZeroShellField d a psi ω x i k)
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro k
  by_cases hpsi : IsShellProfile d psi
  · let S := fun n (ω : GaussianNoiseIndex d → ℝ) =>
      (gaussianSheetGood d).indicator
        (fun ω => gaussianShellPartial hpsi a (gaussianSheetSubsequencePrefix d n) ω x i k) ω
    refine measurable_of_tendsto_metrizable (f := S) (fun n => ?_) (tendsto_pi_nhds.2 fun ω => ?_)
    · exact (measurable_gaussianShellPartial hpsi a _ x i k).indicator
        (measurableSet_gaussianSheetGood d)
    · by_cases hω : ω ∈ gaussianSheetGood d
      · have ht := (tendstoLocallyUniformly_gaussianShellPartial hpsi a hω i k).tendstoLocallyUniformlyOn
          (s := Set.univ)
        simpa only [S, Set.indicator_of_mem hω] using ht.tendsto_at (Set.mem_univ x)
      · simp only [S, Set.indicator_of_notMem hω,
          gaussianZeroShellField_apply_eq_zero a ω (fun h => hω h.2), Matrix.zero_apply]
        exact tendsto_const_nhds
  · simp only [gaussianZeroShellField_apply_eq_zero a _ (fun h => hpsi h.1), Matrix.zero_apply]
    exact measurable_const

end SpontaneousStochasticity.Gaussian
