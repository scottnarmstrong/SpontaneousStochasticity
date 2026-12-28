module

public import SpontaneousStochasticity.Gaussian.Field.Subsequence
public import SpontaneousStochasticity.Gaussian.Profile.SheetIdentity
import SpontaneousStochasticity.Gaussian.Field.MatrixNoise
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Spatial tests for values, derivatives, and probes

The translated profile is the Bochner convolution of its mixed derivative with the
spatial (L^2)-valued sheet kernel. This representation establishes smoothness in the
spatial (L^2) norm and defines the derivative tests by differentiation in that norm.
-/

public section

namespace SpontaneousStochasticity.Gaussian

open Filter Homogenization MeasureTheory
open scoped ENNReal ContDiff InnerProductSpace Topology

variable {d : ℕ} {psi : Vec d → ℝ}

private theorem stronglyMeasurable_gaussianSheetKernelLp :
    StronglyMeasurable (sheetKernelLp (d := d)) := by
  let b := gaussianSpatialBasis d
  let s := gaussianCountablePrefix (gaussianBasisIndex d)
  let F := fun n (w : Vec d) => ∑ r ∈ s n, ⟪b r, sheetKernelLp w⟫_ℝ • b r
  apply stronglyMeasurable_of_tendsto atTop (f := F)
  · intro n
    apply Finset.stronglyMeasurable_fun_sum
    intro r _
    have hr : Measurable (fun w : Vec d => ⟪b r, sheetKernelLp w⟫_ℝ) := by
      simpa only [real_inner_comm (b r)] using measurable_inner_sheetKernelLp (b r)
    exact hr.stronglyMeasurable.smul stronglyMeasurable_const
  · apply tendsto_pi_nhds.2
    intro w
    simpa only [F, s, Function.comp_def, HilbertBasis.repr_apply_apply] using
      ((b.hasSum_repr (sheetKernelLp w)).comp (tendsto_gaussianCountablePrefix _))

private theorem locallyIntegrable_gaussianSheetKernelLp :
    LocallyIntegrable (sheetKernelLp (d := d)) volume := by
  refine locallyIntegrable_iff.2 fun K hK => ?_
  have hnorm : Continuous (fun w : Vec d => ∏ i, |w i|) :=
    continuous_finsetProd _ fun _ _ => (continuous_apply _).abs
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hnorm.continuousOn
  let : IsFiniteMeasure ((volume : Measure (Vec d)).restrict K) :=
    isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  apply memLp_one_iff_integrable.mp
  apply MemLp.of_bound stronglyMeasurable_gaussianSheetKernelLp.aestronglyMeasurable (Real.sqrt B)
  filter_upwards [ae_restrict_mem hK.measurableSet] with w hw
  apply Real.le_sqrt_of_sq_le
  rw [norm_sq_sheetKernel]
  exact (le_abs_self _).trans (hB w hw)

private theorem profileTranslateLp_eq_gaussianSheetConvolution (hpsi : IsShellProfile d psi) :
    profileTranslateLp hpsi =
      MeasureTheory.convolution sheetKernelLp (profileMixedDerivative psi)
        (ContinuousLinearMap.lsmul ℝ ℝ (E := GaussianSpatialL2 d)).flip volume := by
  funext x
  apply ext_inner_right ℝ
  intro f
  rw [inner_profile_eq_integral_sheet hpsi]
  have hcp : HasCompactSupport (profileMixedDerivative psi) :=
    hasCompactSupport_profileMixedDerivative (hasCompactSupport_shellProfile hpsi)
  have hi := hcp.convolutionExists_right
    (ContinuousLinearMap.lsmul ℝ ℝ (E := GaussianSpatialL2 d)).flip
    locallyIntegrable_gaussianSheetKernelLp
    (contDiff_profileMixedDerivative hpsi.smooth).continuous x
  rw [convolution_def]
  refine Eq.trans ?_ (real_inner_comm _ _)
  change _ = (innerSL ℝ f) _
  rw [← (innerSL ℝ f).integral_comp_comm hi.integrable]
  apply integral_congr_ae
  filter_upwards with w
  simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply, innerSL_apply_apply,
    real_inner_smul_right, real_inner_comm f (sheetKernelLp w)]

/-- Translation of the reflected test profile is smooth as an (L^2)-valued function. -/
theorem contDiff_profileTranslateLp (hpsi : IsShellProfile d psi) :
    ContDiff ℝ ∞ (profileTranslateLp hpsi) := by
  rw [profileTranslateLp_eq_gaussianSheetConvolution hpsi]
  have hcp : HasCompactSupport (profileMixedDerivative psi) :=
    hasCompactSupport_profileMixedDerivative (hasCompactSupport_shellProfile hpsi)
  exact hcp.contDiff_convolution_right
    (ContinuousLinearMap.lsmul ℝ ℝ (E := GaussianSpatialL2 d)).flip
    locallyIntegrable_gaussianSheetKernelLp (contDiff_profileMixedDerivative hpsi.smooth)

/-- First spatial derivative test in the direction `v`. -/
@[expose] noncomputable def gaussianProfileFirstTest (hpsi : IsShellProfile d psi)
    (x v : Vec d) : Lp ℝ 2 (volume : Measure (Vec d)) :=
  fderiv ℝ (profileTranslateLp hpsi) x v

/-- Second spatial derivative test, in the order of the stored shell derivative. -/
@[expose] noncomputable def gaussianProfileSecondTest (hpsi : IsShellProfile d psi)
    (x v u : Vec d) : Lp ℝ 2 (volume : Measure (Vec d)) :=
  fderiv ℝ (fderiv ℝ (profileTranslateLp hpsi)) x v u

/-- The spatial noise test of an entry integrated against a probe. -/
@[expose] noncomputable def gaussianProfileProbeTest (hpsi : IsShellProfile d psi)
    (φ : Vec d → ℝ) : Lp ℝ 2 (volume : Measure (Vec d)) :=
  ∫ x, φ x • profileTranslateLp hpsi x

theorem integrable_gaussianProfileProbeTest (hpsi : IsShellProfile d psi) {φ : Vec d → ℝ}
    (hc : Continuous φ) (hφ : HasCompactSupport φ) :
    Integrable (fun x => φ x • profileTranslateLp hpsi x) volume := by
  refine (hc.smul (contDiff_profileTranslateLp hpsi).continuous).integrable_of_hasCompactSupport ?_
  exact hφ.smul_right (f' := profileTranslateLp hpsi)

end SpontaneousStochasticity.Gaussian
