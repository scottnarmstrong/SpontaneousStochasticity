module

public import SpontaneousStochasticity.Gaussian.Field.Identification
public import Homogenization.Probability.RegCoeffField.Sigma
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-! # Entry tests of the Gaussian shell

Integration against a compactly supported probe passes through the finite linear noise
tests. Locally uniform convergence gives convergence of the integrals on the common
good set. This works also for the bounded Borel probes of the local shell σ-algebra.
-/

public section

namespace SpontaneousStochasticity.Gaussian

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MeasureTheory Set
open scoped Matrix.Norms.Elementwise Topology

variable {d : ℕ} {psi : Vec d → ℝ} {φ : Vec d → ℝ}

private theorem integrable_gaussianProbe_smul {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Vec d → E}
    (hf : Continuous f) (hφ : IsProbeR φ) :
    Integrable (fun x => φ x • f x) volume := by
  obtain ⟨B, hB⟩ := hφ.bounded
  have hI : IntegrableOn f (tsupport φ) volume :=
    hf.locallyIntegrable.integrableOn_isCompact hφ.hasCompactSupport
  have hS : IntegrableOn (fun x => φ x • f x) (tsupport φ) volume :=
    hI.bdd_smul B hφ.measurable.aestronglyMeasurable
      (Eventually.of_forall fun x => hB x)
  exact hS.integrable_of_forall_notMem_eq_zero fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]

private theorem integral_gaussianProbe_eq_setIntegral (f : Vec d → ℝ) :
    (∫ x, φ x * f x) = ∫ x in tsupport φ, φ x * f x := by
  rw [← setIntegral_univ]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ
    (Set.subset_univ _) ?_
  intro x hx
  rw [image_eq_zero_of_notMem_tsupport hx.2, zero_mul]

private theorem tendsto_integral_gaussianProbe {F : ℕ → Vec d → ℝ} {G : Vec d → ℝ}
    (hφ : IsProbeR φ) (hF : ∀ n, Continuous (F n)) (hG : Continuous G)
    (h : TendstoLocallyUniformly F G atTop) :
    Tendsto (fun n => ∫ x, φ x * F n x) atTop (𝓝 (∫ x, φ x * G x)) := by
  let K := tsupport φ
  have hK : IsCompact K := hφ.hasCompactSupport
  obtain ⟨B, hB⟩ := hφ.bounded
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hG.continuousOn
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  let : IsFiniteMeasure ((volume : Measure (Vec d)).restrict K) :=
    isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  simp_rw [integral_gaussianProbe_eq_setIntegral]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => B * (C + 1)) ?_ ?_
    (integrable_const _) ?_
  · exact Eventually.of_forall fun n => hφ.measurable.aestronglyMeasurable.mul
      (hF n).aestronglyMeasurable
  · have hU : TendstoUniformlyOn F G atTop K :=
      tendstoLocallyUniformly_iff_forall_isCompact.1 h K hK
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hU 1 zero_lt_one] with n hn
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    rw [norm_mul]
    refine mul_le_mul (hB x) ?_ (norm_nonneg _) hB₀
    have hdist : dist (F n x) (G x) ≤ 1 := by
      rw [dist_comm]
      exact (hn x hx).le
    exact (norm_le_norm_add_const_of_dist_le hdist).trans (add_le_add (hC x hx) le_rfl)
  · filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    have hU : TendstoUniformlyOn F G atTop K :=
      tendstoLocallyUniformly_iff_forall_isCompact.1 h K hK
    exact (hU.tendsto_at hx).const_mul (φ x)

/-- The entry-integral identification for the full probe class of the local σ-algebra. -/
theorem gaussianZeroShellField_entryTestR_ae (hpsi : IsShellProfile d psi) (a : ℝ)
    (i k : Fin d) (hφ : IsProbeR φ) :
    (fun ω => entryTestR i k φ (gaussianZeroShellField d a psi ω).forgetShell) =ᵐ[
        noiseLaw (GaussianNoiseIndex d)]
      fun ω => a * matrixNoiseValue i k (gaussianProfileProbeTest hpsi φ) ω := by
  apply gaussianMatrixPartialTest_limit_ae
  intro ω hω
  let S := fun n x => gaussianShellPartial hpsi a (gaussianSheetSubsequencePrefix d n) ω x i k
  let j := gaussianZeroShellField d a psi ω
  let G := fun x => j x i k
  have hS (n : ℕ) : Continuous (S n) := by
    simp only [S, gaussianShellPartial_eq_matrixPartialTest hpsi]
    exact (gaussianMatrixPartialTest a i k _ ω).continuous.comp
      (contDiff_profileTranslateLp hpsi).continuous
  have hG : Continuous G :=
    (continuous_apply k).comp ((continuous_apply i).comp j.contDiff_two.continuous)
  have ht := tendsto_integral_gaussianProbe hφ hS hG
    (tendstoLocallyUniformly_gaussianShellPartial hpsi a hω i k)
  have he (n : ℕ) : (∫ x, φ x * S n x) =
      gaussianMatrixPartialTest a i k (gaussianSheetSubsequencePrefix d n) ω
        (gaussianProfileProbeTest hpsi φ) := by
    let L := gaussianMatrixPartialTest a i k (gaussianSheetSubsequencePrefix d n) ω
    have hI := integrable_gaussianProbe_smul (contDiff_profileTranslateLp hpsi).continuous hφ
    rw [gaussianProfileProbeTest, ← L.integral_comp_comm hI]
    simp only [map_smul, smul_eq_mul]
    apply integral_congr_ae
    filter_upwards with x
    exact congrArg (φ x * ·) (congrFun (gaussianShellPartial_eq_matrixPartialTest hpsi a
      (gaussianSheetSubsequencePrefix d n) ω i k) x)
  simp_rw [he] at ht
  simpa only [entryTestR, ShellField.forgetShell_apply, G, j,
    mul_comm (φ _)] using ht

/-- Identification of the shell entry integrated against a continuous compactly supported probe. -/
theorem gaussianZeroShellField_probe_ae (hpsi : IsShellProfile d psi) (a : ℝ)
    (i k : Fin d) (hc : Continuous φ) (hφ : HasCompactSupport φ) :
    (fun ω => ∫ x, gaussianZeroShellField d a psi ω x i k * φ x) =ᵐ[
        noiseLaw (GaussianNoiseIndex d)]
      fun ω => a * matrixNoiseValue i k (gaussianProfileProbeTest hpsi φ) ω := by
  obtain ⟨B, hB⟩ := hφ.exists_bound_of_continuous hc
  have hp : IsProbeR φ := ⟨hc.measurable, ⟨B, fun x => hB x⟩, hφ⟩
  simpa only [entryTestR, ShellField.forgetShell_apply] using
    gaussianZeroShellField_entryTestR_ae hpsi a i k hp

end SpontaneousStochasticity.Gaussian
