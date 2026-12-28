module

public import SpontaneousStochasticity.Gaussian.Field.MatrixNoise
public import SpontaneousStochasticity.Gaussian.Profile.SheetKernel
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Square-integrable sheet sums on compact boxes

The squared norms of the deterministic sheet coefficients have a finite sum on each
box by Parseval. Orthogonality of the noise coordinates then gives convergence in the
sample-space (L^2) of box-valued (L^2) random variables.
-/

public section

namespace SpontaneousStochasticity.Gaussian

open Homogenization MeasureTheory Filter
open scoped ENNReal InnerProductSpace Topology

/-- Closed box of radius `R` in the coordinate supremum norm. -/
@[expose] def gaussianSheetBox (d R : ℕ) : Set (Vec d) := Metric.closedBall 0 (R : ℝ)

/-- The spatial (L^2) space on a closed box. -/
noncomputable abbrev GaussianSheetL2 (d R : ℕ) :=
  Lp ℝ 2 ((volume : Measure (Vec d)).restrict (gaussianSheetBox d R))

noncomputable instance gaussianSheetL2_measurableSpace (d R : ℕ) :
    MeasurableSpace (GaussianSheetL2 d R) := borel _

instance gaussianSheetL2_borelSpace (d R : ℕ) : BorelSpace (GaussianSheetL2 d R) := ⟨rfl⟩

theorem measurableSet_gaussianSheetBox (d R : ℕ) : MeasurableSet (gaussianSheetBox d R) :=
  Metric.isClosed_closedBall.measurableSet

instance gaussianSheetBox_isFiniteMeasure (d R : ℕ) :
    IsFiniteMeasure ((volume : Measure (Vec d)).restrict (gaussianSheetBox d R)) :=
  isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne

/-- The spatial basis coefficient of the oriented sheet kernel. -/
@[expose] noncomputable def gaussianSheetCoeff {d : ℕ} (r : gaussianBasisIndex d) (w : Vec d) : ℝ :=
  ⟪sheetKernelLp w, gaussianSpatialBasis d r⟫_ℝ

private theorem abs_coord_le_of_mem_gaussianSheetBox {d R : ℕ} {w : Vec d}
    (hw : w ∈ gaussianSheetBox d R) (i : Fin d) : |w i| ≤ (R : ℝ) :=
  (norm_le_pi_norm w i).trans (by simpa [gaussianSheetBox, Metric.mem_closedBall, dist_zero_right]
    using hw)

private theorem norm_sq_sheetKernelLp_le {d R : ℕ} {w : Vec d}
    (hw : w ∈ gaussianSheetBox d R) : ‖sheetKernelLp w‖ ^ 2 ≤ (R : ℝ) ^ d := by
  rw [norm_sq_sheetKernel]
  calc
    _ ≤ ∏ _i : Fin d, (R : ℝ) :=
      Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ =>
        abs_coord_le_of_mem_gaussianSheetBox hw i
    _ = _ := by simp

private theorem memLp_gaussianSheetCoeff (d R : ℕ) (r : gaussianBasisIndex d) :
    MemLp (gaussianSheetCoeff r) 2 ((volume : Measure (Vec d)).restrict (gaussianSheetBox d R)) := by
  refine MemLp.of_bound (measurable_inner_sheetKernelLp
    (gaussianSpatialBasis d r)).aestronglyMeasurable (Real.sqrt ((R : ℝ) ^ d)) ?_
  filter_upwards [ae_restrict_mem (measurableSet_gaussianSheetBox d R)] with w hw
  change ‖⟪sheetKernelLp w, gaussianSpatialBasis d r⟫_ℝ‖ ≤ _
  refine (norm_inner_le_norm _ _).trans ?_
  rw [(gaussianSpatialBasis d).orthonormal.norm_eq_one r, mul_one]
  exact (Real.le_sqrt (norm_nonneg _) (by positivity)).2 (norm_sq_sheetKernelLp_le hw)

/-- Box-restricted spatial basis coefficient of the sheet. -/
noncomputable def gaussianSheetCoeffLp (d R : ℕ) (r : gaussianBasisIndex d) :
    GaussianSheetL2 d R :=
  (memLp_gaussianSheetCoeff d R r).toLp (gaussianSheetCoeff r)

theorem gaussianSheetCoeffLp_ae (d R : ℕ) (r : gaussianBasisIndex d) :
    gaussianSheetCoeffLp d R r =ᵐ[(volume : Measure (Vec d)).restrict (gaussianSheetBox d R)]
      gaussianSheetCoeff r :=
  (memLp_gaussianSheetCoeff d R r).coeFn_toLp

private theorem norm_sq_gaussianSheetCoeffLp (d R : ℕ) (r : gaussianBasisIndex d) :
    ‖gaussianSheetCoeffLp d R r‖ ^ 2 =
      ∫ w in gaussianSheetBox d R, gaussianSheetCoeff r w ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [gaussianSheetCoeffLp_ae d R r] with w hw
  simp only [hw, Real.inner_apply, pow_two]

private theorem summable_norm_sq_gaussianSheetCoeffLp (d R : ℕ) :
    Summable fun r => ‖gaussianSheetCoeffLp d R r‖ ^ 2 := by
  apply summable_of_sum_le (c := (volume : Measure (Vec d)).real (gaussianSheetBox d R) *
    (R : ℝ) ^ d) (fun _ => sq_nonneg _)
  intro s
  simp_rw [norm_sq_gaussianSheetCoeffLp, ← integral_finsetSum s
    (fun r _ => (memLp_gaussianSheetCoeff d R r).integrable_sq)]
  rw [← measureReal_restrict_apply_univ, ← smul_eq_mul, ← integral_const]
  refine integral_mono_ae (integrable_finsetSum s
    (fun r _ => (memLp_gaussianSheetCoeff d R r).integrable_sq)) (integrable_const _) ?_
  filter_upwards [ae_restrict_mem (measurableSet_gaussianSheetBox d R)] with w hw
  refine le_trans ?_ (norm_sq_sheetKernelLp_le hw)
  have hs : HasSum (fun r => gaussianSheetCoeff r w ^ 2) (‖sheetKernelLp w‖ ^ 2) := by
    simpa only [gaussianSheetCoeff, pow_two, real_inner_comm (gaussianSpatialBasis d _) (sheetKernelLp w),
      real_inner_self_eq_norm_sq] using
      (gaussianSpatialBasis d).hasSum_inner_mul_inner (sheetKernelLp w) (sheetKernelLp w)
  rw [← hs.tsum_eq]
  exact hs.summable.sum_le_tsum s (fun r _ => sq_nonneg (gaussianSheetCoeff r w))

private noncomputable abbrev SheetRandomL2 (d R : ℕ) :=
  Lp (GaussianSheetL2 d R) 2 (noiseLaw (GaussianNoiseIndex d))

private noncomputable def gaussianSheetTensor {d R : ℕ} (r : GaussianNoiseIndex d)
    (v : GaussianSheetL2 d R) : SheetRandomL2 d R :=
  (ContinuousLinearMap.toSpanSingleton ℝ v).compLp (noiseCoordinateLp r)

private theorem noiseCoordinateLp_field_ae {d : ℕ} (r : GaussianNoiseIndex d) :
    noiseCoordinateLp r =ᵐ[noiseLaw (GaussianNoiseIndex d)] fun ω => ω r := by
  simpa only [noiseSumLp, Finset.sum_singleton, one_smul, one_mul] using
    (noiseSumLp_ae {r} (fun _ => 1))

private theorem gaussianSheetTensor_ae {d R : ℕ} (r : GaussianNoiseIndex d)
    (v : GaussianSheetL2 d R) :
    gaussianSheetTensor r v =ᵐ[noiseLaw (GaussianNoiseIndex d)] fun ω => ω r • v := by
  filter_upwards [(ContinuousLinearMap.toSpanSingleton ℝ v).coeFn_compLp (noiseCoordinateLp r),
    noiseCoordinateLp_field_ae r] with ω h₁ h₂
  rw [gaussianSheetTensor, h₁, h₂, ContinuousLinearMap.toSpanSingleton_apply]

private theorem inner_gaussianSheetTensor {d R : ℕ} (r s : GaussianNoiseIndex d)
    (v w : GaussianSheetL2 d R) :
    ⟪gaussianSheetTensor r v, gaussianSheetTensor s w⟫_ℝ =
      ⟪noiseCoordinateLp r, noiseCoordinateLp s⟫_ℝ * ⟪v, w⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [(ContinuousLinearMap.toSpanSingleton ℝ v).coeFn_compLp (noiseCoordinateLp r),
    (ContinuousLinearMap.toSpanSingleton ℝ w).coeFn_compLp (noiseCoordinateLp s)] with ω h₁ h₂
  simp only [gaussianSheetTensor, h₁, h₂, ContinuousLinearMap.toSpanSingleton_apply,
    real_inner_smul_left, real_inner_smul_right, Real.inner_apply]
  ring

private noncomputable def gaussianSheetTensorIsometry {d R : ℕ} (r : GaussianNoiseIndex d) :
    GaussianSheetL2 d R →ₗᵢ[ℝ] SheetRandomL2 d R where
  toLinearMap := (ContinuousLinearMap.compLpₗ₂ 2 (noiseLaw (GaussianNoiseIndex d))
    (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ)
      (E := GaussianSheetL2 d R)).toContinuousLinearMap).flip (noiseCoordinateLp r)
  norm_map' v := by
    change ‖gaussianSheetTensor r v‖ = ‖v‖
    have h := inner_gaussianSheetTensor r r v v
    simp only [real_inner_self_eq_norm_sq, orthonormal_noiseCoordinateLp.norm_eq_one,
      one_pow, one_mul] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

private theorem orthogonal_gaussianSheetTensor {d R : ℕ} (i k : Fin d) :
    OrthogonalFamily ℝ (fun _ : gaussianBasisIndex d => GaussianSheetL2 d R)
      (fun r => gaussianSheetTensorIsometry (i, k, r)) := by
  intro r s hrs v w
  change ⟪gaussianSheetTensor (i, k, r) v, gaussianSheetTensor (i, k, s) w⟫_ℝ = 0
  rw [inner_gaussianSheetTensor, orthonormal_noiseCoordinateLp.inner_eq_zero
    (fun h => hrs (congrArg (fun z : GaussianNoiseIndex d => z.2.2) h)), zero_mul]

/-- Sheet partial sums as actual box-(L^2)-valued functions of the noise coordinates. -/
@[expose] noncomputable def gaussianSheetPartial {d : ℕ} (R : ℕ) (i k : Fin d)
    (s : Finset (gaussianBasisIndex d)) (ω : GaussianNoiseIndex d → ℝ) : GaussianSheetL2 d R :=
  ∑ r ∈ s, ω (i, k, r) • gaussianSheetCoeffLp d R r

theorem continuous_gaussianSheetPartial {d : ℕ} (R : ℕ) (i k : Fin d)
    (s : Finset (gaussianBasisIndex d)) : Continuous (gaussianSheetPartial R i k s) := by
  unfold gaussianSheetPartial
  exact continuous_finsetSum s fun r _ => (continuous_apply (i, k, r)).smul continuous_const

/-- The sheet variable on a box, represented by the measurable version of the (L^2) limit. -/
noncomputable def gaussianSheetBoxLimit {d : ℕ} (R : ℕ) (i k : Fin d)
    (ω : GaussianNoiseIndex d → ℝ) : GaussianSheetL2 d R :=
  (∑' r, gaussianSheetTensor (i, k, r) (gaussianSheetCoeffLp d R r) : SheetRandomL2 d R) ω

theorem measurable_gaussianSheetBoxLimit {d : ℕ} (R : ℕ) (i k : Fin d) :
    Measurable (gaussianSheetBoxLimit R i k) :=
  AEEqFun.measurable _

/-- Before passing to a common almost-sure subsequence, each box sum converges in measure. -/
theorem tendstoInMeasure_gaussianSheetPartial {d : ℕ} (R : ℕ) (i k : Fin d) :
    TendstoInMeasure (noiseLaw (GaussianNoiseIndex d)) (gaussianSheetPartial R i k)
      atTop (gaussianSheetBoxLimit R i k) := by
  let T := fun r => gaussianSheetTensor (i, k, r) (gaussianSheetCoeffLp d R r)
  have hs : Summable T :=
    (orthogonal_gaussianSheetTensor i k).summable_iff_norm_sq_summable
      (gaussianSheetCoeffLp d R) |>.mpr (summable_norm_sq_gaussianSheetCoeffLp d R)
  have hL : Tendsto (fun s : Finset _ => ∑ r ∈ s, T r) atTop (𝓝 (∑' r, T r)) := hs.hasSum
  refine (tendstoInMeasure_of_tendsto_Lp hL).congr (fun s => ?_) EventuallyEq.rfl
  refine (Lp.coeFn_fun_finsetSum s T).trans ?_
  filter_upwards [eventuallyEq_sum (s := s)
    (fun r _ => gaussianSheetTensor_ae (i, k, r) (gaussianSheetCoeffLp d R r))] with ω h
  simpa only [Finset.sum_apply, gaussianSheetPartial, T] using h

end SpontaneousStochasticity.Gaussian
