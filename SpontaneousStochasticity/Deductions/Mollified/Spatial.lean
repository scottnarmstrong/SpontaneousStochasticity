module

public import SpontaneousStochasticity.Grad.StationarySmoothing
import SpontaneousStochasticity.Classical.CubeGeometry
public import SpontaneousStochasticity.Statements.Defs.TriadicCube
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Prod

/-! # Spatial convolution of locally integrable solenoidal fields -/

public section

namespace SpontaneousStochasticity.Deductions.Mollified

open MeasureTheory Homogenization Grad Filter
open scoped ENNReal InnerProductSpace Pointwise

variable {d : ℕ}

/-- The compact sets fit inside the centered triadic exhaustion. -/
theorem compact_subset_triadic {K : Set (Vec d)} (hK : IsCompact K) :
    ∃ M : ℕ+, K ⊆ triadicCube d M := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_ball 0).mp hK.isBounded
  have hp := (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 3 by norm_num)).comp
    (tendsto_add_atTop_nat 1)
  obtain ⟨n, hn⟩ := (hp.eventually_gt_atTop (2 * R)).exists
  refine ⟨⟨n+1, Nat.succ_pos _⟩, hR.trans ?_⟩
  change Metric.ball 0 R ⊆ openCube 0 ((3 : ℝ) ^ (n + 1 : ℕ))
  rw [Classical.openCube_eq_supBall _ (by positivity)]
  exact Metric.ball_subset_ball (by dsimp only [Function.comp_apply] at hn; linarith)

/-- Local square integrability on the triadic exhaustion gives local
integrability for the spatial convolution. -/
theorem locallyIntegrable_of_triadic {f : Vec d → HilbertVec d}
    (hf : ∀ M : ℕ+, MemLp f 2 (volumeMeasureOn (triadicCube d M))) :
    LocallyIntegrable f volume := by
  apply locallyIntegrable_iff.mpr
  intro K hK
  obtain ⟨M, hM⟩ := compact_subset_triadic hK
  have hvol : volume (openCube (0 : Vec d) ((3 : ℝ) ^ (M : ℕ))) ≠ ∞ := by
    rw [Classical.volume_openCube_side _ (by positivity)]
    exact ENNReal.ofReal_ne_top
  let : IsFiniteMeasure (volumeMeasureOn (triadicCube d M : Set (Vec d))) :=
    isFiniteMeasure_restrict.mpr hvol
  have hI : IntegrableOn f (triadicCube d M : Set (Vec d)) :=
    (hf M).integrable (by norm_num)
  exact hI.mono_set hM

/-- A compactly supported gradient can be paired over the whole space. -/
theorem integral_gradient_eq_restrict {U : Set (Vec d)}
    (f : Vec d → HilbertVec d) {ψ : Vec d → ℝ} (hs : tsupport ψ ⊆ U) :
    (∫ x, ⟪f x, shellKernelGradient ψ x⟫_ℝ) =
      ∫ x in U, ⟪f x, shellKernelGradient ψ x⟫_ℝ := by
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have hz : shellKernelGradient ψ x = 0 := by
    unfold shellKernelGradient
    rw [fderiv_of_notMem_tsupport ℝ (fun h => hx (hs h))]
    rfl
  rw [hz, inner_zero_right]

private theorem gradient_sub_right (ψ : Vec d → ℝ)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (x y : Vec d) :
    shellKernelGradient (fun z => ψ (z - y)) x = shellKernelGradient ψ (x-y) := by
  have hd := ((hψ.differentiable (by simp) (x-y)).hasFDerivAt).comp x
    ((hasFDerivAt_id x).sub_const y)
  change HasFDerivAt (fun z => ψ (z-y)) _ x at hd
  unfold shellKernelGradient
  rw [hd.fderiv]
  rfl

private theorem integrable_convolution_test {f : Vec d → HilbertVec d}
    (hf : Measurable f) (hi : LocallyIntegrable f volume)
    {k ψ : Vec d → ℝ} (hk : Continuous k) (hkc : HasCompactSupport k)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ) :
    Integrable (fun p : Vec d × Vec d =>
      k p.1 * ⟪f (p.2 + p.1), shellKernelGradient ψ p.2⟫_ℝ) (volume.prod volume) := by
  let G := shellKernelGradient ψ
  let K := tsupport k + tsupport G
  have hGc : HasCompactSupport G := hasCompactSupport_shellKernelGradient hψc
  have hG := continuous_shellKernelGradient (hψ.of_le (by simp))
  have hK : IsCompact K := IsCompact.add hkc hGc
  let fK := K.indicator f
  have hfi : Integrable fK := (integrable_indicator_iff hK.isClosed.measurableSet).mpr
    (hi.integrableOn_isCompact hK)
  obtain ⟨B,hB⟩ := hGc.exists_bound_of_continuousOn hG.continuousOn
  have hbound (x : Vec d) : ‖G x‖ ≤ max 0 B := by
    by_cases hx : x ∈ tsupport G
    · exact (hB x hx).trans (le_max_right _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
      exact le_max_left _ _
  have hb : Integrable (fun p : Vec d × Vec d =>
      (max 0 B * ‖k p.1‖) * ‖fK p.2‖) (volume.prod volume) :=
    ((hk.integrable_of_hasCompactSupport hkc).norm.const_mul (max 0 B)).mul_prod hfi.norm
  have hT := measurePreserving_prod_add_right (volume : Measure (Vec d)) volume
  apply (hT.integrable_comp_of_integrable hb).mono'
  · exact (hk.measurable.comp measurable_fst).mul
      ((hf.comp (measurable_snd.add measurable_fst)).stronglyMeasurable.inner
        (hG.measurable.comp measurable_snd).stronglyMeasurable).measurable
      |>.aestronglyMeasurable
  · refine ae_of_all _ fun ⟨y,x⟩ => ?_
    change ‖k y * ⟪f (x+y), G x⟫_ℝ‖ ≤ (max 0 B * ‖k y‖) * ‖fK (x+y)‖
    have hcut : k y * ⟪f (x+y), G x⟫_ℝ = k y * ⟪fK (x+y), G x⟫_ℝ := by
      by_cases hy : k y = 0
      · simp [hy]
      by_cases hx : G x = 0
      · simp [hx]
      have hxy : x+y ∈ K := by
        rw [add_comm]
        exact Set.add_mem_add (subset_tsupport _ hy) (subset_tsupport _ hx)
      rw [show fK (x+y) = f (x+y) from Set.indicator_of_mem hxy _]
    rw [hcut, norm_mul]
    calc
      _ ≤ ‖k y‖ * (‖fK (x+y)‖ * max 0 B) :=
        mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (hbound x) (norm_nonneg _))) (norm_nonneg _)
      _ = _ := by ring

/-- Convolution against a compact kernel preserves the weak divergence
identity on every compact smooth test. -/
theorem convolution_divergence {f : Vec d → HilbertVec d}
    (hf : Measurable f) (hi : LocallyIntegrable f volume)
    (hdiv : ∀ (ψ : Vec d → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      (∫ x, ⟪f x, shellKernelGradient ψ x⟫_ℝ) = 0)
    {k : Vec d → ℝ} (hk : Continuous k) (hkc : HasCompactSupport k)
    {ψ : Vec d → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ) :
    (∫ x, ⟪∫ y, k y • f (x+y), shellKernelGradient ψ x⟫_ℝ) = 0 := by
  have hprod := integrable_convolution_test hf hi hk hkc hψ hψc
  have hpoint (x : Vec d) : Integrable (fun y => k y • f (x+y)) := by
    have hlocal : LocallyIntegrable (fun y => f (x+y)) volume := by
      have hh := (locallyIntegrable_map_homeomorph (Homeomorph.addLeft x)
        (f := f) (μ := volume))
      have he : (Homeomorph.addLeft x : Vec d → Vec d) = (fun y => x+y) := rfl
      rw [he, (measurePreserving_add_left volume x).map_eq] at hh
      exact hh.mp hi
    exact hlocal.integrable_smul_left_of_hasCompactSupport hk hkc
  calc
    _ = ∫ x, ∫ y, k y * ⟪f (x+y), shellKernelGradient ψ x⟫_ℝ := by
      apply integral_congr_ae (ae_of_all _ fun x => ?_)
      rw [real_inner_comm, ← integral_inner (hpoint x)]
      apply integral_congr_ae (ae_of_all _ fun y => ?_)
      rw [real_inner_smul_right, real_inner_comm]
    _ = ∫ y, ∫ x, k y * ⟪f (x+y), shellKernelGradient ψ x⟫_ℝ :=
      (integral_integral_swap hprod).symm
    _ = 0 := by
      refine (integral_congr_ae (g := fun _ => (0 : ℝ)) (ae_of_all _ fun y => ?_)).trans
        (integral_zero _ _)
      rw [integral_const_mul]
      let η := fun z => ψ (z-y)
      have hd : ContDiff ℝ (⊤ : ℕ∞) η := hψ.comp (contDiff_id.sub contDiff_const)
      have hc : HasCompactSupport η := by
        change HasCompactSupport (fun z => ψ (z-y))
        simp_rw [sub_eq_add_neg]
        exact hψc.comp_homeomorph (Homeomorph.addRight (-y))
      have hshift := (measurePreserving_add_right volume y).integral_comp
        (MeasurableEquiv.addRight y).measurableEmbedding
        (fun z => ⟪f z, shellKernelGradient η z⟫_ℝ)
      change (∫ x, ⟪f (x+y), shellKernelGradient η (x+y)⟫_ℝ) = _ at hshift
      have he : (∫ x, ⟪f (x+y), shellKernelGradient ψ x⟫_ℝ) = 0 := by
        simpa only [η, gradient_sub_right ψ hψ, add_sub_cancel_right] using hshift.trans (hdiv η hd hc)
      rw [he, mul_zero]

end SpontaneousStochasticity.Deductions.Mollified
