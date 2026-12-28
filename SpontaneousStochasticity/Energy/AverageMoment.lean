module

public import SpontaneousStochasticity.FractionalNecas.OpenCube
public import SpontaneousStochasticity.Grad.Realization
public import Algsuperdiff.Section4.Support.NormalizedL2
import SpontaneousStochasticity.Classical.CubeGeometry
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # The spatial L² moment of a stationary observable -/

public section

namespace SpontaneousStochasticity.Energy

open Homogenization MeasureTheory FractionalNecas Grad Algsuperdiff.Section4.Support
open scoped ENNReal

/-- Reading a normalized spatial L² norm as an extended norm on the
probability measure of the same cube. -/
theorem block_normalizedL2On_eq_eLpNorm {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    (z : Vec d) {r : ℝ} (hr : 0 < r) {g : Vec d → E}
    (hg : MemLp g 2 (necasCubeMeasure z r)) :
    ENNReal.ofReal (normalizedL2On (openCube z r) (fun x => ‖g x‖)) =
      eLpNorm g 2 (necasCubeMeasure z r) := by
  rw [hg.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
    show (2 : ℝ≥0∞).toReal = 2 by norm_num, necas_cube_measure_eq_restrict z hr,
    integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg hr.le _)),
    smul_eq_mul, normalizedL2On, volumeAverage, Classical.volume_openCube_side z hr,
    ENNReal.toReal_ofReal (pow_nonneg hr.le _), Real.sqrt_eq_rpow]
  simp only [Real.rpow_two, one_div]

/-- Stationarity and the monotonicity of the spatial norms on a probability
cube give the order-64 moment bound. -/
theorem block_stationary_spatial_l2_moment {d : ℕ} {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    {G : ShellSequence d → HilbertVec d} (hG : Measurable G) (hG64 : MemLp G 64 P.toMeasure)
    (z : Vec d) {r : ℝ} (hr : 0 < r) :
    let D (ω : ShellSequence d) := normalizedL2On (openCube z r)
      (fun x => ‖shellRealization G ω x‖)
    MemLp D 64 P.toMeasure ∧ eLpNorm D 64 P.toMeasure ≤ eLpNorm G 64 P.toMeasure := by
  intro D
  let η := necasCubeMeasure z r
  let : IsProbabilityMeasure η := ⟨by
    dsimp only [η]
    rw [necas_cube_measure_eq_restrict z hr, Measure.smul_apply, Measure.restrict_apply_univ,
      Classical.volume_openCube_side z hr, smul_eq_mul,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hr.le _)),
      inv_mul_cancel₀ (pow_pos hr d).ne', ENNReal.ofReal_one]⟩
  let Q := openCube z r
  let μ := P.toMeasure
  let ν : Measure (Vec d) := volume.restrict Q
  have hQ : volume Q < ∞ := by
    change volume (openCube z r) < ∞
    rw [Classical.volume_openCube_side z hr]
    exact ENNReal.ofReal_lt_top
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hQ.ne
  have hG2 : MemLp G 2 μ := hG64.mono_exponent (by norm_num)
  have hg := memLp_shellRealization hG2 hP ν
  have hi := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  have havg : AEStronglyMeasurable (fun ω => volumeAverage Q
      (fun x => ‖shellRealization G ω x‖ ^ 2)) μ :=
    (hi.integral_prod_left.const_mul (volume Q).toReal⁻¹).aestronglyMeasurable
  have hD : AEStronglyMeasurable D μ := Real.continuous_sqrt.comp_aestronglyMeasurable havg
  have hD0 (ω : ShellSequence d) : 0 ≤ D ω := normalizedL2On_nonneg _ _
  have hpoint : ∀ᵐ ω ∂μ, ‖D ω‖ₑ ^ (64 : ℝ) ≤
      ∫⁻ x, ‖shellRealization G ω x‖ₑ ^ (64 : ℝ) ∂η := by
    filter_upwards [ae_memLp_two_shellRealization hP hG hG2 η] with ω hω
    rw [← ofReal_norm, Real.norm_of_nonneg (hD0 ω), block_normalizedL2On_eq_eLpNorm z hr hω]
    have hm := eLpNorm_le_eLpNorm_of_exponent_le (μ := η) (f := shellRealization G ω)
      (by norm_num : (2 : ℝ≥0∞) ≤ 64)
    refine (ENNReal.rpow_le_rpow hm (by norm_num)).trans_eq ?_
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hω.aestronglyMeasurable,
      show (64 : ℝ≥0∞).toReal = 64 by norm_num, ← ENNReal.rpow_mul,
      show (1 / 64 : ℝ) * 64 = 1 by norm_num, ENNReal.rpow_one]
  let T := Function.uncurry (shellRealization (id : ShellSequence d → ShellSequence d))
  have hT : Measurable T := measurable_shellRealization measurable_id
  have hf : Measurable (fun ω => ‖G ω‖ₑ ^ (64 : ℝ)) := hG.enorm.pow_const _
  have hlin : (∫⁻ ω, ∫⁻ x, ‖shellRealization G ω x‖ₑ ^ (64 : ℝ) ∂η ∂μ) =
      ∫⁻ ω, ‖G ω‖ₑ ^ (64 : ℝ) ∂μ := by
    have hprod := lintegral_prod ((fun ω => ‖G ω‖ₑ ^ (64 : ℝ)) ∘ T)
      (μ := μ) (ν := η) (hf.comp hT).aemeasurable
    refine hprod.symm.trans ?_
    have hmap := lintegral_map (μ := μ.prod η) hf hT
    refine hmap.symm.trans ?_
    rw [map_shell_shift_prod hP η, measure_univ, one_smul]
  have hbound : eLpNorm D 64 μ ≤ eLpNorm G 64 μ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hD,
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hG.aestronglyMeasurable,
      show (64 : ℝ≥0∞).toReal = 64 by norm_num]
    exact ENNReal.rpow_le_rpow ((lintegral_mono_ae hpoint).trans_eq hlin) (by norm_num)
  exact ⟨memLp_iff.mpr (hbound.trans_lt hG64.eLpNorm_lt_top), hbound⟩

end SpontaneousStochasticity.Energy
