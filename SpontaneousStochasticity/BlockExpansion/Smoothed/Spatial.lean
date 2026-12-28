module

public import SpontaneousStochasticity.BlockExpansion.Smoothed.Difference
import SpontaneousStochasticity.BlockExpansion.Smoothed.Measurable
import SpontaneousStochasticity.BlockExpansion.Smoothed.Moments
import SpontaneousStochasticity.BlockExpansion.Smoothed.Smooth
import SpontaneousStochasticity.BlockExpansion.Smoothed.Top

/-! # Stationarity and the spatial norm of the averaged difference -/

public section

namespace SpontaneousStochasticity.BlockExpansion.Smoothed

open MeasureTheory Homogenization Grad Interfaces.Common
open scoped ENNReal

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

open FractionalNecas Algsuperdiff.Frozen.Assumptions

private theorem spatial_bound (hP : ShellLaw d γ cstar P)
    {G : ShellSequence d → HilbertVec d} (hG : Measurable G) (j : ℤ) :
    eLpNorm (fun ω => spatialL2 (cube 0 j) (shellRealization G ω)) 24 P.toMeasure ≤
      eLpNorm G 24 P.toMeasure := by
  let η := necasCubeMeasure (0 : Vec d) ((3 : ℝ) ^ j)
  let : IsProbabilityMeasure η := normalized_prob 0 j
  let D := fun ω => spatialL2 (cube 0 j) (shellRealization G ω)
  have hD : Measurable D := spatial_measurable _ (measurable_shellRealization hG) j
  have hp (ω : ShellSequence d) : ‖D ω‖ₑ ^ (24 : ℝ) ≤
      ∫⁻ x, ‖shellRealization G ω x‖ₑ ^ (24 : ℝ) ∂η := by
    have hm : Measurable (shellRealization G ω) :=
      (measurable_shellRealization hG).comp (measurable_const.prodMk measurable_id)
    rw [enorm_eq_self, show D ω = eLpNorm (shellRealization G ω) 2 η by
      rw [show D ω = spatialL2 (cube 0 j) (shellRealization G ω) from rfl, spatialL2,
        normalized_measure]]
    have h := eLpNorm_le_eLpNorm_of_exponent_le (μ := η) (f := shellRealization G ω)
      (by norm_num : (2 : ℝ≥0∞) ≤ 24)
    refine (ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 24)).trans_eq ?_
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hm.aestronglyMeasurable,
      ENNReal.toReal_ofNat, ← ENNReal.rpow_mul, show (1 / 24 : ℝ) * 24 = 1 by norm_num,
      ENNReal.rpow_one]
  let T := Function.uncurry (shellRealization (id : ShellSequence d → ShellSequence d))
  have hT : Measurable T := measurable_shellRealization measurable_id
  have hf : Measurable (fun ω => ‖G ω‖ₑ ^ (24 : ℝ)) := hG.enorm.pow_const _
  have he : (∫⁻ ω, ∫⁻ x, ‖shellRealization G ω x‖ₑ ^ (24 : ℝ) ∂η ∂P.toMeasure) =
      ∫⁻ ω, ‖G ω‖ₑ ^ (24 : ℝ) ∂P.toMeasure := by
    refine (lintegral_prod ((fun ω => ‖G ω‖ₑ ^ (24 : ℝ)) ∘ T)
      (μ := P.toMeasure) (ν := η) (hf.comp hT).aemeasurable).symm.trans ?_
    refine (lintegral_map (μ := P.toMeasure.prod η) hf hT).symm.trans ?_
    rw [map_shell_shift_prod hP η, measure_univ, one_smul]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hD.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hG.aestronglyMeasurable,
    ENNReal.toReal_ofNat]
  exact ENNReal.rpow_le_rpow ((lintegral_mono hp).trans_eq he) (by norm_num)

variable {hP : ShellLaw d γ cstar P} (b : Expansion hP)

/-- The bound at the origin controls every fixed point and the normalized
spatial L² norm on the cube four scales above the cutoff. -/
theorem translate_average {ζ : Vec d → ℝ} (hζ : IsKernel ζ) {B : ℝ}
    (h : Moment P 24 B (fun ω => averaged b ζ ω 0)) :
    (∀ x, Moment P 24 B (fun ω => averaged b ζ ω x)) ∧
    Moment P 24 B (fun ω => spatialL2 (b.Q 4) (averaged b ζ ω)) := by
  let f := fun ω => averaged b ζ ω 0
  have hw (ω : ShellSequence d) (x y : Vec d) :
      b.dw (ShellField.translateSequence x ω) y = b.dw ω (y + x) := by
    simp only [Expansion.dw, Pi.sub_apply, Expansion.dv, Expansion.du, grad_shift]
  have he : averaged b ζ = shellRealization f := by
    funext ω x
    exact shift hζ b.m b.dw hw x ω
  have hm := (mem h).aestronglyMeasurable
  rw [he]
  refine ⟨fun x => (eLpNorm_comp_measurePreserving hm
    (Shell.measurePreserving_translate hP x)).le.trans h, ?_⟩
  let G := hm.mk f
  have hG : Measurable G := hm.stronglyMeasurable_mk.measurable
  have heq : (fun ω => spatialL2 (b.Q 4) (shellRealization f ω)) =ᵐ[P.toMeasure]
      (fun ω => spatialL2 (b.Q 4) (shellRealization G ω)) := by
    filter_upwards [ae_ae_shellRealization_congr hP hm.ae_eq_mk] with ω ho
    exact eLpNorm_congr_ae (Measure.ae_smul_measure (ae_restrict_of_ae ho) _)
  unfold Moment at *
  rw [eLpNorm_congr_ae heq, ENNReal.ofReal_ofNat]
  rw [ENNReal.ofReal_ofNat, eLpNorm_congr_ae hm.ae_eq_mk] at h
  exact (spatial_bound hP hG _).trans h

end SpontaneousStochasticity.BlockExpansion.Smoothed
