module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Local
public import SpontaneousStochasticity.FractionalNecas.OpenCube
public import Homogenization.Sobolev.Fractional.EuclideanWsp
import SpontaneousStochasticity.BlockExpansion.LocalEstimates.Oscillation
import SpontaneousStochasticity.LocalBlock.NormalizedLoad
import SpontaneousStochasticity.FractionalCaccioppoli.LoadTranslation
import SpontaneousStochasticity.Bilinear.LoadContinuity
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # The fractional load in the physical coordinates of the comparison cube -/

public section

namespace SpontaneousStochasticity.BlockExpansion.LocalEstimates

open Homogenization MeasureTheory Pairing
open scoped ENNReal

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

open FractionalNecas Algsuperdiff.Section4.Support

theorem cube_measure_eq (z : Vec d) (k : ℤ) :
    necasCubeMeasure z ((3 : ℝ) ^ k) = (volume (cube z k))⁻¹ • volume.restrict (cube z k) := by
  rw [necas_cube_measure_eq_restrict _ (by positivity), cube,
    Classical.volume_openCube_side _ (by positivity), ENNReal.ofReal_inv_of_pos (by positivity)]

private theorem load_L2 (z : Vec d) (k : ℤ) {F : Vec d → Vec d}
    (hF : ContinuousOn F (closure (cube z k))) : MemVectorL2 (cube z k) F := by
  have hc : IsCompact (closure (cube z k)) := CutoffRegularity.localDepth_isCompact_closure k z
  have hm := (cube_open z k).measurableSet
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn hF
  have htop : MemLp F ⊤ (volume.restrict (cube z k)) :=
    memLp_top_of_bound ((hF.mono subset_closure).aestronglyMeasurable hm) B
      ((ae_restrict_mem hm).mono fun x hx => hB x (subset_closure hx))
  let : IsFiniteMeasure (volume.restrict (cube z k)) := ⟨by
    rw [Measure.restrict_apply_univ, cube, Classical.volume_openCube_side _ (by positivity)]
    exact ENNReal.ofReal_lt_top⟩
  exact htop.mono_exponent le_top

/-- At up to three scales above the cutoff the normalized Hölder load
controls the fractional load of order three eighths. -/
theorem fractional_load (d : ℕ) [NeZero d] :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (m k : ℤ), k ≤ m+3 → ∀ (z : Vec d) (β s : ℝ),
    0 < β → β ≤ 1/4 → 0 < s → ∀ F : Vec d → Vec d,
    pairingHolderSeminormOn (closure (cube z k)) (1-β) (HilbertVec.ofVec ∘ F) < ∞ →
    let Q := cube z k
    let μ := necasCubeMeasure z ((3 : ℝ) ^ k)
    let G := cubeEuclideanWspKernel ⟨3 / 8, by norm_num, by norm_num⟩ FiniteLpExponent.two F
    MemVectorL2 Q F ∧ MemLp (fun x => HilbertVec.ofVec (F x)) 2 μ ∧
      MemLp G 2 (μ.prod (volume.restrict Q)) ∧
      (ENNReal.ofReal s)⁻¹ * ENNReal.ofReal ((3 : ℝ) ^ ((3/8 : ℝ) * (k : ℝ))) *
        eLpNorm G 2 (μ.prod (volume.restrict Q)) ≤ ENNReal.ofReal B * loadSize m β s Q F := by
  obtain ⟨C, hC, h⟩ := LocalBlock.localBlock_normalizedFractionalLoad d
  refine ⟨max 1 C, le_max_left _ _, ?_⟩
  intro m k hk z β s hβ hβ' hs F hF Q μ G
  have hc : ContinuousOn F (closure Q) :=
    (HilbertVec.continuousLinearEquivVec d).continuous.comp_continuousOn
      (Bilinear.bilinear_continuousOn_of_finite_holder (by linarith : 0 < 1-β) hF)
  have ht : loadSize m β s Q F ≠ ∞ := (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    ((seminorm_mono subset_closure _ _).trans_lt hF)).ne
  obtain ⟨hmem, hn⟩ := h m k hk β s (loadSize m β s Q F).toReal hβ hβ' hs
    ENNReal.toReal_nonneg z Q F Set.Subset.rfl hc (ENNReal.ofReal_toReal ht).symm.le
  have he : ENNReal.ofReal ((volume Q).toReal⁻¹) • volume.restrict Q = μ := by
    dsimp only [μ, Q, cube]
    rw [necas_cube_measure_eq_restrict _ (by positivity), Classical.volume_openCube_side _ (by positivity),
      ENNReal.toReal_ofReal (by positivity)]
  have tr := FractionalCaccioppoli.caccLoad_openCube_translate z k
    ⟨3/8, by norm_num, by norm_num⟩ FiniteLpExponent.two F
  dsimp only at tr hn
  rw [he] at tr
  have h₁ := tr.1.mp hmem.1
  have h₂ := tr.2.1.mp hmem.2
  rw [tr.2.2, FiniteLpExponent.two_exponent, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_inv_of_pos hs, ENNReal.ofReal_mul hC, ENNReal.ofReal_toReal ht] at hn
  rw [FiniteLpExponent.two_exponent] at h₁ h₂
  exact ⟨load_L2 z k hc, h₁, h₂, hn.trans
    (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) le_rfl)⟩

end SpontaneousStochasticity.BlockExpansion.LocalEstimates
