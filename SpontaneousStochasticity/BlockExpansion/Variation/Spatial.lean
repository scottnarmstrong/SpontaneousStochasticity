module

public import SpontaneousStochasticity.BlockExpansion.Variation.Smoothing
import Mathlib.Topology.Order.IsLUB

/-! # Measurable spatial norms and averaging of pointwise moments -/

@[expose] public section

namespace SpontaneousStochasticity.BlockExpansion.Variation

open MeasureTheory Homogenization Grad Pairing Interfaces.Common Interfaces.Blocksetup
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section4.Support
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
  {hP : ShellLaw d γ cstar P}

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {g : ShellSequence d → Vec d → E}

theorem measurable_slice (μ : Measure (Vec d)) [SFinite μ]
    (hg : Measurable (Function.uncurry g)) :
    Measurable (fun ω => eLpNorm (g ω) 2 μ) := by
  have hm : Measurable (fun ω => ∫⁻ x, ‖g ω x‖ₑ ^ (2 : ℝ) ∂μ) :=
    (hg.enorm.pow_const (2 : ℝ)).lintegral_prod_right
  have hf (ω) : eLpNorm (g ω) 2 μ = (∫⁻ x, ‖g ω x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
    have H : AEStronglyMeasurable (g ω) μ :=
      (hg.comp (measurable_prodMk_left :
        Measurable (Prod.mk ω : Vec d → ShellSequence d × Vec d))).aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) H]
    norm_num
  simp_rw [hf]
  exact hm.pow_const _

noncomputable abbrev cubeProb (j : ℤ) : Measure (Vec d) :=
  (volume (cube (0 : Vec d) j))⁻¹ • volume.restrict (cube (0 : Vec d) j)

theorem probability (j : ℤ) : IsProbabilityMeasure (cubeProb (d := d) j) := by
  constructor
  rw [cubeProb, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul, cube_volume]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top

theorem measurable_energy (ν s : ℝ) (j : ℤ) {t : ShellSequence d → Vec d → Vec d}
    (ht : Measurable (Function.uncurry t)) :
    Measurable (fun ω => energy ν s (cube 0 j) (t ω)) := by
  let := probability (d := d) j
  exact measurable_const.mul (measurable_slice (cubeProb j) (g := fun ω => HilbertVec.ofVec ∘ t ω)
    ((HilbertVec.ofVecL d).continuous.measurable.comp ht))

/-- The order twelve estimate survives normalized spatial averaging without
any stationarity assumption on the input. -/
theorem spatial_moment (j : ℤ) {A : ℝ} (hA : 0 ≤ A) (hg : Measurable (Function.uncurry g))
    (h : ∀ x ∈ cube 0 j, Moment P 12 A (fun ω => g ω x)) :
    Bound P 12 A (fun ω => spatialL2 (cube 0 j) (g ω)) := by
  let μ := cubeProb (d := d) j
  let := probability (d := d) j
  let D := fun ω => eLpNorm (g ω) 2 μ
  have hD : Measurable D := measurable_slice μ hg
  have hp (ω) : ‖D ω‖ₑ ^ (12 : ℝ) ≤ ∫⁻ x, ‖g ω x‖ₑ ^ (12 : ℝ) ∂μ := by
    have hm : AEStronglyMeasurable (g ω) μ :=
      (hg.comp (measurable_prodMk_left :
        Measurable (Prod.mk ω : Vec d → ShellSequence d × Vec d))).aestronglyMeasurable
    simp only [D, enorm_eq_self]
    refine (ENNReal.rpow_le_rpow (eLpNorm_le_eLpNorm_of_exponent_le
      (μ := μ) (f := g ω) (by norm_num : (2 : ℝ≥0∞) ≤ 12)) (by norm_num)).trans_eq ?_
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hm,
      show (12 : ℝ≥0∞).toReal = 12 by norm_num, ← ENNReal.rpow_mul,
      show (1 / 12 : ℝ) * 12 = 1 by norm_num, ENNReal.rpow_one]
  have hi : ∀ᵐ x ∂μ, (∫⁻ ω, ‖g ω x‖ₑ ^ (12 : ℝ) ∂P.toMeasure) ≤
      ENNReal.ofReal A ^ (12 : ℝ) := by
    apply Measure.ae_smul_measure
    filter_upwards [ae_restrict_mem (cube_open (0 : Vec d) j).measurableSet] with x hx
    have he := h x hx
    have hm := (mem he).aestronglyMeasurable
    unfold Moment at he
    rw [ENNReal.ofReal_ofNat, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num)
      (by norm_num) hm, show (12 : ℝ≥0∞).toReal = 12 by norm_num] at he
    have hl := ENNReal.rpow_le_rpow he (by norm_num : (0 : ℝ) ≤ 12)
    rwa [← ENNReal.rpow_mul, show (1 / 12 : ℝ) * 12 = 1 by norm_num, ENNReal.rpow_one] at hl
  refine ⟨hA, ?_⟩
  change eLpNorm D (ENNReal.ofReal 12) P.toMeasure ≤ _
  rw [ENNReal.ofReal_ofNat, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num)
    (by norm_num) hD.aestronglyMeasurable, show (12 : ℝ≥0∞).toReal = 12 by norm_num]
  have hlin := lintegral_mono (μ := P.toMeasure) hp
  rw [lintegral_lintegral_swap (hg.enorm.pow_const (12 : ℝ)).aemeasurable] at hlin
  refine (ENNReal.rpow_le_rpow (hlin.trans (lintegral_mono_ae hi)) (by norm_num)).trans_eq ?_
  rw [lintegral_const, measure_univ, mul_one, ← ENNReal.rpow_mul,
    show (12 : ℝ) * (1/12) = 1 by norm_num, ENNReal.rpow_one]

/-- Countably many off-diagonal pairs suffice on an event where all the
sample paths are continuous. -/
theorem measurable_holder (U : Set (Vec d)) (α : ℝ)
    (hm : ∀ x, Measurable fun ω => g ω x) (hc : ∀ᵐ ω ∂P.toMeasure, Continuous (g ω)) :
    AEMeasurable (fun ω => pairingHolderSeminormOn U α (g ω)) P.toMeasure := by
  let T := {z : Vec d × Vec d // z.1 ∈ U ∧ z.2 ∈ U ∧ z.1 ≠ z.2}
  let f := fun ω (z : T) => ENNReal.ofReal
    (‖g ω z.1.1 - g ω z.1.2‖ / euclideanDist z.1.1 z.1.2 ^ α)
  obtain ⟨S, hS, hd⟩ := TopologicalSpace.exists_countable_dense T
  let := hS.to_subtype
  have hm' : Measurable (fun ω => ⨆ z : S, f ω z.1) :=
    Measurable.iSup fun z => ((hm _ |>.sub (hm _)).norm.div_const _).ennreal_ofReal
  apply hm'.aemeasurable.congr
  filter_upwards [hc] with ω hω
  have hdist : Continuous (fun z : T => euclideanDist z.1.1 z.1.2) := by
    simp only [euclideanDist, euclideanNorm_eq_norm_ofVec]
    exact ((HilbertVec.ofVecL d).continuous.comp
      (continuous_subtype_val.fst.sub continuous_subtype_val.snd)).norm
  have hn (z : T) : euclideanDist z.1.1 z.1.2 ≠ 0 :=
    euclideanDist_eq_zero_iff.not.mpr z.2.2.2
  have hf : Continuous (f ω) := by
    exact ENNReal.continuous_ofReal.comp
      (((hω.comp continuous_subtype_val.fst).sub (hω.comp continuous_subtype_val.snd)).norm.div
        (hdist.rpow_const (fun z => Or.inl (hn z))) (fun z =>
          (Real.rpow_pos_of_pos (lt_of_le_of_ne (euclideanDist_nonneg _ _) (hn z).symm) _).ne'))
  rw [hd.ciSup hf (OrderTop.bddAbove _)]
  apply le_antisymm
  · exact iSup_le fun z => le_iSup_of_le z.1.1 (le_iSup_of_le z.2.1
      (le_iSup_of_le z.1.2 (le_iSup_of_le z.2.2.1 (le_iSup_of_le z.2.2.2 le_rfl))))
  · exact iSup_le fun x => iSup_le fun hx => iSup_le fun y => iSup_le fun hy =>
      iSup_le fun hxy => le_iSup (f ω) ⟨(x,y), hx, hy, hxy⟩

end SpontaneousStochasticity.BlockExpansion.Variation
