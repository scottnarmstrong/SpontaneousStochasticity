module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Groups
import SpontaneousStochasticity.BlockExpansion.Matrix.Smoothing
import SpontaneousStochasticity.BlockExpansion.Matrix.Control
import SpontaneousStochasticity.Dirmean.LocalPairing
import SpontaneousStochasticity.Classical.CubeGeometry
import Algsuperdiff.Section4.Provider.ExcessDecay.RecutAtoms

/-! # Spatial averaging of the mollified-gradient error -/

public section

namespace SpontaneousStochasticity.BlockExpansion.Matrix

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support Algsuperdiff.Frozen.Assumptions
open Interfaces.Dirmean Pairing
open scoped ENNReal

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

open Algsuperdiff.Section4.Provider.ExcessDecay

theorem energy_restrict (ν s : ℝ) (m : ℤ) (g : Vec d → Vec d) :
    energy ν s (cube (0 : Vec d) (m+3)) g ≤
      ENNReal.ofReal (Real.sqrt ((9 : ℝ)^d)) * energy ν s (cube (0 : Vec d) (m+5)) g := by
  let K := ENNReal.ofReal ((9 : ℝ)^d)
  have he : volume (cube (0 : Vec d) (m+5)) ≤ K * volume (cube (0 : Vec d) (m+3)) := by
    rw [cube,cube,Classical.volume_openCube_side _ (by positivity),
      Classical.volume_openCube_side _ (by positivity)]
    unfold K
    rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow,
      show (9 : ℝ) = 3 ^ (2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0),
      show 2 + (m+3) = m+5 by omega]
  have hb := eLpNorm_le_of_volume_le (Dirmean.dirichlet_openCube_mono 0 (by omega))
    (ENNReal.ofReal_ne_zero_iff.mpr (by positivity)) ENNReal.ofReal_ne_top he (HilbertVec.ofVec ∘ g)
  unfold energy
  rw [Real.sqrt_eq_rpow ((9 : ℝ)^d), ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    mul_left_comm]
  exact mul_le_mul_right hb _

private theorem average_bound (η : Measure (Vec d)) [IsProbabilityMeasure η]
    (F : ShellSequence d → Vec d → HilbertVec d)
    (hf : Measurable (Function.uncurry F)) {B : ℝ}
    (h : ∀ x, eLpNorm (fun ω => F ω x) 24 P.toMeasure ≤ ENNReal.ofReal B) :
    eLpNorm (fun ω => eLpNorm (F ω) 2 η) 24 P.toMeasure ≤ ENNReal.ofReal B := by
  let Z := fun ω => eLpNorm (F ω) 2 η
  have hm (ω) : Measurable (F ω) := hf.comp (measurable_const.prodMk measurable_id)
  have hZ : Measurable Z := by
    have hh : Z = fun ω => (∫⁻ x, ‖F ω x‖ₑ ^ (2 : ℝ≥0∞).toReal ∂η) ^
        (1 / (2 : ℝ≥0∞).toReal) := by
      funext ω
      exact eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
        (hm ω).aestronglyMeasurable
    rw [hh]
    exact (hf.enorm.pow_const _).lintegral_prod_right'.pow_const _
  have hp (ω) : ‖Z ω‖ₑ ^ (24 : ℝ) ≤ ∫⁻ x, ‖F ω x‖ₑ ^ (24 : ℝ) ∂η := by
    rw [enorm_eq_self]
    refine (ENNReal.rpow_le_rpow
      (eLpNorm_le_eLpNorm_of_exponent_le (f := F ω) (μ := η) (by norm_num : (2 : ℝ≥0∞) ≤ 24))
      (by norm_num)).trans_eq ?_
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
      (hm ω).aestronglyMeasurable, show (24 : ℝ≥0∞).toReal = 24 by norm_num,
      ← ENNReal.rpow_mul, show (1 / 24 : ℝ) * 24 = 1 by norm_num, ENNReal.rpow_one]
  have hx (x) : (∫⁻ ω, ‖F ω x‖ₑ ^ (24 : ℝ) ∂P.toMeasure) ≤ ENNReal.ofReal B ^ (24 : ℝ) := by
    have hh := ENNReal.rpow_le_rpow (h x) (by norm_num : (0 : ℝ) ≤ 24)
    have hfx : Measurable (fun ω => F ω x) := hf.comp (measurable_id.prodMk measurable_const)
    rwa [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
      hfx.aestronglyMeasurable, show (24 : ℝ≥0∞).toReal = 24 by norm_num,
      ← ENNReal.rpow_mul, show (1 / 24 : ℝ) * 24 = 1 by norm_num, ENNReal.rpow_one] at hh
  have hh := lintegral_mono (μ := P.toMeasure) hp
  rw [lintegral_lintegral_swap (hf.enorm.pow_const (24 : ℝ)).aemeasurable] at hh
  have hb := hh.trans (lintegral_mono hx)
  rw [lintegral_const, measure_univ, mul_one] at hb
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
    hZ.aestronglyMeasurable, show (24 : ℝ≥0∞).toReal = 24 by norm_num]
  refine (ENNReal.rpow_le_rpow hb (by norm_num : 0 ≤ (1/24 : ℝ))).trans_eq ?_
  rw [← ENNReal.rpow_mul, show (24 : ℝ) * (1/24) = 1 by norm_num, ENNReal.rpow_one]

/-- The order-24 estimate of Lemma 4.15 also holds for the spatial root mean square. -/
theorem smooth_moment (hP : ShellLaw d γ cstar P) (ν : Set.Ioi (0 : ℝ)) (m : ℤ)
    (b : Bool) (e : Vec d) {ζ : Vec d → ℝ} (hζ : IsKernel ζ) {B : ℝ}
    (h : ∀ x, Moment P 24 B (fun ω =>
      smooth ζ m (gradient hP ν m b e ω) x - HilbertVec.ofVec e)) :
    eLpNorm (fun ω => spatialL2 (cube (0 : Vec d) (m+2))
      (fun x => smooth ζ m (gradient hP ν m b e ω) x - HilbertVec.ofVec e))
      24 P.toMeasure ≤ ENNReal.ofReal B := by
  obtain ⟨h0,ht⟩ := cube_volume (0 : Vec d) (m+2)
  let := isProbabilityMeasure_normalizedVolumeMeasureOn h0 ht
  apply average_bound (normalizedVolumeMeasureOn (cube (0 : Vec d) (m+2)))
    (fun ω x => smooth ζ m (gradient hP ν m b e ω) x - HilbertVec.ofVec e)
  · let G := correction hP ν m b e
    have hg := Grad.measurable_shellRealization (Lp.stronglyMeasurable G).measurable
    have hk : Continuous (Radial.radialMollifier ζ m) :=
      continuous_const.mul (hζ.1.continuous.comp (show Continuous (fun x : Vec d => ((3 : ℝ)^m)⁻¹ • x) by fun_prop))
    have hj : Measurable (fun z : (ShellSequence d × Vec d) × Vec d =>
        Radial.radialMollifier ζ m (z.1.2 - z.2) •
        (HilbertVec.ofVec e + Grad.shellRealization G z.1.1 z.2)) :=
      (hk.measurable.comp ((measurable_snd.comp measurable_fst).sub measurable_snd)).smul
        (measurable_const.add (hg.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
    simp only [smooth_full hζ]
    exact hj.stronglyMeasurable.integral_prod_right'.measurable.sub measurable_const
  · intro x
    simpa only [Moment, ENNReal.ofReal_ofNat] using h x

end SpontaneousStochasticity.BlockExpansion.Matrix
