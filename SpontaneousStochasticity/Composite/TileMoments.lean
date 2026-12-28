module

public import SpontaneousStochasticity.Composite.TileEllipticity
public import Algsuperdiff.Section3.Cutoff.Symmetry
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! # The three fixed-cutoff tile estimates

A translated tile is read by translating the cutoff sample first, so that
the domain and its entire subdivision are translated together.
-/

public section

namespace SpontaneousStochasticity.Composite

open Algsuperdiff.Section3 MeasureTheory Homogenization
open SpontaneousStochasticity.CoarseObservables
open scoped ENNReal

private theorem cutoff_translate_measurePreserving {d : ℕ} (M : ABKModel d) (z : Vec d) :
    MeasurePreserving (Cutoff.translateCutoffSample z)
      (Cutoff.cutoffSampleLaw M).toMeasure (Cutoff.cutoffSampleLaw M).toMeasure := by
  refine ⟨Cutoff.measurable_translateCutoffSample z, ?_⟩
  exact Cutoff.map_translateCutoffSample_cutoffSampleLaw M z

/-- The cutoff tile moments of the two ellipticity factors and the defect.
The last inequality is the source fourth-moment bound, expressed as the
square of the L² norm of the squared defect. -/
theorem cutoff_tile_moments (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ c C γ₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < γ₀ ∧ 8 * γ₀ ≤ 1 / 512 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
          (m : ℤ) (ν : {v : ℝ // 0 < v}) (z : Vec d) (p : ℝ), 1 ≤ p →
          let M := cutoffABKModel P hP ν
          let q : CoarseEllipticityExponent := .finite ⟨2, by norm_num⟩
          let s := (1 / 512 : ℝ)
          let a := (effectiveDiffusivity P hP m ν : ℝ)
          let T := Cutoff.translateCutoffSample z
          let μ := (Cutoff.cutoffSampleLaw M).toMeasure
          let X := Observable.cutoffHomogenizationError M m ⟨s, by norm_num⟩
          eLpNorm (fun ω => a * Observable.cutoffLowerEllipticityInv M m m s (by norm_num) q (T ω))
            (ENNReal.ofReal p) μ ≤
              ENNReal.ofReal (C * (1 + Real.exp (-c / γ) * p ^ (32 / 15 : ℝ))) ∧
          eLpNorm (fun ω => a⁻¹ * Observable.cutoffUpperEllipticity M m m s (by norm_num) q (T ω))
            (ENNReal.ofReal p) μ ≤
              ENNReal.ofReal (C * (1 + γ * p + Real.exp (-c / γ) * p ^ (16 / 5 : ℝ))) ∧
          (eLpNorm (fun ω => (X (T ω)) ^ 2) 2 μ) ^ (2 : ℕ) ≤ ENNReal.ofReal (C * γ ^ 2) := by
  obtain ⟨c, C₁, g₁, hc, hC₁, hg₁, hg₁s, hell⟩ := cutoff_tile_ellipticity_moments d cstar hcstar
  obtain ⟨c₂, C₂, g₂, hc₂, hC₂, hg₂, _, hdef⟩ := cutoff_own_scale_defect_moments d cstar hcstar
  let B := C₂ * (2 + 16 * c₂⁻¹)
  have hB : 0 < B := by dsimp only [B]; positivity
  let C := max C₁ (B ^ 2)
  let g := min g₁ g₂
  have hC : 0 < C := hC₁.trans_le (le_max_left _ _)
  let s := (1 / 512 : ℝ)
  refine ⟨c, C, g, hc, hC, lt_min hg₁ hg₂,
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)).trans hg₁s, ?_⟩
  intro γ hγ hγg P hP m ν z p hp M q s' a T μ X
  obtain ⟨hL, hU⟩ := hell γ hγ (hγg.trans (min_le_left _ _)) P hP m ν p hp
  have hX := hdef γ hγ (hγg.trans (min_le_right _ _)) P hP m ν s 2
    (by norm_num [s]) (by norm_num [s]) (by norm_num)
  let L := fun ω => a * Observable.cutoffLowerEllipticityInv M m m s' (by norm_num [s']) q ω
  let U := fun ω => a⁻¹ * Observable.cutoffUpperEllipticity M m m s' (by norm_num [s']) q ω
  have hZ : MeasurePreserving T μ μ := cutoff_translate_measurePreserving M z
  have hlm : Measurable L :=
    measurable_const.mul (Observable.measurable_cutoffLowerEllipticityInv M m m s' _ q)
  have hum : Measurable U :=
    measurable_const.mul (Observable.measurable_cutoffUpperEllipticity M m m s' _ q)
  have hxm : Measurable (fun ω => (X ω) ^ 2) :=
    (Observable.measurable_cutoffHomogenizationError M m ⟨s', by norm_num [s']⟩).pow_const _
  refine ⟨?_, ?_, ?_⟩
  · change eLpNorm (L ∘ T) _ _ ≤ _
    rw [eLpNorm_comp_measurePreserving hlm.aestronglyMeasurable hZ]
    exact hL.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  · change eLpNorm (U ∘ T) _ _ ≤ _
    rw [eLpNorm_comp_measurePreserving hum.aestronglyMeasurable hZ]
    exact hU.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  · change (eLpNorm ((fun ω => (X ω) ^ 2) ∘ T) 2 μ) ^ (2 : ℕ) ≤ _
    rw [eLpNorm_comp_measurePreserving hxm.aestronglyMeasurable hZ]
    have hexp : Real.exp (-c₂ / γ) ≤ γ / c₂ := by
      rw [neg_div, Real.exp_neg]
      nth_rw 2 [← inv_div]
      rw [inv_le_inv₀ (Real.exp_pos _) (div_pos hc₂ hγ)]
      have h := Real.add_one_le_exp (c₂ / γ)
      linarith only [h]
    have hlin : eLpNorm (fun ω => (X ω) ^ 2) 2 μ ≤ ENNReal.ofReal (B * γ) := by
      norm_num only [ENNReal.ofReal_ofNat] at hX
      apply hX.trans (ENNReal.ofReal_le_ofReal _)
      calc
        _ ≤ C₂ * (2 * γ + 16 * (γ / c₂)) :=
          mul_le_mul_of_nonneg_left (add_le_add_right
            (mul_le_mul_of_nonneg_left hexp (by norm_num)) _) hC₂.le
        _ = _ := by dsimp only [B]; ring
    refine (pow_le_pow_left' hlin 2).trans ?_
    rw [← ENNReal.ofReal_pow (mul_nonneg hB.le hγ.le), mul_pow]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

end SpontaneousStochasticity.Composite
