module

public import SpontaneousStochasticity.Composite.CutoffMeanDefect
public import SpontaneousStochasticity.Composite.CutoffEllipticity

/-! # Cutoff fields at their own scale -/

public section

namespace SpontaneousStochasticity.Composite

open Algsuperdiff.Section3 Filter Homogenization MeasureTheory
open SpontaneousStochasticity.CoarseObservables SpontaneousStochasticity.Grad
open scoped ENNReal Topology

/-- At each cutoff, one constant bounds the mean defect and the relative
ellipticity moments in both orientations. The same coefficient laws
have the cutoff scalar and vanishing mean defect at larger scales. -/
theorem cutoff_fields_own_scale (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ 8 * γ₀ ≤ 1 / 512 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ (P : ProbabilityMeasure (ShellSequence d))
        (hP : ShellLaw d γ cstar P) (r : ℤ) (ν : {v : ℝ // 0 < v})
        (adjoint : Bool) (z : Vec d) (p : ℝ), 1 ≤ p →
        let hκ := Blocks.retainedShellSum_cutoff_isStationarySkewField hP r
        let μ := if adjoint then shellSkewCoeffLaw P ν.1 (stationarySkewField_neg hκ)
          else shellSkewCoeffLaw P ν.1 hκ
        let M := cutoffABKModel P hP ν
        let T := Cutoff.translateCutoffSample z ∘ (if adjoint then Cutoff.negateCutoffSample else id)
        let S := effectiveDiffusivity P hP r ν
        shellEffectiveConductivity μ = S.1 ∧ Tendsto (shellMeanDefect μ) atTop (𝓝 0) ∧
        shellMeanDefect μ r ≤ C * γ ∧
        eLpNorm (fun ω => relativeCoarseEllipticity (originCube d r)
          (Cutoff.coefficientCutoffTriadicCoeffFamily M r (T ω)) (1 / 64) S)
          (ENNReal.ofReal p) (Cutoff.cutoffSampleLaw M).toMeasure ≤ ENNReal.ofReal (C * p ^ 4) := by
  obtain ⟨C₁, g₁, hC₁, hg₁, hg₁', hmean⟩ := cutoff_meanDefect_bound d cstar hcstar
  obtain ⟨C₂, g₂, _, hg₂, _, hell⟩ := cutoff_relativeEllipticity_moments d cstar hcstar
  refine ⟨max C₁ C₂, min g₁ g₂, hC₁.trans_le (le_max_left _ _), lt_min hg₁ hg₂,
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)).trans hg₁', ?_⟩
  intro γ hγ hsmall P hP r ν adjoint z p hp hκ μ M T S
  obtain ⟨⟨hs, hlim⟩, ⟨hst, hlimt⟩⟩ := cutoff_effectiveConductivity_and_defect_limit hP r ν
  obtain ⟨hJ, hJt⟩ := hmean γ hγ (hsmall.trans (min_le_left _ _)) P hP r ν
  have he := (hell γ hγ (hsmall.trans (min_le_right _ _)) P hP r ν z adjoint p hp).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (by positivity)))
  have hC := mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) hγ.le
  cases adjoint
  · exact ⟨hs, hlim, hJ.trans hC, he⟩
  · exact ⟨hst, hlimt, hJt.trans hC, he⟩

end SpontaneousStochasticity.Composite
