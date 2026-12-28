module

public import SpontaneousStochasticity.Cellprob.CutoffMoment
public import Algsuperdiff.Section3.Cutoff.CoefficientFamily
public import Homogenization.Book.Ch02.HomogenizationError
import Algsuperdiff.Frozen.Section3.InductionBounds
import Algsuperdiff.Section4.Provider.BoundsEaL.MomentSplitter

/-! # All finite moments of the own-scale cutoff error -/

public section

namespace SpontaneousStochasticity.Cellprob

open Algsuperdiff.Section3 Algsuperdiff.Section3.Cutoff Algsuperdiff.Section3.Observable
open Algsuperdiff.Section4.Provider.BoundsEaL
open Homogenization Homogenization.Book.Ch02 Homogenization.IndependentSums MeasureTheory
open SpontaneousStochasticity.CoarseObservables
open scoped ENNReal

/-- At the source exponent `s=1/4`, Proposition 3.1 gives all finite
positive moments of the own-scale cutoff homogenization error. This uses
the literal error, with the canonical comparator, on the regular samples. -/
theorem cellprob_cutoffDefect_moment (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ gamma0 : ℝ, 0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧
      ∀ p : ℝ, 1 ≤ p → ∃ K : ℝ, 0 < K ∧
        ∀ gamma : ℝ, 0 < gamma → gamma ≤ gamma0 →
          ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
            (nu : {v : ℝ // 0 < v}) (m : ℤ),
            let A := cutoffABKModel P hP nu
            let g (j : OmegaReg d gamma) := Gauge.cutoffSampleOfOmegaReg A.shellPrefix.gamma_pos j
            (∫⁻ j : OmegaReg d gamma,
              ENNReal.ofReal (Book.Ch02.HomogenizationErrorOnCube (originCube d m) (1 / 4)
                .infinity (.finite 2) (coefficientCutoffTriadicCoeffFamily A m (g j))
                (isotropicComparatorMatrix (Annealed.sigmaBar A m))) ^ p
                  ∂Measure.comap Subtype.val P.toMeasure) ≤ ENNReal.ofReal K ^ p := by
  obtain ⟨C, hC, hbounds⟩ := Algsuperdiff.Frozen.Section3.induction_bounds d
  let g₀ := min (1 / 32 : ℝ) (C⁻¹ ^ (10 : ℕ) * cstar ^ (10 : ℕ))
  refine ⟨g₀, by dsimp [g₀]; positivity, min_le_left _ _, ?_⟩
  intro p hp
  let K := gammaTwoHalfMomentBound p (C * cstar⁻¹ * 4) 1
  have hp0 := zero_lt_one.trans_le hp
  have hK : 0 < K := by
    dsimp only [K]
    rw [gammaTwoHalfMomentBound_eq]
    positivity [gammaMomentConst_pos (by norm_num : (0 : ℝ) < 2),
      gammaMomentConst_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  refine ⟨K, hK, ?_⟩
  intro gamma hg hgamma P hP nu m A g
  have hs : (1 / 4 : ℝ) ∈ Set.Icc (8 * A.gamma) 1 := by
    have hh := hgamma.trans (min_le_left (1 / 32 : ℝ) (C⁻¹ ^ (10 : ℕ) * cstar ^ (10 : ℕ)))
    exact ⟨by change 8 * gamma ≤ 1 / 4; linarith only [hh], by norm_num⟩
  have hc : Disorder.cstar A = cstar := cutoffABKModel_cstar P hP nu
  have hsmall : A.gamma ≤ C⁻¹ ^ (10 : ℕ) * (Disorder.cstar A) ^ (10 : ℕ) := by
    rw [hc]
    exact hgamma.trans (min_le_right _ _)
  let s : {s : ℝ // 0 < s} := ⟨1 / 4, by norm_num⟩
  let X := cutoffHomogenizationError A m s
  have h := (hbounds A hsmall).1 m (1 / 4) hs
  have ha₁ : C * (Disorder.cstar A)⁻¹ * (1 / 4 : ℝ)⁻¹ * Real.sqrt A.gamma ≤
      C * cstar⁻¹ * 4 := by
    rw [hc]
    norm_num
    refine mul_le_of_le_one_right (by positivity) ?_
    apply Real.sqrt_le_iff.2 ⟨zero_le_one, ?_⟩
    change gamma ≤ _
    exact (hgamma.trans (min_le_left _ _)).trans (by norm_num)
  have ha₂ : Real.exp (-(C⁻¹ * (Disorder.cstar A) ^ 3 * A.gamma⁻¹)) ≤ 1 :=
    Real.exp_le_one_iff.2 (by rw [hc]; change -(C⁻¹ * cstar ^ 3 * gamma⁻¹) ≤ 0; exact neg_nonpos.mpr (by positivity))
  have hK' : gammaTwoHalfMomentBound p
      (C * (Disorder.cstar A)⁻¹ * (1 / 4 : ℝ)⁻¹ * Real.sqrt A.gamma)
      (Real.exp (-(C⁻¹ * (Disorder.cstar A) ^ 3 * A.gamma⁻¹))) ≤ K := by
    dsimp only [K]
    rw [gammaTwoHalfMomentBound_eq, gammaTwoHalfMomentBound_eq]
    exact add_le_add
      (mul_le_mul_of_nonneg_left ha₁ (by positivity [gammaMomentConst_pos (by norm_num : (0 : ℝ) < 2)]))
      (mul_le_mul_of_nonneg_left ha₂ (by positivity [gammaMomentConst_pos (by norm_num : (0 : ℝ) < 1 / 2)]))
  have hmoment := lintegral_rpow_le_of_twoTerm_gammaTwoHalf hp
    (cutoffHomogenizationError_nonneg A m s) h
    (Filter.Eventually.of_forall fun omega => le_refl (ENNReal.ofReal (X omega))) hK'
  have hm := cellprob_cutoffSample_measurePreserving hg P hP nu
  have hmeas : Measurable X := measurable_cutoffHomogenizationError A m s
  calc
    _ = ∫⁻ omega, ENNReal.ofReal (X omega) ^ p ∂(cutoffSampleLaw A).toMeasure := by
      change _ = ∫⁻ omega, ENNReal.ofReal (X omega) ^ p ∂(cutoffSampleLaw (cutoffABKModel P hP nu)).toMeasure
      rw [← hm.map_eq, lintegral_map (hmeas.ennreal_ofReal.pow_const p) hm.measurable]
      apply lintegral_congr_ae
      filter_upwards [hm.quasiMeasurePreserving.ae_eq_comp
        (cutoffHomogenizationError_ae_eq_homogenizationErrorOnCube A m s)] with j hj
      exact congrArg (fun y : ℝ => ENNReal.ofReal y ^ p) hj.symm
    _ ≤ _ := hmoment

end SpontaneousStochasticity.Cellprob
