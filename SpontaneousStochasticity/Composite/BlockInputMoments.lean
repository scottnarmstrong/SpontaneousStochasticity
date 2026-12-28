module

public import SpontaneousStochasticity.Composite.TileMoments
public import SpontaneousStochasticity.Composite.BlockGauges
import SpontaneousStochasticity.Blocks.BlockMoments
import SpontaneousStochasticity.Blocks.LipschitzGauge
import Algsuperdiff.Section3.Provider.Multiscale.BigLambdaSensitivity
import Algsuperdiff.Section3.Provider.BadEvents.LambdaCovariance
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! # The four input moments on the common cutoff carrier -/

public section

namespace SpontaneousStochasticity.Composite

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section3.Provider.BadEvents Algsuperdiff.Section3.Provider.Multiscale
open Homogenization Homogenization.Book Homogenization.Book.Ch02 MeasureTheory
open SpontaneousStochasticity.Blocks SpontaneousStochasticity.CoarseObservables
open scoped ENNReal

/-- The derivative and value gauges on a base tile are the normalized
upper-block gauges taken under the cutoff sample law. -/
theorem composite_block_gauge_moments (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ γ₀ C : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧ 0 < C ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
          (ν : {v : ℝ // 0 < v}) (m h h₀ : ℤ),
          0 ≤ h₀ → h₀ < h → (h : ℝ) ≤ γ⁻¹ →
          ∀ (W : TriadicCube d), W.scale = m → ∀ p : ℝ, 1 ≤ p →
          let M := cutoffABKModel P hP ν
          let S := Annealed.sigmaBar M m
          let μ := (Cutoff.cutoffSampleLaw M).toMeasure
          let B := fun ω : Cutoff.CutoffSample d =>
            ShellField.scale S.1⁻¹ (Provider.Stream.shellIncrement ω.1 (m + h₀) (m + h))
          eLpNorm (fun ω => blockDerivativeSize W.scale (cubeBasePoint W) (B ω))
              (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (C * Real.sqrt (p * γ) * (3 : ℝ) ^ (-h₀)) ∧
          eLpNorm (fun ω => skewSupNorm (openCubeSet W) (B ω))
              (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (C * Real.sqrt (p * γ * ((h : ℝ) - (h₀ : ℝ)))) := by
  obtain ⟨γ₀, C, hg₀, hg₃₂, hC, hbound⟩ := normalized_upperBlock_moments d cstar hcstar
  refine ⟨γ₀, C, hg₀, hg₃₂, hC, ?_⟩
  intro γ hg hsmall P hP ν m h h₀ hh₀ hh hhinv W hW p hp M S μ B
  obtain ⟨hD, hV⟩ := hbound γ hg hsmall P hP ν m p hp h₀ h m m hh₀ hh hhinv
    (by omega) (by omega) (cubeBasePoint W) (cubeBasePoint W)
  let D := fun j => blockDerivativeSize m (cubeBasePoint W) (normalizedUpperBlock P hP ν m h h₀ j)
  let V := fun j => skewSupNorm (openCube (cubeBasePoint W) ((3 : ℝ) ^ m))
    (normalizedUpperBlock P hP ν m h h₀ j)
  have hDm : MemLp D (ENNReal.ofReal p) P.toMeasure := memLp_iff.mpr (hD.trans_lt ENNReal.ofReal_lt_top)
  have hVm : MemLp V (ENNReal.ofReal p) P.toMeasure := memLp_iff.mpr (hV.trans_lt ENNReal.ofReal_lt_top)
  have hval : MeasurePreserving (Subtype.val : Cutoff.CutoffSample d → ShellSequence d) μ P.toMeasure :=
    ⟨measurable_subtype_coe, Cutoff.map_cutoffSampleLaw_val M⟩
  have he (ω : Cutoff.CutoffSample d) : normalizedUpperBlock P hP ν m h h₀ ω.1 = (B ω : Vec d → Mat d) :=
    normalizedUpperBlock_eq_shellField P hP ν m h h₀ ω.1
  constructor
  · have hresp : (fun ω => blockDerivativeSize W.scale (cubeBasePoint W) (B ω)) = D ∘ Subtype.val := by
      funext ω
      simpa only [D, Function.comp_apply, hW] using
        congrArg (blockDerivativeSize m (cubeBasePoint W)) (he ω).symm
    rw [hresp, eLpNorm_comp_measurePreserving hDm.aestronglyMeasurable hval]
    simpa only [sub_self, zero_sub, D] using hD
  · have hresp : (fun ω => skewSupNorm (openCubeSet W) (B ω)) = V ∘ Subtype.val := by
      funext ω
      simpa only [V, Function.comp_apply, composite_openCubeSet_eq, hW] using
        congrArg (skewSupNorm (openCube (cubeBasePoint W) ((3 : ℝ) ^ m))) (he ω).symm
    rw [hresp, eLpNorm_comp_measurePreserving hVm.aestronglyMeasurable hval]
    exact hV

/-- The lower and upper ellipticity factors on an arbitrary base tile
agree with the translated scalar cutoff observables. -/
theorem composite_cutoff_tile_ellipticity_eq {d : ℕ} [NeZero d]
    (M : ABKModel d) (W : TriadicCube d) (ω : Cutoff.CutoffSample d) :
    let m := W.scale
    let a := Cutoff.coefficientCutoffTriadicCoeffFamily M m ω
    let q : CoarseEllipticityExponent := .finite ⟨2, by norm_num⟩
    let ω' := Cutoff.translateCutoffSample (triadicCubeShift W) ω
    (lambdaSq W (1 / 512) (.finite 2) a)⁻¹ =
      Observable.cutoffLowerEllipticityInv M m m (1 / 512) (by norm_num) q ω' ∧
    LambdaSq W (1 / 512) (.finite 2) a =
      Observable.cutoffUpperEllipticity M m m (1 / 512) (by norm_num) q ω' := by
  intro m a q ω'
  constructor
  · rw [Observable.cutoffLowerEllipticityInv_eq_literal, lambdaSq_cutoff_translateCutoffSample]
    unfold Observable.cutoffLowerEllipticityInvLiteral Ch04.lambdaSqCoeffField
    simp only [dite_eq_left (Cutoff.coefficientCutoff_aeLocallyUniformlyEllipticField M m ω')]
    rfl
  · rw [Observable.cutoffUpperEllipticity_eq_literal, LambdaSq_cutoff_translateCutoffSample]
    unfold Observable.cutoffUpperEllipticityLiteral Ch04.LambdaSqCoeffField
    simp only [dite_eq_left (Cutoff.coefficientCutoff_aeLocallyUniformlyEllipticField M m ω')]
    rfl

end SpontaneousStochasticity.Composite
