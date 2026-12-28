module

public import SpontaneousStochasticity.Riesz.PotentialRange
public import SpontaneousStochasticity.TranslationSpectral.Reality
import SpontaneousStochasticity.TranslationSpectral.ShellConsequences

/-! # The real stationary projection in its complex spectral coordinates -/

public section

namespace SpontaneousStochasticity.Riesz

open MeasureTheory EuclideanProjection TranslationSpectral Homogenization Grad
open scoped ENNReal ComplexConjugate

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- Embedding a real coordinate gives a conjugation-fixed L² class. -/
theorem shellLpConjugation_rieszComplexCoordinate (i : Fin d)
    (F : Lp (HilbertVec d) 2 P.toMeasure) :
    shellLpConjugation P.toMeasure (rieszComplexCoordinate i F) =
      rieszComplexCoordinate i F := by
  apply Lp.ext
  filter_upwards [ae_shellLpConjugation P.toMeasure (rieszComplexCoordinate i F),
    ae_rieszComplexCoordinate i F] with ω h₁ h₂
  rw [h₁, h₂, Complex.conj_ofReal]

private theorem shellLpConjugation_shellGradientMultiplier (hP : ShellLaw d gamma cstar P)
    (F : Lp (HilbertVec d) 2 P.toMeasure) (i : Fin d) :
    shellLpConjugation P.toMeasure
      (shellGradientMultiplier hP (fun j => rieszComplexCoordinate j F) i) =
      shellGradientMultiplier hP (fun j => rieszComplexCoordinate j F) i := by
  simp only [shellGradientMultiplier, LinearMap.pi_apply, LinearMap.sum_apply,
    LinearMap.comp_apply, ContinuousLinearMap.coe_coe, LinearMap.proj_apply, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [unitaryBoundedMultiplier_apply]
  apply shellSpectralApply_real hP _ (shellLpConjugation_rieszComplexCoordinate j F)
  intro ξ
  rw [Complex.conj_ofReal]
  have h : euclideanGradientSymbol (-ξ) = euclideanGradientSymbol ξ := by
    simpa only [neg_smul, one_smul] using
      euclideanGradientSymbol_smul (-1) (by norm_num) ξ
  rw [h]
  case hmf =>
    exact MemLp.of_bound (measurable_complexGradientSymbol_entry i j).aestronglyMeasurable 1
      (Filter.Eventually.of_forall (norm_complexGradientSymbol_entry_le i j))

/-- Embedding each coordinate of the real projection into complex L² gives
the corresponding entry of the spectral matrix multiplier. -/
theorem rieszComplexCoordinate_shellPotentialProjection (hP : ShellLaw d gamma cstar P)
    (F : Lp (HilbertVec d) 2 P.toMeasure) (i : Fin d) :
    rieszComplexCoordinate i
        ((shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩).toSubmodule.starProjection F) =
      shellGradientMultiplier hP (fun j => rieszComplexCoordinate j F) i := by
  rw [← rieszStationaryMultiplier_eq_shellPotentialProjection hP, rieszStationaryMultiplier]
  let v := shellGradientMultiplier hP (fun j => rieszComplexCoordinate j F)
  apply Lp.ext
  have hc : (v i : ShellSequence d → ℂ) =ᵐ[P.toMeasure] fun ω => conj (v i ω) :=
    (congrArg (fun h : Lp ℂ 2 P.toMeasure => (⇑h : ShellSequence d → ℂ))
      (shellLpConjugation_shellGradientMultiplier hP F i)) ▸ ae_shellLpConjugation P.toMeasure (v i)
  filter_upwards [ae_rieszComplexCoordinate i (rieszRealVector v), ae_rieszRealVector v, hc]
    with ω h₁ h₂ h₃
  rw [h₁, h₂]
  change ((v i ω).re : ℂ) = v i ω
  apply Complex.ext
  · exact Complex.ofReal_re _
  · have him := congrArg Complex.im h₃
    rw [Complex.conj_im] at him
    rw [Complex.ofReal_im]
    linarith

end SpontaneousStochasticity.Riesz
