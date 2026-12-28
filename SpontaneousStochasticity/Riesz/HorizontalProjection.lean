module

public import SpontaneousStochasticity.Riesz.HorizontalCoordinates
public import SpontaneousStochasticity.Riesz.MatrixMultiplier
import SpontaneousStochasticity.Riesz.MatrixProjection
import SpontaneousStochasticity.Riesz.MultiplierFixesGradient
import SpontaneousStochasticity.Riesz.MultiplierCutoffGradient

/-! # The real multiplier and the strong horizontal gradient space -/

public section

namespace SpontaneousStochasticity.Riesz

open MeasureTheory EuclideanProjection TranslationSpectral Filter
open Homogenization Algsuperdiff.Probability.Stationary
open scoped ENNReal Topology ComplexConjugate

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem continuous_shellGradientMultiplier (hP : ShellLaw d gamma cstar P) :
    Continuous (shellGradientMultiplier hP) := by
  apply continuous_pi
  intro i
  simp only [shellGradientMultiplier, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe, LinearMap.proj_apply]
  apply continuous_finsetSum
  intro j _
  exact (unitaryBoundedMultiplier (shellEuclideanTranslation hP)
    (shellEuclideanTranslation_zero hP) (shellEuclideanTranslation_add hP)
    (continuous_shellEuclideanTranslation hP) _
    (measurable_complexGradientSymbol_entry i j) (norm_complexGradientSymbol_entry_le i j)).continuous.comp
      (continuous_apply j)

/-- Apply the matrix spectral symbol to a real stationary vector. -/
@[expose] noncomputable def rieszStationaryMultiplier (hP : ShellLaw d gamma cstar P)
    (F : VectorL2 d P.toMeasure) : VectorL2 d P.toMeasure :=
  rieszRealVector (shellGradientMultiplier hP (fun i => rieszComplexCoordinate i F))

private theorem continuous_rieszStationaryMultiplier (hP : ShellLaw d gamma cstar P) :
    Continuous (rieszStationaryMultiplier hP) :=
  rieszRealVector.continuous.comp ((continuous_shellGradientMultiplier hP).comp
    (continuous_pi fun i => (rieszComplexCoordinate i).continuous))

private theorem rieszStationaryMultiplier_mem (hP : ShellLaw d gamma cstar P)
    [VAddInvariantMeasure (Vec d) (ShellSequence d) P.toMeasure] (F : VectorL2 d P.toMeasure) :
    rieszStationaryMultiplier hP F ∈ stationaryPotentialSubspace (μ := P.toMeasure) := by
  obtain ⟨g, v, hderiv, hlim⟩ :=
    exists_tendsto_cutoff_shellGradientMultiplier hP (fun i => rieszComplexCoordinate i F)
  have hc : Tendsto v Filter.atTop (𝓝 (shellGradientMultiplier hP
      (fun i => rieszComplexCoordinate i F))) := tendsto_pi_nhds.mpr hlim
  have ht := (rieszRealVector.continuous.tendsto _).comp hc
  change _ ∈ (horizontalGradientRange (μ := P.toMeasure)).topologicalClosure
  apply Submodule.isClosed_topologicalClosure _ |>.mem_of_tendsto ht
  exact Filter.Eventually.of_forall fun n => Submodule.le_topologicalClosure _
    ⟨Complex.reCLM.compLpL 2 P.toMeasure (g n),
      hasHorizontalGradient_rieszRealVector hP (hderiv n)⟩

private theorem rieszStationaryMultiplier_fix (hP : ShellLaw d gamma cstar P)
    [VAddInvariantMeasure (Vec d) (ShellSequence d) P.toMeasure]
    (F : VectorL2 d P.toMeasure) (hF : F ∈ stationaryPotentialSubspace (μ := P.toMeasure)) :
    rieszStationaryMultiplier hP F = F := by
  change F ∈ (↑(horizontalGradientRange (μ := P.toMeasure) (d := d)).topologicalClosure :
    Set (VectorL2 d P.toMeasure)) at hF
  rw [Submodule.topologicalClosure_coe] at hF
  have hsub : (↑(horizontalGradientRange (μ := P.toMeasure) (d := d)) :
      Set (VectorL2 d P.toMeasure)) ⊆ {x | rieszStationaryMultiplier hP x = x} := by
    rintro G ⟨g, hG⟩
    change rieszStationaryMultiplier hP G = G
    rw [rieszStationaryMultiplier, shellGradientMultiplier_eq_of_hasDerivAt hP
      (Complex.ofRealCLM.compLpL 2 P.toMeasure g) _
      (hasDerivAt_rieszComplexCoordinate hP hG), rieszRealVector_complexCoordinate]
  exact closure_minimal hsub (isClosed_eq (continuous_rieszStationaryMultiplier hP) continuous_id) hF

private theorem inner_rieszStationaryMultiplier_comm (hP : ShellLaw d gamma cstar P)
    (F G : VectorL2 d P.toMeasure) :
    inner ℝ F (rieszStationaryMultiplier hP G) =
      inner ℝ (rieszStationaryMultiplier hP F) G := by
  rw [real_inner_comm G (rieszStationaryMultiplier hP F)]
  simp only [rieszStationaryMultiplier, inner_rieszRealVector]
  rw [← shellGradientMultiplier_inner_comm]
  change Complex.re (∑ i, inner ℂ
    (shellGradientMultiplier hP (fun i => rieszComplexCoordinate i F) i)
    (rieszComplexCoordinate i G)) = _
  rw [← Complex.conj_re]
  congr 1
  simp only [map_sum, inner_conj_symm]

/-- The stationary symbol is the orthogonal projection onto the closure of
the full strong horizontal gradient range. -/
theorem rieszStationaryMultiplier_eq_horizontalProjection (hP : ShellLaw d gamma cstar P)
    [VAddInvariantMeasure (Vec d) (ShellSequence d) P.toMeasure] (F : VectorL2 d P.toMeasure) :
    rieszStationaryMultiplier hP F = stationaryPotentialProjection F := by
  apply eq_stationaryPotentialProjection_of_mem_of_sub_mem_orthogonal
    (rieszStationaryMultiplier_mem hP F)
  intro G hG
  rw [inner_sub_right, inner_rieszStationaryMultiplier_comm hP,
    rieszStationaryMultiplier_fix hP G hG, sub_self]

end SpontaneousStochasticity.Riesz
