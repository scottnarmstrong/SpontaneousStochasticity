module

public import SpontaneousStochasticity.Riesz.HorizontalProjection
public import SpontaneousStochasticity.Grad.PotentialSpace
import SpontaneousStochasticity.Riesz.SmoothedGenerators
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-! # The closed range of the stationary projection

Compact smoothing preserves strong derivatives, and smooth approximate
identities recover the original gradient in L². Density of simple
observables makes the boundedness requirement on generators harmless.
-/

public section

namespace SpontaneousStochasticity.Riesz

open MeasureTheory Homogenization TranslationSpectral Grad Filter
  Algsuperdiff.Probability.Stationary
open scoped ENNReal Convolution Topology

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem rieszSmoothedVector_mem_shellPotentialSpace (hP : ShellLaw d gamma cstar P)
    (ψ : Vec d → ℝ) (hc : ContDiff ℝ (⊤ : ℕ∞) ψ) (hs : HasCompactSupport ψ)
    (g : ScalarL2 P.toMeasure) :
    rieszSmoothedVector hP ψ (hc.of_le (WithTop.coe_le_coe.mpr le_top)) hs g ∈
      shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩ := by
  let S := rieszSmoothedVector hP ψ (hc.of_le (WithTop.coe_le_coe.mpr le_top)) hs
  let V := shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩
  apply (Lp.simpleFunc.denseRange (E := ℝ) (μ := P.toMeasure)
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).induction_on (p := fun g => S g ∈ V) g
  · exact V.isClosed'.preimage S.continuous
  · intro f
    let f₀ := Lp.simpleFunc.toSimpleFunc f
    obtain ⟨B, hB⟩ := f₀.finite_range.isBounded.exists_norm_le
    have hb (ω : ShellSequence d) : ‖f₀ ω‖ ≤ B := hB _ (Set.mem_range_self ω)
    have hrep := ae_rieszSmoothedVector hP ψ (hc.of_le (WithTop.coe_le_coe.mpr le_top)) hs (f : ScalarL2 P.toMeasure)
      (Lp.simpleFunc.toSimpleFunc_eq_toFun f).symm f₀.measurable hb
    let u := (memLp_shellSmoothedGradient (P := P) f₀.measurable hb (hc.of_le (WithTop.coe_le_coe.mpr le_top)) hs).toLp _
    have heu : S (f : ScalarL2 P.toMeasure) = u :=
      Lp.ext (hrep.trans (MemLp.coeFn_toLp _).symm)
    rw [heu]
    exact mem_shellPotentialSpace_generator (P := P) (m := ⟨MeasurableSpace.pi, le_rfl⟩)
      f₀.measurable hb hc hs

private theorem rieszSmoothedVector_eq_average_coordinates (hP : ShellLaw d gamma cstar P)
    [VAddInvariantMeasure (Vec d) (ShellSequence d) P.toMeasure]
    (ψ : Vec d → ℝ) (hc : ContDiff ℝ 1 ψ) (hs : HasCompactSupport ψ)
    {g : ScalarL2 P.toMeasure} {F : VectorL2 d P.toMeasure}
    (hF : HasHorizontalGradient g F) :
    rieszSmoothedVector hP ψ hc hs g =
      rieszRealVector (fun i => rieszOrbitAverage hP ψ
        (hc.continuous.integrable_of_hasCompactSupport hs) (rieszComplexCoordinate i F)) := by
  rw [rieszSmoothedVector_apply]
  congr 1
  funext i
  let f := Complex.ofRealCLM.compLpL 2 P.toMeasure g
  have hd : HasDerivAt (fun t : ℝ => shellTranslation hP (t • basisVec i) f)
      (rieszComplexCoordinate i F) 0 :=
    hasDerivAt_rieszComplexCoordinate hP hF i
  exact (hasDerivAt_rieszOrbitAverage hP f ψ hc hs (basisVec i)).unique
    (hasDerivAt_rieszOrbitAverage_of_hasDerivAt hP f (rieszComplexCoordinate i F) ψ
      (hc.continuous.integrable_of_hasCompactSupport hs) (basisVec i) hd)

private noncomputable def rieszBump (n : ℕ) : ContDiffBump (0 : Vec d) where
  rIn := ((n : ℝ) + 2)⁻¹
  rOut := ((n : ℝ) + 1)⁻¹
  rIn_pos := by positivity
  rIn_lt_rOut := by
    apply inv_strictAnti₀ (by positivity)
    linarith

private theorem tendsto_rieszOrbitAverage_normed (hP : ShellLaw d gamma cstar P)
    (f : Lp ℂ 2 P.toMeasure) :
    Tendsto (fun n => rieszOrbitAverage hP ((rieszBump (d := d) n).normed volume)
      (rieszBump n).integrable_normed f) atTop (𝓝 f) := by
  have hr : Tendsto (fun n => (rieszBump (d := d) n).rOut) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hc := ContDiffBump.convolution_tendsto_right_of_continuous
    (μ := volume) hr (continuous_shellTranslation hP f) (0 : Vec d)
  rw [shellTranslation_zero] at hc
  refine hc.congr fun n => ?_
  rw [rieszOrbitAverage_apply]
  change (∫ x, (rieszBump (d := d) n).normed volume x • shellTranslation hP (0 - x) f) = _
  simp only [zero_sub]
  rw [← integral_neg_eq_self]
  simp only [neg_neg, ContDiffBump.normed_neg]

private theorem horizontalGradientRange_le_shellPotentialSpace (hP : ShellLaw d gamma cstar P)
    [VAddInvariantMeasure (Vec d) (ShellSequence d) P.toMeasure] :
    horizontalGradientRange (μ := P.toMeasure) ≤
      (shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩).toSubmodule := by
  rintro F ⟨g, hF⟩
  let φ (n : ℕ) := (rieszBump (d := d) n).normed volume
  let V := shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩
  have hψ (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (φ n) := (rieszBump n).contDiff_normed
  have hs (n : ℕ) : HasCompactSupport (φ n) := (rieszBump n).hasCompactSupport_normed
  have hm (n : ℕ) : rieszSmoothedVector hP (φ n) ((hψ n).of_le (WithTop.coe_le_coe.mpr le_top)) (hs n) g ∈ V :=
    rieszSmoothedVector_mem_shellPotentialSpace hP (φ n) (hψ n) (hs n) g
  have ht : Tendsto (fun n =>
      rieszSmoothedVector hP (φ n) ((hψ n).of_le (WithTop.coe_le_coe.mpr le_top)) (hs n) g) atTop (𝓝 F) := by
    simp_rw [rieszSmoothedVector_eq_average_coordinates hP (φ _) ((hψ _).of_le (WithTop.coe_le_coe.mpr le_top)) (hs _) hF]
    have hlim := (rieszRealVector.continuous.tendsto (fun i => rieszComplexCoordinate i F)).comp
      (tendsto_pi_nhds.mpr fun i => tendsto_rieszOrbitAverage_normed hP (rieszComplexCoordinate i F))
    rw [rieszRealVector_complexCoordinate F] at hlim
    exact hlim
  exact V.isClosed'.mem_of_tendsto ht (.of_forall hm)

private theorem shellPotentialSpace_le_stationaryPotentialSubspace (hP : ShellLaw d gamma cstar P)
    [VAddInvariantMeasure (Vec d) (ShellSequence d) P.toMeasure] :
    (shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩).toSubmodule ≤
      stationaryPotentialSubspace (μ := P.toMeasure) := by
  change (Submodule.span ℝ (shellPotentialGenerators P ⟨MeasurableSpace.pi, le_rfl⟩)).topologicalClosure ≤ _
  refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_topologicalClosure _)
  apply Submodule.span_le.mpr
  rintro F ⟨g, ψ, B, hg, hB, hψ, hs, hF⟩
  have hgLp : MemLp g 2 P.toMeasure :=
    MemLp.of_bound hg.aestronglyMeasurable B (ae_of_all _ hB)
  let gL := hgLp.toLp g
  have hrep := ae_rieszSmoothedVector hP ψ (hψ.of_le (WithTop.coe_le_coe.mpr le_top)) hs gL hgLp.coeFn_toLp hg hB
  have he : F = rieszSmoothedVector hP ψ (hψ.of_le (WithTop.coe_le_coe.mpr le_top)) hs gL := Lp.ext (hF.trans hrep.symm)
  rw [he]
  exact Submodule.le_topologicalClosure _
    (rieszSmoothedVector_mem_horizontalGradientRange hP ψ (hψ.of_le (WithTop.coe_le_coe.mpr le_top)) hs gL)

/-- The closed span of the paper's bounded generators agrees with the
closure of the full strong derivative range. -/
theorem shellPotentialSpace_eq_stationaryPotentialSubspace (hP : ShellLaw d gamma cstar P)
    [VAddInvariantMeasure (Vec d) (ShellSequence d) P.toMeasure] :
    (shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩).toSubmodule =
      stationaryPotentialSubspace (μ := P.toMeasure) := by
  refine le_antisymm (shellPotentialSpace_le_stationaryPotentialSubspace hP) ?_
  exact Submodule.topologicalClosure_minimal _ (horizontalGradientRange_le_shellPotentialSpace hP)
    (shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩).isClosed'

/-- The stationary Riesz projection in the paper is the matrix multiplier
with zero symbol at the origin. -/
theorem rieszStationaryMultiplier_eq_shellPotentialProjection (hP : ShellLaw d gamma cstar P)
    (F : VectorL2 d P.toMeasure) :
    rieszStationaryMultiplier hP F =
      (shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩).toSubmodule.starProjection F := by
  let := shellSequence_vaddInvariant hP
  rw [rieszStationaryMultiplier_eq_horizontalProjection hP]
  have hspace := shellPotentialSpace_eq_stationaryPotentialSubspace hP
  symm
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · exact hspace.symm ▸ stationaryPotentialProjection_mem F
  · exact hspace.symm ▸ sub_stationaryPotentialProjection_mem_orthogonal F

end SpontaneousStochasticity.Riesz
