module

public import SpontaneousStochasticity.Deductions.Nondeg.Calculus

/-! # The projection identity of Lemma 4.4 on a stationary carrier -/

public section

namespace SpontaneousStochasticity.Deductions.Nondeg

open MeasureTheory Homogenization TranslationSpectral Riesz EuclideanProjection Filter
  Algsuperdiff.Probability.Stationary
open scoped ENNReal Topology ComplexInnerProductSpace ComplexConjugate

noncomputable section

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  [AddAction (Vec d) Ω] [MeasurableConstVAdd (Vec d) Ω] [VAddInvariantMeasure (Vec d) Ω μ]
variable [ContinuousOrbits d μ]

private def project (F : VectorL2 d μ) : VectorL2 d μ :=
  rieszRealVector fun i => ∑ j, entry i j (rieszComplexCoordinate j F)

private theorem project_mem (F : VectorL2 d μ) :
    project F ∈ stationaryPotentialSubspace (μ := μ) := by
  choose g v hv ht using fun j : Fin d => column j (rieszComplexCoordinate j F)
  have hl : Tendsto (fun n i => ∑ j, v j n i) atTop
      (𝓝 (fun i => ∑ j, entry i j (rieszComplexCoordinate j F))) :=
    tendsto_pi_nhds.mpr fun i => tendsto_finsetSum _ fun j _ => ht j i
  apply (Submodule.isClosed_topologicalClosure (horizontalGradientRange (μ := μ) (d := d))).mem_of_tendsto
    ((rieszRealVector.continuous.tendsto _).comp hl)
  refine Eventually.of_forall fun n => Submodule.le_topologicalClosure _ ?_
  refine ⟨Complex.reCLM.compLpL 2 μ (∑ j, g j n), fun i => ?_⟩
  have hd : HasDerivAt (fun t : ℝ => U (t • EuclideanSpace.single i (1 : ℝ)) (∑ j, g j n))
      (∑ j, v j n i) 0 := by
    simp_rw [map_sum]
    exact HasDerivAt.fun_sum fun j _ => hv j n i
  have hc := (Complex.reCLM.compLpL 2 μ).hasFDerivAt.comp_hasDerivAt 0 hd
  dsimp only [Function.comp_apply]
  rw [← realCoord]
  convert hc using 1
  funext t
  exact (shift_comp _ Complex.reCLM _).symm

private theorem project_gradient {g : ScalarL2 μ} {F : VectorL2 d μ}
    (hF : HasHorizontalGradient g F) : project F = F := by
  let L := Complex.ofRealCLM.compLpL 2 μ
  have h (i : Fin d) : HasDerivAt (fun t : ℝ => U (t • EuclideanSpace.single i (1 : ℝ)) (L g))
      (rieszComplexCoordinate i F) 0 := by
    rw [← complexCoord]
    have hc := L.hasFDerivAt.comp_hasDerivAt 0 (hF i)
    convert hc using 1
    funext t
    exact (shift_comp _ Complex.ofRealCLM g).symm
  unfold project
  simp_rw [fixes (L g) _ h]
  exact rieszRealVector_complexCoordinate F

private theorem project_pair (F G : VectorL2 d μ) :
    inner ℝ F (project G) = inner ℝ (project F) G := by
  rw [real_inner_comm G (project F)]
  simp only [project, inner_rieszRealVector, inner_sum]
  conv_rhs => rw [← Complex.conj_re, map_sum]
  simp only [map_sum, inner_conj_symm, entry_pair]
  rw [Finset.sum_comm]

/-- Lemma 4.4(i) on a stationary space. The stationary gradient projection is the matrix spectral
multiplier with entries ξᵢξⱼ divided by |ξ|². -/
theorem projection_formula (F : VectorL2 d μ) :
    stationaryPotentialProjection F =
      rieszRealVector (fun i => ∑ j, entry i j (rieszComplexCoordinate j F)) := by
  suffices project F = stationaryPotentialProjection F from this.symm
  apply eq_stationaryPotentialProjection_of_mem_of_sub_mem_orthogonal (project_mem F)
  rw [stationarySolenoidalSubspace, stationaryPotentialSubspace, Submodule.orthogonal_closure,
    Submodule.mem_orthogonal']
  rintro G ⟨g, hg⟩
  rw [inner_sub_left, ← project_pair, project_gradient hg, sub_self]

end

end SpontaneousStochasticity.Deductions.Nondeg
