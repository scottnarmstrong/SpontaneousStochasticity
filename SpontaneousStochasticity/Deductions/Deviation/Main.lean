module

public import SpontaneousStochasticity.Deductions.Deviation.Scaling
import SpontaneousStochasticity.Gauss.Scales
import SpontaneousStochasticity.Gauss.Selection
import SpontaneousStochasticity.Fit.Measurability
import SpontaneousStochasticity.Fit.MatchedGaussian
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The two-frequency statistic in the inviscid limit -/

public section

namespace SpontaneousStochasticity.Deductions.Deviation

open Homogenization MarkovProcess MeasureTheory Set Gauss Viscous Sharp Sharp.Flip PathResults
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

variable {d : ℕ} {γ cstar : ℝ}

open Filter
open scoped Topology

private theorem fit_range (μ : ProbabilityMeasure (Vec d)) :
    gaussianFitDistance μ ∈ Icc (0 : ℝ) 2 := by
  let S := {v : ℝ | ∃ (a : Vec d) (B : Mat d) (hB : B.PosSemidef),
    v = boundedLipschitzDist μ (gaussianLaw a B hB)}
  let v := boundedLipschitzDist μ (gaussianLaw 0 0 Matrix.PosSemidef.zero)
  have hv : v ∈ S := ⟨0, 0, Matrix.PosSemidef.zero, rfl⟩
  have h₀ : ∀ x ∈ S, 0 ≤ x := by
    rintro _ ⟨a, B, hB, rfl⟩
    exact Fit.fit_boundedLipschitzDist_nonneg _ _
  exact ⟨le_csInf ⟨v, hv⟩ h₀, (csInf_le ⟨0, h₀⟩ hv).trans
    (Fit.fit_boundedLipschitzDist_le_two _ _)⟩

/-- Bounded convergence passes the lower bound to the limit law. The pointwise detector estimate then gives the fit bound. -/
private theorem finish {X : Type} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (i : Fin d) (L : X → ProbabilityMeasure (Vec d))
    (V : ℕ → X → ProbabilityMeasure (Vec d))
    (hV : ∀ n, @Measurable _ _ inferInstance (borel (ProbabilityMeasure (Vec d))) (V n))
    (ht : ∀ x, Tendsto (fun n => V n x) atTop (𝓝 (L x)))
    (b : ℝ) (hb : ∀ n, b * Real.sqrt γ ≤ ∫ j, detector i (V n j) ∂μ) :
    Integrable (fun j => detector i (L j)) μ ∧
    Integrable (fun j => gaussianFitDistance (L j)) μ ∧
    b * Real.sqrt γ ≤ (∫ j, detector i (L j) ∂μ) ∧
    b / 10 * Real.sqrt γ ≤ ∫ j, gaussianFitDistance (L j) ∂μ := by
  let : MeasurableSpace (ProbabilityMeasure (Vec d)) := borel _
  let : BorelSpace (ProbabilityMeasure (Vec d)) := ⟨rfl⟩
  have hm : Measurable L := measurable_of_tendsto_metrizable hV (tendsto_pi_nhds.mpr ht)
  have hmD : Measurable (fun j => gaussianFitDistance (L j)) :=
    (Fit.fit_measurable_gaussianFitDistance d).comp hm
  have hD : Integrable (fun j => gaussianFitDistance (L j)) μ :=
    Integrable.of_bound hmD.aestronglyMeasurable 2 (ae_of_all _ fun j => by
      simpa [abs_of_nonneg (fit_range (L j)).1] using (fit_range (L j)).2)
  have hY : Integrable (fun j => detector i (L j)) μ :=
    Integrable.of_bound ((detector_continuous i).measurable.comp hm).aestronglyMeasurable 1
      (ae_of_all _ fun j => by simpa [abs_of_nonneg (detector_mem i (L j)).1] using
        (detector_mem i (L j)).2)
  have hl : Tendsto (fun n => ∫ j, detector i (V n j) ∂μ) atTop
      (𝓝 (∫ j, detector i (L j) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => ((detector_continuous i).measurable.comp (hV n)).aestronglyMeasurable)
      (integrable_const _)
    · exact fun n => ae_of_all _ fun j => by
        simpa [abs_of_nonneg (detector_mem i (V n j)).1] using (detector_mem i (V n j)).2
    · exact ae_of_all _ fun j => (detector_continuous i).continuousAt.tendsto.comp (ht j)
  have h := ge_of_tendsto hl (Eventually.of_forall hb)
  refine ⟨hY, hD, h, ?_⟩
  have hf := integral_mono hY (hD.const_mul 10) (fun j => detector_fit_le i (L j))
  rw [integral_const_mul] at hf
  linarith

/-- Proposition 2.12. The two-frequency statistic and the distance from the
entire Gaussian class have mean at least a constant times the square root
of the disorder. -/
theorem deviation (sg : signalStmt) (fr : PathResults.flipResponseStmt)
    (ga : PathResults.gaussianApproximationStmt)
    (tr : ∀ {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hg : 0 < γ ∧ γ ≤ 1/32), Translation hd hg)
    (dil : ∀ {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hg : 0 < γ ∧ γ ≤ 1/32), Dilation hd hg) :
    PathResults.deviationStmt := by
  intro d hd cstar hc
  obtain ⟨g,b,hb,lower⟩ := unit_bound sg fr ga hd hc
  refine ⟨g,b,hb,?_⟩
  intro γ hγ P hP hg A hA L hL t ht i μ law φ Y D
  obtain ⟨m,hm,_⟩ := gaussianTimeScaleExistsUnique γ cstar hg hc t ht
  have hp := full_subtype hL.2.1 hL.2.2.1
  let : IsProbabilityMeasure μ := by
    have : IsProbabilityMeasure (μ.map ((↑) : A → ShellSequence d)) := by
      rw [hp.map_eq]; infer_instance
    exact Measure.isProbabilityMeasure_of_map hp.measurable.aemeasurable
  let : MeasurableSpace (ProbabilityMeasure (Vec d)) := borel _
  let : BorelSpace (ProbabilityMeasure (Vec d)) := ⟨rfl⟩
  let V := fun (n : ℕ) (j : A) => rescaledTimeLaw hg hc t ht
    (livePathLawFor hd hg ⟨j.1, hA j.2⟩ (gaussianDyadicViscosity γ m n) 0)
  have hv (n : ℕ) : Measurable (V n) := by
    let ν := gaussianDyadicViscosity γ m n
    have hm' : Measurable (fun j : A => (⟨j.1, hA j.2⟩ : OmegaReg d γ)) :=
      measurable_subtype_coe.subtype_mk
    have he : V n = fun j : A => endpoint hd hg ν t (inviscidSpreadingLength hg hc t)
        ⟨j.1,hA j.2⟩ 0 :=
      funext fun j => (endpoint_zero hd hg hc ν t ht ⟨j.1,hA j.2⟩).symm
    rw [he]
    exact (endpoint_meas hd hg ν t _).comp (hm'.prodMk measurable_const)
  have hlim (j : A) : Tendsto (fun n => V n j) atTop (𝓝 (law j)) :=
    gaussian_rescaledTimeLaw_tendsto hg hc t ht m hL j 0
  have hlow (n : ℕ) : b * Real.sqrt γ ≤ ∫ j, detector i (V n j) ∂μ :=
    rescale_lower hd hg hc (dil hd hg) hP hA hL.2.1 hL.2.2.1 t ht m hm i b
      (lower γ hγ P hP (tr hd hg)) _ (gaussianDyadicViscosity_le γ m n)
  have he : Y = fun j => detector i (law j) :=
    funext fun j => (detector_eq i (law j)).symm
  rw [he]
  exact finish μ i law V hv hlim b hlow

end
end SpontaneousStochasticity.Deductions.Deviation
