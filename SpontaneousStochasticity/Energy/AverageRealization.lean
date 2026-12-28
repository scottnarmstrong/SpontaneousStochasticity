module

public import SpontaneousStochasticity.Energy.StationaryAverage
public import SpontaneousStochasticity.Radial.Mollifier
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # The spatial representative of the stationary convolution -/

public section

namespace SpontaneousStochasticity.Energy

open Homogenization MeasureTheory Grad Compare
open Algsuperdiff.Frozen.Assumptions

/-- Using the reflected kernel in the translation average gives exactly
the usual physical convolution, including its value at the origin. -/
theorem ae_block_average_physical {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    (hP : ShellLaw d γ cstar P) {k : Vec d → ℝ} (hk : Integrable k)
    (F : ShellGradientL2 P) {f : ShellSequence d → HilbertVec d} (hf : ⇑F =ᵐ[P.toMeasure] f) :
    let ψ := fun x : EuclideanSpace ℝ (Fin d) => k (-x.ofLp)
    let G := blockStationaryAverage hP ψ F
    (⇑G =ᵐ[P.toMeasure] fun ω => ∫ y, k (-y) • shellRealization f ω y) ∧
    ∀ᵐ ω ∂P.toMeasure, ∀ᵐ x ∂volume,
      shellRealization (⇑G) ω x = ∫ y, k (x - y) • shellRealization f ω y := by
  intro ψ G
  have hkneg : Integrable (fun y => k (-y)) :=
    (Measure.measurePreserving_neg volume).integrable_comp_of_integrable hk
  have hψ : Integrable ψ :=
    (PiLp.volume_preserving_ofLp (Fin d)).integrable_comp_of_integrable hkneg
  have hG := ae_block_stationaryAverage hP hψ F
  have hfg := ae_ae_shellRealization_congr hP hf
  let g (ω : ShellSequence d) := ∫ y, k (-y) • shellRealization f ω y
  have hGg : (⇑G : ShellSequence d → HilbertVec d) =ᵐ[P.toMeasure] g := by
    filter_upwards [hG, hfg] with ω hω hfgω
    dsimp only [g]
    rw [hω]
    have he := (PiLp.volume_preserving_ofLp (Fin d)).integral_comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).toHomeomorph.measurableEmbedding
      (fun y => k (-y) • shellRealization (⇑F) ω y)
    refine he.trans ?_
    apply integral_congr_ae
    filter_upwards [hfgω] with y hy
    rw [hy]
  refine ⟨hGg, ?_⟩
  filter_upwards [ae_ae_shellRealization_congr hP hGg] with ω hω
  filter_upwards [hω] with x hx
  rw [hx]
  change (∫ y, k (-y) • shellRealization f (ShellField.translateSequence x ω) y) = _
  have hchange := (measurePreserving_add_right volume x).integral_comp
    (MeasurableEquiv.addRight x).measurableEmbedding
    (fun y => k (x - y) • shellRealization f ω y)
  rw [← hchange]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by
    dsimp only [shellRealization]
    rw [comparison_translate_add, show x - (y + x) = -y by abel]

end SpontaneousStochasticity.Energy
