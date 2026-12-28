module

public import SpontaneousStochasticity.Compare.Translation
import SpontaneousStochasticity.Riesz.RegularizedConvolution
import SpontaneousStochasticity.Riesz.RealCoordinates
import SpontaneousStochasticity.Shell.SampleSpace
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Mollification of the stationary potential and flux carriers -/

public section

namespace SpontaneousStochasticity.Energy

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions
open SpontaneousStochasticity.Compare SpontaneousStochasticity.Grad
open SpontaneousStochasticity.TranslationSpectral SpontaneousStochasticity.Riesz

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem energy_shift_coordinate (hP : ShellLaw d γ cstar P)
    (F : ShellGradientL2 P) (x : Vec d) (i : Fin d) :
    rieszComplexCoordinate i (comparisonPullback hP x F) =
      shellTranslation hP x (rieszComplexCoordinate i F) := by
  apply Lp.ext
  filter_upwards [ae_rieszComplexCoordinate i (comparisonPullback hP x F),
    ae_comparisonPullback hP x F, ae_shellTranslation hP x (rieszComplexCoordinate i F),
    (Shell.measurePreserving_translate hP x).quasiMeasurePreserving.ae_eq_comp
      (ae_rieszComplexCoordinate i F)] with ω h₁ h₂ h₃ h₄
  rw [h₁, h₃]
  change ((comparisonPullback hP x F) ω i : ℂ) = _
  rw [show (comparisonPullback hP x F) ω = F (ShellField.translateSequence x ω) from h₂]
  exact h₄.symm

private theorem energy_shift_continuous (hP : ShellLaw d γ cstar P) (F : ShellGradientL2 P) :
    Continuous (fun x : Vec d => comparisonPullback hP x F) := by
  have he (x : Vec d) : comparisonPullback hP x F =
      rieszRealVector (fun i => shellTranslation hP x (rieszComplexCoordinate i F)) := by
    simp only [← energy_shift_coordinate, rieszRealVector_complexCoordinate]
  simp_rw [he]
  exact rieszRealVector.continuous.comp (continuous_pi fun i =>
    continuous_shellTranslation hP (rieszComplexCoordinate i F))

private theorem energy_integrable_weighted_shift (hP : ShellLaw d γ cstar P)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : Integrable ψ) (F : ShellGradientL2 P) :
    Integrable (fun x => ψ x • comparisonPullback hP x.ofLp F) :=
  hψ.smul_bdd ‖F‖ (((energy_shift_continuous hP F).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).continuous).aestronglyMeasurable)
    (ae_of_all _ fun _ => ((comparisonPullback hP _).norm_map F).le)

/-- Averaging spatial shifts against a real kernel, as a stationary L²
observable. The Euclidean coordinate map preserves Lebesgue measure. -/
@[expose] noncomputable def blockStationaryAverage (hP : ShellLaw d γ cstar P)
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (F : ShellGradientL2 P) : ShellGradientL2 P :=
  ∫ x, ψ x • comparisonPullback hP x.ofLp F

/-- The stationary Riesz projection commutes with mollification. Thus the
same average preserves both the potential space and its orthogonal complement. -/
theorem block_stationaryAverage_projection (hP : ShellLaw d γ cstar P)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : Integrable ψ)
    (F : ShellGradientL2 P) :
    comparisonProjection P (blockStationaryAverage hP ψ F) =
      blockStationaryAverage hP ψ (comparisonProjection P F) := by
  unfold blockStationaryAverage
  rw [← (comparisonProjection P).integral_comp_comm (energy_integrable_weighted_shift hP hψ F)]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    dsimp only
    rw [map_smul, comparisonProjection_pullback]

/-- The translation average preserves the affine slope for unit mass. -/
theorem block_stationaryAverage_affine (hP : ShellLaw d γ cstar P)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : Integrable ψ) (hmass : ∫ x, ψ x = 1)
    (e : HilbertVec d) (F : ShellGradientL2 P) :
    let E := Lp.const (p := 2) P.toMeasure e
    blockStationaryAverage hP ψ (E + F) = E + blockStationaryAverage hP ψ F := by
  intro E
  have he (x : Vec d) : comparisonPullback hP x E = E := by
    apply Lp.ext
    have hc : (⇑E : ShellSequence d → HilbertVec d) =ᵐ[P.toMeasure] fun _ => e :=
      Lp.coeFn_const _ _ _
    filter_upwards [ae_comparisonPullback hP x E, hc,
      (Shell.measurePreserving_translate hP x).quasiMeasurePreserving.ae_eq_comp hc] with ω h₁ h₂ h₃
    exact h₁.trans (h₃.trans h₂.symm)
  unfold blockStationaryAverage
  simp only [map_add, he, smul_add]
  rw [integral_add (hψ.smul_const E) (energy_integrable_weighted_shift hP hψ F),
    integral_smul_const, hmass, one_smul]

/-- The averaged L² class is represented by convolution along shell shifts. -/
theorem ae_block_stationaryAverage (hP : ShellLaw d γ cstar P)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : Integrable ψ)
    (F : ShellGradientL2 P) :
    (⇑(blockStationaryAverage hP ψ F) : ShellSequence d → HilbertVec d) =ᵐ[P.toMeasure]
      fun ω => ∫ x, ψ x • shellRealization (⇑F) ω x.ofLp := by
  let V := blockStationaryAverage hP ψ F
  have hψc : Integrable (fun x => (ψ x : ℂ)) := Complex.ofRealCLM.integrable_comp hψ
  have hc (i : Fin d) :
      rieszComplexCoordinate i V =
        ∫ x, (ψ x : ℂ) • shellEuclideanTranslation hP x (rieszComplexCoordinate i F) := by
    unfold V blockStationaryAverage
    rw [← (rieszComplexCoordinate i).integral_comp_comm (energy_integrable_weighted_shift hP hψ F)]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      dsimp only
      rw [map_smul, energy_shift_coordinate]
      rfl
  have hcoord (i : Fin d) : (⇑(rieszComplexCoordinate i V) : ShellSequence d → ℂ) =ᵐ[P.toMeasure]
      fun ω => ∫ x, (ψ x : ℂ) * (rieszComplexCoordinate i F) (ShellField.translateSequence x.ofLp ω) := by
    rw [hc]
    exact ae_integral_shellEuclideanTranslation hP (rieszComplexCoordinate i F) hψc
  have hreplace (i : Fin d) : ∀ᵐ ω ∂P.toMeasure, ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume,
      rieszComplexCoordinate i F (ShellField.translateSequence x.ofLp ω) =
        (F (ShellField.translateSequence x.ofLp ω) i : ℂ) := by
    have hh := ae_ae_shellRealization_congr hP (ae_rieszComplexCoordinate i F)
    filter_upwards [hh] with ω hω
    exact (PiLp.volume_preserving_ofLp (Fin d)).quasiMeasurePreserving.ae hω
  let f (ω : ShellSequence d) (x : EuclideanSpace ℝ (Fin d)) := ψ x • shellRealization (⇑F) ω x.ofLp
  have hfi : ∀ᵐ ω ∂P.toMeasure, Integrable (f ω) := by
    have hF : Integrable (⇑F : ShellSequence d → HilbertVec d) P.toMeasure :=
      (Lp.memLp F).integrable (by norm_num)
    have hprod : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ShellSequence d =>
        ψ p.1 • F p.2) (volume.prod P.toMeasure) := hψ.smul_prod hF
    let T (p : EuclideanSpace ℝ (Fin d) × ShellSequence d) :=
      (p.1, ShellField.translateSequence p.1.ofLp p.2)
    have hm : MeasurePreserving T (volume.prod P.toMeasure) (volume.prod P.toMeasure) :=
      (MeasurePreserving.id (volume : Measure (EuclideanSpace ℝ (Fin d)))).skew_product
        (g := fun x j => ShellField.translateSequence x.ofLp j)
        (Shell.measurable_translate_joint.comp (measurable_snd.prodMk
          ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).continuous.measurable.comp
            measurable_fst)))
        (ae_of_all _ fun x => (Shell.measurePreserving_translate hP x.ofLp).map_eq)
    exact (hm.integrable_comp_of_integrable hprod).prod_left_ae
  filter_upwards [ae_all_iff.2 hcoord, ae_all_iff.2 hreplace,
    ae_all_iff.2 (fun i => ae_rieszComplexCoordinate i V), hfi] with ω h₁ h₂ h₃ hω
  apply PiLp.ext
  intro i
  let L : HilbertVec d →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i)
  apply Complex.ofReal_injective
  change (V ω i : ℂ) = L (∫ x, f ω x)
  rw [← h₃ i, h₁ i, ← L.integral_comp_comm hω]
  apply integral_congr_ae
  filter_upwards [h₂ i] with x hx
  rw [hx]
  change _ = ((ψ x * (F (ShellField.translateSequence x.ofLp ω) i) : ℝ) : ℂ)
  rw [Complex.ofReal_mul]

end SpontaneousStochasticity.Energy
