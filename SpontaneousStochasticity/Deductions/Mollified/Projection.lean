module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Expansion
import SpontaneousStochasticity.Deductions.Mollified.Orthogonality
import SpontaneousStochasticity.BlockExpansion.Smoothed.Projection
import SpontaneousStochasticity.Energy.AverageRealization
import SpontaneousStochasticity.Gain.PotentialOperator
import SpontaneousStochasticity.BlockExpansion.Smoothed.Top
import SpontaneousStochasticity.BlockExpansion.Smoothed.Smooth

/-! # The potential projection of the mollified flux equation -/

public section

namespace SpontaneousStochasticity.Deductions.Mollified

open MeasureTheory Homogenization Grad BlockExpansion BlockExpansion.Smoothed
open Compare Energy Radial Interfaces.Common Algsuperdiff.Section4.Provider.ExcessDecay.Schauder
open scoped ENNReal InnerProductSpace

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem gradient_average (stat : stationaryGradientsStmt)
    (hP : ShellLaw d γ cstar P) (ν : Set.Ioi (0 : ℝ)) (r m : ℤ)
    (adj : Bool) (e : Vec d) {ζ : Vec d → ℝ} (hζ : IsKernel ζ) :
    ∃ G : ShellGradientL2 P, comparisonProjection P G = G ∧
      (⇑(Lp.const 2 P.toMeasure (HilbertVec.ofVec e) + G)) =ᵐ[P.toMeasure]
        (fun ω => smooth ζ m (gradient hP ν r adj e ω) 0) := by
  let F := correction hP ν r adj e
  let E := Lp.const (p := 2) P.toMeasure (HilbertVec.ofVec e)
  let ψ := fun x : EuclideanSpace ℝ (Fin d) => radialMollifier ζ m (-x.ofLp)
  let G := blockStationaryAverage hP ψ F
  have hzero (x : Vec d) (hx : (1/2 : ℝ) ≤ euclideanNorm x) : ζ x = 0 := by
    by_contra hn
    exact (not_lt_of_ge hx) (hζ.2.2.2.2.1 (subset_tsupport (f := ζ) hn))
  obtain ⟨hc, hcs, _, _, _, hInt⟩ :=
    radial_mollifier_spec ζ m hζ.1.continuous hζ.2.1 hζ.2.2.1
      (fun h => hζ.2.2.2.1 h) hzero hζ.2.2.2.2.2
  have hk : Integrable (radialMollifier ζ m) :=
    (measurePreserving_toEuc d).integrable_comp_of_integrable
      (hc.integrable_of_hasCompactSupport hcs)
  have hψ : Integrable ψ := (Measure.measurePreserving_neg volume).integrable_comp_of_integrable
    (hc.integrable_of_hasCompactSupport hcs)
  have hm : (∫ x, ψ x) = 1 := by
    have H := (Measure.measurePreserving_neg (volume : Measure (EuclideanSpace ℝ (Fin d)))).integral_comp
      (Homeomorph.neg (EuclideanSpace ℝ (Fin d))).measurableEmbedding
      (radialMollifier ζ m ∘ (toEuc.symm : EuclideanSpace ℝ (Fin d) → Vec d))
    exact H.trans hInt
  have hF := ((stat d γ cstar P hP r ν adj).2 e).1
  let V := (shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩).toSubmodule
  have hProj : comparisonProjection P F = F := V.starProjection_eq_self_iff.mpr hF.1
  refine ⟨G, ?_, ?_⟩
  · rw [show G = blockStationaryAverage hP ψ F from rfl, block_stationaryAverage_projection hP hψ, hProj]
  have hEF : ⇑(E+F) =ᵐ[P.toMeasure] fun ω => HilbertVec.ofVec e + F ω := by
    filter_upwards [Lp.coeFn_add E F, Lp.coeFn_const 2 P.toMeasure (HilbertVec.ofVec e)] with ω ha hb
    rw [ha, Pi.add_apply, show E ω = HilbertVec.ofVec e from hb]
  have hg := (ae_block_average_physical hP hk (E+F) hEF).1
  change ⇑(blockStationaryAverage hP ψ (E+F)) =ᵐ[P.toMeasure] _ at hg
  rw [block_stationaryAverage_affine hP hψ hm] at hg
  filter_upwards [hg] with ω hw
  rw [at_zero hζ, hw]
  apply integral_congr_ae (ae_of_all _ fun x => ?_)
  rfl

private theorem constant_projection_zero (hP : ShellLaw d γ cstar P) (e : HilbertVec d) :
    comparisonProjection P (Lp.const (p := 2) P.toMeasure e) = 0 := by
  change ((Gain.comparisonPot P).orthogonalProjectionOnto
    (Lp.const 2 P.toMeasure e) : ShellGradientL2 P) = 0
  rw [Gain.comparison_projection_const hP]
  rfl

variable (stat : stationaryGradientsStmt) (hP : ShellLaw d γ cstar P)
variable (ν : Set.Ioi (0 : ℝ)) (r m : ℤ) (adj : Bool) (e : Vec d)
variable {ζ : Vec d → ℝ} (hζ : IsKernel ζ) {s : ℝ} (hs : 0 < s)

include stat hζ hs

/-- Subtracting the constant-medium contribution from the mollified
actual flux gives the flux error used in the local estimate. -/
private theorem flux_error_eq :
    (fun ω => fluxError ζ m s (coeff ν r adj ω) (gradient hP ν r adj e ω) 0) =ᵐ[P.toMeasure]
      (fun ω => s⁻¹ • mollifiedFlux hP ν r m adj e ζ ω -
        smooth ζ m (gradient hP ν r adj e ω) 0) := by
  filter_upwards [harmonic stat hP ν r adj e] with ω hω
  obtain ⟨u, hu, _⟩ := hω m
  exact error_eq hζ (coeff_cont hP ν r adj ω) (u.grad_memVectorL2.ae_eq hu) hs

theorem error_aestronglyMeasurable :
    AEStronglyMeasurable (fun ω =>
      fluxError ζ m s (coeff ν r adj ω) (gradient hP ν r adj e ω) 0) P.toMeasure := by
  obtain ⟨G, _, hG⟩ := gradient_average stat hP ν r m adj e hζ
  have hm : AEStronglyMeasurable (mollifiedFlux hP ν r m adj e ζ) P.toMeasure :=
    (measurable_mollifiedFlux hP ν r m adj e hζ).aestronglyMeasurable
  exact ((hm.const_smul s⁻¹).sub ((Lp.aestronglyMeasurable _).congr hG)).congr
    (flux_error_eq stat hP ν r m adj e hζ hs).symm

/-- The mollified gradient minus its slope equals the negative potential
projection of the mollified flux error. -/
theorem project_mollified
    (hJ : MemLp (fun ω => fluxError ζ m s (coeff ν r adj ω) (gradient hP ν r adj e ω) 0)
      2 P.toMeasure) :
    NegProjection P (fun ω => smooth ζ m (gradient hP ν r adj e ω) 0 - HilbertVec.ofVec e)
      (fun ω => fluxError ζ m s (coeff ν r adj ω) (gradient hP ν r adj e ω) 0) := by
  obtain ⟨G, hG, hgrad⟩ := gradient_average stat hP ν r m adj e hζ
  let E := Lp.const (p := 2) P.toMeasure (HilbertVec.ofVec e)
  let J := hJ.toLp _
  let Y := s • ((E+G)+J)
  have hY : ⇑Y =ᵐ[P.toMeasure] mollifiedFlux hP ν r m adj e ζ := by
    filter_upwards [Lp.coeFn_smul s ((E+G)+J), Lp.coeFn_add (E+G) J, hgrad, hJ.coeFn_toLp,
      flux_error_eq stat hP ν r m adj e hζ hs] with ω ha hb hc hd he
    rw [show Y ω = s • ((E+G)+J) ω from ha, hb, Pi.add_apply, show (E+G) ω = _ from hc,
      show J ω = _ from hd, he, add_comm (smooth ζ m (gradient hP ν r adj e ω) 0),
      sub_add_cancel, smul_inv_smul₀ hs.ne']
  have hL : MemLp (mollifiedFlux hP ν r m adj e ζ) 2 P.toMeasure := (Lp.memLp Y).ae_eq hY
  have hz := projection_zero_of_divergence hP (measurable_mollifiedFlux hP ν r m adj e hζ)
    hL (mollifiedFlux_divergence stat hP ν r m adj e hζ)
  have hYeq : hL.toLp _ = Y := Lp.ext (hL.coeFn_toLp.trans hY.symm)
  rw [hYeq, show Y = s • ((E+G)+J) from rfl, map_smul,
    map_add, map_add, constant_projection_zero hP, hG, zero_add,
    smul_eq_zero_iff_right hs.ne'] at hz
  have hneg : G = -comparisonProjection P J := eq_neg_of_add_eq_zero_left hz
  refine ⟨J, hJ.coeFn_toLp, ?_⟩
  rw [← hneg]
  filter_upwards [hgrad, Lp.coeFn_add E G, Lp.coeFn_const 2 P.toMeasure (HilbertVec.ofVec e)]
    with ω hω ha hb
  rw [← hω, ha, Pi.add_apply, show E ω = HilbertVec.ofVec e from hb, add_sub_cancel_left]

end SpontaneousStochasticity.Deductions.Mollified
