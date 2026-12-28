module

public import SpontaneousStochasticity.Grad.PotentialMeasurability
public import SpontaneousStochasticity.Grad.SkewFieldFlux
public import SpontaneousStochasticity.Grad.BoundedSolve
import SpontaneousStochasticity.Grad.WeakSolve
import SpontaneousStochasticity.Grad.TestProjection
import SpontaneousStochasticity.Grad.FluxRealization

/-! # Existence and flux realization of a stationary gradient

Solve in the potential space of the chosen invariant sub-σ-algebra, then
project arbitrary bounded tests onto that sub-σ-algebra. The resulting
stochastic weak equation gives the pathwise divergence identity.
-/

public section

namespace SpontaneousStochasticity.Grad

open Homogenization Algsuperdiff.Frozen.Assumptions MeasureTheory Filter
open scoped ENNReal InnerProductSpace

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem gradient_flux_integral_eq {κ : ShellSequence d → Vec d → Mat d} (ν : ℝ)
    (e : Vec d) (F : ShellGradientL2 P) (V : ShellSequence d → HilbertVec d) :
    (∫ ω, vecDot (matVecMul (ν • (1 : Mat d) + κ ω 0) (e + (F ω).toVec))
      (V ω).toVec ∂P.toMeasure) =
      ∫ ω, ⟪shellSkewFlux ν κ (fun ω => HilbertVec.ofVec e + F ω) ω, V ω⟫_ℝ ∂P.toMeasure := by
  apply integral_congr_ae
  refine Eventually.of_forall fun ω => ?_
  change vecDot _ _ = ⟪shellSkewFlux ν κ (fun ω => HilbertVec.ofVec e + F ω) ω, V ω⟫_ℝ
  rw [HilbertVec.inner_def, shellSkewFlux_toVec]
  rfl

private theorem gradient_flux_integrable
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ν : ℝ) (e : Vec d) (F : ShellGradientL2 P) :
    Integrable (shellSkewFlux ν κ (fun ω => HilbertVec.ofVec e + F ω)) P.toMeasure := by
  have hG : MemLp (fun ω => HilbertVec.ofVec e + F ω) 2 P.toMeasure :=
    (memLp_const (HilbertVec.ofVec e)).add (Lp.memLp F)
  simpa only [ENNReal.ofReal_one, memLp_one_iff_integrable] using
    (memLp_shellSkewFlux hκ ν hG (q := 1) le_rfl one_lt_two)

private theorem test_identity_of_projected_tests (hP : ShellLaw d gamma cstar P)
    (m : {m : MeasurableSpace (ShellSequence d) // m ≤ MeasurableSpace.pi})
    (hshift : ∀ y : Vec d, @Measurable _ _ m.1 m.1 (ShellField.translateSequence y))
    {Φ : ShellSequence d → HilbertVec d}
    (hΦ : @AEStronglyMeasurable _ _ _ m.1 _ Φ P.toMeasure)
    (hiΦ : Integrable Φ P.toMeasure)
    (htest : ∀ (g : ShellSequence d → ℝ), @Measurable _ _ m.1 _ g →
      (∃ B : ℝ, ∀ ω, ‖g ω‖ ≤ B) →
      ∀ ψ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
        (∫ ω, ⟪Φ ω, shellSmoothedGradient g ψ ω⟫_ℝ ∂P.toMeasure) = 0)
    (g : ShellSequence d → ℝ) (hg : Measurable g) (hB : ∃ B : ℝ, ∀ ω, ‖g ω‖ ≤ B)
    (ψ : Vec d → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ) :
    (∫ ω, ⟪Φ ω, shellSmoothedGradient g ψ ω⟫_ℝ ∂P.toMeasure) = 0 := by
  obtain ⟨Φ', hΦ', he⟩ := hΦ
  obtain ⟨B, hB⟩ := hB
  have heq (g₀ : ShellSequence d → ℝ) :
      (∫ ω, ⟪Φ ω, shellSmoothedGradient g₀ ψ ω⟫_ℝ ∂P.toMeasure) =
        ∫ ω, ⟪Φ' ω, shellSmoothedGradient g₀ ψ ω⟫_ℝ ∂P.toMeasure :=
    integral_congr_ae (he.mono fun ω hω => congrArg (fun x => ⟪x, shellSmoothedGradient g₀ ψ ω⟫_ℝ) hω)
  obtain ⟨g', hg', hB', hproj⟩ := exists_projected_shell_test hP m hshift hΦ'.measurable
    (hiΦ.congr he) hg hB
  exact (heq g).trans ((hproj ψ (hψ.of_le (by simp)) hc).trans
    ((heq g').symm.trans (htest g' hg' ⟨B, hB'⟩ ψ hψ hc)))

/-- Existence in the chosen invariant sample σ-algebra with the viscosity
bound and all bounded stationary tests. -/
theorem exists_shell_stationary_gradient (hP : ShellLaw d gamma cstar P)
    (m : {m : MeasurableSpace (ShellSequence d) // m ≤ MeasurableSpace.pi})
    (hshift : ∀ y : Vec d, @Measurable _ _ m.1 m.1 (ShellField.translateSequence y))
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (hκm : @Measurable _ _ m.1 _ (fun ω => κ ω 0))
    (ν : ℝ) (hν : 0 < ν) (e : Vec d) :
    let a (ω : ShellSequence d) := ν • (1 : Mat d) + κ ω 0
    ∃ (F : ShellGradientL2 P)
      (he : MemLp (fun ω => shellSkewOperator κ ω (HilbertVec.ofVec e)) 2 P.toMeasure),
      F ∈ shellPotentialSpace P m ∧ IsShellStationaryGradient P a e F ∧
        ν * ‖F‖ ≤ ‖he.toLp (fun ω => shellSkewOperator κ ω (HilbertVec.ofVec e))‖ := by
  let K := shellSkewOperator κ
  have hK₂ : MemLp K 2 P.toMeasure := by
    simpa only [ENNReal.ofReal_ofNat] using memLp_shellSkewOperator hκ (p := 2) one_le_two
  let E := HilbertVec.ofVec e
  have he : MemLp (fun ω => K ω E) 2 P.toMeasure :=
    (ContinuousLinearMap.apply ℝ (HilbertVec d) E).comp_memLp' hK₂
  obtain ⟨F, hF, htest⟩ := exists_shell_weak_gradient hP m ν hν E
    (stronglyMeasurable_shellSkewOperator hκ) hK₂ (inner_shellSkewOperator_self_eq_zero hκ) he
  let z : ShellGradientL2 P := F
  have hmZ : @AEStronglyMeasurable _ _ _ m.1 _ (z : ShellSequence d → HilbertVec d) P.toMeasure :=
    mem_lpMeas_iff_aestronglyMeasurable.mp (shellPotentialSpace_le_lpMeas m hshift F.2)
  have hmK := stronglyMeasurable_shellSkewOperator_of_measurable_at_origin hκm
  have hmG : @AEStronglyMeasurable _ _ _ m.1 _ (fun ω => E + z ω) P.toMeasure :=
    aestronglyMeasurable_const.add hmZ
  have hmΦ : @AEStronglyMeasurable _ _ _ m.1 _
      (shellSkewFlux ν κ (fun ω => E + z ω)) P.toMeasure :=
    (hmG.const_smul ν).add
      ((ContinuousLinearMap.id ℝ (HilbertVec d →L[ℝ] HilbertVec d)).continuous₂.comp_aestronglyMeasurable₂
        hmK.aestronglyMeasurable hmG)
  refine ⟨z, he, F.2, ⟨shellPotentialSpace_mono m.2 F.2, ?_⟩, hF⟩
  intro g hg hB ψ hψ hc
  rw [gradient_flux_integral_eq]
  exact test_identity_of_projected_tests hP m hshift hmΦ
    (gradient_flux_integrable hκ ν e z) htest g hg hB ψ hψ hc

/-- The flux of any stationary gradient in the source field class is
divergence free on the common triadic exhaustion. -/
theorem ae_stationary_gradient_flux_divergence_free (hP : ShellLaw d gamma cstar P)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ν : ℝ) (e : Vec d) (F : ShellGradientL2 P)
    (hF : IsShellStationaryGradient P (fun ω => ν • (1 : Mat d) + κ ω 0) e F) :
    ∀ᵐ ω ∂P.toMeasure, ∀ M : ℕ+,
      ∀ ψ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ triadicCube d M →
        ∫ x in (triadicCube d M : Set (Vec d)),
          vecDot (shellRealization (shellSkewFlux ν κ (fun ω => HilbertVec.ofVec e + F ω)) ω x).toVec
            (fun i => fderiv ℝ ψ x (basisVec i)) = 0 := by
  let G (ω : ShellSequence d) := HilbertVec.ofVec e + F ω
  let Φ := shellSkewFlux ν κ G
  have hG : StronglyMeasurable G := stronglyMeasurable_const.add (Lp.stronglyMeasurable F)
  have hΦ : Measurable Φ :=
    (stronglyMeasurable_shellSkewFlux (m := ⟨MeasurableSpace.pi, le_rfl⟩) ν
      (stronglyMeasurable_shellSkewOperator hκ) hG).measurable
  apply ae_shell_flux_divergence_free hP hΦ (gradient_flux_integrable hκ ν e F)
  · intro g hg hB ψ hψ hc
    rw [← gradient_flux_integral_eq ν e F (shellSmoothedGradient g ψ)]
    exact hF.2 g hg hB ψ hψ hc
  · exact ae_memLp_two_shellSkewFlux hP hκ ν hG.measurable
      ((memLp_const (HilbertVec.ofVec e)).add (Lp.memLp F))

end SpontaneousStochasticity.Grad
