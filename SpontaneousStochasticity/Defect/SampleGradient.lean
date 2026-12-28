module

public import SpontaneousStochasticity.Defect.Optimizers
public import SpontaneousStochasticity.Defect.CubeObservables
import SpontaneousStochasticity.Ergodic.ShellStationarity
import Homogenization.CoarseGraining.Translation
import Homogenization.Geometry.TriadicCubeTranslation

/-! # Locality and translation of the optimizer mean gradient -/

public section

namespace SpontaneousStochasticity.Defect

open Homogenization Homogenization.Book MeasureTheory Grad
open Algsuperdiff.Section3.Provider.Besov
open Algsuperdiff.Frozen.Assumptions (ShellField)

/-- The optimizer gradient mean is a locally measurable vector, up to
equality almost everywhere, because it is linear in the coarse block. -/
theorem finiteCutoff_exists_local_gradient {d : ℕ} [NeZero d]
    {P : ProbabilityMeasure (ShellSequence d)} {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ}
    (hκ : Blocks.IsStationarySkewField P κ ρ) (ν : {v : ℝ // 0 < v})
    (Q : TriadicCube d) (p q : Vec d) :
    let a := fun ω => skewRegCoeff ν (shellSkewContinuous hκ.2.1 ω)
    let ha := fun ω => skewRegCoeff_locallyUniformlyElliptic ν ν.2
      (shellSkewContinuous hκ.2.1 ω) (hκ.2.2.1 ω)
    ∃ G : ShellSequence d → Vec d,
      @Measurable _ _ (Blocks.skewRestrictionSigma κ (cubeSet Q)) _ G ∧
        (fun ω => coarseScaleSeparation (a ω) (ha ω) Q p q) =ᵐ[P.toMeasure] G := by
  intro a ha
  obtain ⟨B, hB, he⟩ := finiteCutoff_exists_local_block hκ ν Q
  let G (M : FullBlockMat d) (i : Fin d) :=
    (∑ j : Fin d, M (.inr i) (.inr j) * q j) -
    (∑ j : Fin d, M (.inr i) (.inl j) * p j) - p i
  have hG : Continuous G := by
    apply continuous_pi
    intro i
    dsimp only [G]
    fun_prop
  refine ⟨G ∘ B, hG.measurable.comp hB, ?_⟩
  filter_upwards [he] with ω hw
  change _ = G (B ω)
  rw [← hw, finiteCutoff_coarseScaleSeparation_eq_blocks,
    Ch04.RestrictionLawCarrier.coarseBlockMatrix_cubeSet_eq_ch02_coarseBlockMatrix_of_aelocallyUniformlyEllipticField
      (ha ω) Q]
  rfl

/-- The expected gradient on any tile is the expected gradient at
the origin at the same scale. The statement includes integrability. -/
theorem finiteCutoff_integral_gradient_at_cube {d : ℕ} [NeZero d] {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ}
    (hκ : Blocks.IsStationarySkewField P κ ρ) (ν : {v : ℝ // 0 < v})
    (Q : TriadicCube d) (p q : Vec d) :
    let a := fun ω => skewRegCoeff ν (shellSkewContinuous hκ.2.1 ω)
    let ha := fun ω => skewRegCoeff_locallyUniformlyElliptic ν ν.2
      (shellSkewContinuous hκ.2.1 ω) (hκ.2.2.1 ω)
    let g := fun ω => coarseScaleSeparation (a ω) (ha ω) Q p q
    Integrable g P.toMeasure ∧
      (∫ ω, g ω ∂P.toMeasure) = shellAnnealedInverseStar (shellSkewCoeffLaw P ν hκ) Q.scale • q - p := by
  intro a ha g
  let z := triadicCubeShift Q
  let Q₀ := originCube d Q.scale
  let g₀ := fun ω => coarseScaleSeparation (a ω) (ha ω) Q₀ p q
  have hg := finiteCutoff_integral_mean_gradient hP hκ ν Q.scale p q
  have he : g = g₀ ∘ ShellField.translateSequence z := by
    funext ω
    have haeq : a (ShellField.translateSequence z ω) = translateReg z (a ω) := by
      apply RegCoeffField.ext
      intro x
      change ν.1 • (1 : Mat d) + κ (ShellField.translateSequence z ω) x =
        ν.1 • (1 : Mat d) + κ ω (x + z)
      rw [hκ.2.2.2.1]
    change coarseScaleSeparation (a ω) (ha ω) Q p q =
      coarseScaleSeparation (a (ShellField.translateSequence z ω)) _ Q₀ p q
    rw [finiteCutoff_coarseScaleSeparation_eq_blocks, finiteCutoff_coarseScaleSeparation_eq_blocks]
    rw [cubeSet_eq_translateSet_originCube_of_triadicCube, coarseBlockMatrix_translateSet_eq_translateCoeffField,
      haeq]
    rfl
  have ht := Ergodic.shellLaw_measurePreserving_translate hP z
  have hI : Integrable g₀ P.toMeasure := hg.1
  have hmap : Integrable g₀ (Measure.map (ShellField.translateSequence z) P.toMeasure) := ht.map_eq.symm ▸ hI
  refine ⟨he.symm ▸ hmap.comp_measurable ht.measurable, ?_⟩
  rw [he]
  change (∫ ω, g₀ (ShellField.translateSequence z ω) ∂P.toMeasure) = _
  rw [← integral_map ht.measurable.aemeasurable hmap.aestronglyMeasurable, ht.map_eq]
  exact hg.2

end SpontaneousStochasticity.Defect
