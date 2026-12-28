module

public import SpontaneousStochasticity.Grad.FluxDuality
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner

/-! # Projecting stationary tests to an invariant sub-σ-algebra

In each reflected spatial slice the flux is measurable in the chosen
sub-σ-algebra. The pull-out identity for conditional expectation therefore
replaces an arbitrary bounded observable by its conditional expectation.
-/

public section

namespace SpontaneousStochasticity.Grad

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Filter
open scoped ENNReal InnerProductSpace

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem integral_condExp_product_shell
    (m : {m : MeasurableSpace (ShellSequence d) // m ≤ MeasurableSpace.pi})
    {a b : ShellSequence d → ℝ} (hia : Integrable a P.toMeasure)
    (hb : @StronglyMeasurable _ _ _ m.1 b) (hiab : Integrable (a * b) P.toMeasure) :
    (∫ ω, a ω * b ω ∂P.toMeasure) = ∫ ω, condExp m.1 P.toMeasure a ω * b ω ∂P.toMeasure := by
  let : IsFiniteMeasure (P.toMeasure.trim m.2) := isFiniteMeasure_trim m.2
  calc
    _ = ∫ ω, condExp m.1 P.toMeasure (a * b) ω ∂P.toMeasure :=
      (integral_condExp m.2).symm
    _ = _ := integral_congr_ae (condExp_mul_of_aestronglyMeasurable_right hb.aestronglyMeasurable
      hiab hia)

private theorem projected_generator_bound
    (m : {m : MeasurableSpace (ShellSequence d) // m ≤ MeasurableSpace.pi})
    {g : ShellSequence d → ℝ} (hg : Measurable g) {B : ℝ} (hB : ∀ ω, ‖g ω‖ ≤ B) :
    ∃ g' : ShellSequence d → ℝ, @Measurable _ _ m.1 _ g' ∧ (∀ ω, ‖g' ω‖ ≤ B) ∧
      g' =ᵐ[P.toMeasure] condExp m.1 P.toMeasure g := by
  obtain ⟨ω₀⟩ : Nonempty (ShellSequence d) := nonempty_of_isProbabilityMeasure P.toMeasure
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB ω₀)
  let c := condExp m.1 P.toMeasure g
  let g' (ω : ShellSequence d) := max (-B) (min B (c ω))
  have hmc : @Measurable _ _ m.1 _ c :=
    (stronglyMeasurable_condExp (m := m.1) (μ := P.toMeasure) (f := g)).measurable
  have hg' : @Measurable _ _ m.1 _ g' := measurable_const.max (measurable_const.min hmc)
  refine ⟨g', hg', ?_, ?_⟩
  · intro ω
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hgi : Integrable g P.toMeasure := memLp_one_iff_integrable.mp
    (MemLp.of_bound hg.stronglyMeasurable.aestronglyMeasurable B (Eventually.of_forall hB))
  let : IsFiniteMeasure (P.toMeasure.trim m.2) := isFiniteMeasure_trim m.2
  have hl := condExp_mono (m := m.1) (μ := P.toMeasure) (integrable_const (-B)) hgi
    (Eventually.of_forall fun ω => (abs_le.mp (by simpa only [Real.norm_eq_abs] using hB ω)).1)
  have hu := condExp_mono (m := m.1) (μ := P.toMeasure) hgi (integrable_const B)
    (Eventually.of_forall fun ω => (abs_le.mp (by simpa only [Real.norm_eq_abs] using hB ω)).2)
  rw [condExp_const m.2] at hl hu
  filter_upwards [hl, hu] with ω hlω huω
  change -B ≤ c ω at hlω
  change c ω ≤ B at huω
  exact (congrArg (max (-B)) (min_eq_right huω)).trans (max_eq_right hlω)

/-- Every bounded generator can be replaced by one measurable in the
invariant sub-σ-algebra when the flux is measurable there. -/
theorem exists_projected_shell_test (hP : ShellLaw d gamma cstar P)
    (m : {m : MeasurableSpace (ShellSequence d) // m ≤ MeasurableSpace.pi})
    (hshift : ∀ y : Vec d, @Measurable _ _ m.1 m.1 (ShellField.translateSequence y))
    {Φ : ShellSequence d → HilbertVec d} (hΦ : @Measurable _ _ m.1 _ Φ)
    (hiΦ : Integrable Φ P.toMeasure)
    {g : ShellSequence d → ℝ} (hg : Measurable g) {B : ℝ} (hB : ∀ ω, ‖g ω‖ ≤ B) :
    ∃ g' : ShellSequence d → ℝ, @Measurable _ _ m.1 _ g' ∧ (∀ ω, ‖g' ω‖ ≤ B) ∧
      ∀ ψ : Vec d → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
        (∫ ω, ⟪Φ ω, shellSmoothedGradient g ψ ω⟫_ℝ ∂P.toMeasure) =
          ∫ ω, ⟪Φ ω, shellSmoothedGradient g' ψ ω⟫_ℝ ∂P.toMeasure := by
  obtain ⟨g', hg', hB', he⟩ := projected_generator_bound (P := P) m hg hB
  refine ⟨g', hg', hB', fun ψ hψ hc => ?_⟩
  have hΦ' := hΦ.mono m.2 le_rfl
  have hg'' := hg'.mono m.2 le_rfl
  let K := shellKernelGradient ψ
  have hK := continuous_shellKernelGradient hψ
  have hiK : Integrable K := hK.integrable_of_hasCompactSupport (hasCompactSupport_shellKernelGradient hc)
  have h₁ := integrable_shell_reflected_flux_kernel hP hΦ' hiΦ hK.measurable hiK hg hB
  have h₂ := integrable_shell_reflected_flux_kernel hP hΦ' hiΦ hK.measurable hiK hg'' hB'
  rw [integral_inner_shellSmoothedGradient hP hΦ' hiΦ hg hB hψ hc,
    integral_inner_shellSmoothedGradient hP hΦ' hiΦ hg'' hB' hψ hc]
  congr 1
  simp_rw [← integral_const_mul]
  rw [← integral_integral_swap h₁]
  have hswap := (integral_integral_swap
    (f := fun y ω => g' ω * ⟪shellRealization Φ ω (-y), K y⟫_ℝ) h₂).symm
  rw [hswap]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  let b (ω : ShellSequence d) := ⟪shellRealization Φ ω (-y), K y⟫_ℝ
  have hb : @StronglyMeasurable _ _ _ m.1 b :=
    ((hΦ.comp (hshift (-y))).stronglyMeasurable.inner stronglyMeasurable_const)
  have hbi : Integrable b P.toMeasure := by
    have hm := Ergodic.shellLaw_measurePreserving_translate hP (-y)
    have hmap : Integrable Φ (Measure.map (ShellField.translateSequence (-y)) P.toMeasure) :=
      hm.map_eq.symm ▸ hiΦ
    exact ((integrable_map_measure hmap.aestronglyMeasurable hm.measurable.aemeasurable).1 hmap).inner_const _
  have hgi : Integrable g P.toMeasure := memLp_one_iff_integrable.mp
    (MemLp.of_bound hg.stronglyMeasurable.aestronglyMeasurable B (Eventually.of_forall hB))
  have hgbi : Integrable (g * b) P.toMeasure :=
    hbi.bdd_mul hg.stronglyMeasurable.aestronglyMeasurable (Eventually.of_forall hB)
  change (∫ ω, g ω * b ω ∂P.toMeasure) = ∫ ω, g' ω * b ω ∂P.toMeasure
  exact (integral_condExp_product_shell m hgi hb hgbi).trans
    (integral_congr_ae (he.symm.mono fun ω hω => congrArg (· * b ω) hω))

end SpontaneousStochasticity.Grad
