module

public import SpontaneousStochasticity.Statements.Defs.IsInviscidLimitFamily
public import SpontaneousStochasticity.Statements.Defs.ShellLaw
public import SpontaneousStochasticity.Viscous.Assembly.Law
public import Mathlib.MeasureTheory.Measure.Comap
import SpontaneousStochasticity.Shell.Actions
import SpontaneousStochasticity.Viscous.Tests.Uniqueness

/-! # Canonical path laws and sign symmetry for scalar energy -/

public section

namespace SpontaneousStochasticity.DissipationTheorem

open Algsuperdiff.Frozen.Assumptions Homogenization MarkovProcess MeasureTheory Set

/-- The characterization identifies each supplied viscous section
before the supplied inviscid convergence is used. -/
theorem dissipation_viscousFamily_eq {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    {V : OmegaReg d gamma → {v : ℝ // 0 < v} → Vec d → PathLaw d}
    (hV : ∀ j nu, IsViscousPathFamily hg j nu (V j nu)) :
    V = Viscous.livePathLawFor hd hg := by
  funext j nu
  exact Viscous.isViscousPathFamily_unique hd (hV j nu)
    (Viscous.livePathLawFor_isViscousPathFamily hd hg j nu)

/-- Sign symmetry identifies the two ambient measures used for the scalar losses. -/
theorem dissipation_signMeasure_eq {d : ℕ} {gamma cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d gamma cstar P)
    {μ : Measure (ShellSequence d)}
    (hμ : μ = P.toMeasure ∨ μ = P.toMeasure.map ShellField.negateSequence) :
    μ = P.toMeasure := by
  rcases hμ with rfl | rfl
  · rfl
  · exact (Shell.measurePreserving_negate hP).map_eq

private theorem dissipation_negate_involutive {d : ℕ} :
    Function.Involutive (ShellField.negateSequence (d := d)) := by
  intro j
  funext n
  apply ShellField.ext
  intro x
  simp only [ShellField.negateSequence_apply, ShellField.negate_apply, neg_neg]

/-- Reversal preserves the annealed integral on any measurable sign-invariant
event, in particular on the regular and inviscid domains. -/
theorem dissipation_integral_negate {d : ℕ} {gamma cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d gamma cstar P)
    {A : Set (ShellSequence d)} (hA : MeasurableSet A) (hs : SignInvariant A)
    (F : A → ℝ) :
    let μ := P.toMeasure.comap (Subtype.val : A → ShellSequence d)
    (∫ j : A, F ⟨ShellField.negateSequence j.1, (hs j.1).2 j.2⟩ ∂μ) = ∫ j, F j ∂μ := by
  let neg (j : A) : A := ⟨ShellField.negateSequence j.1, (hs j.1).2 j.2⟩
  have hn : Function.Involutive neg :=
    fun j => Subtype.ext (dissipation_negate_involutive j.1)
  have hnm : Measurable neg := by
    unfold neg
    exact (ShellField.measurable_negateSequence.comp
      measurable_subtype_coe).subtype_mk
  let e : A ≃ᵐ A := ⟨⟨neg, neg, hn, hn⟩, hnm, hnm⟩
  let μ := P.toMeasure.comap (Subtype.val : A → ShellSequence d)
  have hp : MeasurePreserving e μ μ := by
    refine ⟨hnm, ?_⟩
    ext s hsm
    change (Measure.map neg μ) s = μ s
    rw [Measure.map_apply hnm hsm]
    change μ (neg ⁻¹' s) = μ s
    rw [comap_subtype_coe_apply hA, comap_subtype_coe_apply hA]
    have he : (Subtype.val : A → ShellSequence d) '' (neg ⁻¹' s) =
        ShellField.negateSequence ⁻¹' ((Subtype.val : A → ShellSequence d) '' s) := by
      ext j
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨neg q, hq, rfl⟩
      · rintro ⟨q, hq, heq⟩
        have hj : j ∈ A := (hs j).1 (heq ▸ q.2)
        refine ⟨⟨j, hj⟩, ?_, rfl⟩
        change neg ⟨j, hj⟩ ∈ s
        convert hq using 1
        exact Subtype.ext heq.symm
    rw [he, ← (Shell.measurePreserving_negate hP).measure_preimage
      ((MeasurableEmbedding.subtype_coe hA).measurableSet_image' hsm).nullMeasurableSet]
  exact hp.integral_comp' F

end SpontaneousStochasticity.DissipationTheorem
