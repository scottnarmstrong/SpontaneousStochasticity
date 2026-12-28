module

public import SpontaneousStochasticity.Interfaces.Invariance
public import SpontaneousStochasticity.Statements.Defs.HasPathEnergyLoss
import SpontaneousStochasticity.Reversal.Evaluation
import SpontaneousStochasticity.Statements.Defs.IsInviscidLimitFamily
import SpontaneousStochasticity.Statements.Defs.IsViscousPathFamily
import SpontaneousStochasticity.Statements.Defs.InviscidSpreadingLength
import SpontaneousStochasticity.Shell.Actions
import Homogenization.Ambient.Euclidean
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.GiryMonad
import SpontaneousStochasticity.Interfaces.Tailroot
import SpontaneousStochasticity.Shell.SampleSpace
import Algsuperdiff.Section5.Support.SolutionCoefficientContinuity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Data.EReal.Inv
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Portmanteau
import SpontaneousStochasticity.Scalar.Variance
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! # Path orbits and measurable retained energies -/

public section

namespace SpontaneousStochasticity.DissipationTheorem

open Filter Homogenization MarkovProcess MarkovProcess.Semigroup MeasureTheory ProbabilityTheory Set
open scoped NNReal

/-- The whole-space path semigroup gives a measurable squared L² norm even
when its construction only supplies path laws measurable in the weak Borel structure. -/
theorem dissipation_retained_measurable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (L : Ω → Vec d → PathLaw d)
    (hL : @Measurable _ _ inferInstance (borel (PathLaw d)) (Function.uncurry L))
    (S : Ω → StronglyContinuousContractionSemigroup
      (Lp ℝ 2 (volume.restrict (univ : Set (Vec d)))))
    (hS : ∀ j, Interfaces.Invariance.isWholeSpacePathSemigroup (L j) (S j))
    (f : Lp ℝ 2 (volume.restrict (univ : Set (Vec d)))) (T : ℝ≥0) :
    Measurable (fun j => ‖S j T f‖ ^ 2) := by
  have hf : AEStronglyMeasurable (⇑f) (volume : Measure (Vec d)) := by
    simpa only [Measure.restrict_univ] using Lp.aestronglyMeasurable f
  let g := hf.mk (⇑f)
  have hg : StronglyMeasurable g := hf.stronglyMeasurable_mk
  let κ : Kernel (Ω × Vec d) (ContinuousPath (Vec d)) :=
    ⟨fun p => (L p.1 p.2).toMeasure, Reversal.measurable_reversal_toMeasure hL⟩
  let m (j : Ω) (x : Vec d) := ∫ w : ContinuousPath (Vec d), g (w T) ∂(L j x).toMeasure
  have hm : StronglyMeasurable (Function.uncurry m) :=
    (hg.comp_measurable (ContinuousPath.continuous_eval (alpha := Vec d) T).measurable).integral_kernel
      (κ := κ)
  have hnorm (j : Ω) :
      ‖S j T f‖ ^ 2 = ∫ x : Vec d, m j x ^ 2 := by
    rw [← Scalar.scalar_integral_sq_eq (S j T f)]
    apply integral_congr_ae
    filter_upwards [(hS j f).2 g hg.measurable hf.ae_eq_mk.symm T] with x hx
    exact congrArg (· ^ (2 : ℕ)) hx.2
  have he : (fun j => ‖S j T f‖ ^ 2) = fun j => ∫ x : Vec d, m j x ^ 2 := funext hnorm
  rw [he]
  exact ((hm.pow 2).integral_prod_right' (ν := volume)).measurable

/-- Extend the retained energy by zero from a measurable event. Initial
energy minus this extension is a measurable loss in the energy interval. -/
theorem dissipation_loss_measurable_version {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {A : Set Ω} (hA : MeasurableSet A)
    (L : A → Vec d → PathLaw d)
    (hL : @Measurable _ _ inferInstance (borel (PathLaw d)) (Function.uncurry L))
    (S : A → StronglyContinuousContractionSemigroup
      (Lp ℝ 2 (volume.restrict (univ : Set (Vec d)))))
    (hS : ∀ j, Interfaces.Invariance.isWholeSpacePathSemigroup (L j) (S j))
    (f : Lp ℝ 2 (volume.restrict (univ : Set (Vec d)))) (T : ℝ≥0) :
    ∃ loss : Ω → ℝ, Measurable loss ∧
      (∀ j : A, HasPathEnergyLoss (L j) T f (loss j.1)) ∧
      ∀ j, loss j ∈ Icc 0 (‖f‖ ^ 2) := by
  classical
  let e (j : A) := ‖S j T f‖ ^ 2
  let E := Function.extend (Subtype.val : A → Ω) e (fun _ => 0)
  have he : StronglyMeasurable e := (dissipation_retained_measurable L hL S hS f T).stronglyMeasurable
  have hE : StronglyMeasurable E :=
    (MeasurableEmbedding.subtype_coe hA).stronglyMeasurable_extend he stronglyMeasurable_const
  have hEa (j : A) : E j.1 = e j := Subtype.coe_injective.extend_apply _ _ _
  refine ⟨fun j => ‖f‖ ^ 2 - E j, measurable_const.sub hE.measurable, ?_, ?_⟩
  · intro j
    exact ⟨fun t => S j t f, (hS j f).1, congrArg (‖f‖ ^ 2 - ·) (hEa j)⟩
  · intro j
    by_cases hj : j ∈ A
    · have h := hEa ⟨j, hj⟩
      change ‖f‖ ^ 2 - E j ∈ Icc 0 (‖f‖ ^ 2)
      rw [h]
      exact ⟨sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _)
        ((S ⟨j, hj⟩).norm_apply_le T f) 2), sub_le_self _ (sq_nonneg _)⟩
    · have hnot : j ∉ range (Subtype.val : A → Ω) := by rwa [Subtype.range_coe]
      have h := Function.extend_apply' (f := (Subtype.val : A → Ω)) e (fun _ => (0 : ℝ)) j hnot
      change ‖f‖ ^ 2 - E j ∈ Icc 0 (‖f‖ ^ 2)
      rw [show E j = 0 from h, sub_zero]
      exact ⟨sq_nonneg _, le_rfl⟩

end SpontaneousStochasticity.DissipationTheorem
