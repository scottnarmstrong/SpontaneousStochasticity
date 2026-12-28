module

public import SpontaneousStochasticity.TranslationSpectral.Cylinders
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! # Density of bounded continuous shell cylinders

Bounded continuous functions of finitely many evaluations form a linear
subspace. Its closure contains all cylinder indicators by approximation
in the finite-dimensional marginal law.
-/

public section

namespace SpontaneousStochasticity.TranslationSpectral

open Homogenization MeasureTheory BoundedContinuousFunction Set
open scoped BoundedContinuousFunction Matrix.Norms.Elementwise

variable {d : ℕ}

private noncomputable def continuousCylinders (P : ProbabilityMeasure (ShellSequence d)) :
    Submodule ℂ (Lp ℂ 2 P.toMeasure) where
  carrier := {f | ∃ (s : Finset (ℤ × Vec d)) (g : (s → Mat d) →ᵇ ℂ),
    (f : ShellSequence d → ℂ) =ᵐ[P.toMeasure] g ∘ shellFiniteEval s}
  zero_mem' := ⟨∅, 0, Lp.coeFn_zero ℂ 2 P.toMeasure⟩
  add_mem' := by
    classical
    rintro f₁ f₂ ⟨s₁, g₁, h₁⟩ ⟨s₂, g₂, h₂⟩
    let s := s₁ ∪ s₂
    let r₁ : C(s → Mat d, s₁ → Mat d) :=
      ⟨fun a p => a ⟨p, Finset.mem_union_left _ p.property⟩,
        continuous_pi fun _ => continuous_apply _⟩
    let r₂ : C(s → Mat d, s₂ → Mat d) :=
      ⟨fun a p => a ⟨p, Finset.mem_union_right _ p.property⟩,
        continuous_pi fun _ => continuous_apply _⟩
    refine ⟨s, g₁.compContinuous r₁ + g₂.compContinuous r₂, ?_⟩
    filter_upwards [Lp.coeFn_add f₁ f₂, h₁, h₂] with j h₃ h₄ h₅
    rw [h₃, Pi.add_apply, h₄, h₅]
    rfl
  smul_mem' := by
    rintro c f ⟨s, g, hg⟩
    refine ⟨s, c • g, ?_⟩
    filter_upwards [Lp.coeFn_smul c f, hg] with j h₁ h₂
    rw [h₁, Pi.smul_apply, h₂]
    rfl

/-- Bounded continuous functions of finitely many shell evaluations are dense in complex L². -/
theorem dense_continuous_shellCylinders (P : ProbabilityMeasure (ShellSequence d)) :
    Dense {f : Lp ℂ 2 P.toMeasure | ∃ (s : Finset (ℤ × Vec d)) (g : (s → Mat d) →ᵇ ℂ),
      (f : ShellSequence d → ℂ) =ᵐ[P.toMeasure] g ∘ shellFiniteEval s} := by
  let V := continuousCylinders P
  change Dense (V : Set (Lp ℂ 2 P.toMeasure))
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  apply shellL2_eq_top_of_cylinder_indicators P V.topologicalClosure V.isClosed_topologicalClosure
  intro s B hB c
  let ν := Measure.map (shellFiniteEval s) P.toMeasure
  let : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
  let : SecondCountableTopology (Mat d) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have hm : MeasurePreserving (shellFiniteEval s) P.toMeasure ν :=
    ⟨measurable_shellFiniteEval s, rfl⟩
  let L : Lp ℂ 2 ν → Lp ℂ 2 P.toMeasure := Lp.compMeasurePreserving _ hm
  have hc : IsClosed (L ⁻¹' (V.topologicalClosure : Set (Lp ℂ 2 P.toMeasure))) :=
    V.isClosed_topologicalClosure.preimage (Lp.isometry_compMeasurePreserving hm).continuous
  let : TopologicalSpace.PseudoMetrizableSpace (Mat d) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  let : BorelSpace (Mat d) := inferInstanceAs (BorelSpace (Fin d → Fin d → ℝ))
  let : ν.WeaklyRegular := Measure.WeaklyRegular.of_pseudoMetrizableSpace_of_isFiniteMeasure ν
  have hd := BoundedContinuousFunction.toLp_denseRange ℂ ν ℂ (by norm_num : (2 : ENNReal) ≠ ⊤)
  have hg (g : (s → Mat d) →ᵇ ℂ) :
      L (BoundedContinuousFunction.toLp 2 ν ℂ g) ∈ V.topologicalClosure := by
    apply V.le_topologicalClosure
    refine ⟨s, g, ?_⟩
    exact (Lp.coeFn_compMeasurePreserving (BoundedContinuousFunction.toLp 2 ν ℂ g) hm).trans
      (hm.quasiMeasurePreserving.ae_eq_comp (BoundedContinuousFunction.coeFn_toLp 2 ν ℂ g))
  have hi : L (indicatorConstLp 2 hB (measure_ne_top ν B) c) ∈ V.topologicalClosure :=
    hd.induction_on (p := fun v => L v ∈ V.topologicalClosure) _ hc hg
  change Lp.compMeasurePreserving _ hm (indicatorConstLp 2 hB (measure_ne_top ν B) c) ∈
    V.topologicalClosure at hi
  rw [Lp.indicatorConstLp_compMeasurePreserving] at hi
  exact hi

end SpontaneousStochasticity.TranslationSpectral
