module

public import SpontaneousStochasticity.Grad.StationaryExistence
public import SpontaneousStochasticity.Blocks.RetainedSums
public import SpontaneousStochasticity.Shell.Actions

/-! # Sign reversal on the stationary correction space -/

public section

namespace SpontaneousStochasticity.Deductions.Mixed

open Homogenization MeasureTheory Grad Blocks Algsuperdiff.Frozen.Assumptions
open Filter
open scoped ENNReal Topology Matrix.Norms.Elementwise

private theorem negateSequence_involutive (d : ℕ) :
    Function.Involutive (ShellField.negateSequence (d := d)) := by
  intro ω
  funext k
  apply ShellField.ext
  intro x
  simp only [ShellField.negateSequence_apply, ShellField.negate_apply, neg_neg]

/-- Simultaneous negation negates any retained-shell field, including
the default value of its extension. -/
theorem retainedShellSum_negateSequence {d : ℕ} (b : ℤ) (o f : Finset ℤ)
    (ω : ShellSequence d) (x : Vec d) :
    retainedShellSum b o f (ShellField.negateSequence ω) x =
      -retainedShellSum b o f ω x := by
  have hp (j : ShellSequence d) (N : ℕ) :
      retainedShellPartial b o f N (ShellField.negateSequence j) = -retainedShellPartial b o f N j := by
    apply ContinuousMap.ext
    intro x
    simp only [retainedShellPartial_apply, ContinuousMap.neg_apply, ShellField.negateSequence_apply,
      ShellField.negate_apply, smul_neg, Finset.sum_neg_distrib]
  have hlim {j : ShellSequence d} {g : C(Vec d, Mat d)}
      (h : Tendsto (fun N => retainedShellPartial b o f N j) atTop (𝓝 g)) :
      Tendsto (fun N => retainedShellPartial b o f N (ShellField.negateSequence j)) atTop (𝓝 (-g)) := by
    simpa only [hp] using h.neg
  by_cases h : ∃ g, Tendsto (fun N => retainedShellPartial b o f N ω) atTop (𝓝 g)
  · obtain ⟨g, hg⟩ := h
    rw [retainedShellSum_eq_of_tendsto hg, retainedShellSum_eq_of_tendsto (hlim hg)]
    rfl
  · have hn : ¬ ∃ g, Tendsto (fun N => retainedShellPartial b o f N
        (ShellField.negateSequence ω)) atTop (𝓝 g) := by
      rintro ⟨g, hg⟩
      have hh := hlim hg
      rw [negateSequence_involutive d ω] at hh
      exact h ⟨-g, hh⟩
    rw [retainedShellSum_eq_zero_of_not_convergent h, retainedShellSum_eq_zero_of_not_convergent hn,
      ContinuousMap.zero_apply, neg_zero]

private theorem shellSmoothedGradient_comp_negateSequence {d : ℕ} (g : ShellSequence d → ℝ)
    (ψ : Vec d → ℝ) (ω : ShellSequence d) :
    shellSmoothedGradient (g ∘ ShellField.negateSequence) ψ ω =
      shellSmoothedGradient g ψ (ShellField.negateSequence ω) := by
  simp only [shellSmoothedGradient, shellKernelAverage, shellRealization,
    Function.comp_apply, Shell.translate_negate]

private theorem shellPotentialSpace_comp_negateSequence {d : ℕ} {P : ProbabilityMeasure (ShellSequence d)}
    (T : MeasurePreserving ShellField.negateSequence P.toMeasure P.toMeasure)
    {F : ShellGradientL2 P} (hF : F ∈ shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩) :
    Lp.compMeasurePreserving ShellField.negateSequence T F ∈ shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩ := by
  let L : ShellGradientL2 P →ₗᵢ[ℝ] ShellGradientL2 P :=
    Lp.compMeasurePreservingₗᵢ ℝ ShellField.negateSequence T
  let S := shellPotentialGenerators P ⟨MeasurableSpace.pi, le_rfl⟩
  have hm : Set.MapsTo L S S := by
    rintro u ⟨g, ψ, B, hg, hB, hψ, hcs, hu⟩
    refine ⟨g ∘ ShellField.negateSequence, ψ, B, hg.comp T.measurable,
      fun ω => hB _, hψ, hcs, ?_⟩
    exact (Lp.coeFn_compMeasurePreserving u T).trans
      ((T.quasiMeasurePreserving.ae_eq_comp hu).mono fun ω hω => hω.trans
        (shellSmoothedGradient_comp_negateSequence g ψ ω).symm)
  exact (Submodule.mapsTo_span (f := L.toLinearMap) hm).closure L.continuous hF

/-- Composition with simultaneous sign reversal takes a stationary
gradient to the stationary gradient for the pulled-back coefficient. -/
theorem stationaryGradient_comp_negateSequence {d : ℕ} {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (a : ShellSequence d → Mat d) (e : Vec d) (F : ShellGradientL2 P)
    (hF : IsShellStationaryGradient P a e F) :
    let T := ShellField.negateSequence (d := d)
    let hT := Shell.measurePreserving_negate hP
    IsShellStationaryGradient P (a ∘ T) e (Lp.compMeasurePreserving T hT F) := by
  intro T hT
  refine ⟨shellPotentialSpace_comp_negateSequence hT hF.1, ?_⟩
  intro g hg hB ψ hψ hcs
  obtain ⟨B, hB⟩ := hB
  let g' := g ∘ T
  let f (ω : ShellSequence d) := vecDot (matVecMul (a ω) (e + (F ω).toVec))
    (shellSmoothedGradient g' ψ ω).toVec
  have hzero : (∫ ω, f ω ∂P.toMeasure) = 0 := hF.2 g' (hg.comp hT.measurable) ⟨B, fun _ => hB _⟩ ψ hψ hcs
  have hEmb : MeasurableEmbedding T :=
    (MeasurableEquiv.ofInvolutive T (negateSequence_involutive d) hT.measurable).measurableEmbedding
  rw [← hzero, ← hT.integral_comp hEmb f]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_compMeasurePreserving F hT] with ω hw
  change _ = f (T ω)
  rw [hw]
  dsimp only [f, Function.comp_apply]
  have hs : shellSmoothedGradient g' ψ (T ω) = shellSmoothedGradient g ψ ω := by
    calc
      _ = shellSmoothedGradient g ψ (T (T ω)) := shellSmoothedGradient_comp_negateSequence g ψ (T ω)
      _ = _ := by rw [show T (T ω) = ω from negateSequence_involutive d ω]
  rw [hs]

end SpontaneousStochasticity.Deductions.Mixed
