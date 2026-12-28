module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Stationary
import all SpontaneousStochasticity.Grad.TestProjection
import SpontaneousStochasticity.BlockExpansion.Stationary.Flux
import SpontaneousStochasticity.BlockExpansion.ConditionalGradient.Average
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2

/-! # Conditional expectation of stationary gradients

The shifts preserve the lower-shell sigma algebra. Conditioning therefore
preserves the potential generators and the stationary weak equation.
-/

public section

namespace SpontaneousStochasticity.Deductions.Flux

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Grad Filter
open BlockExpansion.ConditionalGradient (old old_le shift_old shift_joint)
open scoped ENNReal InnerProductSpace

variable {d : ℕ} {γ cstar ρ : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem shift_integral (hP : ShellLaw d γ cstar P) (y : Vec d)
    {g : ShellSequence d → ℝ} (hg : Integrable g P.toMeasure)
    {s : Set (ShellSequence d)} (hs : MeasurableSet s) :
    (∫ ω in s, shellRealization g ω y ∂P.toMeasure) =
      ∫ ω in ShellField.translateSequence (-y) ⁻¹' s, g ω ∂P.toMeasure := by
  let T := ShellField.translateSequence (-y)
  have hT := Shell.measurePreserving_translate hP (-y)
  have hi := ((Shell.measurePreserving_translate hP y).integrable_comp_of_integrable hg).indicator hs
  have he := integral_map hT.measurable.aemeasurable
    (show AEStronglyMeasurable (s.indicator (fun ω => shellRealization g ω y))
        (Measure.map T P.toMeasure) from by rw [hT.map_eq]; exact hi.aestronglyMeasurable)
  rw [hT.map_eq] at he
  rw [← integral_indicator hs, ← integral_indicator (hT.measurable hs)]
  refine he.trans (integral_congr_ae (Eventually.of_forall fun ω => ?_))
  have hcancel : ShellField.translateSequence y (ShellField.translateSequence (-y) ω) = ω := by
    funext k
    apply ShellField.ext
    intro x
    simp only [ShellField.translateSequence_apply, ShellField.translate_apply, add_assoc,
      add_neg_cancel, add_zero]
  simp only [Set.indicator, Set.mem_preimage, shellRealization, hcancel]
  rfl

private theorem projected_generator (hP : ShellLaw d γ cstar P) (r : ℤ)
    {g : ShellSequence d → ℝ} (hg : Measurable g) {B : ℝ} (hB : ∀ ω, ‖g ω‖ ≤ B) :
    ∃ g' : ShellSequence d → ℝ, @Measurable _ _ (old d r) _ g' ∧
      (∀ ω, ‖g' ω‖ ≤ B) ∧
      ∀ ψ : Vec d → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
        shellSmoothedGradient g' ψ =ᵐ[P.toMeasure]
          P.toMeasure[shellSmoothedGradient g ψ | old d r] := by
  have hgi : Integrable g P.toMeasure :=
    Integrable.of_bound hg.aestronglyMeasurable B (Eventually.of_forall hB)
  obtain ⟨g', hg', hB', he⟩ := Grad.projected_generator_bound (P := P) ⟨old d r, old_le r⟩ hg hB
  refine ⟨g', hg', hB', fun ψ hψ hc => ?_⟩
  let K := shellKernelGradient ψ
  have hK := continuous_shellKernelGradient hψ
  have hiK : Integrable K := hK.integrable_of_hasCompactSupport (hasCompactSupport_shellKernelGradient hc)
  let f (g₀ : ShellSequence d → ℝ) (ω : ShellSequence d) (y : Vec d) :=
    -(shellRealization g₀ ω y • K y)
  have hi (g₀ : ShellSequence d → ℝ) (hm : Measurable g₀) (hb : ∀ ω, ‖g₀ ω‖ ≤ B) :
      Integrable (Function.uncurry (f g₀)) (P.toMeasure.prod volume) := by
    apply (integrable_const B |>.smul_prod hiK.norm).mono'
    · exact (((measurable_shellRealization hm).smul (hK.measurable.comp measurable_snd)).neg
        |>.aestronglyMeasurable)
    · refine Eventually.of_forall fun ⟨ω, y⟩ => ?_
      change ‖-(shellRealization g₀ ω y • K y)‖ ≤ B • ‖K y‖
      rw [norm_neg, norm_smul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)
  have hfg (g₀ : ShellSequence d → ℝ) :
      shellSmoothedGradient g₀ ψ = fun ω => ∫ y, f g₀ ω y := by
    funext ω
    exact (integral_neg _).symm
  have hi₀ := hi g hg hB
  have hi₁ := hi g' (hg'.mono (old_le r) le_rfl) hB'
  have hm : @StronglyMeasurable _ _ _ ((old d r).prod inferInstance) (Function.uncurry (f g')) :=
    (((hg'.comp (shift_joint r)).stronglyMeasurable.smul
      (hK.measurable.comp (@measurable_snd _ _ (old d r) _)).stronglyMeasurable).neg)
  have hiGrad (g₀ : ShellSequence d → ℝ)
      (h : Integrable (Function.uncurry (f g₀)) (P.toMeasure.prod volume)) :
      Integrable (shellSmoothedGradient g₀ ψ) P.toMeasure := by
    rw [hfg]
    exact h.integral_prod_left
  let : IsFiniteMeasure (P.toMeasure.trim (old_le (d := d) r)) := isFiniteMeasure_trim (old_le r)
  refine ae_eq_condExp_of_forall_setIntegral_eq (old_le r) (hiGrad g hi₀)
    (fun _ _ _ => (hiGrad g' hi₁).integrableOn) ?_ ?_
  · intro s hs _
    simp only [hfg]
    rw [integral_integral_swap (hi₁.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)),
      integral_integral_swap (hi₀.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl))]
    apply integral_congr_ae
    refine Eventually.of_forall fun y => ?_
    have hset : (∫ ω in s, shellRealization g' ω y ∂P.toMeasure) =
        ∫ ω in s, shellRealization g ω y ∂P.toMeasure := by
      have hs' := shift_old r (-y) hs
      have hi' : Integrable g' P.toMeasure :=
        Integrable.of_bound (hg'.mono (old_le r) le_rfl).aestronglyMeasurable B
          (Eventually.of_forall hB')
      rw [shift_integral hP y hi' (old_le r s hs), shift_integral hP y hgi (old_le r s hs)]
      exact (integral_congr_ae (ae_restrict_of_ae he)).trans (setIntegral_condExp (old_le r) hgi hs')
    simp only [f, integral_neg, integral_smul_const, hset]
  · rw [hfg]
    apply StronglyMeasurable.aestronglyMeasurable
    exact @StronglyMeasurable.integral_prod_right _ _ _ (old d r) _ _ _ _ _ _ hm

private theorem coe_condExpL2 (r : ℤ) (F : ShellGradientL2 P) :
    ⇑(condExpL2 (HilbertVec d) ℝ (old_le r) F : ShellGradientL2 P) =ᵐ[P.toMeasure]
      P.toMeasure[⇑F | old d r] := by
  have h := (Lp.memLp F).condExpL2_ae_eq_condExp (𝕜 := ℝ) (old_le r)
  rwa [Lp.toLp_coeFn] at h

private theorem condExpL2_mem_potential (hP : ShellLaw d γ cstar P) (r : ℤ)
    {F : ShellGradientL2 P} (hF : F ∈ shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩) :
    (condExpL2 (HilbertVec d) ℝ (old_le r) F : ShellGradientL2 P) ∈
      shellPotentialSpace P ⟨old d r, old_le r⟩ := by
  let M := lpMeas (HilbertVec d) ℝ (old d r) 2 P.toMeasure
  let L : ShellGradientL2 P →L[ℝ] ShellGradientL2 P :=
    M.subtypeL.comp (condExpL2 (HilbertVec d) ℝ (old_le r))
  let S := shellPotentialGenerators P ⟨MeasurableSpace.pi, le_rfl⟩
  let S' := shellPotentialGenerators P ⟨old d r, old_le r⟩
  have hm : Set.MapsTo L S S' := by
    rintro u ⟨g, ψ, B, hg, hB, hψ, hcs, hu⟩
    obtain ⟨g', hg', hB', he⟩ := projected_generator hP r hg hB
    exact ⟨g', ψ, B, hg', hB', hψ, hcs, (coe_condExpL2 r u).trans
      ((condExp_congr_ae hu).trans (he ψ (hψ.of_le (by simp)) hcs).symm)⟩
  exact (Submodule.mapsTo_span (f := L.toLinearMap) hm).closure L.continuous hF

private theorem integrable_inner_test {J : ShellSequence d → HilbertVec d}
    (hJ : Integrable J P.toMeasure) {g : ShellSequence d → ℝ} (hg : Measurable g)
    {B : ℝ} (hB : ∀ ω, ‖g ω‖ ≤ B) {ψ : Vec d → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hc : HasCompactSupport ψ) :
    Integrable (fun ω => ⟪J ω, shellSmoothedGradient g ψ ω⟫_ℝ) P.toMeasure := by
  have hK := continuous_shellKernelGradient hψ
  have hiK : Integrable (shellKernelGradient ψ) :=
    hK.integrable_of_hasCompactSupport (hasCompactSupport_shellKernelGradient hc)
  have hm := memLp_shellSmoothedGradient (P := P) hg hB hψ hc
  apply (hJ.norm.const_mul (B * ∫ y, ‖shellKernelGradient ψ y‖)).mono'
    (hJ.aestronglyMeasurable.inner hm.aestronglyMeasurable)
  refine Eventually.of_forall fun ω => (norm_inner_le_norm _ _).trans ?_
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (norm_neg _).le.trans (norm_shellKernelAverage_le hiK hB ω)

private theorem integral_inner_cond (r : ℤ)
    {J W W' : ShellSequence d → HilbertVec d}
    (hJ : Integrable J P.toMeasure) (hW : Integrable W P.toMeasure)
    (hW' : @AEStronglyMeasurable _ _ _ (old d r) _ W' P.toMeasure)
    (he : W' =ᵐ[P.toMeasure] P.toMeasure[W | old d r])
    (hi : Integrable (fun ω => ⟪P.toMeasure[J | old d r] ω, W ω⟫_ℝ) P.toMeasure)
    (hi' : Integrable (fun ω => ⟪J ω, W' ω⟫_ℝ) P.toMeasure) :
    (∫ ω, ⟪P.toMeasure[J | old d r] ω, W ω⟫_ℝ ∂P.toMeasure) =
      ∫ ω, ⟪J ω, W' ω⟫_ℝ ∂P.toMeasure := by
  let : IsFiniteMeasure (P.toMeasure.trim (old_le (d := d) r)) := isFiniteMeasure_trim (old_le r)
  calc
    _ = ∫ ω, ⟪P.toMeasure[J | old d r] ω, W' ω⟫_ℝ ∂P.toMeasure := by
      rw [← integral_condExp (old_le (d := d) r) (f := fun ω => ⟪P.toMeasure[J | old d r] ω, W ω⟫_ℝ)]
      exact integral_congr_ae ((condExp_bilin_of_aestronglyMeasurable_left (innerSL ℝ)
        stronglyMeasurable_condExp.aestronglyMeasurable hi hW).trans
        (he.symm.mono fun ω h => congrArg (inner ℝ (P.toMeasure[J | old d r] ω)) h))
    _ = _ := by
      rw [← integral_condExp (old_le (d := d) r) (f := fun ω => ⟪J ω, W' ω⟫_ℝ)]
      exact integral_congr_ae (condExp_bilin_of_aestronglyMeasurable_right (innerSL ℝ) hW' hi' hJ).symm

/-- Conditioning a stationary correction on the lower shells produces a
stationary correction with the same slope and a lower-shell measurable representative. -/
theorem conditional_stationary (hP : ShellLaw d γ cstar P) (r : ℤ)
    {κ : ShellSequence d → Vec d → Mat d} {ν : ℝ} {e : Vec d} {F : ShellGradientL2 P}
    (hκ : Blocks.IsStationarySkewField P κ ρ)
    (hκm : @Measurable _ _ (Shell.lowerSigma r Set.univ) _ (fun ω => κ ω 0))
    (hF : IsShellStationaryGradient P (fun ω => ν • (1 : Mat d) + κ ω 0) e F) :
    ∃ H : ShellGradientL2 P, ⇑H =ᵐ[P.toMeasure] P.toMeasure[⇑F | Shell.lowerSigma r Set.univ] ∧
      IsShellStationaryGradient P (fun ω => ν • (1 : Mat d) + κ ω 0) e H ∧
      @AEStronglyMeasurable _ _ _ (Shell.lowerSigma r Set.univ) _ (⇑H) P.toMeasure := by
  let H : ShellGradientL2 P := condExpL2 (HilbertVec d) ℝ (old_le r) F
  have hH := coe_condExpL2 r F
  refine ⟨H, hH, ⟨shellPotentialSpace_mono (old_le r) (condExpL2_mem_potential hP r hF.1), ?_⟩,
    stronglyMeasurable_condExp.aestronglyMeasurable.congr hH.symm⟩
  intro g hg ⟨B, hB⟩ ψ hψ hc
  obtain ⟨g', hg', hB', hW'⟩ := projected_generator hP r hg hB
  have hψ₁ : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
  have hg'a := hg'.mono (old_le r) le_rfl
  let G (U : ShellGradientL2 P) (ω : ShellSequence d) := HilbertVec.ofVec e + U ω
  let J (U : ShellGradientL2 P) := shellSkewFlux ν κ (G U)
  have hJ (U : ShellGradientL2 P) := BlockExpansion.Stationary.flux_integrable hκ ν e U
  have hG : Integrable (G F) P.toMeasure :=
    (integrable_const _).add ((Lp.memLp F).integrable (by norm_num))
  let A (ω : ShellSequence d) := ν • ContinuousLinearMap.id ℝ (HilbertVec d) + shellSkewOperator κ ω
  have hA : @StronglyMeasurable _ _ _ (old d r) A :=
    stronglyMeasurable_const.add
      (stronglyMeasurable_shellSkewOperator_of_measurable_at_origin
        (m := ⟨old d r, old_le r⟩) hκm)
  have hJG (U : ShellGradientL2 P) (ω : ShellSequence d) : A ω (G U ω) = J U ω := rfl
  let : IsFiniteMeasure (P.toMeasure.trim (old_le (d := d) r)) := isFiniteMeasure_trim (old_le r)
  have hcondG : P.toMeasure[G F | old d r] =ᵐ[P.toMeasure] G H := by
    refine (condExp_add (integrable_const _) ((Lp.memLp F).integrable (by norm_num)) _).trans ?_
    rw [condExp_const (old_le r)]
    exact hH.symm.mono fun ω h => congrArg (HilbertVec.ofVec e + ·) h
  have hcondJ : P.toMeasure[J F | old d r] =ᵐ[P.toMeasure] J H := by
    have hi : Integrable (fun ω => A ω (G F ω)) P.toMeasure := hJ F
    exact (condExp_bilin_of_aestronglyMeasurable_left
      (ContinuousLinearMap.id ℝ (HilbertVec d →L[ℝ] HilbertVec d)) hA.aestronglyMeasurable hi hG).trans
        (hcondG.mono fun ω h => (congrArg (A ω) h).trans (hJG H ω))
  have hpair (U : ShellGradientL2 P) (b : ShellSequence d → ℝ) (ω : ShellSequence d) :
      ⟪J U ω, shellSmoothedGradient b ψ ω⟫_ℝ =
      vecDot (matVecMul ((ν • (1 : Mat d)) + κ ω 0) (e + (U ω).toVec))
        (shellSmoothedGradient b ψ ω).toVec := by
    rw [HilbertVec.inner_def, shellSkewFlux_toVec]
    rfl
  calc
    _ = ∫ ω, ⟪P.toMeasure[J F | old d r] ω, shellSmoothedGradient g ψ ω⟫_ℝ ∂P.toMeasure := by
      exact integral_congr_ae (hcondJ.symm.mono fun ω h =>
        (hpair H g ω).symm.trans (congrArg (fun z => inner ℝ z (shellSmoothedGradient g ψ ω)) h))
    _ = ∫ ω, ⟪J F ω, shellSmoothedGradient g' ψ ω⟫_ℝ ∂P.toMeasure :=
      integral_inner_cond r (hJ F) ((memLp_shellSmoothedGradient (P := P) hg hB hψ₁ hc).integrable
        (by norm_num)) (stronglyMeasurable_condExp.aestronglyMeasurable.congr (hW' ψ hψ₁ hc).symm)
        (hW' ψ hψ₁ hc) (integrable_inner_test integrable_condExp hg hB hψ₁ hc)
        (integrable_inner_test (hJ F) hg'a hB' hψ₁ hc)
    _ = 0 := by
      simp only [hpair]
      exact hF.2 g' hg'a ⟨B, hB'⟩ ψ hψ hc

end SpontaneousStochasticity.Deductions.Flux
