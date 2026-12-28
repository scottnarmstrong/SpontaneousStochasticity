module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Expansion
import SpontaneousStochasticity.BlockExpansion.Smoothed.Top
import SpontaneousStochasticity.BlockExpansion.Smoothed.Smooth
import SpontaneousStochasticity.BlockExpansion.Smoothed.Moments
import SpontaneousStochasticity.Energy.AverageRealization
import SpontaneousStochasticity.Energy.StationaryMoment
import SpontaneousStochasticity.Energy.CubeComparison
import SpontaneousStochasticity.Grad.StationaryExistence
import SpontaneousStochasticity.Fixed.EnergyTiling
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Blocks.ValueMoments
import SpontaneousStochasticity.Grad.SkewFieldFlux
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepSchauderInteriorGrad
import SpontaneousStochasticity.Energy.StationaryAverage
import SpontaneousStochasticity.Compare.Equation
import SpontaneousStochasticity.Grad.StationarySmoothing
import SpontaneousStochasticity.Blocksetup.BlockHarmonic

/-! # Projection of the averaged stationary equation -/

public section

namespace SpontaneousStochasticity.BlockExpansion.Smoothed

open MeasureTheory Homogenization Grad Interfaces.Common
open scoped ENNReal

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

open Energy Compare Radial Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section4.Support
open scoped InnerProductSpace Matrix.Norms.Elementwise

theorem harmonic (stat : stationaryGradientsStmt) (hP : ShellLaw d γ cstar P)
    (ν : Set.Ioi (0 : ℝ)) (r : ℤ) (adj : Bool) (e : Vec d) :
    ∀ᵐ ω ∂P.toMeasure, ∀ j : ℤ,
      ∃ u : H1Function (cube (0 : Vec d) j),
        u.grad =ᵐ[volume.restrict (cube 0 j)] gradient hP ν r adj e ω ∧
        IsDivFormWeakSolutionOn (coeff ν r adj ω) (cube 0 j) u 0 := by
  have hF := ((stat d γ cstar P hP r ν adj).2 e).1
  filter_upwards [Blocksetup.blocksetup_ae_harmonic_potential hP (signed_field hP r adj)
    ν e _ hF] with ω ho
  intro j
  obtain ⟨⟨u, hu⟩, hw⟩ := ho 0 j
  exact ⟨u, hu, hw u hu⟩

theorem coeff_cont (hP : ShellLaw d γ cstar P) (ν : Set.Ioi (0 : ℝ)) (r : ℤ) (adj : Bool)
    (ω : ShellSequence d) : Continuous (coeff ν r adj ω) :=
  (continuous_const (y := ν.1 • (1 : Mat d))).add ((signed_field hP r adj).2.1 ω)

private theorem constant_zero (hP : ShellLaw d γ cstar P) (e : HilbertVec d) :
    comparisonProjection P (Lp.const (p := 2) P.toMeasure e) = 0 := by
  let V := (shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩).toSubmodule
  let E := Lp.const (p := 2) P.toMeasure e
  change E ∈ V.starProjection.toLinearMap.ker
  rw [Submodule.ker_starProjection]
  refine (V.mem_orthogonal' E).mpr fun W hW => ?_
  rw [L2.inner_def]
  have he : (⇑E : ShellSequence d → HilbertVec d) =ᵐ[P.toMeasure] fun _ => e :=
    Lp.coeFn_const _ _ _
  rw [integral_congr_ae (he.mono fun ω hω => congrArg (fun x => inner ℝ x (W ω)) hω)]
  rw [integral_inner ((Lp.memLp W).integrable (by norm_num)),
    integral_eq_zero_of_mem_shellPotentialSpace hP hW, inner_zero_right]

private theorem residual (hP : ShellLaw d γ cstar P) (e : HilbertVec d)
    (G J : ShellGradientL2 P) (hG : comparisonProjection P G = G)
    (hJ : comparisonProjection P J = 0) (s : ℝ) :
    let E := Lp.const (p := 2) P.toMeasure e
    NegProjection P (fun ω => (E + G) ω - e)
      (fun ω => s⁻¹ • J ω - (E + G) ω) := by
  intro E
  refine ⟨s⁻¹ • J - (E + G), ?_, ?_⟩
  · filter_upwards [Lp.coeFn_sub (s⁻¹ • J) (E + G), Lp.coeFn_smul s⁻¹ J] with ω h₁ h₂
    rw [h₁, Pi.sub_apply, h₂]
    rfl
  · rw [map_sub, map_smul, map_add, hJ, hG, constant_zero hP, smul_zero, zero_add,
      zero_sub, neg_neg]
    filter_upwards [Lp.coeFn_add E G, Lp.coeFn_const 2 P.toMeasure e] with ω h₁ h₂
    rw [h₁, Pi.add_apply, show E ω = e from h₂, add_sub_cancel_left]

theorem replace_projection {X Y X' Y' : ShellSequence d → HilbertVec d}
    (h : NegProjection P X Y) (hx : X =ᵐ[P.toMeasure] X') (hy : Y =ᵐ[P.toMeasure] Y') :
    NegProjection P X' Y' := by
  obtain ⟨F, hF, hX⟩ := h
  exact ⟨F, hF.trans hy, hx.symm.trans hX⟩

theorem subtract_projection {X Y X' Y' : ShellSequence d → HilbertVec d}
    (h : NegProjection P X Y) (h' : NegProjection P X' Y') :
    NegProjection P (X - X') (Y - Y') := by
  obtain ⟨F,hF,hX⟩ := h
  obtain ⟨G,hG,hY⟩ := h'
  refine ⟨F - G, (Lp.coeFn_sub F G).trans (hF.sub hG), ?_⟩
  rw [map_sub, neg_sub']
  exact (hX.sub hY).trans (Lp.coeFn_sub _ _).symm

theorem project_bound {X Y : ShellSequence d → HilbertVec d} {C B : ℝ}
    (h : NegProjection P X Y) (hY : Moment P 24 B Y) (hC : 0 ≤ C)
    (hQ : ∀ F : ShellGradientL2 P, MemLp (⇑F) 24 P.toMeasure →
      eLpNorm (⇑(comparisonProjection P F)) 24 P.toMeasure ≤
        ENNReal.ofReal C * eLpNorm (⇑F) 24 P.toMeasure) :
    Moment P 24 (C * B) X := by
  obtain ⟨F,hF,hX⟩ := h
  have hn := mem hY
  unfold Moment at *
  rw [ENNReal.ofReal_ofNat] at hY hn ⊢
  rw [eLpNorm_congr_ae hX, eLpNorm_congr_ae (Lp.coeFn_neg _), eLpNorm_neg,
    ENNReal.ofReal_mul hC]
  exact (hQ F (hn.ae_eq hF.symm)).trans
    (mul_le_mul' le_rfl ((eLpNorm_congr_ae hF).le.trans hY))

end SpontaneousStochasticity.BlockExpansion.Smoothed
