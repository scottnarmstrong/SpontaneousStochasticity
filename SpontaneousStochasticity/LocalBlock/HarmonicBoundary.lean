module

public import Algsuperdiff.Section4.Support.Dirichlet
public import Homogenization.Geometry.ConvexDomain
import Algsuperdiff.Section4.Provider.ExcessDecay.BoundaryLaneMaxPrinciple
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.Decay.MaximumPrinciple
import Homogenization.HighContrast.Coupled.Stampacchia.LevelEnergy
import Homogenization.Sobolev.Truncation.MatchedTrace

/-! # Maximum principle for the same-trace harmonic replacement -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open DivergenceFormProcess.Decay

private theorem localBlock_harmonicBoundary_upper {d : ℕ} {U : Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U) (v w : H1Function U) (M : ℝ)
    (hmatch : ∃ η : H10Function U,
      η.toH1Function.toFun =ᵐ[volumeMeasureOn U] fun x => v.toFun x - w.toFun x)
    (hw : ∀ᵐ x ∂volumeMeasureOn U, w.toFun x ≤ M) :
    HasBoundaryUpperBoundOn U v M := by
  obtain ⟨η, hη⟩ := hmatch
  have he : (v - w).toFun =ᵐ[volume.restrict U] η.toH1Function.toFun := by
    rw [H1Function.sub_toFun]
    exact hη.symm
  have htrace := memH10_of_ae_eq_h10 hU (v - w) η he
  rw [H1Function.sub_toFun] at htrace
  obtain ⟨q, hq⟩ := memH10_max_sub_matched hU v w htrace M
  obtain ⟨p, hp, _⟩ := exists_h1_max_sub_const hU v M
  have hpq : p.toFun =ᵐ[volume.restrict U] q.toH1Function.toFun := by
    filter_upwards [hw] with x hx
    simp only [hp, hq, max_eq_right (sub_nonpos.mpr hx), sub_zero]
  have hpos := memH10_of_ae_eq_h10 hU p q hpq
  rw [hp] at hpos
  exact ⟨positivePartTest hpos, positivePartTest_toFun hpos, positivePartTest_grad_ae hU hpos⟩

/-- A harmonic replacement with the trace of a bounded H¹ function
inherits its essential bound. This is a maximum principle. -/
theorem localBlock_ae_abs_le_harmonicReplacement {d : ℕ} [NeZero d] {U : Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U) (v w : H1Function U) (M : ℝ)
    (hv : IsWeaklyHarmonicOn U v)
    (hmatch : ∃ η : H10Function U,
      η.toH1Function.toFun =ᵐ[volumeMeasureOn U] fun x => v.toFun x - w.toFun x)
    (hw : ∀ᵐ x ∂volumeMeasureOn U, |w.toFun x| ≤ M) :
    ∀ᵐ x ∂volumeMeasureOn U, |v.toFun x| ≤ M := by
  have hu := localBlock_harmonicBoundary_upper hU v w M hmatch
    (hw.mono fun _ hx => (abs_le.mp hx).2)
  have hmatchNeg : ∃ η : H10Function U,
      η.toH1Function.toFun =ᵐ[volumeMeasureOn U] fun x => (-v).toFun x - (-w).toFun x := by
    obtain ⟨η, hη⟩ := hmatch
    refine ⟨-η, ?_⟩
    filter_upwards [hη] with x hx
    change (-η.toH1Function).toFun x = _
    simp only [H1Function.neg_toFun]
    rw [hx]
    ring
  have hl := localBlock_harmonicBoundary_upper hU (-v) (-w) M hmatchNeg
    (hw.mono fun x hx => by
      rw [H1Function.neg_toFun]
      exact neg_le.mp (abs_le.mp hx).1)
  exact ae_abs_le_of_isWeaklyHarmonicOn hU hv hu hl

end SpontaneousStochasticity.LocalBlock
