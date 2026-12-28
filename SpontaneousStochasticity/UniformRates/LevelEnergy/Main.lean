module

public import SpontaneousStochasticity.UniformRates.Interfaces.Continuity
import SpontaneousStochasticity.UniformRates.LevelEnergy.Extension
import SpontaneousStochasticity.UniformRates.LevelEnergy.Local

/-! # Local level energy for the boundary estimate in Lemma 3.6 -/

public section

namespace SpontaneousStochasticity.UniformRates

open Homogenization MeasureTheory Resolvent Set LevelEnergy
open DivergenceFormProcess.Form ZeroTraceSobolev
open scoped Matrix.Norms.Elementwise

/-- For Lemma 3.6, the zero extension satisfies the local level energy
estimate for both signs. The constant depends only on dimension and the
bound on the normalized skew field. Interior levels are unrestricted. -/
theorem levelEnergy : levelEnergyStmt := by
  intro d hd B hB
  have : NeZero d := ⟨by omega⟩
  obtain ⟨K, hK, hbound⟩ := exists_growth d B hB
  refine ⟨energyConstant K, energyConstant_pos K, ?_⟩
  intro z L _ Q k hk hs G A hA hG u hu x R _ W
  have hQ : IsOpenBoundedConvexDomain Q := killed_openCube_domain z L
  have hm := hQ.isOpen.measurableSet
  obtain ⟨p, rfl⟩ := killed_exists_h10_lift hQ u
  obtain ⟨F, hF⟩ := exists_flux hu hk
    (hs.mono fun y hy => ⟨hy.1, hbound (k y) hy.2⟩) hG
  let f : Vec d → ℝ := fun y => toL2 (ofH10Function p) y
  have hf : f =ᵐ[volume.restrict Q] p.toH1Function.toFun := p.toH1Function.coeFn_toScalarL2
  obtain ⟨v, hv, hgrad⟩ := exists_extension hm (killed_openCube_domain x R).isOpen p hf
  have hvmeas : Measurable v.toFun := by
    rw [hv]
    exact (Lp.stronglyMeasurable (toL2 (ofH10Function p))).measurable.indicator hm
  refine ⟨v, hvmeas, Filter.EventuallyEq.of_eq hv, ?_⟩
  let g (y : Vec d) := vecNormSq (v.grad y)
  have hg (y : Vec d) : 0 ≤ g y := vecNormSq_nonneg _
  have hz (y : Vec d) (hy : y ∉ Q) : g y = 0 := by
    simp only [g, hgrad, indicator_of_notMem hy, vecNormSq, vecDot_zero_left]
  have hrep : ∀ᵐ y ∂volume.restrict Q, v.toFun y = p.toH1Function.toFun y ∧
      g y = vecNormSq (p.toH1Function.grad y) := by
    filter_upwards [ae_restrict_mem hm, hf] with y hy hey
    simp only [g, hv, hgrad, indicator_of_mem hy, hey, and_self]
  intro b t ht w E r hr hrR
  cases b
  · exact upper_energy hQ hF hK hA x R hvmeas v.memL2 hg hz hrep ht hr hrR
  · refine upper_energy hQ hF.neg hK hA x R (w := fun y => -v.toFun y)
      hvmeas.neg v.memL2.neg hg hz ?_ ht hr hrR
    filter_upwards [hrep] with y hy
    change -v.toFun y = (-p.toH1Function).toFun y ∧
      g y = vecNormSq ((-p.toH1Function).grad y)
    simp only [H1Function.neg_toFun, H1Function.neg_grad, hy.1, hy.2, vecNormSq,
      vecDot_neg_left, vecDot_neg_right, neg_neg, and_self]

end SpontaneousStochasticity.UniformRates
