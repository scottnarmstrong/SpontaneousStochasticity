module

public import SpontaneousStochasticity.BlockExpansion.PairingExpansion.Viscosity
import SpontaneousStochasticity.BlockExpansion.PairingExpansion.Products
import SpontaneousStochasticity.Energy.Kernels

/-! # The pairing expansion for a block of new shells -/

public section

namespace SpontaneousStochasticity.BlockExpansion

open MeasureTheory Homogenization PairingExpansion Pairing
open scoped ENNReal

/-- Proposition 5.1, Steps 5 and 6. The quadratic gradient product contributes
the old stationary pairing times the signed variance. Both mixed products and
the quadratic error obey the same uniform bound across the block. -/
theorem expansionPairing (hstat : stationaryGradientsStmt) (hbelow : belowCutoffStmt)
    (hpair : pairingStmt) (hdiff : projectedDifferenceStmt) (hfirst : firstVariationStmt)
    (hrem : remainderStmt) (heqn : conditionalEquationStmt) (hgrad : conditionalGradientStmt) :
    expansionPairingStmt := by
  intro d c hc hd R hR
  obtain ⟨ζ, hz⟩ := Energy.exists_block_radial_kernel d
  have hz' : IsKernel ζ := hz
  obtain ⟨B,hB,test⟩ := tests d
  obtain ⟨L,δ₁,hL,h₁,hcap,_,below⟩ := hbelow d c hc hd R hR
  obtain ⟨C,δ₂,_,h₂,_,_,pair⟩ := hpair d c hc hd R hR
  obtain ⟨D,δ₃,hD,h₃,_,_,difference⟩ := hdiff d c hc hd R hR ζ hz'
  obtain ⟨_,δ₄,_,h₄,_,_,first⟩ := hfirst d c hc hd R hR ζ hz'
  obtain ⟨E,δ₅,hE,h₅,_,_,rem⟩ := hrem d c hc hd R hR ζ hz'
  obtain ⟨_,δ₆,_,h₆,_,_,eqn⟩ := heqn d c hc hd R hR ζ hz'
  obtain ⟨T,δ₇,hT,h₇,_,_,grad⟩ := hgrad d c hc hd R hR ζ hz'
  let δ := min δ₁ (min δ₂ (min δ₃ (min δ₄ (min δ₅ (min δ₆ δ₇)))))
  refine ⟨cost d B * (2*L*T + 2*D*E + E^2), δ, by unfold cost; positivity,
    by unfold δ; positivity, (min_le_left _ _).trans hcap, ?_⟩
  intro γ hg hsmall P hP ν m h hlo hup e he a
  obtain ⟨g₁,g₂,g₃,g₄,g₅,g₆,g₇⟩ : γ ≤ δ₁ ∧ γ ≤ δ₂ ∧ γ ≤ δ₃ ∧ γ ≤ δ₄ ∧
      γ ≤ δ₅ ∧ γ ≤ δ₆ ∧ γ ≤ δ₇ := by simpa only [δ, le_min_iff] using hsmall
  obtain ⟨ψ,hψ⟩ := test m
  have hscore : Score hP ν m R ψ := by
    obtain ⟨hm,_,_,hb,hp⟩ := pair γ hg g₂ P hP m ν 0
    refine ⟨hb.trans_lt ENNReal.ofReal_lt_top,
      score_norm hP ν m R (hm.mono (Shell.restrictionSigma_le_ambient _ _) le_rfl), ?_⟩
    filter_upwards [hp] with ω hw
    intro u v F G hu hv
    exact (hw.2 u v F G ψ hu hv hψ.smooth hψ.compact hψ.support).2
  have init := below γ hg g₁ P hP ν m m le_rfl
    (by rw [sub_self, Int.cast_zero]; positivity)
  have last := below γ hg g₁ P hP ν m (m+h) (by omega)
    (by rw [add_sub_cancel_left]; exact hup)
  have side (adj : Bool) : Side hP ν m h R e he adj L D E T := by
    obtain ⟨u,hu⟩ := (init adj e he).1
    obtain ⟨v,hv⟩ := (last adj e he).1
    choose axes ha using fun i : Fin d => (init adj (basisVec i) (unit_axis i)).1
    let b : Expansion hP := ⟨ν,m,h,hlo,hup,adj,e,he,u,v,axes,hu,hv,ha⟩
    obtain ⟨hw,_,_,_,hy⟩ := difference γ hg g₃ P hP b
    obtain ⟨hn,_,hq,_⟩ := first γ hg g₄ P hP b
    obtain ⟨hr,hz⟩ := rem γ hg g₅ P hP b
    obtain ⟨w,g,F,hm,hw',_⟩ := eqn γ hg g₆ P hP b
    obtain ⟨_,_,_,_,_,_,_,_,_,_,ht⟩ := grad γ hg g₇ P hP b w g F hm
    exact side_of_expansion b R L D E T ((init adj e he).2 u hu 0)
      (fun i => (init adj (basisVec i) (unit_axis i)).2 (axes i) (ha i) 0)
      hw hy hn hq hr hz hm hw' ht
  exact ⟨hscore.finite, products hstat hψ hscore hg hlo hL hD hE hT (side false) (side a)⟩

end SpontaneousStochasticity.BlockExpansion
