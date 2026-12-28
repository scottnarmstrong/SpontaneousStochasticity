module

public import SpontaneousStochasticity.BlockExpansion.Variation.First
import SpontaneousStochasticity.BlockExpansion.Variation.Remainder

/-! # The expansion with a frozen first-order slope -/

public section

namespace SpontaneousStochasticity.BlockExpansion

open MeasureTheory Variation

/-- Proposition 5.1, Step 3. Subtract the old harmonic combination with
coefficients given by the projected slope at the origin. The remainder
solves the same loaded equation and its local size is of order square root
of the disorder in the eighth moment norm. -/
theorem remainder (hp : projectedDifferenceStmt) (hr : stationaryRieszStmt)
    (hs : shellMomentsStmt) (hl : localEstimatesStmt) (hb : belowCutoffStmt)
    (hu : mollifiedGradientStmt) (hk : smoothSkewStmt) : remainderStmt := by
  intro d cstar hc hd
  let : NeZero d := ⟨by omega⟩
  intro R hR ζ hζ
  obtain ⟨W,L,B,U,S,δ,hW,hL,hB,hU,_,hδ,hd₁,hd₂,ha⟩ :=
    common_data hp hs hl hb hu d cstar hc hd R hR ζ hζ
  obtain ⟨T,ε,hT,hε,_,_,ht⟩ :=
    firstVariation hp hr hs hl hb hu hk d cstar hc hd R hR ζ hζ
  have hr' : 0 ≤ R := by
    obtain ⟨_,_,_,_,_,h,_⟩ := hR
    exact zero_le_one.trans h
  have hC : 0 < remainderCost d W L B U T := by
    unfold remainderCost smoothCost defectCost energyCost
    positivity
  refine ⟨_, min δ ε, hC, lt_min hδ hε, (min_le_left _ _).trans hd₁,
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (min_le_left _ _)) hr').trans hd₂, ?_⟩
  intro γ hg hγ P hP b
  obtain ⟨_, h⟩ := ha γ hg (hγ.trans (min_le_left _ _)) P hP b
  obtain ⟨_,_,_,hq,he,hx⟩ := ht γ hg (hγ.trans (min_le_right _ _)) P hP b
  have hq' := (enormBound (by positivity) hq).raise
    (mul_le_of_le_one_right hT.le (width_le b hg h.small))
  have hb' : LinearBounds b ζ T := ⟨hq', he, hx⟩
  exact ⟨remainder_solves b h.equation, remainder_bound h hb' hζ hT hU hL⟩

end SpontaneousStochasticity.BlockExpansion
