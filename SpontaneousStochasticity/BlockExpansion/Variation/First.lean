module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Expansion
public import SpontaneousStochasticity.BlockExpansion.Interfaces.Estimates
import SpontaneousStochasticity.BlockExpansion.Variation.Linearization

/-! # The first variation in Proposition 5.1 -/

public section

namespace SpontaneousStochasticity.BlockExpansion

open MeasureTheory Variation

/-- Proposition 5.1, Step 2. The signed projected increment is centered,
has the stated variance and approximates the mollified difference to order
square root of the disorder in the twelfth moment norm. -/
theorem firstVariation (hp : projectedDifferenceStmt) (hr : stationaryRieszStmt)
    (hs : shellMomentsStmt) (hl : localEstimatesStmt) (hb : belowCutoffStmt)
    (hu : mollifiedGradientStmt) (hk : smoothSkewStmt) : firstVariationStmt := by
  intro d cstar hc hd
  let : NeZero d := ⟨by omega⟩
  intro R hR ζ hζ
  obtain ⟨W,L,B,U,S,δ,hW,hL,hB,hU,hS,hδ,hd₁,hd₂,ha⟩ :=
    common_data hp hs hl hb hu d cstar hc hd R hR ζ hζ
  obtain ⟨K,hK,hm⟩ := commutator_le hk hd hζ
  obtain ⟨T,hT,ht⟩ := (hr d hd).2 64 (by norm_num)
  obtain ⟨V,hV,hv⟩ := (hr d hd).2 24 (by norm_num)
  obtain ⟨J,hJ,hj⟩ := (hr d hd).2 12 (by norm_num)
  let C := max (T * shellCost S)
    (max (V * (shiftCost d * shellCost S)) (J * errorCost d W L B U S K))
  have hC : 0 < C := lt_of_lt_of_le (mul_pos hT (by unfold shellCost; positivity))
    (le_max_left _ _)
  refine ⟨C,δ,hC,hδ,hd₁,hd₂,?_⟩
  intro γ hg hγ P hP b
  obtain ⟨hβ, h⟩ := ha γ hg hγ P hP b
  refine ⟨q_meas b hr hd, q_mean b, q_variance b, ?_, ?_, ?_⟩
  · exact le_trans (q_bound h hT.le ht) (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)))
  · intro x
    have hi := input_bound h hζ hW hL hU hS hK (hm b _ hβ h.beta)
    have he := error_moment h hJ.le hj hi x
    rw [← mul_assoc] at he
    exact le_trans he (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (Real.sqrt_nonneg _)))
  · intro x hx
    exact le_trans (q_difference h hV.le hv hx) (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
        (Real.sqrt_nonneg _)))

end SpontaneousStochasticity.BlockExpansion
