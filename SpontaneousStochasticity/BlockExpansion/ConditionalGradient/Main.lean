module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Expansion
public import SpontaneousStochasticity.BlockExpansion.Interfaces.Estimates
import SpontaneousStochasticity.BlockExpansion.ConditionalGradient.Projection

/-! # The gradient of the old-shell conditional expectation -/

public section

namespace SpontaneousStochasticity.BlockExpansion

open MeasureTheory Homogenization Grad ConditionalGradient
open scoped ENNReal

/-- Proposition 5.1, Step 4. Conditioning removes the new flux of the old
gradient and turns the quadratic flux into a constant. The potential projection
kills this constant, giving the improved sixth moment of the mollified gradient
and the fourth moment of the local size for every conditional representative. -/
theorem conditionalGradient
    (hEquation : conditionalEquationStmt)
    (hDifference : projectedDifferenceStmt)
    (hVariation : firstVariationStmt)
    (hGradients : stationaryGradientsStmt)
    (hRiesz : stationaryRieszStmt)
    (hShells : shellMomentsStmt)
    (hSkew : smoothSkewStmt)
    (hLocal : localEstimatesStmt) :
    conditionalGradientStmt := by
  intro d cstar hc hd R hR ζ hζ
  have : NeZero d := ⟨by omega⟩
  obtain ⟨E, e, hE, he, he', hRe, eqn⟩ := hEquation d cstar hc hd R hR ζ hζ
  obtain ⟨A, a, hA, ha, _, _, diff⟩ := hDifference d cstar hc hd R hR ζ hζ
  obtain ⟨F, f, hF, hf, _, _, first⟩ := hVariation d cstar hc hd R hR ζ hζ
  obtain ⟨D, δ, hD, hδ, _, shells⟩ := hShells d cstar hd hc
  obtain ⟨C, c, hC, hsmall, _, _, loc⟩ := hLocal d cstar hc hd R hR ζ hζ
  obtain ⟨L, hL, comm⟩ := comm_of_skew hSkew hd hζ
  obtain ⟨K, hK, riesz⟩ := (hRiesz d hd).2 6 (by norm_num)
  let N := tConst L D A F
  have hN : 0 < N := tPos hL hD hA hF
  let γ₀ := min e (min a (min f (min δ c)))
  have h₀ : 0 < γ₀ := by unfold γ₀; positivity
  have h₁ : γ₀ ≤ e := min_le_left _ _
  have hr : 0 ≤ R := by
    obtain ⟨_,_,_,_,_,h,_⟩ := hR
    exact zero_le_one.trans h
  have hβ : R * Real.sqrt γ₀ ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h₁) hr).trans hRe
  refine ⟨total d C E K N, γ₀, hN.trans_le
    ((le_max_left _ _).trans (le_max_left _ _)), h₀, h₁.trans he', hβ, ?_⟩
  intro γ hg hg₀ P hP b
  have hg' : γ ≤ 1 := (hg₀.trans (h₁.trans he')).trans (by norm_num)
  have hb : R * Real.sqrt γ ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hg₀) hr).trans hβ
  simp only [γ₀, le_min_iff] at hg₀
  obtain ⟨v,l,B,hv,hs,_,_,hy,hload⟩ := eqn γ hg hg₀.1 P hP b
  obtain ⟨hw,_,hp,_,hraw⟩ := diff γ hg hg₀.2.1 P hP b
  obtain ⟨hq,_,_,_,herr,_⟩ := first γ hg hg₀.2.2.1 P hP b
  have hnew (p : ℝ) (hp : 1 ≤ p) :=
    shells γ hg hg₀.2.2.2.1 P hP b.ν p hp b.m b.h b.m b.lower
      (full_width b hg hg') (by omega) 0
  have hlin := herr 0
  simp only [shellRealization, shift_zero] at hlin
  have ht := remainder_moment b hg hζ hL hD hA hF comm (mul_nonneg hr (Real.sqrt_nonneg _)) hb
    hw hraw hlin (hnew 16 (by norm_num)).1 (hnew 24 (by norm_num)).2 (quadratic_cond b hq).1
  obtain ⟨M,Z,_,_,hz,hm,hz',hl⟩ := loc γ hg hg₀.2.2.2.2 P hP b.m b.ν 0
  dsimp only
  intro w g G hwg
  exact fixed b hGradients hRiesz hd hg hg' (hb.trans (by norm_num)) hζ hC hE hK hN
    (fun X hX => (riesz γ cstar P hP X hX).2) hp hq ht hwg
    (local_data b hwg hv hs hy hload hz hm (hz' 24 (by norm_num)) hl)

end SpontaneousStochasticity.BlockExpansion
