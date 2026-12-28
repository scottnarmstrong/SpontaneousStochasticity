module

public import SpontaneousStochasticity.Defect.Concentration
import Homogenization.Book.Ch04.Theorems.ConcentrationAEMeasurable

/-! # Upper tails for averages of bounded or stretched-exponential tile observables -/

public section

namespace SpontaneousStochasticity.Defect

open Homogenization Homogenization.IndependentSums MeasureTheory ProbabilityTheory
open Algsuperdiff.Probability

/-- An upper-tail bound at every nonnegative threshold from the absolute tail gauge. -/
theorem finiteCutoff_tail_of_gammaSigma {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {a σ u : ℝ} (ha : 0 < a)
    (hσ : 0 < σ) (hu : 0 ≤ u) (h : IsBigO μ (gammaSigma σ) X a) :
    μ.real {ω | u < X ω} ≤ Real.exp 1 * Real.exp (-(u / a) ^ σ) := by
  by_cases ht : 1 ≤ u / a
  · have hb := (isBigO_gammaSigma_iff.mp h) ht
    rw [mul_div_cancel₀ _ ha.ne'] at hb
    exact (measureReal_mono (show {ω | u < X ω} ⊆ absTailEvent X u from
      fun ω hw => by
        change u < |X ω|
        exact lt_of_lt_of_le hw (le_abs_self _))).trans
      (hb.trans (le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_exp (by norm_num))))
  · refine measureReal_le_one.trans ?_
    rw [← Real.exp_add]
    conv_lhs => rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    have hu' := Real.rpow_le_one (div_nonneg hu ha.le) (le_of_not_ge ht) hσ.le
    linarith only [hu']

/-- The probability of exceeding the average of the means by (u) has
the ABK Appendix A rate with scale (K/sqrt{#T}). It suffices that each
summand has a local representative. -/
theorem finiteCutoff_colored_average_tail {d : ℕ} {σ K : ℝ} (hσ : 0 < σ) (hσ₂ : σ ≤ 2)
    (hK : 0 < K) :
    ∃ B : ℝ, 0 < B ∧ ∀ {P : ProbabilityMeasure (ShellSequence d)}
      {κ : ShellSequence d → Vec d → Mat d} {r t : ℤ}
      (_hκ : Blocks.IsStationarySkewField P κ (Real.sqrt (d : ℝ) * (3 : ℝ) ^ r)) (_hrt : r ≤ t)
      (T : Finset (TriadicCube d)) (_hT : ∀ R ∈ T, R.scale = t), T.Nonempty →
      ∀ (X : TriadicCube d → ShellSequence d → ℝ),
        (∀ R ∈ T, ∃ Y : ShellSequence d → ℝ,
          @Measurable _ _ (Blocks.skewRestrictionSigma κ (cubeSet R)) _ Y ∧
            X R =ᵐ[P.toMeasure] Y) →
        (∀ R ∈ T, IsBigO P.toMeasure (gammaSigma σ) (X R) K) →
        ∀ {m u : ℝ}, 0 ≤ u → (∀ R ∈ T, ∫ ω, X R ω ∂P.toMeasure ≤ m) →
          P.toMeasure.real {ω | m + u < (T.card : ℝ)⁻¹ * ∑ R ∈ T, X R ω} ≤
            Real.exp 1 * Real.exp (-(u * Real.sqrt (T.card : ℝ) / B) ^ σ) := by
  let B := Homogenization.Book.Ch04.gammaTriangleConst σ *
    Homogenization.Book.Ch04.gammaSigmaIndependentSumConst σ *
    Real.sqrt (((Nat.ceil (Real.sqrt (d : ℝ)) : ℝ) + 1) ^ d) * (cesaroCenterConst σ * K)
  have hB : 0 < B := by
    have hg : 0 < Homogenization.Book.Ch04.gammaTriangleConst σ := gammaTriangleConst_pos
    have hi := gammaSigmaIndependentSumConst_pos hσ
    dsimp only [B]
    exact mul_pos (mul_pos (mul_pos hg hi) (Real.sqrt_pos.mpr (by positivity)))
      (mul_pos (cesaroCenterConst_pos hσ) hK)
  refine ⟨B, hB, ?_⟩
  intro P κ r t hκ hrt T hT hne X hlocal htail m u hu hm
  classical
  have hex (R : TriadicCube d) :
      ∃ Y : ShellSequence d → ℝ,
        @Measurable _ _ (Blocks.skewRestrictionSigma κ (cubeSet R)) _ Y ∧
          (R ∈ T → X R =ᵐ[P.toMeasure] Y) := by
    by_cases hR : R ∈ T
    · obtain ⟨Y, hY, he⟩ := hlocal R hR
      exact ⟨Y, hY, fun _ => he⟩
    · exact ⟨fun _ => 0, measurable_const, fun h => (hR h).elim⟩
  choose Y hY hXY using hex
  have hYr (R : TriadicCube d) (hR : R ∈ T) : IsBigO P.toMeasure (gammaSigma σ) (Y R) K :=
    (Homogenization.Book.Ch04.isBigO_congr_ae (hXY R hR)).mp (htail R hR)
  have hG := finiteCutoff_colored_average_concentration hκ hrt T hT Y (fun R _ => hY R)
    hσ hσ₂ hK hYr
  let N := (T.card : ℝ)
  let W (ω : ShellSequence d) := N⁻¹ * ∑ R ∈ T, (Y R ω - ∫ w, Y R w ∂P.toMeasure)
  have hN : 0 < N := by dsimp only [N]; exact_mod_cast hne.card_pos
  have hroot : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
  have hA : 0 < B / Real.sqrt N := div_pos hB hroot
  have hBscale :
      Homogenization.Book.Ch04.gammaTriangleConst σ *
        Homogenization.Book.Ch04.gammaSigmaIndependentSumConst σ *
        (Real.sqrt (((Nat.ceil (Real.sqrt (d : ℝ)) : ℝ) + 1) ^ d) * (Real.sqrt N / N)) *
        (cesaroCenterConst σ * K) = B / Real.sqrt N := by
    have hratio : Real.sqrt N / N = (Real.sqrt N)⁻¹ := by
      apply (div_eq_iff hN.ne').2
      calc
        Real.sqrt N = (Real.sqrt N)⁻¹ * (Real.sqrt N) ^ 2 := by field_simp
        _ = _ := by rw [Real.sq_sqrt hN.le]
    rw [hratio, div_eq_mul_inv]
    dsimp only [B]
    ring
  change IsBigO _ _ W _ at hG
  rw [hBscale] at hG
  have hprob := finiteCutoff_tail_of_gammaSigma hA hσ hu hG
  rw [div_div_eq_mul_div] at hprob
  refine le_trans ?_ hprob
  have hsum : (fun ω => ∑ R ∈ T, X R ω) =ᵐ[P.toMeasure] fun ω => ∑ R ∈ T, Y R ω := by
    filter_upwards [ae_all_iff.2 (fun R : T => hXY R.1 R.2)] with ω hω
    exact Finset.sum_congr rfl fun R hR => hω ⟨R, hR⟩
  have hevents : {ω | m + u < N⁻¹ * ∑ R ∈ T, X R ω} =ᵐ[P.toMeasure]
      {ω | m + u < N⁻¹ * ∑ R ∈ T, Y R ω} :=
    hsum.mono fun ω hω => by simp only [Set.mem_ofPred_eq, hω]
  refine (le_of_eq (measureReal_congr hevents)).trans (measureReal_mono ?_)
  intro ω hω
  have hYm (R : TriadicCube d) (hR : R ∈ T) : ∫ w, Y R w ∂P.toMeasure ≤ m :=
    (le_of_eq (integral_congr_ae (hXY R hR)).symm).trans (hm R hR)
  have hmean : N⁻¹ * (∑ R ∈ T, ∫ w, Y R w ∂P.toMeasure) ≤ m := by
    calc
      _ ≤ N⁻¹ * ∑ _R ∈ T, m :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hYm) (inv_nonneg.mpr hN.le)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hN.ne', one_mul]
  change m + u < N⁻¹ * ∑ R ∈ T, Y R ω at hω
  change u < W ω
  rw [show W ω = N⁻¹ * ∑ R ∈ T, (Y R ω - ∫ w, Y R w ∂P.toMeasure) from rfl,
    Finset.sum_sub_distrib, mul_sub]
  linarith only [hω, hmean]

end SpontaneousStochasticity.Defect
