module

public import SpontaneousStochasticity.Defect.ResidueClasses
public import Algsuperdiff.Probability.ColoredAverage
public import Algsuperdiff.Probability.CesaroWindow

/-! # Concentration for local observables above the cutoff scale -/

public section

namespace SpontaneousStochasticity.Defect

open Homogenization Homogenization.IndependentSums MeasureTheory ProbabilityTheory
open Algsuperdiff.Probability

private theorem finiteCutoff_sum_sqrt_color_card_le {d : ℕ} (T : Finset (TriadicCube d)) :
    ∑ c ∈ T.image finiteCutoffColor, Real.sqrt ((T.filter
      (fun R => finiteCutoffColor R = c)).card : ℝ) ≤
        Real.sqrt ((Nat.ceil (Real.sqrt (d : ℝ)) + 1 : ℝ) ^ d) *
          Real.sqrt (T.card : ℝ) := by
  classical
  let f (c : FiniteCutoffColor d) := ((T.filter (fun R => finiteCutoffColor R = c)).card : ℝ)
  have hf (c : FiniteCutoffColor d) : 0 ≤ f c := Nat.cast_nonneg _
  have htotal : ∑ c ∈ T.image finiteCutoffColor, f c = (T.card : ℝ) := by
    dsimp only [f]
    rw [← Nat.cast_sum]
    exact_mod_cast (Finset.card_eq_sum_card_fiberwise
      (f := finiteCutoffColor) (s := T) (t := T.image finiteCutoffColor)
      fun x hx => Finset.mem_image_of_mem _ hx).symm
  have hc : ((T.image finiteCutoffColor).card : ℝ) ≤
      ((Nat.ceil (Real.sqrt (d : ℝ)) : ℝ) + 1) ^ d := by
    have h := Finset.card_le_univ (T.image finiteCutoffColor)
    have hcard : Fintype.card (FiniteCutoffColor d) = (Nat.ceil (Real.sqrt (d : ℝ)) + 1) ^ d := by
      simp [FiniteCutoffColor]
    rw [hcard] at h
    exact_mod_cast h
  have hcs := Real.sum_sqrt_mul_sqrt_le (s := T.image finiteCutoffColor)
    (f := fun _ => (1 : ℝ)) (g := f) (fun _ => zero_le_one) hf
  simp only [Real.sqrt_one, one_mul, Finset.sum_const, nsmul_eq_mul, mul_one, htotal] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hc) (Real.sqrt_nonneg _))

/-- The order-(sigma) concentration estimate for a centered average of
same-scale tile observables. The witnesses of locality refer to the original
evaluation σ-algebras of the stationary field. -/
theorem finiteCutoff_colored_average_concentration {d : ℕ}
    {P : ProbabilityMeasure (ShellSequence d)} {κ : ShellSequence d → Vec d → Mat d} {r t : ℤ}
    (hκ : Blocks.IsStationarySkewField P κ (Real.sqrt (d : ℝ) * (3 : ℝ) ^ r)) (hrt : r ≤ t)
    (T : Finset (TriadicCube d)) (hT : ∀ R ∈ T, R.scale = t)
    (X : TriadicCube d → ShellSequence d → ℝ)
    (hX : ∀ R ∈ T, @Measurable _ _ (Blocks.skewRestrictionSigma κ (cubeSet R)) _ (X R))
    {σ K : ℝ} (hσ : 0 < σ) (hσ₂ : σ ≤ 2) (hK : 0 < K)
    (hTail : ∀ R ∈ T, IsBigO P.toMeasure (gammaSigma σ) (X R) K) :
    IsBigO P.toMeasure (gammaSigma σ)
      (fun ω => (T.card : ℝ)⁻¹ * ∑ R ∈ T, (X R ω - ∫ w, X R w ∂P.toMeasure))
      (Homogenization.Book.Ch04.gammaTriangleConst σ *
        Homogenization.Book.Ch04.gammaSigmaIndependentSumConst σ *
        (Real.sqrt (((Nat.ceil (Real.sqrt (d : ℝ)) : ℝ) + 1) ^ d) *
          (Real.sqrt (T.card : ℝ) / (T.card : ℝ))) * (cesaroCenterConst σ * K)) := by
  classical
  let Y (R : TriadicCube d) (ω : ShellSequence d) := X R ω - ∫ w, X R w ∂P.toMeasure
  have hlocal (R : TriadicCube d) (hR : R ∈ T) :
      @Measurable _ _ (Blocks.skewRestrictionSigma κ (cubeSet R)) _ (Y R) :=
    (hX R hR).sub measurable_const
  have hmeas (R : TriadicCube d) (hR : R ∈ T) : Measurable (X R) := by
    have hres : Measurable (fun (ω : ShellSequence d) (x : cubeSet R) => κ ω x.1) :=
      Measurable.of_eval (fun x => (measurable_pi_apply x.1).comp hκ.1)
    exact (hX R hR).mono hres.comap_le le_rfl
  have hY (R : TriadicCube d) (hR : R ∈ T) : Measurable (Y R) :=
    (hmeas R hR).sub measurable_const
  have hindep : ∀ c ∈ T.image finiteCutoffColor, iIndepFun
      (fun i : {R // R ∈ T.filter (fun R => finiteCutoffColor R = c)} => Y i.1) P.toMeasure := by
    intro c _
    exact finiteCutoff_color_iIndepFun hκ hrt c Subtype.val Subtype.val_injective
      (fun R => hT R (Finset.mem_filter.mp R.2).1)
      (fun R => (Finset.mem_filter.mp R.2).2)
      (fun R => Y R.1) (fun R => hlocal R (Finset.mem_filter.mp R.2).1)
  have hC : 0 < cesaroCenterConst σ * K := mul_pos (cesaroCenterConst_pos hσ) hK
  refine isBigO_gammaSigma_average_colored T finiteCutoffColor hσ hσ₂ hC hindep hY ?_ ?_
    (finiteCutoff_sum_sqrt_color_card_le T)
  · intro R hR
    exact centered_isBigO_gammaSigma_moment hσ hK (hmeas R hR).aemeasurable (hTail R hR)
  · intro R hR
    have hi := integrable_of_isBigO_gammaSigma hσ hK (hmeas R hR).aemeasurable (hTail R hR)
    simp only [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul,
      sub_self]

end SpontaneousStochasticity.Defect
