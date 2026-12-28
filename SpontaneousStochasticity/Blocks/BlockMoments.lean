module

public import SpontaneousStochasticity.Blocks.FieldClass
public import SpontaneousStochasticity.Blocks.Fields
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import SpontaneousStochasticity.Blocks.DerivativeMoments
import SpontaneousStochasticity.Blocks.ValueMoments

/-! # The common moment bound for a finite block -/

public section

namespace SpontaneousStochasticity.Blocks

open Homogenization MeasureTheory

/-- Both normalized block moments use one constant depending only on the
dimension and the disorder normalization. The observation scales for
the derivative and the value are allowed to differ. -/
theorem normalized_upperBlock_moments (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ gamma0 C : ℝ, 0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧ 0 < C ∧
      ∀ (gamma : ℝ), 0 < gamma → gamma ≤ gamma0 →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
          (nu : {v : ℝ // 0 < v}) (m : ℤ) (p : ℝ), 1 ≤ p →
          ∀ (a b ell ell' : ℤ), 0 ≤ a → a < b → (b : ℝ) ≤ gamma⁻¹ →
            ell ≤ m + a + 1 → ell' ≤ m + 3 → ∀ (z z' : Vec d),
            eLpNorm (fun j => blockDerivativeSize ell z (normalizedUpperBlock P hP nu m b a j))
                (ENNReal.ofReal p) P.toMeasure ≤
              ENNReal.ofReal (C * Real.sqrt (p * gamma) * (3 : ℝ) ^ (ell - m - a)) ∧
            eLpNorm (fun j => skewSupNorm (openCube z' ((3 : ℝ) ^ ell'))
              (normalizedUpperBlock P hP nu m b a j)) (ENNReal.ofReal p) P.toMeasure ≤
                ENNReal.ofReal (C * Real.sqrt (p * gamma * ((b : ℝ) - (a : ℝ)))) := by
  obtain ⟨gD, CD, hgD, hgD32, hCD, hD⟩ :=
    normalized_upperBlock_derivative_moment d cstar hcstar
  obtain ⟨gV, CV, hgV, _, _, hV⟩ := normalized_upperBlock_value_moment d cstar hcstar
  refine ⟨min gD gV, max CD CV, lt_min hgD hgV, (min_le_left _ _).trans hgD32,
    hCD.trans_le (le_max_left _ _), ?_⟩
  intro gamma hg hsmall P hP nu m p hp a b ell ell' ha hab hb hell hell' z z'
  refine ⟨(hD gamma hg (hsmall.trans (min_le_left _ _)) P hP nu m a b ell
    ha hab hb hell z p hp).trans (ENNReal.ofReal_le_ofReal ?_),
    (hV gamma hg (hsmall.trans (min_le_right _ _)) P hP nu m a b ell'
    ha hab hb hell' z' p hp).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)) (by positivity)
  · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)

end SpontaneousStochasticity.Blocks
