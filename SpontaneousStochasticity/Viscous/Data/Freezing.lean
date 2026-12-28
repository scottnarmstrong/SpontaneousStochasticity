module

public import SpontaneousStochasticity.Viscous.Data.Analytic
public import SpontaneousStochasticity.Viscous.Data.Series
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.Decay.LocalizedSkewDivergence
public import Algsuperdiff.StochasticProcess.Common.Regularity.Freezing.LocalContrast
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.Decay.Geometry
import Algsuperdiff.Section5.Field.LocalSplitBounds

/-! # The explicit freezing radius and its normalized contrast

Ported from scottnarmstrong/Superdiffusion@880be9a90376a8fcf233b71d2716d55be46e9b5f:
Algsuperdiff/Section5/Field/FreezingRadius.lean
-/

public section

namespace SpontaneousStochasticity.Viscous

open Homogenization Homogenization.Book.Ch02 MeasureTheory
open Algsuperdiff.StochasticProcess.Common.Regularity.Freezing
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open DivergenceFormProcess.Decay
open scoped Matrix.Norms.Elementwise

variable {d : ℕ} {gamma : ℝ} (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
  (j : OmegaReg d gamma) (nu : {v : ℝ // 0 < v})

private def admissibleConstants : Set ℝ :=
  {C | 0 < C ∧ ∀ R : ℝ, 1 ≤ R →
    (∀ x : Vec d, vecNorm x < R →
      matrixOperatorNorm (anchoredStream_rough j x) ≤ C * Real.sqrt (1 + Real.log R) ∧
      vecNorm (skewFieldDiv (anchoredStream_smooth j) x) ≤ C * Real.sqrt (1 + Real.log R) ∧
      matrixOperatorNorm (anchoredStream hgamma j x) ≤ C * Real.sqrt R) ∧
    ∀ x y : Vec d, vecNorm x < R → vecNorm y < R → vecNorm (x - y) ≤ 1 / 2 →
      matrixOperatorNorm (anchoredStream hgamma j x - anchoredStream hgamma j y) ≤
        C * Real.sqrt (1 + Real.log R) * Real.rpow (vecNorm (x - y)) (gamma / 2)}

/-- A canonical positive bound constant, obtained from the infimum of all admissible constants. -/
noncomputable def viscousLocalBoundConstant : ℝ :=
  1 + sInf (admissibleConstants hgamma j)

/-- The contrast threshold used with solution Hölder exponent (1/2). -/
@[expose] noncomputable def viscousFreezingDelta (d : ℕ) : ℝ :=
  smallContrastThreshold d (1 / 2 : ℝ)

theorem viscousFreezingDelta_pos (d : ℕ) : 0 < viscousFreezingDelta d := by
  unfold viscousFreezingDelta smallContrastThreshold
  positivity

/-- The amplitude in the freezing radius. -/
@[expose] noncomputable def viscousFreezingAmplitude : ℝ :=
  min (1 / 2 : ℝ) (viscousFreezingDelta d * nu.1 / (1 + 2 * viscousLocalBoundConstant hgamma j))

theorem viscousFreezingAmplitude_le_half : viscousFreezingAmplitude hgamma j nu ≤ 1 / 2 :=
  min_le_left _ _

/-- The radius on which the normalized frozen matrix is a small perturbation
of identity. -/
@[expose] noncomputable def viscousFreezingRadius (x : Vec d) : ℝ :=
  (viscousFreezingAmplitude hgamma j nu / (1 + euclideanNorm x)) ^ (2 / gamma)

private theorem sqrt_log_freezing_bound {t : ℝ} (ht : 0 ≤ t) :
    Real.sqrt (1 + Real.log (2 + t)) ≤ 2 * (1 + t) := by
  have hlog := Real.log_le_sub_one_of_pos (show 0 < 2 + t by positivity)
  have hR : 1 ≤ 2 + t := by linarith only [ht]
  exact ((Real.sqrt_le_sqrt (by linarith only [hlog] : 1 + Real.log (2 + t) ≤ 2 + t)).trans
    (Real.sqrt_le_self_iff.2 (Or.inr hR))).trans (by linarith only [ht])

theorem viscous_vecNorm_eq_euclideanNorm (x : Vec d) : vecNorm x = euclideanNorm x := by
  rw [euclideanNorm, ← vecNorm_sq_eq_vecNormSq, Real.sqrt_sq (vecNorm_nonneg _)]

variable [NeZero d] (hd : 2 ≤ d)

/-- Subtracting the frozen skew part leaves a normalized stream increment. -/
theorem viscous_normalizedFrozenCoeff_sub_one (x y : Vec d) :
    normalizedFrozenCoeff nu.1 (viscousAnalyticData hgamma j nu hd).a x y - (1 : Mat d) =
      nu.1⁻¹ • (anchoredStream hgamma j y - anchoredStream hgamma j x) := by
  have hnu : 0 < nu.1 := nu.2
  ext i k
  by_cases hik : i = k
  · subst k
    simp [normalizedFrozenCoeff, viscousAnalyticData_a]
    field_simp [hnu.ne']
    ring
  · simp [normalizedFrozenCoeff, viscousAnalyticData_a, hik]

end SpontaneousStochasticity.Viscous
