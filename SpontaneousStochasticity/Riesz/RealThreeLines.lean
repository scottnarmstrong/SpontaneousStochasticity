module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import SpontaneousStochasticity.Riesz.ThreeLinesDensity
import SpontaneousStochasticity.Riesz.ComplexScalarNorm

/-! # The scalar three-lines estimate for real operators -/

public section

namespace SpontaneousStochasticity.Riesz

open MeasureTheory
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]

/-- A common real scalar bound at two and q holds with the same constant
at every intervening exponent on the common L² domain. -/
theorem riesz_realThreeLines_eLpNorm_le {M : ℝ} (hM : 0 < M) (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    {p q : ℝ} (hp : 2 ≤ p) (hpq : p ≤ q) (hq : 2 < q)
    (hT : ∀ r : ℝ, (r = 2 ∨ r = q) → ∀ G : Lp ℝ 2 μ,
      MemLp (⇑G) (ENNReal.ofReal r) μ →
      MemLp (⇑(T G)) (ENNReal.ofReal r) μ ∧
        eLpNorm (⇑(T G)) (ENNReal.ofReal r) μ ≤ ENNReal.ofReal M * eLpNorm (⇑G) (ENNReal.ofReal r) μ)
    (G : Lp ℝ 2 μ) (hG : MemLp (⇑G) (ENNReal.ofReal p) μ)
    (hTG : MemLp (⇑(T G)) (ENNReal.ofReal p) μ) :
    eLpNorm (⇑(T G)) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal M * eLpNorm (⇑G) (ENNReal.ofReal p) μ := by
  let S := rieszComplexScalarOperator T
  have hS (r : ℝ) (hr : r = 2 ∨ r = q) (F : Lp ℂ 2 μ)
      (hF : MemLp (⇑F) (ENNReal.ofReal r) μ) :
      MemLp (⇑(S F)) (ENNReal.ofReal r) μ ∧
        lpNorm (⇑(S F)) (ENNReal.ofReal r) μ ≤ M * lpNorm (⇑F) (ENNReal.ofReal r) μ := by
    have hrpos : 0 < r := by rcases hr with rfl | rfl <;> linarith
    apply rieszComplexScalarOperator_memLp_lpNorm_le T hrpos hM.le _ F hF
    intro W hW
    obtain ⟨hTW, hbound⟩ := hT r hr W hW
    refine ⟨hTW, ?_⟩
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hW.eLpNorm_ne_top) hbound
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM.le, toReal_eLpNorm, toReal_eLpNorm] at h
  let F := Complex.ofRealCLM.compLpL 2 μ G
  have hF : MemLp (⇑F) (ENNReal.ofReal p) μ :=
    (Complex.ofRealCLM.comp_memLp' hG).ae_eq (Complex.ofRealCLM.coeFn_compLpL G).symm
  obtain ⟨_, h⟩ := riesz_threeLines_memLp_eLpNorm_le hM S (continuous_rieszComplexScalarOperator T)
    hp hpq hq hS F hF
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hF.eLpNorm_ne_top) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM.le, toReal_eLpNorm, toReal_eLpNorm] at h'
  have hreal := riesz_lpNorm_le_of_complexScalarOperator T G h'
  have h'' := ENNReal.ofReal_le_ofReal hreal
  rwa [ENNReal.ofReal_mul hM.le, ofReal_lpNorm hTG, ofReal_lpNorm hG] at h''

end SpontaneousStochasticity.Riesz
