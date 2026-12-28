module

public import SpontaneousStochasticity.CurrentResults.Factors.Weights

/-! # The common supremum over cells and signs in Proposition 2.13 -/

public section

namespace SpontaneousStochasticity.CurrentResults.Factors

open Homogenization Cellprob MeasureTheory
open scoped ENNReal

variable {d : ℕ} {γ c : ℝ} (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32)

/-- The weighted cost of a single signed cell at the upper viscosity endpoint. -/
@[expose] noncomputable def term (a δ : ℝ) (i : ℕ) (x : Index d) (rev : Bool)
    (k : OmegaReg d γ) : ℝ≥0∞ :=
  let Q := x.2.2.val
  ENNReal.ofReal ((3 : ℝ) ^ (-a * x.2.1 - δ * x.1.val) *
    cellCostAt hg (if rev then Gauge.negateOmegaReg k else k) Q.scale (cubeCenter Q)
      (cellDyadicViscosity i))

/-- The supremum can be taken over a countable family of finite cell sets. -/
theorem budget_eq (k : OmegaReg d γ) (a δ : ℝ) (i : ℕ) :
    dyadicBudget hg k a δ i = 2 + 2 * ⨆ (x : Index d) (rev : Bool), term hg a δ i x rev k := by
  simp only [Index, iSup_sigma, iSup_subtype, term, dyadicBudget]

/-- Sign reversal preserves measurability on regular samples. -/
theorem measurable_term (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ c P)
    (a δ : ℝ) (i : ℕ) (x : Index d) (rev : Bool) :
    Measurable (term hg a δ i x rev) := by
  let Q := x.2.2.val
  have h := measurable_cellCostAt hg P hP Q.scale (cubeCenter Q) (cellDyadicViscosity i)
  have hs : Measurable (fun k : OmegaReg d γ => if rev then Gauge.negateOmegaReg k else k) := by
    cases rev
    · exact measurable_id
    · exact (cellprob_measurePreserving_negateOmegaReg P hP).measurable
  exact ((h.comp hs).const_mul ((3 : ℝ) ^ (-a * x.2.1 - δ * x.1.val))).ennreal_ofReal

/-- At every dyadic index the full budget is measurable, even before finiteness. -/
theorem measurable_budget (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ c P)
    (a δ : ℝ) (i : ℕ) : Measurable (fun k : OmegaReg d γ => dyadicBudget hg k a δ i) := by
  simp_rw [budget_eq]
  exact measurable_const.add ((Measurable.iSup fun x => Measurable.iSup
    (measurable_term hg P hP a δ i x)).const_mul _)

/-- The constant term gives the lower bound even for a vanishing cost. -/
theorem one_le_budget (k : OmegaReg d γ) (a δ : ℝ) (i : ℕ) :
    1 ≤ dyadicBudget hg k a δ i :=
  (show (1 : ℝ≥0∞) ≤ 2 by norm_num).trans le_self_add

/-- Both exponents decrease the budget since the scales are nonpositive. -/
theorem budget_antitone (k : OmegaReg d γ) {a δ a' δ' : ℝ} (ha : a' ≤ a) (hδ : δ' ≤ δ)
    (i : ℕ) : dyadicBudget hg k a δ i ≤ dyadicBudget hg k a' δ' i := by
  rw [budget_eq, budget_eq]
  refine add_le_add le_rfl (mul_le_mul_right (iSup_mono fun x => iSup_mono fun rev => ?_) _)
  dsimp only [term]
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (sub_le_sub (mul_le_mul_of_nonneg_right (neg_le_neg ha) (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg _))))) _

end SpontaneousStochasticity.CurrentResults.Factors
