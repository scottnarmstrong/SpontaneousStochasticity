module

public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Order.Lattice

/-! # Moments of a finite maximum

Increasing the moment order by the logarithm of the number of variables
bounds the maximum with a constant uniform in that number.
-/

public section

namespace SpontaneousStochasticity.Blocks

open MeasureTheory
open scoped ENNReal

private theorem card_rpow_inv_le_exp_one {N : ℕ} (hN : 0 < N) {p : ℝ} (hp : 1 ≤ p) :
    (N : ℝ≥0∞) ^ (p + Real.log (N : ℝ))⁻¹ ≤ ENNReal.ofReal (Real.exp 1) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog := Real.log_nonneg hN1
  have hq : 0 < p + Real.log (N : ℝ) := by linarith
  rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_nonneg hN0.le (inv_nonneg.mpr hq.le),
    Real.rpow_def_of_pos hN0]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by
    rw [← div_eq_mul_inv, div_le_iff₀ hq, one_mul]
    linarith))

/-- The maximum of `N` measurable nonnegative variables, for arbitrary dependence,
has its `p` moment bounded by `e` times the largest `p + log N` moment. -/
theorem eLpNorm_finset_sup_le_of_log_card {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {s : Finset ι} (hs : s.Nonempty)
    {Y : ι → Ω → ℝ≥0∞} (hY : ∀ i ∈ s, Measurable (Y i)) {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm (fun ω => s.sup fun i => Y i ω) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (Real.exp 1) *
        s.sup (fun i => eLpNorm (Y i) (ENNReal.ofReal (p + Real.log (s.card : ℝ))) μ) := by
  let q := p + Real.log (s.card : ℝ)
  let M := s.sup (fun i => eLpNorm (Y i) (ENNReal.ofReal q) μ)
  let F : Ω → ℝ≥0∞ := fun ω => s.sup fun i => Y i ω
  have hq : p ≤ q := le_add_of_nonneg_right
    (Real.log_nonneg (by exact_mod_cast hs.card_pos))
  have hqPos : 0 < q := zero_lt_one.trans_le (hp.trans hq)
  have hF : Measurable F := by
    rw [show F = s.sup Y from funext (fun ω => (Finset.sup_apply s Y ω).symm)]
    rw [← Finset.sup'_eq_sup hs]
    exact Finset.measurable_sup' hs hY
  have hnorm {f : Ω → ℝ≥0∞} (hf : Measurable f) :
      eLpNorm f (ENNReal.ofReal q) μ = (∫⁻ ω, f ω ^ q ∂μ) ^ q⁻¹ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hqPos)
      ENNReal.ofReal_ne_top hf.aestronglyMeasurable, ENNReal.toReal_ofReal hqPos.le, one_div]
    simp only [enorm_eq_self]
  have hmoment (i : ι) (hi : i ∈ s) : (∫⁻ ω, Y i ω ^ q ∂μ) ≤ M ^ q := by
    have hiM : eLpNorm (Y i) (ENNReal.ofReal q) μ ≤ M := Finset.le_sup (f := fun i => eLpNorm (Y i) (ENNReal.ofReal q) μ) hi
    rw [hnorm (hY i hi), ENNReal.rpow_inv_le_iff hqPos] at hiM
    exact hiM
  have hintegral : (∫⁻ ω, F ω ^ q ∂μ) ≤ (s.card : ℝ≥0∞) * M ^ q := by
    calc
      (∫⁻ ω, F ω ^ q ∂μ) ≤ ∫⁻ ω, ∑ i ∈ s, Y i ω ^ q ∂μ := by
        apply lintegral_mono
        intro ω
        have hω : F ω ≤ (∑ i ∈ s, Y i ω ^ q) ^ q⁻¹ := by
          apply Finset.sup_le
          intro i hi
          exact (ENNReal.le_rpow_inv_iff hqPos).mpr (Finset.single_le_sum (f := fun i => Y i ω ^ q)
            (fun _ _ => zero_le) hi)
        exact (ENNReal.le_rpow_inv_iff hqPos).mp hω
      _ = ∑ i ∈ s, ∫⁻ ω, Y i ω ^ q ∂μ :=
        lintegral_finsetSum s fun i hi => (hY i hi).pow_const q
      _ ≤ ∑ _i ∈ s, M ^ q := Finset.sum_le_sum hmoment
      _ = (s.card : ℝ≥0∞) * M ^ q := by rw [Finset.sum_const, nsmul_eq_mul]
  change eLpNorm F (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (Real.exp 1) * M
  calc
    _ ≤ eLpNorm F (ENNReal.ofReal q) μ :=
      eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hq)
    _ = (∫⁻ ω, F ω ^ q ∂μ) ^ q⁻¹ := hnorm hF
    _ ≤ ((s.card : ℝ≥0∞) * M ^ q) ^ q⁻¹ :=
      ENNReal.rpow_le_rpow hintegral (inv_nonneg.mpr hqPos.le)
    _ = (s.card : ℝ≥0∞) ^ q⁻¹ * M := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hqPos.le), ENNReal.rpow_rpow_inv hqPos.ne']
    _ ≤ _ := mul_le_mul_left (card_rpow_inv_le_exp_one hs.card_pos hp) _

end SpontaneousStochasticity.Blocks
