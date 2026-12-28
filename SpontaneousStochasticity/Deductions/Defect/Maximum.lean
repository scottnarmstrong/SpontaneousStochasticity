module

public import Homogenization.Book.Ch02.MultiscaleEllipticity
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Homogenization.Book.Ch04.Theorems.WidetildeTheta
import Mathlib.MeasureTheory.Order.Lattice

/-! # Moments of a finite maximum -/

public section

namespace SpontaneousStochasticity.Deductions.Defect

open Homogenization.Book.Ch02 MeasureTheory
open scoped ENNReal

/-- The maximum of a nonempty finite family of almost everywhere
measurable real functions is almost everywhere measurable. -/
theorem finite_max_aemeasurable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T : Finset I} (hT : T.Nonempty) {Y : I → Ω → ℝ}
    (hY : ∀ i ∈ T, AEMeasurable (Y i) μ) :
    AEMeasurable (fun ω => finsetSupReal T (fun i => Y i ω)) μ := by
  have he : (fun ω => finsetSupReal T (fun i => Y i ω)) = T.sup' hT Y := by
    funext ω
    rw [Finset.sup'_apply, Homogenization.Book.Ch04.RestrictionLawCarrier.finsetSupReal_eq_sup' T hT]
  rw [he]
  exact Finset.sup'_induction hT Y (p := fun f : Ω → ℝ => AEMeasurable f μ)
    (fun _ hf _ hg => hf.sup hg) hY

/-- Raising the moment order by the logarithm of the family size bounds the
moment of the maximum by the largest moment at that order times the counting factor. -/
theorem finite_max_moment {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : Finset I} (hT : T.Nonempty)
    {Y : I → Ω → ℝ} (hY : ∀ i ∈ T, AEMeasurable (Y i) μ)
    (hn : ∀ i ∈ T, ∀ ω, 0 ≤ Y i ω) {p : ℝ} (hp : 1 ≤ p) :
    let q := p + Real.log (T.card : ℝ)
    eLpNorm (fun ω => finsetSupReal T (fun i => Y i ω)) (ENNReal.ofReal p) μ ≤
      (T.card : ℝ≥0∞) ^ q⁻¹ *
        T.sup (fun i => eLpNorm (Y i) (ENNReal.ofReal q) μ) := by
  intro q
  let F : Ω → ℝ := fun ω => finsetSupReal T (fun i => Y i ω)
  let M := T.sup (fun i => eLpNorm (Y i) (ENNReal.ofReal q) μ)
  have hpq : p ≤ q := le_add_of_nonneg_right (Real.log_natCast_nonneg _)
  have hq : 0 < q := zero_lt_one.trans_le (hp.trans hpq)
  have hF : AEMeasurable F μ := finite_max_aemeasurable hT hY
  have hFn (ω : Ω) : 0 ≤ F ω :=
    finsetSupReal_nonneg T _ (fun i hi => hn i hi ω)
  have hnorm {f : Ω → ℝ} (hf : AEMeasurable f μ) (hf₀ : ∀ ω, 0 ≤ f ω) :
      eLpNorm f (ENNReal.ofReal q) μ = (∫⁻ ω, (ENNReal.ofReal (f ω)) ^ q ∂μ) ^ q⁻¹ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hq)
      ENNReal.ofReal_ne_top hf.aestronglyMeasurable, ENNReal.toReal_ofReal hq.le, one_div]
    simp only [Real.enorm_eq_ofReal (hf₀ _)]
  have hmoment (i : I) (hi : i ∈ T) : (∫⁻ ω, (ENNReal.ofReal (Y i ω)) ^ q ∂μ) ≤ M ^ q := by
    have hiM : eLpNorm (Y i) (ENNReal.ofReal q) μ ≤ M :=
      Finset.le_sup (f := fun i => eLpNorm (Y i) (ENNReal.ofReal q) μ) hi
    rwa [hnorm (hY i hi) (hn i hi), ENNReal.rpow_inv_le_iff hq] at hiM
  have hmax (ω : Ω) :
      (ENNReal.ofReal (F ω)) ^ q ≤ ∑ i ∈ T, (ENNReal.ofReal (Y i ω)) ^ q := by
    have he := Homogenization.Book.Ch04.RestrictionLawCarrier.finsetSupReal_eq_sup' T hT
      (fun i => Y i ω)
    obtain ⟨i, hi, hEq⟩ := Finset.exists_mem_eq_sup' hT (fun i => Y i ω)
    change (ENNReal.ofReal (finsetSupReal T (fun i => Y i ω))) ^ q ≤ _
    rw [he, hEq]
    exact Finset.single_le_sum (f := fun j => (ENNReal.ofReal (Y j ω)) ^ q)
      (fun _ _ => zero_le) hi
  have hintegral :
      (∫⁻ ω, (ENNReal.ofReal (F ω)) ^ q ∂μ) ≤ (T.card : ℝ≥0∞) * M ^ q := by
    calc
      _ ≤ ∫⁻ ω, ∑ i ∈ T, (ENNReal.ofReal (Y i ω)) ^ q ∂μ := lintegral_mono hmax
      _ = ∑ i ∈ T, ∫⁻ ω, (ENNReal.ofReal (Y i ω)) ^ q ∂μ :=
        lintegral_finsetSum' T fun i hi =>
          (ENNReal.measurable_ofReal.comp_aemeasurable (hY i hi)).pow_const q
      _ ≤ ∑ _i ∈ T, M ^ q := Finset.sum_le_sum hmoment
      _ = (T.card : ℝ≥0∞) * M ^ q := by rw [Finset.sum_const, nsmul_eq_mul]
  change eLpNorm F (ENNReal.ofReal p) μ ≤ (T.card : ℝ≥0∞) ^ q⁻¹ * M
  calc
    _ ≤ eLpNorm F (ENNReal.ofReal q) μ :=
      eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hpq)
    _ = (∫⁻ ω, (ENNReal.ofReal (F ω)) ^ q ∂μ) ^ q⁻¹ := hnorm hF hFn
    _ ≤ ((T.card : ℝ≥0∞) * M ^ q) ^ q⁻¹ :=
      ENNReal.rpow_le_rpow hintegral (inv_nonneg.mpr hq.le)
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hq.le), ENNReal.rpow_rpow_inv hq.ne']

/-- The counting factor in the finite maximum estimate is at most (e),
including when the family has a single member. -/
theorem finite_max_card_factor {N : ℕ} (hN : 0 < N) {p : ℝ} (hp : 1 ≤ p) :
    (N : ℝ≥0∞) ^ (p + Real.log (N : ℝ))⁻¹ ≤ ENNReal.ofReal (Real.exp 1) := by
  have hN₀ : (0 : ℝ) < N := by exact_mod_cast hN
  have hq : 0 < p + Real.log (N : ℝ) := by linarith [Real.log_natCast_nonneg N]
  rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_nonneg hN₀.le (inv_nonneg.mpr hq.le),
    Real.rpow_def_of_pos hN₀]
  apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  rw [← div_eq_mul_inv, div_le_iff₀ hq, one_mul]
  linarith

end SpontaneousStochasticity.Deductions.Defect
