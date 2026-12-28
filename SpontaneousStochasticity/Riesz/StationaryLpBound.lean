module

public import SpontaneousStochasticity.Riesz.PotentialRange
public import SpontaneousStochasticity.Riesz.EuclideanEndpoint
import SpontaneousStochasticity.Riesz.WindowLpPairing
import SpontaneousStochasticity.Riesz.BoundedLpDuality
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Whole-domain stationary Lᵖ transference -/

public section

namespace SpontaneousStochasticity.Riesz

open MeasureTheory EuclideanProjection Homogenization Grad Filter
open scoped ENNReal Topology

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem tendsto_Lp_riesz_normCut
    (F : Lp (HilbertVec d) 2 P.toMeasure) :
    ∃ (f : ℕ → ShellSequence d → HilbertVec d) (B : ℕ → ℝ)
      (h : ∀ n, MemLp (f n) 2 P.toMeasure),
      (∀ n, Measurable (f n)) ∧ (∀ n ω, ‖f n ω‖ ≤ B n) ∧
      (∀ n ω, ‖f n ω‖ ≤ ‖F ω‖) ∧
      Tendsto (fun n => (h n).toLp (f n)) atTop (𝓝 F) := by
  let S (n : ℕ) := {ω : ShellSequence d | ‖F ω‖ ≤ (n : ℝ)}
  have hm := (Lp.stronglyMeasurable F).measurable
  have hs (n : ℕ) : MeasurableSet (S n) := measurableSet_le hm.norm measurable_const
  let f (n : ℕ) := (S n).indicator (⇑F)
  have hf (n : ℕ) : Measurable (f n) := hm.indicator (hs n)
  have hnorm (n : ℕ) (ω : ShellSequence d) : ‖f n ω‖ ≤ ‖F ω‖ := by
    by_cases hw : ω ∈ S n
    · dsimp only [f]
      rw [Set.indicator_of_mem hw]
    · dsimp only [f]
      rw [Set.indicator_of_notMem hw, norm_zero]
      exact norm_nonneg _
  have hb (n : ℕ) (ω : ShellSequence d) : ‖f n ω‖ ≤ n := by
    by_cases hw : ω ∈ S n
    · dsimp only [f]
      rw [Set.indicator_of_mem hw]
      exact hw
    · dsimp only [f]
      rw [Set.indicator_of_notMem hw, norm_zero]
      exact Nat.cast_nonneg _
  have h (n : ℕ) : MemLp (f n) 2 P.toMeasure :=
    (Lp.memLp F).of_le (hf n).aestronglyMeasurable (ae_of_all _ (hnorm n))
  refine ⟨f, fun n => n, h, hf, hb, hnorm, ?_⟩
  have hcoe := Lp.toLp_coeFn F (Lp.memLp F)
  refine hcoe ▸ (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f h _ (Lp.memLp F)).mpr ?_
  have hdiff (n : ℕ) (ω : ShellSequence d) : ‖f n ω - F ω‖ ≤ ‖F ω‖ := by
    by_cases hw : ω ∈ S n
    · dsimp only [f]
      rw [Set.indicator_of_mem hw, sub_self, norm_zero]
      exact norm_nonneg _
    · dsimp only [f]
      rw [Set.indicator_of_notMem hw, zero_sub, norm_neg]
  have hfin : (∫⁻ ω, ‖F ω‖ₑ ^ (2 : ℝ) ∂P.toMeasure) ≠ ∞ := by
    simpa only [ENNReal.toReal_ofNat] using
      (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        ENNReal.ofNat_ne_top (Lp.eLpNorm_lt_top F)).ne
  have ht := tendsto_lintegral_of_dominated_convergence' (μ := P.toMeasure)
    (f := fun _ => 0) (fun ω => ‖F ω‖ₑ ^ (2 : ℝ))
    (fun n => (((hf n).sub hm).enorm.pow_const _).aemeasurable)
    (fun n => ae_of_all _ fun ω =>
      ENNReal.rpow_le_rpow (enorm_le_iff_norm_le.mpr (hdiff n ω)) (by norm_num))
    hfin (ae_of_all _ fun ω => by
      obtain ⟨n, hn⟩ := exists_nat_ge ‖F ω‖
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop n] with k hk
      have hw : ω ∈ S k := hn.trans (Nat.cast_le.mpr hk)
      change 0 = ‖f k ω - F ω‖ₑ ^ (2 : ℝ)
      dsimp only [f]
      rw [Set.indicator_of_mem hw, sub_self, enorm_zero, ENNReal.zero_rpow_of_pos (by norm_num)])
  rw [lintegral_zero] at ht
  simp_rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    ((hf _).sub hm).aestronglyMeasurable, ENNReal.toReal_ofNat]
  simpa only [Function.comp_def, one_mul] using
    (ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos (c := 1)
      ENNReal.one_ne_top (y := 1 / 2) (by norm_num)).comp ht

end SpontaneousStochasticity.Riesz
