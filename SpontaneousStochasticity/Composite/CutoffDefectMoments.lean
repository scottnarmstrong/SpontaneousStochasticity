module

public import SpontaneousStochasticity.CoarseObservables.Model
public import Algsuperdiff.Section3.Observable.CutoffHomogenizationError
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Algsuperdiff.Section3.Probability.TwoTermOrlicz
import Algsuperdiff.Frozen.Section3.InductionBounds
import Homogenization.Probability.IndependentSums.GammaSigma.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # Moments of the defect at the cutoff scale

The two stretched-exponential terms in the ABK estimate are integrated
separately before squaring the defect.
-/

public section

namespace SpontaneousStochasticity.Composite

open Algsuperdiff.Section3 MeasureTheory Homogenization.IndependentSums
open SpontaneousStochasticity.CoarseObservables
open scoped ENNReal

private theorem positivePart_tail {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Y : Ω → ℝ} {s A : ℝ} (hA : 0 < A)
    (hY : IsBigOWith μ (gammaSigma s) Y A) :
    IsBigOWith μ (gammaSigma s) (fun ω => max 0 (Y ω)) A := by
  intro t ht
  have hat := mul_nonneg hA.le (zero_le_one.trans ht)
  simpa only [upperTailEvent, lt_max_iff, not_lt_of_ge hat, false_or] using hY ht

/-- A stretched-exponential tail controls the extended Lᵖ norm. -/
theorem composite_eLpNorm_le_gammaMoment {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : Measurable X) (hX0 : ∀ ω, 0 ≤ X ω)
    {s A p : ℝ} (hs : 0 < s) (hA : 0 < A) (hp : 1 ≤ p)
    (htail : IsBigOWith μ (gammaSigma s) X A) :
    eLpNorm X (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (gammaMomentConst s * p ^ s⁻¹ * A) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hM := lintegral_rpow_le_of_isBigOWith_gammaSigma hs hA hp hX0 hX.aemeasurable htail
  have hpow (ω : Ω) : ‖X ω‖ₑ ^ p = ENNReal.ofReal (X ω ^ p) := by
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (hX0 ω),
      ENNReal.ofReal_rpow_of_nonneg (hX0 ω) hp0.le]
  have hpos : 0 ≤ gammaMomentConst s * p ^ s⁻¹ * A :=
    mul_nonneg (mul_nonneg (gammaMomentConst_pos hs).le (Real.rpow_nonneg hp0.le _)) hA.le
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp0)
    ENNReal.ofReal_ne_top hX.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le, one_div,
    ENNReal.rpow_inv_le_iff hp0]
  simp_rw [hpow]
  rw [ENNReal.ofReal_rpow_of_nonneg hpos hp0.le]
  exact hM

/-- Integrate each of the two one-sided tail witnesses separately. -/
theorem composite_eLpNorm_twoTerm {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX0 : ∀ ω, 0 ≤ X ω)
    {s t A B p : ℝ} (hs : 0 < s) (ht : 0 < t) (hp : 1 ≤ p)
    (h : Probability.IsTwoTermBigOWith μ (gammaSigma s) (gammaSigma t) X A B) :
    eLpNorm X (ENNReal.ofReal p) μ ≤ ENNReal.ofReal
      (gammaMomentConst s * p ^ s⁻¹ * A + gammaMomentConst t * p ^ t⁻¹ * B) := by
  obtain ⟨Y, Z, _, _, hA, hB, hX, hY, hZ, hsum, hYtail, hZtail⟩ := h
  let Ypos := fun ω => max 0 (Y ω)
  let Zpos := fun ω => max 0 (Z ω)
  have hy : Measurable Ypos := measurable_const.max hY
  have hz : Measurable Zpos := measurable_const.max hZ
  have hy₀ (ω : Ω) : 0 ≤ Ypos ω := le_max_left _ _
  have hz₀ (ω : Ω) : 0 ≤ Zpos ω := le_max_left _ _
  have hyb := composite_eLpNorm_le_gammaMoment hy hy₀ hs hA hp (positivePart_tail hA hYtail)
  have hzb := composite_eLpNorm_le_gammaMoment hz hz₀ ht hB hp (positivePart_tail hB hZtail)
  calc
    _ ≤ eLpNorm (Ypos + Zpos) (ENNReal.ofReal p) μ := by
      apply eLpNorm_mono_ae_real hX.aestronglyMeasurable
      exact Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hX0 ω)]
        exact (hsum ω).trans (add_le_add (le_max_right _ _) (le_max_right _ _))
    _ ≤ _ := (eLpNorm_add_le
      (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp)).trans
        ((add_le_add hyb hzb).trans_eq (ENNReal.ofReal_add
          (mul_nonneg (mul_nonneg (gammaMomentConst_pos hs).le
            (Real.rpow_nonneg (zero_le_one.trans hp) _)) hA.le)
          (mul_nonneg (mul_nonneg (gammaMomentConst_pos ht).le
            (Real.rpow_nonneg (zero_le_one.trans hp) _)) hB.le)).symm)

/-- The squared cutoff defect has order-p moment bounded by the sum of
the Gaussian contribution and the exponentially small exceptional contribution.
This holds for every fixed index between 8γ and 1, including 1/128. -/
theorem cutoff_own_scale_defect_moments (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ c C γ₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < γ₀ ∧ 8 * γ₀ ≤ 1 / 512 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
          (m : ℤ) (ν : {v : ℝ // 0 < v}) (s p : ℝ) (hs : 1 / 512 ≤ s), s ≤ 1 → 1 ≤ p →
          let M := cutoffABKModel P hP ν
          let X := Observable.cutoffHomogenizationError M m
            ⟨s, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 512) hs⟩
          eLpNorm (fun ω => (X ω) ^ 2) (ENNReal.ofReal p) (Cutoff.cutoffSampleLaw M).toMeasure ≤
            ENNReal.ofReal (C * (p * γ + p ^ 4 * Real.exp (-c / γ))) := by
  obtain ⟨Cabk, hCabk, habk⟩ := Algsuperdiff.Frozen.Section3.induction_bounds d
  let c := Cabk⁻¹ * cstar ^ 3
  let A := gammaMomentConst 2 * (Cabk * cstar⁻¹ * 512)
  let B := gammaMomentConst (1 / 2) * 4
  let C := 4 * A ^ 2 + 2 * B ^ 2
  let g := min (Cabk⁻¹ ^ 10 * cstar ^ 10) (1 / 4096)
  have hc : 0 < c := mul_pos (inv_pos.mpr hCabk) (pow_pos hcstar 3)
  have hA : 0 < A := mul_pos (gammaMomentConst_pos (by norm_num))
    (mul_pos (mul_pos hCabk (inv_pos.mpr hcstar)) (by norm_num))
  have hB : 0 < B := mul_pos (gammaMomentConst_pos (by norm_num)) (by norm_num)
  have hC : 0 < C := by dsimp only [C]; positivity
  have hg : 8 * g ≤ 1 / 512 := by
    calc
      8 * g ≤ 8 * (1 / 4096 : ℝ) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
      _ = 1 / 512 := by norm_num
  refine ⟨c, C, g, hc, hC, lt_min
    (mul_pos (pow_pos (inv_pos.mpr hCabk) _) (pow_pos hcstar _)) (by norm_num), hg, ?_⟩
  intro γ hγ hγle P hP m ν s p hs hs₁ hp M X
  have hp0 := zero_lt_one.trans_le hp
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num) hs
  have hsc : s⁻¹ ≤ 512 := by
    calc
      s⁻¹ ≤ ((1 : ℝ) / 512)⁻¹ := inv_anti₀ (by norm_num) hs
      _ = 512 := by norm_num
  have hwin : s ∈ Set.Icc (8 * M.gamma) 1 :=
    ⟨((mul_le_mul_of_nonneg_left hγle (by norm_num : (0 : ℝ) ≤ 8)).trans hg).trans hs, hs₁⟩
  have hreg : M.gamma ≤ Cabk⁻¹ ^ 10 * (Disorder.cstar M) ^ 10 := by
    rw [cutoffABKModel_cstar P hP ν]
    exact hγle.trans (min_le_left _ _)
  have hdef := (habk M hreg).1 m s hwin
  rw [cutoffABKModel_cstar P hP ν] at hdef
  change Probability.IsTwoTermBigOWith _ _ _ X
    (Cabk * cstar⁻¹ * s⁻¹ * Real.sqrt γ) (Real.exp (-(c * γ⁻¹))) at hdef
  have hXmeas : Measurable X := Observable.measurable_cutoffHomogenizationError M m ⟨s, hs0⟩
  have hX0 (ω : Cutoff.CutoffSample d) : 0 ≤ X ω :=
    Observable.cutoffHomogenizationError_nonneg M m ⟨s, hs0⟩ ω
  have h2p : 1 ≤ 2 * p := by linarith
  have hbound := composite_eLpNorm_twoTerm hX0 (by norm_num) (by norm_num) h2p hdef
  let a := A * Real.sqrt (2 * p) * Real.sqrt γ
  let b := B * p ^ 2 * Real.exp (-c / γ)
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hbase :
      eLpNorm X (ENNReal.ofReal (2 * p)) (Cutoff.cutoffSampleLaw M).toMeasure ≤
        ENNReal.ofReal (a + b) := by
    apply hbound.trans (ENNReal.ofReal_le_ofReal _)
    apply add_le_add
    · have hscale : Cabk * cstar⁻¹ * s⁻¹ ≤ Cabk * cstar⁻¹ * 512 :=
        mul_le_mul_of_nonneg_left hsc (mul_nonneg hCabk.le (inv_nonneg.mpr hcstar.le))
      rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
      dsimp only [a, A]
      calc
        _ ≤ gammaMomentConst 2 * Real.sqrt (2 * p) *
            (Cabk * cstar⁻¹ * 512 * Real.sqrt γ) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hscale (Real.sqrt_nonneg _))
            (mul_nonneg (gammaMomentConst_pos (by norm_num)).le (Real.sqrt_nonneg _))
        _ = _ := by ring
    · rw [show ((1 / 2 : ℝ))⁻¹ = 2 by norm_num, Real.rpow_two,
        show -(c * γ⁻¹) = -c / γ by rw [div_eq_mul_inv, neg_mul]]
      dsimp only [b, B]
      ring_nf
      exact le_rfl
  have hsquare :
      eLpNorm (fun ω => (X ω) ^ 2) (ENNReal.ofReal p) (Cutoff.cutoffSampleLaw M).toMeasure =
        (eLpNorm X (ENNReal.ofReal (2 * p)) (Cutoff.cutoffSampleLaw M).toMeasure) ^ (2 : ℕ) := by
    have h := eLpNorm_norm_rpow (μ := (Cutoff.cutoffSampleLaw M).toMeasure)
      (p := ENNReal.ofReal p) X hXmeas.aestronglyMeasurable
      (by norm_num : (0 : ℝ) < 2)
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (hX0 _), Real.rpow_two, ENNReal.rpow_two] at h
    rw [← ENNReal.ofReal_mul hp0.le, mul_comm p] at h
    exact h
  rw [hsquare]
  refine (pow_le_pow_left' hbase 2).trans ?_
  rw [← ENNReal.ofReal_pow (add_nonneg ha hb)]
  apply ENNReal.ofReal_le_ofReal
  have he : Real.exp (-c / γ) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) hγ.le)
  have hbsq : b ^ 2 ≤ B ^ 2 * p ^ 4 * Real.exp (-c / γ) := by
    have he₂ := mul_le_mul_of_nonneg_right he (Real.exp_pos (-c / γ)).le
    calc
      b ^ 2 = B ^ 2 * p ^ 4 * (Real.exp (-c / γ) * Real.exp (-c / γ)) := by dsimp [b]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa only [one_mul] using he₂) (by positivity)
  have hasq : a ^ 2 = 2 * A ^ 2 * (p * γ) := by
    dsimp only [a]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hγ.le]
    ring
  calc
    _ ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith only [sq_nonneg (a - b)]
    _ ≤ 4 * A ^ 2 * (p * γ) + 2 * B ^ 2 * (p ^ 4 * Real.exp (-c / γ)) := by
      rw [hasq]
      linarith only [hbsq]
    _ ≤ C * (p * γ + p ^ 4 * Real.exp (-c / γ)) := by
      dsimp only [C]
      rw [add_mul, mul_add, mul_add]
      linarith only [show 0 ≤ 4 * A ^ 2 * (p ^ 4 * Real.exp (-c / γ)) by positivity,
        show 0 ≤ 2 * B ^ 2 * (p * γ) by positivity]

end SpontaneousStochasticity.Composite
