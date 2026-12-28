module

public import SpontaneousStochasticity.Composite.BlockMajorant
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import SpontaneousStochasticity.Composite.MomentPower
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # Moments of the polynomial majorant from its four tile gauges -/

public section

namespace SpontaneousStochasticity.Composite

open MeasureTheory
open scoped ENNReal

private theorem majorant_poly_bound {p η H Lminus Lplus K : ℝ}
    (hp : 1 ≤ p) (hη : 1 ≤ η) (hH₀ : 0 ≤ H) (hLminus₀ : 0 ≤ Lminus)
    (hLplus₀ : 0 ≤ Lplus) (hK₀ : 0 ≤ K)
    (hH : H ≤ η * p ^ (1 / 2 : ℝ)) (hLminus : Lminus ≤ η * p ^ (9 / 4 : ℝ))
    (hLplus : Lplus ≤ η * p ^ (13 / 4 : ℝ)) (hK : K ≤ η * p ^ (1 / 2 : ℝ)) :
    blockDefectMajorant H Lminus Lplus K ≤ 14 * p ^ 4 * η ^ 4 := by
  let A := (1 + H) ^ (1 / 255 : ℝ) * (1 + Lminus) ^ (1 / 255 : ℝ)
  let B := Lplus + Lminus + Lminus * K ^ 2
  have hp₀ : 0 ≤ p := zero_le_one.trans hp
  have hη₀ : 0 ≤ η := zero_le_one.trans hη
  have hA₀ : 0 ≤ A := by dsimp only [A]; positivity
  have hB₀ : 0 ≤ B := by dsimp only [B]; positivity
  have hη₂ : η ≤ η ^ 2 := by
    rw [sq]
    exact le_mul_of_one_le_right hη₀ hη
  have hη₃ : η ≤ η ^ 3 := by
    simpa only [pow_one] using pow_le_pow_right₀ hη (by norm_num : (1 : ℕ) ≤ 3)
  have hp₃ : 1 ≤ p ^ (3 : ℝ) := Real.one_le_rpow hp (by norm_num)
  have hQ : 1 ≤ η * p ^ (3 : ℝ) :=
    hη.trans (le_mul_of_one_le_right hη₀ hp₃)
  have hbound {x a : ℝ} (h : x ≤ η * p ^ a) (ha : a ≤ 3) : 1 + x ≤ 2 * (η * p ^ (3 : ℝ)) := by
    have hh := h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp ha) hη₀)
    linarith only [hQ, hh]
  have hA : A ≤ 4 * p ^ (1 / 2 : ℝ) * η := by
    dsimp only [A]
    rw [← Real.mul_rpow (by positivity : 0 ≤ 1 + H) (by positivity : 0 ≤ 1 + Lminus)]
    calc
      _ ≤ ((2 * (η * p ^ (3 : ℝ))) * (2 * (η * p ^ (3 : ℝ)))) ^ (1 / 255 : ℝ) :=
        Real.rpow_le_rpow (by positivity)
          (mul_le_mul (hbound hH (by norm_num)) (hbound hLminus (by norm_num)) (by positivity)
            (by positivity)) (by norm_num)
      _ = (4 * η ^ (2 : ℝ) * p ^ (6 : ℝ)) ^ (1 / 255 : ℝ) := by
        congr 1
        have he : p ^ (3 : ℝ) * p ^ (3 : ℝ) = p ^ (6 : ℝ) := by
          rw [← Real.rpow_add (zero_lt_one.trans_le hp)]
          norm_num
        rw [Real.rpow_two, ← he]
        ring
      _ = (4 : ℝ) ^ (1 / 255 : ℝ) * η ^ (2 / 255 : ℝ) * p ^ (6 / 255 : ℝ) := by
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hp₀ _),
          Real.mul_rpow (by norm_num : 0 ≤ (4 : ℝ)) (Real.rpow_nonneg hη₀ _),
          ← Real.rpow_mul hη₀, ← Real.rpow_mul hp₀]
        norm_num
      _ ≤ 4 * η * p ^ (1 / 2 : ℝ) := by
        have h₄ : (4 : ℝ) ^ (1 / 255 : ℝ) ≤ 4 :=
          (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4)
            (show (1 / 255 : ℝ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one _)
        have h₁ : η ^ (2 / 255 : ℝ) ≤ η :=
          (Real.rpow_le_rpow_of_exponent_le hη (show (2 / 255 : ℝ) ≤ 1 by norm_num)).trans_eq
            (Real.rpow_one _)
        have h₂ : p ^ (6 / 255 : ℝ) ≤ p ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hp (by norm_num)
        exact mul_le_mul (mul_le_mul h₄ h₁ (Real.rpow_nonneg hη₀ _) (by norm_num)) h₂
          (Real.rpow_nonneg hp₀ _) (by positivity)
      _ = _ := by ring
  have hKsq : K ^ 2 ≤ η ^ 2 * p := by
    have h := pow_le_pow_left₀ hK₀ hK 2
    rw [mul_pow, ← Real.rpow_mul_natCast hp₀, show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num,
      Real.rpow_one] at h
    exact h
  have hB : B ≤ 3 * η ^ 3 * p ^ (13 / 4 : ℝ) := by
    have he : p ^ (9 / 4 : ℝ) ≤ p ^ (13 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hp (by norm_num)
    have h₁ := hLplus.trans (mul_le_mul_of_nonneg_right hη₃ (Real.rpow_nonneg hp₀ _))
    have h₂ := hLminus.trans (mul_le_mul hη₃ he (Real.rpow_nonneg hp₀ _) (pow_nonneg hη₀ _))
    have h₃ : Lminus * K ^ 2 ≤ η ^ 3 * p ^ (13 / 4 : ℝ) := by
      calc
        _ ≤ (η * p ^ (9 / 4 : ℝ)) * (η ^ 2 * p) :=
          mul_le_mul hLminus hKsq (sq_nonneg _) (by positivity)
        _ = _ := by
          rw [show (η * p ^ (9 / 4 : ℝ)) * (η ^ 2 * p) =
            η ^ 3 * (p ^ (9 / 4 : ℝ) * p) by ring,
            show p ^ (9 / 4 : ℝ) * p = p ^ (13 / 4 : ℝ) by
              conv_lhs => arg 2; rw [← Real.rpow_one p]
              rw [← Real.rpow_add (zero_lt_one.trans_le hp)]
              norm_num]
    change Lplus + Lminus + Lminus * K ^ 2 ≤ _
    linarith only [h₁, h₂, h₃]
  have hp₄ : 1 ≤ p ^ 4 := one_le_pow₀ hp
  have hη₄ : 1 ≤ η ^ 4 := one_le_pow₀ hη
  have hη₂₄ : η ^ 2 ≤ η ^ 4 := pow_le_pow_right₀ hη (by norm_num)
  have hp₁₄ : p ≤ p ^ 4 := by simpa only [pow_one] using pow_le_pow_right₀ hp (by norm_num : 1 ≤ 4)
  have ht₁ : A * B ≤ 12 * p ^ 4 * η ^ 4 := by
    calc
      _ ≤ (4 * p ^ (1 / 2 : ℝ) * η) * (3 * η ^ 3 * p ^ (13 / 4 : ℝ)) :=
        mul_le_mul hA hB hB₀ (by positivity)
      _ = 12 * p ^ (15 / 4 : ℝ) * η ^ 4 := by
        rw [show (4 * p ^ (1 / 2 : ℝ) * η) * (3 * η ^ 3 * p ^ (13 / 4 : ℝ)) =
          12 * (p ^ (1 / 2 : ℝ) * p ^ (13 / 4 : ℝ)) * η ^ 4 by ring,
          ← Real.rpow_add (zero_lt_one.trans_le hp)]
        norm_num
      _ ≤ _ := by
        rw [← Real.rpow_natCast p 4]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hp (by norm_num)) (by norm_num)) (pow_nonneg hη₀ _)
  have ht₂ : H ^ 2 ≤ p ^ 4 * η ^ 4 := by
    have h := pow_le_pow_left₀ hH₀ hH 2
    rw [mul_pow, ← Real.rpow_mul_natCast hp₀, show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num,
      Real.rpow_one, mul_comm] at h
    exact h.trans (mul_le_mul hp₁₄ hη₂₄ (sq_nonneg _) (pow_nonneg hp₀ _))
  have ht₃ : 1 ≤ p ^ 4 * η ^ 4 := hη₄.trans (le_mul_of_one_le_left (pow_nonneg hη₀ _) hp₄)
  change A * B + 1 + H ^ 2 ≤ _
  linarith only [ht₁, ht₂, ht₃]

/-- At moment order r, the polynomial majorant has size p⁴ when the
four gauges have their indicated sizes at order 4r. The estimate works
for arbitrary dependence of the gauges. -/
theorem composite_block_majorant_eLpNorm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {H Lminus Lplus K : Ω → ℝ}
    (hH₀ : ∀ ω, 0 ≤ H ω) (hLminus₀ : ∀ ω, 0 ≤ Lminus ω)
    (hLplus₀ : ∀ ω, 0 ≤ Lplus ω) (hK₀ : ∀ ω, 0 ≤ K ω)
    {r p A : ℝ} (hr : 1 ≤ r) (hp : 1 ≤ p) (hA : 0 ≤ A)
    (hH : eLpNorm H (ENNReal.ofReal (4 * r)) μ ≤ ENNReal.ofReal (A * p ^ (1 / 2 : ℝ)))
    (hLminus : eLpNorm Lminus (ENNReal.ofReal (4 * r)) μ ≤ ENNReal.ofReal (A * p ^ (9 / 4 : ℝ)))
    (hLplus : eLpNorm Lplus (ENNReal.ofReal (4 * r)) μ ≤ ENNReal.ofReal (A * p ^ (13 / 4 : ℝ)))
    (hK : eLpNorm K (ENNReal.ofReal (4 * r)) μ ≤ ENNReal.ofReal (A * p ^ (1 / 2 : ℝ))) :
    eLpNorm (fun ω => blockDefectMajorant (H ω) (Lminus ω) (Lplus ω) (K ω))
      (ENNReal.ofReal r) μ ≤ ENNReal.ofReal (14 * (1 + 4 * A) ^ 4 * p ^ 4) := by
  let r' := ENNReal.ofReal (4 * r)
  let D := fun ω => H ω / p ^ (1 / 2 : ℝ)
  let L := fun ω => Lminus ω / p ^ (9 / 4 : ℝ)
  let U := fun ω => Lplus ω / p ^ (13 / 4 : ℝ)
  let V := fun ω => K ω / p ^ (1 / 2 : ℝ)
  let one : Ω → ℝ := fun _ => 1
  let G := one + D + L + U + V
  have hp' : 0 < p := zero_lt_one.trans_le hp
  have hr' : 1 ≤ r' := by
    dsimp only [r']
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (by linarith only [hr] : (1 : ℝ) ≤ 4 * r)
  have hD : eLpNorm D r' μ ≤ ENNReal.ofReal A :=
    composite_eLpNorm_div_le (Real.rpow_pos_of_pos hp' _) hH
  have hL : eLpNorm L r' μ ≤ ENNReal.ofReal A :=
    composite_eLpNorm_div_le (Real.rpow_pos_of_pos hp' _) hLminus
  have hU : eLpNorm U r' μ ≤ ENNReal.ofReal A :=
    composite_eLpNorm_div_le (Real.rpow_pos_of_pos hp' _) hLplus
  have hV : eLpNorm V r' μ ≤ ENNReal.ofReal A :=
    composite_eLpNorm_div_le (Real.rpow_pos_of_pos hp' _) hK
  have hOne : eLpNorm one r' μ = ENNReal.ofReal 1 := by
    rw [eLpNorm_const 1 (zero_lt_one.trans_le hr').ne' (IsProbabilityMeasure.ne_zero μ), measure_univ,
      ENNReal.one_rpow, mul_one, ← ofReal_norm, Real.norm_eq_abs, abs_one]
  have hsum : eLpNorm G r' μ ≤ ENNReal.ofReal (1 + 4 * A) := by
    calc
      _ ≤ (((ENNReal.ofReal 1 + ENNReal.ofReal A) + ENNReal.ofReal A) + ENNReal.ofReal A) +
          ENNReal.ofReal A := by
        exact (eLpNorm_add_le hr').trans (add_le_add
          ((eLpNorm_add_le hr').trans (add_le_add
            ((eLpNorm_add_le hr').trans (add_le_add
              ((eLpNorm_add_le hr').trans (add_le_add hOne.le hD)) hL)) hU)) hV)
      _ = _ := by
        rw [← ENNReal.ofReal_add (by norm_num) hA, ← ENNReal.ofReal_add (by positivity) hA,
          ← ENNReal.ofReal_add (by positivity) hA, ← ENNReal.ofReal_add (by positivity) hA]
        congr 1
        ring
  have hGm : MemLp G r' μ := memLp_iff.mpr (hsum.trans_lt ENNReal.ofReal_lt_top)
  have hD₀ (ω : Ω) : 0 ≤ D ω := div_nonneg (hH₀ ω) (Real.rpow_nonneg hp'.le _)
  have hL₀ (ω : Ω) : 0 ≤ L ω := div_nonneg (hLminus₀ ω) (Real.rpow_nonneg hp'.le _)
  have hU₀ (ω : Ω) : 0 ≤ U ω := div_nonneg (hLplus₀ ω) (Real.rpow_nonneg hp'.le _)
  have hV₀ (ω : Ω) : 0 ≤ V ω := div_nonneg (hK₀ ω) (Real.rpow_nonneg hp'.le _)
  have hG₁ (ω : Ω) : 1 ≤ G ω := by
    change 1 ≤ 1 + D ω + L ω + U ω + V ω
    linarith only [hD₀ ω, hL₀ ω, hU₀ ω, hV₀ ω]
  have hbound (ω : Ω) :
      blockDefectMajorant (H ω) (Lminus ω) (Lplus ω) (K ω) ≤
        (14 * p ^ 4) * G ω ^ 4 := by
    have h₁ : D ω ≤ G ω := by
      change D ω ≤ 1 + D ω + L ω + U ω + V ω
      linarith only [hD₀ ω, hL₀ ω, hU₀ ω, hV₀ ω]
    have h₂ : L ω ≤ G ω := by
      change L ω ≤ 1 + D ω + L ω + U ω + V ω
      linarith only [hD₀ ω, hL₀ ω, hU₀ ω, hV₀ ω]
    have h₃ : U ω ≤ G ω := by
      change U ω ≤ 1 + D ω + L ω + U ω + V ω
      linarith only [hD₀ ω, hL₀ ω, hU₀ ω, hV₀ ω]
    have h₄ : V ω ≤ G ω := by
      change V ω ≤ 1 + D ω + L ω + U ω + V ω
      linarith only [hD₀ ω, hL₀ ω, hU₀ ω, hV₀ ω]
    exact majorant_poly_bound hp (hG₁ ω) (hH₀ ω) (hLminus₀ ω) (hLplus₀ ω) (hK₀ ω)
      ((div_le_iff₀ (Real.rpow_pos_of_pos hp' _)).mp h₁)
      ((div_le_iff₀ (Real.rpow_pos_of_pos hp' _)).mp h₂)
      ((div_le_iff₀ (Real.rpow_pos_of_pos hp' _)).mp h₃)
      ((div_le_iff₀ (Real.rpow_pos_of_pos hp' _)).mp h₄)
  let Y := fun ω => blockDefectMajorant (H ω) (Lminus ω) (Lplus ω) (K ω)
  have hm (X : Ω → ℝ) {B : ℝ} (h : eLpNorm X r' μ ≤ ENNReal.ofReal B) :
      AEMeasurable X μ := (memLp_iff.mpr (h.trans_lt ENNReal.ofReal_lt_top)).aestronglyMeasurable.aemeasurable
  have hHm := hm H hH
  have hLm := hm Lminus hLminus
  have hUm := hm Lplus hLplus
  have hVm := hm K hK
  have hYm' : AEMeasurable Y μ := by
    unfold Y blockDefectMajorant
    fun_prop
  have hYm := hYm'.aestronglyMeasurable
  have hY₀ (ω : Ω) : 0 ≤ Y ω := by
    dsimp only [Y, blockDefectMajorant]
    have := hH₀ ω
    have := hLminus₀ ω
    have := hLplus₀ ω
    positivity
  have hpower : eLpNorm (fun ω => G ω ^ 4) (ENNReal.ofReal r) μ ≤ ENNReal.ofReal ((1 + 4 * A) ^ 4) := by
    have h := eLpNorm_norm_rpow (p := ENNReal.ofReal r) G hGm.aestronglyMeasurable (by norm_num : (0 : ℝ) < 4)
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans (hG₁ _))] at h
    have h₄ (x : ℝ) : x ^ (4 : ℝ) = x ^ (4 : ℕ) := Real.rpow_natCast x 4
    have h₄' (x : ℝ≥0∞) : x ^ (4 : ℝ) = x ^ (4 : ℕ) := ENNReal.rpow_natCast x 4
    simp_rw [h₄, h₄'] at h
    rw [← ENNReal.ofReal_mul (zero_le_one.trans hr), mul_comm r] at h
    rw [h, ENNReal.ofReal_pow (by positivity)]
    exact pow_le_pow_left' hsum 4
  have hnorm : eLpNorm Y (ENNReal.ofReal r) μ ≤
      eLpNorm ((14 * p ^ 4) • (fun ω => G ω ^ 4)) (ENNReal.ofReal r) μ := by
    apply eLpNorm_mono_ae_real hYm
    exact Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hY₀ ω)]
      exact hbound ω
  refine hnorm.trans ?_
  rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    show 14 * (1 + 4 * A) ^ 4 * p ^ 4 = (14 * p ^ 4) * (1 + 4 * A) ^ 4 by ring,
    ENNReal.ofReal_mul (show 0 ≤ 14 * p ^ 4 by positivity)]
  exact mul_le_mul_right hpower _

end SpontaneousStochasticity.Composite
